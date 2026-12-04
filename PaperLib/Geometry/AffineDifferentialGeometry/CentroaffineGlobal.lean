module

public import PaperLib.Geometry.AffineDifferentialGeometry.Centroaffine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.ODE.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Global Centroaffine Theory: Existence, Compact Ellipticity, and Polar Strong Convexity

Under standard Lean axioms, local-to-global foundations in centroaffine differential geometry of
hypersurface
immersions `x : V → E` (`TauCeti.Centroaffine`):

1. **Local fundamental existence via Frobenius integrability**: reduces the first-order
   Gauss–Weingarten PDE system `(Dx, DF) = (F, v ↦ w ↦ F (Γ p v w) - h p v w • x)` to the
   centroaffine Gauss curvature and Codazzi equations (`gaussWeingartenField`,
   `isFrobeniusIntegrableAt_gaussWeingartenField_of_gauss_codazzi`,
   `isFrobeniusIntegrableAt_gaussWeingartenField_iff`,
   `exists_centroaffine_immersion_of_gauss_codazzi`), with a flat Euclidean non-vacuity witness
   (`exists_centroaffine_immersion_flat_witness`).
2. **Compact centroaffine support-function positive definiteness**: shows that at a local maximum
   of a positive supporting linear functional `ℓ ∘ x`, `metric x p₀` is positive semidefinite (and
   strictly positive definite under nondegeneracy), propagates positive definiteness across any
   connected topological space (`posDef_of_nondegenerate_of_posDef_at`), and proves global
   positive definiteness of the centroaffine metric on any compact connected boundaryless `C²`
   manifold (`metric_posDef_of_compact_connected_centroaffine`), together with a non-compact
   indefinite saddle separation witness (`exists_noncompact_indefinite_centroaffine`).
3. **Hyperovaloid polar diffeomorphism and strong convexity**: proves that the polar scaling map
   `(t, p) ↦ t • x p` is a local diffeomorphism at `(t, p)` for `t ≠ 0` whenever
   `IsCentroaffineAt x p` (`polarMap`, `polarFDerivEquiv`, `isInvertible_fderiv_polarMap`),
   yielding `C^n` smoothness of any positively `1`-homogeneous function normalized to `1` on `x`
   (`contDiffAt_of_eventually_polar`, `contDiffAt_of_polar_eq_one`), the exact polar Hessian
   splitting
   `D²(y ↦ (1 / 2) * F y ^ 2)(x p)(dt₁ • x p + Dx p v₁, ...) = dt₁ * dt₂ + metric x p v₁ v₂`
   (`fderiv_fderiv_halfSq_polar`), and strict positive definiteness of the Hessian of
   `y ↦ (1 / 2) * F y ^ 2` from positive definiteness of `metric x p`
   (`posDef_fderiv_fderiv_halfSq_of_posDef_metric`).

## Main declarations

- `TauCeti.Centroaffine.gaussWeingartenField`,
  `TauCeti.Centroaffine.isFrobeniusIntegrableAt_gaussWeingartenField_of_gauss_codazzi`,
  `TauCeti.Centroaffine.isFrobeniusIntegrableAt_gaussWeingartenField_iff`,
  `TauCeti.Centroaffine.exists_centroaffine_immersion_of_gauss_codazzi`,
  `TauCeti.Centroaffine.exists_centroaffine_immersion_flat_witness`.
- `TauCeti.Centroaffine.posDef_of_posSemidef_of_nondegenerate`,
  `TauCeti.Centroaffine.posDef_of_nondegenerate_of_posDef_at`,
  `TauCeti.Centroaffine.metric_posSemidef_at_supportMax`,
  `TauCeti.Centroaffine.metric_posDef_at_supportMax`,
  `TauCeti.Centroaffine.metric_posDef_of_compact_connected_centroaffine`,
  `TauCeti.Centroaffine.exists_noncompact_indefinite_centroaffine`.
- `TauCeti.Centroaffine.polarMap`, `TauCeti.Centroaffine.fderiv_polarMap`,
  `TauCeti.Centroaffine.polarFDerivEquiv`, `TauCeti.Centroaffine.isInvertible_fderiv_polarMap`,
  `TauCeti.Centroaffine.contDiffAt_of_eventually_polar`,
  `TauCeti.Centroaffine.contDiffAt_of_polar_eq_one`,
  `TauCeti.Centroaffine.fderiv_halfSq_of_eventually_polar`,
  `TauCeti.Centroaffine.fderiv_fderiv_halfSq_polar`,
  `TauCeti.Centroaffine.posDef_fderiv_fderiv_halfSq_of_posDef_metric`,
  `TauCeti.Centroaffine.polar_hemisphereImm_witness`.
-/

@[expose] public section

open Filter Function Module Set
open scoped ContDiff Manifold RealInnerProductSpace Submodule Topology

noncomputable section

namespace TauCeti.Centroaffine

private theorem eventually_posDef_of_continuousAt {M V : Type*}
    [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {h : M → V →L[ℝ] V →L[ℝ] ℝ} {p : M} (hcont : ContinuousAt h p)
    (hp : ∀ v : V, v ≠ 0 → 0 < h p v v) :
    ∀ᶠ q in 𝓝 p, ∀ v : V, v ≠ 0 → 0 < h q v v := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact Eventually.of_forall fun _ v hv ↦ (hv (Subsingleton.elim v 0)).elim
  have hne : (Metric.sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hdiag : Continuous (fun v : V ↦ h p v v) := (h p).continuous.clm_apply continuous_id
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : V) 1).exists_isMinOn hne hdiag.continuousOn
  have hm_pos : 0 < h p v₀ v₀ := hp v₀ (fun h0 ↦ by simp [h0] at hv₀_mem)
  have htend : Tendsto (fun q ↦ ‖h q - h p‖) (𝓝 p) (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hcont.tendsto
  filter_upwards [htend.eventually (gt_mem_nhds hm_pos)] with q hq v hv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : V := ‖v‖⁻¹ • v
  have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
  have hdiff : |h q u u - h p u u| < h p v₀ v₀ :=
    calc |h q u u - h p u u| = ‖(h q - h p) u u‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖(h q - h p) u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖h q - h p‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖h q - h p‖ := by rw [hu_norm]; ring
      _ < h p v₀ v₀ := hq
  have hqu : 0 < h q u u := by
    have hge : h p v₀ v₀ ≤ h p u u := hv₀_min hu_mem
    linarith [(abs_lt.mp hdiff).1]
  have hscale : h q v v = ‖v‖ ^ 2 * h q u u := by
    conv_lhs => rw [(smul_inv_smul₀ hnv.ne' v).symm]
    simp [u, smul_eq_mul]; ring
  rw [hscale]
  exact mul_pos (sq_pos_of_pos hnv) hqu

private theorem eventually_isInvertible_of_continuousAt {X F G : Type*}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial F]
    {S : X → F →L[ℝ] G} {p : X} (hS : ContinuousAt S p) (L₀ : F ≃L[ℝ] G)
    (hL₀ : (L₀ : F →L[ℝ] G) = S p) : ∀ᶠ q in 𝓝 p, (S q).IsInvertible := by
  have hnorm : ‖(L₀.symm : G →L[ℝ] F)‖₊ ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    have h1 : L₀.symm (L₀ v) = 0 := by
      simpa using congrArg (fun M : G →L[ℝ] F ↦ M (L₀ v)) (nnNorm_eq_zero.mp h0)
    rw [L₀.symm_apply_apply] at h1
    exact hv h1
  have htend : Tendsto (fun q ↦ ‖S q - (L₀ : F →L[ℝ] G)‖₊) (𝓝 p) (𝓝 0) := by
    have hsub : ContinuousAt (fun q ↦ ‖S q - S p‖₊) p := (hS.sub continuousAt_const).nnNorm
    rw [hL₀]; simpa [sub_self] using hsub.tendsto
  exact (htend.eventually (gt_mem_nhds (inv_pos.mpr (pos_iff_ne_zero.mpr hnorm)))).mono
    fun _ hq ↦ ContinuousLinearMap.isInvertible_of_norm_sub_lt L₀ hq

/-! ### Section 1: Local fundamental existence of centroaffine immersions via Frobenius -/

section LocalExistence

section FieldDef

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first-order Gauss–Weingarten total differential field
`(p, (x, F)) ↦ (v ↦ (F v, w ↦ F (Γ p v w) - h p v w • x))` on `V × (E × (V →L[ℝ] E))`. -/
def gaussWeingartenField (h : V → V →L[ℝ] V →L[ℝ] ℝ) (Γ : V → V →L[ℝ] V →L[ℝ] V)
    (q : V × (E × (V →L[ℝ] E))) : V →L[ℝ] E × (V →L[ℝ] E) :=
  q.2.2.prod ((ContinuousLinearMap.compL ℝ V V E q.2.2).comp (Γ q.1) -
    ((ContinuousLinearMap.smulRightL ℝ V E).flip q.2.1).comp (h q.1))

theorem gaussWeingartenField_def (h : V → V →L[ℝ] V →L[ℝ] ℝ) (Γ : V → V →L[ℝ] V →L[ℝ] V)
    (q : V × (E × (V →L[ℝ] E))) :
    gaussWeingartenField h Γ q =
      q.2.2.prod ((ContinuousLinearMap.compL ℝ V V E q.2.2).comp (Γ q.1) -
        ((ContinuousLinearMap.smulRightL ℝ V E).flip q.2.1).comp (h q.1)) := rfl

@[simp, grind =]
theorem gaussWeingartenField_apply_fst (h : V → V →L[ℝ] V →L[ℝ] ℝ) (Γ : V → V →L[ℝ] V →L[ℝ] V)
    (q : V × (E × (V →L[ℝ] E))) (v : V) :
    (gaussWeingartenField h Γ q v).1 = q.2.2 v := rfl

@[simp, grind =]
theorem gaussWeingartenField_apply_snd (h : V → V →L[ℝ] V →L[ℝ] ℝ) (Γ : V → V →L[ℝ] V →L[ℝ] V)
    (q : V × (E × (V →L[ℝ] E))) (v w : V) :
    (gaussWeingartenField h Γ q v).2 w = q.2.2 (Γ q.1 v w) - h q.1 v w • q.2.1 := by
  simp [gaussWeingartenField]

end FieldDef

section Integrability

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_gaussWeingartenField {n : WithTop ℕ∞}
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {Γ : V → V →L[ℝ] V →L[ℝ] V} {U : Set V}
    (hh : ContDiffOn ℝ n h U) (hΓ : ContDiffOn ℝ n Γ U) :
    ContDiffOn ℝ n (gaussWeingartenField h Γ) (U ×ˢ (univ : Set (E × (V →L[ℝ] E)))) := by
  have hmaps : MapsTo (fun q : V × (E × (V →L[ℝ] E)) ↦ q.1)
      (U ×ˢ (univ : Set (E × (V →L[ℝ] E)))) U := fun _ hq ↦ hq.1
  have hh' := hh.comp (contDiffOn_fst (s := U ×ˢ (univ : Set (E × (V →L[ℝ] E))))) hmaps
  have hΓ' := hΓ.comp (contDiffOn_fst (s := U ×ˢ (univ : Set (E × (V →L[ℝ] E))))) hmaps
  have hx' : ContDiffOn ℝ n (fun q : V × (E × (V →L[ℝ] E)) ↦ q.2.1)
      (U ×ˢ (univ : Set (E × (V →L[ℝ] E)))) := contDiffOn_snd.fst
  have hF' : ContDiffOn ℝ n (fun q : V × (E × (V →L[ℝ] E)) ↦ q.2.2)
      (U ×ˢ (univ : Set (E × (V →L[ℝ] E)))) := contDiffOn_snd.snd
  refine contDiffOn_clm_apply.mpr fun v ↦ (hF'.clm_apply (contDiffOn_const (c := v))).prodMk
    (contDiffOn_clm_apply.mpr fun w ↦ ?_)
  have hA := hF'.clm_apply
    ((hΓ'.clm_apply (contDiffOn_const (c := v))).clm_apply (contDiffOn_const (c := w)))
  have hB := ((hh'.clm_apply (contDiffOn_const (c := v))).clm_apply
    (contDiffOn_const (c := w))).smul hx'
  exact (hA.sub hB).congr fun q _ ↦ (gaussWeingartenField_apply_snd h Γ q v w).symm

private theorem fderiv_gaussWeingartenField_apply {h : V → V →L[ℝ] V →L[ℝ] ℝ}
    {Γ : V → V →L[ℝ] V →L[ℝ] V} {p : V}
    (hh : DifferentiableAt ℝ h p) (hΓ : DifferentiableAt ℝ Γ p)
    (x : E) (F : V →L[ℝ] E) (dp : V) (dx : E) (dF : V →L[ℝ] E) (v w : V) :
    (fderiv ℝ (gaussWeingartenField h Γ) (p, (x, F)) (dp, (dx, dF)) v).1 = dF v ∧
    (fderiv ℝ (gaussWeingartenField h Γ) (p, (x, F)) (dp, (dx, dF)) v).2 w =
      dF (Γ p v w) + F (fderiv ℝ Γ p dp v w) -
        fderiv ℝ h p dp v w • x - h p v w • dx := by
  let q : V × (E × (V →L[ℝ] E)) := (p, (x, F))
  let δ : V × (E × (V →L[ℝ] E)) := (dp, (dx, dF))
  have hfst : HasFDerivAt (fun r : V × (E × (V →L[ℝ] E)) ↦ r.1)
      (ContinuousLinearMap.fst ℝ V (E × (V →L[ℝ] E))) q := hasFDerivAt_fst
  have hΓ_eval : ∀ v' w', HasFDerivAt (fun r : V × (E × (V →L[ℝ] E)) ↦ Γ r.1 v' w')
      ((((fderiv ℝ Γ p).flip v').flip w').comp (ContinuousLinearMap.fst ℝ V (E × (V →L[ℝ] E))))
      q := fun v' w' ↦ by
    have h1 : HasFDerivAt (fun y : V ↦ Γ y v' w') (((fderiv ℝ Γ p).flip v').flip w') p :=
      ((hΓ.clm_apply (differentiableAt_const v')).clm_apply
        (differentiableAt_const w')).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ TauCeti.fderiv_clm_apply_const_apply₂ hΓ v' w' u)
    exact h1.comp q hfst
  have hh_eval : ∀ v' w', HasFDerivAt (fun r : V × (E × (V →L[ℝ] E)) ↦ h r.1 v' w')
      ((((fderiv ℝ h p).flip v').flip w').comp (ContinuousLinearMap.fst ℝ V (E × (V →L[ℝ] E))))
      q := fun v' w' ↦ by
    have h1 : HasFDerivAt (fun y : V ↦ h y v' w') (((fderiv ℝ h p).flip v').flip w') p :=
      ((hh.clm_apply (differentiableAt_const v')).clm_apply
        (differentiableAt_const w')).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ TauCeti.fderiv_clm_apply_const_apply₂ hh v' w' u)
    exact h1.comp q hfst
  have hdiff_field : DifferentiableAt ℝ (gaussWeingartenField h Γ) q := by
    refine TauCeti.differentiableAt_clm_apply.mpr fun v' ↦
      (differentiableAt_snd.snd.clm_apply (differentiableAt_const v')).prodMk
        (TauCeti.differentiableAt_clm_apply.mpr fun w' ↦ ?_)
    have hcongr : (fun r : V × (E × (V →L[ℝ] E)) ↦ (gaussWeingartenField h Γ r v').2 w') =
        fun r ↦ r.2.2 (Γ r.1 v' w') - h r.1 v' w' • r.2.1 :=
      funext fun r ↦ gaussWeingartenField_apply_snd h Γ r v' w'
    change DifferentiableAt ℝ (fun r : V × (E × (V →L[ℝ] E)) ↦
      (gaussWeingartenField h Γ r v').2 w') q
    rw [hcongr]
    exact (differentiableAt_snd.snd.clm_apply (hΓ_eval v' w').differentiableAt).sub
      ((hh_eval v' w').differentiableAt.smul differentiableAt_snd.fst)
  have hv_eq : fderiv ℝ (gaussWeingartenField h Γ) q δ v =
      fderiv ℝ (fun r ↦ gaussWeingartenField h Γ r v) q δ :=
    (TauCeti.fderiv_clm_apply_const_apply hdiff_field v δ).symm
  have hproj1 : (fderiv ℝ (fun r ↦ gaussWeingartenField h Γ r v) q δ).1 =
      fderiv ℝ (fun r ↦ (gaussWeingartenField h Γ r v).1) q δ :=
    (congrArg (fun L : (V × (E × (V →L[ℝ] E))) →L[ℝ] E ↦ L δ)
      ((ContinuousLinearMap.fst ℝ E (V →L[ℝ] E)).hasFDerivAt.comp q
        (hdiff_field.clm_apply (differentiableAt_const v)).hasFDerivAt).fderiv).symm
  have hproj2 : (fderiv ℝ (fun r ↦ gaussWeingartenField h Γ r v) q δ).2 w =
      fderiv ℝ (fun r ↦ (gaussWeingartenField h Γ r v).2 w) q δ :=
    (congrArg (fun L : (V × (E × (V →L[ℝ] E))) →L[ℝ] E ↦ L δ)
      (((ContinuousLinearMap.apply ℝ E w).comp
        (ContinuousLinearMap.snd ℝ E (V →L[ℝ] E))).hasFDerivAt.comp q
        (hdiff_field.clm_apply (differentiableAt_const v)).hasFDerivAt).fderiv).symm
  constructor
  · have h1 : HasFDerivAt (fun r : V × (E × (V →L[ℝ] E)) ↦ (gaussWeingartenField h Γ r v).1)
        ((ContinuousLinearMap.apply ℝ E v).comp
          ((ContinuousLinearMap.snd ℝ E (V →L[ℝ] E)).comp
            (ContinuousLinearMap.snd ℝ V (E × (V →L[ℝ] E))))) q :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp q
        (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := E × (V →L[ℝ] E)) (p := q)).snd
    rw [hv_eq, hproj1, h1.fderiv]; rfl
  · rw [hv_eq, hproj2]
    have hcongr : (fun r : V × (E × (V →L[ℝ] E)) ↦ (gaussWeingartenField h Γ r v).2 w) =
        (fun r : V × (E × (V →L[ℝ] E)) ↦ r.2.2 (Γ r.1 v w)) -
        ((fun r : V × (E × (V →L[ℝ] E)) ↦ h r.1 v w) •
          fun r : V × (E × (V →L[ℝ] E)) ↦ r.2.1) :=
      funext fun r ↦ gaussWeingartenField_apply_snd h Γ r v w
    have hF_has : HasFDerivAt (fun r : V × (E × (V →L[ℝ] E)) ↦ r.2.2)
        ((ContinuousLinearMap.snd ℝ E (V →L[ℝ] E)).comp
          (ContinuousLinearMap.snd ℝ V (E × (V →L[ℝ] E)))) q := hasFDerivAt_snd.snd
    have hx_has : HasFDerivAt (fun r : V × (E × (V →L[ℝ] E)) ↦ r.2.1)
        ((ContinuousLinearMap.fst ℝ E (V →L[ℝ] E)).comp
          (ContinuousLinearMap.snd ℝ V (E × (V →L[ℝ] E)))) q := hasFDerivAt_snd.fst
    rw [hcongr, ((hF_has.clm_apply (hΓ_eval v w)).sub ((hh_eval v w).smul hx_has)).fderiv]
    simp only [q, δ, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply]
    abel

/-- **Sufficiency of centroaffine Gauss–Codazzi for Frobenius integrability**: if `h` and `Γ` are
differentiable and symmetric at `p` and satisfy the centroaffine Gauss and Codazzi equations at `p`,
then `gaussWeingartenField h Γ` is Frobenius integrable at `(p, (x, F))` for every `(x, F)`. -/
theorem isFrobeniusIntegrableAt_gaussWeingartenField_of_gauss_codazzi
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {Γ : V → V →L[ℝ] V →L[ℝ] V} {p : V}
    (hh : DifferentiableAt ℝ h p) (hΓ : DifferentiableAt ℝ Γ p)
    (hh_symm : ∀ u v, h p u v = h p v u) (hΓ_symm : ∀ u v, Γ p u v = Γ p v u)
    (hgauss : ∀ u v w,
      fderiv ℝ Γ p u v w - fderiv ℝ Γ p v u w + Γ p u (Γ p v w) - Γ p v (Γ p u w) =
        h p v w • u - h p u w • v)
    (hcod : ∀ u v w,
      fderiv ℝ h p u v w - h p (Γ p u v) w - h p v (Γ p u w) =
        fderiv ℝ h p v u w - h p (Γ p v u) w - h p u (Γ p v w))
    (x : E) (F : V →L[ℝ] E) :
    TauCeti.IsFrobeniusIntegrableAt (gaussWeingartenField h Γ) (p, (x, F)) := by
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  intro u v
  apply Prod.ext
  · have h1 := (fderiv_gaussWeingartenField_apply hh hΓ x F u
      (gaussWeingartenField h Γ (p, (x, F)) u).1 (gaussWeingartenField h Γ (p, (x, F)) u).2 v v).1
    have h2 := (fderiv_gaussWeingartenField_apply hh hΓ x F v
      (gaussWeingartenField h Γ (p, (x, F)) v).1 (gaussWeingartenField h Γ (p, (x, F)) v).2 u u).1
    rw [h1, h2, gaussWeingartenField_apply_snd, gaussWeingartenField_apply_snd,
      hΓ_symm u v, hh_symm u v]
  · ext w
    have h1 := (fderiv_gaussWeingartenField_apply hh hΓ x F u
      (gaussWeingartenField h Γ (p, (x, F)) u).1 (gaussWeingartenField h Γ (p, (x, F)) u).2 v w).2
    have h2 := (fderiv_gaussWeingartenField_apply hh hΓ x F v
      (gaussWeingartenField h Γ (p, (x, F)) v).1 (gaussWeingartenField h Γ (p, (x, F)) v).2 u w).2
    rw [h1, h2]
    simp only [gaussWeingartenField_apply_fst, gaussWeingartenField_apply_snd]
    have hg := congrArg F (hgauss u v w)
    simp only [map_sub, map_add, map_smul] at hg
    have hc := hcod u v w
    rw [hΓ_symm u v] at hc
    have hcsx : (fderiv ℝ h p u v w + h p u (Γ p v w)) • x =
        (fderiv ℝ h p v u w + h p v (Γ p u w)) • x := congrArg (· • x) (by linarith)
    simp only [add_smul] at hcsx
    rw [← sub_eq_zero]
    calc F (Γ p u (Γ p v w)) - h p u (Γ p v w) • x + F (fderiv ℝ Γ p u v w) -
          fderiv ℝ h p u v w • x - h p v w • F u -
          (F (Γ p v (Γ p u w)) - h p v (Γ p u w) • x + F (fderiv ℝ Γ p v u w) -
          fderiv ℝ h p v u w • x - h p u w • F v)
        = (F (fderiv ℝ Γ p u v w) - F (fderiv ℝ Γ p v u w) +
            F (Γ p u (Γ p v w)) - F (Γ p v (Γ p u w)) -
            (h p v w • F u - h p u w • F v)) -
          ((fderiv ℝ h p u v w • x + h p u (Γ p v w) • x) -
            (fderiv ℝ h p v u w • x + h p v (Γ p u w) • x)) := by abel
      _ = 0 := by rw [hg, hcsx, sub_self, sub_self, sub_zero]

/-- **Exact Frobenius equivalence at a centroaffine frame**: when `F` is injective and `x ∉ im F`,
`gaussWeingartenField h Γ` is Frobenius integrable at `(p, (x, F))` if and only if `h p` and `Γ p`
are symmetric and satisfy the centroaffine Gauss and Codazzi equations at `p`. -/
theorem isFrobeniusIntegrableAt_gaussWeingartenField_iff
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {Γ : V → V →L[ℝ] V →L[ℝ] V} {p : V}
    (hh : DifferentiableAt ℝ h p) (hΓ : DifferentiableAt ℝ Γ p)
    {x : E} {F : V →L[ℝ] E} (hF : Injective F) (hx : x ∉ LinearMap.range (F : V →ₗ[ℝ] E)) :
    TauCeti.IsFrobeniusIntegrableAt (gaussWeingartenField h Γ) (p, (x, F)) ↔
      (∀ u v, h p u v = h p v u) ∧
      (∀ u v, Γ p u v = Γ p v u) ∧
      (∀ u v w,
        fderiv ℝ Γ p u v w - fderiv ℝ Γ p v u w + Γ p u (Γ p v w) - Γ p v (Γ p u w) =
          h p v w • u - h p u w • v) ∧
      (∀ u v w,
        fderiv ℝ h p u v w - h p (Γ p u v) w - h p v (Γ p u w) =
          fderiv ℝ h p v u w - h p (Γ p v u) w - h p u (Γ p v w)) := by
  have hdecomp : ∀ (a : V) (c : ℝ), F a = c • x → a = 0 ∧ c = 0 := fun a c hac ↦ by
    have hc : c = 0 := by
      by_contra hne
      apply hx
      refine ⟨c⁻¹ • a, ?_⟩
      change F (c⁻¹ • a) = x
      rw [map_smul, hac, inv_smul_smul₀ hne]
    subst hc; rw [zero_smul] at hac
    exact ⟨hF (hac.trans (map_zero F).symm), rfl⟩
  constructor
  · intro hFrob
    rw [TauCeti.isFrobeniusIntegrableAt_iff] at hFrob
    have hsym : ∀ u v, Γ p u v = Γ p v u ∧ h p u v = h p v u := fun u v ↦ by
      have h1 := congrArg Prod.fst (hFrob u v)
      have ha := (fderiv_gaussWeingartenField_apply hh hΓ x F u
        (gaussWeingartenField h Γ (p, (x, F)) u).1 (gaussWeingartenField h Γ (p, (x, F)) u).2 v v).1
      have hb := (fderiv_gaussWeingartenField_apply hh hΓ x F v
        (gaussWeingartenField h Γ (p, (x, F)) v).1 (gaussWeingartenField h Γ (p, (x, F)) v).2 u u).1
      rw [ha, hb, gaussWeingartenField_apply_snd, gaussWeingartenField_apply_snd] at h1
      obtain ⟨hΓ0, hh0⟩ := hdecomp _ _
        (by rw [map_sub, sub_smul]; exact sub_eq_sub_iff_sub_eq_sub.mp h1)
      exact ⟨sub_eq_zero.mp hΓ0, sub_eq_zero.mp hh0⟩
    have hgc : ∀ u v w,
        (fderiv ℝ Γ p u v w - fderiv ℝ Γ p v u w + Γ p u (Γ p v w) - Γ p v (Γ p u w) =
          h p v w • u - h p u w • v) ∧
        (fderiv ℝ h p u v w - h p (Γ p u v) w - h p v (Γ p u w) =
          fderiv ℝ h p v u w - h p (Γ p v u) w - h p u (Γ p v w)) := fun u v w ↦ by
      have h2 := congrArg (fun z : E × (V →L[ℝ] E) ↦ z.2 w) (hFrob u v)
      have ha := (fderiv_gaussWeingartenField_apply hh hΓ x F u
        (gaussWeingartenField h Γ (p, (x, F)) u).1 (gaussWeingartenField h Γ (p, (x, F)) u).2 v w).2
      have hb := (fderiv_gaussWeingartenField_apply hh hΓ x F v
        (gaussWeingartenField h Γ (p, (x, F)) v).1 (gaussWeingartenField h Γ (p, (x, F)) v).2 u w).2
      rw [ha, hb] at h2
      simp only [gaussWeingartenField_apply_fst, gaussWeingartenField_apply_snd] at h2
      have heq : F ((fderiv ℝ Γ p u v w - fderiv ℝ Γ p v u w +
            Γ p u (Γ p v w) - Γ p v (Γ p u w)) - (h p v w • u - h p u w • v)) =
          ((fderiv ℝ h p u v w + h p u (Γ p v w)) -
            (fderiv ℝ h p v u w + h p v (Γ p u w))) • x := by
        simp only [map_sub, map_add, map_smul, sub_smul, add_smul]
        rw [← sub_eq_zero]
        calc F (fderiv ℝ Γ p u v w) - F (fderiv ℝ Γ p v u w) + F (Γ p u (Γ p v w)) -
              F (Γ p v (Γ p u w)) - (h p v w • F u - h p u w • F v) -
              (fderiv ℝ h p u v w • x + h p u (Γ p v w) • x -
              (fderiv ℝ h p v u w • x + h p v (Γ p u w) • x))
            = (F (Γ p u (Γ p v w)) - h p u (Γ p v w) • x + F (fderiv ℝ Γ p u v w) -
              fderiv ℝ h p u v w • x - h p v w • F u) -
              (F (Γ p v (Γ p u w)) - h p v (Γ p u w) • x + F (fderiv ℝ Γ p v u w) -
              fderiv ℝ h p v u w • x - h p u w • F v) := by abel
          _ = 0 := sub_eq_zero.mpr h2
      obtain ⟨hg0, hc0⟩ := hdecomp _ _ heq
      have hcs : fderiv ℝ h p u v w + h p u (Γ p v w) =
          fderiv ℝ h p v u w + h p v (Γ p u w) := sub_eq_zero.mp hc0
      rw [(hsym u v).1]
      exact ⟨sub_eq_zero.mp hg0, by linarith⟩
    exact ⟨fun u v ↦ (hsym u v).2, fun u v ↦ (hsym u v).1,
      fun u v w ↦ (hgc u v w).1, fun u v w ↦ (hgc u v w).2⟩
  · rintro ⟨hh_symm, hΓ_symm, hgauss, hcod⟩
    exact isFrobeniusIntegrableAt_gaussWeingartenField_of_gauss_codazzi
      hh hΓ hh_symm hΓ_symm hgauss hcod x F

omit [FiniteDimensional ℝ V] in
private theorem isCentroaffineAt_of_isInvertible_splitting {x : V → E} {p : V}
    (hinv : ((fderiv ℝ x p).coprod
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x p))).IsInvertible) :
    IsCentroaffineAt x p := by
  obtain ⟨e, he⟩ := hinv
  have hbij : Bijective ((fderiv ℝ x p).coprod
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x p))) := he ▸ e.bijective
  rw [isCentroaffineAt_iff, TauCeti.isTransversalAt_iff]
  refine ⟨fun v₁ v₂ hv ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · have hpair : (v₁, (0 : ℝ)) = (v₂, (0 : ℝ)) := hbij.1 (by simp [hv])
    exact congrArg Prod.fst hpair
  · have hpair : ((0 : V), (1 : ℝ)) = ((0 : V), (0 : ℝ)) := hbij.1 (by
      change fderiv ℝ x p 0 + (1 : ℝ) • posNormal x p = fderiv ℝ x p 0 + (0 : ℝ) • posNormal x p
      rw [h0, smul_zero, smul_zero])
    exact one_ne_zero (congrArg Prod.snd hpair)
  · rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      rintro z ⟨v, hv⟩ hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hpair : (v, -c) = ((0 : V), (0 : ℝ)) := hbij.1 (by
        change fderiv ℝ x p v + (-c) • posNormal x p = fderiv ℝ x p 0 + (0 : ℝ) • posNormal x p
        have hv' : fderiv ℝ x p v = c • posNormal x p := hv
        rw [hv', map_zero, zero_smul, add_zero, neg_smul, add_neg_cancel])
      rw [neg_eq_zero.mp (congrArg Prod.snd hpair), zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      obtain ⟨⟨v, c⟩, hvc⟩ := hbij.2 z
      rw [← hvc]
      exact Submodule.add_mem_sup ⟨v, rfl⟩
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))

end Integrability

section Existence

universe u

/-- **Local fundamental existence of centroaffine immersions**: given `C¹` symmetric `(h, Γ)` on a
neighborhood `U` of `p₀` satisfying the centroaffine Gauss and Codazzi equations, together with an
initial centroaffine frame `(x₀, F₀)` (i.e. `F₀` injective, `x₀ ∉ im F₀`, and
`finrank ℝ E = finrank ℝ V + 1`), there exists a locally `C²` centroaffine immersion `x : V → E`
with `x p₀ = x₀`, `Dx(p₀) = F₀`, `metric x p = h p`, and `connectionForm x p = Γ p` near `p₀`. -/
theorem exists_centroaffine_immersion_of_gauss_codazzi {V E : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : V → V →L[ℝ] V →L[ℝ] ℝ} {Γ : V → V →L[ℝ] V →L[ℝ] V} {U : Set V} {p₀ : V}
    (hU : U ∈ 𝓝 p₀) (hh : ContDiffOn ℝ 1 h U) (hΓ : ContDiffOn ℝ 1 Γ U)
    (hh_symm : ∀ p ∈ U, ∀ u v, h p u v = h p v u)
    (hΓ_symm : ∀ p ∈ U, ∀ u v, Γ p u v = Γ p v u)
    (hgauss : ∀ p ∈ U, ∀ u v w,
      fderiv ℝ Γ p u v w - fderiv ℝ Γ p v u w + Γ p u (Γ p v w) - Γ p v (Γ p u w) =
        h p v w • u - h p u w • v)
    (hcod : ∀ p ∈ U, ∀ u v w,
      fderiv ℝ h p u v w - h p (Γ p u v) w - h p v (Γ p u w) =
        fderiv ℝ h p v u w - h p (Γ p v u) w - h p u (Γ p v w))
    {x₀ : E} {F₀ : V →L[ℝ] E} (hdim : Module.finrank ℝ E = Module.finrank ℝ V + 1)
    (hF₀ : Injective F₀) (hx₀ : x₀ ∉ LinearMap.range (F₀ : V →ₗ[ℝ] E)) :
    ∃ x : V → E,
      x p₀ = x₀ ∧
      fderiv ℝ x p₀ = F₀ ∧
      ContDiffAt ℝ 2 x p₀ ∧
      ∀ᶠ p in 𝓝 p₀, IsCentroaffineAt x p ∧ metric x p = h p ∧ connectionForm x p = Γ p := by
  have hs : U ×ˢ (univ : Set (E × (V →L[ℝ] E))) ∈ 𝓝 (p₀, (x₀, F₀)) := prod_mem_nhds hU univ_mem
  have hf_smooth : ContDiffOn ℝ ((0 : ℕ∞) + 1) (gaussWeingartenField h Γ)
      (U ×ˢ (univ : Set (E × (V →L[ℝ] E)))) := by
    simpa using contDiffOn_gaussWeingartenField hh hΓ
  have hint : ∀ᶠ q in 𝓝 (p₀, (x₀, F₀)),
      TauCeti.IsFrobeniusIntegrableAt (gaussWeingartenField h Γ) q := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs] with q hq
    have hqU : U ∈ 𝓝 q.1 := by
      simpa using (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hq
    have hq_mem : q.1 ∈ U := mem_of_mem_nhds hqU
    exact isFrobeniusIntegrableAt_gaussWeingartenField_of_gauss_codazzi
      ((hh.contDiffAt hqU).differentiableAt one_ne_zero)
      ((hΓ.contDiffAt hqU).differentiableAt one_ne_zero)
      (hh_symm q.1 hq_mem) (hΓ_symm q.1 hq_mem)
      (hgauss q.1 hq_mem) (hcod q.1 hq_mem) q.2.1 q.2.2
  obtain ⟨u, hu₀, hu_c1, hu_sol⟩ :=
    TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt hf_smooth hs hint
  let x : V → E := fun p ↦ (u p).1
  let F : V → V →L[ℝ] E := fun p ↦ (u p).2
  have hx₀_eq : x p₀ = x₀ := congrArg Prod.fst hu₀
  have hF₀_eq : F p₀ = F₀ := congrArg Prod.snd hu₀
  have hx_sol : ∀ᶠ p in 𝓝 p₀, HasFDerivAt x (F p) p :=
    hu_sol.mono fun p hp ↦ (ContinuousLinearMap.fst ℝ E (V →L[ℝ] E)).hasFDerivAt.comp p hp
  have hF_sol : ∀ᶠ p in 𝓝 p₀,
      HasFDerivAt F ((ContinuousLinearMap.compL ℝ V V E (F p)).comp (Γ p) -
        ((ContinuousLinearMap.smulRightL ℝ V E).flip (x p)).comp (h p)) p :=
    hu_sol.mono fun p hp ↦ (ContinuousLinearMap.snd ℝ E (V →L[ℝ] E)).hasFDerivAt.comp p hp
  have hx_c2 : ContDiffAt ℝ 2 x p₀ := by
    have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    rw [h2, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨F, ⟨_, hx_sol, fun _ hp ↦ hp⟩, by simpa [F] using hu_c1.snd⟩
  let S : V → (V × ℝ) →L[ℝ] E :=
    fun p ↦ (F p).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (-x p))
  have hS₀_inj : Injective (S p₀) := by
    intro ⟨v₁, c₁⟩ ⟨v₂, c₂⟩ hvc
    have hdiff : F₀ (v₁ - v₂) = (c₁ - c₂) • x₀ := by
      have hvc' : F₀ v₁ + (-c₁) • x₀ = F₀ v₂ + (-c₂) • x₀ := by
        simpa [S, hF₀_eq, hx₀_eq, smul_neg, neg_smul] using hvc
      rw [map_sub, sub_smul, ← sub_eq_zero]
      have h0 : (F₀ v₁ + (-c₁) • x₀) - (F₀ v₂ + (-c₂) • x₀) = 0 := sub_eq_zero.mpr hvc'
      calc F₀ v₁ - F₀ v₂ - (c₁ • x₀ - c₂ • x₀)
          = (F₀ v₁ + (-c₁) • x₀) - (F₀ v₂ + (-c₂) • x₀) := by simp only [neg_smul]; abel
        _ = 0 := h0
    have hc : c₁ = c₂ := by
      by_contra hne
      apply hx₀
      refine ⟨(c₁ - c₂)⁻¹ • (v₁ - v₂), ?_⟩
      change F₀ ((c₁ - c₂)⁻¹ • (v₁ - v₂)) = x₀
      rw [map_smul, hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
    subst hc; rw [sub_self, zero_smul] at hdiff
    exact Prod.ext (sub_eq_zero.mp (hF₀ (hdiff.trans (map_zero F₀).symm))) rfl
  have hS₀_bij : Bijective (S p₀) := by
    have hfin : Module.finrank ℝ (V × ℝ) = Module.finrank ℝ E := by
      rw [Module.finrank_prod, Module.finrank_self, hdim]
    exact ⟨hS₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hS₀_inj⟩
  let L₀ : (V × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (S p₀).toLinearMap hS₀_bij).toContinuousLinearEquiv
  have hS_cont : ContinuousAt S p₀ := by
    have h2 : ContinuousAt (fun p ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (-x p)) p₀ :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E
        (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt.comp hu_c1.fst.continuousAt.neg
    have heq : S = fun p ↦ (ContinuousLinearMap.coprodEquivL ℝ :
        ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E))
          (F p, (ContinuousLinearMap.id ℝ ℝ).smulRight (-x p)) :=
      funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.coprodEquivL ℝ :
      ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E)).continuous.continuousAt.comp
        (hu_c1.snd.continuousAt.prodMk h2)
  have hS_inv : ∀ᶠ p in 𝓝 p₀, (S p).IsInvertible :=
    eventually_isInvertible_of_continuousAt hS_cont L₀ (ContinuousLinearMap.ext fun _ ↦ rfl)
  refine ⟨x, hx₀_eq, hx_sol.self_of_nhds.fderiv.trans hF₀_eq, hx_c2, ?_⟩
  filter_upwards [hx_sol.eventually_nhds, hF_sol, hS_inv] with p hxp hFp hSp
  have hfderiv_eq : fderiv ℝ x =ᶠ[𝓝 p] F := hxp.mono fun _ hq ↦ hq.fderiv
  have hca : IsCentroaffineAt x p := by
    apply isCentroaffineAt_of_isInvertible_splitting
    have heq : (fderiv ℝ x p).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x p)) =
        S p := ContinuousLinearMap.ext fun ⟨v, c⟩ ↦ by simp [S, hfderiv_eq.self_of_nhds]
    exact heq ▸ hSp
  have hD2 : ∀ v w, fderiv ℝ x p (Γ p v w) + h p v w • posNormal x p =
      fderiv ℝ (fderiv ℝ x) p v w := fun v w ↦ by
    rw [hfderiv_eq.fderiv_eq, hFp.fderiv, hfderiv_eq.self_of_nhds]
    simp [sub_eq_add_neg]
  refine ⟨hca, ?_, ?_⟩
  · ext v w
    rw [metric_apply, TauCeti.affineFundamentalForm_apply]
    exact TauCeti.IsTransversalAt.conormalForm_eq_of_decomp hca (hD2 v w)
  · ext v w
    rw [connectionForm_apply, TauCeti.affineConnectionForm_apply]
    exact TauCeti.IsTransversalAt.tangentialProj_eq_of_decomp hca (hD2 v w)

end Existence

/-- **Non-vacuity witness for `exists_centroaffine_immersion_of_gauss_codazzi`**: on `ℝ² → ℝ³` with
vanishing `(h, Γ)` and initial frame `(e₂, (e₀, e₁))`, there exists a locally `C²` centroaffine
immersion realizing `h = 0` and `Γ = 0` near `0`. -/
theorem exists_centroaffine_immersion_flat_witness :
    ∃ x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      x 0 = PiLp.single 2 (2 : Fin 3) 1 ∧
      ContDiffAt ℝ 2 x 0 ∧
      ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        IsCentroaffineAt x p ∧ metric x p = 0 ∧ connectionForm x p = 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let F₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    p0.smulRight (PiLp.single 2 (0 : Fin 3) 1) + p1.smulRight (PiLp.single 2 (1 : Fin 3) 1)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by simp [finrank_euclideanSpace]
  have hF₀ : Injective F₀ := fun v w hvw ↦ by
    ext k; fin_cases k
    · simpa [F₀, p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hvw
    · simpa [F₀, p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hvw
  have hx₀ : (PiLp.single 2 (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∉
      LinearMap.range (F₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rintro ⟨v, hv⟩
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hv
    simp [F₀, p0, p1] at h2
  obtain ⟨x, hx0, -, hxc2, hev⟩ := exists_centroaffine_immersion_of_gauss_codazzi
    (h := 0) (Γ := 0) (U := univ) (p₀ := 0) univ_mem contDiffOn_const contDiffOn_const
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) hdim hF₀ hx₀
  exact ⟨x, hx0, hxc2, hev⟩

end LocalExistence

/-! ### Section 2: Compact centroaffine support-function positive definiteness -/

section CompactPosDef

/-- **Cauchy–Schwarz strictification**: a symmetric, positive semidefinite, nondegenerate continuous
bilinear form is strictly positive definite. -/
theorem posDef_of_posSemidef_of_nondegenerate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hsym : ∀ v w, B v w = B w v) (hnn : ∀ v, 0 ≤ B v v)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0) {v : V} (hv : v ≠ 0) : 0 < B v v := by
  refine lt_of_le_of_ne (hnn v) (Ne.symm fun h0 ↦ hv (hnd v fun w ↦ ?_))
  by_contra hvw
  have hquad := hnn (w + (-(B w w + 1) / (2 * B v w)) • v)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0, mul_zero, add_zero,
    hsym w v] at hquad
  have hsimp : B w w + -(B w w + 1) / (2 * B v w) * B v w +
      -(B w w + 1) / (2 * B v w) * B v w = -1 := by
    field_simp [hvw]; ring
  linarith

/-- **Sylvester signature constancy on a connected space**: if a continuous family of symmetric
nondegenerate bilinear forms on a finite-dimensional real normed space is positive definite at one
point of a connected topological space `M`, it is positive definite at every point of `M`. -/
theorem posDef_of_nondegenerate_of_posDef_at {M V : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {h : M → V →L[ℝ] V →L[ℝ] ℝ} (hcont : Continuous h)
    (hsym : ∀ p v w, h p v w = h p w v)
    (hnd : ∀ p v, (∀ w, h p v w = 0) → v = 0)
    {p₀ : M} (hp₀ : ∀ v : V, v ≠ 0 → 0 < h p₀ v v) :
    ∀ p : M, ∀ v : V, v ≠ 0 → 0 < h p v v := by
  let S : Set M := {p | ∀ v : V, v ≠ 0 → 0 < h p v v}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hp ↦
    eventually_posDef_of_continuousAt hcont.continuousAt hp
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro p hp v hv
    refine posDef_of_posSemidef_of_nondegenerate (hsym p) (fun w ↦ ?_) (hnd p) hv
    have hcont_w : Continuous (fun q : M ↦ h q w w) :=
      (hcont.clm_apply continuous_const).clm_apply continuous_const
    have hmaps : MapsTo (fun q : M ↦ h q w w) S (Set.Ici 0) := fun q hq ↦ by
      by_cases hw : w = 0
      · simp [hw]
      · exact (hq w hw).le
    exact isClosed_Ici.closure_subset_iff.mpr hmaps.image_subset
      (mem_closure_image hcont_w.continuousAt hp)
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨p₀, hp₀⟩
  intro p v hv
  exact (hS_univ.symm ▸ mem_univ p : p ∈ S) v hv

/-- **Local support-function maximum test**: at a local maximum `p₀` of `ℓ ∘ x` with `ℓ(x p₀) > 0`
for a `C²` centroaffine immersion `x`, the functional `ℓ` is the positive multiple
`ℓ(x p₀) • conormal x p₀` and `metric x p₀` is positive semidefinite. -/
theorem metric_posSemidef_at_supportMax {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : V → E} {p₀ : V} {ℓ : E →L[ℝ] ℝ}
    (hx : ContDiffAt ℝ 2 x p₀) (hc : IsCentroaffineAt x p₀)
    (hmax : IsLocalMax (ℓ ∘ x) p₀) (hpos : 0 < ℓ (x p₀)) :
    ℓ = ℓ (x p₀) • conormal x p₀ ∧ ∀ v : V, 0 ≤ metric x p₀ v v := by
  have hcrit : fderiv ℝ (ℓ ∘ x) p₀ = 0 := hmax.fderiv_eq_zero
  have hℓ_tan : ∀ v : V, ℓ (fderiv ℝ x p₀ v) = 0 := fun v ↦ by
    have hcomp : fderiv ℝ (ℓ ∘ x) p₀ = ℓ.comp (fderiv ℝ x p₀) := by
      rw [fderiv_comp p₀ ℓ.differentiableAt (hx.differentiableAt (by norm_num)), ℓ.fderiv]
    simpa using congrArg (fun L : V →L[ℝ] ℝ ↦ L v) (hcomp.symm.trans hcrit)
  have hℓ_eq : ℓ = ℓ (x p₀) • conormal x p₀ := by
    ext z
    have hz := congrArg ℓ (hc.fderiv_tangentialProj_add_conormal_smul z)
    simp only [map_add, map_smul, hℓ_tan, zero_add, smul_eq_mul] at hz
    simp [hz.symm, mul_comm]
  refine ⟨hℓ_eq, fun v ↦ ?_⟩
  have h2_nonpos : fderiv ℝ (fderiv ℝ (ℓ ∘ x)) p₀ v v ≤ 0 :=
    TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
      (((ℓ.contDiff.contDiffAt.comp p₀ hx).eventually (by simp)).mono
        fun _ hy ↦ hy.differentiableAt (by norm_num)) hmax v
  have h2_eq : fderiv ℝ (fderiv ℝ (ℓ ∘ x)) p₀ v v = ℓ (fderiv ℝ (fderiv ℝ x) p₀ v v) := by
    have hcomp := TauCeti.fderiv_fderiv_comp_apply (f := ℓ) (φ := x) (b := p₀)
      ℓ.contDiff.contDiffAt hx v v
    have hf2 : fderiv ℝ (fderiv ℝ (ℓ : E → ℝ)) (x p₀) = 0 := by
      rw [show fderiv ℝ (ℓ : E → ℝ) = fun _ ↦ ℓ from funext fun _ ↦ ℓ.fderiv]
      exact fderiv_const_apply ℓ
    rw [hf2, ℓ.fderiv] at hcomp; simpa using hcomp
  rw [h2_eq, hc.fderiv_fderiv_eq_gauss v v, map_sub, map_smul, hℓ_tan, zero_sub, smul_eq_mul]
    at h2_nonpos
  nlinarith

/-- **Strict support-function maximum test**: under nondegeneracy of `metric x p₀`, a local maximum
of `ℓ ∘ x` with `ℓ(x p₀) > 0` forces `metric x p₀` to be strictly positive definite. -/
theorem metric_posDef_at_supportMax {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : V → E} {p₀ : V} {ℓ : E →L[ℝ] ℝ}
    (hx : ContDiffAt ℝ 2 x p₀) (hc : IsCentroaffineAt x p₀)
    (hmax : IsLocalMax (ℓ ∘ x) p₀) (hpos : 0 < ℓ (x p₀))
    (hnd : ∀ v : V, (∀ w : V, metric x p₀ v w = 0) → v = 0) :
    ∀ v : V, v ≠ 0 → 0 < metric x p₀ v v :=
  fun _ hv ↦ posDef_of_posSemidef_of_nondegenerate (metric_symm hx)
    (metric_posSemidef_at_supportMax hx hc hmax hpos).2 hnd hv

private theorem continuousAt_metric_of_contDiffAt {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : V → E} {p : V} (hx : ContDiffAt ℝ 2 x p) (hc : IsCentroaffineAt x p) :
    ContinuousAt (metric x) p := by
  let S : V → (V × ℝ) →L[ℝ] E :=
    fun q ↦ (fderiv ℝ x q).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x q))
  have hS_c1 : ContDiffAt ℝ 1 S p := by
    have hpos : ContDiffAt ℝ 1 (posNormal x) p :=
      (funext (posNormal_apply x) : posNormal x = fun q ↦ -x q) ▸ (hx.of_le (by norm_num)).neg
    have hsmul := (ContinuousLinearMap.smulRightL ℝ ℝ E
      (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp p hpos
    have heq : S = fun q ↦ (ContinuousLinearMap.coprodEquivL ℝ :
        ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E))
          (fderiv ℝ x q, (ContinuousLinearMap.id ℝ ℝ).smulRight (posNormal x q)) :=
      funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    exact heq ▸ (ContinuousLinearMap.coprodEquivL ℝ :
      ((V →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((V × ℝ) →L[ℝ] E)).contDiff.contDiffAt.comp p
        ((hx.fderiv_right (m := 1) (by norm_num)).prodMk hsmul)
  let invCLM : E →L[ℝ] V × ℝ :=
    (TauCeti.tangentialProj x (posNormal x) p).prod (TauCeti.conormalForm x (posNormal x) p)
  have hcn : TauCeti.conormalForm x (posNormal x) p (x p) = -1 := by
    have hn := TauCeti.IsTransversalAt.conormalForm_normal hc
    rw [posNormal_apply, map_neg] at hn; linarith
  let L₀ : (V × ℝ) ≃L[ℝ] E :=
    { S p with
      invFun := invCLM
      left_inv := fun ⟨v, c⟩ ↦ by
        ext
        · simp [S, invCLM, TauCeti.IsTransversalAt.tangentialProj_fderiv hc, hc.tangentialProj_self]
        · simp [S, invCLM, TauCeti.IsTransversalAt.conormalForm_fderiv hc, hcn]
      right_inv := fun z ↦ by
        simpa [S, invCLM] using
          TauCeti.IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul hc z
      continuous_toFun := (S p).continuous
      continuous_invFun := invCLM.continuous }
  have hS_inv : ∀ᶠ q in 𝓝 p, (S q).IsInvertible :=
    eventually_isInvertible_of_continuousAt hS_c1.continuousAt L₀
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hν_cont : ContinuousAt (TauCeti.conormalForm x (posNormal x)) p := by
    have hcomp := (ContinuousLinearMap.compL ℝ E (V × ℝ) ℝ
      (ContinuousLinearMap.snd ℝ V ℝ)).continuous.continuousAt.comp
        (hS_c1.clm_inverse (⟨L₀, rfl⟩ : (S p).IsInvertible)).continuousAt
    refine hcomp.congr (hS_inv.mono fun q hq ↦ ContinuousLinearMap.ext fun z ↦ ?_)
    exact (TauCeti.IsTransversalAt.conormalForm_eq_of_decomp
      (isCentroaffineAt_of_isInvertible_splitting hq) (hq.self_apply_inverse z)).symm
  have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ x)) p :=
    ((hx.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have heq : metric x = fun q ↦
      (ContinuousLinearMap.compL ℝ V E ℝ (TauCeti.conormalForm x (posNormal x) q)).comp
        (fderiv ℝ (fderiv ℝ x) q) := by
    ext q v w; rw [metric_apply, TauCeti.affineFundamentalForm_apply]; rfl
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ V E ℝ).continuous.continuousAt.comp hν_cont).clm_comp hD2_cont

private theorem metric_comp_diffeo {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ : V → E} {φ : V → V} {y₁ : V}
    (hx₂ : ContDiffAt ℝ 2 x₂ (φ y₁)) (hφ : ContDiffAt ℝ 2 φ y₁)
    (hφ_inv : (fderiv ℝ φ y₁).IsInvertible)
    (heq : x₁ =ᶠ[𝓝 y₁] x₂ ∘ φ) (hc₂ : IsCentroaffineAt x₂ (φ y₁)) (v w : V) :
    metric x₁ y₁ v w = metric x₂ (φ y₁) (fderiv ℝ φ y₁ v) (fderiv ℝ φ y₁ w) := by
  obtain ⟨e, he⟩ := hφ_inv
  have hDx₁ : fderiv ℝ x₁ y₁ = (fderiv ℝ x₂ (φ y₁)).comp (fderiv ℝ φ y₁) := by
    rw [heq.fderiv_eq]
    exact fderiv_comp y₁ (hx₂.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))
  have hx₁_eq : x₁ y₁ = x₂ (φ y₁) := heq.self_of_nhds
  have hrange : LinearMap.range (fderiv ℝ x₁ y₁ : V →ₗ[ℝ] E) =
      LinearMap.range (fderiv ℝ x₂ (φ y₁) : V →ₗ[ℝ] E) := by
    ext z; constructor
    · rintro ⟨u, hu⟩; exact ⟨fderiv ℝ φ y₁ u, by simpa [hDx₁] using hu⟩
    · rintro ⟨u, hu⟩; refine ⟨e.symm u, ?_⟩
      change fderiv ℝ x₁ y₁ (e.symm u) = z
      rw [hDx₁, ContinuousLinearMap.comp_apply, ← he]; simpa using hu
  have hc₁ : IsCentroaffineAt x₁ y₁ := by
    rw [isCentroaffineAt_iff, TauCeti.isTransversalAt_iff]
    refine ⟨by rw [hDx₁, ← he]; exact hc₂.injective_fderiv.comp e.injective,
      by simpa [posNormal_apply, hx₁_eq] using hc₂.ne_zero,
      by rw [hrange]; simpa [posNormal_apply, hx₁_eq] using hc₂.isCompl⟩
  have hν_eq : TauCeti.conormalForm x₁ (posNormal x₁) y₁ =
      TauCeti.conormalForm x₂ (posNormal x₂) (φ y₁) := by
    ext z
    have hdecomp₁ : fderiv ℝ x₁ y₁ (e.symm (TauCeti.tangentialProj x₂ (posNormal x₂) (φ y₁) z)) +
        TauCeti.conormalForm x₂ (posNormal x₂) (φ y₁) z • posNormal x₁ y₁ = z := by
      rw [hDx₁, ContinuousLinearMap.comp_apply, ← he, posNormal_apply, hx₁_eq]
      simpa [posNormal_apply] using
        TauCeti.IsTransversalAt.fderiv_tangentialProj_add_conormalForm_smul hc₂ z
    exact TauCeti.IsTransversalAt.conormalForm_eq_of_decomp hc₁ hdecomp₁
  have hD2 : fderiv ℝ (fderiv ℝ x₁) y₁ v w =
      fderiv ℝ (fderiv ℝ x₂) (φ y₁) (fderiv ℝ φ y₁ v) (fderiv ℝ φ y₁ w) +
        fderiv ℝ x₂ (φ y₁) (fderiv ℝ (fderiv ℝ φ) y₁ v w) := by
    rw [heq.fderiv.fderiv_eq]; exact TauCeti.fderiv_fderiv_comp_apply hx₂ hφ v w
  rw [metric_apply, TauCeti.affineFundamentalForm_apply, hν_eq, hD2, map_add,
    TauCeti.IsTransversalAt.conormalForm_fderiv hc₂, add_zero,
    metric_apply, TauCeti.affineFundamentalForm_apply]

/-- **Compact connected centroaffine positive definiteness**: for a `C²` centroaffine immersion
`x : M → E` of a compact connected boundaryless `C²` manifold `M` with nondegenerate centroaffine
metric everywhere, the centroaffine metric in every chart is strictly positive definite. -/
theorem metric_posDef_of_compact_connected_centroaffine
    {V H M E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : M → E} (hx : ContMDiff I 𝓘(ℝ, E) 2 x)
    (hca : ∀ p : M, IsCentroaffineAt (x ∘ (extChartAt I p).symm) (extChartAt I p p))
    (hnd : ∀ p : M, ∀ v : V,
      (∀ w : V, metric (x ∘ (extChartAt I p).symm) (extChartAt I p p) v w = 0) → v = 0) :
    ∀ p : M, ∀ v : V, v ≠ 0 →
      0 < metric (x ∘ (extChartAt I p).symm) (extChartAt I p p) v v := by
  obtain ⟨p₁⟩ := (inferInstance : Nonempty M)
  have hxp₁_ne : x p₁ ≠ 0 := by
    simpa [Function.comp_apply, PartialEquiv.left_inv _ (mem_extChartAt_source p₁)] using
      (hca p₁).ne_zero
  obtain ⟨ℓ, -, hℓp₁⟩ := exists_dual_vector ℝ (x p₁) (norm_ne_zero_iff.mpr hxp₁_ne)
  obtain ⟨p₀, -, hp₀_max⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (ℓ.continuous.comp hx.continuous).continuousOn
  have hℓp₀_pos : 0 < ℓ (x p₀) := by
    have h1 : 0 < ℓ (x p₁) := by rw [hℓp₁]; exact norm_pos_iff.mpr hxp₁_ne
    exact lt_of_lt_of_le h1 (hp₀_max (mem_univ p₁))
  have hp₀_posDef : ∀ v : V, v ≠ 0 →
      0 < metric (x ∘ (extChartAt I p₀).symm) (extChartAt I p₀ p₀) v v := by
    have hmax_chart : IsLocalMax (ℓ ∘ (x ∘ (extChartAt I p₀).symm)) (extChartAt I p₀ p₀) :=
      Eventually.of_forall fun y ↦ by
        change ℓ (x ((extChartAt I p₀).symm y)) ≤
          ℓ (x ((extChartAt I p₀).symm (extChartAt I p₀ p₀)))
        rw [(extChartAt I p₀).left_inv (mem_extChartAt_source p₀)]; exact hp₀_max (mem_univ _)
    exact metric_posDef_at_supportMax (hx p₀).contDiffAt_comp_extChartAt_symm (hca p₀) hmax_chart
      (by simpa [Function.comp_apply, (extChartAt I p₀).left_inv (mem_extChartAt_source p₀)]
        using hℓp₀_pos) (hnd p₀)
  let S : Set M :=
    {p | ∀ v : V, v ≠ 0 → 0 < metric (x ∘ (extChartAt I p).symm) (extChartAt I p p) v v}
  have hchart_equiv : ∀ p : M, ∀ᶠ q in 𝓝 p,
      q ∈ S ↔ ∀ v : V, v ≠ 0 →
        0 < metric (x ∘ (extChartAt I p).symm) (extChartAt I p q) v v := by
    intro p
    filter_upwards [extChartAt_source_mem_nhds (I := I) p] with q hq
    let φ : V → V := extChartAt I q ∘ (extChartAt I p).symm
    let ψ : V → V := extChartAt I p ∘ (extChartAt I q).symm
    have hy₁_int : extChartAt I p q ∈ interior (extChartAt I p).target := by
      rw [(isOpen_extChartAt_target p).interior_eq]; exact (extChartAt I p).map_source hq
    have hy₂_int : extChartAt I q q ∈ interior (extChartAt I q).target := by
      rw [(isOpen_extChartAt_target q).interior_eq]; exact mem_extChartAt_target q
    have hφ_eq : φ (extChartAt I p q) = extChartAt I q q := by
      change extChartAt I q ((extChartAt I p).symm (extChartAt I p q)) = extChartAt I q q
      rw [(extChartAt I p).left_inv hq]
    have hψ_eq : ψ (extChartAt I q q) = extChartAt I p q := by
      change extChartAt I p ((extChartAt I q).symm (extChartAt I q q)) = extChartAt I p q
      rw [(extChartAt I q).left_inv (mem_extChartAt_source q)]
    have hφ_c2 : ContDiffAt ℝ 2 φ (extChartAt I p q) := by
      have hsrc : id ((extChartAt I p).symm (extChartAt I p q)) ∈ (extChartAt I q).source := by
        rw [id_eq, (extChartAt I p).left_inv hq]; exact mem_extChartAt_source q
      simpa [φ] using (contMDiffAt_id (I := I) (n := 2)).contDiffAt_extChartAt_comp_extChartAt_symm
        hy₁_int hsrc
    have hψ_c2 : ContDiffAt ℝ 2 ψ (extChartAt I q q) := by
      have hsrc : id ((extChartAt I q).symm (extChartAt I q q)) ∈ (extChartAt I p).source := by
        rw [id_eq, (extChartAt I q).left_inv (mem_extChartAt_source q)]; exact hq
      simpa [ψ] using (contMDiffAt_id (I := I) (n := 2)).contDiffAt_extChartAt_comp_extChartAt_symm
        hy₂_int hsrc
    have hmem_p : (extChartAt I p).target ∈ 𝓝 (extChartAt I p q) :=
      (isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hq)
    have hmem_pq : ((extChartAt I p).symm ⁻¹' (extChartAt I q).source) ∈ 𝓝 (extChartAt I p q) :=
      ((continuousOn_extChartAt_symm p).continuousAt hmem_p).preimage_mem_nhds
        (by rw [(extChartAt I p).left_inv hq]; exact extChartAt_source_mem_nhds q)
    have hψφ : ψ ∘ φ =ᶠ[𝓝 (extChartAt I p q)] id := by
      filter_upwards [hmem_p, hmem_pq] with y hy1 hy2
      change extChartAt I p ((extChartAt I q).symm (extChartAt I q ((extChartAt I p).symm y))) = y
      rw [(extChartAt I q).left_inv hy2, (extChartAt I p).right_inv hy1]
    have hφψ : φ ∘ ψ =ᶠ[𝓝 (extChartAt I q q)] id := by
      have hmem_q : (extChartAt I q).target ∈ 𝓝 (extChartAt I q q) :=
        (isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)
      have hmem_qp := ((continuousOn_extChartAt_symm q).continuousAt hmem_q).preimage_mem_nhds
        (by rw [(extChartAt I q).left_inv (mem_extChartAt_source q)]
            exact (isOpen_extChartAt_source p).mem_nhds hq)
      filter_upwards [hmem_q, hmem_qp] with y hy1 hy2
      change extChartAt I q ((extChartAt I p).symm (extChartAt I p ((extChartAt I q).symm y))) = y
      rw [(extChartAt I p).left_inv hy2, (extChartAt I q).right_inv hy1]
    have hL : (fderiv ℝ ψ (extChartAt I q q)).comp (fderiv ℝ φ (extChartAt I p q)) =
        ContinuousLinearMap.id ℝ V := by
      rw [← hφ_eq, ← fderiv_comp (extChartAt I p q)
        (hφ_eq ▸ hψ_c2.differentiableAt (by norm_num)) (hφ_c2.differentiableAt (by norm_num)),
        hψφ.fderiv_eq, fderiv_id]
    have hR : (fderiv ℝ φ (extChartAt I p q)).comp (fderiv ℝ ψ (extChartAt I q q)) =
        ContinuousLinearMap.id ℝ V := by
      rw [← hψ_eq, ← fderiv_comp (extChartAt I q q)
        (hψ_eq ▸ hφ_c2.differentiableAt (by norm_num)) (hψ_c2.differentiableAt (by norm_num)),
        hφψ.fderiv_eq, fderiv_id]
    let e : V ≃L[ℝ] V :=
      { fderiv ℝ φ (extChartAt I p q) with
        invFun := fderiv ℝ ψ (extChartAt I q q)
        left_inv := fun v ↦ congrArg (fun L : V →L[ℝ] V ↦ L v) hL
        right_inv := fun v ↦ congrArg (fun L : V →L[ℝ] V ↦ L v) hR
        continuous_toFun := (fderiv ℝ φ (extChartAt I p q)).continuous
        continuous_invFun := (fderiv ℝ ψ (extChartAt I q q)).continuous }
    have hxp_eq : (x ∘ (extChartAt I p).symm) =ᶠ[𝓝 (extChartAt I p q)]
        (x ∘ (extChartAt I q).symm) ∘ φ := by
      filter_upwards [hmem_pq] with y hy
      change x ((extChartAt I p).symm y) =
        x ((extChartAt I q).symm (extChartAt I q ((extChartAt I p).symm y)))
      rw [(extChartAt I q).left_inv hy]
    have hmet : ∀ v w, metric (x ∘ (extChartAt I p).symm) (extChartAt I p q) v w =
        metric (x ∘ (extChartAt I q).symm) (extChartAt I q q) (e v) (e w) := fun v w ↦ by
      have hm := metric_comp_diffeo (hφ_eq ▸ (hx q).contDiffAt_comp_extChartAt_symm)
        hφ_c2 ⟨e, rfl⟩ hxp_eq (hφ_eq ▸ hca q) v w
      rw [hφ_eq] at hm; exact hm
    constructor
    · intro hqS v hv
      rw [hmet v v]; exact hqS (e v) (fun h0 ↦ hv (e.injective (h0.trans (map_zero e).symm)))
    · intro hpos v hv
      have h1 := hpos (e.symm v) (fun h0 ↦ hv (e.symm.injective (h0.trans (map_zero e.symm).symm)))
      rwa [hmet, e.apply_symm_apply] at h1
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hmet_cont :
        ContinuousAt (fun q ↦ metric (x ∘ (extChartAt I p).symm) (extChartAt I p q)) p :=
      (continuousAt_metric_of_contDiffAt (hx p).contDiffAt_comp_extChartAt_symm (hca p)).comp
        (continuousAt_extChartAt p)
    filter_upwards [hchart_equiv p, eventually_posDef_of_continuousAt hmet_cont hp] with q hiff hq
    exact hiff.mpr hq
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro p hp v hv
    refine posDef_of_posSemidef_of_nondegenerate
      (metric_symm (hx p).contDiffAt_comp_extChartAt_symm) (fun w ↦ ?_) (hnd p) hv
    by_contra hlt
    rw [not_le] at hlt
    have hmet_cont : ContinuousAt
        (fun q ↦ metric (x ∘ (extChartAt I p).symm) (extChartAt I p q) w w) p :=
      (((continuousAt_metric_of_contDiffAt (hx p).contDiffAt_comp_extChartAt_symm (hca p)).comp
        (continuousAt_extChartAt p)).clm_apply continuousAt_const).clm_apply continuousAt_const
    have hmem : {q : M | q ∈ S → False} ∈ 𝓝 p := by
      filter_upwards [hchart_equiv p, hmet_cont.eventually (gt_mem_nhds hlt)] with q hiff hneg hqS
      by_cases hw : w = 0
      · simp [hw] at hneg
      · exact not_lt_of_gt (hiff.mp hqS w hw) hneg
    obtain ⟨q, hq_notS, hqS⟩ := mem_closure_iff_nhds.mp hp _ hmem
    exact hq_notS hqS
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨p₀, hp₀_posDef⟩
  intro p v hv
  exact (hS_univ.symm ▸ mem_univ p : p ∈ S) v hv

/-- **Separation witness (compactness is essential)**: the non-compact saddle graph
`(u₀, u₁) ↦ (u₀, u₁, 1 + u₀² - u₁²)` on `Metric.ball 0 1 ⊆ ℝ²` is `C²` and centroaffine on the
unit ball, with nondegenerate yet indefinite centroaffine metric at `0`. -/
theorem exists_noncompact_indefinite_centroaffine :
    ∃ x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 2 x ∧
      IsCentroaffineOn x (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ v, (∀ w, metric x 0 v w = 0) → v = 0) ∧
      ∃ v₁ v₂, metric x 0 v₁ v₁ < 0 ∧ 0 < metric x 0 v₂ v₂ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e0 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 (0 : Fin 3) 1
  let e1 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 (1 : Fin 3) 1
  let e2 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 (2 : Fin 3) 1
  let x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ p0 u • e0 + p1 u • e1 + (1 + p0 u ^ 2 - p1 u ^ 2) • e2
  have hx_c2 : ContDiff ℝ 2 x :=
    ((p0.contDiff.smul contDiff_const).add (p1.contDiff.smul contDiff_const)).add
      (((contDiff_const.add (p0.contDiff.pow 2)).sub (p1.contDiff.pow 2)).smul contDiff_const)
  have hDx : ∀ u, HasFDerivAt x
      (p0.smulRight e0 + p1.smulRight e1 +
        ((2 * p0 u) • p0 - (2 * p1 u) • p1).smulRight e2) u := fun u ↦ by
    have h0sq : HasFDerivAt (fun y ↦ p0 y ^ 2) ((2 * p0 u) • p0) u := by
      simpa [pow_one, nsmul_eq_mul, Nat.cast_ofNat] using (p0.hasFDerivAt (x := u)).pow 2
    have h1sq : HasFDerivAt (fun y ↦ p1 y ^ 2) ((2 * p1 u) • p1) u := by
      simpa [pow_one, nsmul_eq_mul, Nat.cast_ofNat] using (p1.hasFDerivAt (x := u)).pow 2
    have hq : HasFDerivAt (fun y ↦ 1 + p0 y ^ 2 - p1 y ^ 2)
        ((2 * p0 u) • p0 - (2 * p1 u) • p1) u := by
      simpa using ((hasFDerivAt_const (1 : ℝ) u).fun_add h0sq).fun_sub h1sq
    exact ((p0.hasFDerivAt.smul_const e0).fun_add (p1.hasFDerivAt.smul_const e1)).fun_add
      (hq.smul_const e2)
  have hca_on : IsCentroaffineOn x (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    intro u hu
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by simp [finrank_euclideanSpace]
    rw [isCentroaffineAt_iff, TauCeti.isTransversalAt_iff_of_finrank_eq_add_one hdim,
      (hDx u).fderiv]
    refine ⟨fun v w hvw ↦ ?_, ?_⟩
    · ext k; fin_cases k
      · simpa [e0, e1, e2, p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hvw
      · simpa [e0, e1, e2, p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hvw
    · rintro ⟨v, hv⟩
      have h0 : v 0 = -u 0 := by
        simpa [x, e0, e1, e2, p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hv
      have h1 : v 1 = -u 1 := by
        simpa [x, e0, e1, e2, p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hv
      have h2 : 2 * u 0 * v 0 - 2 * u 1 * v 1 = -(1 + u 0 ^ 2 - u 1 ^ 2) := by
        simpa [x, e0, e1, e2, p0, p1] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hv
      have hnorm : u 0 ^ 2 + u 1 ^ 2 < 1 := by
        have hlt : ‖u‖ < 1 := by simpa using hu
        have hsq : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
        rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs] at hsq
      rw [h0, h1] at h2; nlinarith
  have hconormal0 : ∀ z : EuclideanSpace ℝ (Fin 3), conormal x 0 z = z 2 := fun z ↦ by
    have hz := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2)
      ((hca_on 0 (Metric.mem_ball_self zero_lt_one)).fderiv_tangentialProj_add_conormal_smul z)
    rw [(hDx 0).fderiv] at hz; simpa [x, e0, e1, e2, p0, p1] using hz
  have hD2_0 : ∀ v w, fderiv ℝ (fderiv ℝ x) 0 v w = (2 * (p0 v * p0 w - p1 v * p1 w)) • e2 := by
    have hfeq : fderiv ℝ x = fun u ↦
        p0.smulRight e0 + p1.smulRight e1 +
          ((2 * p0 u) • p0 - (2 * p1 u) • p1).smulRight e2 := funext fun u ↦ (hDx u).fderiv
    intro v w
    have hfw : (fun u ↦ fderiv ℝ x u w) = fun u ↦
        p0 w • e0 + p1 w • e1 + (2 * p0 u * p0 w - 2 * p1 u * p1 w) • e2 := by
      funext u; rw [hfeq]; simp [sub_smul]
    have hderiv : HasFDerivAt (fun u ↦ fderiv ℝ x u w)
        (((2 * p0 w) • p0 - (2 * p1 w) • p1).smulRight e2) 0 := by
      rw [hfw]
      have hlin : HasFDerivAt (fun u ↦ 2 * p0 u * p0 w - 2 * p1 u * p1 w)
          ((2 * p0 w) • p0 - (2 * p1 w) • p1) 0 := by
        convert ((p0.hasFDerivAt (x := 0)).const_mul (2 * p0 w)).fun_sub
          ((p1.hasFDerivAt (x := 0)).const_mul (2 * p1 w)) using 1
        funext u; ring
      simpa using (hasFDerivAt_const (p0 w • e0 + p1 w • e1) 0).fun_add (hlin.smul_const e2)
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L v)
      ((hx_c2.contDiffAt.hasFDerivAt_fderiv_apply le_rfl w).unique hderiv)
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
      sub_apply, smul_apply, smul_eq_mul] at hval
    rw [hval]; congr 1; ring
  have hmet0 : ∀ v w, metric x 0 v w = -2 * (v 0 * w 0 - v 1 * w 1) := fun v w ↦ by
    rw [metric_apply, TauCeti.affineFundamentalForm_apply,
      show TauCeti.conormalForm x (posNormal x) 0 (fderiv ℝ (fderiv ℝ x) 0 v w) =
        -conormal x 0 (fderiv ℝ (fderiv ℝ x) 0 v w) by rw [conormal_apply, neg_neg],
      hconormal0, hD2_0]
    simp [e2, p0, p1]
  refine ⟨x, hx_c2, hca_on, fun v hv ↦ ?_,
    PiLp.single 2 (0 : Fin 2) 1, PiLp.single 2 (1 : Fin 2) 1, ?_, ?_⟩
  · ext k; fin_cases k
    · have h0 := hv (PiLp.single 2 (0 : Fin 2) 1)
      have h0' : -2 * (v 0 * 1 - v 1 * 0) = 0 := by simpa [hmet0] using h0
      change v 0 = 0; linarith
    · have h1 := hv (PiLp.single 2 (1 : Fin 2) 1)
      have h1' : -2 * (v 0 * 0 - v 1 * 1) = 0 := by simpa [hmet0] using h1
      change v 1 = 0; linarith
  · rw [hmet0]; simp
  · rw [hmet0]; simp

end CompactPosDef

/-! ### Section 3: Polar diffeomorphism and strong convexity of the radial gauge -/

section PolarStrongConvexity

section PolarDef

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Polar scaling map** `(t, p) ↦ t • x p` associated with a hypersurface immersion `x : V → E`.
-/
def polarMap (x : V → E) (tp : ℝ × V) : E :=
  tp.1 • x tp.2

theorem polarMap_def (x : V → E) : polarMap x = fun tp ↦ tp.1 • x tp.2 := rfl

@[simp, grind =]
theorem polarMap_apply (x : V → E) (t : ℝ) (p : V) : polarMap x (t, p) = t • x p := rfl

end PolarDef

section PolarFDeriv

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative of `polarMap x` at `(t, p)`. -/
theorem hasFDerivAt_polarMap {x : V → E} {p : V} (hx : DifferentiableAt ℝ x p) (t : ℝ) :
    HasFDerivAt (polarMap x)
      ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (x p) +
        t • (fderiv ℝ x p).comp (ContinuousLinearMap.snd ℝ ℝ V)) (t, p) := by
  have h1 : HasFDerivAt (fun tp : ℝ × V ↦ tp.1) (ContinuousLinearMap.fst ℝ ℝ V) (t, p) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun tp : ℝ × V ↦ x tp.2)
      ((fderiv ℝ x p).comp (ContinuousLinearMap.snd ℝ ℝ V)) (t, p) :=
    hx.hasFDerivAt.comp (t, p) hasFDerivAt_snd
  have hsmul : HasFDerivAt (fun tp : ℝ × V ↦ tp.1 • x tp.2)
      (t • (fderiv ℝ x p).comp (ContinuousLinearMap.snd ℝ ℝ V) +
        (ContinuousLinearMap.fst ℝ ℝ V).smulRight (x p)) (t, p) := h1.smul h2
  rw [add_comm] at hsmul
  exact hsmul

/-- Evaluation of `fderiv ℝ (polarMap x) (t, p)` on `(dt, v)`. -/
theorem fderiv_polarMap {x : V → E} {p : V} (hx : DifferentiableAt ℝ x p) (t dt : ℝ) (v : V) :
    fderiv ℝ (polarMap x) (t, p) (dt, v) = dt • x p + t • fderiv ℝ x p v := by
  rw [(hasFDerivAt_polarMap hx t).fderiv]; simp

end PolarFDeriv

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear equivalence `(ℝ × V) ≃L[ℝ] E` realizing `D(polarMap x)(t, p)` when `t ≠ 0`
and `x` is centroaffine at `p`. -/
def polarFDerivEquiv {x : V → E} {p : V} {t : ℝ}
    (hc : IsCentroaffineAt x p) (ht : t ≠ 0) : (ℝ × V) ≃L[ℝ] E :=
  let L : (ℝ × V) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ V).smulRight (x p) +
      t • (fderiv ℝ x p).comp (ContinuousLinearMap.snd ℝ ℝ V)
  let invCLM : E →L[ℝ] ℝ × V :=
    (conormal x p).prod (t⁻¹ • TauCeti.tangentialProj x (posNormal x) p)
  { L with
    invFun := invCLM
    left_inv := fun ⟨dt, v⟩ ↦ by
      have hL : L (dt, v) = dt • x p + t • fderiv ℝ x p v := by simp [L]
      change invCLM (L (dt, v)) = (dt, v)
      rw [hL]
      ext
      · change conormal x p (dt • x p + t • fderiv ℝ x p v) = dt
        rw [map_add, map_smul, map_smul, hc.conormal_apply_self, hc.conormal_apply_fderiv]; simp
      · change t⁻¹ • TauCeti.tangentialProj x (posNormal x) p (dt • x p + t • fderiv ℝ x p v) = v
        rw [map_add, map_smul, map_smul, hc.tangentialProj_self,
          TauCeti.IsTransversalAt.tangentialProj_fderiv hc, smul_zero, zero_add, inv_smul_smul₀ ht]
    right_inv := fun z ↦ by
      change L (conormal x p z, t⁻¹ • TauCeti.tangentialProj x (posNormal x) p z) = z
      have hL : L (conormal x p z, t⁻¹ • TauCeti.tangentialProj x (posNormal x) p z) =
          conormal x p z • x p +
            t • fderiv ℝ x p (t⁻¹ • TauCeti.tangentialProj x (posNormal x) p z) := by simp [L]
      rw [hL, map_smul, smul_inv_smul₀ ht, add_comm]
      exact hc.fderiv_tangentialProj_add_conormal_smul z
    continuous_toFun := L.continuous
    continuous_invFun := invCLM.continuous }

@[simp, grind =]
theorem polarFDerivEquiv_apply {x : V → E} {p : V} {t : ℝ}
    (hc : IsCentroaffineAt x p) (ht : t ≠ 0) (dt : ℝ) (v : V) :
    polarFDerivEquiv hc ht (dt, v) = dt • x p + t • fderiv ℝ x p v := by
  simp [polarFDerivEquiv]

@[simp, grind =]
theorem polarFDerivEquiv_symm_apply {x : V → E} {p : V} {t : ℝ}
    (hc : IsCentroaffineAt x p) (ht : t ≠ 0) (z : E) :
    (polarFDerivEquiv hc ht).symm z =
      (conormal x p z, t⁻¹ • TauCeti.tangentialProj x (posNormal x) p z) := rfl

/-- At a differentiable centroaffine point `p` and any `t ≠ 0`, `D(polarMap x)(t, p)` is
invertible. -/
theorem isInvertible_fderiv_polarMap {x : V → E} {p : V} {t : ℝ}
    (hx : DifferentiableAt ℝ x p) (hc : IsCentroaffineAt x p) (ht : t ≠ 0) :
    (fderiv ℝ (polarMap x) (t, p)).IsInvertible :=
  ⟨polarFDerivEquiv hc ht, (hasFDerivAt_polarMap hx t).fderiv.symm⟩

/-- **Polar inverse-function smoothness**: if `x` is `C^n` (`n ≠ 0`) and centroaffine at `p₀`,
`t₀ ≠ 0`, and `F (t • x q) = t` for `(t, q)` near `(t₀, p₀)`, then `F` is `C^n` at `t₀ • x p₀`. -/
theorem contDiffAt_of_eventually_polar {n : WithTop ℕ∞} {x : V → E} {F : E → ℝ} {p₀ : V} {t₀ : ℝ}
    (hn : n ≠ 0) (hx : ContDiffAt ℝ n x p₀) (hc : IsCentroaffineAt x p₀) (ht₀ : t₀ ≠ 0)
    (hF : ∀ᶠ tp : ℝ × V in 𝓝 (t₀, p₀), F (tp.1 • x tp.2) = tp.1) :
    ContDiffAt ℝ n F (t₀ • x p₀) := by
  have hpol : ContDiffAt ℝ n (polarMap x) (t₀, p₀) :=
    contDiffAt_fst.smul (hx.comp (t₀, p₀) contDiffAt_snd)
  have hderiv : HasFDerivAt (polarMap x) (polarFDerivEquiv hc ht₀ : (ℝ × V) →L[ℝ] E) (t₀, p₀) :=
    hasFDerivAt_polarMap (hx.differentiableAt hn) t₀
  let g : E → ℝ × V := hpol.localInverse hderiv hn
  have hg_c : ContDiffAt ℝ n g (t₀ • x p₀) := hpol.to_localInverse hderiv hn
  have hg_val : g (t₀ • x p₀) = (t₀, p₀) := hpol.localInverse_apply_image hderiv hn
  have hright : ∀ᶠ y in 𝓝 (t₀ • x p₀), polarMap x (g y) = y :=
    (hpol.hasStrictFDerivAt hderiv hn).eventually_right_inverse
  have hg_near : ∀ᶠ y in 𝓝 (t₀ • x p₀), F (polarMap x (g y)) = (g y).1 :=
    (hg_c.continuousAt.tendsto.mono_right (by rw [hg_val])).eventually hF
  have hFeq : F =ᶠ[𝓝 (t₀ • x p₀)] fun y ↦ (g y).1 := by
    filter_upwards [hright, hg_near] with y hy1 hy2
    simpa only [hy1] using hy2
  exact (contDiffAt_fst.comp (t₀ • x p₀) hg_c).congr_of_eventuallyEq hFeq

/-- **Gauge smoothness on positive rays**: if `x` is `C^n` (`n ≠ 0`) and centroaffine at `p₀`,
`t₀ > 0`, and `F : E → ℝ` is positively `1`-homogeneous on `E \ {0}` and equals `1` on `x` near
`p₀`, then `F` is `C^n` at `t₀ • x p₀`. -/
theorem contDiffAt_of_polar_eq_one {n : WithTop ℕ∞} {x : V → E} {F : E → ℝ} {p₀ : V} {t₀ : ℝ}
    (hn : n ≠ 0) (hx : ContDiffAt ℝ n x p₀) (hc : IsCentroaffineAt x p₀) (ht₀ : 0 < t₀)
    (hF_hom : ∀ r : ℝ, 0 < r → ∀ y : E, y ≠ 0 → F (r • y) = r * F y)
    (hF_one : ∀ᶠ q in 𝓝 p₀, F (x q) = 1) :
    ContDiffAt ℝ n F (t₀ • x p₀) := by
  have hx_ne : ∀ᶠ q in 𝓝 p₀, x q ≠ 0 := hx.continuousAt.eventually_ne hc.ne_zero
  have hF : ∀ᶠ tp : ℝ × V in 𝓝 (t₀, p₀), F (tp.1 • x tp.2) = tp.1 := by
    filter_upwards [(continuousAt_fst.eventually (lt_mem_nhds ht₀)),
      continuousAt_snd.eventually (hF_one.and hx_ne)] with tp ht ⟨h1, hne⟩
    rw [hF_hom tp.1 ht (x tp.2) hne, h1, mul_one]
  exact contDiffAt_of_eventually_polar hn hx hc ht₀.ne' hF

/-- **First derivative of `(1 / 2) * F^2` on the unit level hypersurface**: when `F (t • x q) = t`
near `(1, p)`, `D(fun y ↦ (1 / 2) * F y ^ 2)(x p) = conormal x p`. -/
theorem fderiv_halfSq_of_eventually_polar {x : V → E} {F : E → ℝ} {p : V}
    (hx : ContDiffAt ℝ 2 x p) (hc : IsCentroaffineAt x p)
    (hF : ∀ᶠ tp : ℝ × V in 𝓝 ((1 : ℝ), p), F (tp.1 • x tp.2) = tp.1) :
    fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * F y ^ 2) (x p) = conormal x p := by
  have hFc : ContDiffAt ℝ 2 F (x p) := by
    simpa using contDiffAt_of_eventually_polar (n := 2) (by norm_num) hx hc one_ne_zero hF
  have hg_c : ContDiffAt ℝ 2 (fun y ↦ (1 / 2 : ℝ) * F y ^ 2) (x p) :=
    contDiffAt_const.mul (hFc.pow 2)
  have hcomp_eq : ((fun y ↦ (1 / 2 : ℝ) * F y ^ 2) ∘ polarMap x) =ᶠ[𝓝 ((1 : ℝ), p)]
      fun tp : ℝ × V ↦ (1 / 2 : ℝ) * tp.1 ^ 2 :=
    hF.mono fun tp htp ↦ by simp [polarMap, htp]
  have hderiv_rhs : HasFDerivAt (fun tp : ℝ × V ↦ (1 / 2 : ℝ) * tp.1 ^ 2)
      (ContinuousLinearMap.fst ℝ ℝ V) ((1 : ℝ), p) := by
    have hsq : HasFDerivAt (fun tp : ℝ × V ↦ tp.1 ^ 2)
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ V) ((1 : ℝ), p) := by
      simpa [pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := V) (p := ((1 : ℝ), p))).pow 2
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    exact ContinuousLinearMap.ext fun ⟨dt, v⟩ ↦ by simp
  have hpol_d : DifferentiableAt ℝ (polarMap x) ((1 : ℝ), p) :=
    (hasFDerivAt_polarMap (hx.differentiableAt (by norm_num)) 1).differentiableAt
  have hDcomp : ∀ dt v,
      fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * F y ^ 2) (x p) (dt • x p + fderiv ℝ x p v) = dt := by
    intro dt v
    have h1 := congrArg (fun L : (ℝ × V) →L[ℝ] ℝ ↦ L (dt, v))
      (hcomp_eq.fderiv_eq.trans hderiv_rhs.fderiv)
    have h2 : fderiv ℝ ((fun y ↦ (1 / 2 : ℝ) * F y ^ 2) ∘ polarMap x) ((1 : ℝ), p) (dt, v) =
        fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * F y ^ 2) (x p) (dt • x p + fderiv ℝ x p v) := by
      rw [fderiv_comp ((1 : ℝ), p)
        (by simpa [polarMap] using hg_c.differentiableAt (by norm_num)) hpol_d,
        ContinuousLinearMap.comp_apply, fderiv_polarMap (hx.differentiableAt (by norm_num))]
      simp
    exact h2.symm.trans h1
  ext z
  have hz := congrArg (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * F y ^ 2) (x p))
    (hc.fderiv_tangentialProj_add_conormal_smul z)
  rw [add_comm] at hz; rw [← hz]
  exact hDcomp (conormal x p z) (TauCeti.tangentialProj x (posNormal x) p z)

/-- **Polar Hessian splitting**: under `F (t • x q) = t` near `(1, p)`, the Hessian of
`y ↦ (1 / 2) * F y ^ 2` at `x p` splits orthogonally into the radial square plus the centroaffine
metric:
`D²(y ↦ (1 / 2) * F y ^ 2)(x p)(dt₁ • x p + Dx p v₁, dt₂ • x p + Dx p v₂) = dt₁*dt₂ + h(v₁,v₂)`.
-/
theorem fderiv_fderiv_halfSq_polar {x : V → E} {F : E → ℝ} {p : V}
    (hx : ContDiffAt ℝ 2 x p) (hc : IsCentroaffineAt x p)
    (hF : ∀ᶠ tp : ℝ × V in 𝓝 ((1 : ℝ), p), F (tp.1 • x tp.2) = tp.1)
    (dt₁ dt₂ : ℝ) (v₁ v₂ : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * F y ^ 2)) (x p)
        (dt₁ • x p + fderiv ℝ x p v₁) (dt₂ • x p + fderiv ℝ x p v₂) =
      dt₁ * dt₂ + metric x p v₁ v₂ := by
  have hFc : ContDiffAt ℝ 2 F (x p) := by
    simpa using contDiffAt_of_eventually_polar (n := 2) (by norm_num) hx hc one_ne_zero hF
  have hg_c : ContDiffAt ℝ 2 (fun y ↦ (1 / 2 : ℝ) * F y ^ 2) (x p) :=
    contDiffAt_const.mul (hFc.pow 2)
  have hpol_c : ContDiffAt ℝ 2 (polarMap x) ((1 : ℝ), p) :=
    contDiffAt_fst.smul (hx.comp ((1 : ℝ), p) contDiffAt_snd)
  have hcomp_eq : ((fun y ↦ (1 / 2 : ℝ) * F y ^ 2) ∘ polarMap x) =ᶠ[𝓝 ((1 : ℝ), p)]
      fun tp : ℝ × V ↦ (1 / 2 : ℝ) * tp.1 ^ 2 :=
    hF.mono fun tp htp ↦ by simp [polarMap, htp]
  have hD2_rhs : fderiv ℝ (fderiv ℝ (fun tp : ℝ × V ↦ (1 / 2 : ℝ) * tp.1 ^ 2))
      ((1 : ℝ), p) (dt₁, v₁) (dt₂, v₂) = dt₁ * dt₂ := by
    have hD1 : fderiv ℝ (fun tp : ℝ × V ↦ (1 / 2 : ℝ) * tp.1 ^ 2) =
        fun tp ↦ tp.1 • ContinuousLinearMap.fst ℝ ℝ V := funext fun tp ↦ by
      have hsq : HasFDerivAt (fun s : ℝ × V ↦ s.1 ^ 2)
          ((2 * tp.1) • ContinuousLinearMap.fst ℝ ℝ V) tp := by
        simpa [pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := V) (p := tp)).pow 2
      have hhalf : HasFDerivAt (fun s : ℝ × V ↦ (1 / 2 : ℝ) * s.1 ^ 2)
          (tp.1 • ContinuousLinearMap.fst ℝ ℝ V) tp := by
        convert hsq.const_mul (1 / 2 : ℝ) using 1
        exact ContinuousLinearMap.ext fun ⟨dt, v⟩ ↦ by simp; ring
      exact hhalf.fderiv
    rw [hD1, (hasFDerivAt_fst.smul_const (ContinuousLinearMap.fst ℝ ℝ V)).fderiv]; simp
  have hD2_pol : fderiv ℝ (fderiv ℝ (polarMap x)) ((1 : ℝ), p) (dt₁, v₁) (dt₂, v₂) =
      dt₂ • fderiv ℝ x p v₁ + dt₁ • fderiv ℝ x p v₂ + fderiv ℝ (fderiv ℝ x) p v₁ v₂ := by
    have hx_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ x q :=
      ((hx.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hq ↦
        hq.differentiableAt one_ne_zero
    have hev : (fun tp : ℝ × V ↦ fderiv ℝ (polarMap x) tp (dt₂, v₂)) =ᶠ[𝓝 ((1 : ℝ), p)]
        fun tp : ℝ × V ↦ dt₂ • x tp.2 + tp.1 • fderiv ℝ x tp.2 v₂ := by
      filter_upwards [continuousAt_snd.eventually hx_ev] with tp htp
      exact fderiv_polarMap htp tp.1 dt₂ v₂
    have hsnd : HasFDerivAt (fun tp : ℝ × V ↦ tp.2) (ContinuousLinearMap.snd ℝ ℝ V) ((1 : ℝ), p) :=
      hasFDerivAt_snd
    have hA : HasFDerivAt (fun tp : ℝ × V ↦ dt₂ • x tp.2)
        (dt₂ • (fderiv ℝ x p).comp (ContinuousLinearMap.snd ℝ ℝ V)) ((1 : ℝ), p) :=
      ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp ((1 : ℝ), p) hsnd).const_smul dt₂
    have hB1 : HasFDerivAt (fun tp : ℝ × V ↦ tp.1) (ContinuousLinearMap.fst ℝ ℝ V) ((1 : ℝ), p) :=
      hasFDerivAt_fst
    have hB2 : HasFDerivAt (fun tp : ℝ × V ↦ fderiv ℝ x tp.2 v₂)
        (((fderiv ℝ (fderiv ℝ x) p).flip v₂).comp (ContinuousLinearMap.snd ℝ ℝ V))
        ((1 : ℝ), p) := by
      have hfst2 : HasFDerivAt (fun q : V ↦ fderiv ℝ x q v₂)
          ((fderiv ℝ (fderiv ℝ x) p).flip v₂) p := hx.hasFDerivAt_fderiv_apply le_rfl v₂
      exact hfst2.comp ((1 : ℝ), p) hsnd
    have hB : HasFDerivAt (fun tp : ℝ × V ↦ tp.1 • fderiv ℝ x tp.2 v₂)
        ((1 : ℝ) • (((fderiv ℝ (fderiv ℝ x) p).flip v₂).comp (ContinuousLinearMap.snd ℝ ℝ V)) +
          (ContinuousLinearMap.fst ℝ ℝ V).smulRight (fderiv ℝ x p v₂)) ((1 : ℝ), p) := hB1.smul hB2
    have hval := congrArg (fun L : (ℝ × V) →L[ℝ] E ↦ L (dt₁, v₁))
      ((hpol_c.hasFDerivAt_fderiv_apply le_rfl (dt₂, v₂)).unique
        ((hA.add hB).congr_of_eventuallyEq hev))
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, one_smul] at hval
    rw [hval]; abel
  have hchain := TauCeti.fderiv_fderiv_comp_apply
    (f := fun y ↦ (1 / 2 : ℝ) * F y ^ 2) (φ := polarMap x) (b := ((1 : ℝ), p))
    (by simpa [polarMap] using hg_c) hpol_c (dt₁, v₁) (dt₂, v₂)
  rw [hcomp_eq.fderiv.fderiv_eq, hD2_rhs] at hchain
  simp only [polarMap_apply, one_smul] at hchain
  rw [fderiv_polarMap (hx.differentiableAt (by norm_num)),
    fderiv_polarMap (hx.differentiableAt (by norm_num)),
    one_smul, one_smul, fderiv_halfSq_of_eventually_polar hx hc hF, hD2_pol] at hchain
  have hcon_d2 : conormal x p
      (dt₂ • fderiv ℝ x p v₁ + dt₁ • fderiv ℝ x p v₂ + fderiv ℝ (fderiv ℝ x) p v₁ v₂) =
      -metric x p v₁ v₂ := by
    rw [map_add, map_add, map_smul, map_smul, hc.conormal_apply_fderiv, hc.conormal_apply_fderiv,
      smul_zero, smul_zero, zero_add, zero_add, conormal_apply,
      ← TauCeti.affineFundamentalForm_apply, ← metric_apply]
  rw [hcon_d2] at hchain
  linarith

/-- **Strong convexity of the radial gauge from ellipticity of the centroaffine metric**: if
`metric x p` is strictly positive definite and `F (t • x q) = t` near `(1, p)`, then the Hessian
of `y ↦ (1 / 2) * F y ^ 2` at `x p` is strictly positive definite on all of `E`. -/
theorem posDef_fderiv_fderiv_halfSq_of_posDef_metric {x : V → E} {F : E → ℝ} {p : V}
    (hx : ContDiffAt ℝ 2 x p) (hc : IsCentroaffineAt x p)
    (hF : ∀ᶠ tp : ℝ × V in 𝓝 ((1 : ℝ), p), F (tp.1 • x tp.2) = tp.1)
    (hpos : ∀ v : V, v ≠ 0 → 0 < metric x p v v) :
    ∀ w : E, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * F y ^ 2)) (x p) w w := by
  intro w hw
  let dt : ℝ := conormal x p w
  let v : V := TauCeti.tangentialProj x (posNormal x) p w
  have hw_eq : dt • x p + fderiv ℝ x p v = w := by
    rw [add_comm]; exact hc.fderiv_tangentialProj_add_conormal_smul w
  rw [← hw_eq, fderiv_fderiv_halfSq_polar hx hc hF dt dt v v]
  by_cases hv : v = 0
  · have hdt : dt ≠ 0 := fun h0 ↦ hw (by rw [← hw_eq, h0, hv, zero_smul, map_zero, add_zero])
    rw [hv, map_zero, add_zero]
    exact mul_self_pos.mpr hdt
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg dt) (hpos v hv)

/-- **Positive witness for polar smoothness and Hessian positive definiteness**: for the Euclidean
unit upper hemisphere `hemisphereImm` at `0` and the Euclidean norm `y ↦ ‖y‖`, the norm is `C^∞`
at `hemisphereImm 0` and the Hessian of `y ↦ (1 / 2) * ‖y‖ ^ 2` is strictly positive definite on
`ℝ³`. -/
theorem polar_hemisphereImm_witness :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (hemisphereImm 0) ∧
    ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2))
        (hemisphereImm 0) w w := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hx_inf : ContDiffAt ℝ ∞ hemisphereImm 0 := by
    have heq : hemisphereImm = fun u ↦
        p0 u • PiLp.single 2 (0 : Fin 3) 1 + p1 u • PiLp.single 2 (1 : Fin 3) 1 +
          Real.sqrt (1 - p0 u ^ 2 - p1 u ^ 2) • PiLp.single 2 (2 : Fin 3) 1 := by
      funext u; ext k; fin_cases k <;> simp [p0, p1]
    have hinner : ContDiffAt ℝ ∞ (fun u ↦ 1 - p0 u ^ 2 - p1 u ^ 2) 0 :=
      (contDiffAt_const.sub (p0.contDiff.contDiffAt.pow 2)).sub (p1.contDiff.contDiffAt.pow 2)
    rw [heq]
    exact ((p0.contDiff.contDiffAt.smul contDiffAt_const).add
      (p1.contDiff.contDiffAt.smul contDiffAt_const)).add
      ((hinner.sqrt (by simp [p0, p1])).smul contDiffAt_const)
  have hca0 : IsCentroaffineAt hemisphereImm 0 :=
    isCentroaffineOn_hemisphereImm 0 (Metric.mem_ball_self zero_lt_one)
  have hnorm_one : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖hemisphereImm q‖ = 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with q hq
    have hsq : ‖hemisphereImm q‖ ^ 2 = 1 := by
      have hqsq : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q, show ‖q‖ < 1 by simpa using hq]
      have hpos : 0 ≤ 1 - q 0 ^ 2 - q 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs] at hqsq
        linarith
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [hemisphereImm_apply_zero, hemisphereImm_apply_one, hemisphereImm_apply_two,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hpos]
      ring
    nlinarith [norm_nonneg (hemisphereImm q)]
  have hhom : ∀ r : ℝ, 0 < r → ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → ‖r • y‖ = r * ‖y‖ :=
    fun r hr y _ ↦ by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hF_ev : ∀ᶠ tp : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 ((1 : ℝ), 0),
      ‖tp.1 • hemisphereImm tp.2‖ = tp.1 := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds zero_lt_one),
      continuousAt_snd.eventually hnorm_one] with tp ht h1
    rw [norm_smul, Real.norm_of_nonneg ht.le, h1, mul_one]
  have hsmooth : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) (hemisphereImm 0) := by
    simpa only [one_smul] using contDiffAt_of_polar_eq_one (n := ∞) (by simp) hx_inf hca0
      zero_lt_one hhom hnorm_one
  refine ⟨hsmooth, ?_⟩
  refine posDef_fderiv_fderiv_halfSq_of_posDef_metric (hx_inf.of_le (by simp)) hca0 hF_ev ?_
  intro v hv
  rw [metric_hemisphereImm (Metric.mem_ball_self zero_lt_one) v v, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    hv (hca0.injective_fderiv (h0.trans (map_zero _).symm)))

end PolarStrongConvexity

end TauCeti.Centroaffine

end
