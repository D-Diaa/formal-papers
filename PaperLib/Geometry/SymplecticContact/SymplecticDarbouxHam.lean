module

public import PaperLib.Geometry.Symplectic.ExactSymplectomorphism
public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.Defs
public import PaperLib.Geometry.SymplecticFloer.LagrangianFoundations
public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Symplectic.Flux.Trans
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Symplectic Moser Stability, Hamiltonian Subgroups, and Banyaga Flux Descent

This module develops global symplectic stability, the group and normality structure of Hamiltonian
diffeomorphisms, and the flux group and descended flux homomorphism under standard Lean axioms:

1. **Global Moser stability and two-dimensional area preservation**: Moser vector fields solving
   $\iota_{X_t} \sigma_t = -\beta_t$, completeness and flow diffeomorphisms pulling $\sigma_t$ back
   to $\sigma_s$ on compact manifolds, straight-line stability, and $\mathrm{vol}_{\sigma, 1} =
   \sigma$.
2. **Hamiltonian diffeomorphism subgroups and normality**: $\mathrm{Ham}(M, \sigma),
   \mathrm{Ham}_c(M, \sigma) \le \mathrm{Symp}(M, \sigma)$, equality $\mathrm{Ham}_c = \mathrm{Ham}$
   on compact manifolds, and normality in $\mathrm{Symp}(M, \sigma)$.
3. **Hamiltonian flux vanishing, the flux group $\Gamma_\sigma$, and descended flux**: exactness of
   Hamiltonian flux one-forms, $\mathrm{Symp}_{\mathrm{iso}}(M, \sigma)$, $\Gamma_\sigma \le
   H^1_{\mathrm{dR}}(M)$, $\widetilde{\mathrm{Flux}}_\sigma$ vanishing on $\mathrm{Ham}(M, \sigma)$,
   and non-Hamiltonian cylinder momentum shifts.

## Main declarations

- `TauCeti.SmoothTwoForm.volumeForm_one`, `Symplectic.moserVectorField`,
  `Symplectic.moserDiffeomorph`, `Symplectic.mpullback_moserDiffeomorph`,
  `Symplectic.exists_diffeotopy_mpullback_eq_of_sub_eq_mextDerivₗ`.
- `TauCeti.SmoothTwoForm.hamiltonianSubgroup`,
  `TauCeti.SmoothTwoForm.compactlySupportedHamiltonianSubgroup`,
  `TauCeti.SmoothTwoForm.instNormalComapHamiltonianSubgroup`,
  `TauCeti.SmoothTwoForm.instNormalComapCompactlySupportedHamiltonianSubgroup`.
- `TauCeti.Diffeotopy.IsSymplectic`, `TauCeti.SmoothTwoForm.symplecticIsotopySubgroup`,
  `TauCeti.SmoothTwoForm.fluxGroup`, `TauCeti.SmoothTwoForm.descendedFluxHom`,
  `TauCeti.SmoothTwoForm.hamiltonianDiffeotopy`, `TauCeti.SmoothTwoForm.flux_hamiltonianDiffeotopy`,
  `Symplectic.cylinderMomentumShift_notMem_hamiltonianSubgroup`.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. **120** (1965), 286–294.
* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Comment. Math. Helv. **53** (1978), 174–227.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

/-! ### 1. Global Moser Stability and 2D Area-Preserving Characterization -/

namespace TauCeti.SmoothTwoForm

section SurfaceVolumeForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The first normalized symplectic volume form $\mathrm{vol}_{\sigma, 1} = \frac{1}{1!}\,\sigma^1$
coincides with $\sigma$. -/
theorem volumeForm_one (σ : SmoothTwoForm I M) : volumeForm σ 1 = σ := by
  apply Subtype.ext; funext x; ext v
  rw [volumeForm_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  let φ : E [⋀^Fin 2]→L[ℝ] ℝ := σ.1 x
  let v' : Fin (2 * (0 + 1)) → E := v
  change (φ.wedgePow (0 + 1)) v' = φ v'
  rw [ContinuousAlternatingMap.wedgePow_succ, ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  simp only [ContinuousAlternatingMap.wedgePow_zero_apply, ContinuousLinearMap.mul_apply', one_mul]
  congr 1

/-- The stabilizer subgroup of $\sigma$ equals that of $\mathrm{vol}_{\sigma, 1}$. -/
theorem diffeomorphStabilizer_volumeForm_one (σ : SmoothTwoForm I M) :
    SmoothForm.diffeomorphStabilizer (volumeForm σ 1) = SmoothForm.diffeomorphStabilizer σ := by
  rw [volumeForm_one]

/-- A smooth self-diffeomorphism preserves $\sigma$ iff it preserves $\mathrm{vol}_{\sigma, 1}$. -/
theorem mem_diffeomorphStabilizer_iff_volumeForm_one (σ : SmoothTwoForm I M)
    (φ : M ≃ₘ⟮I, I⟯ M) :
    φ ∈ SmoothForm.diffeomorphStabilizer σ ↔
      φ ∈ SmoothForm.diffeomorphStabilizer (volumeForm σ 1) := by rw [volumeForm_one]

/-- On a two-dimensional manifold ($\dim_{\mathbb{R}} E = 2$), a smooth two-form $\sigma$ is
fiberwise nondegenerate if and only if its area form $\sigma_x$ is nonzero at every point $x$. -/
theorem isNondegenerate_iff_apply_ne_zero_of_finrank_eq_two [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (σ : SmoothTwoForm I M) :
    σ.IsNondegenerate ↔ ∀ x, σ.1 x ≠ 0 := by
  simpa [volumeForm_one] using σ.isNondegenerate_iff_volumeForm_apply_ne_zero (n := 1) hdim

end SurfaceVolumeForm
end TauCeti.SmoothTwoForm
namespace Symplectic

section MoserField

open TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **time-dependent Moser vector field** $X_t$ associated to a smooth family of two-forms
$\Omega \in \Omega^2(\mathbb{R} \times M)$ and a smooth family of one-forms
$B \in \Omega^1(\mathbb{R} \times M)$, defined fiberwise by
$X_t(x) = (\sigma_t^\flat(x))^{-1}(-\beta_t(x))$ for $\sigma_t = \iota_t^* \Omega$ and
$\beta_t = \iota_t^* B$. -/
def moserVectorField (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (t : ℝ) (x : M) : TangentSpace I x :=
  (flat (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω :
      SmoothTwoForm I M) x).inverse
    (-SmoothForm.degreeOneEquiv
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) B) x)

/-- Definitional formula for `Symplectic.moserVectorField`. -/
theorem moserVectorField_def (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (t : ℝ) (x : M) :
    moserVectorField Ω B t x =
      (flat (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω :
          SmoothTwoForm I M) x).inverse
        (-SmoothForm.degreeOneEquiv
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) B) x) := rfl

/-- When the slice $\sigma_t = \iota_t^* \Omega$ is fiberwise nondegenerate on a finite-dimensional
manifold, the Moser vector field solves $\iota_{X_t} \sigma_t = -\beta_t$. -/
theorem interior_moserVectorField [FiniteDimensional ℝ E]
    (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (t : ℝ)
    (hnd : IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω)) :
    RoughForm.interior (moserVectorField Ω B t)
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω).1 =
      -(SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) B).1 := by
  funext x; ext v
  let σt : SmoothTwoForm I M :=
    SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω
  let βt : SmoothForm I M ℝ 1 :=
    SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) B
  rw [interior_apply_eq_ofSubsingleton_flat σt (moserVectorField Ω B t) x, moserVectorField_def,
    (hnd.isInvertible_flat x).self_apply_inverse,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, neg_apply,
    SmoothForm.degreeOneEquiv_apply_apply]
  change -(βt.1 x fun _ ↦ v 0) = -βt.1 x v
  rw [show (fun _ : Fin 1 ↦ v 0) = v from funext fun i ↦ congrArg v (Subsingleton.elim 0 i)]

/-- If every slice $\sigma_t = \iota_t^* \Omega$ is fiberwise nondegenerate on a finite-dimensional
manifold, the Moser vector field $(t, x) \mapsto X_t(x)$ is jointly $C^\infty$. -/
theorem contMDiff_moserVectorField [FiniteDimensional ℝ E]
    (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, moserVectorField Ω B p.1 p.2⟩ : TangentBundle I M)) := by
  intro p
  have hflat := contMDiffAt_sectionAlong_flatL (b := Prod.snd)
    (SmoothForm.contMDiff_mpullback_prodMk Ω p)
  let ϕ : (q : ℝ × M) → TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 →L[ℝ] ℝ := fun q ↦
    ContinuousAlternatingMap.flatL ℝ E ℝ
      ((SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) Ω).1 q.2)
  have hflat_eq (q : ℝ × M) : ϕ q = flat (SmoothForm.mpullback (Prod.mk q.1)
      (contMDiff_const.prodMk contMDiff_id) Ω : SmoothTwoForm I M) q.2 :=
    ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦
      (ContinuousAlternatingMap.flatL_apply_apply (E := E) _ v w).trans
        ((SmoothBundleForm.eval₂_apply _ q.2 v w).symm.trans (flat_apply _ q.2 v w).symm)
  have hinv := ContMDiffAt.clm_bundle_inverse (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₁ := TangentSpace I) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (b := Prod.snd) (ϕ := ϕ) hflat ((hflat_eq p).symm ▸ (hnd p.1).isInvertible_flat p.2)
  have hB := (SmoothForm.contMDiffAt_sectionAlong_degreeOneEquiv_iff (b := Prod.snd)
    (α := fun q : ℝ × M ↦
      SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) (-B))).2
    (SmoothForm.contMDiff_mpullback_prodMk (-B) p)
  refine (hinv.clm_bundle_apply hB).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hneg : (SmoothForm.degreeOneEquiv
      (SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) (-B))) q.2 =
      -SmoothForm.degreeOneEquiv
        (SmoothForm.mpullback (Prod.mk q.1) (contMDiff_const.prodMk contMDiff_id) B) q.2 := by
    ext v; simp
  rw [hflat_eq q, moserVectorField_def, hneg, map_neg]

end MoserField

section TimeDependentDiffeotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Smooth diffeotopy packaging a complete jointly smooth time-dependent vector field on $M$. -/
def diffeotopyOfTimeDependentFlow {X : ℝ → (x : M) → TangentSpace I x}
    (hc : IsCompleteVectorField (timeDependentSuspensionField X))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    Diffeotopy I ∞ M where
  toDiffeomorph :=
    { toFun p := (p.1, timeDependentFlowOf X 0 (p.1 : ℝ) p.2)
      invFun p := (p.1, timeDependentFlowOf X (p.1 : ℝ) 0 p.2)
      left_inv p := Prod.ext rfl <| by
        change timeDependentFlowOf X (p.1 : ℝ) 0 (timeDependentFlowOf X 0 (p.1 : ℝ) p.2) = p.2
        rw [timeDependentFlowOf_trans hc (hX.of_le (by simp)), timeDependentFlowOf_self]
      right_inv p := Prod.ext rfl <| by
        change timeDependentFlowOf X 0 (p.1 : ℝ) (timeDependentFlowOf X (p.1 : ℝ) 0 p.2) = p.2
        rw [timeDependentFlowOf_trans hc (hX.of_le (by simp)), timeDependentFlowOf_self]
      contMDiff_toFun := contMDiff_fst.prodMk <|
        (contMDiff_timeDependentFlowOf hc le_top hX).comp
          ((contMDiff_const.prodMk ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp
            contMDiff_fst)).prodMk contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk <|
        (contMDiff_timeDependentFlowOf hc le_top hX).comp
          ((((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst).prodMk
            contMDiff_const).prodMk contMDiff_snd) }
  fst_apply _ := rfl
  snd_apply_zero' x := timeDependentFlowOf_self X 0 x

@[simp, grind =]
theorem diffeotopyOfTimeDependentFlow_apply {X : ℝ → (x : M) → TangentSpace I x}
    (hc : IsCompleteVectorField (timeDependentSuspensionField X))
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (p : unitInterval × M) :
    diffeotopyOfTimeDependentFlow hc hX p = timeDependentFlowOf X 0 (p.1 : ℝ) p.2 := by
  rw [Diffeotopy.coe_apply]; rfl

end TimeDependentDiffeotopy

section GlobalMoserStability

open TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

/-- On a compact boundaryless Hausdorff finite-dimensional manifold, when every slice
$\sigma_t = \iota_t^* \Omega$ is nondegenerate, the suspended Moser vector field is complete. -/
theorem isCompleteVectorField_moserVectorField (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω)) :
    IsCompleteVectorField (timeDependentSuspensionField (moserVectorField Ω B)) :=
  isCompleteVectorField_timeDependentSuspensionField
    ((contMDiff_moserVectorField Ω B hnd).of_le (by simp)) isCompact_univ (by simp)

/-- The **Moser flow diffeomorphism** $\psi_{s, t} \colon M \simeq_m M$ from time $s$ to time $t$
generated by `Symplectic.moserVectorField Ω B` on a compact manifold when all slices are
nondegenerate. -/
def moserDiffeomorph (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω))
    (s t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  timeDependentFlowDiffeomorph (isCompleteVectorField_moserVectorField Ω B hnd) le_top
    (contMDiff_moserVectorField Ω B hnd) s t

/-- Definitional formula for `Symplectic.moserDiffeomorph`. -/
theorem moserDiffeomorph_def (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω)) (s t : ℝ) :
    moserDiffeomorph Ω B hnd s t =
      timeDependentFlowDiffeomorph (isCompleteVectorField_moserVectorField Ω B hnd) le_top
        (contMDiff_moserVectorField Ω B hnd) s t := rfl

@[simp, grind =]
theorem moserDiffeomorph_apply (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω))
    (s t : ℝ) (x : M) :
    moserDiffeomorph Ω B hnd s t x = timeDependentFlowOf (moserVectorField Ω B) s t x :=
  timeDependentFlowDiffeomorph_apply _ _ _ s t x

@[simp, grind =]
theorem moserDiffeomorph_symm_apply (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω))
    (s t : ℝ) (x : M) :
    (moserDiffeomorph Ω B hnd s t).symm x = timeDependentFlowOf (moserVectorField Ω B) t s x :=
  timeDependentFlowDiffeomorph_symm_apply _ _ _ s t x

@[simp]
theorem moserDiffeomorph_self (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω)) (s : ℝ) :
    moserDiffeomorph Ω B hnd s s = Diffeomorph.refl I M ∞ := by
  ext x; rw [moserDiffeomorph_apply, timeDependentFlowOf_self]; rfl

/-- Points where every slice $\beta_u(x)$ vanishes are fixed by `moserDiffeomorph` for all $s, t$.
-/
theorem moserDiffeomorph_apply_eq_self_of_forall_eq_zero
    (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2) (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hnd : ∀ t, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω)) {x : M}
    (hx : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) B).1 x = 0)
    (s t : ℝ) : moserDiffeomorph Ω B hnd s t x = x := by
  rw [moserDiffeomorph_apply]
  refine timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((contMDiff_moserVectorField Ω B hnd).of_le (by simp)) (fun u ↦ ?_) s t
  have hdeg : SmoothForm.degreeOneEquiv
      (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) B) x = 0 := by
    ext v; rw [SmoothForm.degreeOneEquiv_apply_apply, hx u]; rfl
  rw [moserVectorField_def, hdeg, neg_zero, map_zero]

/-- **Global Moser stability theorem.** On a compact boundaryless Hausdorff finite-dimensional
smooth manifold $M$, if every slice $\sigma_t = \iota_t^* \Omega$ is symplectic and
$\iota_t^*(\partial_t \Omega) = d\beta_t$ for $\beta_t = \iota_t^* B$, then
$\psi_{s, t}^* \sigma_t = \sigma_s$ for all $s, t \in \mathbb{R}$. -/
theorem mpullback_moserDiffeomorph (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2)
    (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (hΩ : ∀ t, IsSymplectic
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω))
    (hderiv : ∀ t, SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      Ω.timeDeriv = mextDerivₗ I 1
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) B)) (s t : ℝ) :
    SmoothForm.mpullback (moserDiffeomorph Ω B (fun u ↦ (hΩ u).isNondegenerate) s t)
        (moserDiffeomorph Ω B (fun u ↦ (hΩ u).isNondegenerate) s t).contMDiff
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω) =
      SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Ω := by
  have hnd : ∀ u, IsNondegenerate
      (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) Ω) :=
    fun u ↦ (hΩ u).isNondegenerate
  have hX := contMDiff_moserVectorField Ω B hnd
  have hc := isCompleteVectorField_moserVectorField Ω B hnd
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    funext (moserDiffeomorph_apply Ω B hnd s t)]
  refine mpullback_timeDependentFlowOf_mpullback_prodMk_eq (hX.of_le (by simp)) hc
    (Ω.contMDiff.of_le (by simp)) (fun u ↦ ?_) s t
  let σu : SmoothTwoForm I M :=
    SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) Ω
  let βu : SmoothForm I M ℝ 1 :=
    SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) B
  have hXu : MDifferentiable I I.tangent
      (fun y ↦ (⟨y, moserVectorField Ω B u y⟩ : TangentBundle I M)) :=
    (hX.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)).mdifferentiable (by simp)
  have hlie : mlieDerivForm (moserVectorField Ω B u) σu.1 = -mextDeriv βu.1 := by
    rw [mlieDerivForm_eq_mextDeriv_interior (σu.contMDiff.mdifferentiable (by simp)) hXu
        ((SmoothForm.isClosed_def σu).mp (hΩ u).isClosed),
      interior_moserVectorField Ω B u (hnd u),
      show (-βu.1 : RoughForm I M ℝ 1) = (-1 : ℝ) • βu.1 by ext; simp, mextDeriv_smul, neg_one_smul]
  have htime : mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk u)
      (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) Ω.1) = mextDeriv βu.1 := by
    rw [← SmoothForm.coe_timeDeriv, ← SmoothForm.coe_mpullback (Prod.mk u)
      (contMDiff_const.prodMk contMDiff_id), hderiv u, mextDerivₗ_apply]
  rw [← SmoothForm.coe_mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) Ω, htime, hlie,
    add_neg_cancel]

/-- **Straight-line Moser stability corollary.** On a compact boundaryless Hausdorff
finite-dimensional smooth manifold $M$, if $\sigma_0, \sigma_1 \in \Omega^2(M)$ are closed with
$\sigma_1 - \sigma_0 = d\beta$ and $(1 - t)\,\sigma_0 + t\,\sigma_1$ is fiberwise nondegenerate for
every $t \in [0, 1]$, then there exists a smooth diffeotopy $\Phi$ on $M$ whose endpoint
$\Phi.\mathrm{final}$ pulls $\sigma_1$ back to $\sigma_0$ and whose slices fix every point where
$\beta$ vanishes. -/
theorem exists_diffeotopy_mpullback_eq_of_sub_eq_mextDerivₗ
    {σ₀ σ₁ : SmoothTwoForm I M} {β : SmoothForm I M ℝ 1}
    (hσ₀ : σ₀.IsClosed) (hβ : σ₁ - σ₀ = mextDerivₗ I 1 β)
    (hnd : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • σ₀ + t • σ₁).IsNondegenerate) :
    ∃ Φ : Diffeotopy I ∞ M,
      SmoothForm.mpullback Φ.final Φ.final.contMDiff σ₁ = σ₀ ∧
      ∀ x, β.1 x = 0 → ∀ t : unitInterval, Φ.timeSlice t x = x := by
  let r : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯ :=
    ⟨fun p ↦ Real.smoothTransition p.1,
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst⟩
  let r' : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯ :=
    ⟨fun p ↦ deriv Real.smoothTransition p.1,
      (Real.smoothTransition.contDiff.iterate_deriv 1).contMDiff.comp contMDiff_fst⟩
  let Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2 :=
    SmoothForm.mpullback Prod.snd contMDiff_snd σ₀ +
      SmoothForm.funSMulₗ r (SmoothForm.mpullback Prod.snd contMDiff_snd (σ₁ - σ₀))
  let B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 :=
    SmoothForm.funSMulₗ r' (SmoothForm.mpullback Prod.snd contMDiff_snd β)
  have hpull_snd {k : ℕ} (t : ℝ) (α : SmoothForm I M ℝ k) :
      mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
          (mpullback (𝓘(ℝ, ℝ).prod I) I Prod.snd α.1) = α.1 := by
    have h := congrArg Subtype.val (SmoothForm.mpullback_mpullback
      (I := I) (I' := 𝓘(ℝ, ℝ).prod I) (I'' := I) (Prod.mk t) Prod.snd
      (contMDiff_const.prodMk contMDiff_id) contMDiff_snd α)
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback] at h
    exact h.trans (congrArg Subtype.val (LinearMap.congr_fun SmoothForm.mpullback_id α))
  have hsliceΩ (t : ℝ) :
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω =
        σ₀ + Real.smoothTransition t • (σ₁ - σ₀) := by
    apply Subtype.ext; funext x
    rw [SmoothForm.coe_mpullback, Submodule.coe_add, mpullback_add, SmoothForm.coe_funSMulₗ,
      SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_fun_smul, hpull_snd, hpull_snd]
    rfl
  have hsliceB (t : ℝ) :
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) B =
        deriv Real.smoothTransition t • β := by
    apply Subtype.ext; funext x
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_funSMulₗ, SmoothForm.coe_mpullback,
      mpullback_fun_smul, hpull_snd]
    rfl
  have hσ₁_closed : σ₁.IsClosed := by
    rw [eq_add_of_sub_eq' hβ]; exact hσ₀.add (SmoothForm.isClosed_mextDerivₗ β)
  have hΩ_symp (t : ℝ) :
      IsSymplectic (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω) := by
    have hlin : σ₀ + Real.smoothTransition t • (σ₁ - σ₀) =
        (1 - Real.smoothTransition t) • σ₀ + Real.smoothTransition t • σ₁ := by
      ext x v; simp [sub_smul, smul_sub]; ring
    rw [hsliceΩ, hlin]
    exact ⟨(hσ₀.smul _).add (hσ₁_closed.smul _),
      hnd (Real.smoothTransition t)
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩⟩
  have hderiv (t : ℝ) :
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω.timeDeriv =
        mextDerivₗ I 1
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) B) := by
    apply Subtype.ext; funext x
    have hd₁ := Ω.hasDerivAt_mpullback_prodMk_timeDeriv t x
    let g : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ :=
      fun u ↦ (σ₀.1 x : E [⋀^Fin 2]→L[ℝ] ℝ) +
        Real.smoothTransition u • ((σ₁ - σ₀).1 x : E [⋀^Fin 2]→L[ℝ] ℝ)
    have hfn :
        (fun u ↦ ((SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) Ω).1 x :
          E [⋀^Fin 2]→L[ℝ] ℝ)) = g := by
      funext u; rw [hsliceΩ]; rfl
    rw [hfn] at hd₁
    have hr : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    have hd₂ : HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) g
        (deriv Real.smoothTransition t • ((σ₁ - σ₀).1 x : E [⋀^Fin 2]→L[ℝ] ℝ)) t :=
      HasDerivAt.const_add (F := E [⋀^Fin 2]→L[ℝ] ℝ) (σ₀.1 x : E [⋀^Fin 2]→L[ℝ] ℝ)
        (HasDerivAt.smul_const (F := E [⋀^Fin 2]→L[ℝ] ℝ) hr ((σ₁ - σ₀).1 x : E [⋀^Fin 2]→L[ℝ] ℝ))
    have huniq := hd₁.unique hd₂
    rw [hsliceB, map_smul, Submodule.coe_smul, Pi.smul_apply, ← hβ]
    exact huniq
  let Φ := Symplectic.diffeotopyOfTimeDependentFlow
    (isCompleteVectorField_moserVectorField Ω B fun u ↦ (hΩ_symp u).isNondegenerate)
    (contMDiff_moserVectorField Ω B fun u ↦ (hΩ_symp u).isNondegenerate)
  refine ⟨Φ, ?_, fun x hx t ↦ ?_⟩
  · have hfinal : Φ.final = moserDiffeomorph Ω B (fun u ↦ (hΩ_symp u).isNondegenerate) 0 1 := by
      ext y
      rw [Diffeotopy.final_apply, Symplectic.diffeotopyOfTimeDependentFlow_apply,
        moserDiffeomorph_apply]
      rfl
    have h0 :
        SmoothForm.mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) Ω = σ₀ := by
      rw [hsliceΩ, Real.smoothTransition.zero_of_nonpos le_rfl, zero_smul, add_zero]
    have h1 :
        SmoothForm.mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) Ω = σ₁ := by
      rw [hsliceΩ, Real.smoothTransition.one_of_one_le le_rfl, one_smul, add_sub_cancel]
    simpa only [h0, h1, hfinal] using mpullback_moserDiffeomorph Ω B hΩ_symp hderiv 0 1
  · have htx : Φ.timeSlice t x =
        moserDiffeomorph Ω B (fun u ↦ (hΩ_symp u).isNondegenerate) 0 (t : ℝ) x := by
      rw [Diffeotopy.timeSlice_apply, Symplectic.diffeotopyOfTimeDependentFlow_apply,
        moserDiffeomorph_apply]
    rw [htx]
    refine moserDiffeomorph_apply_eq_self_of_forall_eq_zero Ω B _ (fun u ↦ ?_) 0 (t : ℝ)
    rw [hsliceB, Submodule.coe_smul, Pi.smul_apply, hx, smul_zero]

end GlobalMoserStability

end Symplectic

/-! ### 2. `Ham(M, σ)` and `Ham_c(M, σ)` as Subgroups Normal in `Symp(M, σ)` -/

namespace TauCeti.SmoothTwoForm

section HamiltonianSubgroups

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Helper deducing completeness of a suspended vector field and identifying its two-time flow
from an explicit smooth solution family starting at the identity at every base time. -/
private theorem isCompleteVectorField_and_timeDependentFlowOf_eq
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {Φ : ℝ → ℝ → M → M}
    (hself : ∀ s x, Φ s s x = x)
    (hderiv : ∀ s u x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ Φ s r x) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (Φ s u x)))) :
    IsCompleteVectorField (timeDependentSuspensionField X) ∧
      ∀ s t x, timeDependentFlowOf X s t x = Φ s t x := by
  have hmem : ∀ s t x, ((s, t), x) ∈ timeDependentFlowDomain X := fun s t x ↦ by
    have h := mem_timeDependentFlowDomain_of_hasMFDerivAt (X := X) (γ := fun r ↦ Φ s r x)
      (a := min s t - 1) (b := max s t + 1) (s := s) (t := t) (fun u _ ↦ hderiv s u x)
      ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
      ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
    rwa [hself s x] at h
  refine ⟨isCompleteVectorField_iff_maximalIntegralCurveInterval.mpr fun p ↦ ?_, fun s t x ↦ ?_⟩
  · ext τ
    simp only [Set.mem_univ, iff_true, ← TauCeti.mem_flowDomain]
    have hd := hmem p.1 (p.1 + τ) p.2
    rwa [mem_timeDependentFlowDomain, add_sub_cancel_left] at hd
  · have heq := timeDependentFlowOf_eq_of_hasMFDerivAt hX (γ := fun r ↦ Φ s r x)
      (a := min s t - 1) (b := max s t + 1) (s := s) (t := t) (fun u _ ↦ hderiv s u x)
      ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
      ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
    rwa [hself s x] at heq

/-- Every time map of a complete smooth time-dependent Hamiltonian flow preserves a symplectic
two-form $\sigma$. -/
theorem timeDependentFlowDiffeomorph_hamiltonian_mem_diffeomorphStabilizer
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (s t : ℝ) :
    timeDependentFlowDiffeomorph hc le_top
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (by simpa using hH))
        s t ∈ SmoothForm.diffeomorphStabilizer σ := by
  rw [SmoothForm.mem_diffeomorphStabilizer]
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback]
  have hfn : (timeDependentFlowDiffeomorph hc le_top
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (by simpa using hH))
      s t : M → M) =
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) s t :=
    funext (timeDependentFlowDiffeomorph_apply _ _ _ s t)
  rw [hfn]
  have hX := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 2) (by simp)
    ((hH.of_le (by simp)) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (2 + 1) _)
  refine mpullback_timeDependentFlowOf_of_mextDeriv_interior_eq_zero hc hX
    (σ.contMDiff.mdifferentiable (by simp)) ((SmoothForm.isClosed_def σ).mp hσ.isClosed)
    (fun u ↦ ?_) s t
  rw [isHamiltonianVectorField_iff_interior_eq.mp
    (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (H u))]
  let Hu : SmoothForm I M ℝ 0 := ⟨RoughForm.ofFunction I (H u),
    (isSmoothForm_ofFunction_iff.mpr
      (hH.comp (contMDiff_const.prodMk contMDiff_id))).mem_smoothBundleForms⟩
  change mextDeriv (mextDeriv Hu.1) = 0
  rw [← mextDerivₗ_apply, ← mextDerivₗ_apply, PaperLib.Symplectic.mextDerivₗ_mextDerivₗ,
    Submodule.coe_zero]

/-- Composition law for complete smooth time-dependent Hamiltonians: if $H$ and $G$ have complete
suspended Hamiltonian vector fields, so does $(H \# G)_t(x) = H_t(x) + G_t(\psi^H_{t, 0}(x))$, and
its time-$(0, 1)$ flow map is $\psi^H_{0, 1} \circ \psi^G_{0, 1}$. -/
theorem composeHamiltonian_complete_and_flow
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {H G : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hcH : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t)))
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry G))
    (hcG : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (G t))) :
    let ψinv : ℝ → M → M :=
      fun t ↦ timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) t 0
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (Function.uncurry (Floer.composeHamiltonian ψinv H G)) ∧
      IsCompleteVectorField (timeDependentSuspensionField
        fun t ↦ σ.hamiltonianVectorField (Floer.composeHamiltonian ψinv H G t)) ∧
      timeDependentFlowOf
          (fun t ↦ σ.hamiltonianVectorField (Floer.composeHamiltonian ψinv H G t)) 0 1 =
        timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) 0 1 ∘
          timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (G u)) 0 1 := by
  let XH := fun u ↦ σ.hamiltonianVectorField (H u)
  let XG := fun u ↦ σ.hamiltonianVectorField (G u)
  have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl
    (by simpa using hH)
  have hXG := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl
    (by simpa using hG)
  let ψinv : ℝ → M → M := fun t ↦ timeDependentFlowOf XH t 0
  let K := Floer.composeHamiltonian ψinv H G
  have hψinv_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψinv) :=
    (contMDiff_timeDependentFlowOf hcH le_top hXH).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry K) :=
    hH.add (hG.comp (contMDiff_fst.prodMk hψinv_smooth))
  have hXK := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hK.of_le (by simp))
  let Φ : ℝ → ℝ → M → M := fun s t x ↦
    timeDependentFlowOf XH 0 t (timeDependentFlowOf XG s t (timeDependentFlowOf XH s 0 x))
  have hself : ∀ s x, Φ s s x = x := fun s x ↦ by
    dsimp only [Φ]
    rw [timeDependentFlowOf_self, timeDependentFlowOf_trans hcH (hXH.of_le (by simp)),
      timeDependentFlowOf_self]
  have hderiv : ∀ s u x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ Φ s r x) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (K u) (Φ s u x))) := by
    intro s u x
    let x₀ := timeDependentFlowOf XH s 0 x
    let v : ℝ → M := fun r ↦ timeDependentFlowOf XG s r x₀
    have hv : HasMFDerivAt 𝓘(ℝ, ℝ) I v u ((1 : ℝ →L[ℝ] ℝ).smulRight (XG u (v u))) :=
      hasMFDerivAt_timeDependentFlowOf (hXG.of_le (by simp))
        (mem_timeDependentFlowDomain.mpr (hcG.mem_flowDomain _ _))
    have hτ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) u (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_id u
    have hcomp := hasMFDerivAt_timeDependentFlowOf_comp hcH (hXH.of_le (by simp)) hτ hv 0
    let φu := timeDependentFlowDiffeomorph hcH le_top hXH 0 u
    have hφu_eq : (φu : M → M) = timeDependentFlowOf XH 0 u :=
      funext (timeDependentFlowDiffeomorph_apply hcH le_top hXH 0 u)
    have hφv : φu (v u) = Φ s u x := by rw [hφu_eq]
    have hsymp : SmoothForm.mpullback φu φu.contMDiff σ = σ :=
      SmoothForm.mem_diffeomorphStabilizer.mp
        (timeDependentFlowDiffeomorph_hamiltonian_mem_diffeomorphStabilizer hσ hH hcH 0 u)
    have hGu_eq : G u = (G u ∘ ψinv u) ∘ φu := funext fun y ↦ by
      rw [Function.comp_apply, Function.comp_apply, hφu_eq]
      dsimp only [ψinv]
      rw [timeDependentFlowOf_trans hcH (hXH.of_le (by simp)), timeDependentFlowOf_self]
    have hψinv_u : ContMDiff I I ∞ (ψinv u) :=
      hψinv_smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have hGψ_mdiff : MDifferentiableAt I 𝓘(ℝ) (G u ∘ ψinv u) (φu (v u)) :=
      ((hG.comp (contMDiff_const.prodMk contMDiff_id)).comp hψinv_u).mdifferentiable (by simp) _
    have hpush : mfderiv I I (timeDependentFlowOf XH 0 u) (v u) (XG u (v u)) =
        σ.hamiltonianVectorField (G u ∘ ψinv u) (Φ s u x) := by
      rw [← hφu_eq, ← hφv]
      have hp := hσ.isNondegenerate.mfderiv_hamiltonianVectorField_comp hσ.isNondegenerate
        φu.contMDiff hsymp (φu.isInvertible_mfderiv (by simp)).surjective hGψ_mdiff
      rwa [← hGu_eq] at hp
    have hHu_mdiff : MDifferentiableAt I 𝓘(ℝ) (H u) (Φ s u x) :=
      (hH.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
    have hK_eq : K u = fun y ↦ H u y + (G u ∘ ψinv u) y :=
      funext fun y ↦ Floer.composeHamiltonian_apply ψinv H G u y
    have hadd : σ.hamiltonianVectorField (K u) (Φ s u x) =
        σ.hamiltonianVectorField (H u) (Φ s u x) +
          σ.hamiltonianVectorField (G u ∘ ψinv u) (Φ s u x) := by
      rw [hK_eq]
      exact σ.hamiltonianVectorField_add hHu_mdiff (hφv ▸ hGψ_mdiff)
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun (c : ℝ) ↦ ?_)
    change (mfderiv I I (timeDependentFlowOf XH 0 u) (v u))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (XG u (v u))) c) +
        (ContinuousLinearMap.id ℝ ℝ c) • σ.hamiltonianVectorField (H u) (Φ s u x) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (K u) (Φ s u x))) c
    rw [ContinuousLinearMap.smulRight_apply, map_smul, hpush, ContinuousLinearMap.smulRight_apply,
      hadd, smul_add]
    simp only [ContinuousLinearMap.id_apply, one_apply_eq_self, add_comm]
  obtain ⟨hcK, hflowK⟩ := isCompleteVectorField_and_timeDependentFlowOf_eq hXK hself hderiv
  refine ⟨hK, hcK, funext fun x ↦ ?_⟩
  rw [hflowK 0 1 x]; dsimp only [Φ]; rw [timeDependentFlowOf_self]; rfl

/-- Inversion law for complete smooth time-dependent Hamiltonians: if $H$ has complete suspended
Hamiltonian vector field, so does $\overline{H}_t(x) = -H_t(\psi^H_{0, t}(x))$, and its
time-$(0, 1)$ flow map is $\psi^H_{1, 0} = (\psi^H_{0, 1})^{-1}$. -/
theorem inverseHamiltonian_complete_and_flow
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hcH : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t))) :
    let ψ : ℝ → M → M := fun t ↦ timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) 0 t
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (Floer.inverseHamiltonian ψ H)) ∧
      IsCompleteVectorField (timeDependentSuspensionField
        fun t ↦ σ.hamiltonianVectorField (Floer.inverseHamiltonian ψ H t)) ∧
      timeDependentFlowOf
          (fun t ↦ σ.hamiltonianVectorField (Floer.inverseHamiltonian ψ H t)) 0 1 =
        timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) 1 0 := by
  let XH := fun u ↦ σ.hamiltonianVectorField (H u)
  have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl
    (by simpa using hH)
  let ψ : ℝ → M → M := fun t ↦ timeDependentFlowOf XH 0 t
  let Hbar := Floer.inverseHamiltonian ψ H
  have hψ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry ψ) :=
    (contMDiff_timeDependentFlowOf hcH le_top hXH).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hHbar : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Hbar) :=
    (hH.comp (contMDiff_fst.prodMk hψ_smooth)).neg
  have hXHbar := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hHbar.of_le (by simp))
  let Φ : ℝ → ℝ → M → M := fun s t x ↦
    timeDependentFlowOf XH t 0 (timeDependentFlowOf XH 0 s x)
  have hself : ∀ s x, Φ s s x = x := fun s x ↦ by
    dsimp only [Φ]
    rw [timeDependentFlowOf_trans hcH (hXH.of_le (by simp)), timeDependentFlowOf_self]
  have hderiv : ∀ s u x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ Φ s r x) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (Hbar u) (Φ s u x))) := by
    intro s u x
    let y₀ := timeDependentFlowOf XH 0 s x
    have hΦ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun r ↦ Φ s r x) :=
      (contMDiff_timeDependentFlowOf hcH le_top hXH).comp
        ((contMDiff_id.prodMk contMDiff_const).prodMk (contMDiff_const (c := y₀)))
    have hv := (hΦ_smooth.mdifferentiable (by simp) u).hasMFDerivAt
    have hτ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) u (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_id u
    have hcomp := hasMFDerivAt_timeDependentFlowOf_comp hcH (hXH.of_le (by simp)) hτ hv 0
    have hconst_fn : (fun r ↦ timeDependentFlowOf XH 0 r (Φ s r x)) = fun _ ↦ y₀ :=
      funext fun r ↦ (timeDependentFlowOf_trans hcH (hXH.of_le (by simp)) r 0 r y₀).trans
        (timeDependentFlowOf_self XH r y₀)
    have hzero : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ timeDependentFlowOf XH 0 r (Φ s r x)) u 0 := by
      rw [hconst_fn]; exact hasMFDerivAt_const y₀ u
    have hlin0 := hasMFDerivAt_unique hcomp hzero
    let φu := timeDependentFlowDiffeomorph hcH le_top hXH 0 u
    have hφu_eq : (φu : M → M) = timeDependentFlowOf XH 0 u :=
      funext (timeDependentFlowDiffeomorph_apply hcH le_top hXH 0 u)
    have hsymp : SmoothForm.mpullback φu φu.contMDiff σ = σ :=
      SmoothForm.mem_diffeomorphStabilizer.mp
        (timeDependentFlowDiffeomorph_hamiltonian_mem_diffeomorphStabilizer hσ hH hcH 0 u)
    have hHu_mdiff : MDifferentiableAt I 𝓘(ℝ) (-H u) (φu (Φ s u x)) :=
      ((hH.comp (contMDiff_const.prodMk contMDiff_id)).neg).mdifferentiable (by simp) _
    have hpull := hσ.isNondegenerate.mfderiv_hamiltonianVectorField_comp hσ.isNondegenerate
      φu.contMDiff hsymp (φu.isInvertible_mfderiv (by simp)).surjective hHu_mdiff
    have hHbar_eq : (-H u) ∘ φu = Hbar u := funext fun z ↦ by
      simp only [Function.comp_apply, Pi.neg_apply, Hbar, Floer.inverseHamiltonian_apply, ψ,
        hφu_eq]
    rw [hHbar_eq, σ.hamiltonianVectorField_neg] at hpull
    refine hv.congr_mfderiv (ContinuousLinearMap.ext fun (c : ℝ) ↦ ?_)
    have hc0 : mfderiv I I (timeDependentFlowOf XH 0 u) (Φ s u x)
          (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ Φ s r x) u c) +
        ((1 : ℝ →L[ℝ] ℝ) c) • σ.hamiltonianVectorField (H u)
          (timeDependentFlowOf XH 0 u (Φ s u x)) = 0 :=
      DFunLike.congr_fun hlin0 c
    apply (φu.isInvertible_mfderiv (by simp) (x := Φ s u x)).injective
    change (mfderiv I I φu (Φ s u x)) (mfderiv 𝓘(ℝ, ℝ) I (fun r ↦ Φ s r x) u c) =
      (mfderiv I I φu (Φ s u x))
        ((((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (Hbar u) (Φ s u x))) :
          ℝ →L[ℝ] TangentSpace I (Φ s u x)) c)
    rw [ContinuousLinearMap.smulRight_apply, map_smul, hpull, smul_neg, hφu_eq,
      eq_neg_of_add_eq_zero_left hc0]
  obtain ⟨hcHbar, hflowHbar⟩ := isCompleteVectorField_and_timeDependentFlowOf_eq hXHbar hself hderiv
  refine ⟨hHbar, hcHbar, funext fun x ↦ ?_⟩
  rw [hflowHbar 0 1 x]; dsimp only [Φ]; rw [timeDependentFlowOf_self]

/-- Conjugation law for complete smooth time-dependent Hamiltonians across a symplectomorphism
$\theta \in \mathrm{Symp}(M, \sigma)$: $(H^\theta)_t = H_t \circ \theta^{-1}$ has complete
suspended Hamiltonian vector field and generates $\theta \circ \psi^H_{0, 1} \circ \theta^{-1}$. -/
theorem conjHamiltonian_complete_and_flow
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {θ : M ≃ₘ⟮I, I⟯ M}
    (hθ : SmoothForm.mpullback θ θ.contMDiff σ = σ) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hcH : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t))) :
    let Hθ : ℝ → M → ℝ := fun t y ↦ H t (θ.symm y)
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Hθ) ∧
      IsCompleteVectorField
        (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (Hθ t)) ∧
      timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (Hθ t)) 0 1 =
        (θ : M → M) ∘
          timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1 ∘ θ.symm := by
  let XH := fun u ↦ σ.hamiltonianVectorField (H u)
  let Hθ : ℝ → M → ℝ := fun t y ↦ H t (θ.symm y)
  have hHθ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Hθ) :=
    hH.comp (contMDiff_fst.prodMk (θ.symm.contMDiff.comp contMDiff_snd))
  have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hH.of_le (by simp))
  have hXHθ := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
    (hHθ.of_le (by simp))
  let Φ : ℝ → ℝ → M → M := fun s t y ↦ θ (timeDependentFlowOf XH s t (θ.symm y))
  have hself : ∀ s y, Φ s s y = y := fun s y ↦ by
    dsimp only [Φ]; rw [timeDependentFlowOf_self, θ.apply_symm_apply]
  have hderiv : ∀ s u y, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ Φ s r y) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (Hθ u) (Φ s u y))) := by
    intro s u y
    let z := timeDependentFlowOf XH s u (θ.symm y)
    have hz : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ timeDependentFlowOf XH s r (θ.symm y)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (XH u z)) :=
      hasMFDerivAt_timeDependentFlowOf (X := XH) hXH
        (mem_timeDependentFlowDomain.mpr (hcH.mem_flowDomain _ _))
    have hθz := (θ.contMDiff.mdifferentiable (by simp) z).hasMFDerivAt
    have hHθ_mdiff : MDifferentiableAt I 𝓘(ℝ) (Hθ u) (θ z) :=
      (hHθ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
    have hcomp_H : Hθ u ∘ θ = H u := funext fun w ↦ by
      change H u (θ.symm (θ w)) = H u w; rw [θ.symm_apply_apply]
    have hpush := hσ.isNondegenerate.mfderiv_hamiltonianVectorField_comp hσ.isNondegenerate
      θ.contMDiff hθ (θ.isInvertible_mfderiv (by simp)).surjective hHθ_mdiff
    rw [hcomp_H] at hpush
    refine (hθz.comp u hz).congr_mfderiv (ContinuousLinearMap.ext fun (c : ℝ) ↦ ?_)
    change (mfderiv I I θ z) (((1 : ℝ →L[ℝ] ℝ).smulRight (XH u z)) c) =
      (((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (Hθ u) (θ z)) :
        ℝ →L[ℝ] TangentSpace I (θ z)) c)
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, map_smul, hpush]
  obtain ⟨hcHθ, hflowHθ⟩ := isCompleteVectorField_and_timeDependentFlowOf_eq hXHθ hself hderiv
  exact ⟨hHθ, hcHθ, funext fun y ↦ hflowHθ 0 1 y⟩

/-- The **Hamiltonian diffeomorphism subgroup** $\mathrm{Ham}(M, \sigma) \le
\mathrm{Diff}^\infty(M)$ of a boundaryless Hausdorff finite-dimensional symplectic manifold
$(M, \sigma)$. -/
def hamiltonianSubgroup (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    Subgroup (M ≃ₘ⟮I, I⟯ M) where
  carrier := {φ | σ.IsHamiltonianDiffeomorphism φ}
  one_mem' := hσ.isNondegenerate.isHamiltonianDiffeomorphism_id
  mul_mem' := by
    intro φ ψ hφ' hψ'
    rw [Set.mem_ofPred_eq, isHamiltonianDiffeomorphism_def] at hφ' hψ' ⊢
    rcases hφ' with ⟨H, hH, hcH, hφ⟩
    rcases hψ' with ⟨G, hG, hcG, hψ⟩
    obtain ⟨hK, hcK, hflowK⟩ := composeHamiltonian_complete_and_flow hσ hH hcH hG hcG
    exact ⟨_, hK, hcK, hflowK.trans (by rw [hφ, hψ]; rfl)⟩
  inv_mem' := by
    intro φ hφ'
    rw [Set.mem_ofPred_eq, isHamiltonianDiffeomorphism_def] at hφ' ⊢
    rcases hφ' with ⟨H, hH, hcH, hφ⟩
    obtain ⟨hHbar, hcHbar, hflowHbar⟩ := inverseHamiltonian_complete_and_flow hσ hH hcH
    refine ⟨_, hHbar, hcHbar, hflowHbar.trans (funext fun y ↦ ?_)⟩
    have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
      (hH.of_le (by simp))
    have h1 : φ (timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) 1 0 y) = y := by
      rw [← hφ]; exact timeDependentFlowOf_trans hcH hXH 1 0 1 y |>.trans
        (timeDependentFlowOf_self _ 1 y)
    exact φ.injective (h1.trans (φ.apply_symm_apply y).symm)

/-- Definitional formula for `TauCeti.SmoothTwoForm.hamiltonianSubgroup`. -/
theorem hamiltonianSubgroup_def (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    (hamiltonianSubgroup σ hσ : Set (M ≃ₘ⟮I, I⟯ M)) =
      {φ : M ≃ₘ⟮I, I⟯ M | σ.IsHamiltonianDiffeomorphism φ} := rfl

@[simp, grind =]
theorem mem_hamiltonianSubgroup_iff {σ : SmoothTwoForm I M} {hσ : σ.IsSymplectic}
    {φ : M ≃ₘ⟮I, I⟯ M} :
    φ ∈ hamiltonianSubgroup σ hσ ↔ σ.IsHamiltonianDiffeomorphism φ := Iff.rfl

/-- Outside the spatial support $K$ of $H$, the Hamiltonian flow fixes every point at all times. -/
theorem timeDependentFlowOf_hamiltonian_eq_self_of_notMem
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ t x, x ∉ K → H t x = 0)
    {x : M} (hx : x ∉ K) (s t : ℝ) :
    timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) s t x = x := by
  have hXH := hσ.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) (hH.of_le (by simp))
  refine timeDependentFlowOf_eq_self_of_forall_eq_zero hXH (fun u ↦ ?_) s t
  exact σ.hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0) <|
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ hsupp u y hy

/-- The **compactly supported Hamiltonian diffeomorphism subgroup**
$\mathrm{Ham}_c(M, \sigma) \le \mathrm{Diff}^\infty(M)$ of a boundaryless Hausdorff
finite-dimensional symplectic manifold $(M, \sigma)$. -/
def compactlySupportedHamiltonianSubgroup (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    Subgroup (M ≃ₘ⟮I, I⟯ M) where
  carrier := {φ | σ.IsCompactlySupportedHamiltonianDiffeomorphism φ}
  one_mem' := IsCompactlySupportedHamiltonianDiffeomorphism.id hσ.isNondegenerate
  mul_mem' := by
    intro φ ψ hφ' hψ'
    rw [Set.mem_ofPred_eq, isCompactlySupportedHamiltonianDiffeomorphism_iff] at hφ' hψ' ⊢
    rcases hφ' with ⟨H, hH, ⟨K₁, hK₁, hsupp₁⟩, hcH, hφ⟩
    rcases hψ' with ⟨G, hG, ⟨K₂, hK₂, hsupp₂⟩, hcG, hψ⟩
    obtain ⟨hK, hcK, hflowK⟩ := composeHamiltonian_complete_and_flow hσ hH hcH hG hcG
    refine ⟨_, hK, ⟨K₁ ∪ K₂, hK₁.union hK₂, fun t x hx ↦ ?_⟩, hcK,
      hflowK.trans (by rw [hφ, hψ]; rfl)⟩
    rw [mem_union, not_or] at hx
    simp only [Floer.composeHamiltonian_apply, hsupp₁ t x hx.1, zero_add]
    rw [timeDependentFlowOf_hamiltonian_eq_self_of_notMem hσ.isNondegenerate hH hK₁ hsupp₁ hx.1 t 0]
    exact hsupp₂ t x hx.2
  inv_mem' := by
    intro φ hφ'
    rw [Set.mem_ofPred_eq, isCompactlySupportedHamiltonianDiffeomorphism_iff] at hφ' ⊢
    rcases hφ' with ⟨H, hH, ⟨K, hK, hsupp⟩, hcH, hφ⟩
    obtain ⟨hHbar, hcHbar, hflowHbar⟩ := inverseHamiltonian_complete_and_flow hσ hH hcH
    refine ⟨_, hHbar, ⟨K, hK, fun t x hx ↦ ?_⟩, hcHbar, hflowHbar.trans (funext fun y ↦ ?_)⟩
    · simp only [Floer.inverseHamiltonian_apply, neg_eq_zero]
      rw [timeDependentFlowOf_hamiltonian_eq_self_of_notMem hσ.isNondegenerate hH hK hsupp hx 0 t]
      exact hsupp t x hx
    · have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp)
        (hH.of_le (by simp))
      have h1 : φ (timeDependentFlowOf (fun u ↦ σ.hamiltonianVectorField (H u)) 1 0 y) = y := by
        rw [← hφ]; exact timeDependentFlowOf_trans hcH hXH 1 0 1 y |>.trans
          (timeDependentFlowOf_self _ 1 y)
      exact φ.injective (h1.trans (φ.apply_symm_apply y).symm)

/-- Definitional formula for `TauCeti.SmoothTwoForm.compactlySupportedHamiltonianSubgroup`. -/
theorem compactlySupportedHamiltonianSubgroup_def (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    (compactlySupportedHamiltonianSubgroup σ hσ : Set (M ≃ₘ⟮I, I⟯ M)) =
      {φ : M ≃ₘ⟮I, I⟯ M | σ.IsCompactlySupportedHamiltonianDiffeomorphism φ} := rfl

@[simp, grind =]
theorem mem_compactlySupportedHamiltonianSubgroup_iff {σ : SmoothTwoForm I M} {hσ : σ.IsSymplectic}
    {φ : M ≃ₘ⟮I, I⟯ M} :
    φ ∈ compactlySupportedHamiltonianSubgroup σ hσ ↔
      σ.IsCompactlySupportedHamiltonianDiffeomorphism φ := Iff.rfl

/-- Inclusion $\mathrm{Ham}_c(M, \sigma) \le \mathrm{Ham}(M, \sigma)$. -/
theorem compactlySupportedHamiltonianSubgroup_le_hamiltonianSubgroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    compactlySupportedHamiltonianSubgroup σ hσ ≤ hamiltonianSubgroup σ hσ :=
  fun _ hφ ↦ hφ.isHamiltonianDiffeomorphism

/-- On a compact symplectic manifold, $\mathrm{Ham}_c(M, \sigma) = \mathrm{Ham}(M, \sigma)$. -/
theorem compactlySupportedHamiltonianSubgroup_eq_hamiltonianSubgroup [CompactSpace M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    compactlySupportedHamiltonianSubgroup σ hσ = hamiltonianSubgroup σ hσ :=
  le_antisymm (compactlySupportedHamiltonianSubgroup_le_hamiltonianSubgroup hσ)
    fun _ hφ ↦ IsCompactlySupportedHamiltonianDiffeomorphism.of_compactSpace hφ

/-- Every Hamiltonian diffeomorphism preserves $\sigma$:
$\mathrm{Ham}(M, \sigma) \le \mathrm{Symp}(M, \sigma)$. -/
theorem hamiltonianSubgroup_le_diffeomorphStabilizer
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    hamiltonianSubgroup σ hσ ≤ SmoothForm.diffeomorphStabilizer σ := by
  intro φ hφ
  rw [mem_hamiltonianSubgroup_iff, isHamiltonianDiffeomorphism_def] at hφ
  rcases hφ with ⟨H, hH, hcH, hφ⟩
  have hmem := timeDependentFlowDiffeomorph_hamiltonian_mem_diffeomorphStabilizer hσ hH hcH 0 1
  have heq : timeDependentFlowDiffeomorph hcH le_top
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (by simpa using hH))
      0 1 = φ := by
    ext x; rw [timeDependentFlowDiffeomorph_apply]; exact congrFun hφ x
  rwa [heq] at hmem

/-- Conjugating $\varphi \in \mathrm{Ham}(M, \sigma)$ by $\theta \in \mathrm{Symp}(M, \sigma)$
stays in $\mathrm{Ham}(M, \sigma)$. -/
theorem diffCongr_mem_hamiltonianSubgroup {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {θ φ : M ≃ₘ⟮I, I⟯ M} (hθ : θ ∈ SmoothForm.diffeomorphStabilizer σ)
    (hφ : φ ∈ hamiltonianSubgroup σ hσ) :
    Diffeomorph.diffCongr θ φ ∈ hamiltonianSubgroup σ hσ := by
  rw [mem_hamiltonianSubgroup_iff, isHamiltonianDiffeomorphism_def] at hφ ⊢
  rcases hφ with ⟨H, hH, hcH, hflow⟩
  obtain ⟨hHθ, hcHθ, hflowθ⟩ := conjHamiltonian_complete_and_flow hσ
    (SmoothForm.mem_diffeomorphStabilizer.mp hθ) hH hcH
  refine ⟨_, hHθ, hcHθ, hflowθ.trans (funext fun y ↦ ?_)⟩
  rw [Function.comp_apply, Function.comp_apply, hflow, Diffeomorph.diffCongr_apply_apply]

/-- Conjugating $\varphi \in \mathrm{Ham}_c(M, \sigma)$ by $\theta \in \mathrm{Symp}(M, \sigma)$
stays in $\mathrm{Ham}_c(M, \sigma)$. -/
theorem diffCongr_mem_compactlySupportedHamiltonianSubgroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {θ φ : M ≃ₘ⟮I, I⟯ M} (hθ : θ ∈ SmoothForm.diffeomorphStabilizer σ)
    (hφ : φ ∈ compactlySupportedHamiltonianSubgroup σ hσ) :
    Diffeomorph.diffCongr θ φ ∈ compactlySupportedHamiltonianSubgroup σ hσ := by
  rw [mem_compactlySupportedHamiltonianSubgroup_iff,
    isCompactlySupportedHamiltonianDiffeomorphism_iff] at hφ ⊢
  rcases hφ with ⟨H, hH, ⟨K, hK, hsupp⟩, hcH, hflow⟩
  obtain ⟨hHθ, hcHθ, hflowθ⟩ := conjHamiltonian_complete_and_flow hσ
    (SmoothForm.mem_diffeomorphStabilizer.mp hθ) hH hcH
  refine ⟨_, hHθ, ⟨θ '' K, hK.image θ.continuous, fun t y hy ↦ hsupp t (θ.symm y) fun hm ↦
    hy ⟨θ.symm y, hm, θ.apply_symm_apply y⟩⟩, hcHθ, hflowθ.trans (funext fun y ↦ ?_)⟩
  rw [Function.comp_apply, Function.comp_apply, hflow, Diffeomorph.diffCongr_apply_apply]

/-- $\mathrm{Ham}(M, \sigma)$ pulled back into $\mathrm{Symp}(M, \sigma)$ is a normal subgroup. -/
instance instNormalComapHamiltonianSubgroup {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    ((hamiltonianSubgroup σ hσ).comap (SmoothForm.diffeomorphStabilizer σ).subtype).Normal where
  conj_mem φ hφ θ := by
    rw [Subgroup.mem_comap]
    simpa [show θ.1 * φ.1 * θ.1⁻¹ = Diffeomorph.diffCongr θ.1 φ.1 by
      ext y; rw [Diffeomorph.diffCongr_apply_apply]; rfl] using
      diffCongr_mem_hamiltonianSubgroup hσ θ.2 hφ

/-- $\mathrm{Ham}_c(M, \sigma)$ pulled back into $\mathrm{Symp}(M, \sigma)$ is a normal subgroup. -/
instance instNormalComapCompactlySupportedHamiltonianSubgroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    ((compactlySupportedHamiltonianSubgroup σ hσ).comap
      (SmoothForm.diffeomorphStabilizer σ).subtype).Normal where
  conj_mem φ hφ θ := by
    rw [Subgroup.mem_comap]
    simpa [show θ.1 * φ.1 * θ.1⁻¹ = Diffeomorph.diffCongr θ.1 φ.1 by
      ext y; rw [Diffeomorph.diffCongr_apply_apply]; rfl] using
      diffCongr_mem_compactlySupportedHamiltonianSubgroup hσ θ.2 hφ

end HamiltonianSubgroups

/-! ### 3. Vanishing of Hamiltonian Flux, Flux Group `Γ_σ`, and Descended Flux Homomorphism -/

end TauCeti.SmoothTwoForm

section SymplecticDiffeotopyAndFlux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace TauCeti.Diffeotopy

/-- A smooth diffeotopy $\Phi \colon \mathrm{Diffeotopy}\;I\;\infty\;M$ is **symplectic** with
respect to a two-form $\sigma$ when every time slice $\Phi_t$ ($t \in [0, 1]$) preserves $\sigma$.
-/
def IsSymplectic (Φ : Diffeotopy I ∞ M) (σ : SmoothForm I M ℝ 2) : Prop :=
  ∀ t : unitInterval, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ

theorem isSymplectic_def (Φ : Diffeotopy I ∞ M) (σ : SmoothForm I M ℝ 2) :
    Φ.IsSymplectic σ ↔ ∀ t : unitInterval, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ :=
  Iff.rfl

@[simp] theorem isSymplectic_refl (σ : SmoothForm I M ℝ 2) :
    (Diffeotopy.refl I ∞ M).IsSymplectic σ := fun t ↦ by
  rw [Diffeotopy.timeSlice_refl]; exact (SmoothForm.diffeomorphStabilizer σ).one_mem

theorem IsSymplectic.final_mem {Φ : Diffeotopy I ∞ M} {σ : SmoothForm I M ℝ 2}
    (hΦ : Φ.IsSymplectic σ) : Φ.final ∈ SmoothForm.diffeomorphStabilizer σ := by
  rw [Diffeotopy.final_def]; exact hΦ 1

theorem IsSymplectic.trans {Φ Ψ : Diffeotopy I ∞ M} {σ : SmoothForm I M ℝ 2}
    (hΦ : Φ.IsSymplectic σ) (hΨ : Ψ.IsSymplectic σ) : (Φ.trans Ψ).IsSymplectic σ := fun t ↦ by
  rw [Diffeotopy.timeSlice_trans, ← Diffeomorph.mul_def]
  exact (SmoothForm.diffeomorphStabilizer σ).mul_mem (hΨ t) (hΦ t)

theorem IsSymplectic.symm {Φ : Diffeotopy I ∞ M} {σ : SmoothForm I M ℝ 2}
    (hΦ : Φ.IsSymplectic σ) : Φ.symm.IsSymplectic σ := fun t ↦ by
  rw [Diffeotopy.timeSlice_symm, ← Diffeomorph.inv_def]
  exact (SmoothForm.diffeomorphStabilizer σ).inv_mem (hΦ t)
end TauCeti.Diffeotopy
namespace TauCeti.SmoothTwoForm

/-- The **symplectic-isotopy subgroup** $\mathrm{Symp}_{\mathrm{iso}}(M, \sigma) \le
\mathrm{Diff}^\infty(M)$ of diffeomorphisms realized as the time-$1$ endpoint $\Phi.\mathrm{final}$
of a smooth symplectic diffeotopy $\Phi$. -/
def symplecticIsotopySubgroup (σ : SmoothTwoForm I M) : Subgroup (M ≃ₘ⟮I, I⟯ M) where
  carrier := {φ | ∃ Φ : Diffeotopy I ∞ M, Φ.IsSymplectic σ ∧ Φ.final = φ}
  one_mem' := ⟨Diffeotopy.refl I ∞ M, Diffeotopy.isSymplectic_refl σ, Diffeotopy.final_refl⟩
  mul_mem' := by
    rintro φ ψ ⟨Φ, hΦ, rfl⟩ ⟨Ψ, hΨ, rfl⟩
    refine ⟨Ψ.trans Φ, hΨ.trans hΦ, ?_⟩
    rw [Diffeotopy.final_trans, ← Diffeomorph.mul_def]
  inv_mem' := by
    rintro φ ⟨Φ, hΦ, rfl⟩
    refine ⟨Φ.symm, hΦ.symm, ?_⟩
    rw [Diffeotopy.final_symm, ← Diffeomorph.inv_def]

/-- Definitional formula for `TauCeti.SmoothTwoForm.symplecticIsotopySubgroup`. -/
theorem symplecticIsotopySubgroup_def (σ : SmoothTwoForm I M) :
    (symplecticIsotopySubgroup σ : Set (M ≃ₘ⟮I, I⟯ M)) =
      {φ | ∃ Φ : Diffeotopy I ∞ M, Φ.IsSymplectic σ ∧ Φ.final = φ} := rfl

@[simp, grind =]
theorem mem_symplecticIsotopySubgroup_iff {σ : SmoothTwoForm I M} {φ : M ≃ₘ⟮I, I⟯ M} :
    φ ∈ symplecticIsotopySubgroup σ ↔
      ∃ Φ : Diffeotopy I ∞ M, Φ.IsSymplectic σ ∧ Φ.final = φ := Iff.rfl

/-- Every element of $\mathrm{Symp}_{\mathrm{iso}}(M, \sigma)$ preserves $\sigma$. -/
theorem symplecticIsotopySubgroup_le_diffeomorphStabilizer (σ : SmoothTwoForm I M) :
    symplecticIsotopySubgroup σ ≤ SmoothForm.diffeomorphStabilizer σ := by
  rintro φ ⟨Φ, hΦ, rfl⟩; exact hΦ.final_mem

/-- Closed two-form bundled in `closedForms I M 2`. -/
abbrev toClosedForm (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) : closedForms I M 2 :=
  ⟨σ, (mem_closedForms I σ).mpr ((SmoothForm.isClosed_def σ).mp hσ)⟩

/-- The **flux group** $\Gamma_\sigma \le H^1_{\mathrm{dR}}(M)$ of a closed two-form $\sigma$,
consisting of the flux classes of all smooth symplectic loops ($\Phi.\mathrm{final} = 1$). -/
def fluxGroup (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) : AddSubgroup (deRhamCohomology I M 1) where
  carrier := {c | ∃ Φ : Diffeotopy I ∞ M, ∃ hΦ : Φ.IsSymplectic σ,
    Φ.final = 1 ∧ Φ.flux (toClosedForm σ hσ) hΦ.final_mem = c}
  zero_mem' := ⟨Diffeotopy.refl I ∞ M, Diffeotopy.isSymplectic_refl σ, Diffeotopy.final_refl,
    Diffeotopy.flux_refl _ _⟩
  add_mem' := by
    rintro c₁ c₂ ⟨Φ₁, hΦ₁, hfin₁, rfl⟩ ⟨Φ₂, hΦ₂, hfin₂, rfl⟩
    refine ⟨Φ₁.trans Φ₂, hΦ₁.trans hΦ₂, ?_, ?_⟩
    · rw [Diffeotopy.final_trans, ← Diffeomorph.mul_def, hfin₁, hfin₂, mul_one]
    · exact (Diffeotopy.flux_trans (Φ := Φ₁) (Ψ := Φ₂) (toClosedForm σ hσ) hΦ₁.final_mem
        hΦ₂.final_mem (hΦ₁.trans hΦ₂).final_mem).trans (add_comm _ _)
  neg_mem' := by
    rintro c ⟨Φ, hΦ, hfin, rfl⟩
    refine ⟨Φ.symm, hΦ.symm, ?_,
      Diffeotopy.flux_symm (Φ := Φ) (toClosedForm σ hσ) hΦ.final_mem hΦ.symm.final_mem⟩
    rw [Diffeotopy.final_symm, ← Diffeomorph.inv_def, hfin, inv_one]

/-- Definitional formula for `TauCeti.SmoothTwoForm.fluxGroup`. -/
theorem fluxGroup_def (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) :
    (fluxGroup σ hσ : Set (deRhamCohomology I M 1)) =
      {c | ∃ Φ : Diffeotopy I ∞ M, ∃ hΦ : Φ.IsSymplectic σ,
        Φ.final = 1 ∧ Φ.flux (toClosedForm σ hσ) hΦ.final_mem = c} := rfl

@[simp, grind =]
theorem mem_fluxGroup_iff {σ : SmoothTwoForm I M} {hσ : σ.IsClosed}
    {c : deRhamCohomology I M 1} :
    c ∈ fluxGroup σ hσ ↔
      ∃ Φ : Diffeotopy I ∞ M, ∃ hΦ : Φ.IsSymplectic σ,
        Φ.final = 1 ∧ Φ.flux (toClosedForm σ hσ) hΦ.final_mem = c := Iff.rfl

/-- Two smooth symplectic diffeotopies with the same final diffeomorphism have equal flux modulo
`fluxGroup σ hσ`. -/
theorem flux_mk_eq_of_final_eq {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    {Φ₁ Φ₂ : Diffeotopy I ∞ M} (hΦ₁ : Φ₁.IsSymplectic σ) (hΦ₂ : Φ₂.IsSymplectic σ)
    (hfin : Φ₁.final = Φ₂.final) :
    (QuotientAddGroup.mk (s := fluxGroup σ hσ)
        (Φ₁.flux (toClosedForm σ hσ) hΦ₁.final_mem)) =
      QuotientAddGroup.mk (s := fluxGroup σ hσ) (Φ₂.flux (toClosedForm σ hσ) hΦ₂.final_mem) := by
  rw [QuotientAddGroup.eq]
  refine ⟨Φ₁.symm.trans Φ₂, hΦ₁.symm.trans hΦ₂, ?_, ?_⟩
  · rw [Diffeotopy.final_trans, Diffeotopy.final_symm, ← Diffeomorph.mul_def,
      ← Diffeomorph.inv_def, hfin, mul_inv_cancel]
  · rw [Diffeotopy.flux_trans (Φ := Φ₁.symm) (Ψ := Φ₂) (toClosedForm σ hσ) hΦ₁.symm.final_mem
        hΦ₂.final_mem (hΦ₁.symm.trans hΦ₂).final_mem,
      Diffeotopy.flux_symm (Φ := Φ₁) (toClosedForm σ hσ) hΦ₁.final_mem hΦ₁.symm.final_mem,
      add_comm]

/-- The **descended flux homomorphism**
$\widetilde{\mathrm{Flux}}_\sigma \colon \mathrm{Symp}_{\mathrm{iso}}(M, \sigma) \to
\mathrm{Multiplicative}(H^1_{\mathrm{dR}}(M) / \Gamma_\sigma)$ sending $[\Phi_1]$ to
$\mathrm{Flux}_\sigma(\Phi) \bmod \Gamma_\sigma$. -/
def descendedFluxHom (σ : SmoothTwoForm I M) (hσ : σ.IsClosed) :
    symplecticIsotopySubgroup σ →* Multiplicative (deRhamCohomology I M 1 ⧸ fluxGroup σ hσ) where
  toFun φ := Multiplicative.ofAdd <|
    QuotientAddGroup.mk (s := fluxGroup σ hσ)
      (φ.2.choose.flux (toClosedForm σ hσ) φ.2.choose_spec.1.final_mem)
  map_one' := by
    rw [← ofAdd_zero]; congr 1
    simpa using flux_mk_eq_of_final_eq hσ (1 : symplecticIsotopySubgroup σ).2.choose_spec.1
      (Diffeotopy.isSymplectic_refl σ)
      ((1 : symplecticIsotopySubgroup σ).2.choose_spec.2.trans Diffeotopy.final_refl.symm)
  map_mul' φ ψ := by
    rw [← ofAdd_add]; congr 1
    let Φ := φ.2.choose; let Ψ := ψ.2.choose
    have hΦ : Φ.IsSymplectic σ := φ.2.choose_spec.1
    have hΨ : Ψ.IsSymplectic σ := ψ.2.choose_spec.1
    have hprod_fin : (φ * ψ).2.choose.final = (Ψ.trans Φ).final := by
      rw [(φ * ψ).2.choose_spec.2, Diffeotopy.final_trans, ← Diffeomorph.mul_def,
        φ.2.choose_spec.2, ψ.2.choose_spec.2]; rfl
    rw [flux_mk_eq_of_final_eq hσ (φ * ψ).2.choose_spec.1 (hΨ.trans hΦ) hprod_fin,
      Diffeotopy.flux_trans (Φ := Ψ) (Ψ := Φ) (toClosedForm σ hσ) hΨ.final_mem hΦ.final_mem
        (hΨ.trans hΦ).final_mem, QuotientAddGroup.mk_add]

/-- Evaluating `descendedFluxHom` on the endpoint of any smooth symplectic diffeotopy $\Phi$ gives
$\mathrm{Flux}_\sigma(\Phi) \bmod \Gamma_\sigma$. -/
@[simp, grind =]
theorem descendedFluxHom_apply_of_isSymplectic {σ : SmoothTwoForm I M} {hσ : σ.IsClosed}
    (Φ : Diffeotopy I ∞ M) {hΦ : Φ.IsSymplectic σ} :
    descendedFluxHom σ hσ ⟨Φ.final, Φ, hΦ, rfl⟩ =
      Multiplicative.ofAdd
        (QuotientAddGroup.mk (s := fluxGroup σ hσ) (Φ.flux (toClosedForm σ hσ) hΦ.final_mem)) := by
  change Multiplicative.ofAdd _ = Multiplicative.ofAdd _; congr 1
  exact flux_mk_eq_of_final_eq hσ
    (⟨Φ.final, Φ, hΦ, rfl⟩ : symplecticIsotopySubgroup σ).2.choose_spec.1
    hΦ (⟨Φ.final, Φ, hΦ, rfl⟩ : symplecticIsotopySubgroup σ).2.choose_spec.2

end TauCeti.SmoothTwoForm

end SymplecticDiffeotopyAndFlux

section HamiltonianFluxVanishing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Derivative of `Subtype.val : unitInterval → ℝ` on the unit tangent vector `1`. -/
private theorem mfderiv_subtypeVal_unitInterval_one (t : unitInterval) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) t (1 : TangentSpace (𝓡∂ 1) t) = 1 := by
  rw [← mfderivWithin_comp_projIcc_one (x := (0 : ℝ)) (y := (1 : ℝ))
    (f := (Subtype.val : unitInterval → ℝ)) (w := t)]
  have heq : (Subtype.val ∘ projIcc 0 1 zero_le_one : ℝ → ℝ) =ᶠ[𝓝[Icc 0 1] (t : ℝ)] id :=
    eventually_of_mem self_mem_nhdsWithin fun s hs' ↦
      congrArg Subtype.val (projIcc_of_mem zero_le_one hs')
  rw [heq.mfderivWithin_eq (congrArg Subtype.val (projIcc_of_mem zero_le_one t.2)),
    mfderivWithin_id (uniqueDiffOn_Icc zero_lt_one _ t.2).uniqueMDiffWithinAt]; rfl

namespace TauCeti.SmoothTwoForm

/-- The smooth symplectic diffeotopy generated by a complete smooth time-dependent Hamiltonian $H$
on $(M, \sigma)$. -/
def hamiltonianDiffeotopy {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t))) :
    Diffeotopy I ∞ M :=
  Symplectic.diffeotopyOfTimeDependentFlow hc
    (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl (by simpa using hH))

/-- Definitional formula for `TauCeti.SmoothTwoForm.hamiltonianDiffeotopy`. -/
theorem hamiltonianDiffeotopy_def {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t))) :
    hamiltonianDiffeotopy hσ hH hc =
      Symplectic.diffeotopyOfTimeDependentFlow hc
        (hσ.contMDiff_hamiltonianVectorField_uncurry le_rfl (by simpa using hH)) := rfl

theorem isSymplectic_hamiltonianDiffeotopy {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t))) :
    (hamiltonianDiffeotopy hσ.isNondegenerate hH hc).IsSymplectic σ := fun t ↦ by
  have heq : (hamiltonianDiffeotopy hσ.isNondegenerate hH hc).timeSlice t =
      timeDependentFlowDiffeomorph hc le_top
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (by simpa using hH))
        0 (t : ℝ) := by
    ext x
    rw [Diffeotopy.timeSlice_apply, hamiltonianDiffeotopy_def,
      Symplectic.diffeotopyOfTimeDependentFlow_apply, timeDependentFlowDiffeomorph_apply]
  rw [heq]
  exact timeDependentFlowDiffeomorph_hamiltonian_mem_diffeomorphStabilizer hσ hH hc 0 (t : ℝ)

/-- **Exactness of the Hamiltonian flux one-form.** For any complete smooth time-dependent
Hamiltonian $H$ on a symplectic manifold $(M, \sigma)$, the flux one-form of
`hamiltonianDiffeotopy` is exact (`fluxForm ∈ exactForms I M 1`). -/
theorem fluxForm_hamiltonianDiffeotopy_mem_exactForms
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t))) :
    (hamiltonianDiffeotopy hσ.isNondegenerate hH hc).fluxForm σ ∈ exactForms I M 1 := by
  let Φ := hamiltonianDiffeotopy hσ.isNondegenerate hH hc
  let XH := fun u ↦ σ.hamiltonianVectorField (H u)
  have hXH := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl
    (by simpa using hH)
  let F : ℝ × M → M := fun p ↦ timeDependentFlowOf XH 0 p.1 p.2
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F :=
    (contMDiff_timeDependentFlowOf hc le_top hXH).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  let f : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯ :=
    ⟨fun p ↦ H p.1 (F p), hH.comp (contMDiff_fst.prodMk hF)⟩
  let dt : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 :=
    SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm
  let η₀ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1 := SmoothForm.funSMulₗ f dt
  let κ : M × unitInterval → ℝ × M := fun q ↦ ((q.2 : ℝ), q.1)
  have hκ : ContMDiff (I.prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod I) ∞ κ :=
    ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_snd).prodMk contMDiff_fst
  let η : SmoothForm (I.prod (𝓡∂ 1)) (M × unitInterval) ℝ 1 := SmoothForm.mpullback κ hκ η₀
  have hkill_ambient (p : ℝ × M) (u : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
      (SmoothForm.mpullback F hF σ + mextDerivₗ (𝓘(ℝ, ℝ).prod I) 1 η₀).1 p
        ![((1 : ℝ), (0 : E)), u] = 0 := by
    have hdt0 : mextDeriv dt.1 = 0 := by
      rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback,
        (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp SmoothForm.isClosed_realLineCoordForm,
        map_zero, Submodule.coe_zero]
    have hdt_eval (v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
        (dt.1 p ![v] : ℝ) =
          NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
      dsimp only [dt]
      rw [SmoothForm.mpullback_fst_apply, SmoothForm.realLineCoordForm_apply,
        NormedSpace.fromTangentSpace_apply]
      simp only [Matrix.cons_val_zero]; rfl
    have hη_coe : η₀.1 = fun q : ℝ × M ↦ f q • dt.1 q := by rw [SmoothForm.coe_funSMulₗ]
    have hdf (v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
        mvfderiv (𝓘(ℝ, ℝ).prod I) f p v =
          NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 *
              deriv (fun s ↦ H s (F p)) p.1 +
            mvfderiv I (H p.1) (F p) (mfderiv (𝓘(ℝ, ℝ).prod I) I F p v) := by
      let s₀ : ℝ := NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1
      let wF : E := mfderiv (𝓘(ℝ, ℝ).prod I) I F p v
      have hf_eq : (f : ℝ × M → ℝ) = Function.uncurry H ∘ fun q : ℝ × M ↦ (q.1, F q) := rfl
      have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
          (fun q : ℝ × M ↦ (q.1, F q)) p :=
        mdifferentiableAt_fst.prodMk (hF.mdifferentiable (by simp) p)
      have hHp : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (Function.uncurry H) (p.1, F p) :=
        hH.mdifferentiable (by simp) _
      have hsplit := mfderiv_prod_eq_add_apply (v := ((s₀, wF) : ℝ × E)) hHp
      have htH : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s ↦ H s (F p)) p.1 (s₀ : TangentSpace 𝓘(ℝ, ℝ) p.1) =
          s₀ * deriv (fun s ↦ H s (F p)) p.1 := by
        have hslice_H : ContDiff ℝ ∞ (fun s ↦ H s (F p)) :=
          (hH.comp (contMDiff_id.prodMk (contMDiff_const (c := F p)))).contDiff
        have hmfd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun s ↦ H s (F p)) p.1 : ℝ →L[ℝ] ℝ) =
            ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun s ↦ H s (F p)) p.1) :=
          (hslice_H.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.hasMFDerivAt.mfderiv
        exact (DFunLike.congr_fun hmfd s₀).trans (smul_eq_mul (α := ℝ) s₀ _)
      have hcomp_v : mvfderiv (𝓘(ℝ, ℝ).prod I) f p v =
          mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (Function.uncurry H) (p.1, F p) ((s₀, wF) : ℝ × E) := by
        rw [hf_eq, mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply p hHp hg,
          mfderiv_prodMk mdifferentiableAt_fst (hF.mdifferentiable (by simp) p), mfderiv_fst]
        simp only [s₀, wF, Manifold.tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply]
        rfl
      exact hcomp_v.trans (hsplit.trans (congrArg₂ (· + ·) htH
        (mvfderiv_apply_eq_mfderiv_apply (f := H p.1) (x := F p) (v := wF)).symm))
    have hdF_10 : mfderiv (𝓘(ℝ, ℝ).prod I) I F p ((1 : ℝ), (0 : E)) = XH p.1 (F p) := by
      have hd := (hasMFDerivAt_timeDependentFlowOf (X := XH) (s := 0) (t := p.1) (x := p.2)
        (hXH.of_le (by simp))
        (mem_timeDependentFlowDomain.mpr (hc.mem_flowDomain (p.1 - 0) (0, p.2)))).mfderiv
      have hcomp := mfderiv_comp p.1 (hF.mdifferentiable (by simp) (p.1, p.2))
        ((contMDiff_id.prodMk (contMDiff_const (c := p.2)) : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
          fun s : ℝ ↦ (s, p.2)).mdifferentiable (by simp) p.1)
      have h1 := DFunLike.congr_fun (hd.symm.trans hcomp) (1 : ℝ)
      have h1_rhs : ((1 : ℝ →L[ℝ] ℝ).smulRight (XH p.1 (F p))) (1 : ℝ) = XH p.1 (F p) := by
        rw [ContinuousLinearMap.smulRight_apply]; exact one_smul ℝ _
      have h1_arg : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun s : ℝ ↦ (s, p.2)) p.1 (1 : ℝ) =
          ((1 : ℝ), (0 : E)) := by
        have hmk := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := p.1))
          (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (c := p.2))
        exact (DFunLike.congr_fun hmk (1 : ℝ)).trans
          (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl))
      exact (congrArg (mfderiv (𝓘(ℝ, ℝ).prod I) I F p) h1_arg).symm.trans (h1.symm.trans h1_rhs)
    let w₀ : TangentSpace (𝓘(ℝ, ℝ).prod I) p := ((1 : ℝ), (0 : E))
    have hself_H := (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField
      (H p.1)).mvfderiv_apply_self
    have hw₀_fst :
        NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p w₀).1 = 1 := by
      rw [Manifold.tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply]
    change ((SmoothForm.mpullback F hF σ + mextDerivₗ (𝓘(ℝ, ℝ).prod I) 1 η₀).1 p ![w₀, u] : ℝ) = 0
    rw [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback, hdF_10,
      hσ.isNondegenerate.eval₂_hamiltonianVectorField, mextDerivₗ_apply, hη_coe,
      mextDeriv_fun_smul_apply (f.contMDiff.mdifferentiable (by simp) p) (dt.mdifferentiableAt p),
      hdt0, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    change mvfderiv I (H p.1) (F p) (mfderiv (𝓘(ℝ, ℝ).prod I) I F p u) +
      (mvfderiv (𝓘(ℝ, ℝ).prod I) f p w₀ * (dt.1 p ![u] : ℝ) -
        mvfderiv (𝓘(ℝ, ℝ).prod I) f p u * (dt.1 p ![w₀] : ℝ) + f p * 0) = 0
    rw [mul_zero, add_zero, hdt_eval, hdt_eval, hdf, hdf, hw₀_fst, hdF_10, hself_H]
    ring
  have hFκ : SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ =
      SmoothForm.mpullback κ hκ (SmoothForm.mpullback F hF σ) := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
    congr 1; funext q; dsimp only [Φ]
    rw [Diffeotopy.cylinderMap_apply, hamiltonianDiffeotopy_def,
      Symplectic.diffeotopyOfTimeDependentFlow_apply]; rfl
  have hsum0 : homotopyOperator
      (SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ +
        mextDerivₗ (I.prod (𝓡∂ 1)) 1 η).1 = 0 := by
    funext x
    refine homotopyOperator_apply_eq_zero fun t v ↦ ?_
    have hpull_sum : SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ +
        mextDerivₗ (I.prod (𝓡∂ 1)) 1 η =
        SmoothForm.mpullback κ hκ
          (SmoothForm.mpullback F hF σ + mextDerivₗ (𝓘(ℝ, ℝ).prod I) 1 η₀) := by
      rw [map_add, SmoothForm.mextDerivₗ_mpullback, ← hFκ]
    rw [hpull_sum, SmoothForm.mpullback_apply]
    let e01 : TangentSpace (I.prod (𝓡∂ 1)) (x, t) :=
      ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))
    have hdκ_01 : mfderiv (I.prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod I) κ (x, t) e01 =
        ((1 : ℝ), (0 : E)) := by
      have hsnd : MDifferentiableAt (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
          ((Subtype.val : unitInterval → ℝ) ∘ Prod.snd) (x, t) :=
        ((contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := 1)).mdifferentiable
          one_ne_zero t).comp (x, t) mdifferentiableAt_snd
      have hκ_eq : κ = fun q : M × unitInterval ↦
          (((Subtype.val : unitInterval → ℝ) ∘ Prod.snd) q, Prod.fst q) := rfl
      rw [hκ_eq, mfderiv_prodMk hsnd mdifferentiableAt_fst]
      have h1_val : (mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
            ((Subtype.val : unitInterval → ℝ) ∘ Prod.snd) (x, t)) e01 = 1 := by
        rw [mfderiv_comp_apply (x, t)
          ((contMDiff_subtypeVal_Icc (x := 0) (y := 1) (n := 1)).mdifferentiable one_ne_zero t)
          mdifferentiableAt_snd, mfderiv_snd]
        exact mfderiv_subtypeVal_unitInterval_one t
      have h2_val : (mfderiv (I.prod (𝓡∂ 1)) I Prod.fst (x, t)) e01 = (0 : E) := by
        rw [mfderiv_fst]; rfl
      exact Prod.ext h1_val h2_val
    have hvec : (fun i : Fin 2 ↦ mfderiv (I.prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod I) κ (x, t)
        (Matrix.vecCons e01 v i)) =
        ![((1 : ℝ), (0 : E)), mfderiv (I.prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod I) κ (x, t) (v 0)] := by
      ext i; fin_cases i
      · exact hdκ_01
      · rfl
    rw [hvec]; exact hkill_ambient (κ (x, t)) _
  have hslice_η (c : unitInterval) (x : M) :
      mpullback I (I.prod (𝓡∂ 1)) (fun y ↦ (y, c)) η.1 x = 0 := by
    ext w
    rw [← SmoothForm.coe_mpullback (fun y : M ↦ (y, c)) (contMDiff_id.prodMk contMDiff_const),
      show SmoothForm.mpullback (fun y : M ↦ (y, c)) (contMDiff_id.prodMk contMDiff_const) η =
        SmoothForm.mpullback (Prod.mk (c : ℝ)) (contMDiff_const.prodMk contMDiff_id) η₀ by
        rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]; rfl]
    have hdt_slice : SmoothForm.mpullback (Prod.mk (c : ℝ))
        (contMDiff_const.prodMk contMDiff_id) dt = 0 := by
      have hcomp_dt : SmoothForm.mpullback (Prod.mk (c : ℝ))
          (contMDiff_const.prodMk contMDiff_id) dt =
          SmoothForm.mpullback (fun _ : M ↦ (c : ℝ)) contMDiff_const
            SmoothForm.realLineCoordForm := by
        dsimp only [dt]; rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]; rfl
      rw [hcomp_dt]; apply Subtype.ext; funext z; ext v
      simp [SmoothForm.realLineCoordForm_apply]; rfl
    have hpull_smul : (SmoothForm.mpullback (Prod.mk (c : ℝ))
        (contMDiff_const.prodMk contMDiff_id) η₀).1 x =
        f ((c : ℝ), x) • (SmoothForm.mpullback (Prod.mk (c : ℝ))
          (contMDiff_const.prodMk contMDiff_id) dt).1 x := by
      dsimp only [η₀]
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_funSMulₗ,
        mpullback_fun_smul]
    rw [hpull_smul, hdt_slice, Submodule.coe_zero, Pi.zero_apply, smul_zero,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := ∞) (by simp)
  let g0 : SmoothForm I M ℝ 0 :=
    ⟨homotopyOperator η.1, (IsSmoothForm.homotopyOperator η.isSmoothForm).mem_smoothBundleForms⟩
  have hhom (x : M) :
      mextDeriv (homotopyOperator η.1) x + homotopyOperator (mextDeriv η.1) x = 0 := by
    rw [mextDeriv_homotopyOperator_add_homotopyOperator_mextDeriv (η.isSmoothForm.of_le (by simp))
      x, hslice_η 1 x, hslice_η 0 x, sub_self]
  have hflux_eq : Φ.fluxForm σ = mextDerivₗ I 0 g0 := by
    apply Subtype.ext; funext x
    have hadd_x := congrFun hsum0 x
    rw [Submodule.coe_add, homotopyOperator_add
      ((SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ).isSmoothForm.of_le (by simp))
      ((mextDerivₗ (I.prod (𝓡∂ 1)) 1 η).isSmoothForm.of_le (by simp)),
      Pi.add_apply, mextDerivₗ_apply] at hadd_x
    rw [Diffeotopy.coe_fluxForm, mextDerivₗ_apply, eq_neg_of_add_eq_zero_left hadd_x,
      eq_neg_of_add_eq_zero_right (hhom x), neg_neg]
  rw [hflux_eq, exactForms_succ]
  exact LinearMap.mem_range_self _ g0

/-- **Vanishing of Hamiltonian flux.** Every complete smooth time-dependent Hamiltonian generates a
symplectic diffeotopy with zero flux in $H^1_{\mathrm{dR}}(M)$. -/
@[simp]
theorem flux_hamiltonianDiffeotopy {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {H : ℝ → M → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry H))
    (hc : IsCompleteVectorField
      (timeDependentSuspensionField fun t ↦ σ.hamiltonianVectorField (H t))) :
    (hamiltonianDiffeotopy hσ.isNondegenerate hH hc).flux (toClosedForm σ hσ.isClosed)
        (isSymplectic_hamiltonianDiffeotopy hσ hH hc).final_mem = 0 := by
  rw [Diffeotopy.flux_def, deRhamCohomology.mk_eq_zero_iff]
  exact fluxForm_hamiltonianDiffeotopy_mem_exactForms hσ hH hc

/-- Every Hamiltonian diffeomorphism lies in $\mathrm{Symp}_{\mathrm{iso}}(M, \sigma)$. -/
theorem hamiltonianSubgroup_le_symplecticIsotopySubgroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) :
    hamiltonianSubgroup σ hσ ≤ symplecticIsotopySubgroup σ := by
  intro φ hφ
  rw [mem_hamiltonianSubgroup_iff, isHamiltonianDiffeomorphism_def] at hφ
  rcases hφ with ⟨H, hH, hcH, hφ⟩
  refine ⟨hamiltonianDiffeotopy hσ.isNondegenerate hH hcH,
    isSymplectic_hamiltonianDiffeotopy hσ hH hcH, ?_⟩
  ext x
  rw [Diffeotopy.final_apply, hamiltonianDiffeotopy_def,
    Symplectic.diffeotopyOfTimeDependentFlow_apply]
  exact congrFun hφ x

/-- `descendedFluxHom` vanishes on every Hamiltonian diffeomorphism (`= 1` in `Multiplicative`). -/
theorem descendedFluxHom_mem_hamiltonianSubgroup
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {φ : M ≃ₘ⟮I, I⟯ M}
    (hφ : φ ∈ hamiltonianSubgroup σ hσ) :
    descendedFluxHom σ hσ.isClosed
        ⟨φ, hamiltonianSubgroup_le_symplecticIsotopySubgroup hσ hφ⟩ = 1 := by
  have hφ' := (isHamiltonianDiffeomorphism_def σ φ).mp (mem_hamiltonianSubgroup_iff.mp hφ)
  rcases hφ' with ⟨H, hH, hcH, hflow⟩
  let Φ := hamiltonianDiffeotopy hσ.isNondegenerate hH hcH
  have hfin : Φ.final = φ := by
    ext x; dsimp only [Φ]
    rw [Diffeotopy.final_apply, hamiltonianDiffeotopy_def,
      Symplectic.diffeotopyOfTimeDependentFlow_apply]
    exact congrFun hflow x
  have hΦ : Φ.IsSymplectic σ := isSymplectic_hamiltonianDiffeotopy hσ hH hcH
  have heq : (⟨φ, hamiltonianSubgroup_le_symplecticIsotopySubgroup hσ hφ⟩ :
      symplecticIsotopySubgroup σ) = ⟨Φ.final, Φ, hΦ, rfl⟩ := Subtype.ext hfin.symm
  rw [heq, descendedFluxHom_apply_of_isSymplectic (hσ := hσ.isClosed) Φ (hΦ := hΦ),
    flux_hamiltonianDiffeotopy hσ hH hcH, QuotientAddGroup.mk_zero, ofAdd_zero]
end TauCeti.SmoothTwoForm
end HamiltonianFluxVanishing
namespace Symplectic
section CylinderNonHamiltonianWitness
variable (T : ℝ) [Fact (0 < T)]

/-- Smooth symplectic diffeotopy $(t, (q, p)) \mapsto (q, p + t c)$ realizing the vertical momentum
shift `PaperLib.Symplectic.cylinderMomentumShift T c` on
$(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$. -/
def cylinderMomentumShiftDiffeotopy (c : ℝ) :
    Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (AddCircle T × ℝ) where
  toDiffeomorph :=
    { toFun p := (p.1, (p.2.1, p.2.2 + (p.1 : ℝ) * c))
      invFun p := (p.1, (p.2.1, p.2.2 - (p.1 : ℝ) * c))
      left_inv p := by ext <;> simp
      right_inv p := by ext <;> simp
      contMDiff_toFun := contMDiff_fst.prodMk <| (contMDiff_fst.comp contMDiff_snd).prodMk <|
        (contMDiff_snd.comp contMDiff_snd).add <|
          ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst).mul contMDiff_const
      contMDiff_invFun := contMDiff_fst.prodMk <| (contMDiff_fst.comp contMDiff_snd).prodMk <|
        (contMDiff_snd.comp contMDiff_snd).sub <|
          ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst).mul contMDiff_const }
  fst_apply _ := rfl
  snd_apply_zero' z := Prod.ext rfl (show z.2 + (0 : ℝ) * c = z.2 by ring)

@[simp, grind =] theorem timeSlice_cylinderMomentumShiftDiffeotopy (c : ℝ) (t : unitInterval) :
    (cylinderMomentumShiftDiffeotopy T c).timeSlice t =
      PaperLib.Symplectic.cylinderMomentumShift T ((t : ℝ) * c) := by
  ext z <;>
    (rw [Diffeotopy.timeSlice_apply, Diffeotopy.coe_apply,
      PaperLib.Symplectic.cylinderMomentumShift_apply]; rfl)

@[simp, grind =] theorem final_cylinderMomentumShiftDiffeotopy (c : ℝ) :
    (cylinderMomentumShiftDiffeotopy T c).final =
      PaperLib.Symplectic.cylinderMomentumShift T c := by
  rw [Diffeotopy.final_def, timeSlice_cylinderMomentumShiftDiffeotopy,
    show ((1 : unitInterval) : ℝ) * c = c from one_mul c]

theorem isSymplectic_cylinderMomentumShiftDiffeotopy (c : ℝ) :
    (cylinderMomentumShiftDiffeotopy T c).IsSymplectic
      (-mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (PaperLib.Symplectic.cylinderLiouvilleForm T)) :=
  fun t ↦ by
    rw [timeSlice_cylinderMomentumShiftDiffeotopy]
    exact PaperLib.Symplectic.cylinderMomentumShift_mem_diffeomorphStabilizer T ((t : ℝ) * c)

/-- Every vertical momentum shift `PaperLib.Symplectic.cylinderMomentumShift T c` lies in the
symplectic-isotopy subgroup of $(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$. -/
theorem cylinderMomentumShift_mem_symplecticIsotopySubgroup (c : ℝ) :
    PaperLib.Symplectic.cylinderMomentumShift T c ∈ SmoothTwoForm.symplecticIsotopySubgroup
      (-mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (PaperLib.Symplectic.cylinderLiouvilleForm T)) :=
  ⟨cylinderMomentumShiftDiffeotopy T c, isSymplectic_cylinderMomentumShiftDiffeotopy T c,
    final_cylinderMomentumShiftDiffeotopy T c⟩

/-- For any exact two-form $\sigma = -d\theta$, the flux group $\Gamma_{-d\theta}$ is trivial. -/
theorem fluxGroup_neg_mextDerivₗ_eq_bot {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : SmoothForm I M ℝ 1) :
    SmoothTwoForm.fluxGroup (-mextDerivₗ I 1 θ) (SmoothForm.isClosed_mextDerivₗ θ).neg = ⊥ := by
  rw [eq_bot_iff]; rintro c ⟨Φ, hΦ, hfin, rfl⟩; rw [AddSubgroup.mem_bot]
  exact (PaperLib.Symplectic.Diffeotopy.final_mem_exactSymplectomorphismSubgroup_iff_flux_eq_zero
    Φ θ hΦ.final_mem).mp (hfin ▸ (PaperLib.Symplectic.exactSymplectomorphismSubgroup θ).one_mem)

/-- For every $c \ne 0$, the vertical momentum shift $\psi_c(q, p) = (q, p + c)$ on
$(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$ is symplectically isotopic to the identity with
nonzero descended flux, and therefore is **not** a Hamiltonian diffeomorphism. -/
theorem cylinderMomentumShift_notMem_hamiltonianSubgroup {c : ℝ} (hc : c ≠ 0) :
    PaperLib.Symplectic.cylinderMomentumShift T c ∉ SmoothTwoForm.hamiltonianSubgroup
      (-mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (PaperLib.Symplectic.cylinderLiouvilleForm T))
      (PaperLib.Symplectic.isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm T) := by
  intro hham
  let σT := -mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 (PaperLib.Symplectic.cylinderLiouvilleForm T)
  have hσT := PaperLib.Symplectic.isSymplectic_neg_mextDerivₗ_cylinderLiouvilleForm T
  have hdesc0 := SmoothTwoForm.descendedFluxHom_mem_hamiltonianSubgroup hσT hham
  let Φ := cylinderMomentumShiftDiffeotopy T c
  have hΦ : Φ.IsSymplectic σT := isSymplectic_cylinderMomentumShiftDiffeotopy T c
  have hfin : Φ.final = PaperLib.Symplectic.cylinderMomentumShift T c :=
    final_cylinderMomentumShiftDiffeotopy T c
  have hmem_eq : (⟨PaperLib.Symplectic.cylinderMomentumShift T c,
      SmoothTwoForm.hamiltonianSubgroup_le_symplecticIsotopySubgroup hσT hham⟩ :
        SmoothTwoForm.symplecticIsotopySubgroup σT) = ⟨Φ.final, Φ, hΦ, rfl⟩ := Subtype.ext hfin.symm
  rw [hmem_eq, SmoothTwoForm.descendedFluxHom_apply_of_isSymplectic (hσ := hσT.isClosed) Φ
    (hΦ := hΦ)] at hdesc0
  have hquot0 : QuotientAddGroup.mk (s := SmoothTwoForm.fluxGroup σT hσT.isClosed)
      (Φ.flux (SmoothTwoForm.toClosedForm σT hσT.isClosed) hΦ.final_mem) = 0 :=
    Multiplicative.toAdd.injective hdesc0
  rw [QuotientAddGroup.eq_zero_iff, fluxGroup_neg_mextDerivₗ_eq_bot, AddSubgroup.mem_bot] at hquot0
  have hex : Φ.final ∈ PaperLib.Symplectic.exactSymplectomorphismSubgroup
      (PaperLib.Symplectic.cylinderLiouvilleForm T) :=
    (PaperLib.Symplectic.Diffeotopy.final_mem_exactSymplectomorphismSubgroup_iff_flux_eq_zero
      Φ (PaperLib.Symplectic.cylinderLiouvilleForm T) hΦ.final_mem).mpr hquot0
  rw [hfin,
    PaperLib.Symplectic.cylinderMomentumShift_mem_exactSymplectomorphismSubgroup_iff] at hex
  exact hc hex
end CylinderNonHamiltonianWitness
end Symplectic
end
