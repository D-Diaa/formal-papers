module

public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import PaperLib.Geometry.Poisson.Metriplectic.Basic
public import PaperLib.Geometry.Poisson.Metriplectic.FiberDerivative
public import TauCeti.Geometry.Contact.OneJet
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Topology.FiberBundle.Separation

import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# One-Jet Metriplectic Structures and Thermodynamic Consistency

On the scalar one-jet bundle `J¹N = CotangentBundle I N × ℝ` of a smooth Riemannian manifold
`(N, g)`, this module constructs the canonical coordinate-free metriplectic system whose entropy is
the vertical contact coordinate `z`:

1. `PaperLib.Metriplectic.oneJetCoordZ` and `PaperLib.Metriplectic.oneJetSlice`.
2. `PaperLib.Metriplectic.oneJetVerticalVec`,
   `PaperLib.Metriplectic.reebVectorField_contactization_liouvilleForm`, and
   `PaperLib.Metriplectic.oneJetZDeriv`.
3. `PaperLib.Metriplectic.oneJetPoissonBracket`,
   `PaperLib.Metriplectic.isPoissonBracket_oneJetPoissonBracket`, and
   `PaperLib.Metriplectic.oneJetCoordZ_mem_poissonCenter`.
4. `PaperLib.Metriplectic.oneJetReebBideriv` (`∂_z ⊗ ∂_z`) and
   `PaperLib.Metriplectic.oneJetFiberMetricBideriv` (`σ_g`).
5. `PaperLib.Metriplectic.oneJetMetriplecticFourBracket` (`σ_g ⊙ μ`),
   `PaperLib.Metriplectic.oneJetMetriplecticVectorField`, the splitting
   `PaperLib.Metriplectic.oneJetMetriplecticVectorField_apply`, First and Second Laws along
   integral curves (including strict derivative positivity off `d^{fib} H = 0`), and general
   Darboux-chart equations of motion. (Euclidean `Fin n` specialization and the `Fin 1` witness
   live in `PaperLib.Geometry.Poisson.Metriplectic.EuclideanOneJet`.)

All definitions and results are formalized under standard Lean axioms.

## References

- Philip J. Morrison, *A paradigm for joined Hamiltonian and dissipative systems*, Physica D:
  Nonlinear Phenomena 18 (1986), no. 1–3, 410–419, DOI `10.1016/0167-2789(86)90209-5`.
- Miroslav Grmela, *Bracket formulation of dissipative fluid mechanics equations*, Physics Letters A
  102 (1984), no. 8, 355–358, DOI `10.1016/0375-9601(84)90297-4`.
- Partha Guha, *Metriplectic structure, Leibniz dynamics and dissipative systems*, Journal of
  Mathematical Analysis and Applications 326 (2006), no. 1, 121–136,
  DOI `10.1016/j.jmaa.2006.02.023`.
- Hans Christian Öttinger, *Beyond Equilibrium Thermodynamics*, Wiley, 2005,
  DOI `10.1002/0471727903`.
- D. J. Saunders, *The Geometry of Jet Bundles*, London Mathematical Society Lecture Note Series,
  vol. 142, Cambridge University Press, 1989, DOI `10.1017/cbo9780511526411`.
-/

public section

noncomputable section

namespace PaperLib.Metriplectic

open Bundle FiberBundle Filter Manifold Set TauCeti TauCeti.CotangentBundle
open scoped ContDiff Manifold Topology

/-! ### Canonical one-jet coordinate and slice API -/

section CoordAndSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

local notation "MJ¹" =>
  ModelWithCorners.prod (ModelWithCorners.prod I 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
local notation "J¹" => CotangentBundle I N × ℝ

variable (N) in
/-- The canonical vertical contact coordinate `z : (p, t) ↦ t` on `J¹N = CotangentBundle I N × ℝ`
as a smooth function. -/
def oneJetCoordZ : C^∞⟮MJ¹, J¹; ℝ⟯ := ⟨fun q ↦ q.2, contMDiff_snd⟩

/-- Definitional formula for `PaperLib.Metriplectic.oneJetCoordZ`. -/
theorem oneJetCoordZ_def :
    (oneJetCoordZ I N : J¹ → ℝ) = Prod.snd := by rfl

/-- Pointwise evaluation of `PaperLib.Metriplectic.oneJetCoordZ`. -/
@[simp, grind =]
theorem oneJetCoordZ_apply (q : J¹) : oneJetCoordZ I N q = q.2 := by rfl

variable {I} in
/-- The `t`-slice `p ↦ f (p, t)` on `CotangentBundle I N` of a smooth function `f` on `J¹N`. -/
def oneJetSlice (f : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯ :=
  ⟨fun p ↦ f (p, t), f.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩

/-- Definitional expansion of `PaperLib.Metriplectic.oneJetSlice`. -/
theorem oneJetSlice_def (f : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    (oneJetSlice f t : CotangentBundle I N → ℝ) = fun p ↦ f (p, t) := by rfl

/-- Pointwise evaluation of `PaperLib.Metriplectic.oneJetSlice`. -/
@[simp, grind =]
theorem oneJetSlice_apply (f : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) (p : CotangentBundle I N) :
    oneJetSlice f t p = f (p, t) := by rfl

/-- Every `t`-slice of `oneJetCoordZ` is the constant function `t`. -/
@[simp] theorem oneJetSlice_oneJetCoordZ (t : ℝ) :
    oneJetSlice (oneJetCoordZ I N) t =
      algebraMap ℝ C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯ t := by ext p; rfl

/-- `oneJetSlice` preserves addition. -/
@[simp] theorem oneJetSlice_add (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    oneJetSlice (f + g) t = oneJetSlice f t + oneJetSlice g t := by ext p; rfl

/-- `oneJetSlice` preserves negation. -/
@[simp] theorem oneJetSlice_neg (f : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    oneJetSlice (-f) t = -oneJetSlice f t := by ext p; rfl

/-- `oneJetSlice` preserves subtraction. -/
@[simp] theorem oneJetSlice_sub (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    oneJetSlice (f - g) t = oneJetSlice f t - oneJetSlice g t := by ext p; rfl

/-- `oneJetSlice` commutes with real scalar multiplication. -/
@[simp] theorem oneJetSlice_const_smul (c : ℝ) (f : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    oneJetSlice (c • f) t = c • oneJetSlice f t := by ext p; rfl

/-- `oneJetSlice` preserves multiplication. -/
@[simp] theorem oneJetSlice_mul (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    oneJetSlice (f * g) t = oneJetSlice f t * oneJetSlice g t := by ext p; rfl

/-- `oneJetSlice` preserves scalar constants `algebraMap ℝ _ c`. -/
@[simp] theorem oneJetSlice_algebraMap (c t : ℝ) :
    oneJetSlice (algebraMap ℝ C^∞⟮MJ¹, J¹; ℝ⟯ c) t =
      algebraMap ℝ C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯ c := by ext p; rfl

/-- `oneJetSlice` of a smooth function pulled back from `CotangentBundle I N` recovers it. -/
@[simp] theorem oneJetSlice_comp_fst (g : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯)
    (t : ℝ) : oneJetSlice (g.comp ⟨Prod.fst, contMDiff_fst⟩) t = g := by ext p; rfl

end CoordAndSlice

/-! ### Vertical Reeb vector field and derivation `∂_z` -/

section ReebAndZDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "MJ¹" =>
  ModelWithCorners.prod (ModelWithCorners.prod I 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
local notation "J¹" => CotangentBundle I N × ℝ

/-- The canonical vertical vector field `∂_z` on `J¹N = CotangentBundle I N × ℝ`. -/
def oneJetVerticalVec (q : J¹) : TangentSpace MJ¹ q :=
  TauCeti.Manifold.prodVectorField
    (0 : Π p : CotangentBundle I N, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p)
    (fun z : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℝ)) q

/-- Definitional formula for `PaperLib.Metriplectic.oneJetVerticalVec`. -/
theorem oneJetVerticalVec_def (q : J¹) :
    oneJetVerticalVec I N q = TauCeti.Manifold.prodVectorField
      (0 : Π p : CotangentBundle I N, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p)
      (fun z : ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℝ)) q := by rfl

/-- First product component of `oneJetVerticalVec`. -/
theorem oneJetVerticalVec_fst (q : J¹) :
    (TauCeti.Manifold.tangentSpaceProdEquiv q (oneJetVerticalVec I N q)).1 = 0 := by
  rw [oneJetVerticalVec_def, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]; rfl

/-- Second product component of `oneJetVerticalVec`. -/
theorem oneJetVerticalVec_snd (q : J¹) :
    (TauCeti.Manifold.tangentSpaceProdEquiv q (oneJetVerticalVec I N q)).2 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm (1 : ℝ) := by
  rw [oneJetVerticalVec_def, TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]

/-- Smoothness of the vertical Reeb vector field `oneJetVerticalVec`. -/
theorem contMDiff_oneJetVerticalVec :
    ContMDiff MJ¹ MJ¹.tangent ∞ (T% (oneJetVerticalVec I N)) :=
  TauCeti.Manifold.contMDiff_prodVectorField
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))))
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)

/-- The Reeb vector field of `dz - λ` on `J¹N = T*N × ℝ` coincides with `oneJetVerticalVec`. -/
theorem reebVectorField_contactization_liouvilleForm [FiniteDimensional ℝ E] (q : J¹) :
    ((liouvilleForm I N).contactization).reebVectorField q = oneJetVerticalVec I N q := by
  have hcf := isContactForm_contactization_liouvilleForm (I := I) (M := N)
  refine (hcf.eq_reebVectorField_iff.2 ⟨?_, fun w ↦ ?_⟩).symm
  · rw [SmoothForm.contactization_apply, oneJetVerticalVec_fst, oneJetVerticalVec_snd,
      ContinuousLinearEquiv.apply_symm_apply, ((liouvilleForm I N).1 q.1).map_coord_zero 0 rfl,
      sub_zero]
  · rw [SmoothForm.mextDeriv_contactization_apply, oneJetVerticalVec_fst,
      SmoothBundleForm.eval₂_zero_left]

/-- The vertical derivation `∂_z` on `C^∞(J¹N, ℝ)` induced by `oneJetVerticalVec`. -/
def oneJetZDeriv : Derivation ℝ C^∞⟮MJ¹, J¹; ℝ⟯ C^∞⟮MJ¹, J¹; ℝ⟯ :=
  TauCeti.vectorFieldDerivation ⟨oneJetVerticalVec I N, contMDiff_oneJetVerticalVec I N⟩

/-- Definitional expansion of `PaperLib.Metriplectic.oneJetZDeriv`. -/
theorem oneJetZDeriv_def :
    oneJetZDeriv I N =
      TauCeti.vectorFieldDerivation ⟨oneJetVerticalVec I N, contMDiff_oneJetVerticalVec I N⟩ := by
  rfl

/-- Pointwise evaluation of `oneJetZDeriv` via `mvfderiv` along `oneJetVerticalVec`. -/
@[simp, grind =]
theorem oneJetZDeriv_apply_apply (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetZDeriv I N f q = mvfderiv MJ¹ f q (oneJetVerticalVec I N q) := by
  rw [oneJetZDeriv_def]; exact ContMDiffSection.vectorFieldDerivation_apply_apply _ f q

/-- Pointwise evaluation of `oneJetZDeriv` as `deriv (fun s ↦ f (q.1, s)) q.2`. -/
theorem oneJetZDeriv_apply_eq_deriv (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetZDeriv I N f q = deriv (fun s : ℝ ↦ f (q.1, s)) q.2 := by
  rw [oneJetZDeriv_apply_apply,
    (f.contMDiff.mdifferentiableAt (by simp)).mvfderiv_prod_eq_add_apply
      (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I' := 𝓘(ℝ)) (oneJetVerticalVec I N q)]
  have h1 : (oneJetVerticalVec I N q).1 = 0 := by
    have h := oneJetVerticalVec_fst I N q
    rwa [TauCeti.Manifold.tangentSpaceProdEquiv_apply] at h
  have h2 : (oneJetVerticalVec I N q).2 = (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm 1 := by
    have h := oneJetVerticalVec_snd I N q
    rwa [TauCeti.Manifold.tangentSpaceProdEquiv_apply] at h
  rw [h1, h2]
  change mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun y ↦ f (y, q.2)) q.1
      (0 : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) q.1) +
      mvfderiv 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm 1) = _
  rw [map_zero, zero_add, mvfderiv_eq_fderiv_apply]
  change fderiv ℝ (fun s : ℝ ↦ f (q.1, s)) q.2 (1 : ℝ) = _
  rw [fderiv_eq_smul_deriv, one_smul]

/-- `∂_z z = 1`. -/
@[simp] theorem oneJetZDeriv_oneJetCoordZ : oneJetZDeriv I N (oneJetCoordZ I N) = 1 := by
  ext q; rw [oneJetZDeriv_apply_eq_deriv]; simp

/-- `∂_z` annihilates smooth functions pulled back from `CotangentBundle I N`. -/
@[simp] theorem oneJetZDeriv_comp_fst
    (g : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯) :
    oneJetZDeriv I N (g.comp ⟨Prod.fst, contMDiff_fst⟩) = 0 := by
  ext q; rw [oneJetZDeriv_apply_eq_deriv]; change deriv (fun _ : ℝ ↦ g q.1) q.2 = 0; simp

end ReebAndZDeriv

/-! ### Lifted one-jet Poisson bracket `{·, ·}_{J¹N}` -/

section OneJetPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "MJ¹" =>
  ModelWithCorners.prod (ModelWithCorners.prod I 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
local notation "J¹" => CotangentBundle I N × ℝ

/-- Smoothness of the slicewise cotangent symplectic Poisson bracket on `J¹N`. -/
theorem contMDiff_oneJetPoissonBracket (f g : C^∞⟮MJ¹, J¹; ℝ⟯) :
    ContMDiff MJ¹ 𝓘(ℝ) ∞ (fun q : J¹ ↦
      (symplecticForm I N).poissonBracket (oneJetSlice f q.2) (oneJetSlice g q.2) q.1) := by
  let F : ℝ → CotangentBundle I N → ℝ := fun t p ↦ f (p, t)
  let G : ℝ → CotangentBundle I N → ℝ := fun t p ↦ g (p, t)
  have hF : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) (∞ + 1)
      (Function.uncurry F) :=
    ((f.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)).of_le (by simp)).congr fun ⟨_, _⟩ ↦ rfl
  have hG : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) 𝓘(ℝ) (∞ + 1)
      (Function.uncurry G) :=
    ((g.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)).of_le (by simp)).congr fun ⟨_, _⟩ ↦ rfl
  have hpair := hF.contMDiff_totalSpaceMk_mvfderiv_uncurry.clm_bundle_apply
    (E₂ := Bundle.Trivial (CotangentBundle I N) ℝ)
    ((isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate
      |>.contMDiff_hamiltonianVectorField_uncurry (n := ∞) le_rfl hG)
  intro q₀
  have hpair_q := ((contMDiffAt_totalSpace_iff.1 (hpair (q₀.2, q₀.1))).2).comp q₀
    (contMDiffAt_snd.prodMk contMDiffAt_fst)
  refine hpair_q.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply, Trivial.eq_trivialization, Trivial.trivialization_apply]
  rw [(isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate.poissonBracket_eq_mvfderiv]
  rfl

/-- The **lifted one-jet Poisson bracket** `{·, ·}_{J¹N}` on `C^∞(J¹N, ℝ)`. -/
def oneJetPoissonBracket : C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ where
  toFun f :=
    { toFun := fun g ↦
        ⟨fun q ↦ (symplecticForm I N).poissonBracket (oneJetSlice f q.2) (oneJetSlice g q.2) q.1,
          contMDiff_oneJetPoissonBracket I N f g⟩
      map_add' := fun g₁ g₂ ↦ ContMDiffMap.ext fun q ↦ by
        change (symplecticForm I N).poissonBracket (oneJetSlice f q.2)
            (oneJetSlice (g₁ + g₂) q.2) q.1 = _
        rw [oneJetSlice_add]
        exact (symplecticForm I N).poissonBracket_add_right
          ((oneJetSlice g₁ q.2).contMDiff.mdifferentiableAt (by simp))
          ((oneJetSlice g₂ q.2).contMDiff.mdifferentiableAt (by simp))
      map_smul' := fun r g ↦ ContMDiffMap.ext fun q ↦ by
        change (symplecticForm I N).poissonBracket (oneJetSlice f q.2)
            (oneJetSlice (r • g) q.2) q.1 = _
        rw [oneJetSlice_const_smul]
        exact (symplecticForm I N).poissonBracket_const_smul_right r q.1 }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ ContMDiffMap.ext fun q ↦ by
    change (symplecticForm I N).poissonBracket (oneJetSlice (f₁ + f₂) q.2)
        (oneJetSlice g q.2) q.1 = _
    rw [oneJetSlice_add]
    exact (symplecticForm I N).poissonBracket_add_left
      ((oneJetSlice f₁ q.2).contMDiff.mdifferentiableAt (by simp))
      ((oneJetSlice f₂ q.2).contMDiff.mdifferentiableAt (by simp))
  map_smul' r f := LinearMap.ext fun g ↦ ContMDiffMap.ext fun q ↦ by
    change (symplecticForm I N).poissonBracket (oneJetSlice (r • f) q.2) (oneJetSlice g q.2) q.1 = _
    rw [oneJetSlice_const_smul]
    exact (symplecticForm I N).poissonBracket_const_smul_left r q.1

/-- Definitional formula for `PaperLib.Metriplectic.oneJetPoissonBracket`. -/
theorem oneJetPoissonBracket_def (f g : C^∞⟮MJ¹, J¹; ℝ⟯) :
    (oneJetPoissonBracket I N f g : J¹ → ℝ) = fun q ↦
      (symplecticForm I N).poissonBracket (oneJetSlice f q.2) (oneJetSlice g q.2) q.1 := by rfl

/-- Pointwise evaluation formula for `PaperLib.Metriplectic.oneJetPoissonBracket`. -/
@[simp, grind =]
theorem oneJetPoissonBracket_apply (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetPoissonBracket I N f g q =
      (symplecticForm I N).poissonBracket (oneJetSlice f q.2) (oneJetSlice g q.2) q.1 := by rfl

/-- Slicing `oneJetPoissonBracket I N f g` at `t` computes `symplecticPoissonBracket` of slices. -/
@[simp] theorem oneJetSlice_oneJetPoissonBracket (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (t : ℝ) :
    oneJetSlice (oneJetPoissonBracket I N f g) t =
      TauCeti.SmoothTwoForm.symplecticPoissonBracket (symplecticForm I N)
        (isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate
        (oneJetSlice f t) (oneJetSlice g t) := by
  ext p; rw [oneJetSlice_apply, oneJetPoissonBracket_apply,
    TauCeti.SmoothTwoForm.symplecticPoissonBracket_apply]

/-- `{·, ·}_{J¹N}` is an algebraic Poisson bracket on `C^∞(J¹N, ℝ)`. -/
theorem isPoissonBracket_oneJetPoissonBracket : (oneJetPoissonBracket I N).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  have hsymp := isSymplectic_symplecticForm (I := I) (M := N)
  have hP := TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
    (symplecticForm I N) hsymp.isClosed hsymp.isNondegenerate
  refine ⟨fun f ↦ ContMDiffMap.ext fun q ↦ ?_, fun f g h ↦ ContMDiffMap.ext fun q ↦ ?_,
    fun f g h ↦ ContMDiffMap.ext fun q ↦ ?_⟩
  · simp [SmoothTwoForm.poissonBracket_self]
  · simpa [oneJetSlice_oneJetPoissonBracket, TauCeti.SmoothTwoForm.symplecticPoissonBracket_apply]
      using congrArg (· q.1) (hP.jacobi (oneJetSlice f q.2) (oneJetSlice g q.2)
        (oneJetSlice h q.2))
  · simpa [oneJetSlice_mul, TauCeti.SmoothTwoForm.symplecticPoissonBracket_apply] using
      congrArg (· q.1) (hP.leibniz_right (oneJetSlice f q.2) (oneJetSlice g q.2)
        (oneJetSlice h q.2))

/-- `oneJetCoordZ` lies in the Poisson center of `oneJetPoissonBracket`. -/
theorem oneJetCoordZ_mem_poissonCenter :
    oneJetCoordZ I N ∈ (isPoissonBracket_oneJetPoissonBracket I N).poissonCenter := by
  rw [(isPoissonBracket_oneJetPoissonBracket I N).mem_poissonCenter_iff]; intro g; ext q
  have hsymp := isSymplectic_symplecticForm (I := I) (M := N)
  have hP := TauCeti.SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket
    (symplecticForm I N) hsymp.isClosed hsymp.isNondegenerate
  simpa only [oneJetPoissonBracket_apply, oneJetSlice_oneJetCoordZ,
    TauCeti.SmoothTwoForm.symplecticPoissonBracket_apply, ContMDiffMap.coe_zero,
    Pi.zero_apply] using congrArg (· q.1) (hP.apply_algebraMap_left q.2 (oneJetSlice g q.2))

end OneJetPoisson

/-! ### Vertical Reeb biderivation and horizontal cotangent fiber-metric biderivation -/

section Biderivations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (N : Type*) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "MJ¹" =>
  ModelWithCorners.prod (ModelWithCorners.prod I 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
local notation "J¹" => CotangentBundle I N × ℝ

/-- The **vertical Reeb biderivation** `μ(f, g) = ∂_z f * ∂_z g` on `C^∞(J¹N, ℝ)`. -/
def oneJetReebBideriv : C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ :=
  lineMulBiderivation (oneJetZDeriv I N)

/-- Definitional formula for `PaperLib.Metriplectic.oneJetReebBideriv`. -/
theorem oneJetReebBideriv_def :
    oneJetReebBideriv I N = lineMulBiderivation (oneJetZDeriv I N) := by rfl

/-- Pointwise evaluation of `PaperLib.Metriplectic.oneJetReebBideriv`. -/
@[simp, grind =]
theorem oneJetReebBideriv_apply (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetReebBideriv I N f g q = oneJetZDeriv I N f q * oneJetZDeriv I N g q := by
  rw [oneJetReebBideriv_def, lineMulBiderivation_apply]; rfl

/-- `oneJetReebBideriv` is a symmetric `ℝ`-biderivation on `C^∞(J¹N, ℝ)`. -/
theorem isSymmBiderivation_oneJetReebBideriv : IsSymmBiderivation (oneJetReebBideriv I N) :=
  isSymmBiderivation_lineMulBiderivation (oneJetZDeriv I N)

/-- Pointwise positive semidefiniteness of `oneJetReebBideriv`. -/
theorem oneJetReebBideriv_self_nonneg (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    0 ≤ oneJetReebBideriv I N f f q := by
  rw [oneJetReebBideriv_apply]; exact mul_self_nonneg _

/-- Pointwise Cauchy–Schwarz inequality for `oneJetReebBideriv`. -/
theorem oneJetReebBideriv_sq_le (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    (oneJetReebBideriv I N f g q) ^ 2 ≤
      oneJetReebBideriv I N f f q * oneJetReebBideriv I N g g q := by
  rw [oneJetReebBideriv_apply, oneJetReebBideriv_apply, oneJetReebBideriv_apply]
  exact le_of_eq (by ring)

/-- `oneJetReebBideriv (oneJetCoordZ I N) g = oneJetZDeriv I N g`. -/
@[simp] theorem oneJetReebBideriv_oneJetCoordZ_left (g : C^∞⟮MJ¹, J¹; ℝ⟯) :
    oneJetReebBideriv I N (oneJetCoordZ I N) g = oneJetZDeriv I N g := by
  ext q; rw [oneJetReebBideriv_apply, oneJetZDeriv_oneJetCoordZ, ContMDiffMap.coe_one,
    Pi.one_apply, one_mul]

/-- `oneJetReebBideriv f (oneJetCoordZ I N) = oneJetZDeriv I N f`. -/
@[simp] theorem oneJetReebBideriv_oneJetCoordZ_right (f : C^∞⟮MJ¹, J¹; ℝ⟯) :
    oneJetReebBideriv I N f (oneJetCoordZ I N) = oneJetZDeriv I N f := by
  ext q; rw [oneJetReebBideriv_apply, oneJetZDeriv_oneJetCoordZ, ContMDiffMap.coe_one,
    Pi.one_apply, mul_one]

/-- `fiberDerivVec f z` vanishes if and only if `PaperLib.Metriplectic.fiberDeriv f z`
vanishes. -/
theorem fiberDerivVec_eq_zero_iff_fiberDeriv_eq_zero [FiniteDimensional ℝ E]
    (f : CotangentBundle I N → ℝ) (z : CotangentBundle I N) :
    fiberDerivVec f z = 0 ↔ fiberDeriv f z = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun η ↦ ?_, fun h ↦ ?_⟩
  · rw [← apply_fiberDerivVec, h, map_zero, zero_apply]
  · symm; rw [eq_fiberDerivVec_iff]; intro η; rw [h, zero_apply, map_zero]

section SmoothFiberDeriv

private local instance instOneJetStrongDualTopAddGroup :
    ∀ x : N, IsTopologicalAddGroup (StrongDual ℝ (TangentSpace I x)) :=
  fun _ ↦ inferInstance

private local instance instOneJetStrongDualContinuousSMul :
    ∀ x : N, ContinuousSMul ℝ (StrongDual ℝ (TangentSpace I x)) :=
  fun _ ↦ inferInstance

private local instance instOneJetDoubleDualTopAddGroup :
    ∀ x : N, IsTopologicalAddGroup (StrongDual ℝ (StrongDual ℝ (TangentSpace I x))) :=
  fun _ ↦ inferInstance

private local instance instOneJetDoubleDualContinuousSMul :
    ∀ x : N, ContinuousSMul ℝ (StrongDual ℝ (StrongDual ℝ (TangentSpace I x))) :=
  fun _ ↦ inferInstance

attribute [local instance] Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace
  Bundle.ContinuousLinearMap.fiberBundle Bundle.ContinuousLinearMap.vectorBundle

private lemma fiberDeriv_oneJetSlice_comp_symmL_eq_fderiv {z₀ : CotangentBundle I N} {q : J¹}
    (hq : q.1.proj ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj).baseSet)
    (f : C^∞⟮MJ¹, J¹; ℝ⟯) :
    (fiberDeriv (oneJetSlice f q.2) q.1).comp
        ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj).symmL ℝ
          q.1.proj) =
      fderiv ℝ (fun u : E →L[ℝ] ℝ ↦ f (TotalSpace.mk' (E →L[ℝ] ℝ) q.1.proj
        ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj).symmL ℝ
          q.1.proj u), q.2))
        ((trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) z₀.proj q.1).2) := by
  set F := E →L[ℝ] ℝ
  set V : N → Type _ := fun x : N ↦ TangentSpace I x →L[ℝ] ℝ
  set e₀ := trivializationAt F V z₀.proj
  set e := trivializationAt F V q.1.proj
  have hbz : q.1.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V q.1.proj
  let A₀ : F ≃L[ℝ] V q.1.proj := (e₀.continuousLinearEquivAt ℝ q.1.proj hq).symm
  let A : V q.1.proj ≃L[ℝ] F := e.continuousLinearEquivAt ℝ q.1.proj hbz
  let L : F ≃L[ℝ] F := A₀.trans A
  have hA₀ : (A₀ : F → V q.1.proj) = e₀.symmL ℝ q.1.proj := e₀.symm_continuousLinearEquivAt_eq hq
  have hA : (A : V q.1.proj → F) = e.continuousLinearMapAt ℝ q.1.proj :=
    e.coe_continuousLinearEquivAt_eq hbz
  have hfun : (fun u : F ↦ f (TotalSpace.mk' F q.1.proj (e₀.symmL ℝ q.1.proj u), q.2)) =
      (fun v : F ↦ oneJetSlice f q.2 (TotalSpace.mk' F q.1.proj (e.symmL ℝ q.1.proj v))) ∘ L := by
    funext u; rw [Function.comp_apply, oneJetSlice_apply]
    have hL : e.symmL ℝ q.1.proj (L u) = e₀.symmL ℝ q.1.proj u := by
      change e.symmL ℝ q.1.proj (A (A₀ u)) = e₀.symmL ℝ q.1.proj u
      rw [hA, e.symmL_continuousLinearMapAt hbz, hA₀]
    rw [hL]
  have hLval : L (e₀ q.1).2 = e.continuousLinearMapAt ℝ q.1.proj q.1.2 := by
    change A (A₀ (e₀ q.1).2) = _
    rw [hA₀, ← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) hq q.1.2,
      e₀.symmL_continuousLinearMapAt hq, hA]
  rw [hfun, ContinuousLinearEquiv.comp_right_fderiv, hLval, fiberDeriv_def]
  ext u; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]; congr 1
  change e.continuousLinearMapAt ℝ q.1.proj (e₀.symmL ℝ q.1.proj u) = A (A₀ u); rw [hA, hA₀]

/-- Smoothness of the slicewise fiber derivative `q ↦ d^{fib}_{q.1}(f(·, q.2))`. -/
theorem contMDiff_fiberDeriv_oneJetSlice (f : C^∞⟮MJ¹, J¹; ℝ⟯) :
    ContMDiff MJ¹ (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞ (fun q : J¹ ↦
      TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] ℝ)
        (E := fun x : N ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
        q.1.proj (fiberDeriv (oneJetSlice f q.2) q.1)) := by
  set F := E →L[ℝ] ℝ
  set V : N → Type _ := fun x : N ↦ TangentSpace I x →L[ℝ] ℝ
  intro q₀
  set e₀ := trivializationAt F V q₀.1.proj
  have hbase : ∀ᶠ q : J¹ in 𝓝 q₀, q.1.proj ∈ e₀.baseSet :=
    ((FiberBundle.continuous_proj F V).comp continuous_fst).continuousAt.preimage_mem_nhds
      (e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F V q₀.1.proj))
  have hg : ContMDiffAt MJ¹ 𝓘(ℝ, F) ∞ (fun q : J¹ ↦ (e₀ q.1).2) q₀ :=
    (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := I) q₀.1).comp q₀ contMDiffAt_fst
  have hk : ContMDiffAt (MJ¹.prod 𝓘(ℝ, F)) MJ¹ ∞
      (fun p : J¹ × F ↦ (TotalSpace.mk' F (E := V) p.1.1.proj (e₀.symmL ℝ p.1.1.proj p.2), p.1.2))
      (q₀, (e₀ q₀.1).2) := by
    have hproj : ContMDiffAt (MJ¹.prod 𝓘(ℝ, F)) I ∞ (fun p : J¹ × F ↦ p.1.1.proj)
        (q₀, (e₀ q₀.1).2) :=
      (contMDiffAt_proj V).comp _ (contMDiffAt_fst.comp _ contMDiffAt_fst)
    have hcot : ContMDiffAt (MJ¹.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun p : J¹ × F ↦ TotalSpace.mk' F (E := V) p.1.1.proj (e₀.symmL ℝ p.1.1.proj p.2))
        (q₀, (e₀ q₀.1).2) := by
      rw [contMDiffAt_totalSpace_iff]
      refine ⟨hproj, contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hbase] with p hp
      rw [e₀.symmL_apply (R := ℝ) hp, e₀.apply_mk_symm hp]
    exact hcot.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst)
  have hd := ContMDiffAt.mfderiv
    (fun (q : J¹) (u : F) ↦ f (TotalSpace.mk' F (E := V) q.1.proj (e₀.symmL ℝ q.1.proj u), q.2))
    (fun q ↦ (e₀ q.1).2) ((f.contMDiff _).comp _ hk) hg le_rfl
  rw [contMDiffAt_hom_bundle]
  refine ⟨(contMDiffAt_proj V).comp q₀ contMDiffAt_fst, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hbase] with q hq
  ext u
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, inTangentCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space,
    mfderiv_eq_fderiv]
  exact congrArg (· u) (fiberDeriv_oneJetSlice_comp_symmL_eq_fderiv I N hq f)

/-- Smoothness of `q ↦ fiberDerivVec (oneJetSlice f q.2) q.1` as a map into `TangentBundle I N`. -/
theorem contMDiff_fiberDerivVec_oneJetSlice [FiniteDimensional ℝ E] (f : C^∞⟮MJ¹, J¹; ℝ⟯) :
    ContMDiff MJ¹ I.tangent ∞ (fun q : J¹ ↦
      TotalSpace.mk' E q.1.proj (fiberDerivVec (oneJetSlice f q.2) q.1)) := by
  let : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  let : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ E)) := inferInstance
  have hproj : ContMDiff MJ¹ I ∞ (fun q : J¹ ↦ q.1.proj) :=
    (contMDiff_proj (F := E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ)).comp contMDiff_fst
  have hDD := (TauCeti.contMDiff_bundleDoubleDualEquiv_symm (𝕜 := ℝ) (I := I) (F := E)
    (V := TangentSpace I) (n := ∞)).comp hproj
  refine (hDD.clm_bundle_apply (contMDiff_fiberDeriv_oneJetSlice I N f)).congr fun q ↦ ?_
  dsimp only [Function.comp_apply]; congr 1; symm; rw [eq_fiberDerivVec_iff]; intro η
  exact TauCeti.apply_bundleDoubleDualEquiv_symm (F := E) (TangentSpace I) q.1.proj _ η

end SmoothFiberDeriv

section FiberMetricBideriv

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]

/-- Smoothness of the slicewise cotangent fiber-metric pairing on `J¹N`. -/
theorem contMDiff_fiberMetricPairing_oneJetSlice (f g : C^∞⟮MJ¹, J¹; ℝ⟯) :
    ContMDiff MJ¹ 𝓘(ℝ) ∞ (fun q : J¹ ↦
      fiberMetricPairing (oneJetSlice f q.2) (oneJetSlice g q.2) q.1) := by
  simp_rw [fiberMetricPairing_def]
  exact ContMDiff.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun x : N ↦ TangentSpace I x)
    (b := fun q : J¹ ↦ q.1.proj)
    (contMDiff_fiberDerivVec_oneJetSlice I N f) (contMDiff_fiberDerivVec_oneJetSlice I N g)

/-- The **horizontal cotangent-metric biderivation** `σ_g` on `C^∞(J¹N, ℝ)`. -/
def oneJetFiberMetricBideriv :
    C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ where
  toFun f :=
    { toFun := fun g ↦
        ⟨fun q ↦ fiberMetricPairing (oneJetSlice f q.2) (oneJetSlice g q.2) q.1,
          contMDiff_fiberMetricPairing_oneJetSlice I N f g⟩
      map_add' := fun g₁ g₂ ↦ ContMDiffMap.ext fun q ↦ by
        change fiberMetricPairing (oneJetSlice f q.2) (oneJetSlice (g₁ + g₂) q.2) q.1 = _
        rw [oneJetSlice_add]; exact fiberMetricPairing_add_right_of_mdifferentiableAt _
          ((oneJetSlice g₁ q.2).contMDiff.mdifferentiableAt (by simp))
          ((oneJetSlice g₂ q.2).contMDiff.mdifferentiableAt (by simp))
      map_smul' := fun r g ↦ ContMDiffMap.ext fun q ↦ by
        change fiberMetricPairing (oneJetSlice f q.2) (oneJetSlice (r • g) q.2) q.1 = _
        rw [oneJetSlice_const_smul]; exact fiberMetricPairing_const_smul_right r _ _ _ }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ ContMDiffMap.ext fun q ↦ by
    change fiberMetricPairing (oneJetSlice (f₁ + f₂) q.2) (oneJetSlice g q.2) q.1 = _
    rw [oneJetSlice_add]; exact fiberMetricPairing_add_left_of_mdifferentiableAt _
      ((oneJetSlice f₁ q.2).contMDiff.mdifferentiableAt (by simp))
      ((oneJetSlice f₂ q.2).contMDiff.mdifferentiableAt (by simp))
  map_smul' r f := LinearMap.ext fun g ↦ ContMDiffMap.ext fun q ↦ by
    change fiberMetricPairing (oneJetSlice (r • f) q.2) (oneJetSlice g q.2) q.1 = _
    rw [oneJetSlice_const_smul]; exact fiberMetricPairing_const_smul_left r _ _ _

/-- Definitional formula for `PaperLib.Metriplectic.oneJetFiberMetricBideriv`. -/
theorem oneJetFiberMetricBideriv_def (f g : C^∞⟮MJ¹, J¹; ℝ⟯) :
    (oneJetFiberMetricBideriv I N f g : J¹ → ℝ) = fun q ↦
      fiberMetricPairing (oneJetSlice f q.2) (oneJetSlice g q.2) q.1 := by rfl

/-- Pointwise evaluation of `PaperLib.Metriplectic.oneJetFiberMetricBideriv`. -/
@[simp, grind =]
theorem oneJetFiberMetricBideriv_apply (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetFiberMetricBideriv I N f g q =
      fiberMetricPairing (oneJetSlice f q.2) (oneJetSlice g q.2) q.1 := by rfl

/-- `oneJetFiberMetricBideriv` is a symmetric `ℝ`-biderivation on `C^∞(J¹N, ℝ)`. -/
theorem isSymmBiderivation_oneJetFiberMetricBideriv :
    IsSymmBiderivation (oneJetFiberMetricBideriv I N) := by
  rw [isSymmBiderivation_iff]
  refine ⟨fun f g ↦ ContMDiffMap.ext fun q ↦ fiberMetricPairing_symm _ _ _,
    fun f g h ↦ ContMDiffMap.ext fun q ↦ ?_⟩
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    oneJetFiberMetricBideriv_apply, oneJetSlice_mul]
  rw [fiberMetricPairing_mul_right_of_mdifferentiableAt (oneJetSlice f q.2)
    ((oneJetSlice g q.2).contMDiff.mdifferentiableAt (by simp))
    ((oneJetSlice h q.2).contMDiff.mdifferentiableAt (by simp))]
  simp only [oneJetSlice_apply]; ring

/-- Pointwise positive semidefiniteness of `oneJetFiberMetricBideriv`. -/
theorem oneJetFiberMetricBideriv_self_nonneg (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    0 ≤ oneJetFiberMetricBideriv I N f f q := fiberMetricPairing_self_nonneg _ _

/-- Pointwise Cauchy–Schwarz inequality for `oneJetFiberMetricBideriv`. -/
theorem oneJetFiberMetricBideriv_sq_le (f g : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    (oneJetFiberMetricBideriv I N f g q) ^ 2 ≤
      oneJetFiberMetricBideriv I N f f q * oneJetFiberMetricBideriv I N g g q :=
  fiberMetricPairing_sq_le _ _ _

/-- Diagonal vanishing of `oneJetFiberMetricBideriv` at `q` holds iff `fiberDerivVec` vanishes. -/
theorem oneJetFiberMetricBideriv_self_eq_zero_iff (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetFiberMetricBideriv I N f f q = 0 ↔ fiberDerivVec (oneJetSlice f q.2) q.1 = 0 := by
  rw [oneJetFiberMetricBideriv_apply, fiberMetricPairing_def, inner_self_eq_zero]

/-- Diagonal vanishing of `oneJetFiberMetricBideriv` at `q` holds iff
`PaperLib.Metriplectic.fiberDeriv` vanishes. -/
theorem oneJetFiberMetricBideriv_self_eq_zero_iff_fiberDeriv (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetFiberMetricBideriv I N f f q = 0 ↔
      fiberDeriv (oneJetSlice f q.2) q.1 = 0 :=
  (oneJetFiberMetricBideriv_self_eq_zero_iff I N f q).trans
    (fiberDerivVec_eq_zero_iff_fiberDeriv_eq_zero I N _ _)

/-- `oneJetFiberMetricBideriv` vanishes when the first argument is `oneJetCoordZ`. -/
@[simp] theorem oneJetFiberMetricBideriv_oneJetCoordZ_left (g : C^∞⟮MJ¹, J¹; ℝ⟯) :
    oneJetFiberMetricBideriv I N (oneJetCoordZ I N) g = 0 := by
  ext q; rw [oneJetFiberMetricBideriv_apply, oneJetSlice_oneJetCoordZ]
  exact fiberMetricPairing_const_left q.2 (oneJetSlice g q.2) q.1

/-- `oneJetFiberMetricBideriv` vanishes when the second argument is `oneJetCoordZ`. -/
@[simp] theorem oneJetFiberMetricBideriv_oneJetCoordZ_right (f : C^∞⟮MJ¹, J¹; ℝ⟯) :
    oneJetFiberMetricBideriv I N f (oneJetCoordZ I N) = 0 := by
  ext q; rw [oneJetFiberMetricBideriv_apply, oneJetSlice_oneJetCoordZ]
  exact fiberMetricPairing_const_right (oneJetSlice f q.2) q.2 q.1

end FiberMetricBideriv

end Biderivations

/-! ### Canonical one-jet metriplectic 4-bracket, vector field, laws, and coordinates -/

section MetriplecticSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] (I : ModelWithCorners ℝ E H₀)
  (N : Type*) [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]

local notation "MJ¹" =>
  ModelWithCorners.prod (ModelWithCorners.prod I 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ)
local notation "J¹" => CotangentBundle I N × ℝ

/-- The **canonical one-jet metriplectic 4-bracket** `σ_g ⊙ μ` on `C^∞(J¹N, ℝ)`. -/
def oneJetMetriplecticFourBracket :
    C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ]
      C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ →ₗ[ℝ] C^∞⟮MJ¹, J¹; ℝ⟯ :=
  kulkarniNomizuBiderivation (oneJetFiberMetricBideriv I N) (oneJetReebBideriv I N)

/-- Definitional formula for `PaperLib.Metriplectic.oneJetMetriplecticFourBracket`. -/
theorem oneJetMetriplecticFourBracket_def :
    oneJetMetriplecticFourBracket I N =
      kulkarniNomizuBiderivation
        (oneJetFiberMetricBideriv I N) (oneJetReebBideriv I N) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Metriplectic.oneJetMetriplecticFourBracket`. -/
@[simp, grind =]
theorem oneJetMetriplecticFourBracket_apply (f k g n : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetMetriplecticFourBracket I N f k g n q =
      oneJetFiberMetricBideriv I N f g q * oneJetReebBideriv I N k n q -
        oneJetFiberMetricBideriv I N f n q * oneJetReebBideriv I N k g q +
        oneJetReebBideriv I N f g q * oneJetFiberMetricBideriv I N k n q -
        oneJetReebBideriv I N f n q * oneJetFiberMetricBideriv I N k g q := by
  rw [oneJetMetriplecticFourBracket_def, kulkarniNomizuBiderivation_apply]; rfl

/-- `oneJetMetriplecticFourBracket` is an algebraic metriplectic 4-bracket on `C^∞(J¹N, ℝ)`. -/
theorem isMetriplecticFourBracket_oneJetMetriplecticFourBracket :
    IsMetriplecticFourBracket (oneJetMetriplecticFourBracket I N) :=
  (isSymmBiderivation_oneJetFiberMetricBideriv
    I N).isMetriplecticFourBracket_kulkarniNomizuBiderivation
    (isSymmBiderivation_oneJetReebBideriv I N)

/-- `oneJetMetriplecticFourBracket` is pointwise nonnegative (`0 ≤ M₄ f g f g q`). -/
theorem isPointwiseNonneg_oneJetMetriplecticFourBracket :
    IsPointwiseNonnegMetriplecticFourBracket (X := J¹) (β := ℝ)
      (oneJetMetriplecticFourBracket I N) :=
  (isSymmBiderivation_oneJetFiberMetricBideriv I N).isPointwiseNonneg_kulkarniNomizuBiderivation
    (isSymmBiderivation_oneJetReebBideriv I N)
    (oneJetFiberMetricBideriv_self_nonneg I N) (oneJetReebBideriv_self_nonneg I N)
    (oneJetFiberMetricBideriv_sq_le I N) (oneJetReebBideriv_sq_le I N)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

variable [T2Space N] [I.Boundaryless]

/-- The **one-jet metriplectic vector field** `V_{H, z} ∈ X(J¹N)`. -/
def oneJetMetriplecticVectorField (H : C^∞⟮MJ¹, J¹; ℝ⟯) :
    Cₛ^∞⟮MJ¹; (E × (E →L[ℝ] ℝ)) × ℝ, (TangentSpace MJ¹ : J¹ → Type _)⟯ :=
  metriplecticVectorField (isPoissonBracket_oneJetPoissonBracket I N)
    (isMetriplecticFourBracket_oneJetMetriplecticFourBracket I N) H (oneJetCoordZ I N)

/-- Definitional formula for `PaperLib.Metriplectic.oneJetMetriplecticVectorField`. -/
theorem oneJetMetriplecticVectorField_def (H : C^∞⟮MJ¹, J¹; ℝ⟯) :
    oneJetMetriplecticVectorField I N H =
      metriplecticVectorField (isPoissonBracket_oneJetPoissonBracket I N)
        (isMetriplecticFourBracket_oneJetMetriplecticFourBracket I N) H (oneJetCoordZ I N) := by rfl

/-- Differentiating any smooth observable `f` along `oneJetMetriplecticVectorField I N H` evaluates
`{f, H}_{J¹N} + (f, H; z, H)_{J¹N}`. -/
@[grind =]
theorem mvfderiv_oneJetMetriplecticVectorField (H f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    mvfderiv MJ¹ f q (oneJetMetriplecticVectorField I N H q) =
      oneJetPoissonBracket I N f H q +
        oneJetMetriplecticFourBracket I N f H (oneJetCoordZ I N) H q :=
  mvfderiv_metriplecticVectorField (isPoissonBracket_oneJetPoissonBracket I N)
    (isMetriplecticFourBracket_oneJetMetriplecticFourBracket I N) H (oneJetCoordZ I N) f q

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [T2Space N] [I.Boundaryless] in
/-- Product splitting of `mvfderiv` on `J¹N = CotangentBundle I N × ℝ`. -/
theorem mvfderiv_oneJet_prod_apply (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) (v : TangentSpace MJ¹ q) :
    mvfderiv MJ¹ f q v =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
          (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2
          (TauCeti.Manifold.tangentSpaceProdEquiv q v).2 * oneJetZDeriv I N f q := by
  rw [(f.contMDiff.mdifferentiableAt (by simp)).mvfderiv_prod_eq_add_apply
    (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I' := 𝓘(ℝ)) v]
  have h1 : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun y ↦ f (y, q.2)) q.1 v.1 =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 := by
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]; rfl
  have h2 (v₂ : TangentSpace 𝓘(ℝ) q.2) :
      mvfderiv 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 v₂ =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2 v₂ * oneJetZDeriv I N f q := by
    rw [mvfderiv_eq_fderiv_apply]
    change fderiv ℝ (fun s : ℝ ↦ f (q.1, s)) q.2
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2 v₂) = _
    rw [fderiv_eq_smul_deriv, smul_eq_mul, oneJetZDeriv_apply_eq_deriv, mul_comm]
  have h2' : mvfderiv 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 v.2 =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).2 * oneJetZDeriv I N f q := by
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]; exact h2 _
  rw [h1, h2']

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [T2Space N] [I.Boundaryless] in
private lemma mvfderiv_cotangent_sub_smul (g : CotangentBundle I N → ℝ) (p : CotangentBundle I N)
    (c : ℝ) (X Y : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) g p (X - c • Y) =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) g p X -
        c * mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) g p Y := by
  rw [map_sub, map_smul, smul_eq_mul]

omit [T2Space N] [I.Boundaryless] in
private lemma oneJetMetriplecticFourBracket_oneJetCoordZ_apply (f H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    oneJetMetriplecticFourBracket I N f H (oneJetCoordZ I N) H q =
      -oneJetZDeriv I N H q *
          mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
            (verticalLift I q.1
              (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1))) +
        ‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2 * oneJetZDeriv I N f q := by
  simp only [oneJetMetriplecticFourBracket_apply, oneJetFiberMetricBideriv_oneJetCoordZ_right,
    oneJetReebBideriv_apply, oneJetZDeriv_oneJetCoordZ, ContMDiffMap.coe_zero,
    ContMDiffMap.coe_one, Pi.zero_apply, Pi.one_apply, mul_one, zero_mul, zero_sub,
    oneJetFiberMetricBideriv_apply, fiberMetricPairing_def, real_inner_self_eq_norm_sq]
  rw [← fiberMetricPairing_def, (mvfderiv_verticalLift_innerSL_fiberDerivVec (oneJetSlice H q.2)
    ((oneJetSlice f q.2).contMDiff.mdifferentiableAt (by simp))).symm]
  ring

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [T2Space N] [I.Boundaryless] in
private lemma mvfderiv_oneJet_prod_symm_apply (f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹)
    (v₁ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) q.1) (v₂ : TangentSpace 𝓘(ℝ) q.2) :
    mvfderiv MJ¹ f q ((TauCeti.Manifold.tangentSpaceProdEquiv q).symm (v₁, v₂)) =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1 v₁ +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2 v₂ * oneJetZDeriv I N f q := by
  rw [mvfderiv_oneJet_prod_apply, (TauCeti.Manifold.tangentSpaceProdEquiv q).apply_symm_apply]

private lemma oneJetMetriplecticVectorField_deriv_eq (H f : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    mvfderiv MJ¹ f q (oneJetMetriplecticVectorField I N H q) =
      mvfderiv MJ¹ f q ((TauCeti.Manifold.tangentSpaceProdEquiv q).symm
        ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1 -
            oneJetZDeriv I N H q •
              verticalLift I q.1
                (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1)),
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm
            (‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2))) := by
  have hP : oneJetPoissonBracket I N f H q =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
        ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1) := by
    rw [oneJetPoissonBracket_apply]
    exact (isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate.poissonBracket_eq_mvfderiv
      (oneJetSlice f q.2) (oneJetSlice H q.2) q.1
  have hM := oneJetMetriplecticFourBracket_oneJetCoordZ_apply I N f H q
  have hW1 := mvfderiv_cotangent_sub_smul I N (oneJetSlice f q.2) q.1 (oneJetZDeriv I N H q)
    ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1)
    (verticalLift I q.1 (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1)))
  have hW2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm
        (‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2)) =
      ‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).apply_symm_apply _
  have hLHS : mvfderiv MJ¹ f q (oneJetMetriplecticVectorField I N H q) =
      (mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
          ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1) +
        -(oneJetZDeriv I N H q *
          mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
            (verticalLift I q.1
              (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1))))) +
        ‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2 * oneJetZDeriv I N f q := by
    rw [mvfderiv_oneJetMetriplecticVectorField]
    refine (congrArg₂ (· + ·) hP hM).trans ?_
    rw [neg_mul, add_assoc]
  have hRHS : mvfderiv MJ¹ f q ((TauCeti.Manifold.tangentSpaceProdEquiv q).symm
        ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1 -
            oneJetZDeriv I N H q •
              verticalLift I q.1
                (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1)),
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm
            (‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2))) =
      (mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
          ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1) +
        -(oneJetZDeriv I N H q *
          mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (oneJetSlice f q.2) q.1
            (verticalLift I q.1
              (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1))))) +
        ‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2 * oneJetZDeriv I N f q := by
    rw [mvfderiv_oneJet_prod_symm_apply]
    exact congrArg₂ (· + ·) (hW1.trans (sub_eq_add_neg _ _)) (congrArg (· * _) hW2)
  exact hLHS.trans hRHS.symm

/-- **Global coordinate-free splitting of the one-jet metriplectic vector field**. -/
theorem oneJetMetriplecticVectorField_apply (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    TauCeti.Manifold.tangentSpaceProdEquiv q (oneJetMetriplecticVectorField I N H q) =
      ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1 -
          oneJetZDeriv I N H q •
            verticalLift I q.1
              (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1)),
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm
          (‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2)) := by
  suffices hV : oneJetMetriplecticVectorField I N H q =
      (TauCeti.Manifold.tangentSpaceProdEquiv q).symm
        ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1 -
            oneJetZDeriv I N H q •
              verticalLift I q.1
                (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1)),
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm
            (‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2)) by
    rw [hV, ContinuousLinearEquiv.apply_symm_apply]
  apply tangentToPointDerivation_injective (I := MJ¹) q
  ext (f : C^∞⟮MJ¹, J¹; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
  exact oneJetMetriplecticVectorField_deriv_eq I N H f q

/-- **First Law of Thermodynamics (pointwise)**: `dH_q (V_{H, z}(q)) = 0` everywhere on `J¹N`. -/
theorem mvfderiv_self_oneJetMetriplecticVectorField (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    mvfderiv MJ¹ H q (oneJetMetriplecticVectorField I N H q) = 0 :=
  mvfderiv_self_metriplecticVectorField (isPoissonBracket_oneJetPoissonBracket I N)
    (isMetriplecticFourBracket_oneJetMetriplecticFourBracket I N) H (oneJetCoordZ I N) q

/-- **First Law of Thermodynamics (along integral curves)**: `H ∘ γ` is constant on `s`. -/
theorem apply_eq_of_isMIntegralCurveOn_oneJetMetriplecticVectorField (H : C^∞⟮MJ¹, J¹; ℝ⟯)
    {γ : ℝ → J¹} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (oneJetMetriplecticVectorField I N H) s) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) : H (γ t) = H (γ t₀) :=
  apply_eq_of_isMIntegralCurveOn_metriplecticVectorField
    (isPoissonBracket_oneJetPoissonBracket I N)
    (isMetriplecticFourBracket_oneJetMetriplecticFourBracket I N) H (oneJetCoordZ I N) hs hγ
    ht₀ ht

/-- **Second Law of Thermodynamics (pointwise entropy production)**:
`dz_q (V_{H, z}(q)) = ‖d^{fib}_{q.1} H(·, q.2)‖^2`. -/
theorem mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    mvfderiv MJ¹ (oneJetCoordZ I N) q (oneJetMetriplecticVectorField I N H q) =
      ‖fiberDerivVec (oneJetSlice H q.2) q.1‖ ^ 2 := by
  rw [oneJetMetriplecticVectorField_def,
    mvfderiv_casimir_metriplecticVectorField (isPoissonBracket_oneJetPoissonBracket I N)
      (isMetriplecticFourBracket_oneJetMetriplecticFourBracket I N) H
      (oneJetCoordZ_mem_poissonCenter I N) q]
  simp only [oneJetMetriplecticFourBracket_apply, oneJetFiberMetricBideriv_oneJetCoordZ_left,
    oneJetFiberMetricBideriv_oneJetCoordZ_right, oneJetReebBideriv_oneJetCoordZ_left,
    oneJetReebBideriv_oneJetCoordZ_right, oneJetZDeriv_oneJetCoordZ, ContMDiffMap.coe_zero,
    ContMDiffMap.coe_one, Pi.zero_apply, Pi.one_apply, oneJetFiberMetricBideriv_apply,
    fiberMetricPairing_def, real_inner_self_eq_norm_sq]
  ring

/-- Pointwise nonnegativity of vertical entropy production `dz_q (V_{H, z}(q)) ≥ 0`. -/
theorem mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField_nonneg (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    0 ≤ mvfderiv MJ¹ (oneJetCoordZ I N) q (oneJetMetriplecticVectorField I N H q) := by
  rw [mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField]; exact sq_nonneg _

/-- **Second Law of Thermodynamics (monotonicity along integral curves)**: `z ∘ γ` is monotone
nondecreasing on `s`. -/
theorem monotoneOn_oneJetCoordZ_of_isMIntegralCurveOn (H : C^∞⟮MJ¹, J¹; ℝ⟯)
    {γ : ℝ → J¹} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (oneJetMetriplecticVectorField I N H) s) :
    MonotoneOn (oneJetCoordZ I N ∘ γ) s :=
  monotoneOn_casimir_of_isNonnegMetriplecticFourBracket
    (isPoissonBracket_oneJetPoissonBracket I N)
    (isMetriplecticFourBracket_oneJetMetriplecticFourBracket I N)
    (isPointwiseNonneg_oneJetMetriplecticFourBracket I N) H
    (oneJetCoordZ_mem_poissonCenter I N) hs hγ

/-- Along any integral curve `γ` of `V_{H, z}` on `s`, `(z ∘ γ)` has within-derivative
`‖d^{fib} H(·, (γ t).2)‖^2` at every `t ∈ s`. -/
theorem hasDerivWithinAt_oneJetCoordZ_of_isMIntegralCurveOn (H : C^∞⟮MJ¹, J¹; ℝ⟯)
    {γ : ℝ → J¹} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (oneJetMetriplecticVectorField I N H) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (oneJetCoordZ I N ∘ γ)
      (‖fiberDerivVec (oneJetSlice H (γ t).2) (γ t).1‖ ^ 2) s t := by
  have hd := TauCeti.Manifold.hasDerivWithinAt_comp_curve
    ((oneJetCoordZ I N).contMDiff.mdifferentiableAt (by simp)) (hγ t ht)
  rwa [mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField] at hd

/-- **Strict entropy production off fiberwise critical points**: at any interior time
`t ∈ interior s` where `PaperLib.Metriplectic.fiberDeriv (oneJetSlice H (γ t).2) (γ t).1 ≠ 0`,
one has `0 < deriv (oneJetCoordZ I N ∘ γ) t`. -/
theorem deriv_oneJetCoordZ_pos_of_isMIntegralCurveOn (H : C^∞⟮MJ¹, J¹; ℝ⟯)
    {γ : ℝ → J¹} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (oneJetMetriplecticVectorField I N H) s) {t : ℝ}
    (ht : t ∈ interior s)
    (hfib : fiberDeriv (oneJetSlice H (γ t).2) (γ t).1 ≠ 0) :
    0 < deriv (oneJetCoordZ I N ∘ γ) t := by
  have hda : HasDerivAt (oneJetCoordZ I N ∘ γ)
      (‖fiberDerivVec (oneJetSlice H (γ t).2) (γ t).1‖ ^ 2) t :=
    (hasDerivWithinAt_oneJetCoordZ_of_isMIntegralCurveOn I N H hγ (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)
  rw [hda.deriv]
  exact pow_pos (norm_pos_iff.mpr fun h0 ↦
    hfib ((fiberDerivVec_eq_zero_iff_fiberDeriv_eq_zero I N _ _).mp h0)) 2

/-! #### General coordinate equations in any base chart -/

section ChartCoordinates

omit [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [T2Space N] [I.Boundaryless] in
private lemma mfderiv_proj_hamiltonianVectorField_symplecticForm
    (f : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯) (p : CotangentBundle I N) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
        ((symplecticForm I N).hamiltonianVectorField f p) = fiberDerivVec f p := by
  rw [eq_fiberDerivVec_iff]; intro η
  have hev := (isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate
    |>.eval₂_hamiltonianVectorField f p (verticalLift I p η)
  rw [eval₂_symplecticForm] at hev
  have hlhs : strongDualCotangentSymplecticForm (V := E)
      ((symplecticForm I N).hamiltonianVectorField f p) (verticalLift I p η) =
      η (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
        ((symplecticForm I N).hamiltonianVectorField f p)) := by
    let eV := trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) p.proj
    have htriv : eV.continuousLinearMapAt ℝ p.proj η = η := by
      ext v
      have hmem : p.proj ∈ eV.baseSet :=
        FiberBundle.mem_baseSet_trivializationAt (E →L[ℝ] ℝ) _ p.proj
      have h1 : (eV.continuousLinearMapAt ℝ p.proj η) v = ((eV ⟨p.proj, η⟩).2) v :=
        congrArg (· v) (eV.continuousLinearMapAt_apply_of_mem (R := ℝ) hmem η)
      rw [h1]
      dsimp only [eV]
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_apply, TauCeti.Manifold.symmL_trivializationAt_self]; rfl
    let X : E × StrongDual ℝ E := (symplecticForm I N).hamiltonianVectorField f p
    let Y : E × StrongDual ℝ E := verticalLift I p η
    change strongDualCotangentSymplecticForm (V := E) X Y = _
    rw [strongDualCotangentSymplecticForm_apply]
    have hY : Y = (0, η) := by
      dsimp [Y]; rw [verticalLift_apply]; exact Prod.ext rfl htriv
    have hX1 : X.1 = mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj p
        ((symplecticForm I N).hamiltonianVectorField f p) := by
      dsimp [X]; rw [Bundle.mfderiv_proj]; rfl
    rw [hY, hX1]; simp; rfl
  have hrhs : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) f p (verticalLift I p η) =
      fiberDeriv f p η :=
    mvfderiv_verticalLift_eq_fiberDeriv (f.contMDiff.mdifferentiableAt (by simp)) η
  exact (hev.symm.trans hlhs).symm.trans hrhs

/-- Projection differential of the cotangent component of `oneJetMetriplecticVectorField`:
`dπ (V_{H, z}(p, t))_1 = d^{fib}_p H(·, t)`. -/
theorem mfderiv_proj_fst_oneJetMetriplecticVectorField (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q (oneJetMetriplecticVectorField I N H q)).1 =
      fiberDerivVec (oneJetSlice H q.2) q.1 := by
  rw [oneJetMetriplecticVectorField_apply, map_sub, map_smul,
    mfderiv_proj_verticalLift, smul_zero, sub_zero]
  exact mfderiv_proj_hamiltonianVectorField_symplecticForm I N (oneJetSlice H q.2) q.1

/-- Base coordinate equation `q̇^i = ∂H/∂p_i` via `chartDualCovector`. -/
theorem chartDualCovector_mfderiv_proj_fst_oneJetMetriplecticVectorField (a : N)
    (H : C^∞⟮MJ¹, J¹; ℝ⟯) (q : J¹) (i : Fin (Module.finrank ℝ E)) :
    chartDualCovector (I := I) a q.1.proj i
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj q.1
          (TauCeti.Manifold.tangentSpaceProdEquiv q (oneJetMetriplecticVectorField I N H q)).1) =
      fiberDeriv (oneJetSlice H q.2) q.1
        (chartDualCovector (I := I) a q.1.proj i) := by
  rw [mfderiv_proj_fst_oneJetMetriplecticVectorField, apply_fiberDerivVec]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [T2Space N] [I.Boundaryless] in
/-- A covector `p : CotangentBundle I N` whose base point lies in `(chartAt H₀ a).source` belongs
to the bundle chart centered at `TotalSpace.mk' (E →L[ℝ] ℝ) a 0`. -/
theorem mem_chartAt_cotangent_source_of_mem_chart_source (a : N)
    {p : CotangentBundle I N} (hp : p.proj ∈ (chartAt H₀ a).source) :
    p ∈ (chartAt (ModelProd H₀ (E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0)).source := by
  have hb : p.proj ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) a).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨by simpa only [TangentBundle.trivializationAt_baseSet] using hp, trivial⟩
  rw [FiberBundle.chartedSpace_chartAt, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_source]
  refine ⟨(trivializationAt (E →L[ℝ] ℝ)
    (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) a).mem_source.2 hb, ?_⟩
  change ((trivializationAt (E →L[ℝ] ℝ)
    (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) a) p).1 ∈ (chartAt H₀ a).source ∧ _
  rw [(trivializationAt (E →L[ℝ] ℝ) (fun x : N ↦ TangentSpace I x →L[ℝ] ℝ) a).coe_fst' hb]
  exact ⟨hp, trivial⟩

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [T2Space N] [I.Boundaryless] in
private lemma extChartAt_cotangent_mfderiv_verticalLift (a : N) {p : CotangentBundle I N}
    (hp : p.proj ∈ (chartAt H₀ a).source) (η : TangentSpace I p.proj →L[ℝ] ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) _
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ))
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0)) p
          (verticalLift I p η)) =
      (0, η.comp ((trivializationAt E (TangentSpace I) a).symmL ℝ p.proj)) := by
  set z₀ : CotangentBundle I N := TotalSpace.mk' (E →L[ℝ] ℝ) a 0
  set Φ := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀
  let γ : ℝ → CotangentBundle I N := fun s ↦ TotalSpace.mk' (E →L[ℝ] ℝ) p.proj (p.2 + s • η)
  have hγ := hasMFDerivAt_totalSpaceMk_add_smul_eq_verticalLift (IB := I) p η
  have hΦ : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) Φ p :=
    mdifferentiableAt_extChartAt (mem_chartAt_cotangent_source_of_mem_chart_source I N a hp)
  have hγ0 : γ 0 = p := by
    change TotalSpace.mk' (E →L[ℝ] ℝ) p.proj (p.2 + (0 : ℝ) • η) = p
    rw [zero_smul, add_zero]
  have hd1 := TauCeti.Manifold.hasDerivAt_comp_curve (t := (0 : ℝ)) (hγ0.symm ▸ hΦ) hγ
  have hz₀p : z₀.proj = a := rfl
  have hcoord : Φ ∘ γ = fun s : ℝ ↦
      (extChartAt I a p.proj,
        (Φ p).2 + s • (η.comp ((trivializationAt E (TangentSpace I) a).symmL ℝ p.proj))) := by
    funext s
    rw [Function.comp_apply, TauCeti.CotangentBundle.extChartAt_apply,
      TauCeti.CotangentBundle.extChartAt_apply, hz₀p]
    refine Prod.ext rfl ?_; ext v
    simp only [γ, ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul]
  have hd2 : HasDerivAt (Φ ∘ γ)
      ((0 : E), η.comp ((trivializationAt E (TangentSpace I) a).symmL ℝ p.proj)) 0 := by
    rw [hcoord]
    have h2 : HasDerivAt (fun s : ℝ ↦ (Φ p).2 +
        s • (η.comp ((trivializationAt E (TangentSpace I) a).symmL ℝ p.proj)))
        (η.comp ((trivializationAt E (TangentSpace I) a).symmL ℝ p.proj)) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
        (η.comp ((trivializationAt E (TangentSpace I) a).symmL ℝ p.proj))).const_add (Φ p).2
    exact (hasDerivAt_const (0 : ℝ) (extChartAt I a p.proj)).prodMk h2
  have huniq := hd1.unique hd2
  have heq : (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) Φ p)
      (verticalLift I p η) =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ (γ 0) (verticalLift I p η) := by
    rw [hγ0, mvfderiv_apply_eq_mfderiv_apply]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p)
      ((mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) Φ p)
        (verticalLift I p η)) = _
  rw [heq]; exact huniq

omit [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] [T2Space N] in
/-- Darboux chart characterization of the Hamiltonian vector field of `symplecticForm I N` via
`strongDualCotangentSymplecticForm` and `fderiv ℝ (g ∘ Φ.symm)`. -/
theorem strongDualCotangentSymplecticForm_mfderiv_extChartAt_hamiltonianVectorField
    (a : N) (g : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I N; ℝ⟯)
    {p : CotangentBundle I N} (hp : p.proj ∈ (chartAt H₀ a).source) (u : E × (E →L[ℝ] ℝ)) :
    strongDualCotangentSymplecticForm (V := E)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0) p)
          (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ))
            (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0)) p
            ((symplecticForm I N).hamiltonianVectorField g p))) u =
      fderiv ℝ
        (g ∘ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0)).symm)
        (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0) p) u := by
  set z₀ : CotangentBundle I N := TotalSpace.mk' (E →L[ℝ] ℝ) a 0
  set Φ := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀
  let w := Φ p
  have hchart : p ∈ (chartAt (ModelProd H₀ (E →L[ℝ] ℝ)) z₀).source :=
    mem_chartAt_cotangent_source_of_mem_chart_source I N a hp
  have hsrc : p ∈ Φ.source := by rw [extChartAt_source]; exact hchart
  have htrg : w ∈ Φ.target := Φ.map_source hsrc
  have hΦsymm : MDifferentiableWithinAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      Φ.symm (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w :=
    mdifferentiableWithinAt_extChartAt_symm htrg
  have hsymm_w : Φ.symm w = p := Φ.left_inv hsrc
  let u₀ : E × (E →L[ℝ] ℝ) := NormedSpace.fromTangentSpace (𝕜 := ℝ) w
    (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) Φ p
      ((symplecticForm I N).hamiltonianVectorField g p))
  let Dinv := mfderivWithin 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
    Φ.symm (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w
  have hDinv_u₀ : Dinv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u₀) =
      (symplecticForm I N).hamiltonianVectorField g p := by
    have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) hsrc
    have happ := congrArg (· ((symplecticForm I N).hamiltonianVectorField g p)) hcomp
    have hid : (ContinuousLinearMap.id ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p))
        ((symplecticForm I N).hamiltonianVectorField g p) =
        (symplecticForm I N).hamiltonianVectorField g p := rfl
    erw [ContinuousLinearMap.comp_apply] at happ
    exact happ.trans hid
  have hinChart := inChartAt_symplecticForm_apply z₀ htrg ![u₀, u]
  rw [RoughForm.inChartAt_apply] at hinChart
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hinChart
  have heval := (isSymplectic_symplecticForm (I := I) (M := N)).isNondegenerate
    |>.apply_hamiltonianVectorField g p (Dinv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u))
  have hpair_eq : (symplecticForm I N).1 p
      ![((symplecticForm I N).hamiltonianVectorField g p),
        Dinv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)] =
      (symplecticForm I N).1 (Φ.symm w)
        (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          Φ.symm (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w (![u₀, u] i)) := by
    rw [hsymm_w]; congr 1; funext i; fin_cases i
    · exact hDinv_u₀.symm
    · rfl
  rw [← hpair_eq, heval] at hinChart
  have hrange : range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) = Set.univ :=
    (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).range_eq_univ
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      Φ.symm w := by rwa [hrange, mdifferentiableWithinAt_univ] at hΦsymm
  have hDinv_eq : Dinv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u) =
      mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ.symm w
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u) := by
    change mfderivWithin 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) Φ.symm
      (range (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))) w _ = _
    rw [hrange, mfderivWithin_univ]
  have hchain := mvfderiv_comp_apply_of_eq (g := g) w
    (hsymm_w.symm ▸ g.contMDiff.mdifferentiableAt (by simp))
    hsymm_md hsymm_w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm u)
  rw [mvfderiv_eq_fderiv_apply] at hchain
  change fderiv ℝ (⇑g ∘ Φ.symm) w u = _ at hchain
  rw [hDinv_eq, hchain.symm] at hinChart
  exact hinChart.symm

/-- Momentum coordinate equation in any canonical Darboux chart centered at `a : N`:
`ṗ_k = -∂_{q^k} H - ∑ j, g_{kj}(q) (∂_{p_j} H) (∂_z H)`. -/
theorem mfderiv_extChartAt_snd_oneJetMetriplecticVectorField (a : N) (H : C^∞⟮MJ¹, J¹; ℝ⟯)
    {q : J¹} (hq : q.1.proj ∈ (chartAt H₀ a).source) (k : Fin (Module.finrank ℝ E)) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) _
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ))
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0)) q.1
          (TauCeti.Manifold.tangentSpaceProdEquiv q (oneJetMetriplecticVectorField I N H q)).1)).2
        (Module.finBasis ℝ E k) =
      -fderiv ℝ
          (oneJetSlice H q.2 ∘
            (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0)).symm)
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TotalSpace.mk' (E →L[ℝ] ℝ) a 0) q.1)
          (Module.finBasis ℝ E k, 0) -
        ∑ j, Riemannian.Tensor.chartGramMatrix (I := I) a q.1.proj k j *
          fiberDeriv (oneJetSlice H q.2) q.1
            (chartDualCovector (I := I) a q.1.proj j) *
          oneJetZDeriv I N H q := by
  let z₀ : CotangentBundle I N := TotalSpace.mk' (E →L[ℝ] ℝ) a 0
  let Φ := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀
  have hham_part : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ q.1)
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) Φ q.1
        ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1))).2
      (Module.finBasis ℝ E k) =
      -fderiv ℝ (oneJetSlice H q.2 ∘ Φ.symm) (Φ q.1) (Module.finBasis ℝ E k, 0) := by
    have hs := strongDualCotangentSymplecticForm_mfderiv_extChartAt_hamiltonianVectorField
      I N a (oneJetSlice H q.2) hq (Module.finBasis ℝ E k, (0 : E →L[ℝ] ℝ))
    simp only [strongDualCotangentSymplecticForm_apply, zero_apply, zero_sub] at hs
    change -_ = fderiv ℝ (oneJetSlice H q.2 ∘ Φ.symm) (Φ q.1) (Module.finBasis ℝ E k, 0) at hs
    linarith
  rw [oneJetMetriplecticVectorField_apply, map_sub, map_smul, map_sub, map_smul]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ q.1)
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) Φ q.1
          ((symplecticForm I N).hamiltonianVectorField (oneJetSlice H q.2) q.1))).2
        (Module.finBasis ℝ E k) -
      oneJetZDeriv I N H q * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ q.1)
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) Φ q.1
          (verticalLift I q.1
            (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1))))).2
        (Module.finBasis ℝ E k) = _
  rw [hham_part, extChartAt_cotangent_mfderiv_verticalLift I N a hq]
  have hvert : (innerSL ℝ (fiberDerivVec (oneJetSlice H q.2) q.1)).comp
      ((trivializationAt E (TangentSpace I) a).symmL ℝ q.1.proj) (Module.finBasis ℝ E k) =
      ∑ j, Riemannian.Tensor.chartGramMatrix (I := I) a q.1.proj k j *
        fiberDeriv (oneJetSlice H q.2) q.1
          (chartDualCovector (I := I) a q.1.proj j) := by
    rw [ContinuousLinearMap.comp_apply, ← Riemannian.Tensor.chartLocalFrame_eq_symmL,
      innerSL_apply_apply, fiberDerivVec_eq_sum_chartLocalFrame (I := I) a (oneJetSlice H q.2) hq,
      sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm, ← Riemannian.Tensor.chartGramMatrix_apply, mul_comm]
  rw [hvert, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vertical coordinate equation `ż = ∑_{i, j} g_{ij}(q) (∂_{p_i} H) (∂_{p_j} H)` in any base
chart `(chartAt H₀ a).source`. -/
theorem mvfderiv_oneJetCoordZ_eq_chartGramMatrix (a : N) (H : C^∞⟮MJ¹, J¹; ℝ⟯)
    {q : J¹} (hq : q.1.proj ∈ (chartAt H₀ a).source) :
    mvfderiv MJ¹ (oneJetCoordZ I N) q (oneJetMetriplecticVectorField I N H q) =
      ∑ i, ∑ j, Riemannian.Tensor.chartGramMatrix (I := I) a q.1.proj i j *
        fiberDeriv (oneJetSlice H q.2) q.1
          (chartDualCovector (I := I) a q.1.proj i) *
        fiberDeriv (oneJetSlice H q.2) q.1
          (chartDualCovector (I := I) a q.1.proj j) := by
  rw [mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField, ← real_inner_self_eq_norm_sq,
    ← fiberMetricPairing_def,
    fiberMetricPairing_eq_chartGramMatrix (I := I) a (oneJetSlice H q.2) (oneJetSlice H q.2) hq]

end ChartCoordinates

end MetriplecticSystem

end PaperLib.Metriplectic
