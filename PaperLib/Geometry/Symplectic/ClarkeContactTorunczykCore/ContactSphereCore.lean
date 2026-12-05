module

public import PaperLib.Geometry.SymplecticContact.GirouxThreeDim
public import PaperLib.Geometry.Contact.LegendrianOvertwisted
public import TauCeti.Geometry.Contact.Sphere

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis

/-!
# Universal Contact Sphere Reduction and Overtwisted Disk Area Identity

Establishes, purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the universal contactomorphism equivalence between arbitrary four-dimensional linear-symplectic
unit spheres `(S³, σ.sphereContactForm 3)`, `(S³, Contact.hopfStdForm)`, and Darboux
`(ℝ³, dz - y dx)`, together with boundary Legendrianity and vanishing enclosed symplectic area
for overtwisted disks in `(ℝ³, dz - y dx)`.

## Main definitions

- `radialSphereDiffeomorph`: radial unit-sphere diffeomorphism induced by a continuous linear
  equivalence.
- `southPoleS3`, `cayleyHeisenbergDenom`, `cayleyHeisenbergEmbedding`: Cayley–Heisenberg
  contact embedding of Darboux `(ℝ³, dz - y dx)` onto the punctured sphere `S³ \ {southPoleS3}`.
- `overtwistedDiskBoundary`: unit-circle boundary curve of a disk map into `ℝ³`.
- `stdSymplecticForm4`: standard linear symplectic form `dx₀ ∧ dx₂ + dx₁ ∧ dx₃` on `ℝ⁴`.

## Main results

- `isContactomorphism_radialSphereDiffeomorph`,
  `exists_contactomorphism_sphereContactForm_hopfStdForm`,
  `isTight_sphereContactForm_iff_hopfStdForm`: universal contactomorphism of 4D linear-symplectic
  spheres with `(S³, Contact.hopfStdForm)`.
- `isTight_hopfStdForm_iff_darboux3D`, `isTight_sphereContactForm_iff_darboux3D`: reduction of
  tightness on `(S³, σ.sphereContactForm 3)` to Darboux `(ℝ³, dz - y dx)`.
- `isHorizontalMap_overtwistedDiskBoundary`,
  `integral_overtwistedDiskBoundary_symplecticArea_eq_zero`: boundary Legendrianity and vanishing
  enclosed symplectic area for overtwisted disks in `(ℝ³, dz - y dx)`.

## References

- D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque 107–108 (1983), 87–161.
- Y. Eliashberg, *Contact 3-manifolds twenty years since J. Martinet's work*, Ann. Inst. Fourier
  (Grenoble) 42 (1992), 165–192.
- H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008.
-/

public section
noncomputable section

open Bundle Contact Filter Function Manifold Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

attribute [local instance] finrank_real_complex_fact'

/-! ### 1. Radial sphere contactomorphisms from linear symplectomorphisms -/

section RadialSphereContactomorphism

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private def radialSphereFun (L : E₁ ≃L[ℝ] E₂) (x : sphere (0 : E₁) 1) : sphere (0 : E₂) 1 :=
  ⟨NormedSpace.normalize (L (x : E₁)), mem_sphere_zero_iff_norm.mpr <|
    NormedSpace.norm_normalize_eq_one_iff.mpr <|
      L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere x)⟩

private theorem radialSphereFun_symm_apply (L : E₁ ≃L[ℝ] E₂) (x : sphere (0 : E₁) 1) :
    radialSphereFun L.symm (radialSphereFun L x) = x := by
  apply Subtype.ext
  change NormedSpace.normalize (L.symm (NormedSpace.normalize (L (x : E₁)))) = (x : E₁)
  have hpos : 0 < ‖L (x : E₁)‖ :=
    norm_pos_iff.mpr (L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere x))
  simp only [NormedSpace.normalize, map_smul, ContinuousLinearEquiv.symm_apply_apply,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mem_sphere_zero_iff_norm.mp x.2,
    mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private theorem contMDiff_radialSphereFun {n : ℕ}
    [Fact (Module.finrank ℝ E₁ = n + 1)] [Fact (Module.finrank ℝ E₂ = n + 1)]
    (L : E₁ ≃L[ℝ] E₂) : ContMDiff (𝓡 n) (𝓡 n) ∞ (radialSphereFun L) := by
  let g : sphere (0 : E₁) 1 → (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens E₂) :=
    fun x ↦ ⟨L (x : E₁), L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere x)⟩
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, E₂) ∞ g := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact L.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere
  exact (contMDiff_normalize_sphere (E := E₂) (n := n) (m := ∞)).comp hg

variable (n : ℕ) [Fact (Module.finrank ℝ E₁ = n + 1)] [Fact (Module.finrank ℝ E₂ = n + 1)]

/-- The radial diffeomorphism `x ↦ ‖L x‖⁻¹ • L x` between unit spheres induced by `L`. -/
def radialSphereDiffeomorph (L : E₁ ≃L[ℝ] E₂) :
    sphere (0 : E₁) 1 ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : E₂) 1 where
  toFun := radialSphereFun L; invFun := radialSphereFun L.symm
  left_inv := radialSphereFun_symm_apply L; right_inv := radialSphereFun_symm_apply L.symm
  contMDiff_toFun := contMDiff_radialSphereFun L
  contMDiff_invFun := contMDiff_radialSphereFun L.symm

/-- Ambient evaluation formula for `radialSphereDiffeomorph`. -/
@[simp, grind =]
theorem coe_radialSphereDiffeomorph_apply
    (L : E₁ ≃L[ℝ] E₂) (x : sphere (0 : E₁) 1) :
    (radialSphereDiffeomorph n L x : E₂) =
      ‖L (x : E₁)‖⁻¹ • L (x : E₁) := by rfl

/-- Inverse of `radialSphereDiffeomorph`. -/
@[simp]
theorem radialSphereDiffeomorph_symm (L : E₁ ≃L[ℝ] E₂) :
    (radialSphereDiffeomorph n L).symm =
      radialSphereDiffeomorph n L.symm := by rfl

section SymplecticPullback
variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  (σ₁ : SymplecticForm E₁) (σ₂ : SymplecticForm E₂)
  (L : E₁ ≃L[ℝ] E₂) (hL : ∀ u v, σ₂ (L u) (L v) = σ₁ u v)
include hL

/-- Conformal pullback of a sphere contact form under the radial sphere diffeomorphism of `L`. -/
theorem mpullback_sphereContactForm_sphereContactDiffeomorph (x : sphere (0 : E₁) 1) :
    (SmoothForm.mpullback (radialSphereDiffeomorph n L)
      (radialSphereDiffeomorph n L).contMDiff
      (σ₂.sphereContactForm n)).1 x =
      (‖L (x : E₁)‖ ^ 2)⁻¹ • (σ₁.sphereContactForm n).1 x := by
  let Φ := radialSphereDiffeomorph n L
  let lam : E₁ → ℝ := fun y ↦ ‖L y‖⁻¹; let g : E₁ → E₂ := fun y ↦ lam y • L y
  have hLx_ne : L (x : E₁) ≠ 0 := L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere x)
  have hg_fd : HasFDerivAt g (lam (x : E₁) • L.toContinuousLinearMap +
      (fderiv ℝ lam (x : E₁)).smulRight (L (x : E₁))) (x : E₁) :=
    ((((contDiffAt_norm ℝ hLx_ne).differentiableAt one_ne_zero).comp (x : E₁)
      L.differentiableAt).inv (norm_ne_zero_iff.mpr hLx_ne)).hasFDerivAt.smul L.hasFDerivAt
  ext v; obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  simp only [SmoothForm.mpullback_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [show (fun i : Fin 1 ↦ mfderiv (𝓡 n) (𝓡 n) Φ x (![u] i)) =
      ![mfderiv (𝓡 n) (𝓡 n) Φ x u] by ext i; fin_cases i; rfl,
    SymplecticForm.sphereContactForm_apply, SymplecticForm.sphereContactForm_apply]
  have hvel : mvfderiv (𝓡 n) ((↑) : sphere (0 : E₂) 1 → E₂) (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x u) =
      fderiv ℝ g (x : E₁) (mvfderiv (𝓡 n) ((↑) : sphere (0 : E₁) 1 → E₁) x u) := by
    rw [← mvfderiv_comp_apply x (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
      (Φ.contMDiff.mdifferentiableAt (by simp)),
      show ((↑) : sphere (0 : E₂) 1 → E₂) ∘ Φ = g ∘ ((↑) : sphere (0 : E₁) 1 → E₁) from rfl,
      mvfderiv_comp_apply x hg_fd.differentiableAt.mdifferentiableAt
        (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv]; rfl
  rw [hvel, hg_fd.fderiv]; set w : E₁ := mvfderiv (𝓡 n) ((↑) : sphere (0 : E₁) 1 → E₁) x u
  change 2⁻¹ * σ₂ (lam (x : E₁) • L (x : E₁))
      (lam (x : E₁) • L w + (fderiv ℝ lam (x : E₁) w) • L (x : E₁)) =
    (‖L (x : E₁)‖ ^ 2)⁻¹ * (2⁻¹ * σ₁ (x : E₁) w)
  have hlin : σ₂ (lam (x : E₁) • L (x : E₁))
      (lam (x : E₁) • L w + (fderiv ℝ lam (x : E₁) w) • L (x : E₁)) =
      lam (x : E₁) * (lam (x : E₁) * σ₂ (L (x : E₁)) (L w) +
        (fderiv ℝ lam (x : E₁) w) * σ₂ (L (x : E₁)) (L (x : E₁))) := by
    change σ₂.toBilinForm (lam (x : E₁) • L (x : E₁)) _ = _
    rw [map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul]; simp only [smul_eq_mul]
  rw [hlin, σ₂.self_eq_zero, mul_zero, add_zero, hL (x : E₁) w]; dsimp only [lam]; ring

/-- The radial sphere diffeomorphism of `L` preserves coorientation of sphere contact forms. -/
theorem preservesCoorientation_radialSphereDiffeomorph :
    (radialSphereDiffeomorph n L).PreservesCoorientation
      (σ₁.sphereContactForm n) (σ₂.sphereContactForm n) := by
  rw [Diffeomorph.preservesCoorientation_def]; intro x
  have hpos : 0 < ‖L (x : E₁)‖ :=
    norm_pos_iff.mpr (L.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere x))
  exact ⟨(‖L (x : E₁)‖ ^ 2)⁻¹, by positivity,
    mpullback_sphereContactForm_sphereContactDiffeomorph n σ₁ σ₂ L hL x⟩

/-- The radial sphere diffeomorphism of `L` is a contactomorphism of sphere contact forms. -/
theorem isContactomorphism_radialSphereDiffeomorph :
    (radialSphereDiffeomorph n L).IsContactomorphism
      (σ₁.sphereContactForm n) (σ₂.sphereContactForm n) :=
  (preservesCoorientation_radialSphereDiffeomorph
    n σ₁ σ₂ L hL).isContactomorphism

end SymplecticPullback
end RadialSphereContactomorphism

section UniversalFourDimSphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3 + 1)] (σ : SymplecticForm E)

/-- Every 4D symplectic inner product space is continuously linearly symplectomorphic to `ℂ²`. -/
theorem exists_linearSymplectomorphism_complexTwo :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℂ (Fin 2),
      ∀ u v : E, stdComplexEuclideanSymplecticForm 2 (L u) (L v) = σ u v := by
  have hdimE : Module.finrank ℝ E = 2 * 2 := by
    have h := (Fact.out : Module.finrank ℝ E = 3 + 1); omega
  have hdimC : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 2 * 2 := by
    have h := (Fact.out : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1); omega
  obtain ⟨e₁, he₁⟩ := σ.exists_continuousLinearEquiv_stdSymplecticForm_of_finrank_eq hdimE
  let ωC := stdComplexEuclideanSymplecticForm 2
  obtain ⟨e₂, he₂⟩ := ωC.exists_continuousLinearEquiv_stdSymplecticForm_of_finrank_eq hdimC
  exact ⟨e₁.trans e₂.symm, fun u v ↦
    ((SymplecticForm.isSymplectomorphism_iff.mp he₂.symm) (e₁ u) (e₁ v)).trans
      ((SymplecticForm.isSymplectomorphism_iff.mp he₁) u v)⟩

/-- Every 4D linear-symplectic sphere `(S³, σ.sphereContactForm 3)` is contactomorphic to
`(S³, Contact.hopfStdForm)`. -/
theorem exists_contactomorphism_sphereContactForm_hopfStdForm :
    ∃ Φ : sphere (0 : E) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      Φ.IsContactomorphism (σ.sphereContactForm 3) Contact.hopfStdForm := by
  obtain ⟨L, hL⟩ := exists_linearSymplectomorphism_complexTwo σ
  exact ⟨radialSphereDiffeomorph 3 L,
    isContactomorphism_radialSphereDiffeomorph 3
      σ (stdComplexEuclideanSymplecticForm 2) L hL⟩

/-- Tightness of `(S³, σ.sphereContactForm 3)` is equivalent to tightness of `(S³, hopfStdForm)`. -/
theorem isTight_sphereContactForm_iff_hopfStdForm :
    PaperLib.Geometry.Contact.IsTight (𝓡 3) (σ.sphereContactForm 3) ↔
      PaperLib.Geometry.Contact.IsTight (𝓡 3) Contact.hopfStdForm := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [(Fact.out : Module.finrank ℝ E = 3 + 1)]; exact Nat.succ_pos 3)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have : Nonempty (sphere (0 : E) 1) := ⟨⟨NormedSpace.normalize v,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr hv)⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_contactomorphism_sphereContactForm_hopfStdForm σ
  exact PaperLib.Geometry.Contact.isTight_contactomorphism_iff hΦ

end UniversalFourDimSphere

/-! ### 2. Cayley–Heisenberg contact embedding and equivalence with Darboux `(ℝ³, dz - y dx)` -/

section CayleyHeisenbergEquivalence

/-- The south pole `(0, -1) ∈ S³ ⊂ ℂ²` omitted by the Cayley–Heisenberg contact embedding. -/
def southPoleS3 : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![(0 : ℂ), (-1 : ℂ)], mem_sphere_zero_iff_norm.mpr <| by
    have hsq : ‖WithLp.toLp 2 ![(0 : ℂ), (-1 : ℂ)]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℂ), (-1 : ℂ)])]⟩

/-- Ambient evaluation of `southPoleS3`. -/
@[simp, grind =]
theorem coe_southPoleS3 :
    (southPoleS3 : EuclideanSpace ℂ (Fin 2)) = WithLp.toLp 2 ![(0 : ℂ), (-1 : ℂ)] := by rfl

private def cscW (p : ℝ × ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I

private def cscZeta (p : ℝ × ℝ × ℝ) : ℂ :=
  ((1 + (p.1 ^ 2 + p.2.1 ^ 2) / 4 : ℝ) : ℂ) + ((p.1 * p.2.1 / 2 - p.2.2 : ℝ) : ℂ) * Complex.I

private theorem re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

private theorem im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

/-- Conformal factor denominator `‖ζ(x, y, z)‖² ≥ 1` of the Cayley–Heisenberg map. -/
def cayleyHeisenbergDenom (p : ℝ × ℝ × ℝ) : ℝ := Complex.normSq (cscZeta p)

/-- Explicit algebraic formula for `cayleyHeisenbergDenom`. -/
theorem cayleyHeisenbergDenom_apply (p : ℝ × ℝ × ℝ) :
    cayleyHeisenbergDenom p =
      (1 + (p.1 ^ 2 + p.2.1 ^ 2) / 4) ^ 2 + (p.1 * p.2.1 / 2 - p.2.2) ^ 2 :=
  Complex.normSq_add_mul_I _ _

/-- Strict positivity bound `0 < cayleyHeisenbergDenom p`. -/
theorem cayleyHeisenbergDenom_pos (p : ℝ × ℝ × ℝ) : 0 < cayleyHeisenbergDenom p := by
  rw [cayleyHeisenbergDenom_apply]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg (p.1 * p.2.1 / 2 - p.2.2)]

private theorem cscZeta_ne_zero (p : ℝ × ℝ × ℝ) : cscZeta p ≠ 0 :=
  Complex.normSq_pos.mp (cayleyHeisenbergDenom_pos p)

private def cscPairToC2 : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun q := WithLp.toLp 2 ![q.1, q.2]
      map_add' _ _ := by ext i; fin_cases i <;> rfl
      map_smul' _ _ := by ext i; fin_cases i <;> rfl }

@[simp] private theorem cscPairToC2_zero (q : ℂ × ℂ) : cscPairToC2 q 0 = q.1 := rfl

@[simp] private theorem cscPairToC2_one (q : ℂ × ℂ) : cscPairToC2 q 1 = q.2 := rfl

private def cscAmbient (p : ℝ × ℝ × ℝ) : EuclideanSpace ℂ (Fin 2) :=
  cscPairToC2 (cscW p / cscZeta p, 2 / cscZeta p - 1)

private theorem norm_cscAmbient_sq (p : ℝ × ℝ × ℝ) : ‖cscAmbient p‖ ^ 2 = 1 := by
  have hz0 := cscZeta_ne_zero p
  have hns0 : Complex.normSq (cscZeta p) ≠ 0 := (cayleyHeisenbergDenom_pos p).ne'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  dsimp only [cscAmbient]; rw [cscPairToC2_zero, cscPairToC2_one, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, show (2 : ℂ) / cscZeta p - 1 = (2 - cscZeta p) / cscZeta p by
      field_simp, map_div₀, map_div₀, ← add_div, div_eq_one_iff_eq hns0]
  rw [show Complex.normSq (2 - cscZeta p) = (1 - (p.1 ^ 2 + p.2.1 ^ 2) / 4) ^ 2 +
      (p.1 * p.2.1 / 2 - p.2.2) ^ 2 by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat, show (cscZeta p).re = 1 + (p.1 ^ 2 + p.2.1 ^ 2) / 4 from
        re_ofReal_add_mul_I _ _, show (cscZeta p).im = p.1 * p.2.1 / 2 - p.2.2 from
        im_ofReal_add_mul_I _ _]; ring,
    show Complex.normSq (cscW p) = p.1 ^ 2 + p.2.1 ^ 2 from Complex.normSq_add_mul_I _ _,
    show Complex.normSq (cscZeta p) = cayleyHeisenbergDenom p from rfl,
    cayleyHeisenbergDenom_apply]; ring

/-- **Cayley–Heisenberg contact embedding** `Ψ : ℝ³ ↪ S³ ⊂ ℂ²` onto `S³ \ {southPoleS3}`,
pulling back `Contact.hopfStdForm` to
`(cayleyHeisenbergDenom p)⁻¹ • (innerProductContactForm ℝ)`. -/
def cayleyHeisenbergEmbedding (p : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨cscAmbient p, mem_sphere_zero_iff_norm.mpr <| by
    nlinarith [norm_cscAmbient_sq p, norm_nonneg (cscAmbient p)]⟩

private def cscDx : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def cscDy : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def cscDz : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def cscImCLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I

@[simp] private theorem cscImCLM_apply (r : ℝ) : cscImCLM r = (r : ℂ) * Complex.I := by
  simp [cscImCLM, Complex.real_smul]

private theorem contDiff_cscZeta : ContDiff ℝ ∞ cscZeta :=
  (Complex.ofRealCLM.contDiff.comp <| contDiff_const.add
    (((cscDx.contDiff.pow 2).add (cscDy.contDiff.pow 2)).div_const 4)).add
      ((Complex.ofRealCLM.contDiff.comp <|
        ((cscDx.contDiff.mul cscDy.contDiff).div_const 2).sub cscDz.contDiff).mul contDiff_const)

private theorem contDiff_cayleyHeisenbergDenom : ContDiff ℝ ∞ cayleyHeisenbergDenom := by
  rw [show cayleyHeisenbergDenom =
      fun p ↦ (Complex.reCLM (cscZeta p)) ^ 2 + (Complex.imCLM (cscZeta p)) ^ 2 from
    funext fun p ↦ by simp [cayleyHeisenbergDenom, Complex.normSq_apply, sq]]
  exact ((Complex.reCLM.contDiff.comp contDiff_cscZeta).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_cscZeta).pow 2)

/-- Smoothness of `cayleyHeisenbergEmbedding`. -/
theorem contMDiff_cayleyHeisenbergEmbedding :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ cayleyHeisenbergEmbedding := by
  have hW : ContDiff ℝ ∞ cscW := (Complex.ofRealCLM.contDiff.comp cscDx.contDiff).add
    ((Complex.ofRealCLM.contDiff.comp cscDy.contDiff).mul contDiff_const)
  have hinv : ContDiff ℝ ∞ (fun p ↦ (cscZeta p)⁻¹) := contDiff_cscZeta.inv cscZeta_ne_zero
  have h0 : ContDiff ℝ ∞ (fun p ↦ cscW p / cscZeta p) := by
    simpa only [div_eq_mul_inv] using hW.mul hinv
  have h1 : ContDiff ℝ ∞ (fun p ↦ (2 : ℂ) / cscZeta p - 1) := by
    simpa only [div_eq_mul_inv] using (contDiff_const.mul hinv).sub contDiff_const
  exact ContMDiff.codRestrict_sphere (cscPairToC2.contDiff.comp (h0.prodMk h1)).contMDiff _

private def cscLeftInv (u : EuclideanSpace ℂ (Fin 2)) : ℝ × ℝ × ℝ :=
  let w := 2 * u 0 / (1 + u 1); let ζ := 2 / (1 + u 1)
  (w.re, w.im, w.re * w.im / 2 - ζ.im)

private theorem cscLeftInv_comp_cscAmbient (p : ℝ × ℝ × ℝ) : cscLeftInv (cscAmbient p) = p := by
  have hz0 := cscZeta_ne_zero p; dsimp only [cscLeftInv, cscAmbient]
  rw [cscPairToC2_zero, cscPairToC2_one, show (1 : ℂ) + (2 / cscZeta p - 1) = 2 / cscZeta p by
    ring, show 2 * (cscW p / cscZeta p) / (2 / cscZeta p) = cscW p by field_simp,
    show (2 : ℂ) / (2 / cscZeta p) = cscZeta p by field_simp]
  dsimp only [cscW, cscZeta]; rw [re_ofReal_add_mul_I, im_ofReal_add_mul_I, im_ofReal_add_mul_I]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

private theorem one_add_coord_one_ne_zero {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hz : z ≠ southPoleS3) : (1 : ℂ) + (z : EuclideanSpace ℂ (Fin 2)) 1 ≠ 0 := by
  intro h0; have hz1 : (z : EuclideanSpace ℂ (Fin 2)) 1 = -1 := by linear_combination h0
  have hns : ‖(z : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp z.2]; ring
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hz1] at hns
  have hz0 : (z : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by norm_num at hns; exact hns
  apply hz; apply Subtype.ext; ext i; fin_cases i <;> simpa [southPoleS3] using ‹_›

private theorem cayleyHeisenbergEmbedding_cscLeftInv {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hz : z ≠ southPoleS3) :
    cayleyHeisenbergEmbedding (cscLeftInv (z : EuclideanSpace ℂ (Fin 2))) = z := by
  have h1ne := one_add_coord_one_ne_zero hz
  set u0 : ℂ := (z : EuclideanSpace ℂ (Fin 2)) 0; set u1 : ℂ := (z : EuclideanSpace ℂ (Fin 2)) 1
  set w : ℂ := 2 * u0 / (1 + u1); set ζ : ℂ := 2 / (1 + u1)
  have hunit : Complex.normSq u0 + Complex.normSq u1 = 1 := by
    have hns : ‖(z : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp z.2]; ring
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq] at hns
  have hW_eq : cscW (cscLeftInv (z : EuclideanSpace ℂ (Fin 2))) = w :=
    Complex.ext (re_ofReal_add_mul_I _ _) (im_ofReal_add_mul_I _ _)
  have hZeta_eq : cscZeta (cscLeftInv (z : EuclideanSpace ℂ (Fin 2))) = ζ := by
    apply Complex.ext
    · rw [cscZeta, re_ofReal_add_mul_I]
      have hns1 : Complex.normSq (1 + u1) ≠ 0 := (Complex.normSq_pos.mpr h1ne).ne'
      change 1 + (w.re ^ 2 + w.im ^ 2) / 4 = ζ.re
      rw [show ζ.re = 2 * (1 + u1.re) / Complex.normSq (1 + u1) by
          dsimp only [ζ]; rw [Complex.div_re]; simp [Complex.add_re],
        show w.re ^ 2 + w.im ^ 2 = 4 * Complex.normSq u0 / Complex.normSq (1 + u1) by
          rw [show w.re ^ 2 + w.im ^ 2 = Complex.normSq w by simp [Complex.normSq_apply, sq]]
          dsimp only [w]; rw [map_div₀, map_mul]; norm_num]
      field_simp
      rw [show Complex.normSq (1 + u1) = 1 + 2 * u1.re + Complex.normSq u1 by
        simp [Complex.normSq_apply]; ring]; linear_combination hunit
    · rw [cscZeta, im_ofReal_add_mul_I]
      change w.re * w.im / 2 - (w.re * w.im / 2 - ζ.im) = ζ.im; ring
  apply Subtype.ext; ext i; fin_cases i
  · change cscW _ / cscZeta _ = u0; rw [hW_eq, hZeta_eq]; dsimp only [w, ζ]; field_simp
  · change 2 / cscZeta _ - 1 = u1; rw [hZeta_eq]; dsimp only [ζ]; field_simp; ring

private def cscCoordCLM (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
  ContinuousLinearMap.restrictScalars ℝ (EuclideanSpace.proj (𝕜 := ℂ) i)

private theorem contDiffAt_cscLeftInv_of_ne {u : EuclideanSpace ℂ (Fin 2)}
    (h1ne : (1 : ℂ) + u 1 ≠ 0) : ContDiffAt ℝ ∞ cscLeftInv u := by
  have hdinv : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℂ (Fin 2) ↦ ((1 : ℂ) + v 1)⁻¹) u :=
    ((contDiff_const.add (cscCoordCLM 1).contDiff).contDiffAt).inv h1ne
  have hw : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℂ (Fin 2) ↦ 2 * v 0 / (1 + v 1)) u :=
    ((contDiffAt_const.mul (cscCoordCLM 0).contDiff.contDiffAt).mul hdinv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hζ : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℂ (Fin 2) ↦ (2 : ℂ) / (1 + v 1)) u :=
    (contDiffAt_const.mul hdinv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hx := Complex.reCLM.contDiff.contDiffAt.comp u hw
  have hy := Complex.imCLM.contDiff.contDiffAt.comp u hw
  exact (hx.prodMk (hy.prodMk (((hx.mul hy).div_const (2 : ℝ)).sub
    (Complex.imCLM.contDiff.contDiffAt.comp u hζ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

/-- Injectivity of `cayleyHeisenbergEmbedding`. -/
theorem injective_cayleyHeisenbergEmbedding : Injective cayleyHeisenbergEmbedding :=
    fun p₁ p₂ h ↦ by
  rw [← cscLeftInv_comp_cscAmbient p₁, ← cscLeftInv_comp_cscAmbient p₂]
  exact congrArg (cscLeftInv ∘ Subtype.val) h

/-- The image of `cayleyHeisenbergEmbedding` is the punctured three-sphere `S³ \ {southPoleS3}`. -/
theorem range_cayleyHeisenbergEmbedding :
    Set.range cayleyHeisenbergEmbedding = {southPoleS3}ᶜ := by
  ext z; simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨p, hp⟩ heq ↦ ?_, fun hz ↦
    ⟨cscLeftInv (z : EuclideanSpace ℂ (Fin 2)), cayleyHeisenbergEmbedding_cscLeftInv hz⟩⟩
  have h1 : (2 : ℂ) / cscZeta p - 1 = -1 := by
    have h := congrArg (fun w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      (w : EuclideanSpace ℂ (Fin 2)) 1) (hp.trans heq)
    simpa [cayleyHeisenbergEmbedding, cscAmbient, southPoleS3] using h
  have h2 : (2 : ℂ) / cscZeta p = 0 := by linear_combination h1
  exact absurd ((div_eq_zero_iff.mp h2).resolve_left (by norm_num)) (cscZeta_ne_zero p)

/-- Pointwise differential bijectivity of `cayleyHeisenbergEmbedding`. -/
theorem bijective_mfderiv_cayleyHeisenbergEmbedding (p : ℝ × ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergEmbedding p) := by
  have hne : cayleyHeisenbergEmbedding p ≠ southPoleS3 := by
    rw [← Set.mem_compl_singleton_iff, ← range_cayleyHeisenbergEmbedding]; exact ⟨p, rfl⟩
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergEmbedding p) := by
    have hd1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (cscLeftInv ∘ Subtype.val)
        (cayleyHeisenbergEmbedding p) :=
      ((contDiffAt_cscLeftInv_of_ne
        (one_add_coord_one_ne_zero hne)).contMDiffAt.mdifferentiableAt (by simp)).comp
          (cayleyHeisenbergEmbedding p) (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
    have hmv : mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
        ((cscLeftInv ∘ Subtype.val) ∘ cayleyHeisenbergEmbedding) p =
        mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) _root_.id p :=
      Filter.EventuallyEq.mvfderiv_eq (Eventually.of_forall cscLeftInv_comp_cscAmbient)
    refine Function.LeftInverse.injective (g := fun w ↦ (NormedSpace.fromTangentSpace
      (𝕜 := ℝ) p).symm (mvfderiv (𝓡 3) (cscLeftInv ∘ Subtype.val)
        (cayleyHeisenbergEmbedding p) w)) fun v ↦ ?_
    have hv := congrArg (fun L ↦ L v) hmv
    rw [mvfderiv_comp_apply p hd1
      ((contMDiff_cayleyHeisenbergEmbedding p).mdifferentiableAt (by simp)),
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      fderiv_id, ContinuousLinearMap.id_apply] at hv
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv)
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) =
      Module.finrank ℝ (TangentSpace (𝓡 3) (cayleyHeisenbergEmbedding p)) := by
    rw [finrank_tangentSpace, finrank_tangentSpace]
    change Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)); simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Exact pullback formula `Ψ^* hopfStdForm = (cayleyHeisenbergDenom)⁻¹ • (dz - y dx)`. -/
theorem mpullback_cayleyHeisenbergEmbedding_hopfStdForm (p : ℝ × ℝ × ℝ) :
    (SmoothForm.mpullback cayleyHeisenbergEmbedding contMDiff_cayleyHeisenbergEmbedding
      Contact.hopfStdForm).1 p =
      (cayleyHeisenbergDenom p)⁻¹ • (innerProductContactForm ℝ).1 p := by
  ext v; obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  simp only [SmoothForm.mpullback_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    innerProductContactForm_apply, RCLike.inner_apply, conj_trivial]
  rw [show (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergEmbedding p (![u] i)) =
    ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergEmbedding p u] by ext i; fin_cases i; rfl,
    show Contact.hopfStdForm = (stdComplexEuclideanSymplecticForm 2).sphereContactForm 3 from rfl,
    SymplecticForm.sphereContactForm_apply]
  let w : ℝ × ℝ × ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p u
  have hvel : mvfderiv (𝓡 3) ((↑) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 →
      EuclideanSpace ℂ (Fin 2)) (cayleyHeisenbergEmbedding p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) cayleyHeisenbergEmbedding p u) =
      fderiv ℝ cscAmbient p w := by
    rw [← mvfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
      ((contMDiff_cayleyHeisenbergEmbedding p).mdifferentiableAt (by simp)),
      mvfderiv_eq_fderiv]; rfl
  rw [hvel, stdComplexEuclideanSymplecticForm_eq_im_inner]
  have hx := cscDx.hasFDerivAt (x := p); have hy := cscDy.hasFDerivAt (x := p)
  let dW := Complex.ofRealCLM.comp cscDx + cscImCLM.comp cscDy
  let dR := (p.1 / 2) • cscDx + (p.2.1 / 2) • cscDy
  let dT := (p.2.1 / 2) • cscDx + (p.1 / 2) • cscDy - cscDz
  let dZ := Complex.ofRealCLM.comp dR + cscImCLM.comp dT
  have hW_fd : HasFDerivAt cscW dW p := dW.hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [dW, cscW, cscDx, cscDy])
  have hR_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ 1 + (q.1 ^ 2 + q.2.1 ^ 2) / 4) dR p :=
    ((((hasFDerivAt_const (1 : ℝ) p).add (((hx.pow 2).add (hy.pow 2)).mul_const (4⁻¹ : ℝ)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [cscDx, cscDy,
        div_eq_mul_inv]))
      |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
        simp [dR, cscDx, cscDy, nsmul_eq_mul, smul_eq_mul]; ring))
  have hT_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 * q.2.1 / 2 - q.2.2) dT p :=
    (((((hx.mul hy).mul_const (2⁻¹ : ℝ)).sub (cscDz.hasFDerivAt (x := p))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [cscDx, cscDy, cscDz, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [dT, cscDx, cscDy, cscDz, smul_eq_mul]; ring))
  have hZ_fd : HasFDerivAt cscZeta dZ p := ((Complex.ofRealCLM.hasFDerivAt.comp p hR_fd).add
    (cscImCLM.hasFDerivAt.comp p hT_fd)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [cscZeta])
  have hZ0 := cscZeta_ne_zero p
  let invCLM : ℂ →L[ℝ] ℂ := ContinuousLinearMap.restrictScalars ℝ
    (ContinuousLinearMap.toSpanSingleton ℂ (-(cscZeta p ^ 2)⁻¹))
  have hZinv_fd : HasFDerivAt (fun q ↦ (cscZeta q)⁻¹) (invCLM.comp dZ) p :=
    ((hasDerivAt_inv hZ0).hasFDerivAt.restrictScalars ℝ).comp p hZ_fd
  have h0_fd : HasFDerivAt (fun q ↦ cscW q / cscZeta q) _ p :=
    (hW_fd.mul hZinv_fd).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have h1_fd : HasFDerivAt (fun q ↦ (2 : ℂ) / cscZeta q - 1) _ p :=
    (((hasFDerivAt_const (2 : ℂ) p).mul hZinv_fd).sub (hasFDerivAt_const (1 : ℂ) p))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
  have hA_fd : HasFDerivAt cscAmbient _ p := (cscPairToC2.hasFDerivAt.comp p
    (h0_fd.prodMk h1_fd)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hA_fd.fderiv, PiLp.inner_apply, Fin.sum_univ_two]
  dsimp only [cayleyHeisenbergEmbedding, cscAmbient, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  rw [cscPairToC2_zero, cscPairToC2_zero, cscPairToC2_one, cscPairToC2_one]
  set W : ℂ := cscW p; set Z : ℂ := cscZeta p
  have hinv_apply (z : ℂ) : invCLM z = -(Z ^ 2)⁻¹ * z := by
    change z • -(Z ^ 2)⁻¹ = -(Z ^ 2)⁻¹ * z; rw [smul_eq_mul, mul_comm]
  have hkey : starRingEnd ℂ W * W + 4 - 2 * starRingEnd ℂ Z = 2 * Z := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, W, Z, cscW, cscZeta] <;> ring
  have hZc0 : starRingEnd ℂ Z ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hZ0
  have hinner : inner ℂ (W / Z) ((W • (invCLM.comp dZ) + Z⁻¹ • dW) w) +
      inner ℂ ((2 : ℂ) / Z - 1)
        (((2 : ℂ) • (invCLM.comp dZ) + Z⁻¹ • (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℂ) - 0) w) =
      (starRingEnd ℂ W * dW w - 2 * dZ w) / (Complex.normSq Z : ℂ) := by
    have h0 : ((2 : ℂ) • (invCLM.comp dZ) + Z⁻¹ • (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℂ) - 0) w =
        (2 : ℂ) * invCLM (dZ w) := by simp
    rw [h0]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hinv_apply, smul_eq_mul, RCLike.inner_apply, map_div₀, map_sub, map_one, map_ofNat]
    rw [← Complex.mul_conj Z]; field_simp [hZ0, hZc0]; linear_combination -dZ w * hkey
  have him : (starRingEnd ℂ W * dW w - 2 * dZ w).im = 2 * (w.2.2 - w.1 * p.2.1) := by
    simp [W, cscW, dW, dZ, dR, dT, cscDx, cscDy, cscDz]; ring
  rw [show inner ℂ (W / Z) _ + inner ℂ ((2 : ℂ) / Z - 1) _ = _ from hinner, Complex.div_ofReal_im,
    him]
  change 2⁻¹ * (2 * (w.2.2 - w.1 * p.2.1) / Complex.normSq Z) =
    (Complex.normSq Z)⁻¹ * (w.2.2 - w.1 * p.2.1); ring

/-- Any map `f : ℝ × ℝ → S³` that is smooth on an open neighborhood `U` containing the origin
omits at least one point `q ∈ S³` from `f '' U`. -/
theorem exists_notMem_image_overtwistedDisk_sphere
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (h0 : (0 : ℝ × ℝ) ∈ U)
    {f : ℝ × ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f U) :
    ∃ q : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, q ∉ f '' U := by
  have hcoe_diff : DifferentiableOn ℝ (fun p : ℝ × ℝ ↦ (f p : EuclideanSpace ℂ (Fin 2))) U :=
    fun p hp ↦ (mdifferentiableAt_iff_differentiableAt.mp <|
      (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero).comp p
        (((hf p hp).contMDiffAt (hU_open.mem_nhds hp)).mdifferentiableAt
          (by simp))).differentiableWithinAt
  let F : ℝ × (ℝ × ℝ) → EuclideanSpace ℂ (Fin 2) := fun q ↦ q.1 • (f q.2 : EuclideanSpace ℂ (Fin 2))
  have hF_diff : DifferentiableOn ℝ F ((Set.univ : Set ℝ) ×ˢ U) :=
    differentiable_fst.differentiableOn.smul (hcoe_diff.comp differentiable_snd.differentiableOn
      (show Set.MapsTo (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) ((Set.univ : Set ℝ) ×ˢ U) U from
        fun _ h ↦ h.2))
  have hdimH : dimH ((Set.univ : Set ℝ) ×ˢ U) < Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) :=
    (dimH_mono (subset_univ _)).trans_lt <| by
      have hC : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1 := Fact.out
      simpa only [Real.dimH_univ_eq_finrank, Nat.cast_lt, Module.finrank_prod, Module.finrank_self,
        hC] using (by decide : 1 + (1 + 1) < 3 + 1)
  obtain ⟨a, ha⟩ := (hF_diff.dense_compl_image_of_dimH_lt_finrank hdimH).nonempty
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨(0, 0), ⟨trivial, h0⟩, by simp [F]⟩
  refine ⟨⟨NormedSpace.normalize a,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr ha0)⟩, ?_⟩
  rintro ⟨p, hpU, hp⟩; refine ha ⟨(‖a‖, p), ⟨trivial, hpU⟩, ?_⟩
  have hpa : (f p : EuclideanSpace ℂ (Fin 2)) = ‖a‖⁻¹ • a := congrArg Subtype.val hp
  simp only [F, hpa, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0), one_smul]

private theorem isOvertwistedDisk_sphere_congr
    {f g : ℝ × ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hf : PaperLib.Geometry.Contact.IsOvertwistedDisk (𝓡 3) Contact.hopfStdForm f)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hDW : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ W)
    (heq : ∀ p ∈ W, g p = f p) :
    PaperLib.Geometry.Contact.IsOvertwistedDisk (𝓡 3) Contact.hopfStdForm g := by
  rw [PaperLib.Geometry.Contact.isOvertwistedDisk_iff] at hf ⊢
  obtain ⟨hdim, hα, ⟨U, hU_open, hDU, hf_smooth, hf_injU⟩, hf_injD, hf_bdry, hf_0, hf_int⟩ := hf
  let V := U ∩ W; have hV_open := hU_open.inter hW_open
  have hDV : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ V := Set.subset_inter hDU hDW
  have hmf (p : ℝ × ℝ) (hp : p ∈ V) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g p = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p :=
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨V, hV_open.mem_nhds hp, fun q hq ↦ heq q hq.2⟩).mfderiv_eq
  refine ⟨hdim, hα, ⟨V, hV_open, hDV,
    (hf_smooth.mono Set.inter_subset_left).congr fun p hp ↦ heq p hp.2,
    fun p hp ↦ by rw [hmf p hp]; exact hf_injU p hp.1⟩,
    fun p₁ hp₁ p₂ hp₂ h ↦ hf_injD hp₁ hp₂ (by rwa [← heq p₁ (hDW hp₁), ← heq p₂ (hDW hp₂)]),
    fun p hp ↦ by
      have hpV : p ∈ V := hDV (by simp [hp]); rw [heq p hpV.2, hmf p hpV]; exact hf_bdry p hp,
    by have h0V : (0 : ℝ × ℝ) ∈ V := hDV (by simp); rw [heq 0 h0V.2, hmf 0 h0V]; exact hf_0,
    fun p hp0 hp1 ↦ by
      have hpV : p ∈ V := hDV (le_of_lt hp1); rw [heq p hpV.2, hmf p hpV]; exact hf_int p hp0 hp1⟩

private theorem isOvertwistedDisk_darboux3D_of_sphere_avoids_southPole
    {f : ℝ × ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hf : PaperLib.Geometry.Contact.IsOvertwistedDisk (𝓡 3) Contact.hopfStdForm f)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hDW : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ W)
    (havoid : ∀ p ∈ W, f p ≠ southPoleS3) :
    PaperLib.Geometry.Contact.IsOvertwistedDisk 𝓘(ℝ, ℝ × ℝ × ℝ) (innerProductContactForm ℝ)
      (fun p ↦ cscLeftInv (f p : EuclideanSpace ℂ (Fin 2))) := by
  let ψ := cayleyHeisenbergEmbedding
  let f₂ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ cscLeftInv (f p : EuclideanSpace ℂ (Fin 2))
  have hg : PaperLib.Geometry.Contact.IsOvertwistedDisk (𝓡 3) Contact.hopfStdForm (ψ ∘ f₂) :=
    isOvertwistedDisk_sphere_congr hf hW_open hDW fun p hp ↦
      cayleyHeisenbergEmbedding_cscLeftInv (havoid p hp)
  rw [PaperLib.Geometry.Contact.isOvertwistedDisk_iff] at hf hg ⊢
  obtain ⟨-, -, ⟨U₀, hU₀_open, hDU₀, hf_smooth, -⟩, -, -, -, -⟩ := hf
  obtain ⟨-, -, ⟨U, hU_open, hDU, -, hg_injU⟩, hg_injD, hg_bdry, hg_0, hg_int⟩ := hg
  let V := U ∩ U₀ ∩ W; have hV_open := (hU_open.inter hU₀_open).inter hW_open
  have hDV : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ V :=
    Set.subset_inter (Set.subset_inter hDU hDU₀) hDW
  have hf₂_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f₂ V := fun p hp ↦
    (((contDiffAt_cscLeftInv_of_ne (one_add_coord_one_ne_zero (havoid p hp.2))).contMDiffAt.comp
      (f p) contMDiff_coe_sphere.contMDiffAt).comp p
      ((hf_smooth p hp.1.2).contMDiffAt (hU₀_open.mem_nhds hp.1.2))).contMDiffWithinAt
  have hmf_eq (p : ℝ × ℝ) (hp : p ∈ V) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (ψ ∘ f₂) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ (f₂ p)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f₂ p) :=
    mfderiv_comp p ((contMDiff_cayleyHeisenbergEmbedding (f₂ p)).mdifferentiableAt (by simp))
      (((hf₂_smooth p hp).contMDiffAt (hV_open.mem_nhds hp)).mdifferentiableAt (by simp))
  have hker_pb : (SmoothForm.mpullback ψ contMDiff_cayleyHeisenbergEmbedding
      Contact.hopfStdForm).kerDistribution = (innerProductContactForm ℝ).kerDistribution :=
    SmoothForm.kerDistribution_of_eq_smul (fun p ↦ inv_ne_zero (cayleyHeisenbergDenom_pos p).ne')
      mpullback_cayleyHeisenbergEmbedding_hopfStdForm
  have hrange_iff (p : ℝ × ℝ) (hp : p ∈ V) :
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f₂ p).toLinearMap =
        (innerProductContactForm ℝ).kerDistribution (f₂ p) ↔
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (ψ ∘ f₂) p).toLinearMap =
        Contact.hopfStdForm.kerDistribution ((ψ ∘ f₂) p) := by
    have hmap : ((innerProductContactForm ℝ).kerDistribution (f₂ p)).map
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ (f₂ p)).toLinearMap =
        Contact.hopfStdForm.kerDistribution (ψ (f₂ p)) := by
      rw [← hker_pb, SmoothForm.kerDistribution_mpullback]
      exact Submodule.map_comap_eq_of_surjective (bijective_mfderiv_cayleyHeisenbergEmbedding _).2 _
    rw [hmf_eq p hp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    change _ ↔ _ = Contact.hopfStdForm.kerDistribution (ψ (f₂ p)); rw [← hmap]
    exact ⟨fun h ↦ congrArg _ h, fun h ↦ Submodule.map_injective_of_injective
      (bijective_mfderiv_cayleyHeisenbergEmbedding (f₂ p)).1 h⟩
  refine ⟨by simp, isContactForm_innerProductContactForm ℝ,
    ⟨V, hV_open, hDV, hf₂_smooth, fun p hp u₁ u₂ hu ↦ hg_injU p hp.1.1 <| by
      rw [hmf_eq p hp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact congrArg _ hu⟩,
    fun p₁ hp₁ p₂ hp₂ h ↦ hg_injD hp₁ hp₂ (congrArg ψ h),
    fun p hp ↦ (hrange_iff p (hDV (by simp [hp]))).mpr (hg_bdry p hp),
    (hrange_iff 0 (hDV (by simp))).mpr hg_0, fun p hp0 hp1 ↦ ?_⟩
  have hpV : p ∈ V := hDV (le_of_lt hp1); obtain ⟨hmem_p, hne_p⟩ := hg_int p hp0 hp1
  refine ⟨?_, fun heq ↦ hne_p ((hrange_iff p hpV).mp heq)⟩
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f₂ p) p ∈
    (innerProductContactForm ℝ).kerDistribution (f₂ p)
  rw [← hker_pb, SmoothForm.kerDistribution_mpullback, Submodule.mem_comap]
  exact (show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ (f₂ p))
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) f₂ p) p) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (ψ ∘ f₂) p) p by rw [hmf_eq p hpV]; rfl).symm ▸ hmem_p

/-- **Equivalence of tightness between `(S³, hopfStdForm)` and Darboux `(ℝ³, dz - y dx)`**
proved purely under standard Lean axioms. -/
theorem isTight_hopfStdForm_iff_darboux3D :
    PaperLib.Geometry.Contact.IsTight (𝓡 3) Contact.hopfStdForm ↔
      PaperLib.Geometry.Contact.IsTight 𝓘(ℝ, ℝ × ℝ × ℝ) (innerProductContactForm ℝ) := by
  constructor
  · intro hS3
    have hpull := hS3.mpullback_of_injective_bijective_mfderiv contMDiff_cayleyHeisenbergEmbedding
      injective_cayleyHeisenbergEmbedding bijective_mfderiv_cayleyHeisenbergEmbedding
    let g : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), ℝ × ℝ × ℝ; ℝ⟯ :=
      ⟨cayleyHeisenbergDenom, contDiff_cayleyHeisenbergDenom.contMDiff⟩
    have heq : SmoothForm.funSMulₗ g (SmoothForm.mpullback cayleyHeisenbergEmbedding
        contMDiff_cayleyHeisenbergEmbedding Contact.hopfStdForm) = innerProductContactForm ℝ := by
      apply Subtype.ext; funext p; rw [SmoothForm.coe_funSMulₗ]; dsimp only [g]
      rw [ContMDiffMap.coeFn_mk, mpullback_cayleyHeisenbergEmbedding_hopfStdForm, smul_smul,
        mul_inv_cancel₀ (cayleyHeisenbergDenom_pos p).ne', one_smul]
    exact heq ▸ (PaperLib.Geometry.Contact.isTight_funSMulₗ_iff g
      (fun p ↦ (cayleyHeisenbergDenom_pos p).ne') _).mpr hpull
  · intro hR3
    rw [PaperLib.Geometry.Contact.isTight_iff]
    refine ⟨(stdComplexEuclideanSymplecticForm 2).isContactForm_sphereContactForm, by simp, ?_⟩
    rw [PaperLib.Geometry.Contact.isOvertwisted_iff]; rintro ⟨f, hf⟩
    obtain ⟨-, -, ⟨U, hU_open, hDU, hf_smooth, -⟩, -, -, -, -⟩ :=
      PaperLib.Geometry.Contact.isOvertwistedDisk_iff.mp hf
    obtain ⟨q, hq⟩ := exists_notMem_image_overtwistedDisk_sphere hU_open (hDU (by simp)) hf_smooth
    obtain ⟨U_iso, hU_eq⟩ := MulAction.exists_smul_eq
      (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) q southPoleS3
    let L := (U_iso.restrictScalars ℝ).toContinuousLinearEquiv
    have hL : ∀ u v : EuclideanSpace ℂ (Fin 2), stdComplexEuclideanSymplecticForm 2 (L u) (L v) =
        stdComplexEuclideanSymplecticForm 2 u v := fun u v ↦ by
      simp only [stdComplexEuclideanSymplecticForm_eq_im_inner]
      exact congrArg Complex.im (U_iso.inner_map_map u v)
    let Φ := radialSphereDiffeomorph 3 L
    have hΦ := isContactomorphism_radialSphereDiffeomorph 3
      (stdComplexEuclideanSymplecticForm 2) (stdComplexEuclideanSymplecticForm 2) L hL
    have hΦq : Φ q = southPoleS3 := Subtype.ext <| by
      rw [coe_radialSphereDiffeomorph_apply,
        show ‖L (q : EuclideanSpace ℂ (Fin 2))‖ = 1 by
          change ‖U_iso (q : EuclideanSpace ℂ (Fin 2))‖ = 1
          rw [U_iso.norm_map, mem_sphere_zero_iff_norm.mp q.2], inv_one, one_smul]
      change U_iso (q : EuclideanSpace ℂ (Fin 2)) = (southPoleS3 : EuclideanSpace ℂ (Fin 2))
      rw [← LinearIsometryEquiv.coe_smul_unitSphere U_iso q]; exact congrArg Subtype.val hU_eq
    have hf₁ := (PaperLib.Geometry.Contact.isOvertwistedDisk_comp_contactomorphism_iff hΦ).mpr hf
    exact (PaperLib.Geometry.Contact.isTight_iff.mp hR3).2.2
      ((PaperLib.Geometry.Contact.isOvertwisted_iff).mpr
        ⟨_, isOvertwistedDisk_darboux3D_of_sphere_avoids_southPole hf₁ hU_open hDU
          fun p hp heq ↦ hq ⟨p, hp, Φ.injective (heq.trans hΦq.symm)⟩⟩)

/-- Universal equivalence between 4D linear-symplectic sphere tightness and Darboux tightness. -/
theorem isTight_sphereContactForm_iff_darboux3D
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 3 + 1)] (σ : SymplecticForm E) :
    PaperLib.Geometry.Contact.IsTight (𝓡 3) (σ.sphereContactForm 3) ↔
      PaperLib.Geometry.Contact.IsTight 𝓘(ℝ, ℝ × ℝ × ℝ) (innerProductContactForm ℝ) :=
  (isTight_sphereContactForm_iff_hopfStdForm σ).trans isTight_hopfStdForm_iff_darboux3D

end CayleyHeisenbergEquivalence

/-! ### 3. Boundary Legendrianity and zero enclosed symplectic area of overtwisted disks -/

section OvertwistedDiskBoundary
variable (f : ℝ × ℝ → ℝ × ℝ × ℝ)

/-- The unit-circle boundary curve `γ(t) = f(cos t, sin t)` of a map `f : ℝ × ℝ → ℝ × ℝ × ℝ`. -/
def overtwistedDiskBoundary (t : ℝ) : ℝ × ℝ × ℝ := f (Real.cos t, Real.sin t)

/-- Pointwise evaluation of `overtwistedDiskBoundary`. -/
theorem overtwistedDiskBoundary_apply (t : ℝ) :
    overtwistedDiskBoundary f t = f (Real.cos t, Real.sin t) := by rfl

/-- The boundary curve `t ↦ f(cos t, sin t)` is `2π`-periodic. -/
theorem overtwistedDiskBoundary_periodic (t : ℝ) :
    overtwistedDiskBoundary f (t + 2 * Real.pi) = overtwistedDiskBoundary f t := by
  simp [overtwistedDiskBoundary, Real.cos_add_two_pi, Real.sin_add_two_pi]

variable {f}

/-- The boundary curve of any overtwisted disk in `(ℝ³, dz - y dx)` is `C¹`. -/
theorem contDiff_overtwistedDiskBoundary
    (hf : PaperLib.Geometry.Contact.IsOvertwistedDisk 𝓘(ℝ, ℝ × ℝ × ℝ)
      (innerProductContactForm ℝ) f) :
    ContDiff ℝ 1 (overtwistedDiskBoundary f) := by
  obtain ⟨-, -, ⟨U, hU_open, hDU, hf_smooth, -⟩, -, -, -, -⟩ :=
    PaperLib.Geometry.Contact.isOvertwistedDisk_iff.mp hf
  rw [contDiff_iff_contDiffAt]; intro t
  have hmem : (Real.cos t, Real.sin t) ∈ U := hDU (by simp [Real.cos_sq_add_sin_sq])
  exact (contMDiffAt_iff_contDiffAt.mp (((hf_smooth _ hmem).contMDiffAt
    (hU_open.mem_nhds hmem)).of_le (by simp))).comp t
      (Real.contDiff_cos.prodMk Real.contDiff_sin).contDiffAt

/-- The boundary curve of any overtwisted disk in `(ℝ³, dz - y dx)` is horizontal. -/
theorem isHorizontalMap_overtwistedDiskBoundary
    (hf : PaperLib.Geometry.Contact.IsOvertwistedDisk 𝓘(ℝ, ℝ × ℝ × ℝ)
      (innerProductContactForm ℝ) f) :
    IsHorizontalMap 𝓘(ℝ) (innerProductContactForm ℝ).kerDistribution
      (overtwistedDiskBoundary f) := by
  obtain ⟨-, -, ⟨U, hU_open, hDU, hf_smooth, -⟩, -, hf_bdry, -, -⟩ :=
    PaperLib.Geometry.Contact.isOvertwistedDisk_iff.mp hf
  let c : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
  have hc_md := ((Real.contDiff_cos.prodMk Real.contDiff_sin).contMDiff (n := 1)).mdifferentiable
    one_ne_zero
  rw [isHorizontalMap_iff]; intro t u
  have hsq : (c t).1 ^ 2 + (c t).2 ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hmem : c t ∈ U := hDU (by simp [hsq])
  change mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ c) t u ∈
    (innerProductContactForm ℝ).kerDistribution (f (c t))
  rw [mfderiv_comp t (((hf_smooth (c t) hmem).contMDiffAt (hU_open.mem_nhds hmem)).mdifferentiableAt
    (by simp)) (hc_md t), ContinuousLinearMap.comp_apply, ← hf_bdry (c t) hsq]
  exact ⟨mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c t u, rfl⟩

/-- Zero enclosed symplectic area for the boundary of an overtwisted disk in `(ℝ³, dz - y dx)`. -/
theorem integral_overtwistedDiskBoundary_symplecticArea_eq_zero
    (hf : PaperLib.Geometry.Contact.IsOvertwistedDisk 𝓘(ℝ, ℝ × ℝ × ℝ)
      (innerProductContactForm ℝ) f) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (overtwistedDiskBoundary f t).2.1 *
      deriv (fun s ↦ (overtwistedDiskBoundary f s).1) t = 0 := by
  simpa [RCLike.inner_apply, mul_comm] using
    PaperLib.Geometry.Contact.integral_inner_lagrangianProjection_eq_zero_of_eq (V := ℝ)
      (γ := overtwistedDiskBoundary f) (a := 0) (T := 2 * Real.pi)
      (contDiff_overtwistedDiskBoundary hf) (isHorizontalMap_overtwistedDiskBoundary hf)
      (overtwistedDiskBoundary_periodic f 0)
end OvertwistedDiskBoundary

/-! ### 4. Concrete non-degenerate four-dimensional symplectic witness -/

section ConcreteWitness
local instance instFinrankFin4 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 3

private def prodFin2EquivFin4 :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun u := (WithLp.toLp 2 ![u 0, u 1], WithLp.toLp 2 ![u 2, u 3])
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl)
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- The canonical linear symplectic form `dx₀ ∧ dx₂ + dx₁ ∧ dx₃` on `EuclideanSpace ℝ (Fin 4)`. -/
def stdSymplecticForm4 : SymplecticForm (EuclideanSpace ℝ (Fin 4)) :=
  (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).transport prodFin2EquivFin4

/-- Pointwise evaluation of `stdSymplecticForm4`. -/
@[simp, grind =]
theorem stdSymplecticForm4_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    stdSymplecticForm4 u v = u 0 * v 2 - u 2 * v 0 + (u 1 * v 3 - u 3 * v 1) := by
  change (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)))
    (prodFin2EquivFin4.symm u) (prodFin2EquivFin4.symm v) = _
  rw [stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [prodFin2EquivFin4, LinearEquiv.coe_symm_mk, RCLike.inner_apply, conj_trivial]
  change v 2 * u 0 + v 3 * u 1 - (v 0 * u 2 + v 1 * u 3) = _; ring

/-- Non-degeneracy witness showing `stdSymplecticForm4 e₀ e₂ = 1`. -/
private theorem stdSymplecticForm4_nondegenerate_witness :
    stdSymplecticForm4 (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) = 1 := by
  rw [stdSymplecticForm4_apply]; simp [EuclideanSpace.single]

/-- Concrete instantiation of `isTight_sphereContactForm_iff_darboux3D` on `ℝ⁴`. -/
theorem isTight_stdSymplecticForm4_sphere_iff_darboux3D :
    PaperLib.Geometry.Contact.IsTight (𝓡 3) (stdSymplecticForm4.sphereContactForm 3) ↔
      PaperLib.Geometry.Contact.IsTight 𝓘(ℝ, ℝ × ℝ × ℝ) (innerProductContactForm ℝ) :=
  isTight_sphereContactForm_iff_darboux3D stdSymplecticForm4
end ConcreteWitness
end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
