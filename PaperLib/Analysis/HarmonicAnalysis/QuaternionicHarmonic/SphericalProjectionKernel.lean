module

public import PaperLib.Analysis.HarmonicAnalysis.QuaternionicHarmonic.SphericalHarmonics
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# $L^2(S^{4n-1})$ Decomposition and Quaternionic Spherical Projection Kernels

Pairwise $L^2(S^{4n-1}; \mathbb{C})$ orthogonality, degree decomposition
$\mathcal{H}_d(\mathbb{H}^n) = \bigoplus_{a+b=d,\,b \le a} \mathcal{H}_{a,b}(\mathbb{H}^n)$,
$L^2(S^{4n-1}; \mathbb{C})$ completeness and adapted Hilbert bases, reproducing projection
kernels $K_{a,b}(\zeta, \eta)$ with Nikolskii bounds, and spherical Laplace–Beltrami eigenvalues
(Coifman–Weiss 1971; Stein–Weiss 1971; Wang 2010, *J. Geom. Phys.* 60; Stoll 2016;
Ahrens–Cowling–Martini–Müller 2020, *Math. Z.* 294).

## Main declarations

* `PaperLib.Quaternion.instIsOpenPosMeasureUniformSphereMeasureQuat`,
  `PaperLib.Quaternion.quatPolySphereEval`,
  `PaperLib.Quaternion.quatPolyToLp`, `PaperLib.Quaternion.quatHarmonicLpSubmodule`,
  `PaperLib.Quaternion.harmonicQuatPolyLpSubmodule`, `PaperLib.Quaternion.quatHarmonicEquivLp`,
  `PaperLib.Quaternion.harmonicQuatPolyEquivLp`.
* `PaperLib.Quaternion.quatRealHarmonicLift_mem_harmonicQuatPolySubmodule`,
  `PaperLib.Quaternion.exists_realHarmonic_eq_quatPolyEval`,
  `PaperLib.Quaternion.integral_star_quatPolyEval_mul_eq_zero_of_ne_degree`,
  `PaperLib.Quaternion.integral_star_realPoly_mul_quatPolyEval_eq_zero_of_lt`,
  `PaperLib.Quaternion.integral_star_quatPolyEval_mul_eq_zero_of_totalDegree_lt`,
  `PaperLib.Quaternion.integral_star_quatPolyEval_mul_eq_zero_of_ne`,
  `PaperLib.Quaternion.orthogonalFamily_quatHarmonicLpSubmodule`,
  `PaperLib.Quaternion.orthogonalFamily_harmonicQuatPolyLpSubmodule`,
  `PaperLib.Quaternion.iSup_quatHarmonicPolySubmodule_eq_harmonicQuatPolySubmodule`,
  `PaperLib.Quaternion.quatHarmonicPolySubmodule_one_eq_harmonicQuatPolySubmodule`,
  `PaperLib.Quaternion.eq_harmonicQuatPolySubmodule_one_of_invariant`.
* `PaperLib.Quaternion.orthogonal_iSup_harmonicQuatPolyLpSubmodule_eq_bot`,
  `PaperLib.Quaternion.orthogonal_iSup_quatHarmonicLpSubmodule_eq_bot`,
    `PaperLib.Quaternion.quatHarmonicHilbertBasis`,
  `PaperLib.Quaternion.harmonicQuatPolyHilbertBasis`.
* `PaperLib.Quaternion.quatHarmonicEvalCLM`, `PaperLib.Quaternion.quatHarmonicZonalPoly`,
  `PaperLib.Quaternion.quatHarmonicProjectionKernel`,
  `PaperLib.Quaternion.quatHarmonicProjectionKernel_eq_sum_orthonormalBasis`,
  `PaperLib.Quaternion.quatHarmonicProjectionKernel_symm`,
  `PaperLib.Quaternion.integral_quatHarmonicProjectionKernel_mul`,
  `PaperLib.Quaternion.integral_quatHarmonicProjectionKernel_mul_Lp`,
  `PaperLib.Quaternion.quatHarmonicProjectionKernel_quatSpAction`,
  `PaperLib.Quaternion.quatHarmonicProjectionKernel_self`,
  `PaperLib.Quaternion.norm_quatPolyEval_le_sqrt_finrank_mul_norm_toLp`,
  `PaperLib.Quaternion.norm_quatHarmonicProjectionKernel_le`.
* `PaperLib.Quaternion.instFactFinrankPiLpQuat`,
  `PaperLib.Quaternion.instFactFinrankEuclideanProd`,
  `PaperLib.Quaternion.laplaceBeltrami_quatPolyEval_re`,
  `PaperLib.Quaternion.laplaceBeltrami_quatPolyEval_im`,
  `PaperLib.Quaternion.laplaceBeltrami_quatPolyEval_complex`,
  `PaperLib.Quaternion.laplaceBeltrami_comp_vecToRealIsometry_symm`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric MulOpposite Set
open TauCeti TauCeti.Probability
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace RightActions Topology

namespace PaperLib.Quaternion

open _root_.Quaternion

/-! ### 1. $L^2(S^{4n-1}; \mathbb{C})$, Pairwise Orthogonality, and Degree Decomposition -/

section L2OrthogonalityAndDecomposition

/-- `uniformSphereMeasure` on the quaternionic sphere is positive on nonempty open sets. -/
scoped instance instIsOpenPosMeasureUniformSphereMeasureQuat (n : ℕ) :
    (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])).IsOpenPosMeasure where
  open_pos U hU := fun ⟨x, hx⟩ ↦
    ((Measure.mem_support_iff_forall x).mp (by simp) U (hU.mem_nhds hx)).ne'

/-- Restriction of a complex polynomial on $\mathbb{H}^n$ to a continuous function on $S^{4n-1}$. -/
def quatPolySphereEval (n : ℕ) : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ →ₗ[ℂ]
    C(Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1, ℂ) where
  toFun P := ⟨fun η ↦ quatPolyEval P η.1,
    (contDiff_quatPolyEval (k := 0) P).continuous.comp continuous_subtype_val⟩
  map_add' P Q := by ext η; simp
  map_smul' c P := by ext η; simp

/-- Definitional unfolding of `quatPolySphereEval`. -/
theorem quatPolySphereEval_def (n : ℕ) (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolySphereEval n P = ⟨fun η ↦ quatPolyEval P η.1,
      (contDiff_quatPolyEval (k := 0) P).continuous.comp continuous_subtype_val⟩ := by rfl

/-- Pointwise application of `quatPolySphereEval`. -/
@[simp] theorem quatPolySphereEval_apply (n : ℕ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ)
    (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatPolySphereEval n P η = quatPolyEval P η.1 := by rfl

/-- Embedding of `MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ` into $L^2(S^{4n-1}; \mathbb{C})$. -/
def quatPolyToLp (n : ℕ) : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ →ₗ[ℂ]
    Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) :=
  (ContinuousMap.toLp 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))
    ℂ).toLinearMap.comp (quatPolySphereEval n)

/-- Definitional unfolding of `quatPolyToLp`. -/
theorem quatPolyToLp_def (n : ℕ) (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyToLp n P = ContinuousMap.toLp 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))
      ℂ (quatPolySphereEval n P) := by rfl

/-- Application formula for `quatPolyToLp`. -/
@[simp] theorem quatPolyToLp_apply (n : ℕ) (P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    quatPolyToLp n P = ContinuousMap.toLp 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))
      ℂ (quatPolySphereEval n P) := by rfl

/-- The $L^2(S^{4n-1}; \mathbb{C})$ inner product of `quatPolyToLp n P` and `quatPolyToLp n Q`. -/
theorem inner_quatPolyToLp (n : ℕ) (P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :
    ⟪quatPolyToLp n P, quatPolyToLp n Q⟫_ℂ =
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        star (quatPolyEval P η.1) * quatPolyEval Q η.1
        ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) := by
  rw [quatPolyToLp_def, quatPolyToLp_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) (quatPolySphereEval n P),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) (quatPolySphereEval n Q)]
    with η h₁ h₂
  rw [RCLike.inner_apply, h₁, h₂, quatPolySphereEval_apply, quatPolySphereEval_apply,
    starRingEnd_apply]
  exact mul_comm _ _

/-- Injectivity of `quatPolyToLp n` on `harmonicQuatPolySubmodule n d` (`n ≥ 1`). -/
theorem quatPolyToLp_inj_on_harmonic {n d : ℕ} [NeZero n]
    {P Q : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ}
    (hP : P ∈ harmonicQuatPolySubmodule n d) (hQ : Q ∈ harmonicQuatPolySubmodule n d) :
    quatPolyToLp n P = quatPolyToLp n Q ↔ P = Q := by
  constructor
  · intro h
    have hsp : quatPolySphereEval n P = quatPolySphereEval n Q :=
      ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
        (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) h
    have hsub := eq_zero_of_quatPolyEval_sphere_eq_zero
      (mem_harmonicQuatPolySubmodule_iff.mp ((harmonicQuatPolySubmodule n d).sub_mem hP hQ)).1
      fun q hq ↦ by
        have hq' := congrArg (fun f : C(_, ℂ) ↦ f ⟨q, hq⟩) hsp
        simpa [quatPolyEval_sub, sub_eq_zero] using hq'
    exact sub_eq_zero.mp hsub
  · rintro rfl; rfl

/-- Image of $\mathcal{H}_{a,b}(\mathbb{H}^n)$ inside $L^2(S^{4n-1}; \mathbb{C})$. -/
def quatHarmonicLpSubmodule (n a b : ℕ) :
    Submodule ℂ (Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))) :=
  (quatHarmonicPolySubmodule n a b).map (quatPolyToLp n)

/-- Definitional unfolding of `quatHarmonicLpSubmodule`. -/
theorem quatHarmonicLpSubmodule_def (n a b : ℕ) : quatHarmonicLpSubmodule n a b =
    (quatHarmonicPolySubmodule n a b).map (quatPolyToLp n) := by rfl

/-- Membership in `quatHarmonicLpSubmodule n a b`. -/
theorem mem_quatHarmonicLpSubmodule_iff {n a b : ℕ}
    {f : Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))} :
    f ∈ quatHarmonicLpSubmodule n a b ↔
      ∃ P ∈ quatHarmonicPolySubmodule n a b, quatPolyToLp n P = f := by rfl

/-- Image of $\mathcal{H}_d(\mathbb{H}^n)$ inside $L^2(S^{4n-1}; \mathbb{C})$. -/
def harmonicQuatPolyLpSubmodule (n d : ℕ) :
    Submodule ℂ (Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))) :=
  (harmonicQuatPolySubmodule n d).map (quatPolyToLp n)

/-- Definitional unfolding of `harmonicQuatPolyLpSubmodule`. -/
theorem harmonicQuatPolyLpSubmodule_def (n d : ℕ) : harmonicQuatPolyLpSubmodule n d =
    (harmonicQuatPolySubmodule n d).map (quatPolyToLp n) := by rfl

/-- Membership in `harmonicQuatPolyLpSubmodule n d`. -/
theorem mem_harmonicQuatPolyLpSubmodule_iff {n d : ℕ}
    {f : Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))} :
    f ∈ harmonicQuatPolyLpSubmodule n d ↔
      ∃ P ∈ harmonicQuatPolySubmodule n d, quatPolyToLp n P = f := by rfl

/-- Finite-dimensionality of `quatHarmonicLpSubmodule n a b`. -/
instance instFiniteDimensionalQuatHarmonicLpSubmodule (n a b : ℕ) :
    FiniteDimensional ℂ (quatHarmonicLpSubmodule n a b) :=
  LinearMap.finiteDimensional_range
    ((quatPolyToLp n).comp (quatHarmonicPolySubmodule n a b).subtype)
    |> fun h ↦ by
      rwa [show LinearMap.range ((quatPolyToLp n).comp (quatHarmonicPolySubmodule n a b).subtype) =
        quatHarmonicLpSubmodule n a b from by ext; simp [quatHarmonicLpSubmodule_def]] at h

/-- Completeness of `quatHarmonicLpSubmodule n a b`. -/
instance instCompleteSpaceQuatHarmonicLpSubmodule (n a b : ℕ) :
    CompleteSpace (quatHarmonicLpSubmodule n a b) := FiniteDimensional.completeSpace ℂ _

/-- Finite-dimensionality of `harmonicQuatPolyLpSubmodule n d`. -/
instance instFiniteDimensionalHarmonicQuatPolyLpSubmodule (n d : ℕ) :
    FiniteDimensional ℂ (harmonicQuatPolyLpSubmodule n d) :=
  LinearMap.finiteDimensional_range ((quatPolyToLp n).comp (harmonicQuatPolySubmodule n d).subtype)
    |> fun h ↦ by
      rwa [show LinearMap.range ((quatPolyToLp n).comp (harmonicQuatPolySubmodule n d).subtype) =
        harmonicQuatPolyLpSubmodule n d from by ext; simp [harmonicQuatPolyLpSubmodule_def]] at h

/-- Completeness of `harmonicQuatPolyLpSubmodule n d`. -/
instance instCompleteSpaceHarmonicQuatPolyLpSubmodule (n d : ℕ) :
    CompleteSpace (harmonicQuatPolyLpSubmodule n d) := FiniteDimensional.completeSpace ℂ _

/-- Linear equivalence between $\mathcal{H}_{a,b}(\mathbb{H}^n)$ and its $L^2$ image (`n ≥ 1`). -/
def quatHarmonicEquivLp (n a b : ℕ) [NeZero n] :
    quatHarmonicPolySubmodule n a b ≃ₗ[ℂ] quatHarmonicLpSubmodule n a b :=
  LinearEquiv.ofBijective
    (((quatPolyToLp n).comp (quatHarmonicPolySubmodule n a b).subtype).codRestrict
      (quatHarmonicLpSubmodule n a b) fun P ↦ ⟨P.1, P.2, rfl⟩)
    ⟨fun P Q h ↦ Subtype.ext ((quatPolyToLp_inj_on_harmonic
        (quatHarmonicPolySubmodule_le_harmonicQuatPolySubmodule n a b P.2)
        (quatHarmonicPolySubmodule_le_harmonicQuatPolySubmodule n a b Q.2)).mp
        (congrArg Subtype.val h)),
      fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩⟩

/-- Coercing `quatHarmonicEquivLp n a b P` to $L^2$ gives `quatPolyToLp n P`. -/
@[simp] theorem coe_quatHarmonicEquivLp_apply (n a b : ℕ) [NeZero n]
    (P : quatHarmonicPolySubmodule n a b) :
    (quatHarmonicEquivLp n a b P : Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))) =
      quatPolyToLp n P.1 := by rfl

/-- Linear equivalence between $\mathcal{H}_d(\mathbb{H}^n)$ and its $L^2$ image (`n ≥ 1`). -/
def harmonicQuatPolyEquivLp (n d : ℕ) [NeZero n] :
    harmonicQuatPolySubmodule n d ≃ₗ[ℂ] harmonicQuatPolyLpSubmodule n d :=
  LinearEquiv.ofBijective
    (((quatPolyToLp n).comp (harmonicQuatPolySubmodule n d).subtype).codRestrict
      (harmonicQuatPolyLpSubmodule n d) fun P ↦ ⟨P.1, P.2, rfl⟩)
    ⟨fun P Q h ↦ Subtype.ext ((quatPolyToLp_inj_on_harmonic P.2 Q.2).mp (congrArg Subtype.val h)),
      fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩⟩

/-- Coercing `harmonicQuatPolyEquivLp n d P` to $L^2$ gives `quatPolyToLp n P`. -/
@[simp] theorem coe_harmonicQuatPolyEquivLp_apply (n d : ℕ) [NeZero n]
    (P : harmonicQuatPolySubmodule n d) :
    (harmonicQuatPolyEquivLp n d P :
        Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))) =
      quatPolyToLp n P.1 := by rfl

private def partPoly {σ : Type*} (π : ℂ → ℝ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ P.support, MvPolynomial.monomial s (π (P.coeff s))

private lemma coeff_partPoly {σ : Type*} (π : ℂ → ℝ) (h0 : π 0 = 0)
    (P : MvPolynomial σ ℂ) (t : σ →₀ ℕ) : (partPoly π P).coeff t = π (P.coeff t) := by
  classical
  simp only [partPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> [rw [h, h0]; rfl]

private lemma eq_map_re_add_I_im {σ : Type*} (P : MvPolynomial σ ℂ) :
    P = MvPolynomial.map Complex.ofRealHom (partPoly Complex.re P) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (partPoly Complex.im P) := by
  ext s
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_map,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_partPoly _ Complex.zero_re,
    coeff_partPoly _ Complex.zero_im]
  exact (Complex.re_add_im (P.coeff s)).symm.trans (by simp [mul_comm])

private lemma eval_map_ofReal {σ : Type*} (x : σ → ℝ) (Q : MvPolynomial σ ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom Q) =
      (MvPolynomial.eval x Q : ℂ) := by
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x Q).symm

/-- Lifting a real harmonic homogeneous polynomial on $\mathbb{R}^{4n}$ into
$\mathcal{H}_d(\mathbb{H}^n)$ via `quatRealToComplexPoly`. -/
theorem quatRealHarmonicLift_mem_harmonicQuatPolySubmodule {n d : ℕ}
    {p : MvPolynomial (Fin 4 × Fin n) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 4 × Fin n) ℝ d) :
    quatRealToComplexPoly n (MvPolynomial.map Complex.ofRealHom p) ∈
      harmonicQuatPolySubmodule n d := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp
  rw [mem_harmonicQuatPolySubmodule_iff, isHomogeneous_quatRealToComplexPoly_iff,
    quatPolyLaplacian_quatRealToComplexPoly]
  refine ⟨hp.1.map _, ?_⟩
  have hlap : MvPolynomial.laplacian (MvPolynomial.map Complex.ofRealHom p) = 0 := by
    rw [MvPolynomial.laplacian_apply]
    simp only [MvPolynomial.pderiv_map, ← map_sum, ← MvPolynomial.laplacian_apply, hp.2, map_zero]
  rw [hlap, map_zero]

/-- Decomposition of any $P \in \mathcal{H}_d(\mathbb{H}^n)$ into real and imaginary
real-variable harmonic polynomials $p_1, p_2 \in \mathcal{H}_d(\mathbb{R}^{4n})$. -/
theorem exists_realHarmonic_eq_quatPolyEval {n d : ℕ}
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ harmonicQuatPolySubmodule n d) :
    ∃ p₁ p₂ : MvPolynomial (Fin 4 × Fin n) ℝ,
      p₁ ∈ MvPolynomial.harmonicSubmodule (Fin 4 × Fin n) ℝ d ∧
      p₂ ∈ MvPolynomial.harmonicSubmodule (Fin 4 × Fin n) ℝ d ∧
      ∀ q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
        quatPolyEval P q = (MvPolynomial.eval (vecToRealIsometry n q) p₁ : ℂ) +
          Complex.I * (MvPolynomial.eval (vecToRealIsometry n q) p₂ : ℂ) := by
  obtain ⟨hP_hom, hP_lap⟩ := mem_harmonicQuatPolySubmodule_iff.mp hP
  set Q := (quatRealToComplexPoly n).symm P
  have hQ : Q.IsHomogeneous d :=
    isHomogeneous_quatRealToComplexPoly_iff.mp (by simpa [Q] using hP_hom)
  have hQΔ : MvPolynomial.laplacian Q = 0 := (quatRealToComplexPoly n).injective (by
    rw [← quatPolyLaplacian_quatRealToComplexPoly, AlgEquiv.apply_symm_apply, hP_lap, map_zero])
  have hhom (π : ℂ → ℝ) (h0 : π 0 = 0) : (partPoly π Q).IsHomogeneous d := fun s hs ↦
    hQ fun hs0 ↦ hs (by rw [coeff_partPoly _ h0, hs0, h0])
  have hlap_eq :
      MvPolynomial.map Complex.ofRealHom (MvPolynomial.laplacian (partPoly Complex.re Q)) +
      MvPolynomial.C Complex.I *
        MvPolynomial.map Complex.ofRealHom
          (MvPolynomial.laplacian (partPoly Complex.im Q)) = 0 := by
    rw [← hQΔ]
    conv_rhs => rw [eq_map_re_add_I_im Q]
    rw [map_add, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, map_smul,
      MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply,
      MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply]
    simp only [MvPolynomial.pderiv_map, map_sum]
  have hc (s) : (((MvPolynomial.laplacian (partPoly Complex.re Q)).coeff s : ℝ) : ℂ) +
      Complex.I * (((MvPolynomial.laplacian (partPoly Complex.im Q)).coeff s : ℝ) : ℂ) = 0 := by
    have h := congrArg (fun R ↦ R.coeff s) hlap_eq
    rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h
  have hre_Δ : MvPolynomial.laplacian (partPoly Complex.re Q) = 0 := by
    ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simpa using congrArg Complex.re (hc s)
  have him_Δ : MvPolynomial.laplacian (partPoly Complex.im Q) = 0 := by
    ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simpa using congrArg Complex.im (hc s)
  refine ⟨partPoly Complex.re Q, partPoly Complex.im Q,
    MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hhom _ Complex.zero_re, hre_Δ⟩,
    MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hhom _ Complex.zero_im, him_Δ⟩, fun q ↦ ?_⟩
  have hev := quatPolyEval_quatRealToComplexPoly Q q
  rw [AlgEquiv.apply_symm_apply] at hev
  rw [hev]
  conv_lhs => rw [eq_map_re_add_I_im Q]
  simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    MvPolynomial.aeval_eq_eval, eval_map_ofReal]

/-- Orthogonality of complex quaternionic harmonic polynomials of distinct total degrees. -/
theorem integral_star_quatPolyEval_mul_eq_zero_of_ne_degree {n d₁ d₂ : ℕ}
    {P₁ P₂ : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ}
    (hP₁ : P₁ ∈ harmonicQuatPolySubmodule n d₁) (hP₂ : P₂ ∈ harmonicQuatPolySubmodule n d₂)
    (hd : d₁ ≠ d₂) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (quatPolyEval P₁ η.1) * quatPolyEval P₂ η.1
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 0 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, h1⟩ := exists_realHarmonic_eq_quatPolyEval hP₁
  obtain ⟨q₁, q₂, hq₁, hq₂, h2⟩ := exists_realHarmonic_eq_quatPolyEval hP₂
  let g : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1 :=
    Subtype.map (vecToRealIsometry n) fun _ hx ↦ by simpa using hx
  have hg : Measurable g :=
    (vecToRealIsometry n).continuous.measurable.subtype_map fun _ hx ↦ by simpa using hx
  let f (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1) : ℂ :=
    (((MvPolynomial.sphereEval p₁ u * MvPolynomial.sphereEval q₁ u +
      MvPolynomial.sphereEval p₂ u * MvPolynomial.sphereEval q₂ u : ℝ) : ℂ)) +
    Complex.I * (((MvPolynomial.sphereEval p₁ u * MvPolynomial.sphereEval q₂ u -
      MvPolynomial.sphereEval p₂ u * MvPolynomial.sphereEval q₁ u : ℝ) : ℂ))
  have hf_eq (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
      star (quatPolyEval P₁ η.1) * quatPolyEval P₂ η.1 = f (g η) := by
    rw [h1 η.1, h2 η.1]
    simp only [f, g, Subtype.map, MvPolynomial.sphereEval_apply, Complex.star_def, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hf_eq]
  have hcont : Continuous f := by fun_prop
  rw [← integral_map hg.aemeasurable hcont.aestronglyMeasurable,
    map_uniformSphereMeasure_vecToRealIsometry]
  have hint (a b : MvPolynomial (Fin 4 × Fin n) ℝ) :
      Integrable (fun u ↦ MvPolynomial.sphereEval a u * MvPolynomial.sphereEval b u)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n))) :=
    ((MvPolynomial.sphereEval a).continuous.mul
      (MvPolynomial.sphereEval b).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_c (a b : MvPolynomial (Fin 4 × Fin n) ℝ) :
      Integrable (fun u ↦ ((MvPolynomial.sphereEval a u * MvPolynomial.sphereEval b u : ℝ) : ℂ))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n))) :=
    Complex.ofRealCLM.integrable_comp (hint a b)
  simp only [f, Complex.ofReal_add, Complex.ofReal_sub]
  rw [integral_add
      (f := fun y ↦ ((MvPolynomial.sphereEval p₁ y * MvPolynomial.sphereEval q₁ y : ℝ) : ℂ) +
        ((MvPolynomial.sphereEval p₂ y * MvPolynomial.sphereEval q₂ y : ℝ) : ℂ))
      (g := fun y ↦ Complex.I *
        (((MvPolynomial.sphereEval p₁ y * MvPolynomial.sphereEval q₂ y : ℝ) : ℂ) -
          ((MvPolynomial.sphereEval p₂ y * MvPolynomial.sphereEval q₁ y : ℝ) : ℂ)))
      ((hint_c p₁ q₁).add (hint_c p₂ q₂))
      (((hint_c p₁ q₂).sub (hint_c p₂ q₁)).const_mul Complex.I),
    integral_add (hint_c p₁ q₁) (hint_c p₂ q₂), integral_const_mul,
    integral_sub (hint_c p₁ q₂) (hint_c p₂ q₁)]
  have hzero (a b : MvPolynomial (Fin 4 × Fin n) ℝ)
      (ha : a ∈ MvPolynomial.harmonicSubmodule (Fin 4 × Fin n) ℝ d₁)
      (hb : b ∈ MvPolynomial.harmonicSubmodule (Fin 4 × Fin n) ℝ d₂) :
      ∫ u, ((MvPolynomial.sphereEval a u * MvPolynomial.sphereEval b u : ℝ) : ℂ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) = 0 := by
    change ∫ u, Complex.ofRealCLM (MvPolynomial.sphereEval a u * MvPolynomial.sphereEval b u)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) = 0
    rw [Complex.ofRealCLM.integral_comp_comm
        (φ := fun u ↦ MvPolynomial.sphereEval a u * MvPolynomial.sphereEval b u) (hint a b),
      MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne ha hb hd,
      Complex.ofRealCLM_apply, Complex.ofReal_zero]
  rw [hzero p₁ q₁ hp₁ hq₁, hzero p₂ q₂ hp₂ hq₂, hzero p₁ q₂ hp₁ hq₂, hzero p₂ q₁ hp₂ hq₁]; simp

/-- A real polynomial on $\mathbb{R}^{4n}$ of degree $< d$ is $L^2(S^{4n-1})$-orthogonal to
$\mathcal{H}_d(\mathbb{H}^n)$. -/
theorem integral_star_realPoly_mul_quatPolyEval_eq_zero_of_lt {n d : ℕ} [NeZero n]
    {Q : MvPolynomial (Fin 4 × Fin n) ℝ} {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ}
    (hQ : Q.totalDegree < d) (hP : P ∈ harmonicQuatPolySubmodule n d) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      (MvPolynomial.eval (vecToRealIsometry n η.1) Q : ℂ) * quatPolyEval P η.1
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 0 := by
  have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, NeZero.pos n⟩)⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, h1⟩ := exists_realHarmonic_eq_quatPolyEval hP
  have hQmem : MvPolynomial.sphereEval Q ∈ ⨆ (k : ℕ) (_ : k ≤ d - 1),
      MvPolynomial.sphericalHarmonicSubmodule (Fin 4 × Fin n) k :=
    MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule (Nat.le_pred_of_lt hQ)
  have horth (p : MvPolynomial (Fin 4 × Fin n) ℝ)
      (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 4 × Fin n) ℝ d) :
      ∫ u, MvPolynomial.sphereEval Q u * MvPolynomial.sphereEval p u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) = 0 := by
    have hint (z : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1, ℝ)) :
        Integrable (fun u ↦ z u * MvPolynomial.sphereEval p u)
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n))) :=
      (z.continuous.mul (MvPolynomial.sphereEval p).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    refine Submodule.iSup_induction
      (motive := fun z ↦ ∫ u, z u * MvPolynomial.sphereEval p u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) = 0)
      _ hQmem (fun k z hz ↦ ?_) (by simp) fun x y hx hy ↦ ?_
    · refine Submodule.iSup_induction
        (motive := fun z ↦ ∫ u, z u * MvPolynomial.sphereEval p u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) = 0)
        _ hz (fun hk w hw ↦ ?_) (by simp) fun x y hx hy ↦ ?_
      · obtain ⟨r, hr, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hw
        exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hr hp
          (by omega)
      · simp_rw [ContinuousMap.add_apply, add_mul]
        rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    · simp_rw [ContinuousMap.add_apply, add_mul]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
  let g : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1 :=
    Subtype.map (vecToRealIsometry n) fun _ hx ↦ by simpa using hx
  have hg : Measurable g :=
    (vecToRealIsometry n).continuous.measurable.subtype_map fun _ hx ↦ by simpa using hx
  let f (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1) : ℂ :=
    ((MvPolynomial.sphereEval Q u * MvPolynomial.sphereEval p₁ u : ℝ) : ℂ) +
      Complex.I * ((MvPolynomial.sphereEval Q u * MvPolynomial.sphereEval p₂ u : ℝ) : ℂ)
  have hf_eq (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
      (MvPolynomial.eval (vecToRealIsometry n η.1) Q : ℂ) * quatPolyEval P η.1 = f (g η) := by
    rw [h1 η.1]; simp only [f, g, Subtype.map, MvPolynomial.sphereEval_apply]; push_cast; ring
  simp_rw [hf_eq]
  rw [← integral_map hg.aemeasurable (by fun_prop : Continuous f).aestronglyMeasurable,
    map_uniformSphereMeasure_vecToRealIsometry]
  have hint_c (p : MvPolynomial (Fin 4 × Fin n) ℝ) :
      Integrable (fun u ↦ ((MvPolynomial.sphereEval Q u * MvPolynomial.sphereEval p u : ℝ) : ℂ))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n))) :=
    Complex.ofRealCLM.integrable_comp (((MvPolynomial.sphereEval Q).continuous.mul
      (MvPolynomial.sphereEval p).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  rw [integral_add (hint_c p₁) ((hint_c p₂).const_mul Complex.I), integral_const_mul]
  have hz (p : MvPolynomial (Fin 4 × Fin n) ℝ)
      (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 4 × Fin n) ℝ d) :
      ∫ u, ((MvPolynomial.sphereEval Q u * MvPolynomial.sphereEval p u : ℝ) : ℂ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) = 0 := by
    change ∫ u, Complex.ofRealCLM (MvPolynomial.sphereEval Q u * MvPolynomial.sphereEval p u)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 4 × Fin n)) = 0
    rw [Complex.ofRealCLM.integral_comp_comm
        (φ := fun u ↦ MvPolynomial.sphereEval Q u * MvPolynomial.sphereEval p u)
        (((MvPolynomial.sphereEval Q).continuous.mul
          (MvPolynomial.sphereEval p).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)), horth p hp, Complex.ofRealCLM_apply, Complex.ofReal_zero]
  rw [hz p₁ hp₁, hz p₂ hp₂, mul_zero, add_zero]

/-- Any complex polynomial of total degree $< d$ is $L^2(S^{4n-1})$-orthogonal to
$\mathcal{H}_d(\mathbb{H}^n)$. -/
theorem integral_star_quatPolyEval_mul_eq_zero_of_totalDegree_lt {n d : ℕ} [NeZero n]
    {Q P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ}
    (hQ : Q.totalDegree < d) (hP : P ∈ harmonicQuatPolySubmodule n d) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (quatPolyEval Q η.1) * quatPolyEval P η.1
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 0 := by
  have hterm (k : ℕ) (hk : k ≤ Q.totalDegree) :
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        star (quatPolyEval (MvPolynomial.homogeneousComponent k Q) η.1) * quatPolyEval P η.1
        ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 0 := by
    set R := (quatRealToComplexPoly n).symm (MvPolynomial.homogeneousComponent k Q)
    have hR : R.IsHomogeneous k := isHomogeneous_quatRealToComplexPoly_iff.mp (by
      simpa [R] using MvPolynomial.homogeneousComponent_isHomogeneous k Q)
    have hhom (π : ℂ → ℝ) (h0 : π 0 = 0) : (partPoly π R).IsHomogeneous k := fun s hs ↦
      hR fun hs0 ↦ hs (by rw [coeff_partPoly _ h0, hs0, h0])
    have hdeg (π : ℂ → ℝ) (h0 : π 0 = 0) : (partPoly π R).totalDegree < d :=
      (hhom π h0).totalDegree_le.trans_lt (lt_of_le_of_lt hk hQ)
    have hev (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
        star (quatPolyEval (MvPolynomial.homogeneousComponent k Q) η.1) * quatPolyEval P η.1 =
        (MvPolynomial.eval (vecToRealIsometry n η.1) (partPoly Complex.re R) : ℂ) *
          quatPolyEval P η.1 - Complex.I *
        ((MvPolynomial.eval (vecToRealIsometry n η.1) (partPoly Complex.im R) : ℂ) *
          quatPolyEval P η.1) := by
      have hq := quatPolyEval_quatRealToComplexPoly R η.1
      rw [AlgEquiv.apply_symm_apply] at hq
      rw [hq]; conv_lhs => rw [eq_map_re_add_I_im R]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.aeval_eq_eval, eval_map_ofReal, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    simp_rw [hev]
    have hint (r : MvPolynomial (Fin 4 × Fin n) ℝ) :
        Integrable (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
          (MvPolynomial.eval (vecToRealIsometry n η.1) r : ℂ) * quatPolyEval P η.1)
          (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])) :=
      ((contDiff_quatPolyEval (k := 0)
        (quatRealToComplexPoly n (MvPolynomial.map Complex.ofRealHom r))).continuous.comp
        continuous_subtype_val |>.mul ((contDiff_quatPolyEval (k := 0) P).continuous.comp
        continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _) |>.congr
        (ae_of_all _ fun η ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [quatPolyEval_quatRealToComplexPoly, MvPolynomial.aeval_eq_eval, eval_map_ofReal])
    rw [integral_sub (hint _) ((hint _).const_mul Complex.I), integral_const_mul,
      integral_star_realPoly_mul_quatPolyEval_eq_zero_of_lt (hdeg _ Complex.zero_re) hP,
      integral_star_realPoly_mul_quatPolyEval_eq_zero_of_lt (hdeg _ Complex.zero_im) hP,
      mul_zero, sub_zero]
  have hsum : Q = ∑ k ∈ Finset.range (Q.totalDegree + 1), MvPolynomial.homogeneousComponent k Q :=
    (MvPolynomial.sum_homogeneousComponent Q).symm
  conv_lhs => rw [hsum]
  simp only [quatPolyEval_sum, star_sum, Finset.sum_mul]
  rw [integral_finsetSum (f := fun k (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) ↦
      star (quatPolyEval (MvPolynomial.homogeneousComponent k Q) η.1) * quatPolyEval P η.1) _
    fun k _ ↦ (((contDiff_quatPolyEval (k := 0) _).continuous.comp
    continuous_subtype_val).star.mul ((contDiff_quatPolyEval (k := 0) P).continuous.comp
    continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact Finset.sum_eq_zero fun k hk ↦ hterm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Pairwise $L^2(S^{4n-1}; \mathbb{C})$ orthogonality of $\mathcal{H}_{a_1,b_1}$ and
$\mathcal{H}_{a_2,b_2}$ for $(a_1, b_1) \ne (a_2, b_2)$ with $b_i \le a_i$. -/
theorem integral_star_quatPolyEval_mul_eq_zero_of_ne {n a₁ b₁ a₂ b₂ : ℕ}
    (hb₁ : b₁ ≤ a₁) (hb₂ : b₂ ≤ a₂) (hne : (a₁, b₁) ≠ (a₂, b₂))
    {P₁ P₂ : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ}
    (hP₁ : P₁ ∈ quatHarmonicPolySubmodule n a₁ b₁)
    (hP₂ : P₂ ∈ quatHarmonicPolySubmodule n a₂ b₂) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (quatPolyEval P₁ η.1) * quatPolyEval P₂ η.1
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 0 := by
  by_cases hdeg : a₁ + b₁ = a₂ + b₂
  · let lam₁ : ℕ := (a₁ - b₁) ^ 2 + 2 * (a₁ - b₁)
    let lam₂ : ℕ := (a₂ - b₂) ^ 2 + 2 * (a₂ - b₂)
    have hlam : lam₁ ≠ lam₂ := by
      intro heq; dsimp only [lam₁, lam₂] at heq
      have hdiff : a₁ - b₁ = a₂ - b₂ := by nlinarith
      apply hne; ext <;> omega
    have hsym := integral_star_quatCasimirRight_mul_eq (n := n) isOpen_univ (Set.subset_univ _)
      (contDiff_quatPolyEval P₁).contDiffOn (contDiff_quatPolyEval P₂).contDiffOn
    have h1 (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
        star (quatCasimirRight (quatPolyEval P₁) η.1) * quatPolyEval P₂ η.1 =
        (lam₁ : ℂ) * (star (quatPolyEval P₁ η.1) * quatPolyEval P₂ η.1) := by
      rw [quatCasimirRight_quatPolyEval_of_mem_quatHarmonicPolySubmodule hb₁ hP₁]
      simp [lam₁, mul_assoc]
    have h2 (η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
        star (quatPolyEval P₁ η.1) * quatCasimirRight (quatPolyEval P₂) η.1 =
        (lam₂ : ℂ) * (star (quatPolyEval P₁ η.1) * quatPolyEval P₂ η.1) := by
      rw [quatCasimirRight_quatPolyEval_of_mem_quatHarmonicPolySubmodule hb₂ hP₂]
      ring
    simp_rw [h1, h2, integral_const_mul] at hsym
    have hsub : ((lam₁ : ℂ) - (lam₂ : ℂ)) *
        ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
          star (quatPolyEval P₁ η.1) * quatPolyEval P₂ η.1
          ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 0 := by
      linear_combination hsym
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hlam))
  · exact integral_star_quatPolyEval_mul_eq_zero_of_ne_degree
      (quatHarmonicPolySubmodule_le_harmonicQuatPolySubmodule n a₁ b₁ hP₁)
      (quatHarmonicPolySubmodule_le_harmonicQuatPolySubmodule n a₂ b₂ hP₂) hdeg

/-- Orthogonal family of irreducible $\mathrm{Sp}(n)\mathrm{Sp}(1)$ subspaces in
$L^2(S^{4n-1}; \mathbb{C})$. -/
theorem orthogonalFamily_quatHarmonicLpSubmodule (n : ℕ) :
    OrthogonalFamily ℂ
      (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦ quatHarmonicLpSubmodule n p.1.1 p.1.2)
      (fun p ↦ (quatHarmonicLpSubmodule n p.1.1 p.1.2).subtypeₗᵢ) := by
  intro ⟨⟨a₁, b₁⟩, hb₁⟩ ⟨⟨a₂, b₂⟩, hb₂⟩ hne ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  obtain ⟨P₁, hP₁, rfl⟩ := mem_quatHarmonicLpSubmodule_iff.mp hf₁
  obtain ⟨P₂, hP₂, rfl⟩ := mem_quatHarmonicLpSubmodule_iff.mp hf₂
  have hne' : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (Subtype.ext h)
  change ⟪quatPolyToLp n P₁, quatPolyToLp n P₂⟫_ℂ = 0
  rw [inner_quatPolyToLp]
  exact integral_star_quatPolyEval_mul_eq_zero_of_ne hb₁ hb₂ hne' hP₁ hP₂

/-- Orthogonal family of homogeneous harmonic subspaces in $L^2(S^{4n-1}; \mathbb{C})$. -/
theorem orthogonalFamily_harmonicQuatPolyLpSubmodule (n : ℕ) :
    OrthogonalFamily ℂ (fun d : ℕ ↦ harmonicQuatPolyLpSubmodule n d)
      (fun d ↦ (harmonicQuatPolyLpSubmodule n d).subtypeₗᵢ) := by
  intro d₁ d₂ hne ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
  obtain ⟨P₁, hP₁, rfl⟩ := mem_harmonicQuatPolyLpSubmodule_iff.mp hf₁
  obtain ⟨P₂, hP₂, rfl⟩ := mem_harmonicQuatPolyLpSubmodule_iff.mp hf₂
  change ⟪quatPolyToLp n P₁, quatPolyToLp n P₂⟫_ℂ = 0
  rw [inner_quatPolyToLp]
  exact integral_star_quatPolyEval_mul_eq_zero_of_ne_degree hP₁ hP₂ hne

/-- **Degree decomposition**: $\mathcal{H}_d(\mathbb{H}^n) = \bigoplus_{a+b=d,\,b\le a}
\mathcal{H}_{a,b}(\mathbb{H}^n)$ for $n \ge 1$. -/
theorem iSup_quatHarmonicPolySubmodule_eq_harmonicQuatPolySubmodule (n d : ℕ) [NeZero n] :
    (⨆ (a : ℕ) (b : ℕ) (_ : b ≤ a) (_ : a + b = d), quatHarmonicPolySubmodule n a b) =
      harmonicQuatPolySubmodule n d := by
  let W : Submodule ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :=
    ⨆ (a : ℕ) (b : ℕ) (_ : b ≤ a) (_ : a + b = d), quatHarmonicPolySubmodule n a b
  have hW_le : W ≤ harmonicQuatPolySubmodule n d := iSup₂_le fun a b ↦ iSup₂_le fun _ hab ↦
    hab ▸ quatHarmonicPolySubmodule_le_harmonicQuatPolySubmodule n a b
  refine le_antisymm hW_le ?_
  let W' : Submodule ℂ (harmonicQuatPolyLpSubmodule n d) :=
    (W.map (quatPolyToLp n)).comap (harmonicQuatPolyLpSubmodule n d).subtype
  let V' : Submodule ℂ (harmonicQuatPolyLpSubmodule n d) := W'ᗮ
  let V : Submodule ℂ (harmonicQuatPolySubmodule n d) :=
    V'.comap (harmonicQuatPolyEquivLp n d).toLinearMap
  have hV_inv (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
      (P : harmonicQuatPolySubmodule n d) (hPV : P ∈ V) :
      (⟨quatPolySpAction U p P.1, quatPolySpAction_mem_harmonicQuatPolySubmodule U p P.2⟩ :
        harmonicQuatPolySubmodule n d) ∈ V := by
    intro w hw
    obtain ⟨Q, hQW, hQw⟩ := (Submodule.mem_map).mp hw
    have hQ_inv : quatPolySpAction U⁻¹ p⁻¹ Q ∈ W := by
      refine Submodule.iSup_induction (motive := fun z ↦ quatPolySpAction U⁻¹ p⁻¹ z ∈ W)
        _ hQW (fun a z hz ↦ ?_) (by rw [map_zero]; exact W.zero_mem)
        fun x y hx hy ↦ by rw [map_add]; exact W.add_mem hx hy
      refine Submodule.iSup_induction (motive := fun z ↦ quatPolySpAction U⁻¹ p⁻¹ z ∈ W)
        _ hz (fun b z hz ↦ ?_) (by rw [map_zero]; exact W.zero_mem)
        fun x y hx hy ↦ by rw [map_add]; exact W.add_mem hx hy
      refine Submodule.iSup_induction (motive := fun z ↦ quatPolySpAction U⁻¹ p⁻¹ z ∈ W)
        _ hz (fun hba z hz ↦ ?_) (by rw [map_zero]; exact W.zero_mem)
        fun x y hx hy ↦ by rw [map_add]; exact W.add_mem hx hy
      refine Submodule.iSup_induction (motive := fun z ↦ quatPolySpAction U⁻¹ p⁻¹ z ∈ W)
        _ hz (fun hab z hz ↦ ?_) (by rw [map_zero]; exact W.zero_mem)
        fun x y hx hy ↦ by rw [map_add]; exact W.add_mem hx hy
      exact Submodule.mem_iSup_of_mem a <| Submodule.mem_iSup_of_mem b <|
        Submodule.mem_iSup_of_mem hba <| Submodule.mem_iSup_of_mem hab <|
        quatPolySpAction_mem_quatHarmonicPolySubmodule U⁻¹ p⁻¹ hz
    have h1 : ⟪w, harmonicQuatPolyEquivLp n d
        ⟨quatPolySpAction U p P.1,
          quatPolySpAction_mem_harmonicQuatPolySubmodule U p P.2⟩⟫_ℂ = 0 := by
      change ⟪(harmonicQuatPolyLpSubmodule n d).subtype w,
        quatPolyToLp n (quatPolySpAction U p P.1)⟫_ℂ = 0
      rw [← hQw, inner_quatPolyToLp]
      have hid := integral_star_quatPolyEval_quatPolySpAction U p
        (quatPolySpAction U⁻¹ p⁻¹ Q) P.1
      rw [← quatPolySpAction_mul, mul_inv_cancel, mul_inv_cancel, quatPolySpAction_one] at hid
      rw [hid, ← inner_quatPolyToLp]
      exact hPV (harmonicQuatPolyEquivLp n d ⟨quatPolySpAction U⁻¹ p⁻¹ Q, hW_le hQ_inv⟩)
        (⟨quatPolySpAction U⁻¹ p⁻¹ Q, hQ_inv, rfl⟩)
    exact h1
  by_cases hVbot : V = ⊥
  · have hV'bot : V' = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      obtain ⟨P, rfl⟩ := (harmonicQuatPolyEquivLp n d).surjective x
      have hmem : P ∈ V := hx
      rw [hVbot] at hmem
      rw [(Submodule.mem_bot ℂ).mp hmem, map_zero]; exact Submodule.zero_mem _
    have hW'top : W' = ⊤ := by rw [← W'.orthogonal_orthogonal, show W'ᗮ = ⊥ from hV'bot,
      Submodule.bot_orthogonal_eq_top]
    intro P hP
    have hmem : harmonicQuatPolyEquivLp n d ⟨P, hP⟩ ∈ W' := hW'top ▸ trivial
    obtain ⟨Q, hQW, hQe⟩ := hmem
    rwa [← (quatPolyToLp_inj_on_harmonic (hW_le hQW) hP).mp hQe]
  · let V_sub : Submodule ℂ (MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ) :=
      V.map (harmonicQuatPolySubmodule n d).subtype
    have hV_sub_ne : V_sub ≠ ⊥ := by
      rw [← Ne, Submodule.ne_bot_iff] at hVbot
      rw [Submodule.ne_bot_iff]
      obtain ⟨P, hPV, hP0⟩ := hVbot
      exact ⟨P.1, ⟨P, hPV, rfl⟩, fun h ↦ hP0 (Subtype.ext h)⟩
    have hV_sub_le : V_sub ≤ harmonicQuatPolySubmodule n d := fun _ ⟨P, _, h⟩ ↦ h ▸ P.2
    have hV_sub_inv (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
        {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ V_sub) :
        quatPolySpAction U p P ∈ V_sub := by
      obtain ⟨P', hP', rfl⟩ := hP; exact ⟨_, hV_inv U p P' hP', rfl⟩
    have hL (M) (hM : M ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ)
        (P : harmonicQuatPolySubmodule n d) (hP : P ∈ V) :
        (⟨quatPolyLieLeft M P.1, quatPolyLieLeft_mem_harmonicQuatPolySubmodule hM P.2⟩ :
          harmonicQuatPolySubmodule n d) ∈ V := by
      obtain ⟨Q, hQ, hQe⟩ := quatPolyLieLeft_mem_of_spAction_invariant V_sub hV_sub_le hV_sub_inv hM
        ⟨P, hP, rfl⟩
      rwa [show (⟨quatPolyLieLeft M P.1, quatPolyLieLeft_mem_harmonicQuatPolySubmodule hM P.2⟩ :
        harmonicQuatPolySubmodule n d) = Q from Subtype.ext hQe.symm]
    have hR (N) (hN : N ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
        (P : harmonicQuatPolySubmodule n d) (hP : P ∈ V) :
        (⟨quatPolyLieRight N P.1, quatPolyLieRight_mem_harmonicQuatPolySubmodule hN P.2⟩ :
          harmonicQuatPolySubmodule n d) ∈ V := by
      obtain ⟨Q, hQ, hQe⟩ :=
        quatPolyLieRight_mem_of_spAction_invariant V_sub hV_sub_le hV_sub_inv hN
        ⟨P, hP, rfl⟩
      rwa [show (⟨quatPolyLieRight N P.1, quatPolyLieRight_mem_harmonicQuatPolySubmodule hN P.2⟩ :
        harmonicQuatPolySubmodule n d) = Q from Subtype.ext hQe.symm]
    exfalso
    rcases lt_or_ge n 2 with hnlt | hn2
    · have hn1 : n = 1 := by have := NeZero.pos n; omega
      subst hn1
      have hhw := exists_quatHighestWeightPoly_mem_of_invariant_one V hVbot
        (fun P hP ↦ hL _ (spnBasisH_mem_sp 1 0) P hP)
        (fun P hP ↦ hL _ (spnBasisU_mem_sp 1 0) P hP)
        (fun P hP ↦ hR _ sl2BasisH_mem_sl P hP)
        (fun P hP ↦ hR _ sl2BasisU_mem_sl P hP)
      have hWmem : quatHighestWeightPoly 1 d 0 ∈ W :=
        Submodule.mem_iSup_of_mem d <| Submodule.mem_iSup_of_mem 0 <|
          Submodule.mem_iSup_of_mem (Nat.zero_le d) <| Submodule.mem_iSup_of_mem (add_zero d) <|
          quatHighestWeightPoly_mem_quatHarmonicPolySubmodule (Nat.zero_le d)
      have h0 := hhw (harmonicQuatPolyEquivLp 1 d ⟨quatHighestWeightPoly 1 d 0, hW_le hWmem⟩)
        ⟨quatHighestWeightPoly 1 d 0, hWmem, rfl⟩
      dsimp only [LinearEquiv.coe_coe] at h0
      rw [inner_self_eq_zero] at h0
      have hp0 := (quatPolyToLp_inj_on_harmonic (hW_le hWmem)
        (harmonicQuatPolySubmodule 1 d).zero_mem).mp
        (by simpa [map_zero] using congrArg Subtype.val h0)
      rw [quatHighestWeightPoly_def] at hp0
      simp only [zero_lt_one, ↓reduceDIte, Nat.sub_zero, Nat.mod_self, pow_zero, mul_one] at hp0
      exact pow_ne_zero d (MvPolynomial.X_ne_zero _) hp0
    · obtain ⟨a, b, hba, hab, hhw⟩ := exists_quatHighestWeightPoly_mem_of_invariant hn2 V hVbot
        (fun k P hP ↦ hL _ (spnBasisH_mem_sp n k) P hP)
        (fun i j P hP ↦ hL _ (spnBasisX_mem_sp n i j) P hP)
        (fun i j P hP ↦ hL _ (spnBasisY_mem_sp n i j) P hP)
        (fun i P hP ↦ hL _ (spnBasisU_mem_sp n i) P hP)
        (fun P hP ↦ hR _ sl2BasisH_mem_sl P hP)
        (fun P hP ↦ hR _ sl2BasisU_mem_sl P hP)
      have hWmem : quatHighestWeightPoly n a b ∈ W :=
        Submodule.mem_iSup_of_mem a <| Submodule.mem_iSup_of_mem b <|
          Submodule.mem_iSup_of_mem hba <| Submodule.mem_iSup_of_mem hab <|
          quatHighestWeightPoly_mem_quatHarmonicPolySubmodule hba
      have h0 := hhw (harmonicQuatPolyEquivLp n d ⟨quatHighestWeightPoly n a b, hW_le hWmem⟩)
        ⟨quatHighestWeightPoly n a b, hWmem, rfl⟩
      dsimp only [LinearEquiv.coe_coe] at h0
      rw [inner_self_eq_zero] at h0
      have hp0 := (quatPolyToLp_inj_on_harmonic (hW_le hWmem)
        (harmonicQuatPolySubmodule n d).zero_mem).mp
        (by simpa [map_zero] using congrArg Subtype.val h0)
      exact quatHighestWeightPoly_ne_zero hn2 hp0

/-- In dimension $n = 1$, $\mathcal{H}_{d,0}(\mathbb{H}) = \mathcal{H}_d(\mathbb{H})$. -/
theorem quatHarmonicPolySubmodule_one_eq_harmonicQuatPolySubmodule (d : ℕ) :
    quatHarmonicPolySubmodule 1 d 0 = harmonicQuatPolySubmodule 1 d := by
  refine le_antisymm (quatHarmonicPolySubmodule_le_harmonicQuatPolySubmodule 1 d 0) ?_
  rw [← iSup_quatHarmonicPolySubmodule_eq_harmonicQuatPolySubmodule 1 d]
  refine iSup₂_le fun a b ↦ iSup₂_le fun hba hab ↦ ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [show a = d by omega]
  · rw [quatHarmonicPolySubmodule_one_of_pos hb0]; exact bot_le

/-- For $n = 1$, any nonzero $\mathrm{Sp}(1)\mathrm{Sp}(1)$-invariant subspace
$V \subseteq \mathcal{H}_d(\mathbb{H})$ equals $\mathcal{H}_d(\mathbb{H})$. -/
theorem eq_harmonicQuatPolySubmodule_one_of_invariant {d : ℕ}
    (V : Submodule ℂ (MvPolynomial ((Fin 1 ⊕ Fin 1) × Fin 2) ℂ))
    (hV_le : V ≤ harmonicQuatPolySubmodule 1 d) (hV_ne : V ≠ ⊥)
    (hV_inv : ∀ (U : unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ])) (p : unitary ℍ[ℝ])
      {P : MvPolynomial ((Fin 1 ⊕ Fin 1) × Fin 2) ℂ}, P ∈ V → quatPolySpAction U p P ∈ V) :
    V = harmonicQuatPolySubmodule 1 d := by
  let V' : Submodule ℂ (harmonicQuatPolySubmodule 1 d) :=
    V.comap (harmonicQuatPolySubmodule 1 d).subtype
  have hV'_ne : V' ≠ ⊥ := by
    rw [Submodule.ne_bot_iff] at hV_ne ⊢
    obtain ⟨P, hPV, hP0⟩ := hV_ne
    exact ⟨⟨P, hV_le hPV⟩, hPV, fun h ↦ hP0 (congrArg Subtype.val h)⟩
  have hL (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
      (hM : M ∈ LieAlgebra.Symplectic.sp (Fin 1) ℂ) (P : harmonicQuatPolySubmodule 1 d)
      (hP : P ∈ V') :
      (⟨quatPolyLieLeft M P.1, quatPolyLieLeft_mem_harmonicQuatPolySubmodule hM P.2⟩ :
        harmonicQuatPolySubmodule 1 d) ∈ V' :=
    quatPolyLieLeft_mem_of_spAction_invariant V hV_le hV_inv hM hP
  have hR (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (P : harmonicQuatPolySubmodule 1 d) (hP : P ∈ V') :
      (⟨quatPolyLieRight N P.1, quatPolyLieRight_mem_harmonicQuatPolySubmodule hN P.2⟩ :
        harmonicQuatPolySubmodule 1 d) ∈ V' :=
    quatPolyLieRight_mem_of_spAction_invariant V hV_le hV_inv hN hP
  have hhw : quatHighestWeightPoly 1 d 0 ∈ V :=
    exists_quatHighestWeightPoly_mem_of_invariant_one V' hV'_ne
      (fun P hP ↦ hL _ (spnBasisH_mem_sp 1 0) P hP)
      (fun P hP ↦ hL _ (spnBasisU_mem_sp 1 0) P hP)
      (fun P hP ↦ hR _ sl2BasisH_mem_sl P hP)
      (fun P hP ↦ hR _ sl2BasisU_mem_sl P hP)
  refine le_antisymm hV_le ?_
  rw [← quatHarmonicPolySubmodule_one_eq_harmonicQuatPolySubmodule d]
  simp only [quatHarmonicPolySubmodule_def, Nat.zero_le, ↓reduceIte, Submodule.span_le]
  rintro _ ⟨U, p, rfl⟩; exact hV_inv U p hhw

end L2OrthogonalityAndDecomposition

attribute [irreducible] quatHarmonicEquivLp

/-! ### 2. $L^2(S^{4n-1}; \mathbb{C})$ Completeness, Hilbert Basis, and Projection Kernels -/

section CompletenessAndProjectionKernels

private lemma topologicalClosure_map_quatPolyToLp_iSup_eq_top (n : ℕ) [NeZero n] :
    ((⨆ d : ℕ, harmonicQuatPolyLpSubmodule n d).topologicalClosure) = ⊤ := by
  have : Nonempty (Fin 4 × Fin n) := ⟨(0, ⟨0, NeZero.pos n⟩)⟩
  let S_q := Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1
  let S_r := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1
  let μ := uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
  let e : S_q ≃ₜ S_r :=
    { toFun := Subtype.map (vecToRealIsometry n) fun _ hx ↦ by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx
      invFun := Subtype.map (vecToRealIsometry n).symm fun _ hx ↦ by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx
      left_inv := fun η ↦ Subtype.ext ((vecToRealIsometry n).symm_apply_apply η.1)
      right_inv := fun u ↦ Subtype.ext ((vecToRealIsometry n).apply_symm_apply u.1)
      continuous_toFun :=
        ((vecToRealIsometry n).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((vecToRealIsometry n).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let W_C : Submodule ℂ C(S_q, ℂ) :=
    ⨆ d : ℕ, (harmonicQuatPolySubmodule n d).map (quatPolySphereEval n)
  have hW_dense : W_C.topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro f _
    rw [← SetLike.mem_coe, W_C.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
    let f_re : C(S_r, ℝ) := ⟨fun u ↦ (f (e.symm u)).re, by fun_prop⟩
    let f_im : C(S_r, ℝ) := ⟨fun u ↦ (f (e.symm u)).im, by fun_prop⟩
    have hre_cl : f_re ∈
        (⨆ d : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin 4 × Fin n) d).topologicalClosure :=
      (MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule
        (σ := Fin 4 × Fin n)).symm ▸ trivial
    have him_cl : f_im ∈
        (⨆ d : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin 4 × Fin n) d).topologicalClosure :=
      (MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule
        (σ := Fin 4 × Fin n)).symm ▸ trivial
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hre_cl him_cl
    obtain ⟨Y_re, hY_re, dist_re⟩ := Metric.mem_closure_iff.mp hre_cl (ε / 2) (half_pos hε)
    obtain ⟨Y_im, hY_im, dist_im⟩ := Metric.mem_closure_iff.mp him_cl (ε / 2) (half_pos hε)
    have h_lift (Y : C(S_r, ℝ))
        (hY : Y ∈ ⨆ d : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin 4 × Fin n) d) :
        ∃ P_C ∈ W_C, ∀ η : S_q, P_C η = (Y (e η) : ℂ) := by
      refine Submodule.iSup_induction
        (motive := fun Y ↦ ∃ P_C ∈ W_C, ∀ η : S_q, P_C η = (Y (e η) : ℂ))
        _ hY ?_ ⟨0, W_C.zero_mem, fun _ ↦ by
          rw [ContinuousMap.zero_apply, ContinuousMap.zero_apply, Complex.ofReal_zero]⟩ ?_
      · intro d y hy
        obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hy
        refine ⟨quatPolySphereEval n
            (quatRealToComplexPoly n (MvPolynomial.map Complex.ofRealHom p)),
          Submodule.mem_iSup_of_mem d
            ⟨_, quatRealHarmonicLift_mem_harmonicQuatPolySubmodule hp, rfl⟩,
          fun η ↦ ?_⟩
        dsimp only [S_q] at η
        rw [quatPolySphereEval_apply, quatPolyEval_quatRealToComplexPoly,
          MvPolynomial.aeval_eq_eval, eval_map_ofReal, MvPolynomial.sphereEval_apply]
        rfl
      · rintro _ _ ⟨P₁, hP₁, h1⟩ ⟨P₂, hP₂, h2⟩
        exact ⟨P₁ + P₂, W_C.add_mem hP₁ hP₂, fun η ↦ by simp [h1 η, h2 η]⟩
    obtain ⟨P_re, hP_re, h_pre⟩ := h_lift Y_re hY_re
    obtain ⟨P_im, hP_im, h_pim⟩ := h_lift Y_im hY_im
    refine ⟨P_re + Complex.I • P_im, W_C.add_mem hP_re (W_C.smul_mem _ hP_im), ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro η
    have hdiff : (f - (P_re + Complex.I • P_im)) η =
        ((f_re (e η) - Y_re (e η) : ℝ) : ℂ) +
        Complex.I * ((f_im (e η) - Y_im (e η) : ℝ) : ℂ) := by
      have hre : f_re (e η) = (f η).re := by simp [f_re]
      have him : f_im (e η) = (f η).im := by simp [f_im]
      simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, h_pre, h_pim, hre, him]
      conv_lhs => rw [← Complex.re_add_im (f η)]
      push_cast; ring
    rw [hdiff]
    calc ‖((f_re (e η) - Y_re (e η) : ℝ) : ℂ) + Complex.I * ((f_im (e η) - Y_im (e η) : ℝ) : ℂ)‖
        ≤ ‖((f_re (e η) - Y_re (e η) : ℝ) : ℂ)‖ +
          ‖Complex.I * ((f_im (e η) - Y_im (e η) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖f_re (e η) - Y_re (e η)‖ + ‖f_im (e η) - Y_im (e η)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      _ ≤ dist f_re Y_re + dist f_im Y_im :=
          add_le_add ((ContinuousMap.norm_coe_le_norm (f_re - Y_re) (e η)).trans_eq
            (dist_eq_norm f_re Y_re).symm) ((ContinuousMap.norm_coe_le_norm (f_im - Y_im)
            (e η)).trans_eq (dist_eq_norm f_im Y_im).symm)
      _ < ε / 2 + ε / 2 := add_lt_add dist_re dist_im
      _ = ε := add_halves ε
  rw [eq_top_iff]; intro g _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨f, hf⟩ := (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) ENNReal.coe_ne_top).exists_dist_lt
    g (half_pos hε)
  let T : C(S_q, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  let Cnorm : ℝ := ‖T‖ + 1
  have hCpos : 0 < Cnorm := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hf_mem : f ∈ (W_C.topologicalClosure : Set C(S_q, ℂ)) := hW_dense ▸ trivial
  rw [W_C.topologicalClosure_coe] at hf_mem
  obtain ⟨Y, hY, distY⟩ := Metric.mem_closure_iff.mp hf_mem ((ε / 2) / Cnorm)
    (div_pos (half_pos hε) hCpos)
  have hY_Lp : T Y ∈ ⨆ d : ℕ, harmonicQuatPolyLpSubmodule n d := by
    have hmap : (⨆ d : ℕ, harmonicQuatPolyLpSubmodule n d) = W_C.map T.toLinearMap := by
      simp only [harmonicQuatPolyLpSubmodule_def, W_C, T, μ, Submodule.map_iSup, quatPolyToLp,
        Submodule.map_comp]
    rw [hmap]; exact Submodule.mem_map_of_mem hY
  refine ⟨T Y, hY_Lp, (dist_triangle g (T f) _).trans_lt
    ((add_lt_add_of_lt_of_le hf ?_).trans_eq (add_halves ε))⟩
  rw [dist_eq_norm, ← map_sub]
  calc ‖T (f - Y)‖
      ≤ ‖T‖ * ‖f - Y‖ := T.le_opNorm _
    _ ≤ Cnorm * ‖f - Y‖ := mul_le_mul_of_nonneg_right (by dsimp [Cnorm]; linarith) (norm_nonneg _)
    _ = Cnorm * dist f Y := by rw [dist_eq_norm]
    _ ≤ Cnorm * ((ε / 2) / Cnorm) := mul_le_mul_of_nonneg_left distY.le hCpos.le
    _ = ε / 2 := mul_div_cancel₀ _ hCpos.ne'

/-- **$L^2(S^{4n-1}; \mathbb{C})$ completeness of harmonic polynomials** ($n \ge 1$). -/
theorem orthogonal_iSup_harmonicQuatPolyLpSubmodule_eq_bot (n : ℕ) [NeZero n] :
    (⨆ d : ℕ, harmonicQuatPolyLpSubmodule n d)ᗮ = ⊥ := by
  rw [← Submodule.orthogonal_eq_top_iff, Submodule.orthogonal_orthogonal_eq_closure]
  exact topologicalClosure_map_quatPolyToLp_iSup_eq_top n

/-- **$L^2(S^{4n-1}; \mathbb{C})$ completeness of $\mathcal{H}_{a,b}$ ($b \le a$, $n \ge 1$)**:
$\bigl(\bigvee_{b \le a} \mathcal{H}_{a,b}(\mathbb{H}^n)\bigr)^\perp = \bot$. -/
theorem orthogonal_iSup_quatHarmonicLpSubmodule_eq_bot (n : ℕ) [NeZero n] :
    (⨆ p : {p : ℕ × ℕ // p.2 ≤ p.1}, quatHarmonicLpSubmodule n p.1.1 p.1.2)ᗮ = ⊥ := by
  have heq : (⨆ p : {p : ℕ × ℕ // p.2 ≤ p.1}, quatHarmonicLpSubmodule n p.1.1 p.1.2) =
      ⨆ d : ℕ, harmonicQuatPolyLpSubmodule n d := by
    refine le_antisymm (iSup_le fun ⟨⟨a, b⟩, _⟩ ↦ le_iSup_of_le (a + b)
      (Submodule.map_mono (quatHarmonicPolySubmodule_le_harmonicQuatPolySubmodule n a b)))
      (iSup_le fun d ↦ ?_)
    rw [harmonicQuatPolyLpSubmodule_def,
      ← iSup_quatHarmonicPolySubmodule_eq_harmonicQuatPolySubmodule n d]
    simp only [Submodule.map_iSup]
    exact iSup₂_le fun a b ↦ iSup₂_le fun hba _ ↦
      le_iSup_of_le ⟨(a, b), hba⟩ (by simp [quatHarmonicLpSubmodule_def])
  rw [heq]; exact orthogonal_iSup_harmonicQuatPolyLpSubmodule_eq_bot n

private lemma span_sigma_stdOrthonormalBasis_eq_iSup {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : ι → Submodule ℂ E)
    [∀ i, FiniteDimensional ℂ (V i)] :
    Submodule.span ℂ (Set.range fun a : Σ i : ι, Fin (Module.finrank ℂ (V i)) ↦
      (V a.1).subtypeₗᵢ (stdOrthonormalBasis ℂ (V a.1) a.2)) = ⨆ i : ι, V i := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun i f hf ↦ ?_)
  · rintro _ ⟨⟨i, j⟩, rfl⟩; exact Submodule.mem_iSup_of_mem i (stdOrthonormalBasis ℂ (V i) j).2
  · have hval := congrArg Subtype.val ((stdOrthonormalBasis ℂ (V i)).sum_repr' ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    exact hval ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)

/-- Complete orthonormal `HilbertBasis` of $L^2(S^{4n-1}; \mathbb{C})$ adapted to
$\bigoplus_{b \le a} \mathcal{H}_{a,b}(\mathbb{H}^n)$. -/
def quatHarmonicHilbertBasis (n : ℕ) [NeZero n] :
    HilbertBasis (Σ p : {p : ℕ × ℕ // p.2 ≤ p.1},
      Fin (Module.finrank ℂ (quatHarmonicLpSubmodule n p.1.1 p.1.2))) ℂ
      (Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))) :=
  .mkOfOrthogonalEqBot
    ((orthogonalFamily_quatHarmonicLpSubmodule n).orthonormal_sigma_orthonormal fun p ↦
      (stdOrthonormalBasis ℂ (quatHarmonicLpSubmodule n p.1.1 p.1.2)).orthonormal)
    (by rw [span_sigma_stdOrthonormalBasis_eq_iSup, orthogonal_iSup_quatHarmonicLpSubmodule_eq_bot])

/-- Each element of `quatHarmonicHilbertBasis` lies in `quatHarmonicLpSubmodule`. -/
theorem quatHarmonicHilbertBasis_mem (n : ℕ) [NeZero n]
    (idx : Σ p : {p : ℕ × ℕ // p.2 ≤ p.1},
      Fin (Module.finrank ℂ (quatHarmonicLpSubmodule n p.1.1 p.1.2))) :
    quatHarmonicHilbertBasis n idx ∈ quatHarmonicLpSubmodule n idx.1.1.1 idx.1.1.2 := by
  rw [quatHarmonicHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (stdOrthonormalBasis ℂ (quatHarmonicLpSubmodule n idx.1.1.1 idx.1.1.2) idx.2).2

/-- Complete orthonormal `HilbertBasis` of $L^2(S^{4n-1}; \mathbb{C})$ adapted to
$\bigoplus_{d \ge 0} \mathcal{H}_d(\mathbb{H}^n)$. -/
def harmonicQuatPolyHilbertBasis (n : ℕ) [NeZero n] :
    HilbertBasis (Σ d : ℕ, Fin (Module.finrank ℂ (harmonicQuatPolyLpSubmodule n d))) ℂ
      (Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))) :=
  .mkOfOrthogonalEqBot
    ((orthogonalFamily_harmonicQuatPolyLpSubmodule n).orthonormal_sigma_orthonormal fun d ↦
      (stdOrthonormalBasis ℂ (harmonicQuatPolyLpSubmodule n d)).orthonormal)
    (by rw [span_sigma_stdOrthonormalBasis_eq_iSup,
      orthogonal_iSup_harmonicQuatPolyLpSubmodule_eq_bot])

/-- Each element of `harmonicQuatPolyHilbertBasis` lies in `harmonicQuatPolyLpSubmodule`. -/
theorem harmonicQuatPolyHilbertBasis_mem (n : ℕ) [NeZero n]
    (idx : Σ d : ℕ, Fin (Module.finrank ℂ (harmonicQuatPolyLpSubmodule n d))) :
    harmonicQuatPolyHilbertBasis n idx ∈ harmonicQuatPolyLpSubmodule n idx.1 := by
  rw [harmonicQuatPolyHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (stdOrthonormalBasis ℂ (harmonicQuatPolyLpSubmodule n idx.1) idx.2).2

attribute [irreducible] quatHarmonicLpSubmodule harmonicQuatPolyLpSubmodule

private lemma star_eval_eq_sum_orthonormalBasis {J H P : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommMonoid P] [Module ℂ P]
    (e : P ≃ₗ[ℂ] H) (ev₁ ev₂ : P →ₗ[ℂ] ℂ) (Z : P) (b₀ : OrthonormalBasis J ℂ H)
    (hZ : ∀ p : P, ⟪e Z, e p⟫_ℂ = ev₁ p) :
    star (ev₂ Z) = ∑ j : J, ev₁ (e.symm (b₀ j)) * star (ev₂ (e.symm (b₀ j))) := by
  have hcoeff (j : J) : star ⟪b₀ j, e Z⟫_ℂ = ev₁ (e.symm (b₀ j)) := by
    rw [RCLike.star_def, inner_conj_symm, ← e.apply_symm_apply (b₀ j), hZ, e.symm_apply_apply]
  have hsymm := congrArg (fun x ↦ ev₂ (e.symm x)) (b₀.sum_repr' (e Z))
  simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul, smul_eq_mul] at hsymm
  rw [← hsymm, star_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul', hcoeff, mul_comm]

/-- Point evaluation at $\zeta \in S^{4n-1}$ as a continuous linear functional on
`quatHarmonicLpSubmodule n a b`. -/
def quatHarmonicEvalCLM (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatHarmonicLpSubmodule n a b →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ quatPolyEval ((quatHarmonicEquivLp n a b).symm Y).1 ζ.1
      map_add' := fun Y₁ Y₂ ↦ by simp
      map_smul' := fun c Y ↦ by simp }

/-- Application of `quatHarmonicEvalCLM`. -/
@[simp] theorem quatHarmonicEvalCLM_apply (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (Y : quatHarmonicLpSubmodule n a b) :
    quatHarmonicEvalCLM n a b ζ Y = quatPolyEval ((quatHarmonicEquivLp n a b).symm Y).1 ζ.1 := by
  rfl

/-- Riesz reproducing polynomial $Z_{a,b}(\cdot, \zeta) \in \mathcal{H}_{a,b}(\mathbb{H}^n)$
representing point evaluation at $\zeta \in S^{4n-1}$. -/
def quatHarmonicZonalPoly (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) : quatHarmonicPolySubmodule n a b :=
  (quatHarmonicEquivLp n a b).symm
    ((InnerProductSpace.toDual ℂ (quatHarmonicLpSubmodule n a b)).symm
      (quatHarmonicEvalCLM n a b ζ))

/-- Definitional unfolding of `quatHarmonicZonalPoly`. -/
theorem quatHarmonicZonalPoly_def (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatHarmonicZonalPoly n a b ζ = (quatHarmonicEquivLp n a b).symm
      ((InnerProductSpace.toDual ℂ (quatHarmonicLpSubmodule n a b)).symm
        (quatHarmonicEvalCLM n a b ζ)) := by rfl

/-- Reproducing inner-product identity for `quatHarmonicZonalPoly`. -/
theorem inner_quatHarmonicEquivLp_zonalPoly (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (P : quatHarmonicPolySubmodule n a b) :
    ⟪quatHarmonicEquivLp n a b (quatHarmonicZonalPoly n a b ζ), quatHarmonicEquivLp n a b P⟫_ℂ =
      quatPolyEval P.1 ζ.1 := by
  simp [quatHarmonicZonalPoly_def]

/-- Reproducing identity for `quatHarmonicZonalPoly` in $L^2(S^{4n-1}; \mathbb{C})$. -/
theorem inner_quatPolyToLp_zonalPoly (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (P : quatHarmonicPolySubmodule n a b) :
    ⟪quatPolyToLp n (quatHarmonicZonalPoly n a b ζ).1, quatPolyToLp n P.1⟫_ℂ =
      quatPolyEval P.1 ζ.1 := by
  rw [← coe_quatHarmonicEquivLp_apply, ← coe_quatHarmonicEquivLp_apply, ← Submodule.coe_inner,
    inner_quatHarmonicEquivLp_zonalPoly]

/-- Reproducing integral identity for `quatHarmonicZonalPoly`. -/
theorem integral_star_quatHarmonicZonalPoly_mul (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (P : quatHarmonicPolySubmodule n a b) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      star (quatPolyEval (quatHarmonicZonalPoly n a b ζ).1 η.1) * quatPolyEval P.1 η.1
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = quatPolyEval P.1 ζ.1 := by
  rw [← inner_quatPolyToLp, inner_quatPolyToLp_zonalPoly]

/-- Uniqueness of `quatHarmonicZonalPoly` from its reproducing integral property. -/
theorem eq_quatHarmonicZonalPoly_of_forall_integral_mul_eq {n a b : ℕ} [NeZero n]
    {ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1}
    {Z : quatHarmonicPolySubmodule n a b}
    (hZ : ∀ P : quatHarmonicPolySubmodule n a b,
      ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        star (quatPolyEval Z.1 η.1) * quatPolyEval P.1 η.1
        ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = quatPolyEval P.1 ζ.1) :
    Z = quatHarmonicZonalPoly n a b ζ := by
  refine (quatHarmonicEquivLp n a b).injective (ext_inner_right ℂ fun W ↦ ?_)
  obtain ⟨P, rfl⟩ := (quatHarmonicEquivLp n a b).surjective W
  rw [Submodule.coe_inner, coe_quatHarmonicEquivLp_apply, coe_quatHarmonicEquivLp_apply,
    inner_quatPolyToLp, hZ P, inner_quatHarmonicEquivLp_zonalPoly]

/-- Reproducing projection kernel $K_{a,b}(\zeta, \eta)$ onto $\mathcal{H}_{a,b}(\mathbb{H}^n)$. -/
def quatHarmonicProjectionKernel (n a b : ℕ) [NeZero n]
    (ζ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) : ℂ :=
  star (quatPolyEval (quatHarmonicZonalPoly n a b ζ).1 η.1)

/-- Definitional unfolding of `quatHarmonicProjectionKernel`. -/
theorem quatHarmonicProjectionKernel_def (n a b : ℕ) [NeZero n]
    (ζ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatHarmonicProjectionKernel n a b ζ η =
      star (quatPolyEval (quatHarmonicZonalPoly n a b ζ).1 η.1) := by rfl

/-- Orthonormal-basis expansion
$K_{a,b}(\zeta, \eta) = \sum_j \varphi_j(\zeta)\overline{\varphi_j(\eta)}$. -/
theorem quatHarmonicProjectionKernel_eq_sum_orthonormalBasis {J : Type*} [Fintype J]
    (n a b : ℕ) [NeZero n] (b₀ : OrthonormalBasis J ℂ (quatHarmonicLpSubmodule n a b))
    (ζ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatHarmonicProjectionKernel n a b ζ η = ∑ j : J,
      quatPolyEval ((quatHarmonicEquivLp n a b).symm (b₀ j)).1 ζ.1 *
        star (quatPolyEval ((quatHarmonicEquivLp n a b).symm (b₀ j)).1 η.1) := by
  let ev (u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) : quatHarmonicPolySubmodule n a b →ₗ[ℂ] ℂ :=
    { toFun := fun P ↦ quatPolyEval P.1 u
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  rw [quatHarmonicProjectionKernel_def]
  exact star_eval_eq_sum_orthonormalBasis (quatHarmonicEquivLp n a b) (ev ζ.1) (ev η.1)
    (quatHarmonicZonalPoly n a b ζ) b₀ (inner_quatHarmonicEquivLp_zonalPoly n a b ζ)

/-- Hermitian symmetry of the projection kernel:
$K_{a,b}(\eta, \zeta) = \overline{K_{a,b}(\zeta, \eta)}$. -/
theorem quatHarmonicProjectionKernel_symm (n a b : ℕ) [NeZero n]
    (ζ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatHarmonicProjectionKernel n a b η ζ = star (quatHarmonicProjectionKernel n a b ζ η) := by
  rw [quatHarmonicProjectionKernel_def, quatHarmonicProjectionKernel_def, star_star,
    ← inner_quatPolyToLp_zonalPoly n a b ζ (quatHarmonicZonalPoly n a b η),
    ← inner_quatPolyToLp_zonalPoly n a b η (quatHarmonicZonalPoly n a b ζ),
    RCLike.star_def, inner_conj_symm]

/-- Reproducing integral property on $\mathcal{H}_{a,b}(\mathbb{H}^n)$ for
`quatHarmonicProjectionKernel`. -/
theorem integral_quatHarmonicProjectionKernel_mul (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (P : quatHarmonicPolySubmodule n a b) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatHarmonicProjectionKernel n a b ζ η * quatPolyEval P.1 η.1
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = quatPolyEval P.1 ζ.1 :=
  integral_star_quatHarmonicZonalPoly_mul n a b ζ P

/-- Integral against $K_{a,b}(\zeta, \cdot)$ computes the orthogonal projection of any
$f \in L^2(S^{4n-1}; \mathbb{C})$ onto `quatHarmonicLpSubmodule n a b`. -/
theorem integral_quatHarmonicProjectionKernel_mul_Lp (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1)
    (f : Lp ℂ 2 (uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]))) :
    ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatHarmonicProjectionKernel n a b ζ η * f η
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
      quatHarmonicEvalCLM n a b ζ ((quatHarmonicLpSubmodule n a b).orthogonalProjectionOnto f) := by
  let μ := uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ])
  let Z : quatHarmonicPolySubmodule n a b := quatHarmonicZonalPoly n a b ζ
  let z : quatHarmonicLpSubmodule n a b := quatHarmonicEquivLp n a b Z
  let proj : quatHarmonicLpSubmodule n a b :=
    (quatHarmonicLpSubmodule n a b).orthogonalProjectionOnto f
  have hz_coe : ((z : Lp ℂ 2 μ) : _ → ℂ) =ᵐ[μ] fun η ↦ quatPolyEval Z.1 η.1 := by
    have heq : (z : Lp ℂ 2 μ) = quatPolyToLp n Z.1 := coe_quatHarmonicEquivLp_apply n a b Z
    rw [heq, quatPolyToLp_def]
    exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (quatPolySphereEval n Z.1)
  have hlhs : ∫ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatHarmonicProjectionKernel n a b ζ η * f η ∂μ = ⟪(z : Lp ℂ 2 μ), f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hz_coe.mono fun η hη ↦ ?_)
    dsimp only
    rw [quatHarmonicProjectionKernel_def, RCLike.inner_apply, hη, starRingEnd_apply]
    exact mul_comm _ _
  have hproj : ⟪z, proj⟫_ℂ = quatHarmonicEvalCLM n a b ζ proj := by
    rw [quatHarmonicEvalCLM_apply, ← inner_quatHarmonicEquivLp_zonalPoly n a b ζ
      ((quatHarmonicEquivLp n a b).symm proj), (quatHarmonicEquivLp n a b).apply_symm_apply]
  rw [hlhs, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hproj]

/-- $\mathrm{Sp}(n)\mathrm{Sp}(1)$-invariance of $K_{a,b}$:
$K_{a,b}(g \cdot \zeta, g \cdot \eta) = K_{a,b}(\zeta, \eta)$. -/
theorem quatHarmonicProjectionKernel_quatSpAction (n a b : ℕ) [NeZero n]
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (p : unitary ℍ[ℝ])
    (ζ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatHarmonicProjectionKernel n a b
      ⟨quatSpAction U p ζ.1, mapsTo_sphere_quatSpAction U p ζ.2⟩
      ⟨quatSpAction U p η.1, mapsTo_sphere_quatSpAction U p η.2⟩ =
      quatHarmonicProjectionKernel n a b ζ η := by
  let g : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 →
      Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 :=
    Subtype.map (quatSpAction U p) (mapsTo_sphere_quatSpAction U p)
  let ζ' : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 := g ζ
  let Zpull : quatHarmonicPolySubmodule n a b :=
    ⟨quatPolySpAction U⁻¹ p⁻¹ (quatHarmonicZonalPoly n a b ζ').1,
      quatPolySpAction_mem_quatHarmonicPolySubmodule U⁻¹ p⁻¹ (quatHarmonicZonalPoly n a b ζ').2⟩
  suffices hEq : Zpull = quatHarmonicZonalPoly n a b ζ by
    have hev := congrArg (fun P : quatHarmonicPolySubmodule n a b ↦ star (quatPolyEval P.1 η.1)) hEq
    dsimp only [Zpull, ζ', g, Subtype.map] at hev
    rw [quatPolyEval_quatPolySpAction, inv_inv, inv_inv] at hev
    rwa [quatHarmonicProjectionKernel_def, quatHarmonicProjectionKernel_def]
  refine eq_quatHarmonicZonalPoly_of_forall_integral_mul_eq fun P ↦ ?_
  let Ppush : quatHarmonicPolySubmodule n a b :=
    ⟨quatPolySpAction U p P.1, quatPolySpAction_mem_quatHarmonicPolySubmodule U p P.2⟩
  have h1 := integral_star_quatHarmonicZonalPoly_mul n a b ζ' Ppush
  have h2 := integral_star_quatPolyEval_quatPolySpAction U p Zpull.1 P.1
  have hZP : quatPolySpAction U p Zpull.1 = (quatHarmonicZonalPoly n a b ζ').1 := by
    simp [Zpull, ← quatPolySpAction_mul, mul_inv_cancel, quatPolySpAction_one]
  rw [hZP] at h2
  dsimp only [Ppush] at h1
  rw [h2, quatPolyEval_quatPolySpAction] at h1
  dsimp only [ζ', g, Subtype.map] at h1
  rwa [quatSpAction_mul, inv_mul_cancel, inv_mul_cancel, quatSpAction_one] at h1

/-- Diagonal value of the projection kernel:
$K_{a,b}(\zeta, \zeta) = \dim_{\mathbb{C}} \mathcal{H}_{a,b}(\mathbb{H}^n)$. -/
@[simp] theorem quatHarmonicProjectionKernel_self (n a b : ℕ) [NeZero n]
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    quatHarmonicProjectionKernel n a b ζ ζ =
      (Module.finrank ℂ (quatHarmonicPolySubmodule n a b) : ℂ) := by
  have hconst (u : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
      quatHarmonicProjectionKernel n a b u u = quatHarmonicProjectionKernel n a b ζ ζ := by
    let e₀ : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos n⟩ 1)
    obtain ⟨U₁, hU₁⟩ := exists_quatUnitaryMulVec_single_zero (NeZero.pos n) u.1
      (mem_sphere_zero_iff_norm.mp u.2)
    obtain ⟨U₂, hU₂⟩ := exists_quatUnitaryMulVec_single_zero (NeZero.pos n) ζ.1
      (mem_sphere_zero_iff_norm.mp ζ.2)
    have hsp : quatSpAction (U₁ * U₂⁻¹) 1 ζ.1 = u.1 := by
      rw [quatSpAction_def, Submonoid.coe_one, star_one, op_one, one_smul,
        ← quatUnitaryMulVec_mul, show quatUnitaryMulVec U₂⁻¹ ζ.1 = e₀ from by
          rw [← hU₂, quatUnitaryMulVec_mul, inv_mul_cancel, quatUnitaryMulVec_one], hU₁]
    have hact := quatHarmonicProjectionKernel_quatSpAction n a b (U₁ * U₂⁻¹) 1 ζ ζ
    have hu_eq : (⟨quatSpAction (U₁ * U₂⁻¹) 1 ζ.1,
        mapsTo_sphere_quatSpAction (U₁ * U₂⁻¹) 1 ζ.2⟩ :
        Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) = u := Subtype.ext hsp
    rwa [hu_eq] at hact
  generalize hb₀ : stdOrthonormalBasis ℂ (quatHarmonicLpSubmodule n a b) = b₀
  let φ (j) := (quatHarmonicEquivLp n a b).symm (b₀ j)
  have hint_diag : ∫ u : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatHarmonicProjectionKernel n a b u u
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
      (Module.finrank ℂ (quatHarmonicPolySubmodule n a b) : ℂ) := by
    have hexp : (fun u ↦ quatHarmonicProjectionKernel n a b u u) =
        fun u ↦ ∑ j, quatPolyEval (φ j).1 u.1 * star (quatPolyEval (φ j).1 u.1) :=
      funext fun u ↦ quatHarmonicProjectionKernel_eq_sum_orthonormalBasis n a b b₀ u u
    have hterm (j) : ∫ u : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
        quatPolyEval (φ j).1 u.1 * star (quatPolyEval (φ j).1 u.1)
        ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = 1 := by
      simp_rw [mul_comm (quatPolyEval (φ j).1 _)]
      rw [← inner_quatPolyToLp, ← coe_quatHarmonicEquivLp_apply,
        (quatHarmonicEquivLp n a b).apply_symm_apply, ← Submodule.coe_inner,
        inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 j]
      simp
    rw [hexp, integral_finsetSum
      (f := fun j (u : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) ↦
        quatPolyEval (φ j).1 u.1 * star (quatPolyEval (φ j).1 u.1)) Finset.univ fun j _ ↦
      (((contDiff_quatPolyEval (k := 0) (φ j).1).continuous.comp continuous_subtype_val).mul
        ((contDiff_quatPolyEval (k := 0) (φ j).1).continuous.comp
          continuous_subtype_val).star).integrable_of_hasCompactSupport (.of_compactSpace _)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      (quatHarmonicEquivLp n a b).finrank_eq]
  have hprob : ∫ u : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1,
      quatHarmonicProjectionKernel n a b u u
      ∂uniformSphereMeasure (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) =
      quatHarmonicProjectionKernel n a b ζ ζ := by
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  exact hprob.symm.trans hint_diag

/-- **Pointwise Nikolskii bound**: $|P(\zeta)| \le \sqrt{\dim \mathcal{H}_{a,b}} \|P\|_{L^2}$
for $P \in \mathcal{H}_{a,b}(\mathbb{H}^n)$ and $\zeta \in S^{4n-1}$. -/
theorem norm_quatPolyEval_le_sqrt_finrank_mul_norm_toLp (n a b : ℕ) [NeZero n]
    (P : quatHarmonicPolySubmodule n a b)
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    ‖quatPolyEval P.1 ζ.1‖ ≤ Real.sqrt (Module.finrank ℂ (quatHarmonicPolySubmodule n a b)) *
      ‖quatPolyToLp n P.1‖ := by
  rw [← inner_quatPolyToLp_zonalPoly n a b ζ P]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    inner_quatPolyToLp_zonalPoly]
  have hsq := quatHarmonicProjectionKernel_self n a b ζ
  rw [quatHarmonicProjectionKernel_def] at hsq
  exact congrArg Real.sqrt (by simpa using congrArg Complex.re hsq)

/-- **Uniform kernel bound**:
$|K_{a,b}(\zeta, \eta)| \le \dim_{\mathbb{C}} \mathcal{H}_{a,b}(\mathbb{H}^n)$. -/
theorem norm_quatHarmonicProjectionKernel_le (n a b : ℕ) [NeZero n]
    (ζ η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    ‖quatHarmonicProjectionKernel n a b ζ η‖ ≤
      Module.finrank ℂ (quatHarmonicPolySubmodule n a b) := by
  rw [quatHarmonicProjectionKernel_def, RCLike.star_def, RingHomIsometric.norm_map]
  refine (norm_quatPolyEval_le_sqrt_finrank_mul_norm_toLp n a b _ η).trans_eq ?_
  have hnorm : ‖quatPolyToLp n (quatHarmonicZonalPoly n a b ζ).1‖ =
      Real.sqrt (Module.finrank ℂ (quatHarmonicPolySubmodule n a b)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_quatPolyToLp_zonalPoly]
    have hsq := quatHarmonicProjectionKernel_self n a b ζ
    rw [quatHarmonicProjectionKernel_def] at hsq
    exact congrArg Real.sqrt (by simpa using congrArg Complex.re hsq)
  rw [hnorm, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end CompletenessAndProjectionKernels

/-! ### 3. Spherical Laplace–Beltrami Eigenvalue and Non-Vacuity Witness -/

section SphericalLaplacianAndWitness

/-- Real dimension `4 * n = (4 * n - 1) + 1` of $\mathbb{H}^n$ when $n \ge 1$. -/
scoped instance instFactFinrankPiLpQuat (n : ℕ) [NeZero n] :
    Fact (Module.finrank ℝ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) = (4 * n - 1) + 1) :=
  ⟨by rw [sphere_finrank_piLp_quaternion]; have := NeZero.pos n; omega⟩

private lemma quatPolyEval_smul_real {n d : ℕ}
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P.IsHomogeneous d)
    (t : ℝ) (q : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :
    quatPolyEval P (t • q) = (t : ℂ) ^ d * quatPolyEval P q := by
  have hsmul : t • quatComplexCoord n q = (t : ℂ) • quatComplexCoord n q := by
    ext i; simp [Complex.real_smul]
  rw [quatPolyEval_def, quatPolyEval_def, map_smul, hsmul,
    hP.aeval_smul (t : ℂ) (quatComplexCoord n q), smul_eq_mul]

/-- Real part of $P \in \mathcal{H}_d(\mathbb{H}^n)$ has spherical Laplace–Beltrami eigenvalue
$-d(d + 4n - 2)$. -/
theorem laplaceBeltrami_quatPolyEval_re {n d : ℕ} [NeZero n]
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ harmonicQuatPolySubmodule n d)
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    Manifold.laplaceBeltrami (𝓡 (4 * n - 1))
      (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦ (quatPolyEval P η.1).re) ζ =
      -((d * (d + 4 * n - 2) : ℕ) : ℝ) * (quatPolyEval P ζ.1).re := by
  obtain ⟨hP_hom, hP_lap⟩ := mem_harmonicQuatPolySubmodule_iff.mp hP
  have hC : ContDiffAt ℝ 2 (fun q ↦ (quatPolyEval P q).re) ζ.1 :=
    (Complex.reCLM.contDiff.comp (contDiff_quatPolyEval P)).contDiffAt
  have hhom (t : ℝ) (_ : 0 < t) :
      (quatPolyEval P (t • ζ.1)).re = t ^ d * (quatPolyEval P ζ.1).re := by
    rw [quatPolyEval_smul_real hP_hom t ζ.1, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hΔ : Δ (fun q ↦ (quatPolyEval P q).re) ζ.1 = 0 := by
    have h1 := ((contDiff_quatPolyEval (k := 2) P).contDiffAt (x := ζ.1)).laplacian_CLM_comp_left
      (l := Complex.reCLM)
    change Δ (fun q ↦ (quatPolyEval P q).re) ζ.1 = (Δ (quatPolyEval P) ζ.1).re at h1
    rw [h1, laplacian_quatPolyEval, hP_lap, quatPolyEval_zero, Complex.zero_re]
  have hres := laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero
    (n := 4 * n - 1) hC hhom hΔ
  change Manifold.laplaceBeltrami (𝓡 (4 * n - 1))
    (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦ (quatPolyEval P η.1).re) ζ =
    -((d : ℝ) * ((d : ℝ) + (4 * n - 1 : ℕ) - 1)) * (quatPolyEval P ζ.1).re at hres
  rw [hres]; congr 1
  have hn : 1 ≤ n := NeZero.pos n
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : d + 4 * n - 2 = d + (4 * n - 1) - 1 := by omega
    rw [this]; push_cast [show 1 ≤ d + (4 * n - 1) by omega]; ring

/-- Imaginary part of $P \in \mathcal{H}_d(\mathbb{H}^n)$ has spherical Laplace–Beltrami
eigenvalue $-d(d + 4n - 2)$. -/
theorem laplaceBeltrami_quatPolyEval_im {n d : ℕ} [NeZero n]
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ harmonicQuatPolySubmodule n d)
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    Manifold.laplaceBeltrami (𝓡 (4 * n - 1))
      (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦ (quatPolyEval P η.1).im) ζ =
      -((d * (d + 4 * n - 2) : ℕ) : ℝ) * (quatPolyEval P ζ.1).im := by
  obtain ⟨hP_hom, hP_lap⟩ := mem_harmonicQuatPolySubmodule_iff.mp hP
  have hC : ContDiffAt ℝ 2 (fun q ↦ (quatPolyEval P q).im) ζ.1 :=
    (Complex.imCLM.contDiff.comp (contDiff_quatPolyEval P)).contDiffAt
  have hhom (t : ℝ) (_ : 0 < t) :
      (quatPolyEval P (t • ζ.1)).im = t ^ d * (quatPolyEval P ζ.1).im := by
    rw [quatPolyEval_smul_real hP_hom t ζ.1, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hΔ : Δ (fun q ↦ (quatPolyEval P q).im) ζ.1 = 0 := by
    have h1 := ((contDiff_quatPolyEval (k := 2) P).contDiffAt (x := ζ.1)).laplacian_CLM_comp_left
      (l := Complex.imCLM)
    change Δ (fun q ↦ (quatPolyEval P q).im) ζ.1 = (Δ (quatPolyEval P) ζ.1).im at h1
    rw [h1, laplacian_quatPolyEval, hP_lap, quatPolyEval_zero, Complex.zero_im]
  have hres := laplaceBeltrami_comp_coe_sphere_of_homogeneous_of_laplacian_eq_zero
    (n := 4 * n - 1) hC hhom hΔ
  change Manifold.laplaceBeltrami (𝓡 (4 * n - 1))
    (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦ (quatPolyEval P η.1).im) ζ =
    -((d : ℝ) * ((d : ℝ) + (4 * n - 1 : ℕ) - 1)) * (quatPolyEval P ζ.1).im at hres
  rw [hres]; congr 1
  have hn : 1 ≤ n := NeZero.pos n
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : d + 4 * n - 2 = d + (4 * n - 1) - 1 := by omega
    rw [this]; push_cast [show 1 ≤ d + (4 * n - 1) by omega]; ring

/-- Complex spherical Laplace–Beltrami eigenvalue identity for $P \in \mathcal{H}_d(\mathbb{H}^n)$:
$(\Delta_{S^{4n-1}} \mathrm{Re} P) + i(\Delta_{S^{4n-1}} \mathrm{Im} P) =
-d(d + 4n - 2) P$. -/
theorem laplaceBeltrami_quatPolyEval_complex {n d : ℕ} [NeZero n]
    {P : MvPolynomial ((Fin n ⊕ Fin n) × Fin 2) ℂ} (hP : P ∈ harmonicQuatPolySubmodule n d)
    (ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1) :
    (Manifold.laplaceBeltrami (𝓡 (4 * n - 1))
      (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        (quatPolyEval P η.1).re) ζ : ℂ) + Complex.I *
    (Manifold.laplaceBeltrami (𝓡 (4 * n - 1))
      (fun η : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 ↦
        (quatPolyEval P η.1).im) ζ : ℂ) =
      -((d * (d + 4 * n - 2) : ℕ) : ℂ) * quatPolyEval P ζ.1 := by
  rw [laplaceBeltrami_quatPolyEval_re hP ζ, laplaceBeltrami_quatPolyEval_im hP ζ]
  conv_rhs => rw [← Complex.re_add_im (quatPolyEval P ζ.1)]
  push_cast; ring

/-- Real dimension `4 * n = (4 * n - 1) + 1` of `EuclideanSpace ℝ (Fin 4 × Fin n)` (`n ≥ 1`). -/
scoped instance instFactFinrankEuclideanProd (n : ℕ) [NeZero n] :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4 × Fin n)) = (4 * n - 1) + 1) :=
  ⟨by rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := NeZero.pos n; omega⟩

/-- Intertwining of the spherical Laplace–Beltrami operator under `vecToRealIsometry n`. -/
theorem laplaceBeltrami_comp_vecToRealIsometry_symm {n : ℕ} [NeZero n]
    {f : Metric.sphere (0 : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) 1 → ℝ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1}
    (hf : ContMDiffAt (𝓡 (4 * n - 1)) 𝓘(ℝ) 2 f
      ⟨(vecToRealIsometry n).symm u.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp u.2⟩) :
    Manifold.laplaceBeltrami (𝓡 (4 * n - 1))
      (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1 ↦
        f ⟨(vecToRealIsometry n).symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
          exact mem_sphere_zero_iff_norm.mp v.2⟩) u =
      Manifold.laplaceBeltrami (𝓡 (4 * n - 1)) f
        ⟨(vecToRealIsometry n).symm u.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
          exact mem_sphere_zero_iff_norm.mp u.2⟩ := by
  let Φ := (vecToRealIsometry n).symm.unitSphereRiemannianIsometry
    (n := 4 * n - 1) (k := 4 * n - 1)
  have hΦ_pt (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4 × Fin n)) 1) :
      Φ v = ⟨(vecToRealIsometry n).symm v.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp v.2⟩ :=
    Subtype.ext (LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply _ v)
  have hf' : ContMDiffAt (𝓡 (4 * n - 1)) 𝓘(ℝ) 2 f (Φ u) := by rwa [hΦ_pt u]
  simpa only [Function.comp_def, hΦ_pt] using Φ.laplaceBeltrami_comp hf'


/-- Concrete non-vacuity witness for `quatHarmonicProjectionKernel` on $S^7 \subset \mathbb{H}^2$
at $(n, a, b) = (2, 1, 1)$: there exists $\zeta \in S^7$ with strictly positive diagonal kernel
$K_{1,1}(\zeta, \zeta) = \dim_{\mathbb{C}} \mathcal{H}_{1,1}(\mathbb{H}^2) > 0$. -/
private theorem quatHarmonicProjectionKernel_two_one_one_witness :
    ∃ ζ : Metric.sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ]) 1,
      quatHarmonicProjectionKernel 2 1 1 ζ ζ =
        (Module.finrank ℂ (quatHarmonicPolySubmodule 2 1 1) : ℂ) ∧
      0 < (quatHarmonicProjectionKernel 2 1 1 ζ ζ).re := by
  let e₀ : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ] := WithLp.toLp 2 ![1, 0]
  have he₀ : e₀ ∈ Metric.sphere (0 : PiLp 2 fun _ : Fin 2 ↦ ℍ[ℝ]) 1 := by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
    simp [e₀, Fin.sum_univ_two]
  refine ⟨⟨e₀, he₀⟩, quatHarmonicProjectionKernel_self 2 1 1 ⟨e₀, he₀⟩, ?_⟩
  rw [quatHarmonicProjectionKernel_self]
  have := nontrivial_quatHarmonicPolySubmodule (n := 2) (a := 1) (b := 1) le_rfl (Or.inl le_rfl)
  exact_mod_cast Module.finrank_pos (R := ℂ) (M := quatHarmonicPolySubmodule 2 1 1)

end SphericalLaplacianAndWitness

end PaperLib.Quaternion
