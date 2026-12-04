module

public import PaperLib.Geometry.Contact.HopfLift
public import PaperLib.Geometry.Contact.LegendrianSphere
public import PaperLib.Geometry.Contact.LegendrianSphereCurvature
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Symplectic.LagrangianAngle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Special Legendrian and Minimal Legendrian Submanifolds in Odd Spheres

Calibration geometry for Legendrian submanifolds of the unit sphere
`S²ⁿ⁺¹ ⊂ EuclideanSpace ℂ (Fin (n + 1))` equipped with its standard Sasakian contact structure and
the induced holomorphic volume form `Ω(p; v₁, …, vₙ) = (dz₀ ∧ ⋯ ∧ dzₙ)(p, dι_p v₁, …, dι_p vₙ)`.

## Main declarations

- `SpecialLegendrian.sphereConeFrame`, `SpecialLegendrian.sphereHolomorphicVolume`:
  the cone frame and holomorphic `(n + 1, 0)`-volume evaluation along `S²ⁿ⁺¹`, with multilinearity,
  alternation, permutation/basis-change, and `SU(n + 1)` invariance via
  `SpecialLegendrian.specialUnitarySphereIsometry`.
- `SpecialLegendrian.orthonormal_complex_sphereConeFrame_of_legendrian`,
  `SpecialLegendrian.norm_sphereHolomorphicVolume_eq_one_of_legendrian`:
  every real orthonormal tangent frame along a Legendrian isometric immersion lifts to a
  `ℂ`-orthonormal cone frame in `ℂⁿ⁺¹`, so `‖Ω(f x; df_x b)‖ = 1`.
- `SpecialLegendrian.IsMinimalLegendrianImmersion`,
  `SpecialLegendrian.IsMinimalLegendrianEmbedding`,
  `SpecialLegendrian.IsSpecialLegendrianImmersion`,
  `SpecialLegendrian.IsSpecialLegendrianEmbedding`:
  minimal and phase-calibrated special Legendrian immersions/embeddings in `S²ⁿ⁺¹`, equivalence of
  phase `θ = 0` with `TauCeti.IsSpecialLagrangianBasis`, and Harvey–Lawson minimality
  (`SpecialLegendrian.IsSpecialLegendrianImmersion.isMinimalLegendrianImmersion`).
- `SpecialLegendrian.IsMinimalLagrangianImmersion`,
  `SpecialLegendrian.IsMinimalLegendrianImmersion.proj_isMinimalLagrangianImmersion`,
  `SpecialLegendrian.isMinimalLegendrianImmersion_of_horizontalLift`:
  correspondence between minimal Legendrian immersions in `S²ⁿ⁺¹` and minimal Lagrangian immersions
  in `ℂPⁿ(4)` under the Hopf Riemannian submersion `TauCeti.ComplexProjectiveSpace.mk`.
- `SpecialLegendrian.stdComplexRealSphereInclusion`,
  `SpecialLegendrian.isSpecialLegendrianEmbedding_stdComplexRealSphereInclusion`,
  `SpecialLegendrian.isMinimalLegendrianEmbedding_stdComplexRealSphereInclusion`:
  canonical totally geodesic special Legendrian sphere embedding `Sⁿ ↪ S²ⁿ⁺¹` (including `S² ↪ S⁵`).
-/

public section

noncomputable section

open Bundle ComplexConjugate Function Manifold Metric Module Set TauCeti
open PaperLib.Geometry.MinimalSurface
  TauCeti.ComplexProjectiveSpace TauCeti.Manifold Topology
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix TauCeti TauCeti.ComplexManifold
  Topology

namespace SpecialLegendrian

/-! ### 1. Sphere Cone Frame and Holomorphic Volume Form -/

/-- The lifted cone frame `(p, dι_p(v₀), …, dι_p(vₙ₋₁))` in `ℂⁿ⁺¹` associated to a point
`p ∈ S²ⁿ⁺¹` and an `n`-tuple of tangent vectors `v : Fin n → T_p S²ⁿ⁺¹`. -/
def sphereConeFrame (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) :
    Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
  Fin.cons (p : EuclideanSpace ℂ (Fin (n + 1)))
    (fun i ↦ mvfderiv (𝓡 (2 * n + 1))
      (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
        EuclideanSpace ℂ (Fin (n + 1))) p (v i))

/-- Unfolding formula for `sphereConeFrame`. -/
theorem sphereConeFrame_def (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphereConeFrame n p = fun v ↦
      Fin.cons (p : EuclideanSpace ℂ (Fin (n + 1)))
        (fun i ↦ mvfderiv (𝓡 (2 * n + 1))
          (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
            EuclideanSpace ℂ (Fin (n + 1))) p (v i)) := by
  rfl

/-- The `0`-th vector of `sphereConeFrame n p v` is the radial position vector `p`. -/
@[simp]
theorem sphereConeFrame_zero (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) :
    sphereConeFrame n p v 0 = (p : EuclideanSpace ℂ (Fin (n + 1))) := by
  rfl

/-- The `(i + 1)`-th vector of `sphereConeFrame n p v` is the ambient tangent vector `dι_p(v i)`. -/
@[simp]
theorem sphereConeFrame_succ (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) (i : Fin n) :
    sphereConeFrame n p v i.succ =
      mvfderiv (𝓡 (2 * n + 1))
        (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1))) p (v i) := by
  rfl

/-- The ambient holomorphic `(n + 1, 0)`-volume form contracted with the radial position vector on
`S²ⁿ⁺¹ ⊂ EuclideanSpace ℂ (Fin (n + 1))`, evaluated on `n` tangent vectors at `p`. -/
def sphereHolomorphicVolume (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) : ℂ :=
  TauCeti.stdHolomorphicVolumeForm (n + 1) (sphereConeFrame n p v)

/-- Unfolding formula for `sphereHolomorphicVolume`. -/
theorem sphereHolomorphicVolume_def (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphereHolomorphicVolume n p = fun v ↦
      TauCeti.stdHolomorphicVolumeForm (n + 1)
        (Fin.cons (p : EuclideanSpace ℂ (Fin (n + 1)))
          (fun i ↦ mvfderiv (𝓡 (2 * n + 1))
            (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
              EuclideanSpace ℂ (Fin (n + 1))) p (v i))) := by
  rfl

/-- Pointwise evaluation formula for `sphereHolomorphicVolume`. -/
@[simp]
theorem sphereHolomorphicVolume_apply (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) :
    sphereHolomorphicVolume n p v =
      TauCeti.stdHolomorphicVolumeForm (n + 1) (sphereConeFrame n p v) := by
  rfl

private theorem sphereConeFrame_update (n : ℕ) (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) (i : Fin n) (w : TangentSpace (𝓡 (2 * n + 1)) p) :
    sphereConeFrame n p (Function.update v i w) =
      Function.update (sphereConeFrame n p v) i.succ
        (mvfderiv (𝓡 (2 * n + 1))
          (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
            EuclideanSpace ℂ (Fin (n + 1))) p w) := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [sphereConeFrame_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, sphereConeFrame_zero]
  · by_cases h : j = i
    · subst h
      rw [sphereConeFrame_succ, Function.update_self, Function.update_self]
    · rw [sphereConeFrame_succ, Function.update_of_ne h,
        Function.update_of_ne (fun hs : j.succ = i.succ ↦ h (Fin.succ_injective _ hs)),
        sphereConeFrame_succ]

/-- Additivity of `sphereHolomorphicVolume` in each tangent slot. -/
theorem sphereHolomorphicVolume_update_add (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) (i : Fin n)
    (w₁ w₂ : TangentSpace (𝓡 (2 * n + 1)) p) :
    sphereHolomorphicVolume n p (Function.update v i (w₁ + w₂)) =
      sphereHolomorphicVolume n p (Function.update v i w₁) +
        sphereHolomorphicVolume n p (Function.update v i w₂) := by
  classical
  simp only [sphereHolomorphicVolume_apply, TauCeti.stdHolomorphicVolumeForm_eq_basisFun_det,
    sphereConeFrame_update, map_add]
  exact ((EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.det).map_update_add _ i.succ _ _

/-- Real homogeneity of `sphereHolomorphicVolume` in each tangent slot. -/
theorem sphereHolomorphicVolume_update_smul (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) (i : Fin n) (r : ℝ)
    (w : TangentSpace (𝓡 (2 * n + 1)) p) :
    sphereHolomorphicVolume n p (Function.update v i (r • w)) =
      (r : ℂ) * sphereHolomorphicVolume n p (Function.update v i w) := by
  classical
  simp only [sphereHolomorphicVolume_apply, TauCeti.stdHolomorphicVolumeForm_eq_basisFun_det,
    sphereConeFrame_update, map_smul]
  rw [← Complex.coe_smul]
  exact ((EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.det).map_update_smul _ i.succ (r : ℂ) _

/-- Alternating vanishing of `sphereHolomorphicVolume` when two tangent arguments coincide. -/
theorem sphereHolomorphicVolume_eq_zero_of_eq (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) {i j : Fin n} (hij : i ≠ j)
    (hv : v i = v j) :
    sphereHolomorphicVolume n p v = 0 := by
  rw [sphereHolomorphicVolume_apply, TauCeti.stdHolomorphicVolumeForm_eq_basisFun_det]
  refine ((EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.det).map_eq_zero_of_eq _
    (i := i.succ) (j := j.succ) ?_ (fun h ↦ hij (Fin.succ_injective _ h))
  rw [sphereConeFrame_succ, sphereConeFrame_succ, hv]

/-- Change-of-basis formula for `sphereHolomorphicVolume` under an `n × n` real linear combination
`w j = ∑ i, M i j • v i`. -/
theorem sphereHolomorphicVolume_linear_comb (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) (M : Matrix (Fin n) (Fin n) ℝ) :
    sphereHolomorphicVolume n p (fun j ↦ ∑ i, M i j • v i) =
      ((Matrix.det M : ℝ) : ℂ) * sphereHolomorphicVolume n p v := by
  let B : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (M.map Complex.ofRealHom)
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    (finSumFinEquiv : Fin 1 ⊕ Fin n ≃ Fin (1 + n)).trans (finCongr (Nat.add_comm 1 n))
  let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := B.reindex e e
  have he0 : e.symm 0 = Sum.inl 0 := by
    apply e.symm_apply_eq.mpr
    ext
    rfl
  have he_succ (k : Fin n) : e.symm k.succ = Sum.inr k := by
    apply e.symm_apply_eq.mpr
    ext
    simp [e]
  have hdetB' : B'.det = ((Matrix.det M : ℝ) : ℂ) := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact (RingHom.map_det Complex.ofRealHom M).symm
  have hmul : (Matrix.of fun r c ↦ sphereConeFrame n p (fun j ↦ ∑ i, M i j • v i) c r) =
      (Matrix.of fun r c ↦ sphereConeFrame n p v c r) * B' := by
    ext r c
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) c
    · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · have hB00 : B' 0 0 = 1 := by
          simp only [B', B, Matrix.reindex_apply, Matrix.submatrix_apply, he0,
            Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
        simp [hB00]
      · intro k _ hk
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
        have hBi0 : B' i.succ 0 = 0 := by
          simp only [B', B, Matrix.reindex_apply, Matrix.submatrix_apply, he_succ, he0,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        simp [hBi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fin.sum_univ_succ]
      have hB0j : B' 0 j.succ = 0 := by
        simp only [B', B, Matrix.reindex_apply, Matrix.submatrix_apply, he0, he_succ,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hB0j, mul_zero, zero_add]
      let projCLM (s : Fin (n + 1)) : EuclideanSpace ℂ (Fin (n + 1)) →L[ℝ] ℂ :=
        (EuclideanSpace.proj (𝕜 := ℂ) s).restrictScalars ℝ
      have hLHS : (Matrix.of fun s d ↦ sphereConeFrame n p (fun j ↦ ∑ i, M i j • v i) d s) r
          j.succ = ∑ i, (M i j : ℂ) * (sphereConeFrame n p v i.succ r) := by
        rw [Matrix.of_apply, sphereConeFrame_succ, map_sum]
        simp_rw [map_smul]
        change (projCLM r) (∑ i, M i j • mvfderiv (𝓡 (2 * n + 1))
          (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
            EuclideanSpace ℂ (Fin (n + 1))) p (v i)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        exact Complex.real_smul
      rw [hLHS]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hBij : B' i.succ j.succ = (M i j : ℂ) := by
        simp only [B', B, Matrix.reindex_apply, Matrix.submatrix_apply, he_succ,
          Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Complex.ofRealHom_eq_coe]
      rw [Matrix.of_apply, hBij, mul_comm]
  rw [sphereHolomorphicVolume_apply, sphereHolomorphicVolume_apply,
    TauCeti.stdHolomorphicVolumeForm_def, TauCeti.stdHolomorphicVolumeForm_def, hmul,
    Matrix.det_mul, hdetB', mul_comm]

/-- Permutation equivariance of `sphereHolomorphicVolume` under `Equiv.Perm (Fin n)`. -/
theorem sphereHolomorphicVolume_comp_perm (n : ℕ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) (σ : Equiv.Perm (Fin n)) :
    sphereHolomorphicVolume n p (v ∘ σ) =
      (Equiv.Perm.sign σ : ℂ) * sphereHolomorphicVolume n p v := by
  let P : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id σ
  have hcomp : v ∘ σ = fun j ↦ ∑ i, P i j • v i := by
    funext j
    rw [Finset.sum_eq_single (σ j)]
    · simp [P, Matrix.submatrix_apply, Matrix.one_apply]
    · intro i _ hi; simp [P, Matrix.submatrix_apply, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdetP : Matrix.det P = (Equiv.Perm.sign σ : ℝ) := by
    rw [show P = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id σ from rfl, ← Matrix.det_transpose,
      Matrix.transpose_submatrix, Matrix.transpose_one, Matrix.det_permute, Matrix.det_one,
      mul_one]
  rw [hcomp, sphereHolomorphicVolume_linear_comb, hdetP]
  simp

/-! ### 2. Special Unitary Action and Invariance -/

/-- Action of `U ∈ SU(n + 1)` on `EuclideanSpace ℂ (Fin (n + 1))` as an `ℝ`-linear isometry
equivalence. -/
def specialUnitaryToRealLinearIsometryEquiv (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) :
    EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
  let u := Matrix.UnitaryGroup.toLinearIsometryEquiv
    (⟨U.1, U.2.1⟩ : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
  { toFun := u
    invFun := u.symm
    map_add' := u.map_add
    map_smul' r v := by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, u.map_smul]
    left_inv := u.left_inv
    right_inv := u.right_inv
    norm_map' := u.norm_map }

/-- Unfolding formula for `specialUnitaryToRealLinearIsometryEquiv`. -/
theorem specialUnitaryToRealLinearIsometryEquiv_def (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) :
    ⇑(specialUnitaryToRealLinearIsometryEquiv n U) =
      fun v ↦ WithLp.toLp 2 (U.1.mulVec v.ofLp) := by
  ext v i
  exact congrArg (fun w : EuclideanSpace ℂ (Fin (n + 1)) ↦ w i)
    (Matrix.UnitaryGroup.toLinearIsometryEquiv_apply
      (⟨U.1, U.2.1⟩ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) v)

/-- Coordinate evaluation of `specialUnitaryToRealLinearIsometryEquiv`. -/
@[simp]
theorem specialUnitaryToRealLinearIsometryEquiv_apply (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    specialUnitaryToRealLinearIsometryEquiv n U v = WithLp.toLp 2 (U.1.mulVec v.ofLp) :=
  congrFun (specialUnitaryToRealLinearIsometryEquiv_def n U) v

/-- `specialUnitaryToRealLinearIsometryEquiv` commutes with multiplication by `i`. -/
theorem specialUnitaryToRealLinearIsometryEquiv_complexMulI (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    specialUnitaryToRealLinearIsometryEquiv n U (Complex.I • v) =
      Complex.I • specialUnitaryToRealLinearIsometryEquiv n U v := by
  change Matrix.UnitaryGroup.toLinearIsometryEquiv
      (⟨U.1, U.2.1⟩ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (Complex.I • v) =
    Complex.I • Matrix.UnitaryGroup.toLinearIsometryEquiv
      (⟨U.1, U.2.1⟩ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) v
  exact map_smul _ Complex.I v

/-- Induced Riemannian isometry of `S²ⁿ⁺¹` for each `U ∈ SU(n + 1)`. -/
def specialUnitarySphereIsometry (n : ℕ) (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) :
    TauCeti.RiemannianIsometry (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
      (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  (specialUnitaryToRealLinearIsometryEquiv n U).unitSphereRiemannianIsometry

/-- Unfolding formula for `specialUnitarySphereIsometry`. -/
theorem specialUnitarySphereIsometry_def (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) :
    specialUnitarySphereIsometry n U =
      (specialUnitaryToRealLinearIsometryEquiv n U).unitSphereRiemannianIsometry := by
  rfl

/-- Ambient action of `specialUnitarySphereIsometry`. -/
@[simp]
theorem coe_specialUnitarySphereIsometry_apply (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ((specialUnitarySphereIsometry n U p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
      EuclideanSpace ℂ (Fin (n + 1))) =
      WithLp.toLp 2 (U.1.mulVec (p : EuclideanSpace ℂ (Fin (n + 1))).ofLp) := by
  rw [specialUnitarySphereIsometry_def, LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply,
    specialUnitaryToRealLinearIsometryEquiv_apply]

/-- Ambient differential of `specialUnitarySphereIsometry`. -/
theorem mvfderiv_coe_specialUnitarySphereIsometry (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (v : TangentSpace (𝓡 (2 * n + 1)) p) :
    mvfderiv (𝓡 (2 * n + 1))
        (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1)))
        (specialUnitarySphereIsometry n U p)
        (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (specialUnitarySphereIsometry n U) p v) =
      WithLp.toLp 2 (U.1.mulVec
        (mvfderiv (𝓡 (2 * n + 1))
          (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
            EuclideanSpace ℂ (Fin (n + 1))) p v).ofLp) := by
  let ι := (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
    EuclideanSpace ℂ (Fin (n + 1)))
  have haux : ∀ (f g : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1), f = g →
      mvfderiv (𝓡 (2 * n + 1)) ι (f p) (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) f p v) =
      mvfderiv (𝓡 (2 * n + 1)) ι (g p) (mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) g p v) := by
    rintro f g rfl; rfl
  rw [specialUnitarySphereIsometry_def,
    haux _ _ (specialUnitaryToRealLinearIsometryEquiv n U).coe_unitSphereRiemannianIsometry,
    LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv (n := 2 * n + 1) (k := 2 * n + 1),
    specialUnitaryToRealLinearIsometryEquiv_apply]

/-- **`SU(n + 1)`-invariance of `sphereHolomorphicVolume`**: every `U ∈ SU(n + 1)` preserves the
holomorphic volume form along `S²ⁿ⁺¹`. -/
theorem sphereHolomorphicVolume_specialUnitarySphereIsometry (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ)
    (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (v : Fin n → TangentSpace (𝓡 (2 * n + 1)) p) :
    sphereHolomorphicVolume n (specialUnitarySphereIsometry n U p)
        (fun i ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
          (specialUnitarySphereIsometry n U) p (v i)) =
      sphereHolomorphicVolume n p v := by
  rw [sphereHolomorphicVolume_apply, sphereHolomorphicVolume_apply]
  have hframe : sphereConeFrame n (specialUnitarySphereIsometry n U p)
      (fun i ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
        (specialUnitarySphereIsometry n U) p (v i)) =
      fun j ↦ WithLp.toLp 2 (U.1.mulVec (sphereConeFrame n p v j).ofLp) := by
    funext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact coe_specialUnitarySphereIsometry_apply n U p
    · exact mvfderiv_coe_specialUnitarySphereIsometry n U p (v i)
  rw [hframe]
  exact TauCeti.stdHolomorphicVolumeForm_mulVec_of_det_eq_one U.2.2 _

/-- Every `U ∈ SU(n + 1)` is a strict contactomorphism of `complexSphereContactForm n`. -/
theorem mpullback_specialUnitarySphereIsometry_complexSphereContactForm (n : ℕ)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) :
    SmoothForm.mpullback (specialUnitarySphereIsometry n U)
        (specialUnitarySphereIsometry n U).contMDiff (complexSphereContactForm n) =
      complexSphereContactForm n := by
  ext p v
  rw [show v = ![v 0] by ext i; fin_cases i; rfl, SmoothForm.mpullback_apply,
    show (fun i ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
      (specialUnitarySphereIsometry n U) p (![v 0] i)) =
      ![mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (specialUnitarySphereIsometry n U) p (v 0)] by
      ext i; fin_cases i; rfl,
    complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
    SymplecticForm.sphereContactForm_apply, complexSphereLinearSymplecticForm_apply,
    complexSphereLinearSymplecticForm_apply, coe_specialUnitarySphereIsometry_apply,
    mvfderiv_coe_specialUnitarySphereIsometry,
    ← specialUnitaryToRealLinearIsometryEquiv_apply,
    ← specialUnitaryToRealLinearIsometryEquiv_apply,
    ← specialUnitaryToRealLinearIsometryEquiv_complexMulI,
    (specialUnitaryToRealLinearIsometryEquiv n U).inner_map_map]

/-! ### 3. Cone Frame Complex Orthonormality and Unit-Norm Theorem -/

private theorem symplecticForm_eq_of_apply {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ω₁ ω₂ : SymplecticForm F} (h : ∀ u v, ω₁ u v = ω₂ u v) : ω₁ = ω₂ := by
  cases ω₁ with | mk B₁ ha₁ hn₁ =>
  cases ω₂ with | mk B₂ ha₂ hn₂ =>
  have hB : B₁ = B₂ := by ext u v; exact h u v
  subst hB; rfl

private theorem complexSphereContactForm_eq_complexStructureSphereContactForm (n : ℕ) :
    complexSphereContactForm n =
      (complexStructureSymplecticForm (complexMulI n) (complexMulI_sq n)).sphereContactForm
        (2 * n + 1) := by
  rw [complexSphereContactForm_def]
  congr 1
  exact symplecticForm_eq_of_apply fun u v ↦ by
    rw [complexSphereLinearSymplecticForm_apply, complexStructureSymplecticForm_apply,
      complexMulI_apply]

private theorem real_inner_eq_re_complex_inner {n : ℕ} (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℝ u v = (⟪u, v⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.inner, mul_comm]

private theorem im_complex_inner_eq_real_inner_complexMulI {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    (⟪u, v⟫_ℂ).im = inner ℝ (Complex.I • u) v := by
  rw [real_inner_eq_re_complex_inner, inner_smul_left]
  simp

private theorem complex_inner_eq_zero_of_real_and_complexMulI {n : ℕ}
    {u v : EuclideanSpace ℂ (Fin (n + 1))}
    (hre : inner ℝ u v = 0) (him : inner ℝ (Complex.I • u) v = 0) :
    ⟪u, v⟫_ℂ = 0 := by
  apply Complex.ext
  · rwa [← real_inner_eq_re_complex_inner]
  · rwa [im_complex_inner_eq_real_inner_complexMulI]

section ConeFrameOrthonormality

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]

/-- **Complex orthonormality of the lifted cone frame**: along any Legendrian isometric immersion
`f : M → S²ⁿ⁺¹`, lifting any real orthonormal basis `b` of `T_x M` together with the position
vector `f x` yields a `ℂ`-orthonormal `(n + 1)`-frame in `ℂⁿ⁺¹`. -/
theorem orthonormal_complex_sphereConeFrame_of_legendrian [IsManifold I_M 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] {n : ℕ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hL : IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f)
    (x : M) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I_M x)) :
    Orthonormal ℂ (sphereConeFrame n (f x) (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) f x (b i))) := by
  have hL' : IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm (complexMulI n) (complexMulI_sq n)).sphereContactForm
        (2 * n + 1)).kerDistribution f := by
    rwa [← complexSphereContactForm_eq_complexStructureSphereContactForm]
  let dι := mvfderiv (𝓡 (2 * n + 1))
    (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)))
  have hhor_inner (u : TangentSpace I_M x) :
      inner ℝ (Complex.I • (f x : EuclideanSpace ℂ (Fin (n + 1))))
        (dι (f x) (mfderiv I_M (𝓡 (2 * n + 1)) f x u)) = 0 := by
    have hker : (complexSphereContactForm n).1 (f x) ![mfderiv I_M (𝓡 (2 * n + 1)) f x u] = 0 :=
      (SmoothForm.mem_kerDistribution).mp (hL.isHorizontalMap.mfderiv_mem x u)
    rw [complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
      complexSphereLinearSymplecticForm_apply] at hker
    linarith
  have him_tan (u v : TangentSpace I_M x) :
      inner ℝ (Complex.I • dι (f x) (mfderiv I_M (𝓡 (2 * n + 1)) f x u))
        (dι (f x) (mfderiv I_M (𝓡 (2 * n + 1)) f x v)) = 0 := by
    have h := inner_complexStructure_mfderiv_legendrian_eq_zero (n := n)
      (complexMulI n) (complexMulI_sq n) hL' x u v
    rwa [complexMulI_apply] at h
  rw [orthonormal_iff_ite]
  intro a c
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) c
  · simp only [sphereConeFrame_zero, ↓reduceIte]
    rw [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere]
    norm_num
  · simp only [sphereConeFrame_zero, sphereConeFrame_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
    exact complex_inner_eq_zero_of_real_and_complexMulI
      (inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (f x) _) (hhor_inner (b j))
  · simp only [sphereConeFrame_succ, sphereConeFrame_zero, Fin.succ_ne_zero, ↓reduceIte]
    rw [inner_eq_zero_symm]
    exact complex_inner_eq_zero_of_real_and_complexMulI
      (inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (f x) _) (hhor_inner (b i))
  · simp only [sphereConeFrame_succ]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      set v := dι (f x) (mfderiv I_M (𝓡 (2 * n + 1)) f x (b i))
      have hre : ‖v‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, ← inner_tangentSpace_sphere (n := 2 * n + 1),
          hiso.inner_mfderiv, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      have hnorm : ‖v‖ = 1 :=
        (sq_eq_one_iff.mp hre).resolve_right (by linarith [norm_nonneg v])
      rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
    · simp only [show i.succ ≠ j.succ from fun h ↦ hij (Fin.succ_injective _ h), ↓reduceIte]
      refine complex_inner_eq_zero_of_real_and_complexMulI ?_ (him_tan (b i) (b j))
      rw [← inner_tangentSpace_sphere (n := 2 * n + 1), hiso.inner_mfderiv, b.orthonormal.2 hij]

/-- **Fundamental unit-norm theorem**: along any Legendrian isometric immersion `f : M → S²ⁿ⁺¹`
and any orthonormal basis `b` of `T_x M`, `‖sphereHolomorphicVolume n (f x) (df_x b)‖ = 1`. -/
theorem norm_sphereHolomorphicVolume_eq_one_of_legendrian [IsManifold I_M 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] {n : ℕ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hL : IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f)
    (x : M) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I_M x)) :
    ‖sphereHolomorphicVolume n (f x) (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) f x (b i))‖ = 1 := by
  rw [sphereHolomorphicVolume_apply]
  exact TauCeti.norm_stdHolomorphicVolumeForm_of_orthonormal
    (orthonormal_complex_sphereConeFrame_of_legendrian I_M hL hiso x b)

end ConeFrameOrthonormality

/-! ### 4. Minimal and Special Legendrian Immersions and Embeddings -/

section MinimalLegendrian

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- A smooth immersion `f : M → S²ⁿ⁺¹` is a **minimal Legendrian immersion** if it is a
Legendrian isometric immersion with identically vanishing ambient mean curvature vector. -/
structure IsMinimalLegendrianImmersion {n : ℕ}
    (f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : Prop where
  isLegendrianImmersion :
    IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f
  isIsometricImmersion : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f
  meanCurvature_eq_zero : ∀ x : M, immersionMeanCurvature I_M (𝓡 (2 * n + 1)) f x = 0

/-- Characterization of `IsMinimalLegendrianImmersion`. -/
theorem isMinimalLegendrianImmersion_iff {n : ℕ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} :
    IsMinimalLegendrianImmersion I_M f ↔
      IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f ∧
      ∀ x : M, immersionMeanCurvature I_M (𝓡 (2 * n + 1)) f x = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A **minimal Legendrian embedding** is a minimal Legendrian immersion that is also a topological
embedding. -/
structure IsMinimalLegendrianEmbedding {n : ℕ}
    (f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : Prop
    extends IsMinimalLegendrianImmersion I_M f where
  isEmbedding : Topology.IsEmbedding f

/-- Characterization of `IsMinimalLegendrianEmbedding`. -/
theorem isMinimalLegendrianEmbedding_iff {n : ℕ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} :
    IsMinimalLegendrianEmbedding I_M f ↔
      IsMinimalLegendrianImmersion I_M f ∧ Topology.IsEmbedding f :=
  ⟨fun h ↦ ⟨h.toIsMinimalLegendrianImmersion, h.isEmbedding⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A minimal Legendrian embedding is in particular a Legendrian embedding. -/
theorem IsMinimalLegendrianEmbedding.isLegendrianEmbedding {n : ℕ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : IsMinimalLegendrianEmbedding I_M f) :
    IsLegendrianEmbedding I_M (complexSphereContactForm n).kerDistribution f :=
  ⟨hf.isLegendrianImmersion, hf.isEmbedding⟩

end MinimalLegendrian

section SpecialLegendrianDefs

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]

/-- A smooth immersion `f : M → S²ⁿ⁺¹` is a **special Legendrian immersion of phase `θ`** if it is
a Legendrian isometric immersion whose cone is calibrated with constant phase `θ`, meaning
`Im(e^{-iθ} Ω(f x; df_x b)) = 0` for every `x ∈ M` and every orthonormal basis `b` of `T_x M`. -/
structure IsSpecialLegendrianImmersion {n : ℕ} (θ : ℝ)
    (f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : Prop where
  isLegendrianImmersion :
    IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f
  isIsometricImmersion : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f
  calibrated :
    ∀ (x : M) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I_M x)),
      (Complex.exp (-(θ : ℂ) * Complex.I) *
        sphereHolomorphicVolume n (f x)
          (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) f x (b i))).im = 0

/-- Characterization of `IsSpecialLegendrianImmersion`. -/
theorem isSpecialLegendrianImmersion_iff {n : ℕ} {θ : ℝ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} :
    IsSpecialLegendrianImmersion I_M θ f ↔
      IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f ∧
      ∀ (x : M) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I_M x)),
        (Complex.exp (-(θ : ℂ) * Complex.I) *
          sphereHolomorphicVolume n (f x)
            (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) f x (b i))).im = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A **special Legendrian embedding of phase `θ`** is a special Legendrian immersion of phase `θ`
that is also a topological embedding. -/
structure IsSpecialLegendrianEmbedding {n : ℕ} (θ : ℝ)
    (f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : Prop
    extends IsSpecialLegendrianImmersion I_M θ f where
  isEmbedding : Topology.IsEmbedding f

/-- Characterization of `IsSpecialLegendrianEmbedding`. -/
theorem isSpecialLegendrianEmbedding_iff {n : ℕ} {θ : ℝ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} :
    IsSpecialLegendrianEmbedding I_M θ f ↔
      IsSpecialLegendrianImmersion I_M θ f ∧ Topology.IsEmbedding f :=
  ⟨fun h ↦ ⟨h.toIsSpecialLegendrianImmersion, h.isEmbedding⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A special Legendrian embedding is in particular a Legendrian embedding. -/
theorem IsSpecialLegendrianEmbedding.isLegendrianEmbedding {n : ℕ} {θ : ℝ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : IsSpecialLegendrianEmbedding I_M θ f) :
    IsLegendrianEmbedding I_M (complexSphereContactForm n).kerDistribution f :=
  ⟨hf.isLegendrianImmersion, hf.isEmbedding⟩

/-- Phase `0` special Legendrian immersions are characterized by the cone frame being a
`TauCeti.IsSpecialLagrangianBasis` at every point and for every orthonormal tangent basis. -/
theorem isSpecialLegendrianImmersion_zero_iff_isSpecialLagrangianBasis [IsManifold I_M 2 M]
    {n : ℕ} {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} :
    IsSpecialLegendrianImmersion I_M 0 f ↔
      IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f ∧
      ∀ (x : M) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I_M x)),
        TauCeti.IsSpecialLagrangianBasis
          (sphereConeFrame n (f x) (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) f x (b i))) := by
  rw [isSpecialLegendrianImmersion_iff]
  constructor
  · rintro ⟨hL, hiso, hcal⟩
    refine ⟨hL, hiso, fun x b ↦ TauCeti.isSpecialLagrangianBasis_iff.mpr
      ⟨orthonormal_complex_sphereConeFrame_of_legendrian I_M hL hiso x b, ?_⟩⟩
    simpa [sphereHolomorphicVolume_apply] using hcal x b
  · rintro ⟨hL, hiso, hsl⟩
    refine ⟨hL, hiso, fun x b ↦ ?_⟩
    simpa [sphereHolomorphicVolume_apply] using
      (TauCeti.isSpecialLagrangianBasis_iff.mp (hsl x b)).2

/-- Special Legendrian calibration is `π`-periodic in the phase angle `θ`. -/
theorem isSpecialLegendrianImmersion_add_pi {n : ℕ} (θ : ℝ)
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1} :
    IsSpecialLegendrianImmersion I_M (θ + Real.pi) f ↔ IsSpecialLegendrianImmersion I_M θ f := by
  have hexp : Complex.exp (-((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, neg_add, add_mul, Complex.exp_add, neg_mul (Real.pi : ℂ),
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  simp only [isSpecialLegendrianImmersion_iff]
  simp_rw [hexp, neg_mul, Complex.neg_im, neg_eq_zero]

/-- **Basis independence of special Legendrian calibration**: checking the calibration condition
on a single orthonormal basis of `T_x M` at each `x ∈ M` suffices for all orthonormal bases. -/
theorem isSpecialLegendrianImmersion_of_exists_orthonormalBasis {n : ℕ} {θ : ℝ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hL : IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f)
    (hcal : ∀ x : M, ∃ b : OrthonormalBasis (Fin n) ℝ (TangentSpace I_M x),
      (Complex.exp (-(θ : ℂ) * Complex.I) *
        sphereHolomorphicVolume n (f x)
          (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) f x (b i))).im = 0) :
    IsSpecialLegendrianImmersion I_M θ f := by
  refine ⟨hL, hiso, fun x b₂ ↦ ?_⟩
  obtain ⟨b₁, hb₁⟩ := hcal x
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ inner ℝ (b₁ i) (b₂ j)
  have hrep : (fun j ↦ mfderiv I_M (𝓡 (2 * n + 1)) f x (b₂ j)) =
      fun j ↦ ∑ i, M i j • mfderiv I_M (𝓡 (2 * n + 1)) f x (b₁ i) := by
    funext j
    have hbj : b₂ j = ∑ i, M i j • b₁ i := by simpa [M] using (b₁.sum_repr' (b₂ j)).symm
    conv_lhs => rw [hbj, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  rw [hrep, sphereHolomorphicVolume_linear_comb, ← mul_assoc,
    mul_comm (Complex.exp (-(θ : ℂ) * Complex.I)) ((Matrix.det M : ℝ) : ℂ), mul_assoc,
    Complex.im_ofReal_mul, hb₁, mul_zero]

/-- **`SU(n + 1)`-invariance of special Legendrian immersions**: post-composing with
`specialUnitarySphereIsometry n U` preserves `IsSpecialLegendrianImmersion I_M θ`. -/
theorem IsSpecialLegendrianImmersion.comp_specialUnitarySphereIsometry {n : ℕ} {θ : ℝ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : IsSpecialLegendrianImmersion I_M θ f)
    (U : Matrix.specialUnitaryGroup (Fin (n + 1)) ℂ) :
    IsSpecialLegendrianImmersion I_M θ (specialUnitarySphereIsometry n U ∘ f) := by
  let Φ := specialUnitarySphereIsometry n U
  have hΦ_ker : ∀ p (v : TangentSpace (𝓡 (2 * n + 1)) p),
      v ∈ (complexSphereContactForm n).kerDistribution p ↔
      mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ p v ∈
        (complexSphereContactForm n).kerDistribution (Φ p) := by
    intro p v
    have hpb := mpullback_specialUnitarySphereIsometry_complexSphereContactForm n U
    have hev : (complexSphereContactForm n).1 (Φ p)
        ![mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ p v] =
        (complexSphereContactForm n).1 p ![v] := by
      have h1 := congrArg (fun α ↦ α.1 p ![v]) hpb
      rw [SmoothForm.mpullback_apply] at h1
      have hvec : (fun i : Fin 1 ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ p (![v] i)) =
          ![mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ p v] := by
        ext i; fin_cases i; rfl
      rwa [hvec] at h1
    rw [SmoothForm.mem_kerDistribution, SmoothForm.mem_kerDistribution, hev]
  have hL : IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution (Φ ∘ f) :=
    (isLegendrianImmersion_diffeomorph_comp_iff Φ.toDiffeomorph
      ((isContactForm_complexSphereContactForm n).isContactDistribution_kerDistribution (n := 1))
      ((isContactForm_complexSphereContactForm n).isContactDistribution_kerDistribution (n := 1))
      hΦ_ker).mpr hf.isLegendrianImmersion
  have hΦ_diff (p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
      MDifferentiableAt (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ p :=
    (Φ.contMDiff p).mdifferentiableAt (by simp)
  have hf_diff (x : M) : MDifferentiableAt I_M (𝓡 (2 * n + 1)) f x :=
    (hf.isIsometricImmersion.contMDiff x).mdifferentiableAt (by simp)
  have hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ (Φ ∘ f) := by
    rw [isIsometricImmersion_iff]
    refine ⟨hL.isImmersion, fun x u v ↦ ?_⟩
    rw [mfderiv_comp_apply x (hΦ_diff (f x)) (hf_diff x),
      mfderiv_comp_apply x (hΦ_diff (f x)) (hf_diff x),
      Φ.inner_mfderiv, hf.isIsometricImmersion.inner_mfderiv]
  refine ⟨hL, hiso, fun x b ↦ ?_⟩
  have hcomp : (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) (Φ ∘ f) x (b i)) =
      fun i ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) Φ (f x)
        (mfderiv I_M (𝓡 (2 * n + 1)) f x (b i)) :=
    funext fun i ↦ mfderiv_comp_apply x (hΦ_diff (f x)) (hf_diff x) (b i)
  rw [Function.comp_apply, hcomp, sphereHolomorphicVolume_specialUnitarySphereIsometry]
  exact hf.calibrated x b

end SpecialLegendrianDefs

/-! ### 5. Harvey–Lawson Minimality of Special Legendrian Immersions -/

section HarveyLawsonMinimality

private theorem mvfderiv_mul_complex {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
    {g h : N → ℂ} {x : N} (hg : MDifferentiableAt I_N 𝓘(ℝ, ℂ) g x)
    (hh : MDifferentiableAt I_N 𝓘(ℝ, ℂ) h x) (u : TangentSpace I_N x) :
    mvfderiv I_N (fun y ↦ g y * h y) x u =
      g x * mvfderiv I_N h x u + mvfderiv I_N g x u * h x := by
  have hbil := isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℂ)
  have hgh := hg.prodMk_space hh
  have hprod : mvfderiv I_N (fun y ↦ (g y, h y)) x u =
      (mvfderiv I_N g x u, mvfderiv I_N h x u) :=
    Prod.ext ((ContinuousLinearMap.fst ℝ ℂ ℂ).mvfderiv_comp_apply hgh u).symm
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).mvfderiv_comp_apply hgh u).symm
  have h1 := congrArg (fun L : TangentSpace I_N x →L[ℝ] ℂ ↦ L u)
    ((hbil.hasFDerivAt (g x, h x)).hasMFDerivAt.comp x hgh.hasMFDerivAt).mfderiv
  change mvfderiv I_N (fun y ↦ g y * h y) x u =
    hbil.deriv (g x, h x) (mvfderiv I_N (fun y ↦ (g y, h y)) x u) at h1
  rw [h1, hprod]
  simp

private theorem mdifferentiableAt_finset_prod_complex {E_N : Type*} [NormedAddCommGroup E_N]
    [NormedSpace ℝ E_N] {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] {ι : Type*} (s : Finset ι)
    (f : ι → N → ℂ) {x : N} (hf : ∀ i ∈ s, MDifferentiableAt I_N 𝓘(ℝ, ℂ) (f i) x) :
    MDifferentiableAt I_N 𝓘(ℝ, ℂ) (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiableAt_const (I := I_N) (I' := 𝓘(ℝ, ℂ)) (c := (1 : ℂ))
  | @insert a t ha ih =>
    have hfun : (fun y ↦ ∏ i ∈ insert a t, f i y) = fun y ↦ f a y * ∏ i ∈ t, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private theorem mvfderiv_finset_prod_complex {E_N : Type*} [NormedAddCommGroup E_N]
    [NormedSpace ℝ E_N] {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → N → ℂ) {x : N}
    (hf : ∀ i ∈ s, MDifferentiableAt I_N 𝓘(ℝ, ℂ) (f i) x) (u : TangentSpace I_N x) :
    mvfderiv I_N (fun y ↦ ∏ i ∈ s, f i y) x u =
      ∑ i ∈ s, mvfderiv I_N (f i) x u * ∏ j ∈ s.erase i, f j x := by
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert a t ha ih =>
    have hft : ∀ i ∈ t, MDifferentiableAt I_N 𝓘(ℝ, ℂ) (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∏ i ∈ insert a t, f i y) = fun y ↦ f a y * ∏ i ∈ t, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfun, mvfderiv_mul_complex (hf a (Finset.mem_insert_self a t))
      (mdifferentiableAt_finset_prod_complex t f hft), ih hft, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : a ∉ t.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert hia]; ring

private theorem mvfderiv_finset_sum_complex {E_N : Type*} [NormedAddCommGroup E_N]
    [NormedSpace ℝ E_N] {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]
    {ι : Type*} (s : Finset ι) (f : ι → N → ℂ) {x : N}
    (hf : ∀ i ∈ s, MDifferentiableAt I_N 𝓘(ℝ, ℂ) (f i) x) (u : TangentSpace I_N x) :
    mvfderiv I_N (fun y ↦ ∑ i ∈ s, f i y) x u = ∑ i ∈ s, mvfderiv I_N (f i) x u := by
  classical
  have hsum_diff_aux : ∀ r : Finset ι, (∀ k ∈ r, MDifferentiableAt I_N 𝓘(ℝ, ℂ) (f k) x) →
      MDifferentiableAt I_N 𝓘(ℝ, ℂ) (fun y ↦ ∑ k ∈ r, f k y) x := fun r hr ↦ by
    induction r using Finset.induction_on with
    | empty => simpa using mdifferentiableAt_const (I := I_N) (I' := 𝓘(ℝ, ℂ)) (c := (0 : ℂ))
    | @insert b r' hb ihr =>
      rw [show (fun y ↦ ∑ k ∈ insert b r', f k y) = f b + fun y ↦ ∑ k ∈ r', f k y from
        funext fun y ↦ Finset.sum_insert hb]
      exact (hr b (Finset.mem_insert_self b r')).add
        (ihr fun k hk ↦ hr k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]; rfl
  | @insert a t ha ih =>
    have hft : ∀ k ∈ t, MDifferentiableAt I_N 𝓘(ℝ, ℂ) (f k) x :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [show (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y from
      funext fun y ↦ Finset.sum_insert ha, Finset.sum_insert ha, ← ih hft]
    exact congrArg (fun L : TangentSpace I_N x →L[ℝ] ℂ ↦ L u)
      (mvfderiv_add (hf a (Finset.mem_insert_self a t)) (hsum_diff_aux t hft))

private theorem mvfderiv_stdHolomorphicVolumeForm {E_N : Type*} [NormedAddCommGroup E_N]
    [NormedSpace ℝ E_N] {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] {m : ℕ}
    (w : N → Fin m → EuclideanSpace ℂ (Fin m)) {x : N}
    (hw : ∀ k, MDifferentiableAt I_N 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) (fun y ↦ w y k) x)
    (u : TangentSpace I_N x) :
    mvfderiv I_N (fun y ↦ TauCeti.stdHolomorphicVolumeForm m (w y)) x u =
      ∑ k : Fin m, TauCeti.stdHolomorphicVolumeForm m
        (Function.update (w x) k (mvfderiv I_N (fun y ↦ w y k) x u)) := by
  classical
  let projCLM (r : Fin m) : EuclideanSpace ℂ (Fin m) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) r).restrictScalars ℝ
  have hcoord_diff (k r : Fin m) : MDifferentiableAt I_N 𝓘(ℝ, ℂ) (fun y ↦ w y k r) x :=
    ((projCLM r).contDiff (n := (1 : ℕ∞)).contMDiff.mdifferentiable one_ne_zero _).comp x (hw k)
  have hcoord_deriv (k r : Fin m) :
      mvfderiv I_N (fun y ↦ w y k r) x u = (mvfderiv I_N (fun y ↦ w y k) x u) r :=
    (projCLM r).mvfderiv_comp_apply (hw k) u
  have hdet_eq : (fun y ↦ TauCeti.stdHolomorphicVolumeForm m (w y)) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin m, w y j (σ j) := by
    ext y; rw [TauCeti.stdHolomorphicVolumeForm_def, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  have hprod_diff (σ : Equiv.Perm (Fin m)) :
      MDifferentiableAt I_N 𝓘(ℝ, ℂ) (fun y ↦ ∏ j : Fin m, w y j (σ j)) x :=
    mdifferentiableAt_finset_prod_complex Finset.univ _ fun j _ ↦ hcoord_diff j (σ j)
  have hterm_diff (σ : Equiv.Perm (Fin m)) :
      MDifferentiableAt I_N 𝓘(ℝ, ℂ)
        (fun y ↦ (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin m, w y j (σ j)) x :=
    (mdifferentiableAt_const (I := I_N) (I' := 𝓘(ℝ, ℂ))
      (c := (Equiv.Perm.sign σ : ℂ))).mul (hprod_diff σ)
  rw [hdet_eq, mvfderiv_finset_sum_complex Finset.univ _ (fun σ _ ↦ hterm_diff σ)]
  have hterm_deriv (σ : Equiv.Perm (Fin m)) :
      mvfderiv I_N (fun y ↦ (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin m, w y j (σ j)) x u =
        ∑ k : Fin m, (Equiv.Perm.sign σ : ℂ) *
          ((mvfderiv I_N (fun y ↦ w y k) x u) (σ k) *
            ∏ j ∈ Finset.univ.erase k, w x j (σ j)) := by
    rw [mvfderiv_mul_complex mdifferentiableAt_const (hprod_diff σ), mvfderiv_const,
      zero_apply, zero_mul, add_zero,
      mvfderiv_finset_prod_complex Finset.univ _ (fun j _ ↦ hcoord_diff j (σ j)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoord_deriv]
  simp_rw [hterm_deriv]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.stdHolomorphicVolumeForm_def, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Matrix.of_apply, Function.update_self]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem stdHolomorphicVolumeForm_update_of_orthonormal {m : ℕ}
    {w : Fin m → EuclideanSpace ℂ (Fin m)} (hw : Orthonormal ℂ w) (k : Fin m)
    (v : EuclideanSpace ℂ (Fin m)) :
    TauCeti.stdHolomorphicVolumeForm m (Function.update w k v) =
      ⟪w k, v⟫_ℂ * TauCeti.stdHolomorphicVolumeForm m w := by
  classical
  have hcard : Fintype.card (Fin m) = Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) := by simp
  let b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hw
      (by rw [Submodule.orthogonal_eq_bot_iff]
          exact Submodule.eq_top_of_finrank_eq
            ((finrank_span_eq_card hw.linearIndependent).trans hcard))
  have hb_eq : ⇑b = w := OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hw _
  have hv : v = ∑ j : Fin m, ⟪w j, v⟫_ℂ • w j := by
    simpa [hb_eq] using (b.sum_repr' v).symm
  rw [TauCeti.stdHolomorphicVolumeForm_eq_basisFun_det,
    TauCeti.stdHolomorphicVolumeForm_eq_basisFun_det]
  conv_lhs => rw [hv]
  let D := (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.det
  change D (Function.update w k (∑ j : Fin m, ⟪w j, v⟫_ℂ • w j)) = ⟪w k, v⟫_ℂ * D w
  rw [D.map_update_sum, Finset.sum_eq_single k]
  · rw [D.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro j _ hjk
    rw [D.map_update_smul, smul_eq_mul]
    have hzero : D (Function.update w k (w j)) = 0 :=
      D.map_eq_zero_of_eq _ (i := k) (j := j) (by simp [hjk]) hjk.symm
    rw [hzero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [IsManifold I_M ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- **Harvey–Lawson minimality theorem**: every special Legendrian immersion `f : M → S²ⁿ⁺¹`
has identically vanishing ambient mean curvature (`immersionMeanCurvature = 0`), and is therefore
a minimal Legendrian immersion. -/
theorem IsSpecialLegendrianImmersion.isMinimalLegendrianImmersion {n : ℕ} {θ : ℝ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : IsSpecialLegendrianImmersion I_M θ f) :
    IsMinimalLegendrianImmersion I_M f := by
  classical
  refine ⟨hf.isLegendrianImmersion, hf.isIsometricImmersion, fun x₀ ↦ ?_⟩
  have hL' : IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm (complexMulI n) (complexMulI_sq n)).sphereContactForm
        (2 * n + 1)).kerDistribution f :=
    complexSphereContactForm_eq_complexStructureSphereContactForm n ▸ hf.isLegendrianImmersion
  have hdim_eq : finrank ℝ E_M = n := by
    have h := hf.isLegendrianImmersion.two_mul_finrank_add_one
    rw [finrank_euclideanSpace_fin] at h; omega
  obtain ⟨U, hU_open, hx₀U, e_fr, hframe, horth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I_M) (F := E_M)
      (V := fun x : M ↦ TangentSpace I_M x) (n := ∞) x₀
  let e_n : Fin n → Π y : M, TangentSpace I_M y := fun i ↦ e_fr (finCongr hdim_eq.symm i)
  have horth_n : ∀ y ∈ U, Orthonormal ℝ (fun i : Fin n ↦ e_n i y) := fun y hy ↦
    (horth y hy).comp (finCongr hdim_eq.symm) (finCongr hdim_eq.symm).injective
  let ι : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → EuclideanSpace ℂ (Fin (n + 1)) :=
    Subtype.val
  let w : M → Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun y ↦ sphereConeFrame n (f y) (fun i ↦ mfderiv I_M (𝓡 (2 * n + 1)) f y (e_n i y))
  have hψ : ContMDiff I_M 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) ∞ (ι ∘ f) :=
    contMDiff_coe_sphere.comp hf.isIsometricImmersion.contMDiff
  have hwi_eq (i : Fin n) : (fun y ↦ w y i.succ) = fun y ↦ mvfderiv I_M (ι ∘ f) y (e_n i y) := by
    funext y
    exact (mvfderiv_coe_sphere_comp_apply
      (hf.isIsometricImmersion.contMDiff.mdifferentiable (by simp) y) (e_n i y)).symm
  have hw_smooth : ∀ k : Fin (n + 1),
      ContMDiffOn I_M 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) ∞ (fun y ↦ w y k) U :=
    Fin.cases hψ.contMDiffOn fun i ↦ by
      rw [hwi_eq i]
      exact hψ.contMDiffOn.contMDiffOn_mvfderiv_apply hU_open
        (hframe.contMDiffOn (finCongr hdim_eq.symm i)) (by simp)
  have hw_diff (k : Fin (n + 1)) :
      MDifferentiableAt I_M 𝓘(ℝ, EuclideanSpace ℂ (Fin (n + 1))) (fun y ↦ w y k) x₀ :=
    ((hw_smooth k).contMDiffAt (hU_open.mem_nhds hx₀U)).mdifferentiableAt (by simp)
  let basisAt (y : M) (hy : y ∈ U) : OrthonormalBasis (Fin n) ℝ (TangentSpace I_M y) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (horth_n y hy) (by
      rw [Submodule.orthogonal_eq_bot_iff]
      have hcard : Fintype.card (Fin n) = finrank ℝ (TangentSpace I_M y) := by
        have hfr : finrank ℝ (TangentSpace I_M y) = finrank ℝ E_M :=
          LinearEquiv.finrank_eq ((trivializationAt E_M (TangentSpace I_M) y).linearEquivAt ℝ y
            (mem_baseSet_trivializationAt E_M (TangentSpace I_M) y))
        rw [Fintype.card_fin, hfr, hdim_eq]
      exact Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card (horth_n y hy).linearIndependent).trans hcard))
  have hbasis_coe (y : M) (hy : y ∈ U) (i : Fin n) : basisAt y hy i = e_n i y :=
    congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk (horth_n y hy) _) i
  have hw_orth (y : M) (hy : y ∈ U) : Orthonormal ℂ (w y) := by
    simpa [w, hbasis_coe y hy] using
      orthonormal_complex_sphereConeFrame_of_legendrian I_M hf.isLegendrianImmersion
        hf.isIsometricImmersion y (basisAt y hy)
  let g : M → ℂ := fun y ↦
    Complex.exp (-(θ : ℂ) * Complex.I) * TauCeti.stdHolomorphicVolumeForm (n + 1) (w y)
  have hg_pm (y : M) (hy : y ∈ U) : g y = 1 ∨ g y = -1 := by
    have him : (g y).im = 0 := by
      simpa [g, w, sphereHolomorphicVolume_apply, hbasis_coe y hy] using
        hf.calibrated y (basisAt y hy)
    have hnorm : ‖g y‖ = 1 := by
      rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by simp,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        TauCeti.norm_stdHolomorphicVolumeForm_of_orthonormal (hw_orth y hy)]
    have hre_sq : (g y).re ^ 2 = 1 := by
      have h1 : ‖g y‖ ^ 2 = (g y).re ^ 2 + (g y).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hnorm, him] at h1; linarith
    rcases sq_eq_one_iff.mp hre_sq with h1 | h1
    · exact Or.inl (Complex.ext h1 him)
    · exact Or.inr (Complex.ext h1 (by simpa using him))
  have hg_cont : ContinuousOn g U := by
    have hprod_cont (σ : Equiv.Perm (Fin (n + 1))) :
        ContinuousOn (fun y ↦ ∏ j : Fin (n + 1), w y j (σ j)) U := by
      have haux : ∀ s : Finset (Fin (n + 1)),
          ContinuousOn (fun y ↦ ∏ j ∈ s, w y j (σ j)) U := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a t ha ih =>
          have hfun : (fun y ↦ ∏ j ∈ insert a t, w y j (σ j)) =
              fun y ↦ w y a (σ a) * ∏ j ∈ t, w y j (σ j) :=
            funext fun y ↦ Finset.prod_insert ha
          rw [hfun]
          exact (((EuclideanSpace.proj (𝕜 := ℂ) (σ a)).continuous).comp_continuousOn
            (hw_smooth a).continuousOn).mul ih
      exact haux Finset.univ
    have hdet_cont : ContinuousOn (fun y ↦ TauCeti.stdHolomorphicVolumeForm (n + 1) (w y)) U := by
      have heq : (fun y ↦ TauCeti.stdHolomorphicVolumeForm (n + 1) (w y)) =
          fun y ↦ ∑ σ : Equiv.Perm (Fin (n + 1)),
            (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin (n + 1), w y j (σ j) := by
        ext y; rw [TauCeti.stdHolomorphicVolumeForm_def, Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      have haux : ∀ s : Finset (Equiv.Perm (Fin (n + 1))),
          ContinuousOn (fun y ↦ ∑ σ ∈ s,
            (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin (n + 1), w y j (σ j)) U := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a t ha ih =>
          have hfun : (fun y ↦ ∑ σ ∈ insert a t,
              (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin (n + 1), w y j (σ j)) =
              fun y ↦ (Equiv.Perm.sign a : ℂ) * ∏ j : Fin (n + 1), w y j (a j) +
                ∑ σ ∈ t, (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin (n + 1), w y j (σ j) :=
            funext fun y ↦ Finset.sum_insert ha
          rw [hfun]
          exact (continuousOn_const.mul (hprod_cont a)).add ih
      exact haux Finset.univ
    exact continuousOn_const.mul hdet_cont
  have hdet_ev : (fun y ↦ TauCeti.stdHolomorphicVolumeForm (n + 1) (w y)) =ᶠ[𝓝 x₀]
      fun _ ↦ TauCeti.stdHolomorphicVolumeForm (n + 1) (w x₀) := by
    have hball : {y ∈ U | dist (g y) (g x₀) < 1} ∈ 𝓝 x₀ :=
      Filter.inter_mem (hU_open.mem_nhds hx₀U)
        ((hg_cont.continuousAt (hU_open.mem_nhds hx₀U)).preimage_mem_nhds
          (Metric.ball_mem_nhds (g x₀) zero_lt_one))
    filter_upwards [hball] with y ⟨hyU, hdist⟩
    have hgy : g y = g x₀ := by
      rcases hg_pm x₀ hx₀U with hx1 | hx1 <;> rcases hg_pm y hyU with hy1 | hy1
      · rw [hx1, hy1]
      · rw [hx1, hy1, dist_eq_norm] at hdist
        have : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
        linarith
      · rw [hx1, hy1, dist_eq_norm] at hdist
        have : ‖(1 : ℂ) - (-1)‖ = 2 := by norm_num
        linarith
      · rw [hx1, hy1]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hgy
  have hmu_zero : ∀ u : TangentSpace I_M x₀,
      (legendrianMeanCurvatureForm (n := n) (complexMulI n) (complexMulI_sq n) I_M f).1 x₀ ![u] =
        0 := by
    intro u
    have hderiv0 :
        mvfderiv I_M (fun y ↦ TauCeti.stdHolomorphicVolumeForm (n + 1) (w y)) x₀ u = 0 := by
      rw [hdet_ev.mvfderiv_eq, mvfderiv_const]; rfl
    rw [mvfderiv_stdHolomorphicVolumeForm w hw_diff u] at hderiv0
    have hsum_eq : (∑ k : Fin (n + 1), ⟪w x₀ k, mvfderiv I_M (fun y ↦ w y k) x₀ u⟫_ℂ) *
        TauCeti.stdHolomorphicVolumeForm (n + 1) (w x₀) = 0 := by
      rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun k _ ↦
        (stdHolomorphicVolumeForm_update_of_orthonormal (hw_orth x₀ hx₀U) k _).symm).trans
        hderiv0
    have hdet_ne : TauCeti.stdHolomorphicVolumeForm (n + 1) (w x₀) ≠ 0 := fun h0 ↦ by
      have h1 := TauCeti.norm_stdHolomorphicVolumeForm_of_orthonormal (hw_orth x₀ hx₀U)
      rw [h0, norm_zero] at h1; norm_num at h1
    have him0 : (∑ k : Fin (n + 1), ⟪w x₀ k, mvfderiv I_M (fun y ↦ w y k) x₀ u⟫_ℂ).im = 0 := by
      rw [(mul_eq_zero.mp hsum_eq).resolve_right hdet_ne, Complex.zero_im]
    rw [Complex.im_sum, Fin.sum_univ_succ] at him0
    have h0_im : (⟪w x₀ 0, mvfderiv I_M (fun y ↦ w y 0) x₀ u⟫_ℂ).im = 0 := by
      rw [im_complex_inner_eq_real_inner_complexMulI,
        show (fun y ↦ w y 0) = ι ∘ f from rfl, mvfderiv_coe_sphere_comp_apply
          (hf.isIsometricImmersion.contMDiff.mdifferentiable (by simp) x₀) u]
      have hker := (SmoothForm.mem_kerDistribution).mp
        (hf.isLegendrianImmersion.isHorizontalMap.mfderiv_mem x₀ u)
      rw [complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
        complexSphereLinearSymplecticForm_apply] at hker
      change inner ℝ (Complex.I • (f x₀ : EuclideanSpace ℂ (Fin (n + 1)))) _ = 0; linarith
    rw [h0_im, zero_add] at him0
    rw [legendrianMeanCurvatureForm_eq_sum_localFrame (n := n) (complexMulI n) (complexMulI_sq n)
      hL' hf.isIsometricImmersion hframe horth hU_open hx₀U u,
      ← Equiv.sum_comp (finCongr hdim_eq.symm), ← him0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [im_complex_inner_eq_real_inner_complexMulI, hwi_eq i, real_inner_comm]
    have hw_succ : w x₀ i.succ =
        mvfderiv I_M (Subtype.val ∘ f) x₀ (e_fr (finCongr hdim_eq.symm i) x₀) :=
      congrFun (hwi_eq i) x₀
    rw [complexMulI_apply, hw_succ]
  have hnorm_sq :=
    (legendrianMeanCurvatureFormNormSq_eq_norm_sq_immersionMeanCurvature (n := n)
      (complexMulI n) (complexMulI_sq n) hL' hf.isIsometricImmersion x₀ (basisAt x₀ hx₀U)).1
  have hzero_sq : ‖immersionMeanCurvature I_M (𝓡 (2 * n + 1)) f x₀‖ ^ 2 = 0 := by
    rw [← hnorm_sq]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hmu_zero (basisAt x₀ hx₀U k), zero_pow (by norm_num)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)

/-- Every special Legendrian embedding is a minimal Legendrian embedding. -/
theorem IsSpecialLegendrianEmbedding.isMinimalLegendrianEmbedding {n : ℕ} {θ : ℝ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : IsSpecialLegendrianEmbedding I_M θ f) :
    IsMinimalLegendrianEmbedding I_M f :=
  ⟨hf.toIsSpecialLegendrianImmersion.isMinimalLegendrianImmersion, hf.isEmbedding⟩

end HarveyLawsonMinimality

/-! ### 6. Minimal Lagrangian Immersions in `ℂPⁿ(4)` and Hopf Projection Correspondence -/

section HopfCorrespondence

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]

/-- The Hopf projection `mk n ∘ f : M → ℂPⁿ(4)` of any Legendrian isometric immersion
`f : M → S²ⁿ⁺¹` is an isometric immersion. -/
theorem isIsometricImmersion_mk_comp_of_legendrian [I_M.Boundaryless] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] {n : ℕ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hL : IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ f) :
    IsIsometricImmersion I_M 𝓘(ℝ, Fin n → ℂ) ∞ (mk n ∘ f) := by
  have hsub := isRiemannianSubmersion_mk n
  have hlift (x : M) (u : TangentSpace I_M x) :
      hsub.horizontalLift (f x) (mfderiv I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ f) x u) =
        mfderiv I_M (𝓡 (2 * n + 1)) f x u := by
    have horth : mfderiv I_M (𝓡 (2 * n + 1)) f x u ∈
        (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) (f x)).kerᗮ := by
      rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution]
      exact hL.isHorizontalMap.mfderiv_mem x u
    have hcomp := mfderiv_comp_apply x ((contMDiff_mk n (f x)).mdifferentiableAt (by simp))
      ((hiso.contMDiff x).mdifferentiableAt (by simp)) u
    exact ((hsub.eq_horizontalLift_iff (f x) _ _).mpr ⟨horth, hcomp.symm⟩).symm
  rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨(contMDiff_mk n).comp hiso.contMDiff, fun x u v ↦ ?_⟩
  rw [← (hsub.horizontalLift (f x)).inner_map_map, hlift x u, hlift x v, hiso.inner_mfderiv]

/-- The Hopf projection `mk n ∘ f : M → ℂPⁿ(4)` of any Legendrian immersion `f : M → S²ⁿ⁺¹` is a
Lagrangian immersion for `fubiniStudyKahlerFormFour n`. -/
theorem isLagrangianImmersion_mk_comp_of_legendrian [I_M.Boundaryless] [IsManifold I_M ∞ M] {n : ℕ}
    {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hL : IsLegendrianImmersion I_M (complexSphereContactForm n).kerDistribution f) :
    (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M (mk n ∘ f) := by
  have hcont : ContMDiff I_M 𝓘(ℝ, Fin n → ℂ) ∞ (mk n ∘ f) :=
    (contMDiff_mk n).comp hL.isImmersion.contMDiff
  have himm : IsImmersion I_M 𝓘(ℝ, Fin n → ℂ) ∞ (mk n ∘ f) :=
    hcont.isImmersion_of_injective_mfderiv (by simp) fun x u v huv ↦ by
      have h0 : mfderiv I_M 𝓘(ℝ, Fin n → ℂ) (mk n ∘ f) x (u - v) = 0 := by
        rw [map_sub, huv, sub_self]
      rw [mfderiv_comp_apply x ((contMDiff_mk n (f x)).mdifferentiableAt (by simp))
        ((hL.isImmersion.contMDiff x).mdifferentiableAt (by simp))] at h0
      have horth : mfderiv I_M (𝓡 (2 * n + 1)) f x (u - v) ∈
          (mfderiv (𝓡 (2 * n + 1)) 𝓘(ℝ, Fin n → ℂ) (mk n) (f x)).kerᗮ := by
        rw [orthogonal_ker_mfderiv_mk_eq_kerDistribution]
        exact hL.isHorizontalMap.mfderiv_mem x (u - v)
      have hzero : mfderiv I_M (𝓡 (2 * n + 1)) f x (u - v) = 0 :=
        inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h0 horth)
      exact sub_eq_zero.mp (hL.isImmersion.mfderiv_injective (by simp) x
        (hzero.trans (map_zero _).symm))
  rw [(isNondegenerate_fubiniStudyKahlerFormFour n).isLagrangianImmersion_iff_mpullback_eq_zero
    himm]
  refine ⟨?_, ?_⟩
  · rw [← SmoothForm.mpullback_mpullback f (mk n) hL.isImmersion.contMDiff (contMDiff_mk n),
      mpullback_mk_fubiniStudyKahlerFormFour]
    exact SmoothForm.mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap
      hL.isImmersion.contMDiff hL.isHorizontalMap
  · have hdim := hL.two_mul_finrank_add_one
    rw [finrank_euclideanSpace_fin] at hdim
    rw [finrank_real_of_complex, finrank_pi, Fintype.card_fin]; omega

section MinimalLagrangian

variable [FiniteDimensional ℝ E_M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

/-- A smooth immersion `φ : M → ComplexProjectiveSpace n` is a **minimal Lagrangian immersion**
(with respect to the Fubini–Study Kähler structure `fubiniStudyKahlerFormFour n` and Riemannian
metric `fubiniStudyRiemannianMetricFour n`) if it is a Lagrangian isometric immersion with
identically vanishing ambient mean curvature vector. -/
structure IsMinimalLagrangianImmersion {n : ℕ} (φ : M → ComplexProjectiveSpace n) : Prop where
  isLagrangianImmersion :
    (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M φ
  isIsometricImmersion : IsIsometricImmersion I_M 𝓘(ℝ, Fin n → ℂ) ∞ φ
  meanCurvature_eq_zero : ∀ x : M, immersionMeanCurvature I_M 𝓘(ℝ, Fin n → ℂ) φ x = 0

/-- Characterization of `IsMinimalLagrangianImmersion`. -/
theorem isMinimalLagrangianImmersion_iff {n : ℕ} {φ : M → ComplexProjectiveSpace n} :
    IsMinimalLagrangianImmersion I_M φ ↔
      (isNondegenerate_fubiniStudyKahlerFormFour n).IsLagrangianImmersion I_M φ ∧
      IsIsometricImmersion I_M 𝓘(ℝ, Fin n → ℂ) ∞ φ ∧
      ∀ x : M, immersionMeanCurvature I_M 𝓘(ℝ, Fin n → ℂ) φ x = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- **Hopf projection of a minimal Legendrian immersion**: if `f : M → S²ⁿ⁺¹` is a minimal
Legendrian immersion, then `mk n ∘ f : M → ℂPⁿ(4)` is a minimal Lagrangian immersion. -/
theorem IsMinimalLegendrianImmersion.proj_isMinimalLagrangianImmersion [I_M.Boundaryless]
    [T2Space M] {n : ℕ} {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : IsMinimalLegendrianImmersion I_M f) :
    IsMinimalLagrangianImmersion I_M (ComplexProjectiveSpace.mk n ∘ f) where
  isLagrangianImmersion := isLagrangianImmersion_mk_comp_of_legendrian I_M hf.isLegendrianImmersion
  isIsometricImmersion :=
    isIsometricImmersion_mk_comp_of_legendrian I_M hf.isLegendrianImmersion hf.isIsometricImmersion
  meanCurvature_eq_zero x := by
    have hnorm := norm_immersionMeanCurvature_horizontalLift_mk I_M
      hf.isIsometricImmersion.contMDiff hf.isLegendrianImmersion.isHorizontalMap x
    rw [hf.meanCurvature_eq_zero x, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm.symm

/-- **Hopf projection of a special Legendrian immersion**: every special Legendrian immersion
`f : M → S²ⁿ⁺¹` projects to a minimal Lagrangian immersion `mk n ∘ f : M → ℂPⁿ(4)`. -/
theorem IsSpecialLegendrianImmersion.proj_isMinimalLagrangianImmersion [I_M.Boundaryless]
    [T2Space M] {n : ℕ} {θ : ℝ} {f : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hf : IsSpecialLegendrianImmersion I_M θ f) :
    IsMinimalLagrangianImmersion I_M (ComplexProjectiveSpace.mk n ∘ f) :=
  hf.isMinimalLegendrianImmersion.proj_isMinimalLagrangianImmersion

/-- **Converse Hopf lift theorem**: any smooth horizontal lift `F : M → S²ⁿ⁺¹` of a minimal
Lagrangian immersion `φ : M → ℂPⁿ(4)` along `mk n` is a minimal Legendrian immersion. -/
theorem isMinimalLegendrianImmersion_of_horizontalLift [I_M.Boundaryless] [T2Space M] {n : ℕ}
    {φ : M → ComplexProjectiveSpace n} (hφ : IsMinimalLagrangianImmersion I_M φ)
    {F : M → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1}
    (hF : ContMDiff I_M (𝓡 (2 * n + 1)) ∞ F) (hproj : mk n ∘ F = φ)
    (hhor : IsHorizontalMap I_M (complexSphereContactForm n).kerDistribution F) :
    IsMinimalLegendrianImmersion I_M F where
  isLegendrianImmersion :=
    isLegendrianImmersion_of_horizontalLift I_M hφ.isLagrangianImmersion hF hproj hhor
  isIsometricImmersion :=
    isIsometricImmersion_of_horizontalLift I_M hφ.isIsometricImmersion hF hproj hhor
  meanCurvature_eq_zero x := by
    subst hproj
    have hnorm := norm_immersionMeanCurvature_horizontalLift_mk I_M hF hhor x
    rw [hφ.meanCurvature_eq_zero x, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm

end MinimalLagrangian

end HopfCorrespondence

/-! ### 7. Canonical Real Sphere Non-Vacuity Witness -/

section CanonicalRealSphereWitness

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Canonical real-linear isometric embedding `ℝⁿ⁺¹ ↪ ℂⁿ⁺¹`,
`(x₀, …, xₙ) ↦ ((x₀ : ℂ), …, (xₙ : ℂ))`. -/
def stdComplexRealSubspaceInclusion (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) where
  toLinearMap :=
    { toFun v := WithLp.toLp 2 fun k : Fin (n + 1) ↦ (v k : ℂ)
      map_add' u v := by ext k; simp
      map_smul' r v := by ext k; simp [Complex.real_smul] }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.norm_real]

/-- Coordinate evaluation of `stdComplexRealSubspaceInclusion`. -/
@[simp]
theorem stdComplexRealSubspaceInclusion_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) :
    stdComplexRealSubspaceInclusion n v k = (v k : ℂ) := by
  rfl

/-- `complexToRealEuclideanEquiv n` identifies `stdComplexRealSubspaceInclusion n` with
`stdRealSubspaceInclusion n`. -/
theorem complexToRealEuclideanEquiv_stdComplexRealSubspaceInclusion (n : ℕ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    complexToRealEuclideanEquiv n (stdComplexRealSubspaceInclusion n v) =
      stdRealSubspaceInclusion n v := by
  ext i
  rw [complexToRealEuclideanEquiv_apply, stdRealSubspaceInclusion_apply]
  by_cases hi : i.1 % 2 = 0 <;> simp [hi]

/-- The canonical totally geodesic special Legendrian sphere embedding
`Sⁿ ↪ S²ⁿ⁺¹ ⊂ EuclideanSpace ℂ (Fin (n + 1))` induced by `ℝⁿ⁺¹ ↪ ℂⁿ⁺¹`. -/
def stdComplexRealSphereInclusion (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  fun x ↦ ⟨stdComplexRealSubspaceInclusion n (x : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_sphere_zero_iff_norm, (stdComplexRealSubspaceInclusion n).norm_map,
      norm_eq_of_mem_sphere]⟩

/-- Unfolding formula for `stdComplexRealSphereInclusion`. -/
theorem stdComplexRealSphereInclusion_def (n : ℕ) :
    stdComplexRealSphereInclusion n = fun x ↦
      ⟨stdComplexRealSubspaceInclusion n (x : EuclideanSpace ℝ (Fin (n + 1))), by
        rw [mem_sphere_zero_iff_norm, (stdComplexRealSubspaceInclusion n).norm_map,
          norm_eq_of_mem_sphere]⟩ := by
  rfl

/-- Ambient coercion of `stdComplexRealSphereInclusion`. -/
@[simp]
theorem coe_stdComplexRealSphereInclusion (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (stdComplexRealSphereInclusion n x : EuclideanSpace ℂ (Fin (n + 1))) =
      stdComplexRealSubspaceInclusion n (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  rfl

/-- Equivariance: `complexToRealSphereIsometry n ∘ stdComplexRealSphereInclusion n =
stdLegendrianSphereInclusion n`. -/
theorem complexToRealSphereIsometry_comp_stdComplexRealSphereInclusion (n : ℕ) :
    complexToRealSphereIsometry n ∘ stdComplexRealSphereInclusion n =
      stdLegendrianSphereInclusion n := by
  funext x; apply Subtype.ext
  rw [Function.comp_apply, coe_complexToRealSphereIsometry_apply,
    coe_stdComplexRealSphereInclusion, coe_stdLegendrianSphereInclusion,
    complexToRealEuclideanEquiv_stdComplexRealSubspaceInclusion]

/-- Equivariance in inverse form: `stdComplexRealSphereInclusion n =
(complexToRealSphereIsometry n).symm ∘ stdLegendrianSphereInclusion n`. -/
theorem stdComplexRealSphereInclusion_eq_symm_comp (n : ℕ) :
    stdComplexRealSphereInclusion n =
      (complexToRealSphereIsometry n).symm ∘ stdLegendrianSphereInclusion n := by
  funext x
  rw [Function.comp_apply, ← complexToRealSphereIsometry_comp_stdComplexRealSphereInclusion n,
    Function.comp_apply]
  exact ((complexToRealSphereIsometry n).symm_apply_apply _).symm

private theorem kerDistribution_stdSphereContactForm_eq (n : ℕ) :
    (stdSphereContactForm n).kerDistribution =
      ((complexStructureSymplecticForm (standardComplexStructure n)
        (standardComplexStructure_sq n)).sphereContactForm (2 * n + 1)).kerDistribution := by
  funext p; ext v
  rw [SmoothForm.mem_kerDistribution, stdSphereContactForm_apply_eq_neg_half_η,
    stdSphereSasakianStructure_def,
    kerDistribution_sphereContactForm_eq_ker_sphereSasakianStructure_η, LinearMap.mem_ker]
  constructor
  · intro h; linarith
  · intro h; rw [h, mul_zero]

private theorem mvfderiv_coe_stdComplexRealSphereInclusion (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 (2 * n + 1))
        (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1)))
        (stdComplexRealSphereInclusion n x)
        (mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (stdComplexRealSphereInclusion n) x u) =
      stdComplexRealSubspaceInclusion n
        (mvfderiv (𝓡 n)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x u) := by
  have hcont : ContMDiff (𝓡 n) (𝓡 (2 * n + 1)) ∞ (stdComplexRealSphereInclusion n) := by
    rw [stdComplexRealSphereInclusion_eq_symm_comp]
    exact (complexToRealSphereIsometry n).symm.contMDiff.comp
      (contMDiff_stdLegendrianSphereInclusion n)
  rw [← mvfderiv_comp_apply x ((contMDiff_coe_sphere (m := 1) _).mdifferentiableAt one_ne_zero)
    ((hcont x).mdifferentiableAt (by simp)) u]
  exact (stdComplexRealSubspaceInclusion n).toContinuousLinearMap.mvfderiv_comp_apply
    ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero) u

/-- **Canonical special Legendrian embedding witness**: for every `n : ℕ`,
`stdComplexRealSphereInclusion n : Sⁿ ↪ S²ⁿ⁺¹` is a special Legendrian embedding of phase `0`. -/
theorem isSpecialLegendrianEmbedding_stdComplexRealSphereInclusion (n : ℕ) :
    IsSpecialLegendrianEmbedding (𝓡 n) 0 (stdComplexRealSphereInclusion n) := by
  have hcont : ContMDiff (𝓡 n) (𝓡 (2 * n + 1)) ∞ (stdComplexRealSphereInclusion n) := by
    rw [stdComplexRealSphereInclusion_eq_symm_comp]
    exact (complexToRealSphereIsometry n).symm.contMDiff.comp
      (contMDiff_stdLegendrianSphereInclusion n)
  have hiso : IsIsometricImmersion (𝓡 n) (𝓡 (2 * n + 1)) ∞ (stdComplexRealSphereInclusion n) := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hcont, fun x u v ↦ ?_⟩
    rw [inner_tangentSpace_sphere (n := 2 * n + 1), mvfderiv_coe_stdComplexRealSphereInclusion,
      mvfderiv_coe_stdComplexRealSphereInclusion,
      (stdComplexRealSubspaceInclusion n).inner_map_map, ← inner_tangentSpace_sphere (n := n)]
  have hΦ_ker : ∀ p (v : TangentSpace (𝓡 (2 * n + 1)) p),
      v ∈ (complexSphereContactForm n).kerDistribution p ↔
      mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) p v ∈
        (stdSphereContactForm n).kerDistribution (complexToRealSphereIsometry n p) := by
    intro p v
    have hpb := mpullback_complexToRealSphereIsometry_stdSphereContactForm n
    have hev : (stdSphereContactForm n).1 (complexToRealSphereIsometry n p)
        ![mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) p v] =
        (complexSphereContactForm n).1 p ![v] := by
      have h1 := congrArg (fun α ↦ α.1 p ![v]) hpb
      rw [SmoothForm.mpullback_apply] at h1
      have hvec : (fun i : Fin 1 ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1))
          (complexToRealSphereIsometry n) p (![v] i)) =
          ![mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) (complexToRealSphereIsometry n) p v] := by
        ext i; fin_cases i; rfl
      rwa [hvec] at h1
    rw [SmoothForm.mem_kerDistribution, SmoothForm.mem_kerDistribution, hev]
  have hLegEmb_real : IsLegendrianEmbedding (𝓡 n) (stdSphereContactForm n).kerDistribution
      (complexToRealSphereIsometry n ∘ stdComplexRealSphereInclusion n) := by
    rw [complexToRealSphereIsometry_comp_stdComplexRealSphereInclusion,
      kerDistribution_stdSphereContactForm_eq]
    exact isLegendrianEmbedding_stdLegendrianSphereInclusion n
  have hLegEmb : IsLegendrianEmbedding (𝓡 n) (complexSphereContactForm n).kerDistribution
      (stdComplexRealSphereInclusion n) :=
    (isLegendrianEmbedding_diffeomorph_comp_iff (complexToRealSphereIsometry n).toDiffeomorph
      ((isContactForm_complexSphereContactForm n).isContactDistribution_kerDistribution (n := 1))
      ((isContactForm_stdSphereContactForm n).isContactDistribution_kerDistribution (n := 1))
      hΦ_ker).mp hLegEmb_real
  refine ⟨⟨hLegEmb.toIsLegendrianImmersion, hiso, fun x b ↦ ?_⟩, hLegEmb.isEmbedding⟩
  rw [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    sphereHolomorphicVolume_apply, TauCeti.stdHolomorphicVolumeForm_def]
  let A_real : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦ (sphereConeFrame n (stdComplexRealSphereInclusion n x)
      (fun i ↦ mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (stdComplexRealSphereInclusion n) x (b i)) c r).re
  have hmat : (Matrix.of fun r c ↦ sphereConeFrame n (stdComplexRealSphereInclusion n x)
      (fun i ↦ mfderiv (𝓡 n) (𝓡 (2 * n + 1)) (stdComplexRealSphereInclusion n) x (b i)) c r) =
      A_real.map Complex.ofRealHom := by
    ext r c
    refine Fin.cases ?_ (fun i ↦ ?_) c
    · simp [A_real, coe_stdComplexRealSphereInclusion, stdComplexRealSubspaceInclusion_apply]
    · simp only [Matrix.of_apply, Matrix.map_apply, A_real]
      rw [sphereConeFrame_succ, mvfderiv_coe_stdComplexRealSphereInclusion]
      change stdComplexRealSubspaceInclusion n _ r =
        ((stdComplexRealSubspaceInclusion n _ r).re : ℂ)
      rw [stdComplexRealSubspaceInclusion_apply, Complex.ofReal_re]
  rw [hmat]
  change (Complex.ofRealHom.mapMatrix A_real).det.im = 0
  rw [← RingHom.map_det Complex.ofRealHom]
  exact Complex.ofReal_im _

/-- **Canonical minimal Legendrian embedding witness**: for every `n : ℕ`,
`stdComplexRealSphereInclusion n : Sⁿ ↪ S²ⁿ⁺¹` is a minimal Legendrian embedding. -/
theorem isMinimalLegendrianEmbedding_stdComplexRealSphereInclusion (n : ℕ) :
    IsMinimalLegendrianEmbedding (𝓡 n) (stdComplexRealSphereInclusion n) := by
  have hspec := isSpecialLegendrianEmbedding_stdComplexRealSphereInclusion n
  refine ⟨⟨hspec.isLegendrianImmersion, hspec.isIsometricImmersion, fun x ↦ ?_⟩,
    hspec.isEmbedding⟩
  rw [stdComplexRealSphereInclusion_eq_symm_comp, immersionMeanCurvature_comp_isometry
    (I_N := 𝓡 n) (I_M := 𝓡 (2 * n + 1)) (I_M' := 𝓡 (2 * n + 1))
    (complexToRealSphereIsometry n).symm.isLocalRiemannianIsometry
    ((contMDiff_stdLegendrianSphereInclusion n).of_le (by simp)) x,
    immersionMeanCurvature_stdLegendrianSphereInclusion_eq_zero, map_zero]

/-- **Canonical minimal Lagrangian immersion witness in `ℂPⁿ(4)`**: the Hopf projection of the
canonical real sphere embedding is a minimal Lagrangian immersion `Sⁿ → ℂPⁿ(4)`. -/
theorem isMinimalLagrangianImmersion_proj_stdComplexRealSphereInclusion (n : ℕ) :
    IsMinimalLagrangianImmersion (𝓡 n) (mk n ∘ stdComplexRealSphereInclusion n) :=
  (isMinimalLegendrianEmbedding_stdComplexRealSphereInclusion
    n).toIsMinimalLegendrianImmersion.proj_isMinimalLagrangianImmersion

/-- Explicit `n = 2` non-vacuity instantiation on `S² ↪ S⁵ ⊂ ℂ³`. -/
theorem isSpecialLegendrianEmbedding_stdComplexRealSphereInclusion_two :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    IsSpecialLegendrianEmbedding (𝓡 2) 0 (stdComplexRealSphereInclusion 2) ∧
    IsMinimalLegendrianEmbedding (𝓡 2) (stdComplexRealSphereInclusion 2) :=
  ⟨nontrivial_stdSphere 2, isSpecialLegendrianEmbedding_stdComplexRealSphereInclusion 2,
    isMinimalLegendrianEmbedding_stdComplexRealSphereInclusion 2⟩

end CanonicalRealSphereWitness
end SpecialLegendrian
