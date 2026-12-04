module

public import PaperLib.Analysis.OperatorAlgebras.BrauerBanicaEasiness
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.FreeSphere

/-!
# Classical and Quantum Affine Isometry Groups of Noncommutative Spheres

This module develops classical and quantum affine isometry groups of algebraic submanifolds of the
free complex sphere:

1. **Classical affine isometry subgroups (`ClassicalAffineIsometrySubgroup`)**: for any subset
   `X ⊆ ℂ^N` (`EuclideanSpace ℂ (Fin N)`), defines the subgroup `G(X) ≤ U_N` of unitary matrices
   preserving `X` (`U(X) = X`), proves closedness and compactness when `X` is closed, and
   identifies `G(S^{N-1}_ℂ) = U_N` (`⊤`) and `G(S^{N-1}_ℝ) = O_N` (`realOrthogonalSubgroup N`).
2. **Universal affine quantum isometry group (`AffineQuantumIsometryWoronowicz`)**: proves
   left-slice point separation and character-slice `*`-functoriality on
   `SpatialTensorProduct A B`, constructs the antipode-symmetrized Woronowicz Hopf ideal
   `affineIsometryIdeal N R ◁ C(U_N^+)`, and proves that
   `C(G^+(X_R)) = C(U_N^+) ⧸ affineIsometryIdeal N R` is the initial Woronowicz quotient of
   `C(U_N^+)` acting affinely on `SubmanifoldAlgebra N R`, satisfying the counit identity.

## Main declarations

- `CStarAlgebra.unitaryVecAct`, `CStarAlgebra.ClassicalAffineIsometrySubgroup`,
  `CStarAlgebra.isClosed_classicalAffineIsometrySubgroup`,
  `CStarAlgebra.classicalAffineIsometrySubgroup_complexSphere`,
  `CStarAlgebra.classicalAffineIsometrySubgroup_realSphere`: classical affine isometry subgroup
  `G(X) ≤ U_N` and sphere identifications `U_N`, `O_N`.
- `CStarAlgebra.SpatialTensorProduct.eq_zero_of_forall_sliceLeft`,
  `CStarAlgebra.SpatialTensorProduct.sliceLeftCharHom`,
  `CStarAlgebra.SpatialTensorProduct.sliceRightCharHom`,
  `CStarAlgebra.IsAffineSphereAction`, `CStarAlgebra.affineIsometryIdeal`,
  `CStarAlgebra.AffineQuantumIsometryWoronowicz`, `CStarAlgebra.universalSphereCoaction`,
  `CStarAlgebra.affineIsometryLift`: universal affine quantum isometry Woronowicz algebra
  `C(G^+(X_R))`, universal coaction, counit identity, and universal property.
-/

@[expose] public section

open Finset Function Set Topology TauCeti
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix TensorProduct

namespace CStarAlgebra

universe u

/-! ### 1. Classical affine isometry subgroups `G(X) ≤ U_N` -/

section ClassicalIsometries

/-- Standard unitary matrix-vector action of `U ∈ U_N` on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def unitaryVecAct {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (z : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (U.1.mulVec z.ofLp)

@[simp]
theorem unitaryVecAct_apply {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (z : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    unitaryVecAct U z i = ∑ j : Fin N, U.1 i j * z j := rfl

@[simp]
theorem unitaryVecAct_one {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) : unitaryVecAct 1 z = z := by
  ext i; change (1 : Matrix (Fin N) (Fin N) ℂ).mulVec z.ofLp i = z i; rw [Matrix.one_mulVec]

@[simp]
theorem unitaryVecAct_mul {N : ℕ} (U V : Matrix.unitaryGroup (Fin N) ℂ)
    (z : EuclideanSpace ℂ (Fin N)) :
    unitaryVecAct (U * V) z = unitaryVecAct U (unitaryVecAct V z) := by
  ext i; change (U.1 * V.1).mulVec z.ofLp i = U.1.mulVec (V.1.mulVec z.ofLp) i
  rw [Matrix.mulVec_mulVec]

@[simp]
theorem unitaryVecAct_inv_apply {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (z : EuclideanSpace ℂ (Fin N)) : unitaryVecAct U⁻¹ (unitaryVecAct U z) = z := by
  rw [← unitaryVecAct_mul, inv_mul_cancel, unitaryVecAct_one]

@[simp]
theorem unitaryVecAct_apply_inv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (z : EuclideanSpace ℂ (Fin N)) : unitaryVecAct U (unitaryVecAct U⁻¹ z) = z := by
  rw [← unitaryVecAct_mul, mul_inv_cancel, unitaryVecAct_one]

theorem continuous_unitaryVecAct_left {N : ℕ} (z : EuclideanSpace ℂ (Fin N)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ unitaryVecAct U z) := by
  refine (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  change Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ ∑ j ∈ Finset.univ, U.1 i j * z j)
  refine Finset.univ.induction_on continuous_zero fun j s hj ih ↦ ?_
  simp_rw [Finset.sum_insert hj]
  have hj_cont : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦ U.1 i j * z j) :=
    Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
      continuous_const
  exact hj_cont.add ih

/-- Every `U ∈ U_N` preserves the Euclidean norm on `ℂ^N`. -/
@[simp]
theorem norm_unitaryVecAct {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (z : EuclideanSpace ℂ (Fin N)) : ‖unitaryVecAct U z‖ = ‖z‖ := by
  have hcol := (Unitary.mem_iff.mp U.2).1
  have hsq_c : (∑ i : Fin N, star (unitaryVecAct U z i) * unitaryVecAct U z i) =
      ∑ j : Fin N, star (z j) * z j := by
    calc ∑ x : Fin N, star (unitaryVecAct U z x) * unitaryVecAct U z x
        = ∑ x : Fin N, ∑ i : Fin N, ∑ j : Fin N,
            (star (z i) * star (U.1 x i)) * (U.1 x j * z j) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [unitaryVecAct_apply, star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, star_mul]
      _ = ∑ i : Fin N, ∑ j : Fin N,
            star (z i) * (∑ x : Fin N, star (U.1 x i) * U.1 x j) * z j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin N, star (z i) * z i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrow_i (j : Fin N) : (∑ x : Fin N, star (U.1 x i) * U.1 x j) =
              if i = j then 1 else 0 := by
            simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply] using
              congrFun (congrFun hcol i) j
          simp_rw [hrow_i]; simp
  have hnorm_c (w : EuclideanSpace ℂ (Fin N)) :
      ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin N, star (w i) * w i := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hsq : ‖unitaryVecAct U z‖ ^ 2 = ‖z‖ ^ 2 :=
    Complex.ofReal_injective ((hnorm_c _).trans (hsq_c.trans (hnorm_c z).symm))
  nlinarith [norm_nonneg (unitaryVecAct U z), norm_nonneg z]

/-- **Classical Affine Isometry Subgroup** `G(X) = {U ∈ U_N | U(X) = X}` of a subset
`X ⊆ EuclideanSpace ℂ (Fin N)`. -/
noncomputable def ClassicalAffineIsometrySubgroup {N : ℕ}
    (X : Set (EuclideanSpace ℂ (Fin N))) : Subgroup (Matrix.unitaryGroup (Fin N) ℂ) where
  carrier := {U | ∀ z ∈ X, unitaryVecAct U z ∈ X ∧ unitaryVecAct U⁻¹ z ∈ X}
  one_mem' z hz := by simp [hz]
  mul_mem' {U V} hU hV z hz :=
    ⟨by rw [unitaryVecAct_mul]; exact (hU _ (hV z hz).1).1,
      by rw [mul_inv_rev, unitaryVecAct_mul]; exact (hV _ (hU z hz).2).2⟩
  inv_mem' {U} hU z hz := by simpa using And.symm (hU z hz)

/-- Characterization `U ∈ G(X) ↔ U(X) = X`. -/
theorem mem_classicalAffineIsometrySubgroup_iff_image_eq {N : ℕ}
    {X : Set (EuclideanSpace ℂ (Fin N))} {U : Matrix.unitaryGroup (Fin N) ℂ} :
    U ∈ ClassicalAffineIsometrySubgroup X ↔ unitaryVecAct U '' X = X := by
  refine ⟨fun h ↦ Subset.antisymm ?_ ?_, fun h z hz ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (h z hz).1
  · intro z hz; exact ⟨unitaryVecAct U⁻¹ z, (h z hz).2, unitaryVecAct_apply_inv U z⟩
  · refine ⟨h ▸ ⟨z, hz, rfl⟩, ?_⟩
    have hz' : z ∈ unitaryVecAct U '' X := h.symm ▸ hz
    rcases hz' with ⟨w, hw, rfl⟩
    rwa [unitaryVecAct_inv_apply]

/-- When `X ⊆ ℂ^N` is closed, `ClassicalAffineIsometrySubgroup X` is closed in `U_N` (hence
compact). -/
theorem isClosed_classicalAffineIsometrySubgroup {N : ℕ}
    {X : Set (EuclideanSpace ℂ (Fin N))} (hX : IsClosed X) :
    IsClosed (ClassicalAffineIsometrySubgroup X : Set (Matrix.unitaryGroup (Fin N) ℂ)) := by
  have hset : (ClassicalAffineIsometrySubgroup X : Set (Matrix.unitaryGroup (Fin N) ℂ)) =
      ⋂ z ∈ X, ({U | unitaryVecAct U z ∈ X} ∩ {U | unitaryVecAct U⁻¹ z ∈ X}) := by
    ext U; simp [ClassicalAffineIsometrySubgroup]
  rw [hset]
  exact isClosed_biInter fun z _ ↦
    (hX.preimage (continuous_unitaryVecAct_left z)).inter
      (hX.preimage ((continuous_unitaryVecAct_left z).comp continuous_inv))

/-- `G(S^{N-1}_ℂ) = U_N`: the classical affine isometry subgroup of the complex unit sphere is the
full unitary group. -/
theorem classicalAffineIsometrySubgroup_complexSphere (N : ℕ) :
    ClassicalAffineIsometrySubgroup (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) = ⊤ := by
  rw [eq_top_iff]; intro U _ z hz; rw [mem_sphere_zero_iff_norm] at hz; simp [hz]

/-- `G(S^{N-1}_ℝ) = O_N`: the classical affine isometry subgroup of the real unit sphere locus in
`ℂ^N` equals `realOrthogonalSubgroup N`. -/
theorem classicalAffineIsometrySubgroup_realSphere (N : ℕ) :
    ClassicalAffineIsometrySubgroup (ClassicalSphereLocus N (selfAdjointRels N)) =
      realOrthogonalSubgroup N := by
  ext U; refine ⟨fun hU i j ↦ ?_, fun hU z hz ↦ ?_⟩
  · let ej : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single j (1 : ℂ)
    have hej_mem : ej ∈ ClassicalSphereLocus N (selfAdjointRels N) := by
      refine ⟨mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
      · have hsq : ‖ej‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_single j]
          · simp [ej]
          · intro m hm; simp [ej, hm]
        nlinarith [norm_nonneg ej]
      · rintro _ ⟨m, rfl⟩
        simp only [map_sub, map_star, StarPolynomial.lift_X, ej, PiLp.single_apply]
        split_ifs <;> simp
    have hact := (hU ej hej_mem).1.2 _ ⟨i, rfl⟩
    simp only [map_sub, map_star, StarPolynomial.lift_X, unitaryVecAct_apply, ej,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hact
    exact (sub_eq_zero.mp hact).symm
  · have hreal_act (V : Matrix.unitaryGroup (Fin N) ℂ) (hV : V ∈ realOrthogonalSubgroup N) :
        unitaryVecAct V z ∈ ClassicalSphereLocus N (selfAdjointRels N) := by
      refine ⟨by rw [mem_sphere_zero_iff_norm, norm_unitaryVecAct]; exact
        mem_sphere_zero_iff_norm.mp hz.1, ?_⟩
      rintro _ ⟨i, rfl⟩
      simp only [map_sub, map_star, StarPolynomial.lift_X, unitaryVecAct_apply, star_sum,
        star_mul', sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj : z j = star (z j) := by simpa [sub_eq_zero] using hz.2 _ ⟨j, rfl⟩
      rw [hV i j, ← hzj, mul_comm]
    exact ⟨hreal_act U hU, hreal_act U⁻¹ ((realOrthogonalSubgroup N).inv_mem hU)⟩

end ClassicalIsometries

/-! ### 2. Left-slice separation, character slices, and universal affine quantum isometry group -/

section UniversalQuantumIsometry

namespace SpatialTensorProduct

/-- **Left-Slice Point Separation**: if `(ψ ⊗ id) T = 0` for every continuous linear functional
`ψ : StrongDual ℂ A`, then `T = 0` in `SpatialTensorProduct A B`. -/
theorem eq_zero_of_forall_sliceLeft {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    {T : SpatialTensorProduct A B}
    (h : ∀ ψ : StrongDual ℂ A, sliceLeft ψ T = 0) : T = 0 := by
  have h0 : sliceRight (0 : StrongDual ℂ B) (0 : SpatialTensorProduct A B) = 0 := map_zero _
  exact eq_of_forall_slice fun ψ θ ↦ by
    rw [apply_sliceRight_eq_apply_sliceLeft, h ψ, map_zero, map_zero, map_zero]

/-- Continuous linear functional view of a C*-algebra `*`-character `χ : A →⋆ₐ[ℂ] ℂ`. -/
noncomputable def charToStrongDual {A : Type*} [CStarAlgebra A] (χ : A →⋆ₐ[ℂ] ℂ) :
    StrongDual ℂ A :=
  { toLinearMap := χ.toLinearMap
    cont := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      χ.toNonUnitalStarAlgHom }

@[simp]
theorem charToStrongDual_apply {A : Type*} [CStarAlgebra A] (χ : A →⋆ₐ[ℂ] ℂ) (a : A) :
    charToStrongDual χ a = χ a :=
  rfl

/-- Slicing on the left by a `*`-character `χ : A →⋆ₐ[ℂ] ℂ` defines a unital `*`-homomorphism
`SpatialTensorProduct A B →⋆ₐ[ℂ] B`. -/
noncomputable def sliceLeftCharHom {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (χ : A →⋆ₐ[ℂ] ℂ) : SpatialTensorProduct A B →⋆ₐ[ℂ] B :=
  let L := sliceLeft (B := B) (charToStrongDual χ)
  { toFun := L
    map_one' := by
      rw [← tmul_one_one, sliceLeft_tmul, charToStrongDual_apply, map_one, one_smul]
    map_mul' := fun T₁ T₂ ↦ by
      have halg : ∀ t₁ t₂ : A ⊗[ℂ] B,
          L (algHom A B t₁ * algHom A B t₂) = L (algHom A B t₁) * L (algHom A B t₂) :=
        fun t₁ t₂ ↦ by
          refine TensorProduct.inductionOn t₁ (fun a₁ b₁ ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ ?_)
          · refine TensorProduct.inductionOn t₂ (fun a₂ b₂ ↦ ?_) (fun v₁ v₂ hv₁ hv₂ ↦ ?_)
            · simp only [L, algHom_tmul, tmul_mul_tmul, sliceLeft_tmul, charToStrongDual_apply,
                map_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
            · simp only [map_add, mul_add, hv₁, hv₂]
          · simp only [map_add, add_mul, hu₁, hu₂]
      have hleft : ∀ t₁ : A ⊗[ℂ] B,
          L (algHom A B t₁ * T₂) = L (algHom A B t₁) * L T₂ := fun t₁ ↦
        congrFun (DenseRange.equalizer (denseRange_algHom A B)
          (L.continuous.comp (continuous_const.mul continuous_id))
          (continuous_const.mul L.continuous) (funext fun t₂ ↦ halg t₁ t₂)) T₂
      exact congrFun (DenseRange.equalizer (denseRange_algHom A B)
        (L.continuous.comp (continuous_id.mul continuous_const))
        (L.continuous.mul continuous_const) (funext hleft)) T₁
    map_zero' := map_zero L
    map_add' := map_add L
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
        ← tmul_one_one, sliceLeft_tmul, charToStrongDual_apply, map_one, one_smul]
    map_star' := fun T ↦ by
      have halg : ∀ t : A ⊗[ℂ] B, L (star (algHom A B t)) = star (L (algHom A B t)) := fun t ↦ by
        refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
        · simp [L, algHom_tmul, star_tmul, star_smul, map_star]
        · simp only [map_add, star_add, hu, hv]
      exact congrFun (DenseRange.equalizer (denseRange_algHom A B)
        (L.continuous.comp continuous_star) (continuous_star.comp L.continuous)
        (funext halg)) T }

@[simp]
theorem sliceLeftCharHom_tmul {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (χ : A →⋆ₐ[ℂ] ℂ) (a : A) (b : B) :
    sliceLeftCharHom χ (tmul A B a b) = χ a • b :=
  sliceLeft_tmul (charToStrongDual χ) a b

/-- Slicing on the right by a `*`-character `χ : B →⋆ₐ[ℂ] ℂ` defines a unital `*`-homomorphism
`SpatialTensorProduct A B →⋆ₐ[ℂ] A`. -/
noncomputable def sliceRightCharHom {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (χ : B →⋆ₐ[ℂ] ℂ) : SpatialTensorProduct A B →⋆ₐ[ℂ] A :=
  (sliceLeftCharHom χ).comp (swapEquiv A B).toStarAlgHom

@[simp]
theorem sliceRightCharHom_apply {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (χ : B →⋆ₐ[ℂ] ℂ) (T : SpatialTensorProduct A B) :
    sliceRightCharHom χ T = sliceRight (charToStrongDual χ) T := by
  have halg : ∀ t : A ⊗[ℂ] B,
      sliceRightCharHom χ (algHom A B t) = sliceRight (charToStrongDual χ) (algHom A B t) :=
    fun t ↦ by
      refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun u v hu hv ↦ ?_)
      · simp [sliceRightCharHom]
      · simp only [map_add, hu, hv]
  exact congrFun (DenseRange.equalizer (denseRange_algHom A B)
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      (sliceRightCharHom χ).toNonUnitalStarAlgHom)
    (sliceRight (charToStrongDual χ)).continuous (funext halg)) T

theorem sliceRightCharHom_tmul {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (χ : B →⋆ₐ[ℂ] ℂ) (a : A) (b : B) :
    sliceRightCharHom χ (tmul A B a b) = χ b • a := by
  simp [sliceRightCharHom]

end SpatialTensorProduct

private lemma sum_tmul_biunitary_quad {A B : Type} [CStarAlgebra A] [CStarAlgebra B] {N : ℕ}
    (x y : Fin N → A) (a b : Fin N → Fin N → B)
    (hab : ∀ j k, ∑ i, a j i * b k i = if j = k then 1 else 0) (hxy : ∑ j, x j * y j = 1) :
    ∑ i, (∑ j, SpatialTensorProduct.tmul A B (x j) (a j i)) *
      (∑ k, SpatialTensorProduct.tmul A B (y k) (b k i)) = 1 := by
  calc ∑ i, (∑ j, SpatialTensorProduct.tmul A B (x j) (a j i)) *
          (∑ k, SpatialTensorProduct.tmul A B (y k) (b k i))
      = ∑ i, ∑ j, ∑ k, SpatialTensorProduct.tmul A B (x j * y k) (a j i * b k i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [SpatialTensorProduct.tmul_mul_tmul]
    _ = ∑ j, ∑ k, SpatialTensorProduct.tmul A B (x j * y k) (∑ i, a j i * b k i) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (map_sum _ _ _).symm
    _ = 1 := by
          simp_rw [hab]
          have hdiag (j : Fin N) : (∑ k, SpatialTensorProduct.tmul A B (x j * y k)
              (if j = k then 1 else 0)) = SpatialTensorProduct.tmul A B (x j * y j) 1 := by
            rw [Fintype.sum_eq_single j]; · simp
            · intro k hkj; simp [Ne.symm hkj]
          simp_rw [hdiag, ← LinearMap.map_sum₂, hxy, SpatialTensorProduct.tmul_one_one]

/-- Affine coaction candidate generators `X_i = ∑_j x_j ⊗ v_{ji}` in
`SubmanifoldAlgebra N R ⊗_min B` associated to a matrix `v ∈ M_N(B)`. -/
noncomputable def affineSphereTarget {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {B : Type} [CStarAlgebra B] (v : Matrix (Fin N) (Fin N) B) (i : Fin N) :
    SpatialTensorProduct (SubmanifoldAlgebra N R) B :=
  ∑ j : Fin N, SpatialTensorProduct.tmul (SubmanifoldAlgebra N R) B
    (SubmanifoldAlgebra.coord N R j) (v j i)

theorem affineSphereTarget_def {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {B : Type} [CStarAlgebra B] (v : Matrix (Fin N) (Fin N) B) (i : Fin N) :
    affineSphereTarget R v i =
      ∑ j : Fin N, SpatialTensorProduct.tmul (SubmanifoldAlgebra N R) B
        (SubmanifoldAlgebra.coord N R j) (v j i) :=
  rfl

/-- Whenever `v ∈ M_N(B)` is biunitary, `affineSphereTarget R v` automatically satisfies the two
defining quadratic relations of `FreeComplexSphereAlgebra N`. -/
theorem sum_affineSphereTarget_biunitary {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {B : Type} [CStarAlgebra B] {v : Matrix (Fin N) (Fin N) B} (hv : IsBiunitaryMatrix v) :
    (∑ i : Fin N, star (affineSphereTarget R v i) * affineSphereTarget R v i = 1) ∧
      (∑ i : Fin N, affineSphereTarget R v i * star (affineSphereTarget R v i) = 1) := by
  obtain ⟨_, hrow, _, hrow_star⟩ := isBiunitaryMatrix_iff.mp hv
  refine ⟨?_, ?_⟩
  · simp only [affineSphereTarget, star_sum, SpatialTensorProduct.star_tmul]
    exact sum_tmul_biunitary_quad _ _ _ _ hrow_star
      (SubmanifoldAlgebra.sum_star_coord_mul_coord N R)
  · simp only [affineSphereTarget, star_sum, SpatialTensorProduct.star_tmul]
    exact sum_tmul_biunitary_quad _ _ _ _ hrow (SubmanifoldAlgebra.sum_coord_mul_star_coord N R)

/-- Predicate that a biunitary matrix `v ∈ M_N(B)` acts affinely on `SubmanifoldAlgebra N R`, i.e.
annihilates all defining `*`-polynomials `f ∈ R` on `X_i = ∑_j x_j ⊗ v_{ji}`. -/
def IsAffineSphereAction {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {B : Type} [CStarAlgebra B] (v : Matrix (Fin N) (Fin N) B) : Prop :=
  ∀ f ∈ R, StarPolynomial.lift (affineSphereTarget R v) f = 0

/-- Induced C*-algebra affine coaction `Φ : C(X_R) →⋆ₐ[ℂ] C(X_R) ⊗_min B` associated to a biunitary
matrix `v` satisfying `IsAffineSphereAction R v`. -/
noncomputable def liftSphereCoaction {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {B : Type} [CStarAlgebra B] {v : Matrix (Fin N) (Fin N) B}
    (hv : IsBiunitaryMatrix v) (hact : IsAffineSphereAction R v) :
    SubmanifoldAlgebra N R →⋆ₐ[ℂ] SpatialTensorProduct (SubmanifoldAlgebra N R) B :=
  SubmanifoldAlgebra.lift (affineSphereTarget R v)
    (sum_affineSphereTarget_biunitary R hv).1
    (sum_affineSphereTarget_biunitary R hv).2 hact

@[simp]
theorem liftSphereCoaction_coord {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {B : Type} [CStarAlgebra B] {v : Matrix (Fin N) (Fin N) B}
    (hv : IsBiunitaryMatrix v) (hact : IsAffineSphereAction R v) (i : Fin N) :
    liftSphereCoaction hv hact (SubmanifoldAlgebra.coord N R i) = affineSphereTarget R v i :=
  SubmanifoldAlgebra.lift_coord _ _ _ _ i

/-! #### Algebraic coordinate-tensor embedding and universal ideal `affineIsometryIdeal` -/

/-- `i`-th coordinate generator inside `SubmanifoldAlgebra.coordAlgebra N R`. -/
noncomputable def subCoordElem (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) (i : Fin N) :
    SubmanifoldAlgebra.coordAlgebra N R :=
  ⟨SubmanifoldAlgebra.coord N R i, SubmanifoldAlgebra.coord_mem_coordAlgebra N R i⟩

/-- Canonical `*`-homomorphism `(𝒞(X_R) ⊗[ℂ] D) →⋆ₐ[ℂ] (C(X_R) ⊗_min B)` induced by a `*`-morphism
`φ : D →⋆ₐ[ℂ] B`. -/
noncomputable def subCoordTensorHom {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {B : Type} [CStarAlgebra B] (φ : D →⋆ₐ[ℂ] B) :
    SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] D →⋆ₐ[ℂ]
      SpatialTensorProduct (SubmanifoldAlgebra N R) B :=
  let inc : SubmanifoldAlgebra.coordAlgebra N R →⋆ₐ[ℂ] SubmanifoldAlgebra N R :=
    (SubmanifoldAlgebra.coordAlgebra N R).subtype
  let mapAlg := Algebra.TensorProduct.map inc.toAlgHom φ.toAlgHom
  (SpatialTensorProduct.algHom (SubmanifoldAlgebra N R) B).comp
    { toFun := mapAlg
      map_one' := mapAlg.map_one'
      map_mul' := mapAlg.map_mul'
      map_zero' := mapAlg.map_zero'
      map_add' := mapAlg.map_add'
      commutes' := mapAlg.commutes'
      map_star' := fun t ↦ by
        refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun x y hx hy ↦ ?_)
        · simp [mapAlg, TensorProduct.star_tmul, map_star]
        · rw [star_add, map_add, map_add, star_add, hx, hy] }

@[simp]
theorem subCoordTensorHom_tmul {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {B : Type} [CStarAlgebra B] (φ : D →⋆ₐ[ℂ] B)
    (x : SubmanifoldAlgebra.coordAlgebra N R) (d : D) :
    subCoordTensorHom R φ (x ⊗ₜ[ℂ] d) =
      SpatialTensorProduct.tmul (SubmanifoldAlgebra N R) B x.1 (φ d) := by
  change SpatialTensorProduct.algHom (SubmanifoldAlgebra N R) B
    (Algebra.TensorProduct.map (SubmanifoldAlgebra.coordAlgebra N R).subtype.toAlgHom φ.toAlgHom
      (x ⊗ₜ[ℂ] d)) = _
  rw [Algebra.TensorProduct.map_tmul, SpatialTensorProduct.algHom_tmul]; rfl

/-- Whenever `φ : D →⋆ₐ[ℂ] B` is injective, `subCoordTensorHom R φ` is injective. -/
theorem injective_subCoordTensorHom {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {B : Type} [CStarAlgebra B] {φ : D →⋆ₐ[ℂ] B} (hφ : Injective φ) :
    Injective (subCoordTensorHom R φ) := by
  have hinj_alg := SpatialTensorProduct.algHom_injective (SubmanifoldAlgebra N R) B
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl
    (SubmanifoldAlgebra.coordAlgebra N R).toSubalgebra.toSubmodule
  let p : SubmanifoldAlgebra N R →ₗ[ℂ] SubmanifoldAlgebra.coordAlgebra N R :=
    (SubmanifoldAlgebra.coordAlgebra N R).toSubalgebra.toSubmodule.projectionOnto K hK
  have hp : p.comp (SubmanifoldAlgebra.coordAlgebra N R).toSubalgebra.toSubmodule.subtype =
      LinearMap.id := Submodule.projectionOnto_comp_subtype hK
  obtain ⟨q, hq⟩ := φ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hφ)
  have hleft : LeftInverse (TensorProduct.map p q)
      (TensorProduct.map (SubmanifoldAlgebra.coordAlgebra N R).toSubalgebra.toSubmodule.subtype
        φ.toLinearMap) := fun t ↦ by
    change ((TensorProduct.map p q).comp
      (TensorProduct.map (SubmanifoldAlgebra.coordAlgebra N R).toSubalgebra.toSubmodule.subtype
        φ.toLinearMap)) t = t
    rw [← TensorProduct.map_comp, hp, hq, TensorProduct.map_id, LinearMap.id_apply]
  exact hinj_alg.comp hleft.injective

/-- When `φ = id_B`, `subCoordTensorHom R (.id ℂ B)` is injective. -/
theorem injective_subCoordTensorHom_id {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    (B : Type) [CStarAlgebra B] :
    Injective (subCoordTensorHom R (StarAlgHom.id ℂ B)) :=
  injective_subCoordTensorHom R injective_id

/-- Whenever `φ : D →⋆ₐ[ℂ] B` maps `v₀` to `v`, `liftSphereCoaction` sends `𝒞(X_R)` into the image
of `subCoordTensorHom R φ`. -/
theorem exists_subCoordTensor_eq {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {B : Type} [CStarAlgebra B] (φ : D →⋆ₐ[ℂ] B) {v : Matrix (Fin N) (Fin N) B}
    (hv : IsBiunitaryMatrix v) (hact : IsAffineSphereAction R v)
    (v₀ : Matrix (Fin N) (Fin N) D) (hv₀ : ∀ j i : Fin N, φ (v₀ j i) = v j i)
    (x : SubmanifoldAlgebra.coordAlgebra N R) :
    ∃ t : SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] D,
      subCoordTensorHom R φ t = liftSphereCoaction hv hact x.1 := by
  rcases x with ⟨c, hc⟩
  refine StarAlgebra.adjoin_induction
    (p := fun c _ ↦ ∃ t, subCoordTensorHom R φ t = liftSphereCoaction hv hact c) ?_ ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨i, rfl⟩
    refine ⟨∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] v₀ j i, ?_⟩
    rw [map_sum, liftSphereCoaction_coord, affineSphereTarget]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [subCoordElem, hv₀ j i]
  · intro z
    exact ⟨algebraMap ℂ _ z,
      ((subCoordTensorHom R φ).commutes z).trans ((liftSphereCoaction hv hact).commutes z).symm⟩
  · rintro u w _ _ ⟨tu, htu⟩ ⟨tw, htw⟩; exact ⟨tu + tw, by rw [map_add, map_add, htu, htw]⟩
  · rintro u w _ _ ⟨tu, htu⟩ ⟨tw, htw⟩; exact ⟨tu * tw, by rw [map_mul, map_mul, htu, htw]⟩
  · rintro u _ ⟨tu, htu⟩; exact ⟨star tu, by rw [map_star, map_star, htu]⟩

/-- C*-counit identity `(id ⊗ ε) ∘ Φ = id` on `SubmanifoldAlgebra N R`. -/
@[simp]
theorem sliceRightCharHom_counit_comp_liftSphereCoaction {N : ℕ}
    {R : Set (StarPolynomial ℂ (Fin N))} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction R W.u) :
    (SpatialTensorProduct.sliceRightCharHom W.counit).comp
      (liftSphereCoaction W.isBiunitaryMatrix_u hact) = StarAlgHom.id ℂ _ := by
  refine SubmanifoldAlgebra.hom_ext fun i ↦ ?_
  change SpatialTensorProduct.sliceRightCharHom W.counit
      (liftSphereCoaction W.isBiunitaryMatrix_u hact (SubmanifoldAlgebra.coord N R i)) =
    SubmanifoldAlgebra.coord N R i
  rw [liftSphereCoaction_coord, affineSphereTarget, map_sum, Fintype.sum_eq_single i]
  · simp [W.counit_u]
  · intro j hji; simp [W.counit_u, hji]

private lemma eq_zero_of_forall_lid_map {V M : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M] {t : V ⊗[ℂ] M}
    (h : ∀ ω : V →ₗ[ℂ] ℂ, TensorProduct.lid ℂ M (TensorProduct.map ω LinearMap.id t) = 0) :
    t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ V
  have hsum : ∃ (n : ℕ) (v : Fin n → V) (m : Fin n → M), t = ∑ k : Fin n, v k ⊗ₜ[ℂ] m k := by
    refine TensorProduct.inductionOn t (fun v m ↦ ⟨1, fun _ ↦ v, fun _ ↦ m, by simp⟩) ?_
    rintro x y ⟨n₁, v₁, m₁, rfl⟩ ⟨n₂, v₂, m₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append v₁ v₂, Fin.append m₁ m₂, ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  rcases hsum with ⟨n, v, m, rfl⟩
  let S : Finset _ := Finset.univ.biUnion fun k : Fin n ↦ (b.repr (v k)).support
  have hv_exp (k : Fin n) : v k = ∑ idx ∈ S, b.repr (v k) idx • b idx := by
    conv_lhs => rw [← b.linearCombination_repr (v k), Finsupp.linearCombination_apply]
    rw [Finsupp.sum]
    refine Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun k : Fin n ↦ (b.repr (v k)).support) (mem_univ k))
      fun idx _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
  have ht_eq : (∑ k : Fin n, v k ⊗ₜ[ℂ] m k) =
      ∑ idx ∈ S, b idx ⊗ₜ[ℂ] (∑ k : Fin n, b.repr (v k) idx • m k) := by
    conv_lhs => arg 2; ext k; rw [hv_exp k, TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  rw [ht_eq]
  refine Finset.sum_eq_zero fun idx hidx ↦ ?_
  have hcoeff : (∑ k : Fin n, b.repr (v k) idx • m k) = 0 := by
    have hω := h (b.coord idx)
    rw [ht_eq, map_sum, map_sum] at hω
    have hsingle : (∑ j ∈ S, TensorProduct.lid ℂ M
        (TensorProduct.map (b.coord idx) LinearMap.id
          (b j ⊗ₜ[ℂ] ∑ k : Fin n, b.repr (v k) j • m k))) =
        ∑ k : Fin n, b.repr (v k) idx • m k := by
      rw [Finset.sum_eq_single idx]
      · simp
      · intro j _ hj; simp [Module.Basis.coord_apply, Ne.symm hj]
      · intro hnot; exact False.elim (hnot hidx)
    exact hsingle.symm.trans hω
  rw [hcoeff, TensorProduct.tmul_zero]

/-- Universal algebraic coaction polynomial `f(X_0, …, X_{N-1})` in
`𝒞(X_R) ⊗[ℂ] (FreeUnitaryWoronowicz N).coordAlgebra`. -/
noncomputable def univAffineAlgPoly {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    (f : StarPolynomial ℂ (Fin N)) :
    SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] (FreeUnitaryWoronowicz N).coordAlgebra :=
  StarPolynomial.lift
    (fun i ↦ ∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] (FreeUnitaryWoronowicz N).uCoord j i) f

/-- Raw algebraic left-slice generators `I_0(N, R) ⊆ (FreeUnitaryWoronowicz N).coordAlgebra` inside
`FreeUnitaryAlgebra N`. -/
noncomputable def rawAffineSliceSet (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    Set (FreeUnitaryAlgebra N) :=
  {a | ∃ f ∈ R, ∃ ω : SubmanifoldAlgebra.coordAlgebra N R →ₗ[ℂ] ℂ,
    a = (TensorProduct.lid ℂ (FreeUnitaryWoronowicz N).coordAlgebra
      (TensorProduct.map ω LinearMap.id (univAffineAlgPoly R f))).1}

theorem mem_coordAlgebra_of_mem_rawAffineSliceSet {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {a : FreeUnitaryAlgebra N} (ha : a ∈ rawAffineSliceSet N R) :
    a ∈ (FreeUnitaryWoronowicz N).coordAlgebra := by
  rcases ha with ⟨_, _, _, rfl⟩; exact Subtype.prop _

/-- For any `*`-homomorphism `q : FreeUnitaryAlgebra N →⋆ₐ[ℂ] B`, `q` acts affinely on
`SubmanifoldAlgebra N R` iff `q` vanishes on `rawAffineSliceSet N R`. -/
theorem isAffineSphereAction_map_iff {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    {B : Type} [CStarAlgebra B] (q : FreeUnitaryAlgebra N →⋆ₐ[ℂ] B) :
    IsAffineSphereAction R ((FreeUnitaryAlgebra.u N).map q) ↔
      ∀ a ∈ rawAffineSliceSet N R, q a = 0 := by
  let U₀ := FreeUnitaryWoronowicz N
  let q' : U₀.A →⋆ₐ[ℂ] B := q
  let qCoord : U₀.coordAlgebra →⋆ₐ[ℂ] B := q'.comp U₀.coordAlgebra.subtype
  have hlift_eq (f : StarPolynomial ℂ (Fin N)) :
      StarPolynomial.lift (affineSphereTarget R ((FreeUnitaryAlgebra.u N).map q)) f =
        subCoordTensorHom R (StarAlgHom.id ℂ B)
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom (univAffineAlgPoly R f)) := by
    have hhom : (subCoordTensorHom R qCoord).comp
        (StarPolynomial.lift fun i ↦ ∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] U₀.uCoord j i) =
        StarPolynomial.lift (affineSphereTarget R ((FreeUnitaryAlgebra.u N).map q)) := by
      refine StarPolynomial.hom_ext fun i ↦ ?_
      change subCoordTensorHom R qCoord
          ((StarPolynomial.lift fun i ↦ ∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] U₀.uCoord j i)
            (StarPolynomial.X i)) = _
      rw [StarPolynomial.lift_X, StarPolynomial.lift_X, map_sum, affineSphereTarget]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [subCoordTensorHom_tmul]
      rfl
    have hmap : ∀ t : SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] U₀.coordAlgebra,
        subCoordTensorHom R (StarAlgHom.id ℂ B)
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom t) =
          subCoordTensorHom R qCoord t := fun t ↦ by
      refine TensorProduct.inductionOn t (fun x d ↦ ?_) (fun u v hu hv ↦ ?_)
      · simp [Algebra.TensorProduct.map_tmul, subCoordTensorHom_tmul]
      · rw [map_add, map_add, map_add, hu, hv]
    exact (DFunLike.congr_fun hhom f).symm.trans (hmap (univAffineAlgPoly R f)).symm
  have hlid_eq (f : StarPolynomial ℂ (Fin N)) (ω : SubmanifoldAlgebra.coordAlgebra N R →ₗ[ℂ] ℂ) :
      TensorProduct.lid ℂ B
        (TensorProduct.map ω LinearMap.id
          ((Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom)
            (univAffineAlgPoly R f))) =
        q' (TensorProduct.lid ℂ U₀.coordAlgebra
          (TensorProduct.map ω LinearMap.id (univAffineAlgPoly R f))).1 := by
    generalize univAffineAlgPoly R f = t
    refine TensorProduct.inductionOn t (fun x d ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, TensorProduct.lid_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul]
      change ω x • q' d.1 = q' (ω x • d.1); rw [map_smul]
    · simp only [map_add, AddMemClass.coe_add, hu, hv]
  refine ⟨?_, fun hzero f hf ↦ ?_⟩
  · rintro hact _ ⟨f, hf, ω, rfl⟩
    have h0 : Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom
        (univAffineAlgPoly R f) = 0 :=
      (injective_subCoordTensorHom_id R B).eq_iff.mp
        (by rw [← hlift_eq f, hact f hf, map_zero])
    change q' (TensorProduct.lid ℂ U₀.coordAlgebra
      (TensorProduct.map ω LinearMap.id (univAffineAlgPoly R f))).1 = 0
    rw [← hlid_eq f ω, h0, map_zero, map_zero]
  · rw [hlift_eq f]
    suffices h0 : Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom
        (univAffineAlgPoly R f) = 0 by rw [h0, map_zero]
    refine eq_zero_of_forall_lid_map fun ω ↦ ?_
    rw [hlid_eq f ω]; exact hzero _ ⟨f, hf, ω, rfl⟩

/-- Closed antipode-symmetrized Woronowicz ideal `J(N, R) ◁ FreeUnitaryAlgebra N` cutting out the
universal affine quantum isometry group `G^+(X_R) ⊆ U_N^+`. -/
noncomputable def affineIsometryIdeal (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    TwoSidedIdeal (FreeUnitaryAlgebra N) :=
  closedIdealSpan
    (rawAffineSliceSet N R ∪ (FreeUnitaryWoronowicz N).antipodeLin '' rawAffineSliceSet N R)

instance isClosed_affineIsometryIdeal (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    IsClosed (affineIsometryIdeal N R : Set (FreeUnitaryAlgebra N)) :=
  isClosed_closedIdealSpan _

private lemma isClosed_ker_starAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) : IsClosed (TwoSidedIdeal.ker φ : Set A) := by
  have hset : (TwoSidedIdeal.ker φ : Set A) = φ ⁻¹' {0} := by ext a; simp [TwoSidedIdeal.mem_ker]
  rw [hset]
  exact isClosed_singleton.preimage
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous φ.toNonUnitalStarAlgHom)

private lemma mkQuotient_eq_zero_of_mem {N : ℕ} {J : TwoSidedIdeal (FreeUnitaryAlgebra N)}
    [IsClosed (J : Set (FreeUnitaryAlgebra N))] {x : FreeUnitaryAlgebra N} (hx : x ∈ J) :
    FreeUnitaryAlgebra.mkQuotient J x = 0 := by
  change TwoSidedIdeal.Quotient.mkUnitalStarAlgHom J x = (0 : FreeUnitaryAlgebra N ⧸ J)
  rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx

/-- Opposite-algebra functoriality of a unital `*`-homomorphism. -/
def opStarAlgHom {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (q : A →⋆ₐ[ℂ] B) : Aᵐᵒᵖ →⋆ₐ[ℂ] Bᵐᵒᵖ where
  toFun x := MulOpposite.op (q (MulOpposite.unop x))
  map_one' := MulOpposite.unop_injective (map_one q)
  map_mul' _ _ := MulOpposite.unop_injective (map_mul _ _ _)
  map_zero' := MulOpposite.unop_injective (map_zero _)
  map_add' _ _ := MulOpposite.unop_injective (map_add _ _ _)
  commutes' c := MulOpposite.unop_injective (q.commutes c)
  map_star' _ := MulOpposite.unop_injective (map_star _ _)

@[simp]
theorem opStarAlgHom_apply {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (q : A →⋆ₐ[ℂ] B) (x : Aᵐᵒᵖ) :
    opStarAlgHom q x = MulOpposite.op (q (MulOpposite.unop x)) := rfl

lemma affineIsometryIdeal_le_antipodeCand (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    affineIsometryIdeal N R ≤
      TwoSidedIdeal.ker (FreeUnitaryAlgebra.quotientAntipodeCand (affineIsometryIdeal N R)) := by
  let J := affineIsometryIdeal N R
  let U₀ := FreeUnitaryWoronowicz N
  let q' : U₀.A →⋆ₐ[ℂ] FreeUnitaryAlgebra.QuotientAlgebra J := FreeUnitaryAlgebra.mkQuotient J
  have := isClosed_ker_starAlgHom (FreeUnitaryAlgebra.quotientAntipodeCand J)
  have hφ_eq : FreeUnitaryAlgebra.quotientAntipodeCand J =
      (opStarAlgHom q').comp U₀.antipode :=
    FreeUnitaryAlgebra.hom_ext fun i j ↦ by
      change FreeUnitaryAlgebra.quotientAntipodeCand J (FreeUnitaryAlgebra.u N i j) =
        opStarAlgHom q' (U₀.antipode (U₀.u i j))
      rw [FreeUnitaryAlgebra.quotientAntipodeCand_u,
        U₀.antipode_u, opStarAlgHom_apply, MulOpposite.unop_op, map_star]; rfl
  refine closedIdealSpan_le_iff.mpr ?_
  rintro a (ha | ⟨d, hd, rfl⟩)
  · refine (TwoSidedIdeal.mem_ker _).mpr ?_
    change FreeUnitaryAlgebra.quotientAntipodeCand J a = 0
    rw [DFunLike.congr_fun hφ_eq a]
    change MulOpposite.op (FreeUnitaryAlgebra.mkQuotient J (U₀.antipodeLin a)) = 0
    have h0 : FreeUnitaryAlgebra.mkQuotient J (U₀.antipodeLin a) = 0 :=
      mkQuotient_eq_zero_of_mem (J := J)
        (subset_closedIdealSpan
          (rawAffineSliceSet N R ∪ U₀.antipodeLin '' rawAffineSliceSet N R) (Or.inr ⟨a, ha, rfl⟩))
    rw [h0, MulOpposite.op_zero]
  · refine (TwoSidedIdeal.mem_ker _).mpr ?_
    have hdd : U₀.antipodeLin (U₀.antipodeLin d) = d := U₀.antipodeLin_antipodeLin d
    have h0 : FreeUnitaryAlgebra.mkQuotient J (U₀.antipodeLin (U₀.antipodeLin d)) = 0 := by
      rw [hdd]
      exact mkQuotient_eq_zero_of_mem (J := J)
        (subset_closedIdealSpan
          (rawAffineSliceSet N R ∪ U₀.antipodeLin '' rawAffineSliceSet N R) (Or.inl hd))
    exact (DFunLike.congr_fun hφ_eq (U₀.antipodeLin d)).trans
      ((congrArg MulOpposite.op h0).trans MulOpposite.op_zero)

lemma affineIsometryIdeal_le_counitCand (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    affineIsometryIdeal N R ≤ TwoSidedIdeal.ker (FreeUnitaryAlgebra.quotientCounitCand N) := by
  let U₀ := FreeUnitaryWoronowicz N
  have hε_u (j i : Fin N) :
      FreeUnitaryAlgebra.quotientCounitCand N (FreeUnitaryAlgebra.u N j i) =
        if j = i then 1 else 0 :=
    FreeUnitaryAlgebra.quotientCounitCand_u N j i
  have := isClosed_ker_starAlgHom (FreeUnitaryAlgebra.quotientCounitCand N)
  have hε_raw : ∀ d ∈ rawAffineSliceSet N R,
      FreeUnitaryAlgebra.quotientCounitCand N d = 0 := by
    refine (isAffineSphereAction_map_iff R
      (FreeUnitaryAlgebra.quotientCounitCand N)).mp fun f hf ↦ ?_
    have htarget : affineSphereTarget R
          ((FreeUnitaryAlgebra.u N).map (FreeUnitaryAlgebra.quotientCounitCand N)) =
        (SpatialTensorProduct.includeLeft (SubmanifoldAlgebra N R) ℂ ∘
          SubmanifoldAlgebra.coord N R) := by
      ext i; rw [affineSphereTarget, Fintype.sum_eq_single i]
      · simp [Matrix.map_apply, hε_u, SpatialTensorProduct.includeLeft_apply]
      · intro j hji; simp [Matrix.map_apply, hε_u, hji]
    change StarPolynomial.lift (affineSphereTarget R _) f = 0
    rw [htarget]
    have hcomp := StarPolynomial.comp_lift
      (SpatialTensorProduct.includeLeft (SubmanifoldAlgebra N R) ℂ) (SubmanifoldAlgebra.coord N R)
    rw [(DFunLike.congr_fun hcomp f).symm]
    change SpatialTensorProduct.includeLeft (SubmanifoldAlgebra N R) ℂ
      (StarPolynomial.lift (SubmanifoldAlgebra.coord N R) f) = 0
    rw [SubmanifoldAlgebra.lift_coord_eq_zero_of_mem hf, map_zero]
  have hε_S : ∀ a : U₀.A, U₀.counit (U₀.antipodeLin a) = U₀.counit a := by
    let εS : U₀.A →⋆ₐ[ℂ] ℂ :=
      { toFun := fun a ↦ U₀.counit (U₀.antipodeLin a)
        map_one' := by rw [U₀.antipodeLin_one, map_one]
        map_mul' := fun x y ↦ by rw [U₀.antipodeLin_mul, map_mul, mul_comm]
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun x y ↦ by rw [map_add, map_add]
        commutes' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one, map_smul, U₀.antipodeLin_one,
          map_smul, map_one, Algebra.algebraMap_eq_smul_one]
        map_star' := fun x ↦ by rw [U₀.antipodeLin_star, map_star] }
    exact fun a ↦ DFunLike.congr_fun
      (U₀.hom_ext (φ := εS) (ψ := U₀.counit) fun i j ↦ by
        change U₀.counit (U₀.antipodeLin (U₀.u i j)) = U₀.counit (U₀.u i j)
        rw [U₀.antipodeLin_u, map_star, U₀.counit_u j i, U₀.counit_u i j]
        by_cases hij : i = j <;> simp [hij, eq_comm]) a
  refine closedIdealSpan_le_iff.mpr ?_
  rintro a (ha | ⟨d, hd, rfl⟩)
  · exact (TwoSidedIdeal.mem_ker _).mpr (hε_raw a ha)
  · refine (TwoSidedIdeal.mem_ker _).mpr ?_
    have heq_ε : FreeUnitaryAlgebra.quotientCounitCand N = U₀.counit :=
      FreeUnitaryAlgebra.hom_ext fun i j ↦ (hε_u i j).trans (U₀.counit_u i j).symm
    exact (DFunLike.congr_fun heq_ε (U₀.antipodeLin d)).trans
      ((hε_S d).trans ((DFunLike.congr_fun heq_ε d).symm.trans (hε_raw d hd)))

lemma isAffineSphereAction_mkQuotient_affineIsometryIdeal (N : ℕ)
    (R : Set (StarPolynomial ℂ (Fin N))) :
    IsAffineSphereAction R
      ((FreeUnitaryAlgebra.u N).map (FreeUnitaryAlgebra.mkQuotient (affineIsometryIdeal N R))) := by
  rw [isAffineSphereAction_map_iff]; intro a ha
  exact mkQuotient_eq_zero_of_mem (subset_closedIdealSpan _ (Or.inl ha))

private lemma slice_comul_lift_eq_zero {C D B : Type}
    [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
    [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {N : ℕ} (c : Fin N → C) (uD : Fin N → Fin N → D)
    (qCoord : D →⋆ₐ[ℂ] B) (ΔD : D →⋆ₐ[ℂ] D ⊗[ℂ] D)
    (hΔD : ∀ j i : Fin N, ΔD (uD j i) = ∑ k : Fin N, uD j k ⊗ₜ[ℂ] uD k i)
    (ΦAlg : C →⋆ₐ[ℂ] C ⊗[ℂ] B)
    (hΦ : ∀ i : Fin N, ΦAlg (c i) = ∑ j : Fin N, c j ⊗ₜ[ℂ] qCoord (uD j i))
    (f : StarPolynomial ℂ (Fin N))
    (ht_zero : Algebra.TensorProduct.map (AlgHom.id ℂ C) qCoord.toAlgHom
      (StarPolynomial.lift (fun i ↦ ∑ j : Fin N, c j ⊗ₜ[ℂ] uD j i) f) = 0)
    (ω : C →ₗ[ℂ] ℂ) :
    Algebra.TensorProduct.map qCoord.toAlgHom qCoord.toAlgHom
      (ΔD (TensorProduct.lid ℂ D
        (TensorProduct.map ω LinearMap.id
          (StarPolynomial.lift (fun i ↦ ∑ j : Fin N, c j ⊗ₜ[ℂ] uD j i) f)))) = 0 := by
  let q2Alg : D ⊗[ℂ] D →ₐ[ℂ] B ⊗[ℂ] B :=
    Algebra.TensorProduct.map qCoord.toAlgHom qCoord.toAlgHom
  have hq2_star (t : D ⊗[ℂ] D) : q2Alg (star t) = star (q2Alg t) :=
    TensorProduct.inductionOn t
      (fun u₁ u₂ ↦ by simp [q2Alg, TensorProduct.star_tmul, Algebra.TensorProduct.map_tmul,
        map_star])
      fun _ _ hx hy ↦ by rw [star_add, map_add, map_add, star_add, hx, hy]
  let gen0 : Fin N → C ⊗[ℂ] D := fun i ↦ ∑ j : Fin N, c j ⊗ₜ[ℂ] uD j i
  let f1 : C ⊗[ℂ] D →ₐ[ℂ] C ⊗[ℂ] B :=
    Algebra.TensorProduct.map (AlgHom.id ℂ C) qCoord.toAlgHom
  let f2 : C ⊗[ℂ] B →ₐ[ℂ] C ⊗[ℂ] (B ⊗[ℂ] B) :=
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ C B B).toAlgHom.comp
      (Algebra.TensorProduct.map ΦAlg.toAlgHom (AlgHom.id ℂ B))
  let L_alg : C ⊗[ℂ] D →ₐ[ℂ] C ⊗[ℂ] (B ⊗[ℂ] B) := f2.comp f1
  let R_alg : C ⊗[ℂ] D →ₐ[ℂ] C ⊗[ℂ] (B ⊗[ℂ] B) :=
    Algebra.TensorProduct.map (AlgHom.id ℂ C) (q2Alg.comp ΔD.toAlgHom)
  have hstarL (t : C ⊗[ℂ] D) : L_alg (star t) = star (L_alg t) := by
    refine TensorProduct.inductionOn t (fun x w ↦ ?_) (fun _ _ hu hv ↦ ?_)
    · change (Algebra.TensorProduct.assoc ℂ ℂ ℂ C B B) (ΦAlg (star x) ⊗ₜ[ℂ] qCoord (star w)) =
        star ((Algebra.TensorProduct.assoc ℂ ℂ ℂ C B B) (ΦAlg x ⊗ₜ[ℂ] qCoord w))
      rw [map_star, map_star]; generalize ΦAlg x = y
      refine TensorProduct.inductionOn y
        (fun a b ↦ by simp [TensorProduct.star_tmul, Algebra.TensorProduct.assoc_tmul])
        fun _ _ hu hv ↦ by
          rw [star_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add,
            star_add, hu, hv]
    · rw [star_add, map_add, map_add, star_add, hu, hv]
  have hstarR (t : C ⊗[ℂ] D) : R_alg (star t) = star (R_alg t) := by
    refine TensorProduct.inductionOn t (fun x w ↦ ?_) (fun _ _ hu hv ↦ ?_)
    · change star x ⊗ₜ[ℂ] q2Alg (ΔD (star w)) = star (x ⊗ₜ[ℂ] q2Alg (ΔD w))
      rw [map_star ΔD, hq2_star, TensorProduct.star_tmul]
    · rw [star_add, map_add, map_add, star_add, hu, hv]
  let L_star : C ⊗[ℂ] D →⋆ₐ[ℂ] C ⊗[ℂ] (B ⊗[ℂ] B) := { L_alg with map_star' := hstarL }
  let R_star : C ⊗[ℂ] D →⋆ₐ[ℂ] C ⊗[ℂ] (B ⊗[ℂ] B) := { R_alg with map_star' := hstarR }
  have hhom_eq : L_star.comp (StarPolynomial.lift gen0) =
      R_star.comp (StarPolynomial.lift gen0) :=
    StarPolynomial.hom_ext fun i ↦ by
      change L_alg (StarPolynomial.lift gen0 (StarPolynomial.X i)) =
        R_alg (StarPolynomial.lift gen0 (StarPolynomial.X i))
      rw [StarPolynomial.lift_X]; dsimp only [gen0]; rw [map_sum, map_sum]
      have hl : (∑ j : Fin N, L_alg (c j ⊗ₜ[ℂ] uD j i)) =
          ∑ j : Fin N, ∑ k : Fin N, c k ⊗ₜ[ℂ] (qCoord (uD k j) ⊗ₜ[ℂ] qCoord (uD j i)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (Algebra.TensorProduct.assoc ℂ ℂ ℂ C B B).toAlgHom
          (ΦAlg (c j) ⊗ₜ[ℂ] qCoord (uD j i)) = _
        rw [hΦ j, TensorProduct.sum_tmul, map_sum]; rfl
      have hr : (∑ j : Fin N, R_alg (c j ⊗ₜ[ℂ] uD j i)) =
          ∑ j : Fin N, ∑ k : Fin N, c j ⊗ₜ[ℂ] (qCoord (uD j k) ⊗ₜ[ℂ] qCoord (uD k i)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change c j ⊗ₜ[ℂ] q2Alg (ΔD (uD j i)) = _
        rw [hΔD j i, map_sum, TensorProduct.tmul_sum]; rfl
      rw [hl, hr]; exact Finset.sum_comm
  have hLR_poly : L_alg (StarPolynomial.lift gen0 f) = R_alg (StarPolynomial.lift gen0 f) :=
    DFunLike.congr_fun hhom_eq f
  have hL0 : L_alg (StarPolynomial.lift gen0 f) = 0 :=
    (congrArg f2 ht_zero).trans (map_zero f2)
  have hR0 : R_alg (StarPolynomial.lift gen0 f) = 0 := hLR_poly.symm.trans hL0
  let sliceL : C ⊗[ℂ] (B ⊗[ℂ] B) →ₗ[ℂ] B ⊗[ℂ] B :=
    (TensorProduct.lid ℂ (B ⊗[ℂ] B)).toLinearMap.comp (TensorProduct.map ω LinearMap.id)
  have hcomm_lid : ∀ t : C ⊗[ℂ] D,
      sliceL (R_alg t) =
        q2Alg (ΔD (TensorProduct.lid ℂ D (TensorProduct.map ω LinearMap.id t))) := fun t ↦
    TensorProduct.inductionOn t
      (fun x w ↦ by
        change TensorProduct.lid ℂ (B ⊗[ℂ] B)
            (TensorProduct.map ω LinearMap.id (x ⊗ₜ[ℂ] q2Alg (ΔD w))) = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, map_smul, map_smul])
      fun _ _ hu hv ↦ by
        rw [map_add, map_add, hu, hv, map_add, map_add, map_add, map_add]
  exact (hcomm_lid (StarPolynomial.lift gen0 f)).symm.trans
    ((congrArg sliceL hR0).trans (map_zero sliceL))

private lemma raw_and_antipode_comul_eq_zero {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {B : Type} [CStarAlgebra B] (q : (FreeUnitaryWoronowicz N).A →⋆ₐ[ℂ] B)
    (hact : IsAffineSphereAction R (((FreeUnitaryWoronowicz N).u).map q))
    (ΔB : (FreeUnitaryWoronowicz N).A →⋆ₐ[ℂ] SpatialTensorProduct B B)
    (hΔB_u : ∀ i j : Fin N, ΔB ((FreeUnitaryWoronowicz N).u i j) =
      ∑ k : Fin N, SpatialTensorProduct.tmul B B
        (q ((FreeUnitaryWoronowicz N).u i k)) (q ((FreeUnitaryWoronowicz N).u k j)))
    (SJ : B →⋆ₐ[ℂ] Bᵐᵒᵖ)
    (hSJ : ∀ w : (FreeUnitaryWoronowicz N).coordAlgebra,
      MulOpposite.unop (SJ (q w.1)) = q ((FreeUnitaryWoronowicz N).antipodeLin w.1)) :
    (∀ a ∈ rawAffineSliceSet N R, ΔB a = 0) ∧
      (∀ d ∈ rawAffineSliceSet N R, ΔB ((FreeUnitaryWoronowicz N).antipodeLin d) = 0) := by
  let U₀ := FreeUnitaryWoronowicz N
  let SJLin : B →ₗ[ℂ] B := (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap.comp SJ.toLinearMap
  have hSJ_mul (x y : B) : SJLin (x * y) = SJLin y * SJLin x := by
    change MulOpposite.unop (SJ (x * y)) = MulOpposite.unop (SJ y) * MulOpposite.unop (SJ x)
    rw [map_mul, MulOpposite.unop_mul]
  have hSJ_star (x : B) : SJLin (star x) = star (SJLin x) := by
    change MulOpposite.unop (SJ (star x)) = star (MulOpposite.unop (SJ x))
    rw [map_star, MulOpposite.unop_star]
  have hbi_B : IsBiunitaryMatrix (U₀.u.map q) :=
    FreeUnitaryAlgebra.isBiunitaryMatrix_map U₀.isBiunitaryMatrix_u q
  let hex_alg := exists_subCoordTensor_eq (StarAlgHom.id ℂ B) hbi_B hact
    (U₀.u.map q) (fun _ _ ↦ rfl)
  let hinj := injective_subCoordTensorHom_id R B
  let ΦAlg : SubmanifoldAlgebra.coordAlgebra N R →⋆ₐ[ℂ]
      SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] B :=
    { toFun := fun x ↦ (hex_alg x).choose
      map_one' := hinj <| by rw [(hex_alg 1).choose_spec, map_one, Submonoid.coe_one, map_one]
      map_mul' := fun x y ↦ hinj <| by
        rw [(hex_alg (x * y)).choose_spec, map_mul, (hex_alg x).choose_spec,
          (hex_alg y).choose_spec, Submonoid.coe_mul, map_mul]
      map_zero' := hinj <| by
        rw [(hex_alg 0).choose_spec, map_zero, ZeroMemClass.coe_zero, map_zero]
      map_add' := fun x y ↦ hinj <| by
        rw [(hex_alg (x + y)).choose_spec, map_add, (hex_alg x).choose_spec,
          (hex_alg y).choose_spec, AddMemClass.coe_add, map_add]
      commutes' := fun z ↦ hinj <| by
        rw [(hex_alg (algebraMap ℂ _ z)).choose_spec]; simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun x ↦ hinj <| by
        rw [(hex_alg (star x)).choose_spec, map_star, (hex_alg x).choose_spec,
          StarMemClass.coe_star, map_star] }
  have hΦAlg_coord (i : Fin N) :
      ΦAlg (subCoordElem N R i) =
        ∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] q (U₀.u j i) :=
    hinj <| by
      change subCoordTensorHom R (.id ℂ B) (hex_alg (subCoordElem N R i)).choose = _
      rw [(hex_alg _).choose_spec]
      change liftSphereCoaction hbi_B hact (SubmanifoldAlgebra.coord N R i) = _
      rw [liftSphereCoaction_coord, map_sum, affineSphereTarget]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [subCoordTensorHom_tmul]; rfl
  let qCoord : U₀.coordAlgebra →⋆ₐ[ℂ] B := q.comp U₀.coordAlgebra.subtype
  let q2Alg : U₀.coordAlgebra ⊗[ℂ] U₀.coordAlgebra →ₐ[ℂ] B ⊗[ℂ] B :=
    Algebra.TensorProduct.map qCoord.toAlgHom qCoord.toAlgHom
  have hq2_star (t : U₀.coordAlgebra ⊗[ℂ] U₀.coordAlgebra) : q2Alg (star t) = star (q2Alg t) :=
    TensorProduct.inductionOn t
      (fun u₁ u₂ ↦ by
        simp [q2Alg, TensorProduct.star_tmul, Algebra.TensorProduct.map_tmul, map_star])
      fun _ _ hx hy ↦ by rw [star_add, map_add, map_add, star_add, hx, hy]
  have hΔB_coord (w : U₀.coordAlgebra) :
      ΔB w.1 = SpatialTensorProduct.algHom B B (q2Alg (U₀.coordComulStarAlgHom w)) := by
    have h1 : (SpatialTensorProduct.algHom B B).toAlgHom.comp
          (q2Alg.comp U₀.coordComulStarAlgHom.toAlgHom) =
        (ΔB.comp U₀.coordAlgebra.subtype).toAlgHom :=
      U₀.coordAlgebra_algHom_ext
        (fun i j ↦ by
          simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom,
            WoronowiczAlgebra.coordComulStarAlgHom_uCoord, map_sum, q2Alg,
            Algebra.TensorProduct.map_tmul, SpatialTensorProduct.algHom_tmul]
          exact (hΔB_u i j).symm)
        (fun i j ↦ by
          change SpatialTensorProduct.algHom B B
              (q2Alg (U₀.coordComulStarAlgHom (star (U₀.uCoord i j)))) =
            ΔB (star (U₀.u i j))
          rw [map_star U₀.coordComulStarAlgHom, hq2_star, map_star, map_star,
            WoronowiczAlgebra.coordComulStarAlgHom_uCoord, map_sum, map_sum, hΔB_u]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [q2Alg]
          rw [Algebra.TensorProduct.map_tmul, SpatialTensorProduct.algHom_tmul]; rfl)
    exact (DFunLike.congr_fun h1 w).symm
  have hraw_comul : ∀ d : U₀.A, (hd : d ∈ rawAffineSliceSet N R) →
      q2Alg (U₀.coordComulStarAlgHom ⟨d, mem_coordAlgebra_of_mem_rawAffineSliceSet hd⟩) = 0 := by
    rintro _ ⟨f, hf, ω, rfl⟩
    have ht_zero : Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom
        (univAffineAlgPoly R f) = 0 := by
      apply hinj
      have heq : subCoordTensorHom R (.id ℂ B)
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom (univAffineAlgPoly R f)) =
          StarPolynomial.lift (affineSphereTarget R (U₀.u.map q)) f := by
        have hhom : (subCoordTensorHom R qCoord).comp
            (StarPolynomial.lift fun i ↦ ∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] U₀.uCoord j i) =
            StarPolynomial.lift (affineSphereTarget R (U₀.u.map q)) :=
          StarPolynomial.hom_ext fun i ↦ by
            change subCoordTensorHom R qCoord
              ((StarPolynomial.lift fun i ↦ ∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] U₀.uCoord j i)
                (StarPolynomial.X i)) = _
            rw [StarPolynomial.lift_X, StarPolynomial.lift_X, map_sum, affineSphereTarget]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [subCoordTensorHom_tmul]; rfl
        have hmap : ∀ t, subCoordTensorHom R (.id ℂ B)
            (Algebra.TensorProduct.map (AlgHom.id ℂ _) qCoord.toAlgHom t) =
            subCoordTensorHom R qCoord t := fun t ↦
          TensorProduct.inductionOn t
            (fun _ _ ↦ by simp [Algebra.TensorProduct.map_tmul, subCoordTensorHom_tmul])
            fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]
        exact (hmap _).trans (DFunLike.congr_fun hhom f)
      rw [heq, hact f hf]; exact (map_zero _).symm
    exact slice_comul_lift_eq_zero (subCoordElem N R) U₀.uCoord qCoord U₀.coordComulStarAlgHom
      U₀.coordComulStarAlgHom_uCoord ΦAlg hΦAlg_coord f ht_zero ω
  let flipSJ : B ⊗[ℂ] B →ₗ[ℂ] B ⊗[ℂ] B :=
    (TensorProduct.comm ℂ B B).toLinearMap.comp (TensorProduct.map SJLin SJLin)
  have hflip_mul (z₁ z₂ : B ⊗[ℂ] B) : flipSJ z₂ * flipSJ z₁ = flipSJ (z₁ * z₂) := by
    refine TensorProduct.inductionOn z₁ (fun a₁ a₂ ↦ ?_) (fun _ _ hx hy ↦ by
      simp only [map_add, mul_add, add_mul, hx, hy])
    refine TensorProduct.inductionOn z₂ (fun b₁ b₂ ↦ ?_) (fun _ _ hx hy ↦ by
      simp only [map_add, add_mul, mul_add, hx, hy])
    dsimp only [flipSJ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.comm_tmul,
      hSJ_mul, hSJ_mul]
  have hflip_star (z : B ⊗[ℂ] B) : star (flipSJ z) = flipSJ (star z) :=
    TensorProduct.inductionOn z
      (fun a₁ a₂ ↦ by
        change star (SJLin a₂) ⊗ₜ[ℂ] star (SJLin a₁) = SJLin (star a₂) ⊗ₜ[ℂ] SJLin (star a₁)
        rw [hSJ_star, hSJ_star])
      fun _ _ hx hy ↦ by rw [map_add, star_add, star_add, map_add, hx, hy]
  have hq2_sd_all (x : U₀.A) (hx : x ∈ U₀.coordAlgebra) :
      q2Alg (U₀.coordComulStarAlgHom ⟨U₀.antipodeLin x, U₀.antipodeLin_mem_coordAlgebra hx⟩) =
        flipSJ (q2Alg (U₀.coordComulStarAlgHom ⟨x, hx⟩)) := by
    refine StarAlgebra.adjoin_induction
      (p := fun x hx ↦
        q2Alg (U₀.coordComulStarAlgHom ⟨U₀.antipodeLin x, U₀.antipodeLin_mem_coordAlgebra hx⟩) =
          flipSJ (q2Alg (U₀.coordComulStarAlgHom ⟨x, hx⟩))) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, j, rfl⟩
      have hsu : (⟨U₀.antipodeLin (U₀.u i j), U₀.antipodeLin_mem_coordAlgebra
          (StarAlgebra.subset_adjoin ℂ _ ⟨i, j, rfl⟩)⟩ : U₀.coordAlgebra) =
          star (U₀.uCoord j i) := Subtype.ext (U₀.antipodeLin_u i j)
      have hu : (⟨U₀.u i j, StarAlgebra.subset_adjoin ℂ _ ⟨i, j, rfl⟩⟩ : U₀.coordAlgebra) =
          U₀.uCoord i j := rfl
      rw [hsu, hu, map_star U₀.coordComulStarAlgHom, hq2_star,
        WoronowiczAlgebra.coordComulStarAlgHom_uCoord,
        WoronowiczAlgebra.coordComulStarAlgHom_uCoord, map_sum, map_sum, star_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change star (q (U₀.u j k)) ⊗ₜ[ℂ] star (q (U₀.u k i)) =
        MulOpposite.unop (SJ (q (U₀.uCoord k j).1)) ⊗ₜ[ℂ]
          MulOpposite.unop (SJ (q (U₀.uCoord i k).1))
      rw [hSJ (U₀.uCoord k j), hSJ (U₀.uCoord i k)]
      change _ = q (U₀.antipodeLin (U₀.u k j)) ⊗ₜ[ℂ] q (U₀.antipodeLin (U₀.u i k))
      rw [U₀.antipodeLin_u, U₀.antipodeLin_u, map_star, map_star]
    · intro c
      have hc1 : q2Alg (U₀.coordComulStarAlgHom ⟨U₀.antipodeLin (algebraMap ℂ U₀.A c),
          U₀.antipodeLin_mem_coordAlgebra (Subalgebra.algebraMap_mem _ c)⟩) =
          algebraMap ℂ (B ⊗[ℂ] B) c := by
        have heq : (⟨U₀.antipodeLin (algebraMap ℂ U₀.A c),
            U₀.antipodeLin_mem_coordAlgebra (Subalgebra.algebraMap_mem _ c)⟩ : U₀.coordAlgebra) =
            algebraMap ℂ U₀.coordAlgebra c := by
          apply Subtype.ext
          change U₀.antipodeLin (algebraMap ℂ U₀.A c) = algebraMap ℂ U₀.A c
          rw [Algebra.algebraMap_eq_smul_one, map_smul, U₀.antipodeLin_one]
        exact (congrArg (fun w ↦ q2Alg (U₀.coordComulStarAlgHom w)) heq).trans
          ((congrArg q2Alg (U₀.coordComulStarAlgHom.commutes c)).trans (q2Alg.commutes c))
      have hc2 : flipSJ (q2Alg (U₀.coordComulStarAlgHom (algebraMap ℂ U₀.coordAlgebra c))) =
          algebraMap ℂ (B ⊗[ℂ] B) c := by
        have hstep : q2Alg (U₀.coordComulStarAlgHom (algebraMap ℂ U₀.coordAlgebra c)) =
            c • (1 : B ⊗[ℂ] B) :=
          (congrArg q2Alg (U₀.coordComulStarAlgHom.commutes c)).trans
            ((q2Alg.commutes c).trans (Algebra.algebraMap_eq_smul_one c))
        have hflip1 : flipSJ (1 : B ⊗[ℂ] B) = 1 := by
          change MulOpposite.unop (SJ 1) ⊗ₜ[ℂ] MulOpposite.unop (SJ 1) = 1
          rw [map_one, MulOpposite.unop_one]; rfl
        exact (congrArg flipSJ hstep).trans
          ((map_smul flipSJ c 1).trans ((congrArg (c • ·) hflip1).trans
            (Algebra.algebraMap_eq_smul_one c).symm))
      exact hc1.trans hc2.symm
    · intro u v hu hv ihu ihv
      let u' : U₀.coordAlgebra := ⟨u, hu⟩
      let v' : U₀.coordAlgebra := ⟨v, hv⟩
      let su : U₀.coordAlgebra := ⟨U₀.antipodeLin u, U₀.antipodeLin_mem_coordAlgebra hu⟩
      let sv : U₀.coordAlgebra := ⟨U₀.antipodeLin v, U₀.antipodeLin_mem_coordAlgebra hv⟩
      have h1 : (⟨U₀.antipodeLin (u + v),
          U₀.antipodeLin_mem_coordAlgebra (add_mem hu hv)⟩ : U₀.coordAlgebra) = su + sv :=
        Subtype.ext (map_add U₀.antipodeLin u v)
      calc q2Alg (U₀.coordComulStarAlgHom ⟨U₀.antipodeLin (u + v), _⟩)
          = q2Alg (U₀.coordComulStarAlgHom (su + sv)) :=
              congrArg (fun w ↦ q2Alg (U₀.coordComulStarAlgHom w)) h1
        _ = q2Alg (U₀.coordComulStarAlgHom su) + q2Alg (U₀.coordComulStarAlgHom sv) := by
              rw [map_add, map_add]
        _ = flipSJ (q2Alg (U₀.coordComulStarAlgHom u')) +
              flipSJ (q2Alg (U₀.coordComulStarAlgHom v')) := congrArg₂ (· + ·) ihu ihv
        _ = flipSJ (q2Alg (U₀.coordComulStarAlgHom (u' + v'))) := by
              rw [map_add, map_add, map_add]
    · intro u v hu hv ihu ihv
      let u' : U₀.coordAlgebra := ⟨u, hu⟩
      let v' : U₀.coordAlgebra := ⟨v, hv⟩
      let su : U₀.coordAlgebra := ⟨U₀.antipodeLin u, U₀.antipodeLin_mem_coordAlgebra hu⟩
      let sv : U₀.coordAlgebra := ⟨U₀.antipodeLin v, U₀.antipodeLin_mem_coordAlgebra hv⟩
      have h1 : (⟨U₀.antipodeLin (u * v),
          U₀.antipodeLin_mem_coordAlgebra (mul_mem hu hv)⟩ : U₀.coordAlgebra) = sv * su :=
        Subtype.ext (U₀.antipodeLin_mul u v)
      calc q2Alg (U₀.coordComulStarAlgHom ⟨U₀.antipodeLin (u * v), _⟩)
          = q2Alg (U₀.coordComulStarAlgHom (sv * su)) :=
              congrArg (fun w ↦ q2Alg (U₀.coordComulStarAlgHom w)) h1
        _ = q2Alg (U₀.coordComulStarAlgHom sv) * q2Alg (U₀.coordComulStarAlgHom su) := by
              rw [map_mul, map_mul]
        _ = flipSJ (q2Alg (U₀.coordComulStarAlgHom v')) *
              flipSJ (q2Alg (U₀.coordComulStarAlgHom u')) := congrArg₂ (· * ·) ihv ihu
        _ = flipSJ (q2Alg (U₀.coordComulStarAlgHom (u' * v'))) := by
              rw [map_mul, map_mul, hflip_mul]
    · intro u hu ihu
      let u' : U₀.coordAlgebra := ⟨u, hu⟩
      let su : U₀.coordAlgebra := ⟨U₀.antipodeLin u, U₀.antipodeLin_mem_coordAlgebra hu⟩
      have h1 : (⟨U₀.antipodeLin (star u),
          U₀.antipodeLin_mem_coordAlgebra (star_mem hu)⟩ : U₀.coordAlgebra) = star su :=
        Subtype.ext (U₀.antipodeLin_star u)
      calc q2Alg (U₀.coordComulStarAlgHom ⟨U₀.antipodeLin (star u), _⟩)
          = q2Alg (U₀.coordComulStarAlgHom (star su)) :=
              congrArg (fun w ↦ q2Alg (U₀.coordComulStarAlgHom w)) h1
        _ = star (q2Alg (U₀.coordComulStarAlgHom su)) := by
              rw [map_star U₀.coordComulStarAlgHom, hq2_star]
        _ = star (flipSJ (q2Alg (U₀.coordComulStarAlgHom u'))) := congrArg star ihu
        _ = flipSJ (q2Alg (U₀.coordComulStarAlgHom (star u'))) := by
              rw [hflip_star, map_star U₀.coordComulStarAlgHom, hq2_star]
  refine ⟨fun a ha ↦ ?_, fun d hd ↦ ?_⟩
  · rw [hΔB_coord ⟨a, mem_coordAlgebra_of_mem_rawAffineSliceSet ha⟩, hraw_comul a ha, map_zero]
  · have hd_mem := mem_coordAlgebra_of_mem_rawAffineSliceSet hd
    rw [hΔB_coord ⟨U₀.antipodeLin d, U₀.antipodeLin_mem_coordAlgebra hd_mem⟩,
      hq2_sd_all d hd_mem, hraw_comul d hd, map_zero, map_zero]

lemma affineIsometryIdeal_le_comulCand (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    affineIsometryIdeal N R ≤
      TwoSidedIdeal.ker (FreeUnitaryAlgebra.quotientComulCand (affineIsometryIdeal N R)) := by
  let J := affineIsometryIdeal N R
  let U₀ := FreeUnitaryWoronowicz N
  let q : U₀.A →⋆ₐ[ℂ] FreeUnitaryAlgebra.QuotientAlgebra J := FreeUnitaryAlgebra.mkQuotient J
  let ΔJ : U₀.A →⋆ₐ[ℂ]
      SpatialTensorProduct (FreeUnitaryAlgebra.QuotientAlgebra J)
        (FreeUnitaryAlgebra.QuotientAlgebra J) :=
    FreeUnitaryAlgebra.quotientComulCand J
  have := isClosed_ker_starAlgHom (FreeUnitaryAlgebra.quotientComulCand J)
  let SJ : FreeUnitaryAlgebra.QuotientAlgebra J →⋆ₐ[ℂ]
      (FreeUnitaryAlgebra.QuotientAlgebra J)ᵐᵒᵖ :=
    TwoSidedIdeal.Quotient.liftUnitalStarAlgHom J (FreeUnitaryAlgebra.quotientAntipodeCand J)
      fun a ha ↦ (TwoSidedIdeal.mem_ker _).mp (affineIsometryIdeal_le_antipodeCand N R ha)
  have hSJ (w : U₀.coordAlgebra) : MulOpposite.unop (SJ (q w.1)) = q (U₀.antipodeLin w.1) := by
    have hcomp : SJ.comp (FreeUnitaryAlgebra.mkQuotient J) =
        FreeUnitaryAlgebra.quotientAntipodeCand J :=
      TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom J _ _
    have heq : FreeUnitaryAlgebra.quotientAntipodeCand J = (opStarAlgHom q).comp U₀.antipode :=
      FreeUnitaryAlgebra.hom_ext fun i j ↦ by
        change FreeUnitaryAlgebra.quotientAntipodeCand J (FreeUnitaryAlgebra.u N i j) =
          opStarAlgHom q (U₀.antipode (U₀.u i j))
        rw [FreeUnitaryAlgebra.quotientAntipodeCand_u,
          U₀.antipode_u, opStarAlgHom_apply, MulOpposite.unop_op, map_star]; rfl
    exact congrArg MulOpposite.unop
      ((DFunLike.congr_fun hcomp w.1).trans (DFunLike.congr_fun heq w.1))
  obtain ⟨h₁, h₂⟩ := raw_and_antipode_comul_eq_zero q
    (isAffineSphereAction_mkQuotient_affineIsometryIdeal N R) ΔJ
    (fun i j ↦ FreeUnitaryAlgebra.lift_u _ _ i j) SJ hSJ
  refine closedIdealSpan_le_iff.mpr ?_
  rintro a (ha | ⟨d, hd, rfl⟩)
  · exact (TwoSidedIdeal.mem_ker _).mpr (h₁ a ha)
  · exact (TwoSidedIdeal.mem_ker _).mpr (h₂ d hd)

/-- **Universal Affine Quantum Isometry Woronowicz Algebra** `C(G^+(X_R)) = C(U_N^+) ⧸ J(N, R)`
of an algebraic submanifold `X_R ⊆ S^{N-1}_{ℂ,+}` (Theorem 16.27). -/
noncomputable def AffineQuantumIsometryWoronowicz (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    WoronowiczAlgebra.{0} N :=
  FreeUnitaryAlgebra.quotientWoronowicz (affineIsometryIdeal N R)
    (affineIsometryIdeal_le_comulCand N R)
    (affineIsometryIdeal_le_counitCand N R)
    (affineIsometryIdeal_le_antipodeCand N R)

/-- Canonical surjective quotient `C(U_N^+) →⋆ₐ[ℂ] C(G^+(X_R))`. -/
noncomputable def mkAffineIsometry (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    FreeUnitaryAlgebra N →⋆ₐ[ℂ] (AffineQuantumIsometryWoronowicz N R).A :=
  FreeUnitaryAlgebra.mkQuotient (affineIsometryIdeal N R)

/-- Universal affine C*-coaction `Φ : C(X_R) →⋆ₐ[ℂ] C(X_R) ⊗_min C(G^+(X_R))`. -/
noncomputable def universalSphereCoaction (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    SubmanifoldAlgebra N R →⋆ₐ[ℂ]
      SpatialTensorProduct (SubmanifoldAlgebra N R) (AffineQuantumIsometryWoronowicz N R).A :=
  liftSphereCoaction (AffineQuantumIsometryWoronowicz N R).isBiunitaryMatrix_u
    (isAffineSphereAction_mkQuotient_affineIsometryIdeal N R)

/-- **Universal Property of `G^+(X_R)`**: for any Woronowicz algebra `W` of size `N` equipped with a
coordinate-preserving `*`-homomorphism `q : C(U_N^+) →⋆ₐ[ℂ] W.A` (`q(u_{ij}) = W.u_{ij}`) such that
`W` acts affinely on `SubmanifoldAlgebra N R`, `q` factors uniquely through
`AffineQuantumIsometryWoronowicz N R`. -/
noncomputable def affineIsometryLift {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (q : FreeUnitaryAlgebra N →⋆ₐ[ℂ] W.A)
    (hq : ∀ i j : Fin N, q (FreeUnitaryAlgebra.u N i j) = W.u i j)
    (hact : IsAffineSphereAction R W.u) :
    (AffineQuantumIsometryWoronowicz N R).A →⋆ₐ[ℂ] W.A :=
  TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (affineIsometryIdeal N R) q (fun a ha ↦ by
    let U₀ := FreeUnitaryWoronowicz N
    let q' : U₀.A →⋆ₐ[ℂ] W.A := q
    have := isClosed_ker_starAlgHom q
    have hmap_u : (FreeUnitaryAlgebra.u N).map q = W.u := Matrix.ext hq
    have hraw : ∀ d ∈ rawAffineSliceSet N R, q d = 0 :=
      (isAffineSphereAction_map_iff R q).mp (hmap_u.symm ▸ hact)
    have hS_comm : ∀ x : FreeUnitaryAlgebra N, q (U₀.antipodeLin x) = W.antipodeLin (q x) := by
      have heq : (opStarAlgHom q').comp U₀.antipode = W.antipode.comp q' :=
        FreeUnitaryAlgebra.hom_ext fun i j ↦ by
          change opStarAlgHom q' (U₀.antipode (U₀.u i j)) =
            W.antipode (q (FreeUnitaryAlgebra.u N i j))
          rw [U₀.antipode_u, opStarAlgHom_apply, MulOpposite.unop_op, map_star]
          change MulOpposite.op (star (q (FreeUnitaryAlgebra.u N j i))) = _
          rw [hq j i, hq i j, W.antipode_u]
      exact fun x ↦ congrArg MulOpposite.unop (DFunLike.congr_fun heq x)
    have hle : affineIsometryIdeal N R ≤ TwoSidedIdeal.ker q := by
      refine closedIdealSpan_le_iff.mpr ?_
      rintro x (hx | ⟨d, hd, rfl⟩)
      · exact (TwoSidedIdeal.mem_ker q).mpr (hraw x hx)
      · exact (TwoSidedIdeal.mem_ker q).mpr ((hS_comm d).trans ((congrArg W.antipodeLin
          (hraw d hd)).trans (map_zero W.antipodeLin)))
    exact (TwoSidedIdeal.mem_ker q).mp (hle ha))

@[simp]
theorem affineIsometryLift_u {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (q : FreeUnitaryAlgebra N →⋆ₐ[ℂ] W.A)
    (hq : ∀ i j : Fin N, q (FreeUnitaryAlgebra.u N i j) = W.u i j)
    (hact : IsAffineSphereAction R W.u) (i j : Fin N) :
    affineIsometryLift q hq hact ((AffineQuantumIsometryWoronowicz N R).u i j) = W.u i j := by
  have hcomp : (affineIsometryLift q hq hact).comp (mkAffineIsometry N R) = q :=
    TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom _ q _
  exact (DFunLike.congr_fun hcomp (FreeUnitaryAlgebra.u N i j)).trans (hq i j)

end UniversalQuantumIsometry

end CStarAlgebra
