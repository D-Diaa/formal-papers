module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.BasicSphereIsometries

/-!
# First-Row Quantum Spheres, Weingarten Integration, and Ergodic Faithfulness

This module develops affine coaction coassociativity, first-row quantum spheres inside Woronowicz
algebras, the canonical sphere Haar state, the Sphere Weingarten Formula, ergodicity, uniqueness of
coaction-invariant functionals, faithfulness on the dense coordinate `*`-algebra, and the algebraic
identification `𝒞(S) ≃⋆ₐ[ℂ] 𝒞(S_U)` across all four basic spheres:

1. **Coordinate coaction and coassociativity**: restricts `liftSphereCoaction` to the algebraic
   coordinate `*`-homomorphism `coordSphereCoaction : 𝒞(X_R) →⋆ₐ[ℂ] 𝒞(X_R) ⊗[ℂ] 𝒜_U`, proves
   algebraic coassociativity `(Φ_alg ⊗ id) ∘ Φ_alg = (id ⊗ Δ_alg) ∘ Φ_alg`
   (`coordSphereCoaction_coassoc`), and deduces C*-slice coassociativity
   `(id ⊗ φ)(Φ((id ⊗ ψ)(Φ x))) = (id ⊗ (φ ⋆ ψ))(Φ x)` (`sliceRight_liftSphereCoaction_sliceRight`).
2. **First-row quantum spheres and sphere Haar state**: for `[NeZero N]` when the first row `W.u 0`
   annihilates `R`, constructs `firstRowHom : C(X_R) →⋆ₐ[ℂ] W.A` (`α(x_i) = u_{0,i}`),
   `firstRowCoordAlgebra W` (`𝒞(S_U)`), `firstRowCStarSubalgebra W` (`C(S_U)`), and
   `sphereHaarState W hrow0 = W.haarState ∘ α`, proving the coaction intertwining diagram
   `(α ⊗ id) ∘ Φ = Δ ∘ α`, surjectivity onto `𝒞(S_U)`, norm-closure range `C(S_U)`, statehood,
   traciality, and left coaction invariance.
3. **Sphere Weingarten, ergodicity, invariant-trace uniqueness, and coordinate faithfulness**:
   proves `sphere_weingarten_formula_of_isEasy`,
   `sliceRight_haarState_liftSphereCoaction_of_isEasy`,
   `eq_sphereHaarState_of_sliceLeft_invariant`, Gram–Schmidt orthonormalization in `W.coordAlgebra`
   (`exists_haar_orthonormal_span_tuple`), faithfulness of `sphereHaarState` on `𝒞(X_R)`
   `sphereHaarState` on `𝒞(X_R)`
   (`sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic`), and the coordinate `*`-isomorphism
   `firstRowCoordEquivOfErgodic : 𝒞(X_R) ≃⋆ₐ[ℂ] 𝒞(S_U)`, instantiated for
   `(S^{N-1}_{ℂ,+}, U_N^+)`, `(S^{N-1}_{ℝ,+}, O_N^+)`, `(S^{N-1}_ℂ, U_N)`, and
   `(S^{N-1}_ℝ, O_N)`.

## Main declarations

- `CStarAlgebra.coordSphereCoaction`, `CStarAlgebra.coordSphereCoaction_coassoc`,
  `CStarAlgebra.sliceRight_liftSphereCoaction_sliceRight`: algebraic coordinate coaction and
  coassociativity.
- `CStarAlgebra.firstRowHom`, `CStarAlgebra.firstRowCoordAlgebra`,
  `CStarAlgebra.firstRowCStarSubalgebra`, `CStarAlgebra.sphereHaarState`,
  `CStarAlgebra.firstRowHom_sliceRight_liftSphereCoaction`,
  `CStarAlgebra.sliceLeft_sphereHaarState_liftSphereCoaction`: first-row morphism, first-row sphere
  algebras, canonical sphere Haar state, and coaction diagram.
- `CStarAlgebra.sphere_weingarten_formula_of_isEasy`,
  `CStarAlgebra.sliceRight_haarState_liftSphereCoaction_of_isEasy`,
  `CStarAlgebra.eq_sphereHaarState_of_sliceLeft_invariant`,
  `CStarAlgebra.sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic`,
  `CStarAlgebra.firstRowCoordEquivOfErgodic`: general Sphere Weingarten Formula, ergodicity,
  uniqueness of invariant functionals, coordinate faithfulness, and `𝒞(X_R) ≃⋆ₐ[ℂ] 𝒞(S_U)`.
- `CStarAlgebra.freeComplexSphere_weingarten`, `CStarAlgebra.freeRealSphere_weingarten`,
  `CStarAlgebra.classicalComplexSphere_weingarten`, `CStarAlgebra.classicalRealSphere_weingarten`,
  `CStarAlgebra.freeComplexSphereFirstRowCoordEquiv`,
  `CStarAlgebra.freeRealSphereFirstRowCoordEquiv`,
  `CStarAlgebra.classicalComplexSphereFirstRowCoordEquiv`,
  `CStarAlgebra.classicalRealSphereFirstRowCoordEquiv`: four basic sphere corollaries.
-/

@[expose] public section

open Finset Function Set Topology TauCeti
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Pointwise TensorProduct

namespace CStarAlgebra

/-! ### 1. Coordinate coaction, coassociativity, first-row spheres, and sphere Haar state -/

section CoactionAndFirstRow

/-- Continuous linear map wrapper of `liftSphereCoaction`. -/
noncomputable def liftSphereCoactionCLM {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {B : Type} [CStarAlgebra B] {v : Matrix (Fin N) (Fin N) B}
    (hv : IsBiunitaryMatrix v) (hact : IsAffineSphereAction R v) :
    SubmanifoldAlgebra N R →L[ℂ] SpatialTensorProduct (SubmanifoldAlgebra N R) B :=
  { toLinearMap := (liftSphereCoaction hv hact).toLinearMap
    cont := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      (liftSphereCoaction hv hact).toNonUnitalStarAlgHom }

@[simp]
theorem liftSphereCoactionCLM_apply {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {B : Type} [CStarAlgebra B] {v : Matrix (Fin N) (Fin N) B}
    (hv : IsBiunitaryMatrix v) (hact : IsAffineSphereAction R v) (x : SubmanifoldAlgebra N R) :
    liftSphereCoactionCLM hv hact x = liftSphereCoaction hv hact x := rfl

/-- Continuous linear maps out of `SubmanifoldAlgebra N R` are uniquely determined on the dense
coordinate `*`-subalgebra `SubmanifoldAlgebra.coordAlgebra N R`. -/
theorem clm_ext_submanifoldCoord {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : SubmanifoldAlgebra N R →L[ℂ] E}
    (h : ∀ x ∈ SubmanifoldAlgebra.coordAlgebra N R, F x = G x) : F = G := by
  ext x
  refine (isClosed_eq F.continuous G.continuous).closure_subset_iff.mpr h ?_
  rw [← StarSubalgebra.topologicalClosure_coe, SubmanifoldAlgebra.topologicalClosure_coordAlgebra]
  trivial

/-- Raw underlying map of `coordSphereCoaction`. -/
noncomputable def coordSphereCoactionFun {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (x : SubmanifoldAlgebra.coordAlgebra N R) :
    SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] W.coordAlgebra :=
  (exists_subCoordTensor_eq W.coordAlgebra.subtype W.isBiunitaryMatrix_u hact
    (Matrix.of W.uCoord) (fun _ _ ↦ rfl) x).choose

lemma subCoordTensorHom_coordSphereCoactionFun {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (x : SubmanifoldAlgebra.coordAlgebra N R) :
    subCoordTensorHom R W.coordAlgebra.subtype (coordSphereCoactionFun hact x) =
      liftSphereCoaction W.isBiunitaryMatrix_u hact x.1 :=
  (exists_subCoordTensor_eq W.coordAlgebra.subtype W.isBiunitaryMatrix_u hact
    (Matrix.of W.uCoord) (fun _ _ ↦ rfl) x).choose_spec

lemma injective_subCoordTensorHom_coordAlgebra {N : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    (W : WoronowiczAlgebra.{0} N) :
    Injective (subCoordTensorHom R W.coordAlgebra.subtype) :=
  injective_subCoordTensorHom R (fun _ _ h ↦ Subtype.ext h)

lemma coordSphereCoactionFun_one {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u) :
    coordSphereCoactionFun hact 1 = 1 :=
  injective_subCoordTensorHom_coordAlgebra R W <| by
    rw [subCoordTensorHom_coordSphereCoactionFun, map_one, Submonoid.coe_one, map_one]

lemma coordSphereCoactionFun_mul {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (x y : SubmanifoldAlgebra.coordAlgebra N R) :
    coordSphereCoactionFun hact (x * y) =
      coordSphereCoactionFun hact x * coordSphereCoactionFun hact y :=
  injective_subCoordTensorHom_coordAlgebra R W <| by
    rw [subCoordTensorHom_coordSphereCoactionFun, map_mul,
      subCoordTensorHom_coordSphereCoactionFun, subCoordTensorHom_coordSphereCoactionFun,
      Submonoid.coe_mul, map_mul]

lemma coordSphereCoactionFun_zero {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u) :
    coordSphereCoactionFun hact 0 = 0 :=
  injective_subCoordTensorHom_coordAlgebra R W <| by
    rw [subCoordTensorHom_coordSphereCoactionFun, map_zero, ZeroMemClass.coe_zero, map_zero]

lemma coordSphereCoactionFun_add {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (x y : SubmanifoldAlgebra.coordAlgebra N R) :
    coordSphereCoactionFun hact (x + y) =
      coordSphereCoactionFun hact x + coordSphereCoactionFun hact y :=
  injective_subCoordTensorHom_coordAlgebra R W <| by
    rw [subCoordTensorHom_coordSphereCoactionFun, map_add,
      subCoordTensorHom_coordSphereCoactionFun, subCoordTensorHom_coordSphereCoactionFun,
      AddMemClass.coe_add, map_add]

lemma coordSphereCoactionFun_commutes {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u) (z : ℂ) :
    coordSphereCoactionFun hact (algebraMap ℂ _ z) = algebraMap ℂ _ z :=
  injective_subCoordTensorHom_coordAlgebra R W <| by
    rw [subCoordTensorHom_coordSphereCoactionFun]
    change liftSphereCoaction W.isBiunitaryMatrix_u hact (algebraMap ℂ _ z) = _
    exact ((liftSphereCoaction W.isBiunitaryMatrix_u hact).commutes z).trans
      ((subCoordTensorHom R W.coordAlgebra.subtype).commutes z).symm

lemma coordSphereCoactionFun_star {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (x : SubmanifoldAlgebra.coordAlgebra N R) :
    coordSphereCoactionFun hact (star x) = star (coordSphereCoactionFun hact x) :=
  injective_subCoordTensorHom_coordAlgebra R W <| by
    rw [subCoordTensorHom_coordSphereCoactionFun, map_star,
      subCoordTensorHom_coordSphereCoactionFun]
    exact map_star (liftSphereCoaction W.isBiunitaryMatrix_u hact) x.1

/-- **Algebraic Coordinate Coaction** `Φ_alg : 𝒞(X_R) →⋆ₐ[ℂ] 𝒞(X_R) ⊗[ℂ] 𝒜_W` induced by an affine
Woronowicz coaction `hact : IsAffineSphereAction R W.u`. -/
noncomputable def coordSphereCoaction {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u) :
    SubmanifoldAlgebra.coordAlgebra N R →⋆ₐ[ℂ]
      SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] W.coordAlgebra where
  toFun := coordSphereCoactionFun hact
  map_one' := coordSphereCoactionFun_one hact
  map_mul' := coordSphereCoactionFun_mul hact
  map_zero' := coordSphereCoactionFun_zero hact
  map_add' := coordSphereCoactionFun_add hact
  commutes' := coordSphereCoactionFun_commutes hact
  map_star' := coordSphereCoactionFun_star hact

theorem subCoordTensorHom_coordSphereCoaction {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (x : SubmanifoldAlgebra.coordAlgebra N R) :
    subCoordTensorHom R W.coordAlgebra.subtype (coordSphereCoaction hact x) =
      liftSphereCoaction W.isBiunitaryMatrix_u hact x.1 :=
  subCoordTensorHom_coordSphereCoactionFun hact x

@[simp]
theorem coordSphereCoaction_subCoordElem {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u) (i : Fin N) :
    coordSphereCoaction hact (subCoordElem N R i) =
      ∑ j : Fin N, subCoordElem N R j ⊗ₜ[ℂ] W.uCoord j i := by
  refine injective_subCoordTensorHom_coordAlgebra R W ?_
  rw [subCoordTensorHom_coordSphereCoaction, map_sum]
  change liftSphereCoaction W.isBiunitaryMatrix_u hact (SubmanifoldAlgebra.coord N R i) = _
  rw [liftSphereCoaction_coord, affineSphereTarget_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [subCoordTensorHom_tmul]; rfl

private lemma starAlg_coassoc_of_adjoin {C D : Type}
    [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
    [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {N : ℕ} (c : Fin N → C) (u : Fin N → Fin N → D)
    (hadj : StarAlgebra.adjoin ℂ (Set.range c) = ⊤)
    (Φ : C →⋆ₐ[ℂ] C ⊗[ℂ] D) (Δ : D →⋆ₐ[ℂ] D ⊗[ℂ] D)
    (hΦ : ∀ i : Fin N, Φ (c i) = ∑ j : Fin N, c j ⊗ₜ[ℂ] u j i)
    (hΔ : ∀ j i : Fin N, Δ (u j i) = ∑ k : Fin N, u j k ⊗ₜ[ℂ] u k i) (x : C) :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ C D D)
        (Algebra.TensorProduct.map Φ.toAlgHom (AlgHom.id ℂ D) (Φ x)) =
      Algebra.TensorProduct.map (AlgHom.id ℂ C) Δ.toAlgHom (Φ x) := by
  let L : C →ₐ[ℂ] C ⊗[ℂ] (D ⊗[ℂ] D) :=
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ C D D).toAlgHom.comp
      ((Algebra.TensorProduct.map Φ.toAlgHom (AlgHom.id ℂ D)).comp Φ.toAlgHom)
  let M : C →ₐ[ℂ] C ⊗[ℂ] (D ⊗[ℂ] D) :=
    (Algebra.TensorProduct.map (AlgHom.id ℂ C) Δ.toAlgHom).comp Φ.toAlgHom
  have hstarL (y : C) : L (star y) = star (L y) := by
    change (Algebra.TensorProduct.assoc ℂ ℂ ℂ C D D)
        (Algebra.TensorProduct.map Φ.toAlgHom (AlgHom.id ℂ D) (Φ (star y))) =
      star ((Algebra.TensorProduct.assoc ℂ ℂ ℂ C D D)
        (Algebra.TensorProduct.map Φ.toAlgHom (AlgHom.id ℂ D) (Φ y)))
    rw [map_star Φ]; generalize Φ y = t
    refine TensorProduct.inductionOn t (fun a w ↦ ?_) (fun _ _ hu hv ↦ by
      rw [star_add, map_add, map_add, map_add, map_add, star_add, hu, hv])
    change (Algebra.TensorProduct.assoc ℂ ℂ ℂ C D D) (Φ (star a) ⊗ₜ[ℂ] star w) =
      star ((Algebra.TensorProduct.assoc ℂ ℂ ℂ C D D) (Φ a ⊗ₜ[ℂ] w))
    rw [map_star Φ]; generalize Φ a = s
    refine TensorProduct.inductionOn s
      (fun p q ↦ by simp [TensorProduct.star_tmul, Algebra.TensorProduct.assoc_tmul])
      fun _ _ hu hv ↦ by
        rw [star_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, map_add, star_add,
          hu, hv]
  have hstarM (y : C) : M (star y) = star (M y) := by
    change Algebra.TensorProduct.map (AlgHom.id ℂ C) Δ.toAlgHom (Φ (star y)) =
      star (Algebra.TensorProduct.map (AlgHom.id ℂ C) Δ.toAlgHom (Φ y))
    rw [map_star Φ]; generalize Φ y = t
    refine TensorProduct.inductionOn t
      (fun a w ↦ by
        change star a ⊗ₜ[ℂ] Δ (star w) = star (a ⊗ₜ[ℂ] Δ w)
        rw [map_star Δ, TensorProduct.star_tmul])
      fun _ _ hu hv ↦ by rw [star_add, map_add, map_add, star_add, hu, hv]
  have hx : x ∈ StarAlgebra.adjoin ℂ (Set.range c) := by rw [hadj]; trivial
  refine StarAlgebra.adjoin_induction (p := fun y _ ↦ L y = M y) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    change (Algebra.TensorProduct.assoc ℂ ℂ ℂ C D D)
        (Algebra.TensorProduct.map Φ.toAlgHom (AlgHom.id ℂ D) (Φ (c i))) =
      Algebra.TensorProduct.map (AlgHom.id ℂ C) Δ.toAlgHom (Φ (c i))
    simp only [hΦ, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      StarAlgHom.coe_toAlgHom, hΔ, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      Algebra.TensorProduct.assoc_tmul]
    exact Finset.sum_comm
  · intro z; rw [L.commutes z, M.commutes z]
  · intro p q _ _ ihp ihq; rw [map_add, map_add, ihp, ihq]
  · intro p q _ _ ihp ihq; rw [map_mul, map_mul, ihp, ihq]
  · intro p _ ihp; rw [hstarL, hstarM, ihp]

/-- **Algebraic Coassociativity**: `(Φ_alg ⊗ id) ∘ Φ_alg = (id ⊗ Δ_alg) ∘ Φ_alg` on `𝒞(X_R)`. -/
theorem coordSphereCoaction_coassoc {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (x : SubmanifoldAlgebra.coordAlgebra N R) :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ (SubmanifoldAlgebra.coordAlgebra N R)
        W.coordAlgebra W.coordAlgebra)
      (Algebra.TensorProduct.map (coordSphereCoaction hact).toAlgHom (AlgHom.id ℂ W.coordAlgebra)
        (coordSphereCoaction hact x)) =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) W.coordComulStarAlgHom.toAlgHom
        (coordSphereCoaction hact x) := by
  have hadj : StarAlgebra.adjoin ℂ (Set.range (subCoordElem N R)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy⟩ _
    refine StarAlgebra.adjoin_induction
      (p := fun y hy ↦ (⟨y, hy⟩ : SubmanifoldAlgebra.coordAlgebra N R) ∈
        StarAlgebra.adjoin ℂ (Set.range (subCoordElem N R)))
      (fun _ h ↦ by rcases h with ⟨i, rfl⟩; exact StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
      (fun z ↦ Subalgebra.algebraMap_mem _ z)
      (fun u v hu hv ihu ihv ↦ add_mem ihu ihv)
      (fun u v hu hv ihu ihv ↦ mul_mem ihu ihv)
      (fun u hu ihu ↦ StarSubalgebra.star_mem' _ ihu) hy
  exact starAlg_coassoc_of_adjoin (subCoordElem N R) W.uCoord hadj (coordSphereCoaction hact)
    W.coordComulStarAlgHom (coordSphereCoaction_subCoordElem hact)
    W.coordComulStarAlgHom_uCoord x

/-- **C*-Slice Coassociativity**: `(id ⊗ φ)(Φ((id ⊗ ψ)(Φ x))) = (id ⊗ (φ ⋆ ψ))(Φ x)` for all
continuous linear functionals `φ, ψ : StrongDual ℂ W.A` and `x : SubmanifoldAlgebra N R`. -/
theorem sliceRight_liftSphereCoaction_sliceRight {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    (φ ψ : StrongDual ℂ W.A) (x : SubmanifoldAlgebra N R) :
    SpatialTensorProduct.sliceRight φ
      (liftSphereCoaction W.isBiunitaryMatrix_u hact
        (SpatialTensorProduct.sliceRight ψ
          (liftSphereCoaction W.isBiunitaryMatrix_u hact x))) =
      SpatialTensorProduct.sliceRight (W.conv φ ψ)
        (liftSphereCoaction W.isBiunitaryMatrix_u hact x) := by
  let ΦCLM := liftSphereCoactionCLM W.isBiunitaryMatrix_u hact
  let F : SubmanifoldAlgebra N R →L[ℂ] SubmanifoldAlgebra N R :=
    ((SpatialTensorProduct.sliceRight φ).comp ΦCLM).comp
      ((SpatialTensorProduct.sliceRight ψ).comp ΦCLM)
  let G : SubmanifoldAlgebra N R →L[ℂ] SubmanifoldAlgebra N R :=
    (SpatialTensorProduct.sliceRight (W.conv φ ψ)).comp ΦCLM
  suffices hFG : F = G from congrArg (fun T : SubmanifoldAlgebra N R →L[ℂ] _ ↦ T x) hFG
  refine clm_ext_submanifoldCoord fun c hc ↦ ?_
  let μ2 : W.coordAlgebra ⊗[ℂ] W.coordAlgebra →ₗ[ℂ] ℂ :=
    TensorProduct.lift
      { toFun := fun w₁ ↦
          { toFun := fun w₂ ↦ φ w₁.1 * ψ w₂.1
            map_add' := fun a b ↦ by rw [AddMemClass.coe_add, map_add, mul_add]
            map_smul' := fun z a ↦ by
              change φ w₁.1 * ψ (z • a.1) = z • (φ w₁.1 * ψ a.1)
              rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm] }
        map_add' := fun a b ↦ LinearMap.ext fun w₂ ↦ by
          change φ (a.1 + b.1) * ψ w₂.1 = φ a.1 * ψ w₂.1 + φ b.1 * ψ w₂.1
          rw [map_add, add_mul]
        map_smul' := fun z a ↦ LinearMap.ext fun w₂ ↦ by
          change φ (z • a.1) * ψ w₂.1 = z • (φ a.1 * ψ w₂.1)
          rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc] }
  let doubleSlice : SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ]
      (W.coordAlgebra ⊗[ℂ] W.coordAlgebra) →ₗ[ℂ] SubmanifoldAlgebra N R :=
    (SubmanifoldAlgebra.coordAlgebra N R).toSubalgebra.toSubmodule.subtype.comp
      ((TensorProduct.rid ℂ _).toLinearMap.comp (TensorProduct.map LinearMap.id μ2))
  have h1 : ∀ t : SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] W.coordAlgebra,
      doubleSlice ((Algebra.TensorProduct.assoc ℂ ℂ ℂ _ _ _)
        (Algebra.TensorProduct.map (coordSphereCoaction hact).toAlgHom (AlgHom.id ℂ _) t)) =
      SpatialTensorProduct.sliceRight φ
        (liftSphereCoaction W.isBiunitaryMatrix_u hact
          (SpatialTensorProduct.sliceRight ψ (subCoordTensorHom R W.coordAlgebra.subtype t))) :=
    fun t ↦ TensorProduct.inductionOn t
      (fun y w ↦ by
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, StarAlgHom.coe_toAlgHom,
          subCoordTensorHom_tmul, SpatialTensorProduct.sliceRight_tmul, map_smul, map_smul,
          ← subCoordTensorHom_coordSphereCoaction hact y]
        generalize coordSphereCoaction hact y = s
        refine TensorProduct.inductionOn s
          (fun u v ↦ by
            rw [Algebra.TensorProduct.assoc_tmul, subCoordTensorHom_tmul,
              SpatialTensorProduct.sliceRight_tmul]
            change ((φ v.1 * ψ w.1) • u).1 = ψ w.1 • (φ v.1 • u.1)
            change (φ v.1 * ψ w.1) • u.1 = ψ w.1 • (φ v.1 • u.1)
            rw [smul_smul, mul_comm])
          fun _ _ hu hv ↦ by rw [TensorProduct.add_tmul, map_add, map_add, hu, hv, map_add,
            map_add, smul_add])
      fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv, map_add, map_add, map_add, map_add]
  have h2 : ∀ t : SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] W.coordAlgebra,
      doubleSlice (Algebra.TensorProduct.map (AlgHom.id ℂ _) W.coordComulStarAlgHom.toAlgHom t) =
      SpatialTensorProduct.sliceRight (W.conv φ ψ)
        (subCoordTensorHom R W.coordAlgebra.subtype t) :=
    fun t ↦ TensorProduct.inductionOn t
      (fun y w ↦ by
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, StarAlgHom.coe_toAlgHom,
          subCoordTensorHom_tmul, SpatialTensorProduct.sliceRight_tmul]
        have hcomul : W.comul w.1 = W.coordTensorToSpatial (W.coordComulStarAlgHom w) := by
          have hex := (W.exists_coordTensor_eq_comul w).choose_spec
          have heq : W.coordComulStarAlgHom w = (W.exists_coordTensor_eq_comul w).choose := rfl
          rw [heq, hex]
        change μ2 (W.coordComulStarAlgHom w) • y.1 =
          φ (SpatialTensorProduct.sliceRight ψ (W.comul w.1)) • y.1
        rw [hcomul]; generalize W.coordComulStarAlgHom w = s
        refine TensorProduct.inductionOn s
          (fun w₁ w₂ ↦ by
            have htmul : W.coordTensorToSpatial (w₁ ⊗ₜ[ℂ] w₂) =
                SpatialTensorProduct.tmul W.A W.A w₁.1 w₂.1 := by
              change SpatialTensorProduct.algHom W.A W.A
                (Algebra.TensorProduct.map W.coordAlgebra.subtype.toAlgHom
                  W.coordAlgebra.subtype.toAlgHom (w₁ ⊗ₜ[ℂ] w₂)) = _
              rw [Algebra.TensorProduct.map_tmul, SpatialTensorProduct.algHom_tmul]; rfl
            rw [htmul]
            change (φ w₁.1 * ψ w₂.1) • y.1 =
              φ (SpatialTensorProduct.sliceRight ψ
                (SpatialTensorProduct.tmul W.A W.A w₁.1 w₂.1)) • y.1
            rw [SpatialTensorProduct.sliceRight_tmul, map_smul, smul_eq_mul, mul_comm])
          fun _ _ hu hv ↦ by
            rw [map_add, add_smul, map_add, map_add, map_add, add_smul, hu, hv])
      fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, map_add, map_add]
  let X : SubmanifoldAlgebra.coordAlgebra N R := ⟨c, hc⟩
  change SpatialTensorProduct.sliceRight φ
      (liftSphereCoaction W.isBiunitaryMatrix_u hact
        (SpatialTensorProduct.sliceRight ψ (liftSphereCoaction W.isBiunitaryMatrix_u hact X.1))) =
    SpatialTensorProduct.sliceRight (W.conv φ ψ)
      (liftSphereCoaction W.isBiunitaryMatrix_u hact X.1)
  rw [← subCoordTensorHom_coordSphereCoaction hact X, ← h1 (coordSphereCoaction hact X),
    coordSphereCoaction_coassoc hact X, h2 (coordSphereCoaction hact X)]

/-! #### Colored coordinate monomials and dense linear span -/

theorem coloredTupleProd_mem_coordAlgebra {N k : ℕ} (R : Set (StarPolynomial ℂ (Fin N)))
    (c : Fin k → Bool) (i : Fin k → Fin N) :
    coloredTupleProd c (SubmanifoldAlgebra.coord N R) i ∈ SubmanifoldAlgebra.coordAlgebra N R := by
  induction k with
  | zero => exact (SubmanifoldAlgebra.coordAlgebra N R).one_mem
  | succ k ih =>
    rw [coloredTupleProd_succ]
    refine (SubmanifoldAlgebra.coordAlgebra N R).mul_mem ?_ (ih _ _)
    cases c 0
    · exact SubmanifoldAlgebra.coord_mem_coordAlgebra N R (i 0)
    · exact (SubmanifoldAlgebra.coordAlgebra N R).star_mem'
        (SubmanifoldAlgebra.coord_mem_coordAlgebra N R (i 0))

private lemma exists_coloredTupleProd_mul {B : Type*} [Monoid B] [Star B] {N k₁ k₂ : ℕ}
    (x : Fin N → B) (c₁ : Fin k₁ → Bool) (i₁ : Fin k₁ → Fin N)
    (c₂ : Fin k₂ → Bool) (i₂ : Fin k₂ → Fin N) :
    ∃ (m : ℕ) (c : Fin m → Bool) (i : Fin m → Fin N),
      coloredTupleProd c₁ x i₁ * coloredTupleProd c₂ x i₂ = coloredTupleProd c x i := by
  induction k₁ with
  | zero => exact ⟨k₂, c₂, i₂, by rw [coloredTupleProd_zero, one_mul]⟩
  | succ k₁ ih =>
    obtain ⟨m, c', i', heq⟩ := ih (c₁ ∘ Fin.succ) (i₁ ∘ Fin.succ)
    refine ⟨m + 1, Fin.cons (c₁ 0) c', Fin.cons (i₁ 0) i', ?_⟩
    rw [coloredTupleProd_succ, mul_assoc, heq, coloredTupleProd_succ, Fin.cons_zero, Fin.cons_zero]
    rfl

/-- Colored coordinate monomials `x_{i_0}^{c_0} ⋯ x_{i_{k-1}}^{c_{k-1}}` span
`SubmanifoldAlgebra.coordAlgebra N R` as a `ℂ`-vector space. -/
theorem span_coloredTupleProd_eq_coordAlgebra (N : ℕ) (R : Set (StarPolynomial ℂ (Fin N))) :
    Submodule.span ℂ {a : SubmanifoldAlgebra N R |
      ∃ (k : ℕ) (c : Fin k → Bool) (i : Fin k → Fin N),
        a = coloredTupleProd c (SubmanifoldAlgebra.coord N R) i} =
      (SubmanifoldAlgebra.coordAlgebra N R).toSubalgebra.toSubmodule := by
  let M : Set (SubmanifoldAlgebra N R) := {a |
    ∃ (k : ℕ) (c : Fin k → Bool) (i : Fin k → Fin N),
      a = coloredTupleProd c (SubmanifoldAlgebra.coord N R) i}
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, c, i, rfl⟩
    exact coloredTupleProd_mem_coordAlgebra R c i
  · have hmul : ∀ u ∈ Submodule.span ℂ M, ∀ v ∈ Submodule.span ℂ M,
        u * v ∈ Submodule.span ℂ M := fun u hu v hv ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
        (fun z a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ z ha) hu
      rintro _ ⟨k₁, c₁, i₁, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
        (fun z a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ z ha) hv
      rintro _ ⟨k₂, c₂, i₂, rfl⟩
      obtain ⟨m, c, i, heq⟩ := exists_coloredTupleProd_mul (SubmanifoldAlgebra.coord N R)
        c₁ i₁ c₂ i₂
      rw [heq]; exact Submodule.subset_span ⟨m, c, i, rfl⟩
    intro x hx
    have hx' : x ∈ Algebra.adjoin ℂ
        (Set.range (SubmanifoldAlgebra.coord N R) ∪
          star (Set.range (SubmanifoldAlgebra.coord N R))) := hx
    refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ Submodule.span ℂ M) ?_ ?_ ?_ ?_ hx'
    · rintro y (⟨r, rfl⟩ | hy)
      · refine Submodule.subset_span ⟨1, fun _ ↦ false, fun _ ↦ r, ?_⟩
        simp [coloredTupleProd_succ]
      · rcases hy with ⟨r, hr⟩
        have hy_eq : y = star (SubmanifoldAlgebra.coord N R r) := by
          simpa using congrArg star hr.symm
        rw [hy_eq]
        refine Submodule.subset_span ⟨1, fun _ ↦ true, fun _ ↦ r, ?_⟩
        simp [coloredTupleProd_succ]
    · intro z
      rw [Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ z (Submodule.subset_span ⟨0, Fin.elim0, Fin.elim0, ?_⟩)
      simp
    · intro a b _ _ ha hb; exact add_mem ha hb
    · intro a b _ _ ha hb; exact hmul a ha b hb

/-- Continuous linear maps out of `SubmanifoldAlgebra N R` are uniquely determined on colored
coordinate monomials `coloredTupleProd c (SubmanifoldAlgebra.coord N R) i`. -/
theorem clm_ext_coloredTupleProd {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : SubmanifoldAlgebra N R →L[ℂ] E}
    (h : ∀ {k : ℕ} (c : Fin k → Bool) (i : Fin k → Fin N),
      F (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i) =
        G (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i)) : F = G := by
  refine clm_ext_submanifoldCoord fun x hx ↦ ?_
  have hx_span : x ∈ Submodule.span ℂ {a : SubmanifoldAlgebra N R |
      ∃ (k : ℕ) (c : Fin k → Bool) (i : Fin k → Fin N),
        a = coloredTupleProd c (SubmanifoldAlgebra.coord N R) i} := by
    rwa [span_coloredTupleProd_eq_coordAlgebra]
  refine Submodule.span_induction ?_ (by rw [map_zero, map_zero])
    (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun z a _ ha ↦ by rw [map_smul, map_smul, ha]) hx_span
  rintro _ ⟨k, c, i, rfl⟩
  exact h c i

/-- Explicit expansion of `liftSphereCoaction` on any colored coordinate monomial:
`Φ(x_{i_0}^{c_0} ⋯ x_{i_{k-1}}^{c_{k-1}}) = ∑_j x_j^c ⊗ u_{j, i}^c`. -/
theorem liftSphereCoaction_coloredTupleProd {N : ℕ} {R : Set (StarPolynomial ℂ (Fin N))}
    {W : WoronowiczAlgebra.{0} N} (hact : IsAffineSphereAction R W.u)
    {k : ℕ} (c : Fin k → Bool) (i : Fin k → Fin N) :
    liftSphereCoaction W.isBiunitaryMatrix_u hact
        (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i) =
      ∑ j : Fin k → Fin N,
        SpatialTensorProduct.tmul (SubmanifoldAlgebra N R) W.A
          (coloredTupleProd c (SubmanifoldAlgebra.coord N R) j) (W.coloredProd c j i) := by
  induction k with
  | zero =>
    let _ : Unique (Fin 0 → Fin N) := ⟨⟨Fin.elim0⟩, fun f ↦ funext fun x ↦ Fin.elim0 x⟩
    rw [coloredTupleProd_zero, map_one, Fintype.sum_unique, coloredTupleProd_zero,
      WoronowiczAlgebra.coloredProd_zero, SpatialTensorProduct.tmul_one_one]
  | succ k ih =>
    let Φ := liftSphereCoaction W.isBiunitaryMatrix_u hact
    have hhead : Φ (if c 0 then star (SubmanifoldAlgebra.coord N R (i 0))
          else SubmanifoldAlgebra.coord N R (i 0)) =
        ∑ j₀ : Fin N, SpatialTensorProduct.tmul (SubmanifoldAlgebra N R) W.A
          (if c 0 then star (SubmanifoldAlgebra.coord N R j₀) else SubmanifoldAlgebra.coord N R j₀)
          (W.coloredCoord (c 0) j₀ (i 0)) := by
      cases c 0
      · change liftSphereCoaction W.isBiunitaryMatrix_u hact
          (SubmanifoldAlgebra.coord N R (i 0)) = _
        rw [liftSphereCoaction_coord, affineSphereTarget_def]; rfl
      · change liftSphereCoaction W.isBiunitaryMatrix_u hact
          (star (SubmanifoldAlgebra.coord N R (i 0))) = _
        rw [map_star, liftSphereCoaction_coord, affineSphereTarget_def, star_sum]
        exact Finset.sum_congr rfl fun j₀ _ ↦ by rw [SpatialTensorProduct.star_tmul]; rfl
    change Φ _ = _
    rw [coloredTupleProd_succ, map_mul, hhead, ih (c ∘ Fin.succ) (i ∘ Fin.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum, SpatialTensorProduct.tmul_mul_tmul]
    let e : Fin N × (Fin k → Fin N) ≃ (Fin (k + 1) → Fin N) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun j ↦ (j 0, Fin.tail j)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := fun j ↦ Fin.cons_self_tail j }
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨j₀, j'⟩ _ ↦ ?_
    have he : e (j₀, j') = Fin.cons j₀ j' := rfl
    have htail : (Fin.cons j₀ j' : Fin (k + 1) → Fin N) ∘ Fin.succ = j' :=
      funext fun _ ↦ by simp
    rw [he, coloredTupleProd_succ, WoronowiczAlgebra.coloredProd_succ, Fin.cons_zero, htail]

/-! #### First-row evaluation morphism, first-row sphere subalgebras, and sphere Haar state -/

lemma firstRow_sum_star_mul {N : ℕ} [NeZero N] (W : WoronowiczAlgebra.{0} N) :
    ∑ i : Fin N, star (W.u 0 i) * W.u 0 i = 1 := by
  simpa using (isBiunitaryMatrix_iff.mp W.isBiunitaryMatrix_u).2.2.2 0 0

lemma firstRow_sum_mul_star {N : ℕ} [NeZero N] (W : WoronowiczAlgebra.{0} N) :
    ∑ i : Fin N, W.u 0 i * star (W.u 0 i) = 1 := by
  simpa using (isBiunitaryMatrix_iff.mp W.isBiunitaryMatrix_u).2.1 0 0

/-- **First-Row Evaluation Morphism** `α : C(X_R) →⋆ₐ[ℂ] W.A` sending `x_i ↦ W.u 0 i` (`[NeZero N]`)
when the first row of `W.u` satisfies the defining relations `R`. -/
noncomputable def firstRowHom {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    SubmanifoldAlgebra N R →⋆ₐ[ℂ] W.A :=
  SubmanifoldAlgebra.lift (fun i ↦ W.u 0 i)
    (firstRow_sum_star_mul W) (firstRow_sum_mul_star W) hrow0

@[simp]
theorem firstRowHom_coord {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (i : Fin N) :
    firstRowHom W hrow0 (SubmanifoldAlgebra.coord N R i) = W.u 0 i :=
  SubmanifoldAlgebra.lift_coord _ _ _ _ i

/-- Continuous linear map wrapper of `firstRowHom W hrow0`. -/
noncomputable def firstRowHomCLM {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    SubmanifoldAlgebra N R →L[ℂ] W.A :=
  { toLinearMap := (firstRowHom W hrow0).toLinearMap
    cont := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      (firstRowHom W hrow0).toNonUnitalStarAlgHom }

@[simp]
theorem firstRowHomCLM_apply {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (x : SubmanifoldAlgebra N R) :
    firstRowHomCLM W hrow0 x = firstRowHom W hrow0 x := rfl

theorem firstRowHom_coloredTupleProd {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    {k : ℕ} (c : Fin k → Bool) (i : Fin k → Fin N) :
    firstRowHom W hrow0 (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i) =
      W.coloredProd c (fun _ ↦ 0) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [coloredTupleProd_succ, map_mul, ih (c ∘ Fin.succ) (i ∘ Fin.succ),
      WoronowiczAlgebra.coloredProd_succ]
    congr 1
    cases c 0
    · change firstRowHom W hrow0 (SubmanifoldAlgebra.coord N R (i 0)) = W.u 0 (i 0)
      exact firstRowHom_coord W hrow0 (i 0)
    · change firstRowHom W hrow0 (star (SubmanifoldAlgebra.coord N R (i 0))) = star (W.u 0 (i 0))
      rw [map_star, firstRowHom_coord]

/-- **First-Row Coordinate `*`-Subalgebra** `𝒞(S_W) = ⟨u_{0,0}, …, u_{0,N-1}⟩_* ⊆ W.A`. -/
noncomputable def firstRowCoordAlgebra {N : ℕ} [NeZero N] (W : WoronowiczAlgebra.{0} N) :
    StarSubalgebra ℂ W.A :=
  StarAlgebra.adjoin ℂ (Set.range (W.u 0))

/-- **First-Row Quantum Sphere C*-Subalgebra** `C(S_W) = closure(𝒞(S_W)) ⊆ W.A`. -/
noncomputable def firstRowCStarSubalgebra {N : ℕ} [NeZero N] (W : WoronowiczAlgebra.{0} N) :
    StarSubalgebra ℂ W.A :=
  (firstRowCoordAlgebra W).topologicalClosure

/-- **Canonical Sphere Haar Integration Functional** `∫_S = ∫_W ∘ α : C(X_R) →L[ℂ] ℂ`. -/
noncomputable def sphereHaarState {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    StrongDual ℂ (SubmanifoldAlgebra N R) :=
  W.haarState.comp (firstRowHomCLM W hrow0)

@[simp]
theorem sphereHaarState_apply {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (x : SubmanifoldAlgebra N R) :
    sphereHaarState W hrow0 x = W.haarState (firstRowHom W hrow0 x) := rfl

/-- **Coaction Intertwining Diagram (Right-Slice Form, Proposition 16.29)**:
`α((id ⊗ θ)(Φ x)) = (id ⊗ θ)(Δ(α x))` for every `θ : StrongDual ℂ W.A` and `x : C(X_R)`. -/
theorem firstRowHom_sliceRight_liftSphereCoaction {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} (W : WoronowiczAlgebra.{0} N)
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (θ : StrongDual ℂ W.A) (x : SubmanifoldAlgebra N R) :
    firstRowHom W hrow0
        (SpatialTensorProduct.sliceRight θ (liftSphereCoaction W.isBiunitaryMatrix_u hact x)) =
      SpatialTensorProduct.sliceRight θ (W.comul (firstRowHom W hrow0 x)) := by
  let F : SubmanifoldAlgebra N R →L[ℂ] W.A :=
    (firstRowHomCLM W hrow0).comp
      ((SpatialTensorProduct.sliceRight θ).comp (liftSphereCoactionCLM W.isBiunitaryMatrix_u hact))
  let G : SubmanifoldAlgebra N R →L[ℂ] W.A :=
    (SpatialTensorProduct.sliceRight θ).comp (W.comulCLM.comp (firstRowHomCLM W hrow0))
  suffices hFG : F = G from congrArg (fun T : SubmanifoldAlgebra N R →L[ℂ] W.A ↦ T x) hFG
  refine clm_ext_coloredTupleProd fun c i ↦ ?_
  change firstRowHom W hrow0
      (SpatialTensorProduct.sliceRight θ
        (liftSphereCoaction W.isBiunitaryMatrix_u hact
          (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i))) =
    SpatialTensorProduct.sliceRight θ
      (W.comul (firstRowHom W hrow0 (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i)))
  have hcomul := (W.isCorepresentation_coloredTensorCorep c).2.1 (fun _ ↦ 0) i
  change W.comul (W.coloredProd c (fun _ ↦ 0) i) =
    ∑ k, SpatialTensorProduct.tmul W.A W.A (W.coloredProd c (fun _ ↦ 0) k) (W.coloredProd c k i)
    at hcomul
  rw [liftSphereCoaction_coloredTupleProd hact c i, firstRowHom_coloredTupleProd, hcomul, map_sum,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [SpatialTensorProduct.sliceRight_tmul, SpatialTensorProduct.sliceRight_tmul, map_smul,
      firstRowHom_coloredTupleProd]

/-- **Coaction Intertwining Diagram (Left-Slice Form, Proposition 16.29)**:
`((ψ ∘ α) ⊗ id)(Φ x) = (ψ ⊗ id)(Δ(α x))` for every `ψ : StrongDual ℂ W.A` and `x : C(X_R)`. -/
theorem sliceLeft_comp_firstRowHom_liftSphereCoaction {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} (W : WoronowiczAlgebra.{0} N)
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (ψ : StrongDual ℂ W.A) (x : SubmanifoldAlgebra N R) :
    SpatialTensorProduct.sliceLeft (ψ.comp (firstRowHomCLM W hrow0))
        (liftSphereCoaction W.isBiunitaryMatrix_u hact x) =
      SpatialTensorProduct.sliceLeft ψ (W.comul (firstRowHom W hrow0 x)) := by
  let F : SubmanifoldAlgebra N R →L[ℂ] W.A :=
    (SpatialTensorProduct.sliceLeft (ψ.comp (firstRowHomCLM W hrow0))).comp
      (liftSphereCoactionCLM W.isBiunitaryMatrix_u hact)
  let G : SubmanifoldAlgebra N R →L[ℂ] W.A :=
    (SpatialTensorProduct.sliceLeft ψ).comp (W.comulCLM.comp (firstRowHomCLM W hrow0))
  suffices hFG : F = G from congrArg (fun T : SubmanifoldAlgebra N R →L[ℂ] W.A ↦ T x) hFG
  refine clm_ext_coloredTupleProd fun c i ↦ ?_
  change SpatialTensorProduct.sliceLeft (ψ.comp (firstRowHomCLM W hrow0))
      (liftSphereCoaction W.isBiunitaryMatrix_u hact
        (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i)) =
    SpatialTensorProduct.sliceLeft ψ
      (W.comul (firstRowHom W hrow0 (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i)))
  have hcomul := (W.isCorepresentation_coloredTensorCorep c).2.1 (fun _ ↦ 0) i
  change W.comul (W.coloredProd c (fun _ ↦ 0) i) =
    ∑ k, SpatialTensorProduct.tmul W.A W.A (W.coloredProd c (fun _ ↦ 0) k) (W.coloredProd c k i)
    at hcomul
  rw [liftSphereCoaction_coloredTupleProd hact c i, firstRowHom_coloredTupleProd, hcomul, map_sum,
    map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [SpatialTensorProduct.sliceLeft_tmul, SpatialTensorProduct.sliceLeft_tmul]
    change ψ (firstRowHom W hrow0 (coloredTupleProd c (SubmanifoldAlgebra.coord N R) j)) • _ = _
    rw [firstRowHom_coloredTupleProd]

/-- `firstRowHom W hrow0` maps `SubmanifoldAlgebra.coordAlgebra N R` onto `firstRowCoordAlgebra W`
(Proposition 16.30). -/
theorem map_coordAlgebra_firstRowHom {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    (SubmanifoldAlgebra.coordAlgebra N R).map (firstRowHom W hrow0) = firstRowCoordAlgebra W := by
  let α := firstRowHom W hrow0
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine StarAlgebra.adjoin_induction (p := fun x _ ↦ α x ∈ firstRowCoordAlgebra W)
      (fun _ h ↦ by
        rcases h with ⟨i, rfl⟩
        change firstRowHom W hrow0 (SubmanifoldAlgebra.coord N R i) ∈ firstRowCoordAlgebra W
        rw [firstRowHom_coord]; exact StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
      (fun z ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        exact (firstRowCoordAlgebra W).smul_mem (firstRowCoordAlgebra W).one_mem z)
      (fun u v _ _ ihu ihv ↦ by rw [map_add]; exact add_mem ihu ihv)
      (fun u v _ _ ihu ihv ↦ by rw [map_mul]; exact mul_mem ihu ihv)
      (fun u _ ihu ↦ by rw [map_star]; exact (firstRowCoordAlgebra W).star_mem' ihu) hx
  · refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨SubmanifoldAlgebra.coord N R i, SubmanifoldAlgebra.coord_mem_coordAlgebra N R i,
      firstRowHom_coord W hrow0 i⟩

/-- The norm closure of the range of `firstRowHom W hrow0` equals `firstRowCStarSubalgebra W`
(`C(S_W)`, Proposition 16.30). -/
theorem topologicalClosure_range_firstRowHom {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} (W : WoronowiczAlgebra.{0} N)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    (firstRowHom W hrow0).range.topologicalClosure = firstRowCStarSubalgebra W := by
  let α := firstRowHom W hrow0
  refine le_antisymm ?_ ?_
  · have hα_cont : Continuous α :=
      NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous α.toNonUnitalStarAlgHom
    have hcoord_sub : (SubmanifoldAlgebra.coordAlgebra N R : Set (SubmanifoldAlgebra N R)) ⊆
        α ⁻¹' (firstRowCStarSubalgebra W : Set W.A) := fun x hx ↦ by
      have hmem : α x ∈ (SubmanifoldAlgebra.coordAlgebra N R).map α := ⟨x, hx, rfl⟩
      rw [map_coordAlgebra_firstRowHom] at hmem
      exact StarSubalgebra.le_topologicalClosure _ hmem
    have hall : ∀ x : SubmanifoldAlgebra N R, α x ∈ firstRowCStarSubalgebra W := fun x ↦ by
      have hx_cl : x ∈ closure (SubmanifoldAlgebra.coordAlgebra N R : Set _) := by
        rw [← StarSubalgebra.topologicalClosure_coe,
          SubmanifoldAlgebra.topologicalClosure_coordAlgebra]; trivial
      exact ((StarSubalgebra.isClosed_topologicalClosure _).preimage hα_cont).closure_subset_iff.mpr
        hcoord_sub hx_cl
    have hrange_sub : (α.range : Set W.A) ⊆ (firstRowCStarSubalgebra W : Set W.A) := by
      rintro _ ⟨x, rfl⟩; exact hall x
    change (α.range.topologicalClosure : Set W.A) ⊆ (firstRowCStarSubalgebra W : Set W.A)
    rw [StarSubalgebra.topologicalClosure_coe]
    exact (StarSubalgebra.isClosed_topologicalClosure _).closure_subset_iff.mpr hrange_sub
  · refine StarSubalgebra.topologicalClosure_mono ?_
    rw [← map_coordAlgebra_firstRowHom W hrow0]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

/-- `sphereHaarState W hrow0` is a unital C*-state (`‖∫_S‖ = 1` and `∫_S 1 = 1`). -/
theorem isCStarState_sphereHaarState {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    IsCStarState (sphereHaarState W hrow0) := by
  have h1 : sphereHaarState W hrow0 1 = 1 := by
    rw [sphereHaarState_apply, map_one, W.isCStarState_haarState.2]
  have : Nontrivial (SubmanifoldAlgebra N R) := by
    refine ⟨⟨1, 0, fun h10 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩⟩
    rw [← h1, h10, map_zero]
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, sphereHaarState_apply]
    exact (W.isCStarState_haarState.norm_apply_le _).trans
      (NonUnitalStarAlgHom.norm_apply_le (firstRowHom W hrow0).toNonUnitalStarAlgHom x)
  · simpa [h1] using (sphereHaarState W hrow0).le_opNorm 1

/-- `sphereHaarState W hrow0` is tracial (`∫_S (x * y) = ∫_S (y * x)`). -/
theorem sphereHaarState_mul_comm {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (x y : SubmanifoldAlgebra N R) :
    sphereHaarState W hrow0 (x * y) = sphereHaarState W hrow0 (y * x) := by
  rw [sphereHaarState_apply, sphereHaarState_apply, map_mul (firstRowHom W hrow0),
    map_mul (firstRowHom W hrow0), W.haarState_mul_comm]

/-- Left coaction invariance `(∫_S ⊗ id)(Φ x) = (∫_S x) • 1` on `SubmanifoldAlgebra N R`. -/
@[simp]
theorem sliceLeft_sphereHaarState_liftSphereCoaction {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} (W : WoronowiczAlgebra.{0} N)
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (x : SubmanifoldAlgebra N R) :
    SpatialTensorProduct.sliceLeft (sphereHaarState W hrow0)
        (liftSphereCoaction W.isBiunitaryMatrix_u hact x) =
      sphereHaarState W hrow0 x • (1 : W.A) := by
  rw [sphereHaarState, sliceLeft_comp_firstRowHom_liftSphereCoaction W hact hrow0 W.haarState x,
    W.sliceLeft_haarState_comul]; rfl

end CoactionAndFirstRow

/-! ### 2. Sphere Weingarten, ergodicity, invariant-functional uniqueness, and faithfulness -/

section WeingartenAndFaithfulness

/-- **General Sphere Weingarten Formula (Theorem 16.33)**: when `(W, u)` is easy with partition
category `D`, moments of `sphereHaarState W hrow0` on colored coordinate monomials evaluate to
`∑_{π ∈ D(k,c)} ∑_{σ ∈ D(k,c)} δ_σ(i) W_{k,N}(D(k,c))_{π, σ}`. -/
theorem sphere_weingarten_formula_of_isEasy {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} {W : WoronowiczAlgebra.{0} N}
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    {D : (k : ℕ) → (Fin k → Bool) → Finset (PartUniv k)} (hEasy : W.IsEasy D)
    {k : ℕ} (c : Fin k → Bool) (i : Fin k → Fin N) :
    sphereHaarState W hrow0 (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i) =
      ∑ π : D k c, ∑ σ : D k c, partKronecker σ.1 i * weingartenMatrix N (D k c) π σ := by
  rw [sphereHaarState_apply, firstRowHom_coloredTupleProd,
    W.quantum_weingarten_formula hEasy c (fun _ ↦ 0) i]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [partKronecker_const π.1 (0 : Fin N), one_mul]

/-- **Ergodicity of Sphere Coactions (Theorem 16.34)**: if `(W, u)` is easy with partition category
`D` and every `π ∈ D k c` satisfies the sphere pair-contraction identity
`∑_j δ_π(j) • x_j^c = 1` in `SubmanifoldAlgebra N R`, then
`(id ⊗ ∫_W)(Φ x) = (∫_S x) • 1` for every `x : SubmanifoldAlgebra N R`. -/
theorem sliceRight_haarState_liftSphereCoaction_of_isEasy {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    {D : (k : ℕ) → (Fin k → Bool) → Finset (PartUniv k)} (hEasy : W.IsEasy D)
    (hcon : ∀ (k : ℕ) (c : Fin k → Bool) (π : PartUniv k), π ∈ D k c →
      (∑ j : Fin k → Fin N,
        partKronecker π j • coloredTupleProd c (SubmanifoldAlgebra.coord N R) j) = 1)
    (x : SubmanifoldAlgebra N R) :
    SpatialTensorProduct.sliceRight W.haarState
        (liftSphereCoaction W.isBiunitaryMatrix_u hact x) =
      sphereHaarState W hrow0 x • (1 : SubmanifoldAlgebra N R) := by
  let F : SubmanifoldAlgebra N R →L[ℂ] SubmanifoldAlgebra N R :=
    (SpatialTensorProduct.sliceRight W.haarState).comp
      (liftSphereCoactionCLM W.isBiunitaryMatrix_u hact)
  let G : SubmanifoldAlgebra N R →L[ℂ] SubmanifoldAlgebra N R :=
    ContinuousLinearMap.smulRight (sphereHaarState W hrow0) (1 : SubmanifoldAlgebra N R)
  suffices hFG : F = G from congrArg (fun T : SubmanifoldAlgebra N R →L[ℂ] _ ↦ T x) hFG
  refine clm_ext_coloredTupleProd fun {k} c i ↦ ?_
  change SpatialTensorProduct.sliceRight W.haarState
      (liftSphereCoaction W.isBiunitaryMatrix_u hact
        (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i)) =
    sphereHaarState W hrow0 (coloredTupleProd c (SubmanifoldAlgebra.coord N R) i) • 1
  rw [liftSphereCoaction_coloredTupleProd hact c i, map_sum,
    sphere_weingarten_formula_of_isEasy hrow0 hEasy c i]
  simp_rw [SpatialTensorProduct.sliceRight_tmul, W.quantum_weingarten_formula hEasy c _ i]
  calc ∑ j : Fin k → Fin N,
          (∑ π : D k c, ∑ σ : D k c,
            partKronecker π.1 j * partKronecker σ.1 i * weingartenMatrix N (D k c) π σ) •
            coloredTupleProd c (SubmanifoldAlgebra.coord N R) j
      = ∑ π : D k c, ∑ σ : D k c,
          (partKronecker σ.1 i * weingartenMatrix N (D k c) π σ) •
            (∑ j : Fin k → Fin N,
              partKronecker π.1 j • coloredTupleProd c (SubmanifoldAlgebra.coord N R) j) := by
          simp_rw [Finset.sum_smul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul]; congr 1; ring
    _ = ∑ π : D k c, ∑ σ : D k c,
          (partKronecker σ.1 i * weingartenMatrix N (D k c) π σ) •
            (1 : SubmanifoldAlgebra N R) := by
          refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [hcon k c π.1 π.2]
    _ = (∑ π : D k c, ∑ σ : D k c,
          partKronecker σ.1 i * weingartenMatrix N (D k c) π σ) •
          (1 : SubmanifoldAlgebra N R) := by
          simp_rw [Finset.sum_smul]

/-- **Uniqueness of Coaction-Invariant Unital Functionals (Theorem 16.35)**: whenever `Φ` is ergodic
(`(id ⊗ ∫_W)(Φ x) = (∫_S x) • 1`), any continuous linear functional `ψ : StrongDual ℂ C(X_R)` with
`ψ 1 = 1` and `(ψ ⊗ id)(Φ x) = ψ x • 1` equals `sphereHaarState W hrow0`. -/
theorem eq_sphereHaarState_of_sliceLeft_invariant {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (herg : ∀ x : SubmanifoldAlgebra N R,
      SpatialTensorProduct.sliceRight W.haarState
        (liftSphereCoaction W.isBiunitaryMatrix_u hact x) =
      sphereHaarState W hrow0 x • 1)
    {ψ : StrongDual ℂ (SubmanifoldAlgebra N R)} (hψ1 : ψ 1 = 1)
    (hinv : ∀ x : SubmanifoldAlgebra N R,
      SpatialTensorProduct.sliceLeft ψ (liftSphereCoaction W.isBiunitaryMatrix_u hact x) =
      ψ x • 1) :
    ψ = sphereHaarState W hrow0 := by
  ext x
  have hL : W.haarState (SpatialTensorProduct.sliceLeft ψ
      (liftSphereCoaction W.isBiunitaryMatrix_u hact x)) = ψ x := by
    rw [hinv x, map_smul, W.isCStarState_haarState.2, smul_eq_mul, mul_one]
  have hR : W.haarState (SpatialTensorProduct.sliceLeft ψ
      (liftSphereCoaction W.isBiunitaryMatrix_u hact x)) = sphereHaarState W hrow0 x := by
    rw [← SpatialTensorProduct.apply_sliceRight_eq_apply_sliceLeft, herg x, map_smul, hψ1,
      smul_eq_mul, mul_one]
  exact hL.symm.trans hR

/-- **Haar Gram–Schmidt Orthonormalization in `W.coordAlgebra`**: any finite tuple
`z : Fin m → W.coordAlgebra` lies in the linear span of a Haar-orthonormal tuple
`f : Fin d → W.coordAlgebra` satisfying `∫_W (f_p^* f_q) = δ_{p, q}`. -/
theorem exists_haar_orthonormal_span_tuple {N : ℕ} (W : WoronowiczAlgebra.{0} N)
    {m : ℕ} (z : Fin m → W.coordAlgebra) :
    ∃ (d : ℕ) (f : Fin d → W.coordAlgebra) (c : Fin m → Fin d → ℂ),
      (∀ p q : Fin d, W.haarState (star (f p).1 * (f q).1) = if p = q then 1 else 0) ∧
      (∀ r : Fin m, z r = ∑ p : Fin d, c r p • f p) := by
  induction m with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun p ↦ Fin.elim0 p, fun r ↦ Fin.elim0 r⟩
  | succ m ih =>
    obtain ⟨d, f, c₀, horth, hspan⟩ := ih (z ∘ Fin.succ)
    let μ : Fin d → ℂ := fun p ↦ W.haarState (star (f p).1 * (z 0).1)
    let w : W.coordAlgebra := z 0 - ∑ p : Fin d, μ p • f p
    have hw_add : w + ∑ p : Fin d, μ p • f p = z 0 := sub_add_cancel _ _
    have hperp (q : Fin d) : W.haarState (star (f q).1 * w.1) = 0 := by
      have hcoe : w.1 = (z 0).1 - ∑ p : Fin d, μ p • (f p).1 := by
        change W.coordAlgebra.subtype (z 0 - ∑ p : Fin d, μ p • f p) = _
        rw [map_sub, map_sum]; rfl
      rw [hcoe, mul_sub, map_sub, Finset.mul_sum, map_sum]
      have hsum : (∑ p : Fin d, W.haarState (star (f q).1 * (μ p • (f p).1))) = μ q := by
        rw [Fintype.sum_eq_single q]
        · simp only [mul_smul_comm, map_smul, horth q q, ↓reduceIte, smul_eq_mul, mul_one]
        · intro p hpq
          simp only [mul_smul_comm, map_smul, horth q p, Ne.symm hpq, ↓reduceIte, smul_eq_mul,
            mul_zero]
      rw [hsum]; exact sub_self (μ q)
    by_cases hw0 : w = 0
    · refine ⟨d, f, Fin.cons μ c₀, horth, ?_⟩
      intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
      · rw [Fin.cons_zero, ← hw_add, hw0, zero_add]
      · rw [Fin.cons_succ]; exact hspan r'
    · have hw1_ne : w.1 ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
      have hhaar_ne : W.haarState (star w.1 * w.1) ≠ 0 :=
        mt (W.haarState_star_mul_self_eq_zero_iff w.2).mp hw1_ne
      obtain ⟨hre_nn, him_eq⟩ :=
        Complex.nonneg_iff.mp (W.isCStarState_haarState.star_mul_self_nonneg w.1)
      let r_val : ℝ := (W.haarState (star w.1 * w.1)).re
      have hr_cast : (r_val : ℂ) = W.haarState (star w.1 * w.1) :=
        Complex.ext rfl him_eq
      have hr_ne : r_val ≠ 0 := fun hr0 ↦ hhaar_ne (by rw [← hr_cast, hr0, Complex.ofReal_zero])
      have hr_pos : 0 < r_val := lt_of_le_of_ne hre_nn hr_ne.symm
      let s : ℝ := Real.sqrt r_val
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      let e : W.coordAlgebra := ((s⁻¹ : ℝ) : ℂ) • w
      have he_coe : e.1 = ((s⁻¹ : ℝ) : ℂ) • w.1 := rfl
      have he_norm : W.haarState (star e.1 * e.1) = 1 := by
        rw [he_coe, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, map_smul,
          ← hr_cast, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h1 : s⁻¹ * s⁻¹ * r_val = 1 := by
          have hsq : s * s = r_val := Real.mul_self_sqrt hre_nn
          rw [← hsq]; field_simp [hs_pos.ne']
        rw [h1, Complex.ofReal_one]
      have hqe (q : Fin d) : W.haarState (star (f q).1 * e.1) = 0 := by
        rw [he_coe, mul_smul_comm, map_smul, hperp q, smul_zero]
      have heq_orth (q : Fin d) : W.haarState (star e.1 * (f q).1) = 0 := by
        have hst : star (star (f q).1 * e.1) = star e.1 * (f q).1 := by
          rw [star_mul, star_star]
        rw [← hst, W.isCStarState_haarState.map_star, hqe q, star_zero]
      have hw_eq : (s : ℂ) • e = w := by
        dsimp only [e]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne',
          Complex.ofReal_one, one_smul]
      let f' : Fin (d + 1) → W.coordAlgebra := Fin.cons e f
      let c' : Fin (m + 1) → Fin (d + 1) → ℂ :=
        Fin.cons (Fin.cons (s : ℂ) μ) (fun r' ↦ Fin.cons 0 (c₀ r'))
      refine ⟨d + 1, f', c', ?_, ?_⟩
      · intro p q
        refine Fin.cases ?_ (fun p' ↦ ?_) p <;> refine Fin.cases ?_ (fun q' ↦ ?_) q
        · simpa [f'] using he_norm
        · simp only [f', Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero q').symm, ↓reduceIte]
          exact heq_orth q'
        · simp only [f', Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero p', ↓reduceIte]
          exact hqe p'
        · simp only [f', Fin.cons_succ, Fin.succ_inj]; exact horth p' q'
      · intro r; refine Fin.cases ?_ (fun r' ↦ ?_) r
        · rw [Fin.sum_univ_succ]
          simp only [c', f', Fin.cons_zero, Fin.cons_succ, hw_eq]
          exact hw_add.symm
        · rw [Fin.sum_univ_succ]
          simp only [c', f', Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add]
          exact hspan r'

private lemma eq_zero_of_sum_star_mul_self_eq_zero {A : Type*} [CStarAlgebra A] {d : ℕ}
    {u : Fin d → A} (hsum : ∑ p : Fin d, star (u p) * u p = 0) (p : Fin d) : u p = 0 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hle : star (u p) * u p ≤ 0 :=
    hsum ▸ Finset.single_le_sum (fun q _ ↦ star_mul_self_nonneg (u q)) (Finset.mem_univ p)
  have h0 : star (u p) * u p = 0 := le_antisymm hle (star_mul_self_nonneg (u p))
  have hnorm : ‖u p‖ * ‖u p‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)

/-- **Coordinate Faithfulness of `sphereHaarState` (Theorem 16.36a)**: whenever `Φ` is ergodic,
`sphereHaarState W hrow0 (star x * x) = 0 ↔ x = 0` for all
`x ∈ SubmanifoldAlgebra.coordAlgebra N R`. -/
theorem sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (herg : ∀ a : SubmanifoldAlgebra N R,
      SpatialTensorProduct.sliceRight W.haarState
        (liftSphereCoaction W.isBiunitaryMatrix_u hact a) =
      sphereHaarState W hrow0 a • 1)
    {x : SubmanifoldAlgebra N R} (hx : x ∈ SubmanifoldAlgebra.coordAlgebra N R) :
    sphereHaarState W hrow0 (star x * x) = 0 ↔ x = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hx0 ↦ by rw [hx0, star_zero, zero_mul, map_zero]⟩
  let Φ := liftSphereCoaction W.isBiunitaryMatrix_u hact
  have hsum_alg : ∀ t : SubmanifoldAlgebra.coordAlgebra N R ⊗[ℂ] W.coordAlgebra,
      ∃ (m : ℕ) (y : Fin m → SubmanifoldAlgebra.coordAlgebra N R) (z : Fin m → W.coordAlgebra),
        t = ∑ r : Fin m, y r ⊗ₜ[ℂ] z r := fun t ↦ by
    refine TensorProduct.inductionOn t (fun y z ↦ ⟨1, fun _ ↦ y, fun _ ↦ z, by simp⟩) ?_
    rintro u v ⟨m₁, y₁, z₁, rfl⟩ ⟨m₂, y₂, z₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append y₁ y₂, Fin.append z₁ z₂, ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  obtain ⟨m, y, z, ht_eq⟩ := hsum_alg (coordSphereCoaction hact ⟨x, hx⟩)
  obtain ⟨d, f, c, horth, hspan⟩ := exists_haar_orthonormal_span_tuple W z
  let w : Fin d → SubmanifoldAlgebra N R := fun p ↦ ∑ r : Fin m, c r p • (y r).1
  have hΦx : Φ x = ∑ p : Fin d, SpatialTensorProduct.tmul _ W.A (w p) (f p).1 := by
    change liftSphereCoaction W.isBiunitaryMatrix_u hact
      (⟨x, hx⟩ : SubmanifoldAlgebra.coordAlgebra N R).1 = _
    rw [← subCoordTensorHom_coordSphereCoaction hact ⟨x, hx⟩, ht_eq, map_sum]
    calc ∑ r : Fin m, subCoordTensorHom R W.coordAlgebra.subtype (y r ⊗ₜ[ℂ] z r)
        = ∑ r : Fin m, ∑ p : Fin d,
            SpatialTensorProduct.tmul _ W.A (c r p • (y r).1) (f p).1 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hspan r, TensorProduct.tmul_sum, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [TensorProduct.tmul_smul, map_smul, subCoordTensorHom_tmul]
          exact (LinearMap.map_smul₂ _ _ _ _).symm
      _ = ∑ p : Fin d, SpatialTensorProduct.tmul _ W.A (w p) (f p).1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ (LinearMap.map_sum₂ _ _ _ _).symm
  have hslice_prod : SpatialTensorProduct.sliceRight W.haarState (Φ (star x * x)) =
      ∑ p : Fin d, star (w p) * w p := by
    rw [map_mul, map_star, hΦx, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, SpatialTensorProduct.star_tmul, SpatialTensorProduct.tmul_mul_tmul,
      map_sum, SpatialTensorProduct.sliceRight_tmul, horth]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_eq_single p]
    · simp
    · intro q hqp; simp [Ne.symm hqp]
  have hsum_w0 : ∑ p : Fin d, star (w p) * w p = 0 := by
    rw [← hslice_prod, herg (star x * x), hzero, zero_smul]
  have hw0 : ∀ p : Fin d, w p = 0 := eq_zero_of_sum_star_mul_self_eq_zero hsum_w0
  have hΦx_zero : Φ x = 0 := by
    rw [hΦx]; exact Finset.sum_eq_zero fun p _ ↦ by rw [hw0 p, LinearMap.map_zero₂]
  have hcounit := DFunLike.congr_fun (sliceRightCharHom_counit_comp_liftSphereCoaction hact) x
  change SpatialTensorProduct.sliceRightCharHom W.counit (Φ x) = x at hcounit
  rw [hΦx_zero, map_zero] at hcounit
  exact hcounit.symm

/-- Restricted coordinate `*`-algebra homomorphism `𝒞(X_R) →⋆ₐ[ℂ] 𝒞(S_W)` induced by
`firstRowHom W hrow0`. -/
noncomputable def firstRowCoordHom {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    SubmanifoldAlgebra.coordAlgebra N R →⋆ₐ[ℂ] firstRowCoordAlgebra W where
  toFun x := ⟨firstRowHom W hrow0 x.1, by
    rw [← map_coordAlgebra_firstRowHom W hrow0]; exact ⟨x.1, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one (firstRowHom W hrow0))
  map_mul' x y := Subtype.ext (map_mul (firstRowHom W hrow0) x.1 y.1)
  map_zero' := Subtype.ext (map_zero (firstRowHom W hrow0))
  map_add' x y := Subtype.ext (map_add (firstRowHom W hrow0) x.1 y.1)
  commutes' z := Subtype.ext ((firstRowHom W hrow0).commutes z)
  map_star' x := Subtype.ext (map_star (firstRowHom W hrow0) x.1)

@[simp]
theorem firstRowCoordHom_coe {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (x : SubmanifoldAlgebra.coordAlgebra N R) :
    (firstRowCoordHom W hrow0 x : W.A) = firstRowHom W hrow0 x.1 := rfl

theorem surjective_firstRowCoordHom {N : ℕ} [NeZero N] {R : Set (StarPolynomial ℂ (Fin N))}
    (W : WoronowiczAlgebra.{0} N) (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0) :
    Surjective (firstRowCoordHom W hrow0) := by
  rintro ⟨y, hy⟩
  rw [← map_coordAlgebra_firstRowHom W hrow0] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem injective_firstRowCoordHom_of_ergodic {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (herg : ∀ a : SubmanifoldAlgebra N R,
      SpatialTensorProduct.sliceRight W.haarState
        (liftSphereCoaction W.isBiunitaryMatrix_u hact a) =
      sphereHaarState W hrow0 a • 1) :
    Injective (firstRowCoordHom W hrow0) := by
  intro x y hxy
  have hsub : firstRowHom W hrow0 (x - y).1 = 0 := by
    have h0 : firstRowCoordHom W hrow0 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact congrArg Subtype.val h0
  have hhaar0 : sphereHaarState W hrow0 (star (x - y).1 * (x - y).1) = 0 := by
    rw [sphereHaarState_apply, map_mul, map_star, hsub, mul_zero, map_zero]
  have heq0 :=
    (sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic hact hrow0 herg (x - y).2).mp hhaar0
  exact sub_eq_zero.mp (Subtype.ext heq0)

/-- **Algebraic Identification `𝒞(X_R) ≃⋆ₐ[ℂ] 𝒞(S_W)` (Theorem 16.36b)**: whenever `Φ` is ergodic,
`firstRowCoordHom W hrow0` is a unital `*`-algebra isomorphism. -/
noncomputable def firstRowCoordEquivOfErgodic {N : ℕ} [NeZero N]
    {R : Set (StarPolynomial ℂ (Fin N))} {W : WoronowiczAlgebra.{0} N}
    (hact : IsAffineSphereAction R W.u)
    (hrow0 : ∀ f ∈ R, StarPolynomial.lift (fun i ↦ W.u 0 i) f = 0)
    (herg : ∀ a : SubmanifoldAlgebra N R,
      SpatialTensorProduct.sliceRight W.haarState
        (liftSphereCoaction W.isBiunitaryMatrix_u hact a) =
      sphereHaarState W hrow0 a • 1) :
    SubmanifoldAlgebra.coordAlgebra N R ≃⋆ₐ[ℂ] firstRowCoordAlgebra W :=
  StarAlgEquiv.ofBijective (firstRowCoordHom W hrow0)
    ⟨injective_firstRowCoordHom_of_ergodic hact hrow0 herg, surjective_firstRowCoordHom W hrow0⟩

end WeingartenAndFaithfulness

/-! ### 3. Weingarten integration, ergodicity, and `𝒞(S) ≃⋆ₐ 𝒞(S_U)` for the four basic spheres -/

section FourBasicSpheres

lemma hrow0_freeComplexSphere (N : ℕ) [NeZero N] :
    ∀ f ∈ (∅ : Set (StarPolynomial ℂ (Fin N))),
      StarPolynomial.lift (fun i ↦ (FreeUnitaryWoronowicz N).u 0 i) f = 0 :=
  fun _ hf ↦ False.elim hf

lemma hrow0_freeRealSphere (N : ℕ) [NeZero N] :
    ∀ f ∈ selfAdjointRels N,
      StarPolynomial.lift (fun i ↦ (FreeOrthogonalWoronowicz N).u 0 i) f = 0 := by
  rintro _ ⟨i, rfl⟩
  rw [map_sub, map_star, StarPolynomial.lift_X]
  change FreeOrthogonalAlgebra.u N 0 i - star (FreeOrthogonalAlgebra.u N 0 i) = 0
  rw [FreeOrthogonalAlgebra.star_u, sub_self]

lemma hrow0_classicalComplexSphere (N : ℕ) [NeZero N] :
    ∀ f ∈ commSphereRels N,
      StarPolynomial.lift (fun i ↦ (ClassicalUnitaryWoronowicz N).u 0 i) f = 0 := by
  rintro _ (⟨i, k, rfl⟩ | ⟨i, k, rfl⟩) <;> simp [mul_comm]

lemma hrow0_classicalRealSphere (N : ℕ) [NeZero N] :
    ∀ f ∈ realCommSphereRels N,
      StarPolynomial.lift (fun i ↦ (ClassicalOrthogonalWoronowicz N).u 0 i) f = 0 := by
  rintro _ (⟨i, rfl⟩ | (⟨i, k, rfl⟩ | ⟨i, k, rfl⟩))
  · rw [map_sub, map_star, StarPolynomial.lift_X, sub_eq_zero]
    exact ContinuousMap.ext fun g ↦ (g.2 0 i).symm
  · simp [mul_comm]
  · simp [mul_comm]

/-- Sphere Weingarten Formula for `S^{N-1}_{ℂ,+}` (`R = ∅`, `U_N^+`, `NC₂(·, c)`). -/
theorem freeComplexSphere_weingarten (N : ℕ) [NeZero N] {k : ℕ} (c : Fin k → Bool)
    (i : Fin k → Fin N) :
    sphereHaarState (FreeUnitaryWoronowicz N) (hrow0_freeComplexSphere N)
        (coloredTupleProd c (SubmanifoldAlgebra.coord N ∅) i) =
      ∑ π : ncMatchingPairings k c, ∑ σ : ncMatchingPairings k c,
        partKronecker σ.1 i * weingartenMatrix N (ncMatchingPairings k c) π σ :=
  sphere_weingarten_formula_of_isEasy (hrow0_freeComplexSphere N) (isEasy_freeUnitary N) c i

/-- Ergodicity `(id ⊗ ∫_{U_N^+})(Φ x) = (∫_{S^{N-1}_{ℂ,+}} x) • 1` for `S^{N-1}_{ℂ,+}`. -/
theorem freeComplexSphere_ergodic (N : ℕ) [NeZero N] (x : SubmanifoldAlgebra N ∅) :
    SpatialTensorProduct.sliceRight (FreeUnitaryWoronowicz N).haarState
        (liftSphereCoaction (FreeUnitaryWoronowicz N).isBiunitaryMatrix_u
          (fun _ hf ↦ False.elim hf) x) =
      sphereHaarState (FreeUnitaryWoronowicz N) (hrow0_freeComplexSphere N) x • 1 :=
  sliceRight_haarState_liftSphereCoaction_of_isEasy (fun _ hf ↦ False.elim hf)
    (hrow0_freeComplexSphere N) (isEasy_freeUnitary N)
    (fun _ _ _ hπ ↦ sum_partKronecker_coloredTupleProd_ncMatching
      (SubmanifoldAlgebra.sum_coord_mul_star_coord N ∅)
      (SubmanifoldAlgebra.sum_star_coord_mul_coord N ∅) hπ) x

/-- Coordinate faithfulness of `∫_{S^{N-1}_{ℂ,+}}` on `𝒞(S^{N-1}_{ℂ,+})`. -/
theorem freeComplexSphere_haar_faithful_coord (N : ℕ) [NeZero N]
    {x : SubmanifoldAlgebra N ∅} (hx : x ∈ SubmanifoldAlgebra.coordAlgebra N ∅) :
    sphereHaarState (FreeUnitaryWoronowicz N) (hrow0_freeComplexSphere N) (star x * x) = 0 ↔
      x = 0 :=
  sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic (fun _ hf ↦ False.elim hf)
    (hrow0_freeComplexSphere N) (freeComplexSphere_ergodic N) hx

/-- Coordinate `*`-algebra isomorphism `𝒞(S^{N-1}_{ℂ,+}) ≃⋆ₐ[ℂ] 𝒞(S_{U_N^+})`. -/
noncomputable def freeComplexSphereFirstRowCoordEquiv (N : ℕ) [NeZero N] :
    SubmanifoldAlgebra.coordAlgebra N ∅ ≃⋆ₐ[ℂ] firstRowCoordAlgebra (FreeUnitaryWoronowicz N) :=
  firstRowCoordEquivOfErgodic (fun _ hf ↦ False.elim hf)
    (hrow0_freeComplexSphere N) (freeComplexSphere_ergodic N)

/-- Sphere Weingarten Formula for `S^{N-1}_{ℝ,+}` (`selfAdjointRels N`, `O_N^+`, `NC₂`). -/
theorem freeRealSphere_weingarten (N : ℕ) [NeZero N] {k : ℕ} (c : Fin k → Bool)
    (i : Fin k → Fin N) :
    sphereHaarState (FreeOrthogonalWoronowicz N) (hrow0_freeRealSphere N)
        (coloredTupleProd c (SubmanifoldAlgebra.coord N (selfAdjointRels N)) i) =
      ∑ π : ncPairings k c, ∑ σ : ncPairings k c,
        partKronecker σ.1 i * weingartenMatrix N (ncPairings k c) π σ :=
  sphere_weingarten_formula_of_isEasy (hrow0_freeRealSphere N) (isEasy_freeOrthogonal N) c i

/-- Ergodicity `(id ⊗ ∫_{O_N^+})(Φ x) = (∫_{S^{N-1}_{ℝ,+}} x) • 1` for `S^{N-1}_{ℝ,+}`. -/
theorem freeRealSphere_ergodic (N : ℕ) [NeZero N] (x : FreeRealSphereAlgebra N) :
    SpatialTensorProduct.sliceRight (FreeOrthogonalWoronowicz N).haarState
        (liftSphereCoaction (FreeOrthogonalWoronowicz N).isBiunitaryMatrix_u
          (isAffineSphereAction_freeOrthogonal N) x) =
      sphereHaarState (FreeOrthogonalWoronowicz N) (hrow0_freeRealSphere N) x • 1 :=
  sliceRight_haarState_liftSphereCoaction_of_isEasy (isAffineSphereAction_freeOrthogonal N)
    (hrow0_freeRealSphere N) (isEasy_freeOrthogonal N)
    (fun _ _ _ hπ ↦ sum_partKronecker_coloredTupleProd_ncPairing
      (FreeRealSphereAlgebra.star_gen N)
      (by simpa only [sq] using FreeRealSphereAlgebra.sum_gen_sq N) hπ) x

/-- Coordinate faithfulness of `∫_{S^{N-1}_{ℝ,+}}` on `𝒞(S^{N-1}_{ℝ,+})`. -/
theorem freeRealSphere_haar_faithful_coord (N : ℕ) [NeZero N]
    {x : FreeRealSphereAlgebra N} (hx : x ∈ SubmanifoldAlgebra.coordAlgebra N (selfAdjointRels N)) :
    sphereHaarState (FreeOrthogonalWoronowicz N) (hrow0_freeRealSphere N) (star x * x) = 0 ↔
      x = 0 :=
  sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic (isAffineSphereAction_freeOrthogonal N)
    (hrow0_freeRealSphere N) (freeRealSphere_ergodic N) hx

/-- Coordinate `*`-algebra isomorphism `𝒞(S^{N-1}_{ℝ,+}) ≃⋆ₐ[ℂ] 𝒞(S_{O_N^+})`. -/
noncomputable def freeRealSphereFirstRowCoordEquiv (N : ℕ) [NeZero N] :
    SubmanifoldAlgebra.coordAlgebra N (selfAdjointRels N) ≃⋆ₐ[ℂ]
      firstRowCoordAlgebra (FreeOrthogonalWoronowicz N) :=
  firstRowCoordEquivOfErgodic (isAffineSphereAction_freeOrthogonal N)
    (hrow0_freeRealSphere N) (freeRealSphere_ergodic N)

/-- Sphere Weingarten Formula for `S^{N-1}_ℂ` (`commSphereRels N`, `U_N`, `𝒫₂(·, c)`). -/
theorem classicalComplexSphere_weingarten (N : ℕ) [NeZero N] {k : ℕ} (c : Fin k → Bool)
    (i : Fin k → Fin N) :
    sphereHaarState (ClassicalUnitaryWoronowicz N) (hrow0_classicalComplexSphere N)
        (coloredTupleProd c (SubmanifoldAlgebra.coord N (commSphereRels N)) i) =
      ∑ π : matchingPairings k c, ∑ σ : matchingPairings k c,
        partKronecker σ.1 i * weingartenMatrix N (matchingPairings k c) π σ :=
  sphere_weingarten_formula_of_isEasy (hrow0_classicalComplexSphere N)
    (isEasy_classicalUnitary N) c i

/-- Ergodicity `(id ⊗ ∫_{U_N})(Φ x) = (∫_{S^{N-1}_ℂ} x) • 1` for `S^{N-1}_ℂ`. -/
theorem classicalComplexSphere_ergodic (N : ℕ) [NeZero N]
    (x : SubmanifoldAlgebra N (commSphereRels N)) :
    SpatialTensorProduct.sliceRight (ClassicalUnitaryWoronowicz N).haarState
        (liftSphereCoaction (ClassicalUnitaryWoronowicz N).isBiunitaryMatrix_u
          (isAffineSphereAction_commSphere_of_comm N (ClassicalUnitaryWoronowicz N).u) x) =
      sphereHaarState (ClassicalUnitaryWoronowicz N) (hrow0_classicalComplexSphere N) x • 1 :=
  sliceRight_haarState_liftSphereCoaction_of_isEasy
    (isAffineSphereAction_commSphere_of_comm N (ClassicalUnitaryWoronowicz N).u)
    (hrow0_classicalComplexSphere N) (isEasy_classicalUnitary N)
    (fun _ _ _ hπ ↦ sum_partKronecker_coloredTupleProd_matching_comm
      (SubmanifoldAlgebra.sum_star_coord_mul_coord N (commSphereRels N)) hπ) x

/-- Coordinate faithfulness of `∫_{S^{N-1}_ℂ}` on `𝒞(S^{N-1}_ℂ)`. -/
theorem classicalComplexSphere_haar_faithful_coord (N : ℕ) [NeZero N]
    {x : SubmanifoldAlgebra N (commSphereRels N)}
    (hx : x ∈ SubmanifoldAlgebra.coordAlgebra N (commSphereRels N)) :
    sphereHaarState (ClassicalUnitaryWoronowicz N) (hrow0_classicalComplexSphere N)
        (star x * x) = 0 ↔ x = 0 :=
  sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic
    (isAffineSphereAction_commSphere_of_comm N (ClassicalUnitaryWoronowicz N).u)
    (hrow0_classicalComplexSphere N) (classicalComplexSphere_ergodic N) hx

/-- Coordinate `*`-algebra isomorphism `𝒞(S^{N-1}_ℂ) ≃⋆ₐ[ℂ] 𝒞(S_{U_N})`. -/
noncomputable def classicalComplexSphereFirstRowCoordEquiv (N : ℕ) [NeZero N] :
    SubmanifoldAlgebra.coordAlgebra N (commSphereRels N) ≃⋆ₐ[ℂ]
      firstRowCoordAlgebra (ClassicalUnitaryWoronowicz N) :=
  firstRowCoordEquivOfErgodic
    (isAffineSphereAction_commSphere_of_comm N (ClassicalUnitaryWoronowicz N).u)
    (hrow0_classicalComplexSphere N) (classicalComplexSphere_ergodic N)

/-- Sphere Weingarten Formula for `S^{N-1}_ℝ` (`realCommSphereRels N`, `O_N`, `𝒫₂`). -/
theorem classicalRealSphere_weingarten (N : ℕ) [NeZero N] {k : ℕ} (c : Fin k → Bool)
    (i : Fin k → Fin N) :
    sphereHaarState (ClassicalOrthogonalWoronowicz N) (hrow0_classicalRealSphere N)
        (coloredTupleProd c (SubmanifoldAlgebra.coord N (realCommSphereRels N)) i) =
      ∑ π : brauerPairings k c, ∑ σ : brauerPairings k c,
        partKronecker σ.1 i * weingartenMatrix N (brauerPairings k c) π σ :=
  sphere_weingarten_formula_of_isEasy (hrow0_classicalRealSphere N)
    (isEasy_classicalOrthogonal N) c i

/-- Ergodicity `(id ⊗ ∫_{O_N})(Φ x) = (∫_{S^{N-1}_ℝ} x) • 1` for `S^{N-1}_ℝ`. -/
theorem classicalRealSphere_ergodic (N : ℕ) [NeZero N]
    (x : SubmanifoldAlgebra N (realCommSphereRels N)) :
    SpatialTensorProduct.sliceRight (ClassicalOrthogonalWoronowicz N).haarState
        (liftSphereCoaction (ClassicalOrthogonalWoronowicz N).isBiunitaryMatrix_u
          (isAffineSphereAction_realCommSphere_of_comm N (ClassicalOrthogonalWoronowicz N).u
            (fun i j ↦ ContinuousMap.ext fun g ↦ g.2 i j)) x) =
      sphereHaarState (ClassicalOrthogonalWoronowicz N) (hrow0_classicalRealSphere N) x • 1 := by
  have hsa (r : Fin N) :
      star (SubmanifoldAlgebra.coord N (realCommSphereRels N) r) =
        SubmanifoldAlgebra.coord N (realCommSphereRels N) r :=
    (sub_eq_zero.mp (by
      simpa only [map_sub, map_star, StarPolynomial.lift_X] using
        SubmanifoldAlgebra.lift_coord_eq_zero_of_mem (N := N) (R := realCommSphereRels N)
          (Or.inl ⟨r, rfl⟩))).symm
  have hsq : ∑ r : Fin N,
      SubmanifoldAlgebra.coord N (realCommSphereRels N) r *
        SubmanifoldAlgebra.coord N (realCommSphereRels N) r = 1 := by
    have h := SubmanifoldAlgebra.sum_star_coord_mul_coord N (realCommSphereRels N)
    simpa only [hsa] using h
  exact sliceRight_haarState_liftSphereCoaction_of_isEasy
    (isAffineSphereAction_realCommSphere_of_comm N (ClassicalOrthogonalWoronowicz N).u
      (fun i j ↦ ContinuousMap.ext fun g ↦ g.2 i j))
    (hrow0_classicalRealSphere N) (isEasy_classicalOrthogonal N)
    (fun _ _ _ hπ ↦ sum_partKronecker_coloredTupleProd_pairing_comm hsa hsq hπ) x

/-- Coordinate faithfulness of `∫_{S^{N-1}_ℝ}` on `𝒞(S^{N-1}_ℝ)`. -/
theorem classicalRealSphere_haar_faithful_coord (N : ℕ) [NeZero N]
    {x : SubmanifoldAlgebra N (realCommSphereRels N)}
    (hx : x ∈ SubmanifoldAlgebra.coordAlgebra N (realCommSphereRels N)) :
    sphereHaarState (ClassicalOrthogonalWoronowicz N) (hrow0_classicalRealSphere N)
        (star x * x) = 0 ↔ x = 0 :=
  sphereHaarState_star_mul_self_eq_zero_iff_of_ergodic
    (isAffineSphereAction_realCommSphere_of_comm N (ClassicalOrthogonalWoronowicz N).u
      (fun i j ↦ ContinuousMap.ext fun g ↦ g.2 i j))
    (hrow0_classicalRealSphere N) (classicalRealSphere_ergodic N) hx

/-- Coordinate `*`-algebra isomorphism `𝒞(S^{N-1}_ℝ) ≃⋆ₐ[ℂ] 𝒞(S_{O_N})`. -/
noncomputable def classicalRealSphereFirstRowCoordEquiv (N : ℕ) [NeZero N] :
    SubmanifoldAlgebra.coordAlgebra N (realCommSphereRels N) ≃⋆ₐ[ℂ]
      firstRowCoordAlgebra (ClassicalOrthogonalWoronowicz N) :=
  firstRowCoordEquivOfErgodic
    (isAffineSphereAction_realCommSphere_of_comm N (ClassicalOrthogonalWoronowicz N).u
      (fun i j ↦ ContinuousMap.ext fun g ↦ g.2 i j))
    (hrow0_classicalRealSphere N) (classicalRealSphere_ergodic N)

end FourBasicSpheres

end CStarAlgebra
