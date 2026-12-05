module

public import PaperLib.Algebra.AlgebraVariety.DerivationBound
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Associativity, Centroid Linear Systems, and Non-Unital Inner Derivations

Coordinate and invariant theory of associativity, commutativity, commutative centers, centroids,
and non-unital inner derivations on finite-dimensional algebra varieties:

1. **Non-unital associative inner derivations (`NonAssocRing`)**: `adEnd`, `innerDerivation` (with
   bridge to `TauCeti.innerDerivation`), `innerDerivationSubmodule`, `innerDerivationIdeal`,
   `(A ⧸ commCenter R A) ≃ₗ[R] innerDerivationSubmodule R A`, dimension formulas, and invariance.
2. **Associativity, commutativity & matrix-endomorphism API (`AlgebraVariety`)**: `assocIdentity`,
   `commIdentity`, `AlgStruct.mul_assoc_iff`, `AlgStruct.nonUnitalRingOfAssoc`,
   `AlgStruct.mul_comm_iff`, `AlgStruct.mem_commCenter_iff`, `AlgStruct.endOfMatrix`,
   `AlgStruct.matrixOfEnd`, and `AlgStruct.rightAdMatrix`.
3. **Centroid linear system & linear parameterization helpers (`AlgebraVariety`)**:
   `centroidSystemMatrix`, `centroidSubmoduleEquivKer`, rank-nullity dimension formulas,
   Zariski-closedness of high-centroid loci, weak upper semicontinuity, and parameterized submodule
   dimension lemmas.
4. **Concrete separation witness**: `strictUpperTriStruct K` realizing dimensions `(1, 2, 3, 4)` for
   `(commCenter, innerDerivationSubmodule, centroidSubmodule, derivationLieAlgebra)`.

## Main declarations

- `NonAssocRing.commCenterEquivOfAlgEquiv`, `NonAssocRing.adEnd`, `NonAssocRing.innerDerivation`,
  `NonAssocRing.innerDerivation_eq_tauCeti`, `NonAssocRing.lie_derivation_innerDerivation`,
  `NonAssocRing.lie_innerDerivation_innerDerivation`, `NonAssocRing.innerDerivationSubmodule`,
  `NonAssocRing.innerDerivationIdeal`, `NonAssocRing.innerDerivationIdealEquivSubmodule`,
  `NonAssocRing.ker_adEnd_eq_commCenter`, `NonAssocRing.ker_innerDerivation_eq_commCenter`,
  `NonAssocRing.quotientCommCenterEquivInnerDerivationSubmodule`,
  `NonAssocRing.finrank_commCenter_add_finrank_innerDerivationSubmodule`,
  `NonAssocRing.finrank_innerDerivationSubmodule_le_derivationLieAlgebra`,
  `NonAssocRing.innerDerivationSubmoduleEquivOfAlgEquiv`
- `AlgebraVariety.assocIdentity`, `AlgebraVariety.satisfiesIdentity_assocIdentity_iff`,
  `AlgebraVariety.commIdentity`, `AlgebraVariety.satisfiesIdentity_commIdentity_iff`,
  `AlgebraVariety.AlgStruct.mul_assoc_iff`, `AlgebraVariety.AlgStruct.nonUnitalRingOfAssoc`,
  `AlgebraVariety.AlgStruct.mul_comm_iff`, `AlgebraVariety.AlgStruct.mem_commCenter_iff`,
  `AlgebraVariety.finrank_commCenter_eq_of_isomorphic`, `AlgebraVariety.AlgStruct.endOfMatrix`,
  `AlgebraVariety.AlgStruct.matrixOfEnd`, `AlgebraVariety.AlgStruct.rightAdMatrix`,
  `AlgebraVariety.AlgStruct.endOfMatrix_mem_derivationLieAlgebra_iff`,
  `AlgebraVariety.AlgStruct.endOfMatrix_mem_innerDerivationSubmodule_iff`
- `AlgebraVariety.centroidSystemMatrix`, `AlgebraVariety.toLin'_mem_centroidSubmodule_iff`,
  `AlgebraVariety.AlgStruct.endOfMatrix_mem_centroidSubmodule_iff`,
  `AlgebraVariety.centroidSubmoduleEquivKer`,
  `AlgebraVariety.finrank_centroidSubmodule_eq_sub_rank`,
  `AlgebraVariety.isZariskiClosed_finrank_centroidSubmodule_ge`,
  `AlgebraVariety.finrank_centroidSubmodule_le_of_mem_zariskiClosure_orbit`,
  `AlgebraVariety.centroidSubmoduleEquivOfAlgEquiv`,
  `AlgebraVariety.finrank_centroidSubmodule_eq_of_isomorphic`
- `AlgebraVariety.equivFinFunOfRangeEq`, `AlgebraVariety.finrank_eq_of_linear_param`,
  `AlgebraVariety.AlgStruct.finrank_submodule_eq_of_coord_param`,
  `AlgebraVariety.AlgStruct.finrank_endSubmodule_eq_of_matrix_param`,
  `AlgebraVariety.AlgStruct.finrank_derivationLieAlgebra_eq_of_matrix_param`,
  `AlgebraVariety.AlgStruct.finrank_centroidSubmodule_eq_of_matrix_param`,
  `AlgebraVariety.strictUpperTriStruct`, `AlgebraVariety.strictUpperTriStruct_invariants`
-/

open scoped Matrix

public section

namespace NonAssocRing

/-! ### 1. Non-Unital Associative Inner Derivations -/

section CommCenterEquiv
variable {R A B : Type*} [CommSemiring R]
  [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocSemiring B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- A non-unital algebra equivalence restricts to an `R`-linear equivalence of commutative centers.
-/
def commCenterEquivOfAlgEquiv (e : A ≃ₙₐ[R] B) : commCenter R A ≃ₗ[R] commCenter R B where
  toFun z := ⟨e z.1, mem_commCenter_iff.mpr fun y ↦ by
    calc e z.1 * y = e z.1 * e (e.symm y) := by rw [e.apply_symm_apply]
      _ = e (z.1 * e.symm y) := (map_mul e z.1 (e.symm y)).symm
      _ = e (e.symm y * z.1) := by rw [mem_commCenter_iff.mp z.2]
      _ = y * e z.1 := by rw [map_mul, e.apply_symm_apply]⟩
  invFun w := ⟨e.symm w.1, mem_commCenter_iff.mpr fun x ↦ by
    calc e.symm w.1 * x = e.symm w.1 * e.symm (e x) := by rw [e.symm_apply_apply]
      _ = e.symm (w.1 * e x) := (map_mul e.symm w.1 (e x)).symm
      _ = e.symm (e x * w.1) := by rw [mem_commCenter_iff.mp w.2]
      _ = x * e.symm w.1 := by rw [map_mul, e.symm_apply_apply]⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' z₁ z₂ := Subtype.ext (map_add e z₁.1 z₂.1)
  map_smul' r z := Subtype.ext (map_smul e r z.1)

@[simp, grind =] theorem commCenterEquivOfAlgEquiv_apply (e : A ≃ₙₐ[R] B) (z : commCenter R A) :
    (commCenterEquivOfAlgEquiv e z : B) = e z.1 := (rfl)

@[simp, grind =] theorem commCenterEquivOfAlgEquiv_symm_apply (e : A ≃ₙₐ[R] B)
    (w : commCenter R B) : ((commCenterEquivOfAlgEquiv e).symm w : A) = e.symm w.1 := (rfl)
end CommCenterEquiv

section InnerDerivation
variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The adjoint commutator endomorphism `a ↦ (x ↦ a * x - x * a)` of a non-unital associative
`R`-algebra `A`, bundled as an `R`-linear map `A →ₗ[R] Module.End R A`. -/
def adEnd : A →ₗ[R] Module.End R A where
  toFun a := LinearMap.mulLeft R a - LinearMap.mulRight R a
  map_add' a b := LinearMap.ext fun x ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, add_mul, mul_add]; abel
  map_smul' r a := LinearMap.ext fun x ↦ by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Definitional unfolding of `NonAssocRing.adEnd`. -/
theorem adEnd_def (a : A) : adEnd R a = LinearMap.mulLeft R a - LinearMap.mulRight R a := (rfl)

@[simp, grind =] theorem adEnd_apply (a x : A) : adEnd R a x = a * x - x * a := (rfl)

/-- For any `a : A` in a non-unital associative `R`-algebra, `adEnd R a` is a derivation. -/
theorem adEnd_mem_derivationLieAlgebra (a : A) : adEnd R a ∈ TauCeti.derivationLieAlgebra R A := by
  rw [TauCeti.mem_derivationLieAlgebra]; intro x y
  simp only [adEnd_apply, sub_mul, mul_sub, mul_assoc]; abel

/-- The inner derivation map `a ↦ ad_a` as an `R`-linear map into `TauCeti.derivationLieAlgebra`. -/
def innerDerivation : A →ₗ[R] TauCeti.derivationLieAlgebra R A where
  toFun a := ⟨adEnd R a, adEnd_mem_derivationLieAlgebra R a⟩
  map_add' a b := Subtype.ext (map_add (adEnd R) a b)
  map_smul' r a := Subtype.ext (map_smul (adEnd R) r a)

variable {R}
@[simp, grind =] theorem coe_innerDerivation (a : A) :
    (innerDerivation R a : Module.End R A) = adEnd R a := (rfl)

/-- Pointwise evaluation of `NonAssocRing.innerDerivation`. -/
theorem innerDerivation_apply (a x : A) :
    (innerDerivation R a : Module.End R A) x = a * x - x * a := (rfl)

section LieLaws
attribute [local instance 100] LieRing.ofAssociativeRing
/-- The Lie bracket `⁅D, innerDerivation R a⁆` equals `innerDerivation R (D a)`. -/
theorem lie_derivation_innerDerivation (D : TauCeti.derivationLieAlgebra R A) (a : A) :
    ⁅D, innerDerivation R a⁆ = innerDerivation R ((D : Module.End R A) a) := by
  apply TauCeti.derivationLieAlgebra.ext; intro x
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
    _root_.mul_apply_eq_comp, coe_innerDerivation, adEnd_apply, map_sub,
    TauCeti.derivationLieAlgebra.leibniz]; abel

/-- The Lie bracket of two inner derivations is `innerDerivation R (a * b - b * a)`. -/
theorem lie_innerDerivation_innerDerivation (a b : A) :
    ⁅innerDerivation R a, innerDerivation R b⁆ = innerDerivation R (a * b - b * a) := by
  simpa only [coe_innerDerivation, adEnd_apply] using
    lie_derivation_innerDerivation (innerDerivation R a) b
end LieLaws
end InnerDerivation

section TauCetiBridge
attribute [local instance 100] LieRing.ofAssociativeRing
/-- On a unital associative `R`-algebra `B`, `NonAssocRing.innerDerivation` has the same underlying
endomorphism as `TauCeti.innerDerivation`. -/
theorem coe_innerDerivation_eq_tauCeti (R : Type*) {B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (b : B) :
    (innerDerivation R b : Module.End R B) = (TauCeti.innerDerivation R b : Module.End R B) := by
  ext x; simp [Ring.lie_def]

/-- On a unital associative `R`-algebra `B`, `NonAssocRing.innerDerivation` agrees with
`TauCeti.innerDerivation`. -/
theorem innerDerivation_eq_tauCeti (R : Type*) {B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (b : B) : innerDerivation R b = TauCeti.innerDerivation R b :=
  TauCeti.derivationLieAlgebra.ext fun x ↦
    LinearMap.congr_fun (coe_innerDerivation_eq_tauCeti R b) x
end TauCetiBridge

section InnerDerivationSubmoduleAndIdeal
variable (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The `R`-submodule `Inn_R(A) ⊆ End_R(A)` of inner derivations of `A`. -/
def innerDerivationSubmodule : Submodule R (Module.End R A) := LinearMap.range (adEnd R (A := A))

/-- Definitional unfolding of `NonAssocRing.innerDerivationSubmodule`. -/
theorem innerDerivationSubmodule_def :
    innerDerivationSubmodule R A = LinearMap.range (adEnd R (A := A)) := (rfl)

variable {R A}
@[simp, grind =] theorem mem_innerDerivationSubmodule_iff {D : Module.End R A} :
    D ∈ innerDerivationSubmodule R A ↔ ∃ a : A, adEnd R a = D := Iff.rfl

/-- Every `adEnd R a` belongs to `innerDerivationSubmodule R A`. -/
theorem adEnd_mem_innerDerivationSubmodule (a : A) :
    adEnd R a ∈ innerDerivationSubmodule R A := ⟨a, rfl⟩

/-- Right-commutator characterization: `D ∈ innerDerivationSubmodule R A` iff `D x = x * w - w * x`
for some `w : A`. -/
theorem mem_innerDerivationSubmodule_iff_right_commutator {D : Module.End R A} :
    D ∈ innerDerivationSubmodule R A ↔ ∃ w : A, ∀ x : A, D x = x * w - w * x := by
  rw [mem_innerDerivationSubmodule_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨-a, fun x ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ⟨-w, LinearMap.ext fun x ↦ ?_⟩⟩
  · rw [← ha, adEnd_apply, mul_neg, neg_mul]; abel
  · rw [adEnd_apply, hw x, neg_mul, mul_neg]; abel

/-- Every element of `innerDerivationSubmodule R A` belongs to `TauCeti.derivationLieAlgebra R A`.
-/
theorem mem_derivationLieAlgebra_of_mem_innerDerivationSubmodule {D : Module.End R A}
    (hD : D ∈ innerDerivationSubmodule R A) : D ∈ TauCeti.derivationLieAlgebra R A := by
  rcases mem_innerDerivationSubmodule_iff.mp hD with ⟨a, rfl⟩
  exact adEnd_mem_derivationLieAlgebra R a

section ToSubmoduleLe
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R A) in
/-- `innerDerivationSubmodule R A` is contained in `(TauCeti.derivationLieAlgebra R A)`. -/
theorem innerDerivationSubmodule_le_derivationLieAlgebra :
    innerDerivationSubmodule R A ≤ (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  fun _ hD ↦ mem_derivationLieAlgebra_of_mem_innerDerivationSubmodule hD
end ToSubmoduleLe

variable (R A) in
/-- The Lie ideal `Inn_R(A) ◁ Der_R(A)` of inner derivations of `A`. -/
def innerDerivationIdeal : LieIdeal R (TauCeti.derivationLieAlgebra R A) where
  toSubmodule := LinearMap.range (innerDerivation R (A := A))
  lie_mem := by
    rintro D _ ⟨a, rfl⟩; exact ⟨(D : Module.End R A) a, (lie_derivation_innerDerivation D a).symm⟩

@[simp, grind =] theorem mem_innerDerivationIdeal_iff {D : TauCeti.derivationLieAlgebra R A} :
    D ∈ innerDerivationIdeal R A ↔ ∃ a : A, innerDerivation R a = D := Iff.rfl

variable (R A) in
/-- Canonical `R`-linear equivalence between `innerDerivationIdeal R A` and
`innerDerivationSubmodule R A`. -/
def innerDerivationIdealEquivSubmodule :
    innerDerivationIdeal R A ≃ₗ[R] innerDerivationSubmodule R A where
  toFun D := ⟨(D.1 : Module.End R A), by
    rcases mem_innerDerivationIdeal_iff.mp D.2 with ⟨a, ha⟩; exact ⟨a, congrArg Subtype.val ha⟩⟩
  invFun E := ⟨⟨E.1, mem_derivationLieAlgebra_of_mem_innerDerivationSubmodule E.2⟩, by
    rcases mem_innerDerivationSubmodule_iff.mp E.2 with ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp, grind =] theorem innerDerivationIdealEquivSubmodule_apply
    (D : innerDerivationIdeal R A) :
    (innerDerivationIdealEquivSubmodule R A D : Module.End R A) = (D.1 : Module.End R A) := (rfl)

@[simp, grind =] theorem innerDerivationIdealEquivSubmodule_symm_apply
    (E : innerDerivationSubmodule R A) :
    (((innerDerivationIdealEquivSubmodule R A).symm E).1 : Module.End R A) = E.1 := (rfl)

/-- The kernel of `adEnd R` equals `commCenter R A`. -/
theorem ker_adEnd_eq_commCenter : LinearMap.ker (adEnd R (A := A)) = commCenter R A := by
  ext a; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, adEnd_apply,
    sub_eq_zero, mem_commCenter_iff]

/-- The kernel of `innerDerivation R` equals `commCenter R A`. -/
theorem ker_innerDerivation_eq_commCenter :
    LinearMap.ker (innerDerivation R (A := A)) = commCenter R A := by
  ext a; have hzero : ((0 : TauCeti.derivationLieAlgebra R A) : Module.End R A) = 0 := rfl
  rw [LinearMap.mem_ker, ← Subtype.coe_inj, coe_innerDerivation, hzero, ← LinearMap.mem_ker,
    ker_adEnd_eq_commCenter]

variable (R A) in
/-- First isomorphism theorem for non-unital inner derivations: canonical `R`-linear equivalence
`(A ⧸ commCenter R A) ≃ₗ[R] innerDerivationSubmodule R A` sending `mk a` to `adEnd R a`. -/
noncomputable def quotientCommCenterEquivInnerDerivationSubmodule :
    (A ⧸ commCenter R A) ≃ₗ[R] innerDerivationSubmodule R A :=
  ((Submodule.quotEquivOfEq (commCenter R A) (LinearMap.ker (adEnd R (A := A)))
    ker_adEnd_eq_commCenter.symm).trans (adEnd R (A := A)).quotKerEquivRange).trans
    (LinearEquiv.ofEq _ _ (innerDerivationSubmodule_def R A).symm)

@[simp, grind =] theorem quotientCommCenterEquivInnerDerivationSubmodule_mk_apply (a : A) :
    (quotientCommCenterEquivInnerDerivationSubmodule R A (Submodule.Quotient.mk a) :
      Module.End R A) = adEnd R a := by simp [quotientCommCenterEquivInnerDerivationSubmodule]

/-- `innerDerivationSubmodule R A = ⊥` if and only if `commCenter R A = ⊤`. -/
theorem innerDerivationSubmodule_eq_bot_iff_commCenter_eq_top :
    innerDerivationSubmodule R A = ⊥ ↔ commCenter R A = ⊤ := by
  rw [innerDerivationSubmodule_def, LinearMap.range_eq_bot, ← LinearMap.ker_eq_top,
    ker_adEnd_eq_commCenter]
end InnerDerivationSubmoduleAndIdeal

section InnerDerivationFinrank
variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [Module.Finite K A]

/-- Rank-nullity identity `finrank Z_comm(A) + finrank Inn_K(A) = finrank A`. -/
theorem finrank_commCenter_add_finrank_innerDerivationSubmodule :
    Module.finrank K (commCenter K A) + Module.finrank K (innerDerivationSubmodule K A) =
      Module.finrank K A := by
  have h := LinearMap.finrank_range_add_finrank_ker (adEnd K (A := A))
  rw [← innerDerivationSubmodule_def, ker_adEnd_eq_commCenter, add_comm] at h; exact h

/-- Dimension formula `finrank Inn_K(A) = finrank A - finrank Z_comm(A)`. -/
theorem finrank_innerDerivationSubmodule_eq_sub_commCenter :
    Module.finrank K (innerDerivationSubmodule K A) =
      Module.finrank K A - Module.finrank K (commCenter K A) := by
  have h := finrank_commCenter_add_finrank_innerDerivationSubmodule (K := K) (A := A); omega

/-- Over a field `K`, `finrank Inn_K(A) ≤ finrank Der_K(A)`. -/
theorem finrank_innerDerivationSubmodule_le_derivationLieAlgebra :
    Module.finrank K (innerDerivationSubmodule K A) ≤
      Module.finrank K (TauCeti.derivationLieAlgebra K A) := by
  let incl : innerDerivationSubmodule K A →ₗ[K] TauCeti.derivationLieAlgebra K A :=
    { toFun := fun D ↦ ⟨D.1, mem_derivationLieAlgebra_of_mem_innerDerivationSubmodule D.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : Module.Finite K (TauCeti.derivationLieAlgebra K A) :=
    Module.Finite.of_injective
      ({ toFun := fun E : TauCeti.derivationLieAlgebra K A ↦ (E : Module.End K A)
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        TauCeti.derivationLieAlgebra K A →ₗ[K] Module.End K A) Subtype.coe_injective
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun E : TauCeti.derivationLieAlgebra K A ↦ (E : Module.End K A)) h)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Over a field `K`, `finrank Inn_K(A) = 0` if and only if `commCenter K A = ⊤`. -/
theorem finrank_innerDerivationSubmodule_eq_zero_iff :
    Module.finrank K (innerDerivationSubmodule K A) = 0 ↔ commCenter K A = ⊤ := by
  rw [Submodule.finrank_eq_zero, innerDerivationSubmodule_eq_bot_iff_commCenter_eq_top]
end InnerDerivationFinrank

section InnerDerivationEquiv
variable {R A B : Type*} [CommRing R]
  [NonUnitalRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- Conjugating `adEnd R a` by `e : A ≃ₙₐ[R] B` yields `adEnd R (e a)`. -/
theorem adEnd_conj_algEquiv (e : A ≃ₙₐ[R] B) (a : A) (y : B) :
    e (adEnd R a (e.symm y)) = adEnd R (e a) y := by
  simp only [adEnd_apply, map_sub, map_mul, e.apply_symm_apply]

/-- A non-unital algebra equivalence `e : A ≃ₙₐ[R] B` induces an `R`-linear equivalence between
`innerDerivationSubmodule R A` and `innerDerivationSubmodule R B` by conjugation. -/
def innerDerivationSubmoduleEquivOfAlgEquiv (e : A ≃ₙₐ[R] B) :
    innerDerivationSubmodule R A ≃ₗ[R] innerDerivationSubmodule R B where
  toFun D :=
    let eLin : A ≃ₗ[R] B := { toEquiv := e.toEquiv, map_add' := map_add e, map_smul' := map_smul e }
    ⟨eLin.conj D.1, by
      rcases mem_innerDerivationSubmodule_iff.mp D.2 with ⟨a, ha⟩; rw [← ha]
      exact ⟨e a, LinearMap.ext fun y ↦ (adEnd_conj_algEquiv e a y).symm⟩⟩
  invFun E :=
    let eLin : A ≃ₗ[R] B := { toEquiv := e.toEquiv, map_add' := map_add e, map_smul' := map_smul e }
    ⟨eLin.symm.conj E.1, by
      rcases mem_innerDerivationSubmodule_iff.mp E.2 with ⟨b, hb⟩; rw [← hb]
      exact ⟨e.symm b, LinearMap.ext fun x ↦ (adEnd_conj_algEquiv e.symm b x).symm⟩⟩
  left_inv D := Subtype.ext <| LinearMap.ext fun x ↦ by
    change e.symm (e (D.1 (e.symm (e x)))) = D.1 x; simp
  right_inv E := Subtype.ext <| LinearMap.ext fun y ↦ by
    change e (e.symm (E.1 (e (e.symm y)))) = E.1 y; simp
  map_add' D₁ D₂ := Subtype.ext <| LinearMap.ext fun y ↦ by
    change e ((D₁.1 + D₂.1) (e.symm y)) = e (D₁.1 (e.symm y)) + e (D₂.1 (e.symm y)); simp
  map_smul' r D := Subtype.ext <| LinearMap.ext fun y ↦ by
    change e ((r • D.1) (e.symm y)) = r • e (D.1 (e.symm y)); simp

@[simp, grind =] theorem innerDerivationSubmoduleEquivOfAlgEquiv_apply (e : A ≃ₙₐ[R] B)
    (D : innerDerivationSubmodule R A) (y : B) :
    (innerDerivationSubmoduleEquivOfAlgEquiv e D : Module.End R B) y = e (D.1 (e.symm y)) := (rfl)

@[simp, grind =] theorem innerDerivationSubmoduleEquivOfAlgEquiv_symm_apply (e : A ≃ₙₐ[R] B)
    (E : innerDerivationSubmodule R B) (x : A) :
    ((innerDerivationSubmoduleEquivOfAlgEquiv e).symm E : Module.End R A) x =
      e.symm (E.1 (e x)) := (rfl)
end InnerDerivationEquiv

end NonAssocRing

namespace AlgebraVariety

/-! ### 2. Associativity, Commutativity, and Matrix-Endomorphism API on `AlgStruct` -/

section AssocCommIdentities
/-- The associative polynomial identity `(x₀ * x₁) * x₂ - x₀ * (x₁ * x₂) = 0` of arity `3`. -/
noncomputable def assocIdentity (R : Type*) [CommRing R] : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  ⟨3, (x 0 * x 1) * x 2 - x 0 * (x 1 * x 2)⟩

/-- Characterization of `assocIdentity`: `(x * y) * z = x * (y * z)` for all `x, y, z : A`. -/
theorem satisfiesIdentity_assocIdentity_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    SatisfiesIdentity (assocIdentity R) A ↔ ∀ x y z : A, (x * y) * z = x * (y * z) := by
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  change (∀ v : Fin 3 → A,
    FreeNonUnitalNonAssocAlgebra.lift R v ((x 0 * x 1) * x 2 - x 0 * (x 1 * x 2)) = 0) ↔ _
  simp only [x, map_sub, map_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply, sub_eq_zero]
  exact ⟨fun h a b c ↦ by simpa using h ![a, b, c], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- The commutative polynomial identity `x₀ * x₁ - x₁ * x₀ = 0` of arity `2`. -/
noncomputable def commIdentity (R : Type*) [CommRing R] : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 2); ⟨2, x 0 * x 1 - x 1 * x 0⟩

/-- Characterization of `commIdentity`: `x * y = y * x` for all `x, y : A`. -/
theorem satisfiesIdentity_commIdentity_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    SatisfiesIdentity (commIdentity R) A ↔ ∀ x y : A, x * y = y * x := by
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 2)
  change (∀ v : Fin 2 → A, FreeNonUnitalNonAssocAlgebra.lift R v (x 0 * x 1 - x 1 * x 0) = 0) ↔ _
  simp only [x, map_sub, map_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply, sub_eq_zero]
  exact ⟨fun h a b ↦ by simpa using h ![a, b], fun h v ↦ h (v 0) (v 1)⟩
end AssocCommIdentities

section StructCriteria
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplication in `c.Alg` is associative if and only if
`∑ r, c (i, j, r) * c (r, k, m) = ∑ r, c (j, k, r) * c (i, r, m)` for all `i, j, k, m : Fin n`. -/
theorem AlgStruct.mul_assoc_iff {c : AlgStruct R n} :
    (∀ x y z : c.Alg, (x * y) * z = x * (y * z)) ↔
      ∀ i j k m : Fin n,
        ∑ r, c (i, j, r) * c (r, k, m) = ∑ r, c (j, k, r) * c (i, r, m) := by
  have hleft (x y z : c.Alg) (m : Fin n) : ((x * y) * z).val m =
      ∑ i, ∑ j, ∑ k, x.val i * y.val j * z.val k * ∑ r, c (i, j, r) * c (r, k, m) := by
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Finset.sum_mul,
      Finset.mul_sum]
    have h1 : ∑ r, ∑ k, ∑ i, ∑ j, x.val i * y.val j * c (i, j, r) * z.val k * c (r, k, m) =
        ∑ k, ∑ i, ∑ j, ∑ r, x.val i * y.val j * c (i, j, r) * z.val k * c (r, k, m) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  have hright (x y z : c.Alg) (m : Fin n) : (x * (y * z)).val m =
      ∑ i, ∑ j, ∑ k, x.val i * y.val j * z.val k * ∑ r, c (j, k, r) * c (i, r, m) := by
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∑ r, ∑ j, ∑ k, x.val i * (y.val j * z.val k * c (j, k, r)) * c (i, r, m) =
        ∑ j, ∑ k, ∑ r, x.val i * (y.val j * z.val k * c (j, k, r)) * c (i, r, m) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  refine ⟨fun hassoc i j k m ↦ ?_, fun hc x y z ↦ ?_⟩
  · have hm := congrArg (fun u : c.Alg ↦ u.val m)
      (hassoc (c.basisElem i) (c.basisElem j) (c.basisElem k))
    rw [hleft, hright] at hm; simpa [AlgStruct.basisElem_val, Pi.single_apply, ite_mul] using hm
  · ext m; rw [hleft, hright]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [hc i j k m]

/-- Equip `c.Alg` with a `NonUnitalRing` structure from the structure-constant associativity
equations, reusing `LinearMap.BilinAlg.nonUnitalRing` without instance diamonds. -/
@[expose, instance_reducible]
def AlgStruct.nonUnitalRingOfAssoc {c : AlgStruct R n}
    (hassoc : ∀ i j k m : Fin n,
      ∑ r, c (i, j, r) * c (r, k, m) = ∑ r, c (j, k, r) * c (i, r, m)) : NonUnitalRing c.Alg :=
  LinearMap.BilinAlg.nonUnitalRing fun x y z ↦ congrArg LinearMap.BilinAlg.val
    (c.mul_assoc_iff.mpr hassoc (LinearMap.toBilinAlg c.toBilinMap x)
      (LinearMap.toBilinAlg c.toBilinMap y) (LinearMap.toBilinAlg c.toBilinMap z))

/-- Multiplication in `c.Alg` is commutative iff `c (i, j, k) = c (j, i, k)` for all `i, j, k`. -/
theorem AlgStruct.mul_comm_iff {c : AlgStruct R n} :
    (∀ x y : c.Alg, x * y = y * x) ↔ ∀ i j k : Fin n, c (i, j, k) = c (j, i, k) := by
  refine ⟨fun hcomm i j k ↦ ?_, fun hc x y ↦ ?_⟩
  · have hk := congrArg (fun u : c.Alg ↦ u.val k) (hcomm (c.basisElem i) (c.basisElem j))
    rwa [LinearMap.BilinAlg.mul_val, LinearMap.BilinAlg.mul_val, AlgStruct.basisElem_val,
      AlgStruct.basisElem_val, AlgStruct.toBilinMap_single_single,
      AlgStruct.toBilinMap_single_single] at hk
  · ext k; simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [hc i j k, mul_comm (x.val i) (y.val j)]

/-- `z ∈ NonAssocRing.commCenter R c.Alg` iff `∑ i, z.val i * (c (i, j, k) - c (j, i, k)) = 0`
for all `j, k : Fin n`. -/
theorem AlgStruct.mem_commCenter_iff {c : AlgStruct R n} {z : c.Alg} :
    z ∈ NonAssocRing.commCenter R c.Alg ↔
      ∀ j k : Fin n, ∑ i, z.val i * (c (i, j, k) - c (j, i, k)) = 0 := by
  rw [NonAssocRing.mem_commCenter_iff]
  have hdiff (x : c.Alg) (k : Fin n) : (z * x - x * z).val k =
      ∑ j, x.val j * ∑ i, z.val i * (c (i, j, k) - c (j, i, k)) := by
    simp only [LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val,
      AlgStruct.toBilinMap_apply, Pi.sub_apply, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun hz j k ↦ ?_, fun h x ↦ sub_eq_zero.mp ?_⟩
  · have hk := hdiff (c.basisElem j) k; rw [hz (c.basisElem j), sub_self] at hk
    simpa [AlgStruct.basisElem_val, Pi.single_apply, ite_mul] using hk.symm
  · ext k; rw [hdiff x k]; exact Finset.sum_eq_zero fun j _ ↦ by rw [h j k, mul_zero]

/-- Isomorphic structure constant tensors over a field have equal commutative center dimensions. -/
theorem finrank_commCenter_eq_of_isomorphic {K : Type*} [Field K] {n : ℕ}
    {c₁ c₂ : AlgStruct K n} (h : Isomorphic c₁ c₂) :
    Module.finrank K (NonAssocRing.commCenter K c₁.Alg) =
      Module.finrank K (NonAssocRing.commCenter K c₂.Alg) := by
  rcases isomorphic_iff_nonempty_algEquiv.mp h with ⟨e⟩
  exact (NonAssocRing.commCenterEquivOfAlgEquiv e).finrank_eq
end StructCriteria

section MatrixEndAPI
variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `R`-linear endomorphism of `c.Alg` represented in the standard basis by `M`. -/
def AlgStruct.endOfMatrix (c : AlgStruct R n) (M : Matrix (Fin n) (Fin n) R) :
    Module.End R c.Alg := (LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' M)

/-- Definitional unfolding of `AlgStruct.endOfMatrix`. -/
theorem AlgStruct.endOfMatrix_def (c : AlgStruct R n) (M : Matrix (Fin n) (Fin n) R) :
    c.endOfMatrix M = (LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' M) := (rfl)

@[simp, grind =] theorem AlgStruct.endOfMatrix_val (c : AlgStruct R n)
    (M : Matrix (Fin n) (Fin n) R) (x : c.Alg) : (c.endOfMatrix M x).val = M *ᵥ x.val := by
  rw [AlgStruct.endOfMatrix_def, LinearEquiv.conj_apply_apply, LinearMap.toBilinAlg_val,
    Matrix.toLin'_apply]; rfl

@[simp, grind =] theorem AlgStruct.endOfMatrix_basisElem (c : AlgStruct R n)
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    c.endOfMatrix M (c.basisElem j) = ∑ i, M i j • c.basisElem i := by
  ext k
  have hsum : (∑ i : Fin n, M i j • c.basisElem i).val =
      ∑ i : Fin n, M i j • (c.basisElem i).val :=
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) (fun i ↦ M i j • c.basisElem i) Finset.univ
  rw [c.endOfMatrix_val, AlgStruct.basisElem_val, hsum]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `AlgStruct.endOfMatrix` is injective. -/
theorem AlgStruct.endOfMatrix_injective (c : AlgStruct R n) : Function.Injective c.endOfMatrix :=
  (LinearMap.toBilinAlg c.toBilinMap).conj.injective.comp Matrix.toLin'.injective

@[simp, grind =] theorem AlgStruct.endOfMatrix_add (c : AlgStruct R n)
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    c.endOfMatrix (M₁ + M₂) = c.endOfMatrix M₁ + c.endOfMatrix M₂ := by
  simp only [AlgStruct.endOfMatrix_def, map_add]

@[simp, grind =] theorem AlgStruct.endOfMatrix_smul (c : AlgStruct R n) (r : R)
    (M : Matrix (Fin n) (Fin n) R) : c.endOfMatrix (r • M) = r • c.endOfMatrix M := by
  simp only [AlgStruct.endOfMatrix_def, map_smul]

@[simp, grind =] theorem AlgStruct.endOfMatrix_zero (c : AlgStruct R n) : c.endOfMatrix 0 = 0 := by
  simp only [AlgStruct.endOfMatrix_def, map_zero]

@[simp, grind =] theorem AlgStruct.endOfMatrix_neg (c : AlgStruct R n)
    (M : Matrix (Fin n) (Fin n) R) : c.endOfMatrix (-M) = -c.endOfMatrix M := by
  simp only [AlgStruct.endOfMatrix_def, map_neg]

@[simp, grind =] theorem AlgStruct.endOfMatrix_sub (c : AlgStruct R n)
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    c.endOfMatrix (M₁ - M₂) = c.endOfMatrix M₁ - c.endOfMatrix M₂ := by
  simp only [AlgStruct.endOfMatrix_def, map_sub]

/-- Canonical `R`-linear equivalence `Module.End R c.Alg ≃ₗ[R] Matrix (Fin n) (Fin n) R`. -/
def AlgStruct.matrixOfEnd (c : AlgStruct R n) :
    Module.End R c.Alg ≃ₗ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toBilinAlg c.toBilinMap).conj.symm.trans LinearMap.toMatrix'

/-- Definitional unfolding of `AlgStruct.matrixOfEnd`. -/
theorem AlgStruct.matrixOfEnd_def (c : AlgStruct R n) :
    c.matrixOfEnd = (LinearMap.toBilinAlg c.toBilinMap).conj.symm.trans LinearMap.toMatrix' :=
  (rfl)

@[simp, grind =] theorem AlgStruct.matrixOfEnd_symm_apply (c : AlgStruct R n)
    (M : Matrix (Fin n) (Fin n) R) : c.matrixOfEnd.symm M = c.endOfMatrix M := (rfl)

@[simp, grind =] theorem AlgStruct.matrixOfEnd_apply (c : AlgStruct R n) (φ : Module.End R c.Alg)
    (i j : Fin n) : c.matrixOfEnd φ i j = (φ (c.basisElem j)).val i := (rfl)

@[simp, grind =] theorem AlgStruct.matrixOfEnd_endOfMatrix (c : AlgStruct R n)
    (M : Matrix (Fin n) (Fin n) R) : c.matrixOfEnd (c.endOfMatrix M) = M :=
  c.matrixOfEnd.apply_symm_apply M

@[simp, grind =] theorem AlgStruct.endOfMatrix_matrixOfEnd (c : AlgStruct R n)
    (φ : Module.End R c.Alg) : c.endOfMatrix (c.matrixOfEnd φ) = φ :=
  c.matrixOfEnd.symm_apply_apply φ

/-- Structure-constant criterion for a matrix `D` to induce a derivation of `c.Alg`. -/
theorem AlgStruct.endOfMatrix_mem_derivationLieAlgebra_iff (c : AlgStruct R n)
    (D : Matrix (Fin n) (Fin n) R) :
    c.endOfMatrix D ∈ TauCeti.derivationLieAlgebra R c.Alg ↔
      ∀ i j t : Fin n,
        ∑ k, (c (i, j, k) * D t k - c (k, j, t) * D k i - c (i, k, t) * D k j) = 0 := by
  rw [AlgStruct.endOfMatrix_def, toLin'_mem_derivationLieAlgebra_iff, LinearMap.mem_ker,
    funext_iff, Prod.forall]
  simp only [Prod.forall, Matrix.mulVecLin_apply, Pi.zero_apply, derivationSystemMatrix_mulVec,
    Finset.sum_sub_distrib]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun t ↦ ?_
  have h1 : ∑ k, D t k * c (i, j, k) = ∑ k, c (i, j, k) * D t k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ k, D k i * c (k, j, t) = ∑ k, c (k, j, t) * D k i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h3 : ∑ k, D k j * c (i, k, t) = ∑ k, c (i, k, t) * D k j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2, h3]

/-- Matrix of the right-commutator endomorphism `x ↦ x * w - w * x` on `c.Alg`. -/
def AlgStruct.rightAdMatrix (c : AlgStruct R n) (w : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j i ↦ ∑ t, w t * (c (i, t, j) - c (t, i, j))

/-- Definitional unfolding of `AlgStruct.rightAdMatrix`. -/
theorem AlgStruct.rightAdMatrix_def (c : AlgStruct R n) (w : Fin n → R) :
    c.rightAdMatrix w = Matrix.of fun j i ↦ ∑ t, w t * (c (i, t, j) - c (t, i, j)) := (rfl)

@[simp, grind =] theorem AlgStruct.rightAdMatrix_apply (c : AlgStruct R n) (w : Fin n → R)
    (j i : Fin n) : c.rightAdMatrix w j i = ∑ t, w t * (c (i, t, j) - c (t, i, j)) := (rfl)

/-- On `c.Alg`, `c.endOfMatrix (c.rightAdMatrix w.val)` maps `x` to `x * w - w * x`. -/
@[simp, grind =] theorem AlgStruct.endOfMatrix_rightAdMatrix (c : AlgStruct R n) (w x : c.Alg) :
    c.endOfMatrix (c.rightAdMatrix w.val) x = x * w - w * x := by
  ext j; rw [c.endOfMatrix_val, Matrix.mulVec, dotProduct]
  simp only [AlgStruct.rightAdMatrix_apply, LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val,
    AlgStruct.toBilinMap_apply, Pi.sub_apply, Finset.sum_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- When `c` satisfies the structure-constant associativity identity `hassoc`, `M` induces an inner
derivation of `c.Alg` if and only if `M = c.rightAdMatrix w` for some `w : Fin n → R`. -/
theorem AlgStruct.endOfMatrix_mem_innerDerivationSubmodule_iff (c : AlgStruct R n)
    (hassoc : ∀ i j k m : Fin n,
      ∑ r, c (i, j, r) * c (r, k, m) = ∑ r, c (j, k, r) * c (i, r, m))
    (M : Matrix (Fin n) (Fin n) R) :
    let _ := c.nonUnitalRingOfAssoc hassoc
    c.endOfMatrix M ∈ NonAssocRing.innerDerivationSubmodule R c.Alg ↔
      ∃ w : Fin n → R, M = c.rightAdMatrix w := by
  intro _; rw [NonAssocRing.mem_innerDerivationSubmodule_iff_right_commutator]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.val, c.endOfMatrix_injective ?_⟩, ?_⟩
  · ext x j; rw [hw x, c.endOfMatrix_rightAdMatrix]
  · rintro ⟨w, hm⟩; rw [hm]
    exact ⟨LinearMap.toBilinAlg c.toBilinMap w, fun x ↦
      c.endOfMatrix_rightAdMatrix (LinearMap.toBilinAlg c.toBilinMap w) x⟩
end MatrixEndAPI

/-! ### 3. Centroid Linear System, Dimension Formula, and Upper Semicontinuity -/

section CentroidLinearSystem
variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `2n³ × n²` coefficient matrix `M_cent(c)` of the centroid linear system on `c.Alg`. -/
def centroidSystemMatrix (c : AlgStruct R n) :
    Matrix (Bool × Fin n × Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun ⟨b, i, j, p⟩ ⟨r, s⟩ ↦ match b with
    | false => (if p = r then c (i, j, s) else 0) - (if i = s then c (r, j, p) else 0)
    | true => (if p = r then c (i, j, s) else 0) - (if j = s then c (i, r, p) else 0)

@[simp, grind =] theorem centroidSystemMatrix_apply_false (c : AlgStruct R n)
    (i j p r s : Fin n) : centroidSystemMatrix c (false, i, j, p) (r, s) =
      (if p = r then c (i, j, s) else 0) - (if i = s then c (r, j, p) else 0) := (rfl)

@[simp, grind =] theorem centroidSystemMatrix_apply_true (c : AlgStruct R n)
    (i j p r s : Fin n) : centroidSystemMatrix c (true, i, j, p) (r, s) =
      (if p = r then c (i, j, s) else 0) - (if j = s then c (i, r, p) else 0) := (rfl)

/-- Evaluating `centroidSystemMatrix c` at `(false, i, j, p)` computes the right-centroid defect. -/
theorem centroidSystemMatrix_mulVec_false (c : AlgStruct R n) (C : Matrix (Fin n) (Fin n) R)
    (i j p : Fin n) :
    (centroidSystemMatrix c *ᵥ (fun pq : Fin n × Fin n ↦ C pq.1 pq.2)) (false, i, j, p) =
      ∑ k, C p k * c (i, j, k) - ∑ k, C k i * c (k, j, p) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, centroidSystemMatrix_apply_false,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- Evaluating `centroidSystemMatrix c` at `(true, i, j, p)` computes the left-centroid defect. -/
theorem centroidSystemMatrix_mulVec_true (c : AlgStruct R n) (C : Matrix (Fin n) (Fin n) R)
    (i j p : Fin n) :
    (centroidSystemMatrix c *ᵥ (fun pq : Fin n × Fin n ↦ C pq.1 pq.2)) (true, i, j, p) =
      ∑ k, C p k * c (i, j, k) - ∑ k, C k j * c (i, k, p) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, centroidSystemMatrix_apply_true,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- A matrix `C` induces an element of `NonAssocRing.centroidSubmodule R c.Alg` iff its flattened
vector lies in `LinearMap.ker (centroidSystemMatrix c).mulVecLin`. -/
theorem toLin'_mem_centroidSubmodule_iff (c : AlgStruct R n) (C : Matrix (Fin n) (Fin n) R) :
    (LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' C) ∈
        NonAssocRing.centroidSubmodule R c.Alg ↔
      (fun pq : Fin n × Fin n ↦ C pq.1 pq.2) ∈
        LinearMap.ker (centroidSystemMatrix c).mulVecLin := by
  rw [← c.endOfMatrix_def, NonAssocRing.mem_centroidSubmodule_iff, NonAssocRing.isCentroidMap_iff,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hfalse (x y : c.Alg) (p : Fin n) :
      (c.endOfMatrix C (x * y) - c.endOfMatrix C x * y).val p = ∑ i, ∑ j, x.val i * y.val j *
        (centroidSystemMatrix c *ᵥ (fun pq : Fin n × Fin n ↦ C pq.1 pq.2)) (false, i, j, p) := by
    simp only [LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val, c.endOfMatrix_val,
      AlgStruct.toBilinMap_apply, Pi.sub_apply, centroidSystemMatrix_mulVec_false, mul_sub,
      Finset.sum_sub_distrib]; congr 1
    · simp only [Matrix.mulVec, dotProduct, AlgStruct.toBilinMap_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      have hswap : ∑ a, ∑ b, ∑ k, C a k * x.val k * y.val b * c (a, b, p) =
          ∑ a, ∑ k, ∑ b, C a k * x.val k * y.val b * c (a, b, p) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have htrue (x y : c.Alg) (p : Fin n) :
      (c.endOfMatrix C (x * y) - x * c.endOfMatrix C y).val p = ∑ i, ∑ j, x.val i * y.val j *
        (centroidSystemMatrix c *ᵥ (fun pq : Fin n × Fin n ↦ C pq.1 pq.2)) (true, i, j, p) := by
    simp only [LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val, c.endOfMatrix_val,
      AlgStruct.toBilinMap_apply, Pi.sub_apply, centroidSystemMatrix_mulVec_true, mul_sub,
      Finset.sum_sub_distrib]; congr 1
    · simp only [Matrix.mulVec, dotProduct, AlgStruct.toBilinMap_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨fun hC ↦ ?_, fun hker x y ↦ ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩⟩
  · ext ⟨b, i, j, p⟩; cases b
    · have h0 := hfalse (c.basisElem i) (c.basisElem j) p
      rw [(hC (c.basisElem i) (c.basisElem j)).1, sub_self] at h0
      simpa [AlgStruct.basisElem_val, Pi.single_apply, ite_mul, mul_ite] using h0.symm
    · have h0 := htrue (c.basisElem i) (c.basisElem j) p
      rw [(hC (c.basisElem i) (c.basisElem j)).2, sub_self] at h0
      simpa [AlgStruct.basisElem_val, Pi.single_apply, ite_mul, mul_ite] using h0.symm
  · ext p; rw [hfalse x y p, hker]; simp
  · ext p; rw [htrue x y p, hker]; simp

/-- Explicit structure-constant criterion for `C` to induce a centroid endomorphism of `c.Alg`. -/
theorem AlgStruct.endOfMatrix_mem_centroidSubmodule_iff (c : AlgStruct R n)
    (C : Matrix (Fin n) (Fin n) R) :
    c.endOfMatrix C ∈ NonAssocRing.centroidSubmodule R c.Alg ↔
      ∀ i j p : Fin n,
        (∑ k, C k i * c (k, j, p) = ∑ k, c (i, j, k) * C p k) ∧
          (∑ k, c (i, j, k) * C p k = ∑ k, C k j * c (i, k, p)) := by
  rw [AlgStruct.endOfMatrix_def, toLin'_mem_centroidSubmodule_iff, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, funext_iff]
  simp only [Prod.forall, Bool.forall_bool, Pi.zero_apply, centroidSystemMatrix_mulVec_false,
    centroidSystemMatrix_mulVec_true, sub_eq_zero]
  have hmid (i j p : Fin n) : ∑ k, C p k * c (i, j, k) = ∑ k, c (i, j, k) * C p k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact ⟨fun ⟨hf, ht⟩ i j p ↦ ⟨(hf i j p).symm.trans (hmid i j p),
      (hmid i j p).symm.trans (ht i j p)⟩,
    fun h ↦ ⟨fun i j p ↦ (hmid i j p).trans (h i j p).1.symm,
      fun i j p ↦ (hmid i j p).trans (h i j p).2⟩⟩

/-- Canonical `R`-linear equivalence `centroidSubmodule R c.Alg ≃ₗ[R] ker M_cent(c)`. -/
def centroidSubmoduleEquivKer (c : AlgStruct R n) :
    NonAssocRing.centroidSubmodule R c.Alg ≃ₗ[R]
      LinearMap.ker (centroidSystemMatrix c).mulVecLin := by
  let eMat : Module.End R c.Alg ≃ₗ[R] (Fin n × Fin n → R) := c.matrixOfEnd.trans
    { toFun := fun M pq ↦ M pq.1 pq.2, invFun := fun v ↦ Matrix.of fun p q ↦ v (p, q)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmem (φ : Module.End R c.Alg) : φ ∈ NonAssocRing.centroidSubmodule R c.Alg ↔
      eMat φ ∈ LinearMap.ker (centroidSystemMatrix c).mulVecLin := by
    let C : Matrix (Fin n) (Fin n) R := c.matrixOfEnd φ
    have hC : (LinearMap.toBilinAlg c.toBilinMap).conj (Matrix.toLin' C) = φ := by
      rw [← c.endOfMatrix_def, c.endOfMatrix_matrixOfEnd]
    change φ ∈ _ ↔ (fun pq : Fin n × Fin n ↦ C pq.1 pq.2) ∈ _
    rw [← toLin'_mem_centroidSubmodule_iff c C, hC]
  exact
    { toFun := fun φ ↦ ⟨eMat φ.1, (hmem φ.1).mp φ.2⟩
      invFun := fun v ↦ ⟨eMat.symm v.1, (hmem (eMat.symm v.1)).mpr (by simp)⟩
      left_inv := fun φ ↦ Subtype.ext (eMat.symm_apply_apply φ.1)
      right_inv := fun v ↦ Subtype.ext (eMat.apply_symm_apply v.1)
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (map_add eMat φ₁.1 φ₂.1)
      map_smul' := fun r φ ↦ Subtype.ext (map_smul eMat r φ.1) }

/-- A non-unital algebra equivalence induces an `R`-linear equivalence of centroid submodules. -/
def centroidSubmoduleEquivOfAlgEquiv {A B : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (e : A ≃ₙₐ[R] B) :
    NonAssocRing.centroidSubmodule R A ≃ₗ[R] NonAssocRing.centroidSubmodule R B where
  toFun φ :=
    let eLin : A ≃ₗ[R] B := { toEquiv := e.toEquiv, map_add' := map_add e, map_smul' := map_smul e }
    ⟨eLin.conj φ.1, NonAssocRing.mem_centroidSubmodule_iff.mpr <|
      (NonAssocRing.isCentroidMap_conj_iff (e := eLin) (map_mul e)).mpr
        (NonAssocRing.mem_centroidSubmodule_iff.mp φ.2)⟩
  invFun ψ :=
    let eLin : A ≃ₗ[R] B := { toEquiv := e.toEquiv, map_add' := map_add e, map_smul' := map_smul e }
    ⟨eLin.symm.conj ψ.1, NonAssocRing.mem_centroidSubmodule_iff.mpr <|
      (NonAssocRing.isCentroidMap_conj_iff (e := eLin.symm) (map_mul e.symm)).mpr
        (NonAssocRing.mem_centroidSubmodule_iff.mp ψ.2)⟩
  left_inv φ := Subtype.ext <| LinearMap.ext fun x ↦ by
    change e.symm (e (φ.1 (e.symm (e x)))) = φ.1 x; simp
  right_inv ψ := Subtype.ext <| LinearMap.ext fun y ↦ by
    change e (e.symm (ψ.1 (e (e.symm y)))) = ψ.1 y; simp
  map_add' φ₁ φ₂ := Subtype.ext <| LinearMap.ext fun y ↦ by
    change e ((φ₁.1 + φ₂.1) (e.symm y)) = e (φ₁.1 (e.symm y)) + e (φ₂.1 (e.symm y)); simp
  map_smul' r φ := Subtype.ext <| LinearMap.ext fun y ↦ by
    change e ((r • φ.1) (e.symm y)) = r • e (φ.1 (e.symm y)); simp

@[simp, grind =] theorem centroidSubmoduleEquivOfAlgEquiv_apply {A B : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (e : A ≃ₙₐ[R] B) (φ : NonAssocRing.centroidSubmodule R A) (y : B) :
    (centroidSubmoduleEquivOfAlgEquiv e φ : Module.End R B) y = e (φ.1 (e.symm y)) := (rfl)

@[simp, grind =] theorem centroidSubmoduleEquivOfAlgEquiv_symm_apply {A B : Type*}
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    (e : A ≃ₙₐ[R] B) (ψ : NonAssocRing.centroidSubmodule R B) (x : A) :
    ((centroidSubmoduleEquivOfAlgEquiv e).symm ψ : Module.End R A) x = e.symm (ψ.1 (e x)) := (rfl)

/-- Isomorphic structure constant tensors have linearly isomorphic centroid submodules. -/
theorem nonempty_centroidSubmodule_equiv_of_isomorphic {c₁ c₂ : AlgStruct R n}
    (h : Isomorphic c₁ c₂) :
    Nonempty (NonAssocRing.centroidSubmodule R c₁.Alg ≃ₗ[R]
      NonAssocRing.centroidSubmodule R c₂.Alg) := by
  rcases isomorphic_iff_nonempty_algEquiv.mp h with ⟨e⟩
  exact ⟨centroidSubmoduleEquivOfAlgEquiv e⟩
end CentroidLinearSystem

section CentroidFieldAndZariski
variable {K : Type*} [Field K] {n : ℕ}

/-- Over a field `K`, `finrank (centroidSubmodule K c.Alg) = n² - (centroidSystemMatrix c).rank`. -/
theorem finrank_centroidSubmodule_eq_sub_rank (c : AlgStruct K n) :
    Module.finrank K (NonAssocRing.centroidSubmodule K c.Alg) =
      n ^ 2 - (centroidSystemMatrix c).rank := by
  rw [(centroidSubmoduleEquivKer c).finrank_eq]
  have h := LinearMap.finrank_range_add_finrank_ker (centroidSystemMatrix c).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, ← sq] at h
  change (centroidSystemMatrix c).rank +
    Module.finrank K (LinearMap.ker (centroidSystemMatrix c).mulVecLin) = n ^ 2 at h; omega

/-- Over a field `K`, the centroid dimension of any `n`-dimensional algebra is at most `n²`. -/
theorem finrank_centroidSubmodule_le_sq (c : AlgStruct K n) :
    Module.finrank K (NonAssocRing.centroidSubmodule K c.Alg) ≤ n ^ 2 := by
  rw [finrank_centroidSubmodule_eq_sub_rank]; exact Nat.sub_le _ _

variable (K n) in
/-- Over a field `K`, the zero `n`-dimensional algebra has centroid dimension `n²`. -/
@[simp] theorem finrank_centroidSubmodule_zero :
    Module.finrank K (NonAssocRing.centroidSubmodule K (0 : AlgStruct K n).Alg) = n ^ 2 := by
  rw [finrank_centroidSubmodule_eq_sub_rank]
  have h0 : centroidSystemMatrix (0 : AlgStruct K n) = 0 := by
    ext ⟨b, i, j, p⟩ ⟨r, s⟩; cases b <;> simp [centroidSystemMatrix_apply_false]
  rw [h0, Matrix.rank_zero, Nat.sub_zero]

/-- Isomorphic structure constant tensors over a field have equal centroid dimensions. -/
theorem finrank_centroidSubmodule_eq_of_isomorphic {c₁ c₂ : AlgStruct K n}
    (h : Isomorphic c₁ c₂) :
    Module.finrank K (NonAssocRing.centroidSubmodule K c₁.Alg) =
      Module.finrank K (NonAssocRing.centroidSubmodule K c₂.Alg) := by
  rcases nonempty_centroidSubmodule_equiv_of_isomorphic h with ⟨e⟩; exact e.finrank_eq

variable (K n) in
private noncomputable def univCentroidMatrix :
    Matrix (Bool × Fin n × Fin n × Fin n) (Fin n × Fin n)
      (MvPolynomial (Fin n × Fin n × Fin n) K) :=
  Matrix.of fun ⟨b, i, j, p⟩ ⟨r, s⟩ ↦ match b with
    | false => (if p = r then MvPolynomial.X (i, j, s) else 0) -
        (if i = s then MvPolynomial.X (r, j, p) else 0)
    | true => (if p = r then MvPolynomial.X (i, j, s) else 0) -
        (if j = s then MvPolynomial.X (i, r, p) else 0)

private lemma univCentroidMatrix_map_aeval (c : AlgStruct K n) :
    (univCentroidMatrix K n).map (MvPolynomial.aeval c) = centroidSystemMatrix c := by
  ext ⟨b, i, j, p⟩ ⟨r, s⟩; cases b
  · simp only [Matrix.map_apply, univCentroidMatrix, Matrix.of_apply,
      centroidSystemMatrix_apply_false, map_sub]; congr 1 <;> split_ifs <;> simp
  · simp only [Matrix.map_apply, univCentroidMatrix, Matrix.of_apply,
      centroidSystemMatrix_apply_true, map_sub]; congr 1 <;> split_ifs <;> simp

/-- Over any field `K`, for every `d : ℕ`, the upper level set
`{c : AlgStruct K n | d ≤ Module.finrank K (NonAssocRing.centroidSubmodule K c.Alg)}` is
Zariski-closed in `AlgStruct K n`. -/
theorem isZariskiClosed_finrank_centroidSubmodule_ge (d : ℕ) :
    IsZariskiClosed
      {c : AlgStruct K n | d ≤ Module.finrank K (NonAssocRing.centroidSubmodule K c.Alg)} := by
  by_cases hd : n ^ 2 < d
  · have hempty :
        {c : AlgStruct K n | d ≤ Module.finrank K (NonAssocRing.centroidSubmodule K c.Alg)} =
          ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (finrank_centroidSubmodule_le_sq c) hd
    rw [hempty]; exact isZariskiClosed_empty
  · push Not at hd; let p : ℕ := n ^ 2 - d
    let minors : Set (MvPolynomial (Fin n × Fin n × Fin n) K) :=
      {q | ∃ (r : Fin (p + 1) ↪ Bool × Fin n × Fin n × Fin n)
          (col : Fin (p + 1) ↪ Fin n × Fin n),
        q = ((univCentroidMatrix K n).submatrix r col).det}
    refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span minors, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext c
    simp only [Set.mem_ofPred_eq, finrank_centroidSubmodule_eq_sub_rank]
    have hrank_le : (centroidSystemMatrix c).rank ≤ n ^ 2 := by
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using
        (centroidSystemMatrix c).rank_le_card_width
    have hiff : d ≤ n ^ 2 - (centroidSystemMatrix c).rank ↔ (centroidSystemMatrix c).rank ≤ p := by
      omega
    rw [hiff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    have hdet (r : Fin (p + 1) ↪ Bool × Fin n × Fin n × Fin n)
        (col : Fin (p + 1) ↪ Fin n × Fin n) :
        MvPolynomial.aeval c ((univCentroidMatrix K n).submatrix r col).det =
          ((centroidSystemMatrix c).submatrix r col).det := by
      rw [AlgHom.map_det (MvPolynomial.aeval c), AlgHom.mapMatrix_apply,
        ← Matrix.submatrix_map, univCentroidMatrix_map_aeval]
    exact ⟨fun h r col ↦ by rw [← hdet r col]; exact h _ ⟨r, col, rfl⟩,
      by rintro h _ ⟨r, col, rfl⟩; rw [hdet r col]; exact h r col⟩

/-- **Weak upper semicontinuity of centroid dimension** along orbit closures. -/
theorem finrank_centroidSubmodule_le_of_mem_zariskiClosure_orbit {c₁ c₂ : AlgStruct K n}
    (hdeg : c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁)) :
    Module.finrank K (NonAssocRing.centroidSubmodule K c₁.Alg) ≤
      Module.finrank K (NonAssocRing.centroidSubmodule K c₂.Alg) :=
  (isZariskiClosed_finrank_centroidSubmodule_ge (K := K) (n := n)
    (Module.finrank K (NonAssocRing.centroidSubmodule K c₁.Alg))).closure_le_iff.mpr
    (fun _ hc ↦ (finrank_centroidSubmodule_eq_of_isomorphic hc).le) hdeg
end CentroidFieldAndZariski

/-! ### 4. Parameterized Submodule Dimension Helpers -/

section LinearParamHelpers
/-- Given an injective `R`-linear map `f : (Fin d → R) →ₗ[R] V` whose range equals `S`,
`equivFinFunOfRangeEq` constructs `(Fin d → R) ≃ₗ[R] S`. -/
noncomputable def equivFinFunOfRangeEq {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d : ℕ} {S : Submodule R V} (f : (Fin d → R) →ₗ[R] V)
    (hf : Function.Injective f) (hS : LinearMap.range f = S) : (Fin d → R) ≃ₗ[R] S :=
  (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hS)

@[simp, grind =] theorem equivFinFunOfRangeEq_apply {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {d : ℕ} {S : Submodule R V} (f : (Fin d → R) →ₗ[R] V)
    (hf : Function.Injective f) (hS : LinearMap.range f = S) (p : Fin d → R) :
    (equivFinFunOfRangeEq f hf hS p : V) = f p := by simp [equivFinFunOfRangeEq]

/-- If a submodule `S : Submodule K V` over a field `K` is parameterized bijectively by an
injective `K`-linear map `f : (Fin d → K) →ₗ[K] V`, then `Module.finrank K S = d`. -/
theorem finrank_eq_of_linear_param {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} {S : Submodule K V} (f : (Fin d → K) →ₗ[K] V) (hf : Function.Injective f)
    (hmem : ∀ p : Fin d → K, f p ∈ S) (hsurj : ∀ x ∈ S, ∃ p : Fin d → K, f p = x) :
    Module.finrank K S = d := by
  have hS : LinearMap.range f = S := Submodule.ext fun x ↦ ⟨fun ⟨p, hp⟩ ↦ hp ▸ hmem p, hsurj x⟩
  rw [← (equivFinFunOfRangeEq f hf hS).finrank_eq, Module.finrank_fin_fun]

/-- Coordinate parameterization dimension formula for `S : Submodule K c.Alg`. -/
theorem AlgStruct.finrank_submodule_eq_of_coord_param {K : Type*} [Field K] {n d : ℕ}
    (c : AlgStruct K n) (S : Submodule K c.Alg) (f : (Fin d → K) →ₗ[K] (Fin n → K))
    (hf : Function.Injective f) (hS : ∀ z : c.Alg, z ∈ S ↔ z.val ∈ Set.range f) :
    Module.finrank K S = d := by
  let fAlg : (Fin d → K) →ₗ[K] c.Alg := (LinearMap.toBilinAlg c.toBilinMap).toLinearMap.comp f
  refine finrank_eq_of_linear_param fAlg ((LinearMap.toBilinAlg c.toBilinMap).injective.comp hf)
    (fun p ↦ (hS (fAlg p)).mpr ⟨p, rfl⟩) fun z hz ↦ ?_
  rcases (hS z).mp hz with ⟨p, hp⟩; exact ⟨p, LinearMap.BilinAlg.ext hp⟩

/-- Matrix parameterization dimension formula for `S : Submodule K (Module.End K c.Alg)`. -/
theorem AlgStruct.finrank_endSubmodule_eq_of_matrix_param {K : Type*} [Field K] {n d : ℕ}
    (c : AlgStruct K n) (S : Submodule K (Module.End K c.Alg))
    (F : (Fin d → K) →ₗ[K] Matrix (Fin n) (Fin n) K) (hF : Function.Injective F)
    (hS : ∀ M : Matrix (Fin n) (Fin n) K, c.endOfMatrix M ∈ S ↔ M ∈ Set.range F) :
    Module.finrank K S = d := by
  let fEnd : (Fin d → K) →ₗ[K] Module.End K c.Alg := c.matrixOfEnd.symm.toLinearMap.comp F
  refine finrank_eq_of_linear_param fEnd (c.matrixOfEnd.symm.injective.comp hF)
    (fun p ↦ (hS (F p)).mpr ⟨p, rfl⟩) fun φ hφ ↦ ?_
  have hM : c.endOfMatrix (c.matrixOfEnd φ) ∈ S := by rwa [c.endOfMatrix_matrixOfEnd]
  rcases (hS (c.matrixOfEnd φ)).mp hM with ⟨p, hp⟩
  exact ⟨p, by change c.endOfMatrix (F p) = φ; rw [hp, c.endOfMatrix_matrixOfEnd]⟩

/-- Matrix parameterization dimension formula for `TauCeti.derivationLieAlgebra K c.Alg`, avoiding
any `LieSubalgebra.toSubmodule` coercion at call sites. -/
theorem AlgStruct.finrank_derivationLieAlgebra_eq_of_matrix_param {K : Type*} [Field K] {n d : ℕ}
    (c : AlgStruct K n) (F : (Fin d → K) →ₗ[K] Matrix (Fin n) (Fin n) K)
    (hF : Function.Injective F)
    (hD : ∀ M : Matrix (Fin n) (Fin n) K,
      c.endOfMatrix M ∈ TauCeti.derivationLieAlgebra K c.Alg ↔ M ∈ Set.range F) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) = d := by
  let eSub : NonAssocRing.deltaDerivationSubmodule K c.Alg 1 ≃ₗ[K]
      TauCeti.derivationLieAlgebra K c.Alg :=
    { toFun := fun φ ↦ ⟨φ.1, NonAssocRing.isDeltaDerivation_one_iff_mem_derivationLieAlgebra.mp
        (NonAssocRing.mem_deltaDerivationSubmodule_iff.mp φ.2)⟩
      invFun := fun D ↦ ⟨D.1, NonAssocRing.mem_deltaDerivationSubmodule_iff.mpr
        (NonAssocRing.isDeltaDerivation_one_iff_mem_derivationLieAlgebra.mpr D.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← eSub.finrank_eq]
  exact c.finrank_endSubmodule_eq_of_matrix_param
    (NonAssocRing.deltaDerivationSubmodule K c.Alg 1) F hF fun M ↦ by
      rw [NonAssocRing.mem_deltaDerivationSubmodule_iff,
        NonAssocRing.isDeltaDerivation_one_iff_mem_derivationLieAlgebra, hD M]

/-- Matrix parameterization dimension formula for `NonAssocRing.centroidSubmodule K c.Alg`. -/
theorem AlgStruct.finrank_centroidSubmodule_eq_of_matrix_param {K : Type*} [Field K] {n d : ℕ}
    (c : AlgStruct K n) (F : (Fin d → K) →ₗ[K] Matrix (Fin n) (Fin n) K)
    (hF : Function.Injective F)
    (hC : ∀ M : Matrix (Fin n) (Fin n) K,
      c.endOfMatrix M ∈ NonAssocRing.centroidSubmodule K c.Alg ↔ M ∈ Set.range F) :
    Module.finrank K (NonAssocRing.centroidSubmodule K c.Alg) = d :=
  c.finrank_endSubmodule_eq_of_matrix_param (NonAssocRing.centroidSubmodule K c.Alg) F hF hC
end LinearParamHelpers

/-! ### 5. Concrete Non-Vacuity and Separation Witness -/

section Witness
/-- The `3`-dimensional strictly upper-triangular associative structure constant tensor over `R`,
with single nonzero basis product `e₀ * e₁ = e₂`. -/
def strictUpperTriStruct (R : Type*) [CommRing R] : AlgStruct R 3 :=
  fun p ↦ if p = (0, 1, 2) then 1 else 0

@[simp, grind =] theorem strictUpperTriStruct_apply (R : Type*) [CommRing R] (i j k : Fin 3) :
    strictUpperTriStruct R (i, j, k) = if i = 0 ∧ j = 1 ∧ k = 2 then 1 else 0 := by
  simp [strictUpperTriStruct, Prod.ext_iff]

/-- Structure-constant associativity holds for `strictUpperTriStruct R`. -/
theorem strictUpperTriStruct_assoc_sums (R : Type*) [CommRing R] (i j k m : Fin 3) :
    ∑ r : Fin 3, strictUpperTriStruct R (i, j, r) * strictUpperTriStruct R (r, k, m) =
      ∑ r : Fin 3, strictUpperTriStruct R (j, k, r) * strictUpperTriStruct R (i, r, m) := by
  have h0 (a b d : Fin 3) :
      ∑ r : Fin 3, strictUpperTriStruct R (a, b, r) * strictUpperTriStruct R (r, d, m) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp [strictUpperTriStruct_apply]
  have h1 (a b d : Fin 3) :
      ∑ r : Fin 3, strictUpperTriStruct R (a, b, r) * strictUpperTriStruct R (d, r, m) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by fin_cases r <;> simp [strictUpperTriStruct_apply]
  rw [h0, h1]

/-- `strictUpperTriStruct R` satisfies `assocIdentity R`, and over a nontrivial commutative ring
does not satisfy `commIdentity R`. -/
theorem strictUpperTriStruct_assoc_and_not_comm (R : Type*) [CommRing R] [Nontrivial R] :
    SatisfiesIdentity (assocIdentity R) (strictUpperTriStruct R).Alg ∧
      ¬ SatisfiesIdentity (commIdentity R) (strictUpperTriStruct R).Alg := by
  refine ⟨satisfiesIdentity_assocIdentity_iff.mpr
    ((strictUpperTriStruct R).mul_assoc_iff.mpr (strictUpperTriStruct_assoc_sums R)), ?_⟩
  rw [satisfiesIdentity_commIdentity_iff, (strictUpperTriStruct R).mul_comm_iff]
  intro hcomm; simpa [strictUpperTriStruct_apply] using hcomm 0 1 2

/-- Concrete non-vacuity and separation theorem over any field `K`: on `strictUpperTriStruct K`,
the commutative center has dimension `1`, the inner derivation submodule has dimension `2`, the
centroid submodule has dimension `3`, and the derivation Lie algebra has dimension `4`. -/
theorem strictUpperTriStruct_invariants (K : Type*) [Field K] :
    let _ := (strictUpperTriStruct K).nonUnitalRingOfAssoc (strictUpperTriStruct_assoc_sums K)
    Module.finrank K (NonAssocRing.commCenter K (strictUpperTriStruct K).Alg) = 1 ∧
      Module.finrank K (NonAssocRing.innerDerivationSubmodule K (strictUpperTriStruct K).Alg) = 2 ∧
      Module.finrank K (NonAssocRing.centroidSubmodule K (strictUpperTriStruct K).Alg) = 3 ∧
      Module.finrank K (TauCeti.derivationLieAlgebra K (strictUpperTriStruct K).Alg) = 4 := by
  let c := strictUpperTriStruct K
  let _ := c.nonUnitalRingOfAssoc (strictUpperTriStruct_assoc_sums K)
  have hZ : Module.finrank K (NonAssocRing.commCenter K c.Alg) = 1 := by
    let fZ : (Fin 1 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun p ↦ ![0, 0, p 0], map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
    refine c.finrank_submodule_eq_of_coord_param _ fZ
      (fun _ _ hpq ↦ funext fun i ↦ by fin_cases i; simpa [fZ] using congrFun hpq 2) fun z ↦ ?_
    rw [c.mem_commCenter_iff]; refine ⟨fun hz ↦ ?_, fun ⟨_, hp⟩ j k ↦ ?_⟩
    · have hz0 : z.val 0 = 0 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using hz 1 2
      have hz1 : z.val 1 = 0 := by
        simpa [c, strictUpperTriStruct_apply] using hz 0 2
      refine ⟨fun _ ↦ z.val 2, ?_⟩; ext i; fin_cases i <;> simp [fZ, hz0, hz1]
    · have hz0 : z.val 0 = 0 := by simpa [fZ] using (congrFun hp 0).symm
      have hz1 : z.val 1 = 0 := by simpa [fZ] using (congrFun hp 1).symm
      fin_cases j <;> fin_cases k <;> simp [c, strictUpperTriStruct_apply, hz0, hz1]
  have _ : Module.Finite K c.Alg := Module.Finite.equiv (LinearMap.toBilinAlg c.toBilinMap)
  have hAlg : Module.finrank K c.Alg = 3 := by
    rw [(LinearMap.ofBilinAlg c.toBilinMap).finrank_eq, Module.finrank_fin_fun]
  have hInn : Module.finrank K (NonAssocRing.innerDerivationSubmodule K c.Alg) = 2 := by
    rw [NonAssocRing.finrank_innerDerivationSubmodule_eq_sub_commCenter, hAlg, hZ]
  have hCent : Module.finrank K (NonAssocRing.centroidSubmodule K c.Alg) = 3 := by
    let FC : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
      { toFun := fun p ↦ Matrix.of fun i j ↦
          if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then p 0
          else if i = 2 ∧ j = 0 then p 1 else if i = 2 ∧ j = 1 then p 2 else 0
        map_add' := fun _ _ ↦ by
          ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]; split_ifs <;> abel
        map_smul' := fun _ _ ↦ by
          ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply,
            smul_eq_mul]; split_ifs <;> ring }
    have hFC : Function.Injective FC := fun _ _ hpq ↦ funext fun r ↦ by
      fin_cases r
      · simpa [FC] using congrArg (fun M ↦ M 0 0) hpq
      · simpa [FC] using congrArg (fun M ↦ M 2 0) hpq
      · simpa [FC] using congrArg (fun M ↦ M 2 1) hpq
    refine c.finrank_centroidSubmodule_eq_of_matrix_param FC hFC fun M ↦ ?_
    rw [c.endOfMatrix_mem_centroidSubmodule_iff]; refine ⟨fun hM ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have h02 : M 0 2 = 0 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using (hM 0 1 0).1.symm
      have h12 : M 1 2 = 0 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using (hM 0 1 1).1.symm
      have h22_00 : M 0 0 = M 2 2 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using (hM 0 1 2).1
      have h22_11 : M 2 2 = M 1 1 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using (hM 0 1 2).2
      have h01 : M 0 1 = 0 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using (hM 1 1 2).1
      have h10 : M 1 0 = 0 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using (hM 0 0 2).2.symm
      refine ⟨![M 0 0, M 2 0, M 2 1], ?_⟩; ext r s
      fin_cases r <;> fin_cases s <;> simp [FC, h02, h12, h01, h10, ← h22_00, ← h22_11]
    · subst hp; intro i j q
      simp only [FC, c, strictUpperTriStruct_apply, Fin.sum_univ_three,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      by_cases hi : i = 0
      · subst hi; by_cases hj : j = 1
        · subst hj; fin_cases q <;> simp
        · simp [hj]
      · simp [hi]
  have hDer : Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) = 4 := by
    let FD : (Fin 4 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
      { toFun := fun p ↦ Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then p 0 else if i = 1 ∧ j = 1 then p 1
          else if i = 2 ∧ j = 2 then p 0 + p 1 else if i = 2 ∧ j = 0 then p 2
          else if i = 2 ∧ j = 1 then p 3 else 0
        map_add' := fun _ _ ↦ by
          ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]; split_ifs <;> abel
        map_smul' := fun _ _ ↦ by
          ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply,
            smul_eq_mul]; split_ifs <;> ring }
    have hFD : Function.Injective FD := fun _ _ hpq ↦ funext fun r ↦ by
      fin_cases r
      · simpa [FD] using congrArg (fun M ↦ M 0 0) hpq
      · simpa [FD] using congrArg (fun M ↦ M 1 1) hpq
      · simpa [FD] using congrArg (fun M ↦ M 2 0) hpq
      · simpa [FD] using congrArg (fun M ↦ M 2 1) hpq
    refine c.finrank_derivationLieAlgebra_eq_of_matrix_param FD hFD fun D ↦ ?_
    rw [c.endOfMatrix_mem_derivationLieAlgebra_iff]; refine ⟨fun hD ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have h02 : D 0 2 = 0 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using hD 0 1 0
      have h12 : D 1 2 = 0 := by
        simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using hD 0 1 1
      have h22 : D 2 2 = D 0 0 + D 1 1 := by
        have h : 1 * D 2 2 - 1 * D 0 0 - 1 * D 1 1 = 0 := by
          simpa [c, strictUpperTriStruct_apply, Fin.sum_univ_three] using hD 0 1 2
        linear_combination h
      have h10 : D 1 0 = 0 := by
        simpa [c, strictUpperTriStruct_apply] using hD 0 0 2
      have h01 : D 0 1 = 0 := by
        simpa [c, strictUpperTriStruct_apply] using hD 1 1 2
      refine ⟨![D 0 0, D 1 1, D 2 0, D 2 1], ?_⟩; ext r s
      fin_cases r <;> fin_cases s <;> simp [FD, h02, h12, h22, h10, h01]
    · subst hp; intro i j t
      simp only [FD, c, strictUpperTriStruct_apply, Fin.sum_univ_three, ite_mul, one_mul, zero_mul]
      by_cases hij : i = 0 ∧ j = 1
      · rcases hij with ⟨rfl, rfl⟩
        fin_cases t
        · simp
        · simp
        · suffices -p 0 + -p 1 + (p 0 + p 1) = 0 by simpa using this
          abel
      · rcases not_and_or.mp hij with hi | hj
        · by_cases hjt : j = 1 ∧ t = 2
          · rcases hjt with ⟨rfl, rfl⟩; simp [hi]
          · simp [hi, hjt]
        · by_cases hit : i = 0 ∧ t = 2
          · rcases hit with ⟨rfl, rfl⟩; simp [hj]
          · simp [hj, hit]
  exact ⟨hZ, hInn, hCent, hDer⟩
end Witness

end AlgebraVariety

end
