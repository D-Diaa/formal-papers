module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import TauCeti.RingTheory.GradedAlgebra.Descent

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Scalar-Extended Gradings and Irrelevant-Ideal Comparison for Graded Descent

We construct the two scalar-extended $\mathbb{N}$-gradings `leftScalarGrading` ($S \otimes_R
\mathcal{B}$) and `rightScalarGrading` ($\mathcal{B} \otimes_R S$) on the base changes of a graded
$S$-algebra $(B, \mathcal{B})$ along $R \to S$, prove the unconditional irrelevant-ideal equality
$(S \otimes_R B)_+ = \rho_D(B_+)(S \otimes_R B)$ for any graded algebra descent datum $D$ without
flatness hypotheses, and induce the canonical $\mathrm{Spec}(S \otimes_R S)$-isomorphism
`scalarExtProjIso` between their projective spectra.

## Main declarations

* `HomogeneousIdeal.map_irrelevant_le_irrelevant`: any graded ring homomorphism maps the
  irrelevant ideal into the irrelevant ideal of the codomain.
* `TauCeti.Algebra.DescentDatum.leftScalarGrading`,
  `TauCeti.Algebra.DescentDatum.rightScalarGrading`: the two scalar-extended $\mathbb{N}$-gradings
  on $S \otimes_R B$ and $B \otimes_R S$, with `GradedAlgebra` structure on `rightScalarGrading`.
* `TauCeti.Algebra.DescentDatum.rightScalarTensorToGradeZero`,
  `TauCeti.Algebra.DescentDatum.leftScalarTensorToGradeZero`,
  `TauCeti.Algebra.DescentDatum.rightScalarProjToSpecTensor`,
  `TauCeti.Algebra.DescentDatum.leftScalarProjToSpecTensor`: structure morphisms of the two
  scalar-extended projective spectra over $\mathrm{Spec}(S \otimes_R S)$.
* `TauCeti.Algebra.DescentDatum.gradedIsoHom`, `TauCeti.Algebra.DescentDatum.gradedIsoInv`: the
  graded $(S \otimes_R S)$-algebra gluing isomorphism $\psi_D$ and its inverse $\psi_D^{-1}$.
* `TauCeti.Algebra.DescentDatum.irrelevant_baseChange_eq_map_gradedCoaction`,
  `TauCeti.Algebra.DescentDatum.irrelevant_le_map_gradedCoaction`,
  `TauCeti.Algebra.DescentDatum.irrelevant_le_radical_map_gradedCoaction`: unconditional
  irrelevant-ideal equality $(S \otimes_R B)_+ = \rho_D(B_+)(S \otimes_R B)$ and consequences.
* `TauCeti.Algebra.DescentDatum.scalarExtProjIso`: $\mathrm{Spec}(S \otimes_R S)$-isomorphism
  between the two scalar-extended projective spectra of $(B, \mathcal{B})$.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped TensorProduct DirectSum

namespace TauCeti.Algebra.DescentDatum

universe u

/-- Any graded ring homomorphism maps the irrelevant homogeneous ideal into the irrelevant
homogeneous ideal of the codomain. -/
theorem _root_.HomogeneousIdeal.map_irrelevant_le_irrelevant {A C σ τ : Type*}
    [CommSemiring A] [CommSemiring C]
    [SetLike σ A] [AddSubmonoidClass σ A] [SetLike τ C] [AddSubmonoidClass τ C]
    {𝒜 : ℕ → σ} {𝒞 : ℕ → τ} [GradedRing 𝒜] [GradedRing 𝒞] (f : 𝒜 →+*ᵍ 𝒞) :
    (HomogeneousIdeal.irrelevant 𝒜).map f ≤ HomogeneousIdeal.irrelevant 𝒞 := by
  change Ideal.map f.toRingHom (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ _
  rw [Ideal.map_le_iff_le_comap, HomogeneousIdeal.toIdeal_irrelevant_le]
  exact fun _ hi _ ha ↦ HomogeneousIdeal.mem_irrelevant_of_mem 𝒞 hi (f.map_mem ha)

section ScalarGradings

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  {B : Type u} [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  (ℬ : ℕ → Submodule S B)

/-- The `ℕ`-grading `n ↦ S ⊗[R] ℬ n` on `S ⊗[R] B` (scalar extension along `ι₂ : S → S ⊗[R] S`). -/
abbrev leftScalarGrading (n : ℕ) : Submodule S (S ⊗[R] B) :=
  ((ℬ n).restrictScalars R).baseChange S

/-- The `ℕ`-grading `n ↦ ℬ n ⊗[R] S` on `B ⊗[R] S` (scalar extension along `ι₁ : S → S ⊗[R] S`). -/
def rightScalarGrading (n : ℕ) : Submodule S (B ⊗[R] S) where
  carrier := (TensorProduct.comm R B S) ⁻¹' (leftScalarGrading R S ℬ n : Set (S ⊗[R] B))
  add_mem' {x y} hx hy := by
    change TensorProduct.comm R B S (x + y) ∈ leftScalarGrading R S ℬ n
    rw [map_add]; exact add_mem hx hy
  zero_mem' := by
    change TensorProduct.comm R B S 0 ∈ leftScalarGrading R S ℬ n; rw [map_zero]; exact zero_mem _
  smul_mem' s {x} hx := by
    change TensorProduct.comm R B S (s • x) ∈ leftScalarGrading R S ℬ n
    have hsmul : TensorProduct.comm R B S (s • x) =
        ((1 : S) ⊗ₜ[R] algebraMap S B s) * TensorProduct.comm R B S x := by
      rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
      exact (map_mul (Algebra.TensorProduct.comm R B S) (algebraMap S B s ⊗ₜ[R] 1) x).trans rfl
    rw [hsmul]
    obtain ⟨y, hy⟩ := Submodule.toBaseChange_surjective' _ _ hx
    rw [← hy]; clear hx hy hsmul
    induction y using TensorProduct.inductionOn with
    | tmul t b =>
      change ((1 : S) ⊗ₜ[R] algebraMap S B s) * (t ⊗ₜ[R] (b : B)) ∈ leftScalarGrading R S ℬ n
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def]
      exact Submodule.tmul_mem_baseChange_of_mem t ((ℬ n).smul_mem s b.2)
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, Submodule.coe_add, mul_add]; exact add_mem hy₁ hy₂

/-- The carrier of `rightScalarGrading R S ℬ n` is the preimage of `leftScalarGrading R S ℬ n`
under the tensor swap `TensorProduct.comm R B S`. -/
theorem coe_rightScalarGrading_def (n : ℕ) :
    (rightScalarGrading R S ℬ n : Set (B ⊗[R] S)) =
      (TensorProduct.comm R B S) ⁻¹' (leftScalarGrading R S ℬ n : Set (S ⊗[R] B)) := (rfl)

/-- Membership in `rightScalarGrading R S ℬ n` is equivalent to membership of the swapped tensor
in `leftScalarGrading R S ℬ n`. -/
@[simp, grind =] theorem mem_rightScalarGrading_iff {n : ℕ} {x : B ⊗[R] S} :
    x ∈ rightScalarGrading R S ℬ n ↔
      TensorProduct.comm R B S x ∈ leftScalarGrading R S ℬ n := Iff.rfl

/-- For `b ∈ ℬ n` and `s : S`, the pure tensor `b ⊗ₜ[R] s` belongs to
`rightScalarGrading R S ℬ n`. -/
theorem tmul_mem_rightScalarGrading {n : ℕ} {b : B} (hb : b ∈ ℬ n) (s : S) :
    b ⊗ₜ[R] s ∈ rightScalarGrading R S ℬ n := by
  rw [mem_rightScalarGrading_iff, TensorProduct.comm_tmul]
  exact Submodule.tmul_mem_baseChange_of_mem s hb

private theorem rightScalarGrading_eq_map (n : ℕ) :
    (rightScalarGrading R S ℬ n).restrictScalars R =
      ((leftScalarGrading R S ℬ n).restrictScalars R).map
        (TensorProduct.comm R S B).toLinearMap := by
  ext x; simp only [Submodule.restrictScalars_mem, mem_rightScalarGrading_iff, Submodule.mem_map,
    LinearEquiv.coe_coe]
  exact ⟨fun hx ↦ ⟨TensorProduct.comm R B S x, hx, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩

variable [GradedAlgebra ℬ]

/-- Direct-sum decomposition of `B ⊗[R] S` into `rightScalarGrading R S ℬ`. -/
noncomputable instance instDecompositionRightScalarGrading :
    DirectSum.Decomposition (rightScalarGrading R S ℬ) :=
  let hIntS : DirectSum.IsInternal (leftScalarGrading R S ℬ) :=
    DirectSum.Decomposition.isInternal (leftScalarGrading R S ℬ)
  let hIntR : DirectSum.IsInternal fun n ↦ (leftScalarGrading R S ℬ n).restrictScalars R :=
    ⟨fun x y hxy ↦ hIntS.1 hxy, fun x ↦ hIntS.2 x⟩
  let hMapR : DirectSum.IsInternal fun n ↦ (rightScalarGrading R S ℬ n).restrictScalars R := by
    simpa only [← rightScalarGrading_eq_map R S ℬ] using
      hIntR.map_linearEquiv (TensorProduct.comm R S B)
  (show DirectSum.IsInternal (rightScalarGrading R S ℬ) from
    ⟨fun x y hxy ↦ hMapR.1 hxy, fun x ↦ hMapR.2 x⟩).chooseDecomposition

/-- Graded `S`-algebra structure on `B ⊗[R] S` via `rightScalarGrading R S ℬ`. -/
noncomputable instance instGradedAlgebraRightScalarGrading :
    GradedAlgebra (rightScalarGrading R S ℬ) where
  one_mem := tmul_mem_rightScalarGrading R S ℬ (SetLike.one_mem_graded ℬ) 1
  mul_mem _ _ x y hx hy := by
    rw [mem_rightScalarGrading_iff] at hx hy ⊢
    rw [show TensorProduct.comm R B S (x * y) =
      TensorProduct.comm R B S x * TensorProduct.comm R B S y from
      map_mul (Algebra.TensorProduct.comm R B S) x y]; exact SetLike.mul_mem_graded hx hy

/-- Canonical ring homomorphism `S ⊗[R] S →+* rightScalarGrading R S ℬ 0` (`s ⊗ t ↦ s • 1 ⊗ t`). -/
noncomputable def rightScalarTensorToGradeZero : S ⊗[R] S →+* rightScalarGrading R S ℬ 0 :=
  let φ := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S B) (AlgHom.id R S)).toRingHom
  { toFun x := ⟨φ x, by
      induction x using TensorProduct.inductionOn with
      | tmul s t => exact tmul_mem_rightScalarGrading R S ℬ (SetLike.algebraMap_mem_graded ℬ s) t
      | add x y hx hy => rw [map_add]; exact add_mem hx hy⟩
    map_one' := Subtype.ext (map_one φ)
    map_mul' x y := Subtype.ext (map_mul φ x y)
    map_zero' := Subtype.ext (map_zero φ)
    map_add' x y := Subtype.ext (map_add φ x y) }

/-- Underlying element of `B ⊗[R] S` for `rightScalarTensorToGradeZero R S ℬ x`. -/
@[simp, grind =] theorem coe_rightScalarTensorToGradeZero_apply (x : S ⊗[R] S) :
    (rightScalarTensorToGradeZero R S ℬ x : B ⊗[R] S) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S B) (AlgHom.id R S) x := (rfl)

/-- Canonical ring homomorphism `S ⊗[R] S →+* leftScalarGrading R S ℬ 0` (`s ⊗ t ↦ s ⊗ t • 1`). -/
noncomputable def leftScalarTensorToGradeZero : S ⊗[R] S →+* leftScalarGrading R S ℬ 0 :=
  let φ := (Algebra.TensorProduct.map (AlgHom.id R S) (IsScalarTower.toAlgHom R S B)).toRingHom
  { toFun x := ⟨φ x, by
      induction x using TensorProduct.inductionOn with
      | tmul s t =>
        exact Submodule.tmul_mem_baseChange_of_mem s (SetLike.algebraMap_mem_graded ℬ t)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy⟩
    map_one' := Subtype.ext (map_one φ)
    map_mul' x y := Subtype.ext (map_mul φ x y)
    map_zero' := Subtype.ext (map_zero φ)
    map_add' x y := Subtype.ext (map_add φ x y) }

/-- Underlying element of `S ⊗[R] B` for `leftScalarTensorToGradeZero R S ℬ x`. -/
@[simp, grind =] theorem coe_leftScalarTensorToGradeZero_apply (x : S ⊗[R] S) :
    (leftScalarTensorToGradeZero R S ℬ x : S ⊗[R] B) =
      Algebra.TensorProduct.map (AlgHom.id R S) (IsScalarTower.toAlgHom R S B) x := (rfl)

/-- Structure morphism `Proj (rightScalarGrading R S ℬ) ⟶ Spec (S ⊗[R] S)` along `ι₁`. -/
noncomputable def rightScalarProjToSpecTensor :
    Proj (rightScalarGrading R S ℬ) ⟶ Spec (.of (S ⊗[R] S)) :=
  Proj.toSpecZero (rightScalarGrading R S ℬ) ≫
    Spec.map (CommRingCat.ofHom (rightScalarTensorToGradeZero R S ℬ))

/-- Definitional factorization of `rightScalarProjToSpecTensor R S ℬ` through `Proj.toSpecZero`
and `Spec.map` of `rightScalarTensorToGradeZero R S ℬ`. -/
theorem rightScalarProjToSpecTensor_def :
    rightScalarProjToSpecTensor R S ℬ =
      Proj.toSpecZero (rightScalarGrading R S ℬ) ≫
        Spec.map (CommRingCat.ofHom (rightScalarTensorToGradeZero R S ℬ)) := (rfl)

/-- Structure morphism `Proj (leftScalarGrading R S ℬ) ⟶ Spec (S ⊗[R] S)` along `ι₂`. -/
noncomputable def leftScalarProjToSpecTensor :
    Proj (leftScalarGrading R S ℬ) ⟶ Spec (.of (S ⊗[R] S)) :=
  Proj.toSpecZero (leftScalarGrading R S ℬ) ≫
    Spec.map (CommRingCat.ofHom (leftScalarTensorToGradeZero R S ℬ))

/-- Definitional factorization of `leftScalarProjToSpecTensor R S ℬ` through `Proj.toSpecZero`
and `Spec.map` of `leftScalarTensorToGradeZero R S ℬ`. -/
theorem leftScalarProjToSpecTensor_def :
    leftScalarProjToSpecTensor R S ℬ =
      Proj.toSpecZero (leftScalarGrading R S ℬ) ≫
        Spec.map (CommRingCat.ofHom (leftScalarTensorToGradeZero R S ℬ)) := (rfl)

end ScalarGradings

section GradedDescent

variable {R S B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

section IrrelevantAndScalarExt

variable (D : DescentDatum R S B) (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] [D.IsGraded ℬ]

/-- The inverse `S ⊗[R] B → B ⊗[R] S` of `ψ_D` preserves every homogeneous degree. -/
theorem toIsoDescentDatum_iso_symm_mem {n : ℕ} {x : S ⊗[R] B}
    (hx : x ∈ leftScalarGrading R S ℬ n) :
    D.toIsoDescentDatum.iso.symm x ∈ rightScalarGrading R S ℬ n := by
  obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx; clear hx
  induction y using TensorProduct.inductionOn with
  | tmul s b =>
    have hcomm : Algebra.TensorProduct.comm R S B (D.coaction (b : B)) ∈
        rightScalarGrading R S ℬ n := by
      rw [mem_rightScalarGrading_iff]
      change TensorProduct.comm R B S (TensorProduct.comm R S B (D.coaction (b : B))) ∈ _
      simpa using (IsGraded.coaction_mem b.2 : D.coaction (b : B) ∈ leftScalarGrading R S ℬ n)
    change D.toIsoDescentDatum.iso.symm (s ⊗ₜ[R] (b : B)) ∈ rightScalarGrading R S ℬ n
    rw [toIsoDescentDatum_iso_symm_tmul]; simpa [zero_add] using SetLike.mul_mem_graded
      (tmul_mem_rightScalarGrading R S ℬ (SetLike.algebraMap_mem_graded ℬ s) 1) hcomm
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, Submodule.coe_add, map_add]; exact add_mem hy₁ hy₂

/-- The forward direction `B ⊗[R] S → S ⊗[R] B` of `ψ_D` as a graded `S`-algebra homomorphism. -/
noncomputable def gradedIsoHom : rightScalarGrading R S ℬ →ₐᵍ[S] leftScalarGrading R S ℬ where
  toAlgHom := D.toIsoDescentDatum.iso.toAlgHom
  map_mem {n x} hx := by
    rw [mem_rightScalarGrading_iff] at hx
    obtain ⟨y, hy⟩ := Submodule.toBaseChange_surjective' _ _ hx
    have hrestore : x = TensorProduct.comm R S B (Submodule.toBaseChange S _ y) :=
      (TensorProduct.comm R B S).injective (by simpa using hy.symm)
    rw [hrestore]; clear hx hy hrestore
    induction y using TensorProduct.inductionOn with
    | tmul t b =>
      have hcb : D.coaction (b : B) ∈ leftScalarGrading R S ℬ n := IsGraded.coaction_mem b.2
      have ht : (1 : S) ⊗ₜ[R] algebraMap S B t ∈ leftScalarGrading R S ℬ 0 :=
        Submodule.tmul_mem_baseChange_of_mem 1 (SetLike.algebraMap_mem_graded ℬ t)
      change D.toIsoDescentDatum.iso ((b : B) ⊗ₜ[R] t) ∈ leftScalarGrading R S ℬ n
      rw [toIsoDescentDatum_iso_tmul]; simpa [add_zero] using SetLike.mul_mem_graded hcb ht
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, Submodule.coe_add, map_add, map_add]; exact add_mem hy₁ hy₂

/-- The inverse direction `S ⊗[R] B → B ⊗[R] S` of `ψ_D⁻¹` as a graded `S`-algebra homomorphism. -/
noncomputable def gradedIsoInv : leftScalarGrading R S ℬ →ₐᵍ[S] rightScalarGrading R S ℬ where
  toAlgHom := D.toIsoDescentDatum.iso.symm.toAlgHom
  map_mem := D.toIsoDescentDatum_iso_symm_mem ℬ

/-- The underlying function of `D.gradedIsoHom ℬ` is `D.toIsoDescentDatum.iso`. -/
@[simp, grind =] theorem coe_gradedIsoHom : ⇑(D.gradedIsoHom ℬ) = D.toIsoDescentDatum.iso := (rfl)

/-- The underlying function of `D.gradedIsoInv ℬ` is `D.toIsoDescentDatum.iso.symm`. -/
@[simp, grind =]
theorem coe_gradedIsoInv : ⇑(D.gradedIsoInv ℬ) = D.toIsoDescentDatum.iso.symm := (rfl)

/-- The classical gluing isomorphism `ψ_D` preserves and reflects every homogeneous piece. -/
theorem toIsoDescentDatum_iso_mem_iff {n : ℕ} {x : B ⊗[R] S} :
    D.toIsoDescentDatum.iso x ∈ leftScalarGrading R S ℬ n ↔ x ∈ rightScalarGrading R S ℬ n :=
  ⟨fun hx ↦ by simpa using D.toIsoDescentDatum_iso_symm_mem ℬ hx, (D.gradedIsoHom ℬ).map_mem⟩

/-- **Unconditional irrelevant-ideal equality for graded algebra descent data.** With no flatness
assumption on `S` over `R`, `(S ⊗[R] B)_+ = (B_+).map (D.gradedCoaction ℬ)`. -/
theorem irrelevant_baseChange_eq_map_gradedCoaction :
    HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ) =
      (HomogeneousIdeal.irrelevant ℬ).map (D.gradedCoaction ℬ).toGradedRingHom := by
  refine le_antisymm ?_
    (HomogeneousIdeal.map_irrelevant_le_irrelevant (D.gradedCoaction ℬ).toGradedRingHom)
  rw [HomogeneousIdeal.irrelevant_le]; intro n hn x hx
  have hsymm := D.toIsoDescentDatum_iso_symm_mem ℬ hx; rw [mem_rightScalarGrading_iff] at hsymm
  obtain ⟨y, hy⟩ := Submodule.toBaseChange_surjective' _ _ hsymm
  have hx_eq : x = D.toIsoDescentDatum.iso
      (TensorProduct.comm R S B (Submodule.toBaseChange S _ y)) := by rw [hy]; simp
  rw [hx_eq]; clear hx hsymm hy hx_eq
  induction y using TensorProduct.inductionOn with
  | tmul t b =>
    have hcoact_mem : D.coaction (b : B) ∈
        ((HomogeneousIdeal.irrelevant ℬ).map (D.gradedCoaction ℬ).toGradedRingHom).toIdeal := by
      rw [← coe_gradedCoaction D ℬ]
      exact Ideal.mem_map_of_mem (D.gradedCoaction ℬ).toGradedRingHom.toRingHom
        (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hn b.2)
    change D.toIsoDescentDatum.iso ((b : B) ⊗ₜ[R] t) ∈ _; rw [toIsoDescentDatum_iso_tmul]
    exact Ideal.mul_mem_right ((1 : S) ⊗ₜ[R] algebraMap S B t) _ hcoact_mem
  | add y₁ y₂ hy₁ hy₂ => rw [map_add, Submodule.coe_add, map_add, map_add]; exact add_mem hy₁ hy₂

/-- Unconditional irrelevant-ideal containment `(S ⊗[R] B)_+ ≤ (B_+).map (D.gradedCoaction ℬ)`. -/
theorem irrelevant_le_map_gradedCoaction :
    HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ) ≤
      (HomogeneousIdeal.irrelevant ℬ).map (D.gradedCoaction ℬ).toGradedRingHom :=
  (D.irrelevant_baseChange_eq_map_gradedCoaction ℬ).le

/-- Unconditional radical containment `(S ⊗[R] B)_+ ≤ √(ρ_D(B_+)(S ⊗[R] B))`. -/
theorem irrelevant_le_radical_map_gradedCoaction :
    (HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant ℬ).toIdeal.map
        (D.gradedCoaction ℬ).toGradedRingHom.toRingHom).radical :=
  le_trans (D.irrelevant_le_map_gradedCoaction ℬ) Ideal.le_radical

/-- `(D.gradedIsoInv ℬ).toGradedRingHom` is a right inverse to
`(D.gradedIsoHom ℬ).toGradedRingHom`. -/
theorem rightInverse_gradedIso :
    Function.RightInverse (D.gradedIsoInv ℬ).toGradedRingHom (D.gradedIsoHom ℬ).toGradedRingHom :=
  D.toIsoDescentDatum.iso.apply_symm_apply

/-- `(D.gradedIsoInv ℬ).toGradedRingHom` is a left inverse to
`(D.gradedIsoHom ℬ).toGradedRingHom`. -/
theorem leftInverse_gradedIso :
    Function.LeftInverse (D.gradedIsoInv ℬ).toGradedRingHom (D.gradedIsoHom ℬ).toGradedRingHom :=
  D.toIsoDescentDatum.iso.symm_apply_apply

/-- The forward graded gluing map `ψ_D` maps the irrelevant ideal onto the irrelevant ideal. -/
theorem map_irrelevant_gradedIsoHom :
    (HomogeneousIdeal.irrelevant (rightScalarGrading R S ℬ)).map
        (D.gradedIsoHom ℬ).toGradedRingHom =
      HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ) :=
  le_antisymm (HomogeneousIdeal.map_irrelevant_le_irrelevant _)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (D.rightInverse_gradedIso ℬ).surjective)

/-- The inverse graded gluing map `ψ_D⁻¹` maps the irrelevant ideal onto the irrelevant ideal. -/
theorem map_irrelevant_gradedIsoInv :
    (HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ)).map
        (D.gradedIsoInv ℬ).toGradedRingHom =
      HomogeneousIdeal.irrelevant (rightScalarGrading R S ℬ) :=
  le_antisymm (HomogeneousIdeal.map_irrelevant_le_irrelevant _)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (D.leftInverse_gradedIso ℬ).surjective)

/-- Isomorphism over `Spec (S ⊗[R] S)` between the two scalar-extended projective spectra of
`(B, ℬ)` along `ι₁, ι₂ : S → S ⊗[R] S`, induced unconditionally by `ψ_D`. -/
noncomputable def scalarExtProjIso :
    Over.mk (leftScalarProjToSpecTensor R S ℬ) ≅ Over.mk (rightScalarProjToSpecTensor R S ℬ) :=
  Over.isoMk
    (Proj.mapIso (D.gradedIsoHom ℬ).toGradedRingHom (D.gradedIsoInv ℬ).toGradedRingHom
      (D.rightInverse_gradedIso ℬ) (D.leftInverse_gradedIso ℬ)) <| by
    dsimp only [Over.mk_left, Over.mk_hom]
    rw [Proj.mapIso_hom, leftScalarProjToSpecTensor_def, rightScalarProjToSpecTensor_def,
      Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; apply Subtype.ext
    change D.toIsoDescentDatum.iso (rightScalarTensorToGradeZero R S ℬ x : B ⊗[R] S) =
      (leftScalarTensorToGradeZero R S ℬ x : S ⊗[R] B)
    rw [coe_rightScalarTensorToGradeZero_apply, coe_leftScalarTensorToGradeZero_apply]
    induction x using TensorProduct.inductionOn with
    | tmul s t =>
      simp only [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq]
      rw [show algebraMap S B s ⊗ₜ[R] t = algebraMap S (B ⊗[R] S) s * ((1 : B) ⊗ₜ[R] t) by
        simp [Algebra.TensorProduct.algebraMap_apply], map_mul,
        D.toIsoDescentDatum.iso.commutes, D.toIsoDescentDatum.iso_one_tmul]
      simp [Algebra.TensorProduct.algebraMap_apply]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The underlying scheme morphism of `(D.scalarExtProjIso ℬ).hom` is `Proj.map` of the forward
graded gluing isomorphism `D.gradedIsoHom ℬ`. -/
@[simp] theorem scalarExtProjIso_hom_left :
    (D.scalarExtProjIso ℬ).hom.left =
      Proj.map (D.gradedIsoHom ℬ).toGradedRingHom
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (D.rightInverse_gradedIso ℬ).surjective) := Proj.mapIso_hom _ _ _ _

/-- The underlying scheme morphism of `(D.scalarExtProjIso ℬ).inv` is `Proj.map` of the inverse
graded gluing isomorphism `D.gradedIsoInv ℬ`. -/
@[simp] theorem scalarExtProjIso_inv_left :
    (D.scalarExtProjIso ℬ).inv.left =
      Proj.map (D.gradedIsoInv ℬ).toGradedRingHom
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (D.leftInverse_gradedIso ℬ).surjective) := Proj.mapIso_inv _ _ _ _

end IrrelevantAndScalarExt

end GradedDescent

end TauCeti.Algebra.DescentDatum
