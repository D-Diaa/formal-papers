/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FusionCategory.ConjClassFunctoriality
public import PaperLib.CategoryTheory.FusionCategory.ConjugacyClasses
public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct

/-!
# Conjugacy Classes of Deligne Tensor Products

Constructs the canonical `k`-algebra isomorphism between `ClassFunctions k (DeligneProd k C D)`
and functions on `ConjClassIndex k C × ConjClassIndex k D`, induces the bijection
`deligneConjClassEquiv`, and proves multiplicativity of conjugacy-class Frobenius–Perron dimensions
under Deligne tensor products.

## Main declarations

* `CategoryTheory.cfDeligneAlgEquivPi`, `CategoryTheory.cfDeligneAlgEquivPi_irredChar`:
  `k`-algebra isomorphism
  `ClassFunctions k (DeligneProd k C D) ≃ₐ[k] (ConjClassIndex k C × ConjClassIndex k D → k)`.
* `CategoryTheory.deligneConjClassEquiv`, `CategoryTheory.classFuncChar_deligneConjClassEquiv`:
  canonical bijection
  `ConjClassIndex k C × ConjClassIndex k D ≃ ConjClassIndex k (DeligneProd k C D)`
  and character factorization.
* `CategoryTheory.frobeniusPerronDim_deligneConjClassEquiv`:
  multiplicativity `FPdim(C ⊠ D)^{q} = FPdim(C^{q.1}) * FPdim(D^{q.2})`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

section DeligneUnitAux

private lemma deligneUnitClass (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
    [Finite (SimpleClasses C)]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D]
    [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
    [Finite (SimpleClasses D)] :
    SimpleClasses.classOf (𝟙_ (DeligneProd k C D)) =
      deligneSimpleClassesEquiv k (SimpleClasses.classOf (𝟙_ C), SimpleClasses.classOf (𝟙_ D)) := by
  let _ := Fintype.ofFinite (SimpleClasses C)
  let _ := Fintype.ofFinite (SimpleClasses D)
  rw [deligneSimpleClassesEquiv_apply, SimpleClasses.classOf_eq_iff_nonempty_iso]
  exact ⟨deligneBoxUnitIso k ≪≫ deligneBoxIso k
    (SimpleClasses.classOfReprIso (𝟙_ C)).symm (SimpleClasses.classOfReprIso (𝟙_ D)).symm⟩

end DeligneUnitAux

section DeligneConjClass

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]
  [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [PivotalCategory D]
  [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{w} D] [Fintype (SimpleClasses D)]
  [IsFiniteSemisimpleCategory (Center D)] [Finite (SimpleClasses (Center D))]

private def deligneIdemCF
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (q : ConjClassIndex k C × ConjClassIndex k D) :
    ClassFunctions k (DeligneProd k C D) :=
  ∑ S : SimpleClasses C, ∑ T : SimpleClasses D,
    ((irredCharBasis k C).repr (primClassIdem k C hcommC q.1) S *
      (irredCharBasis k D).repr (primClassIdem k D hcommD q.2) T) •
      irredChar k (deligneSimpleClassesEquiv k (S, T))

private def cfDeligneFwdLin
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x) :
    ClassFunctions k (DeligneProd k C D) →ₗ[k] (ConjClassIndex k C × ConjClassIndex k D → k) :=
  (irredCharBasis k (DeligneProd k C D)).constr k fun U ↦
    let p := (deligneSimpleClassesEquiv k (C := C) (D := D)).symm U
    fun q ↦ classFuncChar k C hcommC q.1 (irredChar k p.1) *
      classFuncChar k D hcommD q.2 (irredChar k p.2)

private lemma cfDeligneFwdLin_irred
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (S : SimpleClasses C) (T : SimpleClasses D) (q : ConjClassIndex k C × ConjClassIndex k D) :
    cfDeligneFwdLin k hcommC hcommD (irredChar k (deligneSimpleClassesEquiv k (S, T))) q =
      classFuncChar k C hcommC q.1 (irredChar k S) *
        classFuncChar k D hcommD q.2 (irredChar k T) := by
  rw [cfDeligneFwdLin, ← irredCharBasis_apply k, Module.Basis.constr_basis,
    (deligneSimpleClassesEquiv k (C := C) (D := D)).symm_apply_apply (S, T)]

private def cfDeligneInvLin
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x) :
    (ConjClassIndex k C × ConjClassIndex k D → k) →ₗ[k] ClassFunctions k (DeligneProd k C D) where
  toFun g := ∑ q : ConjClassIndex k C × ConjClassIndex k D, g q • deligneIdemCF k hcommC hcommD q
  map_add' g₁ g₂ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma sum_irredChar_repr_mul_classFuncChar
    {E : Type u₁} [Category.{v₁} E] [Abelian E] [Linear k E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E] [PivotalCategory E]
    [IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ E)]
    [EssentiallySmall.{w} E] [Fintype (SimpleClasses E)]
    [IsFiniteSemisimpleCategory (Center E)] [Finite (SimpleClasses (Center E))]
    [DecidableEq (ConjClassIndex k E)]
    (hcomm : ∀ x y : SplitK0.{w} E, x * y = y * x) (q q' : ConjClassIndex k E) :
    ∑ S : SimpleClasses E,
        (irredCharBasis k E).repr (primClassIdem k E hcomm q) S *
          classFuncChar k E hcomm q' (irredChar k S) =
      if q = q' then 1 else 0 := by
  have h1 :
      ∑ S : SimpleClasses E,
          (irredCharBasis k E).repr (primClassIdem k E hcomm q) S *
            classFuncChar k E hcomm q' (irredChar k S) =
        classFuncChar k E hcomm q' (primClassIdem k E hcomm q) := by
    conv_rhs => rw [← (irredCharBasis k E).sum_repr (primClassIdem k E hcomm q), map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_smul, smul_eq_mul, irredCharBasis_apply]
  rw [h1, classFuncChar_primClassIdem]

private lemma cfDeligneFwdLin_idem
    [DecidableEq (ConjClassIndex k C)] [DecidableEq (ConjClassIndex k D)]
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (q q' : ConjClassIndex k C × ConjClassIndex k D) :
    cfDeligneFwdLin k hcommC hcommD (deligneIdemCF k hcommC hcommD q) q' =
      if q = q' then 1 else 0 := by
  rw [deligneIdemCF, map_sum, Finset.sum_apply]
  simp_rw [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, cfDeligneFwdLin_irred]
  have hsep :
      ∑ S : SimpleClasses C, ∑ T : SimpleClasses D,
          (irredCharBasis k C).repr (primClassIdem k C hcommC q.1) S *
            (irredCharBasis k D).repr (primClassIdem k D hcommD q.2) T *
            (classFuncChar k C hcommC q'.1 (irredChar k S) *
              classFuncChar k D hcommD q'.2 (irredChar k T)) =
        (∑ S : SimpleClasses C,
          (irredCharBasis k C).repr (primClassIdem k C hcommC q.1) S *
            classFuncChar k C hcommC q'.1 (irredChar k S)) *
        (∑ T : SimpleClasses D,
          (irredCharBasis k D).repr (primClassIdem k D hcommD q.2) T *
            classFuncChar k D hcommD q'.2 (irredChar k T)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hsep, sum_irredChar_repr_mul_classFuncChar, sum_irredChar_repr_mul_classFuncChar]
  by_cases h1 : q.1 = q'.1 <;> by_cases h2 : q.2 = q'.2 <;> simp [h1, h2, Prod.ext_iff]

private lemma sum_classFuncChar_mul_primIdem_repr
    {E : Type u₁} [Category.{v₁} E] [Abelian E] [Linear k E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear k E] [RigidCategory E] [PivotalCategory E]
    [IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ E)]
    [EssentiallySmall.{w} E] [Fintype (SimpleClasses E)]
    [IsFiniteSemisimpleCategory (Center E)] [Finite (SimpleClasses (Center E))]
    [DecidableEq (SimpleClasses E)]
    (hcomm : ∀ x y : SplitK0.{w} E, x * y = y * x) (S₀ S : SimpleClasses E) :
    ∑ i : ConjClassIndex k E,
        classFuncChar k E hcomm i (irredChar k S₀) *
          (irredCharBasis k E).repr (primClassIdem k E hcomm i) S =
      if S₀ = S then 1 else 0 := by
  have hexp := eq_sum_classFuncChar_smul_primClassIdem k E hcomm (irredChar k S₀)
  have hr := congrArg (fun x ↦ (irredCharBasis k E).equivFun x S) hexp
  rw [← irredCharBasis_apply k S₀, Module.Basis.equivFun_self, map_sum, Finset.sum_apply] at hr
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply,
    irredCharBasis_apply] at hr
  exact hr.symm

private lemma cfDeligne_left_inv
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (x : ClassFunctions k (DeligneProd k C D)) :
    cfDeligneInvLin k hcommC hcommD (cfDeligneFwdLin k hcommC hcommD x) = x := by
  classical
  have hlin : (cfDeligneInvLin k hcommC hcommD).comp (cfDeligneFwdLin k hcommC hcommD) =
      LinearMap.id := by
    refine (irredCharBasis k (DeligneProd k C D)).ext fun U ↦ ?_
    obtain ⟨⟨S₀, T₀⟩, rfl⟩ := (deligneSimpleClassesEquiv k (C := C) (D := D)).surjective U
    rw [LinearMap.comp_apply, LinearMap.id_apply, irredCharBasis_apply]
    dsimp only [cfDeligneInvLin, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [cfDeligneFwdLin_irred, deligneIdemCF, Finset.smul_sum, smul_smul]
    have hswap :
        ∑ q : ConjClassIndex k C × ConjClassIndex k D, ∑ S : SimpleClasses C,
            ∑ T : SimpleClasses D,
              ((classFuncChar k C hcommC q.1 (irredChar k S₀) *
                  classFuncChar k D hcommD q.2 (irredChar k T₀)) *
                ((irredCharBasis k C).repr (primClassIdem k C hcommC q.1) S *
                  (irredCharBasis k D).repr (primClassIdem k D hcommD q.2) T)) •
                irredChar k (deligneSimpleClassesEquiv k (S, T)) =
          ∑ S : SimpleClasses C, ∑ T : SimpleClasses D,
            ((∑ i : ConjClassIndex k C,
                classFuncChar k C hcommC i (irredChar k S₀) *
                  (irredCharBasis k C).repr (primClassIdem k C hcommC i) S) *
              (∑ j : ConjClassIndex k D,
                classFuncChar k D hcommD j (irredChar k T₀) *
                  (irredCharBasis k D).repr (primClassIdem k D hcommD j) T)) •
                irredChar k (deligneSimpleClassesEquiv k (S, T)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    simp_rw [sum_classFuncChar_mul_primIdem_repr]
    rw [Finset.sum_eq_single S₀]
    · rw [Finset.sum_eq_single T₀]
      · simp
      · intro T _ hT; simp [hT.symm]
      · simp
    · intro S _ hS
      exact Finset.sum_eq_zero fun T _ ↦ by simp [hS.symm]
    · simp
  exact LinearMap.congr_fun hlin x

private lemma cfDeligne_mul
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (x y : ClassFunctions k (DeligneProd k C D)) :
    cfDeligneFwdLin k hcommC hcommD (x * y) =
      cfDeligneFwdLin k hcommC hcommD x * cfDeligneFwdLin k hcommC hcommD y := by
  have hbilin : LinearMap.compr₂ (LinearMap.mul k (ClassFunctions k (DeligneProd k C D)))
        (cfDeligneFwdLin k hcommC hcommD) =
      LinearMap.compl₁₂ (LinearMap.mul k (ConjClassIndex k C × ConjClassIndex k D → k))
        (cfDeligneFwdLin k hcommC hcommD) (cfDeligneFwdLin k hcommC hcommD) := by
    refine (irredCharBasis k (DeligneProd k C D)).ext fun U₁ ↦
      (irredCharBasis k (DeligneProd k C D)).ext fun U₂ ↦ ?_
    obtain ⟨⟨S₁, T₁⟩, rfl⟩ := (deligneSimpleClassesEquiv k (C := C) (D := D)).surjective U₁
    obtain ⟨⟨S₂, T₂⟩, rfl⟩ := (deligneSimpleClassesEquiv k (C := C) (D := D)).surjective U₂
    ext ⟨i, j⟩
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      irredCharBasis_apply, Pi.mul_apply]
    rw [irredChar_mul, map_sum, Finset.sum_apply,
      ← Equiv.sum_comp (deligneSimpleClassesEquiv k (C := C) (D := D)), Fintype.sum_prod_type]
    simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, cfDeligneFwdLin_irred, fusionCoeff_deligneProd,
      Nat.cast_mul]
    have hC := congrArg (classFuncChar k C hcommC i) (irredChar_mul k S₁ S₂)
    have hD := congrArg (classFuncChar k D hcommD j) (irredChar_mul k T₁ T₂)
    simp only [map_mul, map_sum, map_smul, smul_eq_mul] at hC hD
    have hrhs :
        classFuncChar k C hcommC i (irredChar k S₁) *
            classFuncChar k D hcommD j (irredChar k T₁) *
            (classFuncChar k C hcommC i (irredChar k S₂) *
              classFuncChar k D hcommD j (irredChar k T₂)) =
          (classFuncChar k C hcommC i (irredChar k S₁) *
              classFuncChar k C hcommC i (irredChar k S₂)) *
            (classFuncChar k D hcommD j (irredChar k T₁) *
              classFuncChar k D hcommD j (irredChar k T₂)) := by ring
    rw [hrhs, hC, hD, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₃ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₃ _ ↦ by ring
  exact LinearMap.congr_fun (LinearMap.congr_fun hbilin x) y

/-- Coordinate `k`-algebra isomorphism between `ClassFunctions k (DeligneProd k C D)` and
functions on `ConjClassIndex k C × ConjClassIndex k D`. -/
def cfDeligneAlgEquivPi
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x) :
    ClassFunctions k (DeligneProd k C D) ≃ₐ[k] (ConjClassIndex k C × ConjClassIndex k D → k) :=
  let eLin := LinearEquiv.ofLinearMap (cfDeligneFwdLin k hcommC hcommD)
    (cfDeligneInvLin k hcommC hcommD)
    (LinearMap.ext fun g ↦ funext fun q' ↦ by
      classical
      simp only [LinearMap.comp_apply, LinearMap.id_apply, cfDeligneInvLin, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        cfDeligneFwdLin_idem, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte])
    (LinearMap.ext (cfDeligne_left_inv k hcommC hcommD))
  AlgEquiv.ofLinearEquiv eLin
    (by
      ext ⟨i, j⟩
      change cfDeligneFwdLin k hcommC hcommD 1 (i, j) = 1
      rw [← irredChar_unit, deligneUnitClass, cfDeligneFwdLin_irred, irredChar_unit, irredChar_unit,
        map_one, map_one, mul_one])
    (cfDeligne_mul k hcommC hcommD)

theorem cfDeligneAlgEquivPi_irredChar
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (S : SimpleClasses C) (T : SimpleClasses D) (q : ConjClassIndex k C × ConjClassIndex k D) :
    cfDeligneAlgEquivPi k hcommC hcommD (irredChar k (deligneSimpleClassesEquiv k (S, T))) q =
      classFuncChar k C hcommC q.1 (irredChar k S) *
        classFuncChar k D hcommD q.2 (irredChar k T) :=
  cfDeligneFwdLin_irred k hcommC hcommD S T q

omit [IsAlgClosed k] in
private theorem existsUnique_pi_of_algHom {ι : Type*} [Finite ι]
    (φ : (ι → k) →ₐ[k] k) : ∃! i : ι, φ = Pi.evalAlgHom k (fun _ : ι ↦ k) i := by
  classical
  let _ := Fintype.ofFinite ι
  have h1 : ∑ i : ι, φ (Pi.single i 1) = 1 := by
    rw [← map_sum]
    have hsum : ∑ i : ι, Pi.single i (1 : k) = 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, map_one]
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset ι), φ (Pi.single i 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (h1.symm.trans (Finset.sum_eq_zero h))
  have hi1 : φ (Pi.single i 1) = 1 := by
    have hsq := congrArg φ (show Pi.single i (1 : k) * Pi.single i 1 = Pi.single i 1 by
      ext j; simp [Pi.single_apply])
    rw [map_mul] at hsq
    exact mul_right_cancel₀ hi (hsq.trans (one_mul _).symm)
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · ext g
    have hg : g = ∑ m : ι, g m • Pi.single m (1 : k) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg, map_sum]
    rw [Finset.sum_eq_single i]
    · simp [hi1]
    · intro m _ hm
      have h0 : φ (Pi.single m 1) = 0 := by
        have hmul := congrArg φ (show Pi.single m (1 : k) * Pi.single i 1 = 0 by
          ext t
          by_cases htm : t = m
          · subst htm; simp [hm]
          · simp [Pi.single_eq_of_ne htm])
        rw [map_mul, map_zero, hi1, mul_one] at hmul
        exact hmul
      simp [h0]
    · simp
  · have he := congrArg (fun ψ : (ι → k) →ₐ[k] k ↦ ψ (Pi.single i 1)) hj
    simp only [Pi.evalAlgHom_apply, hi1] at he
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at he
    exact one_ne_zero he

section DeligneCenter

variable [IsFiniteSemisimpleCategory (Center (DeligneProd k C D))]
  [Finite (SimpleClasses (Center (DeligneProd k C D)))]

/-- Canonical bijection
`ConjClassIndex k C × ConjClassIndex k D ≃ ConjClassIndex k (DeligneProd k C D)`
for commutative `SplitK0`. -/
def deligneConjClassEquiv
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x) :
    ConjClassIndex k C × ConjClassIndex k D ≃ ConjClassIndex k (DeligneProd k C D) := by
  classical
  exact
    { toFun := fun q ↦ (existsUnique_conjClassIndex_of_algHom k (DeligneProd k C D)
        (comm_splitK0_deligneProd k hcommC hcommD)
        ((Pi.evalAlgHom k (fun _ ↦ k) q).comp
          (cfDeligneAlgEquivPi k hcommC hcommD).toAlgHom)).choose
      invFun := fun l ↦ (existsUnique_pi_of_algHom k
        ((classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD) l).comp
          (cfDeligneAlgEquivPi k hcommC hcommD).symm.toAlgHom)).choose
      left_inv := fun q ↦ by
        let l := (existsUnique_conjClassIndex_of_algHom k (DeligneProd k C D)
          (comm_splitK0_deligneProd k hcommC hcommD)
          ((Pi.evalAlgHom k (fun _ ↦ k) q).comp
            (cfDeligneAlgEquivPi k hcommC hcommD).toAlgHom)).choose
        have hl := (existsUnique_conjClassIndex_of_algHom k (DeligneProd k C D)
          (comm_splitK0_deligneProd k hcommC hcommD)
          ((Pi.evalAlgHom k (fun _ ↦ k) q).comp
            (cfDeligneAlgEquivPi k hcommC hcommD).toAlgHom)).choose_spec.1
        have hq' := existsUnique_pi_of_algHom k
          ((classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD) l).comp
            (cfDeligneAlgEquivPi k hcommC hcommD).symm.toAlgHom)
        have hcomp :
            (classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD) l).comp
              (cfDeligneAlgEquivPi k hcommC hcommD).symm.toAlgHom =
            Pi.evalAlgHom k (fun _ ↦ k) q := by
          ext g
          have hf := congrArg
            (fun φ ↦ φ ((cfDeligneAlgEquivPi k hcommC hcommD).symm g)) hl
          simpa [l] using hf.symm
        change hq'.choose = q
        exact hq'.unique hq'.choose_spec.1 hcomp
      right_inv := fun l ↦ by
        let q := (existsUnique_pi_of_algHom k
          ((classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD) l).comp
            (cfDeligneAlgEquivPi k hcommC hcommD).symm.toAlgHom)).choose
        have hq := (existsUnique_pi_of_algHom k
          ((classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD) l).comp
            (cfDeligneAlgEquivPi k hcommC hcommD).symm.toAlgHom)).choose_spec.1
        have hl' := existsUnique_conjClassIndex_of_algHom k (DeligneProd k C D)
          (comm_splitK0_deligneProd k hcommC hcommD)
          ((Pi.evalAlgHom k (fun _ ↦ k) q).comp
            (cfDeligneAlgEquivPi k hcommC hcommD).toAlgHom)
        have hcomp :
            (Pi.evalAlgHom k (fun _ ↦ k) q).comp
              (cfDeligneAlgEquivPi k hcommC hcommD).toAlgHom =
            classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD) l := by
          ext f
          have hf := congrArg (fun φ ↦ φ (cfDeligneAlgEquivPi k hcommC hcommD f)) hq
          simpa [q] using hf.symm
        change hl'.choose = l
        exact hl'.unique hl'.choose_spec.1 hcomp }

theorem classFuncChar_deligneConjClassEquiv
    (hcommC : ∀ x y : SplitK0.{w} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{w} D, x * y = y * x)
    (q : ConjClassIndex k C × ConjClassIndex k D)
    (S : SimpleClasses C) (T : SimpleClasses D) :
    classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD)
        (deligneConjClassEquiv k hcommC hcommD q)
        (irredChar k (deligneSimpleClassesEquiv k (S, T))) =
      classFuncChar k C hcommC q.1 (irredChar k S) *
        classFuncChar k D hcommD q.2 (irredChar k T) := by
  have hl := (existsUnique_conjClassIndex_of_algHom k (DeligneProd k C D)
    (comm_splitK0_deligneProd k hcommC hcommD)
    ((Pi.evalAlgHom k (fun _ ↦ k) q).comp
      (cfDeligneAlgEquivPi k hcommC hcommD).toAlgHom)).choose_spec.1
  have hf := DFunLike.congr_fun hl (irredChar k (deligneSimpleClassesEquiv k (S, T)))
  change _ = (classFuncChar k (DeligneProd k C D) (comm_splitK0_deligneProd k hcommC hcommD)
    (deligneConjClassEquiv k hcommC hcommD q))
      (irredChar k (deligneSimpleClassesEquiv k (S, T))) at hf
  rw [← hf]
  change (cfDeligneAlgEquivPi k hcommC hcommD
    (irredChar k (deligneSimpleClassesEquiv k (S, T)))) q = _
  exact cfDeligneAlgEquivPi_irredChar k hcommC hcommD S T q

end DeligneCenter

end DeligneConjClass

section DeligneConjClassDim

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{0} C] [Fintype (SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [PivotalCategory D]
  [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional ℂ (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{0} D] [Fintype (SimpleClasses D)]

/-- Frobenius–Perron dimensions of conjugacy classes multiply under `deligneConjClassEquiv`. -/
theorem frobeniusPerronDim_deligneConjClassEquiv
    (hcommC : ∀ x y : SplitK0.{0} C, x * y = y * x)
    (hcommD : ∀ x y : SplitK0.{0} D, x * y = y * x)
    [IsFiniteSemisimpleCategory (Center C)] [Finite (SimpleClasses (Center C))]
    [IsFiniteSemisimpleCategory (Center D)] [Finite (SimpleClasses (Center D))]
    (hposC : ∀ X : C, leftDim X = (frobeniusPerronDim.{0} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hposD : ∀ Y : D, leftDim Y = (frobeniusPerronDim.{0} ℂ Y : ℂ) • 𝟙 (𝟙_ D))
    (q : ConjClassIndex ℂ C × ConjClassIndex ℂ D) :
    let _ : TauCeti.IsPseudoUnitary.{0} C :=
      TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hposC X
    let _ : TauCeti.IsPseudoUnitary.{0} D :=
      TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun Y _ ↦ hposD Y
    let _ : TauCeti.IsPseudoUnitary.{0} (DeligneProd ℂ C D) :=
      (isPseudoUnitary_deligneProd_iff).mpr ⟨inferInstance, inferInstance⟩
    let hdimCD : TauCeti.globalDim (DeligneProd ℂ C D) ≠ 0 :=
      Center.globalDim_ne_zero_of_isPseudoUnitary
    let _ : IsFiniteSemisimpleCategory (Center (DeligneProd ℂ C D)) :=
      Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero ℂ hdimCD
    let _ : Finite (SimpleClasses (Center (DeligneProd ℂ C D))) :=
      Center.finite_simpleClasses_of_globalDim_ne_zero ℂ hdimCD
    frobeniusPerronDim.{0} ℂ
        (deligneConjClassEquiv ℂ hcommC hcommD q).1.repr.1 =
      frobeniusPerronDim.{0} ℂ q.1.1.repr.1 *
        frobeniusPerronDim.{0} ℂ q.2.1.repr.1 := by
  let _ : TauCeti.IsPseudoUnitary.{0} C :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun X _ ↦ hposC X
  let _ : TauCeti.IsPseudoUnitary.{0} D :=
    TauCeti.IsPseudoUnitary.of_leftDim_eq_frobeniusPerronDim fun Y _ ↦ hposD Y
  let _ : TauCeti.IsPseudoUnitary.{0} (DeligneProd ℂ C D) :=
    (isPseudoUnitary_deligneProd_iff).mpr ⟨inferInstance, inferInstance⟩
  have hdimCD : TauCeti.globalDim (DeligneProd ℂ C D) ≠ 0 :=
    Center.globalDim_ne_zero_of_isPseudoUnitary
  let _ : IsFiniteSemisimpleCategory (Center (DeligneProd ℂ C D)) :=
    Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero ℂ hdimCD
  let _ : Finite (SimpleClasses (Center (DeligneProd ℂ C D))) :=
    Center.finite_simpleClasses_of_globalDim_ne_zero ℂ hdimCD
  dsimp only
  have hposCD := leftDim_deligneProd_eq_frobeniusPerronDim hposC hposD
  have h1 := frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq hcommC hposC q.1
  have h2 := frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq hcommD hposD q.2
  have h12 := frobeniusPerronGlobalDim_div_conjClass_eq_sum_norm_sq
    (comm_splitK0_deligneProd ℂ hcommC hcommD) hposCD
    (deligneConjClassEquiv ℂ hcommC hcommD q)
  have hsum : ∑ U : SimpleClasses (DeligneProd ℂ C D),
        ‖classFuncChar ℂ (DeligneProd ℂ C D) (comm_splitK0_deligneProd ℂ hcommC hcommD)
          (deligneConjClassEquiv ℂ hcommC hcommD q) (irredChar ℂ U)‖ ^ 2 =
      (∑ S : SimpleClasses C, ‖classFuncChar ℂ C hcommC q.1 (irredChar ℂ S)‖ ^ 2) *
        (∑ T : SimpleClasses D, ‖classFuncChar ℂ D hcommD q.2 (irredChar ℂ T)‖ ^ 2) := by
    rw [← Equiv.sum_comp (deligneSimpleClassesEquiv ℂ (C := C) (D := D)), Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [classFuncChar_deligneConjClassEquiv ℂ hcommC hcommD q S T, norm_mul, mul_pow]
  have hdiv : frobeniusPerronGlobalDim.{0} ℂ (DeligneProd ℂ C D) /
        frobeniusPerronDim.{0} ℂ (deligneConjClassEquiv ℂ hcommC hcommD q).1.repr.1 =
      (frobeniusPerronGlobalDim.{0} ℂ C / frobeniusPerronDim.{0} ℂ q.1.1.repr.1) *
        (frobeniusPerronGlobalDim.{0} ℂ D / frobeniusPerronDim.{0} ℂ q.2.1.repr.1) := by
    rw [h12, hsum, h1, h2]
  rw [frobeniusPerronGlobalDim_deligneProd, div_mul_div_comm] at hdiv
  have hgdC : (frobeniusPerronGlobalDim.{0} ℂ C) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  have hgdD : (frobeniusPerronGlobalDim.{0} ℂ D) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (one_le_frobeniusPerronGlobalDim ℂ)).ne'
  have hgd : frobeniusPerronGlobalDim.{0} ℂ C * frobeniusPerronGlobalDim.{0} ℂ D ≠ 0 :=
    mul_ne_zero hgdC hgdD
  have hmul := congrArg (· / (frobeniusPerronGlobalDim.{0} ℂ C * frobeniusPerronGlobalDim.{0} ℂ D))
    hdiv
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm (frobeniusPerronGlobalDim.{0} ℂ C * frobeniusPerronGlobalDim.{0} ℂ D),
    mul_inv_cancel_right₀ hgd,
    mul_comm (frobeniusPerronGlobalDim.{0} ℂ C * frobeniusPerronGlobalDim.{0} ℂ D),
    mul_inv_cancel_right₀ hgd] at hmul
  exact inv_injective hmul

end DeligneConjClassDim

end CategoryTheory
