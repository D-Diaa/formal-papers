module

public import PaperLib.RingTheory.Noncommutative.UniversalDifferential.Reduced.Basic
public import PaperLib.RingTheory.NoncommutativeGeometry.KaroubiOneForms

/-!
# Low-Degree Structure, Kähler Bridge, and Separation for Reduced Universal Forms

This module establishes the low-degree structure of the reduced universal differential envelope
`ReducedUniversalForms k A` (`Ω̄•(A)`) in degrees zero and one, compares degree-one reduced forms
with symmetric Kähler differentials when `A` is commutative, and constructs polynomial separation
witnesses in every characteristic:

- **Degree-zero identification**: a square-zero DG algebra model on `A ⊕ Ω¹_{A/k}` yields the
  unital retraction `fstAlgHom`, proving injectivity of `ι k A`,
  `zeroAlgEquiv : A ≃ₐ[k] ↥(grading k A 0)`, and `grading_zero_inf_unitNormalizationIdeal`.
- **Degree-one bimodule identification**: on the diamond-free `k`-central `A`-bimodule carrier
  `OneForms k A`, `derivationOne` induces the canonical bimodule isomorphisms `oneEnvelopingEquiv`
  and `oneLinearEquiv : OneForms k A ≃ₗ[k] RelativeOneForms k A`, uniquely characterized by
  `eq_oneLinearEquiv_of_derivationOne`.
- **Commutative Kähler bridge and polynomial separation**: for commutative `A`, `toKaehler`
  (`toKaehlerLinear`) projects surjectively onto `Ω[A⁄k]` with kernel
  `bimoduleCommutator k A (OneForms k A)` (`ker_toKaehler`); over any nontrivial commutative ring
  `k`, `polynomial_X_mul_differential_X_ne` and `bimoduleCommutator_oneForms_polynomial_ne_bot`
  strictly separate `Ω̄¹(k[X])` from `Ω[Polynomial k⁄k]`.

## Main declarations

- `TauCeti.ReducedUniversalForms.fstAlgHom`, `TauCeti.ReducedUniversalForms.fstAlgHom_ι`,
  `TauCeti.ReducedUniversalForms.fstAlgHom_eq_zero_of_mem_grading`,
  `TauCeti.ReducedUniversalForms.fstAlgHom_comp_ι`, `TauCeti.ReducedUniversalForms.ι_injective`,
  `TauCeti.ReducedUniversalForms.instNontrivial`,
  `TauCeti.ReducedUniversalForms.ι_fstAlgHom_of_mem_zero`,
  `TauCeti.ReducedUniversalForms.range_ι_eq_grading_zero`,
  `TauCeti.ReducedUniversalForms.zeroAlgEquiv`,
  `TauCeti.ReducedUniversalForms.coe_zeroAlgEquiv_apply`,
  `TauCeti.ReducedUniversalForms.zeroAlgEquiv_symm_apply`,
  `TauCeti.ReducedUniversalForms.grading_zero_inf_unitNormalizationIdeal`: degree-zero retraction,
  algebra isomorphism `A ≃ₐ[k] ↥(grading k A 0)`, and degree-zero intersection with the
  unit-normalization ideal.
- `TauCeti.ReducedUniversalForms.OneForms`, `TauCeti.ReducedUniversalForms.OneForms.of`,
  `TauCeti.ReducedUniversalForms.OneForms.ext`,
  `TauCeti.ReducedUniversalForms.OneForms.coe_symm_smul_left`,
  `TauCeti.ReducedUniversalForms.OneForms.coe_symm_smul_right`,
  `TauCeti.ReducedUniversalForms.derivationOne`,
  `TauCeti.ReducedUniversalForms.coe_symm_derivationOne_apply`,
  `TauCeti.ReducedUniversalForms.span_left_range_derivationOne`,
  `TauCeti.ReducedUniversalForms.oneEnvelopingEquiv`,
  `TauCeti.ReducedUniversalForms.oneEnvelopingEquiv_symm_apply`,
  `TauCeti.ReducedUniversalForms.oneLinearEquiv`,
  `TauCeti.ReducedUniversalForms.eq_oneLinearEquiv_of_derivationOne`: degree-one bimodule carrier,
  universal derivation, and unique bimodule isomorphism with `RelativeOneForms k A`.
- `TauCeti.ReducedUniversalForms.toKaehler`, `TauCeti.ReducedUniversalForms.toKaehler_def`,
  `TauCeti.ReducedUniversalForms.toKaehler_derivationOne`,
  `TauCeti.ReducedUniversalForms.toKaehler_smul_left`,
  `TauCeti.ReducedUniversalForms.toKaehler_smul_right`,
  `TauCeti.ReducedUniversalForms.toKaehlerLinear`,
  `TauCeti.ReducedUniversalForms.toKaehlerLinear_apply`,
  `TauCeti.ReducedUniversalForms.toKaehler_surjective`,
  `TauCeti.ReducedUniversalForms.toKaehlerLinear_surjective`,
  `TauCeti.ReducedUniversalForms.ker_toKaehler`: surjective Kähler comparison map and commutator
  kernel for commutative `A`.
- `TauCeti.ReducedUniversalForms.polynomial_X_mul_differential_X_ne`,
  `TauCeti.ReducedUniversalForms.derivationOne_polynomial_X_ne_zero`,
  `TauCeti.ReducedUniversalForms.nontrivial_oneForms_polynomial`,
  `TauCeti.ReducedUniversalForms.bimoduleCommutator_oneForms_polynomial_ne_bot`: nontrivial
  characteristic-independent separation and nontriviality witnesses on `Polynomial k`.
-/

public section

open MulOpposite
open scoped DirectSum TensorProduct KaehlerDifferential

namespace TauCeti.ReducedUniversalForms

open scoped UniversalForms

universe u v

/-! ### Low-degree structure in degrees zero and one -/

section LowDegreeStructure

variable (k : Type u) (A : Type v) [CommRing k] [Ring A] [Algebra k A]

section SqZeroModel

private noncomputable def sqZeroPiece (p : ℤ) :
    Submodule k (TrivSqZeroExt A (RelativeOneForms k A)) :=
  if p = 0 then LinearMap.ker ((TrivSqZeroExt.sndHom A (RelativeOneForms k A)).restrictScalars k)
  else if p = 1 then LinearMap.ker (TrivSqZeroExt.fstHom k A (RelativeOneForms k A)).toLinearMap
  else ⊥

private lemma mem_sqZeroPiece_zero {z : TrivSqZeroExt A (RelativeOneForms k A)} :
    z ∈ sqZeroPiece k A 0 ↔ z.snd = 0 := by simp [sqZeroPiece]

private lemma mem_sqZeroPiece_one {z : TrivSqZeroExt A (RelativeOneForms k A)} :
    z ∈ sqZeroPiece k A 1 ↔ z.fst = 0 := by simp [sqZeroPiece]

private lemma eq_zero_of_mem_sqZeroPiece {p : ℤ} {z : TrivSqZeroExt A (RelativeOneForms k A)}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hz : z ∈ sqZeroPiece k A p) : z = 0 := by
  simpa [sqZeroPiece, hp0, hp1] using hz

private noncomputable def sqZeroProjZero :
    TrivSqZeroExt A (RelativeOneForms k A) →ₗ[k] ↥(sqZeroPiece k A 0) :=
  ((TrivSqZeroExt.inlAlgHom k A (RelativeOneForms k A)).toLinearMap.comp
    (TrivSqZeroExt.fstHom k A (RelativeOneForms k A)).toLinearMap).codRestrict _
    fun _ ↦ by rw [mem_sqZeroPiece_zero]; simp

private noncomputable def sqZeroProjOne :
    TrivSqZeroExt A (RelativeOneForms k A) →ₗ[k] ↥(sqZeroPiece k A 1) :=
  (((TrivSqZeroExt.inrHom A (RelativeOneForms k A)).restrictScalars k).comp
    ((TrivSqZeroExt.sndHom A (RelativeOneForms k A)).restrictScalars k)).codRestrict _
    fun _ ↦ by rw [mem_sqZeroPiece_one]; simp

@[instance_reducible]
private noncomputable def gradedAlgebraSqZeroPiece : GradedAlgebra (sqZeroPiece k A) := by
  let dec : TrivSqZeroExt A (RelativeOneForms k A) →ₗ[k] ⨁ p : ℤ, ↥(sqZeroPiece k A p) :=
    (DirectSum.lof k ℤ (fun p ↦ ↥(sqZeroPiece k A p)) 0).comp (sqZeroProjZero k A) +
      (DirectSum.lof k ℤ (fun p ↦ ↥(sqZeroPiece k A p)) 1).comp (sqZeroProjOne k A)
  refine { one_mem := by rw [mem_sqZeroPiece_zero]; simp
           mul_mem := fun i j a b ha hb ↦ ?_
           decompose' := dec
           left_inv := fun z ↦ by
             ext <;> simp [dec, sqZeroProjZero, sqZeroProjOne, DirectSum.lof_eq_of]
           right_inv := fun w ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
    · rw [zero_add, mem_sqZeroPiece_zero]
      simp [(mem_sqZeroPiece_zero k A).mp ha, (mem_sqZeroPiece_zero k A).mp hb]
    · rcases eq_or_ne j 1 with rfl | hj1
      · rw [zero_add, mem_sqZeroPiece_one]; simp [(mem_sqZeroPiece_one k A).mp hb]
      · rw [eq_zero_of_mem_sqZeroPiece k A hj0 hj1 hb, mul_zero]; exact zero_mem _
    · rcases eq_or_ne i 1 with rfl | hi1
      · rw [add_zero, mem_sqZeroPiece_one]; simp [(mem_sqZeroPiece_one k A).mp ha]
      · rw [eq_zero_of_mem_sqZeroPiece k A hi0 hi1 ha, zero_mul]; exact zero_mem _
    · rcases eq_or_ne i 1 with rfl | hi1
      · rcases eq_or_ne j 1 with rfl | hj1
        · rw [show a * b = 0 by
            ext <;> simp [(mem_sqZeroPiece_one k A).mp ha, (mem_sqZeroPiece_one k A).mp hb]]
          exact zero_mem _
        · rw [eq_zero_of_mem_sqZeroPiece k A hj0 hj1 hb, mul_zero]; exact zero_mem _
      · rw [eq_zero_of_mem_sqZeroPiece k A hi0 hi1 ha, zero_mul]; exact zero_mem _
  · induction w using DirectSum.induction_on with
    | zero => simp
    | add _ _ hx hy => simp [map_add, hx, hy]
    | of p x =>
      rcases eq_or_ne p 0 with rfl | hp0
      · have hx0 := (mem_sqZeroPiece_zero k A).mp x.2
        have hp0 : sqZeroProjZero k A x.1 = x := Subtype.ext (by ext <;> simp [sqZeroProjZero, hx0])
        have hp1 : sqZeroProjOne k A x.1 = 0 := Subtype.ext (by ext <;> simp [sqZeroProjOne, hx0])
        simp [dec, DirectSum.lof_eq_of, hp0, hp1]
      · rcases eq_or_ne p 1 with rfl | hp1
        · have hx1 := (mem_sqZeroPiece_one k A).mp x.2
          have hp0 : sqZeroProjZero k A x.1 = 0 :=
            Subtype.ext (by ext <;> simp [sqZeroProjZero, hx1])
          have hp1 : sqZeroProjOne k A x.1 = x :=
            Subtype.ext (by ext <;> simp [sqZeroProjOne, hx1])
          simp [dec, DirectSum.lof_eq_of, hp0, hp1]
        · have hx0 : x = 0 := Subtype.ext (eq_zero_of_mem_sqZeroPiece k A hp0 hp1 x.2)
          rw [hx0]; simp

private noncomputable def sqZeroDiff :
    TrivSqZeroExt A (RelativeOneForms k A) →ₗ[k] TrivSqZeroExt A (RelativeOneForms k A) :=
  ((TrivSqZeroExt.inrHom A (RelativeOneForms k A)).restrictScalars k).comp
    ((RelativeOneForms.derivation k A).toLinearMap.comp
      (TrivSqZeroExt.fstHom k A (RelativeOneForms k A)).toLinearMap)

private theorem isDGAlgebra_sqZero :
    let _ := gradedAlgebraSqZeroPiece k A
    IsDGAlgebra (R := k) (A := TrivSqZeroExt A (RelativeOneForms k A))
      (sqZeroPiece k A) (sqZeroDiff k A) := by
  let _ := gradedAlgebraSqZeroPiece k A
  refine ⟨fun {p a} ha ↦ ?_, fun _ ↦ by ext <;> simp [sqZeroDiff], fun {p a} ha b ↦ ?_⟩
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [zero_add, mem_sqZeroPiece_one]; simp [sqZeroDiff]
    · rcases eq_or_ne p 1 with rfl | hp1
      · rw [show sqZeroDiff k A a = 0 by ext <;> simp [sqZeroDiff, (mem_sqZeroPiece_one k A).mp ha]]
        exact zero_mem _
      · rw [eq_zero_of_mem_sqZeroPiece k A hp0 hp1 ha, map_zero]; exact zero_mem _
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [Int.negOnePow_zero, Units.smul_def, Units.val_one, one_zsmul]
      ext <;> simp [sqZeroDiff, add_comm]
    · rcases eq_or_ne p 1 with rfl | hp1
      · rw [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
        ext <;> simp [sqZeroDiff, (mem_sqZeroPiece_one k A).mp ha]
      · rw [eq_zero_of_mem_sqZeroPiece k A hp0 hp1 ha, zero_mul, map_zero, zero_mul, zero_add,
          zero_mul, Units.smul_def]; ext <;> simp

private noncomputable def toSqZeroDGAlgHom :
    let _ := gradedAlgebraSqZeroPiece k A
    DGAlgHom (isDGAlgebra k A) (isDGAlgebra_sqZero k A) :=
  let _ := gradedAlgebraSqZeroPiece k A
  liftDGAlgHom (isDGAlgebra_sqZero k A) (TrivSqZeroExt.inlAlgHom k A (RelativeOneForms k A))
    fun _ ↦ (mem_sqZeroPiece_zero k A).mpr (by simp)

private lemma toSqZeroDGAlgHom_ι (a : A) :
    let _ := gradedAlgebraSqZeroPiece k A
    toSqZeroDGAlgHom k A (ι k A a) = TrivSqZeroExt.inl a := by
  let _ := gradedAlgebraSqZeroPiece k A
  exact liftDGAlgHom_ι (isDGAlgebra_sqZero k A)
    (TrivSqZeroExt.inlAlgHom k A (RelativeOneForms k A)) _ a

private lemma toSqZeroDGAlgHom_differential_ι (a : A) :
    let _ := gradedAlgebraSqZeroPiece k A
    toSqZeroDGAlgHom k A (differential k A (ι k A a)) =
      TrivSqZeroExt.inr (RelativeOneForms.derivation k A a) := by
  let _ := gradedAlgebraSqZeroPiece k A
  rw [← (toSqZeroDGAlgHom k A).map_d, toSqZeroDGAlgHom_ι]; ext <;> simp [sqZeroDiff]

private theorem exists_fstAlgHom :
    ∃ φ : ReducedUniversalForms k A →ₐ[k] A,
      (∀ a : A, φ (ι k A a) = a) ∧
      (∀ {p : ℤ}, p ≠ 0 → ∀ {x : ReducedUniversalForms k A}, x ∈ grading k A p → φ x = 0) := by
  let _ := gradedAlgebraSqZeroPiece k A
  refine ⟨(TrivSqZeroExt.fstHom k A (RelativeOneForms k A)).comp
    (toSqZeroDGAlgHom k A).toGradedAlgHom.toAlgHom, fun a ↦ ?_, fun {p} hp {x} hx ↦ ?_⟩
  · change TrivSqZeroExt.fstHom k A (RelativeOneForms k A) (toSqZeroDGAlgHom k A (ι k A a)) = a
    rw [toSqZeroDGAlgHom_ι, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl]
  · have hmem : toSqZeroDGAlgHom k A x ∈ sqZeroPiece k A p :=
      GradedFunLike.map_mem (toSqZeroDGAlgHom k A) hx
    change TrivSqZeroExt.fstHom k A (RelativeOneForms k A) (toSqZeroDGAlgHom k A x) = 0
    rcases eq_or_ne p 1 with rfl | hp1
    · rw [TrivSqZeroExt.fstHom_apply]
      exact (mem_sqZeroPiece_one k A).mp hmem
    · rw [eq_zero_of_mem_sqZeroPiece k A hp hp1 hmem, map_zero]

end SqZeroModel

/-- The canonical degree-zero augmentation `ReducedUniversalForms k A →ₐ[k] A`, splitting the
degree-zero inclusion `ReducedUniversalForms.ι k A` and vanishing on every nonzero homogeneous
component `grading k A p` (`p ≠ 0`). -/
noncomputable def fstAlgHom : ReducedUniversalForms k A →ₐ[k] A := (exists_fstAlgHom k A).choose

/-- `fstAlgHom k A` is a left inverse to the canonical inclusion `ι k A`. -/
@[simp, grind =] theorem fstAlgHom_ι (a : A) : fstAlgHom k A (ι k A a) = a :=
  (exists_fstAlgHom k A).choose_spec.1 a

/-- `fstAlgHom k A` vanishes on every nonzero homogeneous component `grading k A p` (`p ≠ 0`). -/
theorem fstAlgHom_eq_zero_of_mem_grading {p : ℤ} (hp : p ≠ 0) {x : ReducedUniversalForms k A}
    (hx : x ∈ grading k A p) : fstAlgHom k A x = 0 :=
  (exists_fstAlgHom k A).choose_spec.2 hp hx

/-- Composing `fstAlgHom k A` with `ι k A` yields `AlgHom.id k A`. -/
@[simp] theorem fstAlgHom_comp_ι : (fstAlgHom k A).comp (ι k A) = AlgHom.id k A :=
  AlgHom.ext (fstAlgHom_ι k A)

/-- The canonical unital inclusion `ReducedUniversalForms.ι k A` is injective. -/
theorem ι_injective : Function.Injective (ι k A) :=
  Function.LeftInverse.injective (fstAlgHom_ι k A)

/-- Whenever `A` is nontrivial, `ReducedUniversalForms k A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (ReducedUniversalForms k A) :=
  (ι_injective k A).nontrivial

/-- Every element in degree zero of `ReducedUniversalForms k A` equals `ι k A (fstAlgHom k A x)`. -/
theorem ι_fstAlgHom_of_mem_zero {x : ReducedUniversalForms k A} (hx : x ∈ grading k A 0) :
    ι k A (fstAlgHom k A x) = x := by
  obtain ⟨ξ, hξ, rfl⟩ := (mem_grading_iff k A).mp hx
  obtain ⟨ω, rfl⟩ := UniversalForms.mem_grading_zero_iff.mp hξ
  rw [mkDGAlgHom_of_zero, fstAlgHom_ι]

/-- The subalgebra range `(ι k A).range` coincides as a `k`-submodule with `grading k A 0`. -/
theorem range_ι_eq_grading_zero : (ι k A).range.toSubmodule = grading k A 0 := by
  ext x
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ ι_mem_grading_zero k A a,
    fun hx ↦ ⟨fstAlgHom k A x, ι_fstAlgHom_of_mem_zero k A hx⟩⟩

/-- **Degree-Zero Algebra Identification**: `ReducedUniversalForms.ι k A` restricts to a canonical
`k`-algebra isomorphism `A ≃ₐ[k] ↥(grading k A 0)`. -/
noncomputable def zeroAlgEquiv : A ≃ₐ[k] ↥(grading k A 0) where
  toFun a := ⟨ι k A a, ι_mem_grading_zero k A a⟩
  invFun x := fstAlgHom k A x.1
  left_inv a := fstAlgHom_ι k A a
  right_inv x := Subtype.ext (ι_fstAlgHom_of_mem_zero k A x.2)
  map_mul' a b := Subtype.ext (map_mul (ι k A) a b)
  map_add' a b := Subtype.ext (map_add (ι k A) a b)
  commutes' r := Subtype.ext ((ι k A).commutes r)

/-- Underlying reduced universal form of `zeroAlgEquiv k A a` is `ι k A a`. -/
@[simp, grind =] theorem coe_zeroAlgEquiv_apply (a : A) :
    (zeroAlgEquiv k A a : ReducedUniversalForms k A) = ι k A a := (rfl)

/-- The inverse of `zeroAlgEquiv k A` evaluates on `x : ↥(grading k A 0)` as
`fstAlgHom k A x.1`. -/
@[simp, grind =] theorem zeroAlgEquiv_symm_apply (x : ↥(grading k A 0)) :
    (zeroAlgEquiv k A).symm x = fstAlgHom k A x.1 := (rfl)

/-- In degree zero, the intersection of `UniversalForms.grading k A 0` with
`UniversalForms.unitNormalizationIdeal k A` equals `k ∙ UniversalForms.unitDefect k A`. -/
theorem grading_zero_inf_unitNormalizationIdeal :
    UniversalForms.grading k A 0 ⊓
        (UniversalForms.unitNormalizationIdeal k A).asIdeal.restrictScalars k =
      Submodule.span k {UniversalForms.unitDefect k A} := by
  ext ξ
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, TwoSidedIdeal.mem_asIdeal,
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨hξ0, hξJ⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨ω, rfl⟩ := UniversalForms.mem_grading_zero_iff.mp hξ0
    have hmk : mkDGAlgHom k A (DirectSum.of _ 0 ω) = 0 := (mkDGAlgHom_eq_zero_iff k A).mpr hξJ
    rw [mkDGAlgHom_of_zero, ← map_zero (ι k A)] at hmk
    have hsnd := eq_neg_of_add_eq_zero_right (ι_injective k A hmk)
    refine ⟨(UniversalForms.zeroEquiv k A ω).fst, ?_⟩
    rw [UniversalForms.of_zero_eq_smul_one_add_ι ω, hsnd, map_neg, map_smul,
      UniversalForms.unitDefect_def, smul_sub, sub_eq_add_neg]
  · subst hr
    refine ⟨Submodule.smul_mem _ r (UniversalForms.unitDefect_mem_grading_zero k A), ?_⟩
    rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _
      (UniversalForms.unitDefect_mem_unitNormalizationIdeal k A)

/-- Diamond-free `k`-central `A`-bimodule carrier for the degree-one piece `↥(grading k A 1)` of
`ReducedUniversalForms k A`, with left `A`-action `a • ω = ι k A a * ω`, right `A`-action
`op b • ω = ω * ι k A b`, and `k`-module action restricted from `A` along `algebraMap k A` so that
`Module k (OneForms k k)` and `Module A (OneForms k A)` at `A = k` are definitionally equal. -/
@[expose] def OneForms : Type (max u v) := ↥(grading k A 1)

namespace OneForms

/-- Additive commutative group structure on `OneForms k A`. -/
noncomputable instance instAddCommGroup : AddCommGroup (OneForms k A) :=
  inferInstanceAs (AddCommGroup ↥(grading k A 1))

/-- Default zero element of `OneForms k A`. -/
noncomputable instance instInhabited : Inhabited (OneForms k A) := ⟨0⟩

/-- Nontriviality transported to `OneForms k A`. -/
instance instNontrivial [Nontrivial ↥(grading k A 1)] : Nontrivial (OneForms k A) :=
  inferInstanceAs (Nontrivial ↥(grading k A 1))

/-- Left `A`-module action on `OneForms k A` via `a • ω = ⟨ι k A a * ω.1, ...⟩`. -/
noncomputable instance instModuleLeft : Module A (OneForms k A) where
  smul a (ω : ↥(grading k A 1)) := (⟨ι k A a * ω.1,
    by simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_grading_zero k A a) ω.2⟩ :
    ↥(grading k A 1))
  one_smul (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ι k A 1 * ω.1 = ω.1; rw [map_one, one_mul]
  mul_smul a b (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ι k A (a * b) * ω.1 = ι k A a * (ι k A b * ω.1); rw [map_mul, mul_assoc]
  smul_zero a := Subtype.ext <| by change ι k A a * 0 = 0; rw [mul_zero]
  smul_add a (ω η : ↥(grading k A 1)) := Subtype.ext <| by
    change ι k A a * (ω.1 + η.1) = ι k A a * ω.1 + ι k A a * η.1; rw [mul_add]
  add_smul a b (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ι k A (a + b) * ω.1 = ι k A a * ω.1 + ι k A b * ω.1; rw [map_add, add_mul]
  zero_smul (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ι k A 0 * ω.1 = 0; rw [map_zero, zero_mul]

/-- Right `A`-module action on `OneForms k A` via `op b • ω = ⟨ω.1 * ι k A b, ...⟩`. -/
noncomputable instance instModuleRight : Module Aᵐᵒᵖ (OneForms k A) where
  smul b (ω : ↥(grading k A 1)) := (⟨ω.1 * ι k A b.unop,
    by simpa only [add_zero] using SetLike.mul_mem_graded ω.2 (ι_mem_grading_zero k A b.unop)⟩ :
    ↥(grading k A 1))
  one_smul (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ω.1 * ι k A 1 = ω.1; rw [map_one, mul_one]
  mul_smul b c (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ω.1 * ι k A (c.unop * b.unop) = (ω.1 * ι k A c.unop) * ι k A b.unop
    rw [map_mul, mul_assoc]
  smul_zero b := Subtype.ext <| by
    change (0 : ReducedUniversalForms k A) * ι k A b.unop = 0; rw [zero_mul]
  smul_add b (ω η : ↥(grading k A 1)) := Subtype.ext <| by
    change (ω.1 + η.1) * ι k A b.unop = ω.1 * ι k A b.unop + η.1 * ι k A b.unop; rw [add_mul]
  add_smul b c (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ω.1 * ι k A (b.unop + c.unop) = ω.1 * ι k A b.unop + ω.1 * ι k A c.unop
    rw [map_add, mul_add]
  zero_smul (ω : ↥(grading k A 1)) := Subtype.ext <| by
    change ω.1 * ι k A 0 = 0; rw [map_zero, mul_zero]

/-- Ground-ring `k`-module structure on `OneForms k A`, restricted from `Module A (OneForms k A)`
along `algebraMap k A` so `Module k (OneForms k k)` is definitionally `instModuleLeft k k`. -/
noncomputable instance instModuleGround : Module k (OneForms k A) :=
  Module.compHom (OneForms k A) (algebraMap k A)

/-- Canonical `k`-linear carrier identification `↥(grading k A 1) ≃ₗ[k] OneForms k A`. -/
noncomputable def of : ↥(grading k A 1) ≃ₗ[k] OneForms k A where
  toFun := (Equiv.refl ↥(grading k A 1) : ↥(grading k A 1) ≃ OneForms k A)
  invFun := (Equiv.refl ↥(grading k A 1) : ↥(grading k A 1) ≃ OneForms k A).symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r ω := Subtype.ext <| by
    change r • ω.1 = ι k A (algebraMap k A r) * ω.1
    rw [AlgHom.commutes, Algebra.smul_def]

/-- Two elements of `OneForms k A` are equal when their underlying forms in `↥(grading k A 1)`
agree. -/
@[ext] theorem ext {ω η : OneForms k A} (h : (of k A).symm ω = (of k A).symm η) : ω = η :=
  (of k A).symm.injective h

/-- Left `A`-action on `OneForms k A`, viewed inside `ReducedUniversalForms k A` via
`(of k A).symm`, is left multiplication by `ι k A a`. -/
@[simp, grind =] theorem coe_symm_smul_left (a : A) (ω : OneForms k A) :
    (((of k A).symm (a • ω) : ↥(grading k A 1)) : ReducedUniversalForms k A) =
      ι k A a * ((of k A).symm ω).1 := (rfl)

/-- Right `A`-action on `OneForms k A`, viewed inside `ReducedUniversalForms k A` via
`(of k A).symm`, is right multiplication by `ι k A b.unop`. -/
@[simp, grind =] theorem coe_symm_smul_right (b : Aᵐᵒᵖ) (ω : OneForms k A) :
    (((of k A).symm (b • ω) : ↥(grading k A 1)) : ReducedUniversalForms k A) =
      ((of k A).symm ω).1 * ι k A b.unop := (rfl)

/-- Scalar tower compatibility `IsScalarTower k A (OneForms k A)`. -/
instance instIsScalarTowerLeft : IsScalarTower k A (OneForms k A) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Left and right `A`-actions on `OneForms k A` commute. -/
instance instSMulCommClass : SMulCommClass A Aᵐᵒᵖ (OneForms k A) where
  smul_comm a b ω := ext k A <| Subtype.ext <| by
    rw [coe_symm_smul_left, coe_symm_smul_right, coe_symm_smul_right, coe_symm_smul_left,
      mul_assoc]

/-- Scalar tower compatibility `IsScalarTower k Aᵐᵒᵖ (OneForms k A)`. -/
instance instIsScalarTowerRight : IsScalarTower k Aᵐᵒᵖ (OneForms k A) where
  smul_assoc r b ω := ext k A <| Subtype.ext <| by
    rw [coe_symm_smul_right, LinearEquiv.map_smul, SetLike.val_smul, coe_symm_smul_right,
      unop_smul, map_smul, mul_smul_comm]

end OneForms

/-- The canonical bimodule derivation `A → OneForms k A` sending `a` to
`OneForms.of k A ⟨differential k A (ι k A a), differential_ι_mem_grading_one k A a⟩`. -/
noncomputable def derivationOne : BimoduleDerivation k A (OneForms k A) where
  toLinearMap := (OneForms.of k A).toLinearMap.comp
    (((differential k A).comp (ι k A).toLinearMap).codRestrict (grading k A 1)
      (differential_ι_mem_grading_one k A))
  map_one_eq_zero' := OneForms.ext k A <| Subtype.ext (differential_ι_one k A)
  leibniz' a b := OneForms.ext k A <| Subtype.ext <| by
    rw [map_add, Submodule.coe_add, OneForms.coe_symm_smul_left, OneForms.coe_symm_smul_right,
      unop_op]
    change differential k A (ι k A (a * b)) =
      ι k A a * differential k A (ι k A b) + differential k A (ι k A a) * ι k A b
    rw [differential_ι_mul, add_comm]

/-- Underlying reduced universal form of `derivationOne k A a` is `differential k A (ι k A a)`. -/
@[simp, grind =] theorem coe_symm_derivationOne_apply (a : A) :
    (((OneForms.of k A).symm (derivationOne k A a) : ↥(grading k A 1)) :
      ReducedUniversalForms k A) = differential k A (ι k A a) := by
  change (LinearEquiv.symm (OneForms.of k A) (OneForms.of k A ⟨differential k A (ι k A a), _⟩)).1 =
    differential k A (ι k A a)
  rw [LinearEquiv.symm_apply_apply]

/-- `OneForms k A` is spanned as a left `A`-module by `Set.range (derivationOne k A)`. -/
theorem span_left_range_derivationOne :
    Submodule.span A (Set.range (derivationOne k A)) = ⊤ := by
  let proj1 : UniversalForms k A 1 →ₗ[k] OneForms k A :=
    (OneForms.of k A).toLinearMap.comp
      (((mkDGAlgHom k A).toGradedAlgHom.toAlgHom.toLinearMap.comp
        (DirectSum.lof k ℕ (UniversalForms k A) 1)).codRestrict (grading k A 1)
        fun η ↦ mkDGAlgHom_mem_grading k A (UniversalForms.of_mem_grading η))
  have hproj : ∀ η : UniversalForms k A 1,
      proj1 η ∈ Submodule.span A (Set.range (derivationOne k A)) := fun η ↦ by
    induction η using UniversalForms.induction_snoc k A with
    | hsnoc ω₀ b =>
      have hrewrite : proj1 (UniversalForms.snoc k A 0 ω₀ b) =
          ((UniversalForms.zeroEquiv k A ω₀).fst • (1 : A) +
            (UniversalForms.zeroEquiv k A ω₀).snd) • derivationOne k A b :=
        OneForms.ext k A <| Subtype.ext <| by
          rw [OneForms.coe_symm_smul_left, coe_symm_derivationOne_apply]
          have hlhs : ((OneForms.of k A).symm (proj1 (UniversalForms.snoc k A 0 ω₀ b))).1 =
              mkDGAlgHom k A (DirectSum.of _ 1 (UniversalForms.snoc k A 0 ω₀ b)) := by
            simp only [proj1, LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.symm_apply_apply]
            rfl
          rw [hlhs, UniversalForms.of_snoc, map_mul, mkDGAlgHom_of_zero,
            ← differential_mkDGAlgHom, mkDGAlgHom_ι]
      rw [hrewrite]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    | hadd _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  rw [eq_top_iff]; intro y _
  obtain ⟨⟨x, hx⟩, rfl⟩ := (OneForms.of k A).surjective y
  obtain ⟨ξ, hξ, rfl⟩ := (mem_grading_iff k A).mp hx
  obtain ⟨ω, rfl⟩ := UniversalForms.mem_grading_one_iff.mp hξ
  exact hproj ω

section DegreeOneHelpers

private noncomputable def toRelativeOneFormsLinear :
    OneForms k A →ₗ[k] RelativeOneForms k A :=
  let _ := gradedAlgebraSqZeroPiece k A
  ((((TrivSqZeroExt.sndHom A (RelativeOneForms k A)).restrictScalars k).comp
    (toSqZeroDGAlgHom k A).toGradedAlgHom.toAlgHom.toLinearMap).comp (grading k A 1).subtype).comp
    (OneForms.of k A).symm.toLinearMap

private lemma toRelativeOneFormsLinear_derivationOne (a : A) :
    toRelativeOneFormsLinear k A (derivationOne k A a) = RelativeOneForms.derivation k A a := by
  let _ := gradedAlgebraSqZeroPiece k A
  change TrivSqZeroExt.snd (toSqZeroDGAlgHom k A
    (((OneForms.of k A).symm (derivationOne k A a)).1)) = _
  rw [coe_symm_derivationOne_apply, toSqZeroDGAlgHom_differential_ι, TrivSqZeroExt.snd_inr]

private lemma fst_toSqZeroDGAlgHom_oneForms (ω : OneForms k A) :
    let _ := gradedAlgebraSqZeroPiece k A
    (toSqZeroDGAlgHom k A ((OneForms.of k A).symm ω).1).fst = 0 :=
  let _ := gradedAlgebraSqZeroPiece k A
  (mem_sqZeroPiece_one k A).mp
    (GradedFunLike.map_mem (toSqZeroDGAlgHom k A) ((OneForms.of k A).symm ω).2)

private lemma toRelativeOneFormsLinear_smul_left (a : A) (ω : OneForms k A) :
    toRelativeOneFormsLinear k A (a • ω) = a • toRelativeOneFormsLinear k A ω := by
  let _ := gradedAlgebraSqZeroPiece k A
  change (toSqZeroDGAlgHom k A (ι k A a * ((OneForms.of k A).symm ω).1)).snd =
    a • (toSqZeroDGAlgHom k A ((OneForms.of k A).symm ω).1).snd
  rw [map_mul, toSqZeroDGAlgHom_ι, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, fst_toSqZeroDGAlgHom_oneForms, op_zero, zero_smul, add_zero]

private lemma toRelativeOneFormsLinear_smul_right (b : Aᵐᵒᵖ) (ω : OneForms k A) :
    toRelativeOneFormsLinear k A (b • ω) = b • toRelativeOneFormsLinear k A ω := by
  let _ := gradedAlgebraSqZeroPiece k A
  change (toSqZeroDGAlgHom k A (((OneForms.of k A).symm ω).1 * ι k A b.unop)).snd =
    b • (toSqZeroDGAlgHom k A ((OneForms.of k A).symm ω).1).snd
  rw [map_mul, toSqZeroDGAlgHom_ι, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, fst_toSqZeroDGAlgHom_oneForms, zero_smul, zero_add, op_unop]

private noncomputable def toRelativeOneFormsEnveloping :
    BimoduleEnveloping k A (OneForms k A) →ₗ[A ⊗[k] Aᵐᵒᵖ] RelativeOneForms k A where
  toFun x := toRelativeOneFormsLinear k A ((BimoduleEnveloping.of k A (OneForms k A)).symm x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' z x := by
    rw [RingHom.id_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [BimoduleEnveloping.symm_smul_tmul, toRelativeOneFormsLinear_smul_left,
        toRelativeOneFormsLinear_smul_right]
      exact Subtype.ext <| by
        rw [RelativeOneForms.coe_smul_left, RelativeOneForms.coe_smul_right, ← mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Submodule.coe_smul_of_tower]
        rfl
    | add _ _ hu hv => rw [add_smul, map_add, map_add, hu, hv, add_smul]

variable {k A} in
private lemma oneForms_linearMap_ext {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
    {f g : OneForms k A →ₗ[k] M}
    (hf : ∀ (a : A) (ω : OneForms k A), f (a • ω) = a • f ω)
    (hg : ∀ (a : A) (ω : OneForms k A), g (a • ω) = a • g ω)
    (hder : ∀ a : A, f (derivationOne k A a) = g (derivationOne k A a)) : f = g := by
  ext ω : 1
  have hω : ω ∈ Submodule.span A (Set.range (derivationOne k A)) := by
    rw [span_left_range_derivationOne]; trivial
  refine Submodule.span_induction (p := fun y _ ↦ f y = g y)
    (fun y hy ↦ by obtain ⟨a, rfl⟩ := hy; exact hder a) (by rw [map_zero, map_zero])
    (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun a _ _ hx ↦ by rw [hf, hg, hx]) hω

private theorem exists_toRelativeOneFormsEnveloping :
    ∃ G : BimoduleEnveloping k A (OneForms k A) →ₗ[A ⊗[k] Aᵐᵒᵖ] RelativeOneForms k A,
      G.comp ((RelativeOneForms.bimoduleLiftEquiv k A (OneForms k A)).symm (derivationOne k A)) =
        LinearMap.id ∧
      ((RelativeOneForms.bimoduleLiftEquiv k A (OneForms k A)).symm (derivationOne k A)).comp G =
        LinearMap.id := by
  let eB := BimoduleEnveloping.of k A (OneForms k A)
  let F := (RelativeOneForms.bimoduleLiftEquiv k A (OneForms k A)).symm (derivationOne k A)
  refine ⟨toRelativeOneFormsEnveloping k A, ?_, LinearMap.ext fun x ↦ ?_⟩
  · ext a : 1; rw [LinearMap.comp_apply, LinearMap.id_apply]
    change toRelativeOneFormsLinear k A (eB.symm (F (RelativeOneForms.derivation k A a))) = _
    dsimp only [eB, F]
    rw [RelativeOneForms.bimoduleLiftEquiv_symm_derivation, LinearEquiv.symm_apply_apply,
      toRelativeOneFormsLinear_derivationOne]
  · have hcomp : eB.symm.toLinearMap.comp ((F.restrictScalars k).comp
        (toRelativeOneFormsLinear k A)) = LinearMap.id := oneForms_linearMap_ext
      (fun a ω ↦ by
        have ha : a • toRelativeOneFormsLinear k A ω =
            (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • toRelativeOneFormsLinear k A ω :=
          Subtype.ext (RelativeOneForms.coe_smul_left k A a _)
        dsimp only [eB, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.restrictScalars_apply]
        rw [toRelativeOneFormsLinear_smul_left, ha, LinearMap.map_smul,
          BimoduleEnveloping.symm_smul_tmul, one_smul])
      (fun _ _ ↦ rfl) fun a ↦ by
        dsimp only [eB, F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.restrictScalars_apply, LinearMap.id_apply]
        rw [toRelativeOneFormsLinear_derivationOne,
          RelativeOneForms.bimoduleLiftEquiv_symm_derivation, LinearEquiv.symm_apply_apply]
    exact eB.symm.injective (LinearMap.congr_fun hcomp (eB.symm x))

end DegreeOneHelpers

/-- **Degree-One Enveloping Bimodule Isomorphism**: canonical `(A ⊗[k] Aᵐᵒᵖ)`-linear isomorphism
`BimoduleEnveloping k A (OneForms k A) ≃ₗ[A ⊗[k] Aᵐᵒᵖ] RelativeOneForms k A`. -/
noncomputable def oneEnvelopingEquiv :
    BimoduleEnveloping k A (OneForms k A) ≃ₗ[A ⊗[k] Aᵐᵒᵖ] RelativeOneForms k A :=
  LinearEquiv.ofLinearMap (exists_toRelativeOneFormsEnveloping k A).choose
    ((RelativeOneForms.bimoduleLiftEquiv k A (OneForms k A)).symm (derivationOne k A))
    (exists_toRelativeOneFormsEnveloping k A).choose_spec.1
    (exists_toRelativeOneFormsEnveloping k A).choose_spec.2

/-- The inverse of `oneEnvelopingEquiv k A` is the enveloping bimodule lift of
`derivationOne k A`. -/
@[simp, grind =] theorem oneEnvelopingEquiv_symm_apply (η : RelativeOneForms k A) :
    (oneEnvelopingEquiv k A).symm η =
      (RelativeOneForms.bimoduleLiftEquiv k A (OneForms k A)).symm (derivationOne k A) η := (rfl)

/-- **Degree-One Bimodule Isomorphism**: canonical `k`-linear isomorphism
`OneForms k A ≃ₗ[k] RelativeOneForms k A` intertwining the left and right `A`-actions and
sending `derivationOne k A a` to `RelativeOneForms.derivation k A a`. -/
noncomputable def oneLinearEquiv : OneForms k A ≃ₗ[k] RelativeOneForms k A :=
  (BimoduleEnveloping.of k A (OneForms k A)).trans ((oneEnvelopingEquiv k A).restrictScalars k)

/-- `(oneLinearEquiv k A).symm` sends `RelativeOneForms.derivation k A a` to
`derivationOne k A a`. -/
@[simp, grind =] theorem oneLinearEquiv_symm_derivation (a : A) :
    (oneLinearEquiv k A).symm (RelativeOneForms.derivation k A a) = derivationOne k A a := by
  change (BimoduleEnveloping.of k A (OneForms k A)).symm
    ((oneEnvelopingEquiv k A).symm (RelativeOneForms.derivation k A a)) = derivationOne k A a
  rw [oneEnvelopingEquiv_symm_apply, RelativeOneForms.bimoduleLiftEquiv_symm_derivation,
    LinearEquiv.symm_apply_apply]

/-- `oneLinearEquiv k A` sends `derivationOne k A a` to `RelativeOneForms.derivation k A a`. -/
@[simp, grind =] theorem oneLinearEquiv_derivationOne (a : A) :
    oneLinearEquiv k A (derivationOne k A a) = RelativeOneForms.derivation k A a := by
  apply (oneLinearEquiv k A).symm.injective
  rw [LinearEquiv.symm_apply_apply, oneLinearEquiv_symm_derivation]

/-- `(oneLinearEquiv k A).symm` preserves the left `A`-action. -/
@[simp, grind =] theorem oneLinearEquiv_symm_smul_left (a : A) (η : RelativeOneForms k A) :
    (oneLinearEquiv k A).symm (a • η) = a • (oneLinearEquiv k A).symm η := by
  have ha : a • η = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • η := Subtype.ext (RelativeOneForms.coe_smul_left k A a η)
  change (BimoduleEnveloping.of k A (OneForms k A)).symm
    ((oneEnvelopingEquiv k A).symm (a • η)) =
    a • (BimoduleEnveloping.of k A (OneForms k A)).symm ((oneEnvelopingEquiv k A).symm η)
  rw [ha, LinearEquiv.map_smul, BimoduleEnveloping.symm_smul_tmul, one_smul]

/-- `(oneLinearEquiv k A).symm` preserves the right `A`-action. -/
@[simp, grind =] theorem oneLinearEquiv_symm_smul_right (b : Aᵐᵒᵖ) (η : RelativeOneForms k A) :
    (oneLinearEquiv k A).symm (b • η) = b • (oneLinearEquiv k A).symm η := by
  have hb : b • η = ((1 : A) ⊗ₜ[k] b) • η := Subtype.ext (RelativeOneForms.coe_smul_right k A b η)
  change (BimoduleEnveloping.of k A (OneForms k A)).symm
    ((oneEnvelopingEquiv k A).symm (b • η)) =
    b • (BimoduleEnveloping.of k A (OneForms k A)).symm ((oneEnvelopingEquiv k A).symm η)
  rw [hb, LinearEquiv.map_smul, BimoduleEnveloping.symm_smul_tmul, one_smul]

/-- `oneLinearEquiv k A` preserves the left `A`-action. -/
@[simp, grind =] theorem oneLinearEquiv_smul_left (a : A) (ω : OneForms k A) :
    oneLinearEquiv k A (a • ω) = a • oneLinearEquiv k A ω := by
  apply (oneLinearEquiv k A).symm.injective
  rw [LinearEquiv.symm_apply_apply, oneLinearEquiv_symm_smul_left, LinearEquiv.symm_apply_apply]

/-- `oneLinearEquiv k A` preserves the right `A`-action. -/
@[simp, grind =] theorem oneLinearEquiv_smul_right (b : Aᵐᵒᵖ) (ω : OneForms k A) :
    oneLinearEquiv k A (b • ω) = b • oneLinearEquiv k A ω := by
  apply (oneLinearEquiv k A).symm.injective
  rw [LinearEquiv.symm_apply_apply, oneLinearEquiv_symm_smul_right, LinearEquiv.symm_apply_apply]

variable {k A} in
/-- **Uniqueness of the Degree-One Bimodule Identification**: any `k`-linear map
`f : OneForms k A →ₗ[k] RelativeOneForms k A` intertwining left `A`-actions and sending
`derivationOne k A a` to `RelativeOneForms.derivation k A a` equals
`(oneLinearEquiv k A).toLinearMap`. -/
theorem eq_oneLinearEquiv_of_derivationOne
    {f : OneForms k A →ₗ[k] RelativeOneForms k A}
    (hleft : ∀ (a : A) (ω : OneForms k A), f (a • ω) = a • f ω)
    (hder : ∀ a : A, f (derivationOne k A a) = RelativeOneForms.derivation k A a) :
    f = (oneLinearEquiv k A).toLinearMap :=
  oneForms_linearMap_ext hleft (oneLinearEquiv_smul_left k A)
    fun a ↦ (hder a).trans (oneLinearEquiv_derivationOne k A a).symm

end LowDegreeStructure

/-! ### Commutative Kähler comparison and polynomial separation witnesses -/

section CommutativeKaehler

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- Canonical surjective `k`-linear projection `OneForms k A →ₗ[k] Ω[A⁄k]` from degree-one
reduced universal forms of a commutative `k`-algebra `A` onto its symmetric Kähler differentials. -/
noncomputable def toKaehler : OneForms k A →ₗ[k] Ω[A⁄k] :=
  ((karoubiOneFormsEquivKaehler k A).toLinearMap.restrictScalars k).comp
    ((KaroubiOneForms.mk k A).comp (oneLinearEquiv k A).toLinearMap)

/-- Definitional equality for `ReducedUniversalForms.toKaehler`. -/
theorem toKaehler_def :
    toKaehler k A = ((karoubiOneFormsEquivKaehler k A).toLinearMap.restrictScalars k).comp
      ((KaroubiOneForms.mk k A).comp (oneLinearEquiv k A).toLinearMap) := (rfl)

/-- `toKaehler k A` sends `derivationOne k A a` to the Kähler differential
`KaehlerDifferential.D k A a`. -/
@[simp, grind =] theorem toKaehler_derivationOne (a : A) :
    toKaehler k A (derivationOne k A a) = KaehlerDifferential.D k A a := by
  rw [toKaehler_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    oneLinearEquiv_derivationOne, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    karoubiOneFormsEquivKaehler_mk_derivation]

/-- `toKaehler k A` intertwines the left `A`-action on `OneForms k A` with scalar multiplication on
`Ω[A⁄k]`. -/
@[simp, grind =] theorem toKaehler_smul_left (a : A) (ω : OneForms k A) :
    toKaehler k A (a • ω) = a • toKaehler k A ω := by
  rw [toKaehler_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    oneLinearEquiv_smul_left, KaroubiOneForms.mk_smul, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_smul]; rfl

/-- `toKaehler k A` intertwines the right `A`-action on `OneForms k A` with scalar multiplication
on `Ω[A⁄k]`. -/
@[simp, grind =] theorem toKaehler_smul_right (a : A) (ω : OneForms k A) :
    toKaehler k A (op a • ω) = a • toKaehler k A ω := by
  rw [toKaehler_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    oneLinearEquiv_smul_right, KaroubiOneForms.mk_op_smul, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.map_smul]; rfl

/-- Left `A`-linear promotion `OneForms k A →ₗ[A] Ω[A⁄k]` of `toKaehler k A`. -/
noncomputable def toKaehlerLinear : OneForms k A →ₗ[A] Ω[A⁄k] where
  toFun := toKaehler k A
  map_add' := (toKaehler k A).map_add
  map_smul' a ω := by rw [RingHom.id_apply, toKaehler_smul_left]

/-- Pointwise evaluation of `toKaehlerLinear k A` agrees with `toKaehler k A`. -/
@[simp, grind =] theorem toKaehlerLinear_apply (ω : OneForms k A) :
    toKaehlerLinear k A ω = toKaehler k A ω := (rfl)

/-- `toKaehler k A` is surjective onto `Ω[A⁄k]`. -/
theorem toKaehler_surjective : Function.Surjective (toKaehler k A) :=
  (karoubiOneFormsEquivKaehler k A).surjective.comp
    ((KaroubiOneForms.mk_surjective k A).comp (oneLinearEquiv k A).surjective)

/-- `toKaehlerLinear k A` is surjective onto `Ω[A⁄k]`. -/
theorem toKaehlerLinear_surjective : Function.Surjective (toKaehlerLinear k A) :=
  toKaehler_surjective k A

omit [Algebra k A] in
private lemma map_mem_bimoduleCommutator {M N : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
    (f : M →ₗ[k] N) (hl : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hr : ∀ (b : Aᵐᵒᵖ) (m : M), f (b • m) = b • f m)
    {x : M} (hx : x ∈ bimoduleCommutator k A M) : f x ∈ bimoduleCommutator k A N :=
  (show bimoduleCommutator k A M ≤ (bimoduleCommutator k A N).comap f by
    rw [bimoduleCommutator_def, Submodule.span_le, Set.range_subset_iff]
    rintro ⟨a, m⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, hl, hr]
    exact smul_sub_op_smul_mem_bimoduleCommutator k A N a (f m)) hx

/-- **Kernel of the Kähler Projection**: the kernel of `toKaehler k A` is precisely the bimodule
commutator submodule `bimoduleCommutator k A (OneForms k A)`. -/
@[simp] theorem ker_toKaehler :
    LinearMap.ker (toKaehler k A) = bimoduleCommutator k A (OneForms k A) := by
  ext ω
  rw [LinearMap.mem_ker, toKaehler_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, KaroubiOneForms.ker_mk]
  refine ⟨fun h ↦ ?_, fun h ↦
    map_mem_bimoduleCommutator k A (oneLinearEquiv k A).toLinearMap
      (oneLinearEquiv_smul_left k A) (oneLinearEquiv_smul_right k A) h⟩
  have hsymm := map_mem_bimoduleCommutator k A (oneLinearEquiv k A).symm.toLinearMap
    (oneLinearEquiv_symm_smul_left k A) (oneLinearEquiv_symm_smul_right k A) h
  simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using hsymm

end CommutativeKaehler

section SeparationWitnesses

variable (k : Type u) [CommRing k]

/-- Over any nontrivial commutative ring `k`, the left and right `k[X]`-actions on
`ReducedUniversalForms k (Polynomial k)` do **not** commute in degree one:
`ι(X) * d̄(ι(X)) ≠ d̄(ι(X)) * ι(X)` in every characteristic, strictly separating `Ω̄¹(k[X])` from
symmetric Kähler differentials `Ω[Polynomial k⁄k]`. -/
theorem polynomial_X_mul_differential_X_ne [Nontrivial k] :
    ι k (Polynomial k) Polynomial.X *
        differential k (Polynomial k) (ι k (Polynomial k) Polynomial.X) ≠
      differential k (Polynomial k) (ι k (Polynomial k) Polynomial.X) *
        ι k (Polynomial k) Polynomial.X := fun h ↦ by
  let dX : OneForms k (Polynomial k) := derivationOne k (Polynomial k) Polynomial.X
  have hsub : (Polynomial.X : Polynomial k) • dX = op (Polynomial.X : Polynomial k) • dX :=
    OneForms.ext k (Polynomial k) <| Subtype.ext <| by
      rw [OneForms.coe_symm_smul_left, OneForms.coe_symm_smul_right, unop_op,
        coe_symm_derivationOne_apply]
      exact h
  have hrel := congrArg (fun ω : OneForms k (Polynomial k) ↦
    (oneLinearEquiv k (Polynomial k) ω).1) hsub
  rw [oneLinearEquiv_smul_left, oneLinearEquiv_smul_right, oneLinearEquiv_derivationOne,
    RelativeOneForms.coe_smul_left, RelativeOneForms.coe_smul_right,
    RelativeOneForms.coe_derivation_apply] at hrel
  let ev01 : Polynomial k ⊗[k] (Polynomial k)ᵐᵒᵖ →ₗ[k] k :=
    TensorProduct.lift (((LinearMap.mul k k).comp
      (Polynomial.aeval (0 : k)).toLinearMap).compl₂
      ((Polynomial.aeval (1 : k)).toLinearMap.comp (opLinearEquiv k).symm.toLinearMap))
  have hev := congrArg ev01 hrel
  have hev_lhs : ev01 ((Polynomial.X ⊗ₜ[k] (1 : (Polynomial k)ᵐᵒᵖ)) *
      ((1 : Polynomial k) ⊗ₜ[k] op Polynomial.X -
        Polynomial.X ⊗ₜ[k] (1 : (Polynomial k)ᵐᵒᵖ))) = 0 := by
    simp [ev01, mul_sub, Algebra.TensorProduct.tmul_mul_tmul]
  have hev_rhs : ev01 (((1 : Polynomial k) ⊗ₜ[k] op Polynomial.X) *
      ((1 : Polynomial k) ⊗ₜ[k] op Polynomial.X -
        Polynomial.X ⊗ₜ[k] (1 : (Polynomial k)ᵐᵒᵖ))) = 1 := by
    simp [ev01, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
  rw [hev_lhs, hev_rhs] at hev; exact zero_ne_one hev

/-- Over any nontrivial commutative ring `k`, the universal one-form
`derivationOne k (Polynomial k) Polynomial.X` is nonzero. -/
theorem derivationOne_polynomial_X_ne_zero [Nontrivial k] :
    derivationOne k (Polynomial k) Polynomial.X ≠ 0 := fun h ↦ by
  have hd : differential k (Polynomial k) (ι k (Polynomial k) Polynomial.X) = 0 := by
    rw [← coe_symm_derivationOne_apply, h, map_zero, ZeroMemClass.coe_zero]
  exact polynomial_X_mul_differential_X_ne k (by rw [hd, mul_zero, zero_mul])

/-- Over any nontrivial commutative ring `k`, `OneForms k (Polynomial k)` is nontrivial. -/
theorem nontrivial_oneForms_polynomial [Nontrivial k] :
    Nontrivial (OneForms k (Polynomial k)) :=
  ⟨⟨derivationOne k (Polynomial k) Polynomial.X, 0, derivationOne_polynomial_X_ne_zero k⟩⟩

/-- Over any nontrivial commutative ring `k`, `bimoduleCommutator k (Polynomial k)` of degree-one
reduced universal forms `OneForms k (Polynomial k)` is nontrivial (`≠ ⊥`). -/
theorem bimoduleCommutator_oneForms_polynomial_ne_bot [Nontrivial k] :
    bimoduleCommutator k (Polynomial k) (OneForms k (Polynomial k)) ≠ ⊥ := fun hbot ↦ by
  let dX : OneForms k (Polynomial k) := derivationOne k (Polynomial k) Polynomial.X
  have hmem : (Polynomial.X : Polynomial k) • dX - op (Polynomial.X : Polynomial k) • dX ∈
      bimoduleCommutator k (Polynomial k) (OneForms k (Polynomial k)) :=
    smul_sub_op_smul_mem_bimoduleCommutator k (Polynomial k) _ Polynomial.X dX
  rw [hbot, Submodule.mem_bot, sub_eq_zero, ← (OneForms.of k (Polynomial k)).symm.injective.eq_iff,
    Subtype.ext_iff, OneForms.coe_symm_smul_left, OneForms.coe_symm_smul_right, unop_op,
    coe_symm_derivationOne_apply] at hmem
  exact polynomial_X_mul_differential_X_ne k hmem

end SeparationWitnesses

end TauCeti.ReducedUniversalForms
