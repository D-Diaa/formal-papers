module

public import PaperLib.Dynamics.Torus.KroneckerClosure

/-!
# Identification of `UnitAddCircle` and `UnitAddTorus` with the Multiplicative Unit Circle

This module records the canonical identification of the unit additive circle
`UnitAddCircle = ℝ / ℤ` and the unit additive torus `UnitAddTorus ι = (ℝ / ℤ)^ι` with the
multiplicative unit circle `Circle ⊂ ℂˣ` and its product `ι → Circle` via the real Fourier
character `Real.fourierChar : t ↦ exp (2πit)`.

## Main declarations

* `AddCircle.toCircle_coe_eq_fourierChar`: `AddCircle.toCircle` on `(t : UnitAddCircle)` agrees
  with `Real.fourierChar t`.
* `Real.fourierChar_eq_one_iff`, `Real.fourierChar_eq_one_iff_mem_zmultiples`,
  `Real.fourierChar_eq_iff`, `Real.isDiscrete_ker_fourierChar`: exact kernel and fiber
  characterizations of `Real.fourierChar`, including discreteness of its kernel `ℤ ⊂ ℝ`.
* `Real.surjective_fourierChar`, `Real.isAddQuotientCoveringMap_fourierChar`,
  `Real.isCoveringMap_fourierChar`, `Real.isOpenQuotientMap_fourierChar`: surjectivity,
  quotient covering-map, covering-map, and open quotient-map properties of `Real.fourierChar`.
* `Real.fourierCharAddMonoidHom`, `Real.fourierCharAddMonoidHom_def`,
  `Real.fourierCharAddMonoidHom_apply`, `Real.ker_fourierCharAddMonoidHom`: continuous additive
  homomorphism `ℝ →ₜ+ Additive Circle` with kernel `AddSubgroup.zmultiples (1 : ℝ)`.
* `AddCircle.unitAddCircleEquivCircle`, `AddCircle.multiplicativeUnitAddCircleEquivCircle`:
  topological group isomorphisms `UnitAddCircle ≃ₜ+ Additive Circle` and
  `Multiplicative UnitAddCircle ≃ₜ* Circle` induced by `AddCircle.homeomorphCircle one_ne_zero`,
  together with `AddCircle.toHomeomorph_unitAddCircleEquivCircle` and evaluation lemmas.
* `Circle.injective_toUnits`, `Circle.continuous_toUnits`, `Circle.isClosedEmbedding_toUnits`:
  topological closed embedding of `Circle` into `ℂˣ`.
* `UnitAddTorus.equivPiCircle`, `UnitAddTorus.multiplicativeEquivPiCircle`: product torus
  topological group isomorphisms `UnitAddTorus ι ≃ₜ+ (ι → Additive Circle)` and
  `Multiplicative (UnitAddTorus ι) ≃ₜ* (ι → Circle)` for any index type `ι`.
* `Real.fourierChar_intCast`, `Real.fourierChar_half`, `Real.fourierChar_half_ne_one`:
  concrete integer and half-integer benchmark evaluations of `Real.fourierChar`.

## Source correspondence

Standard harmonic-analysis and topological-group identification of `ℝ / ℤ` and `(ℝ / ℤ)^ι` with
the unit circle `S¹ ⊂ ℂˣ` and product torus `(S¹)^ι` via `t ↦ exp(2πit)`, built directly on
`AddCircle.homeomorphCircle`, `Real.fourierChar`, `Circle.toUnits`, and `UnitAddTorus.torusMk`.
-/

public section

/-! ### Exact kernel, covering, and quotient properties of `Real.fourierChar` -/

namespace AddCircle

/-- On the unit additive circle `UnitAddCircle = ℝ / ℤ`, `AddCircle.toCircle` applied to the
coset of `t : ℝ` coincides with `Real.fourierChar t = exp(2πit)`. -/
theorem toCircle_coe_eq_fourierChar (t : ℝ) :
    AddCircle.toCircle (t : UnitAddCircle) = Real.fourierChar t := by
  rw [toCircle_apply_mk, div_one, Real.fourierChar_apply']

end AddCircle

namespace Real

/-- The real Fourier character `t ↦ exp(2πit)` equals `1` if and only if `t` is an integer. -/
theorem fourierChar_eq_one_iff (t : ℝ) :
    Real.fourierChar t = 1 ↔ ∃ n : ℤ, (n : ℝ) = t := by
  rw [← AddCircle.toCircle_coe_eq_fourierChar, ← AddCircle.toCircle_zero (T := (1 : ℝ)),
    (AddCircle.injective_toCircle one_ne_zero).eq_iff, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

/-- The real Fourier character `t ↦ exp(2πit)` equals `1` if and only if `t` lies in the
integer subgroup `AddSubgroup.zmultiples (1 : ℝ)`. -/
theorem fourierChar_eq_one_iff_mem_zmultiples (t : ℝ) :
    Real.fourierChar t = 1 ↔ t ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  rw [fourierChar_eq_one_iff, AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul]

/-- Two real numbers have the same image under `Real.fourierChar` if and only if their difference
is an integer. -/
theorem fourierChar_eq_iff (x y : ℝ) :
    Real.fourierChar x = Real.fourierChar y ↔ ∃ n : ℤ, x - y = (n : ℝ) := by
  have hsub : Real.fourierChar x = Real.fourierChar y ↔ Real.fourierChar (x - y) = 1 := by
    rw [AddChar.map_sub_eq_div, div_eq_one]
  rw [hsub, fourierChar_eq_one_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- The kernel `{t : ℝ | Real.fourierChar t = 1}` is a discrete subset of `ℝ`. -/
theorem isDiscrete_ker_fourierChar : IsDiscrete {t : ℝ | Real.fourierChar t = 1} := by
  have hset :
      {t : ℝ | Real.fourierChar t = 1} = (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := by
    ext t
    exact fourierChar_eq_one_iff_mem_zmultiples t
  rw [hset, SetLike.isDiscrete_iff_discreteTopology]
  infer_instance

/-- The real Fourier character `Real.fourierChar : ℝ → Circle` is an additive quotient covering
map for the translation action of `AddSubgroup.zmultiples (1 : ℝ)`. -/
theorem isAddQuotientCoveringMap_fourierChar :
    IsAddQuotientCoveringMap Real.fourierChar (AddSubgroup.zmultiples (1 : ℝ)) := by
  have hcomp :
      ⇑(AddCircle.homeomorphCircle one_ne_zero) ∘ ((↑) : ℝ → UnitAddCircle) =
        ⇑Real.fourierChar := by
    funext t
    simp only [Function.comp_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_coe_eq_fourierChar]
  rw [← hcomp]
  exact (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).homeomorph_comp
    (AddCircle.homeomorphCircle one_ne_zero)

/-- The real Fourier character `Real.fourierChar : ℝ → Circle` is a covering map. -/
theorem isCoveringMap_fourierChar : IsCoveringMap Real.fourierChar :=
  isAddQuotientCoveringMap_fourierChar.isCoveringMap

/-- The real Fourier character `Real.fourierChar : ℝ → Circle` is an open quotient map. -/
theorem isOpenQuotientMap_fourierChar : IsOpenQuotientMap Real.fourierChar :=
  isAddQuotientCoveringMap_fourierChar.isOpenQuotientMap

/-- The real Fourier character `Real.fourierChar : ℝ → Circle` is surjective. -/
theorem surjective_fourierChar : Function.Surjective Real.fourierChar :=
  isOpenQuotientMap_fourierChar.surjective

/-- The real Fourier character bundled as a continuous additive homomorphism
`ℝ →ₜ+ Additive Circle`. -/
noncomputable def fourierCharAddMonoidHom : ℝ →ₜ+ Additive Circle where
  toFun t := Additive.ofMul (Real.fourierChar t)
  map_zero' := by simp [AddChar.map_zero_eq_one]
  map_add' x y := by simp [AddChar.map_add_eq_mul]
  continuous_toFun := continuous_ofMul.comp Real.continuous_fourierChar

/-- Definitional formula for the underlying function of `Real.fourierCharAddMonoidHom`. -/
theorem fourierCharAddMonoidHom_def :
    ⇑fourierCharAddMonoidHom = fun t ↦ Additive.ofMul (Real.fourierChar t) := by
  rfl

/-- Evaluation of `Real.fourierCharAddMonoidHom` at `t : ℝ`. -/
@[simp, grind =]
theorem fourierCharAddMonoidHom_apply (t : ℝ) :
    fourierCharAddMonoidHom t = Additive.ofMul (Real.fourierChar t) := by
  rfl

/-- The kernel of `Real.fourierCharAddMonoidHom` is the integer subgroup
`AddSubgroup.zmultiples (1 : ℝ)`. -/
theorem ker_fourierCharAddMonoidHom :
    AddMonoidHom.ker Real.fourierCharAddMonoidHom.toAddMonoidHom =
      AddSubgroup.zmultiples (1 : ℝ) := by
  ext t
  change fourierCharAddMonoidHom t = 0 ↔ t ∈ AddSubgroup.zmultiples (1 : ℝ)
  rw [fourierCharAddMonoidHom_apply, ← ofMul_one, Equiv.apply_eq_iff_eq,
    fourierChar_eq_one_iff_mem_zmultiples]

end Real

/-! ### Topological group isomorphisms between `UnitAddCircle` and `Circle`, and `Circle ↪ ℂˣ` -/

namespace AddCircle

/-- Canonical topological additive group isomorphism `UnitAddCircle ≃ₜ+ Additive Circle` induced
by `AddCircle.homeomorphCircle one_ne_zero`. -/
noncomputable def unitAddCircleEquivCircle : UnitAddCircle ≃ₜ+ Additive Circle where
  toEquiv := (homeomorphCircle one_ne_zero).toEquiv.trans Additive.ofMul
  map_add' x y := by
    change Additive.ofMul (homeomorphCircle one_ne_zero (x + y)) =
      Additive.ofMul (homeomorphCircle one_ne_zero x) +
        Additive.ofMul (homeomorphCircle one_ne_zero y)
    rw [homeomorphCircle_apply, homeomorphCircle_apply, homeomorphCircle_apply,
      toCircle_add, ofMul_mul]
  continuous_toFun := continuous_ofMul.comp (homeomorphCircle one_ne_zero).continuous
  continuous_invFun := (homeomorphCircle one_ne_zero).symm.continuous.comp continuous_toMul

/-- Definitional formula for the underlying function of `AddCircle.unitAddCircleEquivCircle`. -/
theorem unitAddCircleEquivCircle_def :
    ⇑unitAddCircleEquivCircle = fun x ↦ Additive.ofMul (toCircle x) := by
  funext x
  exact congrArg Additive.ofMul (homeomorphCircle_apply one_ne_zero x)

/-- Evaluation of `AddCircle.unitAddCircleEquivCircle` in terms of `AddCircle.toCircle`. -/
@[simp, grind =]
theorem unitAddCircleEquivCircle_apply (x : UnitAddCircle) :
    unitAddCircleEquivCircle x = Additive.ofMul (toCircle x) := by
  exact congrArg Additive.ofMul (homeomorphCircle_apply one_ne_zero x)

/-- On the coset `(t : UnitAddCircle)` of a real number, `AddCircle.unitAddCircleEquivCircle`
evaluates to `Additive.ofMul (Real.fourierChar t)`. -/
theorem unitAddCircleEquivCircle_apply_coe (t : ℝ) :
    unitAddCircleEquivCircle (t : UnitAddCircle) = Additive.ofMul (Real.fourierChar t) := by
  rw [unitAddCircleEquivCircle_apply, toCircle_coe_eq_fourierChar]

/-- Inverse evaluation of `AddCircle.unitAddCircleEquivCircle` in terms of
`(AddCircle.homeomorphCircle one_ne_zero).symm`. -/
@[simp, grind =]
theorem unitAddCircleEquivCircle_symm_apply (z : Additive Circle) :
    unitAddCircleEquivCircle.symm z = (homeomorphCircle one_ne_zero).symm z.toMul := by
  rfl

/-- The underlying homeomorphism of `AddCircle.unitAddCircleEquivCircle` is
`AddCircle.homeomorphCircle one_ne_zero` postcomposed with `Additive.ofMul`. -/
theorem toHomeomorph_unitAddCircleEquivCircle :
    unitAddCircleEquivCircle.toHomeomorph =
      (homeomorphCircle one_ne_zero).trans
        ⟨Additive.ofMul, continuous_ofMul, continuous_toMul⟩ := by
  rfl

/-- Canonical topological multiplicative group isomorphism
`Multiplicative UnitAddCircle ≃ₜ* Circle` induced by `AddCircle.homeomorphCircle one_ne_zero`. -/
noncomputable def multiplicativeUnitAddCircleEquivCircle :
    Multiplicative UnitAddCircle ≃ₜ* Circle where
  toEquiv := Multiplicative.toAdd.trans (homeomorphCircle one_ne_zero).toEquiv
  map_mul' x y := by
    change homeomorphCircle one_ne_zero (x * y).toAdd =
      homeomorphCircle one_ne_zero x.toAdd * homeomorphCircle one_ne_zero y.toAdd
    rw [toAdd_mul, homeomorphCircle_apply, homeomorphCircle_apply, homeomorphCircle_apply,
      toCircle_add]
  continuous_toFun := (homeomorphCircle one_ne_zero).continuous.comp continuous_toAdd
  continuous_invFun := continuous_ofAdd.comp (homeomorphCircle one_ne_zero).symm.continuous

/-- Definitional formula for the underlying function of
`AddCircle.multiplicativeUnitAddCircleEquivCircle`. -/
theorem multiplicativeUnitAddCircleEquivCircle_def :
    ⇑multiplicativeUnitAddCircleEquivCircle = fun x ↦ toCircle x.toAdd := by
  funext x
  exact homeomorphCircle_apply one_ne_zero x.toAdd

/-- Evaluation of `AddCircle.multiplicativeUnitAddCircleEquivCircle` in terms of
`AddCircle.toCircle`. -/
@[simp, grind =]
theorem multiplicativeUnitAddCircleEquivCircle_apply (x : Multiplicative UnitAddCircle) :
    multiplicativeUnitAddCircleEquivCircle x = toCircle x.toAdd := by
  exact homeomorphCircle_apply one_ne_zero x.toAdd

/-- On `Multiplicative.ofAdd (t : UnitAddCircle)`,
`AddCircle.multiplicativeUnitAddCircleEquivCircle` evaluates to `Real.fourierChar t`. -/
theorem multiplicativeUnitAddCircleEquivCircle_apply_ofAdd_coe (t : ℝ) :
    multiplicativeUnitAddCircleEquivCircle (Multiplicative.ofAdd (t : UnitAddCircle)) =
      Real.fourierChar t := by
  rw [multiplicativeUnitAddCircleEquivCircle_apply, toAdd_ofAdd, toCircle_coe_eq_fourierChar]

/-- Inverse evaluation of `AddCircle.multiplicativeUnitAddCircleEquivCircle` in terms of
`(AddCircle.homeomorphCircle one_ne_zero).symm`. -/
@[simp, grind =]
theorem multiplicativeUnitAddCircleEquivCircle_symm_apply (z : Circle) :
    multiplicativeUnitAddCircleEquivCircle.symm z =
      Multiplicative.ofAdd ((homeomorphCircle one_ne_zero).symm z) := by
  rfl

end AddCircle

namespace Circle

/-- The canonical monoid homomorphism `Circle.toUnits : Circle →* ℂˣ` is injective. -/
theorem injective_toUnits : Function.Injective Circle.toUnits := fun _ _ h ↦
  Circle.ext <| by simpa using congrArg Units.val h

/-- The canonical monoid homomorphism `Circle.toUnits : Circle →* ℂˣ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toUnits : Continuous Circle.toUnits := by
  have hval : Continuous fun z : Circle ↦ (z : ℂ) := continuous_subtype_val
  refine Units.continuous_iff.mpr ⟨hval, (hval.comp continuous_inv).congr fun z ↦ ?_⟩
  simp only [Function.comp_apply, coe_inv, Units.val_inv_eq_inv_val, toUnits_apply, Units.val_mk0]

/-- The canonical monoid homomorphism `Circle.toUnits : Circle →* ℂˣ` is a topological closed
embedding. -/
theorem isClosedEmbedding_toUnits : Topology.IsClosedEmbedding Circle.toUnits :=
  continuous_toUnits.isClosedEmbedding injective_toUnits

end Circle

/-! ### Product torus topological group isomorphisms -/

namespace UnitAddTorus

/-- Coordinatewise topological additive group isomorphism identifying `UnitAddTorus ι = (ℝ / ℤ)^ι`
with the product `ι → Additive Circle` via `AddCircle.unitAddCircleEquivCircle`. -/
noncomputable def equivPiCircle (ι : Type*) : UnitAddTorus ι ≃ₜ+ (ι → Additive Circle) where
  toEquiv := Equiv.piCongrRight fun _ ↦ AddCircle.unitAddCircleEquivCircle.toEquiv
  map_add' x y := funext fun i ↦ map_add AddCircle.unitAddCircleEquivCircle (x i) (y i)
  continuous_toFun :=
    continuous_pi fun i ↦
      (map_continuous AddCircle.unitAddCircleEquivCircle).comp (continuous_apply i)
  continuous_invFun :=
    continuous_pi fun i ↦
      (map_continuous AddCircle.unitAddCircleEquivCircle.symm).comp (continuous_apply i)

/-- Definitional formula for `UnitAddTorus.equivPiCircle` on a torus point `x`. -/
theorem equivPiCircle_def {ι : Type*} (x : UnitAddTorus ι) :
    equivPiCircle ι x = fun i ↦ Additive.ofMul (AddCircle.toCircle (x i)) := by
  funext i
  exact AddCircle.unitAddCircleEquivCircle_apply (x i)

/-- Coordinate evaluation of `UnitAddTorus.equivPiCircle`. -/
@[simp, grind =]
theorem equivPiCircle_apply {ι : Type*} (x : UnitAddTorus ι) (i : ι) :
    equivPiCircle ι x i = Additive.ofMul (AddCircle.toCircle (x i)) := by
  exact AddCircle.unitAddCircleEquivCircle_apply (x i)

/-- Coordinate evaluation of `UnitAddTorus.equivPiCircle` on `UnitAddTorus.torusMk x`. -/
theorem equivPiCircle_apply_torusMk {ι : Type*} (x : ι → ℝ) (i : ι) :
    equivPiCircle ι (torusMk x) i = Additive.ofMul (Real.fourierChar (x i)) := by
  rw [equivPiCircle_apply, torusMk_apply, AddCircle.toCircle_coe_eq_fourierChar]

/-- Coordinate evaluation of the inverse of `UnitAddTorus.equivPiCircle`. -/
@[simp, grind =]
theorem equivPiCircle_symm_apply {ι : Type*} (z : ι → Additive Circle) (i : ι) :
    (equivPiCircle ι).symm z i = (AddCircle.homeomorphCircle one_ne_zero).symm (z i).toMul := by
  rfl

/-- Coordinatewise topological multiplicative group isomorphism identifying
`Multiplicative (UnitAddTorus ι)` with the product `ι → Circle` via `AddCircle.toCircle`. -/
noncomputable def multiplicativeEquivPiCircle (ι : Type*) :
    Multiplicative (UnitAddTorus ι) ≃ₜ* (ι → Circle) where
  toEquiv :=
    Multiplicative.toAdd.trans
      (Equiv.piCongrRight fun _ ↦ (AddCircle.homeomorphCircle one_ne_zero).toEquiv)
  map_mul' x y := funext fun i ↦ by
    change AddCircle.homeomorphCircle one_ne_zero ((x * y).toAdd i) =
      AddCircle.homeomorphCircle one_ne_zero (x.toAdd i) *
        AddCircle.homeomorphCircle one_ne_zero (y.toAdd i)
    rw [toAdd_mul, Pi.add_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  continuous_toFun :=
    continuous_pi fun i ↦
      (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
        ((continuous_apply i).comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp <|
      continuous_pi fun i ↦
        (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp (continuous_apply i)

/-- Definitional formula for `UnitAddTorus.multiplicativeEquivPiCircle` on a point `x`. -/
theorem multiplicativeEquivPiCircle_def {ι : Type*} (x : Multiplicative (UnitAddTorus ι)) :
    multiplicativeEquivPiCircle ι x = fun i ↦ AddCircle.toCircle (x.toAdd i) := by
  funext i
  exact AddCircle.homeomorphCircle_apply one_ne_zero (x.toAdd i)

/-- Coordinate evaluation of `UnitAddTorus.multiplicativeEquivPiCircle`. -/
@[simp, grind =]
theorem multiplicativeEquivPiCircle_apply {ι : Type*} (x : Multiplicative (UnitAddTorus ι))
    (i : ι) : multiplicativeEquivPiCircle ι x i = AddCircle.toCircle (x.toAdd i) := by
  exact AddCircle.homeomorphCircle_apply one_ne_zero (x.toAdd i)

/-- Coordinate evaluation of `UnitAddTorus.multiplicativeEquivPiCircle` on
`Multiplicative.ofAdd (UnitAddTorus.torusMk x)`. -/
theorem multiplicativeEquivPiCircle_apply_ofAdd_torusMk {ι : Type*} (x : ι → ℝ) (i : ι) :
    multiplicativeEquivPiCircle ι (Multiplicative.ofAdd (torusMk x)) i =
      Real.fourierChar (x i) := by
  rw [multiplicativeEquivPiCircle_apply, toAdd_ofAdd, torusMk_apply,
    AddCircle.toCircle_coe_eq_fourierChar]

/-- Inverse evaluation of `UnitAddTorus.multiplicativeEquivPiCircle`. -/
@[simp, grind =]
theorem multiplicativeEquivPiCircle_symm_apply {ι : Type*} (z : ι → Circle) :
    (multiplicativeEquivPiCircle ι).symm z =
      Multiplicative.ofAdd fun i ↦ (AddCircle.homeomorphCircle one_ne_zero).symm (z i) := by
  rfl

end UnitAddTorus

/-! ### Concrete benchmark evaluations of `Real.fourierChar` -/

namespace Real

/-- The real Fourier character `t ↦ exp(2πit)` equals `1` on every integer. -/
@[simp]
theorem fourierChar_intCast (n : ℤ) : Real.fourierChar (n : ℝ) = 1 :=
  (fourierChar_eq_one_iff (n : ℝ)).mpr ⟨n, rfl⟩

/-- The real Fourier character `t ↦ exp(2πit)` evaluates to `-1` at `1 / 2`. -/
theorem fourierChar_half : Real.fourierChar (1 / 2 : ℝ) = -1 := by
  ext
  rw [fourierChar_apply, Circle.coe_neg, Circle.coe_one]
  have h : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  rw [h]
  exact Complex.exp_pi_mul_I

/-- The real Fourier character `t ↦ exp(2πit)` does not equal `1` at `1 / 2`. -/
theorem fourierChar_half_ne_one : Real.fourierChar (1 / 2 : ℝ) ≠ 1 := by
  rw [fourierChar_half]
  exact Circle.neg_ne_self 1

end Real
