module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

/-!
# Local Euler Factors and Partial Euler Products for Hecke Characters

This module defines the finite-place projection of a finite set of places of a number field `F`,
proves uniformizer independence of the finite components of a Hecke character at unramified places,
and develops the analytic properties of local inverse Euler factors and finite partial Euler
products.

For a Hecke character `χ` of `F` and a finite place `v` where `χ` is unramified
(`χ.conductorExponent v = 0`), the local component `χ.finiteComponent v` is trivial on the local
unit group `U(F_v, 0)` and therefore takes the same value on every uniformizer of `F_v`. This
yields a canonical value `χ.unramifiedLocalValue v : ℂˣ` independent of the choice of uniformizer.
Using it, we define the local inverse Euler factor `1 - χ_v(π_v) N(v) ^ (-s)`, the local Euler
factor `(1 - χ_v(π_v) N(v) ^ (-s))⁻¹`, and their finite products over a finite set `S` of finite
places, establishing holomorphicity on `ℂ`, boundedness on vertical closed strips, countability of
zeros along the imaginary axis, and positive lower bounds on closed discs centered on the imaginary
axis.

## Main declarations

* `TauCeti.GlobalNumberFields.finitePlacesOf`: the finite places belonging to a finite set of
  places of `F`, with defining equation `finitePlacesOf_def` and membership characterization
  `mem_finitePlacesOf_iff`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.isPrimePow_absNorm_asIdeal`: the absolute norm of a
  height-one prime ideal of `𝓞 F` is a prime power.
* `TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent_eq_of_valued_eq_exp_neg_one`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent_eq_of_isUniformizer`: uniformizer
  independence of `χ.finiteComponent v` when `χ.conductorExponent v = 0`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.unramifiedLocalValue`: the local value of `χ` at a
  uniformizer of `F_v`, with evaluation lemmas `unramifiedLocalValue_eq_finiteComponent_of_valued`,
  `unramifiedLocalValue_eq_finiteComponent_of_isUniformizer`, `unramifiedLocalValue_one`,
  `unramifiedLocalValue_mul`, `conductorExponent_normPow`, and `coe_unramifiedLocalValue_normPow`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.localInvEulerFactor`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.localEulerFactor`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.partialInvEulerProduct`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.partialEulerProduct`: local Euler factors and finite
  partial Euler products, with `_def` equations, empty/singleton simplifications, norm-twist and
  uniformizer formulas, entire differentiability (`differentiable_localInvEulerFactor`,
  `differentiable_partialInvEulerProduct`), and strip boundedness
  (`bddAbove_norm_partialInvEulerProduct_verticalClosedStrip`).
* `TauCeti.GlobalNumberFields.HeckeCharacter.countable_setOf_localInvEulerFactor_imagAxis_eq_zero`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.exists_imagAxis_partialInvEulerProduct_ne_zero`, and
  `HeckeCharacter.exists_closedBall_imagAxis_norm_partialInvEulerProduct_ge`: countability of
  imaginary-axis zeros, existence of a nonvanishing point on the imaginary axis, and a positive
  lower bound on a closed disc centered on the imaginary axis inside any prescribed open vertical
  strip containing the imaginary axis.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NNReal NumberField

namespace TauCeti.GlobalNumberFields

section FinitePlaces

variable {F : Type*} [Field F]

/-! ### Finite places extracted from a finite set of places -/

/-- The finite set of finite places of `F` contained in a finite set of places `S`. -/
def finitePlacesOf (S : Finset (Place F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)

/-- Defining formula for `finitePlacesOf` as the preimage along `Sum.inl`. -/
theorem finitePlacesOf_def (S : Finset (Place F)) :
    finitePlacesOf S = S.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h) :=
  (rfl)

/-- A finite place `v` lies in `finitePlacesOf S` if and only if `Sum.inl v` lies in `S`. -/
@[simp]
theorem mem_finitePlacesOf_iff {S : Finset (Place F)} {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ finitePlacesOf S ↔ Sum.inl v ∈ S :=
  Finset.mem_preimage

/-- The empty set of places has no finite places. -/
@[simp]
theorem finitePlacesOf_empty : finitePlacesOf (∅ : Finset (Place F)) = ∅ :=
  Finset.preimage_empty

end FinitePlaces

namespace HeckeCharacter

variable {F : Type*} [Field F] [NumberField F]

/-! ### Prime-power ideal norms and uniformizer independence -/

/-- The absolute norm of a nonzero prime ideal of `𝓞 F` is a prime power. -/
theorem isPrimePow_absNorm_asIdeal (v : HeightOneSpectrum (𝓞 F)) :
    IsPrimePow (Ideal.absNorm v.asIdeal) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  exact (isPrimePow_nat_iff _).mpr ⟨p, n, hp, hn, hnorm.symm⟩

/-- Every adic completion of a number field admits a unit of adic valuation `exp (-1)`. -/
private theorem exists_valued_eq_exp_neg_one (v : HeightOneSpectrum (𝓞 F)) :
    ∃ π : (v.adicCompletion F)ˣ, Valued.v (π : v.adicCompletion F) = WithZero.exp (-1) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  exact ⟨π, v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ⟩

/-- At a finite place where `χ` is unramified, the finite component `χ.finiteComponent v` takes the
same value on any two units of `F_v` of adic valuation `exp (-1)`. -/
theorem finiteComponent_eq_of_valued_eq_exp_neg_one (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : χ.conductorExponent v = 0)
    {π₁ π₂ : (v.adicCompletion F)ˣ}
    (hπ₁ : Valued.v (π₁ : v.adicCompletion F) = WithZero.exp (-1))
    (hπ₂ : Valued.v (π₂ : v.adicCompletion F) = WithZero.exp (-1)) :
    χ.finiteComponent v π₁ = χ.finiteComponent v π₂ := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hval : Valued.v ((π₁ * π₂⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hπ₁, hπ₂,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hmem : π₁ * π₂⁻¹ ∈ TauCeti.unitFiltration (v.adicCompletion F) 0 :=
    v.mem_unitFiltration_zero_adicCompletion_iff.mpr hval
  have h1 : χ.finiteComponent v (π₁ * π₂⁻¹) = 1 :=
    (χ.conductorExponent_eq_zero_iff v).mp hv (π₁ * π₂⁻¹) hmem
  rw [map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1

/-- At a finite place where `χ` is unramified, the finite component `χ.finiteComponent v` takes the
same value on any two uniformizers of `F_v`. -/
theorem finiteComponent_eq_of_isUniformizer (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : χ.conductorExponent v = 0)
    [Finite (𝓞 F ⧸ v.asIdeal)] {π₁ π₂ : (v.adicCompletion F)ˣ}
    (hπ₁ : TauCeti.IsUniformizer (v.adicCompletion F) π₁)
    (hπ₂ : TauCeti.IsUniformizer (v.adicCompletion F) π₂) :
    χ.finiteComponent v π₁ = χ.finiteComponent v π₂ :=
  χ.finiteComponent_eq_of_valued_eq_exp_neg_one hv
    (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ₁)
    (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ₂)

/-- The value of the finite component `χ.finiteComponent v` at a chosen uniformizer of `F_v`.
When `χ` is unramified at `v`, this value is independent of the chosen uniformizer. -/
noncomputable def unramifiedLocalValue (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) :
    ℂˣ :=
  χ.finiteComponent v (exists_valued_eq_exp_neg_one v).choose

/-- At an unramified finite place `v`, `χ.unramifiedLocalValue v` equals `χ.finiteComponent v π`
for every unit `π` of `F_v` with adic valuation `exp (-1)`. -/
theorem unramifiedLocalValue_eq_finiteComponent_of_valued (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : χ.conductorExponent v = 0)
    {π : (v.adicCompletion F)ˣ}
    (hπ : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1)) :
    χ.unramifiedLocalValue v = χ.finiteComponent v π :=
  χ.finiteComponent_eq_of_valued_eq_exp_neg_one hv
    (exists_valued_eq_exp_neg_one v).choose_spec hπ

/-- At an unramified finite place `v`, `χ.unramifiedLocalValue v` equals `χ.finiteComponent v π`
for every uniformizer `π` of `F_v`. -/
theorem unramifiedLocalValue_eq_finiteComponent_of_isUniformizer (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : χ.conductorExponent v = 0)
    [Finite (𝓞 F ⧸ v.asIdeal)] {π : (v.adicCompletion F)ˣ}
    (hπ : TauCeti.IsUniformizer (v.adicCompletion F) π) :
    χ.unramifiedLocalValue v = χ.finiteComponent v π :=
  χ.unramifiedLocalValue_eq_finiteComponent_of_valued hv
    (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ)

/-- The trivial Hecke character has local value `1` at every finite place. -/
@[simp]
theorem unramifiedLocalValue_one (v : HeightOneSpectrum (𝓞 F)) :
    (1 : HeckeCharacter F).unramifiedLocalValue v = 1 := by
  rw [unramifiedLocalValue, finiteComponent_one]
  rfl

/-- At a finite place where both `χ` and `ψ` are unramified, the local value of `χ * ψ` is the
product of the local values of `χ` and `ψ`. -/
theorem unramifiedLocalValue_mul (χ ψ : HeckeCharacter F) {v : HeightOneSpectrum (𝓞 F)}
    (hχ : χ.conductorExponent v = 0) (hψ : ψ.conductorExponent v = 0) :
    (χ * ψ).unramifiedLocalValue v = χ.unramifiedLocalValue v * ψ.unramifiedLocalValue v := by
  obtain ⟨π, hπ⟩ := exists_valued_eq_exp_neg_one v
  have hχψ : (χ * ψ).conductorExponent v = 0 :=
    Nat.eq_zero_of_le_zero ((χ.conductorExponent_mul_le ψ v).trans (by simp [hχ, hψ]))
  rw [unramifiedLocalValue_eq_finiteComponent_of_valued (χ * ψ) hχψ hπ,
    unramifiedLocalValue_eq_finiteComponent_of_valued χ hχ hπ,
    unramifiedLocalValue_eq_finiteComponent_of_valued ψ hψ hπ,
    finiteComponent_mul, ContinuousMonoidHom.mul_apply]

/-- The idele-class norm character `‖·‖ ^ s` is unramified at every finite place. -/
@[simp]
theorem conductorExponent_normPow (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    (HeckeCharacter.normPow F s).conductorExponent v = 0 := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  refine (conductorExponent_eq_zero_iff (HeckeCharacter.normPow F s) v).mpr fun u hu ↦ ?_
  have hval : Valued.v (u : v.adicCompletion F) = 1 :=
    v.mem_unitFiltration_zero_adicCompletion_iff.mp hu
  have hnorm : ‖(u : v.adicCompletion F)‖ = 1 := by
    rw [FinitePlace.norm_def, hval, map_one, NNReal.coe_one]
  apply Units.ext
  rw [finiteComponent_apply, normPow_apply, IdeleClassGroup.ofAdicCompletion_apply,
    ideleClassNorm_mk, coe_ideleNorm_ofAdicCompletion, hnorm, Complex.ofReal_one,
    Complex.one_cpow, Units.val_one]

/-- The local value of the norm character `‖·‖ ^ s` at a finite place `v` is `N(v) ^ (-s)`. -/
theorem coe_unramifiedLocalValue_normPow (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    ((HeckeCharacter.normPow F s).unramifiedLocalValue v : ℂ) =
      (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  obtain ⟨π, hπ⟩ := exists_valued_eq_exp_neg_one v
  rw [unramifiedLocalValue_eq_finiteComponent_of_valued (HeckeCharacter.normPow F s)
      (conductorExponent_normPow v s) hπ,
    finiteComponent_apply, normPow_apply, IdeleClassGroup.ofAdicCompletion_apply,
    ideleClassNorm_mk, coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hπ]
  have hq_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hq_ne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast hq_pos.ne'
  rw [Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero (inv_ne_zero hq_ne),
    Complex.cpow_def_of_ne_zero hq_ne]
  have hlog : Complex.log ((Ideal.absNorm v.asIdeal : ℂ)⁻¹) =
      -Complex.log (Ideal.absNorm v.asIdeal : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_log (inv_nonneg.mpr hq_pos.le),
      ← Complex.ofReal_log hq_pos.le, Real.log_inv, Complex.ofReal_neg]
  rw [hlog, neg_mul, mul_neg]

/-! ### Local Euler factors and partial Euler products -/

/-- The local inverse Euler factor `1 - χ_v(π_v) N(v) ^ (-s)` of `χ` at a finite place `v`. -/
noncomputable def localInvEulerFactor (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (s : ℂ) : ℂ :=
  1 - (χ.unramifiedLocalValue v : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)

/-- The local Euler factor `(1 - χ_v(π_v) N(v) ^ (-s))⁻¹` of `χ` at a finite place `v`. -/
noncomputable def localEulerFactor (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (s : ℂ) : ℂ :=
  (χ.localInvEulerFactor v s)⁻¹

/-- The finite partial inverse Euler product `∏ v ∈ S, (1 - χ_v(π_v) N(v) ^ (-s))`. -/
noncomputable def partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  ∏ v ∈ S, χ.localInvEulerFactor v s

/-- The finite partial Euler product `∏ v ∈ S, (1 - χ_v(π_v) N(v) ^ (-s))⁻¹`. -/
noncomputable def partialEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) : ℂ :=
  ∏ v ∈ S, χ.localEulerFactor v s

/-- Defining formula for `localInvEulerFactor`. -/
theorem localInvEulerFactor_def (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    χ.localInvEulerFactor v s =
      1 - (χ.unramifiedLocalValue v : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
  (rfl)

/-- Defining formula for `localEulerFactor`. -/
theorem localEulerFactor_def (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    χ.localEulerFactor v s = (χ.localInvEulerFactor v s)⁻¹ :=
  (rfl)

/-- Defining formula for `partialInvEulerProduct`. -/
theorem partialInvEulerProduct_def (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    χ.partialInvEulerProduct S s = ∏ v ∈ S, χ.localInvEulerFactor v s :=
  (rfl)

/-- Defining formula for `partialEulerProduct`. -/
theorem partialEulerProduct_def (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    χ.partialEulerProduct S s = ∏ v ∈ S, χ.localEulerFactor v s :=
  (rfl)

/-- The empty partial inverse Euler product is `1`. -/
@[simp]
theorem partialInvEulerProduct_empty (χ : HeckeCharacter F) (s : ℂ) :
    χ.partialInvEulerProduct ∅ s = 1 := by
  simp [partialInvEulerProduct_def]

/-- The empty partial Euler product is `1`. -/
@[simp]
theorem partialEulerProduct_empty (χ : HeckeCharacter F) (s : ℂ) :
    χ.partialEulerProduct ∅ s = 1 := by
  simp [partialEulerProduct_def]

/-- A singleton partial inverse Euler product is the single local inverse Euler factor. -/
@[simp]
theorem partialInvEulerProduct_singleton (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (s : ℂ) :
    χ.partialInvEulerProduct {v} s = χ.localInvEulerFactor v s := by
  simp [partialInvEulerProduct_def]

/-- A singleton partial Euler product is the single local Euler factor. -/
@[simp]
theorem partialEulerProduct_singleton (χ : HeckeCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (s : ℂ) :
    χ.partialEulerProduct {v} s = χ.localEulerFactor v s := by
  simp [partialEulerProduct_def]

/-- The finite partial Euler product is the inverse of the finite partial inverse Euler product. -/
theorem partialEulerProduct_eq_inv_partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    χ.partialEulerProduct S s = (χ.partialInvEulerProduct S s)⁻¹ := by
  simp [partialEulerProduct_def, partialInvEulerProduct_def, localEulerFactor_def]

/-- At an unramified finite place `v`, the local inverse Euler factor equals
`1 - (χ * ‖·‖ ^ s)_v(π_v)`. -/
theorem localInvEulerFactor_eq_one_sub_normPow (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : χ.conductorExponent v = 0) (s : ℂ) :
    χ.localInvEulerFactor v s =
      1 - ((χ * HeckeCharacter.normPow F s).unramifiedLocalValue v : ℂ) := by
  rw [localInvEulerFactor_def,
    unramifiedLocalValue_mul χ (HeckeCharacter.normPow F s) hv (conductorExponent_normPow v s),
    Units.val_mul, coe_unramifiedLocalValue_normPow]

/-- At an unramified finite place `v`, the local inverse Euler factor can be evaluated using any
unit `π` of `F_v` of adic valuation `exp (-1)`. -/
theorem localInvEulerFactor_eq_of_valued (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : χ.conductorExponent v = 0)
    {π : (v.adicCompletion F)ˣ}
    (hπ : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1)) (s : ℂ) :
    χ.localInvEulerFactor v s =
      1 - (χ.finiteComponent v π : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  rw [localInvEulerFactor_def, χ.unramifiedLocalValue_eq_finiteComponent_of_valued hv hπ]

/-- At an unramified finite place `v`, the local inverse Euler factor can be evaluated using any
uniformizer `π` of `F_v`. -/
theorem localInvEulerFactor_eq_of_isUniformizer (χ : HeckeCharacter F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : χ.conductorExponent v = 0)
    [Finite (𝓞 F ⧸ v.asIdeal)] {π : (v.adicCompletion F)ˣ}
    (hπ : TauCeti.IsUniformizer (v.adicCompletion F) π) (s : ℂ) :
    χ.localInvEulerFactor v s =
      1 - (χ.finiteComponent v π : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  rw [localInvEulerFactor_def, χ.unramifiedLocalValue_eq_finiteComponent_of_isUniformizer hv hπ]

/-- Each local inverse Euler factor is an entire function of `s : ℂ`. -/
theorem differentiable_localInvEulerFactor (χ : HeckeCharacter F)
    (v : HeightOneSpectrum (𝓞 F)) :
    Differentiable ℂ (χ.localInvEulerFactor v) := by
  have hq_ne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have heq : χ.localInvEulerFactor v =
      fun z : ℂ ↦ 1 - (χ.unramifiedLocalValue v : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) :=
    funext (χ.localInvEulerFactor_def v)
  rw [heq]
  intro s
  exact ((differentiableAt_id.neg.const_cpow (Or.inl hq_ne)).const_mul _).const_sub 1

/-- Every finite partial inverse Euler product is an entire function of `s : ℂ`. -/
theorem differentiable_partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Differentiable ℂ (χ.partialInvEulerProduct S) := by
  have heq : χ.partialInvEulerProduct S = fun z : ℂ ↦ ∏ v ∈ S, χ.localInvEulerFactor v z :=
    funext (χ.partialInvEulerProduct_def S)
  rw [heq]
  exact Differentiable.fun_finsetProd fun v _ ↦ χ.differentiable_localInvEulerFactor v

/-- Every finite partial inverse Euler product is bounded in norm on every vertical closed strip
`a ≤ Re(s) ≤ b`. -/
theorem bddAbove_norm_partialInvEulerProduct_verticalClosedStrip (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a b : ℝ) :
    BddAbove ((fun s ↦ ‖χ.partialInvEulerProduct S s‖) '' (Complex.re ⁻¹' Set.Icc a b)) := by
  refine ⟨∏ v ∈ S,
    (1 + ‖(χ.unramifiedLocalValue v : ℂ)‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-a)), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  dsimp only
  rw [partialInvEulerProduct_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦ ?_
  have hq_gt : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := zero_lt_one.trans hq_gt
  rw [localInvEulerFactor_def]
  calc
    ‖(1 : ℂ) - (χ.unramifiedLocalValue v : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖(χ.unramifiedLocalValue v : ℂ) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + ‖(χ.unramifiedLocalValue v : ℂ)‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
      rw [norm_one, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-s), Complex.neg_re]
    _ ≤ 1 + ‖(χ.unramifiedLocalValue v : ℂ)‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-a) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq_gt.le (neg_le_neg hs.1)) (norm_nonneg _))

/-! ### Nonvanishing on the imaginary axis and closed-disc lower bounds -/

/-- Each local inverse Euler factor has at most countably many zeros on the imaginary axis
`s = i y` (`y : ℝ`). -/
theorem countable_setOf_localInvEulerFactor_imagAxis_eq_zero (χ : HeckeCharacter F)
    (v : HeightOneSpectrum (𝓞 F)) :
    Set.Countable {y : ℝ | χ.localInvEulerFactor v (Complex.I * (y : ℂ)) = 0} := by
  have hq_gt : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := zero_lt_one.trans hq_gt
  have hq_ne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast hq_pos.ne'
  have hlog_pos : 0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_pos hq_gt
  let c : ℂ := (χ.unramifiedLocalValue v : ℂ)
  have hc_ne : c ≠ 0 := (χ.unramifiedLocalValue v).ne_zero
  let f : ℤ → ℝ := fun k ↦
    -((Complex.log c⁻¹).im + (k : ℝ) * (2 * Real.pi)) / Real.log (Ideal.absNorm v.asIdeal : ℝ)
  refine (Set.countable_range f).mono fun y hy ↦ ?_
  have hy0 : 1 - c * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (y : ℂ))) = 0 := by
    simpa [localInvEulerFactor_def, c] using hy
  have hmul : c * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (y : ℂ))) = 1 :=
    (sub_eq_zero.mp hy0).symm
  have hpow : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (y : ℂ))) = c⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    exact hmul
  have hexp :
      Complex.exp (Complex.log (Ideal.absNorm v.asIdeal : ℂ) * -(Complex.I * (y : ℂ))) =
        Complex.exp (Complex.log c⁻¹) := by
    rw [← Complex.cpow_def_of_ne_zero hq_ne, hpow, Complex.exp_log (inv_ne_zero hc_ne)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  have hlog_coe : Complex.log (Ideal.absNorm v.asIdeal : ℂ) =
      (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
  rw [hlog_coe] at him
  have hlhs :
      (((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * -(Complex.I * (y : ℂ)))).im =
        -(Real.log (Ideal.absNorm v.asIdeal : ℝ) * y) := by
    simp only [Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add, add_zero, mul_neg, one_mul]
  have hrhs :
      (Complex.log c⁻¹ + (k : ℂ) * (2 * Real.pi * Complex.I)).im =
        (Complex.log c⁻¹).im + (k : ℝ) * (2 * Real.pi) := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hlhs, hrhs] at him
  refine ⟨k, ?_⟩
  dsimp only [f]
  rw [div_eq_iff hlog_pos.ne']
  linarith

/-- Every finite partial inverse Euler product is nonzero at some point on the imaginary axis. -/
theorem exists_imagAxis_partialInvEulerProduct_ne_zero (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ y₀ : ℝ, χ.partialInvEulerProduct S (Complex.I * (y₀ : ℂ)) ≠ 0 := by
  let Z : Set ℝ := ⋃ v ∈ S, {y : ℝ | χ.localInvEulerFactor v (Complex.I * (y : ℂ)) = 0}
  have hZ : Z.Countable :=
    S.countable_toSet.biUnion fun v _ ↦ χ.countable_setOf_localInvEulerFactor_imagAxis_eq_zero v
  have hnot_all : ¬ ∀ y : ℝ, y ∈ Z := by
    intro hall
    exact Set.not_countable_univ (Set.eq_univ_iff_forall.mpr hall ▸ hZ)
  push Not at hnot_all
  obtain ⟨y₀, hy₀⟩ := hnot_all
  refine ⟨y₀, ?_⟩
  rw [partialInvEulerProduct_def, Finset.prod_ne_zero_iff]
  intro v hv hzero
  exact hy₀ (Set.mem_biUnion hv hzero)

/-- Given any open set `I ⊆ ℝ` containing `0`, there is a closed disc centered on the imaginary
axis contained in the vertical strip `Re(s) ∈ I` on which the finite partial inverse Euler product
is bounded below in norm by a positive constant. -/
theorem exists_closedBall_imagAxis_norm_partialInvEulerProduct_ge
    (χ : HeckeCharacter F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) :
    ∃ (y₀ r δ : ℝ), 0 < r ∧ 0 < δ ∧
      Metric.closedBall (Complex.I * (y₀ : ℂ)) r ⊆ Complex.re ⁻¹' I ∧
      ∀ s ∈ Metric.closedBall (Complex.I * (y₀ : ℂ)) r,
        δ ≤ ‖χ.partialInvEulerProduct S s‖ := by
  obtain ⟨y₀, hy₀⟩ := χ.exists_imagAxis_partialInvEulerProduct_ne_zero S
  let z₀ : ℂ := Complex.I * (y₀ : ℂ)
  let δ : ℝ := ‖χ.partialInvEulerProduct S z₀‖ / 2
  have hnorm_pos : 0 < ‖χ.partialInvEulerProduct S z₀‖ := norm_pos_iff.mpr hy₀
  have hδ : 0 < δ := half_pos hnorm_pos
  let U : Set ℂ := (Complex.re ⁻¹' I) ∩ {s : ℂ | δ < ‖χ.partialInvEulerProduct S s‖}
  have hU_open : IsOpen U :=
    (hI.preimage Complex.continuous_re).inter
      (isOpen_lt continuous_const (χ.differentiable_partialInvEulerProduct S).continuous.norm)
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · simpa [z₀] using h0
    · exact half_lt_self hnorm_pos
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀_mem
  refine ⟨y₀, ε / 2, δ, half_pos hε, hδ, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans
      (hball.trans Set.inter_subset_left)
  · intro s hs
    exact (hball (Metric.closedBall_subset_ball (half_lt_self hε) hs)).2.le

end HeckeCharacter

end TauCeti.GlobalNumberFields
