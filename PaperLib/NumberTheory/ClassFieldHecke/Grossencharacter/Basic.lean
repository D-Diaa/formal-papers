module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Basic

import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.IdentityComponent
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RealParity
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Algebraic Grossencharacter Group Structure and Finite-Order Characterizations

A Grossencharacter presentation `TauCeti.LFunctions.Grossencharacter K 𝔪` bundles an algebraic
Hecke character (Weil's type $A_0$) of a number field $K$ at a modulus $\mathfrak{m}$ with its
zero-extended unitary ideal weight, algebraic infinity type, and local congruence and sign laws.
By `Grossencharacter.ext`, presentations at $\mathfrak{m}$ form a commutative group whose
projections to `HeckeCharacter K`, `AlgebraicInfinityType K`, and `Grossencharacter.idealShift`
are group homomorphisms, while `unitaryWeight` sends products to pointwise products and inversion
to complex conjugation.

This module establishes the commutative group structure on `Grossencharacter K 𝔪`, the canonical
homomorphisms `toHeckeCharacterHom` and `ofRayClassCharacterHom`, and the equivalence between
finite order, vanishing `infinityType`, and ray-class origin.

## Main declarations

* `TauCeti.LFunctions.Grossencharacter.instCommGroup`,
  `TauCeti.LFunctions.Grossencharacter.toHeckeCharacterHom`,
  `TauCeti.LFunctions.Grossencharacter.ofRayClassCharacterHom`,
  `TauCeti.LFunctions.Grossencharacter.ofRayClassCharacter_injective`:
  commutative group structure and canonical homomorphisms at a fixed modulus `𝔪`.
* `TauCeti.LFunctions.Grossencharacter.isFiniteOrder_toHeckeCharacter_iff`,
  `TauCeti.LFunctions.Grossencharacter.infinityType_eq_zero_iff`,
  `TauCeti.LFunctions.Grossencharacter.infinityType_eq_zero_iff_mem_range_ofRayClassCharacter`:
  finite-order and zero-infinity-type characterizations.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### Commutative group structure on `Grossencharacter K 𝔪` -/

/-- The trivial Grossencharacter at modulus `𝔪`, presenting `1` with the indicator unitary weight
away from `𝔪.support` and the zero infinity type. -/
instance instOne : One (Grossencharacter K 𝔪) := ⟨ofRayClassCharacter 1⟩

/-- Unfolding identity for `1 : Grossencharacter K 𝔪`. -/
theorem one_def : (1 : Grossencharacter K 𝔪) = ofRayClassCharacter 1 := (rfl)

/-- The underlying Hecke character of the trivial Grossencharacter is `1`. -/
@[simp, grind =]
theorem toHeckeCharacter_one : (1 : Grossencharacter K 𝔪).toHeckeCharacter = 1 := by
  rw [one_def, toHeckeCharacter_ofRayClassCharacter, map_one]

/-- The unitary ideal weight of `1 : Grossencharacter K 𝔪` is the trivial weight restricted away
from `𝔪.support`. -/
@[simp, grind =]
theorem unitaryWeight_one : (1 : Grossencharacter K 𝔪).unitaryWeight =
    (1 : UnitaryIdealWeight K).restrictAway 𝔪.support 𝔪.support.finite_toSet := by
  rw [one_def, unitaryWeight_ofRayClassCharacter]
  exact Subtype.ext <| by
    rw [RayClassCharacter.val_toUnitaryIdealWeight,
      RayClassCharacter.toMultiplicativeIdealWeight_one, UnitaryIdealWeight.val_restrictAway,
      UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_restrictAway]

/-- The algebraic infinity type of the trivial Grossencharacter is `0`. -/
@[simp, grind =]
theorem infinityType_one : (1 : Grossencharacter K 𝔪).infinityType = 0 := by
  rw [one_def, infinityType_ofRayClassCharacter]

/-- The ideal shift of the trivial Grossencharacter is `0`. -/
@[simp, grind =]
theorem idealShift_one : (1 : Grossencharacter K 𝔪).idealShift = 0 := by
  rw [one_def, idealShift_ofRayClassCharacter]

/-- Pointwise multiplication of Grossencharacter presentations at a fixed modulus `𝔪`. -/
instance instMul : Mul (Grossencharacter K 𝔪) where
  mul χ ψ :=
    { toHeckeCharacter := χ.toHeckeCharacter * ψ.toHeckeCharacter
      unitaryWeight := χ.unitaryWeight * ψ.unitaryWeight
      infinityType := χ.infinityType + ψ.infinityType
      eq_one_of_mem y hy hw := by
        rw [ContinuousMonoidHom.mul_apply, χ.eq_one_of_mem y hy hw, ψ.eq_one_of_mem y hy hw,
          one_mul]
      agreesOnIdentityComponent := by
        obtain ⟨hr₁, hc₁, hk₁⟩ :=
          (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
            χ.agreesOnIdentityComponent
        obtain ⟨hr₂, hc₂, hk₂⟩ :=
          (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
            ψ.agreesOnIdentityComponent
        rw [HeckeCharacter.infinityType_mul, map_add,
          ContinuousInfinityType.agreesOnIdentityComponent_iff]
        simp [hr₁, hr₂, hc₁, hc₂, hk₁, hk₂]
      realParity_eq w hw := by
        rw [HeckeCharacter.infinityType_mul, map_add, ContinuousInfinityType.add_realParity,
          ContinuousInfinityType.add_realParity, Pi.add_apply, Pi.add_apply,
          χ.realParity_eq w hw, ψ.realParity_eq w hw]
      unitaryWeight_eq_zero I hI := by
        rw [UnitaryIdealWeight.val_mul, MultiplicativeIdealWeight.mul_apply,
          χ.unitaryWeight_eq_zero I hI, zero_mul]
      unitaryWeight_apply v hv u hu := by
        rw [UnitaryIdealWeight.val_mul, MultiplicativeIdealWeight.mul_apply,
          HeckeCharacter.unitaryPart_mul, HeckeCharacter.finiteComponent_mul,
          ContinuousMonoidHom.mul_apply, Units.val_mul,
          χ.unitaryWeight_apply v hv u hu, ψ.unitaryWeight_apply v hv u hu] }

/-- Multiplication of Grossencharacter presentations multiplies their underlying Hecke
characters. -/
@[simp, grind =]
theorem toHeckeCharacter_mul (χ ψ : Grossencharacter K 𝔪) :
    (χ * ψ).toHeckeCharacter = χ.toHeckeCharacter * ψ.toHeckeCharacter := (rfl)

/-- Multiplication of Grossencharacter presentations multiplies their unitary ideal weights. -/
@[simp, grind =]
theorem unitaryWeight_mul (χ ψ : Grossencharacter K 𝔪) :
    (χ * ψ).unitaryWeight = χ.unitaryWeight * ψ.unitaryWeight := (rfl)

/-- Multiplication of Grossencharacter presentations adds their algebraic infinity types. -/
@[simp, grind =]
theorem infinityType_mul (χ ψ : Grossencharacter K 𝔪) :
    (χ * ψ).infinityType = χ.infinityType + ψ.infinityType := (rfl)

/-- Multiplication of Grossencharacter presentations adds their ideal shifts. -/
@[simp, grind =]
theorem idealShift_mul (χ ψ : Grossencharacter K 𝔪) :
    (χ * ψ).idealShift = χ.idealShift + ψ.idealShift := by
  rw [idealShift_def, idealShift_def, idealShift_def, toHeckeCharacter_mul,
    HeckeCharacter.shift_mul, neg_add]

/-- Inversion of Grossencharacter presentations at `𝔪`: the inverse Hecke character, the conjugate
unitary ideal weight, and the negated infinity type. -/
instance instInv : Inv (Grossencharacter K 𝔪) where
  inv χ :=
    { toHeckeCharacter := χ.toHeckeCharacter⁻¹
      unitaryWeight := χ.unitaryWeight.conj
      infinityType := -χ.infinityType
      eq_one_of_mem y hy hw := by
        rw [← zpow_neg_one, ContinuousMonoidHom.zpow_apply, χ.eq_one_of_mem y hy hw, one_zpow]
      agreesOnIdentityComponent := by
        obtain ⟨hr, hc, hk⟩ :=
          (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
            χ.agreesOnIdentityComponent
        rw [HeckeCharacter.infinityType_inv, map_neg,
          ContinuousInfinityType.agreesOnIdentityComponent_iff]
        simp [hr, hc, hk]
      realParity_eq w hw := by
        rw [HeckeCharacter.infinityType_inv, map_neg, ContinuousInfinityType.neg_realParity,
          ContinuousInfinityType.neg_realParity, Pi.neg_apply, Pi.neg_apply, χ.realParity_eq w hw]
      unitaryWeight_eq_zero I hI := by
        rw [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply,
          χ.unitaryWeight_eq_zero I hI, map_zero]
      unitaryWeight_apply v hv u hu := by
        rw [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply,
          HeckeCharacter.unitaryPart_inv, HeckeCharacter.finiteComponent_inv,
          χ.unitaryWeight_apply v hv u hu]
        have hnorm : ‖(χ.toHeckeCharacter.unitaryPart.finiteComponent v u : ℂ)‖ = 1 := by
          rw [HeckeCharacter.finiteComponent_apply]; exact χ.toHeckeCharacter.norm_unitaryPart _
        rw [← Complex.inv_eq_conj hnorm]
        exact (Units.val_inv_eq_inv_val _).symm }

/-- Inversion of Grossencharacter presentations inverts the underlying Hecke character. -/
@[simp, grind =]
theorem toHeckeCharacter_inv (χ : Grossencharacter K 𝔪) :
    χ⁻¹.toHeckeCharacter = χ.toHeckeCharacter⁻¹ := (rfl)

/-- Inversion of Grossencharacter presentations conjugates the unitary ideal weight. -/
@[simp, grind =]
theorem unitaryWeight_inv (χ : Grossencharacter K 𝔪) :
    χ⁻¹.unitaryWeight = χ.unitaryWeight.conj := (rfl)

/-- Inversion of Grossencharacter presentations negates the algebraic infinity type. -/
@[simp, grind =]
theorem infinityType_inv (χ : Grossencharacter K 𝔪) :
    χ⁻¹.infinityType = -χ.infinityType := (rfl)

/-- Inversion of Grossencharacter presentations negates the ideal shift. -/
@[simp, grind =]
theorem idealShift_inv (χ : Grossencharacter K 𝔪) :
    χ⁻¹.idealShift = -χ.idealShift := by
  rw [idealShift_def, idealShift_def, toHeckeCharacter_inv, HeckeCharacter.shift_inv]

/-- Pointwise division of Grossencharacter presentations at `𝔪`. -/
instance instDiv : Div (Grossencharacter K 𝔪) := ⟨fun χ ψ ↦ χ * ψ⁻¹⟩

/-- Division of Grossencharacter presentations divides their underlying Hecke characters. -/
@[simp, grind =]
theorem toHeckeCharacter_div (χ ψ : Grossencharacter K 𝔪) :
    (χ / ψ).toHeckeCharacter = χ.toHeckeCharacter / ψ.toHeckeCharacter := by
  change (χ * ψ⁻¹).toHeckeCharacter = _
  rw [toHeckeCharacter_mul, toHeckeCharacter_inv, div_eq_mul_inv]

/-- Grossencharacter presentations at a fixed modulus `𝔪` form a commutative group, embedding into
`HeckeCharacter K` via `Grossencharacter.toHeckeCharacter`. -/
instance instCommGroup : CommGroup (Grossencharacter K 𝔪) where
  mul_assoc χ ψ ω := ext <| by
    rw [toHeckeCharacter_mul, toHeckeCharacter_mul, toHeckeCharacter_mul, toHeckeCharacter_mul]
    exact _root_.mul_assoc χ.toHeckeCharacter ψ.toHeckeCharacter ω.toHeckeCharacter
  one_mul χ := ext <| by
    rw [toHeckeCharacter_mul, toHeckeCharacter_one]; exact _root_.one_mul χ.toHeckeCharacter
  mul_one χ := ext <| by
    rw [toHeckeCharacter_mul, toHeckeCharacter_one]; exact _root_.mul_one χ.toHeckeCharacter
  inv_mul_cancel χ := ext <| by
    rw [toHeckeCharacter_mul, toHeckeCharacter_inv, toHeckeCharacter_one]
    exact _root_.inv_mul_cancel χ.toHeckeCharacter
  div_eq_mul_inv _ _ := rfl
  mul_comm χ ψ := ext <| by
    rw [toHeckeCharacter_mul, toHeckeCharacter_mul]
    exact _root_.mul_comm χ.toHeckeCharacter ψ.toHeckeCharacter

/-- Forgetful monoid homomorphism from `Grossencharacter K 𝔪` to `HeckeCharacter K`. -/
def toHeckeCharacterHom : Grossencharacter K 𝔪 →* HeckeCharacter K :=
  ⟨⟨toHeckeCharacter, toHeckeCharacter_one⟩, toHeckeCharacter_mul⟩

/-- Unfolding identity for `toHeckeCharacterHom`. -/
theorem toHeckeCharacterHom_def :
    (toHeckeCharacterHom : Grossencharacter K 𝔪 →* HeckeCharacter K) =
      ⟨⟨toHeckeCharacter, toHeckeCharacter_one⟩, toHeckeCharacter_mul⟩ := (rfl)

/-- Evaluating `toHeckeCharacterHom` returns the underlying Hecke character. -/
@[simp, grind =]
theorem toHeckeCharacterHom_apply (χ : Grossencharacter K 𝔪) :
    toHeckeCharacterHom χ = χ.toHeckeCharacter := (rfl)

/-- Natural-number powers commute with `toHeckeCharacter`. -/
@[simp, grind =]
theorem toHeckeCharacter_pow (χ : Grossencharacter K 𝔪) (n : ℕ) :
    (χ ^ n).toHeckeCharacter = χ.toHeckeCharacter ^ n := map_pow toHeckeCharacterHom χ n

/-- Integer powers commute with `toHeckeCharacter`. -/
@[simp, grind =]
theorem toHeckeCharacter_zpow (χ : Grossencharacter K 𝔪) (n : ℤ) :
    (χ ^ n).toHeckeCharacter = χ.toHeckeCharacter ^ n := map_zpow toHeckeCharacterHom χ n

/-- Natural-number powers scale `infinityType` by natural scalar multiplication. -/
@[simp, grind =]
theorem infinityType_pow (χ : Grossencharacter K 𝔪) (n : ℕ) :
    (χ ^ n).infinityType = n • χ.infinityType := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, infinityType_mul, ih, succ_nsmul]

/-- Integer powers scale `infinityType` by integer scalar multiplication. -/
@[simp, grind =]
theorem infinityType_zpow (χ : Grossencharacter K 𝔪) (n : ℤ) :
    (χ ^ n).infinityType = n • χ.infinityType := by
  cases n with
  | ofNat n => simp [infinityType_pow]
  | negSucc n => rw [zpow_negSucc, infinityType_inv, infinityType_pow, negSucc_zsmul]

/-- Natural-number powers scale `idealShift` multiplicatively. -/
@[simp, grind =]
theorem idealShift_pow (χ : Grossencharacter K 𝔪) (n : ℕ) :
    (χ ^ n).idealShift = n * χ.idealShift := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, idealShift_mul, ih, Nat.cast_succ]; ring

/-- Integer powers scale `idealShift` multiplicatively. -/
@[simp, grind =]
theorem idealShift_zpow (χ : Grossencharacter K 𝔪) (n : ℤ) :
    (χ ^ n).idealShift = n * χ.idealShift := by
  cases n with
  | ofNat n => simp [idealShift_pow]
  | negSucc n => rw [zpow_negSucc, idealShift_inv, idealShift_pow, Int.cast_negSucc]; ring

/-- Presentation of ray class characters at `𝔪` bundled as a monoid homomorphism into
`Grossencharacter K 𝔪`. -/
def ofRayClassCharacterHom : RayClassCharacter 𝔪 →* Grossencharacter K 𝔪 :=
  ⟨⟨ofRayClassCharacter, one_def.symm⟩, fun _ _ ↦ ext (by simp)⟩

/-- Unfolding identity for `ofRayClassCharacterHom`. -/
theorem ofRayClassCharacterHom_def :
    (ofRayClassCharacterHom : RayClassCharacter 𝔪 →* Grossencharacter K 𝔪) =
      ⟨⟨ofRayClassCharacter, one_def.symm⟩, fun _ _ ↦ ext (by simp)⟩ := (rfl)

/-- Evaluating `ofRayClassCharacterHom` applies `ofRayClassCharacter`. -/
@[simp, grind =]
theorem ofRayClassCharacterHom_apply (η : RayClassCharacter 𝔪) :
    ofRayClassCharacterHom η = ofRayClassCharacter η := (rfl)

/-- Distinct ray class characters at `𝔪` define distinct Grossencharacter presentations. -/
theorem ofRayClassCharacter_injective :
    Function.Injective (ofRayClassCharacter : RayClassCharacter 𝔪 → Grossencharacter K 𝔪) :=
  fun _ _ h ↦ HeckeCharacter.ofRayClassCharacter_injective 𝔪
    (by simpa using congrArg Grossencharacter.toHeckeCharacter h)

/-- Presenting the trivial ray class character gives `1 : Grossencharacter K 𝔪`. -/
@[simp, grind =]
theorem ofRayClassCharacter_one : ofRayClassCharacter (1 : RayClassCharacter 𝔪) = 1 := one_def.symm

/-- Presenting a product of ray class characters multiplies their Grossencharacter presentations. -/
@[simp, grind =]
theorem ofRayClassCharacter_mul (η₁ η₂ : RayClassCharacter 𝔪) :
    ofRayClassCharacter (η₁ * η₂) = ofRayClassCharacter η₁ * ofRayClassCharacter η₂ :=
  map_mul ofRayClassCharacterHom η₁ η₂

/-- Presenting the inverse of a ray class character inverts its Grossencharacter presentation. -/
@[simp, grind =]
theorem ofRayClassCharacter_inv (η : RayClassCharacter 𝔪) :
    ofRayClassCharacter η⁻¹ = (ofRayClassCharacter η)⁻¹ := map_inv ofRayClassCharacterHom η

/-! ### Finite-order and zero-infinity-type characterizations -/

private lemma toHeckeCharacter_ofFiniteIdele_eq_one (χ : Grossencharacter K 𝔪) {𝔮 : Modulus K}
    (hfin : 𝔪.finitePart = 𝔮.finitePart) {x : IdeleGroup (𝓞 K) K}
    (hx : x ∈ ideleCongruenceSubgroup 𝔮) :
    χ.toHeckeCharacter
      (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K x))) =
      1 := by
  have hcoord (v : HeightOneSpectrum (𝓞 K)) :
      v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K x)) = v.ideleFiniteCoord x := by
    have h := congrArg v.ideleFiniteCoord (IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x)
    simpa only [map_mul, map_prod, HeightOneSpectrum.ideleFiniteCoord_ofCompletion,
      Finset.prod_const_one, one_mul] using h
  refine χ.eq_one_of_mem _ ?_ (fun w ↦ InfinitePlace.ideleInfiniteCoord_ofFiniteIdele w _)
  refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ ?_, fun v _ ↦ ?_, fun _ _ ↦ by simp⟩
  · rw [hcoord]; exact ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hx v
  · rw [hcoord, Modulus.exponent_def, hfin, ← Modulus.exponent_def]
    exact ideleCongruenceSubgroup.valued_ideleFiniteCoord_sub_one_le hx

private lemma mem_range_ofRayClassCharacter_narrow_of_infiniteComponent (χ : Grossencharacter K 𝔪)
    (hinf : ∀ x ∈ ideleCongruenceSubgroup
        ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, (narrowModulus K).infinitePart⟩,
      ∀ w : InfinitePlace K, χ.toHeckeCharacter.infiniteComponent w (w.ideleInfiniteCoord x) = 1) :
    χ.toHeckeCharacter ∈ (HeckeCharacter.ofRayClassCharacter
      ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, (narrowModulus K).infinitePart⟩).range := by
  classical
  let 𝔫 : Modulus K := ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, (narrowModulus K).infinitePart⟩
  refine HeckeCharacter.mem_range_ofRayClassCharacter_iff.mpr fun c hc ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc
  rw [← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x, QuotientGroup.mk'_apply,
    QuotientGroup.mk_mul, MonoidHom.mem_ker, map_mul]
  have hfin := toHeckeCharacter_ofFiniteIdele_eq_one (𝔮 := 𝔫) χ rfl hx
  have harch : χ.toHeckeCharacter
      (QuotientGroup.mk (∏ w : InfinitePlace K,
        IdeleGroup.ofCompletion (𝓞 K) K w (w.ideleInfiniteCoord x))) = 1 := by
    rw [QuotientGroup.mk_prod, map_prod]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    rw [← IdeleClassGroup.ofCompletion_apply, ← HeckeCharacter.infiniteComponent_apply]
    exact hinf x hx w
  change χ.toHeckeCharacter _ * χ.toHeckeCharacter _ = 1
  rw [harch, hfin, one_mul]

private lemma isFiniteOrder_of_infinityType_eq_zero (χ : Grossencharacter K 𝔪)
    (h0 : χ.infinityType = 0) : χ.toHeckeCharacter.IsFiniteOrder := by
  have hag := χ.agreesOnIdentityComponent
  rw [h0, map_zero, ContinuousInfinityType.agreesOnIdentityComponent_iff] at hag
  obtain ⟨hr, hc, hk⟩ := hag
  obtain ⟨η, hη⟩ := mem_range_ofRayClassCharacter_narrow_of_infiniteComponent χ fun x hx w ↦ by
    rcases w.isReal_or_isComplex with hw | hw
    · have hpos := ideleCongruenceSubgroup.extensionEmbeddingOfIsReal_pos hx (w := ⟨w, hw⟩)
        (mem_narrowModulus_infinitePart ⟨w, hw⟩)
      let r : ℝˣ := Units.mapContinuousMulEquiv
        (InfinitePlace.Completion.continuousMulEquivRealOfIsReal hw) (w.ideleInfiniteCoord x)
      have hr_pos : 0 < (r : ℝ) := by simpa [r] using hpos
      have heq := χ.toHeckeCharacter.realComponent_apply ⟨w, hw⟩ r
      rw [ContinuousMulEquiv.symm_apply_apply] at heq
      rw [← heq, χ.toHeckeCharacter.realComponent_eq, hr]
      exact Units.ext <| by
        rw [coe_realUnitsCharacter_apply, ContinuousInfinityType.zero_realExponent, Pi.zero_apply,
          Complex.cpow_zero, one_mul, sign_pos hr_pos, SignType.coe_one, one_pow, Units.val_one]
    · let z : ℂˣ := Units.mapContinuousMulEquiv
        (InfinitePlace.Completion.continuousMulEquivComplexOfIsComplex hw) (w.ideleInfiniteCoord x)
      have heq := χ.toHeckeCharacter.complexComponent_apply ⟨w, hw⟩ z
      rw [ContinuousMulEquiv.symm_apply_apply] at heq
      rw [← heq, χ.toHeckeCharacter.complexComponent_eq, hc, hk]
      exact Units.ext (by simp)
  exact hη ▸ HeckeCharacter.isFiniteOrder_ofRayClassCharacter η

/-- **Finite-order Grossencharacters are exactly ray class characters.** A presentation `χ` at
modulus `𝔪` has a finite-order underlying Hecke character if and only if `χ` is presented by a ray
class character of `𝔪`. -/
@[simp, grind =]
theorem isFiniteOrder_toHeckeCharacter_iff {χ : Grossencharacter K 𝔪} :
    χ.toHeckeCharacter.IsFiniteOrder ↔
      χ ∈ Set.range (ofRayClassCharacter : RayClassCharacter 𝔪 → Grossencharacter K 𝔪) := by
  refine ⟨fun hfin ↦ ?_, ?_⟩
  · have h0 : χ.infinityType = 0 := by
      obtain ⟨ε, hε⟩ := HeckeCharacter.exists_finiteOrderInfinityType hfin
      refine AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mp
        (χ.agreesOnIdentityComponent.symm.trans ?_)
      rw [hε, map_zero,
        ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
      exact ⟨ε, (zero_add _).symm⟩
    have hconn := (HeckeCharacter.isFiniteOrder_iff_connectedComponentOfOne_le_ker _).mp hfin
    have hmem_univ := mem_range_ofRayClassCharacter_narrow_of_infiniteComponent χ fun x hx w ↦ by
      rw [HeckeCharacter.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]
      exact hconn (Subgroup.map_connectedComponentOfOne_le (f := QuotientGroup.mk' _)
        QuotientGroup.continuous_mk
        ⟨_, ofCompletion_mem_connectedComponentOfOne w _ fun hw ↦
          ideleCongruenceSubgroup.extensionEmbeddingOfIsReal_pos hx (w := ⟨w, hw⟩)
            (mem_narrowModulus_infinitePart ⟨w, hw⟩), rfl⟩)
    have hdvd : χ.toHeckeCharacter.conductor hfin ∣ 𝔪 := by
      refine Modulus.dvd_iff.mpr ⟨?_, fun w hw ↦ ?_⟩
      · exact (Modulus.dvd_iff.mp ((HeckeCharacter.conductor_dvd_iff hfin).mpr hmem_univ)).1
      · by_contra hw𝔪
        have hpar := χ.realParity_eq w hw𝔪
        rw [h0, map_zero, ContinuousInfinityType.zero_realParity, Pi.zero_apply] at hpar
        exact zero_ne_one (hpar ▸ (HeckeCharacter.mem_conductor_infinitePart_iff hfin w).mp hw)
    obtain ⟨η, hη⟩ := (HeckeCharacter.conductor_dvd_iff hfin).mp hdvd
    exact ⟨η, ext (by rw [toHeckeCharacter_ofRayClassCharacter, hη])⟩
  · rintro ⟨η, rfl⟩
    rw [toHeckeCharacter_ofRayClassCharacter]
    exact HeckeCharacter.isFiniteOrder_ofRayClassCharacter η

/-- **Vanishing of the algebraic infinity type characterizes finite order.** A Grossencharacter `χ`
has zero algebraic infinity type if and only if its Hecke character has finite order. -/
theorem infinityType_eq_zero_iff {χ : Grossencharacter K 𝔪} :
    χ.infinityType = 0 ↔ χ.toHeckeCharacter.IsFiniteOrder := by
  refine ⟨isFiniteOrder_of_infinityType_eq_zero χ, fun hfin ↦ ?_⟩
  obtain ⟨η, rfl⟩ := isFiniteOrder_toHeckeCharacter_iff.mp hfin
  exact infinityType_ofRayClassCharacter η

/-- **Zero infinity type characterizes ray-class presentations.** A Grossencharacter `χ` at modulus
`𝔪` has `χ.infinityType = 0` if and only if `χ` lies in the range of `ofRayClassCharacter`. -/
theorem infinityType_eq_zero_iff_mem_range_ofRayClassCharacter {χ : Grossencharacter K 𝔪} :
    χ.infinityType = 0 ↔
      χ ∈ Set.range (ofRayClassCharacter : RayClassCharacter 𝔪 → Grossencharacter K 𝔪) :=
  infinityType_eq_zero_iff.trans isFiniteOrder_toHeckeCharacter_iff

end TauCeti.LFunctions.Grossencharacter
