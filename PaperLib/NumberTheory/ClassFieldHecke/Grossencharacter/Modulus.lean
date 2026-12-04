module

public import PaperLib.NumberTheory.ClassFieldHecke.Grossencharacter.Basic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange

import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Purity
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility

/-!
# Grossencharacter Norm Powers, Modulus Induction, Base Change, and CM Purity

This module develops the analytic and functorial operations on algebraic Grossencharacter
presentations `TauCeti.LFunctions.Grossencharacter K 𝔪` built on top of
`PaperLib.NumberTheory.ClassFieldHecke.Grossencharacter.Basic`:

1. **Integral norm powers and Dedekind zeta specialization**: `Grossencharacter.normPowInt` (along
   with `normPowEven` and `normPowNarrow`) supplies infinite-order presentations whose presented
   $L$-functions at moduli of empty finite support translate `dedekindZetaC K`.
2. **Modulus induction and Euler-factor deletion**: for $\mathfrak{m} \mid \mathfrak{n}$,
   `Grossencharacter.induced` restricts `unitaryWeight` away from $\mathfrak{n}$ and multiplies
   `lFunctionC` by `Grossencharacter.eulerCorrection` on $\mathrm{Re}(s) > 1 + \sigma$ and as
   punctured germs at every $s \in \mathbb{C}$.
3. **Base change of shifts and unitary parts**: `HeckeCharacter.baseChange` preserves `normPow` and
   `shift` and commutes with `unitaryPart`.
4. **CM-field purity**: over a CM field $K$, complex conjugation of embeddings agrees with
   precomposition by `NumberField.IsCMField.complexConj K`, giving intrinsic purity weights for
   algebraic Hecke characters and Grossencharacters.

## Main declarations

* `TauCeti.LFunctions.Grossencharacter.normPowInt`,
  `TauCeti.LFunctions.Grossencharacter.normPowEven`,
  `TauCeti.LFunctions.Grossencharacter.normPowNarrow`,
  `TauCeti.LFunctions.Grossencharacter.not_isFiniteOrder_normPowInt`,
  `TauCeti.LFunctions.Grossencharacter.lFunctionC_normPowInt_of_support_eq_empty`: integral
  norm-power Grossencharacters, infinite-order separation, and shifted Dedekind zeta identity.
* `TauCeti.LFunctions.Grossencharacter.induced`,
  `TauCeti.LFunctions.Grossencharacter.eulerCorrection`,
  `TauCeti.LFunctions.Grossencharacter.lFunctionC_induced`,
  `TauCeti.LFunctions.Grossencharacter.lFunctionC_induced_eventuallyEq`: modulus induction, deleted
  Euler factors, and half-plane and germ identities for `Grossencharacter.lFunctionC`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.baseChange_normPow`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.shift_baseChange`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.unitaryPart_baseChange`: base-change laws.
* `TauCeti.GlobalNumberFields.conjugate_eq_comp_complexConj`,
  `TauCeti.GlobalNumberFields.AlgebraicInfinityType.forall_add_conjugate_eq_iff_complexConj`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.exists_weight_complexConj`,
  `TauCeti.LFunctions.Grossencharacter.exists_weight_complexConj`: intrinsic CM-field purity.
-/

public section
noncomputable section

open Filter Set IsDedekindDomain NumberField
open scoped NumberField NNReal Topology

namespace TauCeti

private lemma meromorphicNFAt_add_const {f : ℂ → ℂ} {c z : ℂ} (hf : MeromorphicNFAt f (z + c)) :
    MeromorphicNFAt (fun w ↦ f (w + c)) z := by
  have hcont : ContinuousAt (fun w : ℂ ↦ w + c) z := by fun_prop
  rcases hf with h0 | ⟨n, g, hga, hgne, hev⟩
  · exact .inl (hcont.tendsto.eventually h0)
  · refine .inr ⟨n, fun w ↦ g (w + c), hga.comp (f := fun w ↦ w + c) (by fun_prop), hgne, ?_⟩
    filter_upwards [hcont.tendsto.eventually hev] with w hw
    simpa [add_sub_add_right_eq_sub] using hw

private lemma meromorphicContinuation_add_real (σ c : ℝ) (f : ℂ → ℂ) (s : ℂ) :
    meromorphicContinuation (σ - c) (fun z ↦ f (z + c)) s =
      meromorphicContinuation σ f (s + c) := by
  by_cases hex : ∃ g : ℂ → ℂ, MeromorphicNFOn g univ ∧ EqOn g f {z | σ < z.re}
  · obtain ⟨g, hgNF, hgeq⟩ := hex
    rw [meromorphicContinuation_eq hgNF hgeq,
      meromorphicContinuation_eq (fun _ _ ↦ meromorphicNFAt_add_const (hgNF (mem_univ _))) ?_]
    intro z hz
    refine hgeq ?_
    simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hz ⊢
    linarith
  · rw [meromorphicContinuation_of_not_exists hex, meromorphicContinuation_of_not_exists]
    · rfl
    · rintro ⟨g', hg'NF, hg'eq⟩
      refine hex ⟨fun z ↦ g' (z + (-c : ℂ)),
        fun _ _ ↦ meromorphicNFAt_add_const (hg'NF (mem_univ _)), fun z hz ↦ ?_⟩
      have hz' : z + (-c : ℂ) ∈ {w : ℂ | σ - c < w.re} := by
        simp only [mem_ofPred_eq, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hz ⊢
        linarith
      simpa [add_neg_cancel_right] using hg'eq hz'

namespace LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 𝔬 : Modulus K}

/-! ### Integral norm-power Grossencharacters and Dedekind zeta specialization -/

/-- **Integral norm-power Grossencharacter** presenting `c ↦ ‖c‖ ^ m` (`m : ℤ`) at modulus `𝔪`,
provided `m` is even whenever a real place lies outside `𝔪.infinitePart`. -/
def normPowInt (𝔪 : Modulus K) (m : ℤ)
    (hm : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.infinitePart → Even m) :
    Grossencharacter K 𝔪 where
  toHeckeCharacter := HeckeCharacter.normPow K m
  unitaryWeight := (1 : UnitaryIdealWeight K).restrictAway 𝔪.support 𝔪.support.finite_toSet
  infinityType := fun _ ↦ m
  eq_one_of_mem y hy hw := by
    apply Units.ext
    rw [HeckeCharacter.normPow_apply, Units.val_one, ideleClassNorm_mk]
    have hnorm : ((ideleNorm y : ℝ≥0) : ℝ) = 1 := by
      rw [coe_ideleNorm]
      have hinf : (∏ w : InfinitePlace K,
          InfinitePlace.completionNormalizedAbsValue w (w.ideleInfiniteCoord y)) = 1 :=
        Finset.prod_eq_one fun w _ ↦ by simp [hw w]
      have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ‖(v.ideleFiniteCoord y : v.adicCompletion K)‖) = 1 := by
        refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
        rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v (v.ideleFiniteCoord y).ne_zero,
          ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hy v, WithZero.log_one, zpow_zero]
      rw [hinf, hfin, one_mul]
    rw [hnorm, Complex.ofReal_one, Complex.one_cpow]
  agreesOnIdentityComponent := by
    rw [HeckeCharacter.infinityType_normPow, ContinuousInfinityType.agreesOnIdentityComponent_iff]
    exact ⟨funext fun _ ↦ by simp, funext fun _ ↦ by simp [two_mul], funext fun _ ↦ by simp⟩
  realParity_eq w hw := by
    rw [HeckeCharacter.infinityType_normPow, AlgebraicInfinityType.toContinuous_realParity]
    exact (ZMod.intCast_eq_zero_iff_even.mpr (hm w hw)).symm
  unitaryWeight_eq_zero I hI := by
    rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply]
    have hnot : ¬ Ideal.IsPrimeTo I 𝔪.support :=
      fun h ↦ hI (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h))
    simp [hnot]
  unitaryWeight_apply v hv _ _ := by
    have hv' : Ideal.IsPrimeTo v.asIdeal 𝔪.support :=
      Ideal.isPrimeTo_asIdeal_iff.mpr ((𝔪.mem_support_iff v).not.mpr hv)
    have hunitary : (HeckeCharacter.normPow K (m : ℂ)).unitaryPart = 1 := by
      rw [HeckeCharacter.unitaryPart_def, HeckeCharacter.shift_normPow, Complex.intCast_re,
        Complex.ofReal_intCast, ← HeckeCharacter.normPow_add, add_neg_cancel,
        HeckeCharacter.normPow_zero]
    rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
      ite_eq_left hv', UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply,
      ite_eq_right v.ne_bot, hunitary, HeckeCharacter.finiteComponent_one,
      ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one]

/-- Underlying Hecke character of `normPowInt 𝔪 m hm`. -/
@[simp, grind =]
theorem toHeckeCharacter_normPowInt (𝔪 : Modulus K) (m : ℤ)
    (hm : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.infinitePart → Even m) :
    (normPowInt 𝔪 m hm).toHeckeCharacter = HeckeCharacter.normPow K m := (rfl)

/-- Unitary ideal weight of `normPowInt 𝔪 m hm`, restricted away from `𝔪.support`. -/
@[simp, grind =]
theorem unitaryWeight_normPowInt (𝔪 : Modulus K) (m : ℤ)
    (hm : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.infinitePart → Even m) :
    (normPowInt 𝔪 m hm).unitaryWeight =
      (1 : UnitaryIdealWeight K).restrictAway 𝔪.support 𝔪.support.finite_toSet := (rfl)

/-- Algebraic infinity type of `normPowInt 𝔪 m hm`, constant with value `m`. -/
@[simp, grind =]
theorem infinityType_normPowInt (𝔪 : Modulus K) (m : ℤ)
    (hm : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.infinitePart → Even m) :
    (normPowInt 𝔪 m hm).infinityType = fun _ ↦ m := (rfl)

/-- Ideal shift of `normPowInt 𝔪 m hm`, equal to `-m`. -/
@[simp, grind =]
theorem idealShift_normPowInt (𝔪 : Modulus K) (m : ℤ)
    (hm : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.infinitePart → Even m) :
    (normPowInt 𝔪 m hm).idealShift = -m := by
  rw [idealShift_def, toHeckeCharacter_normPowInt, HeckeCharacter.shift_normPow,
    Complex.intCast_re]

/-- **A nonzero integral norm-power Grossencharacter has infinite order**, hence does not come from
any ray class character. -/
theorem not_isFiniteOrder_normPowInt (𝔪 : Modulus K) {m : ℤ} (hm0 : m ≠ 0)
    (hm : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.infinitePart → Even m) :
    ¬ (normPowInt 𝔪 m hm).toHeckeCharacter.IsFiniteOrder := by
  rw [toHeckeCharacter_normPowInt, HeckeCharacter.isFiniteOrder_normPow_iff, Int.cast_eq_zero]
  exact hm0

/-- Even integral powers of the idele class norm define Grossencharacter presentations at **every**
modulus `𝔪`, without real-place hypotheses. -/
def normPowEven (𝔪 : Modulus K) {m : ℤ} (hm : Even m) : Grossencharacter K 𝔪 :=
  normPowInt 𝔪 m fun _ _ ↦ hm

/-- Unfolding identity for `normPowEven`. -/
theorem normPowEven_def (𝔪 : Modulus K) {m : ℤ} (hm : Even m) :
    normPowEven 𝔪 hm = normPowInt 𝔪 m fun _ _ ↦ hm := (rfl)

/-- Underlying Hecke character of `normPowEven 𝔪 hm`. -/
@[simp, grind =]
theorem toHeckeCharacter_normPowEven (𝔪 : Modulus K) {m : ℤ} (hm : Even m) :
    (normPowEven 𝔪 hm).toHeckeCharacter = HeckeCharacter.normPow K m := (rfl)

/-- Algebraic infinity type of `normPowEven 𝔪 hm`, constant with value `m`. -/
@[simp, grind =]
theorem infinityType_normPowEven (𝔪 : Modulus K) {m : ℤ} (hm : Even m) :
    (normPowEven 𝔪 hm).infinityType = fun _ ↦ m := (rfl)

/-- Ideal shift of `normPowEven 𝔪 hm`, equal to `-m`. -/
@[simp, grind =]
theorem idealShift_normPowEven (𝔪 : Modulus K) {m : ℤ} (hm : Even m) :
    (normPowEven 𝔪 hm).idealShift = -m := idealShift_normPowInt 𝔪 m _

/-- Every Grossencharacter group `Grossencharacter K 𝔪` is nontrivial, witnessed by the genuine
infinite-order algebraic character `normPowEven 𝔪 even_two` outside
`Set.range ofRayClassCharacter`. -/
instance instNontrivial : Nontrivial (Grossencharacter K 𝔪) := by
  refine ⟨⟨1, normPowEven 𝔪 even_two,
    fun h ↦ not_isFiniteOrder_normPowInt 𝔪 two_ne_zero (fun _ _ ↦ even_two) ?_⟩⟩
  rw [← normPowEven_def, ← h, toHeckeCharacter_one]
  exact IsOfFinOrder.one

variable (K) in
/-- At `narrowModulus K` (whose infinite part contains every real place), **every** integer `m : ℤ`
defines a norm-power Grossencharacter `normPowNarrow K m`. -/
def normPowNarrow (m : ℤ) : Grossencharacter K (narrowModulus K) :=
  normPowInt (narrowModulus K) m fun w hw ↦ (hw (mem_narrowModulus_infinitePart w)).elim

variable (K) in
/-- Unfolding identity for `normPowNarrow`. -/
theorem normPowNarrow_def (m : ℤ) :
    normPowNarrow K m =
      normPowInt (narrowModulus K) m fun w hw ↦ (hw (mem_narrowModulus_infinitePart w)).elim :=
  (rfl)

/-- Underlying Hecke character of `normPowNarrow K m`. -/
@[simp, grind =]
theorem toHeckeCharacter_normPowNarrow (m : ℤ) :
    (normPowNarrow K m).toHeckeCharacter = HeckeCharacter.normPow K m := (rfl)

/-- Algebraic infinity type of `normPowNarrow K m`, constant with value `m`. -/
@[simp, grind =]
theorem infinityType_normPowNarrow (m : ℤ) :
    (normPowNarrow K m).infinityType = fun _ ↦ m := (rfl)

/-- Ideal shift of `normPowNarrow K m`, equal to `-m`. -/
@[simp, grind =]
theorem idealShift_normPowNarrow (m : ℤ) :
    (normPowNarrow K m).idealShift = -m := idealShift_normPowInt (narrowModulus K) m _

/-- **The presented $L$-function of an unramified integral norm power is a translated Dedekind zeta
function.** Whenever `𝔪.support = ∅`, `(normPowInt 𝔪 m hm).lFunctionC s = dedekindZetaC K (s + m)`
at every `s : ℂ`. -/
theorem lFunctionC_normPowInt_of_support_eq_empty (𝔪 : Modulus K) (h𝔪 : 𝔪.support = ∅) (m : ℤ)
    (hm : ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.infinitePart → Even m) (s : ℂ) :
    (normPowInt 𝔪 m hm).lFunctionC s = dedekindZetaC K (s + m) := by
  have hw : (normPowInt 𝔪 m hm).unitaryWeight = 1 := by simp [normPowInt, h𝔪]
  have h1 : (1 : ℝ) + -(m : ℝ) = 1 - (m : ℝ) := (sub_eq_add_neg 1 (m : ℝ)).symm
  rw [lFunctionC_def, idealShift_normPowInt, hw, UnitaryIdealWeight.toIdealArithmeticFunction_one,
    dedekindZetaC_def, h1]
  have hcongr : meromorphicContinuation (1 - (m : ℝ))
      (fun z ↦ LSeries (normCoeff K (1 : IdealArithmeticFunction K)) (z - ((-m : ℝ) : ℂ))) =
      meromorphicContinuation (1 - (m : ℝ))
        (fun z ↦ NumberField.dedekindZeta K (z + ((m : ℝ) : ℂ))) :=
    meromorphicContinuation_congr fun _ _ ↦ by
      rw [← dedekindZeta_eq_LSeries_normCoeff_one, Complex.ofReal_neg, sub_neg_eq_add]
  rw [hcongr, meromorphicContinuation_add_real 1 (m : ℝ) (NumberField.dedekindZeta K) s,
    Complex.ofReal_intCast]

/-- At `Modulus.one K`, `normPowEven` has presented $L$-function `dedekindZetaC K (s + m)`. -/
@[simp, grind =]
theorem lFunctionC_normPowEven_one {m : ℤ} (hm : Even m) (s : ℂ) :
    (normPowEven (Modulus.one K) hm).lFunctionC s = dedekindZetaC K (s + m) :=
  lFunctionC_normPowInt_of_support_eq_empty (Modulus.one K) Modulus.support_one m _ s

/-- At `narrowModulus K`, `normPowNarrow K m` has presented $L$-function `dedekindZetaC K (s + m)`
for every integer `m : ℤ`. -/
@[simp, grind =]
theorem lFunctionC_normPowNarrow (m : ℤ) (s : ℂ) :
    (normPowNarrow K m).lFunctionC s = dedekindZetaC K (s + m) :=
  lFunctionC_normPowInt_of_support_eq_empty (narrowModulus K) narrowModulus_support m _ s

/-! ### Modulus induction and Euler-factor deletion -/

/-- **Modulus induction for Grossencharacters**: when `𝔪 ∣ 𝔫`, a presentation at `𝔪` induces a
presentation of the same Hecke character and infinity type at `𝔫` by restricting its unitary ideal
weight away from `𝔫.support`. -/
def induced (h : 𝔪 ∣ 𝔫) : Grossencharacter K 𝔪 →* Grossencharacter K 𝔫 where
  toFun χ :=
    { toHeckeCharacter := χ.toHeckeCharacter
      unitaryWeight := χ.unitaryWeight.restrictAway 𝔫.support 𝔫.support.finite_toSet
      infinityType := χ.infinityType
      eq_one_of_mem y hy hw := χ.eq_one_of_mem y (ideleCongruenceSubgroup_antitone h hy) hw
      agreesOnIdentityComponent := χ.agreesOnIdentityComponent
      realParity_eq w hw := χ.realParity_eq w fun hw𝔪 ↦ hw ((Modulus.dvd_iff.mp h).2 hw𝔪)
      unitaryWeight_eq_zero I hI := by
        rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply]
        have hnot : ¬ Ideal.IsPrimeTo I 𝔫.support :=
          fun h' ↦ hI (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h'))
        simp [hnot]
      unitaryWeight_apply v hv u hu := by
        have hv𝔫 : Ideal.IsPrimeTo v.asIdeal 𝔫.support :=
          Ideal.isPrimeTo_asIdeal_iff.mpr ((𝔫.mem_support_iff v).not.mpr hv)
        have hv𝔪 : ¬ v.asIdeal ∣ 𝔪.finitePart := fun h𝔪 ↦ hv (h𝔪.trans (Modulus.dvd_iff.mp h).1)
        rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
          ite_eq_left hv𝔫, χ.unitaryWeight_apply v hv𝔪 u hu] }
  map_one' := ext <| by
    change (1 : Grossencharacter K 𝔪).toHeckeCharacter =
      (1 : Grossencharacter K 𝔫).toHeckeCharacter
    rw [toHeckeCharacter_one, toHeckeCharacter_one]
  map_mul' _ _ := ext rfl

/-- Modulus induction preserves the underlying Hecke character. -/
@[simp, grind =]
theorem toHeckeCharacter_induced (h : 𝔪 ∣ 𝔫) (χ : Grossencharacter K 𝔪) :
    (induced h χ).toHeckeCharacter = χ.toHeckeCharacter := (rfl)

/-- Modulus induction restricts the unitary ideal weight away from `𝔫.support`. -/
@[simp, grind =]
theorem unitaryWeight_induced (h : 𝔪 ∣ 𝔫) (χ : Grossencharacter K 𝔪) :
    (induced h χ).unitaryWeight =
      χ.unitaryWeight.restrictAway 𝔫.support 𝔫.support.finite_toSet := (rfl)

/-- Modulus induction preserves the algebraic infinity type. -/
@[simp, grind =]
theorem infinityType_induced (h : 𝔪 ∣ 𝔫) (χ : Grossencharacter K 𝔪) :
    (induced h χ).infinityType = χ.infinityType := (rfl)

/-- Modulus induction preserves the ideal shift. -/
@[simp, grind =]
theorem idealShift_induced (h : 𝔪 ∣ 𝔫) (χ : Grossencharacter K 𝔪) :
    (induced h χ).idealShift = χ.idealShift := by
  rw [idealShift_def, idealShift_def, toHeckeCharacter_induced]

/-- Inducing a Grossencharacter along `𝔪 ∣ 𝔪` is the identity. -/
@[simp, grind =]
theorem induced_refl (χ : Grossencharacter K 𝔪) :
    induced (Modulus.dvd_refl 𝔪) χ = χ := ext rfl

/-- Modulus induction is transitive along `𝔪 ∣ 𝔫 ∣ 𝔬`. -/
@[simp, grind =]
theorem induced_trans (h₁ : 𝔪 ∣ 𝔫) (h₂ : 𝔫 ∣ 𝔬) (χ : Grossencharacter K 𝔪) :
    induced h₂ (induced h₁ χ) = induced (Modulus.dvd_trans h₁ h₂) χ := ext rfl

/-- Inducing a Grossencharacter to a multiple modulus is injective. -/
theorem induced_injective (h : 𝔪 ∣ 𝔫) :
    Function.Injective (induced h : Grossencharacter K 𝔪 → Grossencharacter K 𝔫) :=
  fun _ _ hχψ ↦ ext (by simpa using congrArg Grossencharacter.toHeckeCharacter hχψ)

/-- Modulus induction of Grossencharacters is compatible with `RayClassCharacter.induced`. -/
@[simp, grind =]
theorem induced_ofRayClassCharacter (h : 𝔪 ∣ 𝔫) (η : RayClassCharacter 𝔪) :
    induced h (ofRayClassCharacter η) = ofRayClassCharacter (η.induced h) := ext <| by simp

/-- **The Euler factors deleted by inducing a Grossencharacter `χ` at `𝔪` to `𝔫`**:
`∏ 𝔭 ∈ 𝔫.support \ 𝔪.support, (1 - χ.unitaryWeight.1 𝔭.asIdeal * N(𝔭) ^ (χ.idealShift - s))`. -/
def eulerCorrection (χ : Grossencharacter K 𝔪) (𝔫 : Modulus K) (s : ℂ) : ℂ :=
  let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
  ∏ 𝔭 ∈ 𝔫.support \ 𝔪.support,
    (1 - χ.unitaryWeight.1 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s))

/-- Defining product formula for `Grossencharacter.eulerCorrection`. -/
theorem eulerCorrection_def [DecidableEq (HeightOneSpectrum (𝓞 K))]
    (χ : Grossencharacter K 𝔪) (𝔫 : Modulus K) (s : ℂ) :
    χ.eulerCorrection 𝔫 s = ∏ 𝔭 ∈ 𝔫.support \ 𝔪.support,
      (1 - χ.unitaryWeight.1 𝔭.asIdeal *
        (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s)) := by
  change (let _ : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _
    ∏ 𝔭 ∈ 𝔫.support \ 𝔪.support, _) = _
  rw [Subsingleton.elim (Classical.decEq (HeightOneSpectrum (𝓞 K))) ‹_›]

/-- Because `χ.unitaryWeight` vanishes on `𝔪.support`, `eulerCorrection` equals the product over
all primes in `𝔫.support`. -/
theorem eulerCorrection_eq_prod_support (χ : Grossencharacter K 𝔪) (𝔫 : Modulus K) (s : ℂ) :
    χ.eulerCorrection 𝔫 s = ∏ 𝔭 ∈ 𝔫.support,
      (1 - χ.unitaryWeight.1 𝔭.asIdeal *
        (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s)) := by
  classical
  rw [eulerCorrection_def]
  refine Finset.prod_subset Finset.sdiff_subset fun 𝔭 h𝔫 h𝔭 ↦ ?_
  have h𝔪 : 𝔭.asIdeal ∣ 𝔪.finitePart :=
    (𝔪.mem_support_iff 𝔭).mp (not_not.mp fun h ↦ h𝔭 (Finset.mem_sdiff.mpr ⟨h𝔫, h⟩))
  rw [χ.unitaryWeight_apply_of_dvd h𝔪, zero_mul, sub_zero]

/-- Evaluating `eulerCorrection` at the presentation's own modulus `𝔪` yields `1`. -/
@[simp, grind =]
theorem eulerCorrection_self (χ : Grossencharacter K 𝔪) (s : ℂ) : χ.eulerCorrection 𝔪 s = 1 := by
  classical rw [eulerCorrection_def, Finset.sdiff_self, Finset.prod_empty]

/-- When `𝔫.support ⊆ 𝔪.support`, `χ.eulerCorrection 𝔫` has empty index set and equals `1`. -/
theorem eulerCorrection_of_support_subset (χ : Grossencharacter K 𝔪)
    (h : 𝔫.support ⊆ 𝔪.support) (s : ℂ) : χ.eulerCorrection 𝔫 s = 1 := by
  classical rw [eulerCorrection_def, Finset.sdiff_eq_empty_iff_subset.mpr h, Finset.prod_empty]

/-- For a ray class character `η`, `Grossencharacter.eulerCorrection` agrees with
`RayClassCharacter.eulerCorrection`. -/
@[simp, grind =]
theorem eulerCorrection_ofRayClassCharacter (η : RayClassCharacter 𝔪) (𝔫 : Modulus K) (s : ℂ) :
    (ofRayClassCharacter η).eulerCorrection 𝔫 s = η.eulerCorrection 𝔫 s := by
  rw [eulerCorrection_eq_prod_support, RayClassCharacter.eulerCorrection_eq_prod_support,
    unitaryWeight_ofRayClassCharacter, RayClassCharacter.val_toUnitaryIdealWeight,
    idealShift_ofRayClassCharacter, Complex.ofReal_zero, zero_sub]

/-- `Grossencharacter.eulerCorrection χ 𝔫` is an entire function of `s : ℂ`. -/
theorem differentiable_eulerCorrection (χ : Grossencharacter K 𝔪) (𝔫 : Modulus K) :
    Differentiable ℂ (χ.eulerCorrection 𝔫) := by
  rw [funext (χ.eulerCorrection_eq_prod_support 𝔫)]
  exact Differentiable.fun_finsetProd fun 𝔭 _ ↦ (differentiable_const 1).sub
    ((differentiable_const _).mul (((differentiable_const _).sub differentiable_id).const_cpow
      (.inl 𝔭.natCast_absNorm_ne_zero)))

/-- `Grossencharacter.eulerCorrection χ 𝔫 s` has no zeros in the open right half-plane
`χ.idealShift < s.re`. -/
theorem eulerCorrection_ne_zero (χ : Grossencharacter K 𝔪) (𝔫 : Modulus K) {s : ℂ}
    (hs : χ.idealShift < s.re) : χ.eulerCorrection 𝔫 s ≠ 0 := by
  rw [eulerCorrection_eq_prod_support]
  refine Finset.prod_ne_zero_iff.mpr fun 𝔭 _ h ↦ ?_
  have hs' : 0 < (s - (χ.idealShift : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have hneg : (χ.idealShift : ℂ) - s = -(s - (χ.idealShift : ℂ)) := by ring
  have hlt : ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s)‖ < 1 := by
    rw [hneg, Complex.cpow_neg, norm_inv]
    exact inv_lt_one_of_one_lt₀ (𝔭.one_lt_norm_absNorm_cpow hs')
  have h1 : ‖χ.unitaryWeight.1 𝔭.asIdeal *
      (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ ((χ.idealShift : ℂ) - s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (χ.unitaryWeight.norm_le_one 𝔭.asIdeal)).trans_lt hlt
  rw [sub_eq_zero] at h; simp [← h] at h1

/-- On `1 + χ.idealShift < s.re`, inducing `χ` along `h : 𝔪 ∣ 𝔫` multiplies the norm-regrouped
`LSeries` by `χ.eulerCorrection 𝔫 s`. -/
theorem LSeries_induced (h : 𝔪 ∣ 𝔫) (χ : Grossencharacter K 𝔪) {s : ℂ}
    (hs : 1 + χ.idealShift < s.re) :
    LSeries (normCoeff K (induced h χ).unitaryWeight.toIdealArithmeticFunction)
        (s - χ.idealShift) =
      LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (s - χ.idealShift) *
        χ.eulerCorrection 𝔫 s := by
  have hs' : 1 < (s - (χ.idealShift : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have hsum := summable_idealTerm_of_unitary_of_one_lt_re χ.unitaryWeight hs'
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
  rw [unitaryWeight_induced, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_restrictAway,
    χ.unitaryWeight.1.LSeries_restrictAway 𝔫.support hsum, eulerCorrection_eq_prod_support]
  refine congrArg _ (Finset.prod_congr rfl fun _ _ ↦ ?_)
  rw [div_eq_mul_inv, ← Complex.cpow_neg, neg_sub]

private lemma lFunctionC_induced_eq_meromorphicContinuation (h : 𝔪 ∣ 𝔫)
    (χ : Grossencharacter K 𝔪) :
    (induced h χ).lFunctionC = meromorphicContinuation (1 + χ.idealShift)
      (χ.eulerCorrection 𝔫 • fun z ↦
        LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (z - χ.idealShift)) := by
  rw [lFunctionC_def, idealShift_induced]
  exact meromorphicContinuation_congr fun z hz ↦ by
    rw [LSeries_induced h χ hz, Pi.smul_apply', smul_eq_mul, mul_comm]

private lemma analyticOnNhd_shiftedLSeries (χ : Grossencharacter K 𝔪) :
    AnalyticOnNhd ℂ (fun z ↦
      LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (z - χ.idealShift))
      {z | 1 + χ.idealShift < z.re} := by
  refine (analyticOnNhd_LSeries_of_unitary χ.unitaryWeight).comp
    (analyticOnNhd_id.sub analyticOnNhd_const) fun z hz ↦ ?_
  simp only [mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re] at hz ⊢
  linarith

/-- **Inducing a Grossencharacter deletes Euler factors on `1 + χ.idealShift < s.re`.** -/
theorem lFunctionC_induced (h : 𝔪 ∣ 𝔫) (χ : Grossencharacter K 𝔪) {s : ℂ}
    (hs : 1 + χ.idealShift < s.re) :
    (induced h χ).lFunctionC s = χ.lFunctionC s * χ.eulerCorrection 𝔫 s := by
  rw [lFunctionC_induced_eq_meromorphicContinuation h χ, meromorphicContinuation_smul_apply
    (fun z ↦ ((χ.differentiable_eulerCorrection 𝔫).analyticAt z).meromorphicAt)
    (fun z _ ↦ (χ.differentiable_eulerCorrection 𝔫).analyticAt z)
    (fun z (hz : 1 + χ.idealShift < z.re) ↦ χ.eulerCorrection_ne_zero 𝔫 (by linarith))
    (analyticOnNhd_shiftedLSeries χ) hs, smul_eq_mul, mul_comm, lFunctionC_def]

/-- **Inducing a Grossencharacter deletes Euler factors as punctured germs everywhere.** At every
`s : ℂ`, `(induced h χ).lFunctionC` agrees on `𝓝[≠] s` with
`z ↦ χ.lFunctionC z * χ.eulerCorrection 𝔫 z`. -/
theorem lFunctionC_induced_eventuallyEq (h : 𝔪 ∣ 𝔫) (χ : Grossencharacter K 𝔪) (s : ℂ) :
    (induced h χ).lFunctionC =ᶠ[𝓝[≠] s] fun z ↦ χ.lFunctionC z * χ.eulerCorrection 𝔫 z := by
  rw [lFunctionC_induced_eq_meromorphicContinuation h χ]
  filter_upwards [meromorphicContinuation_smul_eventuallyEq
    (fun z ↦ ((χ.differentiable_eulerCorrection 𝔫).analyticAt z).meromorphicAt)
    (fun z _ ↦ (χ.differentiable_eulerCorrection 𝔫).analyticAt z)
    (fun z (hz : 1 + χ.idealShift < z.re) ↦ χ.eulerCorrection_ne_zero 𝔫 (by linarith))
    (analyticOnNhd_shiftedLSeries χ) s] with z hz
  rw [hz, Pi.smul_apply', smul_eq_mul, mul_comm, lFunctionC_def]

end LFunctions.Grossencharacter

/-! ### Base change of shifts, unitary parts, and CM-field purity -/

namespace GlobalNumberFields

section BaseChange

variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Base change preserves norm-power Hecke characters**, because the relative idele class norm
preserves the global idele class norm (`ideleClassNorm_ideleClassNormMap`). -/
@[simp, grind =]
theorem HeckeCharacter.baseChange_normPow (s : ℂ) :
    HeckeCharacter.baseChange L (HeckeCharacter.normPow K s) = HeckeCharacter.normPow L s :=
  ContinuousMonoidHom.ext fun _ ↦ Units.ext (by simp)

/-- **Base change preserves the real shift of a Hecke character.** -/
@[simp, grind =]
theorem HeckeCharacter.shift_baseChange (χ : HeckeCharacter K) :
    (HeckeCharacter.baseChange L χ).shift = χ.shift :=
  HeckeCharacter.shift_eq_of_norm_apply_eq_rpow fun _ ↦ by simp

/-- **Base change commutes with taking the unitary part of a Hecke character.** -/
@[simp, grind =]
theorem HeckeCharacter.unitaryPart_baseChange (χ : HeckeCharacter K) :
    (HeckeCharacter.baseChange L χ).unitaryPart = HeckeCharacter.baseChange L χ.unitaryPart := by
  rw [HeckeCharacter.unitaryPart_def, HeckeCharacter.unitaryPart_def, map_mul,
    HeckeCharacter.shift_baseChange, HeckeCharacter.baseChange_normPow]

end BaseChange

section CMPurity

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsCMField K]

/-- **Complex conjugation of embeddings on a CM field**: for every `σ : K →+* ℂ` on a CM field `K`,
`ComplexEmbedding.conjugate σ` agrees with precomposition by `IsCMField.complexConj K`. -/
theorem conjugate_eq_comp_complexConj (σ : K →+* ℂ) :
    ComplexEmbedding.conjugate σ = σ.comp (NumberField.IsCMField.complexConj K).toRingHom :=
  RingHom.ext fun x ↦ (NumberField.IsCMField.complexEmbedding_complexConj K σ x).symm

/-- **Intrinsic CM-field purity condition**: for an algebraic infinity type `n` on a CM field `K`
and `w : ℤ`, constant conjugate-pair sums `n σ + n (conjugate σ) = w` are equivalent to the
intrinsic Galois-automorphism law `n σ + n (σ ∘ complexConj K) = w`. -/
theorem AlgebraicInfinityType.forall_add_conjugate_eq_iff_complexConj
    (n : AlgebraicInfinityType K) (w : ℤ) :
    (∀ σ : K →+* ℂ, n σ + n (ComplexEmbedding.conjugate σ) = w) ↔
      (∀ σ : K →+* ℂ, n σ + n (σ.comp (NumberField.IsCMField.complexConj K).toRingHom) = w) := by
  simp_rw [conjugate_eq_comp_complexConj]

/-- **Intrinsic CM-field purity of algebraic Hecke characters**: if `n` matches the modulus
exponents of `χ : HeckeCharacter K` over a CM field `K`, then there exists an integer weight `w`
such that `n σ + n (σ ∘ complexConj K) = w` for every `σ : K →+* ℂ` and `(w : ℝ) = 2 * χ.shift`. -/
theorem HeckeCharacter.exists_weight_complexConj {χ : HeckeCharacter K}
    {n : AlgebraicInfinityType K}
    (hr : χ.infinityType.realExponent = (AlgebraicInfinityType.toContinuous n).realExponent)
    (hc : χ.infinityType.complexExponent =
      (AlgebraicInfinityType.toContinuous n).complexExponent) :
    ∃ w : ℤ,
      (∀ σ : K →+* ℂ, n σ + n (σ.comp (NumberField.IsCMField.complexConj K).toRingHom) = w) ∧
        (w : ℝ) = 2 * χ.shift :=
  let ⟨w, hw, hshift⟩ := HeckeCharacter.exists_weight hr hc
  ⟨w, (AlgebraicInfinityType.forall_add_conjugate_eq_iff_complexConj n w).mp hw, hshift⟩

end CMPurity

end GlobalNumberFields

namespace LFunctions.Grossencharacter

open GlobalNumberFields

/-- **CM-field purity for Grossencharacters**: over a CM number field `K`, every presentation
`χ : Grossencharacter K 𝔪` has an integer weight `w` satisfying
`χ.infinityType σ + χ.infinityType (σ ∘ complexConj K) = w` for all `σ : K →+* ℂ` and
`(w : ℝ) = -2 * χ.idealShift`. -/
theorem exists_weight_complexConj {K : Type*} [Field K] [NumberField K] [NumberField.IsCMField K]
    {𝔪 : Modulus K} (χ : Grossencharacter K 𝔪) :
    ∃ w : ℤ,
      (∀ σ : K →+* ℂ,
        χ.infinityType σ +
          χ.infinityType (σ.comp (NumberField.IsCMField.complexConj K).toRingHom) = w) ∧
        (w : ℝ) = -2 * χ.idealShift := by
  obtain ⟨hr, hc, -⟩ :=
    (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp χ.agreesOnIdentityComponent
  obtain ⟨w, hw, hshift⟩ := HeckeCharacter.exists_weight_complexConj hr hc
  exact ⟨w, hw, by rw [idealShift_def]; linarith⟩

end LFunctions.Grossencharacter

end TauCeti
