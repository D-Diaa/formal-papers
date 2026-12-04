module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.RingTheory.DividedPowers.RatAlgebra
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.NumberTheory.Padics.RingHoms
public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.Envelope
public import PaperLib.RingTheory.Ideal.DividedPowers.Nilpotent
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Nilpotent Divided-Power Thickenings, Truncated Envelopes, and Witnesses

This module develops the category of nilpotent divided-power (PD) thickenings `(S ↠ S₀, I, γ)`
compatible with a base divided-power ring `(A, J, γ_A)` (in particular `(ℤ_[p], (p), γ_p)`), the
bridge to scheme-theoretic thickenings `TauCeti.AlgebraicGeometry.IsThickening`, truncated
nilpotent divided-power envelopes via `DividedPowers.DPEnvelope`, and explicit witnesses over
`ZMod (p ^ 2) ↠ ZMod p` and `DualNumber R ↠ R`.

## Main declarations

* `MessingCrystal.NilpotentPDThickening`, `MessingCrystal.ZpPDThickening`: nilpotent PD
  thickenings over `(A, J, hJ)` and over `(ℤ_[p], (p), PadicInt.dividedPowers p)`.
* `MessingCrystal.NilpotentPDThickening.IsFirstOrder`,
  `MessingCrystal.NilpotentPDThickening.IsPDNilpotent`,
  `MessingCrystal.NilpotentPDThickening.oneAddSubgroup`,
  `MessingCrystal.NilpotentPDThickening.toIsThickening`,
  `MessingCrystal.NilpotentPDThickening.toIsFirstOrderThickening`: first-order and PD-nilpotent
  predicates, unit subgroup `1 + I`, and scheme-level thickening bridges.
* `MessingCrystal.PDThickeningHom`, `MessingCrystal.FixedBasePDThickening`: morphisms and
  categorical structures on nilpotent PD thickenings.
* `MessingCrystal.truncatedDPEnvelope`, `MessingCrystal.truncatedDPEnvelopeLift`,
  `MessingCrystal.isPDNilpotent_truncatedDPEnvelope`: truncated nilpotent PD-envelopes via
  `DividedPowers.DPEnvelope` and their universal property.
* `MessingCrystal.zmodSqDividedPowers`, `MessingCrystal.zmodSqPDThickening`,
  `MessingCrystal.isPDNilpotent_zmodSqPDThickening`, `MessingCrystal.zmodFour_dpow_two_two`,
  `MessingCrystal.not_isPDNilpotent_zmodSqFour`, `MessingCrystal.dualNumberDividedPowers`,
  `MessingCrystal.dualNumberPDThickening`, `MessingCrystal.isPDNilpotent_dualNumberPDThickening`:
  canonical instantiated thickenings over `ZMod (p ^ 2) ↠ ZMod p` and `DualNumber R ↠ R`.

## References

* P. Berthelot and A. Ogus, *Notes on Crystalline Cohomology*, Princeton Univ. Press, 1978, §3.
* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. III.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory DividedPowers

namespace MessingCrystal

universe u v w v' w'

/-! ### 1. Nilpotent Divided-Power Thickenings and Morphisms -/

section Thickenings

/-- The multiplicative subgroup `1 + ker(q) = { u : Sˣ | (u : S) - 1 ∈ RingHom.ker q }` of units
congruent to `1` modulo the kernel of `q : S →+* S₀`. -/
def oneAddKerSubgroup {S : Type*} {S₀ : Type*} [CommRing S] [CommRing S₀]
    (q : S →+* S₀) : Subgroup Sˣ :=
  (MonoidHom.ker (Units.map q.toMonoidHom)).copy { u : Sˣ | (u : S) - 1 ∈ RingHom.ker q } <| by
    ext u
    simp [MonoidHom.mem_ker, Units.ext_iff, RingHom.mem_ker, sub_eq_zero]

theorem oneAddKerSubgroup_def {S : Type*} {S₀ : Type*} [CommRing S] [CommRing S₀]
    (q : S →+* S₀) :
    (oneAddKerSubgroup q : Set Sˣ) = { u : Sˣ | (u : S) - 1 ∈ RingHom.ker q } := by rfl

@[simp, grind =]
theorem mem_oneAddKerSubgroup_iff {S : Type*} {S₀ : Type*} [CommRing S] [CommRing S₀]
    {q : S →+* S₀} {u : Sˣ} :
    u ∈ oneAddKerSubgroup q ↔ (u : S) - 1 ∈ RingHom.ker q := Iff.rfl

/-- A nilpotent divided-power thickening `(S ↠ S₀, I, γ)` over a base divided-power ring
`(A, J, hJ)` consists of a surjective `A`-algebra homomorphism `q : S →ₐ[A] S₀` whose kernel `I`
is nilpotent and equipped with divided powers `dpow` compatible with `hJ`. -/
structure NilpotentPDThickening (A : Type u) [CommRing A] {J : Ideal A}
    (hJ : DividedPowers J) where
  /-- The thickened commutative ring `S`. -/
  S : Type v
  /-- The reduced commutative ring `S₀`. -/
  S₀ : Type w
  [commRingS : CommRing S]
  [commRingS₀ : CommRing S₀]
  [algebraAS : Algebra A S]
  [algebraAS₀ : Algebra A S₀]
  /-- The surjective `A`-algebra quotient map `S ↠ S₀`. -/
  q : S →ₐ[A] S₀
  /-- Surjectivity of `q : S ↠ S₀`. -/
  q_surjective : Function.Surjective q
  /-- The thickening ideal `I ⊆ S`. -/
  I : Ideal S
  /-- Identification `RingHom.ker q = I`. -/
  ker_q : RingHom.ker q.toRingHom = I
  /-- The divided-power structure `γ` on `I`. -/
  dpow : DividedPowers I
  /-- Compatibility of `γ` with the base divided-power ideal `(J, hJ)`. -/
  base_compat : hJ.IsDPMorphism dpow (algebraMap A S)
  /-- Nilpotence of the thickening ideal `I`. -/
  nilpotent : ∃ N : ℕ, I ^ N = ⊥

attribute [instance] NilpotentPDThickening.commRingS NilpotentPDThickening.commRingS₀
  NilpotentPDThickening.algebraAS NilpotentPDThickening.algebraAS₀

/-- A nilpotent divided-power thickening over `(ℤ_[p], (p), PadicInt.dividedPowers p)`. -/
abbrev ZpPDThickening (p : ℕ) [Fact p.Prime] : Type (v + 1) :=
  NilpotentPDThickening.{0, v, v} ℤ_[p] (PadicInt.dividedPowers p)

namespace NilpotentPDThickening

variable {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}

/-- Construct a nilpotent divided-power thickening from a surjective `A`-algebra map `q` whose
kernel carries a compatible nilpotent divided-power structure. -/
def ofSurjective {S : Type v} {S₀ : Type w} [CommRing S] [CommRing S₀]
    [Algebra A S] [Algebra A S₀] (q : S →ₐ[A] S₀) (hq : Function.Surjective q)
    (dpow : DividedPowers (RingHom.ker q.toRingHom))
    (hcompat : hJ.IsDPMorphism dpow (algebraMap A S))
    (hnil : ∃ N : ℕ, (RingHom.ker q.toRingHom) ^ N = ⊥) :
    NilpotentPDThickening.{u, v, w} A hJ where
  S := S
  S₀ := S₀
  q := q
  q_surjective := hq
  I := RingHom.ker q.toRingHom
  ker_q := rfl
  dpow := dpow
  base_compat := hcompat
  nilpotent := hnil

/-- Construct a nilpotent divided-power thickening `(S ↠ S ⧸ I, I, dpow)` from a nilpotent
divided-power ideal `I` of an `A`-algebra `S`. -/
def ofQuotient {S : Type v} [CommRing S] [Algebra A S] (I : Ideal S) (dpow : DividedPowers I)
    (hcompat : hJ.IsDPMorphism dpow (algebraMap A S)) (hnil : ∃ N : ℕ, I ^ N = ⊥) :
    NilpotentPDThickening.{u, v, v} A hJ where
  S := S
  S₀ := S ⧸ I
  q := Ideal.Quotient.mkₐ A I
  q_surjective := Ideal.Quotient.mkₐ_surjective A I
  I := I
  ker_q := Ideal.mk_ker
  dpow := dpow
  base_compat := hcompat
  nilpotent := hnil

/-- Construct a nilpotent divided-power thickening from a PD-nilpotent divided-power structure. -/
def ofPDNilpotent {S : Type v} {S₀ : Type w} [CommRing S] [CommRing S₀]
    [Algebra A S] [Algebra A S₀] (q : S →ₐ[A] S₀) (hq : Function.Surjective q)
    (I : Ideal S) (hker : RingHom.ker q.toRingHom = I) (dpow : DividedPowers I)
    (hcompat : hJ.IsDPMorphism dpow (algebraMap A S))
    [hpd : PaperLib.DividedPowers.IsNilpotent dpow] :
    NilpotentPDThickening.{u, v, w} A hJ where
  S := S
  S₀ := S₀
  q := q
  q_surjective := hq
  I := I
  ker_q := hker
  dpow := dpow
  base_compat := hcompat
  nilpotent := by
    obtain ⟨N, _, hN⟩ := hpd.exists_filtration_eq_bot
    exact ⟨N, le_bot_iff.mp (hN ▸ PaperLib.DividedPowers.pow_le_filtration dpow N)⟩

/-- A thickening `T` is first-order (square-zero) when `T.I ^ 2 = ⊥`. -/
def IsFirstOrder (T : NilpotentPDThickening A hJ) : Prop := T.I ^ 2 = ⊥

theorem isFirstOrder_def (T : NilpotentPDThickening A hJ) :
    T.IsFirstOrder = (T.I ^ 2 = ⊥) := by rfl

@[simp, grind =]
theorem isFirstOrder_iff {T : NilpotentPDThickening A hJ} :
    T.IsFirstOrder ↔ T.I ^ 2 = ⊥ := Iff.rfl

/-- A thickening `T` is PD-nilpotent when some positive stage of `T.dpow.filtration` vanishes. -/
def IsPDNilpotent (T : NilpotentPDThickening A hJ) : Prop :=
  PaperLib.DividedPowers.IsNilpotent T.dpow

theorem isPDNilpotent_def (T : NilpotentPDThickening A hJ) :
    T.IsPDNilpotent = PaperLib.DividedPowers.IsNilpotent T.dpow := by rfl

@[simp, grind =]
theorem isPDNilpotent_iff {T : NilpotentPDThickening A hJ} :
    T.IsPDNilpotent ↔ ∃ m ≠ 0, PaperLib.DividedPowers.filtration T.dpow m = ⊥ :=
  PaperLib.DividedPowers.isNilpotent_iff T.dpow

theorem IsPDNilpotent.isNilpotent {T : NilpotentPDThickening A hJ} (h : T.IsPDNilpotent) :
    PaperLib.DividedPowers.IsNilpotent T.dpow := by
  rwa [← isPDNilpotent_def]

/-- The subgroup `1 + I ≤ T.Sˣ` of units reducing to `1` in `T.S₀`. -/
def oneAddSubgroup (T : NilpotentPDThickening A hJ) : Subgroup T.Sˣ :=
  oneAddKerSubgroup T.q.toRingHom

theorem oneAddSubgroup_def (T : NilpotentPDThickening A hJ) :
    T.oneAddSubgroup = oneAddKerSubgroup T.q.toRingHom := by rfl

@[simp, grind =]
theorem mem_oneAddSubgroup_iff {T : NilpotentPDThickening A hJ} {u : T.Sˣ} :
    u ∈ T.oneAddSubgroup ↔ (u : T.S) - 1 ∈ T.I := by
  rw [oneAddSubgroup_def, mem_oneAddKerSubgroup_iff, T.ker_q]

/-- Every element of `T.I` maps to `0` under `T.q`. -/
@[simp]
theorem q_apply_eq_zero_of_mem (T : NilpotentPDThickening A hJ) {x : T.S} (hx : x ∈ T.I) :
    T.q x = 0 := by
  have hmem : x ∈ RingHom.ker T.q.toRingHom := T.ker_q ▸ hx
  exact RingHom.mem_ker.mp hmem

/-- Membership in `T.I` is equivalent to vanishing under `T.q`. -/
@[simp, grind =]
theorem mem_ideal_iff_q_eq_zero (T : NilpotentPDThickening A hJ) {x : T.S} :
    x ∈ T.I ↔ T.q x = 0 := by
  rw [← T.ker_q, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- Every element of `T.I` is nilpotent in `T.S`. -/
theorem isNilpotent_of_mem (T : NilpotentPDThickening A hJ) {x : T.S} (hx : x ∈ T.I) :
    IsNilpotent x := by
  obtain ⟨N, hN⟩ := T.nilpotent
  exact ⟨N, Ideal.mem_bot.mp (hN ▸ Ideal.pow_mem_pow hx N)⟩

/-- For any `T : NilpotentPDThickening A hJ`, `Spec T.S₀ ⟶ Spec T.S` is a scheme thickening. -/
theorem toIsThickening (T : NilpotentPDThickening.{u, v, v} A hJ) :
    TauCeti.AlgebraicGeometry.IsThickening
      (Spec.map (CommRingCat.ofHom T.q.toRingHom)) := by
  refine (TauCeti.AlgebraicGeometry.IsThickening.SpecMap_iff
    (CommRingCat.ofHom T.q.toRingHom) T.q_surjective).mpr ?_
  intro x hx
  have hxI : x ∈ T.I := T.ker_q ▸ hx
  exact mem_nilradical.mpr (T.isNilpotent_of_mem hxI)

/-- When `T.IsFirstOrder`, `Spec T.S₀ ⟶ Spec T.S` is a first-order thickening of schemes. -/
theorem toIsFirstOrderThickening (T : NilpotentPDThickening.{u, v, v} A hJ)
    (h1 : T.IsFirstOrder) :
    TauCeti.AlgebraicGeometry.IsFirstOrderThickening
      (Spec.map (CommRingCat.ofHom T.q.toRingHom)) :=
  (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_iff
    (CommRingCat.ofHom T.q.toRingHom) T.q_surjective).mpr
    (T.ker_q ▸ (pow_two T.I ▸ (isFirstOrder_iff.mp h1)))

end NilpotentPDThickening

/-- A morphism between nilpotent divided-power thickenings over `(A, J, hJ)` consists of
`A`-algebra homomorphisms on the thickened and reduced rings commuting with the quotient maps and
preserving the divided-power structures. -/
@[ext]
structure PDThickeningHom {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}
    (T₁ : NilpotentPDThickening.{u, v, w} A hJ)
    (T₂ : NilpotentPDThickening.{u, v', w'} A hJ) where
  /-- The `A`-algebra map between thickened rings `T₁.S →ₐ[A] T₂.S`. -/
  toAlgHom : T₁.S →ₐ[A] T₂.S
  /-- The `A`-algebra map between reduced rings `T₁.S₀ →ₐ[A] T₂.S₀`. -/
  toBaseAlgHom : T₁.S₀ →ₐ[A] T₂.S₀
  /-- Compatibility with the quotient projections `q`. -/
  comm_q : T₂.q.comp toAlgHom = toBaseAlgHom.comp T₁.q
  /-- Divided-power compatibility on the thickening ideals. -/
  isDPMorphism : T₁.dpow.IsDPMorphism T₂.dpow toAlgHom.toRingHom

namespace PDThickeningHom

variable {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}

/-- Extract the underlying bundled `DPMorphism` on thickening ideals. -/
def toDPMorphism {T₁ : NilpotentPDThickening.{u, v, w} A hJ}
    {T₂ : NilpotentPDThickening.{u, v', w'} A hJ} (f : PDThickeningHom T₁ T₂) :
    T₁.dpow.DPMorphism T₂.dpow :=
  DPMorphism.mk' f.isDPMorphism

theorem toDPMorphism_toRingHom {T₁ : NilpotentPDThickening.{u, v, w} A hJ}
    {T₂ : NilpotentPDThickening.{u, v', w'} A hJ} (f : PDThickeningHom T₁ T₂) :
    f.toDPMorphism.toRingHom = f.toAlgHom.toRingHom := by rfl

/-- Identity morphism on a nilpotent divided-power thickening. -/
def id (T : NilpotentPDThickening.{u, v, w} A hJ) : PDThickeningHom T T where
  toAlgHom := AlgHom.id A T.S
  toBaseAlgHom := AlgHom.id A T.S₀
  comm_q := rfl
  isDPMorphism := (DPMorphism.id T.dpow).isDPMorphism

@[simp, grind =]
theorem id_toAlgHom (T : NilpotentPDThickening.{u, v, w} A hJ) :
    (PDThickeningHom.id T).toAlgHom = AlgHom.id A T.S := by rfl

@[simp, grind =]
theorem id_toBaseAlgHom (T : NilpotentPDThickening.{u, v, w} A hJ) :
    (PDThickeningHom.id T).toBaseAlgHom = AlgHom.id A T.S₀ := by rfl

/-- Composition of morphisms of nilpotent divided-power thickenings. -/
def comp {T₁ T₂ T₃ : NilpotentPDThickening.{u, v, w} A hJ}
    (g : PDThickeningHom T₂ T₃) (f : PDThickeningHom T₁ T₂) :
    PDThickeningHom T₁ T₃ where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  toBaseAlgHom := g.toBaseAlgHom.comp f.toBaseAlgHom
  comm_q := by
    rw [← AlgHom.comp_assoc, g.comm_q, AlgHom.comp_assoc, f.comm_q, ← AlgHom.comp_assoc]
  isDPMorphism := DividedPowers.IsDPMorphism.comp T₃.dpow g.isDPMorphism f.isDPMorphism

@[simp, grind =]
theorem comp_toAlgHom {T₁ T₂ T₃ : NilpotentPDThickening.{u, v, w} A hJ}
    (g : PDThickeningHom T₂ T₃) (f : PDThickeningHom T₁ T₂) :
    (g.comp f).toAlgHom = g.toAlgHom.comp f.toAlgHom := by rfl

@[simp, grind =]
theorem comp_toBaseAlgHom {T₁ T₂ T₃ : NilpotentPDThickening.{u, v, w} A hJ}
    (g : PDThickeningHom T₂ T₃) (f : PDThickeningHom T₁ T₂) :
    (g.comp f).toBaseAlgHom = g.toBaseAlgHom.comp f.toBaseAlgHom := by rfl

instance instCategoryNilpotentPDThickening :
    Category (NilpotentPDThickening.{u, v, w} A hJ) where
  Hom T₁ T₂ := PDThickeningHom T₁ T₂
  id := PDThickeningHom.id
  comp f g := PDThickeningHom.comp g f
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

end PDThickeningHom

/-- A nilpotent divided-power thickening of a fixed `A`-algebra `S₀`. -/
structure FixedBasePDThickening {A : Type u} [CommRing A] {J : Ideal A} (hJ : DividedPowers J)
    (S₀ : Type w) [CommRing S₀] [Algebra A S₀] where
  /-- The thickened commutative ring `S`. -/
  S : Type v
  [commRingS : CommRing S]
  [algebraAS : Algebra A S]
  /-- The surjective `A`-algebra quotient map `S ↠ S₀`. -/
  q : S →ₐ[A] S₀
  /-- Surjectivity of `q : S ↠ S₀`. -/
  q_surjective : Function.Surjective q
  /-- The thickening ideal `I ⊆ S`. -/
  I : Ideal S
  /-- Identification `RingHom.ker q = I`. -/
  ker_q : RingHom.ker q.toRingHom = I
  /-- The divided-power structure `γ` on `I`. -/
  dpow : DividedPowers I
  /-- Compatibility of `γ` with the base divided-power ideal `(J, hJ)`. -/
  base_compat : hJ.IsDPMorphism dpow (algebraMap A S)
  /-- Nilpotence of `I`. -/
  nilpotent : ∃ N : ℕ, I ^ N = ⊥

attribute [instance] FixedBasePDThickening.commRingS FixedBasePDThickening.algebraAS

namespace FixedBasePDThickening

variable {A : Type u} [CommRing A] {J : Ideal A} {hJ : DividedPowers J}
  {S₀ : Type w} [CommRing S₀] [Algebra A S₀]

/-- Forget the fixed target `S₀` to view `T` as a general `NilpotentPDThickening`. -/
def toThickening (T : FixedBasePDThickening.{u, v, w} hJ S₀) :
    NilpotentPDThickening.{u, v, w} A hJ where
  S := T.S
  S₀ := S₀
  q := T.q
  q_surjective := T.q_surjective
  I := T.I
  ker_q := T.ker_q
  dpow := T.dpow
  base_compat := T.base_compat
  nilpotent := T.nilpotent

/-- A morphism of nilpotent PD thickenings over the fixed base `S₀`. -/
@[ext]
structure Hom (T₁ T₂ : FixedBasePDThickening.{u, v, w} hJ S₀) where
  /-- Underlying `A`-algebra homomorphism `T₁.S →ₐ[A] T₂.S`. -/
  toAlgHom : T₁.S →ₐ[A] T₂.S
  /-- Compatibility with the quotient projections onto `S₀`. -/
  comm_q : T₂.q.comp toAlgHom = T₁.q
  /-- Divided-power compatibility on the thickening ideals. -/
  isDPMorphism : T₁.dpow.IsDPMorphism T₂.dpow toAlgHom.toRingHom

instance instCategory : Category (FixedBasePDThickening.{u, v, w} hJ S₀) where
  Hom := Hom
  id T := ⟨AlgHom.id A T.S, rfl, (DPMorphism.id T.dpow).isDPMorphism⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom, by rw [← AlgHom.comp_assoc, g.comm_q, f.comm_q],
    DividedPowers.IsDPMorphism.comp _ g.isDPMorphism f.isDPMorphism⟩
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

end FixedBasePDThickening

end Thickenings

/-! ### 2. Truncated Nilpotent Divided-Power Envelopes -/

section TruncatedEnvelope

variable {A : Type u} [CommRing A] {I₀ : Ideal A} (hI₀ : DividedPowers I₀)
  {B : Type v} [CommRing B] [Algebra A B] (K : Ideal B)

/-- The `N`-th divided-power filtration ideal `K̄^{[N]}` inside Berthelot's divided-power
envelope `DPEnvelope hI₀ K`. -/
def dpEnvelopeFiltration (N : ℕ) : Ideal (DPEnvelope hI₀ K) :=
  PaperLib.DividedPowers.filtration (DPEnvelope.dividedPowers hI₀ K) N

theorem dpEnvelopeFiltration_def (N : ℕ) :
    dpEnvelopeFiltration hI₀ K N =
      PaperLib.DividedPowers.filtration (DPEnvelope.dividedPowers hI₀ K) N := by rfl

/-- Carrier ring of the `N`-truncated divided-power envelope `D_{B, γ}(K) ⧸ K̄^{[N]}`. -/
@[expose]
def TruncatedDPEnvelopeRing (N : ℕ) : Type _ :=
  DPEnvelope hI₀ K ⧸ dpEnvelopeFiltration hI₀ K N

instance instCommRingTruncatedDPEnvelopeRing (N : ℕ) :
    CommRing (TruncatedDPEnvelopeRing hI₀ K N) :=
  Ideal.Quotient.commRing _

instance instAlgebraTruncatedDPEnvelopeRing {R₀ : Type*} [CommSemiring R₀]
    [Algebra R₀ (DPEnvelope hI₀ K)] (N : ℕ) :
    Algebra R₀ (TruncatedDPEnvelopeRing hI₀ K N) :=
  Ideal.Quotient.algebra R₀

instance instIsScalarTowerTruncatedDPEnvelopeRing {R₀ S₀ : Type*} [CommSemiring R₀]
    [CommSemiring S₀] [SMul R₀ S₀] [Algebra R₀ (DPEnvelope hI₀ K)]
    [Algebra S₀ (DPEnvelope hI₀ K)] [IsScalarTower R₀ S₀ (DPEnvelope hI₀ K)] (N : ℕ) :
    IsScalarTower R₀ S₀ (TruncatedDPEnvelopeRing hI₀ K N) :=
  Ideal.Quotient.isScalarTower R₀ S₀ (dpEnvelopeFiltration hI₀ K N)

/-- Canonical quotient map `DPEnvelope hI₀ K →ₐ[B] TruncatedDPEnvelopeRing hI₀ K N`. -/
def truncatedDPEnvelopeMk (N : ℕ) :
    DPEnvelope hI₀ K →ₐ[B] TruncatedDPEnvelopeRing hI₀ K N :=
  Ideal.Quotient.mkₐ B (dpEnvelopeFiltration hI₀ K N)

theorem truncatedDPEnvelopeMk_surjective (N : ℕ) :
    Function.Surjective (truncatedDPEnvelopeMk hI₀ K N) :=
  Ideal.Quotient.mk_surjective

/-- The divided-power ideal of `TruncatedDPEnvelopeRing hI₀ K N`. -/
def truncatedDPEnvelopeIdeal (N : ℕ) : Ideal (TruncatedDPEnvelopeRing hI₀ K N) :=
  (DPEnvelope.dpIdeal hI₀ K).map (truncatedDPEnvelopeMk hI₀ K N).toRingHom

theorem truncatedDPEnvelopeIdeal_def (N : ℕ) :
    truncatedDPEnvelopeIdeal hI₀ K N =
      (DPEnvelope.dpIdeal hI₀ K).map (truncatedDPEnvelopeMk hI₀ K N).toRingHom := by rfl

private theorem ker_truncatedDPEnvelopeMk_inf_eq {N : ℕ} (hN : N ≠ 0) :
    RingHom.ker (truncatedDPEnvelopeMk hI₀ K N).toRingHom ⊓ DPEnvelope.dpIdeal hI₀ K =
      dpEnvelopeFiltration hI₀ K N := by
  have hle : dpEnvelopeFiltration hI₀ K N ≤ DPEnvelope.dpIdeal hI₀ K :=
    PaperLib.DividedPowers.filtration_le_self (DPEnvelope.dividedPowers hI₀ K) hN
  rw [AlgHom.toRingHom_eq_coe]
  change RingHom.ker (Ideal.Quotient.mk (dpEnvelopeFiltration hI₀ K N)) ⊓
      DPEnvelope.dpIdeal hI₀ K = dpEnvelopeFiltration hI₀ K N
  rw [Ideal.mk_ker, inf_of_le_left hle]

/-- Divided powers on `truncatedDPEnvelopeIdeal hI₀ K N` for `N ≠ 0`. -/
def truncatedDPEnvelopeDPow {N : ℕ} (hN : N ≠ 0) :
    DividedPowers (truncatedDPEnvelopeIdeal hI₀ K N) :=
  DividedPowers.Quotient.OfSurjective.dividedPowers (DPEnvelope.dividedPowers hI₀ K)
    (truncatedDPEnvelopeMk_surjective hI₀ K N)
    (truncatedDPEnvelopeIdeal_def hI₀ K N)
    (by
      rw [ker_truncatedDPEnvelopeMk_inf_eq hI₀ K hN]
      exact PaperLib.DividedPowers.isSubDPIdeal_filtration (DPEnvelope.dividedPowers hI₀ K) hN)

theorem isDPMorphism_truncatedDPEnvelopeMk {N : ℕ} (hN : N ≠ 0) :
    (DPEnvelope.dividedPowers hI₀ K).IsDPMorphism (truncatedDPEnvelopeDPow hI₀ K hN)
      (truncatedDPEnvelopeMk hI₀ K N).toRingHom :=
  DividedPowers.Quotient.OfSurjective.isDPMorphism (DPEnvelope.dividedPowers hI₀ K)
    (truncatedDPEnvelopeMk_surjective hI₀ K N)
    (truncatedDPEnvelopeIdeal_def hI₀ K N)
    (by
      rw [ker_truncatedDPEnvelopeMk_inf_eq hI₀ K hN]
      exact PaperLib.DividedPowers.isSubDPIdeal_filtration (DPEnvelope.dividedPowers hI₀ K) hN)

theorem filtration_truncatedDPEnvelopeDPow_eq_bot {N : ℕ} (hN : N ≠ 0) :
    PaperLib.DividedPowers.filtration (truncatedDPEnvelopeDPow hI₀ K hN) N = ⊥ := by
  have hsurj : Function.Surjective (truncatedDPEnvelopeMk hI₀ K N).toRingHom :=
    truncatedDPEnvelopeMk_surjective hI₀ K N
  rw [← PaperLib.DividedPowers.IsDPMorphism.map_filtration_eq
    (isDPMorphism_truncatedDPEnvelopeMk hI₀ K hN) hsurj
    (truncatedDPEnvelopeIdeal_def hI₀ K N) N]
  change (dpEnvelopeFiltration hI₀ K N).map
      (Ideal.Quotient.mk (dpEnvelopeFiltration hI₀ K N)) = ⊥
  exact Ideal.map_quotient_self _

/-- Quotient projection `TruncatedDPEnvelopeRing hI₀ K N →ₐ[A] B ⧸ K`. -/
def truncatedDPEnvelopeQ (hIJ : I₀.map (algebraMap A B) ≤ K) {N : ℕ} (hN : N ≠ 0) :
    TruncatedDPEnvelopeRing hI₀ K N →ₐ[A] B ⧸ K :=
  Ideal.Quotient.liftₐ (dpEnvelopeFiltration hI₀ K N)
    (((DPEnvelope.quotientDpIdealEquiv hI₀ K hIJ).toAlgHom.restrictScalars A).comp
      ((Ideal.Quotient.mkₐ B (DPEnvelope.dpIdeal hI₀ K)).restrictScalars A))
    (fun z hz ↦ by
      have hz' : z ∈ DPEnvelope.dpIdeal hI₀ K :=
        PaperLib.DividedPowers.filtration_le_self (DPEnvelope.dividedPowers hI₀ K) hN hz
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hz'])

/-- For any `A`-algebra `(B, K)` with `I₀.map (algebraMap A B) ≤ K` and any `N ≠ 0`, the
`N`-truncated divided-power envelope `D_{B, γ}(K) ⧸ K̄^{[N]} ↠ B ⧸ K` is a nilpotent divided-power
thickening over `(A, I₀, hI₀)`. -/
@[expose]
def truncatedDPEnvelope (hIJ : I₀.map (algebraMap A B) ≤ K) {N : ℕ} (hN : N ≠ 0) :
    NilpotentPDThickening.{u, _, v} A hI₀ where
  S := TruncatedDPEnvelopeRing hI₀ K N
  S₀ := B ⧸ K
  q := truncatedDPEnvelopeQ hI₀ K hIJ hN
  q_surjective := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (algebraMap B (DPEnvelope hI₀ K) b), ?_⟩
    change (DPEnvelope.quotientDpIdealEquiv hI₀ K hIJ)
        (Ideal.Quotient.mk (DPEnvelope.dpIdeal hI₀ K) (algebraMap B (DPEnvelope hI₀ K) b)) =
      Ideal.Quotient.mk K b
    exact DPEnvelope.quotientDpIdealEquiv_mk_algebraMap hI₀ K hIJ b
  I := truncatedDPEnvelopeIdeal hI₀ K N
  ker_q := by
    ext z
    obtain ⟨w, rfl⟩ := truncatedDPEnvelopeMk_surjective hI₀ K N z
    change (((DPEnvelope.quotientDpIdealEquiv hI₀ K hIJ)
        (Ideal.Quotient.mk (DPEnvelope.dpIdeal hI₀ K) w)) = 0) ↔
      Ideal.Quotient.mk (dpEnvelopeFiltration hI₀ K N) w ∈ truncatedDPEnvelopeIdeal hI₀ K N
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hw
      exact Ideal.mem_map_of_mem _ hw
    · intro hw
      rw [truncatedDPEnvelopeIdeal_def] at hw
      change Ideal.Quotient.mk (dpEnvelopeFiltration hI₀ K N) w ∈
          Ideal.map (Ideal.Quotient.mk (dpEnvelopeFiltration hI₀ K N)) (DPEnvelope.dpIdeal hI₀ K)
        at hw
      obtain ⟨u, hu, huw⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hw
      have hsub : w - u ∈ dpEnvelopeFiltration hI₀ K N :=
        Ideal.Quotient.eq.mp huw.symm
      have hsub' : w - u ∈ DPEnvelope.dpIdeal hI₀ K :=
        PaperLib.DividedPowers.filtration_le_self (DPEnvelope.dividedPowers hI₀ K) hN hsub
      simpa using Ideal.add_mem _ hu hsub'
  dpow := truncatedDPEnvelopeDPow hI₀ K hN
  base_compat := by
    have hcomp := DividedPowers.IsDPMorphism.comp (truncatedDPEnvelopeDPow hI₀ K hN)
      (isDPMorphism_truncatedDPEnvelopeMk hI₀ K hN) (DPEnvelope.isDPMorphism_algebraMap_A hIJ)
    have heq : (algebraMap A (TruncatedDPEnvelopeRing hI₀ K N)) =
        (truncatedDPEnvelopeMk hI₀ K N).toRingHom.comp (algebraMap A (DPEnvelope hI₀ K)) :=
      RingHom.ext fun a ↦ ((truncatedDPEnvelopeMk hI₀ K N).restrictScalars A |>.commutes a).symm
    rw [heq]
    exact hcomp
  nilpotent := ⟨N, le_bot_iff.mp ((filtration_truncatedDPEnvelopeDPow_eq_bot hI₀ K hN) ▸
    PaperLib.DividedPowers.pow_le_filtration (truncatedDPEnvelopeDPow hI₀ K hN) N)⟩

/-- For `N ≠ 0`, `truncatedDPEnvelope hI₀ K hIJ hN` is divided-power nilpotent. -/
theorem isPDNilpotent_truncatedDPEnvelope (hIJ : I₀.map (algebraMap A B) ≤ K)
    {N : ℕ} (hN : N ≠ 0) :
    (truncatedDPEnvelope hI₀ K hIJ hN).IsPDNilpotent :=
  ⟨N, hN, filtration_truncatedDPEnvelopeDPow_eq_bot hI₀ K hN⟩

/-- Universal property of `truncatedDPEnvelope`: any `A`-algebra map `g : B →ₐ[A] T.S` sending `K`
into `T.I` where `T.dpow.filtration N = ⊥` descends to the `N`-truncated divided-power
envelope. -/
def truncatedDPEnvelopeLift {N : ℕ}
    (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I) :
    TruncatedDPEnvelopeRing hI₀ K N →ₐ[A] T.S :=
  Ideal.Quotient.liftₐ (dpEnvelopeFiltration hI₀ K N)
    (DPEnvelope.lift T.dpow T.base_compat g hgK)
    (fun z hz ↦ by
      have hdp := DPEnvelope.isDPMorphism_lift T.dpow T.base_compat g hgK
      have hz' := PaperLib.DividedPowers.IsDPMorphism.map_filtration_le hdp N
        (Ideal.mem_map_of_mem _ hz)
      rwa [hTN, Ideal.mem_bot] at hz')

/-- `truncatedDPEnvelopeLift` extends `g : B →ₐ[A] T.S` along
`algebraMap B (TruncatedDPEnvelopeRing hI₀ K N)`. -/
@[simp, grind =]
theorem truncatedDPEnvelopeLift_algebraMap {N : ℕ}
    (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I) (b : B) :
    truncatedDPEnvelopeLift hI₀ K T hTN g hgK
      (algebraMap B (TruncatedDPEnvelopeRing hI₀ K N) b) = g b := by
  change DPEnvelope.lift T.dpow T.base_compat g hgK (algebraMap B (DPEnvelope hI₀ K) b) = g b
  exact DPEnvelope.lift_algebraMap T.dpow T.base_compat g hgK b

/-- `truncatedDPEnvelopeLift` is a divided-power morphism into `T.dpow`. -/
theorem isDPMorphism_truncatedDPEnvelopeLift {N : ℕ} (hN : N ≠ 0)
    (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I) :
    (truncatedDPEnvelopeDPow hI₀ K hN).IsDPMorphism T.dpow
      (truncatedDPEnvelopeLift hI₀ K T hTN g hgK).toRingHom := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨w, rfl⟩ := truncatedDPEnvelopeMk_surjective hI₀ K N x
    change DPEnvelope.lift T.dpow T.base_compat g hgK w ∈ T.I
    obtain ⟨u, hu, huw⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (truncatedDPEnvelopeMk_surjective hI₀ K N)).mp hx
    have hdiff : w - u ∈ dpEnvelopeFiltration hI₀ K N := Ideal.Quotient.eq.mp huw.symm
    have hdp := DPEnvelope.isDPMorphism_lift T.dpow T.base_compat g hgK
    have hdiff0 : DPEnvelope.lift T.dpow T.base_compat g hgK (w - u) = 0 := by
      rw [← Ideal.mem_bot (R := T.S), ← hTN]
      exact PaperLib.DividedPowers.IsDPMorphism.map_filtration_le hdp N
        (Ideal.mem_map_of_mem _ hdiff)
    have hu' : DPEnvelope.lift T.dpow T.base_compat g hgK u ∈ T.I :=
      hdp.1 (Ideal.mem_map_of_mem _ hu)
    simpa [sub_eq_zero.mp (by simpa [map_sub] using hdiff0)] using hu'
  · intro n x hx
    obtain ⟨u, hu, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (truncatedDPEnvelopeMk_surjective hI₀ K N)).mp hx
    have hmk := isDPMorphism_truncatedDPEnvelopeMk hI₀ K hN
    have hdp := DPEnvelope.isDPMorphism_lift T.dpow T.base_compat g hgK
    have h1 : (truncatedDPEnvelopeDPow hI₀ K hN).dpow n (truncatedDPEnvelopeMk hI₀ K N u) =
        truncatedDPEnvelopeMk hI₀ K N ((DPEnvelope.dividedPowers hI₀ K).dpow n u) := hmk.2 u hu
    rw [h1]
    exact hdp.2 u hu

/-- Uniqueness of `truncatedDPEnvelopeLift`: any divided-power `A`-algebra morphism from
`TruncatedDPEnvelopeRing hI₀ K N` into `T.S` extending `g` equals `truncatedDPEnvelopeLift`. -/
theorem truncatedDPEnvelopeLift_unique {N : ℕ} (hN : N ≠ 0)
    (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I)
    {f : TruncatedDPEnvelopeRing hI₀ K N →ₐ[A] T.S}
    (hf : (truncatedDPEnvelopeDPow hI₀ K hN).IsDPMorphism T.dpow f.toRingHom)
    (hfg : ∀ b : B, f (algebraMap B (TruncatedDPEnvelopeRing hI₀ K N) b) = g b) :
    f = truncatedDPEnvelopeLift hI₀ K T hTN g hgK := by
  ext x
  obtain ⟨w, rfl⟩ := truncatedDPEnvelopeMk_surjective hI₀ K N x
  have hcomp : f.comp ((truncatedDPEnvelopeMk hI₀ K N).restrictScalars A) =
      DPEnvelope.lift T.dpow T.base_compat g hgK := by
    apply DPEnvelope.lift_unique T.dpow T.base_compat g hgK
    · exact DividedPowers.IsDPMorphism.comp T.dpow hf
        (isDPMorphism_truncatedDPEnvelopeMk hI₀ K hN)
    · exact hfg
  exact congrArg (fun h : DPEnvelope hI₀ K →ₐ[A] T.S ↦ h w) hcomp

private theorem truncatedDPEnvelopeLift_comm_q (hIJ : I₀.map (algebraMap A B) ≤ K)
    {N : ℕ} (hN : N ≠ 0) (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I) :
    T.q.comp (truncatedDPEnvelopeLift hI₀ K T hTN g hgK) =
      (Ideal.Quotient.liftₐ K (T.q.comp g) fun b hb ↦ by
        rw [AlgHom.comp_apply, ← T.mem_ideal_iff_q_eq_zero]
        exact hgK (Ideal.mem_map_of_mem _ hb)).comp
        (truncatedDPEnvelope hI₀ K hIJ hN).q := by
  change T.q.comp (truncatedDPEnvelopeLift hI₀ K T hTN g hgK) =
    (Ideal.Quotient.liftₐ K (T.q.comp g) _).comp (truncatedDPEnvelopeQ hI₀ K hIJ hN)
  ext x
  obtain ⟨w, rfl⟩ := truncatedDPEnvelopeMk_surjective hI₀ K N x
  obtain ⟨z, rfl⟩ := DPEnvelope.mk_surjective hI₀ K w
  induction z using DividedPowerAlgebra.induction_on with
  | C b =>
    have hmk_b : DPEnvelope.mk hI₀ K (algebraMap B (DividedPowerAlgebra B K) b) =
        algebraMap B (DPEnvelope hI₀ K) b := (DPEnvelope.mk hI₀ K).commutes b
    have hL : T.q (truncatedDPEnvelopeLift hI₀ K T hTN g hgK
        (truncatedDPEnvelopeMk hI₀ K N (DPEnvelope.mk hI₀ K (algebraMap B _ b)))) = T.q (g b) := by
      rw [hmk_b]
      change T.q (DPEnvelope.lift T.dpow T.base_compat g hgK (algebraMap B (DPEnvelope hI₀ K) b)) =
        _
      rw [DPEnvelope.lift_algebraMap]
    have hker_g : ∀ a ∈ K, (T.q.comp g) a = 0 := fun a ha ↦ by
      rw [AlgHom.comp_apply, ← T.mem_ideal_iff_q_eq_zero]
      exact hgK (Ideal.mem_map_of_mem _ ha)
    have hR : (Ideal.Quotient.liftₐ K (T.q.comp g) hker_g)
        (truncatedDPEnvelopeQ hI₀ K hIJ hN
          (truncatedDPEnvelopeMk hI₀ K N (DPEnvelope.mk hI₀ K (algebraMap B _ b)))) =
            T.q (g b) := by
      rw [hmk_b]
      change (Ideal.Quotient.liftₐ K (T.q.comp g) hker_g)
          (DPEnvelope.quotientDpIdealEquiv hI₀ K hIJ
            (Ideal.Quotient.mk (DPEnvelope.dpIdeal hI₀ K) (algebraMap B (DPEnvelope hI₀ K) b))) = _
      rw [DPEnvelope.quotientDpIdealEquiv_mk_algebraMap]
      rfl
    simp only [AlgHom.coe_comp, Function.comp_apply]
    rw [hL, hR]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [AlgHom.coe_comp, Function.comp_apply, map_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | dp f₁ n x₀ ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [DividedPowerAlgebra.dp_zero, mul_one]
      exact ih
    · have hdp_aug : f₁ * DividedPowerAlgebra.dp B n x₀ ∈
          DividedPowerAlgebra.augmentationIdeal B K :=
        Ideal.mul_mem_left _ f₁ (DividedPowerAlgebra.dp_mem_augmentationIdeal hn0 _)
      have hm1 : DPEnvelope.mk hI₀ K (f₁ * DividedPowerAlgebra.dp B n x₀) ∈
          DPEnvelope.dpIdeal hI₀ K := by
        rw [DPEnvelope.dpIdeal_def]
        exact Ideal.mem_map_of_mem _ hdp_aug
      have hm2 : truncatedDPEnvelopeMk hI₀ K N
            (DPEnvelope.mk hI₀ K (f₁ * DividedPowerAlgebra.dp B n x₀)) ∈
          truncatedDPEnvelopeIdeal hI₀ K N := by
        rw [truncatedDPEnvelopeIdeal_def]
        exact Ideal.mem_map_of_mem _ hm1
      have hL : T.q (truncatedDPEnvelopeLift hI₀ K T hTN g hgK
          (truncatedDPEnvelopeMk hI₀ K N
            (DPEnvelope.mk hI₀ K (f₁ * DividedPowerAlgebra.dp B n x₀)))) = 0 := by
        rw [← T.mem_ideal_iff_q_eq_zero]
        exact (isDPMorphism_truncatedDPEnvelopeLift hI₀ K hN T hTN g hgK).1
          (Ideal.mem_map_of_mem _ hm2)
      have hR : truncatedDPEnvelopeQ hI₀ K hIJ hN
          (truncatedDPEnvelopeMk hI₀ K N
            (DPEnvelope.mk hI₀ K (f₁ * DividedPowerAlgebra.dp B n x₀))) = 0 := by
        change (DPEnvelope.quotientDpIdealEquiv hI₀ K hIJ)
            (Ideal.Quotient.mk (DPEnvelope.dpIdeal hI₀ K)
              (DPEnvelope.mk hI₀ K (f₁ * DividedPowerAlgebra.dp B n x₀))) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm1, map_zero]
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [hL, hR, map_zero]

/-- Categorical universal property of `truncatedDPEnvelope` into any thickening `T` with
`PaperLib.DividedPowers.filtration T.dpow N = ⊥`. -/
def truncatedDPEnvelopeHom (hIJ : I₀.map (algebraMap A B) ≤ K) {N : ℕ} (hN : N ≠ 0)
    (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I) :
    PDThickeningHom (truncatedDPEnvelope hI₀ K hIJ hN) T where
  toAlgHom := truncatedDPEnvelopeLift hI₀ K T hTN g hgK
  toBaseAlgHom := Ideal.Quotient.liftₐ K (T.q.comp g) fun b hb ↦ by
    rw [AlgHom.comp_apply, ← T.mem_ideal_iff_q_eq_zero]
    exact hgK (Ideal.mem_map_of_mem _ hb)
  comm_q := truncatedDPEnvelopeLift_comm_q hI₀ K hIJ hN T hTN g hgK
  isDPMorphism := isDPMorphism_truncatedDPEnvelopeLift hI₀ K hN T hTN g hgK

/-- The underlying `A`-algebra homomorphism of `truncatedDPEnvelopeHom` equals
`truncatedDPEnvelopeLift`. -/
theorem truncatedDPEnvelopeHom_toAlgHom (hIJ : I₀.map (algebraMap A B) ≤ K) {N : ℕ}
    (hN : N ≠ 0) (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I) :
    (truncatedDPEnvelopeHom hI₀ K hIJ hN T hTN g hgK).toAlgHom =
      truncatedDPEnvelopeLift hI₀ K T hTN g hgK := by
  dsimp [truncatedDPEnvelopeHom]

/-- The underlying `A`-algebra homomorphism of `truncatedDPEnvelopeHom` extends `g`. -/
@[simp, grind =]
theorem truncatedDPEnvelopeHom_toAlgHom_algebraMap (hIJ : I₀.map (algebraMap A B) ≤ K)
    {N : ℕ} (hN : N ≠ 0) (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I)
    (b : B) :
    (truncatedDPEnvelopeHom hI₀ K hIJ hN T hTN g hgK).toAlgHom
      (algebraMap B (TruncatedDPEnvelopeRing hI₀ K N) b) = g b :=
  truncatedDPEnvelopeLift_algebraMap hI₀ K T hTN g hgK b

/-- Uniqueness of `truncatedDPEnvelopeHom`: any thickening morphism from
`truncatedDPEnvelope hI₀ K hIJ hN` into `T` extending `g` equals
`truncatedDPEnvelopeHom`. -/
theorem truncatedDPEnvelopeHom_unique (hIJ : I₀.map (algebraMap A B) ≤ K) {N : ℕ}
    (hN : N ≠ 0) (T : NilpotentPDThickening.{u, w, w'} A hI₀)
    (hTN : PaperLib.DividedPowers.filtration T.dpow N = ⊥)
    (g : B →ₐ[A] T.S) (hgK : K.map g.toRingHom ≤ T.I)
    {f : PDThickeningHom (truncatedDPEnvelope hI₀ K hIJ hN) T}
    (hfg : ∀ b : B,
      f.toAlgHom (algebraMap B (TruncatedDPEnvelopeRing hI₀ K N) b) = g b) :
    f = truncatedDPEnvelopeHom hI₀ K hIJ hN T hTN g hgK := by
  have hAlg : f.toAlgHom = truncatedDPEnvelopeLift hI₀ K T hTN g hgK :=
    truncatedDPEnvelopeLift_unique hI₀ K hN T hTN g hgK f.isDPMorphism hfg
  refine PDThickeningHom.ext hAlg ?_
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := (truncatedDPEnvelope hI₀ K hIJ hN).q_surjective y
  have h1 : f.toBaseAlgHom ((truncatedDPEnvelope hI₀ K hIJ hN).q x) = T.q (f.toAlgHom x) :=
    AlgHom.congr_fun f.comm_q.symm x
  have h2 : (truncatedDPEnvelopeHom hI₀ K hIJ hN T hTN g hgK).toBaseAlgHom
        ((truncatedDPEnvelope hI₀ K hIJ hN).q x) =
      T.q ((truncatedDPEnvelopeHom hI₀ K hIJ hN T hTN g hgK).toAlgHom x) :=
    AlgHom.congr_fun (truncatedDPEnvelopeHom hI₀ K hIJ hN T hTN g hgK).comm_q.symm x
  rw [h1, h2, hAlg, truncatedDPEnvelopeHom_toAlgHom]

end TruncatedEnvelope

/-! ### 3. Canonical Thickening Witnesses: `ℤ/p²ℤ ↠ ℤ/pℤ` and `R[ε] ↠ R` -/

section Witnesses

section ZModSq

variable (p : ℕ) [hp : Fact p.Prime]

private lemma dp_span_p_sq_mem {n : ℕ} (hn : n ≠ 0) :
    (PadicInt.dividedPowers p).dpow n ((p : ℤ_[p]) ^ 2) ∈ Ideal.span {(p : ℤ_[p]) ^ 2} := by
  have hp2_mem : (p : ℤ_[p]) ^ 2 ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [pow_two]
    exact Ideal.mul_mem_left _ (p : ℤ_[p]) (Ideal.subset_span rfl)
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def, PadicInt.coe_dpow_eq,
    dite_eq_left hp2_mem, Ring.inverse_eq_inv', Padic.padicNormE.mul, norm_inv,
    PadicInt.coe_pow, PadicInt.coe_natCast, _root_.norm_pow, _root_.norm_pow]
  have hlt : (multiplicity p n.factorial : ℤ) < n := by
    exact_mod_cast _root_.multiplicity_factorial_lt_of_ne_zero (p := p) hn
  have hnorm_fac : ‖(n.factorial : ℚ_[p])‖ = (p : ℝ) ^ (-(multiplicity p n.factorial : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      Padic.valuation_natCast]
  have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ) ^ (-(1 : ℤ)) := by simp
  have hp_sq : ((p : ℝ) ^ (-(1 : ℤ))) ^ 2 = (p : ℝ) ^ (-(2 : ℤ)) := by
    rw [← zpow_natCast ((p : ℝ) ^ (-(1 : ℤ))) 2, ← zpow_mul]
    rfl
  rw [hnorm_fac, hnorm_p, ← zpow_neg, neg_neg, hp_sq,
    ← zpow_natCast ((p : ℝ) ^ (-(2 : ℤ))) n, ← zpow_mul,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.elim.ne_zero)]
  refine zpow_le_zpow_right₀ (by exact_mod_cast hp.elim.one_le) ?_
  have hn1 : (1 : ℤ) ≤ n := by omega
  omega

private lemma isSubDPIdeal_ker_toZModPow2 :
    (PadicInt.dividedPowers p).IsSubDPIdeal
      (RingHom.ker (PadicInt.toZModPow (p := p) 2) ⊓ Ideal.span {(p : ℤ_[p])}) := by
  rw [PadicInt.ker_toZModPow 2]
  have hsq_le : Ideal.span {(p : ℤ_[p]) ^ 2} ≤ Ideal.span {(p : ℤ_[p])} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, pow_two]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  rw [inf_of_le_left hsq_le,
    DividedPowers.span_isSubDPIdeal_iff (fun _ hx ↦ hsq_le (Ideal.subset_span hx))]
  intro n hn s hs
  rw [Set.mem_singleton_iff.mp hs]
  exact dp_span_p_sq_mem p hn

private lemma map_span_p_toZModPow2 :
    (Ideal.span {(p : ℤ_[p])}).map (PadicInt.toZModPow (p := p) 2) =
      Ideal.span {(p : ZMod (p ^ 2))} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- Divided powers on the principal ideal `(p) ⊆ ZMod (p ^ 2)` descended from `ℤ_[p]`. -/
def zmodSqDividedPowers : DividedPowers (Ideal.span {(p : ZMod (p ^ 2))}) :=
  DividedPowers.Quotient.OfSurjective.dividedPowers (PadicInt.dividedPowers p)
    (ZMod.ringHom_surjective (PadicInt.toZModPow 2))
    (map_span_p_toZModPow2 p).symm
    (isSubDPIdeal_ker_toZModPow2 p)

theorem zmodSqDividedPowers_isDPMorphism :
    (PadicInt.dividedPowers p).IsDPMorphism (zmodSqDividedPowers p)
      (PadicInt.toZModPow (p := p) 2) :=
  DividedPowers.Quotient.OfSurjective.isDPMorphism (PadicInt.dividedPowers p)
    (ZMod.ringHom_surjective (PadicInt.toZModPow 2))
    (map_span_p_toZModPow2 p).symm
    (isSubDPIdeal_ker_toZModPow2 p)

private lemma toZMod_eq_toZModPow1 :
    (PadicInt.toZMod : ℤ_[p] →+* ZMod p) =
      (ZMod.castHom (by simp : p ∣ p ^ 1) (ZMod p)).comp (PadicInt.toZModPow (p := p) 1) := by
  ext1 x
  have h1 : x - ((PadicInt.toZMod x).val : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    simpa [ZMod.cast_eq_val] using PadicInt.toZMod_spec x
  have h2 : x - (x.appr 1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    simpa using PadicInt.appr_spec 1 x
  have hcongr := PadicInt.zmod_congr_of_sub_mem_max_ideal x (PadicInt.toZMod x).val (x.appr 1) h1 h2
  simp only [RingHom.comp_apply, ZMod.castHom_apply]
  change PadicInt.toZMod x = ZMod.cast (x.appr 1 : ZMod (p ^ 1))
  rw [ZMod.cast_natCast (by simp : p ∣ p ^ 1), ← hcongr, ZMod.natCast_zmod_val]

/-- The canonical nilpotent divided-power thickening `ZMod (p ^ 2) ↠ ZMod p` over `ℤ_[p]`. -/
def zmodSqPDThickening : ZpPDThickening.{0} p :=
  let : Algebra ℤ_[p] (ZMod (p ^ 2)) := (PadicInt.toZModPow (p := p) 2).toAlgebra
  let : Algebra ℤ_[p] (ZMod p) := (PadicInt.toZMod (p := p)).toAlgebra
  { S := ZMod (p ^ 2)
    S₀ := ZMod p
    q :=
      { toRingHom := ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)
        commutes' := fun x ↦ by
          change (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p))
              (PadicInt.toZModPow 2 x) = PadicInt.toZMod x
          rw [toZMod_eq_toZModPow1 p, RingHom.comp_apply, ZMod.castHom_apply, ZMod.castHom_apply]
          have happr2 : PadicInt.toZModPow (p := p) 2 x = (x.appr 2 : ZMod (p ^ 2)) := rfl
          have happr1 : PadicInt.toZModPow (p := p) 1 x = (x.appr 1 : ZMod (p ^ 1)) := rfl
          have hcast := PadicInt.cast_toZModPow (p := p) 1 2 (by norm_num) x
          rw [happr2, happr1] at hcast ⊢
          rw [ZMod.cast_natCast (dvd_pow_self p (by norm_num)),
            ZMod.cast_natCast (by simp : p ∣ p ^ 1)]
          have hdiv := PadicInt.dvd_appr_sub_appr x 1 2 (by norm_num)
          rw [pow_one] at hdiv
          have hsub : (x.appr 2 : ZMod p) - (x.appr 1 : ZMod p) = 0 := by
            rw [← Nat.cast_sub (PadicInt.appr_mono x (by norm_num)), ZMod.natCast_eq_zero_iff]
            exact hdiv
          exact sub_eq_zero.mp hsub }
    q_surjective := ZMod.ringHom_surjective _
    I := Ideal.span {(p : ZMod (p ^ 2))}
    ker_q := by
      ext x
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change (ZMod.castHom (dvd_pow_self p (by norm_num)) (ZMod p)) x = 0 ↔
        x ∈ Ideal.span {(p : ZMod (p ^ 2))}
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff,
        Ideal.mem_span_singleton]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨(k : ZMod (p ^ 2)), ?_⟩
        conv_lhs => rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]
      · rintro ⟨c, hc⟩
        have hc' : x = ((p * c.val : ℕ) : ZMod (p ^ 2)) := by
          simpa [Nat.cast_mul] using hc
        have hdvd : p ∣ (p * c.val) % (p ^ 2) :=
          Nat.dvd_mod_iff (dvd_pow_self p (by norm_num)) |>.mpr (dvd_mul_right p c.val)
        have hval : x.val = (p * c.val) % (p ^ 2) := by
          rw [hc', ZMod.val_natCast]
        exact hval ▸ hdvd
    dpow := zmodSqDividedPowers p
    base_compat := zmodSqDividedPowers_isDPMorphism p
    nilpotent := ⟨2, by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← Nat.cast_pow,
        ZMod.natCast_self]⟩ }

/-- For every odd prime `2 < p`, the canonical thickening `ZMod (p ^ 2) ↠ ZMod p` is
PD-nilpotent. -/
theorem isPDNilpotent_zmodSqPDThickening (hp2 : 2 < p) :
    (zmodSqPDThickening p).IsPDNilpotent := by
  change PaperLib.DividedPowers.IsNilpotent (zmodSqDividedPowers p)
  have hp_nil : _root_.IsNilpotent (p : ZMod (p ^ 2)) :=
    ⟨2, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  rw [PaperLib.DividedPowers.isNilpotent_iff_exists_iterate_dpow_eq_zero (zmodSqDividedPowers p)
    hp.elim hp_nil (Set.finite_singleton _) rfl]
  intro s hs
  rw [Set.mem_singleton_iff.mp hs]
  refine ⟨1, ?_⟩
  rw [Function.iterate_one]
  have hp_mem : (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := Ideal.subset_span rfl
  have hmem : (PadicInt.dividedPowers p).dpow p (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 2} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def, PadicInt.coe_dpow_eq,
      dite_eq_left hp_mem, Ring.inverse_eq_inv', Padic.padicNormE.mul, norm_inv,
      _root_.norm_pow, PadicInt.coe_natCast]
    have hp_prime : p.Prime := Fact.out
    have hfac_eq : (p.factorial : ℚ_[p]) = (p : ℚ_[p]) * ((p - 1).factorial : ℚ_[p]) := by
      exact_mod_cast (Nat.mul_factorial_pred hp_prime.ne_zero).symm
    have h_not_dvd_fac : ∀ k < p, ¬ (p ∣ k.factorial) := by
      intro k hk
      induction k with
      | zero => simpa using hp_prime.not_dvd_one
      | succ k ih =>
        rw [Nat.factorial_succ, hp_prime.dvd_mul]
        rintro (h1 | h2)
        · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
        · exact ih (by omega) h2
    have hnot_dvd : ¬ ((p : ℤ) ∣ (((p - 1).factorial : ℕ) : ℤ)) := by
      rw [Int.natCast_dvd_natCast]
      exact h_not_dvd_fac (p - 1) (Nat.pred_lt hp_prime.ne_zero)
    have hnorm_pred : ‖(((p - 1).factorial : ℕ) : ℚ_[p])‖ = 1 := by
      have heq_int : ‖(((p - 1).factorial : ℕ) : ℚ_[p])‖ =
          ‖((((p - 1).factorial : ℕ) : ℤ) : ℤ_[p])‖ := by
        rw [show (((p - 1).factorial : ℕ) : ℚ_[p]) =
            ((((((p - 1).factorial : ℕ) : ℤ) : ℤ_[p]) : ℚ_[p])) by
          rw [PadicInt.coe_intCast]; push_cast; rfl]
        exact (PadicInt.norm_def).symm
      rw [heq_int]
      refine le_antisymm (PadicInt.norm_le_one _) ?_
      rw [← not_lt]
      exact mt (PadicInt.norm_int_lt_one_iff_dvd (p := p) (((p - 1).factorial : ℕ) : ℤ)).mp
        hnot_dvd
    have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ) ^ (-(1 : ℤ)) := by
      simp
    rw [hfac_eq, Padic.padicNormE.mul, hnorm_pred, mul_one, hnorm_p, ← zpow_neg, neg_neg,
      ← zpow_natCast ((p : ℝ) ^ (-(1 : ℤ))) p, ← zpow_mul,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)]
    refine zpow_le_zpow_right₀ (by exact_mod_cast hp_prime.one_le) ?_
    omega
  have hdp := (zmodSqDividedPowers_isDPMorphism p).map_dpow hp_mem (n := p)
  rw [map_natCast] at hdp
  rw [← hdp]
  have hker : (PadicInt.toZModPow (p := p) 2) ((PadicInt.dividedPowers p).dpow p (p : ℤ_[p])) =
      0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 2]
    exact hmem
  exact hker

theorem isNilpotent_zmodSqDividedPowers (hp2 : 2 < p) :
    PaperLib.DividedPowers.IsNilpotent (zmodSqDividedPowers p) :=
  isPDNilpotent_zmodSqPDThickening p hp2

/-- For `p = 2`, the 2nd divided power of `2` in `ZMod 4` is `2 ≠ 0`. -/
theorem zmodFour_dpow_two_two :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (zmodSqDividedPowers 2).dpow 2 (2 : ZMod 4) = 2 ∧ (2 : ZMod 4) ≠ 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, by decide⟩
  have h2_mem : ((2 : ℕ) : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} := Ideal.subset_span rfl
  have h2_eq : (PadicInt.dividedPowers 2).dpow 2 ((2 : ℕ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by
    apply Subtype.ext
    rw [PadicInt.coe_dpow_eq, dite_eq_left h2_mem, Ring.inverse_eq_inv']
    have hne : ((2 : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    simp only [Nat.factorial_two, PadicInt.coe_natCast, pow_two]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hdp := (zmodSqDividedPowers_isDPMorphism 2).map_dpow h2_mem (n := 2)
  rw [h2_eq, map_natCast] at hdp
  simpa only [Nat.cast_ofNat] using hdp.symm

/-- For `p = 2`, `(ZMod 4 ↠ ZMod 2, (2), γ)` is square-zero (`I^2 = 0`) yet NOT PD-nilpotent. -/
theorem not_isPDNilpotent_zmodSqFour :
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (zmodSqPDThickening 2).IsFirstOrder ∧ ¬ (zmodSqPDThickening 2).IsPDNilpotent := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · have h : (Ideal.span {((2 : ℕ) : ZMod (2 ^ 2))}) ^ 2 = ⊥ := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
      decide
    exact h
  · intro hnil
    change PaperLib.DividedPowers.IsNilpotent (zmodSqDividedPowers 2) at hnil
    have hp_nil : _root_.IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
    rw [PaperLib.DividedPowers.isNilpotent_iff_exists_iterate_dpow_eq_zero (zmodSqDividedPowers 2)
      Nat.prime_two hp_nil (Set.finite_singleton _) rfl] at hnil
    obtain ⟨e, he⟩ := hnil (2 : ZMod 4) (Set.mem_singleton _)
    have hiter : ∀ k : ℕ, ((zmodSqDividedPowers 2).dpow 2)^[k] (2 : ZMod 4) = 2 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact (zmodFour_dpow_two_two).1
    rw [hiter e] at he
    exact (zmodFour_dpow_two_two).2 he

end ZModSq

section DualNumbers

variable (R : Type v) [CommRing R]

private noncomputable instance instDecidableMemKerIdeal :
    DecidablePred (fun x : DualNumber R ↦ x ∈ TrivSqZeroExt.kerIdeal R R) :=
  Classical.decPred _

/-- Canonical divided-power structure on `TrivSqZeroExt.kerIdeal R R ⊆ DualNumber R`, where
`dpow n = 0` for `n ≥ 2`. -/
def dualNumberDividedPowers : DividedPowers (TrivSqZeroExt.kerIdeal R R) :=
  DividedPowers.OfSquareZero.dividedPowers (TrivSqZeroExt.kerIdeal_sq R R)

theorem dualNumberDividedPowers_dpow_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : DualNumber R) :
    (dualNumberDividedPowers R).dpow n x = 0 :=
  DividedPowers.OfSquareZero.dpow_of_two_le (TrivSqZeroExt.kerIdeal_sq R R) hn x

theorem filtration_dualNumberDividedPowers_two :
    PaperLib.DividedPowers.filtration (dualNumberDividedPowers R) 2 = ⊥ :=
  PaperLib.DividedPowers.OfInvertibleFactorial.filtration_eq_bot
    (by simp) (TrivSqZeroExt.kerIdeal_sq R R)

theorem isNilpotent_dualNumberDividedPowers :
    PaperLib.DividedPowers.IsNilpotent (dualNumberDividedPowers R) :=
  ⟨2, by decide, filtration_dualNumberDividedPowers_two R⟩

private theorem isDPMorphism_bot {A B : Type*} [CommRing A] [CommRing B] {L : Ideal B}
    (hL : DividedPowers L) (f : A →+* B) :
    (dividedPowersBot A).IsDPMorphism hL f := by
  rw [DividedPowers.isDPMorphism_iff]
  refine ⟨by simp, fun n hn a ha ↦ ?_⟩
  rw [Ideal.mem_bot.mp ha, map_zero, (dividedPowersBot A).dpow_eval_zero hn,
    hL.dpow_eval_zero hn, map_zero]

/-- The canonical first-order thickening `DualNumber R ↠ R` over `(R, ⊥, dividedPowersBot R)`. -/
def dualNumberPDThickening : NilpotentPDThickening.{v, v, v} R (dividedPowersBot R) where
  S := DualNumber R
  S₀ := R
  q := TrivSqZeroExt.fstHom R R R
  q_surjective := fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩
  I := TrivSqZeroExt.kerIdeal R R
  ker_q := rfl
  dpow := dualNumberDividedPowers R
  base_compat := isDPMorphism_bot (dualNumberDividedPowers R) _
  nilpotent := ⟨2, TrivSqZeroExt.kerIdeal_sq R R⟩

/-- `dualNumberPDThickening R` is a first-order thickening (`I^2 = 0`). -/
theorem isFirstOrder_dualNumberPDThickening :
    (dualNumberPDThickening R).IsFirstOrder :=
  TrivSqZeroExt.kerIdeal_sq R R

/-- `dualNumberPDThickening R` is PD-nilpotent (with `filtration 2 = ⊥`) in all characteristics. -/
theorem isPDNilpotent_dualNumberPDThickening :
    (dualNumberPDThickening R).IsPDNilpotent :=
  isNilpotent_dualNumberDividedPowers R

end DualNumbers

end Witnesses

end MessingCrystal
