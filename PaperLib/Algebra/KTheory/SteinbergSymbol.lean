module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.IntegralDomain
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean

/-!
# Universal Steinberg Symbols and Finite-Field Vanishing

Over a field `F`, a **Steinberg symbol** into a multiplicative commutative group `A` is a
bimultiplicative pairing `s : Fˣ → Fˣ → A` satisfying `s a (1 - a) = 1` whenever `(1 : F) - a ≠ 0`
(J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
University Press, 1971, Section 9, and J. Tate, *Invent. Math.* 36 (1976), 257–274).

## Main declarations

* `Algebra.KTheory.IsSteinbergSymbol`, `Algebra.KTheory.isSteinbergSymbol_iff`,
  `Algebra.KTheory.IsSteinbergSymbol.trivial`, `Algebra.KTheory.IsSteinbergSymbol.mul`,
  `Algebra.KTheory.IsSteinbergSymbol.inv`, `Algebra.KTheory.IsSteinbergSymbol.comp_hom`,
  `Algebra.KTheory.IsSteinbergSymbol.pullback`, `Algebra.KTheory.IsSteinbergSymbol.map_neg_self`,
  `Algebra.KTheory.IsSteinbergSymbol.mul_symm`, `Algebra.KTheory.IsSteinbergSymbol.symm`,
  `Algebra.KTheory.IsSteinbergSymbol.map_self_eq_neg_one`,
  `Algebra.KTheory.IsSteinbergSymbol.map_self_sq`,
  `Algebra.KTheory.IsSteinbergSymbol.of_add_eq_mul`.
* `Algebra.KTheory.steinbergRelSubgroup`, `Algebra.KTheory.SteinbergSymbolGroup`,
  `Algebra.KTheory.steinbergSym`, `Algebra.KTheory.isSteinbergSymbol_steinbergSym`,
  `Algebra.KTheory.SteinbergSymbolGroup.closure_range_steinbergSym`,
  `Algebra.KTheory.SteinbergSymbolGroup.hom_ext`, `Algebra.KTheory.SteinbergSymbolGroup.lift`,
  `Algebra.KTheory.SteinbergSymbolGroup.liftEquiv`, `Algebra.KTheory.SteinbergSymbolGroup.map`,
  `Algebra.KTheory.SteinbergSymbolGroup.equivOfRingEquiv`.
* `Algebra.KTheory.IsSteinbergSymbol.eq_one_of_finite`,
  `Algebra.KTheory.steinbergSym_eq_one_of_finite`,
  `Algebra.KTheory.SteinbergSymbolGroup.instSubsingletonOfFinite`.
* `Algebra.KTheory.isSteinbergSymbol_hilbertSymbol_real`,
  `Algebra.KTheory.steinbergSym_neg_one_real_ne_one`,
  `Algebra.KTheory.orderOf_steinbergSym_neg_one_real`,
  `Algebra.KTheory.steinbergSym_neg_one_rat_ne_one`,
  `Algebra.KTheory.orderOf_steinbergSym_neg_one_rat`,
  `Algebra.KTheory.instNontrivialSteinbergSymbolGroupReal`,
  `Algebra.KTheory.instNontrivialSteinbergSymbolGroupRat`,
  `Algebra.KTheory.dyadicParityPairing`,
  `Algebra.KTheory.not_isSteinbergSymbol_dyadicParityPairing`.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory

/-! ### 1. Steinberg symbols and Milnor's symbol calculus -/

/-- A pairing `s : Fˣ → Fˣ → A` from the unit group of a field `F` into a multiplicative
commutative group `A` is a **Steinberg symbol** (Milnor, Section 9) if it is bimultiplicative
and satisfies the Steinberg relation `s a (1 - a) = 1` whenever `(1 : F) - a ≠ 0`. -/
structure IsSteinbergSymbol {F A : Type*} [Field F] [CommGroup A] (s : Fˣ → Fˣ → A) : Prop where
  /-- Left multiplicativity `s (a₁ * a₂) b = s a₁ b * s a₂ b`. -/
  map_mul_left : ∀ a₁ a₂ b : Fˣ, s (a₁ * a₂) b = s a₁ b * s a₂ b
  /-- Right multiplicativity `s a (b₁ * b₂) = s a b₁ * s a b₂`. -/
  map_mul_right : ∀ a b₁ b₂ : Fˣ, s a (b₁ * b₂) = s a b₁ * s a b₂
  /-- The Steinberg relation `s a (1 - a) = 1` for every `a : Fˣ` with `(1 : F) - a ≠ 0`. -/
  steinberg : ∀ (a : Fˣ) (ha : (1 : F) - a ≠ 0), s a (Units.mk0 (1 - a) ha) = 1

/-- Logical characterization of `Algebra.KTheory.IsSteinbergSymbol` in terms of left
multiplicativity, right multiplicativity, and the Steinberg relation. -/
theorem isSteinbergSymbol_iff {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A} :
    IsSteinbergSymbol s ↔
      (∀ a₁ a₂ b : Fˣ, s (a₁ * a₂) b = s a₁ b * s a₂ b) ∧
        (∀ a b₁ b₂ : Fˣ, s a (b₁ * b₂) = s a b₁ * s a b₂) ∧
        ∀ (a : Fˣ) (ha : (1 : F) - a ≠ 0), s a (Units.mk0 (1 - a) ha) = 1 := by
  constructor
  · intro hs
    exact ⟨hs.map_mul_left, hs.map_mul_right, hs.steinberg⟩
  · rintro ⟨hl, hr, hst⟩
    exact ⟨hl, hr, hst⟩

namespace IsSteinbergSymbol

section Constructions

/-- The constant map `(a, b) ↦ 1` is a Steinberg symbol over any field `F`. -/
theorem trivial {F A : Type*} [Field F] [CommGroup A] :
    IsSteinbergSymbol (fun _ _ : Fˣ ↦ (1 : A)) where
  map_mul_left _ _ _ := (mul_one 1).symm
  map_mul_right _ _ _ := (mul_one 1).symm
  steinberg _ _ := by rfl

/-- The pointwise product of two Steinberg symbols into `A` is a Steinberg symbol. -/
theorem mul {F A : Type*} [Field F] [CommGroup A] {s₁ s₂ : Fˣ → Fˣ → A}
    (hs₁ : IsSteinbergSymbol s₁) (hs₂ : IsSteinbergSymbol s₂) :
    IsSteinbergSymbol (fun a b ↦ s₁ a b * s₂ a b) where
  map_mul_left a₁ a₂ b := by
    rw [hs₁.map_mul_left, hs₂.map_mul_left, mul_mul_mul_comm]
  map_mul_right a b₁ b₂ := by
    rw [hs₁.map_mul_right, hs₂.map_mul_right, mul_mul_mul_comm]
  steinberg a ha := by
    rw [hs₁.steinberg a ha, hs₂.steinberg a ha, mul_one]

/-- The pointwise inverse of a Steinberg symbol into `A` is a Steinberg symbol. -/
theorem inv {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) :
    IsSteinbergSymbol (fun a b ↦ (s a b)⁻¹) where
  map_mul_left a₁ a₂ b := by
    rw [hs.map_mul_left, mul_inv]
  map_mul_right a b₁ b₂ := by
    rw [hs.map_mul_right, mul_inv]
  steinberg a ha := by
    rw [hs.steinberg a ha, inv_one]

/-- Postcomposing a Steinberg symbol with a group homomorphism `φ : A →* B` yields a Steinberg
symbol into `B`. -/
theorem comp_hom {F A B : Type*} [Field F] [CommGroup A] [CommGroup B] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) (φ : A →* B) :
    IsSteinbergSymbol (fun a b ↦ φ (s a b)) where
  map_mul_left a₁ a₂ b := by
    rw [hs.map_mul_left, map_mul]
  map_mul_right a b₁ b₂ := by
    rw [hs.map_mul_right, map_mul]
  steinberg a ha := by
    rw [hs.steinberg a ha, map_one]

/-- Pulling back a Steinberg symbol along a field homomorphism `f : E →+* F` yields a Steinberg
symbol on `E`. -/
theorem pullback {E F A : Type*} [Field E] [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) (f : E →+* F) :
    IsSteinbergSymbol
      (fun a b ↦ s (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b)) where
  map_mul_left a₁ a₂ b := by
    rw [map_mul, hs.map_mul_left]
  map_mul_right a b₁ b₂ := by
    rw [map_mul, hs.map_mul_right]
  steinberg a ha := by
    have hf : (1 : F) - (Units.map f.toMonoidHom a : Fˣ) ≠ 0 := by
      change (1 : F) - f a ≠ 0
      rw [← map_one f, ← map_sub]
      exact map_ne_zero_of_mem_nonZeroDivisors f f.injective (mem_nonZeroDivisors_of_ne_zero ha)
    have hmk :
        Units.map f.toMonoidHom (Units.mk0 ((1 : E) - a) ha) =
          Units.mk0 ((1 : F) - (Units.map f.toMonoidHom a : Fˣ)) hf := by
      ext
      change f ((1 : E) - a) = (1 : F) - f a
      rw [map_sub, map_one]
    rw [hmk]
    exact hs.steinberg (Units.map f.toMonoidHom a) hf

end Constructions

section Calculus

variable {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}

/-- Left slice `a ↦ s a b` of a Steinberg symbol bundled as a monoid homomorphism `Fˣ →* A`. -/
def homLeft (hs : IsSteinbergSymbol s) (b : Fˣ) : Fˣ →* A where
  toFun a := s a b
  map_one' := by
    apply mul_left_cancel (a := s 1 b)
    rw [← hs.map_mul_left, one_mul, mul_one]
  map_mul' a₁ a₂ := hs.map_mul_left a₁ a₂ b

/-- Evaluation of `IsSteinbergSymbol.homLeft`. -/
@[simp]
theorem homLeft_apply (hs : IsSteinbergSymbol s) (b a : Fˣ) :
    hs.homLeft b a = s a b := by rfl

/-- Right slice `b ↦ s a b` of a Steinberg symbol bundled as a monoid homomorphism `Fˣ →* A`. -/
def homRight (hs : IsSteinbergSymbol s) (a : Fˣ) : Fˣ →* A where
  toFun b := s a b
  map_one' := by
    apply mul_left_cancel (a := s a 1)
    rw [← hs.map_mul_right, one_mul, mul_one]
  map_mul' b₁ b₂ := hs.map_mul_right a b₁ b₂

/-- Evaluation of `IsSteinbergSymbol.homRight`. -/
@[simp]
theorem homRight_apply (hs : IsSteinbergSymbol s) (a b : Fˣ) :
    hs.homRight a b = s a b := by rfl

/-- A Steinberg symbol sends `1` in its first argument to `1`. -/
theorem map_one_left (hs : IsSteinbergSymbol s) (b : Fˣ) : s 1 b = 1 :=
  (hs.homLeft b).map_one

/-- A Steinberg symbol sends `1` in its second argument to `1`. -/
theorem map_one_right (hs : IsSteinbergSymbol s) (a : Fˣ) : s a 1 = 1 :=
  (hs.homRight a).map_one

/-- Inverting the first argument of a Steinberg symbol inverts its value. -/
theorem map_inv_left (hs : IsSteinbergSymbol s) (a b : Fˣ) : s a⁻¹ b = (s a b)⁻¹ :=
  (hs.homLeft b).map_inv a

/-- Inverting the second argument of a Steinberg symbol inverts its value. -/
theorem map_inv_right (hs : IsSteinbergSymbol s) (a b : Fˣ) : s a b⁻¹ = (s a b)⁻¹ :=
  (hs.homRight a).map_inv b

/-- Division in the first argument of a Steinberg symbol: `s (a₁ / a₂) b = s a₁ b / s a₂ b`. -/
theorem map_div_left (hs : IsSteinbergSymbol s) (a₁ a₂ b : Fˣ) :
    s (a₁ / a₂) b = s a₁ b / s a₂ b :=
  (hs.homLeft b).map_div a₁ a₂

/-- Division in the second argument of a Steinberg symbol: `s a (b₁ / b₂) = s a b₁ / s a b₂`. -/
theorem map_div_right (hs : IsSteinbergSymbol s) (a b₁ b₂ : Fˣ) :
    s a (b₁ / b₂) = s a b₁ / s a b₂ :=
  (hs.homRight a).map_div b₁ b₂

/-- Natural power law in the first argument of a Steinberg symbol: `s (a ^ n) b = s a b ^ n`. -/
theorem map_pow_left (hs : IsSteinbergSymbol s) (a b : Fˣ) (n : ℕ) :
    s (a ^ n) b = s a b ^ n :=
  (hs.homLeft b).map_pow a n

/-- Natural power law in the second argument of a Steinberg symbol: `s a (b ^ n) = s a b ^ n`. -/
theorem map_pow_right (hs : IsSteinbergSymbol s) (a b : Fˣ) (n : ℕ) :
    s a (b ^ n) = s a b ^ n :=
  (hs.homRight a).map_pow b n

/-- Integer power law in the first argument of a Steinberg symbol: `s (a ^ n) b = s a b ^ n`. -/
theorem map_zpow_left (hs : IsSteinbergSymbol s) (a b : Fˣ) (n : ℤ) :
    s (a ^ n) b = s a b ^ n :=
  (hs.homLeft b).map_zpow a n

/-- Integer power law in the second argument of a Steinberg symbol: `s a (b ^ n) = s a b ^ n`. -/
theorem map_zpow_right (hs : IsSteinbergSymbol s) (a b : Fˣ) (n : ℤ) :
    s a (b ^ n) = s a b ^ n :=
  (hs.homRight a).map_zpow b n

/-- Symmetric form of the Steinberg relation: if `(a : F) + b = 1`, then `s a b = 1`. -/
theorem of_add_eq_one (hs : IsSteinbergSymbol s) {a b : Fˣ} (h : (a : F) + b = 1) :
    s a b = 1 := by
  have hsub : (1 : F) - a = b := (eq_sub_of_add_eq' h).symm
  have ha : (1 : F) - a ≠ 0 := by
    rw [hsub]
    exact b.ne_zero
  have hb : b = Units.mk0 ((1 : F) - a) ha := by
    ext
    exact hsub.symm
  rw [hb]
  exact hs.steinberg a ha

/-- **Milnor, Lemma 9.8 (Self-negation)**: every Steinberg symbol satisfies `s a (-a) = 1` for
all `a : Fˣ` in arbitrary characteristic. -/
theorem map_neg_self (hs : IsSteinbergSymbol s) (a : Fˣ) : s a (-a) = 1 := by
  by_cases ha1 : a = 1
  · subst ha1
    exact hs.map_one_left (-1)
  · have h1 : (1 : F) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha1 (Units.ext h.symm)
    have ha_inv : a⁻¹ ≠ 1 := inv_ne_one.mpr ha1
    have h2 : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := sub_ne_zero.mpr fun h ↦ ha_inv (Units.ext h.symm)
    have hfact : Units.mk0 ((1 : F) - a) h1 = (-a) * Units.mk0 ((1 : F) - (a⁻¹ : Fˣ)) h2 := by
      ext
      simp only [Units.val_mk0, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
      rw [neg_mul, mul_sub, mul_one, mul_inv_cancel₀ a.ne_zero]
      ring
    have hst1 := hs.steinberg a h1
    have hst2 := hs.steinberg a⁻¹ h2
    rw [hs.map_inv_left, inv_eq_one] at hst2
    rw [hfact, hs.map_mul_right, hst2, mul_one] at hst1
    exact hst1

/-- **Milnor, Corollary 9.9 (Skew-symmetry product form)**: `s a b * s b a = 1` for all
`a, b : Fˣ`. -/
theorem mul_symm (hs : IsSteinbergSymbol s) (a b : Fˣ) : s a b * s b a = 1 := by
  have hab := hs.map_neg_self (a * b)
  have hneg1 : -(a * b) = (-a) * b := by
    ext
    simp
  have hneg2 : (-a) * b = a * (-b) := by
    ext
    simp
  rw [hneg1, hs.map_mul_left, hs.map_mul_right a (-a) b, hs.map_neg_self a, one_mul] at hab
  rw [hneg2, hs.map_mul_right b a (-b), hs.map_neg_self b, mul_one] at hab
  exact hab

/-- **Milnor, Corollary 9.9 (Skew-symmetry)**: `s b a = (s a b)⁻¹` for all `a, b : Fˣ`. -/
theorem symm (hs : IsSteinbergSymbol s) (a b : Fˣ) : s b a = (s a b)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hs.mul_symm a b)

/-- Diagonal identity for a Steinberg symbol: `s a a = s a (-1)` for every `a : Fˣ`. -/
theorem map_self_eq_neg_one (hs : IsSteinbergSymbol s) (a : Fˣ) : s a a = s a (-1) := by
  have hprod : s a (-1) * s a a = 1 := by
    rw [← hs.map_mul_right]
    have hneg : (-1 : Fˣ) * a = -a := by
      ext
      simp
    rw [hneg]
    exact hs.map_neg_self a
  have hsq : s a (-1) * s a (-1) = 1 := by
    rw [← hs.map_mul_right]
    have hone : (-1 : Fˣ) * (-1 : Fˣ) = 1 := by
      ext
      simp
    rw [hone]
    exact hs.map_one_right a
  exact mul_left_cancel (hprod.trans hsq.symm)

/-- Values of a Steinberg symbol at `-1` on the left have exponent dividing `2`:
`s (-1) a ^ 2 = 1`. -/
theorem map_neg_one_left_sq (hs : IsSteinbergSymbol s) (a : Fˣ) : s (-1) a ^ 2 = 1 := by
  rw [← hs.map_pow_left]
  have hone : (-1 : Fˣ) ^ 2 = 1 := by
    ext
    simp
  rw [hone]
  exact hs.map_one_left a

/-- Values of a Steinberg symbol at `-1` on the right have exponent dividing `2`:
`s a (-1) ^ 2 = 1`. -/
theorem map_neg_one_right_sq (hs : IsSteinbergSymbol s) (a : Fˣ) : s a (-1) ^ 2 = 1 := by
  rw [← hs.map_pow_right]
  have hone : (-1 : Fˣ) ^ 2 = 1 := by
    ext
    simp
  rw [hone]
  exact hs.map_one_right a

/-- Diagonal values of a Steinberg symbol have exponent dividing `2`: `s a a ^ 2 = 1`. -/
theorem map_self_sq (hs : IsSteinbergSymbol s) (a : Fˣ) : s a a ^ 2 = 1 := by
  rw [hs.map_self_eq_neg_one a]
  exact hs.map_neg_one_right_sq a

/-- Multiplicative-sum identity: if `(a : F) + b = a * b` for `a, b : Fˣ`, then `s a b = 1`
(since `(a⁻¹ : F) + b⁻¹ = 1`). -/
theorem of_add_eq_mul (hs : IsSteinbergSymbol s) {a b : Fˣ} (h : (a : F) + b = a * b) :
    s a b = 1 := by
  have hinv_add : ((a⁻¹ : Fˣ) : F) + ((b⁻¹ : Fˣ) : F) = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero a.ne_zero b.ne_zero)
    simp only [Units.val_inv_eq_inv_val, one_mul, add_mul]
    have ha_cancel : (a : F)⁻¹ * ((a : F) * b) = b := inv_mul_cancel_left₀ a.ne_zero b
    have hb_cancel : (b : F)⁻¹ * ((a : F) * b) = a := by
      rw [mul_comm (a : F) b]
      exact inv_mul_cancel_left₀ b.ne_zero a
    rw [ha_cancel, hb_cancel, add_comm]
    exact h
  have hinv_sym := hs.of_add_eq_one hinv_add
  rw [hs.map_inv_left, hs.map_inv_right, inv_inv] at hinv_sym
  exact hinv_sym

end Calculus

end IsSteinbergSymbol

/-! ### 2. Universal Steinberg symbol group `SteinbergSymbolGroup F` -/

/-- Generating set of additive Steinberg relations in `FreeAbelianGroup (Fˣ × Fˣ)`, comprising
left-multiplicativity relators `[a₁ * a₂, b] - [a₁, b] - [a₂, b]`, right-multiplicativity
relators `[a, b₁ * b₂] - [a, b₁] - [a, b₂]`, and Steinberg relators `[a, 1 - a]` for
`(1 : F) - a ≠ 0`. -/
def steinbergRelSet (F : Type*) [Field F] : Set (FreeAbelianGroup (Fˣ × Fˣ)) :=
  {r | ∃ a₁ a₂ b : Fˣ,
      r = FreeAbelianGroup.of (a₁ * a₂, b) - FreeAbelianGroup.of (a₁, b) -
        FreeAbelianGroup.of (a₂, b)} ∪
  {r | ∃ a b₁ b₂ : Fˣ,
      r = FreeAbelianGroup.of (a, b₁ * b₂) - FreeAbelianGroup.of (a, b₁) -
        FreeAbelianGroup.of (a, b₂)} ∪
  {r | ∃ (a : Fˣ) (ha : (1 : F) - a ≠ 0),
      r = FreeAbelianGroup.of (a, Units.mk0 ((1 : F) - a) ha)}

/-- The additive subgroup of `FreeAbelianGroup (Fˣ × Fˣ)` generated by bimultiplicativity and
Steinberg relators `steinbergRelSet F`. -/
def steinbergRelSubgroup (F : Type*) [Field F] : AddSubgroup (FreeAbelianGroup (Fˣ × Fˣ)) :=
  AddSubgroup.closure (steinbergRelSet F)

/-- The **universal Steinberg symbol group** `Sym(F)` of a field `F`, defined as the
multiplicative group of the quotient of `FreeAbelianGroup (Fˣ × Fˣ)` by `steinbergRelSubgroup F`. -/
@[expose]
def SteinbergSymbolGroup (F : Type*) [Field F] : Type _ :=
  Multiplicative (FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F)

/-- Canonical multiplicative commutative group structure on `SteinbergSymbolGroup F`. -/
scoped instance instCommGroupSteinbergSymbolGroup (F : Type*) [Field F] :
    CommGroup (SteinbergSymbolGroup F) :=
  inferInstanceAs
    (CommGroup (Multiplicative (FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F)))

/-- Canonical `Inhabited` instance on `SteinbergSymbolGroup F` pointed at `1`. -/
scoped instance instInhabitedSteinbergSymbolGroup (F : Type*) [Field F] :
    Inhabited (SteinbergSymbolGroup F) := ⟨1⟩

/-- The universal **Steinberg symbol** `{a, b} ∈ SteinbergSymbolGroup F` of two units
`a, b : Fˣ`. -/
@[expose]
def steinbergSym {F : Type*} [Field F] (a b : Fˣ) : SteinbergSymbolGroup F :=
  Multiplicative.ofAdd
    (QuotientAddGroup.mk (s := steinbergRelSubgroup F) (FreeAbelianGroup.of (a, b)))

private lemma mem_steinbergRelSubgroup_mul_left {F : Type*} [Field F] (a₁ a₂ b : Fˣ) :
    FreeAbelianGroup.of (a₁ * a₂, b) - FreeAbelianGroup.of (a₁, b) -
        FreeAbelianGroup.of (a₂, b) ∈ steinbergRelSubgroup F := by
  apply AddSubgroup.subset_closure
  rw [steinbergRelSet, Set.mem_union, Set.mem_union]
  exact Or.inl (Or.inl ⟨a₁, a₂, b, rfl⟩)

private lemma mem_steinbergRelSubgroup_mul_right {F : Type*} [Field F] (a b₁ b₂ : Fˣ) :
    FreeAbelianGroup.of (a, b₁ * b₂) - FreeAbelianGroup.of (a, b₁) -
        FreeAbelianGroup.of (a, b₂) ∈ steinbergRelSubgroup F := by
  apply AddSubgroup.subset_closure
  rw [steinbergRelSet, Set.mem_union, Set.mem_union]
  exact Or.inl (Or.inr ⟨a, b₁, b₂, rfl⟩)

private lemma mem_steinbergRelSubgroup_one_sub {F : Type*} [Field F] (a : Fˣ)
    (ha : (1 : F) - a ≠ 0) :
    FreeAbelianGroup.of (a, Units.mk0 ((1 : F) - a) ha) ∈ steinbergRelSubgroup F := by
  apply AddSubgroup.subset_closure
  rw [steinbergRelSet, Set.mem_union]
  exact Or.inr ⟨a, ha, rfl⟩

/-- Left multiplicativity of the universal Steinberg symbol:
`steinbergSym (a₁ * a₂) b = steinbergSym a₁ b * steinbergSym a₂ b`. -/
@[simp]
theorem steinbergSym_mul_left {F : Type*} [Field F] (a₁ a₂ b : Fˣ) :
    steinbergSym (a₁ * a₂) b = steinbergSym a₁ b * steinbergSym a₂ b := by
  apply (Multiplicative.toAdd (α := FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F)).injective
  change QuotientAddGroup.mk (FreeAbelianGroup.of (a₁ * a₂, b)) =
    QuotientAddGroup.mk (FreeAbelianGroup.of (a₁, b)) +
      QuotientAddGroup.mk (FreeAbelianGroup.of (a₂, b))
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem, sub_add_eq_sub_sub]
  exact mem_steinbergRelSubgroup_mul_left a₁ a₂ b

/-- Right multiplicativity of the universal Steinberg symbol:
`steinbergSym a (b₁ * b₂) = steinbergSym a b₁ * steinbergSym a b₂`. -/
@[simp]
theorem steinbergSym_mul_right {F : Type*} [Field F] (a b₁ b₂ : Fˣ) :
    steinbergSym a (b₁ * b₂) = steinbergSym a b₁ * steinbergSym a b₂ := by
  apply (Multiplicative.toAdd (α := FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F)).injective
  change QuotientAddGroup.mk (FreeAbelianGroup.of (a, b₁ * b₂)) =
    QuotientAddGroup.mk (FreeAbelianGroup.of (a, b₁)) +
      QuotientAddGroup.mk (FreeAbelianGroup.of (a, b₂))
  rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem, sub_add_eq_sub_sub]
  exact mem_steinbergRelSubgroup_mul_right a b₁ b₂

/-- The Steinberg relation `{a, 1 - a} = 1` in `SteinbergSymbolGroup F` whenever
`(1 : F) - a ≠ 0`. -/
@[simp]
theorem steinbergSym_one_sub {F : Type*} [Field F] (a : Fˣ) (ha : (1 : F) - a ≠ 0) :
    steinbergSym a (Units.mk0 ((1 : F) - a) ha) = 1 := by
  apply (Multiplicative.toAdd (α := FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F)).injective
  change QuotientAddGroup.mk (FreeAbelianGroup.of (a, Units.mk0 ((1 : F) - a) ha)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact mem_steinbergRelSubgroup_one_sub a ha

/-- The canonical pairing `steinbergSym : Fˣ → Fˣ → SteinbergSymbolGroup F` is a Steinberg
symbol. -/
theorem isSteinbergSymbol_steinbergSym {F : Type*} [Field F] :
    IsSteinbergSymbol (steinbergSym (F := F)) where
  map_mul_left := steinbergSym_mul_left
  map_mul_right := steinbergSym_mul_right
  steinberg := steinbergSym_one_sub

/-- `{1, b} = 1` in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_one_left {F : Type*} [Field F] (b : Fˣ) :
    steinbergSym (1 : Fˣ) b = 1 := isSteinbergSymbol_steinbergSym.map_one_left b

/-- `{a, 1} = 1` in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_one_right {F : Type*} [Field F] (a : Fˣ) :
    steinbergSym a (1 : Fˣ) = 1 := isSteinbergSymbol_steinbergSym.map_one_right a

/-- `{a⁻¹, b} = {a, b}⁻¹` in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_inv_left {F : Type*} [Field F] (a b : Fˣ) :
    steinbergSym a⁻¹ b = (steinbergSym a b)⁻¹ := isSteinbergSymbol_steinbergSym.map_inv_left a b

/-- `{a, b⁻¹} = {a, b}⁻¹` in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_inv_right {F : Type*} [Field F] (a b : Fˣ) :
    steinbergSym a b⁻¹ = (steinbergSym a b)⁻¹ := isSteinbergSymbol_steinbergSym.map_inv_right a b

/-- `{a₁ / a₂, b} = {a₁, b} / {a₂, b}` in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_div_left {F : Type*} [Field F] (a₁ a₂ b : Fˣ) :
    steinbergSym (a₁ / a₂) b = steinbergSym a₁ b / steinbergSym a₂ b :=
  isSteinbergSymbol_steinbergSym.map_div_left a₁ a₂ b

/-- `{a, b₁ / b₂} = {a, b₁} / {a, b₂}` in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_div_right {F : Type*} [Field F] (a b₁ b₂ : Fˣ) :
    steinbergSym a (b₁ / b₂) = steinbergSym a b₁ / steinbergSym a b₂ :=
  isSteinbergSymbol_steinbergSym.map_div_right a b₁ b₂

/-- `{a ^ n, b} = {a, b} ^ n` (`n : ℕ`) in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_pow_left {F : Type*} [Field F] (a b : Fˣ) (n : ℕ) :
    steinbergSym (a ^ n) b = steinbergSym a b ^ n :=
  isSteinbergSymbol_steinbergSym.map_pow_left a b n

/-- `{a, b ^ n} = {a, b} ^ n` (`n : ℕ`) in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_pow_right {F : Type*} [Field F] (a b : Fˣ) (n : ℕ) :
    steinbergSym a (b ^ n) = steinbergSym a b ^ n :=
  isSteinbergSymbol_steinbergSym.map_pow_right a b n

/-- `{a ^ n, b} = {a, b} ^ n` (`n : ℤ`) in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_zpow_left {F : Type*} [Field F] (a b : Fˣ) (n : ℤ) :
    steinbergSym (a ^ n) b = steinbergSym a b ^ n :=
  isSteinbergSymbol_steinbergSym.map_zpow_left a b n

/-- `{a, b ^ n} = {a, b} ^ n` (`n : ℤ`) in `SteinbergSymbolGroup F`. -/
@[simp] theorem steinbergSym_zpow_right {F : Type*} [Field F] (a b : Fˣ) (n : ℤ) :
    steinbergSym a (b ^ n) = steinbergSym a b ^ n :=
  isSteinbergSymbol_steinbergSym.map_zpow_right a b n

/-- If `(a : F) + b = 1` for `a, b : Fˣ`, then `{a, b} = 1` in `SteinbergSymbolGroup F`. -/
theorem steinbergSym_of_add_eq_one {F : Type*} [Field F] {a b : Fˣ} (h : (a : F) + b = 1) :
    steinbergSym a b = 1 := isSteinbergSymbol_steinbergSym.of_add_eq_one h

/-- If `(a : F) + b = a * b` for `a, b : Fˣ`, then `{a, b} = 1` in `SteinbergSymbolGroup F`. -/
theorem steinbergSym_of_add_eq_mul {F : Type*} [Field F] {a b : Fˣ} (h : (a : F) + b = a * b) :
    steinbergSym a b = 1 := isSteinbergSymbol_steinbergSym.of_add_eq_mul h

/-- Milnor's self-negation identity `{a, -a} = 1` in `SteinbergSymbolGroup F`. -/
@[simp]
theorem steinbergSym_neg_self {F : Type*} [Field F] (a : Fˣ) :
    steinbergSym a (-a) = 1 := isSteinbergSymbol_steinbergSym.map_neg_self a

/-- Skew-symmetry in product form `{a, b} * {b, a} = 1` in `SteinbergSymbolGroup F`. -/
theorem steinbergSym_mul_symm {F : Type*} [Field F] (a b : Fˣ) :
    steinbergSym a b * steinbergSym b a = 1 := isSteinbergSymbol_steinbergSym.mul_symm a b

/-- Skew-symmetry `{b, a} = {a, b}⁻¹` in `SteinbergSymbolGroup F`. -/
theorem steinbergSym_symm {F : Type*} [Field F] (a b : Fˣ) :
    steinbergSym b a = (steinbergSym a b)⁻¹ := isSteinbergSymbol_steinbergSym.symm a b

/-- Diagonal reduction `{a, a} = {a, -1}` in `SteinbergSymbolGroup F`. -/
theorem steinbergSym_self {F : Type*} [Field F] (a : Fˣ) :
    steinbergSym a a = steinbergSym a (-1) := isSteinbergSymbol_steinbergSym.map_self_eq_neg_one a

/-- Every diagonal symbol `{a, a}` has square `1` in `SteinbergSymbolGroup F`. -/
@[simp]
theorem steinbergSym_self_sq {F : Type*} [Field F] (a : Fˣ) :
    steinbergSym a a ^ 2 = 1 := isSteinbergSymbol_steinbergSym.map_self_sq a

namespace SteinbergSymbolGroup

/-- `SteinbergSymbolGroup F` is generated as a group by the pure Steinberg symbols
`steinbergSym a b` (`a, b : Fˣ`). -/
theorem closure_range_steinbergSym (F : Type*) [Field F] :
    Subgroup.closure {x : SteinbergSymbolGroup F | ∃ a b : Fˣ, steinbergSym a b = x} = ⊤ := by
  let G : Subgroup (SteinbergSymbolGroup F) :=
    Subgroup.closure {x : SteinbergSymbolGroup F | ∃ a b : Fˣ, steinbergSym a b = x}
  rw [Subgroup.eq_top_iff']
  intro x
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective (steinbergRelSubgroup F)
    (Multiplicative.toAdd (α := FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F) x)
  have hx : x = Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) w) := by
    apply (Multiplicative.toAdd
      (α := FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F)).injective
    exact hw.symm
  rw [hx]
  refine FreeAbelianGroup.induction_on
    (motive := fun z ↦
      Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) z) ∈ G)
    w G.one_mem ?_ ?_ ?_
  · rintro ⟨a, b⟩
    exact Subgroup.subset_closure ⟨a, b, rfl⟩
  · rintro ⟨a, b⟩ hab
    change (steinbergSym a b)⁻¹ ∈ G
    exact G.inv_mem hab
  · intro u v hu hv
    change Multiplicative.ofAdd (QuotientAddGroup.mk u + QuotientAddGroup.mk v) ∈ G
    exact G.mul_mem hu hv

/-- Two monoid homomorphisms out of `SteinbergSymbolGroup F` are equal if they agree on all
pure symbols `steinbergSym a b`. -/
theorem hom_ext {F M : Type*} [Field F] [Monoid M] {f g : SteinbergSymbolGroup F →* M}
    (h : ∀ a b : Fˣ, f (steinbergSym a b) = g (steinbergSym a b)) : f = g := by
  ext x
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective (steinbergRelSubgroup F)
    (Multiplicative.toAdd (α := FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F) x)
  have hx : x = Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) w) := by
    apply (Multiplicative.toAdd
      (α := FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F)).injective
    exact hw.symm
  suffices hu : f.toHomUnits x = g.toHomUnits x from congrArg Units.val hu
  rw [hx]
  refine FreeAbelianGroup.induction_on
    (motive := fun z ↦
      f.toHomUnits (Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) z)) =
        g.toHomUnits (Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) z)))
    w ?_ ?_ ?_ ?_
  · change f.toHomUnits 1 = g.toHomUnits 1
    simp
  · rintro ⟨a, b⟩
    exact Units.ext (h a b)
  · rintro ⟨a, b⟩ _
    have hu_eq : f.toHomUnits (steinbergSym a b) = g.toHomUnits (steinbergSym a b) :=
      Units.ext (h a b)
    change f.toHomUnits (steinbergSym a b)⁻¹ = g.toHomUnits (steinbergSym a b)⁻¹
    rw [map_inv, map_inv, hu_eq]
  · intro u v hu hv
    let qu : SteinbergSymbolGroup F :=
      Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) u)
    let qv : SteinbergSymbolGroup F :=
      Multiplicative.ofAdd (QuotientAddGroup.mk (s := steinbergRelSubgroup F) v)
    change f.toHomUnits (qu * qv) = g.toHomUnits (qu * qv)
    rw [map_mul, map_mul, hu, hv]

/-- **Universal property of `SteinbergSymbolGroup F`**: every Steinberg symbol
`s : Fˣ → Fˣ → A` into a commutative group `A` descends to a group homomorphism
`SteinbergSymbolGroup F →* A`. -/
def lift {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) : SteinbergSymbolGroup F →* A :=
  let φ : (FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F) →+ Additive A :=
    QuotientAddGroup.lift (steinbergRelSubgroup F)
      (FreeAbelianGroup.lift (fun p : Fˣ × Fˣ ↦ Additive.ofMul (s p.1 p.2)))
      (by
        rw [steinbergRelSubgroup, AddSubgroup.closure_le]
        intro r hr
        rw [steinbergRelSet, Set.mem_union, Set.mem_union] at hr
        rcases hr with (⟨a₁, a₂, b, rfl⟩ | ⟨a, b₁, b₂, rfl⟩) | ⟨a, ha, rfl⟩
        · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub,
            FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of, hs.map_mul_left, ofMul_mul, sub_sub, sub_self]
        · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub,
            FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of, hs.map_mul_right, ofMul_mul, sub_sub, sub_self]
        · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of,
            hs.steinberg a ha, ofMul_one])
  let ψ : Multiplicative (FreeAbelianGroup (Fˣ × Fˣ) ⧸ steinbergRelSubgroup F) →* A :=
    { toFun := fun x ↦ Additive.toMul (φ (Multiplicative.toAdd x))
      map_one' := by
        rw [toAdd_one, map_zero]
        rfl
      map_mul' := fun x y ↦ by
        rw [toAdd_mul, map_add]
        rfl }
  ψ

/-- `SteinbergSymbolGroup.lift hs` evaluates to `s a b` on the pure symbol `steinbergSym a b`. -/
@[simp]
theorem lift_steinbergSym {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) (a b : Fˣ) :
    lift hs (steinbergSym a b) = s a b := by
  change Additive.toMul
    ((QuotientAddGroup.lift (steinbergRelSubgroup F)
      (FreeAbelianGroup.lift (fun p : Fˣ × Fˣ ↦ Additive.ofMul (s p.1 p.2))) _)
      (QuotientAddGroup.mk (FreeAbelianGroup.of (a, b)))) = s a b
  rw [QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]
  rfl

/-- Uniqueness in the universal property of `SteinbergSymbolGroup F`: any group homomorphism
`φ : SteinbergSymbolGroup F →* A` satisfying `φ (steinbergSym a b) = s a b` equals `lift hs`. -/
theorem lift_unique {F A : Type*} [Field F] [CommGroup A] {s : Fˣ → Fˣ → A}
    (hs : IsSteinbergSymbol s) (φ : SteinbergSymbolGroup F →* A)
    (hφ : ∀ a b : Fˣ, φ (steinbergSym a b) = s a b) :
    φ = lift hs :=
  hom_ext fun a b ↦ (hφ a b).trans (lift_steinbergSym hs a b).symm

/-- Canonical equivalence between `A`-valued Steinberg symbols on `F` and group homomorphisms
`SteinbergSymbolGroup F →* A`. -/
def liftEquiv {F A : Type*} [Field F] [CommGroup A] :
    {s : Fˣ → Fˣ → A // IsSteinbergSymbol s} ≃ (SteinbergSymbolGroup F →* A) where
  toFun s := lift s.2
  invFun φ := ⟨fun a b ↦ φ (steinbergSym a b), isSteinbergSymbol_steinbergSym.comp_hom φ⟩
  left_inv s := by
    ext a b
    exact lift_steinbergSym s.2 a b
  right_inv φ := by
    apply hom_ext
    intro a b
    exact lift_steinbergSym _ a b

/-- Evaluation of `SteinbergSymbolGroup.liftEquiv` on a bundled Steinberg symbol. -/
@[simp]
theorem liftEquiv_apply {F A : Type*} [Field F] [CommGroup A]
    (s : {s : Fˣ → Fˣ → A // IsSteinbergSymbol s}) :
    liftEquiv s = lift s.2 := by rfl

/-- Evaluation of `SteinbergSymbolGroup.liftEquiv.symm` at `φ` and `a, b : Fˣ`. -/
@[simp]
theorem liftEquiv_symm_apply {F A : Type*} [Field F] [CommGroup A]
    (φ : SteinbergSymbolGroup F →* A) (a b : Fˣ) :
    (liftEquiv.symm φ).1 a b = φ (steinbergSym a b) := by rfl

/-- Covariant functoriality `Sym(f) : SteinbergSymbolGroup F →* SteinbergSymbolGroup E`
induced by a field homomorphism `f : F →+* E`. -/
def map {F E : Type*} [Field F] [Field E] (f : F →+* E) :
    SteinbergSymbolGroup F →* SteinbergSymbolGroup E :=
  lift (isSteinbergSymbol_steinbergSym.pullback f)

/-- `SteinbergSymbolGroup.map f` sends `{a, b}` to `{f(a), f(b)}`. -/
@[simp]
theorem map_steinbergSym {F E : Type*} [Field F] [Field E] (f : F →+* E) (a b : Fˣ) :
    map f (steinbergSym a b) =
      steinbergSym (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) :=
  lift_steinbergSym (isSteinbergSymbol_steinbergSym.pullback f) a b

/-- `SteinbergSymbolGroup.map` sends `RingHom.id F` to `MonoidHom.id`. -/
@[simp]
theorem map_id (F : Type*) [Field F] :
    map (RingHom.id F) = MonoidHom.id (SteinbergSymbolGroup F) := by
  apply hom_ext
  intro a b
  simp

/-- `SteinbergSymbolGroup.map` respects composition of field homomorphisms. -/
theorem map_comp {F E K : Type*} [Field F] [Field E] [Field K]
    (f : F →+* E) (g : E →+* K) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext
  intro a b
  simp only [map_steinbergSym, MonoidHom.comp_apply]
  have ha : Units.map (g.comp f).toMonoidHom a =
      Units.map g.toMonoidHom (Units.map f.toMonoidHom a) := by
    ext
    rfl
  have hb : Units.map (g.comp f).toMonoidHom b =
      Units.map g.toMonoidHom (Units.map f.toMonoidHom b) := by
    ext
    rfl
  rw [ha, hb]

/-- Sequential application of `SteinbergSymbolGroup.map` collapses to `map (g.comp f)`. -/
@[simp]
theorem map_map {F E K : Type*} [Field F] [Field E] [Field K]
    (f : F →+* E) (g : E →+* K) (x : SteinbergSymbolGroup F) :
    map g (map f x) = map (g.comp f) x := by
  rw [map_comp, MonoidHom.comp_apply]

/-- Canonical multiplicative isomorphism `SteinbergSymbolGroup F ≃* SteinbergSymbolGroup E`
induced by a ring isomorphism `e : F ≃+* E`. -/
def equivOfRingEquiv {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    SteinbergSymbolGroup F ≃* SteinbergSymbolGroup E :=
  MonoidHom.toMulEquiv (map e.toRingHom) (map e.symm.toRingHom)
    (by
      rw [← map_comp]
      have hleft : e.symm.toRingHom.comp e.toRingHom = RingHom.id F :=
        RingHom.ext fun x ↦ e.symm_apply_apply x
      rw [hleft, map_id])
    (by
      rw [← map_comp]
      have hright : e.toRingHom.comp e.symm.toRingHom = RingHom.id E :=
        RingHom.ext fun x ↦ e.apply_symm_apply x
      rw [hright, map_id])

/-- Evaluation of `SteinbergSymbolGroup.equivOfRingEquiv` as `map e.toRingHom`. -/
@[simp]
theorem equivOfRingEquiv_apply {F E : Type*} [Field F] [Field E] (e : F ≃+* E)
    (x : SteinbergSymbolGroup F) :
    equivOfRingEquiv e x = map e.toRingHom x := by rfl

/-- The inverse of `SteinbergSymbolGroup.equivOfRingEquiv e` is `equivOfRingEquiv e.symm`. -/
@[simp]
theorem equivOfRingEquiv_symm {F E : Type*} [Field F] [Field E] (e : F ≃+* E) :
    (equivOfRingEquiv e).symm = equivOfRingEquiv e.symm := by rfl

end SteinbergSymbolGroup

/-! ### 3. Steinberg's finite-field vanishing theorem (`Milnor, Lemma 9.9`) -/

/-- **Steinberg's Finite-Field Vanishing Theorem (Milnor, Lemma 9.9)**: over any finite field
`F`, every Steinberg symbol `s : Fˣ → Fˣ → A` into a commutative group `A` is identically `1`. -/
theorem IsSteinbergSymbol.eq_one_of_finite {F A : Type*} [Field F] [Finite F] [CommGroup A]
    {s : Fˣ → Fˣ → A} (hs : IsSteinbergSymbol s) (a b : Fˣ) : s a b = 1 := by
  classical
  have : Finite Fˣ := Finite.of_injective (Units.val : Fˣ → F) Units.val_injective
  cases nonempty_fintype Fˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  suffices hgg : s g g = 1 by
    obtain ⟨m, rfl⟩ := hg a
    obtain ⟨n, rfl⟩ := hg b
    rw [hs.map_pow_left, hs.map_pow_right, hgg, one_pow, one_pow]
  by_cases hneg : (-1 : Fˣ) = 1
  · rw [hs.map_self_eq_neg_one g, hneg, hs.map_one_right g]
  · let sqHom : Fˣ →* Fˣ :=
      { toFun := fun x ↦ x ^ 2
        map_one' := one_pow 2
        map_mul' := fun x y ↦ mul_pow x y 2 }
    let S : Finset Fˣ := Finset.univ.filter (fun x : Fˣ ↦ x ∈ sqHom.range)
    let N : Finset Fˣ := Finset.univ.filter (fun x : Fˣ ↦ x ∉ sqHom.range)
    have hg_not_sq : g ∉ sqHom.range := by
      rintro ⟨y, hy⟩
      have hsurj : Function.Surjective sqHom := by
        intro z
        obtain ⟨m, rfl⟩ := hg z
        refine ⟨y ^ m, ?_⟩
        change (y ^ m) ^ 2 = g ^ m
        rw [← pow_mul, mul_comm m 2, pow_mul]
        exact congrArg (· ^ m) hy
      have hinj : Function.Injective sqHom := Finite.injective_iff_surjective.mpr hsurj
      have hneg_sq : sqHom (-1) = sqHom 1 := by
        change (-1 : Fˣ) ^ 2 = 1 ^ 2
        ext
        simp
      exact hneg (hinj hneg_sq)
    have hcard_le : S.card ≤ N.card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ g * x) ?_ (mul_right_injective g).injOn
      intro x hx
      have hxS : x ∈ sqHom.range := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hgx ↦ hg_not_sq ?_⟩
      have hmul := Subgroup.mul_mem sqHom.range hgx (Subgroup.inv_mem sqHom.range hxS)
      rwa [mul_inv_cancel_right] at hmul
    have hone_mem : (1 : Fˣ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ⟨1, sqHom.map_one⟩⟩
    have herase_lt : (S.erase 1).card < N.card :=
      Nat.lt_of_lt_of_le (Finset.card_erase_lt_of_mem hone_mem) hcard_le
    let u : Fˣ → Fˣ := fun x ↦ if hx : (1 : F) - x ≠ 0 then Units.mk0 ((1 : F) - x) hx else 1
    have hu_spec :
        ∀ {x : Fˣ}, x ∈ N → ∃ hx : (1 : F) - x ≠ 0, u x = Units.mk0 ((1 : F) - x) hx := by
      intro x hxN
      have hx_ne_one : x ≠ 1 := by
        rintro rfl
        exact (Finset.mem_filter.mp hxN).2 ⟨1, sqHom.map_one⟩
      have hx0 : (1 : F) - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hx_ne_one (Units.ext h.symm)
      exact ⟨hx0, dite_eq_left_of_eq_true (eq_true hx0)⟩
    have hexists : ∃ x ∈ N, u x ∉ sqHom.range := by
      by_contra h_all
      have h_all_mem : ∀ x ∈ N, u x ∈ sqHom.range := fun x hxN ↦
        Classical.not_not.mp fun hnot ↦ h_all ⟨x, hxN, hnot⟩
      have hmaps : Set.MapsTo u (N : Set Fˣ) (S.erase 1 : Set Fˣ) := by
        intro x hxN
        obtain ⟨hx0, hux⟩ := hu_spec hxN
        have hux_ne_one : u x ≠ 1 := by
          intro h1
          rw [hux] at h1
          have hval : (1 : F) - x = 1 := congrArg Units.val h1
          exact x.ne_zero (sub_eq_self.mp hval)
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨hux_ne_one, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_all_mem x hxN⟩⟩
      have hinj : Set.InjOn u (N : Set Fˣ) := by
        intro x hxN y hyN hxy
        obtain ⟨hx0, hux⟩ := hu_spec hxN
        obtain ⟨hy0, huy⟩ := hu_spec hyN
        rw [hux, huy] at hxy
        have hval : (1 : F) - x = (1 : F) - y := congrArg Units.val hxy
        exact Units.ext (sub_right_inj.mp hval)
      exact Nat.not_le_of_lt herase_lt (Finset.card_le_card_of_injOn u hmaps hinj)
    obtain ⟨x, hxN, hux_not_sq⟩ := hexists
    have hx_not_sq : x ∉ sqHom.range := (Finset.mem_filter.mp hxN).2
    have hodd_of_not_sq : ∀ {z : Fˣ} {k : ℕ}, g ^ k = z → z ∉ sqHom.range → k % 2 = 1 := by
      intro z k hgk hz_not
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · exfalso
        have hk_eq : k = 2 * (k / 2) := by
          have hdiv := Nat.div_add_mod k 2
          omega
        refine hz_not ⟨g ^ (k / 2), ?_⟩
        change (g ^ (k / 2)) ^ 2 = z
        rw [← pow_mul, mul_comm (k / 2) 2, ← hk_eq, hgk]
      · exact hk1
    obtain ⟨j, hj_raw⟩ := hg x
    obtain ⟨k, hk_raw⟩ := hg (u x)
    have hj_eq : g ^ j = x := hj_raw
    have hk_eq : g ^ k = u x := hk_raw
    have hj_odd : j % 2 = 1 := hodd_of_not_sq hj_eq hx_not_sq
    have hk_odd : k % 2 = 1 := hodd_of_not_sq hk_eq hux_not_sq
    have hjk_odd : (j * k) % 2 = 1 := by
      rw [Nat.mul_mod, hj_odd, hk_odd]
    have hjk_decomp : j * k = 2 * ((j * k) / 2) + 1 := by
      have hdiv := Nat.div_add_mod (j * k) 2
      omega
    obtain ⟨hx0, hux⟩ := hu_spec hxN
    have hst : s x (u x) = 1 := by
      rw [hux]
      exact hs.steinberg x hx0
    rw [← hk_eq, ← hj_eq, hs.map_pow_left, hs.map_pow_right, ← pow_mul, mul_comm k j,
      hjk_decomp, pow_add, pow_one, pow_mul, hs.map_self_sq g, one_pow, one_mul] at hst
    exact hst

/-- Over a finite field `F`, every universal Steinberg symbol `{a, b}` equals `1`. -/
@[simp]
theorem steinbergSym_eq_one_of_finite {F : Type*} [Field F] [Finite F] (a b : Fˣ) :
    steinbergSym a b = 1 :=
  isSteinbergSymbol_steinbergSym.eq_one_of_finite a b

/-- Over a finite field `F`, `SteinbergSymbolGroup F` is the trivial group. -/
scoped instance SteinbergSymbolGroup.instSubsingletonOfFinite
    (F : Type*) [Field F] [Finite F] :
    Subsingleton (SteinbergSymbolGroup F) := by
  refine ⟨fun x y ↦ ?_⟩
  have hbot : (⊤ : Subgroup (SteinbergSymbolGroup F)) = ⊥ := by
    rw [← SteinbergSymbolGroup.closure_range_steinbergSym F, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨a, b, rfl⟩
    exact steinbergSym_eq_one_of_finite a b
  have hx : x ∈ (⊥ : Subgroup (SteinbergSymbolGroup F)) := hbot ▸ Subgroup.mem_top x
  have hy : y ∈ (⊥ : Subgroup (SteinbergSymbolGroup F)) := hbot ▸ Subgroup.mem_top y
  rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]

/-! ### 4. Concrete archimedean witnesses (`ℝ`, `ℚ`) and dyadic sharpness pairing -/

/-- Non-vacuity witness on `ℝ`: the real Hilbert symbol `TauCeti.hilbertSymbol (K := ℝ)` is a
Steinberg symbol with values in `ℤˣ`. -/
theorem isSteinbergSymbol_hilbertSymbol_real :
    IsSteinbergSymbol (TauCeti.hilbertSymbol (K := ℝ)) where
  map_mul_left := TauCeti.hilbertSymbol_real_mul_left
  map_mul_right := TauCeti.hilbertSymbol_real_mul_right
  steinberg := TauCeti.hilbertSymbol_one_sub

/-- Non-vacuity witness on `ℚ`: pulling back the real Hilbert symbol along `algebraMap ℚ ℝ`
defines the archimedean sign Steinberg symbol on `ℚˣ`. -/
theorem isSteinbergSymbol_archimedeanSignSymbol_rat :
    IsSteinbergSymbol
      (fun a b : ℚˣ ↦
        TauCeti.hilbertSymbol
          (Units.map (algebraMap ℚ ℝ).toMonoidHom a)
          (Units.map (algebraMap ℚ ℝ).toMonoidHom b)) :=
  isSteinbergSymbol_hilbertSymbol_real.pullback (algebraMap ℚ ℝ)

/-- Canonical group homomorphism `SteinbergSymbolGroup ℝ →* ℤˣ` induced by the real Hilbert
symbol. -/
def realHilbertLift : SteinbergSymbolGroup ℝ →* ℤˣ :=
  SteinbergSymbolGroup.lift isSteinbergSymbol_hilbertSymbol_real

/-- `realHilbertLift` evaluates to `TauCeti.hilbertSymbol a b` on pure symbols `{a, b}`. -/
@[simp]
theorem realHilbertLift_steinbergSym (a b : ℝˣ) :
    realHilbertLift (steinbergSym a b) = TauCeti.hilbertSymbol a b :=
  SteinbergSymbolGroup.lift_steinbergSym isSteinbergSymbol_hilbertSymbol_real a b

/-- In `SteinbergSymbolGroup ℝ`, the symbol `{-1, -1}` is nontrivial (`{-1, -1} ≠ 1`). -/
theorem steinbergSym_neg_one_real_ne_one :
    steinbergSym (-1 : ℝˣ) (-1 : ℝˣ) ≠ 1 := by
  intro h
  have hmap := congrArg realHilbertLift h
  rw [realHilbertLift_steinbergSym, map_one, TauCeti.hilbertSymbol_real] at hmap
  have hneg : ((-1 : ℝˣ) : ℝ) < 0 := by
    norm_num
  simp only [hneg, and_self, ↓reduceIte] at hmap
  revert hmap
  decide

/-- In `SteinbergSymbolGroup ℝ`, the symbol `{-1, -1}` has exact order `2`. -/
theorem orderOf_steinbergSym_neg_one_real :
    orderOf (steinbergSym (-1 : ℝˣ) (-1 : ℝˣ)) = 2 :=
  orderOf_eq_prime (steinbergSym_self_sq (-1 : ℝˣ)) steinbergSym_neg_one_real_ne_one

/-- `SteinbergSymbolGroup ℝ` is a nontrivial group. -/
scoped instance instNontrivialSteinbergSymbolGroupReal : Nontrivial (SteinbergSymbolGroup ℝ) :=
  ⟨⟨steinbergSym (-1 : ℝˣ) (-1 : ℝˣ), 1, steinbergSym_neg_one_real_ne_one⟩⟩

/-- In `SteinbergSymbolGroup ℚ`, the symbol `{-1, -1}` is nontrivial (`{-1, -1} ≠ 1`). -/
theorem steinbergSym_neg_one_rat_ne_one :
    steinbergSym (-1 : ℚˣ) (-1 : ℚˣ) ≠ 1 := by
  intro h
  have hmap := congrArg (SteinbergSymbolGroup.map (algebraMap ℚ ℝ)) h
  rw [SteinbergSymbolGroup.map_steinbergSym, map_one] at hmap
  have hunit : Units.map (algebraMap ℚ ℝ).toMonoidHom (-1 : ℚˣ) = (-1 : ℝˣ) := by
    ext
    simp
  rw [hunit] at hmap
  exact steinbergSym_neg_one_real_ne_one hmap

/-- In `SteinbergSymbolGroup ℚ`, the symbol `{-1, -1}` has exact order `2`. -/
theorem orderOf_steinbergSym_neg_one_rat :
    orderOf (steinbergSym (-1 : ℚˣ) (-1 : ℚˣ)) = 2 :=
  orderOf_eq_prime (steinbergSym_self_sq (-1 : ℚˣ)) steinbergSym_neg_one_rat_ne_one

/-- `SteinbergSymbolGroup ℚ` is a nontrivial group. -/
scoped instance instNontrivialSteinbergSymbolGroupRat : Nontrivial (SteinbergSymbolGroup ℚ) :=
  ⟨⟨steinbergSym (-1 : ℚˣ) (-1 : ℚˣ), 1, steinbergSym_neg_one_rat_ne_one⟩⟩

/-- Explicit dyadic valuation parity pairing `b(x, y) = (-1) ^ (v₂(x) * v₂(y))` on `ℚˣ` with
values in `ℤˣ`, witnessing independence of the Steinberg relation from symmetric
bimultiplicativity. -/
def dyadicParityPairing (x y : ℚˣ) : ℤˣ :=
  (-1 : ℤˣ) ^ (padicValRat 2 (x : ℚ) * padicValRat 2 (y : ℚ))

/-- Definitional unfolding of `dyadicParityPairing`. -/
theorem dyadicParityPairing_def (x y : ℚˣ) :
    dyadicParityPairing x y = (-1 : ℤˣ) ^ (padicValRat 2 (x : ℚ) * padicValRat 2 (y : ℚ)) := by
  rfl

/-- `dyadicParityPairing` is multiplicative in its first argument. -/
theorem dyadicParityPairing_mul_left (x₁ x₂ y : ℚˣ) :
    dyadicParityPairing (x₁ * x₂) y =
      dyadicParityPairing x₁ y * dyadicParityPairing x₂ y := by
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [dyadicParityPairing, dyadicParityPairing, dyadicParityPairing, Units.val_mul,
    padicValRat.mul x₁.ne_zero x₂.ne_zero, add_mul, zpow_add]

/-- `dyadicParityPairing` is symmetric: `dyadicParityPairing x y = dyadicParityPairing y x`. -/
theorem dyadicParityPairing_symm (x y : ℚˣ) :
    dyadicParityPairing x y = dyadicParityPairing y x := by
  rw [dyadicParityPairing, dyadicParityPairing, mul_comm]

/-- `dyadicParityPairing` is multiplicative in its second argument. -/
theorem dyadicParityPairing_mul_right (x y₁ y₂ : ℚˣ) :
    dyadicParityPairing x (y₁ * y₂) =
      dyadicParityPairing x y₁ * dyadicParityPairing x y₂ := by
  rw [dyadicParityPairing_symm x (y₁ * y₂), dyadicParityPairing_mul_left,
    dyadicParityPairing_symm y₁ x, dyadicParityPairing_symm y₂ x]

/-- At `x = 1/2 ∈ ℚˣ`, `dyadicParityPairing (1/2) (1/2) = -1` since `v₂(1/2) = -1`. -/
theorem dyadicParityPairing_half_self :
    dyadicParityPairing (Units.mk0 (2⁻¹ : ℚ) (by norm_num))
      (Units.mk0 (2⁻¹ : ℚ) (by norm_num)) = -1 := by
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo_ne : (2 : ℚ) ≠ 0 := by norm_num
  have hhalf_ne : (2⁻¹ : ℚ) ≠ 0 := by norm_num
  have hmul : padicValRat 2 ((2 : ℚ) * 2⁻¹) = padicValRat 2 (2 : ℚ) + padicValRat 2 (2⁻¹ : ℚ) :=
    padicValRat.mul htwo_ne hhalf_ne
  have hval_two : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by decide : 1 < 2)
  have hmul_one : ((2 : ℚ) * 2⁻¹) = 1 := by norm_num
  rw [hmul_one, padicValRat.one, hval_two] at hmul
  have hval_half : padicValRat 2 (2⁻¹ : ℚ) = -1 := by omega
  rw [dyadicParityPairing, Units.val_mk0, hval_half]
  decide

/-- Sharpness of the Steinberg relation: `dyadicParityPairing` is not a Steinberg symbol on `ℚˣ`
because at `a = 1/2` we have `1 - a = 1/2` and `dyadicParityPairing a (1 - a) = -1 ≠ 1`. -/
theorem not_isSteinbergSymbol_dyadicParityPairing :
    ¬ IsSteinbergSymbol dyadicParityPairing := by
  intro hs
  let a : ℚˣ := Units.mk0 (2⁻¹ : ℚ) (by norm_num)
  have ha : (1 : ℚ) - a ≠ 0 := by
    change (1 : ℚ) - 2⁻¹ ≠ 0
    norm_num
  have hmk : Units.mk0 ((1 : ℚ) - a) ha = a := by
    ext
    change (1 : ℚ) - 2⁻¹ = 2⁻¹
    norm_num
  have hst := hs.steinberg a ha
  rw [hmk, dyadicParityPairing_half_self] at hst
  revert hst
  decide

/-- Combined sharpness witness: `dyadicParityPairing` satisfies left multiplicativity, right
multiplicativity, and symmetry on `ℚˣ`, yet fails `IsSteinbergSymbol`, proving that the
Steinberg relation `s a (1 - a) = 1` is independent of symmetric bimultiplicativity. -/
theorem dyadicParityPairing_bimultiplicative_not_steinberg :
    (∀ x₁ x₂ y : ℚˣ,
      dyadicParityPairing (x₁ * x₂) y =
        dyadicParityPairing x₁ y * dyadicParityPairing x₂ y) ∧
    (∀ x y₁ y₂ : ℚˣ,
      dyadicParityPairing x (y₁ * y₂) =
        dyadicParityPairing x y₁ * dyadicParityPairing x y₂) ∧
    (∀ x y : ℚˣ, dyadicParityPairing x y = dyadicParityPairing y x) ∧
    ¬ IsSteinbergSymbol dyadicParityPairing :=
  ⟨dyadicParityPairing_mul_left, dyadicParityPairing_mul_right, dyadicParityPairing_symm,
    not_isSteinbergSymbol_dyadicParityPairing⟩

end PaperLib.Algebra.KTheory
