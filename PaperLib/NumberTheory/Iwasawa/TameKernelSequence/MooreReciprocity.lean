module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Quadratic Hilbert--Steinberg Symbols and Moore Reciprocity Exactness over `ℚ`

Over the rational number field `ℚ`, passing to the `2`-primary roots-of-unity quotient `ZMod 2` at
every completion `ℚ_v` attaches a canonical family of quadratic Hilbert--Steinberg homomorphisms to
Milnor's group `TauCeti.MilnorKGroup ℚ 2`:
- the real archimedean sign homomorphism `ratRealHilbertHom` at `∞`,
- the tame quadratic residue homomorphisms `ratOddHilbertHom p hp hp2` at all odd primes `p ≠ 2`,
  assembled into `ratOddHilbertDirectSumHom` into `⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2`,
- the dyadic `2`-adic Hilbert homomorphism `ratDyadicHilbertHom` at `2`, whose Steinberg relation
  `s_2(a, 1 - a) = 1` is deduced directly from Gauss--Hilbert quadratic reciprocity and the already
  established Steinberg property at `∞` and all odd primes `p`.

Assembling all places yields Moore's quadratic reciprocity sequence
`K_2^M(ℚ) → ZMod 2 × ZMod 2 × (⨁ p_odd, ZMod 2) → ZMod 2 → 0`, for which we prove global
reciprocity (`mooreTargetSumHom.comp ratMooreHilbertHom = 0`), exactness at the local-invariant
sum (`ratMooreHilbertHom.range = mooreTargetSumHom.ker`) via a constructive prime-clearing strong
induction without Dirichlet's theorem, surjectivity of `mooreTargetSumHom`, and sharpness of
retaining both `∞` and `2`, unconditionally under standard Lean axioms.

## Main declarations

- `KTheory.MooreReciprocity.milnorKGroupTwo_hom_ext`,
  `KTheory.MooreReciprocity.ratRealHilbertSymbol`, `KTheory.MooreReciprocity.ratRealHilbertHom`,
  `KTheory.MooreReciprocity.ratRealHilbertHom_surjective`
- `KTheory.MooreReciprocity.zmodUnitsQuadHom`, `KTheory.MooreReciprocity.ratPrimeResidueEquiv`,
  `KTheory.MooreReciprocity.ratOddHilbertHom`, `KTheory.MooreReciprocity.ratOddHilbertDirectSumHom`,
  `KTheory.MooreReciprocity.finite_support_ratOddHilbertHom`
- `KTheory.MooreReciprocity.dyadicUnitModEight`, `KTheory.MooreReciprocity.ratDyadicHilbertBit`,
  `KTheory.MooreReciprocity.ratDyadicHilbertSymbol`, `KTheory.MooreReciprocity.ratDyadicHilbertHom`,
  `KTheory.MooreReciprocity.ratHilbertProductBit_eq_zero`,
  `KTheory.MooreReciprocity.isSteinbergSymbol_ratDyadicHilbertSymbol`
- `KTheory.MooreReciprocity.ratMooreHilbertHom`, `KTheory.MooreReciprocity.mooreTargetSumHom`,
  `KTheory.MooreReciprocity.mooreTargetSumHom_comp_ratMooreHilbertHom`,
  `KTheory.MooreReciprocity.ratMooreHilbertHom_range_eq_mooreTargetSumHom_ker`,
  `KTheory.MooreReciprocity.ratMooreHilbertHom_neg_one_neg_one`,
  `KTheory.MooreReciprocity.sum_without_real_neg_one_neg_one_ne_zero`,
  `KTheory.MooreReciprocity.sum_without_dyadic_neg_one_neg_one_ne_zero`
-/

public section

open scoped DirectSum TauCeti

namespace PaperLib.NumberTheory.Iwasawa.TameKernelSequence.MooreReciprocity

/-! ### Pure-Symbol Extensionality and Additive Steinberg Lifting -/

private def toAddMulHom {B : Type*} [AddCommGroup B] : Additive (Multiplicative B) →+ B :=
  AddMonoidHom.mk' (fun z ↦ Multiplicative.toAdd (Additive.toMul z)) (fun _ _ ↦ by
    simp [toMul_add, toAdd_mul])

private def ofAddMulHom {B : Type*} [AddCommGroup B] : B →+ Additive (Multiplicative B) :=
  AddMonoidHom.mk' (fun b ↦ Additive.ofMul (Multiplicative.ofAdd b)) (fun _ _ ↦ by
    simp [ofAdd_add, ofMul_mul])

private lemma zmodTwo_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma zmodTwo_add_self : ∀ z : ZMod 2, z + z = 0 := by decide

private lemma zmodTwo_neg_eq_self : ∀ z : ZMod 2, -z = z := by decide

private lemma zmodTwo_mul_self : ∀ z : ZMod 2, z * z = z := by decide

/-- Two additive homomorphisms out of `TauCeti.MilnorKGroup F 2` into an abelian group `B` coincide
whenever they agree on all pure symbols `TauCeti.milnorSymbolTwo F a b`. -/
theorem milnorKGroupTwo_hom_ext {F B : Type*} [Field F] [AddCommGroup B]
    {f g : TauCeti.MilnorKGroup F 2 →+ B}
    (h : ∀ a b : Fˣ, f (TauCeti.milnorSymbolTwo F a b) = g (TauCeti.milnorSymbolTwo F a b)) :
    f = g := by
  have heq : ofAddMulHom.comp f = ofAddMulHom.comp g := by
    apply (TauCeti.milnorKTwoHomEquiv F (Multiplicative B)).injective
    ext a b
    simp [ofAddMulHom, h a b]
  ext x
  exact congrArg toAddMulHom (DFunLike.congr_fun heq x)

/-! ### Real Archimedean Quadratic Hilbert Homomorphism -/

/-- The real archimedean quadratic symbol `s_∞ : ℚˣ → ℚˣ → Multiplicative (ZMod 2)`, sending
`(a, b)` to `Multiplicative.ofAdd 1` when `a < 0` and `b < 0`, and `Multiplicative.ofAdd 0`
otherwise. -/
@[expose]
def ratRealHilbertSymbol (a b : ℚˣ) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then (1 : ZMod 2) else 0)

private def intUnitsToMultZModTwo : ℤˣ →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun u ↦ Multiplicative.ofAdd (if u = -1 then (1 : ZMod 2) else 0)) (fun u v ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rcases Int.units_eq_one_or v with rfl | rfl
      · decide
      · decide
    · rcases Int.units_eq_one_or v with rfl | rfl
      · decide
      · decide)

private lemma ratRealHilbertSymbol_eq_real (a b : ℚˣ) :
    ratRealHilbertSymbol a b = intUnitsToMultZModTwo
      (TauCeti.hilbertSymbol (Units.map (Rat.castHom ℝ).toMonoidHom a)
        (Units.map (Rat.castHom ℝ).toMonoidHom b)) := by
  rw [ratRealHilbertSymbol, TauCeti.hilbertSymbol_real]
  change Multiplicative.ofAdd (if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then (1 : ZMod 2) else 0) =
    intUnitsToMultZModTwo (if ((a : ℚ) : ℝ) < 0 ∧ ((b : ℚ) : ℝ) < 0 then -1 else 1)
  simp only [Rat.cast_lt_zero]
  by_cases h : (a : ℚ) < 0 ∧ (b : ℚ) < 0
  · simp only [h]
    rfl
  · simp only [h, ↓reduceIte]
    rfl

/-- The real archimedean quadratic symbol `ratRealHilbertSymbol` is a Steinberg symbol on `ℚˣ`. -/
theorem isSteinbergSymbol_ratRealHilbertSymbol :
    TauCeti.IsSteinbergSymbol ratRealHilbertSymbol := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ b
    rw [ratRealHilbertSymbol_eq_real, ratRealHilbertSymbol_eq_real, ratRealHilbertSymbol_eq_real]
    rw [map_mul, TauCeti.hilbertSymbol_real_mul_left, map_mul]
  · intro a b₁ b₂
    rw [ratRealHilbertSymbol_eq_real, ratRealHilbertSymbol_eq_real, ratRealHilbertSymbol_eq_real]
    rw [map_mul, TauCeti.hilbertSymbol_real_mul_right, map_mul]
  · intro a h
    rw [ratRealHilbertSymbol]
    have hnot : ¬ ((a : ℚ) < 0 ∧ ((Units.mk0 ((1 : ℚ) - a) h : ℚˣ) : ℚ) < 0) := by
      rintro ⟨ha, h1a⟩
      simp only [Units.val_mk0] at h1a
      linarith
    simp only [hnot, ↓reduceIte, ofAdd_zero]

/-- The real archimedean Hilbert homomorphism `h_∞ : TauCeti.MilnorKGroup ℚ 2 →+ ZMod 2` induced
by `ratRealHilbertSymbol`. -/
@[expose]
noncomputable def ratRealHilbertHom : TauCeti.MilnorKGroup ℚ 2 →+ ZMod 2 :=
  (AddMonoidHom.mk' (fun z ↦ Multiplicative.toAdd (Additive.toMul z)) (fun _ _ ↦ by
    simp [toMul_add, toAdd_mul])).comp
    ((TauCeti.milnorKTwoHomEquiv ℚ (Multiplicative (ZMod 2))).symm
      ⟨ratRealHilbertSymbol, isSteinbergSymbol_ratRealHilbertSymbol⟩)

/-- Evaluation of `ratRealHilbertHom` on a pure degree-`2` Milnor symbol `{a, b}`. -/
@[simp]
theorem ratRealHilbertHom_milnorSymbolTwo (a b : ℚˣ) :
    ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) =
      if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then 1 else 0 := by
  simp [ratRealHilbertHom, ratRealHilbertSymbol]

private lemma ratRealHilbertHom_of_pos_right (a b : ℚˣ) (hb : 0 < (b : ℚ)) :
    ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) = 0 := by
  simp [ratRealHilbertHom_milnorSymbolTwo, not_lt.mpr hb.le]

/-- The real archimedean Hilbert homomorphism maps `{-1, -1}` to `1`. -/
theorem ratRealHilbertHom_neg_one_neg_one :
    ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) = 1 := by
  norm_num [ratRealHilbertHom_milnorSymbolTwo]

/-- The real archimedean Hilbert homomorphism `ratRealHilbertHom` is surjective onto `ZMod 2`. -/
theorem ratRealHilbertHom_surjective : Function.Surjective ratRealHilbertHom := fun z ↦ by
  rcases zmodTwo_eq_zero_or_one z with rfl | rfl
  · exact ⟨0, map_zero ratRealHilbertHom⟩
  · exact ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1), ratRealHilbertHom_neg_one_neg_one⟩

/-! ### Odd-Prime Tame Quadratic Hilbert Homomorphisms and Finite Support -/

/-- Additive quadratic character homomorphism `Additive (ZMod p)ˣ →+ ZMod 2` sending squares to
`0` and nonsquares to `1`. -/
@[expose]
noncomputable def zmodUnitsQuadHom (p : ℕ) (hp : Nat.Prime p) :
    Additive (ZMod p)ˣ →+ ZMod 2 :=
  AddMonoidHom.mk'
    (fun x ↦
      @ite _ (IsSquare ((Additive.toMul x : (ZMod p)ˣ) : ZMod p)) (Classical.propDecidable _) 0 1)
    (fun x y ↦ by
      classical
      let : Fact (Nat.Prime p) := ⟨hp⟩
      set u : (ZMod p)ˣ := Additive.toMul x
      set v : (ZMod p)ˣ := Additive.toMul y
      rw [show Additive.toMul (x + y) = u * v from toMul_add x y]
      by_cases hu : IsSquare (u : ZMod p)
      · have hcu := (quadraticChar_one_iff_isSquare u.ne_zero).mpr hu
        by_cases hv : IsSquare (v : ZMod p)
        · have hcv := (quadraticChar_one_iff_isSquare v.ne_zero).mpr hv
          have huv : IsSquare ((u * v : (ZMod p)ˣ) : ZMod p) := by
            rw [← quadraticChar_one_iff_isSquare (u * v).ne_zero, Units.val_mul, map_mul, hcu, hcv]
            norm_num
          simp only [hu, hv, huv, ↓reduceIte, add_zero]
        · have hcv := quadraticChar_neg_one_iff_not_isSquare.mpr hv
          have huv : ¬ IsSquare ((u * v : (ZMod p)ˣ) : ZMod p) := by
            rw [← quadraticChar_neg_one_iff_not_isSquare, Units.val_mul, map_mul, hcu, hcv, one_mul]
          simp only [hu, hv, huv, ↓reduceIte, zero_add]
      · have hcu := quadraticChar_neg_one_iff_not_isSquare.mpr hu
        by_cases hv : IsSquare (v : ZMod p)
        · have hcv := (quadraticChar_one_iff_isSquare v.ne_zero).mpr hv
          have huv : ¬ IsSquare ((u * v : (ZMod p)ˣ) : ZMod p) := by
            rw [← quadraticChar_neg_one_iff_not_isSquare, Units.val_mul, map_mul, hcu, hcv, mul_one]
          simp only [hu, hv, huv, ↓reduceIte, add_zero]
        · have hcv := quadraticChar_neg_one_iff_not_isSquare.mpr hv
          have huv : IsSquare ((u * v : (ZMod p)ˣ) : ZMod p) := by
            rw [← quadraticChar_one_iff_isSquare (u * v).ne_zero, Units.val_mul, map_mul, hcu, hcv]
            norm_num
          simp only [hu, hv, huv, ↓reduceIte]
          decide)

/-- Evaluation of `zmodUnitsQuadHom` on `[u] ∈ Additive (ZMod p)ˣ`: `0` on squares and `1` on
nonsquares. -/
theorem zmodUnitsQuadHom_ofMul (p : ℕ) (hp : Nat.Prime p) (u : (ZMod p)ˣ) :
    (zmodUnitsQuadHom p hp (Additive.ofMul u) = 0 ↔ IsSquare (u : ZMod p)) ∧
      (zmodUnitsQuadHom p hp (Additive.ofMul u) = 1 ↔ ¬ IsSquare (u : ZMod p)) := by
  classical
  change ((if IsSquare (u : ZMod p) then (0 : ZMod 2) else 1) = 0 ↔ IsSquare (u : ZMod p)) ∧
    ((if IsSquare (u : ZMod p) then (0 : ZMod 2) else 1) = 1 ↔ ¬ IsSquare (u : ZMod p))
  by_cases h : IsSquare (u : ZMod p)
  · simp [h]
  · simp [h]

/-- For every odd prime `p ≠ 2`, `zmodUnitsQuadHom p hp` is surjective onto `ZMod 2`. -/
theorem zmodUnitsQuadHom_surjective (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Function.Surjective (zmodUnitsQuadHom p hp) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  intro z
  rcases zmodTwo_eq_zero_or_one z with rfl | rfl
  · exact ⟨0, map_zero (zmodUnitsQuadHom p hp)⟩
  · have hchar : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).trans_ne hp2
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) hchar
    exact ⟨Additive.ofMul u,
      (zmodUnitsQuadHom_ofMul p hp u).2.mpr (quadraticChar_neg_one_iff_not_isSquare.mp hu)⟩

/-- Canonical ring isomorphism between the residue field of `ℤ_{(p)}` and `ZMod p`. -/
@[expose]
noncomputable def ratPrimeResidueEquiv (p : ℕ) (hp : Nat.Prime p) :
    (let : Fact (Nat.Prime p) := ⟨hp⟩
     IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span {(p : ℤ)}))) ≃+* ZMod p := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  exact (RingEquiv.ofBijective (algebraMap (ℤ ⧸ P) P.ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField P)).symm.trans
    (Int.quotientSpanNatEquivZMod p)

/-- Odd-prime tame quadratic Hilbert homomorphism `h_p : TauCeti.MilnorKGroup ℚ 2 →+ ZMod 2`,
defined by composing `TauCeti.ratPrimeTameHom p hp` with the residue-unit equivalence to
`Additive (ZMod p)ˣ` and the quadratic residue character `zmodUnitsQuadHom p hp`. -/
@[expose]
noncomputable def ratOddHilbertHom (p : ℕ) (hp : Nat.Prime p) (_hp2 : p ≠ 2) :
    TauCeti.MilnorKGroup ℚ 2 →+ ZMod 2 :=
  (zmodUnitsQuadHom p hp).comp
    ((Units.mapEquiv (ratPrimeResidueEquiv p hp).toMulEquiv).toAdditive.toAddMonoidHom.comp
      (TauCeti.ratPrimeTameHom p hp))

private abbrev RatLoc (p : ℕ) [Fact (Nat.Prime p)] : Type :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

private lemma irreducible_algebraMap_prime (p : ℕ) [Fact (Nat.Prime p)] :
    Irreducible (algebraMap ℤ (RatLoc p) (p : ℤ)) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)}) (RatLoc p)]
  rw [Ideal.map_span, Set.image_singleton]

private lemma algebraMap_atPrime_ne_zero (p : ℕ) [Fact (Nat.Prime p)] (hpq : (p : ℚ) ≠ 0) :
    algebraMap (RatLoc p) ℚ (algebraMap ℤ (RatLoc p) (p : ℤ)) ≠ 0 :=
  (map_natCast ((algebraMap (RatLoc p) ℚ).comp (algebraMap ℤ (RatLoc p))) p).symm ▸ hpq

private lemma nat_mem_primeCompl_of_not_dvd {p n : ℕ} [Fact (Nat.Prime p)] (h : ¬ p ∣ n) :
    (n : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, Int.ofNat_dvd]
  exact h

private lemma int_mem_primeCompl_of_not_dvd_natAbs {p : ℕ} [Fact (Nat.Prime p)] {z : ℤ}
    (h : ¬ p ∣ z.natAbs) :
    z ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton, Int.ofNat_dvd_left]
  exact h

private lemma ratOddHilbertHom_milnorSymbolTwo_eq (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    [Fact (Nat.Prime p)] (a b : ℚˣ) :
    ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ a b) =
      zmodUnitsQuadHom p hp (Additive.ofMul
        (Units.map (ratPrimeResidueEquiv p hp).toMulEquiv.toMonoidHom
          (TauCeti.tameSymbol (RatLoc p) ℚ a b))) := by
  have htame : TauCeti.ratPrimeTameHom p hp (TauCeti.milnorSymbolTwo ℚ a b) =
      Additive.ofMul (TauCeti.tameSymbol (RatLoc p) ℚ a b) :=
    TauCeti.ratPrimeTameHom_milnorSymbolTwo p hp a b
  rw [ratOddHilbertHom, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, htame]
  rfl

private noncomputable def ratUnitLiftAtPrime (p : ℕ) [Fact (Nat.Prime p)] (a : ℚˣ)
    (ha_num : ¬ p ∣ (a : ℚ).num.natAbs) (ha_den : ¬ p ∣ (a : ℚ).den) : (RatLoc p)ˣ where
  val := IsLocalization.mk' (RatLoc p) (a : ℚ).num
    ⟨((a : ℚ).den : ℤ), nat_mem_primeCompl_of_not_dvd ha_den⟩
  inv := IsLocalization.mk' (RatLoc p) ((a : ℚ).den : ℤ)
    ⟨(a : ℚ).num, int_mem_primeCompl_of_not_dvd_natAbs ha_num⟩
  val_inv := IsLocalization.mk'_mul_mk'_eq_one' _ _ (int_mem_primeCompl_of_not_dvd_natAbs ha_num)
  inv_val := (mul_comm _ _).trans
    (IsLocalization.mk'_mul_mk'_eq_one' _ _ (int_mem_primeCompl_of_not_dvd_natAbs ha_num))

private lemma units_map_ratUnitLiftAtPrime (p : ℕ) [Fact (Nat.Prime p)] (a : ℚˣ)
    (ha_num : ¬ p ∣ (a : ℚ).num.natAbs) (ha_den : ¬ p ∣ (a : ℚ).den) :
    Units.map (algebraMap (RatLoc p) ℚ : RatLoc p →* ℚ)
      (ratUnitLiftAtPrime p a ha_num ha_den) = a := by
  ext
  let d : (Ideal.span {(p : ℤ)}).primeCompl :=
    ⟨((a : ℚ).den : ℤ), nat_mem_primeCompl_of_not_dvd ha_den⟩
  change algebraMap (RatLoc p) ℚ (IsLocalization.mk' (RatLoc p) (a : ℚ).num d) = (a : ℚ)
  have hmul := congrArg (algebraMap (RatLoc p) ℚ)
    (IsLocalization.mk'_spec' (RatLoc p) (a : ℚ).num d)
  have halg : ∀ z : ℤ, algebraMap (RatLoc p) ℚ (algebraMap ℤ (RatLoc p) z) = (z : ℚ) :=
    map_intCast ((algebraMap (RatLoc p) ℚ).comp (algebraMap ℤ (RatLoc p)))
  rw [map_mul, halg, halg, Int.cast_natCast, mul_comm] at hmul
  exact ((eq_div_iff (Nat.cast_ne_zero.mpr (a : ℚ).den_nz)).mpr hmul).trans (Rat.num_div_den _)

/-- Explicit evaluation of `ratOddHilbertHom` on `{a, p}` for an integer `a` prime to `p`:
`0` iff `IsSquare (a : ZMod p)`, and `1` otherwise. -/
theorem ratOddHilbertHom_int_prime (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (a : ℤ) (ha : (a : ZMod p) ≠ 0) (haq : (a : ℚ) ≠ 0) (hpq : (p : ℚ) ≠ 0) :
    (ratOddHilbertHom p hp hp2
        (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (a : ℚ) haq) (Units.mk0 (p : ℚ) hpq)) = 0 ↔
      IsSquare (a : ZMod p)) ∧
    (ratOddHilbertHom p hp hp2
        (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (a : ℚ) haq) (Units.mk0 (p : ℚ) hpq)) = 1 ↔
      ¬ IsSquare (a : ZMod p)) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hamem : a ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
    exact fun hdvd ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hdvd)
  let sa : (Ideal.span {(p : ℤ)}).primeCompl := ⟨a, hamem⟩
  let ua : (RatLoc p)ˣ := Units.mkOfMulEqOne (algebraMap ℤ (RatLoc p) sa)
    (IsLocalization.mk' (RatLoc p) 1 sa)
    ((IsLocalization.mk'_spec' (RatLoc p) 1 sa).trans (map_one _))
  have hua : Units.map (algebraMap (RatLoc p) ℚ : RatLoc p →* ℚ) ua = Units.mk0 (a : ℚ) haq :=
    Units.ext (map_intCast ((algebraMap (RatLoc p) ℚ).comp (algebraMap ℤ (RatLoc p))) a)
  have hπ0 := algebraMap_atPrime_ne_zero p hpq
  have hπeq : Units.mk0 (algebraMap (RatLoc p) ℚ (algebraMap ℤ (RatLoc p) (p : ℤ))) hπ0 =
      Units.mk0 (p : ℚ) hpq :=
    Units.ext (map_natCast ((algebraMap (RatLoc p) ℚ).comp (algebraMap ℤ (RatLoc p))) p)
  have heval : ratOddHilbertHom p hp hp2
      (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (a : ℚ) haq) (Units.mk0 (p : ℚ) hpq)) =
      zmodUnitsQuadHom p hp (Additive.ofMul (Units.mk0 (a : ZMod p) ha)) := by
    rw [ratOddHilbertHom_milnorSymbolTwo_eq, ← hua, ← hπeq]
    rw [TauCeti.tameSymbol_unit_irreducible (RatLoc p) ℚ ua (irreducible_algebraMap_prime p) hπ0]
    have hres : Units.map (ratPrimeResidueEquiv p hp).toMulEquiv.toMonoidHom
        (Units.map (IsLocalRing.residue (RatLoc p) : RatLoc p →*
          IsLocalRing.ResidueField (RatLoc p)) ua) = Units.mk0 (a : ZMod p) ha :=
      Units.ext (map_intCast ((ratPrimeResidueEquiv p hp).toRingHom.comp
        ((IsLocalRing.residue (RatLoc p)).comp (algebraMap ℤ (RatLoc p)))) a)
    exact congrArg (fun v ↦ zmodUnitsQuadHom p hp (Additive.ofMul v)) hres
  rw [heval]
  exact zmodUnitsQuadHom_ofMul p hp (Units.mk0 (a : ZMod p) ha)

/-- Diagonal evaluation of `ratOddHilbertHom` on `{p, p}` at an odd prime `p`. -/
theorem ratOddHilbertHom_prime_self (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : (p : ℚ) ≠ 0) :
    (ratOddHilbertHom p hp hp2
        (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (p : ℚ) hpq) (Units.mk0 (p : ℚ) hpq)) = 0 ↔
      IsSquare (-1 : ZMod p)) ∧
    (ratOddHilbertHom p hp hp2
        (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (p : ℚ) hpq) (Units.mk0 (p : ℚ) hpq)) = 1 ↔
      ¬ IsSquare (-1 : ZMod p)) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hπ0 := algebraMap_atPrime_ne_zero p hpq
  have hπeq : Units.mk0 (algebraMap (RatLoc p) ℚ (algebraMap ℤ (RatLoc p) (p : ℤ))) hπ0 =
      Units.mk0 (p : ℚ) hpq :=
    Units.ext (map_natCast ((algebraMap (RatLoc p) ℚ).comp (algebraMap ℤ (RatLoc p))) p)
  have heval : ratOddHilbertHom p hp hp2
      (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (p : ℚ) hpq) (Units.mk0 (p : ℚ) hpq)) =
      zmodUnitsQuadHom p hp (Additive.ofMul (-1 : (ZMod p)ˣ)) := by
    rw [ratOddHilbertHom_milnorSymbolTwo_eq, ← hπeq]
    rw [TauCeti.tameSymbol_irreducible_self (RatLoc p) ℚ (irreducible_algebraMap_prime p) hπ0]
    rw [show Units.map (ratPrimeResidueEquiv p hp).toMulEquiv.toMonoidHom (-1) = -1 from
      Units.ext (by simp)]
  rw [heval]
  simpa using zmodUnitsQuadHom_ofMul p hp (-1)

/-- Unramified vanishing: if `p` divides neither the numerators nor the denominators of `a, b`,
then `ratOddHilbertHom p hp hp2` vanishes on `{a, b}`. -/
theorem ratOddHilbertHom_unramified (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (a b : ℚˣ)
    (ha_num : ¬ p ∣ (a : ℚ).num.natAbs) (ha_den : ¬ p ∣ (a : ℚ).den)
    (hb_num : ¬ p ∣ (b : ℚ).num.natAbs) (hb_den : ¬ p ∣ (b : ℚ).den) :
    ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ a b) = 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have ht := TauCeti.tameSymbol_units_map (RatLoc p) ℚ
    (ratUnitLiftAtPrime p a ha_num ha_den) (ratUnitLiftAtPrime p b hb_num hb_den)
  rw [units_map_ratUnitLiftAtPrime, units_map_ratUnitLiftAtPrime] at ht
  rw [ratOddHilbertHom_milnorSymbolTwo_eq, ht, map_one, ofMul_one, map_zero]

private lemma ratOddHilbertHom_int_unramified (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (a b : ℤ) (ha : ¬ p ∣ a.natAbs) (hb : ¬ p ∣ b.natAbs)
    (haq : (a : ℚ) ≠ 0) (hbq : (b : ℚ) ≠ 0) :
    ratOddHilbertHom p hp hp2
      (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (a : ℚ) haq) (Units.mk0 (b : ℚ) hbq)) = 0 := by
  refine ratOddHilbertHom_unramified p hp hp2 _ _ ?_ ?_ ?_ ?_
  · simpa [Rat.num_intCast] using ha
  · simpa [Rat.den_intCast] using Nat.Prime.not_dvd_one hp
  · simpa [Rat.num_intCast] using hb
  · simpa [Rat.den_intCast] using Nat.Prime.not_dvd_one hp

/-- For every odd prime `p ≠ 2`, `ratOddHilbertHom p hp hp2` is surjective onto `ZMod 2`. -/
theorem ratOddHilbertHom_surjective (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Function.Surjective (ratOddHilbertHom p hp hp2) :=
  (zmodUnitsQuadHom_surjective p hp hp2).comp
    ((Units.mapEquiv (ratPrimeResidueEquiv p hp).toMulEquiv).toAdditive.surjective.comp
      (TauCeti.ratPrimeTameHom_surjective p hp))

/-- Direct-sum odd-prime tame Hilbert homomorphism
`TauCeti.MilnorKGroup ℚ 2 →+ ⨁ p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2`. -/
@[expose]
noncomputable def ratOddHilbertDirectSumHom :
    TauCeti.MilnorKGroup ℚ 2 →+ (⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2) := by
  let S (a b : ℚˣ) : Finset {p : ℕ // Nat.Prime p ∧ p ≠ 2} :=
    Finset.subtype (fun p ↦ Nat.Prime p ∧ p ≠ 2)
      ((a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den).primeFactors
  let pairFn (a b : ℚˣ) : ⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2 :=
    DirectSum.mk (fun _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ ZMod 2) (S a b)
      (fun q ↦ ratOddHilbertHom q.1.1 q.1.2.1 q.1.2.2 (TauCeti.milnorSymbolTwo ℚ a b))
  have hpair (a b : ℚˣ) (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
      pairFn a b p = ratOddHilbertHom p.1 p.2.1 p.2.2 (TauCeti.milnorSymbolTwo ℚ a b) := by
    by_cases hp : p ∈ S a b
    · exact DirectSum.mk_apply_of_mem hp
    · dsimp only [pairFn]
      rw [DirectSum.mk_apply_of_notMem hp]
      have han0 : (a : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)
      have hbn0 : (b : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr b.ne_zero)
      have hprod0 : (a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero han0 (a : ℚ).den_nz) hbn0) (b : ℚ).den_nz
      have hndvd : ¬ p.1 ∣ (a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den :=
        fun hdvd ↦ hp (by
          rw [Finset.mem_subtype, Nat.mem_primeFactors]
          exact ⟨p.2.1, hdvd, hprod0⟩)
      exact (ratOddHilbertHom_unramified p.1 p.2.1 p.2.2 a b
        (fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _))
        (fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
        (fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
        (fun h ↦ hndvd (dvd_mul_of_dvd_right h _))).symm
  have hst : TauCeti.IsSteinbergSymbol (fun a b : ℚˣ ↦ Multiplicative.ofAdd (pairFn a b)) := by
    rw [TauCeti.isSteinbergSymbol_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro a₁ a₂ b
      rw [← ofAdd_add]
      congr 1
      ext p
      simp [hpair]
    · intro a b₁ b₂
      rw [← ofAdd_add]
      congr 1
      ext p
      simp [hpair]
    · intro a h
      rw [ofAdd_eq_one]
      ext p
      simp [hpair, TauCeti.milnorSymbolTwo_steinberg ℚ a h]
  exact (AddMonoidHom.mk' (fun z ↦ Multiplicative.toAdd (Additive.toMul z)) (fun _ _ ↦ by
    simp [toMul_add, toAdd_mul])).comp
    ((TauCeti.milnorKTwoHomEquiv ℚ
      (Multiplicative (⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2))).symm ⟨_, hst⟩)

private lemma ratOddHilbertHom_of_notMem_primeFactors (a b : ℚˣ)
    (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2})
    (hp : p ∉ Finset.subtype (fun q ↦ Nat.Prime q ∧ q ≠ 2)
      ((a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den).primeFactors) :
    ratOddHilbertHom p.1 p.2.1 p.2.2 (TauCeti.milnorSymbolTwo ℚ a b) = 0 := by
  have han0 : (a : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)
  have hbn0 : (b : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr b.ne_zero)
  have hprod0 : (a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero han0 (a : ℚ).den_nz) hbn0) (b : ℚ).den_nz
  have hndvd : ¬ p.1 ∣ (a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den :=
    fun hdvd ↦ hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2.1, hdvd, hprod0⟩))
  exact ratOddHilbertHom_unramified p.1 p.2.1 p.2.2 a b
    (fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _))
    (fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
    (fun h ↦ hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    (fun h ↦ hndvd (dvd_mul_of_dvd_right h _))

/-- Coordinate evaluation of `ratOddHilbertDirectSumHom` at an odd prime `p`. -/
@[simp]
theorem ratOddHilbertDirectSumHom_apply (x : TauCeti.MilnorKGroup ℚ 2)
    (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    ratOddHilbertDirectSumHom x p = ratOddHilbertHom p.1 p.2.1 p.2.2 x := by
  have heq : (DFinsupp.evalAddMonoidHom p).comp ratOddHilbertDirectSumHom =
      ratOddHilbertHom p.1 p.2.1 p.2.2 := by
    apply milnorKGroupTwo_hom_ext
    intro a b
    change ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ a b) p = _
    simp only [ratOddHilbertDirectSumHom, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
      TauCeti.milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo, toMul_ofMul, toAdd_ofAdd]
    by_cases hp : p ∈ Finset.subtype (fun q ↦ Nat.Prime q ∧ q ≠ 2)
        ((a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den).primeFactors
    · exact DirectSum.mk_apply_of_mem hp
    · exact (DirectSum.mk_apply_of_notMem hp).trans
        (ratOddHilbertHom_of_notMem_primeFactors a b p hp).symm
  exact DFunLike.congr_fun heq x

/-- For every `x : TauCeti.MilnorKGroup ℚ 2`, only finitely many odd primes `p` have nonzero
tame quadratic Hilbert invariant `ratOddHilbertHom p.1 p.2.1 p.2.2 x`. -/
theorem finite_support_ratOddHilbertHom (x : TauCeti.MilnorKGroup ℚ 2) :
    {p : {p : ℕ // Nat.Prime p ∧ p ≠ 2} |
      ratOddHilbertHom p.1 p.2.1 p.2.2 x ≠ 0}.Finite := by
  refine ((ratOddHilbertDirectSumHom x).support.finite_toSet).subset ?_
  intro p hp
  rw [Finset.mem_coe, DFinsupp.mem_support_toFun, ratOddHilbertDirectSumHom_apply]
  exact hp

/-! ### Dyadic `2`-Adic Hilbert Symbol and Gauss--Hilbert Quadratic Reciprocity -/

/-- Group homomorphism `u_2 : ℚˣ →* (ZMod 8)ˣ` extracting the `2`-adic odd-unit residue class
modulo `8` via the `2`-adic unit `(a : ℚ) * 2 ^ (-padicValRat 2 a)`. -/
@[expose]
noncomputable def dyadicUnitModEight : ℚˣ →* (ZMod 8)ˣ :=
  MonoidHom.mk'
    (fun a ↦ Units.mkOfMulEqOne
      ((((a : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (a : ℚ))).num : ZMod 8) *
        (((a : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (a : ℚ))).den : ZMod 8))
      ((((a : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (a : ℚ))).num : ZMod 8) *
        (((a : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (a : ℚ))).den : ZMod 8))
      (by
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        set q : ℚ := (a : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (a : ℚ))
        have hq0 : q ≠ 0 := mul_ne_zero a.ne_zero (zpow_ne_zero _ (by norm_num))
        have hm_eq : multiplicity 2 q.num.natAbs = multiplicity 2 q.den := by
          have hv : padicValRat 2 q = 0 := by
            have hv2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
            rw [padicValRat.mul a.ne_zero (zpow_ne_zero _ (by norm_num)), padicValRat.zpow]
            rw [hv2, mul_one, add_neg_cancel]
          rw [padicValRat_def, padicValInt] at hv
          omega
        have hsq_nat : ∀ {k : ℕ}, ¬ 2 ∣ k → (k : ZMod 8) * (k : ZMod 8) = 1 := fun {k} hk ↦ by
          have hfin : ∀ r : Fin 8, r.1 % 2 = 1 → ((r.1 : ℕ) : ZMod 8) * ((r.1 : ℕ) : ZMod 8) = 1 :=
            by decide
          rw [← ZMod.natCast_mod k 8]
          exact hfin ⟨k % 8, Nat.mod_lt k (by decide)⟩ (show (k % 8) % 2 = 1 by omega)
        have hn0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
        have hden_odd : ¬ 2 ∣ q.den := fun hd ↦
          (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two,
            (dvd_iff_multiplicity_ne_zero hn0).mpr
              (hm_eq.trans_ne ((dvd_iff_multiplicity_ne_zero q.den_nz).mp hd)), hd⟩) q.reduced
        have hnum_odd : ¬ 2 ∣ q.num.natAbs := fun hn ↦ hden_odd
          ((dvd_iff_multiplicity_ne_zero q.den_nz).mpr
            (hm_eq.symm.trans_ne ((dvd_iff_multiplicity_ne_zero hn0).mp hn)))
        have hnum_sq : (q.num : ZMod 8) * (q.num : ZMod 8) = 1 := by
          have hc := congrArg (Int.cast : ℤ → ZMod 8) (Int.natAbs_mul_self' (a := q.num)).symm
          simp only [Int.cast_mul, Int.cast_natCast] at hc
          exact hc.trans (hsq_nat hnum_odd)
        have hden_sq : (q.den : ZMod 8) * (q.den : ZMod 8) = 1 := hsq_nat hden_odd
        linear_combination (q.den : ZMod 8) * (q.den : ZMod 8) * hnum_sq + hden_sq))
    (fun a b ↦ by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      ext
      dsimp only [Units.val_mul, Units.val_mkOfMulEqOne]
      let oddRat (x : ℚˣ) : ℚ := (x : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (x : ℚ))
      have hsq_nat : ∀ {k : ℕ}, ¬ 2 ∣ k → (k : ZMod 8) * (k : ZMod 8) = 1 := fun {k} hk ↦ by
        have hfin : ∀ r : Fin 8, r.1 % 2 = 1 → ((r.1 : ℕ) : ZMod 8) * ((r.1 : ℕ) : ZMod 8) = 1 :=
          by decide
        rw [← ZMod.natCast_mod k 8]
        exact hfin ⟨k % 8, Nat.mod_lt k (by decide)⟩ (show (k % 8) % 2 = 1 by omega)
      have hden_sq (x : ℚˣ) : ((oddRat x).den : ZMod 8) * ((oddRat x).den : ZMod 8) = 1 := by
        have hq0 : oddRat x ≠ 0 := mul_ne_zero x.ne_zero (zpow_ne_zero _ (by norm_num))
        have hm_eq : multiplicity 2 (oddRat x).num.natAbs = multiplicity 2 (oddRat x).den := by
          have hv : padicValRat 2 (oddRat x) = 0 := by
            have hv2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)
            rw [padicValRat.mul x.ne_zero (zpow_ne_zero _ (by norm_num)), padicValRat.zpow]
            rw [hv2, mul_one, add_neg_cancel]
          rw [padicValRat_def, padicValInt] at hv
          omega
        have hn0 : (oddRat x).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
        exact hsq_nat fun hd ↦ (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two,
          (dvd_iff_multiplicity_ne_zero hn0).mpr
            (hm_eq.trans_ne ((dvd_iff_multiplicity_ne_zero (oddRat x).den_nz).mp hd)),
          hd⟩) (oddRat x).reduced
      have hmul_q : oddRat (a * b) = oddRat a * oddRat b := by
        dsimp only [oddRat, Units.val_mul]
        rw [padicValRat.mul a.ne_zero b.ne_zero, neg_add, zpow_add₀ (by norm_num)]
        ring
      have hcross : (oddRat (a * b)).num * (((oddRat a).den : ℤ) * ((oddRat b).den : ℤ)) =
          ((oddRat a).num * (oddRat b).num) * ((oddRat (a * b)).den : ℤ) := by
        have hq : oddRat (a * b) = Rat.divInt ((oddRat a).num * (oddRat b).num)
            (((oddRat a).den : ℤ) * ((oddRat b).den : ℤ)) := by
          rw [hmul_q, Rat.mul_eq_mkRat, Rat.mkRat_eq_divInt, Nat.cast_mul]
        have h1 : ((oddRat (a * b)).num : ℚ) / ((oddRat (a * b)).den : ℚ) =
            (((oddRat a).num * (oddRat b).num : ℤ) : ℚ) /
              ((((oddRat a).den : ℤ) * ((oddRat b).den : ℤ) : ℤ) : ℚ) := by
          rw [Rat.num_div_den, ← Rat.divInt_eq_div, ← hq]
        have hda0 : ((oddRat a).den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (oddRat a).den_nz
        have hdb0 : ((oddRat b).den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (oddRat b).den_nz
        rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (oddRat (a * b)).den_nz)
          (Int.cast_ne_zero.mpr (mul_ne_zero hda0 hdb0))] at h1
        exact_mod_cast h1
      have hc8 := congrArg (Int.cast : ℤ → ZMod 8) hcross
      simp only [Int.cast_mul, Int.cast_natCast] at hc8
      change ((oddRat (a * b)).num : ZMod 8) * ((oddRat (a * b)).den : ZMod 8) =
        ((oddRat a).num : ZMod 8) * ((oddRat a).den : ZMod 8) *
          (((oddRat b).num : ZMod 8) * ((oddRat b).den : ZMod 8))
      linear_combination ((oddRat a).den : ZMod 8) * ((oddRat b).den : ZMod 8) *
          ((oddRat (a * b)).den : ZMod 8) * hc8 -
        ((oddRat (a * b)).num : ZMod 8) * ((oddRat (a * b)).den : ZMod 8) *
          ((oddRat b).den : ZMod 8) * ((oddRat b).den : ZMod 8) * hden_sq a -
        ((oddRat (a * b)).num : ZMod 8) * ((oddRat (a * b)).den : ZMod 8) * hden_sq b +
        ((oddRat a).num : ZMod 8) * ((oddRat b).num : ZMod 8) * ((oddRat a).den : ZMod 8) *
          ((oddRat b).den : ZMod 8) * hden_sq (a * b))

/-- First dyadic character `ε : (ZMod 8)ˣ → ZMod 2`, equal to `0` on `{1, 5}` (`u ≡ 1 mod 4`) and
`1` on `{3, 7}` (`u ≡ 3 mod 4`). -/
@[expose]
def dyadicEps (u : (ZMod 8)ˣ) : ZMod 2 :=
  if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 5 then 0 else 1

/-- Second dyadic character `ω : (ZMod 8)ˣ → ZMod 2`, equal to `0` on `{1, 7}` (`u ≡ ±1 mod 8`)
and `1` on `{3, 5}` (`u ≡ ±3 mod 8`). -/
@[expose]
def dyadicOmega (u : (ZMod 8)ˣ) : ZMod 2 :=
  if (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 7 then 0 else 1

private lemma dyadicEps_mul : ∀ u v : (ZMod 8)ˣ, dyadicEps (u * v) = dyadicEps u + dyadicEps v := by
  decide

private lemma dyadicOmega_mul :
    ∀ u v : (ZMod 8)ˣ, dyadicOmega (u * v) = dyadicOmega u + dyadicOmega v := by
  decide

/-- Additive dyadic `2`-adic Hilbert bit `b_2(a, b) ∈ ZMod 2` defined via Serre's modulo-`8`
formula `ε(u_2(a)) ε(u_2(b)) + v_2(a) ω(u_2(b)) + v_2(b) ω(u_2(a))`. -/
@[expose]
noncomputable def ratDyadicHilbertBit (a b : ℚˣ) : ZMod 2 :=
  dyadicEps (dyadicUnitModEight a) * dyadicEps (dyadicUnitModEight b) +
    (padicValRat 2 (a : ℚ) : ZMod 2) * dyadicOmega (dyadicUnitModEight b) +
    (padicValRat 2 (b : ℚ) : ZMod 2) * dyadicOmega (dyadicUnitModEight a)

/-- Multiplicative dyadic `2`-adic Hilbert symbol `s_2 : ℚˣ → ℚˣ → Multiplicative (ZMod 2)`. -/
@[expose]
noncomputable def ratDyadicHilbertSymbol (a b : ℚˣ) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (ratDyadicHilbertBit a b)

/-- Left additivity of `ratDyadicHilbertBit` on products in `ℚˣ`. -/
theorem ratDyadicHilbertBit_mul_left (a₁ a₂ b : ℚˣ) :
    ratDyadicHilbertBit (a₁ * a₂) b = ratDyadicHilbertBit a₁ b + ratDyadicHilbertBit a₂ b := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [ratDyadicHilbertBit, map_mul, dyadicEps_mul, dyadicOmega_mul, Units.val_mul]
  rw [padicValRat.mul a₁.ne_zero a₂.ne_zero, Int.cast_add]
  ring

/-- Symmetry `b_2(a, b) = b_2(b, a)` of `ratDyadicHilbertBit`. -/
theorem ratDyadicHilbertBit_symm (a b : ℚˣ) :
    ratDyadicHilbertBit a b = ratDyadicHilbertBit b a := by
  simp only [ratDyadicHilbertBit]
  ring

/-- Right additivity of `ratDyadicHilbertBit` on products in `ℚˣ`. -/
theorem ratDyadicHilbertBit_mul_right (a b₁ b₂ : ℚˣ) :
    ratDyadicHilbertBit a (b₁ * b₂) = ratDyadicHilbertBit a b₁ + ratDyadicHilbertBit a b₂ := by
  rw [ratDyadicHilbertBit_symm a (b₁ * b₂), ratDyadicHilbertBit_mul_left]
  rw [ratDyadicHilbertBit_symm b₁ a, ratDyadicHilbertBit_symm b₂ a]

private lemma coe_dyadicUnitModEight (a : ℚˣ) :
    (dyadicUnitModEight a : ZMod 8) =
      (((a : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (a : ℚ))).num : ZMod 8) *
        (((a : ℚ) * (2 : ℚ) ^ (-padicValRat 2 (a : ℚ))).den : ZMod 8) := rfl

private lemma dyadicUnitModEight_neg_one : dyadicUnitModEight (-1 : ℚˣ) = -1 := by
  ext
  rw [coe_dyadicUnitModEight]
  have hv : padicValRat 2 ((-1 : ℚˣ) : ℚ) = 0 := by simp
  rw [hv]
  norm_num

private lemma dyadicUnitModEight_two (h2 : (2 : ℚ) ≠ 0) :
    dyadicUnitModEight (Units.mk0 (2 : ℚ) h2) = 1 := by
  ext
  rw [coe_dyadicUnitModEight]
  have hv : padicValRat 2 ((Units.mk0 (2 : ℚ) h2 : ℚˣ) : ℚ) = 1 := padicValRat.self (by decide)
  rw [hv]
  have hval : ((Units.mk0 (2 : ℚ) h2 : ℚˣ) : ℚ) * (2 : ℚ) ^ (-1 : ℤ) = 1 := by norm_num
  rw [hval]
  norm_num

private lemma padicValRat_two_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : (p : ℚ) ≠ 0) :
    padicValRat 2 ((Units.mk0 (p : ℚ) hpq : ℚˣ) : ℚ) = 0 := by
  change padicValRat 2 (p : ℚ) = 0
  have h2ndvd : ¬ 2 ∣ p := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd h2ndvd, Nat.cast_zero]

private lemma coe_dyadicUnitModEight_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : (p : ℚ) ≠ 0) :
    (dyadicUnitModEight (Units.mk0 (p : ℚ) hpq) : ZMod 8) = (p : ZMod 8) := by
  rw [coe_dyadicUnitModEight, padicValRat_two_odd_prime hp hp2 hpq]
  simp [Rat.num_natCast, Rat.den_natCast]

private lemma dyadicEps_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpq : (p : ℚ) ≠ 0) :
    dyadicEps (dyadicUnitModEight (Units.mk0 (p : ℚ) hpq)) = if p % 4 = 3 then 1 else 0 := by
  have hfin : ∀ r : Fin 8, r.1 % 2 = 1 →
      (if ((r.1 : ℕ) : ZMod 8) = 1 ∨ ((r.1 : ℕ) : ZMod 8) = 5 then (0 : ZMod 2) else 1) =
        if r.1 % 4 = 3 then 1 else 0 := by decide
  have hmod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h4 : (p % 8) % 4 = p % 4 := by omega
  rw [dyadicEps, coe_dyadicUnitModEight_odd_prime hp hp2 hpq, ← ZMod.natCast_mod p 8, ← h4]
  exact hfin ⟨p % 8, Nat.mod_lt p (by decide)⟩ (show (p % 8) % 2 = 1 by omega)

private lemma dyadicOmega_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpq : (p : ℚ) ≠ 0) :
    dyadicOmega (dyadicUnitModEight (Units.mk0 (p : ℚ) hpq)) =
      if p % 8 = 1 ∨ p % 8 = 7 then 0 else 1 := by
  have hfin : ∀ r : Fin 8, r.1 % 2 = 1 →
      (if ((r.1 : ℕ) : ZMod 8) = 1 ∨ ((r.1 : ℕ) : ZMod 8) = 7 then (0 : ZMod 2) else 1) =
        if r.1 = 1 ∨ r.1 = 7 then 0 else 1 := by decide
  have hmod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rw [dyadicOmega, coe_dyadicUnitModEight_odd_prime hp hp2 hpq, ← ZMod.natCast_mod p 8]
  exact hfin ⟨p % 8, Nat.mod_lt p (by decide)⟩ (show (p % 8) % 2 = 1 by omega)

private noncomputable def oddSumHom :
    (⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2) →+ ZMod 2 :=
  DirectSum.toAddMonoid (fun _ ↦ AddMonoidHom.id (ZMod 2))

private lemma oddSumHom_eq_dfinsupp_sum (f : ⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2) :
    oddSumHom f = DFinsupp.sum f (fun _ z ↦ z) :=
  DFinsupp.sumAddHom_apply (fun _ ↦ AddMonoidHom.id (ZMod 2)) f

private lemma oddSumHom_eq_single (f : ⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2)
    (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2})
    (hf : ∀ q : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, q ≠ p → f q = 0) :
    oddSumHom f = f p := by
  have hfeq : f = DirectSum.of (fun _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ ZMod 2) p (f p) := by
    ext q
    by_cases hqp : q = p
    · rw [hqp, DirectSum.of_eq_same]
    · rw [hf q hqp, DirectSum.of_eq_of_ne (β := fun _ ↦ ZMod 2) p q (f p) hqp]
  conv_lhs => rw [hfeq]
  rw [oddSumHom, DirectSum.toAddMonoid_of, AddMonoidHom.id_apply]

private lemma oddSumHom_eq_pair (f : ⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2)
    (p q : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) (hpq : p ≠ q)
    (hf : ∀ r : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, r ≠ p → r ≠ q → f r = 0) :
    oddSumHom f = f p + f q := by
  have hfeq : f = DirectSum.of (fun _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ ZMod 2) p (f p) +
      DirectSum.of (fun _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2} ↦ ZMod 2) q (f q) := by
    ext r
    rw [DirectSum.add_apply]
    by_cases hrp : r = p
    · rw [hrp, DirectSum.of_eq_same, DirectSum.of_eq_of_ne (β := fun _ ↦ ZMod 2) q p (f q) hpq,
        add_zero]
    · by_cases hrq : r = q
      · rw [hrq, DirectSum.of_eq_of_ne (β := fun _ ↦ ZMod 2) p q (f p) hpq.symm,
          DirectSum.of_eq_same, zero_add]
      · rw [hf r hrp hrq, DirectSum.of_eq_of_ne (β := fun _ ↦ ZMod 2) p r (f p) hrp]
        rw [DirectSum.of_eq_of_ne (β := fun _ ↦ ZMod 2) q r (f q) hrq, add_zero]
  conv_lhs => rw [hfeq]
  rw [map_add, oddSumHom, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
  rfl

private noncomputable def totalHilbertBit (a b : ℚˣ) : ZMod 2 :=
  ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) + ratDyadicHilbertBit a b +
    oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ a b))

private lemma totalHilbertBit_mul_left (a₁ a₂ b : ℚˣ) :
    totalHilbertBit (a₁ * a₂) b = totalHilbertBit a₁ b + totalHilbertBit a₂ b := by
  simp only [totalHilbertBit, TauCeti.milnorSymbolTwo_mul_left, map_add,
    ratDyadicHilbertBit_mul_left]
  ring

private lemma totalHilbertBit_symm (a b : ℚˣ) :
    totalHilbertBit a b = totalHilbertBit b a := by
  have hreal : ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) =
      ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ b a) := by
    simp only [ratRealHilbertHom_milnorSymbolTwo, and_comm]
  have hodd : oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ b a)) =
      oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ a b)) := by
    rw [eq_neg_of_add_eq_zero_right (TauCeti.milnorSymbolTwo_add_swap ℚ a b), map_neg, map_neg]
    exact zmodTwo_neg_eq_self _
  rw [totalHilbertBit, totalHilbertBit, hreal, ratDyadicHilbertBit_symm, hodd]

private lemma totalHilbertBit_mul_right (a b₁ b₂ : ℚˣ) :
    totalHilbertBit a (b₁ * b₂) = totalHilbertBit a b₁ + totalHilbertBit a b₂ := by
  rw [totalHilbertBit_symm a (b₁ * b₂), totalHilbertBit_mul_left]
  rw [totalHilbertBit_symm b₁ a, totalHilbertBit_symm b₂ a]

private lemma ratUnits_hom_eq_zero_of_generators {B : Type*} [AddCommGroup B]
    (Φ : ℚˣ →* Multiplicative B)
    (hneg1 : Multiplicative.toAdd (Φ (-1)) = 0)
    (h2 : Multiplicative.toAdd (Φ (Units.mk0 (2 : ℚ) (by norm_num))) = 0)
    (hodd : ∀ (p : ℕ) (hp : Nat.Prime p), p ≠ 2 →
      Multiplicative.toAdd (Φ (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) = 0) :
    ∀ a : ℚˣ, Multiplicative.toAdd (Φ a) = 0 := by
  have hprime : ∀ (p : ℕ) (hp : Nat.Prime p),
      Multiplicative.toAdd (Φ (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) = 0 := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      exact h2
    · exact hodd p hp hp2
  have hlist : ∀ L : List ℕ, (∀ p ∈ L, Nat.Prime p) → (hL0 : (L.prod : ℚ) ≠ 0) →
      Multiplicative.toAdd (Φ (Units.mk0 (L.prod : ℚ) hL0)) = 0 := by
    intro L
    induction L with
    | nil =>
      intro _ hL0
      have hu1 : Units.mk0 (([] : List ℕ).prod : ℚ) hL0 = 1 := Units.ext (by simp)
      rw [hu1, map_one, toAdd_one]
    | cons p ps ih =>
      intro hall hL0
      have hp : Nat.Prime p := hall p List.mem_cons_self
      have hps_all : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ hall q (List.mem_cons_of_mem p hq)
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hps0 : (ps.prod : ℚ) ≠ 0 := fun h0 ↦ hL0 (by simp [List.prod_cons, h0])
      have hmul : Units.mk0 (((p :: ps).prod : ℚ)) hL0 =
          Units.mk0 (p : ℚ) hp0 * Units.mk0 (ps.prod : ℚ) hps0 := Units.ext (by simp)
      rw [hmul, map_mul, toAdd_mul, hprime p hp, ih hps_all hps0, add_zero]
  have hnat : ∀ (n : ℕ) (hn : n ≠ 0),
      Multiplicative.toAdd (Φ (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn))) = 0 := by
    intro n hn
    have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn
    have hL0 : (n.primeFactorsList.prod : ℚ) ≠ 0 := hprod.symm ▸ Nat.cast_ne_zero.mpr hn
    have heq : Units.mk0 (n.primeFactorsList.prod : ℚ) hL0 =
        Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn) := Units.ext (by simp [hprod])
    rw [← heq]
    exact hlist n.primeFactorsList (fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp) hL0
  have hint : ∀ (z : ℤ) (hz : z ≠ 0),
      Multiplicative.toAdd (Φ (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz))) = 0 := by
    intro z hz
    have habs0 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hzeq : z = -((z.natAbs : ℕ) : ℤ) := by omega
      have hqeq : (z : ℚ) = -(z.natAbs : ℚ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hzeq
      have hueq : Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz) =
          (-1 : ℚˣ) * Units.mk0 (z.natAbs : ℚ) (Nat.cast_ne_zero.mpr habs0) :=
        Units.ext (hqeq.trans (neg_one_mul _).symm)
      rw [hueq, map_mul, toAdd_mul, hneg1, hnat z.natAbs habs0, add_zero]
    · have hzeq : z = ((z.natAbs : ℕ) : ℤ) := by omega
      have hqeq : (z : ℚ) = (z.natAbs : ℚ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hzeq
      rw [show Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz) =
        Units.mk0 (z.natAbs : ℚ) (Nat.cast_ne_zero.mpr habs0) from Units.ext hqeq]
      exact hnat z.natAbs habs0
  intro a
  have hnum0 : (a : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr a.ne_zero
  have haeq : a = Units.mk0 ((a : ℚ).num : ℚ) (Int.cast_ne_zero.mpr hnum0) *
      (Units.mk0 ((a : ℚ).den : ℚ) (Nat.cast_ne_zero.mpr (a : ℚ).den_nz))⁻¹ :=
    Units.ext ((Rat.num_div_den (a : ℚ)).symm.trans (div_eq_mul_inv _ _))
  rw [haeq, map_mul, map_inv, toAdd_mul, toAdd_inv]
  rw [hint (a : ℚ).num hnum0, hnat (a : ℚ).den (a : ℚ).den_nz, neg_zero, add_zero]

private lemma ratOddHilbertDirectSumHom_neg_one_neg_one :
    ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) = 0 := by
  ext q
  rw [ratOddHilbertDirectSumHom_apply, DirectSum.zero_apply]
  rw [← show Units.mk0 ((-1 : ℤ) : ℚ) (by norm_num) = (-1 : ℚˣ) from Units.ext (by simp)]
  have hnd : ¬ q.1 ∣ (-1 : ℤ).natAbs := by simpa using Nat.Prime.not_dvd_one q.2.1
  exact ratOddHilbertHom_int_unramified q.1 q.2.1 q.2.2 (-1) (-1) hnd hnd _ _

private lemma totalHilbertBit_neg_one_neg_one : totalHilbertBit (-1) (-1) = 0 := by
  have hdyad : ratDyadicHilbertBit (-1) (-1) = 1 := by
    rw [ratDyadicHilbertBit, dyadicUnitModEight_neg_one, show padicValRat 2 ((-1 : ℚˣ) : ℚ) = 0
      by simp, show dyadicEps (-1 : (ZMod 8)ˣ) = 1 by decide]
    simp
  rw [totalHilbertBit, ratRealHilbertHom_neg_one_neg_one, hdyad]
  rw [ratOddHilbertDirectSumHom_neg_one_neg_one, map_zero]
  decide

private lemma totalHilbertBit_neg_one_two :
    totalHilbertBit (-1) (Units.mk0 (2 : ℚ) (by norm_num)) = 0 := by
  set u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hdyad : ratDyadicHilbertBit (-1) u2 = 0 := by
    have hv1 : padicValRat 2 ((-1 : ℚˣ) : ℚ) = 0 := by simp
    have hv2 : padicValRat 2 (u2 : ℚ) = 1 := padicValRat.self (by decide)
    rw [ratDyadicHilbertBit, dyadicUnitModEight_neg_one,
      show dyadicUnitModEight u2 = 1 from dyadicUnitModEight_two _, hv1, hv2,
      show dyadicEps (1 : (ZMod 8)ˣ) = 0 by decide, show dyadicOmega (-1 : (ZMod 8)ˣ) = 0 by decide,
      show dyadicOmega (1 : (ZMod 8)ˣ) = 0 by decide]
    simp
  have hodd0 : ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ (-1) u2) = 0 := by
    ext q
    rw [ratOddHilbertDirectSumHom_apply, DirectSum.zero_apply]
    rw [← show Units.mk0 ((-1 : ℤ) : ℚ) (by norm_num) = (-1 : ℚˣ) from Units.ext (by simp)]
    rw [← show Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) = u2 from Units.ext (by simp [u2])]
    exact ratOddHilbertHom_int_unramified q.1 q.2.1 q.2.2 (-1) 2
      (by simpa using Nat.Prime.not_dvd_one q.2.1)
      (fun h ↦ q.2.2 ((Nat.prime_dvd_prime_iff_eq q.2.1 Nat.prime_two).mp h)) _ _
  rw [totalHilbertBit, ratRealHilbertHom_of_pos_right (-1) u2 (by norm_num [u2]), hdyad, hodd0]
  simp

private lemma totalHilbertBit_two_two :
    totalHilbertBit (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (2 : ℚ) (by norm_num)) = 0 := by
  set u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hdyad : ratDyadicHilbertBit u2 u2 = 0 := by
    rw [ratDyadicHilbertBit, show dyadicUnitModEight u2 = 1 from dyadicUnitModEight_two _,
      show dyadicEps (1 : (ZMod 8)ˣ) = 0 by decide, show dyadicOmega (1 : (ZMod 8)ˣ) = 0 by decide]
    simp
  have hodd0 : ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ u2 u2) = 0 := by
    ext q
    rw [ratOddHilbertDirectSumHom_apply, DirectSum.zero_apply]
    rw [← show Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) = u2 from Units.ext (by simp [u2])]
    have hn2 : ¬ q.1 ∣ (2 : ℤ).natAbs :=
      fun h ↦ q.2.2 ((Nat.prime_dvd_prime_iff_eq q.2.1 Nat.prime_two).mp h)
    exact ratOddHilbertHom_int_unramified q.1 q.2.1 q.2.2 2 2 hn2 hn2 _ _
  rw [totalHilbertBit, ratRealHilbertHom_of_pos_right u2 u2 (by norm_num [u2]), hdyad, hodd0]
  simp

private lemma totalHilbertBit_neg_one_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    totalHilbertBit (-1) (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = 0 := by
  classical
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set up : ℚˣ := Units.mk0 (p : ℚ) hpq
  have hv1 : padicValRat 2 ((-1 : ℚˣ) : ℚ) = 0 := by simp
  have hdyad : ratDyadicHilbertBit (-1) up = if p % 4 = 3 then 1 else 0 := by
    have he7 : dyadicEps (-1 : (ZMod 8)ˣ) = 1 := by decide
    rw [ratDyadicHilbertBit, dyadicUnitModEight_neg_one, hv1]
    rw [padicValRat_two_odd_prime hp hp2 hpq, he7, dyadicEps_odd_prime hp hp2 hpq]
    simp
  let P : {q : ℕ // Nat.Prime q ∧ q ≠ 2} := ⟨p, hp, hp2⟩
  have hu1 : Units.mk0 ((-1 : ℤ) : ℚ) (by norm_num) = (-1 : ℚˣ) := Units.ext (by simp)
  have hup_int : Units.mk0 ((p : ℤ) : ℚ) (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) =
      up := Units.ext (by simp [up])
  have hodd_sum : oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ (-1) up)) =
      ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ (-1) up) := by
    rw [oddSumHom_eq_single _ P]
    · exact ratOddHilbertDirectSumHom_apply _ P
    · intro q hqP
      rw [ratOddHilbertDirectSumHom_apply, ← hu1, ← hup_int]
      have hqp : q.1 ≠ p := fun he ↦ hqP (Subtype.ext he)
      exact ratOddHilbertHom_int_unramified q.1 q.2.1 q.2.2 (-1) (p : ℤ)
        (by simpa using Nat.Prime.not_dvd_one q.2.1)
        (fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq q.2.1 hp).mp (by simpa using h))) _ _
  have hneg1_zmod : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    simp only [Int.cast_neg, Int.cast_one, neg_ne_zero]
    exact one_ne_zero
  have hodd_val : ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ (-1) up) =
      if p % 4 = 3 then 1 else 0 := by
    rw [← hu1]
    have hiff := ratOddHilbertHom_int_prime p hp hp2 (-1) hneg1_zmod (by norm_num) hpq
    by_cases h4 : p % 4 = 3
    · simp only [h4, ↓reduceIte]
      exact hiff.2.mpr (by simpa [ZMod.exists_sq_eq_neg_one_iff] using h4)
    · simp only [h4, ↓reduceIte]
      exact hiff.1.mpr (by simpa [ZMod.exists_sq_eq_neg_one_iff] using h4)
  rw [totalHilbertBit, ratRealHilbertHom_of_pos_right (-1) up (Nat.cast_pos.mpr hp.pos)]
  rw [zero_add, hdyad, hodd_sum, hodd_val, zmodTwo_add_self]

private lemma totalHilbertBit_two_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    totalHilbertBit (Units.mk0 (2 : ℚ) (by norm_num))
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  set up : ℚˣ := Units.mk0 (p : ℚ) hpq
  have hv2 : padicValRat 2 (u2 : ℚ) = 1 := padicValRat.self (by decide)
  have hdyad : ratDyadicHilbertBit u2 up = if p % 8 = 1 ∨ p % 8 = 7 then 0 else 1 := by
    have he1 : dyadicEps (1 : (ZMod 8)ˣ) = 0 := by decide
    have hw1 : dyadicOmega (1 : (ZMod 8)ˣ) = 0 := by decide
    rw [ratDyadicHilbertBit, show dyadicUnitModEight u2 = 1 from dyadicUnitModEight_two _]
    rw [hv2, padicValRat_two_odd_prime hp hp2 hpq, he1, hw1, dyadicOmega_odd_prime hp hp2 hpq]
    simp
  let P : {q : ℕ // Nat.Prime q ∧ q ≠ 2} := ⟨p, hp, hp2⟩
  have hu2_int : Units.mk0 ((2 : ℤ) : ℚ) (by norm_num) = u2 := Units.ext (by simp [u2])
  have hup_int : Units.mk0 ((p : ℤ) : ℚ) (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) =
      up := Units.ext (by simp [up])
  have hodd_sum : oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ u2 up)) =
      ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ u2 up) := by
    rw [oddSumHom_eq_single _ P]
    · exact ratOddHilbertDirectSumHom_apply _ P
    · intro q hqP
      rw [ratOddHilbertDirectSumHom_apply, ← hu2_int, ← hup_int]
      have hqp : q.1 ≠ p := fun he ↦ hqP (Subtype.ext he)
      exact ratOddHilbertHom_int_unramified q.1 q.2.1 q.2.2 2 (p : ℤ)
        (fun h ↦ q.2.2 ((Nat.prime_dvd_prime_iff_eq q.2.1 Nat.prime_two).mp h))
        (fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq q.2.1 hp).mp (by simpa using h))) _ _
  have h2_zmod : ((2 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp
    Nat.prime_two).mp (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)))
  have hodd_val : ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ u2 up) =
      if p % 8 = 1 ∨ p % 8 = 7 then 0 else 1 := by
    rw [← hu2_int]
    have hiff := ratOddHilbertHom_int_prime p hp hp2 2 h2_zmod (by norm_num) hpq
    have h2iff : IsSquare ((2 : ℤ) : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 := by
      have h2cast : ((2 : ℤ) : ZMod p) = (2 : ZMod p) := by norm_cast
      rw [h2cast, ZMod.exists_sq_eq_two_iff hp2]
    by_cases h8 : p % 8 = 1 ∨ p % 8 = 7
    · simp only [h8, ↓reduceIte]
      exact hiff.1.mpr (h2iff.mpr h8)
    · simp only [h8, ↓reduceIte]
      exact hiff.2.mpr (mt h2iff.mp h8)
  rw [totalHilbertBit, ratRealHilbertHom_of_pos_right u2 up (Nat.cast_pos.mpr hp.pos)]
  rw [zero_add, hdyad, hodd_sum, hodd_val, zmodTwo_add_self]

private lemma totalHilbertBit_odd_prime_self {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    totalHilbertBit (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) = 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set up : ℚˣ := Units.mk0 (p : ℚ) hpq
  have hdyad : ratDyadicHilbertBit up up = if p % 4 = 3 then 1 else 0 := by
    rw [ratDyadicHilbertBit, padicValRat_two_odd_prime hp hp2 hpq, dyadicEps_odd_prime hp hp2 hpq]
    simp only [Int.cast_zero, zero_mul, add_zero, zmodTwo_mul_self]
  let P : {q : ℕ // Nat.Prime q ∧ q ≠ 2} := ⟨p, hp, hp2⟩
  have hup_int : Units.mk0 ((p : ℤ) : ℚ) (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) =
      up := Units.ext (by simp [up])
  have hodd_sum : oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ up up)) =
      ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ up up) := by
    rw [oddSumHom_eq_single _ P]
    · exact ratOddHilbertDirectSumHom_apply _ P
    · intro q hqP
      rw [ratOddHilbertDirectSumHom_apply, ← hup_int]
      have hqp : q.1 ≠ p := fun he ↦ hqP (Subtype.ext he)
      have hndvd : ¬ q.1 ∣ (p : ℤ).natAbs :=
        fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq q.2.1 hp).mp (by simpa using h))
      exact ratOddHilbertHom_int_unramified q.1 q.2.1 q.2.2 (p : ℤ) (p : ℤ) hndvd hndvd _ _
  have hodd_val : ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ up up) =
      if p % 4 = 3 then 1 else 0 := by
    have hiff := ratOddHilbertHom_prime_self p hp hp2 hpq
    by_cases h4 : p % 4 = 3
    · simp only [h4, ↓reduceIte]
      exact hiff.2.mpr (by simpa [ZMod.exists_sq_eq_neg_one_iff] using h4)
    · simp only [h4, ↓reduceIte]
      exact hiff.1.mpr (by simpa [ZMod.exists_sq_eq_neg_one_iff] using h4)
  rw [totalHilbertBit, ratRealHilbertHom_of_pos_right up up (Nat.cast_pos.mpr hp.pos)]
  rw [zero_add, hdyad, hodd_sum, hodd_val, zmodTwo_add_self]

private lemma totalHilbertBit_odd_prime_ne {p q : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    totalHilbertBit (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)) = 0 := by
  classical
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (Nat.Prime q) := ⟨hq⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  set up : ℚˣ := Units.mk0 (p : ℚ) hp0
  set uq : ℚˣ := Units.mk0 (q : ℚ) hq0
  have hdyad : ratDyadicHilbertBit up uq =
      (if p % 4 = 3 then 1 else 0) * (if q % 4 = 3 then 1 else 0) := by
    rw [ratDyadicHilbertBit, padicValRat_two_odd_prime hp hp2 hp0]
    rw [padicValRat_two_odd_prime hq hq2 hq0]
    rw [dyadicEps_odd_prime hp hp2 hp0, dyadicEps_odd_prime hq hq2 hq0]
    simp
  let P : {r : ℕ // Nat.Prime r ∧ r ≠ 2} := ⟨p, hp, hp2⟩
  let Q : {r : ℕ // Nat.Prime r ∧ r ≠ 2} := ⟨q, hq, hq2⟩
  have hPQ : P ≠ Q := fun h ↦ hpq (congrArg Subtype.val h)
  have hup_int : Units.mk0 ((p : ℤ) : ℚ) (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) =
      up := Units.ext (by simp [up])
  have huq_int : Units.mk0 ((q : ℤ) : ℚ) (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)) =
      uq := Units.ext (by simp [uq])
  have hodd_sum : oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ up uq)) =
      ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ up uq) +
        ratOddHilbertHom q hq hq2 (TauCeti.milnorSymbolTwo ℚ up uq) := by
    rw [oddSumHom_eq_pair _ P Q hPQ]
    · rw [ratOddHilbertDirectSumHom_apply _ P, ratOddHilbertDirectSumHom_apply _ Q]
    · intro r hrP hrQ
      rw [ratOddHilbertDirectSumHom_apply, ← hup_int, ← huq_int]
      have hrp : r.1 ≠ p := fun he ↦ hrP (Subtype.ext he)
      have hrq : r.1 ≠ q := fun he ↦ hrQ (Subtype.ext he)
      exact ratOddHilbertHom_int_unramified r.1 r.2.1 r.2.2 (p : ℤ) (q : ℤ)
        (fun h ↦ hrp ((Nat.prime_dvd_prime_iff_eq r.2.1 hp).mp (by simpa using h)))
        (fun h ↦ hrq ((Nat.prime_dvd_prime_iff_eq r.2.1 hq).mp (by simpa using h))) _ _
  have hswap_p : ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ up uq) =
      ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ uq up) := by
    rw [eq_neg_of_add_eq_zero_left (TauCeti.milnorSymbolTwo_add_swap ℚ uq up), map_neg]
    exact (zmodTwo_neg_eq_self _).symm
  have hqzmod : ((q : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
    (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp h0)))
  have hpzmod : ((p : ℤ) : ZMod q) ≠ 0 := fun h0 ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
    (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp h0))).symm
  have hval_p : ratOddHilbertHom p hp hp2 (TauCeti.milnorSymbolTwo ℚ uq up) =
      if IsSquare (q : ZMod p) then 0 else 1 := by
    rw [← huq_int]
    have hiff := ratOddHilbertHom_int_prime p hp hp2 q hqzmod
      (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)) hp0
    have hqcast : ((q : ℤ) : ZMod p) = (q : ZMod p) := by norm_cast
    by_cases hsq : IsSquare (q : ZMod p)
    · simp only [hsq, ↓reduceIte]
      exact hiff.1.mpr (hqcast.symm ▸ hsq)
    · simp only [hsq, ↓reduceIte]
      exact hiff.2.mpr (fun h ↦ hsq (hqcast ▸ h))
  have hval_q : ratOddHilbertHom q hq hq2 (TauCeti.milnorSymbolTwo ℚ up uq) =
      if IsSquare (p : ZMod q) then 0 else 1 := by
    rw [← hup_int]
    have hiff := ratOddHilbertHom_int_prime q hq hq2 p hpzmod
      (Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hq0
    have hpcast : ((p : ℤ) : ZMod q) = (p : ZMod q) := by norm_cast
    by_cases hsq : IsSquare (p : ZMod q)
    · simp only [hsq, ↓reduceIte]
      exact hiff.1.mpr (hpcast.symm ▸ hsq)
    · simp only [hsq, ↓reduceIte]
      exact hiff.2.mpr (fun h ↦ hsq (hpcast ▸ h))
  rw [totalHilbertBit, ratRealHilbertHom_of_pos_right up uq (Nat.cast_pos.mpr hq.pos)]
  rw [zero_add, hdyad, hodd_sum, hswap_p, hval_p, hval_q]
  have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hq_mod2 : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hq_mod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hp_mod4 with hp4 | hp4
  · have hqr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := q) hp4 hq2
    simp only [show p % 4 ≠ 3 by omega, ↓reduceIte, zero_mul, zero_add]
    by_cases hsq : IsSquare (p : ZMod q)
    · simp only [hqr.mpr hsq, hsq, ↓reduceIte, add_zero]
    · simp only [mt hqr.mp hsq, hsq, ↓reduceIte, zmodTwo_add_self]
  · rcases hq_mod4 with hq4 | hq4
    · have hqr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := p) hq4 hp2
      simp only [hp4, show q % 4 ≠ 3 by omega, ↓reduceIte, mul_zero, zero_add]
      by_cases hsq : IsSquare (q : ZMod p)
      · simp only [hsq, hqr.mpr hsq, ↓reduceIte, add_zero]
      · simp only [hsq, mt hqr.mp hsq, ↓reduceIte, zmodTwo_add_self]
    · have hqr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp4 hq4 hpq
      simp only [hp4, hq4, ↓reduceIte, one_mul]
      by_cases hsq : IsSquare (p : ZMod q)
      · simp only [show ¬ IsSquare (q : ZMod p) from fun h ↦ hqr.mp h hsq, hsq, ↓reduceIte]
        decide
      · simp only [hqr.mpr hsq, hsq, ↓reduceIte]
        decide

/-- **Gauss--Hilbert Quadratic Reciprocity** on `ℚˣ × ℚˣ`: for all `a, b : ℚˣ`, the sum of the
real, dyadic, and odd-prime quadratic Hilbert bits vanishes in `ZMod 2`. -/
theorem ratHilbertProductBit_eq_zero (a b : ℚˣ) :
    ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) + ratDyadicHilbertBit a b +
      DFinsupp.sum (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ a b))
        (fun _ z ↦ z) = 0 := by
  rw [← oddSumHom_eq_dfinsupp_sum]
  change totalHilbertBit a b = 0
  have h_right : ∀ g : ℚˣ,
      (g = -1 ∨ g = Units.mk0 (2 : ℚ) (by norm_num) ∨
        ∃ (p : ℕ) (hp : Nat.Prime p), p ≠ 2 ∧
          g = Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) →
      ∀ y : ℚˣ, totalHilbertBit g y = 0 := by
    intro g hg
    let Φg : ℚˣ →* Multiplicative (ZMod 2) :=
      MonoidHom.mk' (fun y ↦ Multiplicative.ofAdd (totalHilbertBit g y)) (fun y₁ y₂ ↦ by
        rw [totalHilbertBit_mul_right, ofAdd_add])
    refine ratUnits_hom_eq_zero_of_generators Φg ?_ ?_ ?_
    · change totalHilbertBit g (-1) = 0
      rcases hg with rfl | rfl | ⟨p, hp, hp2, rfl⟩
      · exact totalHilbertBit_neg_one_neg_one
      · exact (totalHilbertBit_symm _ _).trans totalHilbertBit_neg_one_two
      · exact (totalHilbertBit_symm _ _).trans (totalHilbertBit_neg_one_odd_prime hp hp2)
    · change totalHilbertBit g (Units.mk0 (2 : ℚ) (by norm_num)) = 0
      rcases hg with rfl | rfl | ⟨p, hp, hp2, rfl⟩
      · exact totalHilbertBit_neg_one_two
      · exact totalHilbertBit_two_two
      · exact (totalHilbertBit_symm _ _).trans (totalHilbertBit_two_odd_prime hp hp2)
    · intro q hq hq2
      change totalHilbertBit g (Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr hq.ne_zero)) = 0
      rcases hg with rfl | rfl | ⟨p, hp, hp2, rfl⟩
      · exact totalHilbertBit_neg_one_odd_prime hq hq2
      · exact totalHilbertBit_two_odd_prime hq hq2
      · by_cases hpq : p = q
        · exact hpq ▸ totalHilbertBit_odd_prime_self hp hp2
        · exact totalHilbertBit_odd_prime_ne hp hp2 hq hq2 hpq
  let Ψb : ℚˣ →* Multiplicative (ZMod 2) :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (totalHilbertBit x b)) (fun x₁ x₂ ↦ by
      rw [totalHilbertBit_mul_left, ofAdd_add])
  refine ratUnits_hom_eq_zero_of_generators Ψb ?_ ?_ ?_ a
  · exact h_right (-1) (Or.inl rfl) b
  · exact h_right (Units.mk0 (2 : ℚ) (by norm_num)) (Or.inr (Or.inl rfl)) b
  · intro p hp hp2
    exact h_right _ (Or.inr (Or.inr ⟨p, hp, hp2, rfl⟩)) b

/-- The dyadic `2`-adic Hilbert symbol `ratDyadicHilbertSymbol` is a Steinberg symbol on `ℚˣ`:
`s_2(a, 1 - a) = 1` follows directly from `ratHilbertProductBit_eq_zero` since `ratRealHilbertHom`
and `ratOddHilbertDirectSumHom` already vanish on `{a, 1 - a} = 0`. -/
theorem isSteinbergSymbol_ratDyadicHilbertSymbol :
    TauCeti.IsSteinbergSymbol ratDyadicHilbertSymbol := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ b
    simp only [ratDyadicHilbertSymbol, ratDyadicHilbertBit_mul_left, ofAdd_add]
  · intro a b₁ b₂
    simp only [ratDyadicHilbertSymbol, ratDyadicHilbertBit_mul_right, ofAdd_add]
  · intro a h
    have hrec := ratHilbertProductBit_eq_zero a (Units.mk0 ((1 : ℚ) - a) h)
    rw [TauCeti.milnorSymbolTwo_steinberg ℚ a h, map_zero, map_zero] at hrec
    rw [DFinsupp.sum_zero_index, zero_add, add_zero] at hrec
    rw [ratDyadicHilbertSymbol, hrec, ofAdd_zero]

/-- Dyadic `2`-adic Hilbert homomorphism `h_2 : TauCeti.MilnorKGroup ℚ 2 →+ ZMod 2` lifted from
`ratDyadicHilbertSymbol` via `TauCeti.milnorKTwoHomEquiv`. -/
@[expose]
noncomputable def ratDyadicHilbertHom : TauCeti.MilnorKGroup ℚ 2 →+ ZMod 2 :=
  (AddMonoidHom.mk' (fun z ↦ Multiplicative.toAdd (Additive.toMul z)) (fun _ _ ↦ by
    simp [toMul_add, toAdd_mul])).comp
    ((TauCeti.milnorKTwoHomEquiv ℚ (Multiplicative (ZMod 2))).symm
      ⟨ratDyadicHilbertSymbol, isSteinbergSymbol_ratDyadicHilbertSymbol⟩)

/-- Evaluation of `ratDyadicHilbertHom` on a pure Milnor symbol `{a, b}`. -/
@[simp]
theorem ratDyadicHilbertHom_milnorSymbolTwo (a b : ℚˣ) :
    ratDyadicHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) = ratDyadicHilbertBit a b := by
  simp [ratDyadicHilbertHom, ratDyadicHilbertSymbol]

/-- Concrete dyadic witness: `ratDyadicHilbertHom` sends `{-1, -1}` to `1`. -/
theorem ratDyadicHilbertHom_neg_one_neg_one :
    ratDyadicHilbertHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) = 1 := by
  rw [ratDyadicHilbertHom_milnorSymbolTwo, ratDyadicHilbertBit, dyadicUnitModEight_neg_one]
  rw [show padicValRat 2 ((-1 : ℚˣ) : ℚ) = 0 by simp, show dyadicEps (-1 : (ZMod 8)ˣ) = 1 by decide]
  simp

/-- Concrete dyadic witness: `ratDyadicHilbertHom` sends `{-1, 3}` to `1`. -/
theorem ratDyadicHilbertHom_neg_one_three :
    ratDyadicHilbertHom (TauCeti.milnorSymbolTwo ℚ (-1) (Units.mk0 (3 : ℚ) (by norm_num))) = 1 := by
  rw [ratDyadicHilbertHom_milnorSymbolTwo]
  have h3p : Nat.Prime 3 := by decide
  have h3ne2 : (3 : ℕ) ≠ 2 := by decide
  have hv1 : padicValRat 2 ((-1 : ℚˣ) : ℚ) = 0 := by simp
  have hv3 := padicValRat_two_odd_prime h3p h3ne2 (by norm_num)
  have he3 : dyadicEps (dyadicUnitModEight (Units.mk0 ((3 : ℕ) : ℚ) (by norm_num))) = 1 := by
    rw [dyadicEps_odd_prime h3p h3ne2]
    decide
  change ratDyadicHilbertBit (-1) (Units.mk0 ((3 : ℕ) : ℚ) (by norm_num)) = 1
  rw [ratDyadicHilbertBit, dyadicUnitModEight_neg_one, hv1, hv3, he3]
  rw [show dyadicEps (-1 : (ZMod 8)ˣ) = 1 by decide]
  simp

/-- The dyadic `2`-adic Hilbert homomorphism `ratDyadicHilbertHom` is surjective onto `ZMod 2`. -/
theorem ratDyadicHilbertHom_surjective : Function.Surjective ratDyadicHilbertHom := by
  intro z
  rcases zmodTwo_eq_zero_or_one z with rfl | rfl
  · exact ⟨0, map_zero ratDyadicHilbertHom⟩
  · exact ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1), ratDyadicHilbertHom_neg_one_neg_one⟩

/-! ### Moore's Quadratic Reciprocity Exact Sequence and Sharpness over `ℚ` -/

/-- Global Moore--Hilbert homomorphism
`h_ℚ : TauCeti.MilnorKGroup ℚ 2 →+ ZMod 2 × ZMod 2 × (⨁ p_odd, ZMod 2)` assembling the real,
dyadic, and odd-prime quadratic Hilbert homomorphisms. -/
@[expose]
noncomputable def ratMooreHilbertHom :
    TauCeti.MilnorKGroup ℚ 2 →+
      ZMod 2 × ZMod 2 × (⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2) :=
  AddMonoidHom.mk'
    (fun x ↦ (ratRealHilbertHom x, ratDyadicHilbertHom x, ratOddHilbertDirectSumHom x))
    (fun x y ↦ Prod.ext (map_add _ x y) (Prod.ext (map_add _ x y) (map_add _ x y)))

/-- Global parity-sum homomorphism `(s_∞, s_2, f) ↦ s_∞ + s_2 + ∑_p f_p` on the local-invariant
target of Moore's quadratic sequence over `ℚ`. -/
@[expose]
noncomputable def mooreTargetSumHom :
    ZMod 2 × ZMod 2 × (⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2) →+ ZMod 2 :=
  AddMonoidHom.mk'
    (fun y ↦ y.1 + y.2.1 + DirectSum.toAddMonoid (fun _ ↦ AddMonoidHom.id (ZMod 2)) y.2.2)
    (fun _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)

/-- Explicit evaluation of `mooreTargetSumHom` via `DFinsupp.sum` over the finite support. -/
@[simp]
theorem mooreTargetSumHom_apply
    (y : ZMod 2 × ZMod 2 × (⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2)) :
    mooreTargetSumHom y = y.1 + y.2.1 + DFinsupp.sum y.2.2 (fun _ z ↦ z) :=
  congrArg (y.1 + y.2.1 + ·) (oddSumHom_eq_dfinsupp_sum y.2.2)

/-- **Moore's Quadratic Reciprocity Law** on `TauCeti.MilnorKGroup ℚ 2`:
`mooreTargetSumHom.comp ratMooreHilbertHom = 0`. -/
theorem mooreTargetSumHom_comp_ratMooreHilbertHom :
    mooreTargetSumHom.comp ratMooreHilbertHom = 0 := by
  refine milnorKGroupTwo_hom_ext fun a b ↦ ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
  change ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) +
    ratDyadicHilbertHom (TauCeti.milnorSymbolTwo ℚ a b) +
    oddSumHom (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ a b)) = 0
  rw [ratDyadicHilbertHom_milnorSymbolTwo, oddSumHom_eq_dfinsupp_sum]
  exact ratHilbertProductBit_eq_zero a b

/-- Sharpness witness: `ratMooreHilbertHom` maps `{-1, -1}` to `(1, 1, 0)`. -/
@[simp]
theorem ratMooreHilbertHom_neg_one_neg_one :
    ratMooreHilbertHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) = (1, 1, 0) :=
  Prod.ext ratRealHilbertHom_neg_one_neg_one
    (Prod.ext ratDyadicHilbertHom_neg_one_neg_one ratOddHilbertDirectSumHom_neg_one_neg_one)

private lemma exists_prime_clearing_symbol (p : {p : ℕ // Nat.Prime p ∧ p ≠ 2}) :
    ∃ w : TauCeti.MilnorKGroup ℚ 2,
      ratOddHilbertDirectSumHom w p = 1 ∧
        ∀ q : {q : ℕ // Nat.Prime q ∧ q ≠ 2}, p.1 < q.1 → ratOddHilbertDirectSumHom w q = 0 := by
  classical
  let : Fact (Nat.Prime p.1) := ⟨p.2.1⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p.1)
    ((ZMod.ringChar_zmod_n p.1).trans_ne p.2.2)
  have hnsq : ¬ IsSquare (u : ZMod p.1) := quadraticChar_neg_one_iff_not_isSquare.mp hu
  set a : ℕ := (u : ZMod p.1).val
  have ha_cast : (a : ZMod p.1) = (u : ZMod p.1) := ZMod.natCast_zmod_val (u : ZMod p.1)
  have ha_lt : a < p.1 := ZMod.val_lt (u : ZMod p.1)
  have ha_ne0 : a ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← ha_cast, h0, Nat.cast_zero])
  have haq0 : ((a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr ha_ne0)
  have hpq0 : ((p.1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.1.ne_zero)
  refine ⟨TauCeti.milnorSymbolTwo ℚ (Units.mk0 ((a : ℤ) : ℚ) haq0)
    (Units.mk0 ((p.1 : ℤ) : ℚ) hpq0), ?_, ?_⟩
  · rw [ratOddHilbertDirectSumHom_apply]
    have hazmod : ((a : ℤ) : ZMod p.1) ≠ 0 := by simp [ha_cast]
    have hnsq' : ¬ IsSquare ((a : ℤ) : ZMod p.1) := by simpa [ha_cast] using hnsq
    rw [show Units.mk0 ((p.1 : ℤ) : ℚ) hpq0 =
      Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.1.ne_zero) from Units.ext (by simp)]
    exact (ratOddHilbertHom_int_prime p.1 p.2.1 p.2.2 (a : ℤ) hazmod haq0 _).2.mpr hnsq'
  · intro q hpq
    rw [ratOddHilbertDirectSumHom_apply]
    exact ratOddHilbertHom_int_unramified q.1 q.2.1 q.2.2 (a : ℤ) (p.1 : ℤ)
      (by simpa using Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha_ne0) (lt_trans ha_lt hpq))
      (by simpa using Nat.not_dvd_of_pos_of_lt p.2.1.pos hpq) haq0 hpq0

/-- **Exactness of Moore's Quadratic Reciprocity Sequence** over `ℚ`:
the image of `ratMooreHilbertHom` equals the kernel of `mooreTargetSumHom`. -/
theorem ratMooreHilbertHom_range_eq_mooreTargetSumHom_ker :
    ratMooreHilbertHom.range = mooreTargetSumHom.ker := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply]
    rw [mooreTargetSumHom_comp_ratMooreHilbertHom, AddMonoidHom.zero_apply]
  · suffices ∀ (N : ℕ)
        (y : ZMod 2 × ZMod 2 × (⨁ _ : {p : ℕ // Nat.Prime p ∧ p ≠ 2}, ZMod 2)),
        y.2.2.support.sup (fun q ↦ q.1) ≤ N → y ∈ mooreTargetSumHom.ker →
        y ∈ ratMooreHilbertHom.range by
      exact fun y hy ↦ this (y.2.2.support.sup (fun q ↦ q.1)) y le_rfl hy
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro y hsup hy
      by_cases hemp : y.2.2.support = ∅
      · have hy22 : y.2.2 = 0 := DFinsupp.support_eq_empty.mp hemp
        rw [AddMonoidHom.mem_ker, mooreTargetSumHom_apply, hy22, DFinsupp.sum_zero_index,
          add_zero] at hy
        rcases zmodTwo_eq_zero_or_one y.1 with hy1 | hy1
        · have hy21 : y.2.1 = 0 := by rwa [hy1, zero_add] at hy
          rw [show y = 0 from Prod.ext hy1 (Prod.ext hy21 hy22)]
          exact ⟨0, map_zero ratMooreHilbertHom⟩
        · have hy21 : y.2.1 = 1 := (zmodTwo_eq_zero_or_one y.2.1).resolve_left fun h0 ↦ by
            rw [hy1, h0, add_zero] at hy
            exact one_ne_zero hy
          rw [show y = (1, 1, 0) from Prod.ext hy1 (Prod.ext hy21 hy22)]
          exact ⟨TauCeti.milnorSymbolTwo ℚ (-1) (-1), ratMooreHilbertHom_neg_one_neg_one⟩
      · obtain ⟨p, hp_mem, hp_sup⟩ := Finset.exists_mem_eq_sup y.2.2.support
          (Finset.nonempty_iff_ne_empty.mpr hemp) (fun q ↦ q.1)
        have hyp1 : y.2.2 p = 1 :=
          (zmodTwo_eq_zero_or_one (y.2.2 p)).resolve_left
            ((DFinsupp.mem_support_toFun y.2.2 p).mp hp_mem)
        obtain ⟨w, hwp, hw_gt⟩ := exists_prime_clearing_symbol p
        set y' := y - ratMooreHilbertHom w
        have hw_ker : ratMooreHilbertHom w ∈ mooreTargetSumHom.ker := by
          rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply]
          rw [mooreTargetSumHom_comp_ratMooreHilbertHom, AddMonoidHom.zero_apply]
        have hy'_ker : y' ∈ mooreTargetSumHom.ker :=
          AddSubgroup.sub_mem mooreTargetSumHom.ker hy hw_ker
        have hy'_sup_lt : y'.2.2.support.sup (fun q ↦ q.1) < p.1 := by
          rw [Finset.sup_lt_iff (show (⊥ : ℕ) < p.1 by simp [p.2.1.pos])]
          intro q hq_mem
          have hq_ne0 : y'.2.2 q ≠ 0 := (DFinsupp.mem_support_toFun y'.2.2 q).mp hq_mem
          have hcoord : y'.2.2 q = y.2.2 q - ratOddHilbertDirectSumHom w q := rfl
          by_contra hnot_lt
          rcases eq_or_lt_of_le (le_of_not_gt hnot_lt) with heq | hgt
          · rw [hcoord, Subtype.ext heq.symm, hyp1, hwp, sub_self] at hq_ne0
            exact hq_ne0 rfl
          · have hynot : q ∉ y.2.2.support := fun hqm ↦ by
              have hle_sup := Finset.le_sup (f := fun r : {r : ℕ // Nat.Prime r ∧ r ≠ 2} ↦ r.1) hqm
              omega
            rw [hcoord, DFinsupp.notMem_support_iff.mp hynot, hw_gt q hgt, sub_zero] at hq_ne0
            exact hq_ne0 rfl
        have hy'_mem : y' ∈ ratMooreHilbertHom.range :=
          ih _ (lt_of_lt_of_le hy'_sup_lt (hp_sup ▸ hsup)) y' le_rfl hy'_ker
        rw [show y = y' + ratMooreHilbertHom w by simp [y']]
        exact AddSubgroup.add_mem ratMooreHilbertHom.range hy'_mem ⟨w, rfl⟩

/-- Surjectivity of the terminal parity-sum map `mooreTargetSumHom` onto `ZMod 2`. -/
theorem mooreTargetSumHom_surjective : Function.Surjective mooreTargetSumHom := fun z ↦ by
  rcases zmodTwo_eq_zero_or_one z with rfl | rfl
  · exact ⟨0, map_zero mooreTargetSumHom⟩
  · exact ⟨(1, 0, 0), by rw [mooreTargetSumHom_apply, DFinsupp.sum_zero_index, add_zero, add_zero]⟩

/-- Sharpness of retaining the real place `∞`: omitting `ratRealHilbertHom` leaves a nonzero sum
on `{-1, -1}`. -/
theorem sum_without_real_neg_one_neg_one_ne_zero :
    ratDyadicHilbertHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) +
      DFinsupp.sum (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)))
        (fun _ z ↦ z) ≠ 0 := by
  rw [ratDyadicHilbertHom_neg_one_neg_one, ratOddHilbertDirectSumHom_neg_one_neg_one,
    DFinsupp.sum_zero_index, add_zero]
  exact one_ne_zero

/-- Sharpness of retaining the dyadic place `2`: omitting `ratDyadicHilbertHom` leaves a nonzero
sum on `{-1, -1}`. -/
theorem sum_without_dyadic_neg_one_neg_one_ne_zero :
    ratRealHilbertHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)) +
      DFinsupp.sum (ratOddHilbertDirectSumHom (TauCeti.milnorSymbolTwo ℚ (-1) (-1)))
        (fun _ z ↦ z) ≠ 0 := by
  rw [ratRealHilbertHom_neg_one_neg_one, ratOddHilbertDirectSumHom_neg_one_neg_one,
    DFinsupp.sum_zero_index, add_zero]
  exact one_ne_zero

end PaperLib.NumberTheory.Iwasawa.TameKernelSequence.MooreReciprocity
