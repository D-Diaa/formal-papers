/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Data.DFinsupp.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Sequence
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Global Brauer $n$-Torsion Reciprocity and $S$-Brauer Cardinality

For an algebraic number field `F` and a nonzero natural number `n`, passing to `n`-torsion in the
Albert--Brauer--Hasse--Noether exact sequence yields the degree-two global Poitou--Tate exact
sequence for `μₙ` once the `n`-torsion of `AddCircle (1 : ℚ)` is identified with the Pontryagin
character module `CharacterModule (ZMod n)`. Restricting further to global Brauer classes whose
local invariants vanish at all finite places outside a finite set `S` produces a finite short exact
sequence whenever `S` is nonempty, giving the exact closed-form cardinality of the `S`-supported
`n`-torsion Brauer group `sBrauerTorsion F S n`.

## Main declarations

- **Rational circle `n`-torsion, character duality, and local Brauer cardinalities**:
  `addCircleTorsionEquivZMod`, `addCircleTorsionEquivCharZMod`, `zmodEquivCharZMod`,
  `natCard_characterModule_zmod`, `finiteBrTorsionEquivZMod`,
  `natCard_torsionBy_br_adicCompletion`, `subsingleton_br_of_isComplex`,
  `natCard_torsionBy_br_of_isComplex`, `natCard_torsionBy_br_of_isReal`,
  `natCard_pi_infiniteBrTorsion`.
- **Global `n`-torsion Poitou--Tate degree-two exact sequence**:
  `globalBrTorsion`, `LocalBrTorsion`, `localBrTorsionIncl`, `brTorsionLoc`,
  `brTorsionSumToCharZMod`, `brTorsionLoc_injective`, `exact_brTorsionLoc_sum`,
  `brTorsionSumToCharZMod_surjective`.
- **`S`-supported `n`-torsion Brauer exact sequence and closed-form cardinality**:
  `sBrauerTorsion`, `sBrauerLoc`, `sBrauerSum`, `sBrauerLoc_injective`,
  `exact_sBrauerLoc_sBrauerSum`, `sBrauerSum_surjective_of_nonempty`,
  `natCard_sBrauerTorsion_mul`, `natCard_sBrauerTorsion`,
  `nonempty_primes_dividing_of_two_le`, `natCard_sBrauerTorsion_of_primes_dividing`.
- **Two-place Brauer witnesses and sharpness counterexamples**:
  `exists_distinct_finitePlaces`, `exists_twoPlaceBrauer`, `twoPlaceBrauerWitness`,
  `twoPlaceBrauerWitness_ne_zero`, `nontrivial_globalBrTorsion_two`,
  `partial_sum_ne_zero_of_punctured`, `not_surjective_sBrauerSum_empty_three`.

Source outline: Following J. S. Milne (2006), *Arithmetic Duality
Theorems*, 2nd ed., BookSurge, Ch. I, §4--§5, and J. Neukirch, A. Schmidt, and K. Wingberg
(2008), *Cohomology of Number Fields*, 2nd ed., Grundlehren 323, Springer, Ch. VIII, §1, §3, and
§6.

- `\label{def:brauer-torsion-circle-char}`: `addCircleTorsionEquivZMod`,
  `addCircleTorsionEquivCharZMod`, `zmodEquivCharZMod`, `natCard_characterModule_zmod`.
- `\label{prop:brauer-torsion-local-card}`: `finiteBrTorsionEquivZMod`,
  `natCard_torsionBy_br_adicCompletion`, `subsingleton_br_of_isComplex`,
  `natCard_torsionBy_br_of_isComplex`, `natCard_torsionBy_br_of_isReal`,
  `natCard_pi_infiniteBrTorsion`.
- `\label{def:brauer-torsion-global-maps}`: `globalBrTorsion`, `LocalBrTorsion`,
  `localBrTorsionIncl`, `brTorsionLoc`, `brTorsionSumToCharZMod`.
- `\label{thm:brauer-torsion-global-exact}`: `brTorsionLoc_injective`, `exact_brTorsionLoc_sum`,
  `brTorsionSumToCharZMod_surjective`.
- `\label{def:brauer-torsion-s-supported}`: `sBrauerTorsion`, `sBrauerLoc`, `sBrauerSum`.
- `\label{thm:brauer-torsion-s-exact-card}`: `sBrauerLoc_injective`,
  `exact_sBrauerLoc_sBrauerSum`, `sBrauerSum_surjective_of_nonempty`,
  `natCard_sBrauerTorsion_mul`, `natCard_sBrauerTorsion`.
- `\label{prop:brauer-torsion-primes-dividing}`: `nonempty_primes_dividing_of_two_le`,
  `natCard_sBrauerTorsion_of_primes_dividing`.
- `\label{prop:brauer-torsion-witness-sharpness}`: `exists_twoPlaceBrauer`,
  `twoPlaceBrauerWitness`, `twoPlaceBrauerWitness_ne_zero`, `exists_distinct_finitePlaces`,
  `nontrivial_globalBrTorsion_two`, `partial_sum_ne_zero_of_punctured`,
  `not_surjective_sBrauerSum_empty_three`.
-/

public section

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory

namespace PaperLib.GaloisCohomology.BrauerTorsion

/-! ### 1. Rational circle `n`-torsion, character duality, and local Brauer counts -/

section CircleTorsionAndDuality

private lemma nsmul_eq_zero_and_iff_gcd {A : Type*} [AddCommGroup A] (m n : ℕ) (x : A) :
    m • x = 0 ∧ n • x = 0 ↔ Nat.gcd m n • x = 0 := by
  constructor
  · rintro ⟨hm, hn⟩
    have hbez : (Nat.gcd m n : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n :=
      Nat.gcd_eq_gcd_ab m n
    rw [← natCast_zsmul, hbez, add_zsmul, mul_comm (m : ℤ), mul_comm (n : ℤ), mul_zsmul,
      mul_zsmul, natCast_zsmul, natCast_zsmul, hm, hn, zsmul_zero, zsmul_zero, add_zero]
  · intro hg
    obtain ⟨km, hkm⟩ := Nat.gcd_dvd_left m n
    obtain ⟨kn, hkn⟩ := Nat.gcd_dvd_right m n
    refine ⟨?_, ?_⟩
    · rw [hkm, mul_nsmul, hg, smul_zero]
    · rw [hkn, mul_nsmul, hg, smul_zero]

private def torsionByNestedGcdEquiv (A : Type*) [AddCommGroup A] (m n : ℕ) :
    AddSubgroup.torsionBy (AddSubgroup.torsionBy A m) n ≃+
      AddSubgroup.torsionBy A (Nat.gcd n m) where
  toFun x :=
    ⟨x.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr <|
      (nsmul_eq_zero_and_iff_gcd n m x.1.1).mp
        ⟨congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp x.2),
          AddSubgroup.torsionBy.nsmul_iff.mp x.1.2⟩⟩
  invFun y :=
    ⟨⟨y.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        ((nsmul_eq_zero_and_iff_gcd n m y.1).mpr (AddSubgroup.torsionBy.nsmul_iff.mp y.2)).2⟩,
      AddSubgroup.torsionBy.nsmul_iff.mpr <| Subtype.ext
        ((nsmul_eq_zero_and_iff_gcd n m y.1).mpr (AddSubgroup.torsionBy.nsmul_iff.mp y.2)).1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma natCard_exact_mul {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g) :
    Nat.card A * Nat.card C = Nat.card B := by
  have hker : g.ker = f.range := AddMonoidHom.exact_iff.mp hex
  have hA : Nat.card A = Nat.card g.ker := by
    rw [hker]
    exact Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv
  have hC : g.ker.index = Nat.card C := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv
  rw [hA, ← hC, AddSubgroup.card_mul_index]

/-- Additive equivalence `ZMod n ≃+ (ℚ/ℤ)[n]` induced by `ZMod.toRatAddCircle n`, sending the
residue class of `k` modulo `n` to `(k / n : ℚ)` in `AddCircle (1 : ℚ)`. -/
@[expose] noncomputable def addCircleTorsionEquivZMod (n : ℕ) [NeZero n] :
    ZMod n ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
  (AddMonoidHom.ofInjective (ZMod.toRatAddCircle_injective n)).trans
    (AddEquiv.addSubgroupCongr (ZMod.toRatAddCircle_range n))

@[simp]
theorem coe_addCircleTorsionEquivZMod_apply (n : ℕ) [NeZero n] (a : ZMod n) :
    (addCircleTorsionEquivZMod n a : AddCircle (1 : ℚ)) = ZMod.toRatAddCircle n a := by
  rw [addCircleTorsionEquivZMod, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply]
  rfl

@[simp]
theorem toRatAddCircle_addCircleTorsionEquivZMod_symm (n : ℕ) [NeZero n]
    (r : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :
    ZMod.toRatAddCircle n ((addCircleTorsionEquivZMod n).symm r) = (r : AddCircle (1 : ℚ)) := by
  rw [← coe_addCircleTorsionEquivZMod_apply, AddEquiv.apply_symm_apply]

/-- On `1 : ZMod n`, `addCircleTorsionEquivZMod n` produces `(1 / n : ℚ)` in `AddCircle (1 : ℚ)`. -/
theorem coe_addCircleTorsionEquivZMod_one (n : ℕ) [NeZero n] :
    (addCircleTorsionEquivZMod n 1 : AddCircle (1 : ℚ)) = ((1 / n : ℚ) : AddCircle (1 : ℚ)) := by
  simpa using ZMod.toRatAddCircle_natCast n 1

/-- Additive equivalence `(ℚ/ℤ)[n] ≃+ CharacterModule (ZMod n)` identifying an `n`-torsion element
`r` of `AddCircle (1 : ℚ)` with the character `k ↦ k.val • r` on `ZMod n`, with inverse evaluating
a character at `1 : ZMod n`. -/
@[expose] def addCircleTorsionEquivCharZMod (n : ℕ) [NeZero n] :
    AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n ≃+ CharacterModule (ZMod n) where
  toFun r :=
    { toFun := fun k ↦ k.val • (r : AddCircle (1 : ℚ))
      map_zero' := by rw [ZMod.val_zero, zero_nsmul]
      map_add' := fun a b ↦ by
        rw [ZMod.val_add, ← AddSubgroup.torsionBy.mod_self_nsmul' (a.val + b.val) r.2, add_nsmul] }
  invFun χ :=
    ⟨χ 1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
      rw [← map_nsmul, nsmul_one, CharP.cast_eq_zero, map_zero]⟩
  left_inv r := by
    apply Subtype.ext
    change (1 : ZMod n).val • (r : AddCircle (1 : ℚ)) = (r : AddCircle (1 : ℚ))
    have hval : (1 : ZMod n).val = 1 % n := by
      rw [← Nat.cast_one, ZMod.val_natCast]
    rw [hval, ← AddSubgroup.torsionBy.mod_self_nsmul' 1 r.2, one_nsmul]
  right_inv χ := by
    ext k
    change k.val • χ 1 = χ k
    rw [← map_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  map_add' r s := by
    ext k
    exact nsmul_add (r : AddCircle (1 : ℚ)) (s : AddCircle (1 : ℚ)) k.val

@[simp]
theorem addCircleTorsionEquivCharZMod_apply (n : ℕ) [NeZero n]
    (r : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) (k : ZMod n) :
    addCircleTorsionEquivCharZMod n r k = k.val • (r : AddCircle (1 : ℚ)) :=
  rfl

@[simp]
theorem coe_addCircleTorsionEquivCharZMod_symm_apply (n : ℕ) [NeZero n]
    (χ : CharacterModule (ZMod n)) :
    ((addCircleTorsionEquivCharZMod n).symm χ : AddCircle (1 : ℚ)) = χ 1 :=
  rfl

/-- Evaluating `addCircleTorsionEquivCharZMod n r` at `1 : ZMod n` recovers `r`. -/
theorem addCircleTorsionEquivCharZMod_apply_one (n : ℕ) [NeZero n]
    (r : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :
    addCircleTorsionEquivCharZMod n r 1 = (r : AddCircle (1 : ℚ)) :=
  congrArg Subtype.val ((addCircleTorsionEquivCharZMod n).symm_apply_apply r)

/-- Composite Pontryagin self-duality `ZMod n ≃+ CharacterModule (ZMod n)` through `(ℚ/ℤ)[n]`. -/
@[expose]
noncomputable def zmodEquivCharZMod (n : ℕ) [NeZero n] : ZMod n ≃+ CharacterModule (ZMod n) :=
  (addCircleTorsionEquivZMod n).trans (addCircleTorsionEquivCharZMod n)

/-- For nonzero `n`, the Pontryagin character group `CharacterModule (ZMod n)` has order `n`. -/
theorem natCard_characterModule_zmod (n : ℕ) [NeZero n] :
    Nat.card (CharacterModule (ZMod n)) = n := by
  rw [← Nat.card_congr (zmodEquivCharZMod n).toEquiv, Nat.card_zmod]

end CircleTorsionAndDuality

section LocalBrauerTorsion

/-- At a finite place `v` of a number field `F`, the normalized local invariant identifies the
`n`-torsion of `Br (v.adicCompletion F)` with `ZMod n`. -/
@[expose] noncomputable def finiteBrTorsionEquivZMod (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) [NeZero n] :
    AddSubgroup.torsionBy (Br (v.adicCompletion F)) n ≃+ ZMod n :=
  (AddEquiv.torsionByCongr (invMap (v.adicCompletion F)) n).trans
    (addCircleTorsionEquivZMod n).symm

/-- The forward identification `finiteBrTorsionEquivZMod` respects `ZMod.toRatAddCircle` and the
local Brauer invariant `invMap`. -/
theorem toRatAddCircle_finiteBrTorsionEquivZMod (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) [NeZero n]
    (x : AddSubgroup.torsionBy (Br (v.adicCompletion F)) n) :
    ZMod.toRatAddCircle n (finiteBrTorsionEquivZMod F v n x) =
      invMap (v.adicCompletion F) x.1 := by
  change ZMod.toRatAddCircle n
      ((addCircleTorsionEquivZMod n).symm
        (AddEquiv.torsionByCongr (invMap (v.adicCompletion F)) n x)) =
    invMap (v.adicCompletion F) x.1
  rw [toRatAddCircle_addCircleTorsionEquivZMod_symm, AddEquiv.torsionByCongr_apply_coe]

/-- At any finite place `v` of a number field `F` and nonzero `n`, the local `n`-torsion Brauer
group `Br(F_v)[n]` has cardinality `n`. -/
theorem natCard_torsionBy_br_adicCompletion (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) [NeZero n] :
    Nat.card (AddSubgroup.torsionBy (Br (v.adicCompletion F)) n) = n := by
  rw [Nat.card_congr (finiteBrTorsionEquivZMod F v n).toEquiv, Nat.card_zmod]

/-- The Brauer group of the completion at a complex archimedean place is a subsingleton. -/
theorem subsingleton_br_of_isComplex {F : Type*} [Field F] (w : InfinitePlace F)
    (hw : w.IsComplex) : Subsingleton (Br w.Completion) :=
  ⟨fun x y ↦
    (brCompletion_eq_zero_of_isComplex w hw x).trans
      (brCompletion_eq_zero_of_isComplex w hw y).symm⟩

/-- At any complex archimedean place `w`, the `n`-torsion subgroup `Br(F_w)[n]` has cardinality
`1`. -/
theorem natCard_torsionBy_br_of_isComplex {F : Type*} [Field F] (w : InfinitePlace F)
    (hw : w.IsComplex) (n : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Br w.Completion) n) = 1 := by
  have hsub : Subsingleton (Br w.Completion) := subsingleton_br_of_isComplex w hw
  have : Subsingleton (AddSubgroup.torsionBy (Br w.Completion) n) :=
    ⟨fun x y ↦ Subtype.ext (hsub.elim x.1 y.1)⟩
  exact Nat.card_of_subsingleton (0 : AddSubgroup.torsionBy (Br w.Completion) n)

private noncomputable def realBrEquivTorsionTwo {F : Type*} [Field F] (w : InfinitePlace F)
    (hw : w.IsReal) :
    Br w.Completion ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2 := by
  have hrange : (infiniteInvMap w).range =
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (2 : ℤ) := by
    apply SetLike.ext'
    exact range_infiniteInvMap_of_isReal w hw
  exact (AddMonoidHom.ofInjective (infiniteInvMap_injective w)).trans
    (AddEquiv.addSubgroupCongr hrange)

/-- At any real archimedean place `w`, the `n`-torsion subgroup `Br(F_w)[n]` has cardinality
`Nat.gcd n 2`. -/
theorem natCard_torsionBy_br_of_isReal {F : Type*} [Field F] (w : InfinitePlace F)
    (hw : w.IsReal) (n : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Br w.Completion) n) = Nat.gcd n 2 := by
  let e1 := AddEquiv.torsionByCongr (realBrEquivTorsionTwo w hw) n
  let e2 := torsionByNestedGcdEquiv (AddCircle (1 : ℚ)) 2 n
  rw [Nat.card_congr (e1.trans e2).toEquiv]
  exact AddCircle.natCard_torsionBy (1 : ℚ)

/-- Across all infinite places of a number field `F`, the product of local `n`-torsion Brauer
groups `∏_w Br(F_w)[n]` has cardinality `(Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F`. -/
theorem natCard_pi_infiniteBrTorsion (F : Type) [Field F] [NumberField F] (n : ℕ) :
    Nat.card (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n) =
      (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  classical
  rw [Nat.card_pi]
  have hterm (w : InfinitePlace F) :
      Nat.card (AddSubgroup.torsionBy (Br w.Completion) n) =
        if w.IsReal then Nat.gcd n 2 else 1 := by
    by_cases hw : w.IsReal
    · simp only [hw, ↓reduceIte, natCard_torsionBy_br_of_isReal w hw n]
    · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      simp only [hw, ↓reduceIte, natCard_torsionBy_br_of_isComplex w hwc n]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    ← Fintype.card_subtype]

end LocalBrauerTorsion

/-! ### 2. Global `n`-torsion Poitou--Tate degree-two exact sequence -/

section GlobalBrauerTorsionSequence

/-- The global `n`-torsion Brauer subgroup `Br(F)[n]` of a field `F`. -/
noncomputable abbrev globalBrTorsion (F : Type) [Field F] (n : ℕ) : AddSubgroup (Br F) :=
  AddSubgroup.torsionBy (Br F) n

/-- The restricted local `n`-torsion Brauer group `(⨁_v Br(F_v)[n]) × (∏_w Br(F_w)[n])` of a
number field `F`. -/
abbrev LocalBrTorsion (F : Type) [Field F] [NumberField F] (n : ℕ) : Type :=
  (Π₀ v : HeightOneSpectrum (𝓞 F), AddSubgroup.torsionBy (Br (v.adicCompletion F)) n) ×
    (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n)

/-- Coordinatewise inclusion of `LocalBrTorsion F n` into the full local Brauer target
`(Π₀ v, Br (v.adicCompletion F)) × (∀ w, Br w.Completion)`. -/
@[expose] noncomputable def localBrTorsionIncl (F : Type) [Field F] [NumberField F] (n : ℕ) :
    LocalBrTorsion F n →+
      (Π₀ v : HeightOneSpectrum (𝓞 F), Br (v.adicCompletion F)) ×
        (∀ w : InfinitePlace F, Br w.Completion) where
  toFun y :=
    (DFinsupp.ofSupportFinite
        (fun v : HeightOneSpectrum (𝓞 F) ↦ ((y.1 v) : Br (v.adicCompletion F)))
        (y.1.finite_support.subset fun v hv h0 ↦ hv (congrArg Subtype.val h0)),
      fun w : InfinitePlace F ↦ ((y.2 w) : Br w.Completion))
  map_zero' := by
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ ?_
      simp only [DFinsupp.ofSupportFinite_apply, Prod.fst_zero, DFinsupp.zero_apply,
        AddSubgroup.coe_zero]
    · rfl
  map_add' x y := by
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ ?_
      simp only [Prod.fst_add, DFinsupp.add_apply, DFinsupp.ofSupportFinite_apply,
        AddSubgroup.coe_add]
    · rfl

@[simp]
theorem localBrTorsionIncl_fst_apply (F : Type) [Field F] [NumberField F] (n : ℕ)
    (y : LocalBrTorsion F n) (v : HeightOneSpectrum (𝓞 F)) :
    (localBrTorsionIncl F n y).1 v = ((y.1 v) : Br (v.adicCompletion F)) := by
  let f : ∀ w : HeightOneSpectrum (𝓞 F), Br (w.adicCompletion F) :=
    fun w ↦ ((y.1 w) : Br (w.adicCompletion F))
  exact DFinsupp.ofSupportFinite_apply f _ v

@[simp]
theorem localBrTorsionIncl_snd_apply (F : Type) [Field F] [NumberField F] (n : ℕ)
    (y : LocalBrTorsion F n) (w : InfinitePlace F) :
    (localBrTorsionIncl F n y).2 w = ((y.2 w) : Br w.Completion) :=
  rfl

/-- The coordinatewise inclusion `localBrTorsionIncl F n` is injective. -/
theorem localBrTorsionIncl_injective (F : Type) [Field F] [NumberField F] (n : ℕ) :
    Function.Injective (localBrTorsionIncl F n) := by
  intro x y hxy
  apply Prod.ext
  · refine DFinsupp.ext fun v ↦ Subtype.ext ?_
    have h1 := congrArg (fun z ↦ z.1 v) hxy
    simpa only [localBrTorsionIncl_fst_apply] using h1
  · funext w
    apply Subtype.ext
    have h2 := congrArg (fun z ↦ z.2 w) hxy
    simpa only [localBrTorsionIncl_snd_apply] using h2

private lemma nsmul_localBrTorsion_eq_zero (F : Type) [Field F] [NumberField F] (n : ℕ)
    (y : LocalBrTorsion F n) : n • y = 0 := by
  apply Prod.ext
  · refine DFinsupp.ext fun v ↦ Subtype.ext ?_
    rw [Prod.smul_fst, DFinsupp.nsmul_apply, Prod.fst_zero, DFinsupp.zero_apply,
      AddSubgroup.coe_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (y.1 v).2
  · funext w
    apply Subtype.ext
    rw [Prod.smul_snd, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply, AddSubgroup.coe_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (y.2 w).2

/-- Global-to-local `n`-torsion Brauer localization homomorphism
`Br(F)[n] →+ (⨁_v Br(F_v)[n]) × (∏_w Br(F_w)[n])`. -/
@[expose] noncomputable def brTorsionLoc (F : Type) [Field F] [NumberField F] (n : ℕ) :
    globalBrTorsion F n →+ LocalBrTorsion F n where
  toFun x :=
    (DFinsupp.ofSupportFinite
        (fun v ↦
          (⟨brBaseChange F (v.adicCompletion F) x.1,
            AddSubgroup.torsionBy.nsmul_iff.mpr <| by
              rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩ :
            AddSubgroup.torsionBy (Br (v.adicCompletion F)) n))
        ((hasFiniteSupport_finiteInvAt F x.1).subset fun v hv hfin0 ↦
          hv (Subtype.ext ((finiteInvAt_eq_zero_iff F v x.1).mp hfin0))),
      fun w ↦
        ⟨brBaseChange F w.Completion x.1,
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩)
  map_zero' := by
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ Subtype.ext ?_
      simp only [DFinsupp.ofSupportFinite_apply, Prod.fst_zero, DFinsupp.zero_apply,
        AddSubgroup.coe_zero, map_zero]
    · exact funext fun w ↦ Subtype.ext (map_zero (brBaseChange F w.Completion))
  map_add' x y := by
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ Subtype.ext ?_
      simp only [Prod.fst_add, DFinsupp.add_apply, DFinsupp.ofSupportFinite_apply,
        AddSubgroup.coe_add, map_add]
    · exact funext fun w ↦ Subtype.ext (map_add (brBaseChange F w.Completion) x.1 y.1)

@[simp]
theorem coe_brTorsionLoc_fst_apply (F : Type) [Field F] [NumberField F] (n : ℕ)
    (x : globalBrTorsion F n) (v : HeightOneSpectrum (𝓞 F)) :
    ((brTorsionLoc F n x).1 v : Br (v.adicCompletion F)) =
      brBaseChange F (v.adicCompletion F) x.1 := by
  let f : ∀ w : HeightOneSpectrum (𝓞 F), AddSubgroup.torsionBy (Br (w.adicCompletion F)) n :=
    fun w ↦ ⟨brBaseChange F (w.adicCompletion F) x.1,
      AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
  exact congrArg Subtype.val (DFinsupp.ofSupportFinite_apply f _ v)

@[simp]
theorem coe_brTorsionLoc_snd_apply (F : Type) [Field F] [NumberField F] (n : ℕ)
    (x : globalBrTorsion F n) (w : InfinitePlace F) :
    ((brTorsionLoc F n x).2 w : Br w.Completion) = brBaseChange F w.Completion x.1 :=
  rfl

/-- Composing `brTorsionLoc F n` with `localBrTorsionIncl F n` recovers `brLocalization F` on the
underlying global Brauer class. -/
theorem localBrTorsionIncl_brTorsionLoc (F : Type) [Field F] [NumberField F] (n : ℕ)
    (x : globalBrTorsion F n) :
    localBrTorsionIncl F n (brTorsionLoc F n x) = brLocalization F x.1 := by
  apply Prod.ext
  · refine DFinsupp.ext fun v ↦ ?_
    rw [localBrTorsionIncl_fst_apply, coe_brTorsionLoc_fst_apply, brLocalization_fst_apply]
  · funext w
    rw [localBrTorsionIncl_snd_apply, coe_brTorsionLoc_snd_apply, brLocalization_snd_apply]

/-- The global `n`-torsion invariant-sum homomorphism
`(⨁_v Br(F_v)[n]) × (∏_w Br(F_w)[n]) →+ CharacterModule (ZMod n)`, obtained by summing all local
Brauer invariants inside `(ℚ/ℤ)[n]` and applying `addCircleTorsionEquivCharZMod n`. -/
@[expose]
noncomputable def brTorsionSumToCharZMod (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    LocalBrTorsion F n →+ CharacterModule (ZMod n) :=
  (addCircleTorsionEquivCharZMod n).toAddMonoidHom.comp
    { toFun := fun y ↦
        ⟨sumLocalInv F (localBrTorsionIncl F n y),
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, ← map_nsmul, nsmul_localBrTorsion_eq_zero, map_zero, map_zero]⟩
      map_zero' := Subtype.ext <| by
        change sumLocalInv F (localBrTorsionIncl F n 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun x y ↦ Subtype.ext <| by
        change sumLocalInv F (localBrTorsionIncl F n (x + y)) =
          sumLocalInv F (localBrTorsionIncl F n x) + sumLocalInv F (localBrTorsionIncl F n y)
        rw [map_add, map_add] }

@[simp]
theorem brTorsionSumToCharZMod_apply_one (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n]
    (y : LocalBrTorsion F n) :
    brTorsionSumToCharZMod F n y 1 = sumLocalInv F (localBrTorsionIncl F n y) := by
  rw [brTorsionSumToCharZMod, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    addCircleTorsionEquivCharZMod_apply_one]
  rfl

/-- **Injectivity at `Br(F)[n]`**: the global `n`-torsion localization map `brTorsionLoc F n` is
injective for every number field `F` and `n : ℕ`. -/
theorem brTorsionLoc_injective (F : Type) [Field F] [NumberField F] (n : ℕ) :
    Function.Injective (brTorsionLoc F n) := by
  intro x y hxy
  apply Subtype.ext
  apply brLocalization_injective F
  rw [← localBrTorsionIncl_brTorsionLoc F n x, ← localBrTorsionIncl_brTorsionLoc F n y, hxy]

/-- **Exactness at `(⨁_v Br(F_v)[n]) × (∏_w Br(F_w)[n])`**: a restricted local `n`-torsion family
lies in the image of `brTorsionLoc F n` if and only if its character-valued invariant sum
vanishes. -/
theorem exact_brTorsionLoc_sum (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    Function.Exact (brTorsionLoc F n) (brTorsionSumToCharZMod F n) := by
  intro y
  constructor
  · intro hy
    have hsum : sumLocalInv F (localBrTorsionIncl F n y) = 0 := by
      have h1 := congrArg (fun χ : CharacterModule (ZMod n) ↦ χ 1) hy
      change brTorsionSumToCharZMod F n y 1 = 0 at h1
      rwa [brTorsionSumToCharZMod_apply_one] at h1
    have hmem : localBrTorsionIncl F n y ∈ (brLocalization F).range := by
      rw [range_brLocalization F, AddMonoidHom.mem_ker]
      exact hsum
    obtain ⟨x, hx⟩ := hmem
    have hnx : n • x = 0 := by
      apply brLocalization_injective F
      rw [map_nsmul, hx, ← map_nsmul, nsmul_localBrTorsion_eq_zero, map_zero, map_zero]
    refine ⟨⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hnx⟩, ?_⟩
    apply localBrTorsionIncl_injective F n
    rw [localBrTorsionIncl_brTorsionLoc, hx]
  · rintro ⟨x, rfl⟩
    apply (addCircleTorsionEquivCharZMod n).symm.injective
    apply Subtype.ext
    rw [coe_addCircleTorsionEquivCharZMod_symm_apply, map_zero, AddSubgroup.coe_zero,
      brTorsionSumToCharZMod_apply_one, localBrTorsionIncl_brTorsionLoc F n x,
      sumLocalInv_brLocalization_eq_zero]

/-- **Surjectivity onto `CharacterModule (ZMod n)`**: every character of `ZMod n` arises as the
invariant sum of a restricted local `n`-torsion Brauer family supported at a single finite place of
`F`. -/
theorem brTorsionSumToCharZMod_surjective (F : Type) [Field F] [NumberField F] (n : ℕ)
    [NeZero n] : Function.Surjective (brTorsionSumToCharZMod F n) := by
  classical
  intro χ
  let v : HeightOneSpectrum (𝓞 F) := Classical.arbitrary (HeightOneSpectrum (𝓞 F))
  let r : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
    (addCircleTorsionEquivCharZMod n).symm χ
  let b : AddSubgroup.torsionBy (Br (v.adicCompletion F)) n :=
    ⟨(invMap (v.adicCompletion F)).symm r.1,
      AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp r.2, map_zero]⟩
  let y : LocalBrTorsion F n := (DFinsupp.single v b, 0)
  refine ⟨y, ?_⟩
  have hincl : localBrTorsionIncl F n y = sumLocalInvSection F v r.1 := by
    rw [sumLocalInvSection_apply]
    apply Prod.ext
    · refine DFinsupp.ext fun w ↦ ?_
      rw [localBrTorsionIncl_fst_apply]
      by_cases hw : w = v
      · subst hw
        simp only [y, b, DFinsupp.single_eq_same]
      · simp only [y, DFinsupp.single_eq_of_ne hw, AddSubgroup.coe_zero]
    · rfl
  apply (addCircleTorsionEquivCharZMod n).symm.injective
  apply Subtype.ext
  rw [coe_addCircleTorsionEquivCharZMod_symm_apply, brTorsionSumToCharZMod_apply_one, hincl,
    sumLocalInv_sumLocalInvSection, coe_addCircleTorsionEquivCharZMod_symm_apply]

end GlobalBrauerTorsionSequence

/-! ### 3. `S`-supported `n`-torsion Brauer exact sequence and closed-form cardinality -/

section SBrauerTorsion

/-- The `S`-supported `n`-torsion Brauer subgroup `Br_S(F)[n] ≤ Br F`, consisting of global Brauer
classes killed by `n` whose local invariants vanish at all finite places outside `S`. -/
@[expose] noncomputable def sBrauerTorsion (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) : AddSubgroup (Br F) where
  carrier := {x : Br F | n • x = 0 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → finiteInvAt F v x = 0}
  zero_mem' := ⟨nsmul_zero n, fun v _ ↦ map_zero (finiteInvAt F v)⟩
  add_mem' := fun {x y} hx hy ↦
    ⟨by rw [nsmul_add, hx.1, hy.1, add_zero],
      fun v hv ↦ by rw [map_add, hx.2 v hv, hy.2 v hv, add_zero]⟩
  neg_mem' := fun {x} hx ↦
    ⟨by rw [smul_neg, hx.1, neg_zero],
      fun v hv ↦ by rw [map_neg, hx.2 v hv, neg_zero]⟩

theorem mem_sBrauerTorsion_iff {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {n : ℕ} {x : Br F} :
    x ∈ sBrauerTorsion F S n ↔
      n • x = 0 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → finiteInvAt F v x = 0 :=
  Iff.rfl

/-- Enlarging the finite set of places `S ⊆ T` enlarges `sBrauerTorsion`. -/
theorem sBrauerTorsion_mono (F : Type) [Field F] [NumberField F]
    {S T : Finset (HeightOneSpectrum (𝓞 F))} (hST : S ⊆ T) (n : ℕ) :
    sBrauerTorsion F S n ≤ sBrauerTorsion F T n :=
  fun _ hx ↦ ⟨hx.1, fun v hvT ↦ hx.2 v fun hvS ↦ hvT (hST hvS)⟩

/-- Restriction from `sBrauerTorsion F S n` to the finite product of local `n`-torsion Brauer
groups at places in `S` together with all archimedean places. -/
@[expose] noncomputable def sBrauerLoc (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    sBrauerTorsion F S n →+
      (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
        (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n) where
  toFun x :=
    (fun v ↦
        ⟨brBaseChange F (v.1.adicCompletion F) x.1,
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, x.2.1, map_zero]⟩,
      fun w ↦
        ⟨brBaseChange F w.Completion x.1,
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [← map_nsmul, x.2.1, map_zero]⟩)
  map_zero' :=
    Prod.ext
      (funext fun v ↦ Subtype.ext (map_zero (brBaseChange F (v.1.adicCompletion F))))
      (funext fun w ↦ Subtype.ext (map_zero (brBaseChange F w.Completion)))
  map_add' x y :=
    Prod.ext
      (funext fun v ↦ Subtype.ext (map_add (brBaseChange F (v.1.adicCompletion F)) x.1 y.1))
      (funext fun w ↦ Subtype.ext (map_add (brBaseChange F w.Completion) x.1 y.1))

@[simp]
theorem coe_sBrauerLoc_fst_apply (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (x : sBrauerTorsion F S n) (v : S) :
    ((sBrauerLoc F S n x).1 v : Br (v.1.adicCompletion F)) =
      brBaseChange F (v.1.adicCompletion F) x.1 :=
  rfl

@[simp]
theorem coe_sBrauerLoc_snd_apply (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (x : sBrauerTorsion F S n)
    (w : InfinitePlace F) :
    ((sBrauerLoc F S n x).2 w : Br w.Completion) = brBaseChange F w.Completion x.1 :=
  rfl

/-- The `S`-supported invariant-sum homomorphism sending a tuple of local `n`-torsion Brauer
classes over `S` and `InfinitePlace F` to the corresponding character in `CharacterModule (ZMod n)`.
-/
@[expose] noncomputable def sBrauerSum (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n) →+
        CharacterModule (ZMod n) :=
  (addCircleTorsionEquivCharZMod n).toAddMonoidHom.comp
    { toFun := fun y ↦
        ⟨∑ v : S, invMap (v.1.adicCompletion F) (y.1 v).1 +
            ∑ w : InfinitePlace F, infiniteInvMap w (y.2 w).1,
          AddSubgroup.torsionBy.nsmul_iff.mpr <| by
            rw [nsmul_add, Finset.smul_sum, Finset.smul_sum]
            have h1 : ∑ v : S, n • invMap (v.1.adicCompletion F) (y.1 v).1 = 0 := by
              apply Finset.sum_eq_zero
              intro v _
              rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (y.1 v).2, map_zero]
            have h2 : ∑ w : InfinitePlace F, n • infiniteInvMap w (y.2 w).1 = 0 := by
              apply Finset.sum_eq_zero
              intro w _
              rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (y.2 w).2, map_zero]
            rw [h1, h2, add_zero]⟩
      map_zero' := Subtype.ext <| by
        simp only [Prod.fst_zero, Pi.zero_apply, AddSubgroup.coe_zero, map_zero,
          Finset.sum_const_zero, Prod.snd_zero, add_zero]
      map_add' := fun x y ↦ Subtype.ext <| by
        change ∑ v : S, invMap (v.1.adicCompletion F) ((x.1 v).1 + (y.1 v).1) +
            ∑ w : InfinitePlace F, infiniteInvMap w ((x.2 w).1 + (y.2 w).1) =
          (∑ v : S, invMap (v.1.adicCompletion F) (x.1 v).1 +
              ∑ w : InfinitePlace F, infiniteInvMap w (x.2 w).1) +
            (∑ v : S, invMap (v.1.adicCompletion F) (y.1 v).1 +
              ∑ w : InfinitePlace F, infiniteInvMap w (y.2 w).1)
        simp_rw [map_add, Finset.sum_add_distrib]
        abel }

@[simp]
theorem sBrauerSum_apply_one (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (y : (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n)) :
    sBrauerSum F S n y 1 =
      ∑ v : S, invMap (v.1.adicCompletion F) (y.1 v).1 +
        ∑ w : InfinitePlace F, infiniteInvMap w (y.2 w).1 := by
  rw [sBrauerSum, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    addCircleTorsionEquivCharZMod_apply_one]
  rfl

private noncomputable def sLocalToGlobalLocal (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n) →+
        LocalBrTorsion F n where
  toFun y :=
    let g : ∀ v : HeightOneSpectrum (𝓞 F), AddSubgroup.torsionBy (Br (v.adicCompletion F)) n :=
      fun v ↦ if hv : v ∈ S then y.1 ⟨v, hv⟩ else 0
    (DFinsupp.ofSupportFinite g
        (S.finite_toSet.subset fun v hv ↦ by
          change g v ≠ 0 at hv
          dsimp only [g] at hv
          split_ifs at hv with hvS
          · exact Finset.mem_coe.mpr hvS
          · exact absurd rfl hv),
      y.2)
  map_zero' := by
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ ?_
      simp only [DFinsupp.ofSupportFinite_apply, Prod.fst_zero, DFinsupp.zero_apply]
      split_ifs
      · rfl
      · rfl
    · rfl
  map_add' x y := by
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ ?_
      simp only [Prod.fst_add, DFinsupp.add_apply, DFinsupp.ofSupportFinite_apply]
      split_ifs
      · rfl
      · exact (zero_add 0).symm
    · rfl

private lemma sLocalToGlobalLocal_fst_apply (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ)
    (y : (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n))
    (v : HeightOneSpectrum (𝓞 F)) :
    (sLocalToGlobalLocal F S n y).1 v =
      (if hv : v ∈ S then y.1 ⟨v, hv⟩ else 0 :
        AddSubgroup.torsionBy (Br (v.adicCompletion F)) n) := by
  let f : ∀ w : HeightOneSpectrum (𝓞 F), AddSubgroup.torsionBy (Br (w.adicCompletion F)) n :=
    fun w ↦ if hw : w ∈ S then y.1 ⟨w, hw⟩ else 0
  exact DFinsupp.ofSupportFinite_apply f _ v

private lemma sLocalToGlobalLocal_snd_apply (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ)
    (y : (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n)) :
    (sLocalToGlobalLocal F S n y).2 = y.2 :=
  rfl

private lemma sLocalToGlobalLocal_injective (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Function.Injective (sLocalToGlobalLocal F S n) := by
  intro x y hxy
  apply Prod.ext
  · funext ⟨v, hv⟩
    have h1 := congrArg (fun z : LocalBrTorsion F n ↦ z.1 v) hxy
    rw [sLocalToGlobalLocal_fst_apply, sLocalToGlobalLocal_fst_apply] at h1
    simpa only [hv, ↓reduceDIte] using h1
  · have h2 := congrArg (fun z : LocalBrTorsion F n ↦ z.2) hxy
    simpa only [sLocalToGlobalLocal_snd_apply] using h2

private lemma sLocalToGlobalLocal_sBrauerLoc (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (x : sBrauerTorsion F S n) :
    sLocalToGlobalLocal F S n (sBrauerLoc F S n x) =
      brTorsionLoc F n ⟨x.1, AddSubgroup.torsionBy.nsmul_iff.mpr x.2.1⟩ := by
  apply Prod.ext
  · refine DFinsupp.ext fun v ↦ Subtype.ext ?_
    rw [sLocalToGlobalLocal_fst_apply, coe_brTorsionLoc_fst_apply]
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceDIte, coe_sBrauerLoc_fst_apply]
    · simp only [hv, ↓reduceDIte, AddSubgroup.coe_zero]
      symm
      exact (finiteInvAt_eq_zero_iff F v x.1).mp (x.2.2 v hv)
  · funext w
    apply Subtype.ext
    rfl

private lemma brTorsionSumToCharZMod_sLocalToGlobalLocal (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n]
    (y : (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n)) :
    brTorsionSumToCharZMod F n (sLocalToGlobalLocal F S n y) = sBrauerSum F S n y := by
  apply (addCircleTorsionEquivCharZMod n).symm.injective
  apply Subtype.ext
  rw [coe_addCircleTorsionEquivCharZMod_symm_apply, coe_addCircleTorsionEquivCharZMod_symm_apply,
    brTorsionSumToCharZMod_apply_one, sBrauerSum_apply_one]
  rw [sumLocalInv_eq_sum F (localBrTorsionIncl F n (sLocalToGlobalLocal F S n y)) (S := S)]
  · congr 1
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [localBrTorsionIncl_fst_apply, sLocalToGlobalLocal_fst_apply]
    simp only [v.2, ↓reduceDIte]
  · intro v hv
    rw [localBrTorsionIncl_fst_apply, sLocalToGlobalLocal_fst_apply]
    simp only [hv, ↓reduceDIte, AddSubgroup.coe_zero]

/-- **Injectivity of `sBrauerLoc`**: an `S`-supported `n`-torsion global Brauer class is uniquely
determined by its localizations at places in `S` and at the archimedean places. -/
theorem sBrauerLoc_injective (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) :
    Function.Injective (sBrauerLoc F S n) := by
  classical
  intro x y hxy
  have hglob : brTorsionLoc F n ⟨x.1, AddSubgroup.torsionBy.nsmul_iff.mpr x.2.1⟩ =
      brTorsionLoc F n ⟨y.1, AddSubgroup.torsionBy.nsmul_iff.mpr y.2.1⟩ := by
    rw [← sLocalToGlobalLocal_sBrauerLoc, ← sLocalToGlobalLocal_sBrauerLoc, hxy]
  have hinj := brTorsionLoc_injective F n hglob
  exact Subtype.ext (congrArg (fun z : globalBrTorsion F n ↦ z.1) hinj)

/-- **Middle exactness of the `S`-supported `n`-torsion Brauer sequence**: a tuple of local
`n`-torsion Brauer classes on `S` and `InfinitePlace F` comes from `sBrauerTorsion F S n` if and
only if its character-valued invariant sum vanishes. -/
theorem exact_sBrauerLoc_sBrauerSum (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    Function.Exact (sBrauerLoc F S n) (sBrauerSum F S n) := by
  classical
  intro y
  constructor
  · intro hy
    have hy' : brTorsionSumToCharZMod F n (sLocalToGlobalLocal F S n y) = 0 := by
      rw [brTorsionSumToCharZMod_sLocalToGlobalLocal]
      exact hy
    obtain ⟨x, hx⟩ := (exact_brTorsionLoc_sum F n (sLocalToGlobalLocal F S n y)).mp hy'
    have hxS : x.1 ∈ sBrauerTorsion F S n := by
      refine ⟨AddSubgroup.torsionBy.nsmul_iff.mp x.2, fun v hv ↦ ?_⟩
      rw [finiteInvAt_eq_zero_iff, ← coe_brTorsionLoc_fst_apply F n x v, hx,
        sLocalToGlobalLocal_fst_apply]
      simp only [hv, ↓reduceDIte, AddSubgroup.coe_zero]
    refine ⟨⟨x.1, hxS⟩, ?_⟩
    apply sLocalToGlobalLocal_injective F S n
    rw [sLocalToGlobalLocal_sBrauerLoc, hx]
  · rintro ⟨x, rfl⟩
    rw [← brTorsionSumToCharZMod_sLocalToGlobalLocal, sLocalToGlobalLocal_sBrauerLoc]
    exact (exact_brTorsionLoc_sum F n _).mpr ⟨_, rfl⟩

/-- **Surjectivity of `sBrauerSum` for nonempty `S`**: whenever `S` contains at least one finite
place, `sBrauerSum F S n` is surjective onto `CharacterModule (ZMod n)`. -/
theorem sBrauerSum_surjective_of_nonempty (F : Type) [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (n : ℕ) [NeZero n] (hS : S.Nonempty) :
    Function.Surjective (sBrauerSum F S n) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  intro χ
  let r : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
    (addCircleTorsionEquivCharZMod n).symm χ
  let b : AddSubgroup.torsionBy (Br (v₀.adicCompletion F)) n :=
    ⟨(invMap (v₀.adicCompletion F)).symm r.1,
      AddSubgroup.torsionBy.nsmul_iff.mpr <| by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp r.2, map_zero]⟩
  let y : (∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n) :=
    (Pi.single ⟨v₀, hv₀⟩ b, 0)
  refine ⟨y, ?_⟩
  apply (addCircleTorsionEquivCharZMod n).symm.injective
  apply Subtype.ext
  rw [coe_addCircleTorsionEquivCharZMod_symm_apply, sBrauerSum_apply_one]
  have hfin : ∑ v : S, invMap (v.1.adicCompletion F) (y.1 v).1 = r.1 := by
    rw [Finset.sum_eq_single (⟨v₀, hv₀⟩ : S)]
    · simp only [y, b, Pi.single_eq_same, AddEquiv.apply_symm_apply]
    · intro v _ hvne
      simp only [y, Pi.single_eq_of_ne hvne, AddSubgroup.coe_zero, map_zero]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  have hinf : ∑ w : InfinitePlace F, infiniteInvMap w (y.2 w).1 = 0 := by
    simp only [y, Pi.zero_apply, AddSubgroup.coe_zero, map_zero, Finset.sum_const_zero]
  rw [hfin, hinf, add_zero, coe_addCircleTorsionEquivCharZMod_symm_apply]

private lemma natCard_sBrauerLocalTarget (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) [NeZero n] :
    Nat.card ((∀ v : S, AddSubgroup.torsionBy (Br (v.1.adicCompletion F)) n) ×
      (∀ w : InfinitePlace F, AddSubgroup.torsionBy (Br w.Completion) n)) =
      n ^ S.card * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  rw [Nat.card_prod, natCard_pi_infiniteBrTorsion F n]
  congr 1
  rw [Nat.card_pi]
  simp_rw [natCard_torsionBy_br_adicCompletion F _ n]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- **Multiplicative cardinality identity for `sBrauerTorsion`**: whenever `S` is nonempty and
`n ≠ 0`, `Nat.card (sBrauerTorsion F S n) * n = n ^ S.card * (Nat.gcd n 2) ^ nrRealPlaces F`. -/
theorem natCard_sBrauerTorsion_mul (F : Type) [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (n : ℕ) [NeZero n] (hS : S.Nonempty) :
    Nat.card (sBrauerTorsion F S n) * n =
      n ^ S.card * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  have hmul := natCard_exact_mul (sBrauerLoc_injective F S n)
    (exact_sBrauerLoc_sBrauerSum F S n) (sBrauerSum_surjective_of_nonempty F n hS)
  rw [natCard_characterModule_zmod n, natCard_sBrauerLocalTarget F S n] at hmul
  exact hmul

/-- **Exact closed-form cardinality of `sBrauerTorsion`**: whenever `S` is nonempty and `n ≠ 0`,
`Nat.card (sBrauerTorsion F S n) = n ^ (S.card - 1) * (Nat.gcd n 2) ^ nrRealPlaces F`. -/
theorem natCard_sBrauerTorsion (F : Type) [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (n : ℕ) [NeZero n] (hS : S.Nonempty) :
    Nat.card (sBrauerTorsion F S n) =
      n ^ (S.card - 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  have hpos_S : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hpos_n : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  apply Nat.mul_right_cancel hpos_n
  rw [natCard_sBrauerTorsion_mul F n hS]
  calc
    n ^ S.card * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F
        = n ^ (S.card - 1 + 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
          rw [Nat.sub_add_cancel hpos_S]
    _ = (n ^ (S.card - 1) * n) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
          rw [pow_succ]
    _ = n ^ (S.card - 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F * n := by
          ring

private lemma exists_prime_containing_of_two_le (F : Type) [Field F] [NumberField F] {n : ℕ}
    (hn : 2 ≤ n) : ∃ v : HeightOneSpectrum (𝓞 F), (n : 𝓞 F) ∈ v.asIdeal := by
  have hnot_unit : ¬ IsUnit (n : 𝓞 F) := by
    intro hu
    have hu' : IsUnit (algebraMap ℤ (𝓞 F) (n : ℤ)) := by simpa using hu
    have hnorm : IsUnit (Algebra.norm ℤ (algebraMap ℤ (𝓞 F) (n : ℤ))) :=
      hu'.map (Algebra.norm ℤ)
    rw [Algebra.norm_algebraMap, RingOfIntegers.rank] at hnorm
    have hn_int : IsUnit (n : ℤ) := (isUnit_pow_iff Module.finrank_pos.ne').mp hnorm
    rcases Int.isUnit_iff.mp hn_int with h1 | h1
    · omega
    · omega
  have hne_top : Ideal.span {(n : 𝓞 F)} ≠ ⊤ :=
    fun htop ↦ hnot_unit (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(n : 𝓞 F)}) hne_top
  have hn_mem : (n : 𝓞 F) ∈ 𝔪 := hle (Ideal.subset_span (Set.mem_singleton _))
  have h𝔪_ne_bot : 𝔪 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hn_mem
    have hn_ne : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hn_ne hn_mem
  exact ⟨⟨𝔪, h𝔪_max.isPrime, h𝔪_ne_bot⟩, hn_mem⟩

/-- **Automatic non-emptiness of finite places dividing `n ≥ 2`**: if `S` contains every finite
place `v` of `F` dividing `n` (meaning `(n : 𝓞 F) ∉ v.asIdeal` for all `v ∉ S`), then `S` is
nonempty. -/
theorem nonempty_primes_dividing_of_two_le (F : Type) [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {n : ℕ} (hn : 2 ≤ n)
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    S.Nonempty := by
  obtain ⟨v, hv⟩ := exists_prime_containing_of_two_le F hn
  have hvS : v ∈ S := by
    by_contra hnot
    exact hS v hnot hv
  exact ⟨v, hvS⟩

/-- Whenever `2 ≤ n` and `S` contains every finite place of `F` dividing `n`, `S` is automatically
nonempty and `sBrauerTorsion F S n` has cardinality
`n ^ (S.card - 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F`. -/
theorem natCard_sBrauerTorsion_of_primes_dividing (F : Type) [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {n : ℕ} (hn : 2 ≤ n)
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (sBrauerTorsion F S n) =
      n ^ (S.card - 1) * (Nat.gcd n 2) ^ InfinitePlace.nrRealPlaces F := by
  have hn0 : NeZero n := ⟨by omega⟩
  exact natCard_sBrauerTorsion F n (nonempty_primes_dividing_of_two_le F hn hS)

end SBrauerTorsion

/-! ### 4. Concrete two-place Brauer witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

private lemma half_ratAddCircle_ne_zero :
    (((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ≠ 0 := by
  rw [ne_eq, AddCircle.coe_eq_zero_iff_den_eq_one]
  norm_num

private lemma two_nsmul_half_ratAddCircle :
    2 • (((1 / 2 : ℚ) : AddCircle (1 : ℚ))) = 0 := by
  rw [two_nsmul, ← AddCircle.coe_add]
  have h1 : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num
  rw [h1]
  exact AddCircle.coe_period (1 : ℚ)

/-- Every number field `F` possesses at least two distinct finite places (constructed above the
rational primes `2` and `3`). -/
theorem exists_distinct_finitePlaces (F : Type) [Field F] [NumberField F] :
    ∃ v₀ v₁ : HeightOneSpectrum (𝓞 F), v₀ ≠ v₁ := by
  obtain ⟨v₀, hv₀⟩ := exists_prime_containing_of_two_le F (n := 2) (by omega)
  obtain ⟨v₁, hv₁⟩ := exists_prime_containing_of_two_le F (n := 3) (by omega)
  refine ⟨v₀, v₁, ?_⟩
  intro heq
  rw [← heq] at hv₁
  have hdiff : ((3 : ℕ) : 𝓞 F) - ((2 : ℕ) : 𝓞 F) ∈ v₀.asIdeal :=
    v₀.asIdeal.sub_mem hv₁ hv₀
  have hone : ((3 : ℕ) : 𝓞 F) - ((2 : ℕ) : 𝓞 F) = 1 := by norm_num
  rw [hone] at hdiff
  have htop : v₀.asIdeal = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ by
      rw [← mul_one x]
      exact v₀.asIdeal.mul_mem_left x hdiff
  exact v₀.isPrime.ne_top htop

/-- For any distinct finite places `v₀ ≠ v₁` of `F`, there exists a global Brauer class `x : Br F`
whose local invariant is `1/2` at `v₀` and `v₁`, and `0` at every other finite and infinite
place. -/
theorem exists_twoPlaceBrauer (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) :
    ∃ x : Br F,
      (∀ v : HeightOneSpectrum (𝓞 F),
        finiteInvAt F v x =
          if v ∈ ({v₀, v₁} : Finset (HeightOneSpectrum (𝓞 F))) then
            ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
          else 0) ∧
      ∀ w : InfinitePlace F, infiniteInvAt F w x = 0 := by
  let S : Finset (HeightOneSpectrum (𝓞 F)) := {v₀, v₁}
  let half : AddCircle (1 : ℚ) := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  let f : HeightOneSpectrum (𝓞 F) → AddCircle (1 : ℚ) := fun v ↦ if v ∈ S then half else 0
  have hfS : ∀ v ∉ S, f v = 0 := fun v hvS ↦ by simp only [f, hvS, ↓reduceIte]
  have hsum : ∑ v ∈ S, f v + ∑ _w : InfinitePlace F, (0 : AddCircle (1 : ℚ)) = 0 := by
    rw [Finset.sum_const_zero, add_zero, Finset.sum_pair hv]
    have hmem0 : v₀ ∈ S := Finset.mem_insert_self v₀ {v₁}
    have hmem1 : v₁ ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    simp only [f, hmem0, hmem1, ↓reduceIte, half, ← two_nsmul]
    exact two_nsmul_half_ratAddCircle
  exact exists_br_of_sum_eq_zero F S f hfS 0 (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) hsum

/-- The witness chosen from `exists_twoPlaceBrauer` belongs to
`sBrauerTorsion F {v₀, v₁} 2`. -/
theorem twoPlaceBrauer_choose_mem (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) :
    (exists_twoPlaceBrauer F v₀ v₁ hv).choose ∈ sBrauerTorsion F {v₀, v₁} 2 := by
  have hx := (exists_twoPlaceBrauer F v₀ v₁ hv).choose_spec
  refine ⟨?_, ?_⟩
  · apply brLocalization_injective F
    rw [map_nsmul, map_zero]
    apply Prod.ext
    · refine DFinsupp.ext fun v ↦ ?_
      rw [Prod.smul_fst, DFinsupp.nsmul_apply, Prod.fst_zero, DFinsupp.zero_apply,
        brLocalization_fst_apply, ← map_nsmul, ← finiteInvAt_eq_zero_iff, map_nsmul, hx.1 v]
      split_ifs
      · exact two_nsmul_half_ratAddCircle
      · exact nsmul_zero 2
    · funext w
      rw [Prod.smul_snd, Pi.smul_apply, Prod.snd_zero, Pi.zero_apply,
        brLocalization_snd_apply, ← map_nsmul, ← infiniteInvAt_eq_zero_iff, map_nsmul, hx.2 w,
        nsmul_zero]
  · intro v hvS
    rw [hx.1 v]
    simp only [hvS, ↓reduceIte]

/-- Explicit `2`-torsion global Brauer witness in `sBrauerTorsion F {v₀, v₁} 2` for distinct finite
places `v₀ ≠ v₁`, having local invariant `1/2` at `v₀` and `v₁` and `0` at all other finite and
infinite places. -/
@[expose] noncomputable def twoPlaceBrauerWitness (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) :
    sBrauerTorsion F {v₀, v₁} 2 :=
  ⟨(exists_twoPlaceBrauer F v₀ v₁ hv).choose, twoPlaceBrauer_choose_mem F v₀ v₁ hv⟩

@[simp]
theorem finiteInvAt_twoPlaceBrauerWitness_left (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) :
    finiteInvAt F v₀ (twoPlaceBrauerWitness F v₀ v₁ hv).1 =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  have hx := (exists_twoPlaceBrauer F v₀ v₁ hv).choose_spec.1 v₀
  have hmem : v₀ ∈ ({v₀, v₁} : Finset (HeightOneSpectrum (𝓞 F))) :=
    Finset.mem_insert_self v₀ {v₁}
  simpa only [twoPlaceBrauerWitness, hmem, ↓reduceIte] using hx

@[simp]
theorem finiteInvAt_twoPlaceBrauerWitness_right (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) :
    finiteInvAt F v₁ (twoPlaceBrauerWitness F v₀ v₁ hv).1 =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  have hx := (exists_twoPlaceBrauer F v₀ v₁ hv).choose_spec.1 v₁
  have hmem : v₁ ∈ ({v₀, v₁} : Finset (HeightOneSpectrum (𝓞 F))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
  simpa only [twoPlaceBrauerWitness, hmem, ↓reduceIte] using hx

@[simp]
theorem infiniteInvAt_twoPlaceBrauerWitness (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) (w : InfinitePlace F) :
    infiniteInvAt F w (twoPlaceBrauerWitness F v₀ v₁ hv).1 = 0 :=
  (exists_twoPlaceBrauer F v₀ v₁ hv).choose_spec.2 w

/-- The two-place `2`-torsion Brauer witness `twoPlaceBrauerWitness F v₀ v₁ hv` is nonzero. -/
theorem twoPlaceBrauerWitness_ne_zero (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) :
    twoPlaceBrauerWitness F v₀ v₁ hv ≠ 0 := by
  intro hzero
  have hinv := congrArg (fun z : sBrauerTorsion F {v₀, v₁} 2 ↦ finiteInvAt F v₀ z.1) hzero
  rw [finiteInvAt_twoPlaceBrauerWitness_left, AddSubgroup.coe_zero, map_zero] at hinv
  exact half_ratAddCircle_ne_zero hinv

/-- Every number field `F` has nontrivial global `2`-torsion Brauer group `Br(F)[2]`. -/
theorem nontrivial_globalBrTorsion_two (F : Type) [Field F] [NumberField F] :
    Nontrivial (globalBrTorsion F 2) := by
  classical
  obtain ⟨v₀, v₁, hv⟩ := exists_distinct_finitePlaces F
  let w := twoPlaceBrauerWitness F v₀ v₁ hv
  let z : globalBrTorsion F 2 := ⟨w.1, AddSubgroup.torsionBy.nsmul_iff.mpr w.2.1⟩
  refine ⟨z, 0, ?_⟩
  intro heq
  apply twoPlaceBrauerWitness_ne_zero F v₀ v₁ hv
  apply Subtype.ext
  exact congrArg (fun u : globalBrTorsion F 2 ↦ u.1) heq

/-- **Sharpness of the full support in Brauer reciprocity**: omitting `v₁` from `{v₀, v₁}` leaves a
nonzero partial invariant sum (`1/2 ≠ 0`) on `twoPlaceBrauerWitness F v₀ v₁ hv`. -/
theorem partial_sum_ne_zero_of_punctured (F : Type) [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v₀ v₁ : HeightOneSpectrum (𝓞 F)) (hv : v₀ ≠ v₁) :
    ∑ v ∈ ({v₀} : Finset (HeightOneSpectrum (𝓞 F))),
        finiteInvAt F v (twoPlaceBrauerWitness F v₀ v₁ hv).1 +
      ∑ w : InfinitePlace F,
        infiniteInvAt F w (twoPlaceBrauerWitness F v₀ v₁ hv).1 ≠ 0 := by
  rw [Finset.sum_singleton, finiteInvAt_twoPlaceBrauerWitness_left]
  simp_rw [infiniteInvAt_twoPlaceBrauerWitness]
  rw [Finset.sum_const_zero, add_zero]
  exact half_ratAddCircle_ne_zero

/-- **Sharpness of `S.Nonempty` for `sBrauerSum` surjectivity**: on `F = ℚ`, `S = ∅`, and `n = 3`,
the invariant-sum map `sBrauerSum ℚ ∅ 3` is not surjective onto `CharacterModule (ZMod 3)`. -/
theorem not_surjective_sBrauerSum_empty_three :
    ¬ Function.Surjective (sBrauerSum ℚ ∅ 3) := by
  intro hsurj
  have hdom_card := natCard_sBrauerLocalTarget ℚ ∅ 3
  have hgcd : Nat.gcd 3 2 = 1 := by decide
  rw [Finset.card_empty, pow_zero, one_mul, hgcd, one_pow] at hdom_card
  have hdom_fin := Nat.finite_of_card_ne_zero <| by
    rw [hdom_card]
    exact one_ne_zero
  have hle : Nat.card (CharacterModule (ZMod 3)) ≤ 1 := by
    rw [← hdom_card]
    exact Nat.card_le_card_of_surjective (sBrauerSum ℚ ∅ 3) hsurj
  rw [natCard_characterModule_zmod 3] at hle
  omega

end WitnessesAndSharpness

end PaperLib.GaloisCohomology.BrauerTorsion
