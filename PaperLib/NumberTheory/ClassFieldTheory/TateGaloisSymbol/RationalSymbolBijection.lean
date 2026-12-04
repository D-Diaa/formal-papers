/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.MilnorSymbolMod
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.GaloisSymbolMap
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.LocalGlobalBrauer
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.LocalSymbolImage
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.RationalSymbolIso
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Invariant

import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

/-!
# Dyadic-Omitted Rational $H^2$ Coordinates and Upper-Triangular Generator Diagonalization

To establish the unconditional global bijectivity of Tate's quadratic Galois symbol
$$h_{\mathbb{Q}, 2} : K_2^{\mathrm{M}}(\mathbb{Q}) / 2 K_2^{\mathrm{M}}(\mathbb{Q})
  \longrightarrow H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$$
following J. Tate (*Relations between $K_2$ and Galois cohomology*, Invent. Math. **36**, 1976,
§1--§2) and J. Milnor (*Introduction to Algebraic K-Theory*, Princeton University Press, 1971,
§11), this module constructs the canonical dyadic-omitted coordinate isomorphism on
$H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$, bridges its coordinates on pure rational Milnor symbols
with local Hilbert invariants, and proves the abstract upper-triangular generator diagonalization
criterion on $\mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2} \mathbb{Z}/2\mathbb{Z}$:

1. **Non-dyadic rational prime bijection and dyadic-omitted $H^2$ coordinates**:
   `oddRatPlaceEquiv` identifies `{v : HeightOneSpectrum (𝓞 ℚ) // v ≠ ratPrimeTwo}` with
   `RationalIso.OddPrime` via `Rat.HeightOneSpectrum.primesEquiv`, and combining
   `zmodEquivTorsionByRatAddCircle`, `ratArchimedeanH2InvariantsTwoEquiv`,
   `SymbolMap.h2TwistedMuTwoEquivBrTorsion`, `BrauerGlobal.h2MuNEquivBrTorsion`, and
   `BrauerGlobal.omittedFinitePlaceEquiv` yields `ratH2TwistedMuTwoCoordEquiv` identifying
   $H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$ with
   $\mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2} \mathbb{Z}/2\mathbb{Z}$.
2. **Odd-prime Hilbert invariant bridge on rational symbols**:
   `ratH2CoordEquiv_modSymbol_fst` and `ratH2CoordEquiv_modSymbol_snd` identify the archimedean
   and odd-prime coordinates of $h_{\mathbb{Q}, 2}(\{a, b\}_2)$ with `infiniteHilbertInvariantAt`
   and `finiteHilbertInvariantAt`, yielding tame integral unit vanishing
   `finiteHilbertInvariantAt_oddPrime_int_int_of_not_dvd`, quadratic nonresidue ramification
   `finiteHilbertInvariantAt_oddPrime_of_not_isSquare`, and the $3$-adic evaluation
   `finiteHilbertInvariantAt_oddPrime_neg_one_three`.
3. **Upper-triangular generator family and endomorphism bijectivity**:
   `ratH2CoordEquiv_neg_one_neg_one` evaluates $\{-1, -1\}_2$ to $(1, 0)$,
   `exists_oddPrime_upperTriangular_modSymbol` constructs for every odd prime $p$ a pure symbol
   $\{u_p, p\}_2$ that is strictly `<`-upper-triangular with diagonal entry $1$ on both the Milnor
   and Galois sides, and `bijective_of_upperTriangular_generators` deduces bijectivity of any
   additive endomorphism admitting such a generator system.

## Main declarations

- `PaperLib.TateGaloisSymbol.RationalBijection.oddRatPlaceEquiv`,
  `PaperLib.TateGaloisSymbol.RationalBijection.zmodEquivTorsionByRatAddCircle`,
  `PaperLib.TateGaloisSymbol.RationalBijection.ratArchimedeanH2InvariantsTwoEquiv`,
  `PaperLib.TateGaloisSymbol.RationalBijection.ratH2TwistedMuTwoCoordEquiv`.
- `PaperLib.TateGaloisSymbol.RationalBijection.ratH2CoordEquiv_modSymbol_fst`,
  `PaperLib.TateGaloisSymbol.RationalBijection.ratH2CoordEquiv_modSymbol_snd`,
  `RationalBijection.finiteHilbertInvariantAt_oddPrime_int_int_of_not_dvd`,
  `PaperLib.TateGaloisSymbol.RationalBijection.finiteHilbertInvariantAt_oddPrime_of_not_isSquare`,
  `PaperLib.TateGaloisSymbol.RationalBijection.finiteHilbertInvariantAt_oddPrime_neg_one_three`.
- `PaperLib.TateGaloisSymbol.RationalBijection.ratH2CoordEquiv_neg_one_neg_one`,
  `PaperLib.TateGaloisSymbol.RationalBijection.exists_oddPrime_upperTriangular_modSymbol`,
  `PaperLib.TateGaloisSymbol.RationalBijection.exists_nsmul_add_finset_sum_of_upperTriangular`,
  `PaperLib.TateGaloisSymbol.RationalBijection.bijective_of_upperTriangular_generators`.

## References

- J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257--274.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971).
- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979).
-/

public section

noncomputable section

open scoped DirectSum Pointwise

namespace PaperLib.TateGaloisSymbol.RationalBijection

attribute [local instance] MilnorMod.zmodModuleMilnorK2Mod
attribute [local instance] SymbolMap.subsingleton_h2_twistedMuSquare_of_isSepClosed
attribute [local instance] SymbolMap.nontrivial_h2_twistedMuSquare_real_two

open TauCeti TauCeti.ClassFieldTheory
open ContCohomology IsDedekindDomain _root_.NumberField

/-! ### 1. Non-Dyadic Rational Places and Dyadic-Omitted $H^2$ Coordinates -/

section Coordinates

/-- Canonical bijection between non-dyadic height-one primes of $\mathcal{O}_{\mathbb{Q}}$ and
`RationalIso.OddPrime` induced by `Rat.HeightOneSpectrum.primesEquiv`. -/
@[expose]
def oddRatPlaceEquiv :
    {v : HeightOneSpectrum (𝓞 ℚ) // v ≠ BrauerGlobal.ratPrimeTwo} ≃ RationalIso.OddPrime where
  toFun u :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) u.1).1,
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) u.1).2,
      fun h2 ↦ u.2 <| (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective <|
        (Subtype.ext h2).trans BrauerGlobal.primesEquiv_ratPrimeTwo.symm⟩
  invFun p :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p.1, p.2.1⟩, fun h ↦ by
      have hp2 : (⟨p.1, p.2.1⟩ : Nat.Primes) = ⟨2, Nat.prime_two⟩ :=
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p.1, p.2.1⟩).symm.trans
          ((congrArg (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)) h).trans
            BrauerGlobal.primesEquiv_ratPrimeTwo)
      exact p.2.2 (congrArg Subtype.val hp2)⟩
  left_inv u := by
    apply Subtype.ext
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply u.1
  right_inv p := by
    apply Subtype.ext
    exact congrArg (Subtype.val : Nat.Primes → ℕ)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p.1, p.2.1⟩)

/-- Underlying finite place of `oddRatPlaceEquiv.symm p`. -/
theorem oddRatPlaceEquiv_symm_apply (p : RationalIso.OddPrime) :
    (oddRatPlaceEquiv.symm p).1 =
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p.1, p.2.1⟩ :=
  rfl

/-- `Rat.HeightOneSpectrum.primesEquiv` sends `(oddRatPlaceEquiv.symm p).1` back to
`⟨p.1, p.2.1⟩`. -/
@[simp]
theorem primesEquiv_oddRatPlaceEquiv_symm (p : RationalIso.OddPrime) :
    Rat.HeightOneSpectrum.primesEquiv (oddRatPlaceEquiv.symm p).1 = ⟨p.1, p.2.1⟩ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p.1, p.2.1⟩

/-- Concrete evaluation of `oddRatPlaceEquiv` at the ternary place `BrauerGlobal.ratPrimeThree`. -/
@[simp]
theorem oddRatPlaceEquiv_ratPrimeThree :
    oddRatPlaceEquiv ⟨BrauerGlobal.ratPrimeThree, BrauerGlobal.ratPrimeTwo_ne_ratPrimeThree.symm⟩ =
      ⟨3, Nat.prime_three, by decide⟩ := by
  apply Subtype.ext
  exact congrArg (Subtype.val : Nat.Primes → ℕ) BrauerGlobal.primesEquiv_ratPrimeThree

/-- Inverse evaluation of `oddRatPlaceEquiv` on the odd prime $3$. -/
@[simp]
theorem oddRatPlaceEquiv_symm_three :
    (oddRatPlaceEquiv.symm ⟨3, Nat.prime_three, by decide⟩).1 = BrauerGlobal.ratPrimeThree :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      ⟨3, Nat.prime_three⟩).trans BrauerGlobal.primesEquiv_ratPrimeThree.symm)

/-- Canonical additive isomorphism $\mathbb{Z}/n\mathbb{Z} \simeq_+ (\mathbb{Q}/\mathbb{Z})[n]$
induced by `ZMod.toRatAddCircle n`. -/
@[expose]
def zmodEquivTorsionByRatAddCircle (n : ℕ) [NeZero n] :
    ZMod n ≃+ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n :=
  AddEquiv.ofBijective
    ((ZMod.toRatAddCircle n).codRestrict (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) fun z ↦ by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (ZMod n) n z, ZMod.natCast_self, zero_smul, map_zero])
    ⟨fun x y h ↦ ZMod.toRatAddCircle_injective n (congrArg Subtype.val h),
      fun ⟨u, hu⟩ ↦ by
        obtain ⟨a, ha⟩ :=
          ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero n
            (AddSubgroup.torsionBy.nsmul_iff.mp hu)
        exact ⟨a, Subtype.ext ha⟩⟩

/-- Coercing `zmodEquivTorsionByRatAddCircle n z` to `AddCircle (1 : ℚ)` recovers
`ZMod.toRatAddCircle n z`. -/
@[simp]
theorem coe_zmodEquivTorsionByRatAddCircle (n : ℕ) [NeZero n] (z : ZMod n) :
    ((zmodEquivTorsionByRatAddCircle n z : AddSubgroup.torsionBy (AddCircle (1 : ℚ)) n) :
      AddCircle (1 : ℚ)) = ZMod.toRatAddCircle n z :=
  rfl

/-- Zero evaluation witness for `zmodEquivTorsionByRatAddCircle`. -/
theorem zmodEquivTorsionByRatAddCircle_zero (n : ℕ) [NeZero n] :
    zmodEquivTorsionByRatAddCircle n 0 = 0 :=
  (zmodEquivTorsionByRatAddCircle n).map_zero

/-- Nonzero witness for `zmodEquivTorsionByRatAddCircle 2` on $1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem zmodEquivTorsionByRatAddCircle_two_one_ne_zero :
    zmodEquivTorsionByRatAddCircle 2 1 ≠ 0 :=
  (zmodEquivTorsionByRatAddCircle 2).map_ne_zero_iff.mpr one_ne_zero

/-- Evaluation at the unique infinite place `Rat.infinitePlace` identifies
`BrauerGlobal.archimedeanH2Invariants ℚ 2` with $\mathbb{Z}/2\mathbb{Z}$. -/
@[expose]
def ratArchimedeanH2InvariantsTwoEquiv :
    BrauerGlobal.archimedeanH2Invariants ℚ 2 ≃+ ZMod 2 :=
  (AddEquiv.ofBijective
    ({ toFun := fun g ↦
         ⟨g.1 Rat.infinitePlace, AddSubgroup.torsionBy.nsmul_iff.mpr (g.2.1 Rat.infinitePlace)⟩
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      BrauerGlobal.archimedeanH2Invariants ℚ 2 →+
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2)
    ⟨fun g₁ g₂ h ↦ Subtype.ext <| funext fun w ↦ by
        rw [Subsingleton.elim w Rat.infinitePlace]
        exact congrArg Subtype.val h,
      fun u ↦
        ⟨⟨fun _ ↦ u.1,
          ⟨fun _ ↦ AddSubgroup.torsionBy.nsmul_iff.mp u.2,
           fun _ ↦ AddSubgroup.torsionBy.nsmul_iff.mp u.2,
           fun w hw ↦ by
             rw [Subsingleton.elim w Rat.infinitePlace] at hw
             exact False.elim
               ((InfinitePlace.not_isReal_iff_isComplex.mpr hw) Rat.isReal_infinitePlace)⟩⟩,
         rfl⟩⟩).trans
    (zmodEquivTorsionByRatAddCircle 2).symm

/-- Embedding `ratArchimedeanH2InvariantsTwoEquiv g` into $\mathbb{Q}/\mathbb{Z}$ recovers
`g.1 Rat.infinitePlace`. -/
@[simp]
theorem toRatAddCircle_ratArchimedeanH2InvariantsTwoEquiv
    (g : BrauerGlobal.archimedeanH2Invariants ℚ 2) :
    ZMod.toRatAddCircle 2 (ratArchimedeanH2InvariantsTwoEquiv g) = g.1 Rat.infinitePlace := by
  change ZMod.toRatAddCircle 2
    ((zmodEquivTorsionByRatAddCircle 2).symm ⟨g.1 Rat.infinitePlace, _⟩) = _
  rw [← coe_zmodEquivTorsionByRatAddCircle, AddEquiv.apply_symm_apply]

/-- Zero evaluation witness for `ratArchimedeanH2InvariantsTwoEquiv`. -/
theorem ratArchimedeanH2InvariantsTwoEquiv_zero :
    ratArchimedeanH2InvariantsTwoEquiv 0 = 0 :=
  ratArchimedeanH2InvariantsTwoEquiv.map_zero

/-- Nonzero inverse witness for `ratArchimedeanH2InvariantsTwoEquiv` on
$1 \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem ratArchimedeanH2InvariantsTwoEquiv_symm_one_ne_zero :
    ratArchimedeanH2InvariantsTwoEquiv.symm 1 ≠ 0 :=
  ratArchimedeanH2InvariantsTwoEquiv.symm.map_ne_zero_iff.mpr one_ne_zero

/-- **Dyadic-Omitted Coordinate Isomorphism on $H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$**:
composes `SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ`, `(BrauerGlobal.h2MuNEquivBrTorsion ℚ 2).symm`,
and `BrauerGlobal.omittedFinitePlaceEquiv ℚ 2 BrauerGlobal.ratPrimeTwo` to identify
$H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$ with
$\mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2} \mathbb{Z}/2\mathbb{Z}$ via the real invariant
at `Rat.infinitePlace` and the local invariants at all odd primes $p \ge 3$. -/
@[expose]
def ratH2TwistedMuTwoCoordEquiv :
    H2 (AbsoluteGaloisGroup ℚ) (SymbolMap.TwistedMuSquare ℚ 2) ≃+
      ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2) :=
  let eDom : ({v : HeightOneSpectrum (𝓞 ℚ) // v ≠ BrauerGlobal.ratPrimeTwo} →₀
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2) ≃+
      (RationalIso.OddPrime →₀ ZMod 2) :=
    ({ toFun := Finsupp.equivMapDomain oddRatPlaceEquiv
       invFun := Finsupp.equivMapDomain oddRatPlaceEquiv.symm
       left_inv := fun f ↦ by
         ext a
         simp [Finsupp.equivMapDomain_apply]
       right_inv := fun g ↦ by
         ext b
         simp [Finsupp.equivMapDomain_apply]
       map_add' := fun f₁ f₂ ↦ by
         ext b
         simp [Finsupp.equivMapDomain_apply] } :
      ({v : HeightOneSpectrum (𝓞 ℚ) // v ≠ BrauerGlobal.ratPrimeTwo} →₀
        AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2) ≃+ _).trans
      (Finsupp.mapRange.addEquiv (zmodEquivTorsionByRatAddCircle 2).symm)
  let eOdd : ({v : HeightOneSpectrum (𝓞 ℚ) // v ≠ BrauerGlobal.ratPrimeTwo} →₀
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2) ≃+
      (Π₀ _ : RationalIso.OddPrime, ZMod 2) :=
    eDom.trans
      { toFun := fun g ↦
          let _ := Classical.decEq (ZMod 2)
          Finsupp.toDFinsupp g
        invFun := fun h ↦
          let _ := Classical.decEq (ZMod 2)
          DFinsupp.toFinsupp h
        left_inv := fun g ↦ by
          let _ := Classical.decEq (ZMod 2)
          exact Finsupp.toDFinsupp_toFinsupp g
        right_inv := fun h ↦ by
          let _ := Classical.decEq (ZMod 2)
          exact DFinsupp.toFinsupp_toDFinsupp h
        map_add' := fun _ _ ↦ DFinsupp.ext fun _ ↦ rfl }
  (((SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ (by simp)).trans
      (BrauerGlobal.h2MuNEquivBrTorsion ℚ 2).symm).trans
    (BrauerGlobal.omittedFinitePlaceEquiv ℚ 2 BrauerGlobal.ratPrimeTwo)).trans
    (AddEquiv.prodComm.trans
      (ratArchimedeanH2InvariantsTwoEquiv.prodCongr eOdd))

/-- First coordinate of `ratH2TwistedMuTwoCoordEquiv`: embedding in $\mathbb{Q}/\mathbb{Z}$
recovers `infiniteInvAt ℚ Rat.infinitePlace` on the quadratic Brauer class. -/
@[simp]
theorem toRatAddCircle_ratH2TwistedMuTwoCoordEquiv_fst
    (c : H2 (AbsoluteGaloisGroup ℚ) (SymbolMap.TwistedMuSquare ℚ 2)) :
    ZMod.toRatAddCircle 2 (ratH2TwistedMuTwoCoordEquiv c).1 =
      infiniteInvAt ℚ Rat.infinitePlace
        (SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ (by simp) c : Br ℚ) := by
  let y :=
    (BrauerGlobal.h2MuNEquivBrTorsion ℚ 2).symm
      (SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ (by simp) c)
  have h1 : (ratH2TwistedMuTwoCoordEquiv c).1 =
      ratArchimedeanH2InvariantsTwoEquiv
        (BrauerGlobal.omittedFinitePlaceEquiv ℚ 2 BrauerGlobal.ratPrimeTwo y).2 :=
    rfl
  rw [h1, toRatAddCircle_ratArchimedeanH2InvariantsTwoEquiv,
    BrauerGlobal.omittedFinitePlaceEquiv_snd_apply, BrauerGlobal.infiniteH2InvAt_apply,
    BrauerGlobal.h2MuToBr_h2MuNEquivBrTorsion_symm]

/-- Odd-prime coordinate of `ratH2TwistedMuTwoCoordEquiv`: embedding in $\mathbb{Q}/\mathbb{Z}$
recovers `finiteInvAt ℚ` at `(oddRatPlaceEquiv.symm p).1` on the quadratic Brauer class. -/
@[simp]
theorem toRatAddCircle_ratH2TwistedMuTwoCoordEquiv_snd
    (c : H2 (AbsoluteGaloisGroup ℚ) (SymbolMap.TwistedMuSquare ℚ 2))
    (p : RationalIso.OddPrime) :
    ZMod.toRatAddCircle 2 ((ratH2TwistedMuTwoCoordEquiv c).2 p) =
      finiteInvAt ℚ (oddRatPlaceEquiv.symm p).1
        (SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ (by simp) c : Br ℚ) := by
  classical
  let y :=
    (BrauerGlobal.h2MuNEquivBrTorsion ℚ 2).symm
      (SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ (by simp) c)
  let f₀ := (BrauerGlobal.omittedFinitePlaceEquiv ℚ 2 BrauerGlobal.ratPrimeTwo y).1
  have hval : (ratH2TwistedMuTwoCoordEquiv c).2 p =
      (zmodEquivTorsionByRatAddCircle 2).symm (f₀ (oddRatPlaceEquiv.symm p)) :=
    rfl
  rw [hval, ← coe_zmodEquivTorsionByRatAddCircle, AddEquiv.apply_symm_apply,
    BrauerGlobal.omittedFinitePlaceEquiv_fst_apply, BrauerGlobal.finiteH2InvAt_apply,
    BrauerGlobal.h2MuToBr_h2MuNEquivBrTorsion_symm]

/-- Zero evaluation witness for `ratH2TwistedMuTwoCoordEquiv`. -/
theorem ratH2TwistedMuTwoCoordEquiv_zero :
    ratH2TwistedMuTwoCoordEquiv 0 = 0 :=
  ratH2TwistedMuTwoCoordEquiv.map_zero

/-- Nonzero inverse witness for `ratH2TwistedMuTwoCoordEquiv` at the real-ramified basis vector
$(1, 0)$. -/
theorem ratH2TwistedMuTwoCoordEquiv_symm_inl_one_ne_zero :
    ratH2TwistedMuTwoCoordEquiv.symm (1, 0) ≠ 0 := by
  refine ratH2TwistedMuTwoCoordEquiv.symm.map_ne_zero_iff.mpr ?_
  intro h0
  exact one_ne_zero (congrArg Prod.fst h0)

end Coordinates

/-! ### 2. Odd-Prime Hilbert Invariants on Pure Rational Mod-$2$ Symbols -/

section HilbertInvariantBridge

private lemma tateGaloisSymbol_modSymbol_eq (F : Type*) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (a b : Fˣ) :
    SymbolMap.tateGaloisSymbol F n hn (MilnorMod.modSymbol F n a b) =
      SymbolMap.tateGaloisSymbolHom F n hn (milnorSymbolTwo F a b) :=
  rfl

/-- On a pure rational mod-$2$ symbol $\{a, b\}_2$, the archimedean coordinate of
`ratH2TwistedMuTwoCoordEquiv ∘ tateGaloisSymbol ℚ 2` equals
`infiniteHilbertInvariantAt ℚ Rat.infinitePlace a b`. -/
theorem ratH2CoordEquiv_modSymbol_fst
    (hn : IsUnit ((2 : ℕ) : ℚ)) (a b : ℚˣ) :
    (ratH2TwistedMuTwoCoordEquiv
      (SymbolMap.tateGaloisSymbol ℚ 2 hn (MilnorMod.modSymbol ℚ 2 a b))).1 =
      infiniteHilbertInvariantAt ℚ Rat.infinitePlace a b := by
  apply ZMod.toRatAddCircle_injective 2
  rw [toRatAddCircle_ratH2TwistedMuTwoCoordEquiv_fst, tateGaloisSymbol_modSymbol_eq,
    SymbolMap.h2TwistedMuTwoEquivBrTorsion_tateGaloisSymbolHom_symbol,
    ← infiniteInvAt_kummerBrauerClass ℚ Rat.infinitePlace a b]

/-- On a pure rational mod-$2$ symbol $\{a, b\}_2$, the odd-prime coordinate at `p : OddPrime` of
`ratH2TwistedMuTwoCoordEquiv ∘ tateGaloisSymbol ℚ 2` equals
`finiteHilbertInvariantAt ℚ (oddRatPlaceEquiv.symm p).1 a b`. -/
theorem ratH2CoordEquiv_modSymbol_snd
    (hn : IsUnit ((2 : ℕ) : ℚ)) (a b : ℚˣ) (p : RationalIso.OddPrime) :
    (ratH2TwistedMuTwoCoordEquiv
      (SymbolMap.tateGaloisSymbol ℚ 2 hn (MilnorMod.modSymbol ℚ 2 a b))).2 p =
      finiteHilbertInvariantAt ℚ (oddRatPlaceEquiv.symm p).1 a b := by
  apply ZMod.toRatAddCircle_injective 2
  rw [toRatAddCircle_ratH2TwistedMuTwoCoordEquiv_snd, tateGaloisSymbol_modSymbol_eq,
    SymbolMap.h2TwistedMuTwoEquivBrTorsion_tateGaloisSymbolHom_symbol,
    ← finiteInvAt_kummerBrauerClass ℚ (oddRatPlaceEquiv.symm p).1 a b]

/-- At any odd rational prime $q$, two integers $m, n \in \mathbb{Z}$ not divisible by $q$ are
$q$-adic units and therefore have vanishing quadratic Hilbert invariant. -/
theorem finiteHilbertInvariantAt_oddPrime_int_int_of_not_dvd (q : RationalIso.OddPrime)
    {m n : ℤ} (hm0 : (m : ℚ) ≠ 0) (hn0 : (n : ℚ) ≠ 0)
    (hqm : ¬ (q.1 : ℤ) ∣ m) (hqn : ¬ (q.1 : ℤ) ∣ n) :
    finiteHilbertInvariantAt ℚ (oddRatPlaceEquiv.symm q).1
      (Units.mk0 (m : ℚ) hm0) (Units.mk0 (n : ℚ) hn0) = 0 := by
  let _ : Fact q.1.Prime := ⟨q.2.1⟩
  let ℓ : Nat.Primes := ⟨q.1, q.2.1⟩
  rw [← hilbertSign_eq_one_iff, ← hilbertSymbol_unitAtFinitePlace_eq_hilbertSign,
    oddRatPlaceEquiv_symm_apply, hilbertSymbol_unitAtFinitePlace_rat ℓ]
  have hm_eq : Units.map (algebraMap ℚ ℚ_[q.1]).toMonoidHom (Units.mk0 (m : ℚ) hm0) =
      Units.mk0 (m : ℚ_[q.1]) (Int.cast_ne_zero.mpr fun h ↦ hqm (h ▸ dvd_zero _)) :=
    Units.ext (by simp)
  have hn_eq : Units.map (algebraMap ℚ ℚ_[q.1]).toMonoidHom (Units.mk0 (n : ℚ) hn0) =
      Units.mk0 (n : ℚ_[q.1]) (Int.cast_ne_zero.mpr fun h ↦ hqn (h ▸ dvd_zero _)) :=
    Units.ext (by simp)
  rw [hm_eq, hn_eq]
  exact Padic.hilbertSymbol_intCast_intCast_eq_one q.2.2 hqm hqn

/-- At any odd rational prime $p$, pairing an integer $a$ prime to $p$ whose residue modulo $p$ is
a quadratic nonresidue with the uniformizer $p$ yields Hilbert invariant $1$ in
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem finiteHilbertInvariantAt_oddPrime_of_not_isSquare
    (p : RationalIso.OddPrime) {a : ℕ} (ha0 : ((a : ℤ) : ℚ) ≠ 0)
    (hpa : ¬ (p.1 : ℤ) ∣ (a : ℤ)) (hnsq : ¬ IsSquare ((a : ℤ) : ZMod p.1)) :
    finiteHilbertInvariantAt ℚ (oddRatPlaceEquiv.symm p).1
      (Units.mk0 ((a : ℤ) : ℚ) ha0)
      (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.1.ne_zero)) = 1 := by
  let _ : Fact p.1.Prime := ⟨p.2.1⟩
  let ℓ : Nat.Primes := ⟨p.1, p.2.1⟩
  have haz : ((a : ℤ) : ZMod p.1) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ hpa (Int.natCast_dvd_natCast.mpr hdvd)
  have hne0 : finiteHilbertInvariantAt ℚ (oddRatPlaceEquiv.symm p).1
      (Units.mk0 ((a : ℤ) : ℚ) ha0)
      (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.1.ne_zero)) ≠ 0 := by
    rw [ne_eq, ← hilbertSign_eq_one_iff, ← hilbertSymbol_unitAtFinitePlace_eq_hilbertSign,
      oddRatPlaceEquiv_symm_apply, hilbertSymbol_unitAtFinitePlace_rat ℓ]
    have ha_eq : Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom (Units.mk0 ((a : ℤ) : ℚ) ha0) =
        Units.mk0 ((a : ℤ) : ℚ_[p.1]) (Int.cast_ne_zero.mpr fun h ↦ hpa (h ▸ dvd_zero _)) :=
      Units.ext (by simp)
    have hp_eq : Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom
        (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.1.ne_zero)) =
        Units.mk0 (p.1 : ℚ_[p.1]) (Nat.cast_ne_zero.mpr p.2.1.ne_zero) :=
      Units.ext (by simp)
    rw [ha_eq, hp_eq, ← Units.val_eq_one,
      Padic.hilbertSymbol_intCast_self_eq_legendreSym p.2.2 hpa]
    intro hleg
    exact hnsq ((legendreSym.eq_one_iff p.1 haz).mp hleg)
  rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1)
      (finiteHilbertInvariantAt ℚ (oddRatPlaceEquiv.symm p).1
        (Units.mk0 ((a : ℤ) : ℚ) ha0)
        (Units.mk0 (p.1 : ℚ) (Nat.cast_ne_zero.mpr p.2.1.ne_zero))) with h0 | h1
  · exact absurd h0 hne0
  · exact h1

/-- Concrete $3$-adic Hilbert invariant witness: $(-1, 3)_3 = 1$ in $\mathbb{Z}/2\mathbb{Z}$
because $3 \equiv 3 \pmod{4}$. -/
theorem finiteHilbertInvariantAt_oddPrime_neg_one_three :
    finiteHilbertInvariantAt ℚ BrauerGlobal.ratPrimeThree (-1 : ℚˣ)
      (Units.mk0 (3 : ℚ) (by norm_num)) = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ℓ₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hne0 : finiteHilbertInvariantAt ℚ BrauerGlobal.ratPrimeThree (-1 : ℚˣ)
      (Units.mk0 (3 : ℚ) (by norm_num)) ≠ 0 := by
    intro h0
    have hsign := (hilbertSign_eq_one_iff _).mpr h0
    have hr3 : BrauerGlobal.ratPrimeThree =
        (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ₃ :=
      (Equiv.symm_apply_eq _).mpr BrauerGlobal.primesEquiv_ratPrimeThree.symm
    rw [← hilbertSymbol_unitAtFinitePlace_eq_hilbertSign, hr3,
      hilbertSymbol_unitAtFinitePlace_rat ℓ₃] at hsign
    have hneg1 : Units.map (algebraMap ℚ ℚ_[3]).toMonoidHom (-1 : ℚˣ) = (-1 : ℚ_[3]ˣ) :=
      Units.ext (by simp)
    have hu3 : Units.map (algebraMap ℚ ℚ_[3]).toMonoidHom (Units.mk0 (3 : ℚ) (by norm_num)) =
        Units.mk0 ((3 : ℕ) : ℚ_[3]) (Nat.cast_ne_zero.mpr Nat.prime_three.ne_zero) :=
      Units.ext (by simp)
    rw [hneg1, hu3, _root_.Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 rfl]
      at hsign
    exact absurd (congrArg Units.val hsign) (by decide)
  rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1)
      (finiteHilbertInvariantAt ℚ BrauerGlobal.ratPrimeThree (-1 : ℚˣ)
        (Units.mk0 (3 : ℚ) (by norm_num))) with h0 | h1
  · exact absurd h0 hne0
  · exact h1

end HilbertInvariantBridge

/-! ### 3. Upper-Triangular Generator Family and Endomorphism Bijectivity -/

section UpperTriangularBijectivity

/-- Under `ratH2TwistedMuTwoCoordEquiv`, the global Galois symbol $h_{\mathbb{Q}, 2}(\{-1, -1\}_2)$
maps to the pure archimedean basis vector $(1, 0)$ (unramified at every odd prime). -/
theorem ratH2CoordEquiv_neg_one_neg_one
    (hn : IsUnit ((2 : ℕ) : ℚ)) :
    ratH2TwistedMuTwoCoordEquiv
      (SymbolMap.tateGaloisSymbol ℚ 2 hn (MilnorMod.modSymbol ℚ 2 (-1) (-1))) = (1, 0) := by
  refine Prod.ext ?_ (DFinsupp.ext fun q ↦ ?_)
  · rw [ratH2CoordEquiv_modSymbol_fst,
      infiniteHilbertInvariantAt_eq_ite_of_isReal ℚ Rat.isReal_infinitePlace]
    simp
  · rw [ratH2CoordEquiv_modSymbol_snd, DFinsupp.zero_apply]
    have hq1 : ¬ (q.1 : ℤ) ∣ (-1 : ℤ) := fun hdvd ↦
      q.2.1.one_lt.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd)))
    have hu : (-1 : ℚˣ) = Units.mk0 ((-1 : ℤ) : ℚ) (by norm_num) := Units.ext (by norm_num)
    rw [hu]
    exact finiteHilbertInvariantAt_oddPrime_int_int_of_not_dvd q (by norm_num) (by norm_num)
      hq1 hq1

/-- **Simultaneous Upper-Triangular Odd-Prime Generator Existence**: for every odd prime $p$,
selecting a minimal positive quadratic nonresidue $1 \le u_p < p$ produces a rational mod-$2$
symbol $e_p = \{u_p, p\}_2 \in K_2^{\mathrm{M}}(\mathbb{Q}) / 2$ with archimedean coordinate $0$,
whose $p$-coordinate is $1$, and whose $q$-coordinate vanishes for every odd prime $q > p$ on
*both* `RationalIso.ratMilnorK2ModTwoEquiv` and `ratH2TwistedMuTwoCoordEquiv ∘ tateGaloisSymbol`. -/
theorem exists_oddPrime_upperTriangular_modSymbol (hn : IsUnit ((2 : ℕ) : ℚ))
    (p : RationalIso.OddPrime) :
    ∃ e : MilnorMod.MilnorK2Mod ℚ 2,
      (RationalIso.ratMilnorK2ModTwoEquiv e).1 = 0 ∧
      (RationalIso.ratMilnorK2ModTwoEquiv e).2 p = 1 ∧
      (∀ q : RationalIso.OddPrime, p.1 < q.1 →
        (RationalIso.ratMilnorK2ModTwoEquiv e).2 q = 0) ∧
      (ratH2TwistedMuTwoCoordEquiv (SymbolMap.tateGaloisSymbol ℚ 2 hn e)).1 = 0 ∧
      (ratH2TwistedMuTwoCoordEquiv (SymbolMap.tateGaloisSymbol ℚ 2 hn e)).2 p = 1 ∧
      ∀ q : RationalIso.OddPrime, p.1 < q.1 →
        (ratH2TwistedMuTwoCoordEquiv (SymbolMap.tateGaloisSymbol ℚ 2 hn e)).2 q = 0 := by
  let _ : Fact p.1.Prime := ⟨p.2.1⟩
  have hchar : ringChar (ZMod p.1) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact p.2.2
  obtain ⟨u₀, hu₀_nsq⟩ := FiniteField.exists_nonsquare hchar
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀_nsq (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  let a : ℕ := u₀.val
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ hu₀_ne ((ZMod.val_eq_zero u₀).mp h0)
  have ha_lt : a < p.1 := ZMod.val_lt u₀
  have ha_cast : ((a : ℤ) : ZMod p.1) = u₀ := by simp [a]
  have ha0 : ((a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have hp0 : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.1.ne_zero
  have hpa : ¬ (p.1 : ℤ) ∣ (a : ℤ) := fun hdvd ↦
    not_le_of_gt ha_lt (Nat.le_of_dvd ha_pos (Int.natCast_dvd_natCast.mp hdvd))
  let ua : ℚˣ := Units.mk0 ((a : ℤ) : ℚ) ha0
  let up : ℚˣ := Units.mk0 (p.1 : ℚ) hp0
  refine ⟨MilnorMod.modSymbol ℚ 2 ua up, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change RationalIso.ratArchimedeanSignHom (milnorSymbolTwo ℚ ua up) = 0
    rw [RationalIso.ratArchimedeanSignHom_milnorSymbolTwo]
    have hapos : ¬ ((ua : ℚ) < 0) := by
      rw [not_lt, Units.val_mk0]
      positivity
    simp [hapos]
  · change RationalIso.oddPrimeModTwoHom p
      (RationalIso.ratOddPrimeTameHom p (milnorSymbolTwo ℚ ua up)) = 1
    have haz : ((a : ℤ) : ZMod p.1) ≠ 0 := ha_cast ▸ hu₀_ne
    rw [RationalIso.ratOddPrimeTameHom_def,
      RationalIso.ratModPrimeTameHom_int_prime p.1 ha0 haz,
      RationalIso.oddPrimeModTwoHom_ofMul_eq_one_iff]
    rintro ⟨w, hw⟩
    exact hu₀_nsq ⟨(w : ZMod p.1), ha_cast ▸ congrArg Units.val hw⟩
  · intro q hgt
    let _ : Fact q.1.Prime := ⟨q.2.1⟩
    have hqa : ¬ (q.1 : ℤ) ∣ (a : ℤ) := fun hdvd ↦
      not_le_of_gt (ha_lt.trans hgt)
        (Nat.le_of_dvd ha_pos (Int.natCast_dvd_natCast.mp hdvd))
    have hqp : ¬ (q.1 : ℤ) ∣ (p.1 : ℤ) := fun hdvd ↦
      not_le_of_gt hgt (Nat.le_of_dvd p.2.1.pos (Int.natCast_dvd_natCast.mp hdvd))
    change RationalIso.oddPrimeModTwoHom q
      (RationalIso.ratOddPrimeTameHom q (milnorSymbolTwo ℚ ua up)) = 0
    have hup' : up = Units.mk0 ((p.1 : ℤ) : ℚ) (by exact_mod_cast p.2.1.ne_zero) :=
      Units.ext (by simp [up])
    rw [hup', RationalIso.ratOddPrimeTameHom_def,
      RationalIso.ratModPrimeTameHom_int_int_of_not_dvd q.1 ha0 _ hqa hqp, map_zero]
  · rw [ratH2CoordEquiv_modSymbol_fst,
      infiniteHilbertInvariantAt_eq_ite_of_isReal ℚ Rat.isReal_infinitePlace]
    have hapos : ¬ (InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace (ua : ℚ) < 0) := by
      rw [not_lt]
      have hval : InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace (ua : ℚ) =
          (a : ℝ) := by
        simp [ua]
      rw [hval]
      positivity
    rw [ite_eq_right_iff]
    exact fun h ↦ absurd h.1 hapos
  · rw [ratH2CoordEquiv_modSymbol_snd]
    exact finiteHilbertInvariantAt_oddPrime_of_not_isSquare p ha0 hpa
      (ha_cast.symm ▸ hu₀_nsq)
  · intro q hgt
    have hqa : ¬ (q.1 : ℤ) ∣ (a : ℤ) := fun hdvd ↦
      not_le_of_gt (ha_lt.trans hgt)
        (Nat.le_of_dvd ha_pos (Int.natCast_dvd_natCast.mp hdvd))
    have hqp : ¬ (q.1 : ℤ) ∣ (p.1 : ℤ) := fun hdvd ↦
      not_le_of_gt hgt (Nat.le_of_dvd p.2.1.pos (Int.natCast_dvd_natCast.mp hdvd))
    rw [ratH2CoordEquiv_modSymbol_snd]
    have hup' : up = Units.mk0 ((p.1 : ℤ) : ℚ) (by exact_mod_cast p.2.1.ne_zero) :=
      Units.ext (by simp [up])
    rw [hup']
    exact finiteHilbertInvariantAt_oddPrime_int_int_of_not_dvd q ha0 _ hqa hqp

private lemma dfinsupp_finset_sum_apply {ι : Type*} (S : Finset ι)
    (g : ι → Π₀ _ : RationalIso.OddPrime, ZMod 2) (q : RationalIso.OddPrime) :
    (∑ i ∈ S, g i) q = ∑ i ∈ S, g i q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, DFinsupp.add_apply, ih, Finset.sum_insert ha]

/-- Every vector in $\mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2} \mathbb{Z}/2\mathbb{Z}$
decomposes as an $\mathbb{N}$-multiple of $(1, 0)$ plus a subset sum over a finite set of odd
primes of any strict `<`-upper-triangular family with diagonal entry $1$. -/
theorem exists_nsmul_add_finset_sum_of_upperTriangular
    (v : RationalIso.OddPrime → ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2))
    (hv1 : ∀ p, (v p).1 = 0)
    (hvp : ∀ p, (v p).2 p = 1)
    (hv_gt : ∀ p q, p.1 < q.1 → (v p).2 q = 0)
    (w : ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2)) :
    ∃ (c : ℕ) (T : Finset RationalIso.OddPrime),
      c < 2 ∧
      w = c • ((1 : ZMod 2), (0 : Π₀ _ : RationalIso.OddPrime, ZMod 2)) + ∑ p ∈ T, v p := by
  classical
  have haux : ∀ (B : ℕ) (f : Π₀ _ : RationalIso.OddPrime, ZMod 2),
      (∀ q : RationalIso.OddPrime, f q ≠ 0 → q.1 < B) →
      ∃ T : Finset RationalIso.OddPrime,
        (∀ p ∈ T, p.1 < B) ∧ ((0 : ZMod 2), f) = ∑ p ∈ T, v p := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro f hsupp
      by_cases hf0 : f = 0
      · subst hf0
        exact ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), rfl⟩
      · have hne : f.support.Nonempty := by
          have hex : ∃ q, f q ≠ 0 := by
            by_contra hnot
            push Not at hnot
            exact hf0 (DFinsupp.ext hnot)
          obtain ⟨q₀, hq₀⟩ := hex
          exact ⟨q₀, DFinsupp.mem_support_iff.mpr hq₀⟩
        obtain ⟨p, hp_mem, hp_max⟩ := f.support.exists_max_image (fun q ↦ q.1) hne
        have hfp_ne : f p ≠ 0 := DFinsupp.mem_support_iff.mp hp_mem
        have hp_lt_B : p.1 < B := hsupp p hfp_ne
        have hfp1 : f p = 1 := by
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f p) with h0 | h1
          · exact absurd h0 hfp_ne
          · exact h1
        let f' : Π₀ _ : RationalIso.OddPrime, ZMod 2 := f - (v p).2
        have hf'_supp : ∀ q : RationalIso.OddPrime, f' q ≠ 0 → q.1 < p.1 := by
          intro q hq_ne
          rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
          · exact hlt
          · exfalso
            have hqp : q = p := Subtype.ext heq
            subst hqp
            apply hq_ne
            change f q - (v q).2 q = 0
            rw [hfp1, hvp q, sub_self]
          · exfalso
            apply hq_ne
            have hfq0 : f q = 0 := by
              by_contra hfq
              exact not_le_of_gt hgt (hp_max q (DFinsupp.mem_support_iff.mpr hfq))
            change f q - (v p).2 q = 0
            rw [hfq0, hv_gt p q hgt, sub_zero]
        obtain ⟨T', hT'_lt, hT'_sum⟩ := ih p.1 hp_lt_B f' hf'_supp
        have hp_notMem : p ∉ T' := fun hpT' ↦ lt_irrefl p.1 (hT'_lt p hpT')
        refine ⟨insert p T', fun q hq ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hq with rfl | hqT'
          · exact hp_lt_B
          · exact (hT'_lt q hqT').trans hp_lt_B
        · rw [Finset.sum_insert hp_notMem, ← hT'_sum]
          refine Prod.ext (by rw [Prod.fst_add, hv1 p, add_zero]) (DFinsupp.ext fun q ↦ ?_)
          change f q = (v p).2 q + (f q - (v p).2 q)
          abel
  let B : ℕ := (w.2.support.sup fun q ↦ q.1) + 1
  have hw_supp : ∀ q : RationalIso.OddPrime, w.2 q ≠ 0 → q.1 < B := fun q hq ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := fun r : RationalIso.OddPrime ↦ r.1)
      (DFinsupp.mem_support_iff.mpr hq))
  obtain ⟨T, -, hT⟩ := haux B w.2 hw_supp
  refine ⟨w.1.val, T, ZMod.val_lt w.1, ?_⟩
  rw [← hT]
  refine Prod.ext ?_ ?_
  · change w.1 = w.1.val • (1 : ZMod 2) + 0
    rw [nsmul_one, ZMod.natCast_zmod_val, add_zero]
  · change w.2 = w.1.val • (0 : Π₀ _ : RationalIso.OddPrime, ZMod 2) + w.2
    rw [smul_zero, zero_add]

/-- **Upper-Triangular Generator Diagonalization Criterion**: an additive endomorphism $\Psi$ of
$\mathbb{Z}/2\mathbb{Z} \times \bigoplus_{p \neq 2} \mathbb{Z}/2\mathbb{Z}$ sending $(1, 0)$ to
$(1, 0)$ and carrying a strict `<`-upper-triangular odd-prime generator family to a strict
`<`-upper-triangular odd-prime generator family is bijective. -/
theorem bijective_of_upperTriangular_generators
    (Ψ : ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2) →+
      ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2))
    (hΨ_inf : Ψ ((1 : ZMod 2), (0 : Π₀ _ : RationalIso.OddPrime, ZMod 2)) = (1, 0))
    (xGen : RationalIso.OddPrime → ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2))
    (hx1 : ∀ p, (xGen p).1 = 0)
    (hxp : ∀ p, (xGen p).2 p = 1)
    (hx_gt : ∀ p q, p.1 < q.1 → (xGen p).2 q = 0)
    (hy1 : ∀ p, (Ψ (xGen p)).1 = 0)
    (hyp : ∀ p, (Ψ (xGen p)).2 p = 1)
    (hy_gt : ∀ p q, p.1 < q.1 → (Ψ (xGen p)).2 q = 0) :
    Function.Bijective Ψ := by
  classical
  refine ⟨(injective_iff_map_eq_zero Ψ).mpr fun w hw0 ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨c, T, hc_lt, rfl⟩ :=
      exists_nsmul_add_finset_sum_of_upperTriangular xGen hx1 hxp hx_gt w
    by_cases hT : T.Nonempty
    · exfalso
      obtain ⟨p_max, hp_mem, hp_max⟩ := T.exists_max_image (fun p ↦ p.1) hT
      have hcoord := congrArg (fun u ↦ u.2 p_max) hw0
      rw [map_add, map_nsmul, hΨ_inf, map_sum] at hcoord
      change (c • ((1 : ZMod 2), (0 : Π₀ _ : RationalIso.OddPrime, ZMod 2)) +
        ∑ x ∈ T, Ψ (xGen x)).2 p_max = 0 at hcoord
      have hsnd_sum :
          (∑ x ∈ T, Ψ (xGen x)).2 = ∑ x ∈ T, (Ψ (xGen x)).2 := by
        let sndHom : ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2) →+
            (Π₀ _ : RationalIso.OddPrime, ZMod 2) :=
          { toFun := Prod.snd
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        exact map_sum sndHom (fun x ↦ Ψ (xGen x)) T
      rw [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, hsnd_sum,
        dfinsupp_finset_sum_apply, Finset.sum_eq_single p_max] at hcoord
      · rw [hyp p_max] at hcoord
        exact one_ne_zero hcoord
      · intro p hpT hp_ne
        exact hy_gt p p_max
          (lt_of_le_of_ne (hp_max p hpT) fun heq ↦ hp_ne (Subtype.ext heq))
      · intro hnot
        exact False.elim (hnot hp_mem)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, add_zero] at hw0 ⊢
      rw [map_nsmul, hΨ_inf] at hw0
      have hc_fst : c • (1 : ZMod 2) = 0 := congrArg Prod.fst hw0
      interval_cases c
      · exact zero_smul ℕ _
      · rw [one_smul] at hc_fst
        exact absurd hc_fst one_ne_zero
  · obtain ⟨c, T, -, rfl⟩ :=
      exists_nsmul_add_finset_sum_of_upperTriangular (fun p ↦ Ψ (xGen p)) hy1 hyp hy_gt z
    refine ⟨c • (1, 0) + ∑ p ∈ T, xGen p, ?_⟩
    rw [map_add, map_nsmul, hΨ_inf, map_sum]

end UpperTriangularBijectivity

/-! ### 4. Archimedean Ring-Isomorphism Bijectivity of Tate's Galois Symbol -/

section ArchimedeanBijectivity

/-- Over any field $F$ ring-isomorphic to $\mathbb{R}$, Tate's quadratic Galois symbol
$h_{F, 2} : K_2^{\mathrm{M}}(F) / 2 \to H^2(G_F, \mu_2^{\otimes 2})$ is bijective. -/
theorem tateGaloisSymbol_bijective_of_ringEquiv_real {F : Type} [Field F] (e : F ≃+* ℝ)
    (hn : IsUnit ((2 : ℕ) : F)) :
    Function.Bijective (SymbolMap.tateGaloisSymbol F 2 hn) := by
  have hchar : ringChar F ≠ 2 := fun h ↦
    hn.ne_zero ((ringChar.spec F 2).mpr (h ▸ dvd_rfl))
  let domEquiv : MilnorMod.MilnorK2Mod F 2 ≃+ ZMod 2 :=
    (MilnorMod.milnorK2ModEquiv e 2).trans (LocalImage.realClosedHilbertModEquiv ℝ)
  have hbr2 : ∀ b : Br F, b ∈ AddSubgroup.torsionBy (Br F) ((2 : ℕ) : ℤ) := by
    intro b
    rw [AddSubgroup.torsionBy.nsmul_iff]
    apply (brCongr e).injective
    apply realInvEquiv.injective
    rw [map_nsmul, map_nsmul, (brCongr e).map_zero, realInvEquiv.map_zero,
      ← Nat.cast_smul_eq_nsmul (ZMod 2) 2, ZMod.natCast_self, zero_smul]
  let brTorsEquiv : AddSubgroup.torsionBy (Br F) ((2 : ℕ) : ℤ) ≃+ ZMod 2 :=
    AddEquiv.ofBijective
      (realInvEquiv.toAddMonoidHom.comp
        ((brCongr e).toAddMonoidHom.comp (AddSubgroup.torsionBy (Br F) ((2 : ℕ) : ℤ)).subtype))
      ⟨realInvEquiv.injective.comp ((brCongr e).injective.comp Subtype.val_injective),
        fun z ↦ ⟨⟨(brCongr e).symm (realInvEquiv.symm z), hbr2 _⟩, by
          change realInvEquiv (brCongr e ((brCongr e).symm (realInvEquiv.symm z))) = z
          rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]⟩⟩
  let codEquiv : H2 (AbsoluteGaloisGroup F) (SymbolMap.TwistedMuSquare F 2) ≃+ ZMod 2 :=
    (SymbolMap.h2TwistedMuTwoEquivBrTorsion F hchar).trans brTorsEquiv
  let φ : ZMod 2 →+ ZMod 2 :=
    codEquiv.toAddMonoidHom.comp
      ((SymbolMap.tateGaloisSymbol F 2 hn).comp domEquiv.symm.toAddMonoidHom)
  have hne : SymbolMap.tateGaloisSymbol F 2 hn (MilnorMod.modSymbol F 2 (-1) (-1)) ≠ 0 := by
    change SymbolMap.tateGaloisSymbolHom F 2 hn (milnorSymbolTwo F (-1) (-1)) ≠ 0
    intro h0
    have hp :=
      (SymbolMap.tateGaloisSymbolHom_symbol_eq_zero_iff_of_ringEquiv_real e hn (-1) (-1)).mp h0
    simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hp
    norm_num at hp
  have hdom1 : domEquiv (MilnorMod.modSymbol F 2 (-1) (-1)) = 1 := by
    change LocalImage.realClosedHilbertModEquiv ℝ
      (MilnorMod.milnorK2ModEquiv e 2 (MilnorMod.modSymbol F 2 (-1) (-1))) = 1
    rw [MilnorMod.milnorK2ModEquiv_modSymbol]
    have hneg1 : Units.map e.toRingHom.toMonoidHom (-1 : Fˣ) = (-1 : ℝˣ) := Units.ext (by simp)
    have hmk : MilnorMod.modSymbol ℝ 2 (-1) (-1) =
        LocalImage.quotMilnorKTwoMk ℝ 2 (milnorSymbolTwo ℝ (-1) (-1)) :=
      rfl
    rw [hneg1, LocalImage.realClosedHilbertModEquiv_apply, hmk]
    exact LocalImage.realClosedHilbertModHom_neg_one_symbol ℝ
  have hφ1 : φ 1 = 1 := by
    have hφ_ne : φ 1 ≠ 0 := by
      rw [← hdom1]
      change codEquiv (SymbolMap.tateGaloisSymbol F 2 hn
        (domEquiv.symm (domEquiv (MilnorMod.modSymbol F 2 (-1) (-1))))) ≠ 0
      rw [AddEquiv.symm_apply_apply]
      exact codEquiv.map_ne_zero_iff.mpr hne
    rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) (φ 1) with h0 | h1
    · exact absurd h0 hφ_ne
    · exact h1
  have hφ_id : ∀ z : ZMod 2, φ z = z := by
    intro z
    rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) z with rfl | rfl
    · exact map_zero φ
    · exact hφ1
  have hφ_bij : Function.Bijective φ :=
    ⟨fun a b h ↦ by rwa [hφ_id a, hφ_id b] at h, fun z ↦ ⟨z, hφ_id z⟩⟩
  have h_eq : (SymbolMap.tateGaloisSymbol F 2 hn : _ → _) =
      codEquiv.symm ∘ φ ∘ domEquiv := by
    funext x
    change _ = codEquiv.symm (codEquiv (SymbolMap.tateGaloisSymbol F 2 hn
      (domEquiv.symm (domEquiv x))))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rw [h_eq]
  exact codEquiv.symm.bijective.comp (hφ_bij.comp domEquiv.bijective)

/-- Over any field $F$ ring-isomorphic to $\mathbb{C}$ and any $n \ge 1$ with a primitive $n$-th
root of unity $\zeta \in F$, `SymbolMap.tateGaloisSymbol F n hn` is bijective between subsingleton
groups. -/
theorem tateGaloisSymbol_bijective_of_ringEquiv_complex {F : Type} [Field F] (e : F ≃+* ℂ)
    {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : F)) :
    Function.Bijective (SymbolMap.tateGaloisSymbol F n hn) := by
  have _ : Subsingleton (MilnorMod.MilnorK2Mod ℂ n) :=
    LocalImage.subsingleton_quotSMulTop_milnorK2_of_isAlgClosed ℂ (NeZero.ne n)
  have _ : Subsingleton (MilnorMod.MilnorK2Mod F n) :=
    (MilnorMod.milnorK2ModEquiv e n).toEquiv.subsingleton_congr.mpr inferInstance
  have _ : Subsingleton (Br F) :=
    (brCongr e).toEquiv.subsingleton_congr.mpr inferInstance
  have _ : Subsingleton (AddSubgroup.torsionBy (Br F) (n : ℤ)) :=
    Subtype.val_injective.subsingleton
  have _ : Subsingleton (H2 (AbsoluteGaloisGroup F) (SymbolMap.TwistedMuSquare F n)) :=
    (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ).toEquiv.subsingleton_congr.mpr inferInstance
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

end ArchimedeanBijectivity

end PaperLib.TateGaloisSymbol.RationalBijection
