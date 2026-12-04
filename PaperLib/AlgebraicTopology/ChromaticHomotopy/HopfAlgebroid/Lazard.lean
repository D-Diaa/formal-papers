/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.HopfAlgebroid.Basic
public import TauCeti.RingTheory.FormalGroup.CoordinateChange.HopfAlgebroid

import Mathlib.Algebra.MvPolynomial.Monad
import PaperLib.RingTheory.FormalGroup.Landweber

/-!
# The Lazard Hopf Algebroid, Invariant Height Ideals, and Additive Translation

The canonical Lazard commutative Hopf algebroid `(L, L[b₁, b₂, …], L[b₁, b₂, …][b₁', b₂', …])`,
invariance and primality of the Landweber height ideals
`TauCeti.LazardRing.formalGroup.heightIdeal p n`, chromatic quotient Hopf algebroids, and a
non-invariant ideal example on the additive translation Hopf algebroid
`(ℤ[t], ℤ[t, s], ℤ[t, s, s'])`, all proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.LazardRing.commHopfAlgebroid`: the canonical Lazard commutative Hopf algebroid
  classifying one-dimensional commutative formal group laws and their strict coordinate changes.
* `PaperLib.LazardRing.quotientCommHopfAlgebroid`: the chromatic quotient Hopf algebroid along the
  invariant Landweber height ideal `TauCeti.LazardRing.formalGroup.heightIdeal p n`.
* `PaperLib.CommHopfAlgebroid.translation`: the additive translation Hopf algebroid
  `(ℤ[t], ℤ[t, s], ℤ[t, s, s'])` corepresenting the action groupoid of `(𝔾ₐ, +)`.

## Main results

* `PaperLib.LazardRing.commHopfAlgebroid_leftUnit`,
  `PaperLib.LazardRing.commHopfAlgebroid_rightUnit`,
  `PaperLib.LazardRing.commHopfAlgebroid_counit`,
  `PaperLib.LazardRing.commHopfAlgebroid_conjugation`,
  `PaperLib.LazardRing.commHopfAlgebroid_inl`,
  `PaperLib.LazardRing.commHopfAlgebroid_inr`,
  `PaperLib.LazardRing.commHopfAlgebroid_coproduct`: structure-map projections of the Lazard
  Hopf algebroid.
* `PaperLib.LazardRing.isInvariantIdeal_heightIdeal`,
  `PaperLib.LazardRing.isPrime_and_isInvariantIdeal_heightIdeal`: invariance, primality, and
  properness of the universal Landweber height ideals `I_n(p)` in the Lazard Hopf algebroid.
* `PaperLib.LazardRing.quotientCommHopfAlgebroid_def`,
  `PaperLib.LazardRing.quotientCommHopfAlgebroid_leftUnit_mk`: characterization and left-unit
  evaluation of the chromatic quotient Hopf algebroids.
* `PaperLib.CommHopfAlgebroid.translation_leftUnit_X`,
  `PaperLib.CommHopfAlgebroid.translation_rightUnit_X`,
  `PaperLib.CommHopfAlgebroid.translation_counit_X_zero`,
  `PaperLib.CommHopfAlgebroid.translation_counit_X_one`,
  `PaperLib.CommHopfAlgebroid.translation_conjugation_X_zero`,
  `PaperLib.CommHopfAlgebroid.translation_conjugation_X_one`,
  `PaperLib.CommHopfAlgebroid.translation_inl_X_zero`,
  `PaperLib.CommHopfAlgebroid.translation_inl_X_one`,
  `PaperLib.CommHopfAlgebroid.translation_inr_X_zero`,
  `PaperLib.CommHopfAlgebroid.translation_inr_X_one`,
  `PaperLib.CommHopfAlgebroid.translation_coproduct_X_zero`,
  `PaperLib.CommHopfAlgebroid.translation_coproduct_X_one`,
  `PaperLib.CommHopfAlgebroid.not_isInvariantIdeal_translation_span_X`: generator formulas and
  non-invariance of `(t)` on the additive translation Hopf algebroid.

## References

* M. Lazard, *Sur les groupes de Lie formels à un paramètre*, Bull. Soc. Math. France 83 (1955),
  251–274, doi:10.24033/bsmf.1462.
* D. Quillen, *On the formal group laws of unoriented and complex cobordism theory*, Bull. Amer.
  Math. Soc. 75 (1969), 1293–1298, doi:10.1090/S0002-9904-1969-12401-8.
* J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974.
* P. S. Landweber, *Invariant regular ideals in Brown–Peterson homology*, Duke Math. J. 42 (1975),
  499–505, doi:10.1215/S0012-7094-75-04247-7.
* P. S. Landweber, *Homological properties of comodules over `MU_*(MU)` and `BP_*(BP)`*,
  Amer. J. Math. 98 (1976), 591–610, doi:10.2307/2373808.
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea
  Publishing 347, American Mathematical Society, 2003 (1st ed. 1986), doi:10.1090/chel/347.
-/

public section

namespace PaperLib.LazardRing

open TauCeti.LazardRing

private abbrev ComposablePair (R : Type*) [CommRing R] :=
  {p : (MvPolynomial ℕ+ TauCeti.LazardRing →+* R) ×
      (MvPolynomial ℕ+ TauCeti.LazardRing →+* R) //
    p.1.comp rightUnit = p.2.comp MvPolynomial.C}

private lemma lazard_tensorLift_eq {R : Type*} [CommRing R]
    {h : MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing) →+* R}
    (p : ComposablePair R)
    (hl : h.comp MvPolynomial.C = p.1.1) (hr : h.comp (MvPolynomial.map rightUnit) = p.1.2) :
    h = tensorLift p :=
  tensor_ringHom_ext (hl.trans (tensorLift_comp_C p).symm)
    (hr.trans (tensorLift_comp_map_rightUnit p).symm)

private lemma lazard_coassoc_aux {R : Type*} [CommRing R]
    (γ₁ γ₂ γ₃ : MvPolynomial ℕ+ TauCeti.LazardRing →+* R)
    (h₁₂ h₂₃ h₁₂_₃ h₁_₂₃ : MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing) →+* R)
    (h1l : h₁₂.comp MvPolynomial.C = γ₁) (h1r : h₁₂.comp (MvPolynomial.map rightUnit) = γ₂)
    (h2l : h₂₃.comp MvPolynomial.C = γ₂) (h2r : h₂₃.comp (MvPolynomial.map rightUnit) = γ₃)
    (h3l : h₁₂_₃.comp MvPolynomial.C = h₁₂.comp coproduct)
    (h3r : h₁₂_₃.comp (MvPolynomial.map rightUnit) = γ₃)
    (h4l : h₁_₂₃.comp MvPolynomial.C = γ₁)
    (h4r : h₁_₂₃.comp (MvPolynomial.map rightUnit) = h₂₃.comp coproduct) :
    h₁₂_₃.comp coproduct = h₁_₂₃.comp coproduct := by
  -- Step 1: Identify `h₁₂` and `h₂₃` with the universal tensor lifts and form `k123`.
  have hc₁₂ : γ₁.comp rightUnit = γ₂.comp MvPolynomial.C := by
    rw [← h1l, ← h1r, RingHom.comp_assoc, RingHom.comp_assoc, MvPolynomial.map_comp_C]
  have hc₂₃ : γ₂.comp rightUnit = γ₃.comp MvPolynomial.C := by
    rw [← h2l, ← h2r, RingHom.comp_assoc, RingHom.comp_assoc, MvPolynomial.map_comp_C]
  let p₁₂ : ComposablePair R := ⟨(γ₁, γ₂), hc₁₂⟩
  let p₂₃ : ComposablePair R := ⟨(γ₂, γ₃), hc₂₃⟩
  let k12 : MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing) →+* R := tensorLift p₁₂
  let k123 : MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing)) →+* R :=
    MvPolynomial.eval₂Hom k12 (γ₃ ∘ MvPolynomial.X)
  have hk12 : h₁₂ = k12 := lazard_tensorLift_eq p₁₂ h1l h1r
  have hk23 : h₂₃ = tensorLift p₂₃ := lazard_tensorLift_eq p₂₃ h2l h2r
  have hk123_C : k123.comp MvPolynomial.C = k12 := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have hk123_map : k123.comp (MvPolynomial.map ((MvPolynomial.map rightUnit).comp rightUnit)) =
      γ₃ := MvPolynomial.ringHom_ext'
    (RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply]
      exact (tensorLift_map_rightUnit p₁₂ (rightUnit r)).trans (RingHom.congr_fun hc₂₃ r))
    fun i ↦ by
      rw [RingHom.comp_apply, MvPolynomial.map_X]
      exact MvPolynomial.eval₂Hom_X' k12 (γ₃ ∘ MvPolynomial.X) i
  -- Step 2: Construct the universal left and right triple lifts in the triple polynomial ring.
  let pL : ComposablePair
      (MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) :=
    ⟨(MvPolynomial.C.comp coproduct,
        MvPolynomial.map ((MvPolynomial.map (σ := ℕ+) rightUnit).comp rightUnit)),
      RingHom.ext fun _ ↦ by simp⟩
  let pR : ComposablePair
      (MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) :=
    ⟨((MvPolynomial.C : MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing) →+* _).comp
          MvPolynomial.C,
        (MvPolynomial.map (MvPolynomial.map (σ := ℕ+) rightUnit)).comp coproduct),
      RingHom.ext fun _ ↦ by simp⟩
  let liftL :=
    tensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) pL
  let liftR :=
    tensorLift (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) pR
  have hlC : liftL.comp MvPolynomial.C = MvPolynomial.C.comp coproduct :=
    tensorLift_comp_C
      (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) pL
  have hlR : liftL.comp (MvPolynomial.map rightUnit) =
      MvPolynomial.map ((MvPolynomial.map (σ := ℕ+) rightUnit).comp rightUnit) :=
    tensorLift_comp_map_rightUnit
      (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) pL
  have hrC : liftR.comp MvPolynomial.C =
      (MvPolynomial.C : MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing) →+* _).comp
        MvPolynomial.C :=
    tensorLift_comp_C
      (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) pR
  have hrR : liftR.comp (MvPolynomial.map rightUnit) =
      (MvPolynomial.map (MvPolynomial.map (σ := ℕ+) rightUnit)).comp coproduct :=
    tensorLift_comp_map_rightUnit
      (R := MvPolynomial ℕ+ (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing))) pR
  -- Step 3: Factor `h₁₂_₃` and `h₁_₂₃` through `k123` and apply universal coassociativity.
  have hcoL : liftL.comp coproduct = liftR.comp coproduct := coproduct_coassoc
  have hlhs : h₁₂_₃ = RingHom.comp k123 liftL := tensor_ringHom_ext
    (by rw [h3l, hk12, RingHom.comp_assoc, hlC]; exact congrArg (·.comp coproduct) hk123_C.symm)
    (by rw [h3r, RingHom.comp_assoc, hlR, hk123_map])
  have hrhs : h₁_₂₃ = RingHom.comp k123 liftR := tensor_ringHom_ext
    (by
      rw [h4l, RingHom.comp_assoc, hrC, ← RingHom.comp_assoc, hk123_C]
      exact (tensorLift_comp_C p₁₂).symm)
    (by
      rw [h4r, hk23, RingHom.comp_assoc, hrR, ← RingHom.comp_assoc]
      congr 1
      exact tensor_ringHom_ext
        (by
          rw [tensorLift_comp_C p₂₃, RingHom.comp_assoc, MvPolynomial.map_comp_C,
            ← RingHom.comp_assoc, hk123_C]
          exact (tensorLift_comp_map_rightUnit p₁₂).symm)
        (by
          rw [tensorLift_comp_map_rightUnit p₂₃, RingHom.comp_assoc]
          have hmap : (MvPolynomial.map (MvPolynomial.map (σ := ℕ+) rightUnit)).comp
              (MvPolynomial.map (σ := ℕ+) rightUnit) =
              MvPolynomial.map ((MvPolynomial.map rightUnit).comp rightUnit) :=
            RingHom.ext fun q ↦ MvPolynomial.map_map rightUnit (MvPolynomial.map rightUnit) q
          rw [hmap, hk123_map]))
  rw [hlhs, hrhs, RingHom.comp_assoc, RingHom.comp_assoc, hcoL]

/-- **Canonical Lazard Hopf algebroid**: `(L, L[b₁, b₂, …], L[b₁, b₂, …][b₁', b₂', …])` classifying
one-dimensional commutative formal group laws and their strict coordinate changes. -/
noncomputable def commHopfAlgebroid :
    CommHopfAlgebroid TauCeti.LazardRing (MvPolynomial ℕ+ TauCeti.LazardRing)
      (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing)) where
  leftUnit := MvPolynomial.C
  rightUnit := rightUnit
  counit := counit
  conjugation := conjugation
  inl := MvPolynomial.C
  inr := MvPolynomial.map rightUnit
  coproduct := coproduct
  isPushout := CommHopfAlgebroid.isPushout_of_existsUnique (MvPolynomial.map_comp_C rightUnit).symm
    fun f g hfg ↦ ⟨tensorLift ⟨(f, g), hfg⟩,
      ⟨tensorLift_comp_C ⟨(f, g), hfg⟩, tensorLift_comp_map_rightUnit ⟨(f, g), hfg⟩⟩,
      fun _ ⟨hl, hr⟩ ↦ lazard_tensorLift_eq ⟨(f, g), hfg⟩ hl hr⟩
  counit_comp_leftUnit := counit_comp_C
  counit_comp_rightUnit := counit_comp_rightUnit
  coproduct_comp_leftUnit := coproduct_comp_C
  coproduct_comp_rightUnit := coproduct_comp_rightUnit
  left_counit_coproduct h hl hr := by
    rw [lazard_tensorLift_eq ⟨(MvPolynomial.C.comp counit, RingHom.id _),
      by rw [RingHom.comp_assoc, counit_comp_rightUnit, RingHom.comp_id, RingHom.id_comp]⟩ hl hr]
    exact tensorLift_counit_id_comp_coproduct
  right_counit_coproduct h hl hr := by
    rw [lazard_tensorLift_eq ⟨(RingHom.id _, rightUnit.comp counit),
      by rw [RingHom.comp_assoc, counit_comp_C, RingHom.comp_id, RingHom.id_comp]⟩ hl hr]
    exact tensorLift_id_counit_comp_coproduct
  conjugation_comp_leftUnit := conjugation_comp_C
  conjugation_comp_rightUnit := conjugation_comp_rightUnit
  conjugation_comp_conjugation := conjugation_comp_conjugation
  counit_comp_conjugation := counit_comp_conjugation
  left_conjugation_coproduct h hl hr := by
    rw [lazard_tensorLift_eq ⟨(conjugation, RingHom.id _),
      by rw [conjugation_comp_rightUnit, RingHom.id_comp]⟩ hl hr]
    exact tensorLift_conjugation_id_comp_coproduct
  right_conjugation_coproduct h hl hr := by
    rw [lazard_tensorLift_eq ⟨(RingHom.id _, conjugation),
      by rw [conjugation_comp_C, RingHom.id_comp]⟩ hl hr]
    exact tensorLift_id_conjugation_comp_coproduct
  coassoc := lazard_coassoc_aux

/-- The left unit of `PaperLib.LazardRing.commHopfAlgebroid` is `MvPolynomial.C`. -/
@[simp, grind =] theorem commHopfAlgebroid_leftUnit :
    commHopfAlgebroid.leftUnit = MvPolynomial.C := by
  rw [commHopfAlgebroid]

/-- The right unit of `PaperLib.LazardRing.commHopfAlgebroid` is `TauCeti.LazardRing.rightUnit`. -/
@[simp, grind =] theorem commHopfAlgebroid_rightUnit :
    commHopfAlgebroid.rightUnit = rightUnit := by
  rw [commHopfAlgebroid]

/-- The counit of `PaperLib.LazardRing.commHopfAlgebroid` is `TauCeti.LazardRing.counit`. -/
@[simp, grind =] theorem commHopfAlgebroid_counit :
    commHopfAlgebroid.counit = counit := by
  rw [commHopfAlgebroid]

/-- The conjugation of `PaperLib.LazardRing.commHopfAlgebroid` is
`TauCeti.LazardRing.conjugation`. -/
@[simp, grind =] theorem commHopfAlgebroid_conjugation :
    commHopfAlgebroid.conjugation = conjugation := by
  rw [commHopfAlgebroid]

/-- The left pushout inclusion of `PaperLib.LazardRing.commHopfAlgebroid` is `MvPolynomial.C`. -/
@[simp, grind =] theorem commHopfAlgebroid_inl :
    commHopfAlgebroid.inl = MvPolynomial.C := by
  rw [commHopfAlgebroid]

/-- The right pushout inclusion of `PaperLib.LazardRing.commHopfAlgebroid` is
`MvPolynomial.map TauCeti.LazardRing.rightUnit`. -/
@[simp, grind =] theorem commHopfAlgebroid_inr :
    commHopfAlgebroid.inr = MvPolynomial.map rightUnit := by
  rw [commHopfAlgebroid]

/-- The coproduct of `PaperLib.LazardRing.commHopfAlgebroid` is `TauCeti.LazardRing.coproduct`. -/
@[simp, grind =] theorem commHopfAlgebroid_coproduct :
    commHopfAlgebroid.coproduct = coproduct := by
  rw [commHopfAlgebroid]

/-- Every height ideal `TauCeti.LazardRing.formalGroup.heightIdeal p n` in the Lazard ring is an
invariant ideal of `PaperLib.LazardRing.commHopfAlgebroid`. -/
theorem isInvariantIdeal_heightIdeal (p n : ℕ) :
    commHopfAlgebroid.IsInvariantIdeal (formalGroup.heightIdeal p n) := by
  rw [CommHopfAlgebroid.isInvariantIdeal_iff, commHopfAlgebroid_leftUnit,
    commHopfAlgebroid_rightUnit, map_rightUnit_heightIdeal]

/-- **Proper invariant prime height ideals of the Lazard Hopf algebroid**: for every prime `p` and
every `n : ℕ`, `TauCeti.LazardRing.formalGroup.heightIdeal p n` is prime, proper (`≠ ⊤`), and
invariant for `PaperLib.LazardRing.commHopfAlgebroid`. -/
theorem isPrime_and_isInvariantIdeal_heightIdeal {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (formalGroup.heightIdeal p n).IsPrime ∧ formalGroup.heightIdeal p n ≠ ⊤ ∧
      commHopfAlgebroid.IsInvariantIdeal (formalGroup.heightIdeal p n) :=
  ⟨isPrime_heightIdeal hp n, heightIdeal_ne_top hp n, isInvariantIdeal_heightIdeal p n⟩

/-- Chromatic quotient Hopf algebroid `(L ⧸ I_n(p), Γ_Laz ⧸ I_n(p)Γ_Laz, …)` along the invariant
Landweber height ideal `TauCeti.LazardRing.formalGroup.heightIdeal p n`. -/
noncomputable def quotientCommHopfAlgebroid (p n : ℕ) :
    CommHopfAlgebroid (TauCeti.LazardRing ⧸ formalGroup.heightIdeal p n)
      (MvPolynomial ℕ+ TauCeti.LazardRing ⧸
        (formalGroup.heightIdeal p n).map commHopfAlgebroid.leftUnit)
      (MvPolynomial ℕ+ (MvPolynomial ℕ+ TauCeti.LazardRing) ⧸
        commHopfAlgebroid.quotientPushoutIdeal (formalGroup.heightIdeal p n)) :=
  commHopfAlgebroid.quotient (isInvariantIdeal_heightIdeal p n)

/-- Definitional characterization of `PaperLib.LazardRing.quotientCommHopfAlgebroid`. -/
theorem quotientCommHopfAlgebroid_def (p n : ℕ) :
    quotientCommHopfAlgebroid p n =
      commHopfAlgebroid.quotient (isInvariantIdeal_heightIdeal p n) := by
  rw [quotientCommHopfAlgebroid]

/-- Evaluation of the left unit of `PaperLib.LazardRing.quotientCommHopfAlgebroid p n` on a
quotient class. -/
@[simp, grind =] theorem quotientCommHopfAlgebroid_leftUnit_mk (p n : ℕ)
    (a : TauCeti.LazardRing) :
    (quotientCommHopfAlgebroid p n).leftUnit (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (MvPolynomial.C a) := by
  rw [quotientCommHopfAlgebroid, CommHopfAlgebroid.quotient_leftUnit_mk, commHopfAlgebroid_leftUnit]

end PaperLib.LazardRing

namespace PaperLib.CommHopfAlgebroid

section TranslationExample

open MvPolynomial

private noncomputable def transLeftUnit : Polynomial ℤ →+* MvPolynomial (Fin 2) ℤ :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (X 0)

private noncomputable def transRightUnit : Polynomial ℤ →+* MvPolynomial (Fin 2) ℤ :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (X 0 + X 1)

private noncomputable def transCounit : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  eval₂Hom (Int.castRingHom _) ![Polynomial.X, 0]

private noncomputable def transConj : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  eval₂Hom (Int.castRingHom _) ![X 0 + X 1, -X 1]

private noncomputable def transInl : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 3) ℤ :=
  eval₂Hom (Int.castRingHom _) ![X 0, X 1]

private noncomputable def transInr : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 3) ℤ :=
  eval₂Hom (Int.castRingHom _) ![X 0 + X 1, X 2]

private noncomputable def transCoprod : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 3) ℤ :=
  eval₂Hom (Int.castRingHom _) ![X 0, X 1 + X 2]

private noncomputable def transDesc {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 2) ℤ →+* R) : MvPolynomial (Fin 3) ℤ →+* R :=
  eval₂Hom (Int.castRingHom _) ![f (X 0), f (X 1), g (X 1)]

private lemma transDesc_comp_inl {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 2) ℤ →+* R) : (transDesc f g).comp transInl = f :=
  MvPolynomial.ringHom_ext (fun _ ↦ by simp [transDesc, transInl])
    fun i ↦ by fin_cases i <;> simp [transDesc, transInl]

private lemma transDesc_comp_inr {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 2) ℤ →+* R) (hfg : f.comp transRightUnit = g.comp transLeftUnit) :
    (transDesc f g).comp transInr = g :=
  MvPolynomial.ringHom_ext (fun _ ↦ by simp [transDesc, transInr]) fun i ↦ by
    fin_cases i
    · have hX := RingHom.congr_fun hfg Polynomial.X
      simp only [RingHom.comp_apply, transRightUnit, transLeftUnit,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hX
      simpa [transDesc, transInr] using hX
    · simp [transDesc, transInr]

private lemma trans_eq_desc {R : Type*} [CommRing R] {h : MvPolynomial (Fin 3) ℤ →+* R}
    {f g : MvPolynomial (Fin 2) ℤ →+* R}
    (hl : h.comp transInl = f) (hr : h.comp transInr = g) : h = transDesc f g :=
  MvPolynomial.ringHom_ext (fun _ ↦ by simp [transDesc]) fun i ↦ by
    fin_cases i
    · simpa [transInl, transDesc] using RingHom.congr_fun hl (X 0)
    · simpa [transInl, transDesc] using RingHom.congr_fun hl (X 1)
    · simpa [transInr, transDesc] using RingHom.congr_fun hr (X 1)

/-- The **additive translation Hopf algebroid** `(ℤ[t], ℤ[t, s], ℤ[t, s, s'])` with left unit
`η_L(t) = t` and right unit `η_R(t) = t + s`, corepresenting the action groupoid of `(𝔾ₐ, +)`. -/
noncomputable def translation :
    CommHopfAlgebroid (Polynomial ℤ) (MvPolynomial (Fin 2) ℤ) (MvPolynomial (Fin 3) ℤ) where
  leftUnit := transLeftUnit
  rightUnit := transRightUnit
  counit := transCounit
  conjugation := transConj
  inl := transInl
  inr := transInr
  coproduct := transCoprod
  isPushout := CommHopfAlgebroid.isPushout_of_existsUnique
    (Polynomial.ringHom_ext (fun _ ↦ by simp [transInl, transInr, transRightUnit, transLeftUnit])
      (by simp [transInl, transInr, transRightUnit, transLeftUnit]))
    fun f g hfg ↦ ⟨transDesc f g, ⟨transDesc_comp_inl f g, transDesc_comp_inr f g hfg⟩,
      fun _ ⟨hl, hr⟩ ↦ trans_eq_desc hl hr⟩
  counit_comp_leftUnit := Polynomial.ringHom_ext (fun _ ↦ by simp [transCounit, transLeftUnit])
    (by simp [transCounit, transLeftUnit])
  counit_comp_rightUnit := Polynomial.ringHom_ext (fun _ ↦ by simp [transCounit, transRightUnit])
    (by simp [transCounit, transRightUnit])
  coproduct_comp_leftUnit := Polynomial.ringHom_ext
    (fun _ ↦ by simp [transCoprod, transInl, transLeftUnit])
    (by simp [transCoprod, transInl, transLeftUnit])
  coproduct_comp_rightUnit := Polynomial.ringHom_ext
    (fun _ ↦ by simp [transCoprod, transInr, transRightUnit])
    (by simp [transCoprod, transInr, transRightUnit, add_assoc])
  left_counit_coproduct h hl hr := by
    rw [trans_eq_desc hl hr]
    exact MvPolynomial.ringHom_ext (fun _ ↦ by simp [transDesc, transCoprod]) fun i ↦ by
      fin_cases i <;> simp [transDesc, transCoprod, transCounit, transLeftUnit]
  right_counit_coproduct h hl hr := by
    rw [trans_eq_desc hl hr]
    exact MvPolynomial.ringHom_ext (fun _ ↦ by simp [transDesc, transCoprod]) fun i ↦ by
      fin_cases i <;> simp [transDesc, transCoprod, transCounit, transRightUnit]
  conjugation_comp_leftUnit := Polynomial.ringHom_ext
    (fun _ ↦ by simp [transConj, transLeftUnit, transRightUnit])
    (by simp [transConj, transLeftUnit, transRightUnit])
  conjugation_comp_rightUnit := Polynomial.ringHom_ext
    (fun _ ↦ by simp [transConj, transLeftUnit, transRightUnit])
    (by simp [transConj, transLeftUnit, transRightUnit])
  conjugation_comp_conjugation := MvPolynomial.ringHom_ext (fun _ ↦ by simp [transConj])
    fun i ↦ by fin_cases i <;> simp [transConj]
  counit_comp_conjugation := MvPolynomial.ringHom_ext (fun _ ↦ by simp [transCounit, transConj])
    fun i ↦ by fin_cases i <;> simp [transCounit, transConj]
  left_conjugation_coproduct h hl hr := by
    rw [trans_eq_desc hl hr]
    refine MvPolynomial.ringHom_ext
      (fun _ ↦ by simp [transDesc, transCoprod, transRightUnit, transCounit]) fun i ↦ ?_
    fin_cases i <;> simp [transDesc, transCoprod, transConj, transRightUnit, transCounit]
  right_conjugation_coproduct h hl hr := by
    rw [trans_eq_desc hl hr]
    refine MvPolynomial.ringHom_ext
      (fun _ ↦ by simp [transDesc, transCoprod, transLeftUnit, transCounit]) fun i ↦ ?_
    fin_cases i <;> simp [transDesc, transCoprod, transConj, transLeftUnit, transCounit]
  coassoc γ₁ γ₂ γ₃ h₁₂ h₂₃ h₁₂_₃ h₁_₂₃ h1l h1r h2l h2r h3l h3r h4l h4r := by
    rw [trans_eq_desc h3l h3r, trans_eq_desc h4l h4r, trans_eq_desc h1l h1r, trans_eq_desc h2l h2r]
    exact MvPolynomial.ringHom_ext (fun _ ↦ by simp [transDesc, transCoprod]) fun i ↦ by
      fin_cases i <;> simp [transDesc, transCoprod, add_assoc]

/-- The left unit of `PaperLib.CommHopfAlgebroid.translation` sends `Polynomial.X` to
`MvPolynomial.X 0`. -/
@[simp, grind =] theorem translation_leftUnit_X :
    translation.leftUnit Polynomial.X = MvPolynomial.X 0 := by
  simp [translation, transLeftUnit]

/-- The right unit of `PaperLib.CommHopfAlgebroid.translation` sends `Polynomial.X` to
`MvPolynomial.X 0 + MvPolynomial.X 1`. -/
@[simp, grind =] theorem translation_rightUnit_X :
    translation.rightUnit Polynomial.X = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [translation, transRightUnit]

/-- The counit of `PaperLib.CommHopfAlgebroid.translation` sends `MvPolynomial.X 0` to
`Polynomial.X`. -/
@[simp, grind =] theorem translation_counit_X_zero :
    translation.counit (MvPolynomial.X 0) = Polynomial.X := by
  simp [translation, transCounit]

/-- The counit of `PaperLib.CommHopfAlgebroid.translation` sends `MvPolynomial.X 1` to `0`. -/
@[simp, grind =] theorem translation_counit_X_one :
    translation.counit (MvPolynomial.X 1) = 0 := by
  simp [translation, transCounit]

/-- The conjugation of `PaperLib.CommHopfAlgebroid.translation` sends `MvPolynomial.X 0` to
`MvPolynomial.X 0 + MvPolynomial.X 1`. -/
@[simp, grind =] theorem translation_conjugation_X_zero :
    translation.conjugation (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [translation, transConj]

/-- The conjugation of `PaperLib.CommHopfAlgebroid.translation` sends `MvPolynomial.X 1` to
`-MvPolynomial.X 1`. -/
@[simp, grind =] theorem translation_conjugation_X_one :
    translation.conjugation (MvPolynomial.X 1) = -MvPolynomial.X 1 := by
  simp [translation, transConj]

/-- The left pushout inclusion of `PaperLib.CommHopfAlgebroid.translation` sends
`MvPolynomial.X 0` to `MvPolynomial.X 0`. -/
@[simp, grind =] theorem translation_inl_X_zero :
    translation.inl (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [translation, transInl]

/-- The left pushout inclusion of `PaperLib.CommHopfAlgebroid.translation` sends
`MvPolynomial.X 1` to `MvPolynomial.X 1`. -/
@[simp, grind =] theorem translation_inl_X_one :
    translation.inl (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [translation, transInl]

/-- The right pushout inclusion of `PaperLib.CommHopfAlgebroid.translation` sends
`MvPolynomial.X 0` to `MvPolynomial.X 0 + MvPolynomial.X 1`. -/
@[simp, grind =] theorem translation_inr_X_zero :
    translation.inr (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [translation, transInr]

/-- The right pushout inclusion of `PaperLib.CommHopfAlgebroid.translation` sends
`MvPolynomial.X 1` to `MvPolynomial.X 2`. -/
@[simp, grind =] theorem translation_inr_X_one :
    translation.inr (MvPolynomial.X 1) = MvPolynomial.X 2 := by
  simp [translation, transInr]

/-- The coproduct of `PaperLib.CommHopfAlgebroid.translation` sends `MvPolynomial.X 0` to
`MvPolynomial.X 0`. -/
@[simp, grind =] theorem translation_coproduct_X_zero :
    translation.coproduct (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [translation, transCoprod]

/-- The coproduct of `PaperLib.CommHopfAlgebroid.translation` sends `MvPolynomial.X 1` to
`MvPolynomial.X 1 + MvPolynomial.X 2`. -/
@[simp, grind =] theorem translation_coproduct_X_one :
    translation.coproduct (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.X 2 := by
  simp [translation, transCoprod]

/-- **Non-invariant ideal example**: on the additive translation Hopf algebroid
`(ℤ[t], ℤ[t, s], ℤ[t, s, s'])`, the principal ideal `(t) = Ideal.span {Polynomial.X}` is not
invariant. -/
theorem not_isInvariantIdeal_translation_span_X :
    ¬ translation.IsInvariantIdeal (Ideal.span {Polynomial.X}) := by
  rw [CommHopfAlgebroid.isInvariantIdeal_iff]
  intro heq
  have hmemR : translation.rightUnit Polynomial.X ∈
      (Ideal.span {Polynomial.X} : Ideal (Polynomial ℤ)).map translation.rightUnit :=
    Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self Polynomial.X)
  rw [← heq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmemR
  rcases hmemR with ⟨_, hq⟩
  have hev := congrArg (MvPolynomial.eval ![0, 1]) hq
  simp [translation_rightUnit_X, translation_leftUnit_X] at hev

end TranslationExample

end PaperLib.CommHopfAlgebroid
