/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Prismatization.Prism
public import PaperLib.RingTheory.Perfectoid.IntegralPermanence.PreTilt
public import TauCeti.RingTheory.Perfectoid.Integral

import PaperLib.RingTheory.Perfectoid.Untilt

/-!
# Perfect `δ`-Rings, Witt Reconstruction, and the Perfect Prism Correspondence

Fix a prime `p`. This module connects integral perfectoid rings to the prismatic theory of Bhatt
and Scholze under standard Lean axioms, introducing perfect `δ`-rings
(`PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect`), perfect prisms
(`PaperLib.RingTheory.Perfectoid.IsPerfectPrism`), and orientable perfect prisms
(`PaperLib.RingTheory.Perfectoid.IsOrientablePerfectPrism`), proving `p`-torsion-freeness, reduced
derived completeness, and Joyal's Witt reconstruction (`D ≃δ[p] WittVector p (ModP D p)`), and
establishing the bidirectional Bhatt–Scholze correspondence between integral perfectoid rings and
orientable perfect prisms together with canonical tilt recovery `PreTilt (D ⧸ I) p ≃+* ModP D p`
and `[Nontrivial]` positive and negative witnesses.

## Main definitions

* `PaperLib.RingTheory.Perfectoid.DeltaRingEquiv.ofBijective`: upgrades a bijective `δ`-ring
  homomorphism to a `δ`-ring equivalence.
* `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect`: perfection of a `δ`-ring (`frobeniusLift`
  is bijective), with `PaperLib.RingTheory.Perfectoid.DeltaRing.frobeniusLiftEquiv`.
* `PaperLib.RingTheory.Perfectoid.IsPerfectPrism`,
  `PaperLib.RingTheory.Perfectoid.IsOrientablePerfectPrism`: perfect prisms and orientable perfect
  prisms.
* `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.wittModPEquiv`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.wittModPEquivOfDerivedComplete`: Joyal's
  Witt reconstruction isomorphism `D ≃δ[p] WittVector p (ModP D p)`.
* `PaperLib.RingTheory.Perfectoid.ModP.quotientMap`: canonical reduction
  `ModP D p →+* ModP (D ⧸ I) p`.
* `PaperLib.RingTheory.Perfectoid.IsOrientablePerfectPrism.preTiltQuotientEquiv`: canonical tilt
  recovery `PreTilt (D ⧸ I) p ≃+* ModP D p`.

## Main results

* `PaperLib.RingTheory.Perfectoid.DeltaRing.frobeniusLift_sub_delta_natCast_mul`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.isSMulRegular_natCast_p`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.natCast_p_mem_nonZeroDivisors`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.instIsReducedModP`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.instPerfectRingModP`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.charP_and_perfectRing_modP`:
  `p`-torsion-freeness and reduced perfect `𝔽_p`-algebra structure on `ModP D p`.
* `PaperLib.RingTheory.Perfectoid.IsDerivedComplete.isAdicComplete_span_singleton_of_isReduced`,
  `PaperLib.RingTheory.Perfectoid.IsDerivedComplete.isAdicComplete_span_singleton_of_isSMulRegular`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete`,
  `PaperLib.RingTheory.Perfectoid.IsPerfectPrism.isAdicComplete_span_p`: passage from derived
  completeness to classical adic completeness and separatedness.
* `PaperLib.RingTheory.Perfectoid.WittVector.instIsPerfectDeltaRing`,
  `PaperLib.RingTheory.Perfectoid.WittVector.instIsOrientablePerfectPrismSpanP`,
  `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.bijective_deltaLift_modP`: crystalline
  perfect prisms on `WittVector p S` and bijectivity of Joyal's `δ`-lift.
* `PaperLib.RingTheory.Perfectoid.IsIntegralPerfectoid.instIsOrientablePerfectPrismKerFontaineTheta`
  and
  `PaperLib.RingTheory.Perfectoid.IsIntegralPerfectoid.orientablePerfectPrism_ker_fontaineTheta`:
  integral perfectoid rings yield orientable perfect prisms `(W(A♭), ker θ_A)`.
* `PaperLib.RingTheory.Perfectoid.IsPrism.not_isUnit_natCast_p`,
  `PaperLib.RingTheory.Perfectoid.IsPrism.ne_top`,
  `PaperLib.RingTheory.Perfectoid.IsPrism.nontrivial_quotient`,
  `PaperLib.RingTheory.Perfectoid.IsOrientablePerfectPrism.instIsIntegralPerfectoidQuotient`:
  Hodge–Tate quotients `D ⧸ I` of orientable perfect prisms are integral perfectoid.
* `PaperLib.RingTheory.Perfectoid.FreeDeltaRing.not_isPerfect`,
  `PaperLib.RingTheory.Perfectoid.exists_nontrivial_orientablePerfectPrism_and_not`: nontrivial
  positive and negative witnesses.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. (2) **196** (2022),
  no. 3, 1135–1275, §§2–3 (Definition 2.1, Lemma 2.28, Lemma 3.9, Theorem 3.10).
* B. Bhatt, M. Morrow, and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. Inst. Hautes
  Études Sci. **128** (2018), 219–397, Section 3 (Definition 3.5, Lemmas 3.9–3.10).
* [B. Bhatt and P. Scholze, *The pro-étale topology for schemes*][proetale2015] (2015),
  *Astérisque* **369**, Société Mathématique de France, pp. 99–201, Section 3.4,
  ISBN 978-2-85629-805-3, Zbl 1351.19001.
* A. Joyal, *`δ`-anneaux et vecteurs de Witt*, C. R. Math. Rep. Acad. Sci. Canada **7** (1985),
  no. 3, 177–182.

## Tags

delta-ring, perfect prism, orientable prism, Witt vectors, integral perfectoid ring,
Bhatt-Scholze correspondence
-/

public section

open Ideal
open scoped nonZeroDivisors DeltaRing

namespace PaperLib.RingTheory.Perfectoid

/-! ### Perfect `δ`-rings, perfect prisms, and orientable perfect prisms -/

section DeltaRingEquivBijective

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]

/-- Upgrades a bijective `δ`-ring homomorphism `f : A →δ[p] B` to `A ≃δ[p] B`. -/
@[expose]
noncomputable def DeltaRingEquiv.ofBijective (f : A →δ[p] B) (hf : Function.Bijective f) :
    A ≃δ[p] B where
  toRingEquiv := RingEquiv.ofBijective f.toRingHom hf
  map_delta' := f.map_delta

/-- Underlying ring equivalence of `PaperLib.RingTheory.Perfectoid.DeltaRingEquiv.ofBijective`. -/
theorem DeltaRingEquiv.ofBijective_def (f : A →δ[p] B) (hf : Function.Bijective f) :
    (DeltaRingEquiv.ofBijective f hf).toRingEquiv = RingEquiv.ofBijective f.toRingHom hf := by
  rfl

/-- The underlying `δ`-ring homomorphism of `DeltaRingEquiv.ofBijective f hf` is `f`. -/
@[simp, grind =]
theorem DeltaRingEquiv.toDeltaRingHom_ofBijective (f : A →δ[p] B) (hf : Function.Bijective f) :
    (DeltaRingEquiv.ofBijective f hf).toDeltaRingHom = f := by
  ext a
  rfl

/-- Evaluating `DeltaRingEquiv.ofBijective f hf` at `a` gives `f a`. -/
@[simp, grind =]
theorem DeltaRingEquiv.ofBijective_apply (f : A →δ[p] B) (hf : Function.Bijective f) (a : A) :
    DeltaRingEquiv.ofBijective f hf a = f a := by
  rfl

/-- Every `δ`-ring equivalence commutes with `DeltaRing.frobeniusLift p`. -/
theorem DeltaRingEquiv.map_frobeniusLift (e : A ≃δ[p] B) (a : A) :
    e (DeltaRing.frobeniusLift p a) = DeltaRing.frobeniusLift p (e a) :=
  e.toDeltaRingHom.map_frobeniusLift a

/-- Distinguished elements are preserved and reflected by any `δ`-ring equivalence. -/
@[grind =]
theorem DeltaRingEquiv.isDistinguished_map_iff (e : A ≃δ[p] B) {d : A} :
    DeltaRing.IsDistinguished p (e d) ↔ DeltaRing.IsDistinguished p d := by
  rw [DeltaRing.isDistinguished_iff, DeltaRing.isDistinguished_iff, ← e.map_delta]
  exact ⟨fun h ↦ by
      simpa only [_root_.DeltaRingEquiv.coe_toRingEquiv, e.symm_apply_apply] using
        h.map e.symm.toRingEquiv,
    fun h ↦ h.map e.toRingEquiv⟩

end DeltaRingEquivBijective

/-- A `δ`-ring `D` at a prime `p` is *perfect* if `DeltaRing.frobeniusLift p : D →+* D` is
bijective. -/
protected class DeltaRing.IsPerfect (p : ℕ) [Fact p.Prime] (D : Type*) [CommRing D]
    [DeltaRing p D] : Prop where
  /-- Bijectivity of the Frobenius lift `φ_D : D →+* D`. -/
  bijective_frobeniusLift : Function.Bijective (DeltaRing.frobeniusLift p (A := D))

section IsPerfectAPI

variable {p : ℕ} [Fact p.Prime] {D D₁ D₂ : Type*} [CommRing D] [CommRing D₁] [CommRing D₂]
  [DeltaRing p D] [DeltaRing p D₁] [DeltaRing p D₂]

/-- A `δ`-ring `D` is perfect at `p` iff `DeltaRing.frobeniusLift p` is bijective on `D`. -/
@[grind =]
theorem DeltaRing.isPerfect_iff :
    DeltaRing.IsPerfect p D ↔ Function.Bijective (DeltaRing.frobeniusLift p (A := D)) :=
  ⟨fun h ↦ h.bijective_frobeniusLift, fun h ↦ ⟨h⟩⟩

variable (p D) in
/-- In a perfect `δ`-ring, `DeltaRing.frobeniusLift p` is injective. -/
theorem DeltaRing.IsPerfect.injective_frobeniusLift [DeltaRing.IsPerfect p D] :
    Function.Injective (DeltaRing.frobeniusLift p (A := D)) :=
  (DeltaRing.IsPerfect.bijective_frobeniusLift (p := p) (D := D)).1

variable (p D) in
/-- In a perfect `δ`-ring, `DeltaRing.frobeniusLift p` is surjective. -/
theorem DeltaRing.IsPerfect.surjective_frobeniusLift [DeltaRing.IsPerfect p D] :
    Function.Surjective (DeltaRing.frobeniusLift p (A := D)) :=
  (DeltaRing.IsPerfect.bijective_frobeniusLift (p := p) (D := D)).2

variable (p D) in
/-- The Frobenius lift of a perfect `δ`-ring `D` packaged as a `δ`-ring automorphism
`D ≃δ[p] D`. -/
@[expose]
noncomputable def DeltaRing.frobeniusLiftEquiv [DeltaRing.IsPerfect p D] : D ≃δ[p] D :=
  DeltaRingEquiv.ofBijective ⟨DeltaRing.frobeniusLift p, DeltaRing.frobeniusLift_delta⟩
    (DeltaRing.IsPerfect.bijective_frobeniusLift (p := p) (D := D))

variable (p D) in
/-- Underlying `δ`-ring homomorphism of
`PaperLib.RingTheory.Perfectoid.DeltaRing.frobeniusLiftEquiv`. -/
theorem DeltaRing.frobeniusLiftEquiv_def [DeltaRing.IsPerfect p D] :
    (DeltaRing.frobeniusLiftEquiv p D).toDeltaRingHom =
      ⟨DeltaRing.frobeniusLift p, DeltaRing.frobeniusLift_delta⟩ := by
  rfl

/-- Evaluating `DeltaRing.frobeniusLiftEquiv p D` at `x` gives `DeltaRing.frobeniusLift p x`. -/
@[simp, grind =]
theorem DeltaRing.frobeniusLiftEquiv_apply [DeltaRing.IsPerfect p D] (x : D) :
    DeltaRing.frobeniusLiftEquiv p D x = DeltaRing.frobeniusLift p x := by
  rfl

/-- Applying `frobeniusLift p` after `(frobeniusLiftEquiv p D).symm` is the identity. -/
@[grind =]
theorem DeltaRing.frobeniusLift_frobeniusLiftEquiv_symm [DeltaRing.IsPerfect p D] (x : D) :
    DeltaRing.frobeniusLift p ((DeltaRing.frobeniusLiftEquiv p D).symm x) = x :=
  (DeltaRing.frobeniusLiftEquiv p D).apply_symm_apply x

/-- Applying `(frobeniusLiftEquiv p D).symm` after `frobeniusLift p` is the identity. -/
@[grind =]
theorem DeltaRing.frobeniusLiftEquiv_symm_frobeniusLift [DeltaRing.IsPerfect p D] (x : D) :
    (DeltaRing.frobeniusLiftEquiv p D).symm (DeltaRing.frobeniusLift p x) = x :=
  (DeltaRing.frobeniusLiftEquiv p D).symm_apply_apply x

variable (p D) in
/-- Every `Subsingleton` `δ`-ring is perfect. -/
instance DeltaRing.instIsPerfectOfSubsingleton [Subsingleton D] : DeltaRing.IsPerfect p D :=
  ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩⟩

variable (p) in
/-- `ℤ` with its canonical `δ`-ring structure (`φ = id`) is a perfect `δ`-ring. -/
instance DeltaRing.instIsPerfectInt : DeltaRing.IsPerfect p ℤ :=
  ⟨by rw [DeltaRing.frobeniusLift_int]; exact Function.bijective_id⟩

/-- Perfection of `δ`-rings transfers forward along a `δ`-ring equivalence `D₁ ≃δ[p] D₂`. -/
theorem DeltaRing.IsPerfect.of_deltaRingEquiv [DeltaRing.IsPerfect p D₁] (e : D₁ ≃δ[p] D₂) :
    DeltaRing.IsPerfect p D₂ := by
  refine ⟨⟨fun x y hxy ↦ e.symm.toRingEquiv.injective <|
    DeltaRing.IsPerfect.injective_frobeniusLift p D₁ <| e.toRingEquiv.injective ?_, fun y ↦ ?_⟩⟩
  · simpa only [_root_.DeltaRingEquiv.toRingEquiv_apply, DeltaRingEquiv.map_frobeniusLift,
      e.apply_symm_apply] using hxy
  · obtain ⟨x, hx⟩ := DeltaRing.IsPerfect.surjective_frobeniusLift p D₁ (e.symm y)
    exact ⟨e x, by rw [← DeltaRingEquiv.map_frobeniusLift, hx, e.apply_symm_apply]⟩

/-- Two `δ`-isomorphic `δ`-rings are simultaneously perfect. -/
theorem DeltaRing.isPerfect_congr (e : D₁ ≃δ[p] D₂) :
    DeltaRing.IsPerfect p D₁ ↔ DeltaRing.IsPerfect p D₂ :=
  ⟨fun _ ↦ DeltaRing.IsPerfect.of_deltaRingEquiv e,
    fun _ ↦ DeltaRing.IsPerfect.of_deltaRingEquiv e.symm⟩

end IsPerfectAPI

/-- A *perfect prism* `(D, I)` at a prime `p` is a prism `(D, I)` whose underlying `δ`-ring `D` is
perfect (`PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect p D`). -/
class IsPerfectPrism (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D]
    (I : Ideal D) : Prop extends IsPrism p I, DeltaRing.IsPerfect p D

/-- An *orientable perfect prism* `(D, I)` at a prime `p` is a prism `(D, I)` that is both an
orientable prism (`IsOrientablePrism p I`) and a perfect `δ`-ring
(`PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect p D`). -/
class IsOrientablePerfectPrism (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D]
    (I : Ideal D) : Prop extends IsOrientablePrism p I, DeltaRing.IsPerfect p D

section PerfectPrismAPI

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] {I : Ideal D}

/-- Every orientable perfect prism is a perfect prism. -/
instance IsOrientablePerfectPrism.toIsPerfectPrism [h : IsOrientablePerfectPrism p I] :
    IsPerfectPrism p I :=
  { toIsPrism := h.toIsPrism, toIsPerfect := h.toIsPerfect }

/-- `(D, I)` is a perfect prism at `p` iff `(D, I)` is a prism and `D` is a perfect `δ`-ring. -/
@[grind =]
theorem isPerfectPrism_iff :
    IsPerfectPrism p I ↔ IsPrism p I ∧ DeltaRing.IsPerfect p D :=
  ⟨fun h ↦ ⟨h.toIsPrism, h.toIsPerfect⟩, fun ⟨h₁, h₂⟩ ↦ { toIsPrism := h₁, toIsPerfect := h₂ }⟩

/-- `(D, I)` is an orientable perfect prism at `p` iff `(D, I)` is an orientable prism and `D` is a
perfect `δ`-ring. -/
@[grind =]
theorem isOrientablePerfectPrism_iff :
    IsOrientablePerfectPrism p I ↔ IsOrientablePrism p I ∧ DeltaRing.IsPerfect p D :=
  ⟨fun h ↦ ⟨h.toIsOrientablePrism, h.toIsPerfect⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsOrientablePrism := h₁, toIsPerfect := h₂ }⟩

/-- `(D, I)` is an orientable perfect prism iff it is both a perfect prism and orientable. -/
theorem isOrientablePerfectPrism_iff_isPerfectPrism_and_isOrientablePrism :
    IsOrientablePerfectPrism p I ↔ IsPerfectPrism p I ∧ IsOrientablePrism p I :=
  ⟨fun h ↦ ⟨h.toIsPerfectPrism, h.toIsOrientablePrism⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsOrientablePrism := h₂, toIsPerfect := h₁.toIsPerfect }⟩

end PerfectPrismAPI

/-! ### Torsion-freeness, reduced derived completeness, and Joyal's Witt reconstruction -/

section TorsionFreeAndModP

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D]

/-- Universal `δ`-ring identity `φ_D(z) - δ(p z) = (p z) ^ (p - 1) * z`. -/
@[grind =]
theorem DeltaRing.frobeniusLift_sub_delta_natCast_mul (z : D) :
    DeltaRing.frobeniusLift p z - DeltaRing.delta p ((p : D) * z) =
      ((p : D) * z) ^ (p - 1) * z := by
  have hp : p.Prime := Fact.out
  have hp_pow : (p : D) ^ p = (p : D) * (p : D) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have hz_pow : z ^ p = z ^ (p - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  rw [DeltaRing.frobeniusLift_apply, DeltaRing.delta_mul, DeltaRing.delta_natCast_p, mul_pow,
    hp_pow]
  linear_combination (p : D) ^ (p - 1) * hz_pow

/-- If `DeltaRing.frobeniusLift p` is injective on `D`, then `(p : D)` is `SMul`-regular on `D`. -/
theorem DeltaRing.isSMulRegular_natCast_p_of_injective_frobeniusLift
    (hinj : Function.Injective (DeltaRing.frobeniusLift p (A := D))) :
    IsSMulRegular D (p : D) := by
  have hp0 {z : D} (hz : (p : D) * z = 0) : z = 0 := by
    have hid := DeltaRing.frobeniusLift_sub_delta_natCast_mul (p := p) z
    rw [hz, DeltaRing.delta_zero, sub_zero,
      zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), zero_mul] at hid
    exact hinj (hid.trans (map_zero (DeltaRing.frobeniusLift p)).symm)
  intro x y hxy
  have hmul : (p : D) * x = (p : D) * y := by simpa only [smul_eq_mul] using hxy
  exact sub_eq_zero.mp (hp0 (by linear_combination hmul))

/-- If `DeltaRing.frobeniusLift p` is injective on `D`, `(p : D)` is a nonzerodivisor in `D`. -/
theorem DeltaRing.natCast_p_mem_nonZeroDivisors_of_injective_frobeniusLift
    (hinj : Function.Injective (DeltaRing.frobeniusLift p (A := D))) : (p : D) ∈ D⁰ :=
  nonZeroDivisorsLeft_eq_nonZeroDivisors (M₀ := D) ▸
    (DeltaRing.isSMulRegular_natCast_p_of_injective_frobeniusLift
      hinj).isLeftRegular.mem_nonZeroDivisorsLeft

variable (p D) in
/-- Every perfect `δ`-ring at `p` is `p`-torsion-free (`IsSMulRegular D (p : D)`). -/
theorem DeltaRing.IsPerfect.isSMulRegular_natCast_p [DeltaRing.IsPerfect p D] :
    IsSMulRegular D (p : D) :=
  DeltaRing.isSMulRegular_natCast_p_of_injective_frobeniusLift
    (DeltaRing.IsPerfect.injective_frobeniusLift p D)

variable (p D) in
/-- In every perfect `δ`-ring `D` at `p`, `(p : D)` is a nonzerodivisor. -/
theorem DeltaRing.IsPerfect.natCast_p_mem_nonZeroDivisors [DeltaRing.IsPerfect p D] :
    (p : D) ∈ D⁰ :=
  DeltaRing.natCast_p_mem_nonZeroDivisors_of_injective_frobeniusLift
    (DeltaRing.IsPerfect.injective_frobeniusLift p D)

/-- In a perfect `δ`-ring `D`, `(p : D) ∣ z ^ p` implies `(p : D) ∣ z`. -/
theorem DeltaRing.IsPerfect.dvd_of_dvd_pow_p [DeltaRing.IsPerfect p D] {z : D}
    (h : (p : D) ∣ z ^ p) : (p : D) ∣ z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨y, hy⟩ := DeltaRing.IsPerfect.surjective_frobeniusLift p D (c + DeltaRing.delta p z)
  refine ⟨y, DeltaRing.IsPerfect.injective_frobeniusLift p D ?_⟩
  rw [map_mul, map_natCast, hy, DeltaRing.frobeniusLift_apply, hc]
  ring

private theorem dvd_of_dvd_pow_p_pow [DeltaRing.IsPerfect p D] {z : D} :
    ∀ k : ℕ, (p : D) ∣ z ^ p ^ k → (p : D) ∣ z
  | 0, h => by simpa only [pow_zero, pow_one] using h
  | k + 1, h => by
    rw [pow_succ, pow_mul] at h
    exact dvd_of_dvd_pow_p_pow k (DeltaRing.IsPerfect.dvd_of_dvd_pow_p h)

variable (p D) in
/-- For every perfect `δ`-ring `D`, `ModP D p = D ⧸ Ideal.span {(p : D)}` is reduced. -/
theorem DeltaRing.IsPerfect.instIsReducedModP [DeltaRing.IsPerfect p D] :
    IsReduced (ModP D p) := by
  refine ⟨fun q ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hpow : Ideal.Quotient.mk (span {(p : D)}) (z ^ p ^ n) = 0 := by
    rw [map_pow]
    exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hn
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hpow ⊢
  exact dvd_of_dvd_pow_p_pow n hpow

scoped[PaperLib.RingTheory.Perfectoid]
  attribute [instance] PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.instIsReducedModP

variable (p D) in
/-- For every perfect `δ`-ring `D`, `x ↦ x ^ p` on `ModP D p` is bijective. -/
theorem DeltaRing.IsPerfect.instPerfectRingModP [DeltaRing.IsPerfect p D] :
    PerfectRing (ModP D p) p := by
  by_cases hp : IsUnit (p : D)
  · have : Subsingleton (ModP D p) := Ideal.Quotient.subsingleton_iff.mpr
      (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton_self _) hp)
    exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩⟩
  · have : CharP (ModP D p) p := CharP.quotient D p hp
    have : ExpChar (ModP D p) p := .prime (Fact.out : p.Prime)
    refine PerfectRing.ofSurjective (ModP D p) p fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := DeltaRing.IsPerfect.surjective_frobeniusLift p D x
    refine ⟨Ideal.Quotient.mk (span {(p : D)}) y, ?_⟩
    rw [frobenius_def, ← map_pow, DeltaRing.frobeniusLift_apply, map_add, map_mul, map_natCast,
      CharP.cast_eq_zero (ModP D p) p, zero_mul, add_zero]

scoped[PaperLib.RingTheory.Perfectoid]
  attribute [instance] PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.instPerfectRingModP

open scoped PaperLib.RingTheory.Perfectoid in
/-- When `¬IsUnit (p : D)`, `ModP D p` of a perfect `δ`-ring `D` is a perfect `𝔽_p`-algebra. -/
theorem DeltaRing.IsPerfect.charP_and_perfectRing_modP [DeltaRing.IsPerfect p D]
    (hp : ¬IsUnit (p : D)) : CharP (ModP D p) p ∧ PerfectRing (ModP D p) p :=
  ⟨CharP.quotient D p hp, inferInstance⟩

end TorsionFreeAndModP

section DerivedComplete

/-- Over any reduced commutative ring `S` and `a : S`, derived `(a)`-completeness implies classical
`(a)`-adic completeness and separatedness. -/
theorem IsDerivedComplete.isAdicComplete_span_singleton_of_isReduced {S : Type*} [CommRing S]
    [IsReduced S] {a : S} (h : TauCeti.IsDerivedComplete (span {a}) S) :
    IsAdicComplete (span {a}) S := by
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton a)).mpr ⟨h, ⟨fun x hx ↦ ?_⟩⟩
  have hdiv (n : ℕ) : ∃ z : S, x = a ^ n * z := by
    have hn := hx n
    rwa [smul_eq_mul, Ideal.mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton] at hn
  choose z hz using hdiv
  have hred {k : ℕ} {t : S} (hkt : a ^ k * t = 0) : a * t = 0 :=
    IsNilpotent.eq_zero ⟨k + 1, by
      calc (a * t) ^ (k + 1) = a * (a ^ k * t) * t ^ k := by ring
        _ = 0 := by rw [hkt, mul_zero, zero_mul]⟩
  let y : ℕ → S := fun n ↦ a * z (n + 1)
  have htel : TauCeti.telescope S a y = 0 := by
    ext n
    rw [TauCeti.telescope_apply, Pi.zero_apply, smul_eq_mul]
    have hstep : a ^ (n + 1) * (z (n + 1) - a * z (n + 2)) = 0 := by
      calc a ^ (n + 1) * (z (n + 1) - a * z (n + 2))
          = a ^ (n + 1) * z (n + 1) - a ^ (n + 2) * z (n + 2) := by rw [pow_succ]; ring
        _ = 0 := by rw [← hz (n + 1), ← hz (n + 2), sub_self]
    have hy : a * (z (n + 1) - a * z (n + 2)) = 0 := hred hstep
    dsimp only [y]
    linear_combination hy
  have hy0 : y = 0 :=
    (h.bijective (mem_span_singleton_self a)).1
      (htel.trans (map_zero (TauCeti.telescope S a)).symm)
  calc x = a ^ 1 * z 1 := hz 1
    _ = 0 := by rw [pow_one]; exact congrFun hy0 0

/-- For any `R`-module `M` and `a : R` with `IsSMulRegular M a`, derived `(a)`-completeness implies
classical `(a)`-adic completeness and separatedness. -/
theorem IsDerivedComplete.isAdicComplete_span_singleton_of_isSMulRegular {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] {a : R} (ha : IsSMulRegular M a)
    (h : TauCeti.IsDerivedComplete (span {a}) M) : IsAdicComplete (span {a}) M := by
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton a)).mpr ⟨h, ⟨fun x hx ↦ ?_⟩⟩
  have hdiv (n : ℕ) : ∃ z : M, a ^ n • z = x := by
    have hn := SModEq.zero.mp (hx n)
    rw [span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at hn
    exact ⟨hn.choose, hn.choose_spec.2⟩
  choose z hz using hdiv
  have htel : TauCeti.telescope M a z = 0 := by
    ext n
    rw [TauCeti.telescope_apply, Pi.zero_apply]
    refine (ha.pow n) ?_
    dsimp only
    rw [smul_zero, smul_sub, ← mul_smul, ← pow_succ, hz n, hz (n + 1), sub_self]
  have hz0 : z = 0 :=
    (h.bijective (mem_span_singleton_self a)).1
      (htel.trans (map_zero (TauCeti.telescope M a)).symm)
  calc x = a ^ 0 • z 0 := (hz 0).symm
    _ = 0 := by rw [pow_zero, one_smul, congrFun hz0 0, Pi.zero_apply]

end DerivedComplete

section DerivedCompleteSpanP

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D]

/-- If `D` is derived `(p)`-complete and `frobeniusLift p` is injective, then `D` is `(p)`-adically
complete and separated. -/
theorem DeltaRing.isAdicComplete_span_p_of_isDerivedComplete_of_injective_frobeniusLift
    (hcomp : TauCeti.IsDerivedComplete (span {(p : D)}) D)
    (hinj : Function.Injective (DeltaRing.frobeniusLift p (A := D))) :
    IsAdicComplete (span {(p : D)}) D :=
  IsDerivedComplete.isAdicComplete_span_singleton_of_isSMulRegular
    (DeltaRing.isSMulRegular_natCast_p_of_injective_frobeniusLift hinj) hcomp

/-- Every derived `(p)`-complete perfect `δ`-ring `D` is `(p)`-adically complete and separated. -/
theorem DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete [DeltaRing.IsPerfect p D]
    (hcomp : TauCeti.IsDerivedComplete (span {(p : D)}) D) : IsAdicComplete (span {(p : D)}) D :=
  DeltaRing.isAdicComplete_span_p_of_isDerivedComplete_of_injective_frobeniusLift hcomp
    (DeltaRing.IsPerfect.injective_frobeniusLift p D)

end DerivedCompleteSpanP

/-- For any perfect prism `(D, I)`, the ambient perfect `δ`-ring `D` is `(p)`-adically complete. -/
theorem IsPerfectPrism.isAdicComplete_span_p (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D]
    [DeltaRing p D] (I : Ideal D) [IsPerfectPrism p I] : IsAdicComplete (span {(p : D)}) D :=
  DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete
    ((IsPrism.derivedComplete (p := p) (I := I)).of_le le_sup_left)

/-- For every perfect `𝔽_p`-algebra `S`, `WittVector p S` is a perfect `δ`-ring at `p`. -/
instance WittVector.instIsPerfectDeltaRing (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S]
    [CharP S p] [PerfectRing S p] : DeltaRing.IsPerfect p (WittVector p S) :=
  ⟨by rw [WittVector.frobeniusLift_eq_frobenius]; exact WittVector.frobenius_bijective p S⟩

open scoped PaperLib.RingTheory.Perfectoid in
/-- For every perfect `𝔽_p`-algebra `S`, `(WittVector p S, (p))` is an orientable perfect prism.
-/
instance WittVector.instIsOrientablePerfectPrismSpanP (p : ℕ) [Fact p.Prime] (S : Type*)
    [CommRing S] [CharP S p] [PerfectRing S p] :
    IsOrientablePerfectPrism p (span {(p : WittVector p S)}) where
  toIsPrism := WittVector.instIsPrismSpanP p S
  isPrincipal := ⟨⟨(p : WittVector p S), rfl⟩⟩
  bijective_frobeniusLift := (WittVector.instIsPerfectDeltaRing p S).bijective_frobeniusLift

section WittReconstruction

open scoped PaperLib.RingTheory.Perfectoid

variable (p : ℕ) [Fact p.Prime] (D : Type*) [CommRing D] [DeltaRing p D] [DeltaRing.IsPerfect p D]

/-- **Joyal's Witt reconstruction (bijectivity)**: for every `(p)`-adically complete perfect
`δ`-ring `D`, Joyal's `δ`-lift `D →δ[p] WittVector p (ModP D p)` is bijective. -/
theorem DeltaRing.IsPerfect.bijective_deltaLift_modP [IsAdicComplete (span {(p : D)}) D] :
    Function.Bijective (WittVector.deltaLift p (Ideal.Quotient.mk (span {(p : D)}))) := by
  let q : D →+* ModP D p := Ideal.Quotient.mk (span {(p : D)})
  let g : D →δ[p] WittVector p (ModP D p) := WittVector.deltaLift p q
  -- Step 1: Handle the subsingleton case where both domain and codomain are trivial.
  rcases subsingleton_or_nontrivial D with _ | _
  · have : Subsingleton (ModP D p) := Ideal.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    have : Subsingleton (WittVector p (ModP D p)) :=
      ⟨fun x y ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  let : Fact ¬IsUnit (p : D) := ⟨IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self _)⟩
  -- Step 2: Prove injectivity of `g` via repeated division by `p` and `(p)`-adic separatedness.
  have hinj : Function.Injective g := by
    have hstep {x : D} (hx : g x = 0) : ∃ x₁ : D, x = (p : D) * x₁ ∧ g x₁ = 0 := by
      have hqx : q x = 0 := by
        rw [← WittVector.coeff_zero_deltaLift (p := p) q x]
        change (g x).coeff 0 = 0
        rw [hx, WittVector.zero_coeff]
      obtain ⟨x₁, rfl⟩ := mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqx)
      exact ⟨x₁, rfl, WittVector.eq_zero_of_p_mul_eq_zero _
        (by rw [mul_comm, ← map_natCast g p, ← map_mul, hx])⟩
    have hpow (n : ℕ) : ∀ {x : D}, g x = 0 → (p : D) ^ n ∣ x := by
      induction n with
      | zero => intro _ _; simp
      | succ n ih =>
        intro _ hx
        obtain ⟨x₁, rfl, hx₁⟩ := hstep hx
        exact pow_succ' (p : D) n ▸ mul_dvd_mul_left _ (ih hx₁)
    refine (injective_iff_map_eq_zero g).mpr fun x hx ↦
      IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := span {(p : D)}) (M := D)) x fun n ↦ ?_
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton]
    exact hpow n hx
  -- Step 3: Prove surjectivity of `g` from surjectivity modulo `p` and completeness.
  have hmap : (span {(p : D)}).map g.toRingHom = span {(p : WittVector p (ModP D p))} := by
    rw [map_span, Set.image_singleton, map_natCast]
  have : IsHausdorff ((span {(p : D)}).map g.toRingHom) (WittVector p (ModP D p)) :=
    hmap ▸ inferInstance
  refine ⟨hinj, surjective_of_mk_map_comp_surjective g.toRingHom (I := span {(p : D)}) fun z ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (w.coeff 0)
  refine ⟨x, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, hmap, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  change WittVector.constantCoeff (g.toRingHom x - w) = 0
  rw [map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
  exact sub_eq_zero.mpr ((WittVector.coeff_zero_deltaLift q x).trans hx)

/-- **Joyal's Witt reconstruction isomorphism**: for every `(p)`-adically complete perfect `δ`-ring
`D`, Joyal's `δ`-lift upgrades to `D ≃δ[p] WittVector p (ModP D p)`. -/
noncomputable def DeltaRing.IsPerfect.wittModPEquiv [IsAdicComplete (span {(p : D)}) D] :
    D ≃δ[p] WittVector p (ModP D p) :=
  DeltaRingEquiv.ofBijective (WittVector.deltaLift p (Ideal.Quotient.mk (span {(p : D)})))
    (DeltaRing.IsPerfect.bijective_deltaLift_modP p D)

/-- Explicit definition of `PaperLib.RingTheory.Perfectoid.DeltaRing.IsPerfect.wittModPEquiv` via
`DeltaRingEquiv.ofBijective`. -/
theorem DeltaRing.IsPerfect.wittModPEquiv_def [IsAdicComplete (span {(p : D)}) D] :
    DeltaRing.IsPerfect.wittModPEquiv p D =
      DeltaRingEquiv.ofBijective (WittVector.deltaLift p (Ideal.Quotient.mk (span {(p : D)})))
        (DeltaRing.IsPerfect.bijective_deltaLift_modP p D) := by
  rfl

/-- The underlying `δ`-ring homomorphism of `DeltaRing.IsPerfect.wittModPEquiv` is Joyal's
`δ`-lift `WittVector.deltaLift p (Ideal.Quotient.mk (span {(p : D)}))`. -/
@[simp, grind =]
theorem DeltaRing.IsPerfect.toDeltaRingHom_wittModPEquiv [IsAdicComplete (span {(p : D)}) D] :
    (DeltaRing.IsPerfect.wittModPEquiv p D).toDeltaRingHom =
      WittVector.deltaLift p (Ideal.Quotient.mk (span {(p : D)})) :=
  DeltaRingEquiv.toDeltaRingHom_ofBijective _ _

variable {p D}

/-- The zeroth Witt coordinate of `wittModPEquiv p D x` is the mod-`p` class of `x`. -/
@[simp, grind =]
theorem DeltaRing.IsPerfect.coeff_zero_wittModPEquiv [IsAdicComplete (span {(p : D)}) D]
    (x : D) :
    (DeltaRing.IsPerfect.wittModPEquiv p D x).coeff 0 = Ideal.Quotient.mk (span {(p : D)}) x :=
  WittVector.coeff_zero_deltaLift (Ideal.Quotient.mk (span {(p : D)})) x

/-- Reducing `(wittModPEquiv p D).symm w` modulo `p` recovers `w.coeff 0`. -/
@[simp, grind =]
theorem DeltaRing.IsPerfect.mk_wittModPEquiv_symm [IsAdicComplete (span {(p : D)}) D]
    (w : WittVector p (ModP D p)) :
    Ideal.Quotient.mk (span {(p : D)}) ((DeltaRing.IsPerfect.wittModPEquiv p D).symm w) =
      w.coeff 0 := by
  rw [← DeltaRing.IsPerfect.coeff_zero_wittModPEquiv (p := p) (D := D),
    _root_.DeltaRingEquiv.apply_symm_apply]

/-- The `n`-th ghost component of `wittModPEquiv p D x` is the mod-`p` class of `φ_D^[n] x`. -/
@[simp, grind =]
theorem DeltaRing.IsPerfect.ghostComponent_wittModPEquiv [IsAdicComplete (span {(p : D)}) D]
    (n : ℕ) (x : D) :
    WittVector.ghostComponent n (DeltaRing.IsPerfect.wittModPEquiv p D x) =
      Ideal.Quotient.mk (span {(p : D)}) ((DeltaRing.frobeniusLift p)^[n] x) :=
  WittVector.ghostComponent_deltaLift (Ideal.Quotient.mk (span {(p : D)})) n x

/-- Derived `(p)`-complete variant of `bijective_deltaLift_modP`. -/
theorem DeltaRing.IsPerfect.bijective_deltaLift_modP_of_isDerivedComplete
    (hcomp : TauCeti.IsDerivedComplete (span {(p : D)}) D) :
    Function.Bijective (WittVector.deltaLift p (Ideal.Quotient.mk (span {(p : D)}))) :=
  let : IsAdicComplete (span {(p : D)}) D :=
    DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete hcomp
  DeltaRing.IsPerfect.bijective_deltaLift_modP p D

/-- **Joyal's Witt reconstruction from derived `(p)`-completeness**: for any derived `(p)`-complete
perfect `δ`-ring `D`, Joyal's `δ`-lift upgrades to `D ≃δ[p] WittVector p (ModP D p)`. -/
noncomputable def DeltaRing.IsPerfect.wittModPEquivOfDerivedComplete
    (hcomp : TauCeti.IsDerivedComplete (span {(p : D)}) D) : D ≃δ[p] WittVector p (ModP D p) :=
  let : IsAdicComplete (span {(p : D)}) D :=
    DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete hcomp
  DeltaRing.IsPerfect.wittModPEquiv p D

/-- Explicit characterization of `wittModPEquivOfDerivedComplete`. -/
theorem DeltaRing.IsPerfect.wittModPEquivOfDerivedComplete_def
    (hcomp : TauCeti.IsDerivedComplete (span {(p : D)}) D) :
    (DeltaRing.IsPerfect.wittModPEquivOfDerivedComplete hcomp).toDeltaRingHom =
      WittVector.deltaLift p (Ideal.Quotient.mk (span {(p : D)})) :=
  let : IsAdicComplete (span {(p : D)}) D :=
    DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete hcomp
  DeltaRing.IsPerfect.toDeltaRingHom_wittModPEquiv p D

/-- The zeroth Witt coordinate of `wittModPEquivOfDerivedComplete hcomp x` is the mod-`p` class of
`x`. -/
@[simp, grind =]
theorem DeltaRing.IsPerfect.coeff_zero_wittModPEquivOfDerivedComplete
    (hcomp : TauCeti.IsDerivedComplete (span {(p : D)}) D) (x : D) :
    (DeltaRing.IsPerfect.wittModPEquivOfDerivedComplete hcomp x).coeff 0 =
      Ideal.Quotient.mk (span {(p : D)}) x :=
  let : IsAdicComplete (span {(p : D)}) D :=
    DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete hcomp
  DeltaRing.IsPerfect.coeff_zero_wittModPEquiv x

/-- Reducing `(wittModPEquivOfDerivedComplete hcomp).symm w` modulo `p` recovers `w.coeff 0`. -/
@[simp, grind =]
theorem DeltaRing.IsPerfect.mk_wittModPEquivOfDerivedComplete_symm
    (hcomp : TauCeti.IsDerivedComplete (span {(p : D)}) D) (w : WittVector p (ModP D p)) :
    Ideal.Quotient.mk (span {(p : D)})
        ((DeltaRing.IsPerfect.wittModPEquivOfDerivedComplete hcomp).symm w) = w.coeff 0 :=
  let : IsAdicComplete (span {(p : D)}) D :=
    DeltaRing.IsPerfect.isAdicComplete_span_p_of_isDerivedComplete hcomp
  DeltaRing.IsPerfect.mk_wittModPEquiv_symm w

end WittReconstruction

/-! ### The Bhatt–Scholze correspondence between integral perfectoid rings and perfect prisms -/

section ToPrism

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
  [TauCeti.Perfectoid.IsIntegralPerfectoid p A]

variable (p A) in
/-- **Integral perfectoid to orientable perfect prism**: for any integral perfectoid ring `A` at `p`
with `[Fact ¬IsUnit (p : A)]`, `(WittVector p (PreTilt A p), ker(θ_A))` is an orientable perfect
prism at `p`. -/
instance IsIntegralPerfectoid.instIsOrientablePerfectPrismKerFontaineTheta
    [Fact ¬IsUnit (p : A)] :
    IsOrientablePerfectPrism p (RingHom.ker (WittVector.fontaineTheta A p)) := by
  obtain ⟨ξ, hξ_sub⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := p) (A := A)
  have hξ_ker : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ} := hξ_sub
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ_ker
  have hξ_reg : ξ ∈ (WittVector p (PreTilt A p))⁰ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξ_ker
  have : IsAdicComplete (span {ξ.coeff 0}) (PreTilt A p) :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isAdicComplete_preTilt_of_ker_fontaineTheta_eq_span
      hξ_ker
  have hcomp_adic : IsAdicComplete (span {(p : WittVector p (PreTilt A p)), ξ})
      (WittVector p (PreTilt A p)) := by
    rw [Set.pair_comm, hξ_dist.span_pair_p_eq]
    exact WittVector.isAdicComplete_span_p_teichmuller (ξ.coeff 0)
  have hprism : IsPrism p (span {ξ}) :=
    (isPrism_span_singleton_iff hξ_reg TauCeti.IsDerivedComplete.of_isAdicComplete).mpr
      ((WittVector.deltaRing_isDistinguished_iff ξ).mpr hξ_dist)
  rw [← hξ_ker] at hprism
  exact { toIsOrientablePrism := { toIsPrism := hprism, isPrincipal := ⟨⟨ξ, hξ_sub⟩⟩ }
          bijective_frobeniusLift := (WittVector.instIsPerfectDeltaRing p _).1 }

/-- Combined forward direction of the Bhatt–Scholze correspondence: for any integral perfectoid ring
`A` at `p` with `hp : ¬IsUnit (p : A)`, `(W(A♭), ker θ_A)` is an orientable perfect prism and `θ_A`
induces `W(A♭) ⧸ ker θ_A ≃+* A`. -/
theorem IsIntegralPerfectoid.orientablePerfectPrism_ker_fontaineTheta (hp : ¬IsUnit (p : A)) :
    let : Fact ¬IsUnit (p : A) := ⟨hp⟩
    IsOrientablePerfectPrism p (RingHom.ker (WittVector.fontaineTheta A p)) ∧
      ∃ e : WittVector p (PreTilt A p) ⧸ RingHom.ker (WittVector.fontaineTheta A p) ≃+* A,
        ∀ w, e (Ideal.Quotient.mk _ w) = WittVector.fontaineTheta A p w := by
  let : Fact ¬IsUnit (p : A) := ⟨hp⟩
  exact ⟨inferInstance,
    TauCeti.Perfectoid.IsIntegralPerfectoid.quotientKerFontaineThetaEquiv,
    TauCeti.Perfectoid.IsIntegralPerfectoid.quotientKerFontaineThetaEquiv_mk⟩

end ToPrism

section Helpers

private theorem isDerivedComplete_map_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {J : Ideal R₁} (hJ : TauCeti.IsDerivedComplete J R₁) (e : R₁ ≃+* R₂) :
    TauCeti.IsDerivedComplete (J.map e.toRingHom) R₂ := by
  rw [TauCeti.isDerivedComplete_iff]
  intro f₂ hf₂
  obtain ⟨f₁, hf₁, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hf₂
  let E : (ℕ → R₁) ≃ (ℕ → R₂) := Equiv.piCongrRight fun _ ↦ e.toEquiv
  have hcomm : ⇑(TauCeti.telescope R₂ (e.toRingHom f₁)) ∘ ⇑E =
      ⇑E ∘ ⇑(TauCeti.telescope R₁ f₁) := by
    ext x n
    simp only [Function.comp_apply, TauCeti.telescope_apply, E, Equiv.piCongrRight_apply,
      Pi.map_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, smul_eq_mul, map_sub, map_mul]
  exact (Function.Bijective.of_comp_iff _ E.bijective).mp
    (hcomm ▸ E.bijective.comp (hJ.bijective hf₁))

private theorem isDerivedComplete_span_coeff_zero_of_witt {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] {a : S}
    (hW : TauCeti.IsDerivedComplete (span {WittVector.teichmuller p a}) (WittVector p S)) :
    TauCeti.IsDerivedComplete (span {a}) S := by
  let W := WittVector p S
  let t : W := WittVector.teichmuller p a
  have hrange : LinearMap.range (LinearMap.mulLeft W (p : W)) = span {(p : W)} := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Ideal.mem_span_singleton']
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, mul_comm (p : W) y ▸ hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, mul_comm y (p : W) ▸ hy⟩⟩
  have hQ : TauCeti.IsDerivedComplete (span {t}) (W ⧸ span {(p : W)}) :=
    (hW.quotient_range hW (LinearMap.mulLeft W (p : W))).of_linearEquiv
      (Submodule.quotEquivOfEq _ _ hrange)
  let eP : W ⧸ span {(p : W)} ≃+* S := WittVector.quotientPEquiv
  let E : (ℕ → W ⧸ span {(p : W)}) ≃ (ℕ → S) := Equiv.piCongrRight fun _ ↦ eP.toEquiv
  rw [TauCeti.isDerivedComplete_iff]
  intro f hf
  obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hf
  let w : W := WittVector.teichmuller p c * t
  have hw : w ∈ span {t} := Ideal.mul_mem_left _ _ (mem_span_singleton_self t)
  have hew (q : W ⧸ span {(p : W)}) : eP (w • q) = (c * a) • eP q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hsmul : w • Ideal.Quotient.mk (span {(p : W)}) x =
        Ideal.Quotient.mk (span {(p : W)}) (w * x) := rfl
    have heP_mk (z : W) : eP (Ideal.Quotient.mk (span {(p : W)}) z) = z.coeff 0 := rfl
    rw [hsmul, heP_mk, heP_mk, smul_eq_mul, WittVector.mul_coeff_zero]
    dsimp only [w, t]
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_zero]
  have hcomm : ⇑(TauCeti.telescope S (c * a)) ∘ ⇑E =
      ⇑E ∘ ⇑(TauCeti.telescope (W ⧸ span {(p : W)}) w) := by
    ext x n
    simp only [Function.comp_apply, TauCeti.telescope_apply, E, Equiv.piCongrRight_apply,
      Pi.map_apply, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, map_sub, hew]
  exact (Function.Bijective.of_comp_iff _ E.bijective).mp
    (hcomm ▸ E.bijective.comp (hQ.bijective hw))

end Helpers

section PrismQuotient

/-- In any nontrivial prism `(D, I)`, `(p : D)` is not a unit of `D`. -/
theorem IsPrism.not_isUnit_natCast_p (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D]
    [DeltaRing p D] (I : Ideal D) [IsPrism p I] [Nontrivial D] : ¬IsUnit (p : D) :=
  fun hp ↦ (Ring.jacobson_lt_top D).ne <|
    Ideal.eq_top_of_isUnit_mem _
      (Ideal.jacobson_bot (R := D) ▸ _root_.IsPrism.natCast_p_mem_jacobson p I) hp

/-- In any nontrivial prism `(D, I)`, the prism ideal `I` is proper (`I ≠ ⊤`). -/
theorem IsPrism.ne_top (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D]
    (I : Ideal D) [IsPrism p I] [Nontrivial D] : I ≠ ⊤ :=
  ne_top_of_le_ne_top (Ideal.jacobson_bot (R := D) ▸ (Ring.jacobson_lt_top D).ne)
    (_root_.IsPrism.le_jacobson p I)

/-- In any nontrivial prism `(D, I)`, the Hodge–Tate quotient `D ⧸ I` is nontrivial. -/
theorem IsPrism.nontrivial_quotient (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D]
    [DeltaRing p D] (I : Ideal D) [IsPrism p I] [Nontrivial D] : Nontrivial (D ⧸ I) :=
  Ideal.Quotient.nontrivial_iff.mpr (IsPrism.ne_top p I)

/-- In any prism `(D, I)`, `(p : D ⧸ I)` is a nonunit if and only if `I` is a proper ideal. -/
theorem IsPrism.not_isUnit_natCast_quotient_iff (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D]
    [DeltaRing p D] (I : Ideal D) [IsPrism p I] : ¬IsUnit (p : D ⧸ I) ↔ I ≠ ⊤ := by
  refine ⟨fun hp htop ↦ ?_, fun hne hu ↦ ?_⟩
  · have : Subsingleton (D ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact hp (isUnit_of_subsingleton _)
  · have : Nontrivial (D ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
    have : Nontrivial D := (Ideal.Quotient.mk_surjective (I := I)).nontrivial
    obtain ⟨u, hu_eq⟩ := hu
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : D ⧸ I)
    have h1 : (p : D ⧸ I) * Ideal.Quotient.mk I c = 1 := by rw [hc, ← hu_eq, u.mul_inv]
    have hmemI : 1 - (p : D) * c ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, map_natCast, h1, sub_self]
    have h1_jac : (1 : D) ∈ Ideal.jacobson (⊥ : Ideal D) := by
      simpa only [sub_add_cancel] using (Ideal.jacobson (⊥ : Ideal D)).add_mem
        (_root_.IsPrism.le_jacobson p I hmemI)
        (Ideal.mul_mem_right c _ (_root_.IsPrism.natCast_p_mem_jacobson p I))
    exact (Ring.jacobson_lt_top D).ne <|
      Ideal.eq_top_of_isUnit_mem _ (Ideal.jacobson_bot (R := D) ▸ h1_jac) isUnit_one

/-- In any nontrivial prism `(D, I)`, `(p : D ⧸ I)` is not a unit of `D ⧸ I`. -/
theorem IsPrism.not_isUnit_natCast_quotient (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D]
    [DeltaRing p D] (I : Ideal D) [IsPrism p I] [Nontrivial D] : ¬IsUnit (p : D ⧸ I) :=
  (IsPrism.not_isUnit_natCast_quotient_iff p I).mpr (IsPrism.ne_top p I)

/-- `Fact` instance for `¬IsUnit (p : D ⧸ I)` on the Hodge–Tate quotient of any nontrivial prism. -/
theorem IsPrism.instFactNotIsUnitNatCastQuotient (p : ℕ) [Fact p.Prime] {D : Type*}
    [CommRing D] [DeltaRing p D] (I : Ideal D) [IsPrism p I] [Nontrivial D] :
    Fact ¬IsUnit (p : D ⧸ I) :=
  ⟨IsPrism.not_isUnit_natCast_quotient p I⟩

scoped[PaperLib.RingTheory.Perfectoid]
  attribute [instance] PaperLib.RingTheory.Perfectoid.IsPrism.instFactNotIsUnitNatCastQuotient

end PrismQuotient

section ModPQuotientMap

/-- Canonical ring homomorphism `ModP D p →+* ModP (D ⧸ I) p` reducing `D ⧸ (p)` modulo `I`. -/
def ModP.quotientMap (p : ℕ) {D : Type*} [CommRing D] (I : Ideal D) :
    ModP D p →+* ModP (D ⧸ I) p :=
  _root_.ModP.map p (Ideal.Quotient.mk I)

/-- Explicit definition of `PaperLib.RingTheory.Perfectoid.ModP.quotientMap` via `ModP.map`. -/
theorem ModP.quotientMap_def (p : ℕ) {D : Type*} [CommRing D] (I : Ideal D) :
    ModP.quotientMap p I = _root_.ModP.map p (Ideal.Quotient.mk I) := by
  rfl

/-- Applying `ModP.quotientMap p I` to the mod-`p` class of `x` gives the mod-`p` class of
`Ideal.Quotient.mk I x`. -/
@[simp, grind =]
theorem ModP.quotientMap_mk (p : ℕ) {D : Type*} [CommRing D] (I : Ideal D) (x : D) :
    ModP.quotientMap p I (Ideal.Quotient.mk (span {(p : D)}) x) =
      Ideal.Quotient.mk (span {(p : D ⧸ I)}) (Ideal.Quotient.mk I x) := by
  rw [ModP.quotientMap_def, _root_.ModP.map_mk]

end ModPQuotientMap

section ToPerfectoid

open scoped PaperLib.RingTheory.Perfectoid

variable (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] (I : Ideal D)
  [IsOrientablePerfectPrism p I]

private theorem exists_witt_untilt_model [Nontrivial D] :
    let : Fact ¬IsUnit (p : D) := ⟨IsPrism.not_isUnit_natCast_p p I⟩
    let : IsAdicComplete (span {(p : D)}) D := IsPerfectPrism.isAdicComplete_span_p p I
    let g := DeltaRing.IsPerfect.wittModPEquiv p D
    ∃ d : D, I = span {d} ∧ (g d).IsDistinguished ∧
      IsAdicComplete (span {(g d).coeff 0}) (ModP D p) := by
  let : Fact ¬IsUnit (p : D) := ⟨IsPrism.not_isUnit_natCast_p p I⟩
  let : IsAdicComplete (span {(p : D)}) D := IsPerfectPrism.isAdicComplete_span_p p I
  let S := ModP D p
  let g := DeltaRing.IsPerfect.wittModPEquiv p D
  obtain ⟨d, hd_sub⟩ := (IsOrientablePrism.isPrincipal (p := p) (I := I)).1
  have hd : I = span {d} := hd_sub
  have hprism_d : IsPrism p (span {d}) := by rw [← hd]; infer_instance
  have hξ_dist : (g d).IsDistinguished := (WittVector.deltaRing_isDistinguished_iff (g d)).mp
    ((DeltaRingEquiv.isDistinguished_map_iff g).mpr
      (@_root_.IsPrism.isDistinguished_of_span p _ D _ _ d hprism_d))
  have hD_comp : TauCeti.IsDerivedComplete (span {(p : D)} ⊔ span {d}) D := by
    rw [← hd]; exact IsPrism.derivedComplete (p := p) (I := I)
  have hmap_sup : (span {(p : D)} ⊔ span {d}).map g.toRingEquiv.toRingHom =
      span {(p : WittVector p S), g d} := by
    rw [Ideal.map_sup, map_span, map_span, Set.image_singleton, Set.image_singleton, map_natCast,
      show g.toRingEquiv.toRingHom d = g d from rfl, ← span_insert]
  have hW_comp : TauCeti.IsDerivedComplete (span {(p : WittVector p S), g d}) (WittVector p S) :=
    hmap_sup ▸ isDerivedComplete_map_ringEquiv hD_comp g.toRingEquiv
  have ht_mem : WittVector.teichmuller p ((g d).coeff 0) ∈ span {(p : WittVector p S), g d} := by
    rw [Set.pair_comm, hξ_dist.span_pair_p_eq]
    exact subset_span (by simp)
  have hW_t : TauCeti.IsDerivedComplete (span {WittVector.teichmuller p ((g d).coeff 0)})
      (WittVector p S) := hW_comp.of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht_mem))
  exact ⟨d, hd, hξ_dist,
    IsDerivedComplete.isAdicComplete_span_singleton_of_isReduced
      (isDerivedComplete_span_coeff_zero_of_witt hW_t)⟩

/-- **Orientable perfect prism to integral perfectoid ring**: for any orientable perfect prism
`(D, I)` at `p`, the Hodge–Tate quotient `D ⧸ I` is an integral perfectoid ring at `p`. -/
theorem IsOrientablePerfectPrism.instIsIntegralPerfectoidQuotient :
    TauCeti.Perfectoid.IsIntegralPerfectoid p (D ⧸ I) := by
  rcases subsingleton_or_nontrivial D with _ | _
  · have : Subsingleton (D ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    exact TauCeti.Perfectoid.IsIntegralPerfectoid.of_subsingleton p (D ⧸ I)
  let : Fact ¬IsUnit (p : D) := ⟨IsPrism.not_isUnit_natCast_p p I⟩
  let : IsAdicComplete (span {(p : D)}) D := IsPerfectPrism.isAdicComplete_span_p p I
  let g := DeltaRing.IsPerfect.wittModPEquiv p D
  obtain ⟨d, hd, hξ_dist, hS_adic⟩ := exists_witt_untilt_model p I
  let : IsAdicComplete (span {(g d).coeff 0}) (ModP D p) := hS_adic
  have hperf_Q :
      TauCeti.Perfectoid.IsIntegralPerfectoid p (WittVector p (ModP D p) ⧸ span {g d}) :=
    hξ_dist.isIntegralPerfectoid_quotient (Ideal.le_radical (mem_span_singleton_self _))
  have hmap_I :
      span {g d} = I.map (g.toRingEquiv : D →+* WittVector p (ModP D p)) := by
    rw [hd, map_span, Set.image_singleton, RingEquiv.coe_toRingHom,
      _root_.DeltaRingEquiv.coe_toRingEquiv]
  exact @TauCeti.Perfectoid.IsIntegralPerfectoid.of_ringEquiv p _ _ _ _ _ hperf_Q
    (Ideal.quotientEquiv I (span {g d}) g.toRingEquiv hmap_I).symm

scoped[PaperLib.RingTheory.Perfectoid]
  attribute [instance]
    PaperLib.RingTheory.Perfectoid.IsOrientablePerfectPrism.instIsIntegralPerfectoidQuotient

private noncomputable def modPToPreTiltHom [Nontrivial D] : ModP D p →+* PreTilt (D ⧸ I) p :=
  let : Fact ¬IsUnit (p : D) := ⟨IsPrism.not_isUnit_natCast_p p I⟩
  (Perfection.map p (ModP.quotientMap p I)).comp (PerfectionMap.id p (ModP D p)).equiv.toRingHom

private theorem bijective_modPToPreTiltHom [Nontrivial D] :
    Function.Bijective (modPToPreTiltHom p I) := by
  -- Step 1: Identify `D ⧸ I` with a distinguished Witt quotient `W(ModP D p) ⧸ (ξ)`.
  let : Fact ¬IsUnit (p : D) := ⟨IsPrism.not_isUnit_natCast_p p I⟩
  let : IsAdicComplete (span {(p : D)}) D := IsPerfectPrism.isAdicComplete_span_p p I
  let S := ModP D p
  let g := DeltaRing.IsPerfect.wittModPEquiv p D
  obtain ⟨d, hd, hξ_dist, hS_adic⟩ := exists_witt_untilt_model p I
  let : IsAdicComplete (span {(g d).coeff 0}) S := hS_adic
  let ξ : WittVector p S := g d
  have hξ0_rad : ξ.coeff 0 ∈ (span {ξ.coeff 0}).radical := Ideal.le_radical (by simp)
  have hmap_I : span {ξ} = I.map (g.toRingEquiv : D →+* WittVector p S) := by
    rw [hd, map_span, Set.image_singleton, RingEquiv.coe_toRingHom,
      _root_.DeltaRingEquiv.coe_toRingEquiv]
  let eQuot : D ⧸ I ≃+* WittVector p S ⧸ span {ξ} :=
    Ideal.quotientEquiv I (span {ξ}) g.toRingEquiv hmap_I
  have : Nontrivial S := inferInstance
  let : Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ}) :=
    hξ_dist.fact_not_isUnit_natCast_quotient hξ0_rad
  let modPEquivQuot : ModP (WittVector p S ⧸ span {ξ}) p ≃+* ModP (D ⧸ I) p :=
    Ideal.quotientEquiv (span {(p : WittVector p S ⧸ span {ξ})}) (span {(p : D ⧸ I)}) eQuot.symm
      (by rw [map_span, Set.image_singleton, RingEquiv.coe_toRingHom, map_natCast])
  let preTiltEquivQuot : PreTilt (WittVector p S ⧸ span {ξ}) p ≃+* PreTilt (D ⧸ I) p :=
    Perfection.mapEquiv p modPEquivQuot
  -- Step 2: Compare `modPToPreTiltHom p I` coordinatewise with the transported untilt recovery.
  let eComp := (hξ_dist.preTiltQuotientEquiv hξ0_rad).trans preTiltEquivQuot
  suffices hEq : (modPToPreTiltHom p I : S → PreTilt (D ⧸ I) p) = eComp from hEq ▸ eComp.bijective
  funext s
  apply PreTilt.ext
  intro n
  let r : S := (_root_.frobeniusEquiv S p).symm^[n] s
  have h1 : PreTilt.coeff n (modPToPreTiltHom p I s) = ModP.quotientMap p I r := rfl
  have h2 : PreTilt.coeff n (eComp s) =
      modPEquivQuot (PreTilt.coeff n (hξ_dist.preTiltQuotientEquiv hξ0_rad s)) :=
    Perfection.coeff_mapEquiv modPEquivQuot (hξ_dist.preTiltQuotientEquiv hξ0_rad s) n
  rw [h1, h2, hξ_dist.coeff_preTiltQuotientEquiv hξ0_rad s n]
  conv_lhs =>
    rw [show r = Ideal.Quotient.mk (span {(p : D)}) (g.symm (WittVector.teichmuller p r)) by
        rw [DeltaRing.IsPerfect.mk_wittModPEquiv_symm, WittVector.teichmuller_coeff_zero],
      ModP.quotientMap_mk]
  have heQ : eQuot.symm (Ideal.Quotient.mk (span {ξ}) (WittVector.teichmuller p r)) =
      Ideal.Quotient.mk I (g.symm (WittVector.teichmuller p r)) :=
    eQuot.injective <| by
      rw [eQuot.apply_symm_apply]
      change Ideal.Quotient.mk (span {ξ}) (WittVector.teichmuller p r) =
        Ideal.Quotient.mk (span {ξ}) (g (g.symm (WittVector.teichmuller p r)))
      rw [g.apply_symm_apply]
  change Ideal.Quotient.mk (span {(p : D ⧸ I)})
      (Ideal.Quotient.mk I (g.symm (WittVector.teichmuller p r))) =
    Ideal.Quotient.mk (span {(p : D ⧸ I)})
      (eQuot.symm (Ideal.Quotient.mk (span {ξ}) (WittVector.teichmuller p r)))
  rw [heQ]

/-- **Canonical tilt recovery on orientable perfect prisms**: for any nontrivial orientable perfect
prism `(D, I)` at `p`, `PreTilt (D ⧸ I) p` is canonically isomorphic to `ModP D p`, independently of
any choice of orientation of `I`. -/
noncomputable def IsOrientablePerfectPrism.preTiltQuotientEquiv [Nontrivial D] :
    PreTilt (D ⧸ I) p ≃+* ModP D p :=
  (RingEquiv.ofBijective (modPToPreTiltHom p I) (bijective_modPToPreTiltHom p I)).symm

/-- Explicit characterization of `(IsOrientablePerfectPrism.preTiltQuotientEquiv p I).symm`. -/
theorem IsOrientablePerfectPrism.preTiltQuotientEquiv_symm_def [Nontrivial D] :
    let : Fact ¬IsUnit (p : D) := ⟨IsPrism.not_isUnit_natCast_p p I⟩
    (IsOrientablePerfectPrism.preTiltQuotientEquiv p I).symm.toRingHom =
      (Perfection.map p (ModP.quotientMap p I)).comp
        (PerfectionMap.id p (ModP D p)).equiv.toRingHom := by
  rfl

variable {p I}

/-- The `n`-th pretilt coordinate of `(preTiltQuotientEquiv p I).symm s` is the quotient image of
the `n`-th iterated `p`-th root of `s` in `ModP D p`. -/
@[simp, grind =]
theorem IsOrientablePerfectPrism.coeff_preTiltQuotientEquiv_symm [Nontrivial D]
    (s : ModP D p) (n : ℕ) :
    PreTilt.coeff n ((IsOrientablePerfectPrism.preTiltQuotientEquiv p I).symm s) =
      ModP.quotientMap p I ((powMulEquiv (ModP D p) p).symm^[n] s) := by
  rfl

/-- Reducing `preTiltQuotientEquiv p I y` via `ModP.quotientMap p I` recovers `PreTilt.coeff 0 y`.
-/
@[simp, grind =]
theorem IsOrientablePerfectPrism.quotientMap_preTiltQuotientEquiv [Nontrivial D]
    (y : PreTilt (D ⧸ I) p) :
    ModP.quotientMap p I (IsOrientablePerfectPrism.preTiltQuotientEquiv p I y) =
      PreTilt.coeff 0 y := by
  have h := IsOrientablePerfectPrism.coeff_preTiltQuotientEquiv_symm (p := p) (I := I)
    (IsOrientablePerfectPrism.preTiltQuotientEquiv p I y) 0
  simpa only [Function.iterate_zero_apply, RingEquiv.symm_apply_apply] using h.symm

/-- Untilt formula for `(preTiltQuotientEquiv p I).symm` in `D ⧸ I`. -/
@[simp, grind =]
theorem IsOrientablePerfectPrism.untilt_preTiltQuotientEquiv_symm [Nontrivial D]
    [IsAdicComplete (span {(p : D)}) D] (s : ModP D p) :
    ((IsOrientablePerfectPrism.preTiltQuotientEquiv p I).symm s).untilt =
      Ideal.Quotient.mk I
        ((DeltaRing.IsPerfect.wittModPEquiv p D).symm (WittVector.teichmuller p s)) := by
  let : Fact ¬IsUnit (p : D) := ⟨IsPrism.not_isUnit_natCast_p p I⟩
  have : ExpChar (ModP D p) p := .prime (Fact.out : p.Prime)
  refine Perfection.teichmuller_spec (p := p) (I := span {(p : D ⧸ I)}) fun n ↦ ?_
  let rn : ModP D p := (_root_.frobeniusEquiv (ModP D p) p).symm^[n] s
  refine ⟨Ideal.Quotient.mk I
    ((DeltaRing.IsPerfect.wittModPEquiv p D).symm (WittVector.teichmuller p rn)), ?_, ?_⟩
  · rw [← PreTilt.coeff_def, IsOrientablePerfectPrism.coeff_preTiltQuotientEquiv_symm,
      ← ModP.quotientMap_mk p I, DeltaRing.IsPerfect.mk_wittModPEquiv_symm,
      WittVector.teichmuller_coeff_zero]
    rfl
  · rw [← map_pow, ← map_pow, ← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow _ p s n]
    exact SModEq.refl _

end ToPerfectoid

/-! ### Nontrivial positive and negative witnesses -/

/-- For any nonempty index type `ι`, the free `δ`-ring `FreeDeltaRing p ι` is not perfect. -/
theorem FreeDeltaRing.not_isPerfect (p : ℕ) [Fact p.Prime] {ι : Type*} [Nonempty ι] :
    ¬DeltaRing.IsPerfect p (FreeDeltaRing p ι) := by
  intro hperf
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨P, hP⟩ := DeltaRing.IsPerfect.surjective_frobeniusLift p (FreeDeltaRing p ι)
    (FreeDeltaRing.of p i₀)
  let R := Polynomial (ZMod p)
  let ev : FreeDeltaRing p ι →δ[p] WittVector p R :=
    FreeDeltaRing.liftEquiv.symm fun _ ↦ WittVector.teichmuller p Polynomial.X
  have hev : ev (DeltaRing.frobeniusLift p P) = WittVector.teichmuller p Polynomial.X := by
    rw [hP, FreeDeltaRing.liftEquiv_symm_apply_of]
  rw [ev.map_frobeniusLift,
    RingHom.congr_fun (WittVector.frobeniusLift_eq_frobenius (p := p) (R := R))] at hev
  have hc0 : (ev P).coeff 0 ^ p = Polynomial.X := by
    have h0 := congrArg (fun w : WittVector p R ↦ w.coeff 0) hev
    rwa [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero] at h0
  have hderiv := congrArg Polynomial.derivative hc0
  rw [Polynomial.derivative_pow, Polynomial.derivative_X, CharP.cast_eq_zero, map_zero, zero_mul,
    zero_mul] at hderiv
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
  exact zero_ne_one hderiv

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses for `DeltaRing.IsPerfect`,
`IsPerfectPrism`, and `IsOrientablePerfectPrism`:
1. `(WittVector p (ZMod p), (p))` is a nontrivial orientable perfect prism;
2. `FreeDeltaRing p Unit` is a nontrivial `δ`-ring that is not perfect;
3. on the nontrivial perfect `δ`-ring `WittVector p (ZMod p)`, `(p ^ 2)` is a principal ideal that
   is neither a prism, a perfect prism, nor an orientable perfect prism. -/
theorem exists_nontrivial_orientablePerfectPrism_and_not (p : ℕ) [Fact p.Prime] :
    let W := WittVector p (ZMod p)
    (Nontrivial W ∧ IsOrientablePerfectPrism p (span {(p : W)})) ∧
      (Nontrivial (FreeDeltaRing p Unit) ∧ ¬DeltaRing.IsPerfect p (FreeDeltaRing p Unit)) ∧
      (DeltaRing.IsPerfect p W ∧ (span {(p : W) ^ 2}).IsPrincipal ∧
        ¬IsPrism p (span {(p : W) ^ 2}) ∧ ¬IsPerfectPrism p (span {(p : W) ^ 2}) ∧
        ¬IsOrientablePerfectPrism p (span {(p : W) ^ 2})) := by
  let W := WittVector p (ZMod p)
  have hnot_prism : ¬IsPrism p (span {(p : W) ^ 2}) :=
    (WittVector.exists_isPrism_and_not_isPrism p).2.2.1
  exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, FreeDeltaRing.not_isPerfect p⟩,
    ⟨inferInstance, ⟨⟨(p : W) ^ 2, rfl⟩⟩, hnot_prism,
      fun h ↦ hnot_prism h.toIsPrism, fun h ↦ hnot_prism h.toIsPrism⟩⟩

end PaperLib.RingTheory.Perfectoid
