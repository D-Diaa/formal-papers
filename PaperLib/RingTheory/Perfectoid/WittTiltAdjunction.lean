/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Perfectoid.IntegralPermanence.PreTilt
public import Mathlib.RingTheory.Perfectoid.FontaineTheta

import TauCeti.RingTheory.Perfect.Basic

/-!
# Discrete Witt–Tilt Adjunction and Algebraic Idempotence of Perfect `𝔽_p`-Algebras

Fix a prime `p`. Under standard Lean axioms, this module develops two algebraic pillars on Witt
vectors and perfect characteristic-`p` rings:

1. **Discrete Witt–Tilt Adjunction and Full Faithfulness**:
   for any perfect `𝔽_p`-algebra `A` and any `(p)`-adically complete commutative ring `R` with
   `¬IsUnit (p : R)`, Fontaine's homomorphism `θ_R` induces a natural bijection
   `PaperLib.RingTheory.Perfectoid.WittVector.perfRingHomEquiv`
   (`(WittVector p A →+* R) ≃ (A →+* PreTilt R p)`), and the Witt-vector functor on perfect
   `𝔽_p`-algebras is fully faithful
   (`PaperLib.RingTheory.Perfectoid.WittVector.perfWittRingHomEquiv`,
   `(WittVector p A →+* WittVector p B) ≃ (A →+* B)`).
2. **Algebraic Idempotence of Perfect `𝔽_p`-Algebras**:
   any ring homomorphism `π : A →+* B` from a perfect `𝔽_p`-algebra to a reduced ring has
   idempotent kernel `(RingHom.ker π) ^ 2 = RingHom.ker π`; any surjective `A`-algebra `B` is
   algebraically idempotent (`B ⊗[A] B ≃ₐ[A] B`); and for any perfect `𝔽_p`-algebra `A`,
   `A ⊗[ZMod p] A` is again a perfect `𝔽_p`-algebra with `A ⊗[A ⊗[ZMod p] A] A ≃+* A`.

## Main definitions

* `PaperLib.RingTheory.Perfectoid.WittVector.perfRingHomEquiv`: discrete Witt–tilt adjunction
  `(WittVector p A →+* R) ≃ (A →+* PreTilt R p)`.
* `PaperLib.RingTheory.Perfectoid.WittVector.preTiltWittEquiv`: canonical pretilt recovery
  `PreTilt (WittVector p B) p ≃+* B`.
* `PaperLib.RingTheory.Perfectoid.WittVector.perfWittRingHomEquiv`: full faithfulness of
  `WittVector p` on perfect `𝔽_p`-algebras, `(WittVector p A →+* WittVector p B) ≃ (A →+* B)`.
* `PaperLib.RingTheory.Perfectoid.Algebra.TensorProduct.lmulEquivOfSurjective`,
  `PaperLib.RingTheory.Perfectoid.Algebra.TensorProduct.lmulRingEquivOfSurjective`: algebraic
  idempotence `B ⊗[A] B ≃ₐ[A] B` and `B ⊗[A] B ≃+* B` for surjective `A`-algebras.
* `PaperLib.RingTheory.Perfectoid.PerfectRing.selfTensorIdempotentEquiv`: canonical ring
  isomorphism `B ⊗[B ⊗[ZMod p] B] B ≃+* B` for commutative `ZMod p`-algebras.

## Main results

* `PaperLib.RingTheory.Perfectoid.WittVector.perfRingHomEquiv_symm_def`,
  `PaperLib.RingTheory.Perfectoid.WittVector.perfRingHomEquiv_symm_apply`,
  `PaperLib.RingTheory.Perfectoid.WittVector.coeff_zero_perfRingHomEquiv`,
  `PaperLib.RingTheory.Perfectoid.WittVector.coeff_perfRingHomEquiv`,
  `PaperLib.RingTheory.Perfectoid.WittVector.untilt_perfRingHomEquiv`,
  `PaperLib.RingTheory.Perfectoid.WittVector.perfRingHomEquiv_comp_map`,
  `PaperLib.RingTheory.Perfectoid.WittVector.perfRingHomEquiv_comp_left`: explicit coordinate,
  untilt, and naturality characterizations of the discrete Witt–tilt adjunction.
* `PaperLib.RingTheory.Perfectoid.WittVector.preTiltWittEquiv_def`,
  `PaperLib.RingTheory.Perfectoid.WittVector.preTiltWittEquiv_apply`,
  `PaperLib.RingTheory.Perfectoid.WittVector.coeff_preTiltWittEquiv_symm`,
  `PaperLib.RingTheory.Perfectoid.WittVector.perfWittRingHomEquiv_symm_def`,
  `PaperLib.RingTheory.Perfectoid.WittVector.perfWittRingHomEquiv_symm_apply`,
  `PaperLib.RingTheory.Perfectoid.WittVector.perfWittRingHomEquiv_apply`: explicit evaluation
  formulas for pretilt recovery and full faithfulness of `WittVector p`.
* `PaperLib.RingTheory.Perfectoid.RingHom.ker_sq_eq_ker_of_perfectRing`: kernel idempotence
  `(RingHom.ker π) ^ 2 = RingHom.ker π` for ring homomorphisms from perfect `𝔽_p`-algebras to
  reduced rings.
* `PaperLib.RingTheory.Perfectoid.Algebra.TensorProduct.lmulEquivOfSurjective_def`,
  `PaperLib.RingTheory.Perfectoid.Algebra.TensorProduct.lmulEquivOfSurjective_tmul`,
  `PaperLib.RingTheory.Perfectoid.Algebra.TensorProduct.lmulEquivOfSurjective_symm_apply`:
  characterization lemmas for surjective tensor multiplication equivalences.
* `PaperLib.RingTheory.Perfectoid.PerfectRing.instCharPTensorZMod`,
  `PaperLib.RingTheory.Perfectoid.PerfectRing.instPerfectRingTensorZMod`,
  `PaperLib.RingTheory.Perfectoid.PerfectRing.ker_lmul'_sq_eq_ker`: perfection of
  `A ⊗[ZMod p] A` and idempotence of the diagonal multiplication kernel.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  **209** (2017), no. 2, 329–423, DOI `10.1007/s00222-016-0710-4`.
* P. Scholze and J. Weinstein, *Berkeley Lectures on `p`-adic Geometry*, Annals of Mathematics
  Studies **207**, Princeton University Press, Princeton, NJ, 2020,
  DOI `10.23943/princeton/9780691202082.001.0001`, ISBN `978-0-691-20209-9`, MR4446467.
* M. Hazewinkel, *Witt vectors. Part 1*, in *Handbook of Algebra*, Vol. 6, Elsevier, 2009,
  pp. 319–472, DOI `10.1016/s1570-7954(08)00207-6`, ISBN `978-0-444-53257-2`.

## Tags

Witt vectors, pretilt, Fontaine theta, adjunction, perfect ring, algebraic idempotence
-/

public section

open Ideal
open scoped TensorProduct

namespace PaperLib.RingTheory.Perfectoid

/-! ### Part 1: Discrete Witt–Tilt Adjunction and Full Faithfulness -/

section PerfAdjunction

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
  {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]

local notation "𝕎" => _root_.WittVector p

private lemma quotientPEquiv_ideal_mk (w : 𝕎 A) :
    quotientPEquiv (p := p) (k := A) (Ideal.Quotient.mk (span {(p : 𝕎 A)}) w) = w.coeff 0 :=
  quotientPEquiv_mk w

private lemma quotientPEquiv_symm_apply (a : A) :
    (quotientPEquiv (p := p) (k := A)).symm a =
      Ideal.Quotient.mk (span {(p : 𝕎 A)}) (teichmuller p a) := by
  apply (quotientPEquiv (p := p) (k := A)).injective
  rw [RingEquiv.apply_symm_apply, quotientPEquiv_ideal_mk, teichmuller_coeff_zero]

private noncomputable def perfRingHomToFun (f : 𝕎 A →+* R) : A →+* PreTilt R p :=
  Perfection.lift p A (ModP R p)
    ((ModP.map p f).comp (quotientPEquiv (p := p) (k := A)).symm.toRingHom)

private lemma coeff_perfRingHomToFun (f : 𝕎 A →+* R) (a : A) (n : ℕ) :
    PreTilt.coeff n (perfRingHomToFun f a) =
      Ideal.Quotient.mk (span {(p : R)})
        (f (teichmuller p ((_root_.frobeniusEquiv A p).symm^[n] a))) := by
  change ((ModP.map p f).comp (quotientPEquiv (p := p) (k := A)).symm.toRingHom)
      (((_root_.frobeniusEquiv A p).symm : A →+* A)^[n] a) = _
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, quotientPEquiv_symm_apply,
    ModP.map_mk]
  rfl

variable [IsAdicComplete (span {(p : R)}) R]

private lemma untilt_perfRingHomToFun (f : 𝕎 A →+* R) (a : A) :
    (perfRingHomToFun f a).untilt = f (teichmuller p a) := by
  have : ExpChar A p := .prime (Fact.out : p.Prime)
  refine Perfection.teichmuller_spec (p := p) (I := span {(p : R)}) fun n ↦ ?_
  refine ⟨f (teichmuller p ((_root_.frobeniusEquiv A p).symm^[n] a)),
    (coeff_perfRingHomToFun f a n).symm, ?_⟩
  rw [← map_pow, ← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow A p a n]

/-- **Discrete Witt–Tilt Adjunction**: for a perfect `𝔽_p`-algebra `A` and a `(p)`-adically complete
commutative ring `R` with `¬IsUnit (p : R)`, ring homomorphisms `WittVector p A →+* R` correspond
bijectively to ring homomorphisms `A →+* PreTilt R p`, with inverse `g ↦ θ_R ∘ W(g)`. -/
noncomputable def WittVector.perfRingHomEquiv : (𝕎 A →+* R) ≃ (A →+* PreTilt R p) where
  toFun := perfRingHomToFun
  invFun g := (fontaineTheta R p).comp (_root_.WittVector.map g)
  left_inv f := by
    ext w
    -- Step 1: reduce equality in the `(p)`-adically separated ring `R` to quotients `R / (p^n)`.
    apply (IsHausdorff.eq_iff_smodEq (I := span {(p : R)})).mpr fun n ↦ ?_
    rw [smul_eq_mul, Ideal.mul_top]
    let qR := Ideal.Quotient.mk (span {(p : R)} ^ n)
    suffices hq : qR.comp ((fontaineTheta R p).comp (_root_.WittVector.map (perfRingHomToFun f))) =
        qR.comp f by
      exact SModEq.idealQuotientMk.mpr (RingHom.congr_fun hq w)
    -- Step 2: homomorphisms out of `W(A)` into a `p`-power torsion ring agree on Teichmüller lifts.
    refine eq_of_apply_teichmuller_eq _ _ ⟨n, ?_⟩ fun a ↦ ?_
    · rw [← map_natCast qR, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (mem_span_singleton_self _) n
    · simp only [RingHom.comp_apply, _root_.WittVector.map_teichmuller, fontaineTheta_teichmuller,
        untilt_perfRingHomToFun]
  right_inv g := Perfection.hom_ext p fun a ↦ by
    change PreTilt.coeff 0
        (perfRingHomToFun ((fontaineTheta R p).comp (_root_.WittVector.map g)) a) =
      PreTilt.coeff 0 (g a)
    rw [coeff_perfRingHomToFun, Function.iterate_zero_apply, RingHom.comp_apply,
      _root_.WittVector.map_teichmuller, mk_fontaineTheta, teichmuller_coeff_zero]

/-- Unfolding characterization of `WittVector.perfRingHomEquiv.symm`. -/
theorem WittVector.perfRingHomEquiv_symm_def (g : A →+* PreTilt R p) :
    WittVector.perfRingHomEquiv.symm g = (fontaineTheta R p).comp (_root_.WittVector.map g) := by
  rfl

/-- Evaluating `WittVector.perfRingHomEquiv.symm g` at `w` gives `θ_R (WittVector.map g w)`. -/
@[simp, grind =]
theorem WittVector.perfRingHomEquiv_symm_apply (g : A →+* PreTilt R p) (w : 𝕎 A) :
    WittVector.perfRingHomEquiv.symm g w = fontaineTheta R p (_root_.WittVector.map g w) := by
  rfl

/-- The zeroth pretilt coordinate of `perfRingHomEquiv f a` is the mod-`p` reduction of
`f (teichmuller p a)`. -/
@[grind =]
theorem WittVector.coeff_zero_perfRingHomEquiv (f : 𝕎 A →+* R) (a : A) :
    PreTilt.coeff 0 (WittVector.perfRingHomEquiv f a) =
      Ideal.Quotient.mk (span {(p : R)}) (f (teichmuller p a)) := by
  change PreTilt.coeff 0 (perfRingHomToFun f a) = _
  simpa only [Function.iterate_zero_apply] using coeff_perfRingHomToFun f a 0

/-- The `n`-th pretilt coordinate of `perfRingHomEquiv f a` is the mod-`p` reduction of
`f (teichmuller p (Frob^{-n} a))`. -/
@[simp, grind =]
theorem WittVector.coeff_perfRingHomEquiv (f : 𝕎 A →+* R) (a : A) (n : ℕ) :
    PreTilt.coeff n (WittVector.perfRingHomEquiv f a) =
      Ideal.Quotient.mk (span {(p : R)})
        (f (teichmuller p ((_root_.frobeniusEquiv A p).symm^[n] a))) :=
  coeff_perfRingHomToFun f a n

/-- The untilt of `perfRingHomEquiv f a` equals `f (teichmuller p a)`. -/
@[simp, grind =]
theorem WittVector.untilt_perfRingHomEquiv (f : 𝕎 A →+* R) (a : A) :
    (WittVector.perfRingHomEquiv f a).untilt = f (teichmuller p a) :=
  untilt_perfRingHomToFun f a

/-- Naturality of `WittVector.perfRingHomEquiv` in the perfect `𝔽_p`-algebra argument `A`. -/
theorem WittVector.perfRingHomEquiv_comp_map {A' : Type*} [CommRing A'] [CharP A' p]
    [PerfectRing A' p] (φ : A' →+* A) (f : 𝕎 A →+* R) :
    WittVector.perfRingHomEquiv (f.comp (_root_.WittVector.map φ)) =
      (WittVector.perfRingHomEquiv f).comp φ :=
  Perfection.hom_ext p fun a' ↦ by
    change PreTilt.coeff 0 (WittVector.perfRingHomEquiv (f.comp (_root_.WittVector.map φ)) a') =
      PreTilt.coeff 0 (WittVector.perfRingHomEquiv f (φ a'))
    rw [WittVector.coeff_zero_perfRingHomEquiv, WittVector.coeff_zero_perfRingHomEquiv,
      RingHom.comp_apply, _root_.WittVector.map_teichmuller]

/-- Naturality of `WittVector.perfRingHomEquiv` in the `(p)`-adically complete target `R`. -/
theorem WittVector.perfRingHomEquiv_comp_left {R' : Type*} [CommRing R']
    [IsAdicComplete (span {(p : R')}) R'] [Fact ¬IsUnit (p : R')]
    (ψ : R →+* R') (f : 𝕎 A →+* R) :
    WittVector.perfRingHomEquiv (ψ.comp f) =
      (Perfection.map p (ModP.map p ψ)).comp (WittVector.perfRingHomEquiv f) :=
  Perfection.hom_ext p fun a ↦ by
    change PreTilt.coeff 0 (WittVector.perfRingHomEquiv (ψ.comp f) a) =
      ModP.map p ψ (PreTilt.coeff 0 (WittVector.perfRingHomEquiv f a))
    rw [WittVector.coeff_zero_perfRingHomEquiv, WittVector.coeff_zero_perfRingHomEquiv,
      ModP.map_mk, RingHom.comp_apply]

end PerfAdjunction

section FullFaithfulness

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CharP A p] [PerfectRing A p]
  [CommRing B] [CharP B p] [PerfectRing B p]

local notation "𝕎" => _root_.WittVector p

omit [PerfectRing B p] in
private lemma frobenius_iterate_perfection_coeff (y : Perfection B p) (n : ℕ) :
    ((_root_.frobenius B p : B → B)^[n]) (Perfection.coeff B p n y) =
      Perfection.coeff B p 0 y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, frobenius_def, Perfection.coeff_pow_p' y k, ih]

/-- Canonical ring isomorphism `PreTilt (WittVector p B) p ≃+* B` for a perfect `𝔽_p`-algebra `B`
when `(p : WittVector p B)` is not a unit. -/
noncomputable def WittVector.preTiltWittEquiv [Fact ¬IsUnit (p : 𝕎 B)] :
    PreTilt (𝕎 B) p ≃+* B :=
  (Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B))).trans
    (PerfectionMap.id p B).equiv.symm

/-- Unfolding characterization of `WittVector.preTiltWittEquiv`. -/
theorem WittVector.preTiltWittEquiv_def [Fact ¬IsUnit (p : 𝕎 B)] :
    WittVector.preTiltWittEquiv (p := p) (B := B) =
      (Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B))).trans
        (PerfectionMap.id p B).equiv.symm := by
  rfl

/-- Evaluating `WittVector.preTiltWittEquiv` on `x` extracts the zeroth coordinate via
`quotientPEquiv`. -/
@[simp, grind =]
theorem WittVector.preTiltWittEquiv_apply [Fact ¬IsUnit (p : 𝕎 B)] (x : PreTilt (𝕎 B) p) :
    WittVector.preTiltWittEquiv x = quotientPEquiv (PreTilt.coeff 0 x) := by
  change ((PerfectionMap.id p B).equiv.symm
      (Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B)) x)) = _
  rw [RingEquiv.symm_apply_eq]
  apply Perfection.ext
  intro n
  have h0 :
      Perfection.coeff B p 0 ((PerfectionMap.id p B).equiv (quotientPEquiv (PreTilt.coeff 0 x))) =
        quotientPEquiv (PreTilt.coeff 0 x) := rfl
  have h1 : Perfection.coeff B p 0 (Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B)) x) =
      quotientPEquiv (PreTilt.coeff 0 x) :=
    Perfection.coeff_mapEquiv (quotientPEquiv (p := p) (k := B)) x 0
  have hinj : Function.Injective ((_root_.frobenius B p : B → B)^[n]) :=
    ((_root_.frobeniusEquiv B p).injective).iterate n
  exact hinj (by
    rw [frobenius_iterate_perfection_coeff, frobenius_iterate_perfection_coeff, h0, h1])

/-- Evaluating `WittVector.preTiltWittEquiv.symm b` at coordinate `n` yields the mod-`p` class of
`teichmuller p (Frob^{-n} b)`. -/
@[simp, grind =]
theorem WittVector.coeff_preTiltWittEquiv_symm [Fact ¬IsUnit (p : 𝕎 B)] (b : B) (n : ℕ) :
    PreTilt.coeff n (WittVector.preTiltWittEquiv.symm b) =
      Ideal.Quotient.mk (span {(p : 𝕎 B)})
        (teichmuller p ((_root_.frobeniusEquiv B p).symm^[n] b)) := by
  apply (quotientPEquiv (p := p) (k := B)).injective
  rw [quotientPEquiv_ideal_mk, teichmuller_coeff_zero]
  have h1 : quotientPEquiv (PreTilt.coeff n (WittVector.preTiltWittEquiv.symm b)) =
      Perfection.coeff B p n (Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B))
        (WittVector.preTiltWittEquiv.symm b)) :=
    (Perfection.coeff_mapEquiv (quotientPEquiv (p := p) (k := B))
      (WittVector.preTiltWittEquiv.symm b) n).symm
  have h2 : Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B))
      (WittVector.preTiltWittEquiv.symm b) = (PerfectionMap.id p B).equiv b := by
    change (Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B)))
      ((Perfection.mapEquiv p (quotientPEquiv (p := p) (k := B))).symm
        ((PerfectionMap.id p B).equiv b)) = _
    exact RingEquiv.apply_symm_apply _ _
  rw [h1, h2]
  rfl

private lemma fontaineTheta_comp_map_preTiltWittEquiv_symm [Fact ¬IsUnit (p : 𝕎 B)] :
    (fontaineTheta (𝕎 B) p).comp
        (_root_.WittVector.map (WittVector.preTiltWittEquiv (p := p) (B := B)).symm.toRingHom) =
      RingHom.id (𝕎 B) := by
  have h1 : WittVector.perfRingHomEquiv (R := 𝕎 B) (RingHom.id (𝕎 B)) =
      WittVector.preTiltWittEquiv.symm.toRingHom :=
    Perfection.hom_ext p fun b ↦ by
      change PreTilt.coeff 0 (WittVector.perfRingHomEquiv (RingHom.id (𝕎 B)) b) =
        PreTilt.coeff 0 (WittVector.preTiltWittEquiv.symm b)
      rw [WittVector.coeff_zero_perfRingHomEquiv, WittVector.coeff_preTiltWittEquiv_symm,
        Function.iterate_zero_apply, RingHom.id_apply]
  have h2 : WittVector.perfRingHomEquiv.symm
      (WittVector.perfRingHomEquiv (R := 𝕎 B) (RingHom.id (𝕎 B))) = RingHom.id (𝕎 B) :=
    WittVector.perfRingHomEquiv.symm_apply_apply _
  rw [h1, WittVector.perfRingHomEquiv_symm_def] at h2
  exact h2

/-- **Full faithfulness of `WittVector p` on perfect `𝔽_p`-algebras**: every ring homomorphism
`WittVector p A →+* WittVector p B` is uniquely of the form `WittVector.map g` for a ring
homomorphism `g : A →+* B`. -/
noncomputable def WittVector.perfWittRingHomEquiv : (𝕎 A →+* 𝕎 B) ≃ (A →+* B) where
  toFun f :=
    (quotientPEquiv (p := p) (k := B)).toRingHom.comp
      ((ModP.map p f).comp (quotientPEquiv (p := p) (k := A)).symm.toRingHom)
  invFun := _root_.WittVector.map
  left_inv f := by
    rcases subsingleton_or_nontrivial B with _ | _
    · have : Subsingleton (𝕎 B) :=
        (_root_.WittVector.teichmullerCoeff_injective (p := p) (R := B)).subsingleton
      exact RingHom.ext fun _ ↦ Subsingleton.elim _ _
    · -- Step 1: for nontrivial `B`, `p` is not a unit in `W(B)`, enabling the Witt–tilt adjunction.
      have hpB : ¬IsUnit (p : 𝕎 B) := fun h ↦ by
        have h0 : IsUnit (0 : B) := by
          simpa only [constantCoeff_apply, coeff_p_zero] using
            h.map (constantCoeff (p := p) (R := B))
        exact not_isUnit_zero h0
      let : Fact ¬IsUnit (p : 𝕎 B) := ⟨hpB⟩
      let g : A →+* B :=
        (quotientPEquiv (p := p) (k := B)).toRingHom.comp
          ((ModP.map p f).comp (quotientPEquiv (p := p) (k := A)).symm.toRingHom)
      -- Step 2: match the adjoint of `f` with `preTiltWittEquiv.symm ∘ g`.
      have hcomp : WittVector.perfRingHomEquiv (R := 𝕎 B) f =
          WittVector.preTiltWittEquiv.symm.toRingHom.comp g :=
        Perfection.hom_ext p fun a ↦ by
          change PreTilt.coeff 0 (WittVector.perfRingHomEquiv f a) =
            PreTilt.coeff 0 (WittVector.preTiltWittEquiv.symm (g a))
          rw [WittVector.coeff_zero_perfRingHomEquiv, WittVector.coeff_preTiltWittEquiv_symm,
            Function.iterate_zero_apply]
          apply (quotientPEquiv (p := p) (k := B)).injective
          rw [quotientPEquiv_ideal_mk, quotientPEquiv_ideal_mk, teichmuller_coeff_zero]
          change (f (teichmuller p a)).coeff 0 =
            quotientPEquiv (ModP.map p f (quotientPEquiv.symm a))
          rw [quotientPEquiv_symm_apply, ModP.map_mk, quotientPEquiv_ideal_mk]
      have hmap : _root_.WittVector.map (p := p) (WittVector.preTiltWittEquiv.symm.toRingHom.comp g)
          = (_root_.WittVector.map WittVector.preTiltWittEquiv.symm.toRingHom).comp
              (_root_.WittVector.map g) := by
        ext w n; rfl
      -- Step 3: conclude `W(g) = f` via `θ_{W(B)} ∘ W(preTiltWittEquiv.symm) = id`.
      calc
        _root_.WittVector.map g = (RingHom.id (𝕎 B)).comp (_root_.WittVector.map g) := rfl
        _ = ((fontaineTheta (𝕎 B) p).comp
              (_root_.WittVector.map WittVector.preTiltWittEquiv.symm.toRingHom)).comp
              (_root_.WittVector.map g) := by rw [fontaineTheta_comp_map_preTiltWittEquiv_symm]
        _ = (fontaineTheta (𝕎 B) p).comp
              (_root_.WittVector.map (WittVector.perfRingHomEquiv (R := 𝕎 B) f)) := by
            rw [RingHom.comp_assoc, ← hmap, ← hcomp]
        _ = f := WittVector.perfRingHomEquiv.left_inv f
  right_inv g := RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      quotientPEquiv_symm_apply, ModP.map_mk, _root_.WittVector.map_teichmuller]
    rw [quotientPEquiv_ideal_mk, teichmuller_coeff_zero]

/-- Unfolding characterization of `WittVector.perfWittRingHomEquiv.symm`. -/
theorem WittVector.perfWittRingHomEquiv_symm_def (g : A →+* B) :
    WittVector.perfWittRingHomEquiv.symm g = _root_.WittVector.map g := by
  rfl

/-- Applying `WittVector.perfWittRingHomEquiv.symm` returns `WittVector.map g`. -/
@[simp, grind =]
theorem WittVector.perfWittRingHomEquiv_symm_apply (g : A →+* B) (w : 𝕎 A) :
    WittVector.perfWittRingHomEquiv.symm g w = _root_.WittVector.map g w := by
  rfl

/-- Applying `WittVector.perfWittRingHomEquiv f` to `a` extracts the zeroth Witt coordinate of
`f (teichmuller p a)`. -/
@[simp, grind =]
theorem WittVector.perfWittRingHomEquiv_apply (f : 𝕎 A →+* 𝕎 B) (a : A) :
    WittVector.perfWittRingHomEquiv f a = (f (teichmuller p a)).coeff 0 := by
  change quotientPEquiv (ModP.map p f (quotientPEquiv.symm a)) = _
  rw [quotientPEquiv_symm_apply, ModP.map_mk, quotientPEquiv_ideal_mk]

end FullFaithfulness

/-! ### Part 2: Algebraic Idempotence of Surjections Between Perfect `𝔽_p`-Algebras -/

/-- For any ring homomorphism `π : A →+* B` from a perfect `𝔽_p`-algebra `A` to a reduced ring `B`,
the kernel ideal is idempotent: `(RingHom.ker π) ^ 2 = RingHom.ker π`. -/
theorem RingHom.ker_sq_eq_ker_of_perfectRing {p : ℕ} [hp : Fact p.Prime] {A B : Type*} [CommRing A]
    [CharP A p] [PerfectRing A p] [CommRing B] [IsReduced B] (π : A →+* B) :
    (RingHom.ker π) ^ 2 = RingHom.ker π := by
  refine le_antisymm (Ideal.pow_le_self (by norm_num)) fun x hx ↦ ?_
  let y : A := (_root_.frobeniusEquiv A p).symm x
  have hyp : y ^ p = x := frobeniusEquiv_symm_pow_p A p x
  have hy_ker : y ∈ RingHom.ker π := by
    rw [RingHom.mem_ker]
    refine IsNilpotent.eq_zero ⟨p, ?_⟩
    rw [← map_pow, hyp]
    exact RingHom.mem_ker.mp hx
  have hp2 : 2 ≤ p := hp.out.two_le
  have hx_mul : x = y * y ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p), hyp]
  rw [sq, hx_mul]
  exact Ideal.mul_mem_mul hy_ker (Ideal.pow_mem_of_mem _ hy_ker (p - 1) (by omega))

section SurjectiveTensorIdempotence

open _root_.Algebra.TensorProduct

/-- Every surjective `A`-algebra `B` is algebraically idempotent: multiplication induces an
`A`-algebra isomorphism `B ⊗[A] B ≃ₐ[A] B` with inverse `b ↦ 1 ⊗ₜ b`. -/
def Algebra.TensorProduct.lmulEquivOfSurjective {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hsurj : Function.Surjective (algebraMap A B)) : B ⊗[A] B ≃ₐ[A] B :=
  AlgEquiv.ofAlgHom (lmul' A) includeRight lmul'_comp_includeRight <|
    AlgHom.ext fun x ↦ x.inductionOn
      (fun b₁ b₂ ↦ by
        obtain ⟨a, rfl⟩ := hsurj b₁
        change (1 : B) ⊗ₜ[A] (algebraMap A B a * b₂) = algebraMap A B a ⊗ₜ[A] b₂
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one])
      (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])

/-- Unfolding characterization of `Algebra.TensorProduct.lmulEquivOfSurjective`. -/
theorem Algebra.TensorProduct.lmulEquivOfSurjective_def {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hsurj : Function.Surjective (algebraMap A B)) :
    (Algebra.TensorProduct.lmulEquivOfSurjective hsurj).toAlgHom = lmul' A := by
  rfl

/-- Evaluating `lmulEquivOfSurjective hsurj` on a pure tensor `b₁ ⊗ₜ b₂` yields `b₁ * b₂`. -/
@[simp, grind =]
theorem Algebra.TensorProduct.lmulEquivOfSurjective_tmul {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hsurj : Function.Surjective (algebraMap A B)) (b₁ b₂ : B) :
    Algebra.TensorProduct.lmulEquivOfSurjective hsurj (b₁ ⊗ₜ[A] b₂) = b₁ * b₂ := by
  rfl

/-- Evaluating `(lmulEquivOfSurjective hsurj).symm` on `b` yields `1 ⊗ₜ b`. -/
@[simp, grind =]
theorem Algebra.TensorProduct.lmulEquivOfSurjective_symm_apply {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] (hsurj : Function.Surjective (algebraMap A B)) (b : B) :
    (Algebra.TensorProduct.lmulEquivOfSurjective hsurj).symm b = 1 ⊗ₜ[A] b := by
  rfl

/-- Ring-equivalence form of algebraic idempotence `B ⊗[A] B ≃+* B` for a surjective `A`-algebra
`B`. -/
def Algebra.TensorProduct.lmulRingEquivOfSurjective {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hsurj : Function.Surjective (algebraMap A B)) : B ⊗[A] B ≃+* B :=
  (Algebra.TensorProduct.lmulEquivOfSurjective hsurj).toRingEquiv

end SurjectiveTensorIdempotence

section SelfTensor

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [Algebra (ZMod p) A]

/-- If `A` has characteristic `p` (`p` prime) and is a `ZMod p`-algebra, then `A ⊗[ZMod p] A` has
characteristic `p`. -/
theorem PerfectRing.instCharPTensorZMod : CharP (A ⊗[ZMod p] A) p := by
  have : Nontrivial A := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have : Nontrivial (A ⊗[ZMod p] A) :=
    (_root_.Algebra.TensorProduct.lmul' (ZMod p) (S := A)).toRingHom.domain_nontrivial
  refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
  rw [← map_natCast (algebraMap (ZMod p) (A ⊗[ZMod p] A)), CharP.cast_eq_zero (ZMod p) p, map_zero]

variable [PerfectRing A p]

private noncomputable def frobeniusZModAlgEquiv : A ≃ₐ[ZMod p] A :=
  { _root_.frobeniusEquiv A p with
    commutes' := fun c ↦ by
      change (algebraMap (ZMod p) A c) ^ p = algebraMap (ZMod p) A c
      rw [← map_pow, ZMod.pow_card] }

/-- If `A` is a perfect `𝔽_p`-algebra, then `A ⊗[ZMod p] A` is also a perfect `𝔽_p`-algebra. -/
theorem PerfectRing.instPerfectRingTensorZMod :
    let : CharP (A ⊗[ZMod p] A) p := PerfectRing.instCharPTensorZMod (p := p) (A := A)
    PerfectRing (A ⊗[ZMod p] A) p := by
  let : CharP (A ⊗[ZMod p] A) p := PerfectRing.instCharPTensorZMod (p := p) (A := A)
  have : ExpChar (A ⊗[ZMod p] A) p := .prime hp.out
  let e : A ⊗[ZMod p] A ≃ₐ[ZMod p] A ⊗[ZMod p] A :=
    _root_.Algebra.TensorProduct.congr (frobeniusZModAlgEquiv (p := p) (A := A))
      (frobeniusZModAlgEquiv (p := p) (A := A))
  have he : ∀ x : A ⊗[ZMod p] A, frobenius (A ⊗[ZMod p] A) p x = e x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change (a ⊗ₜ[ZMod p] b) ^ p = (a ^ p) ⊗ₜ[ZMod p] (b ^ p)
      rw [_root_.Algebra.TensorProduct.tmul_pow]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hbij : Function.Bijective (frobenius (A ⊗[ZMod p] A) p) := by
    have hfun : (frobenius (A ⊗[ZMod p] A) p : A ⊗[ZMod p] A → A ⊗[ZMod p] A) = e := funext he
    exact hfun ▸ e.bijective
  exact ⟨hbij.injective, hbij.surjective⟩

/-- For any perfect `𝔽_p`-algebra `A`, the kernel of multiplication `A ⊗[ZMod p] A →+* A` is
idempotent: `(ker μ) ^ 2 = ker μ`. -/
theorem PerfectRing.ker_lmul'_sq_eq_ker :
    (RingHom.ker (_root_.Algebra.TensorProduct.lmul' (ZMod p) (S := A)).toRingHom) ^ 2 =
      RingHom.ker (_root_.Algebra.TensorProduct.lmul' (ZMod p) (S := A)).toRingHom := by
  let : CharP (A ⊗[ZMod p] A) p := PerfectRing.instCharPTensorZMod (p := p) (A := A)
  let : PerfectRing (A ⊗[ZMod p] A) p := PerfectRing.instPerfectRingTensorZMod (p := p) (A := A)
  have : IsReduced A := TauCeti.isReduced_of_perfectRing A p
  exact RingHom.ker_sq_eq_ker_of_perfectRing (p := p)
    (_root_.Algebra.TensorProduct.lmul' (ZMod p) (S := A)).toRingHom

end SelfTensor

/-- For any commutative `ZMod p`-algebra `B` viewed as an `(B ⊗[ZMod p] B)`-algebra via
multiplication `lmul'`, we have the canonical ring isomorphism `B ⊗[B ⊗[ZMod p] B] B ≃+* B`. -/
def PerfectRing.selfTensorIdempotentEquiv (p : ℕ) (B : Type*) [CommRing B] [Algebra (ZMod p) B] :
    let : Algebra (B ⊗[ZMod p] B) B :=
      (_root_.Algebra.TensorProduct.lmul' (ZMod p) (S := B)).toRingHom.toAlgebra
    B ⊗[B ⊗[ZMod p] B] B ≃+* B :=
  let : Algebra (B ⊗[ZMod p] B) B :=
    (_root_.Algebra.TensorProduct.lmul' (ZMod p) (S := B)).toRingHom.toAlgebra
  Algebra.TensorProduct.lmulRingEquivOfSurjective fun b ↦
    ⟨b ⊗ₜ[ZMod p] 1, by
      change _root_.Algebra.TensorProduct.lmul' (ZMod p) (b ⊗ₜ[ZMod p] 1) = b
      rw [_root_.Algebra.TensorProduct.lmul'_apply_tmul, mul_one]⟩

end PaperLib.RingTheory.Perfectoid
