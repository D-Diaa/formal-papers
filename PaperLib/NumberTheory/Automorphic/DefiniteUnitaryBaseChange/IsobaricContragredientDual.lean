/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs
public import PaperLib.NumberTheory.Automorphic.SatakeMultiplicity
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import PaperLib.NumberTheory.Automorphic.SphericalSatake.SchubertCosets
import PaperLib.NumberTheory.Automorphic.SphericalSatake.CartanTranspose
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.FiniteAdele
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adelic Conjugate-Contragredient Cuspidality and Shifted Satake Polynomial Duality

This module establishes the automorphic and local spherical foundations for conjugate-self-dual
representations of general linear groups over CM number fields:

1. **CM prime conjugation and lifted bad places**: for a number field $E$ with maximal totally real
   subfield $E^+$, defines the lifted finite set `liftBadPlaces E S₀` of primes of $\mathcal{O}_E$
   lying above $S_0$, and when $E$ is a CM field defines the involutive prime conjugation
   `conjPrime E` induced by `IsCMField.ringOfIntegersComplexConj E`, proving contraction invariance,
   Galois action compatibility, ideal norm preservation $N(\bar{w}) = N(w)$, and stability of
   `liftBadPlaces E S₀`.
2. **Adelic Cartan–Weyl contragredient and CM-conjugate cuspidality**: constructs the involutive
   Cartan–Weyl automorphism `cartanWeylGL` ($g \mapsto w_0 (g^{-1})^{\mathsf{T}} w_0$), the
   contragredient representation `contragredientContRep`, the adelic CM conjugation `cmConjGL`,
   `cmConjHeckeChar`, `cmConjContRep`, and their composite `cmConjContragredientContRep`, proving
   invariance of `IsUnitaryCuspidalAutomorphicRep` and exact transport of
   `HasUnramifiedSatakeParameter` ($\alpha \mapsto \alpha^{-1}$ at $\bar{w}$).
3. **Shifted and concatenated Satake polynomial identities**: establishes multiplicativity of
   `unramifiedSatakeInvPoly` under `Fin.append`, polynomial scaling compatibility
   $\prod_j (1 - c \alpha_j X) = P_\alpha(c X)$, and unshifted recovery for $c \neq 0$.

## Main definitions

* `liftBadPlaces`: primes of $\mathcal{O}_E$ lying above a finite set of primes of
  $\mathcal{O}_{E^+}$.
* `conjPrime`: complex-conjugate height-one prime $\bar{w}$ of $\mathcal{O}_E$.
* `cartanWeylGL`: involutive Cartan–Weyl automorphism $g \mapsto w_0 (g^{-1})^{\mathsf{T}} w_0$.
* `contragredientContRep`: contragredient continuous representation $\pi^\vee$ on $H$.
* `cmConjGL`, `cmConjHeckeChar`, `cmConjContRep`: adelic CM-conjugate group automorphism, Hecke
  character, and continuous representation.
* `cmConjContragredientContRep`: composite CM-conjugate-contragredient representation
  $\pi^{c, \vee}$ on $H$.

## Main results

* `mem_liftBadPlaces_iff`, `conjPrime_conjPrime`, `under_conjPrime`,
  `absNorm_isobaricConjPrime`, `conjPrime_mem_liftBadPlaces_iff`
* `hasUnramifiedSatakeParameter_contragredientContRep`,
  `isUnitaryCuspidalAutomorphicRep_contragredientContRep`
* `hasUnramifiedSatakeParameter_cmConjContRep`,
  `isUnitaryCuspidalAutomorphicRep_cmConjContRep`
* `isUnitaryCuspidalAutomorphicRep_cmConjContragredientContRep`,
  `hasUnramifiedSatakeParameter_cmConjContragredientContRep`
* `unramifiedSatakeInvPoly_append`, `unramifiedSatakeInvPoly_mul_scale_eq_comp`,
  `unramifiedSatakeInvPoly_eq_of_mul_scale_eq`

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120, Princeton University Press, 1989.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I, II*, Amer. J. Math. 103 (1981), 499–558 and 777–815.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque 336 (2011), Thm. 5.1
  and Cor. 5.3.
* S. W. Shin, *Automorphic Plancherel density theorem*, Forum Math. Pi 2 (2014), e2, Thm. 1.1.
-/

public noncomputable section

open AutomorphicForm Complex Filter Function IsDedekindDomain Matrix
open PaperLib.AutomorphicForm
open MeasureTheory NumberField Polynomial Set Topology
open TauCeti TauCeti.GlobalNumberFields
open PaperLib.NumberTheory.Automorphic.SphericalSatake
open scoped AdicCompletionExtension BigOperators ComplexConjugate InnerProductSpace
open scoped MatrixGroups NumberField Pointwise RestrictedProduct TensorProduct Topology

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Section 1: CM Prime Conjugation and Lifted Bad Places -/

section CMPrimesAndBadPlaces

section LiftBadPlaces

variable (E : Type*) [Field E] [NumberField E]

/-- Finite set of height-one primes of $\mathcal{O}_E$ lying above a finite set $S_0$ of primes of
$\mathcal{O}_{E^+}$. -/
def liftBadPlaces (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) :
    Finset (HeightOneSpectrum (𝓞 E)) :=
  have : FaithfulSMul (𝓞 (maximalRealSubfield E)) (𝓞 E) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 (maximalRealSubfield E)) (𝓞 E)
      (maximalRealSubfield E) E
  (HeightOneSpectrum.primesAbove_finite (𝓞 (maximalRealSubfield E)) (𝓞 E)
    S₀.finite_toSet).toFinset

/-- Membership characterization of `liftBadPlaces E S₀` via `HeightOneSpectrum.under`. -/
@[simp, grind =]
theorem mem_liftBadPlaces_iff (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ liftBadPlaces E S₀ ↔ w.under (𝓞 (maximalRealSubfield E)) ∈ S₀ := by
  rw [liftBadPlaces, Set.Finite.mem_toFinset, HeightOneSpectrum.mem_primesAbove_iff,
    Finset.mem_coe]

/-- When $w$ lies over $v$, membership of $w$ in `liftBadPlaces E S₀` is equivalent to $v \in S_0$.
-/
theorem mem_liftBadPlaces_iff_of_liesOver
    {S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))}
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    w ∈ liftBadPlaces E S₀ ↔ v ∈ S₀ := by
  rw [mem_liftBadPlaces_iff, HeightOneSpectrum.under_eq_iff_liesOver.mpr hw]

end LiftBadPlaces

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- `conjPrime E w` contracts to the same height-one prime of $\mathcal{O}_{E^+}$ as $w$. -/
@[simp, grind =]
theorem under_conjPrime (w : HeightOneSpectrum (𝓞 E)) :
    (conjPrime E w).under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) := by
  ext r
  change IsCMField.ringOfIntegersComplexConj E
      (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) r) ∈ w.asIdeal ↔
    algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) r ∈ w.asIdeal
  rw [(IsCMField.ringOfIntegersComplexConj E).commutes r]

/-- Pointwise Galois action identity `(conjPrime E w).asIdeal = c • w.asIdeal` for
`c = IsCMField.complexConj E`. -/
theorem asIdeal_conjPrime_eq_smul (w : HeightOneSpectrum (𝓞 E)) :
    (conjPrime E w).asIdeal = (IsCMField.complexConj E) • w.asIdeal := by
  ext x
  rw [mem_asIdeal_conjPrime_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hinv : (IsCMField.complexConj E)⁻¹ = IsCMField.complexConj E :=
    AlgEquiv.ext fun z ↦ (IsCMField.complexConj E).symm_apply_eq.mpr
      (IsCMField.complexConj_apply_apply E z).symm
  rw [hinv]
  rfl

/-- `conjPrime E` preserves the absolute ideal norm $N(\bar{w}) = N(w)$. -/
@[simp, grind =]
theorem absNorm_isobaricConjPrime (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm (conjPrime E w).asIdeal = Ideal.absNorm w.asIdeal := by
  rw [← natCard_quotient_asIdeal, ← natCard_quotient_asIdeal]
  let e : 𝓞 E ≃+* 𝓞 E := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  have hmap : Ideal.map e (conjPrime E w).asIdeal = w.asIdeal := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective e e.surjective]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y,
      by change e (e.symm y) ∈ w.asIdeal; simpa using hy, e.apply_symm_apply y⟩⟩
  exact Nat.card_congr (Ideal.quotientEquiv (conjPrime E w).asIdeal w.asIdeal e hmap.symm).toEquiv

/-- `liftBadPlaces E S₀` is stable under `conjPrime E`. -/
@[grind =]
theorem conjPrime_mem_liftBadPlaces_iff
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (w : HeightOneSpectrum (𝓞 E)) :
    conjPrime E w ∈ liftBadPlaces E S₀ ↔ w ∈ liftBadPlaces E S₀ := by
  rw [mem_liftBadPlaces_iff, under_conjPrime, mem_liftBadPlaces_iff]

end CMPrimesAndBadPlaces

/-! ### Section 2: Adelic Cartan–Weyl Contragredient and CM-Conjugate Cuspidality -/

section ContragredientAndCMConjugation

private lemma permGL_rev_mul_self {R : Type*} [CommRing R] (m : ℕ) :
    (permGL (Fin.revPerm : Equiv.Perm (Fin m)) : GL (Fin m) R) *
      permGL (Fin.revPerm : Equiv.Perm (Fin m)) = 1 := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · simp [coe_permGL_apply, Matrix.one_apply, eq_comm]
  · intro l _ hl
    rw [coe_permGL_apply, coe_permGL_apply, Fin.revPerm_apply]
    simp [hl]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma cartanWeylGL_involutive_aux {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) :
    permGL Fin.revPerm *
        glTranspose (permGL Fin.revPerm * glTranspose g⁻¹ * permGL Fin.revPerm)⁻¹ *
        permGL Fin.revPerm = g := by
  let w₀ : GL (Fin m) R := permGL Fin.revPerm
  have hw2 : w₀ * w₀ = 1 := permGL_rev_mul_self m
  have hw : w₀⁻¹ = w₀ := inv_eq_of_mul_eq_one_right hw2
  have hinv : (w₀ * glTranspose g⁻¹ * w₀)⁻¹ = w₀ * (glTranspose g⁻¹)⁻¹ * w₀ := by
    calc (w₀ * glTranspose g⁻¹ * w₀)⁻¹
        = w₀⁻¹ * (glTranspose g⁻¹)⁻¹ * w₀⁻¹ := by group
      _ = w₀ * (glTranspose g⁻¹)⁻¹ * w₀ := by rw [hw]
  have htr_w : glTranspose w₀ = w₀ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    rw [coe_glTranspose, Matrix.transpose_apply, coe_permGL_apply, coe_permGL_apply]
    have heq : (i = Fin.rev j) ↔ (j = Fin.rev i) :=
      ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
    simp [Fin.revPerm_apply, heq]
  change w₀ * glTranspose (w₀ * glTranspose g⁻¹ * w₀)⁻¹ * w₀ = g
  rw [hinv, glTranspose_mul, glTranspose_mul, ← glTranspose_inv, inv_inv,
    glTranspose_glTranspose, htr_w]
  have hassoc : w₀ * (w₀ * (g * w₀)) * w₀ = (w₀ * w₀) * g * (w₀ * w₀) := by group
  rw [hassoc, hw2, one_mul, mul_one]

/-- Involutive Cartan–Weyl group automorphism $g \mapsto w_0 (g^{-1})^{\mathsf{T}} w_0$ on
$\mathrm{GL}_m(R)$, where $w_0$ is the order-reversing permutation matrix `permGL Fin.revPerm`. -/
def cartanWeylGL {R : Type*} [CommRing R] {m : ℕ} : GL (Fin m) R ≃* GL (Fin m) R where
  toFun g := permGL Fin.revPerm * glTranspose g⁻¹ * permGL Fin.revPerm
  invFun g := permGL Fin.revPerm * glTranspose g⁻¹ * permGL Fin.revPerm
  left_inv := cartanWeylGL_involutive_aux
  right_inv := cartanWeylGL_involutive_aux
  map_mul' a b := by
    let w₀ : GL (Fin m) R := permGL Fin.revPerm
    have hw2 : w₀ * w₀ = 1 := permGL_rev_mul_self m
    change w₀ * glTranspose (a * b)⁻¹ * w₀ =
      (w₀ * glTranspose a⁻¹ * w₀) * (w₀ * glTranspose b⁻¹ * w₀)
    rw [_root_.mul_inv_rev, glTranspose_mul]
    calc w₀ * (glTranspose a⁻¹ * glTranspose b⁻¹) * w₀
        = w₀ * glTranspose a⁻¹ * 1 * glTranspose b⁻¹ * w₀ := by group
      _ = w₀ * glTranspose a⁻¹ * (w₀ * w₀) * glTranspose b⁻¹ * w₀ := by rw [hw2]
      _ = (w₀ * glTranspose a⁻¹ * w₀) * (w₀ * glTranspose b⁻¹ * w₀) := by group

/-- `cartanWeylGL` is an involution on $\mathrm{GL}_m(R)$. -/
@[simp, grind =]
theorem cartanWeylGL_involutive {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) :
    cartanWeylGL (cartanWeylGL g) = g :=
  cartanWeylGL.left_inv g

private lemma cartanWeylGL_val_apply {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R)
    (i j : Fin m) :
    (cartanWeylGL g).val i j = (g⁻¹ : GL (Fin m) R).val (Fin.rev j) (Fin.rev i) := by
  change (permGL Fin.revPerm * glTranspose g⁻¹ * permGL Fin.revPerm).val i j = _
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
    · simp [coe_permGL_apply, Fin.revPerm_apply]
    · intro k _ hk; simp [coe_permGL_apply, Fin.revPerm_apply, hk]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro l _ hl
    have hne : j ≠ Fin.rev l := fun hj ↦ hl (by rw [hj, Fin.rev_rev])
    simp [coe_permGL_apply, Fin.revPerm_apply, hne]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma continuous_cartanWeylGL {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {m : ℕ} :
    Continuous (cartanWeylGL (R := R) (m := m)) :=
  (continuous_const.mul (continuous_glTranspose.comp continuous_inv)).mul continuous_const

/-- Contragredient continuous representation $\pi^\vee(g) := \pi(w_0 (g^{-1})^{\mathsf{T}} w_0)$ on
the same Hilbert space $H$. -/
@[expose]
def contragredientContRep {R H : Type*} [CommRing R] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℕ}
    (π : ContRepresentation ℂ (GL (Fin m) R) H) :
    ContRepresentation ℂ (GL (Fin m) R) H :=
  ContRepresentation.ofMonoidHom (π.toMonoidHom.comp cartanWeylGL.toMonoidHom)

private lemma rightCoset_pullback_measure {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂]
    [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (Φ : G₁ ≃* G₂) (hΦ_cont : Continuous Φ) (hΦ_inv_cont : Continuous Φ.symm)
    (hsub : ∀ g : G₁, Φ g ∈ H₂ ↔ g ∈ H₁)
    (μ₂ : @Measure (RightCosetQuotient H₂) (borel (RightCosetQuotient H₂)))
    (hopen₂ : @Measure.IsOpenPosMeasure _ _ (borel _) μ₂)
    (hfin₂ : @IsFiniteMeasure _ (borel _) μ₂)
    (hrinv₂ : @IsRightInvariantCosetMeasure _ _ H₂ (borel _) μ₂) :
    ∃ μ₁ : @Measure (RightCosetQuotient H₁) (borel (RightCosetQuotient H₁)),
      let _ : MeasurableSpace (RightCosetQuotient H₁) := borel (RightCosetQuotient H₁)
      let _ : MeasurableSpace (RightCosetQuotient H₂) := borel (RightCosetQuotient H₂)
      Measure.IsOpenPosMeasure μ₁ ∧
      IsFiniteMeasure μ₁ ∧
      IsRightInvariantCosetMeasure H₁ μ₁ ∧
      (∀ {f : G₂ → ℝ}, IsLeftSubgroupInvariant H₂ f → Integrable (leftCosetEval H₂ f) μ₂ →
        IsLeftSubgroupInvariant H₁ (f ∘ Φ) ∧ Integrable (leftCosetEval H₁ (f ∘ Φ)) μ₁ ∧
        (∫ z, leftCosetEval H₁ (f ∘ Φ) z ∂μ₁) = ∫ z, leftCosetEval H₂ f z ∂μ₂) ∧
      (∀ {f : G₂ → ℂ}, IsLeftSubgroupInvariant H₂ f →
        (∫ z, leftCosetEval H₁ (f ∘ Φ) z ∂μ₁) = ∫ z, leftCosetEval H₂ f z ∂μ₂) := by
  let _ : MeasurableSpace (RightCosetQuotient H₁) := borel (RightCosetQuotient H₁)
  let _ : MeasurableSpace (RightCosetQuotient H₂) := borel (RightCosetQuotient H₂)
  have : BorelSpace (RightCosetQuotient H₁) := ⟨rfl⟩
  have : BorelSpace (RightCosetQuotient H₂) := ⟨rfl⟩
  have : Measure.IsOpenPosMeasure μ₂ := hopen₂
  have : IsFiniteMeasure μ₂ := hfin₂
  let qHomeo : RightCosetQuotient H₁ ≃ₜ RightCosetQuotient H₂ :=
    { toFun := Quotient.map' Φ fun a b hab ↦ by
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        rw [← map_inv, ← map_mul]; exact (hsub _).mpr hab
      invFun := Quotient.map' Φ.symm fun a b hab ↦ by
        rw [QuotientGroup.rightRel_apply] at hab ⊢
        rwa [← hsub, map_mul, map_inv, Φ.apply_symm_apply, Φ.apply_symm_apply]
      left_inv := fun z ↦ Quotient.inductionOn z fun g ↦
        congrArg (Quotient.mk _) (Φ.symm_apply_apply g)
      right_inv := fun z ↦ Quotient.inductionOn z fun g ↦
        congrArg (Quotient.mk _) (Φ.apply_symm_apply g)
      continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
        (continuous_quotient_mk'.comp hΦ_cont)
      continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
        (continuous_quotient_mk'.comp hΦ_inv_cont) }
  let μ₁ : Measure (RightCosetQuotient H₁) := Measure.map qHomeo.symm μ₂
  have hrinv₁ : IsRightInvariantCosetMeasure H₁ μ₁ := fun g₀ ↦ by
    have hm1 : Measurable (rightMulCoset H₁ g₀) := by
      let _ : Setoid G₁ := QuotientGroup.rightRel H₁
      refine Continuous.measurable (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
      change Continuous (fun x : G₁ ↦ (Quotient.mk' (x * g₀) : RightCosetQuotient H₁))
      exact continuous_quotient_mk'.comp (continuous_id.mul continuous_const)
    have hm2 : Measurable (rightMulCoset H₂ (Φ g₀)) := by
      let _ : Setoid G₂ := QuotientGroup.rightRel H₂
      refine Continuous.measurable (isQuotientMap_quotient_mk'.continuous_iff.mpr ?_)
      change Continuous (fun x : G₂ ↦ (Quotient.mk' (x * Φ g₀) : RightCosetQuotient H₂))
      exact continuous_quotient_mk'.comp (continuous_id.mul continuous_const)
    dsimp only [μ₁]
    rw [Measure.map_map hm1 qHomeo.symm.continuous.measurable]
    have hcomm : rightMulCoset H₁ g₀ ∘ qHomeo.symm = qHomeo.symm ∘ rightMulCoset H₂ (Φ g₀) :=
      funext fun z ↦ Quotient.inductionOn z fun g ↦
        congrArg (Quotient.mk _) (by rw [map_mul, Φ.symm_apply_apply])
    rw [hcomm, ← Measure.map_map qHomeo.symm.continuous.measurable hm2, hrinv₂ (Φ g₀)]
  have hemb : MeasurableEmbedding qHomeo.symm := qHomeo.symm.measurableEmbedding
  refine ⟨μ₁, qHomeo.symm.continuous.isOpenPosMeasure_map qHomeo.symm.surjective,
    Measure.isFiniteMeasure_map μ₂ qHomeo.symm, hrinv₁, ?_, ?_⟩
  · intro f hf_inv hf_int
    have hf₁ : IsLeftSubgroupInvariant H₁ (f ∘ Φ) := fun h hh g ↦ by
      change f (Φ (h * g)) = f (Φ g); rw [map_mul, hf_inv (Φ h) ((hsub h).mpr hh) (Φ g)]
    have hev : leftCosetEval H₁ (f ∘ Φ) ∘ qHomeo.symm = leftCosetEval H₂ f :=
      funext fun z ↦ Quotient.inductionOn z fun g ↦ by
        change leftCosetEval H₁ (f ∘ Φ) (Quotient.mk _ (Φ.symm g)) =
          leftCosetEval H₂ f (Quotient.mk _ g)
        rw [leftCosetEval_mk hf₁, leftCosetEval_mk hf_inv, Function.comp_apply, Φ.apply_symm_apply]
    refine ⟨hf₁, by dsimp only [μ₁]; rwa [hemb.integrable_map_iff, hev], ?_⟩
    dsimp only [μ₁]; rw [hemb.integral_map]
    exact integral_congr_ae (Eventually.of_forall (congrFun hev))
  · intro f hf_inv
    have hf₁ : IsLeftSubgroupInvariant H₁ (f ∘ Φ) := fun h hh g ↦ by
      change f (Φ (h * g)) = f (Φ g); rw [map_mul, hf_inv (Φ h) ((hsub h).mpr hh) (Φ g)]
    have hev : leftCosetEval H₁ (f ∘ Φ) ∘ qHomeo.symm = leftCosetEval H₂ f :=
      funext fun z ↦ Quotient.inductionOn z fun g ↦ by
        change leftCosetEval H₁ (f ∘ Φ) (Quotient.mk _ (Φ.symm g)) =
          leftCosetEval H₂ f (Quotient.mk _ g)
        rw [leftCosetEval_mk hf₁, leftCosetEval_mk hf_inv, Function.comp_apply, Φ.apply_symm_apply]
    dsimp only [μ₁]; rw [hemb.integral_map]
    exact integral_congr_ae (Eventually.of_forall (congrFun hev))

private def leftCosetEquivOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Subgroup G₁} {S₂ : Subgroup G₂} (e : G₁ ≃* G₂)
    (hmem : ∀ g : G₁, e g ∈ S₂ ↔ g ∈ S₁) :
    (G₁ ⧸ S₁) ≃ (G₂ ⧸ S₂) where
  toFun := Quotient.lift (fun u ↦ Quotient.mk (QuotientGroup.leftRel S₂) (e u)) fun a b hab ↦
    Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
      rw [← map_inv, ← map_mul]
      exact (hmem _).mpr (QuotientGroup.leftRel_apply.mp hab)
  invFun := Quotient.lift (fun v ↦ Quotient.mk (QuotientGroup.leftRel S₁) (e.symm v)) fun a b hab ↦
    Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
      rw [← hmem, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]
      exact QuotientGroup.leftRel_apply.mp hab
  left_inv q := Quotient.inductionOn q fun u ↦
    congrArg (Quotient.mk (QuotientGroup.leftRel S₁)) (e.symm_apply_apply u)
  right_inv q := Quotient.inductionOn q fun v ↦
    congrArg (Quotient.mk (QuotientGroup.leftRel S₂)) (e.apply_symm_apply v)

private lemma isUnitaryCuspidalAutomorphicRep_of_mulEquiv {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω ω' : HeckeCharacter F}
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    (hω' : ω'.shift = 0)
    (Φ : GL (Fin m) (AdeleRing (𝓞 F) F) ≃* GL (Fin m) (AdeleRing (𝓞 F) F))
    (hΦ_cont : Continuous Φ) (hΦ_symm_cont : Continuous Φ.symm)
    (zMap : IdeleGroup (𝓞 F) F ≃* IdeleGroup (𝓞 F) F)
    (hscalar : ∀ z, Φ (Matrix.GeneralLinearGroup.scalar (Fin m) z) =
      Matrix.GeneralLinearGroup.scalar (Fin m) (zMap z))
    (hchar : ∀ z, ω (QuotientGroup.mk (zMap z)) = ω' (QuotientGroup.mk z))
    (γMap : GL (Fin m) F ≃* GL (Fin m) F)
    (hrat : ∀ γ, Φ (rationalGLHom (𝓞 F) F m γ) = rationalGLHom (𝓞 F) F m (γMap γ))
    (pMap : ParabolicBlockPartition m ≃ ParabolicBlockPartition m)
    (hpProper : ∀ P, IsProperBlockPartition P → IsProperBlockPartition (pMap P))
    (hunip : ∀ P (u : GL (Fin m) (AdeleRing (𝓞 F) F)),
      Φ u ∈ blockUnipotentSubgroup (pMap P) (AdeleRing (𝓞 F) F) ↔
        u ∈ blockUnipotentSubgroup P (AdeleRing (𝓞 F) F))
    (hratUnip : ∀ P (γ : GL (Fin m) F),
      γMap γ ∈ blockUnipotentSubgroup (pMap P) F ↔ γ ∈ blockUnipotentSubgroup P F)
    (hsph' : ∃ S₀' : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v ∉ S₀', ∃ α : Fin m → ℂˣ,
        HasUnramifiedSatakeParameter
          (ContRepresentation.ofMonoidHom (π.toMonoidHom.comp Φ.toMonoidHom)) v α ∧
        ∀ (x : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F m v,
            ContRepresentation.ofMonoidHom (π.toMonoidHom.comp Φ.toMonoidHom)
              (glOfAdicCompletion F m v k) x = x)
          (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin m, ∃ hfin : Finite (localHyperspecialSubgroup F m v ⧸
              sphericalDoubleCosetStab F m v ϖ (k.1 + 1)),
            (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
              (sphericalCosetTerm
                (ContRepresentation.ofMonoidHom (π.toMonoidHom.comp Φ.toMonoidHom))
                (glOfAdicCompletion F m v) x hinv ϖ (k.1 + 1)) =
              (((Ideal.absNorm v.asIdeal : ℂ) ^
                ((((k.1 + 1 : ℕ) : ℝ) * ((m - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                MvPolynomial.aeval (fun j : Fin m ↦ (α j : ℂ))
                  (MvPolynomial.esymm (Fin m) ℂ (k.1 + 1))) • x) :
    IsUnitaryCuspidalAutomorphicRep ω'
      (ContRepresentation.ofMonoidHom (π.toMonoidHom.comp Φ.toMonoidHom)) := by
  rcases hπ with ⟨hm, _, hunit, hsc, hirr, hcent,
    ⟨μQ, W, ι, C, hC, hopen, hfin, hrinv, hdense, hWinv, hinj, heq_r, hWprops, hcusp⟩, _⟩
  have hproj_sub : ∀ (Ψ : GL (Fin m) (AdeleRing (𝓞 F) F) →* GL (Fin m) (AdeleRing (𝓞 F) F)),
      (∀ z, ∃ z', Ψ (Matrix.GeneralLinearGroup.scalar (Fin m) z) =
        Matrix.GeneralLinearGroup.scalar (Fin m) z') →
      (∀ γ, ∃ γ', Ψ (rationalGLHom (𝓞 F) F m γ) = rationalGLHom (𝓞 F) F m γ') →
      ∀ g ∈ AutomorphicForm.projectiveAutomorphicSubgroup F m,
        Ψ g ∈ AutomorphicForm.projectiveAutomorphicSubgroup F m := by
    intro Ψ hzΨ hγΨ
    have hle : AutomorphicForm.projectiveAutomorphicSubgroup F m ≤
        (AutomorphicForm.projectiveAutomorphicSubgroup F m).comap Ψ := by
      rw [AutomorphicForm.projectiveAutomorphicSubgroup_def]
      refine sup_le ?_ ?_
      · rintro _ ⟨z, rfl⟩; obtain ⟨z', hz'⟩ := hzΨ z
        rw [Subgroup.mem_comap, hz']; exact Subgroup.mem_sup_left ⟨z', rfl⟩
      · rintro _ ⟨γ, rfl⟩; obtain ⟨γ', hγ'⟩ := hγΨ γ
        rw [Subgroup.mem_comap, hγ']; exact Subgroup.mem_sup_right ⟨γ', rfl⟩
    exact fun g hg ↦ hle hg
  have hΦ_proj : ∀ g, Φ g ∈ AutomorphicForm.projectiveAutomorphicSubgroup F m ↔
      g ∈ AutomorphicForm.projectiveAutomorphicSubgroup F m := fun g ↦
    ⟨fun hg ↦ by
        simpa only [MulEquiv.coe_toMonoidHom, Φ.symm_apply_apply] using hproj_sub Φ.symm.toMonoidHom
          (fun z ↦ ⟨zMap.symm z, Φ.symm_apply_eq.mpr (by rw [hscalar, zMap.apply_symm_apply])⟩)
          (fun γ ↦ ⟨γMap.symm γ, Φ.symm_apply_eq.mpr (by rw [hrat, γMap.apply_symm_apply])⟩)
          (Φ g) hg,
      hproj_sub Φ.toMonoidHom (fun z ↦ ⟨zMap z, hscalar z⟩) (fun γ ↦ ⟨γMap γ, hrat γ⟩) g⟩
  refine ⟨hm, hω', fun g ↦ hunit (Φ g), fun x ↦ (hsc x).comp hΦ_cont,
    ⟨hirr.1, fun U hU_cl hU_inv ↦ hirr.2 U hU_cl fun g x hx ↦ by
      have hx' : π (Φ (Φ.symm g)) x ∈ U := hU_inv (Φ.symm g) x hx
      rwa [Φ.apply_symm_apply] at hx'⟩,
    fun z x ↦ by
      change π (Φ (Matrix.GeneralLinearGroup.scalar (Fin m) z)) x = _
      rw [hscalar, hcent, hchar], ?_, hsph'⟩
  obtain ⟨μQ', hopen', hfin', hrinv', hreal_pull, _⟩ :=
    rightCoset_pullback_measure Φ hΦ_cont hΦ_symm_cont hΦ_proj μQ hopen hfin hrinv
  let ι' : W →ₗ[ℂ] (GL (Fin m) (AdeleRing (𝓞 F) F) → ℂ) :=
    { toFun := fun w g ↦ ι w (Φ g)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  refine ⟨μQ', W, ι', C, hC, hopen', hfin', hrinv', hdense, fun g w ↦ hWinv (Φ g) w,
    fun w₁ w₂ h ↦ hinj (funext fun g ↦ by
      have hg := congrFun h (Φ.symm g)
      change ι w₁ (Φ (Φ.symm g)) = ι w₂ (Φ (Φ.symm g)) at hg
      rwa [Φ.apply_symm_apply] at hg),
    fun w h g hw' ↦ by
      change ι ⟨π (Φ h) w.1, hw'⟩ (Φ g) = ι w (Φ (g * h))
      rw [heq_r w (Φ h) (Φ g) hw', map_mul],
    fun w ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨hc_w, hγ_w, hz_w, hli_w, hint_w, hnorm_w⟩ := hWprops w
    obtain ⟨hli_w', hint_w', hnorm_w'⟩ := hreal_pull hli_w hint_w
    refine ⟨hc_w.comp hΦ_cont,
      fun γ g ↦ by change ι w (Φ (_ * g)) = _; rw [map_mul, hrat, hγ_w]; rfl,
      fun z g ↦ by change ι w (Φ (_ * g)) = _; rw [map_mul, hscalar, hz_w, hchar]; rfl,
      hli_w', hint_w', hnorm_w'.trans hnorm_w⟩
  · obtain ⟨μU, hU_open, hU_fin, hU_rinv, hU_zero⟩ := hcusp (pMap P) (hpProper P hP)
    let ΦU : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ≃*
        blockUnipotentSubgroup (pMap P) (AdeleRing (𝓞 F) F) :=
      { toFun := fun u ↦ ⟨Φ u.1, (hunip P u.1).mpr u.2⟩
        invFun := fun u ↦ ⟨Φ.symm u.1, (hunip P (Φ.symm u.1)).mp (by
          rw [Φ.apply_symm_apply]; exact u.2)⟩
        left_inv := fun u ↦ Subtype.ext (Φ.symm_apply_apply u.1)
        right_inv := fun u ↦ Subtype.ext (Φ.apply_symm_apply u.1)
        map_mul' := fun a b ↦ Subtype.ext (map_mul Φ a.1 b.1) }
    have hsub_ratU : ∀ u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F),
        ΦU u ∈ rationalUnipotentSubgroup (𝓞 F) F (pMap P) ↔
          u ∈ rationalUnipotentSubgroup (𝓞 F) F P := fun u ↦ by
      rw [mem_rationalUnipotentSubgroup_iff, mem_rationalUnipotentSubgroup_iff]
      refine ⟨fun ⟨u₀, hu₀, heq⟩ ↦ ⟨γMap.symm u₀,
          (hratUnip P (γMap.symm u₀)).mp (by rw [γMap.apply_symm_apply]; exact hu₀), ?_⟩,
        fun ⟨u₀, hu₀, heq⟩ ↦ ⟨γMap u₀, (hratUnip P u₀).mpr hu₀, ?_⟩⟩
      · apply Φ.injective; rw [hrat, γMap.apply_symm_apply, heq]; rfl
      · change rationalGLHom (𝓞 F) F m (γMap u₀) = Φ u.1; rw [← hrat, heq]
    obtain ⟨μU', hU_open', hU_fin', hU_rinv', _, hcplx_pull⟩ :=
      rightCoset_pullback_measure ΦU (Continuous.subtype_mk (hΦ_cont.comp continuous_subtype_val) _)
        (Continuous.subtype_mk (hΦ_symm_cont.comp continuous_subtype_val) _) hsub_ratU
        μU hU_open hU_fin hU_rinv
    refine ⟨μU', hU_open', hU_fin', hU_rinv', fun w g ↦ ?_⟩
    obtain ⟨_, hγ_w, _, _, _, _⟩ := hWprops w
    let f₂ : blockUnipotentSubgroup (pMap P) (AdeleRing (𝓞 F) F) → ℂ := fun u ↦ ι w (u.1 * Φ g)
    have hf₂_inv : IsLeftSubgroupInvariant (rationalUnipotentSubgroup (𝓞 F) F (pMap P)) f₂ := by
      rintro _ ⟨u₀, rfl⟩ u
      change ι w ((rationalGLHom (𝓞 F) F m u₀.1 * u.1) * Φ g) = _; rw [mul_assoc, hγ_w]
    have hcomp_eq : f₂ ∘ ΦU = fun u : blockUnipotentSubgroup P (AdeleRing (𝓞 F) F) ↦
        ι' w (u.1 * g) :=
      funext fun u ↦ by change ι w (Φ u.1 * Φ g) = ι w (Φ (u.1 * g)); rw [map_mul]
    change (∫ z, leftCosetEval (rationalUnipotentSubgroup (𝓞 F) F P)
      (fun u ↦ ι' w (u.1 * g)) z ∂μU') = 0
    rw [← hcomp_eq, hcplx_pull hf₂_inv]; exact hU_zero w (Φ g)

private lemma esymm_inv_eq_prod_inv_mul_esymm_sub {m : ℕ} (α : Fin m → ℂˣ) {r : ℕ}
    (hr : r ≤ m) :
    MvPolynomial.aeval (fun j : Fin m ↦ (((α j)⁻¹ : ℂˣ) : ℂ))
        (MvPolynomial.esymm (Fin m) ℂ r) =
      (∏ j : Fin m, (α j : ℂ))⁻¹ *
        MvPolynomial.aeval (fun j : Fin m ↦ (α j : ℂ))
          (MvPolynomial.esymm (Fin m) ℂ (m - r)) := by
  rw [MvPolynomial.esymm, MvPolynomial.esymm, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ sᶜ)
    (fun s hs ↦ by
      rw [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]⟩)
    (fun _ _ _ _ heq ↦ compl_inj_iff.mp heq)
    (fun t ht ↦ by
      rw [Finset.mem_powersetCard] at ht
      exact ⟨tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_compl, Fintype.card_fin, ht.2, Nat.sub_sub_self hr]⟩, compl_compl t⟩)
    (fun s _ ↦ by
      simp only [map_prod, MvPolynomial.aeval_X, Units.val_inv_eq_inv_val]
      have hsp := (Finset.prod_compl_mul_prod s (fun j : Fin m ↦ (α j : ℂ))).symm
      have hne : (∏ j ∈ sᶜ, (α j : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (α j).ne_zero
      rw [hsp, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne, mul_one,
        Finset.prod_inv_distrib])

private lemma cartanWeylGL_glOfAdicCompletion {F : Type*} [Field F] [NumberField F]
    (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin m) (v.adicCompletion F)) :
    cartanWeylGL (glOfAdicCompletion F m v g) = glOfAdicCompletion F m v (cartanWeylGL g) := by
  have hrev_eq : ∀ i j : Fin m, (Fin.rev j = Fin.rev i) ↔ (i = j) := fun i j ↦
    ⟨fun h ↦ by simpa using (congrArg Fin.rev h).symm, fun h ↦ by rw [h]⟩
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun w ↦ ?_)
  · rw [cartanWeylGL_val_apply, ← map_inv]
    have h1 := congrFun (congrFun (glOfAdicCompletion_def F m v g⁻¹).1 (Fin.rev j)) (Fin.rev i)
    have h2 := congrFun (congrFun (glOfAdicCompletion_def F m v (cartanWeylGL g)).1 i) j
    rw [Matrix.map_apply] at h1 h2; rw [h1, h2]
    by_cases h : i = j <;> simp [Matrix.one_apply, h, hrev_eq i j]
  · rw [cartanWeylGL_val_apply, ← map_inv]
    by_cases hwv : w = v
    · subst hwv
      have h1 := congrFun (congrFun (glOfAdicCompletion_def F m w g⁻¹).2 (Fin.rev j)) (Fin.rev i)
      have h2 := congrFun (congrFun (glOfAdicCompletion_def F m w (cartanWeylGL g)).2 i) j
      rw [Matrix.map_apply] at h1 h2; rw [h1, h2, cartanWeylGL_val_apply]
    · have h1 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_val_snd_of_ne F m hwv g⁻¹)
        (Fin.rev j)) (Fin.rev i)
      have h2 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_val_snd_of_ne F m hwv
        (cartanWeylGL g)) i) j
      rw [Matrix.map_apply] at h1 h2; rw [h1, h2]
      by_cases h : i = j <;> simp [Matrix.one_apply, h, hrev_eq i j]

private lemma cartanWeylGL_mem_localHyperspecialSubgroup {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {v : HeightOneSpectrum (𝓞 F)} {k : GL (Fin m) (v.adicCompletion F)}
    (hk : k ∈ localHyperspecialSubgroup F m v) :
    cartanWeylGL k ∈ localHyperspecialSubgroup F m v :=
  Subgroup.mul_mem _
    (Subgroup.mul_mem _ (permGL_mem_localHyperspecialSubgroup v Fin.revPerm)
      (glTranspose_mem_localHyperspecialSubgroup (Subgroup.inv_mem _ hk)))
    (permGL_mem_localHyperspecialSubgroup v Fin.revPerm)

private lemma cartanWeylGL_fundamentalCoweightDiag_mul_scalar {F : Type*} [Field F]
    [NumberField F] {m : ℕ} {v : HeightOneSpectrum (𝓞 F)} (ϖ : (v.adicCompletion F)ˣ)
    {r : ℕ} (hr : r ≤ m) :
    cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r) *
        diagonalGL (Function.const (Fin m) ϖ) =
      fundamentalCoweightDiag (n := m) ϖ (m - r) := by
  have hfd_inv : (fundamentalCoweightDiag (n := m) ϖ r)⁻¹ =
      diagonalGL (fun l : Fin m ↦ if l.1 < r then ϖ⁻¹ else 1) := by
    refine inv_eq_of_mul_eq_one_right (Units.ext <| Matrix.ext fun i j ↦ ?_)
    rw [Units.val_mul, coe_fundamentalCoweightDiag, coe_diagonalGL]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq]
      split_ifs
      · exact Units.mul_inv ϖ
      · simp
    · rw [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hij, zero_mul, Units.val_one,
        Matrix.one_apply_ne hij]
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  rw [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, cartanWeylGL_val_apply, hfd_inv,
    coe_diagonalGL, coe_fundamentalCoweightDiag, Function.const_apply]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    have hrev : (Fin.rev i).1 < r ↔ ¬ (i.1 < m - r) := by rw [Fin.val_rev]; omega
    by_cases hlt : i.1 < m - r
    · have hnrev : ¬ ((Fin.rev i).1 < r) := by rwa [hrev, not_not]
      simp only [hlt, hnrev, ↓reduceIte, Units.val_one, one_mul]
    · simp only [hlt, hrev.mpr hlt, ↓reduceIte]; exact Units.inv_mul ϖ
  · have hrev_ne : Fin.rev j ≠ Fin.rev i :=
      fun h ↦ hij (by simpa using (congrArg Fin.rev h).symm)
    rw [Matrix.diagonal_apply_ne _ hrev_ne, zero_mul, Matrix.diagonal_apply_ne _ hij]

private lemma top_coweight_coset_collapse {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {v : HeightOneSpectrum (𝓞 F)} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 F) F)) H)
    {x : H} (hinv : ∀ k ∈ localHyperspecialSubgroup F m v, π (glOfAdicCompletion F m v k) x = x)
    (ϖ : (v.adicCompletion F)ˣ) {r : ℕ} (hr : r = m)
    (hfin : Finite (localHyperspecialSubgroup F m v ⧸ sphericalDoubleCosetStab F m v ϖ r)) :
    (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π (glOfAdicCompletion F m v) x hinv ϖ r) =
      π (glOfAdicCompletion F m v (diagonalGL (Function.const (Fin m) ϖ))) x := by
  subst r
  have htr_m : fundamentalCoweightDiag (n := m) ϖ m = diagonalGL (Function.const (Fin m) ϖ) := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    rw [coe_fundamentalCoweightDiag, coe_diagonalGL]; simp
  have hstab_top : sphericalDoubleCosetStab F m v ϖ m = ⊤ := by
    rw [eq_top_iff]; intro u _
    rw [mem_sphericalDoubleCosetStab_iff, htr_m]
    have hc : u.1 * diagonalGL (Function.const (Fin m) ϖ) =
        diagonalGL (Function.const (Fin m) ϖ) * u.1 := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      simp only [Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Function.const_apply]
      exact mul_comm _ _
    rw [mul_assoc, hc, inv_mul_cancel_left]; exact u.2
  have : Subsingleton (localHyperspecialSubgroup F m v ⧸ sphericalDoubleCosetStab F m v ϖ m) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ Quotient.sound <|
      QuotientGroup.leftRel_apply.mpr (by rw [hstab_top]; exact Subgroup.mem_top _)⟩
  let q₀ : localHyperspecialSubgroup F m v ⧸ sphericalDoubleCosetStab F m v ϖ m :=
    Quotient.mk (QuotientGroup.leftRel _) 1
  have huniv : @Finset.univ _ (@Fintype.ofFinite _ hfin) = {q₀} := by
    ext q; simp [Subsingleton.elim q q₀]
  rw [huniv, Finset.sum_singleton]
  dsimp only [q₀]; rw [sphericalCosetTerm_mk, Subgroup.coe_one, one_mul, htr_m]

private lemma contragredient_sphericalCosetSum {F : Type*} [Field F] [NumberField F]
    {m : ℕ} (hm : 1 ≤ m) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 F) F)) H)
    (v : HeightOneSpectrum (𝓞 F)) (α : Fin m → ℂˣ) {x : H}
    (hinv : ∀ k ∈ localHyperspecialSubgroup F m v, π (glOfAdicCompletion F m v k) x = x)
    (heig : ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
      ∀ k : Fin m, ∃ hfin : Finite (localHyperspecialSubgroup F m v ⧸
          sphericalDoubleCosetStab F m v ϖ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (sphericalCosetTerm π (glOfAdicCompletion F m v) x hinv ϖ (k.1 + 1)) =
          (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((m - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin m ↦ (α j : ℂ))
              (MvPolynomial.esymm (Fin m) ℂ (k.1 + 1))) • x)
    (hinv_dual : ∀ k ∈ localHyperspecialSubgroup F m v,
      contragredientContRep π (glOfAdicCompletion F m v k) x = x)
    (ϖ : (v.adicCompletion F)ˣ) (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (k : Fin m) :
    ∃ hfin : Finite (localHyperspecialSubgroup F m v ⧸
        sphericalDoubleCosetStab F m v ϖ (k.1 + 1)),
      (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm (contragredientContRep π) (glOfAdicCompletion F m v) x
          hinv_dual ϖ (k.1 + 1)) =
        (((Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((m - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
          MvPolynomial.aeval (fun j : Fin m ↦ (((α j)⁻¹ : ℂˣ) : ℂ))
            (MvPolynomial.esymm (Fin m) ℂ (k.1 + 1))) • x := by
  let K := localHyperspecialSubgroup F m v
  set r := k.1 + 1
  have hr_le : r ≤ m := Nat.succ_le_of_lt k.2
  let Zϖ := diagonalGL (Function.const (Fin m) ϖ)
  have hZ_cent : ∀ g : GL (Fin m) (v.adicCompletion F), g * Zϖ = Zϖ * g := fun g ↦ by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    simp only [Zϖ, Units.val_mul, coe_diagonalGL, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Function.const_apply]
    exact mul_comm _ _
  have hZ_inv_x : π (glOfAdicCompletion F m v Zϖ⁻¹) x = (∏ j : Fin m, (α j : ℂ))⁻¹ • x := by
    let k_top : Fin m := ⟨m - 1, by omega⟩
    have hk_top : k_top.1 + 1 = m := by dsimp only [k_top]; omega
    obtain ⟨hfin_t, hk_eq⟩ := heig ϖ hϖ k_top
    rw [top_coweight_coset_collapse π hinv ϖ hk_top hfin_t, hk_top] at hk_eq
    have hexp0 : ((((m : ℝ) * ((m - m : ℕ) : ℝ) / 2 : ℝ)) : ℂ) = 0 := by simp
    have hesymm_m : MvPolynomial.aeval (fun j : Fin m ↦ (α j : ℂ))
        (MvPolynomial.esymm (Fin m) ℂ m) = ∏ j : Fin m, (α j : ℂ) := by
      have hset : Finset.powersetCard m (Finset.univ : Finset (Fin m)) = {Finset.univ} := by
        ext s; rw [Finset.mem_powersetCard, Finset.mem_singleton]
        exact ⟨fun ⟨hs, hc⟩ ↦ Finset.eq_of_subset_of_card_le hs (by simp [hc]),
          fun h ↦ by subst h; simp⟩
      rw [MvPolynomial.esymm, map_sum, hset, Finset.sum_singleton, map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp
    rw [hexp0, Complex.cpow_zero, one_mul, hesymm_m] at hk_eq
    have hD_ne : (∏ j : Fin m, (α j : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (α j).ne_zero
    have h1 : π (glOfAdicCompletion F m v Zϖ⁻¹) (π (glOfAdicCompletion F m v Zϖ) x) = x := by
      change (π (glOfAdicCompletion F m v Zϖ⁻¹) * π (glOfAdicCompletion F m v Zϖ)) x = x
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]; rfl
    rw [hk_eq, ContinuousLinearMap.map_smul] at h1
    calc π (glOfAdicCompletion F m v Zϖ⁻¹) x
        = (∏ j : Fin m, (α j : ℂ))⁻¹ •
            ((∏ j : Fin m, (α j : ℂ)) • π (glOfAdicCompletion F m v Zϖ⁻¹) x) := by
          rw [smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
      _ = (∏ j : Fin m, (α j : ℂ))⁻¹ • x := by rw [h1]
  have hfin_r := finite_quotient_sphericalDoubleCosetStab (n := m) hϖ r
  refine ⟨hfin_r, ?_⟩
  rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
  · rw [top_coweight_coset_collapse (contragredientContRep π) hinv_dual ϖ hr_eq hfin_r]
    change π (cartanWeylGL (glOfAdicCompletion F m v Zϖ)) x = _
    rw [cartanWeylGL_glOfAdicCompletion, hr_eq]
    have hcw_Z : cartanWeylGL Zϖ = Zϖ⁻¹ := by
      have htr_m : fundamentalCoweightDiag (n := m) ϖ m = Zϖ := by
        dsimp only [Zϖ]
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        rw [coe_fundamentalCoweightDiag, coe_diagonalGL]; simp
      have h0 : fundamentalCoweightDiag (n := m) ϖ (m - m) = 1 := by
        rw [Nat.sub_self]; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        rw [coe_fundamentalCoweightDiag]; simp [Matrix.one_apply]
      have hmul := cartanWeylGL_fundamentalCoweightDiag_mul_scalar ϖ (le_rfl : m ≤ m)
      rw [htr_m, h0] at hmul; exact eq_inv_of_mul_eq_one_left hmul
    rw [hcw_Z, hZ_inv_x, esymm_inv_eq_prod_inv_mul_esymm_sub α le_rfl, Nat.sub_self]
    have hexp0 : ((((m : ℝ) * ((0 : ℕ) : ℝ) / 2 : ℝ)) : ℂ) = 0 := by simp
    have hesymm0 : MvPolynomial.aeval (fun j : Fin m ↦ (α j : ℂ))
        (MvPolynomial.esymm (Fin m) ℂ 0) = 1 := by simp [MvPolynomial.esymm]
    rw [hexp0, Complex.cpow_zero, one_mul, hesymm0, mul_one]
  · let k' : Fin m := ⟨m - r - 1, by omega⟩
    have hk' : k'.1 + 1 = m - r := by dsimp only [k']; omega
    obtain ⟨hfin', hsum'⟩ := heig ϖ hϖ k'
    let cwK : K ≃* K :=
      { toFun := fun u ↦ ⟨cartanWeylGL u.1, cartanWeylGL_mem_localHyperspecialSubgroup u.2⟩
        invFun := fun u ↦ ⟨cartanWeylGL u.1, cartanWeylGL_mem_localHyperspecialSubgroup u.2⟩
        left_inv := fun u ↦ Subtype.ext (cartanWeylGL_involutive u.1)
        right_inv := fun u ↦ Subtype.ext (cartanWeylGL_involutive u.1)
        map_mul' := fun a b ↦ Subtype.ext (map_mul cartanWeylGL a.1 b.1) }
    have hmem_cw : ∀ w : K, cwK w ∈ sphericalDoubleCosetStab F m v ϖ (k'.1 + 1) ↔
        w ∈ sphericalDoubleCosetStab F m v ϖ r := fun w ↦ by
      rw [hk', mem_sphericalDoubleCosetStab_iff, mem_sphericalDoubleCosetStab_iff]
      have hrel := cartanWeylGL_fundamentalCoweightDiag_mul_scalar ϖ hr_le
      have hconj : (fundamentalCoweightDiag (n := m) ϖ (m - r))⁻¹ * cartanWeylGL w.1 *
          fundamentalCoweightDiag (n := m) ϖ (m - r) =
          cartanWeylGL ((fundamentalCoweightDiag (n := m) ϖ r)⁻¹ * w.1 *
            fundamentalCoweightDiag (n := m) ϖ r) := by
        rw [← hrel, map_mul, map_mul, map_inv]
        calc (cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r) * Zϖ)⁻¹ * cartanWeylGL w.1 *
              (cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r) * Zϖ)
            = Zϖ⁻¹ * (((cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r))⁻¹ *
                cartanWeylGL w.1 *
                cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r)) * Zϖ) := by group
          _ = _ := by rw [hZ_cent, inv_mul_cancel_left]
      change (fundamentalCoweightDiag (n := m) ϖ (m - r))⁻¹ * cartanWeylGL w.1 *
        fundamentalCoweightDiag (n := m) ϖ (m - r) ∈ K ↔ _
      rw [hconj]
      exact ⟨fun h ↦ by
          simpa only [cartanWeylGL_involutive] using cartanWeylGL_mem_localHyperspecialSubgroup h,
        cartanWeylGL_mem_localHyperspecialSubgroup⟩
    let qEquiv := leftCosetEquivOfMulEquiv cwK hmem_cw
    have hterm_eq : ∀ q : K ⧸ sphericalDoubleCosetStab F m v ϖ r,
        sphericalCosetTerm (contragredientContRep π) (glOfAdicCompletion F m v) x
          hinv_dual ϖ r q =
          π (glOfAdicCompletion F m v Zϖ⁻¹)
            (sphericalCosetTerm π (glOfAdicCompletion F m v) x hinv ϖ (k'.1 + 1)
              (qEquiv q)) := fun q ↦
      Quotient.inductionOn q fun u ↦ by
        have hq : qEquiv (Quotient.mk (QuotientGroup.leftRel _) u) =
            Quotient.mk (QuotientGroup.leftRel _) (cwK u) := rfl
        rw [hq, sphericalCosetTerm_mk, sphericalCosetTerm_mk]
        change π (cartanWeylGL (glOfAdicCompletion F m v
            (u.1 * fundamentalCoweightDiag (n := m) ϖ r))) x = _
        rw [cartanWeylGL_glOfAdicCompletion, map_mul]
        have htr_eq : cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r) =
            Zϖ⁻¹ * fundamentalCoweightDiag (n := m) ϖ (k'.1 + 1) := by
          rw [hk', ← cartanWeylGL_fundamentalCoweightDiag_mul_scalar ϖ hr_le]
          change cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r) =
            Zϖ⁻¹ * (cartanWeylGL (fundamentalCoweightDiag (n := m) ϖ r) * Zϖ)
          rw [hZ_cent, inv_mul_cancel_left]
        have hZ_inv_cent : cartanWeylGL u.1 * Zϖ⁻¹ = Zϖ⁻¹ * cartanWeylGL u.1 := by
          calc cartanWeylGL u.1 * Zϖ⁻¹ = Zϖ⁻¹ * (Zϖ * cartanWeylGL u.1) * Zϖ⁻¹ := by group
            _ = Zϖ⁻¹ * (cartanWeylGL u.1 * Zϖ) * Zϖ⁻¹ := by rw [← hZ_cent]
            _ = Zϖ⁻¹ * cartanWeylGL u.1 := by group
        have hcomm_u : cartanWeylGL u.1 * (Zϖ⁻¹ * fundamentalCoweightDiag (n := m) ϖ (k'.1 + 1)) =
            Zϖ⁻¹ * (cartanWeylGL u.1 * fundamentalCoweightDiag (n := m) ϖ (k'.1 + 1)) := by
          rw [← mul_assoc, hZ_inv_cent, mul_assoc]
        rw [htr_eq, hcomm_u, map_mul, map_mul]; rfl
    let _ : Fintype (K ⧸ sphericalDoubleCosetStab F m v ϖ r) := @Fintype.ofFinite _ hfin_r
    let _ : Fintype (K ⧸ sphericalDoubleCosetStab F m v ϖ (k'.1 + 1)) := @Fintype.ofFinite _ hfin'
    have hsum_reindex : Finset.univ.sum
        (sphericalCosetTerm (contragredientContRep π) (glOfAdicCompletion F m v) x hinv_dual ϖ r) =
        π (glOfAdicCompletion F m v Zϖ⁻¹) (Finset.univ.sum
          (sphericalCosetTerm π (glOfAdicCompletion F m v) x hinv ϖ (k'.1 + 1))) := by
      simp_rw [hterm_eq, ← map_sum]; congr 1
      exact Equiv.sum_comp qEquiv _
    change Finset.univ.sum
        (sphericalCosetTerm (contragredientContRep π) (glOfAdicCompletion F m v)
          x hinv_dual ϖ r) = _
    rw [hsum_reindex, hsum', ContinuousLinearMap.map_smul, hZ_inv_x, smul_smul,
      esymm_inv_eq_prod_inv_mul_esymm_sub α hr_le]
    have hexp_eq : (((k'.1 + 1 : ℕ) : ℝ) * ((m - (k'.1 + 1) : ℕ) : ℝ) / 2 : ℝ) =
        (((r : ℕ) : ℝ) * ((m - r : ℕ) : ℝ) / 2 : ℝ) := by
      rw [hk', Nat.sub_sub_self hr_le, mul_comm]
    rw [hexp_eq, hk']; congr 1; ring

/-- **Contragredient Unramified Satake Parameter Theorem**: for $m \ge 1$, if $\pi$ has unramified
Satake parameter $\alpha$ at $v$, then `contragredientContRep π` has unramified Satake parameter
$\alpha^{-1}$ at $v$. -/
theorem hasUnramifiedSatakeParameter_contragredientContRep {F : Type*} [Field F] [NumberField F]
    {m : ℕ} (hm : 1 ≤ m) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 F) F)) H}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin m → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) :
    HasUnramifiedSatakeParameter (contragredientContRep π) v (fun j ↦ (α j)⁻¹) := by
  obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
  have hinv_dual : ∀ k ∈ localHyperspecialSubgroup F m v,
      contragredientContRep π (glOfAdicCompletion F m v k) x₀ = x₀ := fun k hk ↦ by
    change π (cartanWeylGL (glOfAdicCompletion F m v k)) x₀ = x₀
    rw [cartanWeylGL_glOfAdicCompletion]
    exact hinv _ (cartanWeylGL_mem_localHyperspecialSubgroup hk)
  exact (hasUnramifiedSatakeParameter_iff _ _ _).mpr ⟨x₀, hinv_dual, hx₀,
    fun ϖ hϖ k ↦ contragredient_sphericalCosetSum hm π v α hinv heig hinv_dual ϖ hϖ k⟩

private def revBlockPartition {m : ℕ} (P : ParabolicBlockPartition m) : ParabolicBlockPartition m :=
  ⟨P.numBlocks, fun i ↦ Fin.rev (P.blockOf (Fin.rev i))⟩

private lemma revBlockPartition_involutive {m : ℕ} (P : ParabolicBlockPartition m) :
    revBlockPartition (revBlockPartition P) = P := by
  cases P; dsimp only [revBlockPartition]; congr; funext i; rw [Fin.rev_rev, Fin.rev_rev]

private lemma cartanWeylGL_mem_blockUnipotent_iff {m : ℕ} (P : ParabolicBlockPartition m)
    {R₀ : Type*} [CommRing R₀] (u : GL (Fin m) R₀) :
    cartanWeylGL u ∈ blockUnipotentSubgroup (revBlockPartition P) R₀ ↔
      u ∈ blockUnipotentSubgroup P R₀ := by
  have hdir : ∀ (Q : ParabolicBlockPartition m) (v : GL (Fin m) R₀),
      v ∈ blockUnipotentSubgroup Q R₀ →
        cartanWeylGL v ∈ blockUnipotentSubgroup (revBlockPartition Q) R₀ := by
    intro Q v hv
    rcases (mem_blockUnipotentSubgroup_iff Q).mp hv with ⟨hd1, hl1, hd2, hl2⟩
    have hstep : ∀ (x : GL (Fin m) R₀),
        (∀ a b, Q.blockOf a = Q.blockOf b → (x⁻¹).val a b = (1 : Matrix (Fin m) (Fin m) R₀) a b) →
        (∀ a b, Q.blockOf b < Q.blockOf a → (x⁻¹).val a b = 0) →
        (∀ i j, (revBlockPartition Q).blockOf i = (revBlockPartition Q).blockOf j →
          (cartanWeylGL x).val i j = (1 : Matrix (Fin m) (Fin m) R₀) i j) ∧
        (∀ i j, (revBlockPartition Q).blockOf j < (revBlockPartition Q).blockOf i →
          (cartanWeylGL x).val i j = 0) :=
      fun x hxd hxl ↦ ⟨fun i j hij ↦ by
          rw [cartanWeylGL_val_apply, hxd _ _ (Fin.rev_inj.mp hij).symm]
          have hrev_eq : (Fin.rev j = Fin.rev i) ↔ (i = j) :=
            ⟨fun h ↦ by simpa using (congrArg Fin.rev h).symm, fun h ↦ by rw [h]⟩
          by_cases h : i = j <;> simp [Matrix.one_apply, h, hrev_eq],
        fun i j hij ↦ by
          rw [cartanWeylGL_val_apply]; exact hxl _ _ (Fin.rev_lt_rev.mp hij)⟩
    obtain ⟨ha1, ha2⟩ := hstep v hd2 hl2
    obtain ⟨hb1, hb2⟩ := hstep v⁻¹ (by simpa using hd1) (by simpa using hl1)
    have hinv_cw : (cartanWeylGL v)⁻¹ = cartanWeylGL v⁻¹ := (map_inv cartanWeylGL v).symm
    exact (mem_blockUnipotentSubgroup_iff (revBlockPartition Q)).mpr
      ⟨ha1, ha2, fun i j hij ↦ hinv_cw ▸ hb1 i j hij, fun i j hij ↦ hinv_cw ▸ hb2 i j hij⟩
  refine ⟨fun h ↦ ?_, hdir P u⟩
  have hm' := hdir (revBlockPartition P) (cartanWeylGL u) h
  rwa [cartanWeylGL_involutive, revBlockPartition_involutive] at hm'

/-- **Contragredient Unitary Cuspidality**: if $\pi$ is a unitary cuspidal automorphic
representation of $\mathrm{GL}_m(\mathbb{A}_F)$ of central character $\omega$, then
`contragredientContRep π` is a unitary cuspidal automorphic representation of central character
$\omega^{-1}$. -/
theorem isUnitaryCuspidalAutomorphicRep_contragredientContRep {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F}
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    IsUnitaryCuspidalAutomorphicRep ω⁻¹ (contragredientContRep π) := by
  have hm := hπ.1
  have hω_inv : (ω⁻¹).shift = 0 := by
    have hω := hπ.2.1
    rw [HeckeCharacter.shift_eq_zero_iff] at hω ⊢
    intro c
    have hc : ω⁻¹ c = (ω c)⁻¹ := rfl
    rw [hc, Units.val_inv_eq_inv_val, norm_inv, hω c, inv_one]
  let pRev : ParabolicBlockPartition m ≃ ParabolicBlockPartition m :=
    { toFun := revBlockPartition
      invFun := revBlockPartition
      left_inv := revBlockPartition_involutive
      right_inv := revBlockPartition_involutive }
  refine isUnitaryCuspidalAutomorphicRep_of_mulEquiv hπ hω_inv
    cartanWeylGL continuous_cartanWeylGL continuous_cartanWeylGL
    (MulEquiv.inv (IdeleGroup (𝓞 F) F))
    (fun z ↦ by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [cartanWeylGL_val_apply, ← map_inv]
      change (Matrix.diagonal fun _ : Fin m ↦ ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F))
          (Fin.rev j) (Fin.rev i) =
        (Matrix.diagonal fun _ : Fin m ↦ ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) i j
      have hij : (Fin.rev j = Fin.rev i) ↔ (i = j) :=
        ⟨fun h ↦ by simpa using (congrArg Fin.rev h).symm, fun h ↦ by rw [h]⟩
      by_cases h : i = j <;> simp [h, hij])
    (fun z ↦ by
      change ω (QuotientGroup.mk z⁻¹) = ω⁻¹ (QuotientGroup.mk z)
      rw [QuotientGroup.mk_inv, map_inv]; rfl)
    cartanWeylGL
    (fun γ ↦ by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [cartanWeylGL_val_apply, ← map_inv, rationalGLHom_val_apply, rationalGLHom_val_apply,
        cartanWeylGL_val_apply])
    pRev
    (fun P hP ↦ by
      obtain ⟨hb, hmono, hsurj⟩ := (isProperBlockPartition_iff P).mp hP
      refine (isProperBlockPartition_iff (pRev P)).mpr
        ⟨hb, fun _ _ hij ↦ Fin.rev_le_rev.mpr (hmono (Fin.rev_le_rev.mpr hij)), ?_⟩
      change Function.Surjective (fun i : Fin m ↦ Fin.rev (P.blockOf (Fin.rev i)))
      intro b
      obtain ⟨i, hi⟩ := hsurj (Fin.rev b)
      exact ⟨Fin.rev i, by dsimp only; rw [Fin.rev_rev, hi, Fin.rev_rev]⟩)
    (fun P u ↦ cartanWeylGL_mem_blockUnipotent_iff P u)
    (fun P γ ↦ cartanWeylGL_mem_blockUnipotent_iff P γ)
    ?_
  obtain ⟨S₀, hS₀⟩ := hπ.2.2.2.2.2.2.2
  refine ⟨S₀, fun v hv ↦ ?_⟩
  obtain ⟨αv, hαv, hsph_v⟩ := hS₀ v hv
  refine ⟨fun j ↦ (αv j)⁻¹, hasUnramifiedSatakeParameter_contragredientContRep hm hαv,
    fun x hinv_dual ϖ hϖ k ↦ ?_⟩
  have hinv : ∀ k₀ ∈ localHyperspecialSubgroup F m v,
      π (glOfAdicCompletion F m v k₀) x = x := fun k₀ hk₀ ↦ by
    have hk' := hinv_dual (cartanWeylGL k₀) (cartanWeylGL_mem_localHyperspecialSubgroup hk₀)
    change π (cartanWeylGL (glOfAdicCompletion F m v (cartanWeylGL k₀))) x = x at hk'
    rwa [cartanWeylGL_glOfAdicCompletion, cartanWeylGL_involutive] at hk'
  exact contragredient_sphericalCosetSum hm π v αv hinv (hsph_v x hinv) hinv_dual ϖ hϖ k

private lemma map_ringHom_mem_blockUnipotent {m : ℕ} (P : ParabolicBlockPartition m)
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    {u : GL (Fin m) R₁} (hu : u ∈ blockUnipotentSubgroup P R₁) :
    Matrix.GeneralLinearGroup.map f u ∈ blockUnipotentSubgroup P R₂ := by
  rcases (mem_blockUnipotentSubgroup_iff P).mp hu with ⟨hd1, hl1, hd2, hl2⟩
  refine (mem_blockUnipotentSubgroup_iff P).mpr ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · change f (u.val i j) = _; rw [hd1 i j hij]; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · change f (u.val i j) = 0; rw [hl1 i j hij, map_zero]
  · rw [← map_inv]; change f ((u⁻¹).val i j) = _; rw [hd2 i j hij]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · rw [← map_inv]; change f ((u⁻¹).val i j) = 0; rw [hl2 i j hij, map_zero]

private lemma map_ringEquiv_mem_blockUnipotent_iff {m : ℕ} (P : ParabolicBlockPartition m)
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (e : R₁ ≃+* R₂) (u : GL (Fin m) R₁) :
    Matrix.GeneralLinearGroup.map e.toRingHom u ∈ blockUnipotentSubgroup P R₂ ↔
      u ∈ blockUnipotentSubgroup P R₁ := by
  refine ⟨fun h ↦ ?_, map_ringHom_mem_blockUnipotent P e.toRingHom⟩
  have hid : Matrix.GeneralLinearGroup.map e.symm.toRingHom
      (Matrix.GeneralLinearGroup.map e.toRingHom u) = u :=
    Units.ext <| Matrix.ext fun i j ↦ e.symm_apply_apply (u.val i j)
  simpa only [hid] using map_ringHom_mem_blockUnipotent P e.symm.toRingHom h

section CMConjugation

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- Involutive topological group automorphism on $\mathrm{GL}_m(\mathbb{A}_E)$ induced by CM
complex conjugation `IsCMField.complexConj E` via `TauCeti.GlobalNumberFields.adeleEquiv`. -/
def cmConjGL {m : ℕ} : GL (Fin m) (AdeleRing (𝓞 E) E) ≃* GL (Fin m) (AdeleRing (𝓞 E) E) :=
  let c := (IsCMField.complexConj E).toRingEquiv
  have hinv_fn : ∀ g : GL (Fin m) (AdeleRing (𝓞 E) E),
      Matrix.GeneralLinearGroup.map (adeleEquiv E E c).toRingHom
        (Matrix.GeneralLinearGroup.map (adeleEquiv E E c).toRingHom g) = g := fun g ↦ by
    have hc2 : c.trans c = RingEquiv.refl E := RingEquiv.ext (IsCMField.complexConj_apply_apply E)
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change adeleEquiv E E c (adeleEquiv E E c (g.val i j)) = g.val i j
    have h := RingEquiv.congr_fun (adeleEquiv_trans E E E c c) (g.val i j)
    rwa [hc2, adeleEquiv_refl] at h
  { toFun := Matrix.GeneralLinearGroup.map (adeleEquiv E E c).toRingHom
    invFun := Matrix.GeneralLinearGroup.map (adeleEquiv E E c).toRingHom
    left_inv := hinv_fn
    right_inv := hinv_fn
    map_mul' := map_mul (Matrix.GeneralLinearGroup.map (adeleEquiv E E c).toRingHom) }

/-- `cmConjGL E` is an involution on $\mathrm{GL}_m(\mathbb{A}_E)$. -/
@[simp, grind =]
theorem cmConjGL_involutive {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 E) E)) :
    cmConjGL E (cmConjGL E g) = g :=
  (cmConjGL E).left_inv g

private lemma cmConjGL_val_apply {m : ℕ} (g : GL (Fin m) (AdeleRing (𝓞 E) E)) (i j : Fin m) :
    (cmConjGL E g).val i j =
      adeleEquiv E E (IsCMField.complexConj E).toRingEquiv (g.val i j) :=
  rfl

private lemma continuous_cmConjGL {m : ℕ} : Continuous (cmConjGL E (m := m)) := by
  let c := (IsCMField.complexConj E).toRingEquiv
  have hc_mat : Continuous (fun M : Matrix (Fin m) (Fin m) (AdeleRing (𝓞 E) E) ↦
      M.map (adeleEquiv E E c)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_adeleEquiv E E c).comp ((continuous_apply j).comp (continuous_apply (i := i)))
  rw [Units.continuous_iff]
  have hval : (Units.val ∘ cmConjGL E (m := m)) =
      (fun M : Matrix (Fin m) (Fin m) (AdeleRing (𝓞 E) E) ↦ M.map (adeleEquiv E E c)) ∘
        Units.val := rfl
  have hinv : (fun g ↦ ((cmConjGL E (m := m) g)⁻¹).val) =
      (Units.val ∘ cmConjGL E (m := m)) ∘ Inv.inv :=
    funext fun g ↦ by rw [← map_inv]; rfl
  rw [hinv, hval]
  exact ⟨hc_mat.comp Units.continuous_val, (hc_mat.comp Units.continuous_val).comp continuous_inv⟩

/-- CM-conjugate Hecke character $\omega^c := \omega \circ c_{\mathbb{A}_E^\times / E^\times}$. -/
@[expose]
def cmConjHeckeChar (ω : HeckeCharacter E) : HeckeCharacter E :=
  ω.comp
    { toMonoidHom := (ideleClassEquiv (IsCMField.complexConj E).toRingEquiv).toMonoidHom
      continuous_toFun := continuous_ideleClassEquiv (IsCMField.complexConj E).toRingEquiv }

/-- CM-conjugate continuous representation $\pi^c(g) := \pi(\mathrm{cmConjGL}(g))$ on $H$. -/
@[expose]
def cmConjContRep {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H) :
    ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H :=
  ContRepresentation.ofMonoidHom (π.toMonoidHom.comp (cmConjGL E).toMonoidHom)

private def cmLocalEquiv (w : HeightOneSpectrum (𝓞 E)) :
    w.adicCompletion E ≃+* (conjPrime E w).adicCompletion E :=
  let v := w.under (𝓞 (maximalRealSubfield E))
  have : (conjPrime E w).asIdeal.LiesOver v.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (under_conjPrime E w)
  (HeightOneSpectrum.completionCongr v (IsCMField.complexConj E)
    (asIdeal_conjPrime_eq_smul E w)).toRingEquiv

private lemma valued_cmLocalEquiv_symm (w : HeightOneSpectrum (𝓞 E))
    (y : (conjPrime E w).adicCompletion E) :
    Valued.v ((cmLocalEquiv E w).symm y) = Valued.v y := by
  let v := w.under (𝓞 (maximalRealSubfield E))
  have : (conjPrime E w).asIdeal.LiesOver v.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (under_conjPrime E w)
  have h : Valued.v (cmLocalEquiv E w ((cmLocalEquiv E w).symm y)) =
      Valued.v ((cmLocalEquiv E w).symm y) :=
    HeightOneSpectrum.valued_completionCongr (v := v) (IsCMField.complexConj E)
      (asIdeal_conjPrime_eq_smul E w) ((cmLocalEquiv E w).symm y)
  exact h.symm.trans (congrArg Valued.v ((cmLocalEquiv E w).apply_symm_apply y))

private lemma finiteAdeleEquiv_cm_apply (a : FiniteAdeleRing (𝓞 E) E)
    (w : HeightOneSpectrum (𝓞 E)) :
    finiteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv a (conjPrime E w) =
      cmLocalEquiv E w (a w) := by
  let v := w.under (𝓞 (maximalRealSubfield E))
  let w' := conjPrime E w
  have hw' : w'.asIdeal.LiesOver v.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp (under_conjPrime E w)
  let c := IsCMField.complexConj E
  have hsemi := congrFun (semilocalEquiv_finiteAdeleSemilocalHom (K := maximalRealSubfield E)
    (L := E) (v := v) (finiteAdeleEquiv E E c.toRingEquiv a)) ⟨w', hw'⟩
  rw [← hsemi, finiteAdeleSemilocalHom_finiteAdeleEquiv v c a]
  have hmap_eq : Algebra.TensorProduct.map (AlgHom.id (v.adicCompletion (maximalRealSubfield E))
        (v.adicCompletion (maximalRealSubfield E))) (c : E →ₐ[maximalRealSubfield E] E)
        (finiteAdeleSemilocalHom E v a) =
      Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion (maximalRealSubfield E)) E c
        (finiteAdeleSemilocalHom E v a) := by
    induction (finiteAdeleSemilocalHom E v a) using TensorProduct.inductionOn with
    | tmul r x =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.baseChangeAutHom_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hmap_eq, semilocalEquiv_baseChangeAutHom (w := ⟨w, inferInstance⟩) (w' := ⟨w', hw'⟩)
    c (asIdeal_conjPrime_eq_smul E w), semilocalEquiv_finiteAdeleSemilocalHom]
  rfl

private lemma cmConjGL_glOfAdicCompletion_conjPrime {m : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (g : GL (Fin m) ((conjPrime E w).adicCompletion E)) :
    cmConjGL E (glOfAdicCompletion E m (conjPrime E w) g) =
      glOfAdicCompletion E m w
        (Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).symm.toRingHom g) := by
  let h : GL (Fin m) (w.adicCompletion E) :=
    Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).symm.toRingHom g
  have hfwd : cmConjGL E (glOfAdicCompletion E m w h) =
      glOfAdicCompletion E m (conjPrime E w) g := by
    have hgh : Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).toRingHom h = g :=
      Units.ext <| Matrix.ext fun i j ↦ (cmLocalEquiv E w).apply_symm_apply (g.val i j)
    rw [← hgh]
    apply Units.ext
    refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext E fun u ↦ ?_)
    · rw [cmConjGL_val_apply, adeleEquiv_fst]
      have h1 := congrFun (congrFun (glOfAdicCompletion_def E m w h).1 i) j
      have h2 := congrFun (congrFun (glOfAdicCompletion_def E m (conjPrime E w)
        (Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).toRingHom h)).1 i) j
      rw [Matrix.map_apply] at h1 h2; rw [h1, h2]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [cmConjGL_val_apply, adeleEquiv_snd]
      let u₀ := conjPrime E u
      have hu_eq : conjPrime E u₀ = u := conjPrime_conjPrime E u
      rw [← hu_eq, finiteAdeleEquiv_cm_apply E _ u₀]
      by_cases huw : u₀ = w
      · subst huw
        have h1 := congrFun (congrFun (glOfAdicCompletion_def E m u₀ h).2 i) j
        have h2 := congrFun (congrFun (glOfAdicCompletion_def E m (conjPrime E u₀)
          (Matrix.GeneralLinearGroup.map (cmLocalEquiv E u₀).toRingHom h)).2 i) j
        rw [Matrix.map_apply] at h1 h2; rw [h1, h2]; rfl
      · have hc_ne : conjPrime E u₀ ≠ conjPrime E w := fun hEq ↦ huw <| by
          rw [← conjPrime_conjPrime E u₀, hEq, conjPrime_conjPrime]
        have h1 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_val_snd_of_ne
          E m huw h) i) j
        have h2 := congrFun (congrFun (AutomorphicForm.glOfAdicCompletion_val_snd_of_ne
          E m hc_ne (Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).toRingHom h)) i) j
        rw [Matrix.map_apply] at h1 h2; rw [h1, h2]
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simpa only [cmConjGL_involutive] using congrArg (cmConjGL E) hfwd.symm

private lemma cmLocalGL_mem_hyperspecial_iff {m : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (k : GL (Fin m) ((conjPrime E w).adicCompletion E)) :
    Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).symm.toRingHom k ∈
        localHyperspecialSubgroup E m w ↔
      k ∈ localHyperspecialSubgroup E m (conjPrime E w) := by
  rw [mem_localHyperspecialSubgroup_iff_entries, mem_localHyperspecialSubgroup_iff_entries]
  have hmem_int : ∀ {u : HeightOneSpectrum (𝓞 E)} (z : u.adicCompletion E),
      z ∈ u.adicCompletionIntegers E ↔ Valued.v z ≤ 1 := fun z ↦ Valuation.mem_integer_iff _ _
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
    (forall_congr' fun i ↦ forall_congr' fun j ↦ ?_)
  · rw [hmem_int, hmem_int]
    change Valued.v ((cmLocalEquiv E w).symm (k.val i j)) ≤ 1 ↔ _
    rw [valued_cmLocalEquiv_symm]
  · rw [← map_inv, hmem_int, hmem_int]
    change Valued.v ((cmLocalEquiv E w).symm ((k⁻¹).val i j)) ≤ 1 ↔ _
    rw [valued_cmLocalEquiv_symm]

private lemma cmConj_sphericalCosetSum {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H)
    (w : HeightOneSpectrum (𝓞 E)) (α : Fin m → ℂˣ) {x : H}
    (hinv : ∀ k ∈ localHyperspecialSubgroup E m w, π (glOfAdicCompletion E m w k) x = x)
    (heig : ∀ (ϖ₀ : (w.adicCompletion E)ˣ), TauCeti.IsUniformizer (w.adicCompletion E) ϖ₀ →
      ∀ k : Fin m, ∃ hfin : Finite (localHyperspecialSubgroup E m w ⧸
          sphericalDoubleCosetStab E m w ϖ₀ (k.1 + 1)),
        (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (sphericalCosetTerm π (glOfAdicCompletion E m w) x hinv ϖ₀ (k.1 + 1)) =
          (((Ideal.absNorm w.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((m - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin m ↦ (α j : ℂ))
              (MvPolynomial.esymm (Fin m) ℂ (k.1 + 1))) • x)
    (hinv_cm : ∀ k ∈ localHyperspecialSubgroup E m (conjPrime E w),
      cmConjContRep E π (glOfAdicCompletion E m (conjPrime E w) k) x = x)
    (ϖ : ((conjPrime E w).adicCompletion E)ˣ)
    (hϖ : TauCeti.IsUniformizer ((conjPrime E w).adicCompletion E) ϖ)
    (k : Fin m) :
    ∃ hfin : Finite (localHyperspecialSubgroup E m (conjPrime E w) ⧸
        sphericalDoubleCosetStab E m (conjPrime E w) ϖ (k.1 + 1)),
      (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm (cmConjContRep E π) (glOfAdicCompletion E m (conjPrime E w)) x
          hinv_cm ϖ (k.1 + 1)) =
        (((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((m - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
          MvPolynomial.aeval (fun j : Fin m ↦ (α j : ℂ))
            (MvPolynomial.esymm (Fin m) ℂ (k.1 + 1))) • x := by
  let ϖ₀ : (w.adicCompletion E)ˣ := Units.map (cmLocalEquiv E w).symm.toMonoidHom ϖ
  have hϖ₀ : TauCeti.IsUniformizer (w.adicCompletion E) ϖ₀ := by
    rw [w.isUniformizer_iff_valued_eq_exp_neg_one]
    change Valued.v ((cmLocalEquiv E w).symm (ϖ : (conjPrime E w).adicCompletion E)) = _
    rw [valued_cmLocalEquiv_symm]
    exact (conjPrime E w).isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  obtain ⟨hfin₀, hsum₀⟩ := heig ϖ₀ hϖ₀ k
  let r := k.1 + 1
  have hfin_cw := finite_quotient_sphericalDoubleCosetStab (n := m) hϖ r
  refine ⟨hfin_cw, ?_⟩
  let mapSymm : GL (Fin m) ((conjPrime E w).adicCompletion E) →* GL (Fin m) (w.adicCompletion E) :=
    Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).symm.toRingHom
  let mapFwd : GL (Fin m) (w.adicCompletion E) →* GL (Fin m) ((conjPrime E w).adicCompletion E) :=
    Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).toRingHom
  have hfd_map : mapSymm (fundamentalCoweightDiag (n := m) ϖ r) =
      fundamentalCoweightDiag (n := m) ϖ₀ r := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change (cmLocalEquiv E w).symm ((fundamentalCoweightDiag (n := m) ϖ r).val i j) = _
    rw [coe_fundamentalCoweightDiag, coe_fundamentalCoweightDiag]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      split_ifs
      · rfl
      · simp only [Units.val_one, map_one]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]
  let Kw := localHyperspecialSubgroup E m w
  let Kcw := localHyperspecialSubgroup E m (conjPrime E w)
  let eqK : Kcw ≃* Kw :=
    { toFun := fun u ↦ ⟨mapSymm u.1, (cmLocalGL_mem_hyperspecial_iff E w u.1).mpr u.2⟩
      invFun := fun u ↦ ⟨mapFwd u.1, by
        rw [← cmLocalGL_mem_hyperspecial_iff E w]
        have hid : mapSymm (mapFwd u.1) = u.1 :=
          Units.ext <| Matrix.ext fun i j ↦ (cmLocalEquiv E w).symm_apply_apply (u.1.val i j)
        rw [hid]; exact u.2⟩
      left_inv := fun u ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦
        (cmLocalEquiv E w).apply_symm_apply (u.1.val i j)
      right_inv := fun u ↦ Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦
        (cmLocalEquiv E w).symm_apply_apply (u.1.val i j)
      map_mul' := fun a b ↦ Subtype.ext (map_mul mapSymm a.1 b.1) }
  have hmem_eqK : ∀ z : Kcw, eqK z ∈ sphericalDoubleCosetStab E m w ϖ₀ r ↔
      z ∈ sphericalDoubleCosetStab E m (conjPrime E w) ϖ r := fun z ↦ by
    rw [mem_sphericalDoubleCosetStab_iff, mem_sphericalDoubleCosetStab_iff, ← hfd_map]
    change (mapSymm (fundamentalCoweightDiag (n := m) ϖ r))⁻¹ * mapSymm z.1 *
      mapSymm (fundamentalCoweightDiag (n := m) ϖ r) ∈ Kw ↔ _
    rw [← map_inv, ← map_mul, ← map_mul]
    exact cmLocalGL_mem_hyperspecial_iff E w _
  let qEquiv := leftCosetEquivOfMulEquiv eqK hmem_eqK
  have hterm_eq : ∀ q : Kcw ⧸ sphericalDoubleCosetStab E m (conjPrime E w) ϖ r,
      sphericalCosetTerm (cmConjContRep E π) (glOfAdicCompletion E m (conjPrime E w)) x
        hinv_cm ϖ r q =
        sphericalCosetTerm π (glOfAdicCompletion E m w) x hinv ϖ₀ r (qEquiv q) := fun q ↦
    Quotient.inductionOn q fun u ↦ by
      have hq : qEquiv (Quotient.mk (QuotientGroup.leftRel _) u) =
          Quotient.mk (QuotientGroup.leftRel _) (eqK u) := rfl
      rw [hq, sphericalCosetTerm_mk, sphericalCosetTerm_mk]
      change π (cmConjGL E (glOfAdicCompletion E m (conjPrime E w) _)) x = _
      rw [cmConjGL_glOfAdicCompletion_conjPrime, map_mul, hfd_map]; rfl
  let _ : Fintype (Kcw ⧸ sphericalDoubleCosetStab E m (conjPrime E w) ϖ r) :=
    @Fintype.ofFinite _ hfin_cw
  let _ : Fintype (Kw ⧸ sphericalDoubleCosetStab E m w ϖ₀ r) :=
    @Fintype.ofFinite _ hfin₀
  have hsum_eq : Finset.univ.sum
      (sphericalCosetTerm (cmConjContRep E π) (glOfAdicCompletion E m (conjPrime E w)) x
        hinv_cm ϖ r) =
      Finset.univ.sum
        (sphericalCosetTerm π (glOfAdicCompletion E m w) x hinv ϖ₀ r) := by
    simp_rw [hterm_eq]; exact Equiv.sum_comp qEquiv _
  change Finset.univ.sum
      (sphericalCosetTerm (cmConjContRep E π) (glOfAdicCompletion E m (conjPrime E w)) x
        hinv_cm ϖ r) = _
  rw [hsum_eq, hsum₀, absNorm_isobaricConjPrime]

/-- **CM-Conjugate Unramified Satake Parameter Theorem**: if $\pi$ has unramified Satake parameter
$\alpha$ at $w$, then `cmConjContRep E π` has unramified Satake parameter $\alpha$ at
`conjPrime E w`. -/
theorem hasUnramifiedSatakeParameter_cmConjContRep {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H}
    {w : HeightOneSpectrum (𝓞 E)} {α : Fin m → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π w α) :
    HasUnramifiedSatakeParameter (cmConjContRep E π) (conjPrime E w) α := by
  obtain ⟨x₀, hinv, hx₀, heig⟩ := (hasUnramifiedSatakeParameter_iff π w α).mp hα
  have hinv_cm : ∀ k ∈ localHyperspecialSubgroup E m (conjPrime E w),
      cmConjContRep E π (glOfAdicCompletion E m (conjPrime E w) k) x₀ = x₀ := fun k hk ↦ by
    change π (cmConjGL E (glOfAdicCompletion E m (conjPrime E w) k)) x₀ = x₀
    rw [cmConjGL_glOfAdicCompletion_conjPrime]
    exact hinv _ ((cmLocalGL_mem_hyperspecial_iff E w k).mpr hk)
  exact (hasUnramifiedSatakeParameter_iff _ _ _).mpr ⟨x₀, hinv_cm, hx₀,
    fun ϖ hϖ k ↦ cmConj_sphericalCosetSum E π w α hinv heig hinv_cm ϖ hϖ k⟩

/-- **CM-Conjugate Unitary Cuspidality**: if $\pi$ is a unitary cuspidal automorphic representation
of $\mathrm{GL}_m(\mathbb{A}_E)$ of central character $\omega$, then `cmConjContRep E π` is a
unitary cuspidal automorphic representation of central character `cmConjHeckeChar E ω`. -/
theorem isUnitaryCuspidalAutomorphicRep_cmConjContRep {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    IsUnitaryCuspidalAutomorphicRep (cmConjHeckeChar E ω) (cmConjContRep E π) := by
  let c := (IsCMField.complexConj E).toRingEquiv
  have hω_cm : (cmConjHeckeChar E ω).shift = 0 := by
    have hω := hπ.2.1
    rw [HeckeCharacter.shift_eq_zero_iff] at hω ⊢
    exact fun q ↦ hω (ideleClassEquiv c q)
  have hc_inv : ∀ γ : GL (Fin m) E,
      Matrix.GeneralLinearGroup.map c.toRingHom
        (Matrix.GeneralLinearGroup.map c.toRingHom γ) = γ :=
    fun γ ↦ Units.ext <| Matrix.ext fun i j ↦ IsCMField.complexConj_apply_apply E _
  let γEquiv : GL (Fin m) E ≃* GL (Fin m) E :=
    { toFun := Matrix.GeneralLinearGroup.map c.toRingHom
      invFun := Matrix.GeneralLinearGroup.map c.toRingHom
      left_inv := hc_inv
      right_inv := hc_inv
      map_mul' := map_mul (Matrix.GeneralLinearGroup.map c.toRingHom) }
  refine isUnitaryCuspidalAutomorphicRep_of_mulEquiv hπ hω_cm
    (cmConjGL E) (continuous_cmConjGL E) (continuous_cmConjGL E)
    (Units.mapEquiv (adeleEquiv E E c).toMulEquiv)
    (fun z ↦ by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [cmConjGL_val_apply]
      by_cases hij : i = j <;> simp [hij, c])
    (fun z ↦ by
      change ω (QuotientGroup.mk (Units.map (adeleEquiv E E c).toMonoidHom z)) =
        ω (ideleClassEquiv c (QuotientGroup.mk z))
      rw [ideleClassEquiv_mk])
    γEquiv
    (fun γ ↦ Units.ext <| Matrix.ext fun i j ↦ adeleEquiv_algebraMap E E c (γ.val i j))
    (Equiv.refl _)
    (fun _ hP ↦ hP)
    (fun P u ↦ map_ringEquiv_mem_blockUnipotent_iff P (adeleEquiv E E c) u)
    (fun P γ ↦ map_ringEquiv_mem_blockUnipotent_iff P c γ)
    ?_
  classical
  obtain ⟨S₀, hS₀⟩ := hπ.2.2.2.2.2.2.2
  refine ⟨S₀.image (conjPrime E), fun u hu ↦ ?_⟩
  have hu_conj : conjPrime E u ∉ S₀ := fun hm ↦
    hu (Finset.mem_image.mpr ⟨conjPrime E u, hm, conjPrime_conjPrime E u⟩)
  obtain ⟨αu, hαu, hsph_u⟩ := hS₀ (conjPrime E u) hu_conj
  have hα_cm : HasUnramifiedSatakeParameter (cmConjContRep E π) u αu := by
    have h1 := hasUnramifiedSatakeParameter_cmConjContRep E hαu
    rwa [conjPrime_conjPrime] at h1
  refine ⟨αu, hα_cm, fun x hinv_cm ϖ hϖ k ↦ ?_⟩
  let w := conjPrime E u
  have hcw_eq : conjPrime E w = u := conjPrime_conjPrime E u
  revert hinv_cm ϖ hϖ
  rw [← hcw_eq]
  intro hinv_cm ϖ hϖ
  have hinv_w : ∀ k₀ ∈ localHyperspecialSubgroup E m w,
      π (glOfAdicCompletion E m w k₀) x = x := fun k₀ hk₀ ↦ by
    let k₁ := Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).toRingHom k₀
    have hk₁_symm : Matrix.GeneralLinearGroup.map (cmLocalEquiv E w).symm.toRingHom k₁ = k₀ :=
      Units.ext <| Matrix.ext fun _ _ ↦ (cmLocalEquiv E w).symm_apply_apply _
    have hk₁ : k₁ ∈ localHyperspecialSubgroup E m (conjPrime E w) :=
      (cmLocalGL_mem_hyperspecial_iff E w k₁).mp (hk₁_symm.symm ▸ hk₀)
    have h := hinv_cm k₁ hk₁
    change π (cmConjGL E (glOfAdicCompletion E m (conjPrime E w) k₁)) x = x at h
    rwa [cmConjGL_glOfAdicCompletion_conjPrime, hk₁_symm] at h
  exact cmConj_sphericalCosetSum E π w αu hinv_w (hsph_u x hinv_w) hinv_cm ϖ hϖ k

/-- CM-conjugate-contragredient continuous representation
$\pi^{c, \vee} := (\pi^\vee)^c$ on the Hilbert space $H$. -/
@[expose]
def cmConjContragredientContRep {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H) :
    ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H :=
  cmConjContRep E (contragredientContRep π)

/-- **CM-Conjugate-Contragredient Unitary Cuspidality**: $\pi^{c, \vee}$ is a unitary cuspidal
automorphic representation of central character `cmConjHeckeChar E ω⁻¹`. -/
theorem isUnitaryCuspidalAutomorphicRep_cmConjContragredientContRep {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    IsUnitaryCuspidalAutomorphicRep (cmConjHeckeChar E ω⁻¹)
      (cmConjContragredientContRep E π) :=
  isUnitaryCuspidalAutomorphicRep_cmConjContRep E
    (isUnitaryCuspidalAutomorphicRep_contragredientContRep hπ)

/-- **CM-Conjugate-Contragredient Unramified Satake Parameter Theorem**: for $m \ge 1$, if $\pi$
has unramified Satake parameter $\alpha$ at $w$, then `cmConjContragredientContRep E π` has
unramified Satake parameter $\alpha^{-1}$ at `conjPrime E w`. -/
theorem hasUnramifiedSatakeParameter_cmConjContragredientContRep {m : ℕ} (hm : 1 ≤ m)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin m) (AdeleRing (𝓞 E) E)) H}
    {w : HeightOneSpectrum (𝓞 E)} {α : Fin m → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π w α) :
    HasUnramifiedSatakeParameter (cmConjContragredientContRep E π)
      (conjPrime E w) (fun j ↦ (α j)⁻¹) :=
  hasUnramifiedSatakeParameter_cmConjContRep E
    (hasUnramifiedSatakeParameter_contragredientContRep hm hα)

end CMConjugation

end ContragredientAndCMConjugation

/-! ### Section 3: Shifted and Concatenated Satake Polynomial Identities -/

section ShiftedSatakeIdentities

/-- Concatenation `Fin.append` multiplies `AutomorphicForm.unramifiedSatakeInvPoly`. -/
theorem unramifiedSatakeInvPoly_append {n₁ n₂ : ℕ} (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) :
    unramifiedSatakeInvPoly (Fin.append α₁ α₂) =
      unramifiedSatakeInvPoly α₁ * unramifiedSatakeInvPoly α₂ := by
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def,
    Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.append_left]
  · exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.append_right]

/-- Scaling a Satake tuple by $c \in \mathbb{C}$ substitutes $c X$ into `unramifiedSatakeInvPoly`.
-/
theorem unramifiedSatakeInvPoly_mul_scale_eq_comp {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    unramifiedSatakeInvPoly (fun j ↦ c * α j) =
      (unramifiedSatakeInvPoly α).comp (C c * X) := by
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_mul]
  ring

/-- Nonzero scalar twists $c \neq 0$ preserve equality of `unramifiedSatakeInvPoly`. -/
theorem unramifiedSatakeInvPoly_eq_of_mul_scale_eq {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    {α β : Fin n → ℂ}
    (heq : unramifiedSatakeInvPoly (fun j ↦ c * α j) =
      unramifiedSatakeInvPoly (fun j ↦ c * β j)) :
    unramifiedSatakeInvPoly α = unramifiedSatakeInvPoly β := by
  have hcomp := congrArg (fun P : ℂ[X] ↦ P.comp (C c⁻¹ * X)) heq
  simpa only [unramifiedSatakeInvPoly_mul_scale_eq_comp, Polynomial.comp_assoc,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ hc, C_1, one_mul, Polynomial.comp_X] using hcomp

end ShiftedSatakeIdentities

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
