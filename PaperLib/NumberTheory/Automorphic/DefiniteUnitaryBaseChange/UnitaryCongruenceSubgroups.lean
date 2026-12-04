/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.LocalHermitianDiscriminant
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.FiniteAdele
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.GaloisAction
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Multiplicity

/-!
# Finite-Adelic Unitary Congruence Subgroups, CRT Bounds, Split Bounds, and Finite-Field Orders

Defines $\mathrm{U}(J)(\mathbb{A}_{E, f})$, $K(1)$, and $K(N) \trianglelefteq K(1)$ over a CM
number field $E$, and proves unconditional universal ($N^{[E:\mathbb{Q}] n^2}$), CRT prime-power
product, imaginary quadratic split-level ($N^{n^2}$), and finite-field unitary order
($|\mathrm{U}(H)(k)| = q^{n(n-1)/2}\prod_{j=1}^n(q^j-(-1)^j) \le 2q^{n^2} \le q^{n^2+1}$) bounds
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References
* G. Shimura, *Arithmetic of Unitary Groups*, Ann. of Math. (2) **79** (1964), 369–409.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93.
* L. C. Grove, *Classical Groups and Geometric Algebra*, GSM **39**, AMS, 2002, Ch. 10–11.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336** (2011), §1–2.
-/

public noncomputable section
open Complex Function IsDedekindDomain Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension BigOperators ComplexConjugate FiniteAdeleExtension
open scoped MatrixGroups NumberField RestrictedProduct TensorProduct
namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
/-! ### 1. Finite-Adelic CM Star Ring, Unitary Group, and Principal Congruence Subgroups -/
section FiniteAdelicUnitary
variable (E : Type*) [Field E] [NumberField E]
/-- Evaluation ring homomorphism from `FiniteAdeleRing (𝓞 E) E` to `w.adicCompletion E`. -/
def evalFiniteAdele (w : HeightOneSpectrum (𝓞 E)) :
    FiniteAdeleRing (𝓞 E) E →+* w.adicCompletion E :=
  RestrictedProduct.evalRingHom (fun u : HeightOneSpectrum (𝓞 E) ↦ u.adicCompletion E) w
/-- `evalFiniteAdele E w` evaluates a finite adele at the place `w`. -/
@[simp] theorem evalFiniteAdele_apply (w : HeightOneSpectrum (𝓞 E))
    (a : FiniteAdeleRing (𝓞 E) E) : evalFiniteAdele E w a = a w := by
  unfold evalFiniteAdele; rfl
/-- Local quotient ring $\mathcal{O}_{E_w} / N \mathcal{O}_{E_w}$ at a height-one prime $w$. -/
abbrev localQuotientRing (w : HeightOneSpectrum (𝓞 E)) (N : ℕ) : Type _ :=
  w.adicCompletionIntegers E ⧸ Ideal.span {(N : w.adicCompletionIntegers E)}
/-- Divisibility by $N$ in `w.adicCompletionIntegers E` formulated in the ambient completion. -/
theorem exists_natCast_mul_iff_mem_span (w : HeightOneSpectrum (𝓞 E)) (N : ℕ)
    (x y : w.adicCompletionIntegers E) :
    (∃ r : w.adicCompletionIntegers E, (x : w.adicCompletion E) - y =
        (N : w.adicCompletion E) * (r : w.adicCompletion E)) ↔
      x - y ∈ Ideal.span {(N : w.adicCompletionIntegers E)} := by
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Subtype.val hr⟩⟩
/-- Tensor isomorphism $E \otimes_{E^+} \mathbb{A}_{E^+, f} \simeq+* \mathbb{A}_{E, f}$. -/
def cmFiniteAdeleTensorEquiv :
    TensorProduct (maximalRealSubfield E) E
        (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ≃+*
      FiniteAdeleRing (𝓞 E) E :=
  (Algebra.TensorProduct.comm (maximalRealSubfield E) E _).toRingEquiv.trans
    (finiteAdeleBaseChangeAlgEquiv (maximalRealSubfield E) E).toRingEquiv
/-- Action of `cmFiniteAdeleTensorEquiv E` on a pure tensor $x \otimes a$. -/
theorem cmFiniteAdeleTensorEquiv_tmul (x : E)
    (a : FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    cmFiniteAdeleTensorEquiv E (x ⊗ₜ[maximalRealSubfield E] a) =
      finiteAdeleExtension (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) (𝓞 E) E a *
        algebraMap E (FiniteAdeleRing (𝓞 E) E) x := by
  unfold cmFiniteAdeleTensorEquiv; rw [RingEquiv.trans_apply]
  change (finiteAdeleBaseChangeAlgEquiv (maximalRealSubfield E) E).toAlgHom
    (Algebra.TensorProduct.comm (maximalRealSubfield E) E _ (x ⊗ₜ[maximalRealSubfield E] a)) = _
  rw [finiteAdeleBaseChangeAlgEquiv_toAlgHom, Algebra.TensorProduct.comm_tmul,
    finiteAdeleBaseChangeHom_tmul]
variable [IsCMField E]
/-- Restriction of CM complex conjugation `IsCMField.complexConj E` to $\mathcal{O}_E$. -/
def cmConjInt : 𝓞 E ≃+* 𝓞 E :=
  ⟨⟨fun x ↦ ⟨IsCMField.complexConj E x.1, x.2.map (IsCMField.complexConj E).toRingHom.toIntAlgHom⟩,
    fun x ↦ ⟨IsCMField.complexConj E x.1, x.2.map (IsCMField.complexConj E).toRingHom.toIntAlgHom⟩,
    fun x ↦ Subtype.ext (IsCMField.complexConj_apply_apply E x.1),
    fun x ↦ Subtype.ext (IsCMField.complexConj_apply_apply E x.1)⟩,
   fun a b ↦ Subtype.ext (map_mul _ a.1 b.1), fun a b ↦ Subtype.ext (map_add _ a.1 b.1)⟩
/-- Coercion of `cmConjInt E x` into $E$ agrees with `IsCMField.complexConj E`. -/
@[simp] theorem cmConjInt_coe (x : 𝓞 E) : (cmConjInt E x : E) = IsCMField.complexConj E x := by
  unfold cmConjInt; rfl
/-- `cmConjInt E` is an involution on $\mathcal{O}_E$. -/
@[simp] theorem cmConjInt_apply_apply (x : 𝓞 E) : cmConjInt E (cmConjInt E x) = x :=
  Subtype.ext (IsCMField.complexConj_apply_apply E x.1)
/-- Canonical CM complex-conjugation `StarRing` structure on `FiniteAdeleRing (𝓞 E) E`. -/
@[expose, instance_reducible] def cmFiniteAdeleStarRing : StarRing (FiniteAdeleRing (𝓞 E) E) where
  star := finiteAdeleEquiv E E (IsCMField.complexConj E).toRingEquiv
  star_involutive a := by
    let c := (IsCMField.complexConj E).toRingEquiv
    have hc2 : c.trans c = RingEquiv.refl E := RingEquiv.ext (IsCMField.complexConj_apply_apply E)
    simpa only [RingEquiv.trans_apply, hc2, finiteAdeleEquiv_refl, RingEquiv.refl_apply] using
      RingEquiv.congr_fun (finiteAdeleEquiv_trans E E E c c) a
  star_mul a b := by rw [map_mul, mul_comm]
  star_add a b := map_add _ a b
/-- On diagonally embedded elements of $E$, `cmFiniteAdeleStarRing E` agrees with CM conjugation. -/
theorem cmFiniteAdeleStarRing_star_algebraMap (x : E) :
    (cmFiniteAdeleStarRing E).star (algebraMap E (FiniteAdeleRing (𝓞 E) E) x) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) (IsCMField.complexConj E x) :=
  finiteAdeleEquiv_algebraMap E E (IsCMField.complexConj E).toRingEquiv x
private lemma conjPrime_liesOver (w : HeightOneSpectrum (𝓞 E)) :
    (conjPrime E w).asIdeal.LiesOver (w.under (𝓞 (maximalRealSubfield E))).asIdeal :=
  HeightOneSpectrum.under_eq_iff_liesOver.mp (under_conjPrime E w)
/-- Local completion ring isomorphism $E_w \simeq+* E_{\bar{w}}$ induced by CM conjugation. -/
def cmLocalCompEquiv (w : HeightOneSpectrum (𝓞 E)) :
    w.adicCompletion E ≃+* (conjPrime E w).adicCompletion E :=
  have := conjPrime_liesOver E w
  (HeightOneSpectrum.completionCongr (w.under (𝓞 (maximalRealSubfield E))) (IsCMField.complexConj E)
    (asIdeal_conjPrime_eq_smul E w)).toRingEquiv
private lemma valued_cmLocalCompEquiv (w : HeightOneSpectrum (𝓞 E)) (x : w.adicCompletion E) :
    Valued.v (cmLocalCompEquiv E w x) = Valued.v x :=
  have := conjPrime_liesOver E w
  HeightOneSpectrum.valued_completionCongr (v := w.under (𝓞 (maximalRealSubfield E)))
    (IsCMField.complexConj E) (asIdeal_conjPrime_eq_smul E w) x
/-- Compatibility of `cmLocalCompEquiv E w` with the diagonal embeddings of $E$. -/
theorem cmLocalCompEquiv_algebraMap (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    cmLocalCompEquiv E w (algebraMap E (w.adicCompletion E) x) =
      algebraMap E ((conjPrime E w).adicCompletion E) (IsCMField.complexConj E x) :=
  have := conjPrime_liesOver E w
  HeightOneSpectrum.completionCongr_algebraMap (v := w.under (𝓞 (maximalRealSubfield E)))
    (IsCMField.complexConj E) (asIdeal_conjPrime_eq_smul E w) x
/-- Local evaluation of `cmFiniteAdeleStarRing E` at the conjugate prime $\bar{w}$. -/
theorem cmFiniteAdeleStarRing_apply_conjPrime (a : FiniteAdeleRing (𝓞 E) E)
    (w : HeightOneSpectrum (𝓞 E)) :
    ((cmFiniteAdeleStarRing E).star a) (conjPrime E w) = cmLocalCompEquiv E w (a w) := by
  let v := w.under (𝓞 (maximalRealSubfield E)); let w' := conjPrime E w
  have hw' := conjPrime_liesOver E w; let c := IsCMField.complexConj E
  have hsemi := congrFun (semilocalEquiv_finiteAdeleSemilocalHom (K := maximalRealSubfield E)
    (L := E) (v := v) (finiteAdeleEquiv E E c.toRingEquiv a)) ⟨w', hw'⟩
  change (finiteAdeleEquiv E E c.toRingEquiv a) w' = _
  rw [← hsemi, finiteAdeleSemilocalHom_finiteAdeleEquiv v c a, show Algebra.TensorProduct.map
        (AlgHom.id (v.adicCompletion (maximalRealSubfield E)) _) (c : E →ₐ[maximalRealSubfield E] E)
        (finiteAdeleSemilocalHom E v a) =
      Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion (maximalRealSubfield E)) E c
        (finiteAdeleSemilocalHom E v a) from by
    induction (finiteAdeleSemilocalHom E v a) using TensorProduct.inductionOn with
    | tmul r x =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.baseChangeAutHom_tmul]
    | add _ _ hx hy => simp [map_add, hx, hy],
    semilocalEquiv_baseChangeAutHom (w := ⟨w, inferInstance⟩) (w' := ⟨w', hw'⟩)
      c (asIdeal_conjPrime_eq_smul E w), semilocalEquiv_finiteAdeleSemilocalHom]; rfl
/-- Local evaluation of `cmFiniteAdeleStarRing E` at a finite place $w$. -/
theorem cmFiniteAdeleStarRing_apply (a : FiniteAdeleRing (𝓞 E) E)
    (w : HeightOneSpectrum (𝓞 E)) :
    ((cmFiniteAdeleStarRing E).star a) w = (cmLocalCompEquiv E w).symm (a (conjPrime E w)) := by
  apply (cmLocalCompEquiv E w).injective
  rw [RingEquiv.apply_symm_apply, ← cmFiniteAdeleStarRing_apply_conjPrime E
    ((cmFiniteAdeleStarRing E).star a) w, (cmFiniteAdeleStarRing E).star_involutive]
/-- Restriction of `cmLocalCompEquiv E w` to local rings of integers. -/
def cmLocalIntEquiv (w : HeightOneSpectrum (𝓞 E)) :
    w.adicCompletionIntegers E ≃+* (conjPrime E w).adicCompletionIntegers E :=
  ⟨⟨fun x ↦ ⟨cmLocalCompEquiv E w x.1, by
      change Valued.v (cmLocalCompEquiv E w x.1) ≤ 1; rw [valued_cmLocalCompEquiv]; exact x.2⟩,
    fun y ↦ ⟨(cmLocalCompEquiv E w).symm y.1, by
      have h := valued_cmLocalCompEquiv E w ((cmLocalCompEquiv E w).symm y.1)
      rw [(cmLocalCompEquiv E w).apply_symm_apply] at h
      change Valued.v ((cmLocalCompEquiv E w).symm y.1) ≤ 1; rw [← h]; exact y.2⟩,
    fun x ↦ Subtype.ext ((cmLocalCompEquiv E w).symm_apply_apply x.1),
    fun y ↦ Subtype.ext ((cmLocalCompEquiv E w).apply_symm_apply y.1)⟩,
   fun a b ↦ Subtype.ext (map_mul _ a.1 b.1), fun a b ↦ Subtype.ext (map_add _ a.1 b.1)⟩
/-- Coercion of `cmLocalIntEquiv E w x` to $E_{\bar{w}}$ agrees with `cmLocalCompEquiv E w`. -/
@[simp] theorem cmLocalIntEquiv_coe (w : HeightOneSpectrum (𝓞 E)) (x : w.adicCompletionIntegers E) :
    (cmLocalIntEquiv E w x : (conjPrime E w).adicCompletion E) = cmLocalCompEquiv E w x.1 := by
  unfold cmLocalIntEquiv; rfl
/-- Compatibility of `(cmLocalIntEquiv E w).symm` with global integer embeddings. -/
theorem cmLocalIntEquiv_symm_algebraMap (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    (cmLocalIntEquiv E w).symm (algebraMap (𝓞 E) ((conjPrime E w).adicCompletionIntegers E) x) =
      algebraMap (𝓞 E) (w.adicCompletionIntegers E) (cmConjInt E x) := by
  apply (cmLocalIntEquiv E w).injective; rw [RingEquiv.apply_symm_apply]; apply Subtype.ext
  change algebraMap (𝓞 E) ((conjPrime E w).adicCompletion E) x =
    cmLocalCompEquiv E w (algebraMap (𝓞 E) (w.adicCompletion E) (cmConjInt E x))
  rw [IsScalarTower.algebraMap_apply (𝓞 E) E (w.adicCompletion E), cmLocalCompEquiv_algebraMap,
    IsScalarTower.algebraMap_apply (𝓞 E) E ((conjPrime E w).adicCompletion E)]
  congr 1; exact (IsCMField.complexConj_apply_apply E x.1).symm
/-- `cmFiniteAdeleTensorEquiv E` intertwines `cmTensorStarRing` with `cmFiniteAdeleStarRing`. -/
theorem cmFiniteAdeleTensorEquiv_star
    (z : TensorProduct (maximalRealSubfield E) E
      (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E))) :
    cmFiniteAdeleTensorEquiv E ((cmTensorStarRing E _).star z) =
      (cmFiniteAdeleStarRing E).star (cmFiniteAdeleTensorEquiv E z) := by
  let F := maximalRealSubfield E; let Af := FiniteAdeleRing (𝓞 F) F
  have hfix : ∀ a : Af, (cmFiniteAdeleStarRing E).star (finiteAdeleExtension (𝓞 F) F (𝓞 E) E a) =
      finiteAdeleExtension (𝓞 F) F (𝓞 E) E a := fun a ↦ by
    have h := congrArg Prod.snd (adeleGaloisAction_adeleExtension F E (IsCMField.complexConj E)
      ((0 : InfiniteAdeleRing F), a))
    rwa [adeleGaloisAction_snd, finiteAdeleGaloisAction_apply, adeleExtension_snd] at h
  refine TensorProduct.inductionOn z (fun x a ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · change cmFiniteAdeleTensorEquiv E (IsCMField.complexConj E x ⊗ₜ[F] a) = _
    rw [cmFiniteAdeleTensorEquiv_tmul, cmFiniteAdeleTensorEquiv_tmul,
      (cmFiniteAdeleStarRing E).star_mul, hfix a, cmFiniteAdeleStarRing_star_algebraMap, mul_comm]
  · change cmFiniteAdeleTensorEquiv E ((cmTensorStarRing E Af).star (u + v)) = _
    rw [(cmTensorStarRing E Af).star_add, map_add, ihu, ihv, map_add,
      (cmFiniteAdeleStarRing E).star_add]
/-- Finite-adelic unitary group $\mathrm{U}(J)(\mathbb{A}_{E, f})$. -/
@[expose] def finiteAdelicUnitary {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 E) E)) :=
  @UnitarySimilitude.U (Fin n) _ _ (FiniteAdeleRing (𝓞 E) E) _ (cmFiniteAdeleStarRing E)
    (J.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)))
/-- Membership characterization of `finiteAdelicUnitary E J`. -/
theorem mem_finiteAdelicUnitary_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (g : GL (Fin n) (FiniteAdeleRing (𝓞 E) E)) :
    g ∈ finiteAdelicUnitary E J ↔
      let _ : StarRing (FiniteAdeleRing (𝓞 E) E) := cmFiniteAdeleStarRing E
      g.val * J.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)) * g.valᴴ =
        J.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)) := by
  let _ : StarRing (FiniteAdeleRing (𝓞 E) E) := cmFiniteAdeleStarRing E
  exact UnitarySimilitude.mem_U_iff
/-- Diagonal rational embedding $\mathrm{U}(J)(E) \to* \mathrm{U}(J)(\mathbb{A}_{E, f})$. -/
@[expose] def cmRatToFiniteAdelicU {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    UnitarySimilitude.U J →* finiteAdelicUnitary E J where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)) g.1, by
      let _ : StarRing (FiniteAdeleRing (𝓞 E) E) := cmFiniteAdeleStarRing E
      rw [mem_finiteAdelicUnitary_iff]
      change g.1.val.map _ * J.map _ * (g.1.val.map _)ᴴ = J.map _
      rw [show (g.1.val.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)))ᴴ =
        (g.1.valᴴ).map (algebraMap E (FiniteAdeleRing (𝓞 E) E)) from
        Matrix.ext fun i j ↦ cmFiniteAdeleStarRing_star_algebraMap E (g.1.val j i),
        ← Matrix.map_mul, ← Matrix.map_mul, UnitarySimilitude.mem_U_iff.mp g.2]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
/-- Base-change isomorphism `cmUnitaryGroup E J Af ≃* finiteAdelicUnitary E J`. -/
def cmFiniteAdeleUnitaryEquiv {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    cmUnitaryGroup E J
        (FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ≃*
      finiteAdelicUnitary E J := by
  let F := maximalRealSubfield E; let Af := FiniteAdeleRing (𝓞 F) F
  let e := cmFiniteAdeleTensorEquiv E
  let _ : StarRing (TensorProduct F E Af) := cmTensorStarRing E Af
  let _ : StarRing (FiniteAdeleRing (𝓞 E) E) := cmFiniteAdeleStarRing E
  have hJ_fwd :
      (J.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] TensorProduct F E Af).toRingHom).map
        e.toRingHom = J.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)) :=
    Matrix.ext fun i j ↦ by
      simpa [e, map_one, one_mul] using cmFiniteAdeleTensorEquiv_tmul E (J i j) 1
  have hJ_bwd : (J.map (algebraMap E (FiniteAdeleRing (𝓞 E) E))).map e.symm.toRingHom =
      J.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] TensorProduct F E Af).toRingHom := by
    rw [← hJ_fwd]; exact Matrix.ext fun _ _ ↦ by simp
  have hstar_symm : ∀ y, e.symm ((cmFiniteAdeleStarRing E).star y) =
      (cmTensorStarRing E Af).star (e.symm y) := fun y ↦ e.injective <| by
    rw [RingEquiv.apply_symm_apply, cmFiniteAdeleTensorEquiv_star, RingEquiv.apply_symm_apply]
  refine
    { toFun := fun g ↦ ⟨Matrix.GeneralLinearGroup.map e.toRingHom g.1, ?_⟩
      invFun := fun g ↦ ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom g.1, ?_⟩
      left_inv := fun _ ↦ Subtype.ext <| Units.ext <| Matrix.ext fun _ _ ↦ e.symm_apply_apply _
      right_inv := fun _ ↦ Subtype.ext <| Units.ext <| Matrix.ext fun _ _ ↦ e.apply_symm_apply _
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1) }
  · rw [mem_finiteAdelicUnitary_iff, ← hJ_fwd]
    change g.1.val.map e.toRingHom * _ * (g.1.val.map e.toRingHom)ᴴ = _
    rw [show (g.1.val.map e.toRingHom)ᴴ = (g.1.valᴴ).map e.toRingHom from
      Matrix.ext fun i j ↦ (cmFiniteAdeleTensorEquiv_star E (g.1.val j i)).symm,
      ← Matrix.map_mul, ← Matrix.map_mul, UnitarySimilitude.mem_U_iff.mp g.2]
  · change Matrix.GeneralLinearGroup.map e.symm.toRingHom g.1 ∈ UnitarySimilitude.U _
    rw [UnitarySimilitude.mem_U_iff, ← hJ_bwd]
    change g.1.val.map e.symm.toRingHom * _ * (g.1.val.map e.symm.toRingHom)ᴴ = _
    rw [show (g.1.val.map e.symm.toRingHom)ᴴ = (g.1.valᴴ).map e.symm.toRingHom from
      Matrix.ext fun i j ↦ (hstar_symm (g.1.val j i)).symm,
      ← Matrix.map_mul, ← Matrix.map_mul, (mem_finiteAdelicUnitary_iff E J g.1).mp g.2]
/-- Integral level-$1$ subgroup $K(1) \le \mathrm{U}(J)(\mathbb{A}_{E, f})$. -/
def unitaryLevelOneSubgroup {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    Subgroup (finiteAdelicUnitary E J) where
  carrier := {g |
    (∀ i j (w : HeightOneSpectrum (𝓞 E)), g.1.val i j w ∈ w.adicCompletionIntegers E) ∧
    (∀ i j (w : HeightOneSpectrum (𝓞 E)),
      (g.1⁻¹ : GL (Fin n) (FiniteAdeleRing (𝓞 E) E)).val i j w ∈ w.adicCompletionIntegers E)}
  one_mem' := ⟨fun i j _ ↦ by by_cases h : i = j <;> [ (subst h; simp); simp [h] ],
    fun i j _ ↦ by by_cases h : i = j <;> [ (subst h; simp); simp [h] ]⟩
  mul_mem' {a b} ha hb := by
    have hmul : ∀ (A B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E)),
        (∀ i j w, A i j w ∈ w.adicCompletionIntegers E) →
        (∀ i j w, B i j w ∈ w.adicCompletionIntegers E) →
        ∀ i j w, (A * B) i j w ∈ w.adicCompletionIntegers E := fun A B hA hB i j w ↦ by
      change evalFiniteAdele E w ((A * B) i j) ∈ _
      rw [Matrix.mul_apply, map_sum]
      exact sum_mem fun k _ ↦ by rw [map_mul]; exact mul_mem (hA i k w) (hB k j w)
    refine ⟨hmul a.1.val b.1.val ha.1 hb.1, ?_⟩
    rw [show ((a * b).1⁻¹ : GL (Fin n) (FiniteAdeleRing (𝓞 E) E)).val = (b.1⁻¹).val * (a.1⁻¹).val
      from by change ((a.1 * b.1)⁻¹).val = _; rw [_root_.mul_inv_rev, Units.val_mul]]
    exact hmul _ _ hb.2 ha.2
  inv_mem' {g} hg := ⟨hg.2, by simpa using hg.1⟩
/-- Membership characterization of `unitaryLevelOneSubgroup E J`. -/
theorem mem_unitaryLevelOneSubgroup_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (g : finiteAdelicUnitary E J) :
    g ∈ unitaryLevelOneSubgroup E J ↔
      (∀ i j (w : HeightOneSpectrum (𝓞 E)), g.1.val i j w ∈ w.adicCompletionIntegers E) ∧
      (∀ i j (w : HeightOneSpectrum (𝓞 E)),
        (g.1⁻¹ : GL (Fin n) (FiniteAdeleRing (𝓞 E) E)).val i j w ∈ w.adicCompletionIntegers E) :=
  Iff.rfl
omit [IsCMField E] in
private lemma localIntGL_mul_one {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (A B : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 E) E))
    (hA : ∀ i j, A i j w ∈ w.adicCompletionIntegers E)
    (hB : ∀ i j, B i j w ∈ w.adicCompletionIntegers E) (hAB : A * B = 1) :
    Matrix.of (fun i j ↦ (⟨A i j w, hA i j⟩ : w.adicCompletionIntegers E)) *
      Matrix.of (fun i j ↦ (⟨B i j w, hB i j⟩ : w.adicCompletionIntegers E)) = 1 :=
  Matrix.ext fun i j ↦ Subtype.ext <| by
    change (w.adicCompletionIntegers E).subtype _ = _; rw [Matrix.mul_apply, map_sum]
    have h2 := congrArg (evalFiniteAdele E w) (congrFun (congrFun hAB i) j)
    rw [Matrix.mul_apply, map_sum] at h2
    have hs : (∑ k : Fin n, (w.adicCompletionIntegers E).subtype
          (⟨A i k w, hA i k⟩ * ⟨B k j w, hB k j⟩)) = evalFiniteAdele E w ((1 : Matrix _ _ _) i j) :=
      (Finset.sum_congr rfl fun k _ ↦ (map_mul (evalFiniteAdele E w) _ _).symm).trans h2
    simpa only [Matrix.of_apply] using hs.trans <| by
      by_cases hij : i = j <;> [ (subst hij; simp [Matrix.one_apply_eq]); simp [hij] ]
/-- Projection homomorphism from $K(1)$ to $\mathrm{GL}_n(\mathcal{O}_{E_w})$. -/
def localIntGL {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (w : HeightOneSpectrum (𝓞 E)) :
    unitaryLevelOneSubgroup E J →* GL (Fin n) (w.adicCompletionIntegers E) where
  toFun g :=
    ⟨Matrix.of fun i j ↦ ⟨g.1.1.val i j w, g.2.1 i j w⟩,
     Matrix.of fun i j ↦ ⟨(g.1.1⁻¹).val i j w, g.2.2 i j w⟩,
     localIntGL_mul_one E w _ _ (fun i j ↦ g.2.1 i j w) (fun i j ↦ g.2.2 i j w) (Units.mul_inv _),
     localIntGL_mul_one E w _ _ (fun i j ↦ g.2.2 i j w) (fun i j ↦ g.2.1 i j w) (Units.inv_mul _)⟩
  map_one' := Units.ext <| Matrix.ext fun i j ↦ Subtype.ext <| by
    by_cases hij : i = j <;> [ (subst hij; simp [Matrix.one_apply_eq]); simp [hij] ]
  map_mul' a b := Units.ext <| Matrix.ext fun i j ↦ Subtype.ext <| by
    change evalFiniteAdele E w ((a.1.1.val * b.1.1.val) i j) =
      (w.adicCompletionIntegers E).subtype _
    rw [Matrix.mul_apply, map_sum, Units.val_mul, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_mul (evalFiniteAdele E w) _ _
/-- Matrix entries of `localIntGL E J w g` coerced to $E_w$ equal the $w$-component of $g$. -/
theorem localIntGL_val_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (w : HeightOneSpectrum (𝓞 E))
    (g : unitaryLevelOneSubgroup E J) (i j : Fin n) :
    ((localIntGL E J w g).val i j : w.adicCompletion E) = g.1.1.val i j w := by
  unfold localIntGL; rfl
/-- Local unitary matrix identity at $w$ for any $g \in K(1)$ and integral lift $J_w$ of $J$. -/
theorem localIntGL_unitary_eq {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (w : HeightOneSpectrum (𝓞 E)) (Jw : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E))
    (hJw : Jw.map (w.adicCompletionIntegers E).subtype = J.map (algebraMap E (w.adicCompletion E)))
    (g : unitaryLevelOneSubgroup E J) :
    (localIntGL E J w g).val * Jw *
        ((localIntGL E J (conjPrime E w) g).val.map (cmLocalIntEquiv E w).symm.toRingHom)ᵀ =
      Jw := Matrix.ext fun i j ↦ Subtype.ext <| by
  have hgw := congrArg (evalFiniteAdele E w)
    (congrFun (congrFun ((mem_finiteAdelicUnitary_iff E J g.1.1).mp g.1.2) i) j)
  change (w.adicCompletionIntegers E).subtype _ = (w.adicCompletionIntegers E).subtype _
  rw [Matrix.mul_apply, map_sum,
    show (w.adicCompletionIntegers E).subtype (Jw i j) =
      algebraMap E (w.adicCompletion E) (J i j) from congrFun (congrFun hJw i) j]
  change _ = evalFiniteAdele E w ((J.map (algebraMap E (FiniteAdeleRing (𝓞 E) E))) i j)
  rw [← hgw, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_mul, Matrix.mul_apply, map_sum, Matrix.mul_apply, map_sum]
  refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    (cmFiniteAdeleStarRing_apply E (g.1.1.val j l) w).symm
  rw [map_mul, map_mul]; exact congrArg (g.1.1.val i m w * ·) (congrFun (congrFun hJw m) l)
/-- Local reduction homomorphism $K(1) \to* \mathrm{GL}_n(\mathcal{O}_{E_w}/N\mathcal{O}_{E_w})$. -/
def localReductionAt {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) :
    unitaryLevelOneSubgroup E J →* GL (Fin n) (localQuotientRing E w N) :=
  (Matrix.GeneralLinearGroup.map
    (Ideal.Quotient.mk (Ideal.span {(N : w.adicCompletionIntegers E)}))).comp (localIntGL E J w)
/-- Underlying matrix of `localReductionAt E J N w g`. -/
theorem localReductionAt_val {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) (g : unitaryLevelOneSubgroup E J) :
    (localReductionAt E J N w g).val =
      (localIntGL E J w g).val.map
        (Ideal.Quotient.mk (Ideal.span {(N : w.adicCompletionIntegers E)})) := by
  unfold localReductionAt; rfl
private def localReductionAll {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ) :
    unitaryLevelOneSubgroup E J →*
      ∀ w : HeightOneSpectrum (𝓞 E), GL (Fin n) (localQuotientRing E w N) :=
  MonoidHom.pi (localReductionAt E J N)
/-- Kernel characterization of `localReductionAt E J N w`. -/
theorem mem_ker_localReductionAt_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ)
    (w : HeightOneSpectrum (𝓞 E)) (g : unitaryLevelOneSubgroup E J) :
    g ∈ (localReductionAt E J N w).ker ↔
      ∀ i j : Fin n, ∃ r : w.adicCompletionIntegers E,
        g.1.1.val i j w - (1 : Matrix (Fin n) (Fin n) (w.adicCompletion E)) i j =
          (N : w.adicCompletion E) * (r : w.adicCompletion E) := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
  have hδ : ∀ i j : Fin n, ((if i = j then (1 : w.adicCompletionIntegers E) else 0 :
        w.adicCompletionIntegers E) : w.adicCompletion E) = (1 : Matrix _ _ _) i j ∧
      Ideal.Quotient.mk (Ideal.span {(N : w.adicCompletionIntegers E)})
        (if i = j then 1 else 0) = (1 : Matrix _ _ (localQuotientRing E w N)) i j := fun i j ↦ by
    by_cases hij : i = j <;> [ (subst hij; simp [Matrix.one_apply_eq]); simp [hij] ]
  refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij : Ideal.Quotient.mk (Ideal.span {(N : w.adicCompletionIntegers E)})
        ⟨g.1.1.val i j w, g.2.1 i j w⟩ = Ideal.Quotient.mk _ (if i = j then 1 else 0) := by
      rw [(hδ i j).2]; exact congrFun (congrFun h i) j
    exact (hδ i j).1 ▸ (exists_natCast_mul_iff_mem_span E w N _ _).mpr (Ideal.Quotient.eq.mp hij)
  · rw [← (hδ i j).2]
    exact Ideal.Quotient.eq.mpr <|
      (exists_natCast_mul_iff_mem_span E w N _ _).mp ((hδ i j).1 ▸ h i j)
/-- Principal congruence subgroup $K(N) \le K(1) \le \mathrm{U}(J)(\mathbb{A}_{E, f})$. -/
def unitaryPrincipalCongruence {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ) :
    Subgroup (finiteAdelicUnitary E J) :=
  (localReductionAll E J N).ker.map (unitaryLevelOneSubgroup E J).subtype
/-- Membership characterization of `unitaryPrincipalCongruence E J N`. -/
theorem mem_unitaryPrincipalCongruence_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ)
    (g : finiteAdelicUnitary E J) :
    g ∈ unitaryPrincipalCongruence E J N ↔
      g ∈ unitaryLevelOneSubgroup E J ∧
      ∀ i j (w : HeightOneSpectrum (𝓞 E)), ∃ r : w.adicCompletionIntegers E,
        g.1.val i j w - (1 : Matrix (Fin n) (Fin n) (w.adicCompletion E)) i j =
          (N : w.adicCompletion E) * (r : w.adicCompletion E) := by
  rw [unitaryPrincipalCongruence, Subgroup.mem_map]
  exact ⟨fun ⟨⟨g', hg'⟩, hker, hEq⟩ ↦ hEq ▸ ⟨hg', fun i j w ↦
    (mem_ker_localReductionAt_iff E J N w ⟨g', hg'⟩).mp (congrFun hker w) i j⟩,
    fun ⟨hg1, hcong⟩ ↦ ⟨⟨g, hg1⟩, MonoidHom.mem_ker.mpr <| funext fun w ↦
      (mem_ker_localReductionAt_iff E J N w ⟨g, hg1⟩).mpr fun i j ↦ hcong i j w, rfl⟩⟩
/-- Every principal congruence subgroup $K(N)$ is contained in $K(1)$. -/
theorem unitaryPrincipalCongruence_le_levelOne {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ) :
    unitaryPrincipalCongruence E J N ≤ unitaryLevelOneSubgroup E J := Subgroup.map_subtype_le _
/-- The level-$1$ principal congruence subgroup coincides with `unitaryLevelOneSubgroup E J`. -/
@[simp] theorem unitaryPrincipalCongruence_one {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    unitaryPrincipalCongruence E J 1 = unitaryLevelOneSubgroup E J := by
  ext g; rw [mem_unitaryPrincipalCongruence_iff]
  exact ⟨(·.1), fun hg ↦ ⟨hg, fun i j w ↦
    ⟨⟨g.1.val i j w - (1 : Matrix _ _ _) i j, sub_mem (hg.1 i j w)
      (by by_cases h : i = j <;> [ (subst h; simp); simp [h] ])⟩, by simp⟩⟩⟩
/-- Divisibility antitonicity: if $M \mid N$, then $K(N) \le K(M)$. -/
theorem unitaryPrincipalCongruence_anti {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {M N : ℕ}
    (hMN : M ∣ N) : unitaryPrincipalCongruence E J N ≤ unitaryPrincipalCongruence E J M := by
  rcases hMN with ⟨q, rfl⟩; intro g hg; rw [mem_unitaryPrincipalCongruence_iff] at hg ⊢
  refine ⟨hg.1, fun i j w ↦ ?_⟩; obtain ⟨r, hr⟩ := hg.2 i j w
  exact ⟨(q : w.adicCompletionIntegers E) * r, by push_cast; rw [hr, Nat.cast_mul]; ring⟩
/-- Every principal congruence subgroup $K(N)$ is normal in $K(1)$. -/
theorem unitaryPrincipalCongruence_normal_in_levelOne {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (N : ℕ) :
    ((unitaryPrincipalCongruence E J N).subgroupOf (unitaryLevelOneSubgroup E J)).Normal := by
  rw [show (unitaryPrincipalCongruence E J N).subgroupOf (unitaryLevelOneSubgroup E J) =
    (localReductionAll E J N).ker by
      ext g; simp [unitaryPrincipalCongruence, Subgroup.mem_subgroupOf, Subgroup.mem_map]]
  exact MonoidHom.normal_ker _

end FiniteAdelicUnitary
/-! ### 2. CRT Quotient Ring, Reduction Homomorphism, and Universal Index Bound -/
section UniversalIndexAndCRT
variable (E : Type*) [Field E] [NumberField E]
/-- Finite set of height-one primes of $\mathcal{O}_E$ dividing $N$ ($\emptyset$ for $N = 0$). -/
def primesDividing (N : ℕ) : Finset (HeightOneSpectrum (𝓞 E)) :=
  if hN : N = 0 then ∅
  else
    have hbot : (Ideal.span {(N : 𝓞 E)} : Ideal (𝓞 E)) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hN
    (Ideal.finite_factors hbot).toFinset
/-- Membership characterization of `primesDividing E N` for $0 < N$. -/
theorem mem_primesDividing_iff {N : ℕ} (hN : 0 < N) (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ primesDividing E N ↔ (N : 𝓞 E) ∈ w.asIdeal := by
  unfold primesDividing
  rw [dite_eq_right hN.ne', Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
omit [NumberField E] in
/-- Coprime natural numbers cannot both lie in a prime ideal $w$ of $\mathcal{O}_E$. -/
theorem not_mem_asIdeal_of_coprime (w : HeightOneSpectrum (𝓞 E)) {a b : ℕ}
    (ha : (a : 𝓞 E) ∈ w.asIdeal) (hcop : Nat.Coprime a b) : (b : 𝓞 E) ∉ w.asIdeal := by
  intro hb; obtain ⟨r, s, hrs⟩ := hcop.isCoprime
  have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
    have hc := congrArg (Int.cast (R := 𝓞 E)) hrs
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hc
    rw [← hc]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1 isUnit_one)
/-- Any natural number coprime to a rational integer in $w$ is a unit in $\mathcal{O}_{E_w}$. -/
theorem isUnit_natCast_adicCompletionIntegers_of_coprime (w : HeightOneSpectrum (𝓞 E)) {a b : ℕ}
    (ha : (a : 𝓞 E) ∈ w.asIdeal) (hcop : Nat.Coprime a b) :
    IsUnit (b : w.adicCompletionIntegers E) := by
  rw [← map_natCast (algebraMap (𝓞 E) (w.adicCompletionIntegers E))]
  exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := E) _).mpr
    (not_mem_asIdeal_of_coprime E w ha hcop)
/-- Identification of $N \mathcal{O}_{E_w}$ as $\mathfrak{m}_w^{v_w(N)}$. -/
theorem span_natCast_adicCompletionIntegers_eq_pow (w : HeightOneSpectrum (𝓞 E))
    {N : ℕ} (hN : 0 < N) :
    Ideal.span {(N : w.adicCompletionIntegers E)} =
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers E) ^
        multiplicity w.asIdeal (Ideal.span {(N : 𝓞 E)}) := by
  have hN0 : (N : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨e, he⟩ := w.exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow (K := E) hN0
  have hspan_eq : Ideal.span {(N : w.adicCompletionIntegers E)} =
      (Ideal.span {(N : 𝓞 E)}).map (algebraMap (𝓞 E) (w.adicCompletionIntegers E)) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmult := w.multiplicity_map_adicCompletionIntegers (K := E) (Ideal.span {(N : 𝓞 E)})
    (mt Ideal.span_singleton_eq_bot.mp hN0)
  rw [← hspan_eq, show (N : w.adicCompletionIntegers E) =
      algebraMap (𝓞 E) (w.adicCompletionIntegers E) (N : 𝓞 E) from (map_natCast _ N).symm,
    he] at hmult
  have hP : Prime (IsLocalRing.maximalIdeal (w.adicCompletionIntegers E)) :=
    Ideal.prime_of_isPrime (IsDiscreteValuationRing.not_a_field _) inferInstance
  rw [multiplicity_pow_self hP.ne_zero hP.not_isUnit e] at hmult
  simpa [map_natCast, hmult] using he
/-- Canonical ring isomorphism $\mathcal{O}_E / w^e \simeq+* \mathcal{O}_{E_w}/\mathfrak{m}_w^e$. -/
def quotientPowEquivAdicCompletionIntegers (w : HeightOneSpectrum (𝓞 E)) (e : ℕ) :
    (𝓞 E ⧸ w.asIdeal ^ e) ≃+*
      (w.adicCompletionIntegers E ⧸ IsLocalRing.maximalIdeal (w.adicCompletionIntegers E) ^ e) := by
  have hcoe : ∀ x : 𝓞 E, ((algebraMap (𝓞 E) (w.adicCompletionIntegers E) x :
        w.adicCompletionIntegers E) : w.adicCompletion E) =
      algebraMap (𝓞 E) (w.adicCompletion E) x := fun x ↦ by
    rw [← ValuationSubring.algebraMap_apply,
      ← w.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := E) x,
      IsScalarTower.algebraMap_apply (𝓞 E) E (w.adicCompletion E)]
  have hcomap : (IsLocalRing.maximalIdeal (w.adicCompletionIntegers E) ^ e).comap
      (algebraMap (𝓞 E) (w.adicCompletionIntegers E)) = w.asIdeal ^ e := by
    ext x; rw [Ideal.mem_comap, w.mem_maximalIdeal_pow_iff (K := E),
      w.mem_asIdeal_pow_iff_valued_algebraMap_le (K := E), hcoe x]; rfl
  refine RingEquiv.ofBijective (Ideal.quotientMap _ _ (le_of_eq hcomap.symm))
    ⟨Ideal.quotientMap_injective' (le_of_eq hcomap), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := w.exists_valued_sub_le (K := E) x e
  exact ⟨Ideal.Quotient.mk _ a, by
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, w.mem_maximalIdeal_pow_iff (K := E),
      AddSubgroupClass.coe_sub, hcoe a, Valuation.map_sub_swap]; exact ha⟩
private lemma span_natCast_eq_prod_primesDividing {N : ℕ} (hN : 0 < N) :
    (Ideal.span {(N : 𝓞 E)} : Ideal (𝓞 E)) =
      ∏ w ∈ primesDividing E N, w.asIdeal ^ multiplicity w.asIdeal (Ideal.span {(N : 𝓞 E)}) := by
  have hbot : (Ideal.span {(N : 𝓞 E)} : Ideal (𝓞 E)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hN.ne'
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hbot]
  exact finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ by
    rw [Function.mem_mulSupport] at hw; rw [Finset.mem_coe, mem_primesDividing_iff E hN]
    by_contra hnot
    exact hw (by rw [multiplicity_eq_zero_of_not_dvd (by rwa [Ideal.dvd_span_singleton]),
      pow_zero, Ideal.one_eq_top])
private lemma span_natCast_eq_iInf_primesDividing {N : ℕ} (hN : 0 < N) :
    (Ideal.span {(N : 𝓞 E)} : Ideal (𝓞 E)) =
      ⨅ w : primesDividing E N,
        w.1.asIdeal ^ multiplicity w.1.asIdeal (Ideal.span {(N : 𝓞 E)}) := by
  conv_lhs => rw [span_natCast_eq_prod_primesDividing E hN]
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime fun u _ v _ huv ↦ IsCoprime.pow
    (Ideal.isCoprime_iff_sup_eq.mpr
      (u.isMaximal.coprime_of_ne v.isMaximal fun h ↦ huv (HeightOneSpectrum.ext h))), iInf_subtype']
/-- **CRT Isomorphism**: $\mathcal{O}_E / N \mathcal{O}_E \simeq+* \prod_{w \mid N} R_w$. -/
def ringOfIntegersQuotientEquivPiLocal {N : ℕ} (hN : 0 < N) :
    (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)}) ≃+*
      ∀ w : primesDividing E N, localQuotientRing E w.1 N := by
  let f : primesDividing E N → Ideal (𝓞 E) := fun w ↦
    w.1.asIdeal ^ multiplicity w.1.asIdeal (Ideal.span {(N : 𝓞 E)})
  have hcop : Pairwise fun u v : primesDividing E N ↦ IsCoprime (f u) (f v) := fun u v huv ↦
    IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr (u.1.isMaximal.coprime_of_ne v.1.isMaximal
      fun h ↦ huv (Subtype.ext (HeightOneSpectrum.ext h))))
  exact ((Ideal.quotientEquivAlgOfEq ℤ (span_natCast_eq_iInf_primesDividing E hN)).toRingEquiv.trans
    (Ideal.quotientInfRingEquivPiQuotient f hcop)).trans (RingEquiv.piCongrRight fun w ↦
      (quotientPowEquivAdicCompletionIntegers E w.1 _).trans
        (Ideal.quotientEquivAlgOfEq ℤ
          (span_natCast_adicCompletionIntegers_eq_pow E w.1 hN).symm).toRingEquiv)
/-- Evaluation of `ringOfIntegersQuotientEquivPiLocal` on residue classes of global integers. -/
theorem ringOfIntegersQuotientEquivPiLocal_mk {N : ℕ} (hN : 0 < N) (x : 𝓞 E)
    (w : primesDividing E N) :
    ringOfIntegersQuotientEquivPiLocal E hN (Ideal.Quotient.mk _ x) w =
      Ideal.Quotient.mk _ (algebraMap (𝓞 E) (w.1.adicCompletionIntegers E) x) := by
  unfold ringOfIntegersQuotientEquivPiLocal quotientPowEquivAdicCompletionIntegers; rfl
/-- Exact cardinality of the CRT quotient ring $\prod_{w \mid N} R_w$: $N^{[E:\mathbb{Q}]}$. -/
theorem natCard_pi_localQuotientRing {N : ℕ} (hN : 0 < N) :
    Nat.card (∀ w : primesDividing E N, localQuotientRing E w.1 N) = N ^ Module.finrank ℚ E := by
  rw [← Nat.card_congr (ringOfIntegersQuotientEquivPiLocal E hN).toEquiv,
    ← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
/-- Finiteness of $\prod_{w \mid N} \mathcal{O}_{E_w} / N \mathcal{O}_{E_w}$ for $0 < N$. -/
theorem finite_pi_localQuotientRing {N : ℕ} (hN : 0 < N) :
    Finite (∀ w : primesDividing E N, localQuotientRing E w.1 N) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_pi_localQuotientRing E hN]; positivity)
private lemma piGLHom_mul_one {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] {n : ℕ}
    (A B : ∀ i, Matrix (Fin n) (Fin n) (R i)) (h : ∀ i, A i * B i = 1) :
    Matrix.of (fun a b i ↦ A i a b) * Matrix.of (fun a b i ↦ B i a b) = 1 :=
  Matrix.ext fun a b ↦ funext fun i ↦ by
    have hi := congrFun (congrFun (h i) a) b; rw [Matrix.mul_apply, Finset.sum_apply]
    by_cases hab : a = b
    · subst hab; simpa [Matrix.mul_apply, Matrix.one_apply_eq] using hi
    · simpa [Matrix.mul_apply, Matrix.one_apply_ne hab] using hi
private def piGLHom {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] {n : ℕ} :
    (∀ i, GL (Fin n) (R i)) →* GL (Fin n) (∀ i, R i) where
  toFun g := ⟨Matrix.of fun a b i ↦ (g i).val a b, Matrix.of fun a b i ↦ ((g i)⁻¹).val a b,
    piGLHom_mul_one _ _ fun i ↦ Units.mul_inv (g i),
    piGLHom_mul_one _ _ fun i ↦ Units.inv_mul (g i)⟩
  map_one' := Units.ext <| Matrix.ext fun a b ↦ funext fun _ ↦ by
    by_cases h : a = b <;> [ (subst h; simp); simp [h] ]
  map_mul' f g := Units.ext <| Matrix.ext fun a b ↦ funext fun i ↦ by
    simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_apply, Matrix.of_apply, Pi.mul_apply]
section ReductionAndBounds
variable [IsCMField E]
/-- Reduction homomorphism from $K(1)$ to $\mathrm{GL}_n$ of the CRT quotient ring mod $N$. -/
def unitaryLevelOneReduction {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ) :
    unitaryLevelOneSubgroup E J →*
      GL (Fin n) (∀ w : primesDividing E N, localQuotientRing E w.1 N) :=
  piGLHom.comp (MonoidHom.pi fun w : primesDividing E N ↦ localReductionAt E J N w.1)
private lemma unitaryLevelOneReduction_eq_one_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (N : ℕ)
    (g : unitaryLevelOneSubgroup E J) :
    unitaryLevelOneReduction E J N g = 1 ↔
      ∀ w : primesDividing E N, localReductionAt E J N w.1 g = 1 :=
  ⟨fun h w ↦ Units.ext <| Matrix.ext fun i j ↦ by
      have hval : (unitaryLevelOneReduction E J N g).val = 1 := congrArg Units.val h
      have hij := congrFun (congrFun (congrFun hval i) j) w
      by_cases heq : i = j
      · subst heq; simpa [unitaryLevelOneReduction, piGLHom, Matrix.one_apply_eq] using hij
      · simpa [unitaryLevelOneReduction, piGLHom, Matrix.one_apply_ne heq] using hij,
    fun h ↦ Units.ext <| Matrix.ext fun i j ↦ funext fun w ↦ by
      have hval : (localReductionAt E J N w.1 g).val = 1 := congrArg Units.val (h w)
      have hij := congrFun (congrFun hval i) j
      by_cases heq : i = j
      · subst heq; simpa [unitaryLevelOneReduction, piGLHom, Matrix.one_apply_eq] using hij
      · simpa [unitaryLevelOneReduction, piGLHom, Matrix.one_apply_ne heq] using hij⟩
/-- **Exact Kernel Identification**: for $0 < N$, $\ker(\mathrm{red}_N) = K(N)$. -/
theorem ker_unitaryLevelOneReduction {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {N : ℕ} (hN : 0 < N) :
    (unitaryLevelOneReduction E J N).ker =
      (unitaryPrincipalCongruence E J N).subgroupOf (unitaryLevelOneSubgroup E J) := by
  ext g; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_unitaryPrincipalCongruence_iff,
    unitaryLevelOneReduction_eq_one_iff]
  refine ⟨fun h ↦ ⟨g.2, fun i j w ↦ ?_⟩,
    fun ⟨_, hc⟩ w ↦ (mem_ker_localReductionAt_iff E J N w.1 g).mpr fun i j ↦ hc i j w.1⟩
  by_cases hw : (N : 𝓞 E) ∈ w.asIdeal
  · exact (mem_ker_localReductionAt_iff E J N w g).mp
      (h ⟨w, (mem_primesDividing_iff E hN w).mpr hw⟩) i j
  · have hu : IsUnit (N : w.adicCompletionIntegers E) := by
      rw [← map_natCast (algebraMap (𝓞 E) (w.adicCompletionIntegers E))]
      exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := E) (N : 𝓞 E)).mpr hw
    have hδ : ((if i = j then (1 : w.adicCompletionIntegers E) else 0 :
          w.adicCompletionIntegers E) : w.adicCompletion E) = (1 : Matrix _ _ _) i j := by
      by_cases hij : i = j <;> [ (subst hij; simp); simp [hij] ]
    rw [← hδ]
    exact (exists_natCast_mul_iff_mem_span E w N ⟨g.1.1.val i j w, g.2.1 i j w⟩ _).mpr
      (by rw [Ideal.span_singleton_eq_top.mpr hu]; exact Submodule.mem_top)
/-- Single-place kernel identification when $w$ is the unique prime dividing $N > 0$. -/
theorem ker_localReductionAt_eq_of_unique_prime {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {N : ℕ} (hN : 0 < N) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ primesDividing E N)
    (huniq : ∀ u, u ∈ primesDividing E N → u = w) :
    (localReductionAt E J N w).ker =
      (unitaryPrincipalCongruence E J N).subgroupOf (unitaryLevelOneSubgroup E J) := by
  ext g; rw [← ker_unitaryLevelOneReduction E J hN, MonoidHom.mem_ker, MonoidHom.mem_ker,
    unitaryLevelOneReduction_eq_one_iff]
  exact ⟨fun h u ↦ (huniq u.1 u.2).symm ▸ h, fun h ↦ h ⟨w, hw⟩⟩
/-- **Universal Unconditional Index Bound**: for every CM field $E$, $J \in M_n(E)$, and $0 < N$,
$[K(1) : K(N)] \le N^{[E:\mathbb{Q}] n^2}$ and $[K(1) : K(N)] \neq 0$. -/
theorem relIndex_unitaryPrincipalCongruence_le_universal {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {N : ℕ} (hN : 0 < N) :
    (unitaryPrincipalCongruence E J N).relIndex (unitaryLevelOneSubgroup E J) ≤
        N ^ (Module.finrank ℚ E * n ^ 2) ∧
      (unitaryPrincipalCongruence E J N).relIndex (unitaryLevelOneSubgroup E J) ≠ 0 := by
  let R := ∀ w : primesDividing E N, localQuotientRing E w.1 N
  have _ : Finite R := finite_pi_localQuotientRing E hN; obtain ⟨_⟩ := nonempty_fintype R
  have hrel : (unitaryPrincipalCongruence E J N).relIndex (unitaryLevelOneSubgroup E J) =
      Nat.card (unitaryLevelOneReduction E J N).range := by
    rw [Subgroup.relIndex, ← ker_unitaryLevelOneReduction E J hN]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have hinj : Function.Injective (fun x : (unitaryLevelOneReduction E J N).range ↦ x.1.val) :=
    fun _ _ h ↦ Subtype.ext (Units.ext h)
  have hmat : Nat.card (Matrix (Fin n) (Fin n) R) = N ^ (Module.finrank ℚ E * n ^ 2) := by
    rw [Nat.card_eq_fintype_card]; change Fintype.card (Fin n → Fin n → R) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← sq,
      ← Nat.card_eq_fintype_card, natCard_pi_localQuotientRing E hN, ← pow_mul]
  exact ⟨hrel.symm ▸ (Nat.card_le_card_of_injective _ hinj).trans_eq hmat,
    hrel.symm ▸ Nat.card_ne_zero.mpr ⟨⟨1, OneMemClass.one_mem _⟩, Finite.of_injective _ hinj⟩⟩
/-- Universal imaginary quadratic bound ($[K:\mathbb{Q}] = 2$): $[K(1):K(N)] \le N^{2n^2}$. -/
theorem relIndex_unitaryPrincipalCongruence_le_quad {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (hdeg : Module.finrank ℚ E = 2) {N : ℕ} (hN : 0 < N) :
    (unitaryPrincipalCongruence E J N).relIndex (unitaryLevelOneSubgroup E J) ≤
      N ^ (2 * n ^ 2) := by
  simpa [hdeg] using (relIndex_unitaryPrincipalCongruence_le_universal E J hN).1
/-- **CRT Subgroup Decomposition**: $K(N) = \bigcap_{p \mid N} K(p^{v_p(N)})$ inside $K(1)$. -/
theorem unitaryPrincipalCongruence_eq_iInf_primePowers {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    {N : ℕ} (hN : 0 < N) :
    (unitaryPrincipalCongruence E J N).subgroupOf (unitaryLevelOneSubgroup E J) =
      ⨅ p : N.primeFactors,
        (unitaryPrincipalCongruence E J (p.1 ^ N.factorization p.1)).subgroupOf
          (unitaryLevelOneSubgroup E J) := by
  refine le_antisymm (le_iInf fun p ↦ Subgroup.subgroupOf_mono _
    (unitaryPrincipalCongruence_anti E J (Nat.ordProj_dvd N p.1))) fun g hg ↦ ?_
  rw [Subgroup.mem_iInf] at hg; rw [Subgroup.mem_subgroupOf, mem_unitaryPrincipalCongruence_iff]
  refine ⟨g.2, fun i j w ↦ ?_⟩
  let δ : w.adicCompletionIntegers E := if i = j then 1 else 0
  have hδ : (δ : w.adicCompletion E) = (1 : Matrix _ _ _) i j := by
    by_cases hij : i = j <;> [ (subst hij; simp [δ]); simp [δ, hij] ]
  rw [← hδ]
  change ∃ r : w.adicCompletionIntegers E,
    ((⟨g.1.1.val i j w, g.2.1 i j w⟩ : w.adicCompletionIntegers E) : w.adicCompletion E) - δ =
      (N : w.adicCompletion E) * r
  rw [exists_natCast_mul_iff_mem_span]
  by_cases hw : (N : 𝓞 E) ∈ w.asIdeal
  · have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hN.ne').symm
    obtain ⟨p, hp_mem, hpw⟩ := w.isPrime.prod_mem_iff.mp (show (∏ p ∈ N.primeFactors,
      ((p ^ N.factorization p : ℕ) : 𝓞 E)) ∈ w.asIdeal by simpa only [← Nat.cast_prod, ← hprod])
    have hp_w : (p : 𝓞 E) ∈ w.asIdeal := w.isPrime.mem_of_pow_mem _ (by simpa using hpw)
    have hmem_p : ⟨g.1.1.val i j w, g.2.1 i j w⟩ - δ ∈
        Ideal.span {((p ^ N.factorization p : ℕ) : w.adicCompletionIntegers E)} :=
      (exists_natCast_mul_iff_mem_span E w _ _ δ).mp
        (hδ ▸ ((mem_unitaryPrincipalCongruence_iff E J _ g.1).mp (hg ⟨p, hp_mem⟩)).2 i j w)
    let M : ℕ := ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q
    have hNM : N = p ^ N.factorization p * M := by
      conv_lhs => rw [hprod]
      exact (Finset.mul_prod_erase N.primeFactors (fun q ↦ q ^ N.factorization q) hp_mem).symm
    have hM_unit : IsUnit (M : w.adicCompletionIntegers E) := by
      dsimp only [M]; push_cast
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun q hq ↦ ?_
      rw [← Nat.cast_pow]
      exact isUnit_natCast_adicCompletionIntegers_of_coprime E w hp_w
        (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp_mem)
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))).mpr
          (Finset.ne_of_mem_erase hq).symm).pow_right _)
    rwa [show Ideal.span {(N : w.adicCompletionIntegers E)} =
        Ideal.span {((p ^ N.factorization p : ℕ) : w.adicCompletionIntegers E)} by
      conv_lhs => rw [hNM, Nat.cast_mul]; exact Ideal.span_singleton_mul_right_unit hM_unit _]
  · rw [Ideal.span_singleton_eq_top.mpr (by
      rw [← map_natCast (algebraMap (𝓞 E) (w.adicCompletionIntegers E))]
      exact (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := E) (N : 𝓞 E)).mpr hw)]
    exact Submodule.mem_top
/-- **CRT Product Bound**: $[K(1) : K(N)] \le \prod_{p \mid N} [K(1) : K(p^{v_p(N)})]$. -/
theorem relIndex_unitaryPrincipalCongruence_le_prod_primePowers {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) {N : ℕ} (hN : 0 < N) :
    (unitaryPrincipalCongruence E J N).relIndex (unitaryLevelOneSubgroup E J) ≤
      ∏ p ∈ N.primeFactors,
        (unitaryPrincipalCongruence E J (p ^ N.factorization p)).relIndex
          (unitaryLevelOneSubgroup E J) := by
  rw [Subgroup.relIndex, unitaryPrincipalCongruence_eq_iInf_primePowers E J hN]
  have hle := Subgroup.index_iInf_le (fun p : N.primeFactors ↦
    (unitaryPrincipalCongruence E J (p.1 ^ N.factorization p.1)).subgroupOf
      (unitaryLevelOneSubgroup E J))
  rwa [Finset.prod_coe_sort N.primeFactors (fun p ↦
    ((unitaryPrincipalCongruence E J (p ^ N.factorization p)).subgroupOf
      (unitaryLevelOneSubgroup E J)).index)] at hle
end ReductionAndBounds
end UniversalIndexAndCRT
/-! ### 3. Imaginary Quadratic Split-Prime and Split-Level Bounds -/
section ImaginaryQuadraticSplit
variable {K : Type*} [Field K] [NumberField K]
/-- Product of prime-power norms above a rational prime $p$ in a quadratic number field $K$. -/
theorem prod_absNorm_primesDividing_prime (hdeg : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) :
    ∏ w ∈ primesDividing K p,
      w.asIdeal.absNorm ^ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
  have hnorm := congrArg Ideal.absNorm (span_natCast_eq_prod_primesDividing K hp.pos)
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg, map_prod] at hnorm
  simpa only [map_pow] using hnorm.symm
/-- Every prime ideal $u \mid p$ in a quadratic field has $p \mid N(u)$ and $v_u(p) \ge 1$. -/
theorem prime_dvd_absNorm_and_mult_pos (hdeg : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {u : HeightOneSpectrum (𝓞 K)} (hu : u ∈ primesDividing K p) :
    p ∣ u.asIdeal.absNorm ∧ 1 ≤ multiplicity u.asIdeal (Ideal.span {(p : 𝓞 K)}) := by
  have hu_mem : (p : 𝓞 K) ∈ u.asIdeal := (mem_primesDividing_iff K hp.pos u).mp hu
  have h1 : u.asIdeal.absNorm ∣ p ^ 2 := by
    have := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_singleton_le_iff_mem u.asIdeal |>.mpr hu_mem)
    rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg] at this
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp h1
  have hgt := NumberField.HeightOneSpectrum.one_lt_absNorm u
  have hk_pos : 1 ≤ k := by
    by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, pow_zero] at hk_eq; omega
  have hbot : (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hle := le_emultiplicity_of_pow_dvd (pow_one u.asIdeal ▸ Ideal.dvd_span_singleton.mpr hu_mem)
  rw [(FiniteMultiplicity.of_prime_left u.prime hbot).emultiplicity_eq_multiplicity] at hle
  exact ⟨hk_eq ▸ dvd_pow_self p (by omega), by exact_mod_cast hle⟩
variable [IsCMField K]
/-- Decomposition data of a split prime $p$ ($w \neq \bar{w}$) in an imaginary quadratic field. -/
theorem split_prime_info (hdeg : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesDividing K p) (hsplit : w ≠ conjPrime K w) :
    (∀ u, u ∈ primesDividing K p ↔ u = w ∨ u = conjPrime K w) ∧
    w.asIdeal.absNorm = p ∧ multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1 := by
  classical
  have hprod := prod_absNorm_primesDividing_prime hdeg hp
  have hw_conj : conjPrime K w ∈ primesDividing K p := by
    rw [mem_primesDividing_iff K hp.pos] at hw ⊢
    rw [mem_asIdeal_conjPrime_iff, map_natCast]; exact hw
  have hpair_sub : ({w, conjPrime K w} : Finset _) ⊆ primesDividing K p := fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hw
    · exact Finset.mem_singleton.mp hu' ▸ hw_conj
  let f (u : HeightOneSpectrum (𝓞 K)) :=
    u.asIdeal.absNorm ^ multiplicity u.asIdeal (Ideal.span {(p : 𝓞 K)})
  have hge : ∀ u ∈ primesDividing K p, p ≤ u.asIdeal.absNorm ∧
      1 ≤ multiplicity u.asIdeal (Ideal.span {(p : 𝓞 K)}) := fun u hu ↦
    ⟨Nat.le_of_dvd (NumberField.HeightOneSpectrum.one_lt_absNorm u |>.trans_le' (by omega))
      (prime_dvd_absNorm_and_mult_pos hdeg hp hu).1, (prime_dvd_absNorm_and_mult_pos hdeg hp hu).2⟩
  have hle_p2 : f w * f (conjPrime K w) ≤ p ^ 2 := by
    have hd := Finset.prod_dvd_prod_of_subset _ _ f hpair_sub
    rw [Finset.prod_pair hsplit, hprod] at hd; exact Nat.le_of_dvd (pow_pos hp.pos 2) hd
  have hfw_ge : p ≤ f w := (hge w hw).1.trans (Nat.le_self_pow (by have := (hge w hw).2; omega) _)
  have hfwc_ge : p ≤ f (conjPrime K w) := (hge _ hw_conj).1.trans
    (Nat.le_self_pow (by have := (hge _ hw_conj).2; omega) _)
  have hfw_eq : f w = p := by nlinarith [hp.pos]
  have hfwc_eq : f (conjPrime K w) = p := by nlinarith [hp.pos]
  have hwnorm : w.asIdeal.absNorm = p := le_antisymm
    ((Nat.le_self_pow (by have := (hge w hw).2; omega) _).trans_eq hfw_eq) (hge w hw).1
  have hew1 : multiplicity w.asIdeal (Ideal.span {(p : 𝓞 K)}) = 1 := by
    by_contra hne
    have h3 : p ^ 2 ≤ f w := by
      dsimp only [f]; rw [hwnorm]
      exact Nat.pow_le_pow_right hp.pos (by have := (hge w hw).2; omega)
    nlinarith [hp.two_le]
  refine ⟨fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ hu.elim (· ▸ hw) (· ▸ hw_conj)⟩, hwnorm, hew1⟩
  by_contra hnot; push Not at hnot
  have hd3 := Finset.prod_dvd_prod_of_subset (insert u {w, conjPrime K w}) (primesDividing K p) f
    (Finset.insert_subset hu hpair_sub)
  rw [Finset.prod_insert (by simp [hnot.1, hnot.2]), Finset.prod_pair hsplit, hfw_eq, hfwc_eq,
    ← sq, hprod] at hd3
  have hle3 := Nat.le_of_dvd (pow_pos hp.pos 2) hd3
  have hfu : 2 ≤ f u := hp.two_le.trans <| (hge u hu).1.trans
    (Nat.le_self_pow (by have := (hge u hu).2; omega) _)
  nlinarith [hp.two_le]
/-- **Sharp Split Prime-Power Bound**: at a split prime $p$ ($w \neq \bar{w}$) with $J \in
\mathrm{GL}_n(\mathcal{O}_{K_w})$, $[K(1) : K(p^a)] \le p^{a n^2}$ ($<$ for $n, a \ge 1$). -/
theorem relIndex_unitaryPrincipalCongruence_split_primePow_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) K) {p : ℕ} (hp : p.Prime)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∈ primesDividing K p) (hsplit : w ≠ conjPrime K w)
    (hJw : ∃ Jw : GL (Fin n) (w.adicCompletionIntegers K),
      Jw.val.map (w.adicCompletionIntegers K).subtype = J.map (algebraMap K (w.adicCompletion K)))
    (a : ℕ) :
    (unitaryPrincipalCongruence K J (p ^ a)).relIndex (unitaryLevelOneSubgroup K J) ≤
        p ^ (a * n ^ 2) ∧
      (1 ≤ n → 1 ≤ a →
        (unitaryPrincipalCongruence K J (p ^ a)).relIndex (unitaryLevelOneSubgroup K J) <
          p ^ (a * n ^ 2)) := by
  obtain ⟨Jw, hJw_eq⟩ := hJw; obtain ⟨hmem_p, hwnorm, hew1⟩ := split_prime_info hdeg hp hw hsplit
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have hcard_loc : Nat.card (localQuotientRing K w (p ^ a)) = p ^ a := by
    have hbot : (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
      rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
    have hmult : multiplicity w.asIdeal (Ideal.span {((p ^ a : ℕ) : 𝓞 K)}) = a := by
      rw [Nat.cast_pow, ← Ideal.span_singleton_pow]
      have h1 := emultiplicity_pow (a := Ideal.span {(p : 𝓞 K)}) (k := a) w.prime
      rw [(FiniteMultiplicity.of_prime_left w.prime
            (pow_ne_zero a hbot)).emultiplicity_eq_multiplicity,
        (FiniteMultiplicity.of_prime_left w.prime hbot).emultiplicity_eq_multiplicity,
        hew1, Nat.cast_one, mul_one] at h1
      exact_mod_cast h1
    have hspan := span_natCast_adicCompletionIntegers_eq_pow K w hpa_pos; rw [hmult] at hspan
    let e := (quotientPowEquivAdicCompletionIntegers K w a).trans
      (Ideal.quotientEquivAlgOfEq ℤ hspan.symm).toRingEquiv
    rw [← Nat.card_congr e.toEquiv, ← Ideal.absNorm_eq_natCard, map_pow, hwnorm]
  have hker_eq : (localReductionAt K J (p ^ a) w).ker =
      (unitaryPrincipalCongruence K J (p ^ a)).subgroupOf (unitaryLevelOneSubgroup K J) := by
    ext g; rw [← ker_unitaryLevelOneReduction K J hpa_pos, MonoidHom.mem_ker, MonoidHom.mem_ker,
      unitaryLevelOneReduction_eq_one_iff]
    have hpa_primes : ∀ u ∈ primesDividing K (p ^ a), u = w ∨ u = conjPrime K w := fun u hu ↦
      (hmem_p u).mp <| (mem_primesDividing_iff K hp.pos u).mpr <|
        u.isPrime.mem_of_pow_mem a (by simpa using (mem_primesDividing_iff K hpa_pos u).mp hu)
    refine ⟨fun hkw u ↦ (hpa_primes u.1 u.2).elim (· ▸ hkw) fun huwc ↦ huwc ▸ ?_, fun hred ↦ ?_⟩
    · let σ := (cmLocalIntEquiv K w).symm
      let gw := localIntGL K J w g; let gwc := localIntGL K J (conjPrime K w) g
      have hsolve : (gwc.val.map σ.toRingHom)ᵀ = (Jw⁻¹).val * (gw⁻¹).val * Jw.val := by
        calc (gwc.val.map σ.toRingHom)ᵀ
            = ((Jw⁻¹).val * ((gw⁻¹).val * gw.val) * Jw.val) * (gwc.val.map σ.toRingHom)ᵀ := by
              rw [Units.inv_mul, Matrix.mul_one, Units.inv_mul, Matrix.one_mul]
          _ = (Jw⁻¹).val * (gw⁻¹).val * Jw.val := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc gw.val, localIntGL_unitary_eq K J w Jw.val hJw_eq g]
      let q_w := Ideal.Quotient.mk (Ideal.span {((p ^ a : ℕ) : w.adicCompletionIntegers K)})
      have hgw_inv_mod : (gw⁻¹).val.map q_w = 1 := by
        have h1 := congrArg Units.val (map_inv (Matrix.GeneralLinearGroup.map q_w) gw)
        change ((localReductionAt K J (p ^ a) w g)⁻¹).val = (gw⁻¹).val.map q_w at h1
        rw [hkw, inv_one] at h1; exact h1.symm
      have htr_mod : ((gwc.val.map σ.toRingHom)ᵀ).map q_w = 1 := by
        rw [hsolve, Matrix.map_mul, Matrix.map_mul, hgw_inv_mod, Matrix.mul_one,
          ← Matrix.map_mul, Units.inv_mul]
        exact Matrix.ext fun i j ↦ by
          by_cases h : i = j <;> [ (subst h; simp [Matrix.one_apply_eq]); simp [h] ]
      refine Units.ext <| Matrix.ext fun i j ↦ ?_
      have hji := congrFun (congrFun htr_mod j) i
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq.mp <| show
        q_w (σ (gwc.val i j)) = q_w (if i = j then 1 else 0) by
          by_cases hij : i = j
          · subst hij; simpa [q_w, Matrix.one_apply_eq] using hji
          · simpa [q_w, Matrix.one_apply_ne (Ne.symm hij), hij] using hji
      have h2 := congrArg σ.symm hr
      rw [map_sub, map_mul, RingEquiv.symm_apply_apply, map_natCast] at h2
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, map_one] at h2
        simpa [localReductionAt, gwc, Matrix.one_apply_eq] using
          Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨σ.symm r, h2⟩)
      · simp only [hij, ↓reduceIte, map_zero] at h2
        simpa [localReductionAt, gwc, hij] using
          Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨σ.symm r, h2⟩)
    · rcases eq_or_ne a 0 with rfl | ha0
      · have _ : Subsingleton (localQuotientRing K w (p ^ 0)) :=
          Ideal.Quotient.subsingleton_iff.mpr (by simp)
        exact Units.ext <| Matrix.ext fun _ _ ↦ Subsingleton.elim _ _
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        exact hred ⟨w, by rw [mem_primesDividing_iff K hpa_pos, Nat.cast_pow, pow_succ]
                          exact Ideal.mul_mem_left _ _ ((mem_primesDividing_iff K hp.pos w).mp hw)⟩
  let R := localQuotientRing K w (p ^ a)
  have _ : Finite R := Nat.finite_of_card_ne_zero (by rw [hcard_loc]; positivity)
  obtain ⟨_⟩ := nonempty_fintype R
  have hrel : (unitaryPrincipalCongruence K J (p ^ a)).relIndex (unitaryLevelOneSubgroup K J) =
      Nat.card (localReductionAt K J (p ^ a) w).range := by
    rw [Subgroup.relIndex, ← hker_eq]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
  have hinj : Function.Injective (fun x : (localReductionAt K J (p ^ a) w).range ↦ x.1.val) :=
    fun _ _ h ↦ Subtype.ext (Units.ext h)
  have hmat : Nat.card (Matrix (Fin n) (Fin n) R) = p ^ (a * n ^ 2) := by
    rw [Nat.card_eq_fintype_card]; change Fintype.card (Fin n → Fin n → R) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← sq,
      ← Nat.card_eq_fintype_card, hcard_loc, ← pow_mul]
  refine ⟨hrel.symm ▸ (Nat.card_le_card_of_injective _ hinj).trans_eq hmat, fun hn1 ha1 ↦ ?_⟩
  classical
  have _ : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp <|
    hcard_loc.symm ▸ Nat.one_lt_pow (by omega) hp.one_lt
  have _ : Finite (localReductionAt K J (p ^ a) w).range := Finite.of_injective _ hinj
  obtain ⟨_⟩ := nonempty_fintype (localReductionAt K J (p ^ a) w).range
  let img := Finset.univ.image (fun x : (localReductionAt K J (p ^ a) w).range ↦ x.1.val)
  have h0_notMem : (0 : Matrix (Fin n) (Fin n) R) ∉ img := by
    rw [Finset.mem_image]; rintro ⟨x, _, hx⟩
    have h1 := congrFun (congrFun (Units.mul_inv x.1) ⟨0, hn1⟩) ⟨0, hn1⟩
    rw [hx, Matrix.zero_mul, Matrix.zero_apply, Matrix.one_apply_eq] at h1; exact zero_ne_one h1
  rw [hrel, ← hmat, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    show Fintype.card (localReductionAt K J (p ^ a) w).range = img.card from
      (Finset.card_image_of_injective Finset.univ hinj).symm]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ h0_notMem (h.symm ▸ Finset.mem_univ 0)⟩)
/-- **Exact Split-Level Index Bound**: $[K(1) : K(N)] \le N^{n^2}$ for every split level $N$. -/
theorem relIndex_unitaryPrincipalCongruence_split_le (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) K) {N : ℕ} (hN : 0 < N)
    (hsplit_N : ∀ p ∈ N.primeFactors, ∃ w ∈ primesDividing K p, w ≠ conjPrime K w ∧
      ∃ Jw : GL (Fin n) (w.adicCompletionIntegers K),
        Jw.val.map (w.adicCompletionIntegers K).subtype =
          J.map (algebraMap K (w.adicCompletion K))) :
    (unitaryPrincipalCongruence K J N).relIndex (unitaryLevelOneSubgroup K J) ≤ N ^ (n ^ 2) :=
  ((relIndex_unitaryPrincipalCongruence_le_prod_primePowers K J hN).trans
    (Finset.prod_le_prod (g := fun p ↦ (p ^ N.factorization p) ^ (n ^ 2)) fun p hp ↦ by
      obtain ⟨w, hw, hsp, hJw⟩ := hsplit_N p hp; rw [← pow_mul]
      exact (relIndex_unitaryPrincipalCongruence_split_primePow_le hdeg J
        (Nat.prime_of_mem_primeFactors hp) hw hsp hJw (N.factorization p)).1)).trans_eq <| by
    rw [Finset.prod_pow]; congr 1
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN.ne'

end ImaginaryQuadraticSplit
/-! ### 4. Exact Order and Upper Bounds for Finite-Field Unitary Groups -/
section FiniteFieldUnitaryOrder
variable {k : Type*} [Field k] [StarRing k]
private def blockDiag1 {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i
omit [StarRing k] in
private lemma blockDiag1_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) :
    blockDiag1 A * blockDiag1 B = blockDiag1 (A * B) := Matrix.ext fun i j ↦ by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  exact Fin.cases (Fin.cases (by simp [blockDiag1]) (fun _ ↦ by simp [blockDiag1]) j)
    (fun _ ↦ Fin.cases (by simp [blockDiag1])
      (fun _ ↦ by simp [blockDiag1, Matrix.mul_apply]) j) i
omit [StarRing k] in
private lemma blockDiag1_one {n : ℕ} : blockDiag1 (1 : Matrix (Fin n) (Fin n) k) = 1 :=
  Matrix.ext fun i j ↦ Fin.cases (Fin.cases (by simp [blockDiag1])
      (fun j' ↦ by simp [blockDiag1, (Fin.succ_ne_zero j').symm]) j)
    (fun i' ↦ Fin.cases (by simp [blockDiag1, Fin.succ_ne_zero]) (fun j' ↦ by
      by_cases h : i' = j' <;> [ (subst h; simp [blockDiag1]); simp [blockDiag1, h] ]) j) i
private lemma blockDiag1_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    (blockDiag1 M)ᴴ = blockDiag1 Mᴴ := Matrix.ext fun i j ↦
  Fin.cases (Fin.cases (by simp [blockDiag1]) (fun _ ↦ by simp [blockDiag1]) j)
    (fun _ ↦ Fin.cases (by simp [blockDiag1]) (fun _ ↦ by simp [blockDiag1]) j) i
private def blockDiag1GL {n : ℕ} (C : GL (Fin n) k) : GL (Fin (n + 1)) k :=
  ⟨blockDiag1 C.val, blockDiag1 (C⁻¹).val, by rw [blockDiag1_mul, Units.mul_inv, blockDiag1_one],
    by rw [blockDiag1_mul, Units.inv_mul, blockDiag1_one]⟩
omit [StarRing k] in
/-- Upper bound on the number of elements of a finite field satisfying a polynomial equation. -/
theorem card_filter_roots_le [Fintype k] (P : k[X]) (hP : P ≠ 0) {d : ℕ}
    (hdeg : P.natDegree ≤ d) {p : k → Prop} [DecidablePred p]
    (hroot : ∀ x : k, p x → P.eval x = 0) : Fintype.card {x : k // p x} ≤ d := by
  classical
  have hsub : Finset.univ.filter p ⊆ P.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact hroot x (Finset.mem_filter.mp hx).2
  exact ((Fintype.card_subtype p).trans_le (Finset.card_le_card hsub)).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))
/-- Fixed-field cardinality, surjectivity of norm and trace, and norm-$1$ circle cardinality for
a finite field $k$ of order $q^2$ equipped with the Frobenius involution $x \mapsto x^q$. -/
theorem finiteField_star_props [Fintype k] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) :
    Nat.card {x : k // star x = x} = q ∧
    (∀ c : k, star c = c → c ≠ 0 → ∃ u : k, u * star u = c) ∧
    (∀ c : k, star c = c → ∃ x : k, x + star x = c) ∧
    Nat.card {u : k // u * star u = 1} = q + 1 := by
  classical
  have hq2 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  have hF0_le : Fintype.card {x : k // star x = x} ≤ q := card_filter_roots_le (X ^ q - X)
    (fun h0 ↦ by have hc := congrArg (fun f : k[X] ↦ f.coeff q) h0
                 simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, show 1 ≠ q by omega] at hc)
    ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le q) (Polynomial.natDegree_X_le.trans (by omega))))
    fun x hx ↦ by simp [← hstar x, hx]
  let F0nz := {x : k // star x = x ∧ x ≠ 0}
  have hF0_split : Fintype.card {x : k // star x = x} = Fintype.card F0nz + 1 := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_erase_add_one
      (show (0 : k) ∈ Finset.univ.filter (fun x : k ↦ star x = x) by simp)]
    congr 1; apply congrArg Finset.card; ext x; simp [and_comm]
  let N_hom : kˣ →* kˣ :=
    ⟨⟨fun u ↦ Units.mk0 ((u : k) * star (u : k))
        (mul_ne_zero u.ne_zero (by rw [hstar]; exact pow_ne_zero q u.ne_zero)),
      Units.ext (by simp)⟩,
     fun _ _ ↦ Units.ext (by simp only [Units.val_mk0, Units.val_mul, star_mul]; ring)⟩
  have hker_card : Fintype.card N_hom.ker = Fintype.card {u : k // u * star u = 1} :=
    Fintype.card_congr ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, congrArg Units.val hu⟩,
      fun ⟨x, hx⟩ ↦ ⟨Units.mk0 x fun hx0 ↦ by simp [hx0] at hx, Units.ext hx⟩,
      fun _ ↦ Subtype.ext (Units.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  have hker_le : Fintype.card {u : k // u * star u = 1} ≤ q + 1 :=
    card_filter_roots_le (X ^ (q + 1) - 1)
      (fun h0 ↦ by have hc := congrArg (fun f : k[X] ↦ f.coeff (q + 1)) h0
                   simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc)
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp)))
      fun u hu ↦ by simp [pow_succ', ← hstar u, hu]
  have hrng_inj : Function.Injective (fun y : N_hom.range ↦
      (⟨y.1.1, by
        obtain ⟨u, hu⟩ := y.2; have hv : (u : k) * star (u : k) = y.1.1 := congrArg Units.val hu
        exact ⟨by rw [← hv, star_mul, star_star, mul_comm], y.1.ne_zero⟩⟩ : F0nz)) :=
    fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))
  have hrng_le_F0 : Fintype.card N_hom.range ≤ Fintype.card F0nz :=
    Fintype.card_le_of_injective _ hrng_inj
  have hF0nz_le : Fintype.card F0nz ≤ q - 1 := by omega
  have hrng_le : Fintype.card N_hom.range ≤ q - 1 := hrng_le_F0.trans hF0nz_le
  have hmul : Fintype.card N_hom.range * Fintype.card {u : k // u * star u = 1} =
      (q - 1) * (q + 1) := by
    rw [← hq2, ← hker_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivRange N_hom).toEquiv, mul_comm]
    change Nat.card N_hom.ker * N_hom.ker.index = _
    rw [Subgroup.card_mul_index, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hker_eq : Fintype.card {u : k // u * star u = 1} = q + 1 := by
    nlinarith [show 1 ≤ q - 1 by omega]
  have hrng_eq : Fintype.card N_hom.range = q - 1 := by nlinarith [show 0 < q + 1 by omega]
  have hF0nz_eq : Fintype.card F0nz = q - 1 := by omega
  have hF0_eq : Fintype.card {x : k // star x = x} = q := by omega
  let tr : k →+ k :=
    { toFun := fun x ↦ x + star x, map_zero' := by simp,
      map_add' := fun _ _ ↦ by rw [star_add]; ring }
  have htr_ker : Fintype.card tr.ker ≤ q := card_filter_roots_le (X ^ q + X)
    (fun h0 ↦ by have hc := congrArg (fun f : k[X] ↦ f.coeff q) h0
                 simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, show 1 ≠ q by omega] at hc)
    ((Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le q) (Polynomial.natDegree_X_le.trans (by omega))))
    fun x hx ↦ by simp only [eval_add, eval_pow, eval_X, ← hstar x, add_comm]; exact hx
  have htr_inj : Function.Injective (fun y : tr.range ↦
      (⟨y.1, by obtain ⟨x, hx⟩ := y.2; rw [← hx]; change star (x + star x) = x + star x
                rw [star_add, star_star, add_comm]⟩ : {x : k // star x = x})) :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have htr_mul : Fintype.card tr.range * Fintype.card tr.ker = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange tr).toEquiv, mul_comm]
    change Nat.card tr.ker * tr.ker.index = _
    rw [AddSubgroup.card_mul_index, Nat.card_eq_fintype_card, hcard]
  have htr_eq : Fintype.card tr.range = q := by
    have := (Fintype.card_le_of_injective _ htr_inj).trans_eq hF0_eq
    nlinarith [show 0 < q by omega]
  refine ⟨by rw [Nat.card_eq_fintype_card, hF0_eq], fun c hc hc0 ↦ ?_, fun c hc ↦ ?_,
    by rw [Nat.card_eq_fintype_card, hker_eq]⟩
  · obtain ⟨⟨_, ⟨u, hu⟩⟩, hy⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hrng_inj, hrng_eq.trans hF0nz_eq.symm⟩).2 ⟨c, hc, hc0⟩
    exact ⟨u.1, (congrArg Units.val hu).trans (congrArg Subtype.val hy)⟩
  · obtain ⟨⟨_, ⟨x, hx⟩⟩, hy⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨htr_inj, htr_eq.trans hF0_eq.symm⟩).2 ⟨c, hc⟩
    exact ⟨x, hx.trans (congrArg Subtype.val hy)⟩
private lemma exists_unit_hermitian_vec [Fintype k] {q n : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q)
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (hH : Hᴴ = H) (hdet : IsUnit H.det) :
    ∃ v : Fin (n + 1) → k, ∑ i, ∑ j, v i * H i j * star (v j) = 1 := by
  obtain ⟨_, hnorm, htr, _⟩ := finiteField_star_props hq hcard hstar
  have hHne : ∃ a b : Fin (n + 1), H a b ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : H = 0 := Matrix.ext hall; rw [h0, Matrix.det_zero] at hdet; exact not_isUnit_zero hdet
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin (n + 1) → k, ∑ i, ∑ j, v i * H i j * star (v j) ≠ 0 := by
    by_cases hdiag : ∃ i : Fin (n + 1), H i i ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hdiag; refine ⟨Pi.single i₀ 1, ?_⟩
      simpa [Pi.single_apply, apply_ite star, star_one, star_zero, mul_ite, ite_mul,
        Finset.sum_ite_eq'] using hi₀
    · push Not at hdiag; obtain ⟨a, b, hab⟩ := hHne; obtain ⟨t, ht⟩ := htr 1 (star_one k)
      let α : k := t * (H a b)⁻¹; refine ⟨Pi.single a α + Pi.single b 1, ?_⟩
      have hba : H b a = star (H a b) := (congrFun (congrFun hH b) a).symm
      have h1 : α * H a b = t := by dsimp only [α]; rw [mul_assoc, inv_mul_cancel₀ hab, mul_one]
      have h2 : star (H a b) * star α = star t := by rw [← star_mul, h1]
      rw [show (∑ i, ∑ j, (Pi.single a α + Pi.single b 1 : Fin (n + 1) → k) i * H i j *
          star ((Pi.single a α + Pi.single b 1 : Fin (n + 1) → k) j)) = 1 by
        simp only [Pi.add_apply, add_mul, mul_add, star_add, Finset.sum_add_distrib,
          Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero, apply_ite star, star_zero,
          star_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hdiag a, hdiag b, hba,
          one_mul, mul_one, zero_add, add_zero]; rw [h1, h2, add_comm]; exact ht]
      exact one_ne_zero
  set c := ∑ i, ∑ j, v₀ i * H i j * star (v₀ j)
  have hc_star : star c = c := by
    dsimp only [c]; rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hHij : star (H i j) = H j i := congrFun (congrFun hH j) i
    rw [star_mul, star_mul, star_star, hHij]; ring
  obtain ⟨u, hu⟩ := hnorm c⁻¹ (by rw [star_inv₀, hc_star]) (inv_ne_zero hv₀)
  refine ⟨fun i ↦ u * v₀ i, ?_⟩
  rw [show (∑ i, ∑ j, (u * v₀ i) * H i j * star (u * v₀ j)) = (u * star u) * c from by
    dsimp only [c]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [star_mul]; ring, hu, inv_mul_cancel₀ hv₀]
private lemma exists_gl_firstRow_blockDiag {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) k}
    (hH : Hᴴ = H) (hdet : IsUnit H.det) (v : Fin (n + 1) → k)
    (hv : ∑ i, ∑ j, v i * H i j * star (v j) = 1) :
    ∃ (P : GL (Fin (n + 1)) k) (H' : Matrix (Fin n) (Fin n) k),
      (∀ j, P.val 0 j = v j) ∧ H'ᴴ = H' ∧ IsUnit H'.det ∧ P.val * H * P.valᴴ = blockDiag1 H' := by
  classical
  let φ : (Fin (n + 1) → k) →ₗ[k] k :=
    { toFun := fun w ↦ ∑ i, ∑ j, w i * H i j * star (v j)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hφv : φ v = 1 := hv
  have hker_fr : Module.finrank k (LinearMap.ker φ) = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr fun c ↦ ⟨c • v, by rw [map_smul, hφv, smul_eq_mul, mul_one]⟩,
      finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn; omega
  let bW : Module.Basis (Fin n) k (LinearMap.ker φ) :=
    (Module.finBasis k (LinearMap.ker φ)).reindex (finCongr hker_fr)
  let rows : Fin (n + 1) → Fin (n + 1) → k := Fin.cases v (fun i' ↦ (bW i').1)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k := Matrix.of rows
  have hlin : LinearIndependent k rows := by
    rw [Fintype.linearIndependent_iff]; intro c hsum
    have h0 : c 0 = 0 := by
      have hφ0 := congrArg φ hsum; rw [map_zero, map_sum, Fin.sum_univ_succ] at hφ0
      have htail : ∑ i' : Fin n, φ (c i'.succ • rows i'.succ) = 0 := Finset.sum_eq_zero fun i' _ ↦
        by rw [map_smul]; change c i'.succ • φ (bW i').1 = 0; rw [(bW i').2, smul_zero]
      rw [htail, add_zero, map_smul] at hφ0; simpa [rows, hφv] using hφ0
    have hsum' : ∑ i' : Fin n, c i'.succ • (bW i' : LinearMap.ker φ) = 0 := Subtype.ext <| by
      rw [Fin.sum_univ_succ, h0, zero_smul, zero_add] at hsum
      simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero, rows,
        Fin.cases_succ] using hsum
    exact Fin.cases h0 (Fintype.linearIndependent_iff.mp bW.linearIndependent _ hsum')
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr <|
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_row hlin)
  let P : GL (Fin (n + 1)) k := glOfDetIsUnit M hMdet; let B := P.val * H * P.valᴴ
  have hB : Bᴴ = B := by
    dsimp only [B]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  have hB_entry : ∀ a b, B a b = ∑ x, ∑ y, rows a x * H x y * star (rows b y) := fun a b ↦ by
    change (M * H * Mᴴ) a b = _; rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; rfl
  let H' : Matrix (Fin n) (Fin n) k := Matrix.of fun i' j' ↦ B i'.succ j'.succ
  have hB_eq : B = blockDiag1 H' := Matrix.ext fun i j ↦
    Fin.cases (Fin.cases (by rw [hB_entry]; exact hv) (fun j' ↦ by
        have h0 : B j'.succ 0 = 0 := by rw [hB_entry]; exact (bW j').2
        have hsym : B 0 j'.succ = star (B j'.succ 0) := (congrFun (congrFun hB 0) j'.succ).symm
        rw [hsym, h0, star_zero]; rfl) j)
      (fun i' ↦ Fin.cases (by rw [hB_entry]; exact (bW i').2) (fun _ ↦ rfl) j) i
  have hBdet : IsUnit B.det := by
    dsimp only [B]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    exact (hMdet.mul hdet).mul (hMdet.map (starRingEnd k))
  have hBdet_eq : B.det = H'.det := by
    rw [hB_eq, Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul, blockDiag1, Matrix.of_apply, Fin.cases_zero]
      congr 1
    · intro j _ hj; obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj; simp [blockDiag1]
    · intro h; exact absurd (Finset.mem_univ 0) h
  exact ⟨P, H', fun _ ↦ rfl, Matrix.ext fun i' j' ↦ congrFun (congrFun hB i'.succ) j'.succ,
    hBdet_eq ▸ hBdet, hB_eq⟩
private lemma exists_gl_conj_eq_one_finiteField [Fintype k] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) :
    ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) k), Hᴴ = H → IsUnit H.det →
      ∃ C : GL (Fin n) k, C.val * H * C.valᴴ = 1
  | 0, _, _, _ => ⟨1, Matrix.ext fun i ↦ Fin.elim0 i⟩
  | n + 1, H, hH, hdet => by
    obtain ⟨v, hv⟩ := exists_unit_hermitian_vec hq hcard hstar H hH hdet
    obtain ⟨P, H', _, hH'H, hH'det, hBP⟩ := exists_gl_firstRow_blockDiag hH hdet v hv
    obtain ⟨C', hC'⟩ := exists_gl_conj_eq_one_finiteField hq hcard hstar H' hH'H hH'det
    refine ⟨blockDiag1GL C' * P, ?_⟩
    calc (blockDiag1GL C' * P).val * H * (blockDiag1GL C' * P).valᴴ
        = blockDiag1 C'.val * (P.val * H * P.valᴴ) * (blockDiag1 C'.val)ᴴ := by
          simp only [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl
      _ = 1 := by
          rw [hBP, blockDiag1_conjTranspose, blockDiag1_mul, blockDiag1_mul, hC', blockDiag1_one]
private lemma card_unitVec_finiteField [Fintype k] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) (n : ℕ) :
    (Nat.card {v : Fin (n + 1) → k // ∑ i, v i * star (v i) = 1} : ℤ) =
      (q : ℤ) ^ n * ((q : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1)) := by
  classical
  obtain ⟨hF0, hnorm, _, _⟩ := finiteField_star_props hq hcard hstar
  rw [Nat.card_eq_fintype_card] at hF0 ⊢
  let A (m : ℕ) := Fintype.card {v : Fin m → k // ∑ i, v i * star (v i) = 0}
  let B (m : ℕ) := Fintype.card {v : Fin m → k // ∑ i, v i * star (v i) = 1}
  have hBc : ∀ (m : ℕ) (c : k), star c = c → c ≠ 0 →
      Fintype.card {v : Fin m → k // ∑ i, v i * star (v i) = c} = B m := fun m c hc hc0 ↦ by
    obtain ⟨u, hu⟩ := hnorm c hc hc0
    have hu0 : u ≠ 0 := fun h0 ↦ hc0 (by simp [h0] at hu; exact hu.symm)
    exact Fintype.card_congr ⟨fun ⟨v, hv⟩ ↦ ⟨fun i ↦ u⁻¹ * v i, by
        rw [show ∑ i, (u⁻¹ * v i) * star (u⁻¹ * v i) = (u * star u)⁻¹ * ∑ i, v i * star (v i) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [star_mul, star_inv₀, mul_inv]; ring, hu, hv, inv_mul_cancel₀ hc0]⟩,
      fun ⟨v, hv⟩ ↦ ⟨fun i ↦ u * v i, by
        rw [show ∑ i, (u * v i) * star (u * v i) = (u * star u) * ∑ i, v i * star (v i) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul]; ring,
          hu, hv, mul_one]⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp [hu0]),
      fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp [hu0])⟩
  have htot : ∀ m, A m + (q - 1) * B m = q ^ (2 * m) := fun m ↦ by
    let val : (Fin m → k) → {x : k // star x = x} := fun v ↦
      ⟨∑ i, v i * star (v i), by
        rw [star_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star, mul_comm]⟩
    have hsum : Fintype.card (Fin m → k) =
        ∑ c : {x : k // star x = x}, Fintype.card {v : Fin m → k // val v = c} := by
      rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv val).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, star_zero k⟩),
      show Fintype.card {v : Fin m → k // val v = ⟨0, star_zero k⟩} = A m from
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff),
      Finset.sum_congr rfl (fun c hc ↦ (Fintype.card_congr
        (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)).trans
        (hBc m c.1 c.2 fun h ↦ Finset.ne_of_mem_erase hc (Subtype.ext h))),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hF0, smul_eq_mul] at hsum
    rw [← hsum, Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul]
  have hrec : ∀ m, A (m + 1) = A m + (q ^ 2 - 1) * B m := fun m ↦ by
    let hd : {v : Fin (m + 1) → k // ∑ i, v i * star (v i) = 0} → k := fun v ↦ v.1 0
    have hfib : ∀ x : k, Fintype.card {v // hd v = x} =
        Fintype.card {w : Fin m → k // ∑ i, w i * star (w i) = -(x * star x)} := fun x ↦
      Fintype.card_congr ⟨fun ⟨⟨v, hv⟩, hx⟩ ↦ ⟨fun i ↦ v i.succ, by
          rw [Fin.sum_univ_succ] at hv; change v 0 = x at hx; rw [hx] at hv
          exact eq_neg_of_add_eq_zero_right hv⟩,
        fun ⟨w, hw⟩ ↦ ⟨⟨Fin.cons x w, by
          rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ, hw]⟩, rfl⟩,
        fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦
          Fin.cases hx.symm (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ Subtype.ext rfl⟩
    have hsum : A (m + 1) = ∑ x : k, Fintype.card {v // hd v = x} := by
      dsimp only [A]; rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv hd).symm
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hfib 0,
      show Fintype.card {w : Fin m → k // ∑ i, w i * star (w i) = -((0 : k) * star 0)} = A m by
        simp [A],
      Finset.sum_congr rfl fun x hx ↦ (hfib x).trans (hBc m _
        (by rw [star_neg, star_mul, star_star, mul_comm])
        (neg_ne_zero.mpr (mul_ne_zero (Finset.ne_of_mem_erase hx)
          (by rw [hstar]; exact pow_ne_zero q (Finset.ne_of_mem_erase hx))))),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
      smul_eq_mul]
  have htotZ : ∀ m, (A m : ℤ) + ((q : ℤ) - 1) * (B m : ℤ) = (q : ℤ) ^ (2 * m) := fun m ↦ by
    have := congrArg (Nat.cast (R := ℤ)) (htot m)
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at this
  have hqA : ∀ m, (q : ℤ) * (A m : ℤ) =
      (q : ℤ) ^ (2 * m) + (-1 : ℤ) ^ m * ((q : ℤ) - 1) * (q : ℤ) ^ m := fun m ↦ by
    induction m with
    | zero => rw [show A 0 = 1 by simp [A]]; simp
    | succ m ih =>
      have hr : (A (m + 1) : ℤ) = (A m : ℤ) + ((q : ℤ) ^ 2 - 1) * (B m : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) (hrec m)
        rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ q ^ 2 by nlinarith), Nat.cast_pow,
          Nat.cast_one] at this
      have hA_step : (A (m + 1) : ℤ) = ((q : ℤ) + 1) * (q : ℤ) ^ (2 * m) - (q : ℤ) * (A m : ℤ) := by
        linear_combination hr - ((q : ℤ) + 1) * (htotZ m).symm
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_succ, pow_succ]
      linear_combination (q : ℤ) * hA_step - (q : ℤ) * ih
  have ht1 := htotZ (n + 1); have hA1 := hqA (n + 1)
  rw [show (q : ℤ) ^ (2 * (n + 1)) = (q : ℤ) ^ n * (q : ℤ) ^ (n + 1) * (q : ℤ) by
    rw [two_mul, pow_add, pow_succ]; ring] at ht1 hA1
  exact mul_left_cancel₀ (mul_ne_zero (by omega) (by omega) : (q : ℤ) * ((q : ℤ) - 1) ≠ 0)
    (by linear_combination (q : ℤ) * ht1 - hA1)
private lemma natCard_unitary_one_finiteField_eq [Fintype k] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) (n : ℕ) :
    (Nat.card (UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) k)) : ℤ) =
      (q : ℤ) ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, ((q : ℤ) ^ j - (-1 : ℤ) ^ j) := by
  classical
  induction n with
  | zero =>
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff.mpr ⟨1, fun g ↦
      Subtype.ext <| Units.ext <| Matrix.ext fun i ↦ Fin.elim0 i⟩]; simp
  | succ n ih =>
    let S := {v : Fin (n + 1) → k // ∑ i, v i * star (v i) = 1}
    let row0 : UnitarySimilitude.U (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) → S := fun g ↦
      ⟨fun j ↦ g.1.val 0 j, by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrFun (congrFun (UnitarySimilitude.mem_U_iff.mp g.2) 0) 0⟩
    have hfib : ∀ v : S, Fintype.card {g // row0 g = v} =
        Fintype.card (UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) k)) := fun v ↦ by
      obtain ⟨P, H', hP0, hH'H, hH'det, hBP⟩ := exists_gl_firstRow_blockDiag
        Matrix.conjTranspose_one (by simp) v.1
        (by simpa [Matrix.one_apply, Finset.sum_ite_eq] using v.2)
      obtain ⟨C', hC'⟩ := exists_gl_conj_eq_one_finiteField hq hcard hstar H' hH'H hH'det
      let g0 : UnitarySimilitude.U (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) :=
        ⟨blockDiag1GL C' * P, UnitarySimilitude.mem_U_iff.mpr <| by
          calc (blockDiag1GL C' * P).val * 1 * (blockDiag1GL C' * P).valᴴ
              = blockDiag1 C'.val * (P.val * 1 * P.valᴴ) * (blockDiag1 C'.val)ᴴ := by
                simp only [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]; rfl
            _ = 1 := by
              rw [hBP, blockDiag1_conjTranspose, blockDiag1_mul, blockDiag1_mul, hC',
                blockDiag1_one]⟩
      have hg0_row : row0 g0 = v := Subtype.ext <| funext fun j ↦ by
        change (blockDiag1 C'.val * P.val) 0 j = v.1 j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [blockDiag1, hP0 j]
      let emb : UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) k) → {g // row0 g = v} := fun h ↦
        ⟨⟨blockDiag1GL h.1, UnitarySimilitude.mem_U_iff.mpr <| by
            change blockDiag1 h.1.val * 1 * (blockDiag1 h.1.val)ᴴ = 1
            rw [Matrix.mul_one, blockDiag1_conjTranspose, blockDiag1_mul,
              show h.1.val * h.1.valᴴ = 1 by simpa using UnitarySimilitude.mem_U_iff.mp h.2,
              blockDiag1_one]⟩ * g0,
         Subtype.ext <| funext fun j ↦ by
           change (blockDiag1 h.1.val * g0.1.val) 0 j = v.1 j
           rw [Matrix.mul_apply, Fin.sum_univ_succ]
           simpa [blockDiag1] using congrFun (congrArg Subtype.val hg0_row) j⟩
      refine (Fintype.card_congr (Equiv.ofBijective emb
        ⟨fun h₁ h₂ heq ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩)).symm
      · have hmul := congrArg (· * g0⁻¹) (congrArg Subtype.val heq)
        simp only [emb, mul_inv_cancel_right] at hmul
        exact Subtype.ext <| Units.ext <| Matrix.ext fun i' j' ↦ by
          simpa [blockDiag1, blockDiag1GL] using
            congrFun (congrFun (congrArg (fun x ↦ x.1.val) hmul) i'.succ) j'.succ
      · let u := g * g0⁻¹
        have hinvH : ∀ x : UnitarySimilitude.U (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k),
            (x⁻¹).1.val = x.1.valᴴ := fun x ↦ by
          have h1 : x.1.val * x.1.valᴴ = 1 := by simpa using UnitarySimilitude.mem_U_iff.mp x.2
          calc (x⁻¹).1.val = ((x⁻¹).1.val * x.1.val) * x.1.valᴴ := by
                rw [Matrix.mul_assoc, h1, Matrix.mul_one]
            _ = x.1.valᴴ := by rw [show (x⁻¹).1.val * x.1.val = 1 from Units.inv_mul x.1,
                Matrix.one_mul]
        have hrow : ∀ x, g.1.val 0 x = g0.1.val 0 x := fun x ↦
          congrFun (congrArg Subtype.val (hg.trans hg0_row.symm)) x
        have hu0 : ∀ j, u.1.val 0 j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) 0 j := fun j ↦ by
          change (g.1.val * (g0⁻¹).1.val) 0 j = _; rw [hinvH g0, Matrix.mul_apply]
          have h1 := congrFun (congrFun (UnitarySimilitude.mem_U_iff.mp g0.2) 0) j
          simp only [Matrix.mul_one, Matrix.mul_apply] at h1; rw [← h1]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [hrow x]
        have hu_col : ∀ i' : Fin n, u.1.val i'.succ 0 = 0 := fun i' ↦ by
          have h1 := congrFun (congrFun (UnitarySimilitude.mem_U_iff.mp u.2) i'.succ) 0
          simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
          rw [Matrix.one_apply_ne (Fin.succ_ne_zero i'), Finset.sum_eq_single 0] at h1
          · simpa [hu0 0] using h1
          · intro x _ hx; rw [hu0 x, Matrix.one_apply_ne (Ne.symm hx), star_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ 0) h
        let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i' j' ↦ u.1.val i'.succ j'.succ
        have hu_eq : u.1.val = blockDiag1 M := Matrix.ext fun i j ↦
          Fin.cases (Fin.cases (by simpa [blockDiag1] using hu0 0)
            (fun j' ↦ by simpa [blockDiag1, (Fin.succ_ne_zero j').symm] using hu0 j'.succ) j)
            (fun i' ↦ Fin.cases (by simpa [blockDiag1] using hu_col i') (fun _ ↦ rfl) j) i
        have hM_u : M * Mᴴ = 1 := Matrix.ext fun i' j' ↦ by
          have h1 : blockDiag1 (M * Mᴴ) = blockDiag1 1 := by
            rw [← blockDiag1_mul, ← blockDiag1_conjTranspose, ← hu_eq, blockDiag1_one]
            simpa using UnitarySimilitude.mem_U_iff.mp u.2
          simpa [blockDiag1] using congrFun (congrFun h1 i'.succ) j'.succ
        have hM_u' : Mᴴ * M = 1 := Matrix.ext fun i' j' ↦ by
          have h1 : blockDiag1 (Mᴴ * M) = blockDiag1 1 := by
            rw [← blockDiag1_mul, ← blockDiag1_conjTranspose, ← hu_eq, ← hinvH u, blockDiag1_one]
            exact Units.inv_mul u.1
          simpa [blockDiag1] using congrFun (congrFun h1 i'.succ) j'.succ
        refine ⟨⟨⟨M, Mᴴ, hM_u, hM_u'⟩, UnitarySimilitude.mem_U_iff.mpr (by simpa using hM_u)⟩,
          Subtype.ext <| mul_right_cancel (b := g0⁻¹) <| Subtype.ext <| Units.ext ?_⟩
        simp only [emb, mul_inv_cancel_right]; exact hu_eq.symm
    have hcard_eq : Fintype.card (UnitarySimilitude.U (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) =
        Fintype.card S * Fintype.card (UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) k)) := by
      rw [show Fintype.card (UnitarySimilitude.U (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) =
        ∑ v : S, Fintype.card {g // row0 g = v} from by
          rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv row0).symm,
        Finset.sum_congr rfl fun v _ ↦ hfib v]; simp
    have hS : (Fintype.card S : ℤ) = (q : ℤ) ^ n * ((q : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1)) := by
      simpa [S, Nat.card_eq_fintype_card] using card_unitVec_finiteField hq hcard hstar n
    rw [Nat.card_eq_fintype_card, hcard_eq, Nat.cast_mul, hS, ← Nat.card_eq_fintype_card, ih,
      show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp)]
    have hexp : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, show (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m by ring,
          Nat.mul_add_div (by omega)]
    rw [Nat.add_sub_cancel, hexp, pow_add]; ring
/-- **Exact Order of Finite-Field Unitary Groups** (Grove 2002, Ch. 10–11):
$|\mathrm{U}(H)(k)| = q^{n(n-1)/2} \prod_{j=1}^n (q^j - (-1)^j)$ for $|k| = q^2$ ($q \ge 2$). -/
theorem natCard_unitary_finiteField_eq [Fintype k] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) k) (hH : Hᴴ = H) (hdet : IsUnit H.det) :
    (Nat.card (UnitarySimilitude.U H) : ℤ) =
      (q : ℤ) ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, ((q : ℤ) ^ j - (-1 : ℤ) ^ j) := by
  obtain ⟨C, hC⟩ := exists_gl_conj_eq_one_finiteField hq hcard hstar H hH hdet
  have hCinvH : (C⁻¹).val * (C⁻¹).valᴴ = H := by
    have hCH : C.valᴴ * (C⁻¹).valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
    calc (C⁻¹).val * (C⁻¹).valᴴ = (C⁻¹).val * (C.val * H * C.valᴴ) * (C⁻¹).valᴴ := by
          rw [hC, Matrix.mul_one]
      _ = ((C⁻¹).val * C.val) * H * (C.valᴴ * (C⁻¹).valᴴ) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [Units.inv_mul, hCH, Matrix.one_mul, Matrix.mul_one]
  let e : UnitarySimilitude.U H ≃* UnitarySimilitude.U (1 : Matrix (Fin n) (Fin n) k) :=
    ⟨⟨fun g ↦ ⟨C * g.1 * C⁻¹, UnitarySimilitude.mem_U_iff.mpr <| by
        calc (C * g.1 * C⁻¹).val * 1 * (C * g.1 * C⁻¹).valᴴ
            = C.val * g.1.val * ((C⁻¹).val * (C⁻¹).valᴴ) * g.1.valᴴ * C.valᴴ := by
              simp only [Matrix.mul_one, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = C.val * (g.1.val * H * g.1.valᴴ) * C.valᴴ := by
              rw [hCinvH]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [UnitarySimilitude.mem_U_iff.mp g.2, hC]⟩,
      fun g ↦ ⟨C⁻¹ * g.1 * C, UnitarySimilitude.mem_U_iff.mpr <| by
        calc (C⁻¹ * g.1 * C).val * H * (C⁻¹ * g.1 * C).valᴴ
            = (C⁻¹).val * g.1.val * (C.val * H * C.valᴴ) * g.1.valᴴ * (C⁻¹).valᴴ := by
              simp only [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (C⁻¹).val * (g.1.val * 1 * g.1.valᴴ) * (C⁻¹).valᴴ := by
              rw [hC]; simp only [Matrix.mul_assoc]
          _ = H := by rw [UnitarySimilitude.mem_U_iff.mp g.2, Matrix.mul_one, hCinvH]⟩,
      fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩,
     fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group)⟩
  rw [Nat.card_congr e.toEquiv]; exact natCard_unitary_one_finiteField_eq hq hcard hstar n
/-- Upper bound $|\mathrm{U}(H)(k)| \le 2 q^{n^2}$ for nondegenerate Hermitian $H \in M_n(k)$. -/
theorem natCard_unitary_finiteField_le_two_mul_pow [Fintype k] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) k) (hH : Hᴴ = H) (hdet : IsUnit H.det) :
    Nat.card (UnitarySimilitude.U H) ≤ 2 * q ^ (n ^ 2) := by
  have heq := natCard_unitary_finiteField_eq hq hcard hstar H hH hdet
  suffices hZ : (q : ℤ) ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, ((q : ℤ) ^ j - (-1 : ℤ) ^ j) ≤
      2 * (q : ℤ) ^ (n ^ 2) by exact_mod_cast heq.le.trans hZ
  have hnn : ∀ m, 0 ≤ ∏ j ∈ Finset.Icc 1 m, ((q : ℤ) ^ j - (-1 : ℤ) ^ j) := fun m ↦
    Finset.prod_nonneg fun j _ ↦ by
      have : (1 : ℤ) ≤ (q : ℤ) ^ j := one_le_pow₀ (by omega)
      rcases neg_one_pow_eq_or ℤ j with h | h <;> linarith
  have htri : ∀ a : ℕ, 1 ≤ a → (a + 1) + (a * (a + 1) / 2 - 1) = (a + 1) * (a + 2) / 2 - 1 := by
    intro a ha
    have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
    have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (a + 1)))
    have : 2 ≤ a * (a + 1) := by nlinarith
    have : 2 * (a + 1) + a * (a + 1) = (a + 1) * (a + 2) := by ring
    omega
  have hev : ∀ r : ℕ, (-1 : ℤ) ^ (2 * r + 2) = 1 := fun r ↦ by
    rw [show 2 * r + 2 = 2 * (r + 1) by omega, pow_mul]; norm_num
  have hprod : ∀ m : ℕ, ∏ j ∈ Finset.Icc 1 (2 * m + 1), ((q : ℤ) ^ j - (-1 : ℤ) ^ j) ≤
      ((q : ℤ) + 1) * (q : ℤ) ^ ((2 * m + 1) * (2 * m + 2) / 2 - 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (2 * (m + 1) + 1) =
            insert (2 * m + 3) (insert (2 * m + 2) (Finset.Icc 1 (2 * m + 1))) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]
      have hpair : ((q : ℤ) ^ (2 * m + 3) - (-1 : ℤ) ^ (2 * m + 3)) *
          ((q : ℤ) ^ (2 * m + 2) - (-1 : ℤ) ^ (2 * m + 2)) ≤
          (q : ℤ) ^ (2 * m + 3) * (q : ℤ) ^ (2 * m + 2) := by
        rw [show (-1 : ℤ) ^ (2 * m + 3) = -1 by rw [pow_succ, hev m]; norm_num, hev m]
        have : (q : ℤ) ^ (2 * m + 2) ≤ (q : ℤ) ^ (2 * m + 3) :=
          pow_le_pow_right₀ (by omega) (by omega); nlinarith
      have hexp : (2 * m + 3) + (2 * m + 2) + ((2 * m + 1) * (2 * m + 2) / 2 - 1) =
          (2 * (m + 1) + 1) * (2 * (m + 1) + 2) / 2 - 1 := by
        have h1 := htri (2 * m + 1) (by omega); have h2 := htri (2 * m + 2) (by omega)
        rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
        rw [show (2 * m + 2) + 1 = 2 * m + 3 by omega,
          show (2 * m + 2) + 2 = 2 * m + 4 by omega] at h2
        rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega,
          show (2 * m + 1) + 2 = 2 * m + 3 by omega] at h1
        omega
      exact (mul_le_mul hpair ih (hnn _) (by positivity)).trans_eq
        (by rw [← hexp, pow_add, pow_add]; ring)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hbound : ∏ j ∈ Finset.Icc 1 n, ((q : ℤ) ^ j - (-1 : ℤ) ^ j) ≤
        ((q : ℤ) + 1) * (q : ℤ) ^ (n * (n + 1) / 2 - 1) := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, rfl⟩
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
        rw [show n = 2 * r + 2 by omega,
          show Finset.Icc 1 (2 * r + 2) = insert (2 * r + 2) (Finset.Icc 1 (2 * r + 1)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
        calc _ ≤ (q : ℤ) ^ (2 * r + 2) * (((q : ℤ) + 1) *
                (q : ℤ) ^ ((2 * r + 1) * (2 * r + 2) / 2 - 1)) :=
              mul_le_mul (by rw [hev r]; linarith) (hprod r) (hnn _) (by positivity)
          _ = ((q : ℤ) + 1) * (q : ℤ) ^ ((2 * r + 2) * (2 * r + 2 + 1) / 2 - 1) := by
              rw [← htri (2 * r + 1) (by omega), pow_add]; ring
      · exact hprod m
    have hexp_sum : n * (n - 1) / 2 + (n * (n + 1) / 2 - 1) + 1 = n ^ 2 := by
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have : 2 ≤ n * (n + 1) := by nlinarith [show 1 ≤ n by omega]
      have : n * (n - 1) + n * (n + 1) = 2 * n ^ 2 := by zify [show 1 ≤ n by omega]; ring
      omega
    calc _ ≤ (q : ℤ) ^ (n * (n - 1) / 2) * (((q : ℤ) + 1) * (q : ℤ) ^ (n * (n + 1) / 2 - 1)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ (2 * (q : ℤ)) * (q : ℤ) ^ (n * (n - 1) / 2 + (n * (n + 1) / 2 - 1)) := by
          rw [show (q : ℤ) ^ (n * (n - 1) / 2) * (((q : ℤ) + 1) *
              (q : ℤ) ^ (n * (n + 1) / 2 - 1)) =
            ((q : ℤ) + 1) * (q : ℤ) ^ (n * (n - 1) / 2 + (n * (n + 1) / 2 - 1)) by
              rw [pow_add]; ring]
          exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = 2 * (q : ℤ) ^ (n ^ 2) := by rw [← hexp_sum, pow_succ]; ring
/-- Upper bound $|\mathrm{U}(H)(k)| \le q^{n^2 + 1}$ for nondegenerate Hermitian $H \in M_n(k)$. -/
theorem natCard_unitary_finiteField_le_pow_succ [Fintype k] {q : ℕ} (hq : 2 ≤ q)
    (hcard : Fintype.card k = q ^ 2) (hstar : ∀ x : k, star x = x ^ q) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) k) (hH : Hᴴ = H) (hdet : IsUnit H.det) :
    Nat.card (UnitarySimilitude.U H) ≤ q ^ (n ^ 2 + 1) :=
  ((natCard_unitary_finiteField_le_two_mul_pow hq hcard hstar H hH hdet).trans
    (Nat.mul_le_mul_right _ hq)).trans_eq (pow_succ' q (n ^ 2)).symm
end FiniteFieldUnitaryOrder
end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
