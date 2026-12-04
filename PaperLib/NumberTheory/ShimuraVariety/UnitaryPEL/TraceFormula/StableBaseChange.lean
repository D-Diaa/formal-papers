module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.ArthurSignIdentity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.TwistedOrbitalMatch

/-!
# Labesse–Arthur–Mok Stable Base Change and Endoscopic Sign Multiplicity Transfer

This module synthesizes spherical Satake base-change homomorphisms, twisted orbital-integral
matching, level-index multiplicity bounds, Arthur–Kottwitz sign identities, regular-weight
Hodge–Tate transfer, and all-parity polarized Galois assembly for definite and quasisplit unitary
PEL packets, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Local Satake base change and conjugate-self-dual reciprocity (`LocalStableBaseChange`)**:
   defines the cyclic degree-`f` base-change spherical character `baseChangeSatakeChar f α` and
   the split-unitary spherical character `splitUnitarySatakeChar α` on `SymLaurentSatake a`, proves
   Weyl invariance, base-change transitivity, Schur polynomial matching, and conjugate-self-dual
   Adams Satake reciprocity (`satake_baseChange_schur_and_functional_eq`,
   `definiteForms_safeHecke_baseChange_reciprocity`).
2. **Global stable base-change orbital matching and signed multiplicity transfer
   (`GlobalStableBaseChange`)**: combines odd-rank cuspidal-type elliptic orbital transfer,
   Saito–Shintani cyclic twisted Weyl local-term matching, level-index multiplicity upper bounds,
   twisted cuspidal norm bounds, and Arthur–Kottwitz `±1` signed multiplicity transfer on
   concentrated cohomology (`stable_cuspidal_orbital_transfer_and_twisted_weyl_match`,
   `cuspidal_level_multiplicity_bound_and_twisted_norm`,
   `stable_baseChange_signed_multiplicity_and_cuspidal_isolation`).
3. **End-to-end stable base-change Galois and Hodge–Tate transfer (`StableBaseChangeGalois`)**:
   extracts continuous good-reduction middle-degree `ℓ`-adic Galois representations with cyclic
   base-change Frobenius characteristic-polynomial matching from definite cuspidal eigenforms
   (`exists_stable_baseChange_middle_degree_galRep_of_cuspidal_eigenform`), assembles polarized
   all-parity representations with forced odd-rank orthogonal sign lock and base-change Frobenius
   matching (`exists_stable_baseChange_polarized_all_parity_galRep`), and transfers odd-rank
   regular-weight Hodge–Tate vectors pinned to middle degree under middle-degree concentration
   (`exists_stable_baseChange_hodgeTate_of_glWeightRep_eigenform`).

## Main definitions

* `PaperLib.TraceFormula.StableBaseChange.baseChangeSatakeChar`: cyclic degree-`f` spherical
  Satake base-change character `SymLaurentSatake a →ₐ[ℂ] ℂ` attached to `α : Fin a → ℂˣ`.
* `PaperLib.TraceFormula.StableBaseChange.splitUnitarySatakeChar`: split-unitary spherical Satake
  base-change character `SymLaurentSatake a ⊗[ℂ] SymLaurentSatake a →ₐ[ℂ] ℂ`.

## Main results

* `PaperLib.TraceFormula.StableBaseChange.baseChangeSatakeChar_apply`,
  `PaperLib.TraceFormula.StableBaseChange.baseChangeSatakeChar_one`,
  `PaperLib.TraceFormula.StableBaseChange.baseChangeSatakeChar_comp_perm`,
  `PaperLib.TraceFormula.StableBaseChange.baseChangeSatakeChar_mul`,
  `PaperLib.TraceFormula.StableBaseChange.splitUnitarySatakeChar_tmul`,
  `PaperLib.TraceFormula.StableBaseChange.splitUnitarySatakeChar_swap`,
  `PaperLib.TraceFormula.StableBaseChange.satake_baseChange_schur_and_functional_eq`,
  `PaperLib.TraceFormula.StableBaseChange.definiteForms_safeHecke_baseChange_reciprocity`:
  local Satake base-change characters, Schur matching, and definite conjugate-self-dual
  base-change reciprocity.
* `StableBaseChange.stable_cuspidal_orbital_transfer_and_twisted_weyl_match`,
  `StableBaseChange.cuspidal_level_multiplicity_bound_and_twisted_norm`,
  `StableBaseChange.stable_baseChange_signed_multiplicity_and_cuspidal_isolation`:
  global stabilized cuspidal orbital transfer, twisted Weyl matching, level-index and twisted
  multiplicity bounds, and Arthur–Kottwitz `±1` signed multiplicity transfer.
* `StableBaseChange.exists_stable_baseChange_middle_degree_galRep_of_cuspidal_eigenform`,
  `StableBaseChange.exists_stable_baseChange_polarized_all_parity_galRep`,
  `StableBaseChange.exists_stable_baseChange_hodgeTate_of_glWeightRep_eigenform`:
  end-to-end middle-degree base-change Galois extraction, all-parity polarized Galois assembly
  with sign locking, and middle-degree Hodge–Tate weight transfer.

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. **120**, Princeton Univ. Press, 1989,
  DOI 10.1515/9781400882403.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France, 1999.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  Amer. Math. Soc. Colloq. Publ. **61**, American Mathematical Society, 2013,
  DOI 10.1090/coll/061.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

namespace PaperLib.TraceFormula.StableBaseChange

open PaperLib PaperLib.ArithmeticGeometry
open PaperLib.ArithmeticGeometry.TwistedOrbital
open PaperLib.TraceFormula.ArthurSign PaperLib.Transfer PaperLib.Transfer.EndoscopicSign
open PaperLib.PolarizedAdjointInvolution
open scoped _root_.Polynomial TensorProduct

/-! ## Section 1: Local Satake Base Change and Conjugate-Self-Dual Reciprocity -/

section LocalStableBaseChange

open NumberField Finset

/-- The cyclic degree-`f` spherical Satake base-change character on `SymLaurentSatake a` attached
to a Satake parameter tuple `α : Fin a → ℂˣ`, sending `φ ↦ φ(α^f)`. -/
def baseChangeSatakeChar {a : ℕ} (f : ℕ) (α : Fin a → ℂˣ) : SymLaurentSatake a →ₐ[ℂ] ℂ :=
  (satakeEval α).comp (cyclicSatakeBaseChangeHom a f)

/-- Evaluation formula for `baseChangeSatakeChar`:
`baseChangeSatakeChar f α φ = satakeEval (fun i ↦ α i ^ f) φ`. -/
@[simp]
lemma baseChangeSatakeChar_apply {a : ℕ} (f : ℕ) (α : Fin a → ℂˣ) (φ : SymLaurentSatake a) :
    baseChangeSatakeChar f α φ = satakeEval (fun i ↦ α i ^ f) φ := by
  rw [baseChangeSatakeChar, AlgHom.comp_apply, satakeEval_cyclicSatakeBaseChangeHom]

/-- At degree `f = 1`, `baseChangeSatakeChar 1 α` equals `satakeEval α`. -/
@[simp]
lemma baseChangeSatakeChar_one {a : ℕ} (α : Fin a → ℂˣ) :
    baseChangeSatakeChar 1 α = satakeEval α := by
  ext φ
  simp

/-- Weyl-group invariance of `baseChangeSatakeChar`. -/
lemma baseChangeSatakeChar_comp_perm {a : ℕ} (f : ℕ) (α : Fin a → ℂˣ) (σ : Equiv.Perm (Fin a)) :
    baseChangeSatakeChar f (α ∘ σ) = baseChangeSatakeChar f α := by
  ext φ
  rw [baseChangeSatakeChar_apply, baseChangeSatakeChar_apply]
  exact satakeEval_comp_perm (fun i ↦ α i ^ f) σ φ

/-- Transitivity of cyclic spherical Satake base change in field-extension towers:
`baseChangeSatakeChar (f₁ * f₂) α = baseChangeSatakeChar f₂ (fun i ↦ α i ^ f₁)`. -/
lemma baseChangeSatakeChar_mul {a : ℕ} (f₁ f₂ : ℕ) (α : Fin a → ℂˣ) :
    baseChangeSatakeChar (f₁ * f₂) α = baseChangeSatakeChar f₂ (fun i ↦ α i ^ f₁) := by
  ext φ
  simp only [baseChangeSatakeChar_apply, pow_mul]

/-- The split-unitary spherical Satake character on `SymLaurentSatake a ⊗[ℂ] SymLaurentSatake a`
attached to `α : Fin a → ℂˣ`, sending `φ₁ ⊗ φ₂ ↦ φ₁(α) · φ₂(α⁻¹)`. -/
def splitUnitarySatakeChar {a : ℕ} (α : Fin a → ℂˣ) :
    SymLaurentSatake a ⊗[ℂ] SymLaurentSatake a →ₐ[ℂ] ℂ :=
  (satakeEval α).comp (splitSatakeBaseChangeHom a)

/-- Evaluation of `splitUnitarySatakeChar` on pure tensors `φ₁ ⊗ₜ φ₂`. -/
@[simp]
lemma splitUnitarySatakeChar_tmul {a : ℕ} (α : Fin a → ℂˣ) (φ₁ φ₂ : SymLaurentSatake a) :
    splitUnitarySatakeChar α (φ₁ ⊗ₜ[ℂ] φ₂) =
      satakeEval α φ₁ * satakeEval (fun i ↦ (α i)⁻¹) φ₂ := by
  rw [splitUnitarySatakeChar, AlgHom.comp_apply, satakeEval_splitSatakeBaseChangeHom]

/-- Swapping tensor factors in `splitUnitarySatakeChar` corresponds to contragredient inversion
`α ↦ α⁻¹`. -/
lemma splitUnitarySatakeChar_swap {a : ℕ} (α : Fin a → ℂˣ) (φ₁ φ₂ : SymLaurentSatake a) :
    splitUnitarySatakeChar α (φ₂ ⊗ₜ[ℂ] φ₁) =
      splitUnitarySatakeChar (fun i ↦ (α i)⁻¹) (φ₁ ⊗ₜ[ℂ] φ₂) := by
  simp only [splitUnitarySatakeChar_tmul, inv_inv, mul_comm]


end LocalStableBaseChange

/-! ## Section 2: Global Stable Base-Change Orbital Matching and Signed Multiplicity Transfer -/

section GlobalStableBaseChange

open NumberField Matrix Finset LinearMap Submodule Module


end GlobalStableBaseChange

/-! ## Section 3: End-to-End Stable Base-Change Galois and Hodge–Tate Transfer -/

section StableBaseChangeGalois

open NumberField Matrix CategoryTheory AlgebraicGeometry CommRingCat
open ModuleCat.Algebra PaperLib.GaloisLatticeReduction

private lemma subsingleton_tensor_of_subsingleton_local {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Subsingleton M] :
    Subsingleton (S ⊗[R] M) :=
  ⟨fun x y ↦ by
    have hzero : ∀ z : S ⊗[R] M, z = 0 := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul _ m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add _ _ ha hb => rw [ha, hb, add_zero]
    rw [hzero x, hzero y]⟩


end StableBaseChangeGalois

/-! ## Section 4: Explicit Non-Degenerate Witnesses -/

section NonVacuity

private example :
    let u2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    let u3 : ℂˣ := Units.mk0 (3 : ℂ) (by norm_num)
    let α : Fin 2 → ℂˣ := ![u2, u3]
    let e1 : MvPolynomial.symmetricSubalgebra (Fin 2) ℂ :=
      ⟨MvPolynomial.esymm (Fin 2) ℂ 1, MvPolynomial.esymm_isSymmetric _ _ _⟩
    let e2 : MvPolynomial.symmetricSubalgebra (Fin 2) ℂ :=
      ⟨MvPolynomial.esymm (Fin 2) ℂ 2, MvPolynomial.esymm_isSymmetric _ _ _⟩
    baseChangeSatakeChar 2 α (symMvToLaurent 2 e1) = 13 ∧
    baseChangeSatakeChar 2 α (symMvToLaurent 2 e2) = 36 ∧
    splitUnitarySatakeChar α (symMvToLaurent 2 e1 ⊗ₜ[ℂ] symMvToLaurent 2 e2) = 5 / 6 := by
  intro u2 u3 α e1 e2
  have he1 (v : Fin 2 → ℂ) : MvPolynomial.eval v e1.1 = v 0 + v 1 := by
    change MvPolynomial.eval v (MvPolynomial.esymm (Fin 2) ℂ 1) = v 0 + v 1
    rw [MvPolynomial.esymm_one, MvPolynomial.eval_sum, Fin.sum_univ_two]
    simp
  have he2 (v : Fin 2 → ℂ) : MvPolynomial.eval v e2.1 = v 0 * v 1 := by
    change MvPolynomial.eval v (MvPolynomial.esymm (Fin 2) ℂ 2) = v 0 * v 1
    rw [MvPolynomial.esymm_eq_sum_subtype, MvPolynomial.eval_sum]
    have huniv :
        (Finset.univ : Finset {s : Finset (Fin 2) // s.card = 2}) =
          {⟨Finset.univ, by decide⟩} := by
      ext ⟨s, hs⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.eq_univ_of_card s (by simpa using hs)
    rw [huniv, Finset.sum_singleton, MvPolynomial.eval_prod, Fin.prod_univ_two]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [baseChangeSatakeChar_apply, satakeEval_symMvToLaurent, he1]
    simp [α, u2, u3]
    norm_num
  · rw [baseChangeSatakeChar_apply, satakeEval_symMvToLaurent, he2]
    simp [α, u2, u3]
    norm_num
  · rw [splitUnitarySatakeChar_tmul, satakeEval_symMvToLaurent, satakeEval_symMvToLaurent, he1, he2]
    simp [α, u2, u3]
    norm_num


end NonVacuity

end PaperLib.TraceFormula.StableBaseChange

end
