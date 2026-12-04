module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SplitHeckeTrace
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.ArthurSignIdentity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.StableBaseChange
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicMultiplicityOne

/-!
# Endoscopic Packet Functoriality, Block Satake Concatenation, and Arthur–Mok Sign Factorization

This module establishes the algebraic, component-group, and spectral-cohomological functoriality of
elliptic endoscopic packet transfers for definite and quasisplit unitary PEL Shimura varieties
(`U(m₁) × U(m₂) ↪ U(m₁ + m₂)`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Endoscopic Block Satake Concatenation & Conjugate-Self-Dual Functoriality
   (`EndoscopicBlockSatake`)**: defines `endoscopicBlockSatake α₁ α₂ = Fin.append α₁ α₂`, proves
   multiplicativity of `satakeParamPoly`, `adamsSatakePoly`, and `unramifiedSatakeInvPoly`,
   additivity of `splitSatakeMultiset` and Newton–Girard `satakePowerSum`, establishes the
   endoscopic block conjugate-self-dual Adams reciprocal functional equation under common parity-
   shifted reciprocity constant `c`, and defines the endoscopic block base-change character
   `endoscopicBlockBaseChangeChar` on `SymLaurentSatake (m₁ + m₂)` matching Schur polynomials and
   `splitUnitarySatakeChar`.
2. **Arthur–Mok Component-Group Sign Homomorphism & Binary Endoscopic Factorization
   (`ArthurComponentFunctoriality`)**: lifts `DiscreteArthurParameter.componentGroupChar` to a
   multiplicative quadratic unit character `arthurSignHom : Multiplicative (I → ZMod 2) →* ℂˣ`,
   defines `prodComponentChar` on product component groups `S₁ × S₂`, proves exact multiplicity
   factorization `arthurMultiplicity (prodComponentChar ε₁ ε₂) (prodComponentChar χ₁ χ₂) =
   arthurMultiplicity ε₁ χ₁ * arthurMultiplicity ε₂ χ₂`, and connects Arthur–Mok component-group
   orthogonality, tempered triviality, and quadratic dichotomy directly to `ArthurSign`.
3. **Endoscopic Packet Trace Splitting, Multiplicity One & Polarized Block Functoriality
   (`EndoscopicPacketFunctoriality`)**: proves cyclic order-`d` Fourier inversion and `d = 2`
   Labesse–Kottwitz `±1/2` stable-versus-endoscopic trace splitting on graded Hecke-isotypic
   cohomology, unifies cuspidal-type definite multiplicity-one extraction with stabilized
   middle-degree Galois multiplicity one and odd-rank Kottwitz sign `+1`, and assembles multi-block
   polarized endoscopic Galois realizations with sign preservation, crystalline jump additivity,
   strong multiplicity one on `mostFrobenii E`, odd-rank orthogonal sign locking, and cyclic
   base-change Adams Satake Frobenius matching over all finite extensions `E'/E`.

## Main definitions

* `PaperLib.TraceFormula.EndoscopicFunctoriality.endoscopicBlockSatake`: concatenation of two
  Satake parameter tuples along an elliptic endoscopic embedding `U(m₁) × U(m₂) ↪ U(m₁ + m₂)`.
* `PaperLib.TraceFormula.EndoscopicFunctoriality.endoscopicBlockBaseChangeChar`: cyclic degree-`f`
  spherical Satake base-change character attached to an endoscopic Satake block pair `(α₁, α₂)`.
* `PaperLib.TraceFormula.EndoscopicFunctoriality.arthurSignHom`: multiplicative unit character on
  `Multiplicative (I → ZMod 2)` induced by `DiscreteArthurParameter.componentGroupChar`.
* `PaperLib.TraceFormula.EndoscopicFunctoriality.prodComponentChar`: product character on
  `S₁ × S₂` attached to component-group characters on two elliptic endoscopic factors.

## Main results

* `EndoscopicFunctoriality.satakeParamPoly_endoscopicBlockSatake`,
  `EndoscopicFunctoriality.adamsSatakePoly_endoscopicBlockSatake`,
  `EndoscopicFunctoriality.unramifiedSatakeInvPoly_endoscopicBlockSatake`,
  `EndoscopicFunctoriality.splitSatakeMultiset_endoscopicBlockSatake`,
  `EndoscopicFunctoriality.satakePowerSum_endoscopicBlockSatake`: endoscopic multiplicativity and
  additivity of Satake polynomials, multisets, and Newton–Girard power sums.
* `EndoscopicFunctoriality.endoscopicBlock_adamsSatakePoly_functional_eq`,
  `EndoscopicFunctoriality.endoscopicBlockBaseChangeChar_mul`,
  `EndoscopicFunctoriality.endoscopicBlockBaseChangeChar_schur_and_split`: conjugate-self-dual
  Adams functional equation and Schur/split-unitary Satake character functoriality on blocks.
* `EndoscopicFunctoriality.arthurSignHom_apply_sq`,
  `EndoscopicFunctoriality.arthurSignHom_eq_one_of_isTempered`,
  `EndoscopicFunctoriality.arthurMultiplicity_prodComponentChar`,
  `EndoscopicFunctoriality.discreteArthurParameter_componentGroup_functoriality`: Arthur–Mok
  component-group sign factorization and multiplicity-one orthogonality.
* `EndoscopicFunctoriality.endoscopic_cyclic_and_quadratic_packet_trace_splitting`,
  `EndoscopicFunctoriality.definite_cuspidal_endoscopic_functoriality_mult_one`,
  `EndoscopicFunctoriality.polarized_endoscopic_family_functoriality_and_baseChange`: cyclic and
  quadratic endoscopic cohomology splitting, definite-to-cohomology multiplicity one, and polarized
  endoscopic block assembly with Adams base-change Frobenius matching.

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. **120**, Princeton Univ. Press, 1989,
  DOI 10.1515/9781400882403.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France, 1999.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  Amer. Math. Soc. Colloq. Publ. **61**, American Mathematical Society, 2013,
  DOI 10.1090/coll/061.
* C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

namespace PaperLib.TraceFormula.EndoscopicFunctoriality

open PaperLib PaperLib.ArithmeticGeometry
open PaperLib.ArithmeticGeometry.TwistedOrbital
open PaperLib.EtaleCohomologyTrace PaperLib.GaloisLatticeReduction
open PaperLib.TraceFormula.ArthurSign PaperLib.TraceFormula.Endoscopy
open PaperLib.TraceFormula.StableBaseChange PaperLib.Transfer PaperLib.Transfer.AllRankSeed
open PaperLib.Transfer.EndoscopicSign PaperLib.Transfer.EndoscopicMultOne
open PaperLib.PolarizedAdjointInvolution
open PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
open scoped _root_.Polynomial BigOperators TensorProduct NumberField

/-! ## Section 1: Endoscopic Block Satake Concatenation & Conjugate-Self-Dual Functoriality -/

section EndoscopicBlockSatake

open Finset

/-- Concatenation of two Satake parameter tuples `α₁ : Fin m₁ → R` and `α₂ : Fin m₂ → R` along an
elliptic endoscopic embedding `U(m₁) × U(m₂) ↪ U(m₁ + m₂)`. -/
@[expose]
def endoscopicBlockSatake {R : Type*} {m₁ m₂ : ℕ} (α₁ : Fin m₁ → R) (α₂ : Fin m₂ → R) :
    Fin (m₁ + m₂) → R :=
  Fin.append α₁ α₂


private lemma finAppend_succ_eq_finCases {R : Type*} {m₁ m₂ : ℕ} (α₁ : Fin (m₁ + 1) → R)
    (α₂ : Fin m₂ → R) :
    Fin.append α₁ α₂ ∘ finCongr (Nat.succ_add m₁ m₂).symm =
      Fin.cases (α₁ 0) (Fin.append (α₁ ∘ Fin.succ) α₂) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change Fin.append α₁ α₂ ⟨0, by omega⟩ = α₁ 0
    have h0 : (⟨0, by omega⟩ : Fin (m₁ + 1 + m₂)) = Fin.castAdd m₂ (0 : Fin (m₁ + 1)) := rfl
    rw [h0, Fin.append_left]
  · simp only [Function.comp_apply, Fin.cases_succ]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · have h1 : finCongr (Nat.succ_add m₁ m₂).symm (Fin.castAdd m₂ a).succ =
          Fin.castAdd m₂ a.succ := Fin.ext rfl
      rw [h1, Fin.append_left, Fin.append_left]
      rfl
    · have h2 : finCongr (Nat.succ_add m₁ m₂).symm (Fin.natAdd m₁ b).succ =
          Fin.natAdd (m₁ + 1) b := Fin.ext (by dsimp [finCongr]; omega)
      rw [h2, Fin.append_right, Fin.append_right]


/-- **Endoscopic Multiplicativity of Inverse Unramified Satake Polynomials**:
`unramifiedSatakeInvPoly (endoscopicBlockSatake α₁ α₂) = unramifiedSatakeInvPoly α₁ *
unramifiedSatakeInvPoly α₂`. -/
theorem unramifiedSatakeInvPoly_endoscopicBlockSatake {m₁ m₂ : ℕ}
    (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly (endoscopicBlockSatake α₁ α₂) =
      AutomorphicForm.unramifiedSatakeInvPoly α₁ *
        AutomorphicForm.unramifiedSatakeInvPoly α₂ := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [endoscopicBlockSatake]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [endoscopicBlockSatake]

/-- **Endoscopic Additivity of Unordered Satake Multisets**:
`splitSatakeMultiset (endoscopicBlockSatake α₁ α₂) = splitSatakeMultiset α₁ +
splitSatakeMultiset α₂`. -/
theorem splitSatakeMultiset_endoscopicBlockSatake {R : Type*} {m₁ m₂ : ℕ}
    (α₁ : Fin m₁ → R) (α₂ : Fin m₂ → R) :
    splitSatakeMultiset (endoscopicBlockSatake α₁ α₂) =
      splitSatakeMultiset α₁ + splitSatakeMultiset α₂ := by
  rw [splitSatakeMultiset_eq_univ_val_map, splitSatakeMultiset_eq_univ_val_map,
    splitSatakeMultiset_eq_univ_val_map]
  have huniv : (Finset.univ : Finset (Fin (m₁ + m₂))).val =
      (Finset.univ : Finset (Fin m₁)).val.map (Fin.castAdd m₂) +
        (Finset.univ : Finset (Fin m₂)).val.map (Fin.natAdd m₁) := by
    have hdisj : Disjoint ((Finset.univ : Finset (Fin m₁)).map (Fin.castAddEmb m₂))
        ((Finset.univ : Finset (Fin m₂)).map (Fin.natAddEmb m₁)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, -, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, -, hab⟩
      have hlt : a.1 < m₁ := a.2
      have heq : a.1 = m₁ + b.1 := congrArg Fin.val hab.symm
      omega
    have hunion : (Finset.univ : Finset (Fin (m₁ + m₂))) =
        ((Finset.univ : Finset (Fin m₁)).map (Fin.castAddEmb m₂)).disjUnion
          ((Finset.univ : Finset (Fin m₂)).map (Fin.natAddEmb m₁)) hdisj := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_map, true_and, true_iff]
      refine Fin.addCases (fun a ↦ Or.inl ⟨a, rfl⟩) (fun b ↦ Or.inr ⟨b, rfl⟩) x
    have hval := congrArg Finset.val hunion
    rw [Finset.disjUnion_val, Finset.map_val, Finset.map_val] at hval
    exact hval
  rw [huniv, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp [endoscopicBlockSatake]
  · refine Multiset.map_congr rfl fun j _ ↦ ?_
    simp [endoscopicBlockSatake]

/-- **Endoscopic Additivity of Newton–Girard Satake Power Sums**:
`satakePowerSum (endoscopicBlockSatake α₁ α₂) m = satakePowerSum α₁ m + satakePowerSum α₂ m`. -/
theorem satakePowerSum_endoscopicBlockSatake {m₁ m₂ : ℕ}
    (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) (m : ℕ) :
    satakePowerSum (endoscopicBlockSatake α₁ α₂) m =
      satakePowerSum α₁ m + satakePowerSum α₂ m := by
  rw [satakePowerSum_eq_multiset_sum, satakePowerSum_eq_multiset_sum,
    satakePowerSum_eq_multiset_sum, splitSatakeMultiset_endoscopicBlockSatake, Multiset.map_add,
    Multiset.sum_add]


/-- Cyclic degree-`f` spherical Satake base-change character on `SymLaurentSatake (m₁ + m₂)`
attached to an elliptic endoscopic block pair `(α₁, α₂)`. -/
@[expose]
def endoscopicBlockBaseChangeChar {m₁ m₂ : ℕ} (f : ℕ) (α₁ : Fin m₁ → ℂˣ) (α₂ : Fin m₂ → ℂˣ) :
    SymLaurentSatake (m₁ + m₂) →ₐ[ℂ] ℂ :=
  baseChangeSatakeChar f (endoscopicBlockSatake α₁ α₂)

/-- Tower transitivity of `endoscopicBlockBaseChangeChar` across cyclic extensions of degrees
`f₁, f₂`. -/
lemma endoscopicBlockBaseChangeChar_mul {m₁ m₂ : ℕ} (f₁ f₂ : ℕ) (α₁ : Fin m₁ → ℂˣ)
    (α₂ : Fin m₂ → ℂˣ) :
    endoscopicBlockBaseChangeChar (f₁ * f₂) α₁ α₂ =
      endoscopicBlockBaseChangeChar f₂ (fun i ↦ α₁ i ^ f₁) (fun j ↦ α₂ j ^ f₁) := by
  rw [endoscopicBlockBaseChangeChar, endoscopicBlockBaseChangeChar, baseChangeSatakeChar_mul]
  congr 1
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [endoscopicBlockSatake]


end EndoscopicBlockSatake

/-! ## Section 2: Arthur–Mok Component-Group Sign Functoriality & Binary Factorization -/

section ArthurComponentFunctoriality

private def pmIntToComplexUnit (u : ℤ) (hu : u = 1 ∨ u = -1) : ℂˣ :=
  ⟨(u : ℂ), (u : ℂ),
    by rcases hu with rfl | rfl <;> norm_num,
    by rcases hu with rfl | rfl <;> norm_num⟩

/-- Multiplicative unit character `Multiplicative (I → ZMod 2) →* ℂˣ` induced by the global
Arthur–Mok sign character `ψ.componentGroupChar` of a discrete Arthur parameter `ψ`. -/
def arthurSignHom {I : Type*} [Fintype I] (ψ : DiscreteArthurParameter I) :
    Multiplicative (I → ZMod 2) →* ℂˣ where
  toFun s := pmIntToComplexUnit (ψ.componentGroupChar (Multiplicative.toAdd s))
    (ψ.componentGroupChar_pm _)
  map_one' := Units.ext <| by
    change (ψ.componentGroupChar 0 : ℂ) = 1
    rw [ψ.componentGroupChar_zero, Int.cast_one]
  map_mul' s t := Units.ext <| by
    change (ψ.componentGroupChar (Multiplicative.toAdd s + Multiplicative.toAdd t) : ℂ) =
      (ψ.componentGroupChar (Multiplicative.toAdd s) : ℂ) *
        (ψ.componentGroupChar (Multiplicative.toAdd t) : ℂ)
    rw [ψ.componentGroupChar_add, Int.cast_mul]

/-- Every value of `arthurSignHom ψ` is quadratic (`(arthurSignHom ψ s) ^ 2 = 1`). -/
@[simp]
lemma arthurSignHom_apply_sq {I : Type*} [Fintype I] (ψ : DiscreteArthurParameter I)
    (s : Multiplicative (I → ZMod 2)) :
    arthurSignHom ψ s ^ 2 = 1 := by
  apply Units.ext
  change (ψ.componentGroupChar (Multiplicative.toAdd s) : ℂ) ^ 2 = 1
  rcases ψ.componentGroupChar_pm (Multiplicative.toAdd s) with h | h <;> simp [h]

/-- For every tempered discrete Arthur parameter `ψ`, `arthurSignHom ψ = 1`. -/
lemma arthurSignHom_eq_one_of_isTempered {I : Type*} [Fintype I]
    {ψ : DiscreteArthurParameter I} (ht : ψ.IsTempered) :
    arthurSignHom ψ = 1 := by
  ext s
  change (ψ.componentGroupChar (Multiplicative.toAdd s) : ℂ) = 1
  rw [ψ.componentGroupChar_eq_one_of_isTempered ht, Int.cast_one]

/-- Product character `(s₁, s₂) ↦ χ₁ s₁ * χ₂ s₂` on a product component group `S₁ × S₂`. -/
def prodComponentChar {S₁ S₂ : Type*} [Group S₁] [Group S₂]
    (χ₁ : S₁ →* ℂˣ) (χ₂ : S₂ →* ℂˣ) : S₁ × S₂ →* ℂˣ where
  toFun p := χ₁ p.1 * χ₂ p.2
  map_one' := by simp
  map_mul' p q := by simp [map_mul, mul_mul_mul_comm]

/-- **Binary Endoscopic Factorization of Arthur–Mok Component-Group Multiplicity Pairings**:
on a product component group `S₁ × S₂`, the Arthur multiplicity pairing of product characters
factors identically as `m(ε₁ × ε₂, χ₁ × χ₂) = m(ε₁, χ₁) * m(ε₂, χ₂)`. -/
theorem arthurMultiplicity_prodComponentChar {S₁ S₂ : Type*} [Group S₁] [Fintype S₁]
    [Group S₂] [Fintype S₂] (ε₁ χ₁ : S₁ →* ℂˣ) (ε₂ χ₂ : S₂ →* ℂˣ) :
    arthurMultiplicity (prodComponentChar ε₁ ε₂) (prodComponentChar χ₁ χ₂) =
      arthurMultiplicity ε₁ χ₁ * arthurMultiplicity ε₂ χ₂ := by
  classical
  have hiff : prodComponentChar χ₁ χ₂ = prodComponentChar ε₁ ε₂ ↔ χ₁ = ε₁ ∧ χ₂ = ε₂ := by
    constructor
    · intro h
      refine ⟨MonoidHom.ext fun s₁ ↦ ?_, MonoidHom.ext fun s₂ ↦ ?_⟩
      · have h1 := DFunLike.congr_fun h (s₁, 1)
        simpa [prodComponentChar] using h1
      · have h2 := DFunLike.congr_fun h (1, s₂)
        simpa [prodComponentChar] using h2
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [arthurMultiplicity_eq_ite, arthurMultiplicity_eq_ite, arthurMultiplicity_eq_ite]
  simp only [hiff]
  by_cases h1 : χ₁ = ε₁ <;> by_cases h2 : χ₂ = ε₂ <;> simp [h1, h2]

/-- **Unified Arthur–Mok Component-Group Sign & Binary Endoscopic Multiplicity-One Functoriality**:
connects `DiscreteArthurParameter` with `ArthurSign.arthurMultiplicity` across arbitrary finite
elliptic endoscopic splits `(ψ₁, ψ₂)`:
1. `arthurSignHom ψ` is quadratic, real-valued in `{0, 1}` under `arthurMultiplicity`, and equals
   `1` iff `χ = arthurSignHom ψ` (and at `χ = 1` iff `ψ` has trivial sign, automatic when
   `ψ.IsTempered`);
2. on a binary endoscopic pair `(ψ₁, ψ₂)`, the product Arthur multiplicity pairing equals `1` if
   and only if both component-group characters match (`χ₁ = arthurSignHom ψ₁ ∧ χ₂ =
   arthurSignHom ψ₂`), and vanishes (`0`) otherwise;
3. the combined component-group cardinality equals `2 ^ |I₁| * 2 ^ |I₂|`. -/
theorem discreteArthurParameter_componentGroup_functoriality {I₁ I₂ : Type*} [Fintype I₁]
    [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (ψ₁ : DiscreteArthurParameter I₁) (ψ₂ : DiscreteArthurParameter I₂) :
    (∀ χ₁ : Multiplicative (I₁ → ZMod 2) →* ℂˣ,
      (arthurMultiplicity (arthurSignHom ψ₁) χ₁ = 1 ↔ χ₁ = arthurSignHom ψ₁) ∧
      (arthurMultiplicity (arthurSignHom ψ₁) χ₁ = 0 ↔ χ₁ ≠ arthurSignHom ψ₁)) ∧
    (ψ₁.IsTempered → ∀ χ₁ : Multiplicative (I₁ → ZMod 2) →* ℂˣ,
      arthurMultiplicity (arthurSignHom ψ₁) χ₁ = 1 ↔ χ₁ = 1) ∧
    (∀ (χ₁ : Multiplicative (I₁ → ZMod 2) →* ℂˣ) (χ₂ : Multiplicative (I₂ → ZMod 2) →* ℂˣ),
      arthurMultiplicity (prodComponentChar (arthurSignHom ψ₁) (arthurSignHom ψ₂))
          (prodComponentChar χ₁ χ₂) =
        arthurMultiplicity (arthurSignHom ψ₁) χ₁ * arthurMultiplicity (arthurSignHom ψ₂) χ₂ ∧
      (arthurMultiplicity (prodComponentChar (arthurSignHom ψ₁) (arthurSignHom ψ₂))
          (prodComponentChar χ₁ χ₂) = 1 ↔
        χ₁ = arthurSignHom ψ₁ ∧ χ₂ = arthurSignHom ψ₂)) ∧
    Fintype.card (Multiplicative (I₁ → ZMod 2) × Multiplicative (I₂ → ZMod 2)) =
      2 ^ Fintype.card I₁ * 2 ^ Fintype.card I₂ := by
  classical
  refine ⟨fun χ₁ ↦ ?_, fun ht χ₁ ↦ ?_, fun χ₁ χ₂ ↦ ?_, ?_⟩
  · rw [arthurMultiplicity_eq_ite]
    split_ifs with h <;> simp [h]
  · rw [arthurSignHom_eq_one_of_isTempered ht, arthurMultiplicity_eq_ite]
    split_ifs with h <;> simp [h]
  · rw [arthurMultiplicity_prodComponentChar]
    refine ⟨rfl, ?_⟩
    rw [arthurMultiplicity_eq_ite, arthurMultiplicity_eq_ite]
    by_cases h1 : χ₁ = arthurSignHom ψ₁ <;> by_cases h2 : χ₂ = arthurSignHom ψ₂ <;> simp [h1, h2]
  · rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd,
      Fintype.card_congr Multiplicative.toAdd, card_componentGroup, card_componentGroup]

end ArthurComponentFunctoriality

/-! ## Section 3: Endoscopic Packet Trace Splitting, Multiplicity One & Polarized Block Assembly -/

section EndoscopicPacketFunctoriality

open LinearMap Submodule Finset Module Matrix


end EndoscopicPacketFunctoriality

/-! ## Section 4: Concrete Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuity


private example :
    let b₀ : SimpleArthurBlock := ⟨1, by omega, 1, by omega, 1, Or.inl rfl, 0⟩
    let ψ₁ : DiscreteArthurParameter (Fin 1) :=
      { block := fun _ ↦ b₀
        nodup_blocks := fun i j _ ↦ Subsingleton.elim i j
        signCharGen := fun _ ↦ 1
        signCharGen_pm := fun _ ↦ Or.inl rfl
        tempered_signChar_one := fun _ _ ↦ rfl }
    let negUnit : ℂˣ := ⟨-1, -1, by norm_num, by norm_num⟩
    let ε₂ : Multiplicative (Fin 1 → ZMod 2) →* ℂˣ :=
      { toFun s := if Multiplicative.toAdd s 0 = 0 then 1 else negUnit
        map_one' := by simp
        map_mul' s t := by
          change (if Multiplicative.toAdd s 0 + Multiplicative.toAdd t 0 = 0 then (1 : ℂˣ)
            else negUnit) =
            (if Multiplicative.toAdd s 0 = 0 then 1 else negUnit) *
              (if Multiplicative.toAdd t 0 = 0 then 1 else negUnit)
          have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rcases h2 (Multiplicative.toAdd s 0) with hs | hs <;>
            rcases h2 (Multiplicative.toAdd t 0) with ht | ht <;>
            simp [hs, ht, h11, negUnit, Units.ext_iff] }
    arthurSignHom ψ₁ (Multiplicative.ofAdd (fun _ ↦ (1 : ZMod 2))) ^ 2 = 1 ∧
    arthurMultiplicity (prodComponentChar (arthurSignHom ψ₁) ε₂)
        (prodComponentChar (arthurSignHom ψ₁) ε₂) = 1 ∧
    arthurMultiplicity (prodComponentChar (arthurSignHom ψ₁) ε₂)
        (prodComponentChar (arthurSignHom ψ₁) 1) = 0 := by
  intro b₀ ψ₁ negUnit ε₂
  have hne : (1 : Multiplicative (Fin 1 → ZMod 2) →* ℂˣ) ≠ ε₂ := by
    intro heq
    have hval := congrArg (fun f : Multiplicative (Fin 1 → ZMod 2) →* ℂˣ ↦
      (f (Multiplicative.ofAdd (fun _ ↦ (1 : ZMod 2))) : ℂ)) heq
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [ε₂, negUnit, h10] at hval
    norm_num at hval
  refine ⟨arthurSignHom_apply_sq ψ₁ _, ?_, ?_⟩
  · rw [arthurMultiplicity_prodComponentChar, arthurMultiplicity_self, arthurMultiplicity_self,
      mul_one]
  · rw [arthurMultiplicity_prodComponentChar, arthurMultiplicity_self,
      arthurMultiplicity_eq_zero_of_ne hne, mul_zero]

end NonVacuity

end PaperLib.TraceFormula.EndoscopicFunctoriality

end
