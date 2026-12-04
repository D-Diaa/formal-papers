/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SatakeMultiplicity
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automorphic Weight, CM Conjugation, Fontaine Period, and Polarized Galois Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this zero-megatheorem
carrier module provides the textbook definitions and foundational lemmas for regular $C$-algebraic
weights, CM prime conjugation, archimedean Borel principal-series induction, continuous Galois
actions on $\mathbb{C}_\ell$ and Fontaine's de Rham period rings
$B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$ and
$B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$, local decomposition restrictions, Serre
compatible-system prime indices, and polarized automorphic $\ell$-adic Galois representations
(Clozel 1990; Fontaine 1994; Clozel–Harris–Taylor 2008; Shin 2011; Caraiani 2012;
Barnet-Lamb–Gee–Geraghty–Taylor 2014; Serre 1968):

1. **Regular $C$-algebraic weights, Borel characters, and CM conjugation**:
   `IsRegularCAlgebraicWeight`, `isRegularCAlgebraicWeight_iff`, `upperTri_diag_mul`,
   `borelDiagUnit`, `borelWeightChar`, `borelWeightChar_one_zero`, `unitaryToGL`,
   `injective_of_l2UnitaryIsometry`, `conjPrime`, `mem_asIdeal_conjPrime_iff`,
   `conjPrime_conjPrime`, `IsRegularAlgebraicArchimedeanOfWeight`, and
   `isRegularAlgebraicArchimedeanOfWeight_iff`.
2. **Adic-completion lifting and Fontaine de Rham Galois actions**:
   `ideal_pow_map_mem`, `padicComplexGalEquiv`, `padicComplexGalEquiv_coe`,
   `padicComplexGalEquiv_one`, `padicComplexGalEquiv_mul`, `norm_padicComplexGalEquiv`,
   `WittInvP`, `KerThetaInvP`, `wittInvPGalHom`, `wittInvPGalHom_algebraMap`,
   `bDeRhamPlusGalHom`, `bDeRhamPlusGalHom_algebraMap`, `bDeRhamPlusGalHom_one`,
   `bDeRhamPlusGalHom_mul`, `bDeRhamPlusGalEquiv`, `bDeRhamGalEquiv`,
   `bDeRhamGalEquiv_algebraMap`, `bDeRhamGalEquiv_one`, `bDeRhamGalEquiv_mul`,
   `padicIntToBDeRham`, `isUnit_padicIntToBDeRham_nonZeroDivisors`, `padicToBDeRham`, and
   `bDeRhamGalEquiv_padicToBDeRham`, together with scoped Galois-action and
   $\mathbb{Q}_\ell$-algebra instances.
3. **Matrix representations, compatible-system indices, and polarized Galois predicate**:
   `glToRepresentation`, `glToRepresentation_apply`, `PadicPrimeIndex`,
   `PadicPrimeIndex.CoeffField`, `decompSubgroupOfEmbedding`, `decompSubgroup_fixes_embedding`,
   `decompToGlobalGalois`, `localQellRep`, `IsPolarizedAutomorphicGaloisRep`, and the rank-one
   base case `isPolarizedAutomorphicGaloisRep_one`.

## Main declarations

- `IsRegularCAlgebraicWeight`, `isRegularCAlgebraicWeight_iff`, `upperTri_diag_mul`,
  `borelDiagUnit`, `borelWeightChar`, `borelWeightChar_one_zero`, `unitaryToGL`,
  `injective_of_l2UnitaryIsometry`, `conjPrime`, `mem_asIdeal_conjPrime_iff`,
  `conjPrime_conjPrime`, `IsRegularAlgebraicArchimedeanOfWeight`,
  `isRegularAlgebraicArchimedeanOfWeight_iff`.
- `ideal_pow_map_mem`, `padicComplexGalEquiv`, `padicComplexGalEquiv_coe`,
  `padicComplexGalEquiv_one`, `padicComplexGalEquiv_mul`, `norm_padicComplexGalEquiv`,
  `WittInvP`, `KerThetaInvP`, `wittInvPGalHom`, `wittInvPGalHom_algebraMap`,
  `bDeRhamPlusGalHom`, `bDeRhamPlusGalHom_algebraMap`, `bDeRhamPlusGalHom_one`,
  `bDeRhamPlusGalHom_mul`, `bDeRhamPlusGalEquiv`, `bDeRhamGalEquiv`,
  `bDeRhamGalEquiv_algebraMap`, `bDeRhamGalEquiv_one`, `bDeRhamGalEquiv_mul`,
  `padicIntToBDeRham`, `isUnit_padicIntToBDeRham_nonZeroDivisors`, `padicToBDeRham`,
  `bDeRhamGalEquiv_padicToBDeRham`.
- `glToRepresentation`, `glToRepresentation_apply`, `PadicPrimeIndex`,
  `PadicPrimeIndex.CoeffField`, `decompSubgroupOfEmbedding`, `decompSubgroup_fixes_embedding`,
  `decompToGlobalGalois`, `localQellRep`, `IsPolarizedAutomorphicGaloisRep`,
  `isPolarizedAutomorphicGaloisRep_one`.
-/

public noncomputable section

open AutomorphicForm PaperLib.AutomorphicForm Complex IsDedekindDomain Matrix NumberField
open Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.Huber TauCeti.LFunctions TauCeti.Perfectoid
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField nonZeroDivisors
open scoped TensorProduct Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Automorphic

/-! ### 1. Regular $C$-Algebraic Weights, Borel Characters, and CM Prime Conjugation -/

section RegularWeight

/-- Regular $C$-algebraic conjugate-self-dual weight tuple $a : (E \to+* \mathbb{C}) \to
\mathrm{Fin}\,n \to \mathbb{Z}$ (`Antitone (a τ)` and pure conjugate-self-dual symmetry
$a_{\bar{\tau}}(n - 1 - k) + a_\tau(k) = 0$). -/
@[expose] def IsRegularCAlgebraicWeight {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) : Prop :=
  (∀ τ : E →+* ℂ, Antitone (a τ)) ∧
  ∀ (τ : E →+* ℂ) (k : Fin n),
    a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0

/-- Characterization of `IsRegularCAlgebraicWeight` as coordinatewise antitonicity and
conjugate-self-dual reflection symmetry. -/
theorem isRegularCAlgebraicWeight_iff {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    IsRegularCAlgebraicWeight a ↔
      (∀ τ : E →+* ℂ, Antitone (a τ)) ∧
      ∀ (τ : E →+* ℂ) (k : Fin n),
        a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k = 0 := by
  rfl

/-- Diagonal entries of a product of upper-triangular matrices multiply entrywise. -/
theorem upperTri_diag_mul {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, j < i → A i j = 0)
    (hB : ∀ i j : Fin n, j < i → B i j = 0)
    (k : Fin n) :
    (A * B) k k = A k k * B k k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro m _ hmk
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · rw [hA k m hlt, zero_mul]
    · rw [hB m k hgt, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Projection extracting the $k$-th diagonal unit from the standard upper-triangular Borel
subgroup $B_n(R) = \mathrm{blockParabolicSubgroup}\,\langle n, \mathrm{id}\rangle\,R$. -/
@[expose] def borelDiagUnit {n : ℕ} {R : Type*} [CommRing R] (k : Fin n) :
    blockParabolicSubgroup ⟨n, id⟩ R →* Rˣ where
  toFun b :=
    { val := b.1.val k k
      inv := (b.1⁻¹).val k k
      val_inv := by
        have hm := upperTri_diag_mul b.2.1 b.2.2 k
        rw [Units.mul_inv, Matrix.one_apply_eq] at hm
        exact hm.symm
      inv_val := by
        have hm := upperTri_diag_mul b.2.2 b.2.1 k
        rw [Units.inv_mul, Matrix.one_apply_eq] at hm
        exact hm.symm }
  map_one' := by
    apply Units.ext
    exact Matrix.one_apply_eq k
  map_mul' a b := by
    apply Units.ext
    exact upperTri_diag_mul a.2.1 b.2.1 k

/-- Normalized Borel induction character $\chi_{a, \tau}^{\mathrm{norm}} : B_n(\mathbb{C}) \to
\mathbb{C}^\times$ (incorporating the unitary half-modulus $\delta_{B_n(\mathbb{C})}^{1/2}(b) =
\prod_k \|b_{k,k}\|^{n - 1 - 2k}$), sending $b$ to
$\prod_{k : \mathrm{Fin}\,n} b_{k,k}^{-a_\tau(k)} \overline{b_{k,k}}^{a_\tau(k) + n - 1 - 2k}$. -/
@[expose] def borelWeightChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) :
    blockParabolicSubgroup ⟨n, id⟩ ℂ →* ℂˣ where
  toFun b :=
    ∏ k : Fin n,
      (borelDiagUnit k b) ^ (-a τ k) *
        (Units.map (starRingEnd ℂ).toMonoidHom (borelDiagUnit k b)) ^
          (a τ k + ((n : ℤ) - 1 - 2 * (k.1 : ℤ)))
  map_one' := by
    simp
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_mul, mul_zpow, map_mul, mul_zpow]
    simp only [mul_assoc, mul_left_comm]

/-- For rank $1$ and zero weight $a = 0$, the normalized Borel character is trivial. -/
@[simp, grind =]
theorem borelWeightChar_one_zero {E : Type*} [Field E] (τ : E →+* ℂ)
    (b : blockParabolicSubgroup ⟨1, id⟩ ℂ) :
    borelWeightChar (fun _ _ ↦ (0 : ℤ)) τ b = 1 := by
  change (∏ k : Fin 1, _) = 1
  rw [Fin.prod_univ_one]
  simp

end RegularWeight

section CMConjugationAndWeight

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- Complex-conjugate height-one prime $\bar{w}$ of $\mathcal{O}_E$ induced by the canonical CM
involution `IsCMField.ringOfIntegersComplexConj E`. -/
@[expose] def conjPrime (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) where
  asIdeal := w.asIdeal.comap (IsCMField.ringOfIntegersComplexConj E).toRingHom
  isPrime := w.isPrime.comap (IsCMField.ringOfIntegersComplexConj E).toRingHom
  ne_bot := by
    intro hbot
    obtain ⟨x, hxw, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hmem : (IsCMField.ringOfIntegersComplexConj E).symm x ∈
        w.asIdeal.comap (IsCMField.ringOfIntegersComplexConj E).toRingHom := by
      change IsCMField.ringOfIntegersComplexConj E
        ((IsCMField.ringOfIntegersComplexConj E).symm x) ∈ w.asIdeal
      simpa using hxw
    rw [hbot, Ideal.mem_bot] at hmem
    exact hx0 ((IsCMField.ringOfIntegersComplexConj E).symm.injective
      (hmem.trans (map_zero _).symm))

/-- Ideal membership characterization for the complex-conjugate height-one prime `conjPrime E w`. -/
theorem mem_asIdeal_conjPrime_iff (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    x ∈ (conjPrime E w).asIdeal ↔ IsCMField.ringOfIntegersComplexConj E x ∈ w.asIdeal := by
  rfl

/-- Complex conjugation on height-one primes of a CM field is an involution. -/
@[simp, grind =]
theorem conjPrime_conjPrime (w : HeightOneSpectrum (𝓞 E)) :
    conjPrime E (conjPrime E w) = w := by
  ext x
  change IsCMField.ringOfIntegersComplexConj E
    (IsCMField.ringOfIntegersComplexConj E x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
  have hinv : IsCMField.ringOfIntegersComplexConj E
      (IsCMField.ringOfIntegersComplexConj E x) = x := by
    ext
    exact IsCMField.complexConj_apply_apply E (x : E)
  rw [hinv]

variable {E}

/-- Canonical inclusion $U(n) \hookrightarrow \mathrm{GL}_n(\mathbb{C})$ sending a unitary matrix
$k$ to the invertible matrix $\langle k, k^* \rangle$. -/
@[expose] def unitaryToGL {n : ℕ} : Matrix.unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ where
  toFun k := ⟨k.1, star k.1, k.2.2, k.2.1⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- Any linear map into `GL (Fin n) ℂ → ℂ` preserving the $L^2(U(n))$-norm into an inner-product
space is injective. -/
theorem injective_of_l2UnitaryIsometry {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {W : Submodule ℂ H}
    (μK : @MeasureTheory.Measure (Matrix.unitaryGroup (Fin n) ℂ)
      (borel (Matrix.unitaryGroup (Fin n) ℂ)))
    (jw : W →ₗ[ℂ] (GL (Fin n) ℂ → ℂ))
    (hisom : ∀ x : W,
      @MeasureTheory.integral (Matrix.unitaryGroup (Fin n) ℂ) ℝ _ _
        (borel (Matrix.unitaryGroup (Fin n) ℂ)) μK
        (fun k ↦ ‖jw x (unitaryToGL k)‖ ^ 2) = ‖(x : H)‖ ^ 2) :
    Function.Injective jw := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
    borel (Matrix.unitaryGroup (Fin n) ℂ)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hnorm : ‖(x : H)‖ ^ 2 = 0 := by
    rw [← hisom x]
    simp [hx]
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Predicate asserting that an adelic $\mathrm{GL}_n(\mathbb{A}_E)$-representation $\pi$ on a
nontrivial complex inner-product space $H$ has regular $C$-algebraic archimedean weight
$a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,n \to \mathbb{Z}$: $a$ satisfies
`IsRegularCAlgebraicWeight a`, and at every archimedean place $w$ of $E$ (with $E_w \simeq
\mathbb{C}$ via `ringEquivComplexOfIsComplex`), $\pi|_{\mathrm{GL}_n(E_w)}$ is unitarily
$\mathcal{H}_{a,w}$-isotypic—there exists a normalized right-invariant Borel probability Haar
measure $\mu_K$ on $U(n)$ and a family $S$ of $\mathrm{GL}_n(E_w)$-invariant subspaces whose span
`sSup S` is dense in $H$ (allowing arbitrary multiplicity $H_\infty \widehat{\otimes} H^w$), each
admitting a $\mathrm{GL}_n(E_w)$-equivariant $L^2(U(n))$-isometric linear map into continuous
left-`borelWeightChar a w.embedding`-equivariant functions on $\mathrm{GL}_n(\mathbb{C})$. -/
@[expose] def IsRegularAlgebraicArchimedeanOfWeight {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a : (E →+* ℂ) → Fin n → ℤ)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H) : Prop :=
  Nontrivial H ∧
  IsRegularCAlgebraicWeight a ∧
  ∀ w : InfinitePlace E,
    let ew : w.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
      borel (Matrix.unitaryGroup (Fin n) ℂ)
    ∃ (μK : MeasureTheory.Measure (Matrix.unitaryGroup (Fin n) ℂ))
      (S : Set (Submodule ℂ H)),
      μK.IsOpenPosMeasure ∧
      MeasureTheory.IsProbabilityMeasure μK ∧
      μK.IsMulRightInvariant ∧
      Dense ((sSup S : Submodule ℂ H) : Set H) ∧
      ∀ W ∈ S,
        (∀ (g : GL (Fin n) ℂ) (x : W),
          π (glOfCompletion E n w
            (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) x.1 ∈ W) ∧
        ∃ jw : W →ₗ[ℂ] (GL (Fin n) ℂ → ℂ),
          (∀ (x : W) (h g : GL (Fin n) ℂ)
              (hx' : π (glOfCompletion E n w
                (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 ∈ W),
            jw ⟨π (glOfCompletion E n w
              (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1, hx'⟩ g =
              jw x (g * h)) ∧
          ∀ x : W,
            Continuous (jw x) ∧
            (∀ (b : blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ),
              jw x (b.1 * g) = (borelWeightChar a w.embedding b : ℂ) * jw x g) ∧
            ∫ k : Matrix.unitaryGroup (Fin n) ℂ,
              ‖jw x (unitaryToGL k)‖ ^ 2 ∂μK = ‖(x : H)‖ ^ 2

/-- Unfolding characterization of `IsRegularAlgebraicArchimedeanOfWeight`. -/
theorem isRegularAlgebraicArchimedeanOfWeight_iff {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a : (E →+* ℂ) → Fin n → ℤ)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 E) E)) H) :
    IsRegularAlgebraicArchimedeanOfWeight a π ↔
      Nontrivial H ∧
      IsRegularCAlgebraicWeight a ∧
      ∀ w : InfinitePlace E,
        let ew : w.Completion ≃+* ℂ :=
          InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
        let _ : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
          borel (Matrix.unitaryGroup (Fin n) ℂ)
        ∃ (μK : MeasureTheory.Measure (Matrix.unitaryGroup (Fin n) ℂ))
          (S : Set (Submodule ℂ H)),
          μK.IsOpenPosMeasure ∧
          MeasureTheory.IsProbabilityMeasure μK ∧
          μK.IsMulRightInvariant ∧
          Dense ((sSup S : Submodule ℂ H) : Set H) ∧
          ∀ W ∈ S,
            (∀ (g : GL (Fin n) ℂ) (x : W),
              π (glOfCompletion E n w
                (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) x.1 ∈ W) ∧
            ∃ jw : W →ₗ[ℂ] (GL (Fin n) ℂ → ℂ),
              (∀ (x : W) (h g : GL (Fin n) ℂ)
                  (hx' : π (glOfCompletion E n w
                    (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 ∈ W),
                jw ⟨π (glOfCompletion E n w
                  (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1, hx'⟩ g =
                  jw x (g * h)) ∧
              ∀ x : W,
                Continuous (jw x) ∧
                (∀ (b : blockParabolicSubgroup ⟨n, id⟩ ℂ) (g : GL (Fin n) ℂ),
                  jw x (b.1 * g) = (borelWeightChar a w.embedding b : ℂ) * jw x g) ∧
                ∫ k : Matrix.unitaryGroup (Fin n) ℂ,
                  ‖jw x (unitaryToGL k)‖ ^ 2 ∂μK = ‖(x : H)‖ ^ 2 := by
  rfl

end CMConjugationAndWeight

/-! ### 2. Adic-Completion Lifting and Fontaine Period-Ring Galois Actions -/

section AdicCompletionAux

private abbrev galEquiv {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  g

/-- A ring endomorphism preserving an ideal $I$ preserves every power $I^n$. -/
theorem ideal_pow_map_mem {S : Type*} [CommRing S] (I : Ideal S) (φ : S →+* S)
    (hI : ∀ x ∈ I, φ x ∈ I) : ∀ (n : ℕ) {x : S}, x ∈ I ^ n → φ x ∈ I ^ n
  | 0, _, _ => by simp
  | n + 1, _, hx => by
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx
      (fun a ha b hb ↦ ?_)
      (fun a b ha hb ↦ by
        rw [map_add]
        exact (I ^ n * I).add_mem ha hb)
    rw [map_mul]
    exact Ideal.mul_mem_mul (ideal_pow_map_mem I φ hI n ha) (hI b hb)

private lemma ideal_pow_le_comap {S : Type*} [CommRing S] (I : Ideal S) (φ : S →+* S)
    (hI : ∀ x ∈ I, φ x ∈ I) (n : ℕ) :
    I ^ n ≤ Ideal.comap φ (I ^ n) :=
  fun _ hx ↦ ideal_pow_map_mem I φ hI n hx

private lemma adicCompletionCompat {S : Type*} [CommRing S] (I : Ideal S)
    (φ : S →+* S) (hI : ∀ x ∈ I, φ x ∈ I) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow I hle).comp
      ((Ideal.quotientMap (I ^ n) φ (ideal_pow_le_comap I φ hI n)).comp
        (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (I ^ m) φ (ideal_pow_le_comap I φ hI m)).comp
        (AdicCompletion.evalₐ I m).toRingHom := by
  ext z
  induction z using AdicCompletion.induction_on with | _ r =>
  have hrm := congrArg
    (Ideal.quotientMap (I ^ m) φ (ideal_pow_le_comap I φ hI m))
    (AdicCompletion.Ideal.mk_eq_mk I hle r)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk]
  exact hrm

private def adicCompletionRingHomAux {S : Type*} [CommRing S] (I : Ideal S)
    (φ : S →+* S) (hI : ∀ x ∈ I, φ x ∈ I) :
    AdicCompletion I S →+* AdicCompletion I S :=
  AdicCompletion.liftRingHom I
    (fun n ↦
      (Ideal.quotientMap (I ^ n) φ (ideal_pow_le_comap I φ hI n)).comp
        (AdicCompletion.evalₐ I n).toRingHom)
    (adicCompletionCompat I φ hI)

private lemma evalₐ_adicCompletionRingHomAux {S : Type*} [CommRing S] (I : Ideal S)
    (φ : S →+* S) (hI : ∀ x ∈ I, φ x ∈ I) (n : ℕ) (z : AdicCompletion I S) :
    AdicCompletion.evalₐ I n (adicCompletionRingHomAux I φ hI z) =
      Ideal.quotientMap (I ^ n) φ (ideal_pow_le_comap I φ hI n)
        (AdicCompletion.evalₐ I n z) :=
  AdicCompletion.evalₐ_liftRingHom I _ (adicCompletionCompat I φ hI) n z

private lemma adicCompletionRingHomAux_algebraMap {S : Type*} [CommRing S] (I : Ideal S)
    (φ : S →+* S) (hI : ∀ x ∈ I, φ x ∈ I) (s : S) :
    adicCompletionRingHomAux I φ hI (algebraMap S (AdicCompletion I S) s) =
      algebraMap S (AdicCompletion I S) (φ s) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_adicCompletionRingHomAux, AdicCompletion.algebraMap_apply,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  rfl

private lemma adicCompletionRingHomAux_id {S : Type*} [CommRing S] (I : Ideal S) :
    adicCompletionRingHomAux I (RingHom.id S) (fun _ hx ↦ hx) =
      RingHom.id (AdicCompletion I S) := by
  refine RingHom.ext fun z ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_adicCompletionRingHomAux, RingHom.id_apply]
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (I := I ^ n) (AdicCompletion.evalₐ I n z)
  rw [← hu]
  rfl

private lemma adicCompletionRingHomAux_comp {S : Type*} [CommRing S] (I : Ideal S)
    (φ ψ : S →+* S) (hφ : ∀ x ∈ I, φ x ∈ I) (hψ : ∀ x ∈ I, ψ x ∈ I) :
    adicCompletionRingHomAux I (φ.comp ψ) (fun x hx ↦ hφ (ψ x) (hψ x hx)) =
      (adicCompletionRingHomAux I φ hφ).comp (adicCompletionRingHomAux I ψ hψ) := by
  refine RingHom.ext fun z ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [RingHom.comp_apply, evalₐ_adicCompletionRingHomAux, evalₐ_adicCompletionRingHomAux,
    evalₐ_adicCompletionRingHomAux]
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (I := I ^ n) (AdicCompletion.evalₐ I n z)
  rw [← hu]
  rfl

private lemma map_nonZeroDivisors_eq {D : Type*} [CommRing D] [IsDomain D] (e : D ≃+* D) :
    D⁰.map e.toMulEquiv.toMonoidHom = D⁰ := by
  ext x
  rw [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
  refine ⟨?_, fun hx0 ↦ ⟨e.symm x, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, e.apply_symm_apply x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (map_ne_zero_iff e e.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  · exact (map_ne_zero_iff e.symm e.symm.injective).mpr hx0

end AdicCompletionAux

section FontaineGaloisActions

variable (ℓ : ℕ) [Fact ℓ.Prime]

private lemma uniformContinuous_padicAlgCl_gal (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    UniformContinuous (galEquiv g).toRingHom :=
  (AddMonoidHomClass.isometry_of_norm (galEquiv g).toRingHom
    (AlgEquiv.norm_apply (galEquiv g))).uniformContinuous

private def padicComplexGalRingHom (g : Field.absoluteGaloisGroup ℚ_[ℓ]) : ℂ_[ℓ] →+* ℂ_[ℓ] :=
  UniformSpace.Completion.mapRingHom (galEquiv g).toRingHom
    (uniformContinuous_padicAlgCl_gal ℓ g).continuous

private lemma padicComplexGalRingHom_coe (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : PadicAlgCl ℓ) :
    padicComplexGalRingHom ℓ g (x : ℂ_[ℓ]) = ((galEquiv g) x : ℂ_[ℓ]) :=
  UniformSpace.Completion.mapRingHom_coe (uniformContinuous_padicAlgCl_gal ℓ g).continuous x

private lemma continuous_padicComplexGalRingHom (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    Continuous (padicComplexGalRingHom ℓ g) :=
  UniformSpace.Completion.continuous_extension

/-- Canonical isometric ring automorphism of $\mathbb{C}_\ell$ induced by $g \in
\mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$. -/
def padicComplexGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) : ℂ_[ℓ] ≃+* ℂ_[ℓ] :=
  { padicComplexGalRingHom ℓ g with
    invFun := padicComplexGalRingHom ℓ g⁻¹
    left_inv := fun z ↦ by
      refine UniformSpace.Completion.induction_on z
        (isClosed_eq ((continuous_padicComplexGalRingHom ℓ g⁻¹).comp
          (continuous_padicComplexGalRingHom ℓ g)) continuous_id) fun x ↦ ?_
      change padicComplexGalRingHom ℓ g⁻¹
        (padicComplexGalRingHom ℓ g (x : ℂ_[ℓ])) = (x : ℂ_[ℓ])
      rw [padicComplexGalRingHom_coe, padicComplexGalRingHom_coe]
      exact congrArg (Coe.coe : PadicAlgCl ℓ → ℂ_[ℓ]) ((galEquiv g).symm_apply_apply x)
    right_inv := fun z ↦ by
      refine UniformSpace.Completion.induction_on z
        (isClosed_eq ((continuous_padicComplexGalRingHom ℓ g).comp
          (continuous_padicComplexGalRingHom ℓ g⁻¹)) continuous_id) fun x ↦ ?_
      change padicComplexGalRingHom ℓ g
        (padicComplexGalRingHom ℓ g⁻¹ (x : ℂ_[ℓ])) = (x : ℂ_[ℓ])
      rw [padicComplexGalRingHom_coe, padicComplexGalRingHom_coe]
      exact congrArg (Coe.coe : PadicAlgCl ℓ → ℂ_[ℓ]) ((galEquiv g).apply_symm_apply x) }

/-- Coercion compatibility of `padicComplexGalEquiv` on algebraic elements in `PadicAlgCl ℓ`. -/
@[simp, grind =]
theorem padicComplexGalEquiv_coe (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    padicComplexGalEquiv ℓ g (x : ℂ_[ℓ]) = (AlgEquiv.toRingEquiv g x : ℂ_[ℓ]) := by
  exact padicComplexGalRingHom_coe ℓ g x

/-- The identity element of $G_{\mathbb{Q}_\ell}$ acts trivially on $\mathbb{C}_\ell$. -/
@[simp, grind =]
theorem padicComplexGalEquiv_one :
    padicComplexGalEquiv ℓ 1 = RingEquiv.refl ℂ_[ℓ] := by
  apply RingEquiv.ext
  intro z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_padicComplexGalRingHom ℓ 1) continuous_id) fun x ↦ ?_
  change padicComplexGalEquiv ℓ 1 (x : ℂ_[ℓ]) = (x : ℂ_[ℓ])
  rw [padicComplexGalEquiv_coe]
  rfl

/-- Composition law for `padicComplexGalEquiv` under multiplication in $G_{\mathbb{Q}_\ell}$. -/
theorem padicComplexGalEquiv_mul (g h : Field.absoluteGaloisGroup ℚ_[ℓ]) (z : ℂ_[ℓ]) :
    padicComplexGalEquiv ℓ (g * h) z =
      padicComplexGalEquiv ℓ g (padicComplexGalEquiv ℓ h z) := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_padicComplexGalRingHom ℓ (g * h))
      ((continuous_padicComplexGalRingHom ℓ g).comp
        (continuous_padicComplexGalRingHom ℓ h))) fun x ↦ ?_
  rw [padicComplexGalEquiv_coe, padicComplexGalEquiv_coe, padicComplexGalEquiv_coe]
  rfl

/-- Every Galois automorphism $g \in G_{\mathbb{Q}_\ell}$ acts isometrically on $\mathbb{C}_\ell$.
-/
@[simp, grind =]
theorem norm_padicComplexGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (z : ℂ_[ℓ]) :
    ‖padicComplexGalEquiv ℓ g z‖ = ‖z‖ := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_norm.comp (continuous_padicComplexGalRingHom ℓ g))
      continuous_norm) fun x ↦ ?_
  change ‖padicComplexGalEquiv ℓ g (x : ℂ_[ℓ])‖ = ‖(x : ℂ_[ℓ])‖
  rw [padicComplexGalEquiv_coe, PadicComplex.norm_extends ℓ, PadicComplex.norm_extends ℓ]
  exact AlgEquiv.norm_apply (galEquiv g) x

/-- Scoped semiring Galois action of $G_{\mathbb{Q}_\ell}$ on $\mathbb{C}_\ell$. -/
scoped instance instMulSemiringActionPadicComplex :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) ℂ_[ℓ] where
  smul g z := padicComplexGalEquiv ℓ g z
  one_smul z := by
    change padicComplexGalEquiv ℓ 1 z = z
    rw [padicComplexGalEquiv_one]
    rfl
  mul_smul g h z := padicComplexGalEquiv_mul ℓ g h z
  smul_zero g := map_zero (padicComplexGalEquiv ℓ g)
  smul_add g x y := map_add (padicComplexGalEquiv ℓ g) x y
  smul_one g := map_one (padicComplexGalEquiv ℓ g)
  smul_mul g x y := map_mul (padicComplexGalEquiv ℓ g) x y

/-- Scoped $\mathbb{Q}_\ell$-linearity of the $G_{\mathbb{Q}_\ell}$-action on $\mathbb{C}_\ell$. -/
scoped instance instSMulCommClassPadicComplex :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] ℂ_[ℓ] where
  smul_comm g c z := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change padicComplexGalEquiv ℓ g (algebraMap ℚ_[ℓ] ℂ_[ℓ] c * z) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] c * padicComplexGalEquiv ℓ g z
    rw [map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ],
      ← PadicComplex.coe_eq ℓ, padicComplexGalEquiv_coe]
    let g' : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] := g
    change (g' (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) : ℂ_[ℓ]) = _
    rw [g'.commutes, PadicComplex.coe_eq ℓ]

/-- Scoped restricted $G_{\mathbb{Q}_\ell}$-action on `powerBoundedSubring ℂ_[ℓ]`. -/
scoped instance instMulSemiringActionPowerBoundedPadicComplex :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) where
  smul g x :=
    ⟨padicComplexGalEquiv ℓ g x.1,
      mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr <| by
        rw [norm_padicComplexGalEquiv]
        exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.2))⟩
  one_smul x := Subtype.ext (one_smul (Field.absoluteGaloisGroup ℚ_[ℓ]) x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ x y := Subtype.ext (map_add _ x.1 y.1)
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ x y := Subtype.ext (map_mul _ x.1 y.1)

/-- Fontaine's localized Witt ring $A_{\mathrm{inf}}(\mathcal{O}_{\mathbb{C}_\ell})[1/\ell]$. -/
abbrev WittInvP :=
  Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))

/-- Kernel ideal of Fontaine's inverted-$\ell$ homomorphism $\theta[1/\ell]$ on `WittInvP ℓ`. -/
abbrev KerThetaInvP : Ideal (WittInvP ℓ) :=
  RingHom.ker (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ)

/-- Ring endomorphism of `WittInvP ℓ` induced by $g \in G_{\mathbb{Q}_\ell}$ via
`PadicHodge.ainfGaloisEquiv`. -/
def wittInvPGalHom (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    WittInvP ℓ →+* WittInvP ℓ :=
  Localization.awayLift
    ((algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])) (WittInvP ℓ)).comp
      (PadicHodge.ainfGaloisEquiv ℓ (Field.absoluteGaloisGroup ℚ_[ℓ])
        (powerBoundedSubring ℂ_[ℓ]) g).toRingHom)
    (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
    (by
      simpa [map_natCast] using
        IsLocalization.Away.algebraMap_isUnit (S := WittInvP ℓ)
          (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))

/-- Compatibility of `wittInvPGalHom` with `algebraMap` from $A_{\mathrm{inf}}$. -/
theorem wittInvPGalHom_algebraMap (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (a : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])) :
    wittInvPGalHom ℓ g (algebraMap _ _ a) =
      algebraMap _ _ (PadicHodge.ainfGaloisEquiv ℓ (Field.absoluteGaloisGroup ℚ_[ℓ])
        (powerBoundedSubring ℂ_[ℓ]) g a) :=
  IsLocalization.Away.lift_eq (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
    (by
      simpa [map_natCast] using
        IsLocalization.Away.algebraMap_isUnit (S := WittInvP ℓ)
          (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))) a

private lemma wittInvPGalHom_one :
    wittInvPGalHom ℓ 1 = RingHom.id (WittInvP ℓ) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers
    (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))) ?_
  ext a
  simp [wittInvPGalHom_algebraMap]

private lemma wittInvPGalHom_mul (g h : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    wittInvPGalHom ℓ (g * h) = (wittInvPGalHom ℓ g).comp (wittInvPGalHom ℓ h) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers
    (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))) ?_
  ext a
  simp [wittInvPGalHom_algebraMap, PadicHodge.ainfGaloisEquiv_mul]

private lemma wittInvPGalHom_mem_ker_aux
    {G R₀ : Type*} [Group G] [CommRing R₀] [Fact ¬IsUnit (ℓ : R₀)]
    [IsAdicComplete (Ideal.span {(ℓ : R₀)}) R₀] [MulSemiringAction G R₀]
    (g : G)
    (φW : Localization.Away (ℓ : PadicHodge.Ainf ℓ R₀) →+*
      Localization.Away (ℓ : PadicHodge.Ainf ℓ R₀))
    (hφW : ∀ a : PadicHodge.Ainf ℓ R₀,
      φW (algebraMap _ _ a) = algebraMap _ _ (PadicHodge.ainfGaloisEquiv ℓ G R₀ g a))
    {x : Localization.Away (ℓ : PadicHodge.Ainf ℓ R₀)}
    (hx : x ∈ RingHom.ker (fontaineThetaInvertP R₀ ℓ)) :
    φW x ∈ RingHom.ker (fontaineThetaInvertP R₀ ℓ) := by
  let gR : R₀ →+* R₀ := MulSemiringAction.toRingHom G R₀ g
  have hunitR : IsUnit (((algebraMap R₀ (Localization.Away (ℓ : R₀))).comp gR) (ℓ : R₀)) := by
    simpa [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ℓ : R₀)) (ℓ : R₀)
  let gLoc : Localization.Away (ℓ : R₀) →+* Localization.Away (ℓ : R₀) :=
    Localization.awayLift ((algebraMap R₀ (Localization.Away (ℓ : R₀))).comp gR) (ℓ : R₀) hunitR
  have hcomm : (fontaineThetaInvertP R₀ ℓ).comp φW =
      gLoc.comp (fontaineThetaInvertP R₀ ℓ) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (ℓ : PadicHodge.Ainf ℓ R₀)) ?_
    ext a
    simp only [RingHom.comp_apply, hφW, fontaineThetaInvertP_algebraMap]
    rw [PadicHodge.fontaineTheta_ainfGaloisEquiv]
    exact (IsLocalization.Away.lift_eq (ℓ : R₀) hunitR (WittVector.fontaineTheta R₀ ℓ a)).symm
  rw [RingHom.mem_ker] at hx ⊢
  have happ := RingHom.congr_fun hcomm x
  rw [RingHom.comp_apply, RingHom.comp_apply, hx, map_zero] at happ
  exact happ

private lemma wittInvPGalHom_mem_ker (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    {x : WittInvP ℓ} (hx : x ∈ KerThetaInvP ℓ) :
    wittInvPGalHom ℓ g x ∈ KerThetaInvP ℓ :=
  wittInvPGalHom_mem_ker_aux ℓ g (wittInvPGalHom ℓ g) (wittInvPGalHom_algebraMap ℓ g) hx

/-- Ring endomorphism of `BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ` induced by
$g \in G_{\mathbb{Q}_\ell}$ via `KerThetaInvP ℓ`-adic completion of `wittInvPGalHom ℓ g`. -/
def bDeRhamPlusGalHom (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ →+*
      BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  adicCompletionRingHomAux (KerThetaInvP ℓ) (wittInvPGalHom ℓ g)
    (fun _ hx ↦ wittInvPGalHom_mem_ker ℓ g hx)

/-- Compatibility of `bDeRhamPlusGalHom` with `algebraMap` from `WittInvP ℓ`. -/
theorem bDeRhamPlusGalHom_algebraMap (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (s : WittInvP ℓ) :
    bDeRhamPlusGalHom ℓ g (algebraMap (WittInvP ℓ)
        (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) s) =
      algebraMap (WittInvP ℓ) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (wittInvPGalHom ℓ g s) :=
  adicCompletionRingHomAux_algebraMap (KerThetaInvP ℓ) (wittInvPGalHom ℓ g) _ s

/-- Identity law for `bDeRhamPlusGalHom`. -/
theorem bDeRhamPlusGalHom_one :
    bDeRhamPlusGalHom ℓ 1 = RingHom.id (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  have hcongr : adicCompletionRingHomAux (KerThetaInvP ℓ) (wittInvPGalHom ℓ 1)
      (fun _ hx ↦ wittInvPGalHom_mem_ker ℓ 1 hx) =
      adicCompletionRingHomAux (KerThetaInvP ℓ) (RingHom.id (WittInvP ℓ)) (fun _ hx ↦ hx) := by
    congr 1
    exact wittInvPGalHom_one ℓ
  exact hcongr.trans (adicCompletionRingHomAux_id (KerThetaInvP ℓ))

/-- Composition law for `bDeRhamPlusGalHom`. -/
theorem bDeRhamPlusGalHom_mul (g h : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    bDeRhamPlusGalHom ℓ (g * h) =
      (bDeRhamPlusGalHom ℓ g).comp (bDeRhamPlusGalHom ℓ h) := by
  have hcongr : adicCompletionRingHomAux (KerThetaInvP ℓ) (wittInvPGalHom ℓ (g * h))
      (fun _ hx ↦ wittInvPGalHom_mem_ker ℓ (g * h) hx) =
      adicCompletionRingHomAux (KerThetaInvP ℓ)
        ((wittInvPGalHom ℓ g).comp (wittInvPGalHom ℓ h))
        (fun x hx ↦ wittInvPGalHom_mem_ker ℓ g (wittInvPGalHom_mem_ker ℓ h hx)) := by
    congr 1
    exact wittInvPGalHom_mul ℓ g h
  exact hcongr.trans (adicCompletionRingHomAux_comp (KerThetaInvP ℓ)
    (wittInvPGalHom ℓ g) (wittInvPGalHom ℓ h) _ _)

/-- Canonical ring automorphism of Fontaine's integral de Rham period ring
`BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ` induced by $g \in
\mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$. -/
@[expose] def bDeRhamPlusGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ ≃+*
      BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  RingEquiv.ofRingHom
    (bDeRhamPlusGalHom ℓ g)
    (bDeRhamPlusGalHom ℓ g⁻¹)
    (by rw [← bDeRhamPlusGalHom_mul, mul_inv_cancel, bDeRhamPlusGalHom_one])
    (by rw [← bDeRhamPlusGalHom_mul, inv_mul_cancel, bDeRhamPlusGalHom_one])

/-- Canonical ring automorphism of Fontaine's de Rham period field
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ` induced by $g \in
\mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$. -/
def bDeRhamGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ ≃+*
      BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  IsLocalization.ringEquivOfRingEquiv
    (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
    (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
    (bDeRhamPlusGalEquiv ℓ g)
    (map_nonZeroDivisors_eq (bDeRhamPlusGalEquiv ℓ g))

/-- Compatibility of `bDeRhamGalEquiv` with `algebraMap` from `BDeRhamPlus`. -/
@[simp, grind =]
theorem bDeRhamGalEquiv_algebraMap (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    bDeRhamGalEquiv ℓ g (algebraMap _ _ x) =
      algebraMap _ _ (bDeRhamPlusGalEquiv ℓ g x) := by
  exact IsLocalization.ringEquivOfRingEquiv_eq _ x

/-- The identity element of $G_{\mathbb{Q}_\ell}$ acts trivially on `BDeRham`. -/
@[simp, grind =]
theorem bDeRhamGalEquiv_one :
    bDeRhamGalEquiv ℓ 1 = RingEquiv.refl (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  apply RingEquiv.ext
  intro z
  have hhom : (bDeRhamGalEquiv ℓ 1).toRingHom =
      RingHom.id (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
    refine IsLocalization.ringHom_ext (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)⁰ ?_
    ext x
    change bDeRhamGalEquiv ℓ 1 (algebraMap _ _ x) = algebraMap _ _ x
    rw [bDeRhamGalEquiv_algebraMap]
    change algebraMap _ _ (bDeRhamPlusGalHom ℓ 1 x) = algebraMap _ _ x
    rw [bDeRhamPlusGalHom_one, RingHom.id_apply]
  exact RingHom.congr_fun hhom z

/-- Composition law for `bDeRhamGalEquiv` under multiplication in $G_{\mathbb{Q}_\ell}$. -/
theorem bDeRhamGalEquiv_mul (g h : Field.absoluteGaloisGroup ℚ_[ℓ])
    (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    bDeRhamGalEquiv ℓ (g * h) z =
      bDeRhamGalEquiv ℓ g (bDeRhamGalEquiv ℓ h z) := by
  have hhom : (bDeRhamGalEquiv ℓ (g * h)).toRingHom =
      (bDeRhamGalEquiv ℓ g).toRingHom.comp (bDeRhamGalEquiv ℓ h).toRingHom := by
    refine IsLocalization.ringHom_ext (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)⁰ ?_
    ext x
    change bDeRhamGalEquiv ℓ (g * h) (algebraMap _ _ x) =
      bDeRhamGalEquiv ℓ g (bDeRhamGalEquiv ℓ h (algebraMap _ _ x))
    rw [bDeRhamGalEquiv_algebraMap, bDeRhamGalEquiv_algebraMap, bDeRhamGalEquiv_algebraMap]
    change algebraMap _ _ (bDeRhamPlusGalHom ℓ (g * h) x) =
      algebraMap _ _ (bDeRhamPlusGalHom ℓ g (bDeRhamPlusGalHom ℓ h x))
    rw [bDeRhamPlusGalHom_mul, RingHom.comp_apply]
  exact RingHom.congr_fun hhom z

/-- Scoped semiring Galois action of $G_{\mathbb{Q}_\ell}$ on Fontaine's de Rham period field
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instMulSemiringActionBDeRham :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul g z := bDeRhamGalEquiv ℓ g z
  one_smul z := by
    change bDeRhamGalEquiv ℓ 1 z = z
    rw [bDeRhamGalEquiv_one]
    rfl
  mul_smul g h z := bDeRhamGalEquiv_mul ℓ g h z
  smul_zero g := map_zero (bDeRhamGalEquiv ℓ g)
  smul_add g x y := map_add (bDeRhamGalEquiv ℓ g) x y
  smul_one g := map_one (bDeRhamGalEquiv ℓ g)
  smul_mul g x y := map_mul (bDeRhamGalEquiv ℓ g) x y

/-- Canonical ring homomorphism
$\mathbb{Z}_\ell \to+* B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$ factoring through
$A_{\mathrm{inf}}$, `WittInvP ℓ`, and `BDeRhamPlus`. -/
@[expose] def padicIntToBDeRham :
    ℤ_[ℓ] →+* BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
    ((algebraMap (WittInvP ℓ) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
      ((algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])) (WittInvP ℓ)).comp
        (PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]))))

/-- Every nonzero element of $\mathbb{Z}_\ell$ maps to a unit in
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ` under `padicIntToBDeRham ℓ`. -/
theorem isUnit_padicIntToBDeRham_nonZeroDivisors (y : (ℤ_[ℓ])⁰) :
    IsUnit (padicIntToBDeRham ℓ y) := by
  have hy : (y : ℤ_[ℓ]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
  have hℓ_witt : IsUnit (ℓ : WittInvP ℓ) := by
    simpa [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := WittInvP ℓ)
        (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
  have hℓ_bdr : IsUnit (ℓ : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
    simpa [map_natCast] using
      hℓ_witt.map ((algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
        (algebraMap (WittInvP ℓ) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)))
  have hy_eq := congrArg (padicIntToBDeRham ℓ) (PadicInt.unitCoeff_spec hy)
  rw [hy_eq, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hy).isUnit.map (padicIntToBDeRham ℓ)).mul
    (hℓ_bdr.pow (y : ℤ_[ℓ]).valuation)

/-- Canonical ring homomorphism
$\mathbb{Q}_\ell \to+* B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$ lifting
$\mathbb{Z}_\ell \to A_{\mathrm{inf}}(\mathcal{O}_{\mathbb{C}_\ell}) \to
B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell}) \to
B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$. -/
@[expose] def padicToBDeRham :
    ℚ_[ℓ] →+* BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  IsLocalization.lift (M := (ℤ_[ℓ])⁰) (S := ℚ_[ℓ]) (isUnit_padicIntToBDeRham_nonZeroDivisors ℓ)

private lemma ainfGaloisEquiv_padicIntToAinf (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : ℤ_[ℓ]) :
    PadicHodge.ainfGaloisEquiv ℓ (Field.absoluteGaloisGroup ℚ_[ℓ])
        (powerBoundedSubring ℂ_[ℓ]) g
        (PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]) x) =
      PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]) x := by
  refine WittVector.ext fun n ↦ ?_
  change (WittVector.map (PadicHodge.periodTiltMap ℓ
        (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ])
          (powerBoundedSubring ℂ_[ℓ]) g))
      (WittVector.map (ZMod.castHom dvd_rfl _) (WittVector.fromPadicInt ℓ x))).coeff n =
    (WittVector.map (ZMod.castHom dvd_rfl _) (WittVector.fromPadicInt ℓ x)).coeff n
  rw [WittVector.map_coeff, WittVector.map_coeff]
  have hcast :
      (PadicHodge.periodTiltMap ℓ (MulSemiringAction.toRingHom
          (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g)).comp
        (ZMod.castHom dvd_rfl (PadicHodge.PeriodTilt ℓ (powerBoundedSubring ℂ_[ℓ]))) =
      ZMod.castHom dvd_rfl (PadicHodge.PeriodTilt ℓ (powerBoundedSubring ℂ_[ℓ])) :=
    RingHom.ext_zmod _ _
  exact RingHom.congr_fun hcast ((WittVector.fromPadicInt ℓ x).coeff n)

/-- The Galois action `bDeRhamGalEquiv ℓ g` fixes the image of `padicToBDeRham ℓ`. -/
theorem bDeRhamGalEquiv_padicToBDeRham (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (c : ℚ_[ℓ]) :
    bDeRhamGalEquiv ℓ g (padicToBDeRham ℓ c) = padicToBDeRham ℓ c := by
  have hhom : (bDeRhamGalEquiv ℓ g).toRingHom.comp (padicToBDeRham ℓ) = padicToBDeRham ℓ := by
    refine IsLocalization.ringHom_ext (ℤ_[ℓ])⁰ ?_
    dsimp only [padicToBDeRham]
    rw [RingHom.comp_assoc, IsLocalization.lift_comp]
    ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      padicIntToBDeRham, bDeRhamGalEquiv_algebraMap]
    change algebraMap _ _ (bDeRhamPlusGalHom ℓ g _) = _
    rw [bDeRhamPlusGalHom_algebraMap, wittInvPGalHom_algebraMap, ainfGaloisEquiv_padicIntToAinf]
  exact RingHom.congr_fun hhom c

/-- Scoped canonical $\mathbb{Q}_\ell$-algebra structure on Fontaine's de Rham period field
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instAlgebraPadicBDeRham :
    Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  (padicToBDeRham ℓ).toAlgebra

/-- Scoped compatibility of the $G_{\mathbb{Q}_\ell}$-action on
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ` with its $\mathbb{Q}_\ell$-algebra scalar multiplication. -/
scoped instance instSMulCommClassPadicBDeRham :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul_comm g c z := by
    rw [Algebra.smul_def, Algebra.smul_def]
    have hsmul : ∀ w : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ,
        g • w = bDeRhamGalEquiv ℓ g w := fun _ ↦ rfl
    have halg : algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) c =
        padicToBDeRham ℓ c := rfl
    rw [hsmul, hsmul, halg, map_mul, bDeRhamGalEquiv_padicToBDeRham]

end FontaineGaloisActions

/-! ### 3. Matrix Representations, Prime Indices, and Polarized Galois Predicate -/

/-- Canonical $k$-linear representation on $k^n$ (`Fin n → k`) attached to a matrix group
homomorphism $\rho : G \to \mathrm{GL}_n(k)$. -/
@[expose] def glToRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) : Representation k G (Fin n → k) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) k)
  map_one' := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [Matrix.toLin'_mul]

/-- Evaluation formula for `glToRepresentation` via matrix-vector multiplication. -/
@[simp, grind =]
theorem glToRepresentation_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) (v : Fin n → k) :
    glToRepresentation ρ g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v := by
  rfl

/-- Index pair $(\ell, i_\ell)$ consisting of a rational prime $\ell$ and an embedding
$i_\ell : \overline{\mathbb{Q}} \to+* \overline{\mathbb{Q}}_\ell$, equipping
`PadicAlgCl idx.prime` with `Field` and `Algebra (AlgebraicClosure ℚ)` instances for Serre
compatible systems. -/
structure PadicPrimeIndex where
  /-- Underlying rational prime $\ell$. -/
  prime : ℕ
  /-- Primality proof for `prime`. -/
  isPrime : prime.Prime
  /-- Algebraic-closure embedding $i_\ell : \overline{\mathbb{Q}} \to+* \overline{\mathbb{Q}}_\ell$.
  -/
  embedding :
    let _ : Fact prime.Prime := ⟨isPrime⟩
    AlgebraicClosure ℚ →+* PadicAlgCl prime

/-- Scoped `Fact idx.prime.Prime` instance for a `PadicPrimeIndex`. -/
scoped instance instFactPrimePadicPrimeIndex (idx : PadicPrimeIndex) :
    Fact idx.prime.Prime :=
  ⟨idx.isPrime⟩

/-- Coefficient field $\overline{\mathbb{Q}}_\ell$ at a `PadicPrimeIndex`. -/
abbrev PadicPrimeIndex.CoeffField (idx : PadicPrimeIndex) : Type :=
  PadicAlgCl idx.prime

/-- Canonical $\overline{\mathbb{Q}}$-algebra structure on `idx.CoeffField` induced by
`idx.embedding`. -/
instance instAlgebraPadicPrimeIndexCoeffField (idx : PadicPrimeIndex) :
    Algebra (AlgebraicClosure ℚ) idx.CoeffField :=
  idx.embedding.toAlgebra

section PolarizedGaloisPredicate

/-- Local decomposition subgroup $D_{\tau_\ell} = \mathrm{Gal}(\overline{\mathbb{Q}}_\ell /
\mathbb{Q}_\ell(\tau_\ell(E))) \le G_{\mathbb{Q}_\ell}$ attached to $\tau_\ell : E \to+*
\overline{\mathbb{Q}}_\ell$. -/
@[expose] def decompSubgroupOfEmbedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ) :
    Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
  (IntermediateField.adjoin ℚ_[ℓ]
    (Set.range fun i ↦ τ_ℓ (Module.finBasis ℚ E i))).fixingSubgroup

/-- Every $g \in \mathrm{decompSubgroupOfEmbedding}\,\ell\,\tau_\ell$ fixes $\tau_\ell(x)$ for all
$x \in E$. -/
theorem decompSubgroup_fixes_embedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    {g : Field.absoluteGaloisGroup ℚ_[ℓ]} (hg : g ∈ decompSubgroupOfEmbedding ℓ τ_ℓ)
    (x : E) : AlgEquiv.toRingEquiv g (τ_ℓ x) = τ_ℓ x := by
  change galEquiv g (τ_ℓ x) = τ_ℓ x
  let b := Module.finBasis ℚ E
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, map_mul, map_ratCast]
  congr 1
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg (τ_ℓ (b i))
    (IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨i, rfl⟩)

/-- Canonical restriction homomorphism $D_{\tau_\ell} \to \mathrm{Gal}(\overline{E}/E)$ induced by
an $E$-algebra embedding $\mathrm{ext}_\tau : \overline{E} \to_{\mathrm{alg}}
\overline{\mathbb{Q}}_\ell$. -/
@[expose] def decompToGlobalGalois {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ) :
    decompSubgroupOfEmbedding ℓ τ_ℓ →* Field.absoluteGaloisGroup E where
  toFun g :=
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let gE : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ decompSubgroup_fixes_embedding ℓ τ_ℓ g.2 x }
    ext_τ.restrictNormalHom gE
  map_one' := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { ((1 : decompSubgroupOfEmbedding ℓ τ_ℓ).1 :
          AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ decompSubgroup_fixes_embedding ℓ τ_ℓ (Subgroup.one_mem _) x }
    change (ext_τ.restrictNormalHom g1 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) = 1
    have hg1 : g1 = 1 := AlgEquiv.ext fun _ ↦ rfl
    rw [hg1, map_one]
  map_mul' g₁ g₂ := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g12 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { ((g₁ * g₂).1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ decompSubgroup_fixes_embedding ℓ τ_ℓ (g₁ * g₂).2 x }
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g₁.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ decompSubgroup_fixes_embedding ℓ τ_ℓ g₁.2 x }
    let g2 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g₂.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
        commutes' := fun x ↦ decompSubgroup_fixes_embedding ℓ τ_ℓ g₂.2 x }
    change (ext_τ.restrictNormalHom g12 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) =
      ext_τ.restrictNormalHom g1 * ext_τ.restrictNormalHom g2
    have hg12 : g12 = g1 * g2 := AlgEquiv.ext fun _ ↦ rfl
    rw [hg12, map_mul]

/-- Local $\mathbb{Q}_\ell$-linear representation of `decompSubgroupOfEmbedding ℓ τ_ℓ` on $L^n$
induced by a global $L$-model $\rho_L : G_E \to \mathrm{GL}_n(L)$. -/
@[expose] def localQellRep {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L) :
    Representation ℚ_[ℓ] (decompSubgroupOfEmbedding ℓ τ_ℓ) (Fin n → L) where
  toFun g :=
    (Matrix.toLin' (ρ_L (decompToGlobalGalois ℓ τ_ℓ ext_τ g) :
      Matrix (Fin n) (Fin n) L)).restrictScalars ℚ_[ℓ]
  map_one' := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [Matrix.toLin'_mul]

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Canonical predicate characterizing the polarized $\ell$-adic Galois representation
$\rho : \mathrm{Gal}(\overline{E}/E) \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ attached to a
regular $C$-algebraic conjugate-self-dual cuspidal automorphic representation $\pi$ of
$\mathrm{GL}_n(\mathbb{A}_E)$ of weight $a$ and unramified Satake parameters $\alpha$ outside $S$:
1. $\rho$ is continuous and semisimple;
2. $\rho^c \cong \rho^\vee \otimes \varepsilon_\ell^{n - 1}$;
3. at every finite place $w \notin S$ not dividing $\ell$, $\rho$ is unramified and its arithmetic
   Frobenius reversed characteristic polynomial matches
   $\prod_j (1 - N(w)^{(n-1)/2}\alpha_{w,j} X)$ via a common polynomial $Q_w \in
   \overline{\mathbb{Q}}[X]$;
4. $\rho$ descends to a finite extension $L / \mathbb{Q}_\ell$ such that at every embedding
   $\tau_0 : E \to+* \overline{\mathbb{Q}}$ whose induced $\ell$-adic place $w_{\tau_0}$ lies
   outside $S$ (the spherical-above-$\ell$ locus) and every $E$-algebra extension
   $\mathrm{ext}_\tau : \overline{E} \to_{\mathrm{alg}} \overline{\mathbb{Q}}_\ell$ of
   $i_\ell \circ \tau_0$, the local $G_{E_{w_{\tau_0}}}$-representation is Fontaine
   $B_{\mathrm{dR}}$-admissible and admits an explicit $\mathbb{C}_\ell$-semilinear Hodge–Tate
   basis on which $\mathrm{Gal}(\overline{\mathbb{Q}}_\ell / L \cdot E_{w_{\tau_0}})$ acts via the
   labeled cyclotomic powers $\{a(i_\infty \circ \tau_0)(k) + (n - 1 - k)\}_{k = 0}^{n-1}$. -/
@[expose] def IsPolarizedAutomorphicGaloisRep (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin n → ℤ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
    IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
  Continuous (fun σ : Field.absoluteGaloisGroup E ↦
    (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
  (glToRepresentation ρ).IsSemisimpleRepresentation ∧
  Nonempty ((glToRepresentation (ρ.comp
      (TauCeti.absoluteGaloisGroupMapEquiv
        (IsCMField.complexConj E).toRingEquiv).toMonoidHom)).Equiv
    (Representation.tateTwist ℓ ((n : ℤ) - 1)
      (glToRepresentation ρ).dual)) ∧
  (∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
    ∃ Qw : (AlgebraicClosure ℚ)[X],
      Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
        Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
        ∀ σ : Field.absoluteGaloisGroup E,
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
          (glToRepresentation ρ σ).projectiveCharpolyRev = Qw.map i_ℓ) ∧
  ∃ (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (_hL : FiniteDimensional ℚ_[ℓ] L)
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L),
    (∀ σ : Field.absoluteGaloisGroup E,
      Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L σ) = ρ σ) ∧
    ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
      let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (localQellRep ℓ τ_ℓ ext_τ L ρ_L) ∧
        ∃ P : GL (Fin n) ℂ_[ℓ],
          ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
            (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
            ∀ hg : g ∈ decompSubgroupOfEmbedding ℓ τ_ℓ,
              Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
                  (ρ (decompToGlobalGalois ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
                Matrix.GeneralLinearGroup.map (padicComplexGalEquiv ℓ g).toRingHom P =
              P * diagonalGL (fun k : Fin n ↦
                Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
                  (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
                    (a (i_inf.comp τ₀) k + ((n : ℤ) - 1 - (k.1 : ℤ))) g))

/-- **Rank-One Polarized Galois Base Case (under standard Lean axioms)**: over every CM number
field $E$, the trivial Galois representation $1 : \mathrm{Gal}(\overline{E}/E) \to
\mathrm{GL}_1(\overline{\mathbb{Q}}_\ell)$ satisfies `IsPolarizedAutomorphicGaloisRep` for the
trivial weight $a = 0$ and trivial Satake parameter $\alpha = 1$ ($S = \emptyset$). -/
theorem isPolarizedAutomorphicGaloisRep_one (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    IsPolarizedAutomorphicGaloisRep ℓ i_inf i_ℓ
      (fun _ _ ↦ (0 : ℤ)) ∅ (fun _ _ ↦ (1 : ℂˣ))
      (1 : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ)) := by
  let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
    IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
  refine ⟨continuous_const, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun W ↦ ?_⟩
    by_cases hW : ∃ v ∈ W, v ≠ 0
    · rcases hW with ⟨v, hvW, hv0⟩
      have hv0' : v 0 ≠ 0 := fun h0 ↦ hv0 (funext fun i ↦ Subsingleton.elim i 0 ▸ h0)
      have htop : W = ⊤ := SetLike.ext fun u ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        have hu : u = (u 0 * (v 0)⁻¹) • v := funext fun i ↦ by
          rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hv0']
        rw [hu]
        exact W.toSubmodule.smul_mem _ hvW⟩
      rw [htop]
      exact ⟨⊥, isCompl_top_bot⟩
    · have hbot : W = ⊥ := SetLike.ext fun u ↦ ⟨fun hu ↦ by
        by_contra hu0
        exact hW ⟨u, hu, hu0⟩, fun hu ↦ by
        change u = 0 at hu
        rw [hu]
        exact W.toSubmodule.zero_mem⟩
      rw [hbot]
      exact ⟨⊤, isCompl_bot_top⟩
  · let eEquiv : (Fin 1 → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ]
        Module.Dual (PadicAlgCl ℓ) (Fin 1 → PadicAlgCl ℓ) :=
      { toFun := fun v ↦ LinearMap.proj 0 |> LinearMap.smulRight <| v 0
        map_add' := fun u v ↦ LinearMap.ext fun w ↦ by
          simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
            Pi.add_apply, smul_eq_mul]
          ring
        map_smul' := fun c v ↦ LinearMap.ext fun w ↦ by
          simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
            Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          ring
        invFun := fun f _ ↦ f (fun _ ↦ 1)
        left_inv := fun v ↦ funext fun i ↦ by
          rw [Subsingleton.elim i 0]
          simp
        right_inv := fun f ↦ LinearMap.ext fun w ↦ by
          have hw : w = w 0 • (fun _ : Fin 1 ↦ (1 : PadicAlgCl ℓ)) :=
            funext fun i ↦ by
              rw [Subsingleton.elim i 0]
              simp
          conv_rhs => rw [hw, map_smul]
          simp }
    refine ⟨Representation.Equiv.mk eEquiv fun σ ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_⟩
    have hsub0 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.tateTwist_apply_apply, hsub0,
      TauCeti.cyclotomicCharacterPow_zero, MonoidHom.one_apply, Units.val_one, one_smul,
      Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    have hid1 : glToRepresentation
        ((1 : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ)).comp
          (TauCeti.absoluteGaloisGroupMapEquiv
            (IsCMField.complexConj E).toRingEquiv).toMonoidHom) σ v = v :=
      funext fun i ↦ by simp [glToRepresentation]
    have hid2 : glToRepresentation
        (1 : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ)) σ⁻¹ w = w :=
      funext fun i ↦ by simp [glToRepresentation]
    rw [hid1, hid2]
  · intro w _ _
    refine ⟨1 - X, ?_, fun Q _ _ ↦ ⟨fun _ _ ↦ rfl, fun σ _ ↦ ?_⟩⟩
    · simp [unramifiedSatakeInvPoly_def]
    · have hid : glToRepresentation
          (1 : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ)) σ = LinearMap.id :=
        LinearMap.ext fun v ↦ funext fun i ↦ by simp [glToRepresentation]
      rw [hid, LinearMap.projectiveCharpolyRev_eq_charpolyRev
        (Pi.basisFun (PadicAlgCl ℓ) (Fin 1)),
        LinearMap.toMatrix_id (Pi.basisFun (PadicAlgCl ℓ) (Fin 1)),
        Matrix.charpolyRev, Matrix.det_fin_one]
      simp
  · refine ⟨⊥, inferInstance, 1, fun _ ↦ by simp, fun τ₀ _ ext_τ ↦ ⟨?_, 1, fun g _ _ ↦ ?_⟩⟩
    · have htriv_loc :
          localQellRep ℓ (i_ℓ.comp τ₀) ext_τ ⊥
            (1 : Field.absoluteGaloisGroup E →* GL (Fin 1) (⊥ : IntermediateField ℚ_[ℓ]
              (PadicAlgCl ℓ))) = 1 :=
        MonoidHom.ext fun γ ↦ LinearMap.ext fun v ↦ funext fun i ↦ by simp [localQellRep]
      rw [htriv_loc]
      exact PadicHodge.isPeriodAdmissible_trivial _
    · apply Units.ext
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i
      fin_cases j
      simp [TauCeti.cyclotomicCharacterPow_zero]

end PolarizedGaloisPredicate

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Automorphic

namespace PaperLib.AutomorphicForm

export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Automorphic
  (IsRegularCAlgebraicWeight isRegularCAlgebraicWeight_iff
   upperTri_diag_mul borelDiagUnit borelWeightChar borelWeightChar_one_zero
   unitaryToGL injective_of_l2UnitaryIsometry
   conjPrime mem_asIdeal_conjPrime_iff conjPrime_conjPrime
   IsRegularAlgebraicArchimedeanOfWeight isRegularAlgebraicArchimedeanOfWeight_iff
   ideal_pow_map_mem
   padicComplexGalEquiv padicComplexGalEquiv_coe padicComplexGalEquiv_one
   padicComplexGalEquiv_mul norm_padicComplexGalEquiv
   WittInvP KerThetaInvP wittInvPGalHom wittInvPGalHom_algebraMap
   bDeRhamPlusGalHom bDeRhamPlusGalHom_algebraMap bDeRhamPlusGalHom_one
   bDeRhamPlusGalHom_mul bDeRhamPlusGalEquiv
   bDeRhamGalEquiv bDeRhamGalEquiv_algebraMap bDeRhamGalEquiv_one bDeRhamGalEquiv_mul
   padicIntToBDeRham isUnit_padicIntToBDeRham_nonZeroDivisors
   padicToBDeRham bDeRhamGalEquiv_padicToBDeRham
   glToRepresentation glToRepresentation_apply
   PadicPrimeIndex
   decompSubgroupOfEmbedding decompSubgroup_fixes_embedding decompToGlobalGalois localQellRep
   IsPolarizedAutomorphicGaloisRep isPolarizedAutomorphicGaloisRep_one)

end PaperLib.AutomorphicForm

namespace PaperLib.ArchimedeanWeightIntertwiner.AutomorphicForm

export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Automorphic
  (IsRegularCAlgebraicWeight isRegularCAlgebraicWeight_iff)

end PaperLib.ArchimedeanWeightIntertwiner.AutomorphicForm

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.Automorphic
  (IsRegularCAlgebraicWeight isRegularCAlgebraicWeight_iff
   upperTri_diag_mul borelDiagUnit borelWeightChar borelWeightChar_one_zero
   unitaryToGL injective_of_l2UnitaryIsometry
   conjPrime mem_asIdeal_conjPrime_iff conjPrime_conjPrime
   IsRegularAlgebraicArchimedeanOfWeight isRegularAlgebraicArchimedeanOfWeight_iff
   ideal_pow_map_mem
   padicComplexGalEquiv padicComplexGalEquiv_coe padicComplexGalEquiv_one
   padicComplexGalEquiv_mul norm_padicComplexGalEquiv
   WittInvP KerThetaInvP wittInvPGalHom wittInvPGalHom_algebraMap
   bDeRhamPlusGalHom bDeRhamPlusGalHom_algebraMap bDeRhamPlusGalHom_one
   bDeRhamPlusGalHom_mul bDeRhamPlusGalEquiv
   bDeRhamGalEquiv bDeRhamGalEquiv_algebraMap bDeRhamGalEquiv_one bDeRhamGalEquiv_mul
   padicIntToBDeRham isUnit_padicIntToBDeRham_nonZeroDivisors
   padicToBDeRham bDeRhamGalEquiv_padicToBDeRham
   glToRepresentation glToRepresentation_apply
   decompSubgroupOfEmbedding decompSubgroup_fixes_embedding decompToGlobalGalois localQellRep
   IsPolarizedAutomorphicGaloisRep isPolarizedAutomorphicGaloisRep_one)

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
