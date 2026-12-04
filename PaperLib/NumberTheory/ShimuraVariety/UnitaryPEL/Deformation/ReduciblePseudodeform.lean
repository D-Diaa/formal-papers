module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.Automorphic.BellaicheChenevier.CayleyHamiltonTrace
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality
public import TauCeti.RingTheory.Henselian.Factorization
public import TauCeti.RingTheory.Henselian.Idempotent

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.FinCases

/-!
# Reducible Conjugate-Self-Dual Pseudodeformations and Henselian GMA Construction

Canonical textbook Bellaïche--Chenevier theory of reducible `2`-dimensional and general rank-`a`
conjugate-self-dual pseudorepresentations over local Henselian rings `(R, 𝔪)` modulo an Eisenstein
ideal `I ⊆ R`, together with Henselian eigenvalue/idempotent lifting and the canonical Peirce
generalized matrix algebra (GMA) realization of the faithful Cayley--Hamilton quotient
`R[G] / ker(T)` (Bellaïche--Chenevier 2009, Ch. 1 §§1.2--1.4, §1.8 and Ch. 7--8; Skinner--Urban
2014), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **General Rank-`a` Matrix & Character-Sum Pseudorepresentations and Conjugate-Self-Duality**:
   * `glRepMonoidAlgebraHom` and `pseudorepOfGLRep`: lifts any arbitrary-rank representation
     `ρ : G →* GL ι R` to `MonoidAlgebra R G →ₐ[R] Matrix ι ι R` and its rank-`|ι|`
     pseudorepresentation `Pseudorep R (MonoidAlgebra R G)`.
   * `pseudorepOfCharSum`: general rank-`r` reducible sum of characters `∑ i : Fin r, χ i` as a
     `Pseudorep R (MonoidAlgebra R G)`.
   * `IsConjugateSelfDualPseudorep`: conjugate-self-duality
     `T(τ g) = μ(g) * T(g⁻¹)` for pseudorepresentations, proved compatible with
     `PolarizedConjugateDuality.IsConjugateSelfDual`, base change along arbitrary ring
     homomorphisms, and involutive character-pairing on rank-`r` character sums.
2. **Eisenstein Reducibility Modulo `I ⊆ R` & Determinant Congruence**:
   * `IsEisensteinReducibleMod`: reducibility `T.baseChange (Ideal.Quotient.mk I) = ∑ i, χ_i`
     modulo an ideal `I : Ideal R`, with pointwise characterization, monotonicity along `I ≤ J`,
     trace/determinant congruences in odd residue characteristic (`IsUnit (mk I 2)`), and mod-`I`
     conjugate-self-duality preservation.
3. **Henselian Eigenvalue Lifting & General Rank-`a` Root Splitting**:
   * `existsUnique_henselian_eigenvalues_of_dimTwo_separated`: over a Henselian local ring `(R, 𝔪)`,
     lifts residually distinct eigenvalues `λ₁ ≠ λ₂` of a `2`-dimensional Cayley--Hamilton element
     uniquely to unit-separated roots `μ₁, μ₂ ∈ R` (`IsUnit (μ₁ - μ₂)`).
   * `exists_henselian_orthogonal_idempotents_of_eisenstein_dimTwo`: lifts residually
     multiplicity-free Eisenstein characters modulo `I ≤ 𝔪` to complete nonzero orthogonal
     trace-`1` idempotents in `T.KerQuotient` whose lifted eigenvalues match `χ_0 g₀, χ_1 g₀`
     modulo `I`.
   * `exists_henselian_roots_of_monic_distinct_residue`: general rank-`a` Henselian factorization
     of monic polynomials with pairwise distinct residue roots into pairwise unit-separated linear
     factors.
4. **Canonical Peirce GMA Structure on `R[G] / ker(T)` (Bellaïche--Chenevier Thm. 1.4.4)**:
   * `peirceCorner`, `peirceGma`, `peirceGmaRep`, and `gmaTrace_peirceGmaRep`: proves diagonal
     corner scalar rigidity `e_i x e_i = T̄(e_i x e_i) • e_i` and multiplicativity
     `T̄((e_i x e_i)(e_i y e_i)) = T̄(e_i x e_i) T̄(e_i y e_i)` directly from
     `IsDimTwoCayleyHamilton` and faithfulness of `T.KerQuotient` in ALL characteristics,
     constructing the canonical `GenMatrixAlgebra R 2 (fun i j ↦ peirceCorner T e i j)` and
     `GmaRepHom` realizing `T`.

## Main definitions

* `glRepMonoidAlgebraHom`, `pseudorepOfGLRep`, `pseudorepOfCharSum`,
  `IsConjugateSelfDualPseudorep`, `IsEisensteinReducibleMod`, `peirceCorner`, `peirceGma`,
  `peirceGmaRep`

## Main results

* `pseudorepOfGLRep_trace_single_one`, `pseudorepOfCharSum_trace_single_one`,
  `isConjugateSelfDualPseudorep_ofGLRep`, `isConjugateSelfDualPseudorep_baseChange`,
  `isConjugateSelfDualPseudorep_charSum_of_involutivePair`,
  `isEisensteinReducibleMod_iff`, `isEisensteinReducibleMod_of_le`,
  `isEisensteinReducibleMod_two_det_congruence`, `isConjugateSelfDualPseudorep_mod_of_eisenstein`,
  `existsUnique_henselian_eigenvalues_of_dimTwo_separated`,
  `exists_henselian_orthogonal_idempotents_of_eisenstein_dimTwo`,
  `exists_henselian_roots_of_monic_distinct_residue`, `gmaTrace_peirceGmaRep`

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), no. 1, 1--277, doi:10.1007/s00222-013-0448-1, MR3148103.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. **63** (1991), no. 2, 281--332, doi:10.1215/S0012-7094-91-06312-X, MR1115109.
* R. Rouquier, *Caractérisation des caractères et pseudo-caractères*, J. Algebra **180** (1996),
  no. 2, 571--586, doi:10.1006/jabr.1996.0083, MR1378546.
-/

public section

noncomputable section

namespace PaperLib.ReduciblePseudodeform

open IsLocalRing Matrix Module Polynomial Submodule
open PaperLib.GaloisLatticeReduction
open PaperLib.NumberTheory.BellaicheChenevier
open scoped BigOperators _root_.Polynomial

/-! ### Section 1: General Rank-`a` Pseudorepresentations and Conjugate-Self-Duality -/

section RankAPseudorepsAndDuality

/-- Canonical `R`-algebra lift `MonoidAlgebra R G →ₐ[R] Matrix ι ι R` attached to an
arbitrary-rank matrix group representation `ρ : G →* GL ι R`. -/
@[expose]
def glRepMonoidAlgebraHom {R G ι : Type*} [CommRing R] [Monoid G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι R) : MonoidAlgebra R G →ₐ[R] Matrix ι ι R :=
  MonoidAlgebra.lift R (Matrix ι ι R) G ((Units.coeHom (Matrix ι ι R)).comp ρ)

/-- The rank-`|ι|` pseudorepresentation `Pseudorep R (MonoidAlgebra R G)` attached to an
arbitrary-rank representation `ρ : G →* GL ι R`. -/
@[expose]
def pseudorepOfGLRep {R G ι : Type*} [CommRing R] [Monoid G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι R) : Pseudorep R (MonoidAlgebra R G) where
  trace := (Matrix.traceLinearMap ι R R).comp (glRepMonoidAlgebraHom ρ).toLinearMap
  dim := Fintype.card ι
  trace_one := by
    change Matrix.trace (glRepMonoidAlgebraHom ρ 1) = (Fintype.card ι : R)
    rw [map_one, Matrix.trace_one]
  trace_mul_comm x y := by
    change Matrix.trace (glRepMonoidAlgebraHom ρ (x * y)) =
      Matrix.trace (glRepMonoidAlgebraHom ρ (y * x))
    rw [map_mul, map_mul, Matrix.trace_mul_comm]

/-- Trace of `pseudorepOfGLRep ρ` on a group element `g` equals `Matrix.trace (ρ g)`. -/
@[simp]
lemma pseudorepOfGLRep_trace_single_one {R G ι : Type*} [CommRing R] [Monoid G]
    [Fintype ι] [DecidableEq ι] (ρ : G →* GL ι R) (g : G) :
    (pseudorepOfGLRep ρ).trace (MonoidAlgebra.single g 1) =
      Matrix.trace (ρ g : Matrix ι ι R) := by
  change Matrix.trace (glRepMonoidAlgebraHom ρ (MonoidAlgebra.single g 1)) = _
  unfold glRepMonoidAlgebraHom
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The reducible rank-`r` pseudorepresentation `∑ i : Fin r, χ i` on `MonoidAlgebra R G`
attached to an `r`-tuple of characters `χ : Fin r → (G →* Rˣ)`. -/
@[expose]
def pseudorepOfCharSum {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    (χ : Fin r → (G →* Rˣ)) : Pseudorep R (MonoidAlgebra R G) where
  trace := ∑ i : Fin r, (unitCharAlgHom (χ i)).toLinearMap
  dim := r
  trace_one := by
    simp only [LinearMap.sum_apply, AlgHom.toLinearMap_apply, map_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  trace_mul_comm x y := by
    simp only [LinearMap.sum_apply, AlgHom.toLinearMap_apply, map_mul]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Trace of `pseudorepOfCharSum χ` on `MonoidAlgebra.single g 1` equals `∑ i, (χ i g : R)`. -/
@[simp]
lemma pseudorepOfCharSum_trace_single_one {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    (χ : Fin r → (G →* Rˣ)) (g : G) :
    (pseudorepOfCharSum χ).trace (MonoidAlgebra.single g 1) =
      ∑ i : Fin r, ((χ i g : Rˣ) : R) := by
  change (∑ i : Fin r, (unitCharAlgHom (χ i)).toLinearMap) (MonoidAlgebra.single g 1) = _
  simp only [LinearMap.sum_apply, AlgHom.toLinearMap_apply, unitCharAlgHom_single_one]

/-- **Conjugate-Self-Dual Pseudorepresentation Predicate** (Bellaïche--Chenevier Ch. 1.8 / Ch. 8):
a pseudorepresentation `T : Pseudorep R (MonoidAlgebra R G)` is conjugate-self-dual with respect to
an automorphism `τ : G ≃* G` and multiplier character `μ : G →* Rˣ` if
`T(τ g) = μ(g) * T(g⁻¹)` for all `g : G`. -/
@[expose]
def IsConjugateSelfDualPseudorep {R G : Type*} [CommRing R] [Group G]
    (τ : G ≃* G) (μ : G →* Rˣ) (T : Pseudorep R (MonoidAlgebra R G)) : Prop :=
  ∀ g : G,
    T.trace (MonoidAlgebra.single (τ g) 1) =
      ((μ g : Rˣ) : R) * T.trace (MonoidAlgebra.single g⁻¹ 1)

/-- Every polarized conjugate-self-dual representation `ρ : G →* GL ι R` of arbitrary rank `|ι|`
induces a conjugate-self-dual pseudorepresentation `pseudorepOfGLRep ρ`. -/
theorem isConjugateSelfDualPseudorep_ofGLRep {R G ι : Type*} [CommRing R] [Group G]
    [Fintype ι] [DecidableEq ι] {τ : G ≃* G} {μ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hcsd : IsConjugateSelfDual τ μ ρ J) :
    IsConjugateSelfDualPseudorep τ μ (pseudorepOfGLRep ρ) := fun g ↦ by
  rw [pseudorepOfGLRep_trace_single_one, pseudorepOfGLRep_trace_single_one]
  exact trace_conjRep_of_isConjugateSelfDual hcsd g

/-- Base change along any ring homomorphism `f : R →+* S` preserves conjugate-self-duality of
pseudorepresentations. -/
theorem isConjugateSelfDualPseudorep_baseChange {R S G : Type*} [CommRing R] [CommRing S]
    [Group G] {τ : G ≃* G} {μ : G →* Rˣ} {T : Pseudorep R (MonoidAlgebra R G)}
    (f : R →+* S) (hcsd : IsConjugateSelfDualPseudorep τ μ T) :
    IsConjugateSelfDualPseudorep τ ((Units.map f.toMonoidHom).comp μ) (T.baseChange f) := fun g ↦ by
  rw [Pseudorep.baseChange_trace_single, Pseudorep.baseChange_trace_single, one_mul, one_mul,
    hcsd g, map_mul]
  rfl

/-- **Polarized Character Pairing on Rank-`r` Reducible Sums**: if a permutation `σ : Equiv.Perm
(Fin r)` pairs the constituent characters via `χ (σ i) (τ g) = μ g * (χ i g)⁻¹` for all `i, g`,
then `pseudorepOfCharSum χ` is conjugate-self-dual with multiplier `μ`. -/
theorem isConjugateSelfDualPseudorep_charSum_of_involutivePair {R G : Type*} [CommRing R]
    [Group G] {r : ℕ} {τ : G ≃* G} {μ : G →* Rˣ} (χ : Fin r → (G →* Rˣ))
    (σ : Equiv.Perm (Fin r))
    (hpair : ∀ (i : Fin r) (g : G), χ (σ i) (τ g) = μ g * (χ i g)⁻¹) :
    IsConjugateSelfDualPseudorep τ μ (pseudorepOfCharSum χ) := fun g ↦ by
  rw [pseudorepOfCharSum_trace_single_one, pseudorepOfCharSum_trace_single_one, Finset.mul_sum]
  rw [← Equiv.sum_comp σ fun j : Fin r ↦ ((χ j (τ g) : Rˣ) : R)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpair i g, Units.val_mul, map_inv]

end RankAPseudorepsAndDuality

/-! ### Section 2: Eisenstein Reducibility Modulo `I ⊆ R` & Determinant Congruence -/

section EisensteinReducibility

/-- **Eisenstein Reducibility Modulo an Ideal `I ⊆ R`**: a pseudorepresentation
`T : Pseudorep R (MonoidAlgebra R G)` is Eisenstein-reducible modulo `I` with constituent
characters `χ : Fin r → (G →* (R ⧸ I)ˣ)` if its base change to `R ⧸ I` equals
`pseudorepOfCharSum χ`. -/
@[expose]
def IsEisensteinReducibleMod {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    (T : Pseudorep R (MonoidAlgebra R G)) (I : Ideal R) (χ : Fin r → (G →* (R ⧸ I)ˣ)) : Prop :=
  T.baseChange (Ideal.Quotient.mk I) = pseudorepOfCharSum χ

/-- Pointwise trace characterization of `IsEisensteinReducibleMod T I χ`. -/
theorem isEisensteinReducibleMod_iff {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    (T : Pseudorep R (MonoidAlgebra R G)) (I : Ideal R) (χ : Fin r → (G →* (R ⧸ I)ˣ)) :
    IsEisensteinReducibleMod T I χ ↔
      T.dim = r ∧
        ∀ g : G, Ideal.Quotient.mk I (T.trace (MonoidAlgebra.single g 1)) =
          ∑ i : Fin r, ((χ i g : (R ⧸ I)ˣ) : R ⧸ I) := by
  constructor
  · intro h
    refine ⟨congrArg Pseudorep.dim h, fun g ↦ ?_⟩
    have hg := congrArg (fun P : Pseudorep (R ⧸ I) (MonoidAlgebra (R ⧸ I) G) ↦
      P.trace (MonoidAlgebra.single g 1)) h
    simpa only [Pseudorep.baseChange_trace_single, one_mul,
      pseudorepOfCharSum_trace_single_one] using hg
  · rintro ⟨hdim, htr⟩
    apply Pseudorep.ext
    · apply LinearMap.ext
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
      | single g s =>
        have hsmul : MonoidAlgebra.single g s = s • MonoidAlgebra.single g (1 : R ⧸ I) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsmul, map_smul, map_smul, Pseudorep.baseChange_trace_single, one_mul,
          pseudorepOfCharSum_trace_single_one, htr g]
    · exact hdim

/-- Monotonicity of Eisenstein reducibility along ideal inclusions `I ≤ J`: reducibility modulo
`I` descends to reducibility modulo `J` (in particular, modulo any maximal ideal `𝔪 ≥ I`). -/
theorem isEisensteinReducibleMod_of_le {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    {T : Pseudorep R (MonoidAlgebra R G)} {I J : Ideal R} (hIJ : I ≤ J)
    {χ : Fin r → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ) :
    IsEisensteinReducibleMod T J
      (fun i ↦ (Units.map (Ideal.Quotient.factor hIJ).toMonoidHom).comp (χ i)) := by
  rw [isEisensteinReducibleMod_iff] at hred ⊢
  refine ⟨hred.1, fun g ↦ ?_⟩
  have hfac : Ideal.Quotient.mk J (T.trace (MonoidAlgebra.single g 1)) =
      Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I (T.trace (MonoidAlgebra.single g 1))) := rfl
  rw [hfac, hred.2 g, map_sum]
  rfl

/-- **2-Dimensional Eisenstein Trace and Determinant Congruence**: if a `2`-dimensional
Cayley--Hamilton pseudorepresentation `(T, detMap)` is Eisenstein-reducible modulo `I` with
characters `χ : Fin 2 → (G →* (R ⧸ I)ˣ)` and `2` is invertible in `R ⧸ I`, then for every `g : G`:
* `mk I (T(g)) = χ 0 g + χ 1 g`, and
* `mk I (detMap(g)) = χ 0 g * χ 1 g`. -/
theorem isEisensteinReducibleMod_two_det_congruence {R G : Type*} [CommRing R] [Monoid G]
    {T : Pseudorep R (MonoidAlgebra R G)} {detMap : MonoidAlgebra R G → R}
    (hCH : IsDimTwoCayleyHamilton T detMap) {I : Ideal R}
    (h2 : IsUnit (Ideal.Quotient.mk I 2))
    {χ : Fin 2 → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ) (g : G) :
    Ideal.Quotient.mk I (T.trace (MonoidAlgebra.single g 1)) =
        ((χ 0 g : (R ⧸ I)ˣ) : R ⧸ I) + ((χ 1 g : (R ⧸ I)ˣ) : R ⧸ I) ∧
      Ideal.Quotient.mk I (detMap (MonoidAlgebra.single g 1)) =
        ((χ 0 g : (R ⧸ I)ˣ) : R ⧸ I) * ((χ 1 g : (R ⧸ I)ˣ) : R ⧸ I) := by
  have htr : ∀ h : G, Ideal.Quotient.mk I (T.trace (MonoidAlgebra.single h 1)) =
      ((χ 0 h : (R ⧸ I)ˣ) : R ⧸ I) + ((χ 1 h : (R ⧸ I)ˣ) : R ⧸ I) := fun h ↦ by
    have h1 := ((isEisensteinReducibleMod_iff T I χ).mp hred).2 h
    simpa [Fin.sum_univ_two] using h1
  refine ⟨htr g, ?_⟩
  have htwo := hCH.two_mul_detMap (MonoidAlgebra.single g 1)
  have hsq : MonoidAlgebra.single g (1 : R) * MonoidAlgebra.single g 1 =
      MonoidAlgebra.single (g * g) 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul]
  have hmap := congrArg (Ideal.Quotient.mk I) htwo
  rw [map_mul, Pseudorep.bilinearDet2_apply, map_sub, map_mul, hsq, htr g, htr (g * g),
    map_mul, map_mul, Units.val_mul, Units.val_mul] at hmap
  have h2eq : Ideal.Quotient.mk I 2 * Ideal.Quotient.mk I (detMap (MonoidAlgebra.single g 1)) =
      Ideal.Quotient.mk I 2 *
        (((χ 0 g : (R ⧸ I)ˣ) : R ⧸ I) * ((χ 1 g : (R ⧸ I)ˣ) : R ⧸ I)) := by
    rw [hmap]
    have htwo_cast : Ideal.Quotient.mk I 2 = (2 : R ⧸ I) := map_ofNat (Ideal.Quotient.mk I) 2
    rw [htwo_cast]
    ring
  exact h2.mul_left_cancel h2eq

/-- **Polarity Compatibility Modulo an Eisenstein Ideal `I`**: if `T` is conjugate-self-dual with
multiplier `μ` and Eisenstein-reducible modulo `I` with characters `χ`, then `pseudorepOfCharSum χ`
is conjugate-self-dual modulo `I` with multiplier `μ mod I`. -/
theorem isConjugateSelfDualPseudorep_mod_of_eisenstein {R G : Type*} [CommRing R] [Group G]
    {r : ℕ} {τ : G ≃* G} {μ : G →* Rˣ} {T : Pseudorep R (MonoidAlgebra R G)}
    (hcsd : IsConjugateSelfDualPseudorep τ μ T) {I : Ideal R}
    {χ : Fin r → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ) :
    IsConjugateSelfDualPseudorep τ
      ((Units.map (Ideal.Quotient.mk I).toMonoidHom).comp μ) (pseudorepOfCharSum χ) := by
  rw [← hred]
  exact isConjugateSelfDualPseudorep_baseChange (Ideal.Quotient.mk I) hcsd

end EisensteinReducibility

/-! ### Section 3: Henselian Eigenvalue Lifting & General Rank-`a` Factorization -/

section HenselianLifting

/-- Helper: two distinct elements of a field define coprime monic linear polynomials `X - C r₁`
and `X - C r₂`. -/
private lemma isCoprime_X_sub_C_of_ne {k : Type*} [Field k] {r₁ r₂ : k} (hne : r₁ ≠ r₂) :
    IsCoprime (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₂) := by
  refine ⟨Polynomial.C ((r₂ - r₁)⁻¹), -Polynomial.C ((r₂ - r₁)⁻¹), ?_⟩
  have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  calc Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₁) +
        -Polynomial.C (r₂ - r₁)⁻¹ * (Polynomial.X - Polynomial.C r₂)
      = Polynomial.C (r₂ - r₁)⁻¹ * Polynomial.C (r₂ - r₁) := by
        rw [map_sub]; ring
    _ = Polynomial.C ((r₂ - r₁)⁻¹ * (r₂ - r₁)) := (map_mul Polynomial.C _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

/-- Helper: monic linear factorization `X - C μ` extracts the unique root `μ` via `-coeff 0`. -/
private lemma eq_X_sub_C_of_monic_natDegree_one {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (hdeg : f.natDegree = 1) :
    f = Polynomial.X - Polynomial.C (-f.coeff 0) := by
  have hlead : f.coeff 1 = 1 := by
    rw [← hdeg]
    exact hf.leadingCoeff
  ext n
  match n with
  | 0 => simp
  | 1 => simp [hlead]
  | n + 2 =>
    have hgt : f.natDegree < n + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp [Polynomial.coeff_X]

/-- **Henselian Eigenvalue Lifting for `2`-Dimensional Cayley--Hamilton Elements**
(Bellaïche--Chenevier Lemma 1.3.2): over a Henselian local ring `(R, 𝔪)`, if an element `a₀` of an
`R`-algebra `A` under `IsDimTwoCayleyHamilton T detMap` has residue trace `r₁ + r₂` and residue
determinant `r₁ * r₂` with `r₁ ≠ r₂` in `ResidueField R`, then there exist UNIQUE `μ₁, μ₂ ∈ R`
lifting `r₁, r₂` such that `T(a₀) = μ₁ + μ₂`, `detMap(a₀) = μ₁ * μ₂`, and `IsUnit (μ₁ - μ₂)`. -/
theorem existsUnique_henselian_eigenvalues_of_dimTwo_separated {R A : Type*}
    [CommRing R] [HenselianLocalRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (_hCH : IsDimTwoCayleyHamilton T detMap)
    (a₀ : A) {r₁ r₂ : ResidueField R} (hne : r₁ ≠ r₂)
    (htr : residue R (T.trace a₀) = r₁ + r₂)
    (hdet : residue R (detMap a₀) = r₁ * r₂) :
    ∃! μ : R × R,
      residue R μ.1 = r₁ ∧ residue R μ.2 = r₂ ∧
        T.trace a₀ = μ.1 + μ.2 ∧ detMap a₀ = μ.1 * μ.2 ∧ IsUnit (μ.1 - μ.2) := by
  let p : R[X] := Polynomial.X ^ 2 - Polynomial.C (T.trace a₀) * Polynomial.X +
    Polynomial.C (detMap a₀)
  have hp_monic : p.Monic := by
    have hdeg1 : (Polynomial.C (T.trace a₀) * Polynomial.X).natDegree < 2 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
      simp [Polynomial.natDegree_C, Polynomial.natDegree_X]
    have hlt2 : (Polynomial.C (T.trace a₀) * Polynomial.X).degree < (2 : WithBot ℕ) :=
      Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg1)
    have hsub : (Polynomial.X ^ 2 - Polynomial.C (T.trace a₀) * Polynomial.X).Monic :=
      (Polynomial.monic_X_pow 2).sub_of_left (by rw [Polynomial.degree_X_pow]; exact hlt2)
    exact hsub.add_of_left (by
      have hdeg_sub :
          (Polynomial.X ^ 2 - Polynomial.C (T.trace a₀) * Polynomial.X).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · exact Polynomial.degree_X_pow 2
        · rw [Polynomial.degree_X_pow]; exact hlt2
      rw [hdeg_sub]
      exact (Polynomial.degree_C_le).trans_lt (by norm_num))
  let g₀ : (ResidueField R)[X] := Polynomial.X - Polynomial.C r₁
  let h₀ : (ResidueField R)[X] := Polynomial.X - Polynomial.C r₂
  have hg₀ : g₀.Monic := Polynomial.monic_X_sub_C r₁
  have hh₀ : h₀.Monic := Polynomial.monic_X_sub_C r₂
  have hcop : IsCoprime g₀ h₀ := isCoprime_X_sub_C_of_ne hne
  have hp_map : p.map (Ideal.Quotient.mk (maximalIdeal R)) = g₀ * h₀ := by
    change p.map (residue R) = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
    simp only [p, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, htr, hdet, map_add, map_mul]
    ring
  obtain ⟨⟨g, h⟩, ⟨hg_monic, hh_monic, hgh, hg_map, hh_map⟩, huniq⟩ :=
    Ideal.existsUnique_monic_mul_eq (maximalIdeal R) hp_monic hg₀ hh₀ hcop hp_map
  have hg_deg : g.natDegree = 1 := by
    rw [← hg_monic.natDegree_map (Ideal.Quotient.mk (maximalIdeal R)), hg_map]
    exact Polynomial.natDegree_X_sub_C r₁
  have hh_deg : h.natDegree = 1 := by
    rw [← hh_monic.natDegree_map (Ideal.Quotient.mk (maximalIdeal R)), hh_map]
    exact Polynomial.natDegree_X_sub_C r₂
  let μ₁ : R := -g.coeff 0
  let μ₂ : R := -h.coeff 0
  have hg_eq : g = Polynomial.X - Polynomial.C μ₁ :=
    eq_X_sub_C_of_monic_natDegree_one hg_monic hg_deg
  have hh_eq : h = Polynomial.X - Polynomial.C μ₂ :=
    eq_X_sub_C_of_monic_natDegree_one hh_monic hh_deg
  have hμ₁_res : residue R μ₁ = r₁ := by
    have hmap' : (Polynomial.X - Polynomial.C μ₁).map (residue R) = g₀ := by
      rw [← hg_eq]
      exact hg_map
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmap'
    have hc0 := congrArg (fun q : (ResidueField R)[X] ↦ q.coeff 0) hmap'
    simp only [g₀, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      zero_sub, neg_inj] at hc0
    exact hc0
  have hμ₂_res : residue R μ₂ = r₂ := by
    have hmap' : (Polynomial.X - Polynomial.C μ₂).map (residue R) = h₀ := by
      rw [← hh_eq]
      exact hh_map
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmap'
    have hc0 := congrArg (fun q : (ResidueField R)[X] ↦ q.coeff 0) hmap'
    simp only [h₀, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      zero_sub, neg_inj] at hc0
    exact hc0
  have hmul_expand : g * h = Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X +
      Polynomial.C (μ₁ * μ₂) := by
    rw [hg_eq, hh_eq, map_add, map_mul]
    ring
  have htr_eq : T.trace a₀ = μ₁ + μ₂ := by
    have hc1 := congrArg (fun q : R[X] ↦ q.coeff 1) (hmul_expand.symm.trans hgh)
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc1
    have h1 : -(μ₁ + μ₂) = -T.trace a₀ := by
      calc -(μ₁ + μ₂) = -μ₂ + -μ₁ := by ring
        _ = -T.trace a₀ := by simpa using hc1
    exact (neg_inj.mp h1).symm
  have hdet_eq : detMap a₀ = μ₁ * μ₂ := by
    have hc0 := congrArg (fun q : R[X] ↦ q.coeff 0) (hmul_expand.symm.trans hgh)
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc0
    simpa using hc0.symm
  have hunit : IsUnit (μ₁ - μ₂) := by
    apply isUnit_of_map_unit (residue R) (μ₁ - μ₂)
    rw [map_sub, hμ₁_res, hμ₂_res]
    exact Ne.isUnit (sub_ne_zero.mpr hne)
  refine ⟨(μ₁, μ₂), ⟨hμ₁_res, hμ₂_res, htr_eq, hdet_eq, hunit⟩, ?_⟩
  rintro ⟨ν₁, ν₂⟩ ⟨hν₁, hν₂, htr', hdet', _⟩
  have hpair_eq : (Polynomial.X - Polynomial.C ν₁, Polynomial.X - Polynomial.C ν₂) = (g, h) := by
    refine huniq (Polynomial.X - Polynomial.C ν₁, Polynomial.X - Polynomial.C ν₂)
      ⟨Polynomial.monic_X_sub_C ν₁, Polynomial.monic_X_sub_C ν₂, ?_, ?_, ?_⟩
    · simp only [p, htr', hdet', map_add, map_mul]
      ring
    · change (Polynomial.X - Polynomial.C ν₁).map (residue R) = Polynomial.X - Polynomial.C r₁
      simp [hν₁]
    · change (Polynomial.X - Polynomial.C ν₂).map (residue R) = Polynomial.X - Polynomial.C r₂
      simp [hν₂]
  have h1 : Polynomial.X - Polynomial.C ν₁ = Polynomial.X - Polynomial.C μ₁ :=
    (congrArg Prod.fst hpair_eq).trans hg_eq
  have h2 : Polynomial.X - Polynomial.C ν₂ = Polynomial.X - Polynomial.C μ₂ :=
    (congrArg Prod.snd hpair_eq).trans hh_eq
  refine Prod.ext ?_ ?_
  · have hc0 := congrArg (fun q : R[X] ↦ q.coeff 0) h1
    simpa using hc0
  · have hc0 := congrArg (fun q : R[X] ↦ q.coeff 0) h2
    simpa using hc0

/-- **Henselian Complete Orthogonal Idempotent Splitting for Eisenstein 2-Dim Pseudodeformations**
(Bellaïche--Chenevier Lemma 1.3.2): over a Henselian local ring `(R, 𝔪)` of odd residue
characteristic (`IsUnit (residue R 2)`), if `(T, detMap)` is a `2`-dimensional Cayley--Hamilton
pseudorepresentation on `MonoidAlgebra R G` which is Eisenstein-reducible modulo `I ≤ 𝔪` with
characters `χ : Fin 2 → (G →* (R ⧸ I)ˣ)` whose mod-`𝔪` reductions are distinct, then there exist:
* a separating group element `g₀ : G`,
* lifted eigenvalues `μ₁, μ₂ ∈ R` with `T(g₀) = μ₁ + μ₂`, `detMap(g₀) = μ₁ * μ₂`,
  `IsUnit (μ₁ - μ₂)`, `mk I μ₁ = χ 0 g₀`, and `mk I μ₂ = χ 1 g₀`, and
* complete nonzero orthogonal trace-`1` idempotents `e₁, e₂ ∈ T.KerQuotient`
  (`e₁ = cayleyHamiltonProjLeft`, `e₂ = cayleyHamiltonProjRight`). -/
theorem exists_henselian_orthogonal_idempotents_of_eisenstein_dimTwo {R G : Type*}
    [CommRing R] [HenselianLocalRing R] [Monoid G]
    {T : Pseudorep R (MonoidAlgebra R G)} {detMap : MonoidAlgebra R G → R}
    (hCH : IsDimTwoCayleyHamilton T detMap)
    {I : Ideal R} (hI : I ≤ maximalIdeal R) (h2 : IsUnit (residue R 2))
    {χ : Fin 2 → (G →* (R ⧸ I)ˣ)} (hred : IsEisensteinReducibleMod T I χ)
    (hMF : IsResiduallyMultiplicityFree
      (fun i ↦ (Units.map (Ideal.Quotient.factor hI).toMonoidHom).comp (χ i))) :
    ∃ (g₀ : G) (μ₁ μ₂ : R) (u : Rˣ),
      (u : R) = μ₁ - μ₂ ∧
      T.trace (MonoidAlgebra.single g₀ 1) = μ₁ + μ₂ ∧
      detMap (MonoidAlgebra.single g₀ 1) = μ₁ * μ₂ ∧
      Ideal.Quotient.mk I μ₁ = ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) ∧
      Ideal.Quotient.mk I μ₂ = ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I) ∧
      let e₁ := cayleyHamiltonProjLeft T (MonoidAlgebra.single g₀ 1) μ₂ u
      let e₂ := cayleyHamiltonProjRight T (MonoidAlgebra.single g₀ 1) μ₁ u
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
        e₁ + e₂ = 1 ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧
        T.quotientPseudorep.trace e₁ = 1 ∧ T.quotientPseudorep.trace e₂ = 1 ∧
        e₁ ≠ 0 ∧ e₂ ≠ 0 := by
  have h2I : IsUnit (Ideal.Quotient.mk I 2) := by
    have h2R : IsUnit (2 : R) := isUnit_of_map_unit (residue R) (2 : R) h2
    exact h2R.map (Ideal.Quotient.mk I)
  have hsep := (isResiduallyMultiplicityFree_iff_exists_sep _).mp hMF 0 1 (by decide)
  obtain ⟨g₀, hg₀⟩ := hsep
  have hcongI := isEisensteinReducibleMod_two_det_congruence hCH h2I hred g₀
  let q : (R ⧸ I) →+* ResidueField R := Ideal.Quotient.factor hI
  let r₁ : ResidueField R := q ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I)
  let r₂ : ResidueField R := q ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)
  have hne : r₁ ≠ r₂ := hg₀
  have htr_res : residue R (T.trace (MonoidAlgebra.single g₀ 1)) = r₁ + r₂ := by
    have hq : residue R (T.trace (MonoidAlgebra.single g₀ 1)) =
        q (Ideal.Quotient.mk I (T.trace (MonoidAlgebra.single g₀ 1))) := rfl
    rw [hq, hcongI.1, map_add]
  have hdet_res : residue R (detMap (MonoidAlgebra.single g₀ 1)) = r₁ * r₂ := by
    have hq : residue R (detMap (MonoidAlgebra.single g₀ 1)) =
        q (Ideal.Quotient.mk I (detMap (MonoidAlgebra.single g₀ 1))) := rfl
    rw [hq, hcongI.2, map_mul]
  obtain ⟨⟨μ₁, μ₂⟩, ⟨hμ₁_res, _, htr_eq, hdet_eq, hunit⟩, _⟩ :=
    existsUnique_henselian_eigenvalues_of_dimTwo_separated hCH (MonoidAlgebra.single g₀ 1)
      hne htr_res hdet_res
  obtain ⟨u, hu⟩ := hunit
  have hμ₁_I : Ideal.Quotient.mk I μ₁ = ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by
    let a : R ⧸ I := Ideal.Quotient.mk I μ₁
    let b : R ⧸ I := Ideal.Quotient.mk I μ₂
    let c : R ⧸ I := ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I)
    let d : R ⧸ I := ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I)
    have hab : a + b = c + d := by
      change Ideal.Quotient.mk I μ₁ + Ideal.Quotient.mk I μ₂ = c + d
      rw [← map_add, ← htr_eq, hcongI.1]
    have hmul : a * b = c * d := by
      change Ideal.Quotient.mk I μ₁ * Ideal.Quotient.mk I μ₂ = c * d
      rw [← map_mul, ← hdet_eq, hcongI.2]
    have hquad : (a - c) * (a - d) = 0 := by
      calc (a - c) * (a - d) = a * a - (c + d) * a + c * d := by ring
        _ = a * a - (a + b) * a + a * b := by rw [hab, hmul]
        _ = 0 := by ring
    have had_unit : IsUnit (a - d) := by
      obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective d
      have hres_eq : residue R (μ₁ - d') = r₁ - r₂ := by
        have hq1 : residue R (μ₁ - d') = q (Ideal.Quotient.mk I (μ₁ - d')) := rfl
        rw [hq1, map_sub, hd', map_sub]
        change residue R μ₁ - r₂ = r₁ - r₂
        rw [hμ₁_res]
      have huR : IsUnit (μ₁ - d') :=
        isUnit_of_map_unit (residue R) (μ₁ - d')
          (by rw [hres_eq]; exact Ne.isUnit (sub_ne_zero.mpr hne))
      have hmk : Ideal.Quotient.mk I (μ₁ - d') = a - d := by
        rw [map_sub, hd']
      rw [← hmk]
      exact huR.map (Ideal.Quotient.mk I)
    exact sub_eq_zero.mp (had_unit.mul_left_eq_zero.mp hquad)
  have hμ₂_I : Ideal.Quotient.mk I μ₂ = ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by
    have hsum : Ideal.Quotient.mk I μ₁ + Ideal.Quotient.mk I μ₂ =
        ((χ 0 g₀ : (R ⧸ I)ˣ) : R ⧸ I) + ((χ 1 g₀ : (R ⧸ I)ˣ) : R ⧸ I) := by
      rw [← map_add, ← htr_eq, hcongI.1]
    rw [hμ₁_I] at hsum
    exact add_left_cancel hsum
  have hidem := hCH.complete_orthogonal_idempotents (MonoidAlgebra.single g₀ 1)
    htr_eq hdet_eq u hu
  dsimp only at hidem
  rcases hidem with ⟨he₁, he₂, hsum, hm₁₂, hm₂₁, htr₁, htr₂⟩
  refine ⟨g₀, μ₁, μ₂, u, hu, htr_eq, hdet_eq, hμ₁_I, hμ₂_I,
    he₁, he₂, hsum, hm₁₂, hm₂₁, htr₁, htr₂, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at htr₁
    exact zero_ne_one htr₁
  · intro hz
    rw [hz, map_zero] at htr₂
    exact zero_ne_one htr₂

/-- Helper: coprimality of `X - C r₀` with a product `∏ i, (X - C (rv i))` over a field when
`r₀ ≠ rv i` for all `i`. -/
private lemma isCoprime_X_sub_C_prod_of_forall_ne {k : Type*} [Field k] {n : ℕ}
    (r₀ : k) (rv : Fin n → k) (hne : ∀ i : Fin n, r₀ ≠ rv i) :
    IsCoprime (Polynomial.X - Polynomial.C r₀)
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (rv i))) :=
  IsCoprime.prod_right fun i _ ↦ isCoprime_X_sub_C_of_ne (hne i)

/-- **General Rank-`a` Henselian Root Factorization**: over a Henselian local ring `(R, 𝔪)`, any
monic polynomial `p : R[X]` whose residue reduction splits into pairwise distinct linear factors
`∏ i : Fin a, (X - C (rv i))` lifts to pairwise unit-separated roots `μ : Fin a → R` with
`p = ∏ i : Fin a, (X - C (μ i))`, `residue R (μ i) = rv i`, and `∀ i ≠ j, IsUnit (μ i - μ j)`. -/
theorem exists_henselian_roots_of_monic_distinct_residue {R : Type*}
    [CommRing R] [HenselianLocalRing R] :
    ∀ {a : ℕ} (p : R[X]), p.Monic →
      ∀ (rv : Fin a → ResidueField R), Function.Injective rv →
        p.map (residue R) = ∏ i : Fin a, (Polynomial.X - Polynomial.C (rv i)) →
        ∃ μ : Fin a → R,
          p = ∏ i : Fin a, (Polynomial.X - Polynomial.C (μ i)) ∧
            (∀ i : Fin a, residue R (μ i) = rv i) ∧
            ∀ i j : Fin a, i ≠ j → IsUnit (μ i - μ j)
  | 0, p, hp, rv, _, hmap => by
    have hdeg : p.natDegree = 0 := by
      rw [← hp.natDegree_map (residue R), hmap]
      simp
    refine ⟨Fin.elim0, ?_, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Polynomial.eq_one_of_monic_natDegree_zero hp hdeg
  | n + 1, p, hp, rv, hinj, hmap => by
    let g₀ : (ResidueField R)[X] := Polynomial.X - Polynomial.C (rv 0)
    let h₀ : (ResidueField R)[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (rv i.succ))
    have hg₀ : g₀.Monic := Polynomial.monic_X_sub_C _
    have hh₀ : h₀.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    have hcop : IsCoprime g₀ h₀ :=
      isCoprime_X_sub_C_prod_of_forall_ne (rv 0) (fun i : Fin n ↦ rv i.succ)
        fun i heq ↦ Fin.succ_ne_zero i (hinj heq).symm
    have hp_fac : p.map (Ideal.Quotient.mk (maximalIdeal R)) = g₀ * h₀ := by
      change p.map (residue R) = g₀ * h₀
      rw [hmap, Fin.prod_univ_succ]
    obtain ⟨g, h, hg_monic, hh_monic, hgh, _, hg_map, hh_map⟩ :=
      Ideal.exists_monic_mul_eq (maximalIdeal R) hp hg₀ hh₀ hcop hp_fac
    have hg_deg : g.natDegree = 1 := by
      rw [← hg_monic.natDegree_map (Ideal.Quotient.mk (maximalIdeal R)), hg_map]
      exact Polynomial.natDegree_X_sub_C _
    let μ₀ : R := -g.coeff 0
    have hg_eq : g = Polynomial.X - Polynomial.C μ₀ :=
      eq_X_sub_C_of_monic_natDegree_one hg_monic hg_deg
    have hμ₀_res : residue R μ₀ = rv 0 := by
      have hmap' : (Polynomial.X - Polynomial.C μ₀).map (residue R) = g₀ := by
        rw [← hg_eq]
        exact hg_map
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hmap'
      have hc0 := congrArg (fun q : (ResidueField R)[X] ↦ q.coeff 0) hmap'
      simp only [g₀, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
        zero_sub, neg_inj] at hc0
      exact hc0
    obtain ⟨μtail, hh_prod, hμtail_res, _⟩ :=
      exists_henselian_roots_of_monic_distinct_residue h hh_monic (fun i : Fin n ↦ rv i.succ)
        (fun i j hij ↦ Fin.succ_injective n (hinj hij)) hh_map
    let μ : Fin (n + 1) → R := Fin.cons μ₀ μtail
    have hres : ∀ i : Fin (n + 1), residue R (μ i) = rv i :=
      Fin.cases hμ₀_res hμtail_res
    refine ⟨μ, ?_, hres, fun i j hij ↦ ?_⟩
    · rw [← hgh, hg_eq, hh_prod, Fin.prod_univ_succ]
      rfl
    · apply isUnit_of_map_unit (residue R) (μ i - μ j)
      rw [map_sub, hres i, hres j]
      exact Ne.isUnit (sub_ne_zero.mpr (fun heq ↦ hij (hinj heq)))

end HenselianLifting

/-! ### Section 4: Canonical Peirce GMA Realization of `R[G] / ker(T)` -/

section PeirceGmaRealization

/-- The `(i, j)`-th Peirce corner submodule `{x ∈ T.KerQuotient | e i * x * e j = x}` for a
2-tuple of complete orthogonal idempotents `e : Fin 2 → T.KerQuotient`. -/
@[expose]
def peirceCorner {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (T : Pseudorep R A) (e : Fin 2 → T.KerQuotient) (i j : Fin 2) :
    Submodule R T.KerQuotient where
  carrier := {x : T.KerQuotient | e i * x * e j = x}
  add_mem' {x y} hx hy := by
    change e i * (x + y) * e j = x + y
    rw [mul_add, add_mul, hx, hy]
  zero_mem' := by
    change e i * 0 * e j = 0
    simp
  smul_mem' c {x} hx := by
    change e i * (c • x) * e j = c • x
    rw [mul_smul_comm, smul_mul_assoc, hx]

/-- **Canonical Peirce Generalized Matrix Algebra on `T.KerQuotient`**
(Bellaïche--Chenevier Theorem 1.4.4(i)): given a `2`-dimensional Cayley--Hamilton
pseudorepresentation `(T, detMap)` and complete orthogonal trace-`1` idempotents
`e : Fin 2 → T.KerQuotient`, the Peirce corners `peirceCorner T e i j` form a canonical
`GenMatrixAlgebra R 2 (fun i j ↦ peirceCorner T e i j)` in all characteristics. -/
@[expose]
def peirceGma {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {T : Pseudorep R A} {detMap : A → R} (hCH : IsDimTwoCayleyHamilton T detMap)
    (e : Fin 2 → T.KerQuotient)
    (hidem : ∀ i : Fin 2, IsIdempotentElem (e i))
    (htr : ∀ i : Fin 2, T.quotientPseudorep.trace (e i) = 1) :
    GenMatrixAlgebra R 2 (fun i j ↦ peirceCorner T e i j) :=
  have hmul_diag : ∀ (i : Fin 2) (x y : T.KerQuotient),
      T.quotientPseudorep.trace ((e i * x * e i) * (e i * y * e i)) =
        T.quotientPseudorep.trace (e i * x * e i) *
          T.quotientPseudorep.trace (e i * y * e i) := fun i x y ↦ by
    obtain ⟨a, ha⟩ := T.kerQuotientMk_surjective (e i)
    obtain ⟨b, hb⟩ := T.kerQuotientMk_surjective x
    obtain ⟨c, hc⟩ := T.kerQuotientMk_surjective y
    have hdet_a : detMap a = 0 := by
      have hch := hCH.kerQuotientMk_cayleyHamilton_eq_zero a
      dsimp only at hch
      rw [ha, (hidem i).eq, htr i, map_one, one_mul, sub_self, zero_add] at hch
      have hmul : algebraMap R T.KerQuotient (detMap a) * e i = 0 := by
        rw [hch, zero_mul]
      have htr0 := congrArg T.quotientPseudorep.trace hmul
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, htr i, smul_eq_mul,
        mul_one, map_zero] at htr0
      exact htr0
    have hdet_ab : detMap (a * b * a) = 0 := by
      rw [hCH.detMap_mul, hCH.detMap_mul, hdet_a, zero_mul, zero_mul]
    have hdet_ac : detMap (a * c * a) = 0 := by
      rw [hCH.detMap_mul, hCH.detMap_mul, hdet_a, zero_mul, zero_mul]
    have hdet_sum : detMap (a * b * a + a * c * a) = 0 := by
      have hfac : a * b * a + a * c * a = a * (b + c) * a := by
        rw [mul_add, add_mul]
      rw [hfac, hCH.detMap_mul, hCH.detMap_mul, hdet_a, zero_mul, zero_mul]
    have hpol := hCH.detMap_add_sub (a * b * a) (a * c * a)
    rw [hdet_sum, hdet_ab, hdet_ac, sub_zero, sub_zero, Pseudorep.bilinearDet2_apply] at hpol
    have heq : T.trace (a * b * a) * T.trace (a * c * a) =
        T.trace ((a * b * a) * (a * c * a)) := sub_eq_zero.mp hpol.symm
    rw [← ha, ← hb, ← hc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      T.quotientPseudorep_trace_mk, T.quotientPseudorep_trace_mk, T.quotientPseudorep_trace_mk]
    exact heq.symm
  { mulMap := fun i j k ↦
      { toFun := fun x ↦
          { toFun := fun y ↦
              ⟨x.1 * y.1, by
                change e i * (x.1 * y.1) * e k = x.1 * y.1
                have hxl : e i * x.1 = x.1 := by
                  have hx := x.2
                  change e i * x.1 * e j = x.1 at hx
                  calc e i * x.1 = e i * (e i * x.1 * e j) := by rw [hx]
                    _ = (e i * e i) * x.1 * e j := by simp only [mul_assoc]
                    _ = e i * x.1 * e j := by rw [(hidem i).eq]
                    _ = x.1 := hx
                have hyr : y.1 * e k = y.1 := by
                  have hy := y.2
                  change e j * y.1 * e k = y.1 at hy
                  calc y.1 * e k = (e j * y.1 * e k) * e k := by rw [hy]
                    _ = e j * y.1 * (e k * e k) := by simp only [mul_assoc]
                    _ = e j * y.1 * e k := by rw [(hidem k).eq]
                    _ = y.1 := hy
                calc e i * (x.1 * y.1) * e k = (e i * x.1) * (y.1 * e k) := by
                      simp only [mul_assoc]
                  _ = x.1 * y.1 := by rw [hxl, hyr]⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add x.1 y₁.1 y₂.1)
            map_smul' := fun c y ↦ Subtype.ext (mul_smul_comm c x.1 y.1) }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (add_mul x₁.1 x₂.1 y.1)
        map_smul' := fun c x ↦ LinearMap.ext fun y ↦ Subtype.ext (smul_mul_assoc c x.1 y.1) }
    diagEquiv := fun i ↦
      { toFun := fun x ↦ T.quotientPseudorep.trace x.1
        map_add' := fun x y ↦ map_add T.quotientPseudorep.trace x.1 y.1
        map_smul' := fun c x ↦ map_smul T.quotientPseudorep.trace c x.1
        invFun := fun c ↦ ⟨c • e i, by
          change e i * (c • e i) * e i = c • e i
          rw [mul_smul_comm, smul_mul_assoc, (hidem i).eq, (hidem i).eq]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hx : e i * x.1 * e i = x.1 := x.2
          apply sub_eq_zero.mp
          apply T.quotientPseudorep_faithful
          intro z
          rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul]
          have h1 : T.quotientPseudorep.trace (e i * z) =
              T.quotientPseudorep.trace (e i * z * e i) := by
            calc T.quotientPseudorep.trace (e i * z)
                = T.quotientPseudorep.trace ((e i * e i) * z) := by rw [(hidem i).eq]
              _ = T.quotientPseudorep.trace (e i * (e i * z)) := by rw [mul_assoc]
              _ = T.quotientPseudorep.trace ((e i * z) * e i) :=
                  T.quotientPseudorep.trace_mul_comm _ _
          have h2 : T.quotientPseudorep.trace (x.1 * z) =
              T.quotientPseudorep.trace ((e i * x.1 * e i) * (e i * z * e i)) := by
            calc T.quotientPseudorep.trace (x.1 * z)
                = T.quotientPseudorep.trace ((e i * x.1 * e i) * z) := by rw [hx]
              _ = T.quotientPseudorep.trace ((e i * x.1 * (e i * e i)) * z) := by
                  rw [(hidem i).eq]
              _ = T.quotientPseudorep.trace ((e i * x.1 * e i) * (e i * z)) := by
                  simp only [mul_assoc]
              _ = T.quotientPseudorep.trace (e i * (e i * x.1 * e i * (e i * z))) := by
                  simp only [← mul_assoc, (hidem i).eq]
              _ = T.quotientPseudorep.trace ((e i * x.1 * e i * (e i * z)) * e i) :=
                  T.quotientPseudorep.trace_mul_comm _ _
              _ = T.quotientPseudorep.trace ((e i * x.1 * e i) * (e i * z * e i)) := by
                  simp only [mul_assoc]
          rw [h1, h2, hmul_diag i x.1 z, hx, sub_self]
        right_inv := fun c ↦ by
          change T.quotientPseudorep.trace (c • e i) = c
          rw [map_smul, htr i, smul_eq_mul, mul_one] }
    mul_diag_left := fun i j c x ↦ Subtype.ext <| by
      change (c • e i) * x.1 = c • x.1
      have hx := x.2
      change e i * x.1 * e j = x.1 at hx
      have hxl : e i * x.1 = x.1 := by
        calc e i * x.1 = e i * (e i * x.1 * e j) := by rw [hx]
          _ = (e i * e i) * x.1 * e j := by simp only [mul_assoc]
          _ = e i * x.1 * e j := by rw [(hidem i).eq]
          _ = x.1 := hx
      rw [smul_mul_assoc, hxl]
    mul_diag_right := fun i j x c ↦ Subtype.ext <| by
      change x.1 * (c • e j) = c • x.1
      have hx := x.2
      change e i * x.1 * e j = x.1 at hx
      have hxr : x.1 * e j = x.1 := by
        calc x.1 * e j = (e i * x.1 * e j) * e j := by rw [hx]
          _ = e i * x.1 * (e j * e j) := by simp only [mul_assoc]
          _ = e i * x.1 * e j := by rw [(hidem j).eq]
          _ = x.1 := hx
      rw [mul_smul_comm, hxr]
    diagEquiv_mul := fun i a b ↦ by
      change T.quotientPseudorep.trace (a.1 * b.1) =
        T.quotientPseudorep.trace a.1 * T.quotientPseudorep.trace b.1
      have ha : e i * a.1 * e i = a.1 := a.2
      have hb : e i * b.1 * e i = b.1 := b.2
      have hmul := hmul_diag i a.1 b.1
      rwa [ha, hb] at hmul
    mulMap_assoc := fun _ _ _ _ a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1)
    trace_symm := fun _ _ a b ↦ T.quotientPseudorep.trace_mul_comm a.1 b.1 }

/-- Canonical group representation `GmaRepHom (peirceGma ...) G` induced by `MonoidAlgebra.single`
into the Peirce GMA of `T.KerQuotient`. -/
@[expose]
def peirceGmaRep {R G : Type*} [CommRing R] [Group G]
    {T : Pseudorep R (MonoidAlgebra R G)} {detMap : MonoidAlgebra R G → R}
    (hCH : IsDimTwoCayleyHamilton T detMap)
    (e : Fin 2 → T.KerQuotient)
    (hidem : ∀ i : Fin 2, IsIdempotentElem (e i))
    (hsum : e 0 + e 1 = 1)
    (horth : ∀ i j : Fin 2, i ≠ j → e i * e j = 0)
    (htr : ∀ i : Fin 2, T.quotientPseudorep.trace (e i) = 1) :
    GmaRepHom (peirceGma hCH e hidem htr) G where
  rho g :=
    ⟨fun i j ↦ ⟨e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e j, by
      change e i * (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e j) * e j = _
      calc e i * (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e j) * e j
          = (e i * e i) * T.kerQuotientMk (MonoidAlgebra.single g 1) * (e j * e j) := by
            simp only [mul_assoc]
        _ = e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e j := by
            rw [(hidem i).eq, (hidem j).eq]⟩⟩
  rho_one := by
    ext i j
    have h1 : T.kerQuotientMk (MonoidAlgebra.single (1 : G) 1) = 1 := map_one T.kerQuotientMk
    change e i * T.kerQuotientMk (MonoidAlgebra.single (1 : G) 1) * e j = _
    rw [h1, mul_one]
    by_cases hij : i = j
    · subst hij
      have hone : (gmaOne (peirceGma hCH e hidem htr)).entry i i =
          (peirceGma hCH e hidem htr).diagUnit i := by
        change (if h : i = i then h ▸ (peirceGma hCH e hidem htr).diagUnit i else 0) = _
        simp only [↓reduceDIte]
      rw [hone]
      change e i * e i = (1 : R) • e i
      rw [(hidem i).eq, one_smul]
    · rw [horth i j hij]
      change (0 : T.KerQuotient) =
        (if h : i = j then h ▸ (peirceGma hCH e hidem htr).diagUnit i else 0 :
          peirceCorner T e i j).1
      simp only [hij, ↓reduceDIte]
      rfl
  rho_mul g h := by
    ext i k
    have hgh : T.kerQuotientMk (MonoidAlgebra.single (g * h) 1) =
        T.kerQuotientMk (MonoidAlgebra.single g 1) *
          T.kerQuotientMk (MonoidAlgebra.single h 1) := by
      rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
    change e i * T.kerQuotientMk (MonoidAlgebra.single (g * h) 1) * e k =
      ((∑ j : Fin 2, (peirceGma hCH e hidem htr).mulMap i j k
        ⟨e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e j, _⟩
        ⟨e j * T.kerQuotientMk (MonoidAlgebra.single h 1) * e k, _⟩ : peirceCorner T e i k) :
        T.KerQuotient)
    rw [Fin.sum_univ_two, Submodule.coe_add]
    change e i * T.kerQuotientMk (MonoidAlgebra.single (g * h) 1) * e k =
      (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e 0) *
          (e 0 * T.kerQuotientMk (MonoidAlgebra.single h 1) * e k) +
        (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e 1) *
          (e 1 * T.kerQuotientMk (MonoidAlgebra.single h 1) * e k)
    have h0 : (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e 0) *
        (e 0 * T.kerQuotientMk (MonoidAlgebra.single h 1) * e k) =
        e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e 0 *
          T.kerQuotientMk (MonoidAlgebra.single h 1) * e k := by
      calc _ = e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * (e 0 * e 0) *
              T.kerQuotientMk (MonoidAlgebra.single h 1) * e k := by simp only [mul_assoc]
        _ = _ := by rw [(hidem 0).eq]
    have h1 : (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e 1) *
        (e 1 * T.kerQuotientMk (MonoidAlgebra.single h 1) * e k) =
        e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e 1 *
          T.kerQuotientMk (MonoidAlgebra.single h 1) * e k := by
      calc _ = e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * (e 1 * e 1) *
              T.kerQuotientMk (MonoidAlgebra.single h 1) * e k := by simp only [mul_assoc]
        _ = _ := by rw [(hidem 1).eq]
    rw [h0, h1, hgh]
    calc e i * (T.kerQuotientMk (MonoidAlgebra.single g 1) *
            T.kerQuotientMk (MonoidAlgebra.single h 1)) * e k
        = e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * (e 0 + e 1) *
            T.kerQuotientMk (MonoidAlgebra.single h 1) * e k := by
          rw [hsum, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [mul_add, add_mul, add_mul]

/-- The GMA trace of `peirceGmaRep` recovers the pseudorepresentation trace `T(g)` identically
for all `g : G`. -/
theorem gmaTrace_peirceGmaRep {R G : Type*} [CommRing R] [Group G]
    {T : Pseudorep R (MonoidAlgebra R G)} {detMap : MonoidAlgebra R G → R}
    (hCH : IsDimTwoCayleyHamilton T detMap)
    (e : Fin 2 → T.KerQuotient)
    (hidem : ∀ i : Fin 2, IsIdempotentElem (e i))
    (hsum : e 0 + e 1 = 1)
    (horth : ∀ i j : Fin 2, i ≠ j → e i * e j = 0)
    (htr : ∀ i : Fin 2, T.quotientPseudorep.trace (e i) = 1) (g : G) :
    gmaTrace (peirceGma hCH e hidem htr) ((peirceGmaRep hCH e hidem hsum horth htr).rho g) =
      T.trace (MonoidAlgebra.single g 1) := by
  change (∑ i : Fin 2,
      T.quotientPseudorep.trace (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e i)) =
    T.trace (MonoidAlgebra.single g 1)
  rw [Fin.sum_univ_two]
  have hcyc : ∀ i : Fin 2,
      T.quotientPseudorep.trace (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e i) =
        T.quotientPseudorep.trace (e i * T.kerQuotientMk (MonoidAlgebra.single g 1)) := fun i ↦ by
    calc T.quotientPseudorep.trace (e i * T.kerQuotientMk (MonoidAlgebra.single g 1) * e i)
        = T.quotientPseudorep.trace (e i * (e i * T.kerQuotientMk (MonoidAlgebra.single g 1))) :=
          T.quotientPseudorep.trace_mul_comm _ _
      _ = T.quotientPseudorep.trace ((e i * e i) * T.kerQuotientMk (MonoidAlgebra.single g 1)) := by
          rw [mul_assoc]
      _ = T.quotientPseudorep.trace (e i * T.kerQuotientMk (MonoidAlgebra.single g 1)) := by
          rw [(hidem i).eq]
  rw [hcyc 0, hcyc 1, ← map_add, ← add_mul, hsum, one_mul, T.quotientPseudorep_trace_mk]

end PeirceGmaRealization

/-! ### Section 5: Explicit Non-Degenerate Witness -/

section NonDegenerateWitness

/-- Concrete non-vacuity witness over the local field `ZMod 5` (which is a `HenselianLocalRing`
with odd residue characteristic `5`): the reducible conjugate-self-dual 2-dimensional
pseudorepresentation `1 ⊕ modTwoSignCharMod5` on `Multiplicative (ZMod 2)` satisfies
`IsDimTwoCayleyHamilton`, `IsConjugateSelfDualPseudorep`, `IsEisensteinReducibleMod ⊥`, and
admits Henselian complete orthogonal trace-`1` idempotents realizing its canonical Peirce GMA. -/
private example :
    let G := Multiplicative (ZMod 2)
    let χ : Fin 2 → (G →* (ZMod 5)ˣ) := ![1, modTwoSignCharMod5]
    let T := (Pseudorep.ofAlgHom (unitCharAlgHom (χ 0))).addSum
      (Pseudorep.ofAlgHom (unitCharAlgHom (χ 1)))
    IsConjugateSelfDualPseudorep (MulEquiv.refl G) (1 : G →* (ZMod 5)ˣ) T ∧
      ∃ (g₀ : G) (μ₁ μ₂ : ZMod 5) (u : (ZMod 5)ˣ),
        (u : ZMod 5) = μ₁ - μ₂ ∧
        T.trace (MonoidAlgebra.single g₀ 1) = μ₁ + μ₂ ∧
        charProdDet (unitCharAlgHom (χ 0)) (unitCharAlgHom (χ 1))
          (MonoidAlgebra.single g₀ 1) = μ₁ * μ₂ := by
  intro G χ T
  have hTval : ∀ g : G, T.trace (MonoidAlgebra.single g 1) =
      ((χ 0 g : (ZMod 5)ˣ) : ZMod 5) + ((χ 1 g : (ZMod 5)ˣ) : ZMod 5) := fun g ↦ by
    change unitCharAlgHom (χ 0) (MonoidAlgebra.single g 1) +
        unitCharAlgHom (χ 1) (MonoidAlgebra.single g 1) = _
    rw [unitCharAlgHom_single_one, unitCharAlgHom_single_one]
  have hcsd : IsConjugateSelfDualPseudorep (MulEquiv.refl G) (1 : G →* (ZMod 5)ˣ) T := fun g ↦ by
    rw [MulEquiv.refl_apply, hTval g, hTval g⁻¹]
    change _ = (1 : ZMod 5) * _
    rw [one_mul]
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    fin_cases a <;> decide
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have hsep_val : ((χ 0 (Multiplicative.ofAdd 1) : (ZMod 5)ˣ) : ZMod 5) ≠
      ((χ 1 (Multiplicative.ofAdd 1) : (ZMod 5)ˣ) : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hCH := isDimTwoCayleyHamilton_addSum_ofAlgHom
    (unitCharAlgHom (χ 0)) (unitCharAlgHom (χ 1))
  have h2 : IsUnit (residue (ZMod 5) 2) := (Ne.isUnit h2ne).map (residue (ZMod 5))
  let χBot : Fin 2 → (G →* (ZMod 5 ⧸ (⊥ : Ideal (ZMod 5)))ˣ) :=
    fun i ↦ (Units.map (Ideal.Quotient.mk (⊥ : Ideal (ZMod 5))).toMonoidHom).comp (χ i)
  have hred : IsEisensteinReducibleMod T ⊥ χBot := by
    rw [isEisensteinReducibleMod_iff]
    refine ⟨rfl, fun g ↦ ?_⟩
    rw [Fin.sum_univ_two, hTval g]
    exact map_add (Ideal.Quotient.mk (⊥ : Ideal (ZMod 5))) _ _
  have hMF : IsResiduallyMultiplicityFree
      (fun i ↦ (Units.map (Ideal.Quotient.factor (bot_le : (⊥ : Ideal (ZMod 5)) ≤
        maximalIdeal (ZMod 5))).toMonoidHom).comp (χBot i)) := by
    rw [isResiduallyMultiplicityFree_iff_exists_sep]
    intro i j hij
    refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
    change residue (ZMod 5) ((χ i (Multiplicative.ofAdd 1) : (ZMod 5)ˣ) : ZMod 5) ≠
      residue (ZMod 5) ((χ j (Multiplicative.ofAdd 1) : (ZMod 5)ˣ) : ZMod 5)
    intro heq
    have hval := (residue (ZMod 5)).injective heq
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hsep_val hval
    · exact hsep_val hval.symm
    · exact hij rfl
  obtain ⟨g₀, μ₁, μ₂, u, hu, htr, hdet, _⟩ :=
    exists_henselian_orthogonal_idempotents_of_eisenstein_dimTwo hCH bot_le h2 hred hMF
  exact ⟨hcsd, g₀, μ₁, μ₂, u, hu, htr, hdet⟩

end NonDegenerateWitness

end PaperLib.ReduciblePseudodeform
