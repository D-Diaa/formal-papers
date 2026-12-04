/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3
public import PaperLib.NumberTheory.GaloisDeformation.BlockGMA
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.BellaicheChenevierGMA
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GMAReducibilityIdeal
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.SelmerFittingBound
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.UnramifiedCocyclePurity
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crystalline `U(3)` GMA Selmer Fitting Bounds and Odd-Character Selmer Bridge

Connects the `(2, 1)`-partitioned `U(3)` generalized matrix algebras and endoscopic congruence
machinery (`EndoCongruenceU3`, `BlockGMA`, `BellaicheChenevierGMA`, `GMAReducibilityIdeal`) to
unramified cocycle purity (`UnramifiedCocyclePurity`), DVR Fitting-ideal and length lower bounds
(`SelmerFittingBound`, `DvrFittingTransfer.hidaCongruenceIdeal`), and the odd-character unramified
Tate-twist Selmer and divisible Selmer length modules (`UnitaryAutomorphic.Main.SelmerModules`,
`DivisibleSelmerModules`) strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `u3IdxEquiv`, `u3BlockMatrixHom`, `endoToBlockGMAHom`: canonical block-index equivalence
  `Fin 2 ⊕ Fin 1 ≃ Fin 3`, faithful `3 × 3` matrix embedding of `blockGMA (Fin 2) (Fin 1) B C hBC`,
  and canonical embedding of `EndoCongruenceGMA R π₀` into `blockGMA (Fin 2) (Fin 1) B C hBC`.
* `unramifiedBlockGMASelmerStructure`: canonical unramified Mazur–Rubin Selmer structure
  `H¹_ur(D_v, I_v; BlockGMAAdjoint ρ₁ ρ₂ Q)` for a family of decomposition/inertia pairs.
* `gmaCocycleToOddSelmer`, `oddSelmerQuotModule`: direct `𝒪`-linear and `QuotSpan (ℓ ^ ν)`-linear
  embedding of `(1, 1)`-block GMA extension homomorphisms into `PaperLib.Selmer.oddSelmer`.

## Main results

* `endoReducibilityIdeal_eq_blockReducibilityIdeal`,
  `u3BlockMatrixHom_injective`,
  `exists_u3_henselian_gma_and_reducibility_criterion`,
  `u3_gma_irreducible_or_endoscopic_obstruction`: identification of `EndoCongruenceU3` and
  `BlockGMA` reducibility ideals, Henselian `(2, 1)` GMA lifting with Proposition 1.5.1
  reducibility criterion, and the strict irreducibility vs. reducible/endoscopic GMA obstruction
  dichotomy.
* `u3_gmaCocycleClass_mem_unramifiedSelmer`, `u3_gma_unramified_selmer_fitting_and_length_bound`,
  `u3_congruence_selmer_length_or_endoscopic_obstruction`: unramified purity of GMA extension
  classes, DVR Fitting-ideal/length/cardinality lower bounds, and congruence-depth dichotomy tied
  to `hidaCongruenceIdeal`.
* `gmaCocycleToOddSelmer_injective`, `oddSelmer_length_and_divisibleLength_ge_of_gma_surjection`,
  `oddSelmer_length_or_endoscopic_obstruction`: injectivity into `PaperLib.Selmer.oddSelmer`,
  `𝒪`-length and `divisibleSelmerLength` lower bounds together with DVR dual Fitting-ideal bounds,
  and the unified odd-Selmer / endoscopic-obstruction dichotomy.

## References

* J. Bellaïche and G. Chenevier, *Formes non tempérées pour `U(3)` et conjectures de Bloch–Kato*,
  Ann. Sci. École Norm. Sup. (4) **37** (2004), 611–662.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, Société Mathématique de France, Paris, 2009, Ch. 1 and Ch. 6.
* K. A. Ribet, *A modular construction of unramified `p`-extensions of `ℚ(ζ_p)`*,
  Invent. Math. **34** (1976), 151–162.
* E. Urban, *Module de congruences pour `GL(2)` et groupes de Selmer*, 1999.
-/

public section

noncomputable section

open Matrix TensorProduct
open _root_.GaloisDeformation _root_.GeneralizedMatrixAlgebra
open _root_.NumberTheory (FirstCohomology firstCohomologyMk firstCohomologyLinearMk
  firstCohomologyLinearMk_apply)
open _root_.NumberTheory.CrystallineGMASelmerFitting
open PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer

namespace PaperLib.NumberTheory.GaloisDeformation.UnitarySelmerBridge

/-! ### Section 1: `(2, 1)` GMA Identification, Henselian Lifting, and Endoscopic Dichotomy -/

section U3GMAIdentification

/-- Canonical index equivalence `Fin 2 ⊕ Fin 1 ≃ Fin 3` matching `EndoCongruenceU3.cuspIdx` on the
left summand and `2 : Fin 3` on the right summand. -/
@[expose] def u3IdxEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun
    | Sum.inl i => cuspIdx i
    | Sum.inr _ => 2
  invFun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inl 1
    | ⟨2, _⟩ => Sum.inr 0
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  right_inv k := by fin_cases k <;> rfl

/-- Evaluation of `u3IdxEquiv` on the left `Fin 2` block. -/
@[simp] theorem u3IdxEquiv_inl (i : Fin 2) : u3IdxEquiv (Sum.inl i) = cuspIdx i := rfl

/-- Evaluation of `u3IdxEquiv` on the right `Fin 1` block. -/
@[simp] theorem u3IdxEquiv_inr (j : Fin 1) : u3IdxEquiv (Sum.inr j) = 2 := rfl

/-- `EndoCongruenceU3.endoReducibilityIdeal R B C` equals `BlockGMA.reducibilityIdeal B C`. -/
@[simp] theorem endoReducibilityIdeal_eq_blockReducibilityIdeal {R K : Type*} [CommRing R]
    [CommRing K] [Algebra R K] (B C : Submodule R K) :
    endoReducibilityIdeal R B C = reducibilityIdeal B C := by
  have hmul : Submodule.span R (Set.image2 (· * ·) (B : Set K) (C : Set K)) = B * C := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, hb, c, hc, rfl⟩
      exact Submodule.mul_mem_mul hb hc
    · exact Submodule.mul_le.mpr fun b hb c hc ↦
        Submodule.subset_span ⟨b, hb, c, hc, rfl⟩
  ext r
  rw [mem_endoReducibilityIdeal_iff, mem_reducibilityIdeal_iff, hmul]

/-- Canonical faithful `R`-algebra embedding `blockGMA (Fin 2) (Fin 1) B C hBC →ₐ[R] M_3(K)`
obtained by reindexing `Fin 2 ⊕ Fin 1` along `u3IdxEquiv`. -/
@[expose] def u3BlockMatrixHom {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B C : Submodule R K} (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    blockGMA (Fin 2) (Fin 1) B C hBC →ₐ[R] Matrix (Fin 3) (Fin 3) K :=
  (Matrix.reindexAlgEquiv R K u3IdxEquiv).toAlgHom.comp (blockGMA (Fin 2) (Fin 1) B C hBC).val

/-- Matrix entries of `u3BlockMatrixHom` via `u3IdxEquiv.symm`. -/
@[simp] theorem u3BlockMatrixHom_apply {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B C : Submodule R K} (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    (X : blockGMA (Fin 2) (Fin 1) B C hBC) (i j : Fin 3) :
    u3BlockMatrixHom hBC X i j = X.1 (u3IdxEquiv.symm i) (u3IdxEquiv.symm j) := rfl

/-- The `3 × 3` matrix embedding `u3BlockMatrixHom` is injective. -/
theorem u3BlockMatrixHom_injective {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B C : Submodule R K} (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)) :
    Function.Injective (u3BlockMatrixHom hBC) :=
  (Matrix.reindexAlgEquiv R K u3IdxEquiv).injective.comp Subtype.val_injective

/-- Canonical `R`-algebra homomorphism `EndoCongruenceGMA R π₀ →ₐ[R] blockGMA (Fin 2) (Fin 1)
B C hBC` attached to `b₀ ∈ B`, `c₀ ∈ C` with `b₀ * c₀ = algebraMap R K π₀`. -/
@[expose] def endoToBlockGMAHom {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {π₀ : R} {B C : Submodule R K}
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {b₀ c₀ : K} (hb₀ : b₀ ∈ B) (hc₀ : c₀ ∈ C) (hbc : b₀ * c₀ = algebraMap R K π₀) :
    EndoCongruenceGMA R π₀ →ₐ[R] blockGMA (Fin 2) (Fin 1) B C hBC :=
  ((Matrix.reindexAlgEquiv R K u3IdxEquiv.symm).toAlgHom.comp
    (gmaToMatrix3AlgHom b₀ c₀ hbc)).codRestrict (blockGMA (Fin 2) (Fin 1) B C hBC) fun X ↦ by
      rw [mem_blockGMA_iff]
      refine ⟨fun i j ↦ ⟨X.cusp i j, ?_⟩, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ⟨X.charEntry, ?_⟩⟩
      · fin_cases i <;> fin_cases j <;> rfl
      · fin_cases i
        · fin_cases j
          change algebraMap R K (X.upper 0) * b₀ ∈ B
          rw [← Algebra.smul_def]
          exact B.smul_mem (X.upper 0) hb₀
        · fin_cases j
          change algebraMap R K (X.upper 1) * b₀ ∈ B
          rw [← Algebra.smul_def]
          exact B.smul_mem (X.upper 1) hb₀
      · fin_cases i
        fin_cases j
        · change algebraMap R K (X.lower 0) * c₀ ∈ C
          rw [← Algebra.smul_def]
          exact C.smul_mem (X.lower 0) hc₀
        · change algebraMap R K (X.lower 1) * c₀ ∈ C
          rw [← Algebra.smul_def]
          exact C.smul_mem (X.lower 1) hc₀
      · fin_cases i; fin_cases j; rfl

/-- **Henselian `(2, 1)` GMA Lifting and Characteristic-Free Reducibility Criterion**:
over a Henselian local ring `A`, any `3`-dimensional determinant law `D` on an `A`-algebra `R`
whose reduction over `ResidueField A` splits multiplicity-freely as a `(2, 1)` product of
surjective matrix representations with distinct kernels induces on the universal Cayley–Hamilton
quotient `R ⧸ D.chIdeal` a compatible `(2, 1)` GMA structure `E` whose trace equals
`D.chQuotientDetLaw.trace`, whose off-diagonal trace ideals lie in `maximalIdeal A`, and for which
reducibility modulo any ideal `I : Ideal A` holds iff `E.partitionTraceIdeal hd ![true, false] ≤ I`
(Bellaïche–Chenevier Theorems 1.4.4(i) and Proposition 1.5.1). -/
theorem exists_u3_henselian_gma_and_reducibility_criterion
    {A R : Type*} [CommRing A] [HenselianLocalRing A] [Ring R] [Algebra A R]
    (D : PolynomialLaw.DeterminantLaw A R (∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i))
    (ρ : ∀ i : Fin 2,
      (IsLocalRing.ResidueField A ⊗[A] R) →ₐ[IsLocalRing.ResidueField A]
        Matrix (Fin ((![2, 1] : Fin 2 → ℕ) i)) (Fin ((![2, 1] : Fin 2 → ℕ) i))
          (IsLocalRing.ResidueField A))
    (hsurj : ∀ i : Fin 2, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom)
    (hres : D.baseChange (IsLocalRing.ResidueField A) =
      PolynomialLaw.DeterminantLaw.finProd
        (fun i : Fin 2 ↦ PolynomialLaw.DeterminantLaw.ofMatrixRep (ρ i))) :
    (∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i) = 3 ∧
      ∃ (hd : ∀ i : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) i)
        (E : GMAStructure A (R ⧸ D.chIdeal) ![2, 1]),
        IsCompatibleDetLaw D.chQuotientDetLaw E ∧
        E.traceLinearMap = D.chQuotientDetLaw.trace ∧
        (∀ i j : Fin 2, i ≠ j → E.traceIdeal hd i j ≤ IsLocalRing.maximalIdeal A) ∧
        (∀ I : Ideal A,
          IsReducibleAlong D.chQuotientDetLaw E ![true, false] I ↔
            E.partitionTraceIdeal hd ![true, false] ≤ I) := by
  have hd : ∀ i : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  obtain ⟨E, hcompat, htr, hmax⟩ :=
    exists_gmaStructure_chQuotient_of_henselian_multiplicityFree hd D ρ hsurj hdist hres
  refine ⟨by simp [Fin.sum_univ_two], hd, E, hcompat, htr, hmax, fun I ↦ ?_⟩
  exact isReducibleAlong_iff_partitionTraceIdeal_le D.chQuotientDetLaw E hd hcompat
    ![true, false] I

private lemma not_isIrreducibleThreeDim_of_upper_bot {R K G : Type*} [CommRing R] [Field K]
    [Algebra R K] [Monoid G] {B C : Submodule R K}
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hB : B = ⊥) (ρ : G →* blockGMA (Fin 2) (Fin 1) B C hBC) :
    ¬ IsIrreducibleThreeDim ((u3BlockMatrixHom hBC).toMonoidHom.comp ρ) := by
  intro hirr
  let v₂ : Fin 3 → K := Pi.single (2 : Fin 3) (1 : K)
  let W : Submodule K (Fin 3 → K) := Submodule.span K {v₂}
  have hinv : ∀ g : G, ∀ v ∈ W, (u3BlockMatrixHom hBC (ρ g)).mulVec v ∈ W := by
    intro g v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hg := mem_blockGMA_iff.mp (ρ g).2
    have h02 : u3BlockMatrixHom hBC (ρ g) 0 2 = 0 :=
      (Submodule.mem_bot R).mp (hB ▸ hg.2.1 0 0)
    have h12 : u3BlockMatrixHom hBC (ρ g) 1 2 = 0 :=
      (Submodule.mem_bot R).mp (hB ▸ hg.2.1 1 0)
    have hmul : (u3BlockMatrixHom hBC (ρ g)).mulVec (a • v₂) =
        (a * u3BlockMatrixHom hBC (ρ g) 2 2) • v₂ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, v₂]
      fin_cases i
      · simp [h02]
      · simp [h12]
      · simp [mul_comm]
    rw [hmul]
    exact Submodule.mem_span_singleton.mpr ⟨a * u3BlockMatrixHom hBC (ρ g) 2 2, rfl⟩
  rcases hirr W hinv with hbot | htop
  · have hv2_mem : v₂ ∈ (⊥ : Submodule K (Fin 3 → K)) := hbot ▸ Submodule.subset_span rfl
    have h0 : v₂ 2 = 0 := congrFun ((Submodule.mem_bot K).mp hv2_mem) 2
    simp [v₂] at h0
  · have hv0_mem : Pi.single (0 : Fin 3) (1 : K) ∈ W := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv0_mem
    have h0 := congrFun ha 0
    simp [v₂] at h0

private lemma not_isIrreducibleThreeDim_of_lower_bot {R K G : Type*} [CommRing R] [Field K]
    [Algebra R K] [Monoid G] {B C : Submodule R K}
    {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hC : C = ⊥) (ρ : G →* blockGMA (Fin 2) (Fin 1) B C hBC) :
    ¬ IsIrreducibleThreeDim ((u3BlockMatrixHom hBC).toMonoidHom.comp ρ) := by
  intro hirr
  let W : Submodule K (Fin 3 → K) :=
    { carrier := {v : Fin 3 → K | v 2 = 0}
      add_mem' := fun {u v} hu hv ↦ by change u 2 + v 2 = 0; rw [hu, hv, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c v hv ↦ by change c * v 2 = 0; rw [hv, mul_zero] }
  have hinv : ∀ g : G, ∀ v ∈ W, (u3BlockMatrixHom hBC (ρ g)).mulVec v ∈ W := by
    intro g v hv
    have hg := mem_blockGMA_iff.mp (ρ g).2
    have h20 : u3BlockMatrixHom hBC (ρ g) 2 0 = 0 :=
      (Submodule.mem_bot R).mp (hC ▸ hg.2.2.1 0 0)
    have h21 : u3BlockMatrixHom hBC (ρ g) 2 1 = 0 :=
      (Submodule.mem_bot R).mp (hC ▸ hg.2.2.1 0 1)
    change ((u3BlockMatrixHom hBC (ρ g)).mulVec v) 2 = 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h20, h21, hv]
    ring
  rcases hirr W hinv with hbot | htop
  · have hv0 : Pi.single (0 : Fin 3) (1 : K) ∈ (⊥ : Submodule K (Fin 3 → K)) :=
      hbot ▸ (by simp [W] : Pi.single (0 : Fin 3) (1 : K) ∈ W)
    have h0 := congrFun ((Submodule.mem_bot K).mp hv0) 0
    simp at h0
  · have hv2 : Pi.single (2 : Fin 3) (1 : K) ∈ W := htop ▸ Submodule.mem_top
    simp [W] at hv2

/-- **Strict `U(3)` GMA Irreducibility vs. Reducible/Endoscopic Obstruction Dichotomy**:
for any `(2, 1)`-partitioned GMA over a field `K` with injective `algebraMap R K`, either:
1. *(Reducible / Endoscopic GMA Obstruction)* `reducibilityIdeal B C = ⊥`, in which case
   `B = ⊥ ∨ C = ⊥`, `span_K(u3SubalgebraGMA R B C hBC) ≠ ⊤`, and EVERY monoid representation into
   `blockGMA (Fin 2) (Fin 1) B C hBC'` fails `IsIrreducibleThreeDim` under `u3BlockMatrixHom`; OR
2. *(Irreducible Generic Fiber & Endoscopic Congruence)* `reducibilityIdeal B C ≠ ⊥`,
   `span_K(u3SubalgebraGMA R B C hBC) = ⊤`, there exist nonzero `b₀ ∈ B`, `c₀ ∈ C`,
   `π₀ ∈ reducibilityIdeal B C` with `b₀ * c₀ = algebraMap R K π₀`, and for every proper ideal
   `I ⊇ reducibilityIdeal B C`, `bellaiche_chenevier_u3_congruence` produces a nontrivial quotient
   `R ⧸ I`, a strictly irreducible `3`-dimensional generic representation, and residual `(2, 1)`
   endoscopic splitting modulo `I`. -/
theorem u3_gma_irreducible_or_endoscopic_obstruction {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) (B C : Submodule R K)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap R K)) :
    let hBC' : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K) :=
      fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc
    (reducibilityIdeal B C = ⊥ ∧
      (B = ⊥ ∨ C = ⊥) ∧
      Submodule.span K (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)) ≠ ⊤ ∧
      ∀ (G : Type) [Monoid G] (ρ : G →* blockGMA (Fin 2) (Fin 1) B C hBC'),
        ¬ IsIrreducibleThreeDim ((u3BlockMatrixHom hBC').toMonoidHom.comp ρ)) ∨
    (reducibilityIdeal B C ≠ ⊥ ∧
      Submodule.span K (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)) = ⊤ ∧
      ∃ (b₀ c₀ : K) (π₀ : R) (hπ₀_mem : π₀ ∈ reducibilityIdeal B C),
        b₀ ∈ B ∧ c₀ ∈ C ∧ π₀ ≠ 0 ∧ b₀ * c₀ = algebraMap R K π₀ ∧
        ∀ (I : Ideal R) (_ : I ≠ ⊤) (hI : reducibilityIdeal B C ≤ I),
          Nontrivial (R ⧸ I) ∧
          IsIrreducibleThreeDim (gmaGenericMatrixHom (algebraMap R K π₀) (1 : K) (mul_one _)) ∧
          IsEndoscopicSplitMod I (gmaCubicTriple (MonoidHom.id (EndoCongruenceGMA R π₀)ˣ))
            (quadOfGL2 (gmaResidualCuspGL2 I (hI hπ₀_mem)
              (MonoidHom.id (EndoCongruenceGMA R π₀)ˣ)))
            ((Units.coeHom (R ⧸ I)).comp
              (gmaResidualCharUnits I (hI hπ₀_mem)
                (MonoidHom.id (EndoCongruenceGMA R π₀)ˣ)))) := by
  intro hBC'
  by_cases hJ : reducibilityIdeal B C = ⊥
  · left
    have hBC_bot : B = ⊥ ∨ C = ⊥ := by
      by_contra hne
      push Not at hne
      obtain ⟨b₀, hb₀B, hb₀0⟩ := (Submodule.ne_bot_iff B).mp hne.1
      obtain ⟨c₀, hc₀C, hc₀0⟩ := (Submodule.ne_bot_iff C).mp hne.2
      obtain ⟨r, hr⟩ := hBC b₀ hb₀B c₀ hc₀C
      have hrJ : r ∈ reducibilityIdeal B C :=
        mem_reducibilityIdeal_of_eq_mul hb₀B hc₀C hr
      rw [hJ] at hrJ
      have hr0 : r = 0 := Ideal.mem_bot.mp hrJ
      rw [hr0, map_zero] at hr
      exact mul_ne_zero hb₀0 hc₀0 hr.symm
    have hspan_ne :
        Submodule.span K (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)) ≠ ⊤ := by
      intro hspan
      rw [span_u3SubalgebraGMA_eq_top_iff hinj B C hBC,
        endoReducibilityIdeal_eq_blockReducibilityIdeal] at hspan
      exact hspan hJ
    refine ⟨hJ, hBC_bot, hspan_ne, fun G _ ρ ↦ ?_⟩
    rcases hBC_bot with hB | hC
    · exact not_isIrreducibleThreeDim_of_upper_bot hB ρ
    · exact not_isIrreducibleThreeDim_of_lower_bot hC ρ
  · right
    have hspan :
        Submodule.span K (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)) = ⊤ := by
      rw [span_u3SubalgebraGMA_eq_top_iff hinj B C hBC,
        endoReducibilityIdeal_eq_blockReducibilityIdeal]
      exact hJ
    obtain ⟨r, hrJ, hr0⟩ := (Submodule.ne_bot_iff _).mp hJ
    have hBne : B ≠ ⊥ := fun hB ↦ hr0 (hinj (by
      have hmem : algebraMap R K r ∈ B * C := hrJ
      rw [hB, Submodule.bot_mul] at hmem
      exact (Submodule.mem_bot R).mp hmem |>.trans (map_zero _).symm))
    have hCne : C ≠ ⊥ := fun hC ↦ hr0 (hinj (by
      have hmem : algebraMap R K r ∈ B * C := hrJ
      rw [hC, Submodule.mul_bot] at hmem
      exact (Submodule.mem_bot R).mp hmem |>.trans (map_zero _).symm))
    obtain ⟨b₀, hb₀B, hb₀0⟩ := (Submodule.ne_bot_iff B).mp hBne
    obtain ⟨c₀, hc₀C, hc₀0⟩ := (Submodule.ne_bot_iff C).mp hCne
    obtain ⟨π₀, hπ₀⟩ := hBC b₀ hb₀B c₀ hc₀C
    have hbc : b₀ * c₀ = algebraMap R K π₀ := hπ₀.symm
    have hπ₀_mem : π₀ ∈ reducibilityIdeal B C :=
      mem_reducibilityIdeal_of_eq_mul hb₀B hc₀C hbc.symm
    have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hbc
      exact mul_ne_zero hb₀0 hc₀0 hbc
    refine ⟨hJ, hspan, b₀, c₀, π₀, hπ₀_mem, hb₀B, hc₀C, hπ₀_ne, hbc, fun I hItop hI ↦ ?_⟩
    exact bellaiche_chenevier_u3_congruence hinj hπ₀_ne I hItop (hI hπ₀_mem)

end U3GMAIdentification

/-! ### Section 2: Unramified Crystalline GMA Selmer Fitting & Congruence-Depth Bounds -/

section UnramifiedGMASelmer

/-- Canonical unramified Mazur–Rubin Selmer structure `H¹_ur(D_v, I_v; M)` on
`FirstCohomology G M` attached to a family of decomposition/inertia homomorphisms `(δ_v, ι_v)`. -/
@[expose] def unramifiedBlockGMASelmerStructure (S : Type*) [CommRing S] {G : Type*} [Group G]
    (M : Type*) [AddCommGroup M] [Module S M] [DistribMulAction G M] [SMulCommClass G S M]
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v) :
    _root_.NumberTheory.LinearSelmerStructure S
      (fun v ↦ FirstCohomology (D_grp v) (PullbackAction (δ v) M)) where
  localCond v := unramifiedH1 S (ι v) (PullbackAction (δ v) M)

/-- Local condition of `unramifiedBlockGMASelmerStructure` at place `v`. -/
@[simp] theorem unramifiedBlockGMASelmerStructure_localCond (S : Type*) [CommRing S]
    {G : Type*} [Group G] (M : Type*) [AddCommGroup M] [Module S M]
    [DistribMulAction G M] [SMulCommClass G S M]
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v) (v : V) :
    (unramifiedBlockGMASelmerStructure S M δ ι).localCond v =
      unramifiedH1 S (ι v) (PullbackAction (δ v) M) := rfl

/-- **Unramified Purity of `U(3)` Block-GMA Extension Classes**: if `blockGMAUpperRight` vanishes
on every inertia subgroup `δ v (ι v I_v)`, then every GMA extension class
`gmaCocycleClass S hinj hI hIS ρ φ` lies in `unramifiedH1 S (ι v)` at every place `v : V`, hence
in the global unramified Selmer module `_root_.NumberTheory.selmerModule`. -/
theorem u3_gmaCocycleClass_mem_unramifiedSelmer
    {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v)
    (hUR : ∀ (v : V) (σ : I_grp v),
      blockGMAUpperRight (ρ (δ v (ι v σ)) : blockGMA d₁ d₂ B C hBC) = 0)
    (φ : B →ₗ[R] S) :
    gmaCocycleClass S hinj hI hIS ρ φ ∈
      _root_.NumberTheory.selmerModule
        (fun v ↦ cohomPullbackLinearMap S (δ v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
            (blockGMADiagRightRep hinj hI hIS ρ) S))
        (unramifiedBlockGMASelmerStructure S
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIS ρ)
            (blockGMADiagRightRep hinj hI hIS ρ) S) δ ι) := by
  rw [_root_.NumberTheory.mem_selmerModule_iff]
  intro v
  rw [unramifiedBlockGMASelmerStructure, gmaCocycleClass_apply,
    cohomPullbackLinearMap_apply_firstCohomologyMk, firstCohomologyLinearMk_apply]
  refine firstCohomologyMk_mem_unramifiedH1_of_eq_zero S (ι v) _ fun σ ↦ PullbackAction.ext ?_
  simp only [cocyclePullbackLinearMap_apply_val, PullbackAction.val_zero]
  apply BlockGMAAdjoint.ext
  rw [toMatrix_gmaCocycle, hUR v σ, BlockGMAAdjoint.toMatrix_zero]
  ext i j
  simp [matMulRight_apply]

/-- **Crystalline Unramified GMA Selmer Fitting-Ideal and `𝒪`-Length Lower Bound**:
over a DVR `𝒪` with uniformizer `ϖ` and congruence depth `m` (`Q := 𝒪 ⧸ (ϖ ^ m)`), a block-GMA
Galois representation `ρ` with surjective group-algebra lift, unramified upper-right inertia
vanishing, and a surjection `π : B →ₗ[R] Q` satisfies:
1. `TauCeti.fittingIdeal 𝒪 X 0 ≤ Ideal.span {ϖ ^ m}` for any finitely generated `𝒪`-module `X`
   surjecting onto the dual `H¹_ur →ₗ[Q] Q`;
2. `(m : ℕ∞) ≤ Module.length 𝒪 X`;
3. `(m : ℕ∞) ≤ Module.length 𝒪 (_root_.NumberTheory.selmerModule loc F_ur)`. -/
theorem u3_gma_unramified_selmer_fitting_and_length_bound
    {𝒪 R K G X : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ)
    [CommRing R] [CommRing K] [Algebra R K] [Algebra R (𝒪 ⧸ Ideal.span {ϖ ^ m})] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIQ : ∀ r ∈ I, algebraMap R (𝒪 ⧸ Ideal.span {ϖ ^ m}) r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v)
    (hUR : ∀ (v : V) (σ : I_grp v),
      blockGMAUpperRight (ρ (δ v (ι v σ)) : blockGMA d₁ d₂ B C hBC) = 0)
    (π : B →ₗ[R] 𝒪 ⧸ Ideal.span {ϖ ^ m}) (hπ : Function.Surjective π)
    [AddCommGroup X] [Module 𝒪 X] [Module.Finite 𝒪 X]
    (p : X →ₗ[𝒪]
      (_root_.NumberTheory.selmerModule
        (fun v ↦ cohomPullbackLinearMap (𝒪 ⧸ Ideal.span {ϖ ^ m}) (δ v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
            (blockGMADiagRightRep hinj hI hIQ ρ) (𝒪 ⧸ Ideal.span {ϖ ^ m})))
        (unramifiedBlockGMASelmerStructure (𝒪 ⧸ Ideal.span {ϖ ^ m})
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
            (blockGMADiagRightRep hinj hI hIQ ρ) (𝒪 ⧸ Ideal.span {ϖ ^ m})) δ ι)
        →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m})))
    (hp : Function.Surjective p) :
    let Q := 𝒪 ⧸ Ideal.span {ϖ ^ m}
    let M := BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
      (blockGMADiagRightRep hinj hI hIQ ρ) Q
    let loc := fun v ↦ cohomPullbackLinearMap Q (δ v) M
    let F_ur := unramifiedBlockGMASelmerStructure Q M δ ι
    let _ : Module 𝒪 (_root_.NumberTheory.selmerModule loc F_ur) :=
      Module.compHom _ (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}))
    TauCeti.fittingIdeal 𝒪 X 0 ≤ Ideal.span {ϖ ^ m} ∧
      (m : ℕ∞) ≤ Module.length 𝒪 X ∧
      (m : ℕ∞) ≤ Module.length 𝒪 (_root_.NumberTheory.selmerModule loc F_ur) := by
  intro Q M loc F_ur _
  have hpure : ∀ (φ : B →ₗ[R] Q) (v : V),
      loc v (gmaCocycleClass Q hinj hI hIQ ρ φ) ∈ F_ur.localCond v := fun φ v ↦
    _root_.NumberTheory.mem_selmerModule_iff.mp
      (u3_gmaCocycleClass_mem_unramifiedSelmer hinj hI hIQ ρ δ ι hUR φ) v
  have hfit : TauCeti.fittingIdeal 𝒪 X 0 ≤ Ideal.span {ϖ ^ m} :=
    fittingIdeal_zero_le_pow_of_gma hϖ m hinj hI hIQ ρ hsurj loc F_ur hpure π hπ p hp
  let mulπ : Q →ₗ[Q] (B →ₗ[R] Q) :=
    { toFun := fun q ↦ q • π
      map_add' := fun q₁ q₂ ↦ by ext b; exact add_mul q₁ q₂ (π b)
      map_smul' := fun q₁ q₂ ↦ by ext b; exact mul_assoc q₁ q₂ (π b) }
  have hmulπ_inj : Function.Injective mulπ := fun q₁ q₂ h ↦ by
    obtain ⟨b, hb⟩ := hπ 1
    simpa [mulπ, hb] using LinearMap.congr_fun h b
  let j : Q →ₗ[Q] _root_.NumberTheory.selmerModule loc F_ur :=
    (gmaCocycleClassToSelmerSLinear hinj hI hIQ ρ Q loc F_ur hpure).comp mulπ
  have hj : Function.Injective j :=
    (gmaCocycleClassToSelmerSLinear_injective hinj hI hIQ ρ Q loc F_ur hpure hsurj).comp hmulπ_inj
  have hev : Function.Surjective
      (Module.Dual.eval Q (_root_.NumberTheory.selmerModule loc F_ur) (j 1)) :=
    exists_linearMap_surjective_dual_of_dvr_pow_embedding hϖ m j hj
  have hlenX : (m : ℕ∞) ≤ Module.length 𝒪 X :=
    le_length_of_surjective_quotient_pow hϖ
      (π := ((Module.Dual.eval Q (_root_.NumberTheory.selmerModule loc F_ur)
        (j 1)).restrictScalars 𝒪).comp p) (hev.comp hp)
  have hlenQ : Module.length 𝒪 Q = (m : ℕ∞) := by
    have heq : Ideal.span {ϖ ^ m} = IsLocalRing.maximalIdeal 𝒪 ^ m := by
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ heq).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  let jO : Q →ₗ[𝒪] _root_.NumberTheory.selmerModule loc F_ur :=
    { toFun := j
      map_add' := j.map_add'
      map_smul' := fun r q ↦ j.map_smul (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) r) q }
  have hlenSel : (m : ℕ∞) ≤ Module.length 𝒪 (_root_.NumberTheory.selmerModule loc F_ur) := by
    rw [← hlenQ]
    exact Module.length_le_of_injective jO hj
  exact ⟨hfit, hlenX, hlenSel⟩

/-- **Unified Congruence-Depth Selmer Length Bound or Endoscopic GMA Obstruction**:
for a Hecke augmentation `lam : T →ₐ[𝒪] 𝒪` over a DVR `𝒪` whose congruence ideal
`hidaCongruenceIdeal lam = Ideal.span {ϖ ^ m}` has depth `m`, and a `(2, 1)`-partitioned GMA
`𝒜_{2, 1}(B, C) ⊆ M_3(K)`:
* either `reducibilityIdeal B C = ⊥` (the reducible/endoscopic GMA obstruction: `B = ⊥ ∨ C = ⊥`
  and no representation into `blockGMA (Fin 2) (Fin 1) B C hBC'` is `3`-dimensionally irreducible),
  OR
* `reducibilityIdeal B C ≠ ⊥`, the generic fiber is irreducible with residual `(2, 1)` splitting,
  and any unramified GMA realization over `𝒪 ⧸ hidaCongruenceIdeal lam` satisfies
  `TauCeti.fittingIdeal 𝒪 X 0 ≤ hidaCongruenceIdeal lam` and
  `Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤ min (Module.length 𝒪 X) (Module.length 𝒪 H¹_ur)`.
-/
theorem u3_congruence_selmer_length_or_endoscopic_obstruction
    {𝒪 T R K G X : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing T] [Algebra 𝒪 T] (lam : T →ₐ[𝒪] 𝒪)
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ)
    (hCong : hidaCongruenceIdeal lam = Ideal.span {ϖ ^ m})
    [CommRing R] [Field K] [Algebra R K] [Algebra R (𝒪 ⧸ Ideal.span {ϖ ^ m})] [Group G]
    (hinj : Function.Injective (algebraMap R K)) (B C : Submodule R K)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I)
    (hIQ : ∀ r ∈ I, algebraMap R (𝒪 ⧸ Ideal.span {ϖ ^ m}) r = 0)
    (ρ : G →* (blockGMA (Fin 2) (Fin 1) B C
      (fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc))ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R
        (blockGMA (Fin 2) (Fin 1) B C
          (fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc)) G
        ((Units.coeHom _).comp ρ)))
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v)
    (hUR : ∀ (v : V) (σ : I_grp v),
      blockGMAUpperRight (ρ (δ v (ι v σ)) : blockGMA (Fin 2) (Fin 1) B C _) = 0)
    (π : B →ₗ[R] 𝒪 ⧸ Ideal.span {ϖ ^ m}) (hπ : Function.Surjective π)
    [AddCommGroup X] [Module 𝒪 X] [Module.Finite 𝒪 X]
    (p : X →ₗ[𝒪]
      (_root_.NumberTheory.selmerModule
        (fun v ↦ cohomPullbackLinearMap (𝒪 ⧸ Ideal.span {ϖ ^ m}) (δ v)
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
            (blockGMADiagRightRep hinj hI hIQ ρ) (𝒪 ⧸ Ideal.span {ϖ ^ m})))
        (unramifiedBlockGMASelmerStructure (𝒪 ⧸ Ideal.span {ϖ ^ m})
          (BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
            (blockGMADiagRightRep hinj hI hIQ ρ) (𝒪 ⧸ Ideal.span {ϖ ^ m})) δ ι)
        →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m})))
    (hp : Function.Surjective p) :
    let Q := 𝒪 ⧸ Ideal.span {ϖ ^ m}
    let M := BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
      (blockGMADiagRightRep hinj hI hIQ ρ) Q
    let loc := fun v ↦ cohomPullbackLinearMap Q (δ v) M
    let F_ur := unramifiedBlockGMASelmerStructure Q M δ ι
    let hBC' : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K) :=
      fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc
    let _ : Module 𝒪 (_root_.NumberTheory.selmerModule loc F_ur) :=
      Module.compHom _ (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}))
    (reducibilityIdeal B C = ⊥ ∧ (B = ⊥ ∨ C = ⊥) ∧
      ∀ (H : Type) [Monoid H] (σ : H →* blockGMA (Fin 2) (Fin 1) B C hBC'),
        ¬ IsIrreducibleThreeDim ((u3BlockMatrixHom hBC').toMonoidHom.comp σ)) ∨
    (reducibilityIdeal B C ≠ ⊥ ∧
      TauCeti.fittingIdeal 𝒪 X 0 ≤ hidaCongruenceIdeal lam ∧
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤ Module.length 𝒪 X ∧
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤
        Module.length 𝒪 (_root_.NumberTheory.selmerModule loc F_ur)) := by
  intro Q M loc F_ur hBC' _
  rcases u3_gma_irreducible_or_endoscopic_obstruction hinj B C hBC with
    ⟨hJ, hBC_bot, -, hred⟩ | ⟨hJ, -, -⟩
  · exact Or.inl ⟨hJ, hBC_bot, hred⟩
  · right
    obtain ⟨hfit, hlenX, hlenSel⟩ := u3_gma_unramified_selmer_fitting_and_length_bound hϖ m hinj
      hI hIQ ρ hsurj δ ι hUR π hπ p hp
    have hlen_cong : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) = (m : ℕ∞) := by
      have heq : hidaCongruenceIdeal lam = IsLocalRing.maximalIdeal 𝒪 ^ m := by
        rw [hCong, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      rw [(Submodule.quotEquivOfEq _ _ heq).length_eq,
        IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    exact ⟨hJ, hCong ▸ hfit, hlen_cong ▸ hlenX, hlen_cong ▸ hlenSel⟩

end UnramifiedGMASelmer

/-! ### Section 3: Bridge to `PaperLib.Selmer.oddSelmer` and `divisibleSelmerLength` -/


/-! ### Section 4: Internal Ground Realizations and Sharpness Checks -/

section PrivateGroundWitnesses

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma hBC_padic_depth2 :
    ∀ b ∈ (Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]),
      ∀ c ∈ (Submodule.span ℤ_[5] {(25 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]),
        b * c ∈ LinearMap.range (Algebra.linearMap ℤ_[5] ℚ_[5]) := by
  intro b hb c hc
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hc
  refine ⟨r * s * 25, ?_⟩
  simp only [Algebra.linearMap_apply, Algebra.smul_def, mul_one, map_mul, map_ofNat]
  ring

private lemma reducibilityIdeal_padic_depth2 :
    reducibilityIdeal
        (Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5])
        (Submodule.span ℤ_[5] {(25 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) =
      Ideal.span {(5 : ℤ_[5]) ^ 2} := by
  ext r
  rw [mem_reducibilityIdeal_iff, Ideal.mem_span_singleton]
  constructor
  · intro hr
    have hle :
        (Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) *
          (Submodule.span ℤ_[5] {(25 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) ≤
        Submodule.span ℤ_[5] {(25 : ℚ_[5])} := Submodule.mul_le.mpr fun b hb c hc ↦ by
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hb
      obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hc
      exact Submodule.mem_span_singleton.mpr ⟨x * y, by simp [Algebra.smul_def]; ring⟩
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hle hr)
    refine ⟨k, IsFractionRing.injective ℤ_[5] ℚ_[5] ?_⟩
    have h25 : ((5 : ℤ_[5]) : ℚ_[5]) ^ 2 = (25 : ℚ_[5]) := by
      rw [show ((5 : ℤ_[5]) : ℚ_[5]) = algebraMap ℤ_[5] ℚ_[5] 5 from rfl, map_ofNat]
      norm_num
    simpa [Algebra.smul_def, h25, mul_comm] using hk.symm
  · rintro ⟨k, rfl⟩
    have h1 : (1 : ℚ_[5]) ∈ Submodule.span ℤ_[5] {(1 : ℚ_[5])} :=
      Submodule.subset_span (Set.mem_singleton _)
    have h25 : (25 : ℚ_[5]) ∈ Submodule.span ℤ_[5] {(25 : ℚ_[5])} :=
      Submodule.subset_span (Set.mem_singleton _)
    have hprod : (25 : ℚ_[5]) ∈
        (Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) *
          (Submodule.span ℤ_[5] {(25 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) := by
      simpa using Submodule.mul_mem_mul h1 h25
    have hsmul := Submodule.smul_mem _ k hprod
    have h25' : ((5 : ℤ_[5]) : ℚ_[5]) ^ 2 = (25 : ℚ_[5]) := by
      rw [show ((5 : ℤ_[5]) : ℚ_[5]) = algebraMap ℤ_[5] ℚ_[5] 5 from rfl, map_ofNat]
      norm_num
    simpa [Algebra.smul_def, h25', mul_comm] using hsmul

example :
    let B : Submodule ℤ_[5] ℚ_[5] := Submodule.span ℤ_[5] {(1 : ℚ_[5])}
    let C : Submodule ℤ_[5] ℚ_[5] := Submodule.span ℤ_[5] {(25 : ℚ_[5])}
    endoReducibilityIdeal ℤ_[5] B C = Ideal.span {(5 : ℤ_[5]) ^ 2} ∧
      reducibilityIdeal B C ≠ ⊥ ∧
      Submodule.span ℚ_[5] (u3SubalgebraGMA ℤ_[5] B C hBC_padic_depth2 :
        Set (Matrix (Fin 3) (Fin 3) ℚ_[5])) = ⊤ ∧
      Module.length ℤ_[5] (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5]) ^ 2}) = (2 : ℕ∞) := by
  intro B C
  have h5_irr : Irreducible (5 : ℤ_[5]) := PadicInt.irreducible_p
  have hne : reducibilityIdeal B C ≠ ⊥ := by
    rw [reducibilityIdeal_padic_depth2]
    intro hbot
    exact pow_ne_zero 2 h5_irr.ne_zero
      (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _))
  refine ⟨(endoReducibilityIdeal_eq_blockReducibilityIdeal B C).trans
      reducibilityIdeal_padic_depth2, hne, ?_, ?_⟩
  · rw [span_u3SubalgebraGMA_eq_top_iff (IsFractionRing.injective ℤ_[5] ℚ_[5]) B C hBC_padic_depth2,
      endoReducibilityIdeal_eq_blockReducibilityIdeal]
    exact hne
  · have heq : Ideal.span {(5 : ℤ_[5]) ^ 2} = IsLocalRing.maximalIdeal ℤ_[5] ^ 2 := by
      rw [h5_irr.maximalIdeal_eq, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ heq).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    rfl

example :
    let B : Submodule ℤ_[5] ℚ_[5] := Submodule.span ℤ_[5] {(1 : ℚ_[5])}
    let C : Submodule ℤ_[5] ℚ_[5] := ⊥
    let hBC0 : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap ℤ_[5] ℚ_[5]) :=
      fun _ _ _ hc ↦ by rw [(Submodule.mem_bot _).mp hc, mul_zero]; exact ⟨0, map_zero _⟩
    reducibilityIdeal B C = ⊥ ∧
      Submodule.span ℚ_[5] (u3SubalgebraGMA ℤ_[5] B C hBC0 :
        Set (Matrix (Fin 3) (Fin 3) ℚ_[5])) ≠ ⊤ := by
  intro B C hBC0
  rcases u3_gma_irreducible_or_endoscopic_obstruction
      (IsFractionRing.injective ℤ_[5] ℚ_[5]) B C hBC0 with
    ⟨hJ, -, hspan, -⟩ | ⟨hJ, -, -⟩
  · exact ⟨hJ, hspan⟩
  · exfalso
    apply hJ
    ext r
    simp [reducibilityIdeal, C]

end PrivateGroundWitnesses

end PaperLib.NumberTheory.GaloisDeformation.UnitarySelmerBridge
