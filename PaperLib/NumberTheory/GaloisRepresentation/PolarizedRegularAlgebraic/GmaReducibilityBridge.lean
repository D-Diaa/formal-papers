/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.BellaicheChenevierSelmer
public import PaperLib.NumberTheory.Automorphic.ReducibilityIdeal
public import PaperLib.NumberTheory.GaloisDeformation.CayleyHamiltonTrace
public import PaperLib.NumberTheory.GaloisDeformation.ParabolicReducibilityDepth
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ChenevierDeterminantLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedDeformationLift

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bellaïche–Chenevier Generalized Matrix Algebras, Polarized Involutions, and Ribet Extensions

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module builds the
Bellaïche–Chenevier (2009, *Astérisque* **324**, Ch. 1–2), Chenevier (2014), and Ribet (1976)
bridge connecting scalar Peirce GMAs, reducibility ideals, `ContinuousCharPolyLaw` factorizations,
polarized anti-involutions (`CHTGroup` / `IsPolarizedMatrixExtension`), Ribet extension cocycles
and congruence-ideal Selmer length bounds, concrete witnesses, and sharpness counterexamples.

## Source correspondence (`GmaReducibilityBridge.tex`, `\label{sec:pra-gma-overview}`)
- `\label{thm:pra-gma-peirce-det}`: Peirce diagonal quotient algebra homomorphisms,
  `ContinuousCharPolyLaw` direct-sum splitting, and converse reducibility-ideal bounds.
- `\label{thm:pra-gma-partition-split}`: Partition reducibility-ideal monotonicity and faithful
  direct-product splitting at `totalReducibilityIdeal = ⊥`.
- `\label{thm:pra-gma-polarized-inv}`: `PolarizedGmaAntiInvolution`, corner-trace duality,
  signed/monomial matrix involutions, and the `CHTGroup` / `IsPolarizedMatrixExtension` bridge.
- `\label{thm:pra-gma-ribet-selmer}`: `GmaExtensionModule`, Ribet $1$-cocycles, unipotent splitting,
  Nakayama/DVR non-splitting guarantees, and `Automorphic` congruence-length / Selmer bounds.
- `\label{thm:pra-gma-witnesses}`: Rank-$2$ $\mathbb{Z}_{(5)}$ DVR witness, rank-$3$ polarized
  witness, and split-diagonal / full-$M_2(k)$ sharpness counterexamples.
-/

public noncomputable section

open PaperLib.GaloisDeformation PaperLib.GaloisDeformation.CayleyHamiltonTrace PaperLib.Automorphic
open PaperLib.GaloisDeformation.ParabolicReducibilityDepth
open IsDiscreteValuationRing Matrix NumberField Polynomial
open scoped BigOperators MatrixGroups NumberField Topology
open scoped PaperLib.GaloisDeformation.CayleyHamiltonTrace
open scoped PaperLib.GaloisDeformation.ParabolicReducibilityDepth

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Peirce GMA Reducibility Ideals and `ContinuousCharPolyLaw` Factorization -/

section PeirceQuotientAndDeterminantSplitting

section PeirceDiagProd
variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]

/-- Diagonal coordinate evaluation on `∑ k, algebraMap R A (r k) * e_k`. -/
theorem diagCoord_sum_algebraMap_mul_idem {P : PeirceSplitting R A ι}
    (hP : IsScalarPeirceDecomposition P) (r : ι → R) (i : ι) :
    P.diagCoord i (∑ k : ι, algebraMap R A (r k) * P.idem k) = r i := by
  classical
  rw [map_sum, Finset.sum_eq_single i (fun k _ hki ↦ by
      rw [← Algebra.smul_def, map_smul, show P.idem k = P.idem k * P.idem k * P.idem k by
        rw [hP.isCompleteOrthogonalIdempotents.mul_self k,
          hP.isCompleteOrthogonalIdempotents.mul_self k],
        hP.diagCoord_offDiag_eq_zero (P.idem k) (Or.inl hki), smul_zero])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))), ← Algebra.smul_def, map_smul,
    hP.diagCoord_idem i, smul_eq_mul, mul_one]

variable (P : PeirceSplitting R A ι) (hP : IsScalarPeirceDecomposition P) (J : Ideal R)
include hP

/-- Canonical diagonal `R`-algebra projection `A →ₐ[R] (ι → R ⧸ J)` modulo
`J ≥ totalReducibilityIdeal P` (Bellaïche–Chenevier 2009, Proposition 1.5.1). -/
@[expose] def peirceDiagProdAlgHom (hJ : totalReducibilityIdeal P ≤ J) : A →ₐ[R] (ι → R ⧸ J) :=
  AlgHom.pi (diagCharacterAlgHom P hP J hJ)

/-- Coordinate evaluation of `peirceDiagProdAlgHom`. -/
@[simp] theorem peirceDiagProdAlgHom_apply (hJ : totalReducibilityIdeal P ≤ J) (x : A) (i : ι) :
    peirceDiagProdAlgHom P hP J hJ x i = Ideal.Quotient.mk J (P.diagCoord i x) :=
  diagCharacterAlgHom_apply P hP J hJ i x

/-- Surjectivity of `peirceDiagProdAlgHom : A →ₐ[R] (ι → R ⧸ J)`. -/
theorem peirceDiagProdAlgHom_surjective (hJ : totalReducibilityIdeal P ≤ J) :
    Function.Surjective (peirceDiagProdAlgHom P hP J hJ) := fun f ↦ by
  choose r hr using fun i : ι ↦ Ideal.Quotient.mk_surjective (f i)
  exact ⟨∑ k : ι, algebraMap R A (r k) * P.idem k, funext fun i ↦ by
    rw [peirceDiagProdAlgHom_apply, diagCoord_sum_algebraMap_mul_idem hP r i, hr i]⟩

/-- Modulo `J ≥ totalReducibilityIdeal P`, `peirceSumTrace P` splits as the diagonal sum. -/
theorem peirceSumTrace_mod_eq_sum_diagProd (hJ : totalReducibilityIdeal P ≤ J) (x : A) :
    Ideal.Quotient.mk J (peirceSumTrace P x) = ∑ i : ι, peirceDiagProdAlgHom P hP J hJ x i :=
  peirceSumTrace_mod_eq_sum_diagCharacterAlgHom P hP J hJ x

/-- Universal characterization: `totalReducibilityIdeal P ≤ J` iff `x ↦ (i ↦ diagCoord i x mod J)`
is an `R`-algebra homomorphism `A →ₐ[R] (ι → R ⧸ J)`. -/
theorem totalReducibilityIdeal_le_iff_exists_diagProdAlgHom :
    totalReducibilityIdeal P ≤ J ↔
      ∃ φ : A →ₐ[R] (ι → R ⧸ J),
        ∀ (x : A) (i : ι), φ x i = Ideal.Quotient.mk J (P.diagCoord i x) :=
  ⟨fun hJ ↦ ⟨peirceDiagProdAlgHom P hP J hJ, peirceDiagProdAlgHom_apply P hP J hJ⟩,
    fun ⟨φ, hφ⟩ ↦ (totalReducibilityIdeal_le_iff_diagCoord_mul_mod hP J).mpr fun i x y ↦ by
      rw [← hφ (x * y) i, ← hφ x i, ← hφ y i, map_mul, Pi.mul_apply]⟩

/-- Diagonal character `G →* (R ⧸ J)ˣ` attached to `ρ : G →* Aˣ` and block index `i : ι`. -/
@[expose] def peirceDiagChar {G : Type*} [Group G] (hJ : totalReducibilityIdeal P ≤ J)
    (ρ : G →* Aˣ) (i : ι) : G →* (R ⧸ J)ˣ :=
  (Units.map (diagCharacterAlgHom P hP J hJ i).toRingHom.toMonoidHom).comp ρ

/-- Evaluation of `peirceDiagChar` as a scalar in `R ⧸ J`. -/
@[simp] theorem coe_peirceDiagChar_apply {G : Type*} [Group G]
    (hJ : totalReducibilityIdeal P ≤ J) (ρ : G →* Aˣ) (i : ι) (g : G) :
    (peirceDiagChar P hP J hJ ρ i g : R ⧸ J) = Ideal.Quotient.mk J (P.diagCoord i (ρ g : A)) :=
  diagCharacterAlgHom_apply P hP J hJ i (ρ g : A)

end PeirceDiagProd

section CharPolyLawOps
variable {G S : Type*} [Group G] [TopologicalSpace G] [CommRing S] [TopologicalSpace S]

/-- Rank-$1$ `ContinuousCharPolyLaw` `g ↦ 1 - χ(g) X` for a continuous character `χ : G →* Sˣ`. -/
@[expose] def ContinuousCharPolyLaw.ofChar [ContinuousNeg S] (χ : G →* Sˣ)
    (hχ : Continuous fun g ↦ (χ g : S)) : ContinuousCharPolyLaw G S 1 where
  charPoly g := 1 - C (χ g : S) * X
  natDegree_le g := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
    simp [show k ≠ 0 by omega, show 1 ≠ k by omega]
  coeff_zero g := by simp
  charPoly_one := by rw [map_one, Units.val_one, map_one, one_mul, pow_one]
  charPoly_mul_comm g h := by rw [map_mul, map_mul, mul_comm (χ g) (χ h)]
  det_mul g h := by simp [coeff_one]
  continuous_coeff k := by
    rcases k with _ | _ | k
    · simpa [coeff_one] using (continuous_const : Continuous fun _ : G ↦ (1 : S))
    · simpa [coeff_one] using hχ.neg
    · simpa [coeff_one, coeff_X] using (continuous_const : Continuous fun _ : G ↦ (0 : S))

/-- Trace of `ContinuousCharPolyLaw.ofChar χ hχ` equals `χ`. -/
@[simp] theorem ContinuousCharPolyLaw.ofChar_traceFun [ContinuousNeg S] (χ : G →* Sˣ)
    (hχ : Continuous fun g ↦ (χ g : S)) (g : G) :
    (ContinuousCharPolyLaw.ofChar χ hχ).traceFun g = (χ g : S) := by
  change -((1 - C (χ g : S) * X).coeff 1) = (χ g : S); simp [coeff_one]

/-- Finite `r`-fold direct sum of rank-$1$ `ContinuousCharPolyLaw`s via `directSum`. -/
@[expose] def finDirectSumCharPolyLaw [IsTopologicalRing S] :
    {r : ℕ} → (Fin r → ContinuousCharPolyLaw G S 1) → ContinuousCharPolyLaw G S r
  | 0, _ => ⟨fun _ ↦ 1, fun _ ↦ by simp, fun _ ↦ by simp, by simp, fun _ _ ↦ rfl,
      fun _ _ ↦ by simp, fun _ ↦ continuous_const⟩
  | r + 1, L =>
      (finDirectSumCharPolyLaw (fun i : Fin r ↦ L i.castSucc)).directSum (L (Fin.last r))

/-- Characteristic polynomial of `finDirectSumCharPolyLaw L` is `∏ i, (L i).charPoly g`. -/
theorem finDirectSumCharPolyLaw_charPoly [IsTopologicalRing S] {r : ℕ}
    (L : Fin r → ContinuousCharPolyLaw G S 1) (g : G) :
    (finDirectSumCharPolyLaw L).charPoly g = ∏ i : Fin r, (L i).charPoly g := by
  induction r with
  | zero => change (1 : S[X]) = _; simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    exact congrArg (· * (L (Fin.last r)).charPoly g) (ih (fun i ↦ L i.castSucc))

/-- Trace function of `finDirectSumCharPolyLaw L` is `∑ i, (L i).traceFun g`. -/
theorem finDirectSumCharPolyLaw_traceFun [IsTopologicalRing S] {r : ℕ}
    (L : Fin r → ContinuousCharPolyLaw G S 1) (g : G) :
    (finDirectSumCharPolyLaw L).traceFun g = ∑ i : Fin r, (L i).traceFun g := by
  induction r with
  | zero => change -(1 : S[X]).coeff 1 = _; simp [coeff_one]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    exact ((ContinuousCharPolyLaw.directSum_trace_det_toPseudorep
      (finDirectSumCharPolyLaw (fun i : Fin r ↦ L i.castSucc)) (L (Fin.last r))).1 g).trans
      (congrArg (· + (L (Fin.last r)).traceFun g) (ih (fun i ↦ L i.castSucc)))

end CharPolyLawOps

/-- Forward splitting: modulo `J ≥ totalReducibilityIdeal P`, the diagonal characters of
`ρ : G →* Aˣ` assemble into a `ContinuousCharPolyLaw` over `R ⧸ J` whose trace equals
`peirceSumTrace P (ρ g)` modulo `J`. -/
theorem peirce_charPolyLaw_split_mod {G R A : Type*} [Group G] [TopologicalSpace G]
    [CommRing R] [Ring A] [Algebra R A] {r : ℕ} (P : PeirceSplitting R A (Fin r))
    (hP : IsScalarPeirceDecomposition P) (J : Ideal R) [TopologicalSpace (R ⧸ J)]
    [IsTopologicalRing (R ⧸ J)] (hJ : totalReducibilityIdeal P ≤ J) (ρ : G →* Aˣ)
    (hcont : ∀ i : Fin r, Continuous fun g : G ↦ Ideal.Quotient.mk J (P.diagCoord i (ρ g : A))) :
    let hcont' : ∀ i : Fin r, Continuous fun g : G ↦ (peirceDiagChar P hP J hJ ρ i g : R ⧸ J) :=
      fun i ↦ by simpa only [coe_peirceDiagChar_apply] using hcont i
    let D_mod := finDirectSumCharPolyLaw (fun i ↦
      ContinuousCharPolyLaw.ofChar (peirceDiagChar P hP J hJ ρ i) (hcont' i))
    (∀ g : G, D_mod.charPoly g =
        ∏ i : Fin r, (1 - C (Ideal.Quotient.mk J (P.diagCoord i (ρ g : A))) * X)) ∧
      (∀ g : G, D_mod.traceFun g = Ideal.Quotient.mk J (peirceSumTrace P (ρ g : A))) := by
  intro hcont' D_mod
  refine ⟨fun g ↦ (finDirectSumCharPolyLaw_charPoly _ g).trans (Finset.prod_congr rfl fun i _ ↦ ?_),
    fun g ↦ ?_⟩
  · change 1 - C (peirceDiagChar P hP J hJ ρ i g : R ⧸ J) * X = _; rw [coe_peirceDiagChar_apply]
  · rw [finDirectSumCharPolyLaw_traceFun, peirceSumTrace_mod_eq_sum_diagProd P hP J hJ (ρ g : A)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousCharPolyLaw.ofChar_traceFun, coe_peirceDiagChar_apply,
        peirceDiagProdAlgHom_apply]

/-- Pairwise unit-separation predicate for `χ : ι → (G →* Sˣ)`: for `i ≠ j`, some `g : G` makes
`χ i g - χ j g` a unit in `S`. -/
@[expose] def ArePairwiseUnitSeparated {G S ι : Type*} [Group G] [CommRing S]
    (χ : ι → (G →* Sˣ)) : Prop :=
  ∀ i j : ι, i ≠ j → ∃ g : G, IsUnit ((χ i g : S) - (χ j g : S))

private lemma exists_lagrange_separator {G R : Type*} [Group G] [CommRing R] {r : ℕ}
    (J : Ideal R) {χ : Fin r → (G →* (R ⧸ J)ˣ)} (hsep : ArePairwiseUnitSeparated χ) (k : Fin r) :
    ∃ w : MonoidAlgebra R G, ∀ i : Fin r,
      MonoidAlgebra.lift R (R ⧸ J) G ((Units.coeHom (R ⧸ J)).comp (χ i)) w =
        if i = k then 1 else 0 := by
  classical
  let φ := fun i : Fin r ↦ MonoidAlgebra.lift R (R ⧸ J) G ((Units.coeHom (R ⧸ J)).comp (χ i))
  have hS : ∀ s : Finset (Fin r), k ∉ s →
      ∃ w : MonoidAlgebra R G, φ k w = 1 ∧ ∀ j ∈ s, φ j w = 0 := fun s ↦ by
    induction s using Finset.induction with
    | empty => exact fun _ ↦ ⟨1, map_one (φ k), fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert j s _ ih =>
      intro hk
      obtain ⟨w₁, hw₁k, hw₁s⟩ := ih fun h ↦ hk (Finset.mem_insert_of_mem h)
      obtain ⟨g, ⟨v, hv⟩⟩ := hsep k j (fun h ↦ hk (h ▸ Finset.mem_insert_self j s))
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := J) (v⁻¹ : (R ⧸ J)ˣ).val
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := J) (χ j g : R ⧸ J)
      let u := algebraMap R (MonoidAlgebra R G) a *
        (MonoidAlgebra.single g 1 - algebraMap R (MonoidAlgebra R G) b)
      have hev : ∀ i, φ i u = Ideal.Quotient.mk J a * ((χ i g : R ⧸ J) - (χ j g : R ⧸ J)) := by
        intro i; simp only [u, φ, map_mul, map_sub, AlgHom.commutes, MonoidAlgebra.lift_single,
          one_smul, MonoidHom.comp_apply, Units.coeHom_apply]
        change Ideal.Quotient.mk J a * ((χ i g : R ⧸ J) - Ideal.Quotient.mk J b) = _; rw [hb]
      refine ⟨u * w₁, by rw [map_mul, hev k, ha, ← hv, Units.inv_mul, hw₁k, mul_one], fun l hl ↦ ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hls
      · rw [map_mul, hev l, sub_self, mul_zero, zero_mul]
      · rw [map_mul, hw₁s l hls, mul_zero]
  obtain ⟨w, hwk, hws⟩ := hS (Finset.univ.erase k) (Finset.notMem_erase k Finset.univ)
  exact ⟨w, fun i ↦ by
    split_ifs with hik
    · subst hik; exact hwk
    · exact hws i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)⟩

section ConverseReducibility
variable {G R A : Type*} [Group G] [TopologicalSpace G] [CommRing R] [TopologicalSpace R]
  [Ring A] [Algebra R A] {r : ℕ} (P : PeirceSplitting R A (Fin r))
  (hP : IsScalarPeirceDecomposition P) (J : Ideal R) [TopologicalSpace (R ⧸ J)]
  [IsTopologicalRing (R ⧸ J)] (hmk_cont : Continuous (Ideal.Quotient.mk J))
  (ρ : G →* Aˣ) (hspan : Submodule.span R (Set.range fun g : G ↦ (ρ g : A)) = ⊤)
  (D : ContinuousCharPolyLaw G R r) (htrace : ∀ g : G, D.traceFun g = peirceSumTrace P (ρ g : A))
  (χ : Fin r → (G →* (R ⧸ J)ˣ)) (hχ_cont : ∀ i : Fin r, Continuous fun g : G ↦ (χ i g : R ⧸ J))
include hP ρ hspan htrace

/-- **Converse Reducibility-Ideal Theorem from `ContinuousCharPolyLaw` Splitting**
(Bellaïche–Chenevier 2009, Prop. 1.5.1): if `ρ : G →* Aˣ` spans `A` over `R` and its
`ContinuousCharPolyLaw` `D` splits mod `J` into pairwise unit-separated characters, then
`totalReducibilityIdeal P ≤ J`. -/
theorem totalReducibilityIdeal_le_of_charPolyLaw_split (hsep : ArePairwiseUnitSeparated χ)
    (hsplit : D.map (Ideal.Quotient.mk J) hmk_cont =
      finDirectSumCharPolyLaw (fun i ↦ ContinuousCharPolyLaw.ofChar (χ i) (hχ_cont i))) :
    totalReducibilityIdeal P ≤ J := by
  let Φ : MonoidAlgebra R G →ₐ[R] A := MonoidAlgebra.lift R A G ((Units.coeHom A).comp ρ)
  have hΦ_surj : Function.Surjective Φ := fun a ↦
    (Submodule.span_le (p := LinearMap.range Φ.toLinearMap)).mpr
      (by rintro _ ⟨g, rfl⟩; exact ⟨MonoidAlgebra.single g 1, by simp [Φ]⟩)
      (hspan ▸ Submodule.mem_top)
  let φ := fun i : Fin r ↦ MonoidAlgebra.lift R (R ⧸ J) G ((Units.coeHom (R ⧸ J)).comp (χ i))
  have htr_g : ∀ g : G,
      Ideal.Quotient.mk J (peirceSumTrace P (ρ g : A)) = ∑ i : Fin r, (χ i g : R ⧸ J) := fun g ↦ by
    have h1 := congrArg (fun L : ContinuousCharPolyLaw G (R ⧸ J) r ↦ L.traceFun g) hsplit
    rw [show (D.map (Ideal.Quotient.mk J) hmk_cont).traceFun g =
        Ideal.Quotient.mk J (D.traceFun g) by
      change -(((D.charPoly g).map (Ideal.Quotient.mk J)).coeff 1) =
        Ideal.Quotient.mk J (-((D.charPoly g).coeff 1)); rw [Polynomial.coeff_map, map_neg],
      htrace g, finDirectSumCharPolyLaw_traceFun] at h1
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦
      ContinuousCharPolyLaw.ofChar_traceFun (χ i) (hχ_cont i) g)
  have htr_alg : ∀ u : MonoidAlgebra R G,
      Ideal.Quotient.mk J (peirceSumTrace P (Φ u)) = ∑ i : Fin r, φ i u := fun u ↦ by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]
    | single g c =>
      rw [show Φ (MonoidAlgebra.single g c) = c • (ρ g : A) by simp [Φ, MonoidAlgebra.lift_single],
        map_smul, smul_eq_mul, map_mul, htr_g g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, MonoidAlgebra.lift_single, Algebra.smul_def]
  have hker_le : ∀ k : Fin r, ∀ u : MonoidAlgebra R G, Φ u = 0 → φ k u = 0 := fun k u hu ↦ by
    obtain ⟨w, hw⟩ := exists_lagrange_separator J hsep k
    have h0 := htr_alg (u * w); rw [map_mul Φ, hu, zero_mul, map_zero, map_zero] at h0
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by
        rw [map_mul]; change φ i u * MonoidAlgebra.lift R (R ⧸ J) G _ w = _; rw [hw i]; simp [hik])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k))), map_mul] at h0
    change 0 = φ k u * MonoidAlgebra.lift R (R ⧸ J) G _ w at h0
    rw [hw k] at h0; simpa using h0.symm
  have hφ_eq : ∀ k : Fin r, ∀ {u v : MonoidAlgebra R G}, Φ u = Φ v → φ k u = φ k v :=
    fun k {u v} huv ↦ sub_eq_zero.mp <| by
      simpa [map_sub] using hker_le k (u - v) (by rw [map_sub, huv, sub_self])
  let s : A → MonoidAlgebra R G := fun a ↦ Classical.choose (hΦ_surj a)
  have hs : ∀ a : A, Φ (s a) = a := fun a ↦ Classical.choose_spec (hΦ_surj a)
  let ψ : Fin r → (A →ₐ[R] R ⧸ J) := fun k ↦
    ⟨⟨⟨⟨fun a ↦ φ k (s a), (hφ_eq k (by rw [hs, map_one])).trans (map_one (φ k))⟩,
      fun a b ↦ (hφ_eq k (by rw [hs, map_mul, hs, hs])).trans (map_mul (φ k) _ _)⟩,
      hker_le k (s 0) (hs 0),
      fun a b ↦ (hφ_eq k (by rw [hs, map_add, hs, hs])).trans (map_add (φ k) _ _)⟩,
      fun c ↦ (hφ_eq k (by rw [hs, AlgHom.commutes])).trans ((φ k).commutes c)⟩
  have htr_A : ∀ a : A, Ideal.Quotient.mk J (peirceSumTrace P a) = ∑ k : Fin r, ψ k a := fun a ↦ by
    obtain ⟨u, rfl⟩ := hΦ_surj a
    exact (htr_alg u).trans (Finset.sum_congr rfl fun k _ ↦ hφ_eq k (hs (Φ u)).symm)
  rw [totalReducibilityIdeal_le_iff_forall]; intro i j hij; rw [cornerTraceIdeal_le_iff]
  intro x hx y hy
  rw [← Ideal.Quotient.eq_zero_iff_mem, diagCoord_mul_eq_peirceSumTrace hP hx hy, htr_A (x * y)]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [map_mul, show ψ k x = 0 by
      rw [← idem_mul_eq_self_of_mem_corner hx, map_mul, map_mul, mul_right_comm, ← map_mul,
        hP.isCompleteOrthogonalIdempotents.mul_eq_zero_of_ne hij, map_zero, zero_mul], zero_mul]

/-- Field specialization of `totalReducibilityIdeal_le_of_charPolyLaw_split`: when
`IsField (R ⧸ J)`, pairwise distinctness `Pairwise (fun i j ↦ χ i ≠ χ j)` implies
`totalReducibilityIdeal P ≤ J`. -/
theorem totalReducibilityIdeal_le_of_charPolyLaw_split_field (hfield : IsField (R ⧸ J))
    (hdist : Pairwise fun i j ↦ χ i ≠ χ j)
    (hsplit : D.map (Ideal.Quotient.mk J) hmk_cont =
      finDirectSumCharPolyLaw (fun i ↦ ContinuousCharPolyLaw.ofChar (χ i) (hχ_cont i))) :
    totalReducibilityIdeal P ≤ J :=
  totalReducibilityIdeal_le_of_charPolyLaw_split P hP J hmk_cont ρ hspan D htrace χ hχ_cont
    (fun i j hij ↦ by
      obtain ⟨g, hg⟩ : ∃ g : G, χ i g ≠ χ j g := by
        by_contra hall; push Not at hall; exact hdist hij (MonoidHom.ext hall)
      obtain ⟨v, hv⟩ := hfield.mul_inv_cancel (sub_ne_zero.mpr fun h ↦ hg (Units.ext h))
      exact ⟨g, ⟨⟨_, v, hv, (mul_comm _ _).trans hv⟩, rfl⟩⟩) hsplit

end ConverseReducibility
end PeirceQuotientAndDeterminantSplitting

/-! ### 2. Partition Monotonicity and Direct-Product Splitting at `I^{\mathrm{tot}} = 0` -/

section PartitionMonotonicityAndProductSplitting

/-- Refinement relation between block partitions (`p₁` refines `p₂` iff `p₂` coarsens `p₁`). -/
@[expose] def RefinesPartition {ι κ₁ κ₂ : Type*} (p₁ : ι → κ₁) (p₂ : ι → κ₂) : Prop :=
  ∀ i j : ι, p₁ i = p₁ j → p₂ i = p₂ j

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] (P : PeirceSplitting R A ι)

/-- **Monotonicity of Partition Reducibility Ideals**: coarsening decreases
`partitionReducibilityIdeal`, while refining increases it up to `totalReducibilityIdeal`. -/
theorem partitionReducibilityIdeal_le_of_refines {κ₁ κ₂ : Type*} {p₁ : ι → κ₁} {p₂ : ι → κ₂}
    (href : RefinesPartition p₁ p₂) :
    partitionReducibilityIdeal P p₂ ≤ partitionReducibilityIdeal P p₁ :=
  (partitionReducibilityIdeal_le_iff_forall P p₂ _).mpr fun i j hij ↦
    cornerTraceIdeal_le_partitionReducibilityIdeal P p₁ fun h ↦ hij (href i j h)

/-- Any injective partition achieves the full `totalReducibilityIdeal P`. -/
theorem partitionReducibilityIdeal_eq_total_of_injective {κ : Type*} {p : ι → κ}
    (hinj : Function.Injective p) : partitionReducibilityIdeal P p = totalReducibilityIdeal P :=
  le_antisymm (partitionReducibilityIdeal_le_of_refines P fun _ _ h ↦ congrArg p h)
    (partitionReducibilityIdeal_le_of_refines P fun _ _ h ↦ hinj h)

section SplitBot
variable [Fintype ι] (hP : IsScalarPeirceDecomposition P)
include hP

/-- `totalReducibilityIdeal P = ⊥` iff every off-diagonal corner product `x * y` (`i ≠ j`)
vanishes. -/
theorem totalReducibilityIdeal_eq_bot_iff_corner_mul_zero :
    totalReducibilityIdeal P = ⊥ ↔
      ∀ (i j : ι), i ≠ j → ∀ x ∈ peirceCornerSubmodule R P.idem i j,
        ∀ y ∈ peirceCornerSubmodule R P.idem j i, x * y = 0 := by
  rw [eq_bot_iff, totalReducibilityIdeal_le_iff_forall]
  refine ⟨fun h i j hij x hx y hy ↦ ?_, fun h i j hij ↦ (cornerTraceIdeal_le_iff P i j ⊥).mpr
    fun x hx y hy ↦ by rw [h i j hij x hx y hy, map_zero]; exact Ideal.zero_mem ⊥⟩
  have h0 := Ideal.mem_bot.mp (((cornerTraceIdeal_le_iff P i j ⊥).mp (h i j hij)) x hx y hy)
  rw [← idem_mul_eq_self_of_mem_corner (mul_mem_peirceCornerSubmodule hx hy),
    hP.idem_mul_idem_eq i (x * y), h0, map_zero, zero_mul]

/-- In a trace-faithful scalar Peirce GMA, `totalReducibilityIdeal P = ⊥` iff every off-diagonal
Peirce corner submodule `A_{i, j}` (`i ≠ j`) vanishes. -/
theorem peirceCornerSubmodule_eq_bot_of_faithful_total_eq_bot
    (hfaith : IsFaithfulTraceForm (peirceSumTrace P)) :
    totalReducibilityIdeal P = ⊥ ↔
      ∀ (i j : ι), i ≠ j → peirceCornerSubmodule R P.idem i j = ⊥ := by
  refine ⟨fun hbot i j hij ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, fun hzero ↦
    (totalReducibilityIdeal_eq_bot_iff_corner_mul_zero P hP).mpr fun i j hij x hx _ _ ↦ by
      rw [(Submodule.eq_bot_iff _).mp (hzero i j hij) x hx, zero_mul]⟩
  by_contra hx0
  obtain ⟨y, hy, hdiag⟩ := (isFaithfulTraceForm_peirceSumTrace_iff hP).mp hfaith i j x hx hx0
  rw [(totalReducibilityIdeal_eq_bot_iff_corner_mul_zero P hP).mp hbot i j hij x hx y hy,
    map_zero] at hdiag
  exact hdiag rfl

/-- Direct diagonal `R`-algebra projection `A →ₐ[R] (ι → R)` when `totalReducibilityIdeal P = ⊥`. -/
@[expose] def peirceDiagProdAlgHomBot (hbot : totalReducibilityIdeal P = ⊥) : A →ₐ[R] (ι → R) :=
  have h1 : ∀ i, P.diagCoord i 1 = 1 := fun i ↦ by
    rw [← hP.diagCoord_idem_mul_idem i 1, mul_one, hP.isCompleteOrthogonalIdempotents.mul_self i,
      hP.diagCoord_idem i]
  { toFun := fun x i ↦ P.diagCoord i x, map_one' := funext h1
    map_mul' := fun x y ↦ funext fun i ↦ by
      have h := diagCoord_mul_sub_mem_totalReducibilityIdeal hP i x y
      rwa [hbot, Ideal.mem_bot, sub_eq_zero] at h
    map_zero' := funext fun i ↦ map_zero (P.diagCoord i)
    map_add' := fun x y ↦ funext fun i ↦ map_add (P.diagCoord i) x y
    commutes' := fun r ↦ funext fun i ↦ by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1 i, smul_eq_mul, mul_one]; rfl }

/-- **Faithful GMA Direct-Product Splitting**: for faithful `peirceSumTrace P` with
`totalReducibilityIdeal P = ⊥`, `peirceDiagProdAlgHomBot` is an isomorphism `A ≃ₐ[R] (ι → R)`. -/
@[expose] def gmaSplitProductAlgEquiv (hfaith : IsFaithfulTraceForm (peirceSumTrace P))
    (hbot : totalReducibilityIdeal P = ⊥) : A ≃ₐ[R] (ι → R) :=
  AlgEquiv.ofBijective (peirceDiagProdAlgHomBot P hP hbot)
    ⟨fun x y hxy ↦ sub_eq_zero.mp <| eq_zero_of_peirceProj_eq_zero
        hP.isCompleteOrthogonalIdempotents fun i j ↦ by
      by_cases hij : i = j
      · subst hij; have hi : P.diagCoord i x = P.diagCoord i y := congrFun hxy i
        rw [hP.idem_mul_idem_eq i (x - y), map_sub, hi, sub_self, map_zero, zero_mul]
      · exact (Submodule.eq_bot_iff _).mp
          ((peirceCornerSubmodule_eq_bot_of_faithful_total_eq_bot P hP hfaith).mp hbot i j hij) _
          (peirceProjLinearMap_mem_corner hP.isCompleteOrthogonalIdempotents i j (x - y)),
    fun f ↦ ⟨∑ k : ι, algebraMap R A (f k) * P.idem k,
      funext fun i ↦ diagCoord_sum_algebraMap_mul_idem hP f i⟩⟩

end SplitBot
end PartitionMonotonicityAndProductSplitting

/-! ### 3. Polarized GMA Anti-Involutions and Conjugate-Self-Dual Symmetry -/

section PolarizedGmaAntiInvolution

/-- **Polarized GMA Anti-Involution** (Bellaïche–Chenevier 2009, §1.8): an `R`-linear
anti-automorphism `τ : A ≃ₐ[R] Aᵐᵒᵖ` with `τ² = id` permuting the Peirce idempotents of `P` via
an involution `σ : Equiv.Perm ι` (`τ(e_i) = e_{σ i}`). -/
structure PolarizedGmaAntiInvolution {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    (P : PeirceSplitting R A ι) where
  /-- Underlying `R`-algebra anti-automorphism `A ≃ₐ[R] Aᵐᵒᵖ`. -/
  antiEquiv : A ≃ₐ[R] Aᵐᵒᵖ
  /-- Involution `σ : Equiv.Perm ι` on Peirce idempotent indices. -/
  perm : Equiv.Perm ι
  /-- Involutivity `σ (σ i) = i`. -/
  perm_involutive : Function.Involutive perm
  /-- Involutivity `τ(τ(x)) = x`. -/
  antiEquiv_involutive : ∀ x : A, (antiEquiv (antiEquiv x).unop).unop = x
  /-- Idempotent permutation law `τ(e_i) = e_{σ i}`. -/
  map_idem : ∀ i : ι, (antiEquiv (P.idem i)).unop = P.idem (perm i)

namespace PolarizedGmaAntiInvolution
variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] {P : PeirceSplitting R A ι}
  (τ : PolarizedGmaAntiInvolution P)

/-- Automatic diagonal-coordinate equivariance `P.diagCoord (σ i) (τ x) = P.diagCoord i x`. -/
theorem diagCoord_antiEquiv [Fintype ι] (hP : IsScalarPeirceDecomposition P) (i : ι) (x : A) :
    P.diagCoord (τ.perm i) (τ.antiEquiv x).unop = P.diagCoord i x := by
  rw [← hP.diagCoord_idem_mul_idem (τ.perm i) (τ.antiEquiv x).unop,
    show P.idem (τ.perm i) * (τ.antiEquiv x).unop * P.idem (τ.perm i) =
      (τ.antiEquiv (P.idem i * x * P.idem i)).unop by
        rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, τ.map_idem i, mul_assoc],
    hP.idem_mul_idem_eq i x, ← Algebra.smul_def, map_smul, MulOpposite.unop_smul, τ.map_idem i,
    map_smul, hP.diagCoord_idem (τ.perm i), smul_eq_mul, mul_one]

/-- Trace invariance `peirceSumTrace P (τ x) = peirceSumTrace P x`. -/
theorem peirceSumTrace_antiEquiv [Fintype ι] (hP : IsScalarPeirceDecomposition P) (x : A) :
    peirceSumTrace P (τ.antiEquiv x).unop = peirceSumTrace P x := by
  rw [peirceSumTrace_apply, peirceSumTrace_apply]
  exact (Equiv.sum_comp τ.perm (fun k ↦ P.diagCoord k (τ.antiEquiv x).unop)).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ τ.diagCoord_antiEquiv hP i x)

/-- Conversion of `PolarizedGmaAntiInvolution P` to `PeirceAntiInvolution R A ι`. -/
@[expose] def toPeirceAntiInvolution : PeirceAntiInvolution R A ι :=
  ⟨RingHom.id R, τ.antiEquiv.toAlgHom.toRingHom, τ.perm⟩

/-- Compatibility bridge to `ParabolicReducibilityDepth.IsCompatiblePeirceAntiInvolution`. -/
theorem isCompatiblePeirceAntiInvolution [Fintype ι] (hP : IsScalarPeirceDecomposition P) :
    IsCompatiblePeirceAntiInvolution P τ.toPeirceAntiInvolution :=
  ⟨fun _ ↦ rfl, τ.antiEquiv_involutive, fun r x ↦ by
    change (τ.antiEquiv (algebraMap R A r * x)).unop = algebraMap R A r * (τ.antiEquiv x).unop
    rw [← Algebra.smul_def, map_smul, MulOpposite.unop_smul, Algebra.smul_def],
    τ.map_idem, τ.diagCoord_antiEquiv hP⟩

/-- **Corner Isomorphism**: `τ` maps `peirceCornerSubmodule R P.idem i j` `R`-linearly and
isomorphically onto `peirceCornerSubmodule R P.idem (σ j) (σ i)` (Bellaïche–Chenevier §1.8). -/
@[expose] def cornerLinearEquiv (i j : ι) :
    peirceCornerSubmodule R P.idem i j ≃ₗ[R]
      peirceCornerSubmodule R P.idem (τ.perm j) (τ.perm i) :=
  have hinv_t : ∀ k, P.idem k = (τ.antiEquiv (P.idem (τ.perm k))).unop :=
    fun k ↦ (τ.map_idem (τ.perm k) ▸ (congrArg P.idem (τ.perm_involutive k))).symm
  { toFun := fun x ↦ ⟨(τ.antiEquiv x.1).unop, by
      have ⟨hl, hr⟩ := (mem_peirceCornerSubmodule_iff P.idem i j x.1).mp x.2
      exact ⟨by rw [← τ.map_idem j, ← MulOpposite.unop_mul, ← map_mul, hr],
        by rw [← τ.map_idem i, ← MulOpposite.unop_mul, ← map_mul, hl]⟩⟩
    invFun := fun y ↦ ⟨(τ.antiEquiv y.1).unop, by
      have ⟨hl, hr⟩ := (mem_peirceCornerSubmodule_iff P.idem (τ.perm j) (τ.perm i) y.1).mp y.2
      exact ⟨by rw [hinv_t i, ← MulOpposite.unop_mul, ← map_mul, hr],
        by rw [hinv_t j, ← MulOpposite.unop_mul, ← map_mul, hl]⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (by simp), map_smul' := fun _ _ ↦ Subtype.ext (by simp)
    left_inv := fun x ↦ Subtype.ext (τ.antiEquiv_involutive x.1)
    right_inv := fun y ↦ Subtype.ext (τ.antiEquiv_involutive y.1) }

/-- Corner-trace equivariance `cornerTraceIdeal P i j = cornerTraceIdeal P (σ i) (σ j)`. -/
theorem cornerTraceIdeal_perm_eq [Fintype ι] (hP : IsScalarPeirceDecomposition P) (i j : ι) :
    cornerTraceIdeal P i j = cornerTraceIdeal P (τ.perm i) (τ.perm j) := by
  simpa [toPeirceAntiInvolution] using
    map_ringInv_cornerTraceIdeal hP (τ.isCompatiblePeirceAntiInvolution hP) i j

/-- **Conjugate-Self-Dual Corner-Trace Symmetry**: under central trace,
`cornerTraceIdeal P i j = cornerTraceIdeal P (σ j) (σ i)` (Bellaïche–Chenevier §1.8). -/
theorem cornerTraceIdeal_perm_swap [Fintype ι] (hP : IsScalarPeirceDecomposition P)
    (hcent : IsCentralTraceForm (peirceSumTrace P)) (i j : ι) :
    cornerTraceIdeal P i j = cornerTraceIdeal P (τ.perm j) (τ.perm i) :=
  (τ.cornerTraceIdeal_perm_eq hP i j).trans (cornerTraceIdeal_symm hP hcent (τ.perm i) (τ.perm j))

/-- **Invariance of `totalReducibilityIdeal` under `τ`**: `totalReducibilityIdeal P` and its
diagonal kernel `{x | ∀ i, diagCoord i x ∈ totalReducibilityIdeal P}` are `τ`-invariant. -/
theorem totalReducibilityIdeal_invariant [Fintype ι] (hP : IsScalarPeirceDecomposition P) :
    Ideal.map τ.toPeirceAntiInvolution.ringInv (totalReducibilityIdeal P) =
        totalReducibilityIdeal P ∧
      (∀ x : A, (∀ i : ι, P.diagCoord i (τ.antiEquiv x).unop ∈ totalReducibilityIdeal P) ↔
        ∀ i : ι, P.diagCoord i x ∈ totalReducibilityIdeal P) :=
  ⟨map_ringInv_totalReducibilityIdeal (τ.isCompatiblePeirceAntiInvolution hP), fun x ↦
    ⟨fun h i ↦ τ.diagCoord_antiEquiv hP i x ▸ h (τ.perm i),
     fun h i ↦ by rw [← τ.perm_involutive i, τ.diagCoord_antiEquiv hP (τ.perm i) x]; exact h _⟩⟩

end PolarizedGmaAntiInvolution

section MatrixPolarizedInvolutions
variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- Signed-symmetric matrix anti-involution `τ_A(X) = A * Xᵀ * A⁻¹` on `Matrix n n R` for
`A ∈ GL n R` with `Aᵀ = η • A` (`η ∈ Rˣ`). -/
@[expose] def signedMatrixAntiInvolution (A : GL n R) (η : Rˣ) (hA : A.valᵀ = (η : R) • A.val) :
    Matrix n n R ≃ₐ[R] (Matrix n n R)ᵐᵒᵖ :=
  have hinvT : (A⁻¹).valᵀ = ((η⁻¹ : Rˣ) : R) • (A⁻¹).val := by
    have h3 := congrArg ((A⁻¹).val * ·) (show A.val * ((η : R) • (A⁻¹).valᵀ) = 1 by
      rw [Matrix.mul_smul, ← Matrix.smul_mul, ← hA, ← Matrix.transpose_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, transpose_one])
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_one] at h3
    simpa [smul_smul, ← Units.val_mul] using congrArg (((η⁻¹ : Rˣ) : R) • ·) h3
  have hinv : ∀ X : Matrix n n R, A.val * (A.val * Xᵀ * (A⁻¹).val)ᵀ * (A⁻¹).val = X := fun X ↦ by
    rw [transpose_mul, transpose_mul, transpose_transpose, hinvT, hA]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
    rw [← Matrix.mul_assoc A.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  { toFun := fun X ↦ MulOpposite.op (A.val * Xᵀ * (A⁻¹).val)
    invFun := fun Y ↦ A.val * Y.unopᵀ * (A⁻¹).val
    left_inv := hinv, right_inv := fun Y ↦ MulOpposite.unop_injective (hinv Y.unop)
    map_mul' := fun X Y ↦ MulOpposite.unop_injective <| by
      simp only [MulOpposite.unop_op, MulOpposite.unop_mul, transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (A⁻¹).val, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul]
    map_add' := fun _ _ ↦ MulOpposite.unop_injective <| by
      simp [transpose_add, Matrix.mul_add, Matrix.add_mul]
    commutes' := fun r ↦ MulOpposite.unop_injective <| by
      simp only [MulOpposite.unop_op, Algebra.algebraMap_eq_smul_one, transpose_smul, transpose_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]; rfl }

/-- Explicit formula `(signedMatrixAntiInvolution A η hA X).unop = A * Xᵀ * A⁻¹`. -/
@[simp] theorem signedMatrixAntiInvolution_apply (A : GL n R) (η : Rˣ)
    (hA : A.valᵀ = (η : R) • A.val) (X : Matrix n n R) :
    (signedMatrixAntiInvolution A η hA X).unop = A.val * Xᵀ * (A⁻¹).val := rfl

variable (σ : Equiv.Perm n) (hσ : Function.Involutive σ) (d : n → Rˣ)

/-- Monomial matrix in `GL n R` attached to an involution `σ` and weights `d : n → Rˣ`. -/
@[expose] def monomialMatrix : GL n R where
  val := Matrix.of fun r c ↦ if c = σ r then (d r : R) else 0
  inv := Matrix.of fun r c ↦ if c = σ r then ((d (σ r))⁻¹ : Rˣ).val else 0
  val_inv := Matrix.ext fun r c ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ r) (fun _ _ h ↦ by simp [h])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    by_cases hrc : r = c
    · subst hrc; simp [hσ r, Units.mul_inv]
    · simp [hσ r, hrc, Ne.symm hrc]
  inv_val := Matrix.ext fun r c ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ r) (fun _ _ h ↦ by simp [h])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    by_cases hrc : r = c
    · subst hrc; simp [hσ r, Units.inv_mul]
    · simp [hσ r, hrc, Ne.symm hrc]

/-- Monomial symmetry: `d (σ r) = η * d r` implies `(monomialMatrix σ hσ d)ᵀ = η • A`. -/
theorem monomialMatrix_transpose (η : Rˣ) (hd : ∀ r : n, d (σ r) = η * d r) :
    (monomialMatrix σ hσ d).valᵀ = (η : R) • (monomialMatrix σ hσ d).val := Matrix.ext fun r c ↦ by
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, monomialMatrix,
    Matrix.of_apply]
  by_cases hcr : c = σ r
  · subst hcr; simp [hσ r, hd r, Units.val_mul]
  · simp [show r ≠ σ c from fun h ↦ hcr (by rw [h, hσ c]), hcr]

/-- Entrywise formula `(τ_A X)_{r, c} = d(r) d(c)⁻¹ X_{σ c, σ r}` for a monomial matrix. -/
theorem signedMatrixAntiInvolution_monomial_apply (η : Rˣ) (hd : ∀ r : n, d (σ r) = η * d r)
    (X : Matrix n n R) (r c : n) :
    (signedMatrixAntiInvolution (monomialMatrix σ hσ d) η
      (monomialMatrix_transpose σ hσ d η hd) X).unop r c =
      (d r : R) * (((d c)⁻¹ : Rˣ) : R) * X (σ c) (σ r) := by
  rw [signedMatrixAntiInvolution_apply, Matrix.mul_apply, Finset.sum_eq_single (σ c)
    (fun k _ hkc ↦ by
      rw [show ((monomialMatrix σ hσ d)⁻¹).val k c = 0 by
        simp [monomialMatrix, show c ≠ σ k from fun h ↦ hkc (by rw [h, hσ k])], mul_zero])
    (fun hc ↦ False.elim (hc (Finset.mem_univ _))), Matrix.mul_apply, Finset.sum_eq_single (σ r)
    (fun k _ hkr ↦ by
      rw [show (monomialMatrix σ hσ d).val r k = 0 by simp [monomialMatrix, hkr], zero_mul])
    (fun hr ↦ False.elim (hr (Finset.mem_univ _)))]
  change (if σ r = σ r then (d r : R) else 0) * X (σ c) (σ r) *
    (if c = σ (σ c) then ((d (σ (σ c)))⁻¹ : Rˣ).val else 0) = _
  simp only [hσ c, ↓reduceIte]; ring

/-- **Polarized GMA Anti-Involution on Ideal-Array Matrix Subalgebras**: restricts
`signedMatrixAntiInvolution (monomialMatrix σ hσ d)` to any `σ`-symmetric ideal-array GMA. -/
@[expose] def monomialIdealGmaAntiInvolution (L : n → n → Ideal R) (hdiag : ∀ i : n, L i i = ⊤)
    (hmul : ∀ i j k : n, L i j * L j k ≤ L i k) (η : Rˣ) (hd : ∀ r : n, d (σ r) = η * d r)
    (hL_symm : ∀ i j : n, L (σ j) (σ i) = L i j) :
    PolarizedGmaAntiInvolution (idealMatrixPeirce L hdiag hmul) :=
  let τM := signedMatrixAntiInvolution (monomialMatrix σ hσ d) η
    (monomialMatrix_transpose σ hσ d η hd)
  have hmem : ∀ M ∈ idealMatrixSubalgebra L hdiag hmul,
      (τM M).unop ∈ idealMatrixSubalgebra L hdiag hmul := fun M hM r c ↦ by
    rw [signedMatrixAntiInvolution_monomial_apply σ hσ d η hd]
    exact (L r c).mul_mem_left _ (hL_symm r c ▸ hM (σ c) (σ r))
  { antiEquiv :=
      { toFun := fun M ↦ MulOpposite.op ⟨(τM M.1).unop, hmem M.1 M.2⟩
        invFun := fun N ↦ ⟨(τM N.unop.1).unop, hmem N.unop.1 N.unop.2⟩
        left_inv := fun M ↦ Subtype.ext (τM.left_inv M.1)
        right_inv := fun N ↦ MulOpposite.unop_injective (Subtype.ext (τM.left_inv N.unop.1))
        map_mul' := fun M N ↦ MulOpposite.unop_injective <| Subtype.ext <| by
          change (τM (M.1 * N.1)).unop = _; rw [map_mul, MulOpposite.unop_mul]; rfl
        map_add' := fun M N ↦ MulOpposite.unop_injective <| Subtype.ext <| by
          change (τM (M.1 + N.1)).unop = _; rw [map_add, MulOpposite.unop_add]; rfl
        commutes' := fun r ↦ MulOpposite.unop_injective <| Subtype.ext <| by
          change (τM (algebraMap R (Matrix n n R) r)).unop = _; rw [τM.commutes]; rfl }
    perm := σ, perm_involutive := hσ, antiEquiv_involutive := fun M ↦ Subtype.ext (τM.left_inv M.1)
    map_idem := fun i ↦ Subtype.ext <| Matrix.ext fun r c ↦ by
      change (τM (Matrix.single i i (1 : R))).unop r c = Matrix.single (σ i) (σ i) (1 : R) r c
      rw [signedMatrixAntiInvolution_monomial_apply σ hσ d η hd, Matrix.single_apply,
        Matrix.single_apply]
      by_cases hrc : σ i = r ∧ σ i = c
      · rcases hrc with ⟨rfl, rfl⟩; simp [hσ i, ← Units.val_mul]
      · simp [show ¬(i = σ c ∧ i = σ r) from fun ⟨hc, hr⟩ ↦
          hrc ⟨by rw [hr, hσ r], by rw [hc, hσ c]⟩, hrc] }

end MatrixPolarizedInvolutions

/-- **Bridge with `PolarizedDeformationLift` (`CHTGroup` / `IsPolarizedMatrixExtension`)**:
for `c * c = 1`, `IsPolarizedMatrixExtension` induces `signedMatrixAntiInvolution A`, matching
`CHTGroup` conjugation by `c` with `ν(σ) • τ_A(ρ(σ)⁻¹)`. -/
theorem polarizedMatrixExtension_antiInv {G L : Type*} [Group G] [Field L] {n : ℕ}
    {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (hc2 : c * c = 1)
    (ν : G →* Lˣ) (ε : Lˣ) (ρ : H →* GL (Fin n) L) (A : GL (Fin n) L)
    (hpol : IsPolarizedMatrixExtension H hH c ν ε ρ A) :
    let η : Lˣ := -(ε * ν c)
    have hAT : A.valᵀ = (η : L) • A.val := by
      have hmat := ((isPolarizedMatrixExtension_iff_of_sq_eq_one H hH hc2 ν ε ρ A).mp hpol).2.2
      have hνsq : (ν c : L) * (ν c : L) = 1 := by
        simpa [hc2] using (congrArg Units.val (map_mul ν c c)).symm
      have hεsq : (ε : L) * (ε : L) = 1 := by rcases hpol.1 with rfl | rfl <;> simp
      have hmul := congrArg ((η : L) • ·) hmat
      rw [smul_smul, show (η : L) * (η : L) = 1 by
        simp only [η, Units.val_neg, Units.val_mul, neg_mul_neg]
        linear_combination (ε : L) ^ 2 * hνsq + hεsq, one_smul] at hmul
      exact hmul.symm
    let τA := signedMatrixAntiInvolution A η hAT
    (∀ σ : H, (ρ (conjByIndexTwo H hH c σ) : Matrix (Fin n) (Fin n) L) =
        (ν σ.1 : L) • (τA ((ρ σ)⁻¹).val).unop) ∧
      (∀ σ : H,
        ((chtHomOfPolarized H hH hc ν ε ρ A hpol c * chtHomOfPolarized H hH hc ν ε ρ A hpol σ.1 *
          (chtHomOfPolarized H hH hc ν ε ρ A hpol c)⁻¹).mat : Matrix (Fin n) (Fin n) L) =
          (ν σ.1 : L) • (τA ((ρ σ)⁻¹).val).unop) := by
  intro η hAT τA
  have hconj := ((isPolarizedMatrixExtension_iff_of_sq_eq_one H hH hc2 ν ε ρ A).mp hpol).2.1
  refine ⟨fun σ ↦ hconj σ, fun σ ↦ ?_⟩
  rw [show chtHomOfPolarized H hH hc ν ε ρ A hpol c * chtHomOfPolarized H hH hc ν ε ρ A hpol σ.1 *
      (chtHomOfPolarized H hH hc ν ε ρ A hpol c)⁻¹ =
      chtHomOfPolarized H hH hc ν ε ρ A hpol (conjByIndexTwo H hH c σ).1 by
        rw [← map_mul, ← map_inv, ← map_mul]; rfl, chtHomOfPolarized_of_mem]
  exact hconj σ

/-- **Conjugate-Block Pairing of Diagonal Characters**: under `ρ(cAut σ) = ν(σ) • τ(ρ(σ)⁻¹)`,
diagonal characters satisfy `χ_i(cAut σ) = (ν σ mod J) * χ_{τ.perm i}(σ)⁻¹`. -/
theorem polarizedMatrixExtension_diagChar_duality {H R A ι : Type*} [Group H] [CommRing R]
    [Ring A] [Algebra R A] [Fintype ι] (P : PeirceSplitting R A ι)
    (hP : IsScalarPeirceDecomposition P) (τ : PolarizedGmaAntiInvolution P) (J : Ideal R)
    (hJ : totalReducibilityIdeal P ≤ J) (cAut : H →* H) (ν : H →* Rˣ) (ρ : H →* Aˣ)
    (hpol : ∀ σ : H, (ρ (cAut σ) : A) = (ν σ : R) • (τ.antiEquiv (((ρ σ)⁻¹ : Aˣ) : A)).unop)
    (i : ι) (σ : H) :
    peirceDiagChar P hP J hJ ρ i (cAut σ) =
      Units.map (Ideal.Quotient.mk J).toMonoidHom (ν σ) *
        (peirceDiagChar P hP J hJ ρ (τ.perm i) σ)⁻¹ := Units.ext <| by
  rw [Units.val_mul, coe_peirceDiagChar_apply, hpol σ, map_smul, smul_eq_mul, map_mul,
    show P.diagCoord i (τ.antiEquiv (((ρ σ)⁻¹ : Aˣ) : A)).unop =
      P.diagCoord (τ.perm i) (((ρ σ)⁻¹ : Aˣ) : A) by
        rw [← τ.perm_involutive i, τ.diagCoord_antiEquiv hP (τ.perm i), τ.perm_involutive i],
    show (((peirceDiagChar P hP J hJ ρ (τ.perm i) σ)⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) =
      Ideal.Quotient.mk J (P.diagCoord (τ.perm i) (((ρ σ)⁻¹ : Aˣ) : A)) by
        rw [← map_inv (peirceDiagChar P hP J hJ ρ (τ.perm i)), coe_peirceDiagChar_apply, map_inv]]
  rfl

end PolarizedGmaAntiInvolution

/-! ### 4. Ribet / Bellaïche–Chenevier Extension Cocycles and Congruence Length Bounds -/

section RibetExtensionCocycleAndCongruenceBounds

/-- For `Fin 2`, `totalReducibilityIdeal P = cornerTraceIdeal P 0 1 ⊔ cornerTraceIdeal P 1 0`. -/
theorem totalReducibilityIdeal_finTwo_eq_sup {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (P : PeirceSplitting R A (Fin 2)) :
    totalReducibilityIdeal P = cornerTraceIdeal P 0 1 ⊔ cornerTraceIdeal P 1 0 :=
  le_antisymm ((totalReducibilityIdeal_le_iff_forall P _).mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | exact le_sup_left |
        exact le_sup_right)
    (sup_le (cornerTraceIdeal_le_totalReducibilityIdeal P (by decide))
      (cornerTraceIdeal_le_totalReducibilityIdeal P (by decide)))

/-- For `Fin 2` with central trace, `totalReducibilityIdeal P = cornerTraceIdeal P 0 1`. -/
theorem totalReducibilityIdeal_finTwo_eq_zero_one {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (P : PeirceSplitting R A (Fin 2)) (hP : IsScalarPeirceDecomposition P)
    (hcent : IsCentralTraceForm (peirceSumTrace P)) :
    totalReducibilityIdeal P = cornerTraceIdeal P 0 1 := by
  rw [totalReducibilityIdeal_finTwo_eq_sup, cornerTraceIdeal_symm hP hcent 1 0, sup_idem]

/-- Canonical element `P.idem i * x * P.idem j` inside `peirceCornerSubmodule R P.idem i j`. -/
@[expose] def peirceCornerElem {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]
    {P : PeirceSplitting R A ι} (hP : IsScalarPeirceDecomposition P) (i j : ι) (x : A) :
    peirceCornerSubmodule R P.idem i j :=
  ⟨P.idem i * x * P.idem j, peirceProjLinearMap_mem_corner hP.isCompleteOrthogonalIdempotents i j x⟩

/-- **GMA Off-Diagonal Extension Module** `Hom(χ̄₁, χ̄₀) ⊗ (A_{0, 1} / J A_{0, 1})` for a
rank-$2$ GMA representation `ρ : G →* Aˣ` modulo `J ≥ totalReducibilityIdeal P`. -/
@[expose] def GmaExtensionModule {G R A : Type*} [Group G] [CommRing R] [Ring A] [Algebra R A]
    (P : PeirceSplitting R A (Fin 2)) (_hP : IsScalarPeirceDecomposition P)
    (J : Ideal R) (_hJ : totalReducibilityIdeal P ≤ J) (_ρ : G →* Aˣ) : Type _ :=
  peirceCornerSubmodule R P.idem 0 1 ⧸
    (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1)))

namespace GmaExtensionModule
variable {G R A : Type*} [Group G] [CommRing R] [Ring A] [Algebra R A]
  {P : PeirceSplitting R A (Fin 2)} {hP : IsScalarPeirceDecomposition P}
  {J : Ideal R} {hJ : totalReducibilityIdeal P ≤ J} {ρ : G →* Aˣ}

/-- Additive commutative group structure on `GmaExtensionModule`. -/
instance instAddCommGroup : AddCommGroup (GmaExtensionModule P hP J hJ ρ) :=
  inferInstanceAs <| AddCommGroup (_ ⧸ (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1))))

/-- `R ⧸ J`-module structure on `GmaExtensionModule`. -/
instance instModuleQuot : Module (R ⧸ J) (GmaExtensionModule P hP J hJ ρ) :=
  inferInstanceAs <| Module (R ⧸ J)
    (_ ⧸ (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1))))

/-- `R`-module structure on `GmaExtensionModule`. -/
instance instModuleBase : Module R (GmaExtensionModule P hP J hJ ρ) :=
  inferInstanceAs <| Module R (_ ⧸ (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1))))

/-- Twisted `G`-action `g • m = (χ̄₀(g) χ̄₁(g)⁻¹) • m` on `GmaExtensionModule`. -/
instance instDistribMulAction : DistribMulAction G (GmaExtensionModule P hP J hJ ρ) :=
  let act : G → R ⧸ J := fun g ↦
    ((peirceDiagChar P hP J hJ ρ 0 g * (peirceDiagChar P hP J hJ ρ 1 g)⁻¹ : (R ⧸ J)ˣ) : R ⧸ J)
  { smul := fun g x ↦ act g • x
    one_smul := fun x ↦ by
      change act 1 • x = x
      rw [show act 1 = 1 by simp only [act, map_one, inv_one, mul_one, Units.val_one], one_smul]
    mul_smul := fun g h x ↦ by
      change act (g * h) • x = act g • act h • x
      rw [smul_smul, show act (g * h) = act g * act h by
        simp only [act, map_mul, _root_.mul_inv_rev, Units.val_mul]; ring]
    smul_zero := fun g ↦ smul_zero (act g), smul_add := fun g x y ↦ smul_add (act g) x y }

/-- The `G`-action commutes with `R ⧸ J`-scalars on `GmaExtensionModule`. -/
instance instSMulCommClassQuot :
    SMulCommClass G (R ⧸ J) (GmaExtensionModule P hP J hJ ρ) where
  smul_comm g r x := by
    let c : R ⧸ J :=
      ((peirceDiagChar P hP J hJ ρ 0 g * (peirceDiagChar P hP J hJ ρ 1 g)⁻¹ : (R ⧸ J)ˣ) : R ⧸ J)
    change c • (r • x) = r • (c • x); rw [smul_smul, smul_smul, mul_comm]

/-- Canonical quotient map `A_{0, 1} →ₗ[R] GmaExtensionModule P hP J hJ ρ`. -/
@[expose] def mkLinearMap (P : PeirceSplitting R A (Fin 2)) (hP : IsScalarPeirceDecomposition P)
    (J : Ideal R) (hJ : totalReducibilityIdeal P ≤ J) (ρ : G →* Aˣ) :
    peirceCornerSubmodule R P.idem 0 1 →ₗ[R] GmaExtensionModule P hP J hJ ρ :=
  (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1))).mkQ

/-- Surjectivity of `GmaExtensionModule.mkLinearMap`. -/
theorem mkLinearMap_surjective : Function.Surjective (mkLinearMap P hP J hJ ρ) :=
  Submodule.Quotient.mk_surjective _

/-- Scalar compatibility `mkLinearMap (r • a) = (Ideal.Quotient.mk J r) • mkLinearMap a`. -/
theorem mkLinearMap_smul_eq_quot_smul (r : R) (a : peirceCornerSubmodule R P.idem 0 1) :
    mkLinearMap P hP J hJ ρ (r • a) = (Ideal.Quotient.mk J r) • mkLinearMap P hP J hJ ρ a := rfl

/-- Kernel characterization: `mkLinearMap a = 0 ↔ a ∈ J • ⊤`. -/
theorem mkLinearMap_eq_zero_iff (a : peirceCornerSubmodule R P.idem 0 1) :
    mkLinearMap P hP J hJ ρ a = 0 ↔
      a ∈ (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1))) :=
  Submodule.Quotient.mk_eq_zero _

end GmaExtensionModule

section RankTwoCocycle
variable {G R A : Type*} [Group G] [CommRing R] [Ring A] [Algebra R A]
  (P : PeirceSplitting R A (Fin 2)) (hP : IsScalarPeirceDecomposition P)
  (J : Ideal R) (hJ : totalReducibilityIdeal P ≤ J) (ρ : G →* Aˣ)

/-- **GMA Off-Diagonal Extension $1$-Cocycle** (Ribet 1976; Bellaïche–Chenevier 2009, §1.5):
`g ↦ χ̄₁(g)⁻¹ • π₀₁(e₀ ρ(g) e₁)` valued in `GmaExtensionModule P hP J hJ ρ`. -/
@[expose] def gmaExtensionCocycle (g : G) : GmaExtensionModule P hP J hJ ρ :=
  (((peirceDiagChar P hP J hJ ρ 1 g)⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) •
    GmaExtensionModule.mkLinearMap P hP J hJ ρ (peirceCornerElem hP 0 1 (ρ g : A))

/-- **1-Cocycle Law for `gmaExtensionCocycle`**: `c(gh) = c(g) + g • c(h)`. -/
theorem isOneCocycle_gmaExtensionCocycle :
    NumberTheory.IsOneCocycle G (GmaExtensionModule P hP J hJ ρ)
      (gmaExtensionCocycle P hP J hJ ρ) := fun g h ↦ by
  have he := hP.isCompleteOrthogonalIdempotents
  have hmk := congrArg (GmaExtensionModule.mkLinearMap P hP J hJ ρ) (Subtype.ext <| by
    simp only [Submodule.coe_add, SetLike.val_smul, peirceCornerElem, map_mul, Units.val_mul]
    rw [peirce_mul_expand he 0 1 (ρ g : A) (ρ h : A), Fin.sum_univ_two,
      hP.idem_mul_idem_eq 0 (ρ g : A), hP.idem_mul_idem_eq 1 (ρ h : A)]
    congr 1
    · rw [← Algebra.smul_def, Algebra.smul_mul_assoc, ← mul_assoc (P.idem 0),
        ← mul_assoc (P.idem 0), he.mul_self 0]
    · rw [← Algebra.smul_def, Algebra.mul_smul_comm, mul_assoc (P.idem 0 * (ρ g : A)),
        he.mul_self 1] : peirceCornerElem hP 0 1 (ρ (g * h) : A) =
      P.diagCoord 0 (ρ g : A) • peirceCornerElem hP 0 1 (ρ h : A) +
        P.diagCoord 1 (ρ h : A) • peirceCornerElem hP 0 1 (ρ g : A))
  rw [map_add, GmaExtensionModule.mkLinearMap_smul_eq_quot_smul,
    GmaExtensionModule.mkLinearMap_smul_eq_quot_smul] at hmk
  let u₁ := peirceDiagChar P hP J hJ ρ 1; let u₀ := peirceDiagChar P hP J hJ ρ 0
  change (((u₁ (g * h))⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) • _ = _
  rw [hmk, smul_add, smul_smul, smul_smul, map_mul, _root_.mul_inv_rev,
    show (((u₁ h)⁻¹ * (u₁ g)⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) *
        Ideal.Quotient.mk J (P.diagCoord 1 (ρ h : A)) = ((u₁ g)⁻¹ : (R ⧸ J)ˣ) by
      rw [← coe_peirceDiagChar_apply P hP J hJ ρ 1 h, Units.val_mul,
        mul_comm _ ((u₁ h : (R ⧸ J)ˣ) : R ⧸ J), ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul],
    show (((u₁ h)⁻¹ * (u₁ g)⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) *
        Ideal.Quotient.mk J (P.diagCoord 0 (ρ g : A)) =
        (((u₀ g * (u₁ g)⁻¹ : (R ⧸ J)ˣ) : R ⧸ J)) * ((u₁ h)⁻¹ : (R ⧸ J)ˣ) by
      rw [← coe_peirceDiagChar_apply P hP J hJ ρ 0 g]; simp only [Units.val_mul]; ring,
    add_comm, ← smul_smul]; rfl

/-- Canonical cohomology class `[c_ρ] ∈ H¹(G, GmaExtensionModule P hP J hJ ρ)`. -/
@[expose] def gmaExtensionClass :
    NumberTheory.FirstCohomology G (GmaExtensionModule P hP J hJ ρ) :=
  NumberTheory.firstCohomologyMk G (GmaExtensionModule P hP J hJ ρ)
    ⟨gmaExtensionCocycle P hP J hJ ρ, isOneCocycle_gmaExtensionCocycle P hP J hJ ρ⟩

/-- `gmaExtensionClass = 0` iff `gmaExtensionCocycle` is a $1$-coboundary. -/
theorem gmaExtensionClass_eq_zero_iff :
    gmaExtensionClass P hP J hJ ρ = 0 ↔
      gmaExtensionCocycle P hP J hJ ρ ∈
        NumberTheory.oneCoboundaryAddSubgroup G (GmaExtensionModule P hP J hJ ρ) := by
  change (⟨gmaExtensionCocycle P hP J hJ ρ, _⟩ :
      NumberTheory.oneCocycleAddSubgroup G (GmaExtensionModule P hP J hJ ρ)) ∈
      (NumberTheory.firstCohomologyMk G (GmaExtensionModule P hP J hJ ρ)).ker ↔ _
  rw [NumberTheory.ker_firstCohomologyMk_eq_range_coboundaryToOneCocycleHom,
    NumberTheory.range_coboundaryToOneCocycleHom]; rfl

/-- Unipotent corner unit `1 + b ∈ Aˣ` (inverse `1 - b`, since `b * b = 0`) for `b ∈ A_{0, 1}`. -/
@[expose] def unipotentCornerUnit {P : PeirceSplitting R A (Fin 2)}
    (hP : IsScalarPeirceDecomposition P) (b : peirceCornerSubmodule R P.idem 0 1) : Aˣ :=
  have hb2 : b.1 * b.1 = 0 := corner_mul_eq_zero_of_ne
    hP.isCompleteOrthogonalIdempotents (by decide : (1 : Fin 2) ≠ 0) b.2 b.2
  { val := 1 + b.1, inv := 1 - b.1
    val_inv := by rw [(by noncomm_ring : (1 + b.1) * (1 - b.1) = 1 - b.1 * b.1), hb2, sub_zero]
    inv_val := by rw [(by noncomm_ring : (1 - b.1) * (1 + b.1) = 1 - b.1 * b.1), hb2, sub_zero] }

private lemma mkLinearMap_unipotent_conj (b : peirceCornerSubmodule R P.idem 0 1) (x : A) :
    let u := unipotentCornerUnit hP b
    GmaExtensionModule.mkLinearMap P hP J hJ ρ (peirceCornerElem hP 0 1 (u.val * x * u⁻¹.val)) =
      GmaExtensionModule.mkLinearMap P hP J hJ ρ (peirceCornerElem hP 0 1 x) -
        (Ideal.Quotient.mk J (P.diagCoord 0 x) - Ideal.Quotient.mk J (P.diagCoord 1 x)) •
          GmaExtensionModule.mkLinearMap P hP J hJ ρ b := by
  intro u
  have ⟨hbl, hbr⟩ := (mem_peirceCornerSubmodule_iff P.idem 0 1 b.1).mp b.2
  let y : A := P.idem 1 * x * P.idem 0
  have hy : y ∈ peirceCornerSubmodule R P.idem 1 0 :=
    peirceProjLinearMap_mem_corner hP.isCompleteOrthogonalIdempotents 1 0 x
  have hby_diag : P.diagCoord 0 (b.1 * y) ∈ J :=
    (cornerTraceIdeal_le_totalReducibilityIdeal P (by decide : (0 : Fin 2) ≠ 1)).trans hJ
      (diagCoord_mul_mem_cornerTraceIdeal P b.2 hy)
  have hterm_bxb : P.idem 0 * (b.1 * x * b.1) * P.idem 1 = P.diagCoord 0 (b.1 * y) • b.1 := by
    have h1 : (b.1 * y) * b.1 = b.1 * x * b.1 := by
      simp only [y, ← mul_assoc]; rw [hbr, mul_assoc (b.1 * x), hbl]
    have h2 : P.idem 0 * (b.1 * x * b.1) * P.idem 1 = b.1 * x * b.1 := by
      rw [← mul_assoc (P.idem 0), ← mul_assoc (P.idem 0), hbl, mul_assoc (b.1 * x), hbr]
    have hby_eq : b.1 * y = P.diagCoord 0 (b.1 * y) • P.idem 0 := by
      conv_lhs => rw [← idem_mul_eq_self_of_mem_corner (mul_mem_peirceCornerSubmodule b.2 hy)]
      rw [hP.idem_mul_idem_eq 0 (b.1 * y), Algebra.smul_def]
    conv_lhs => rw [h2, ← h1, hby_eq]
    rw [Algebra.smul_mul_assoc, hbl]
  have hterm_xb : P.idem 0 * (x * b.1) * P.idem 1 = P.diagCoord 0 x • b.1 := by
    rw [← mul_assoc (P.idem 0), mul_assoc (P.idem 0 * x), hbr]; conv_lhs => rw [← hbl]
    rw [← mul_assoc, hP.idem_mul_idem_eq 0 x, ← Algebra.smul_def, Algebra.smul_mul_assoc, hbl]
  have hterm_bx : P.idem 0 * (b.1 * x) * P.idem 1 = P.diagCoord 1 x • b.1 := by
    rw [← mul_assoc (P.idem 0), hbl]; conv_lhs => rw [← hbr]
    rw [mul_assoc b.1, mul_assoc b.1, hP.idem_mul_idem_eq 1 x, ← Algebra.smul_def,
      Algebra.mul_smul_comm, hbr]
  rw [show peirceCornerElem hP 0 1 (u.val * x * u⁻¹.val) =
      peirceCornerElem hP 0 1 x - (P.diagCoord 0 x - P.diagCoord 1 x) • b -
        P.diagCoord 0 (b.1 * y) • b from Subtype.ext <| by
      simp only [Submodule.coe_sub, SetLike.val_smul, peirceCornerElem]
      change P.idem 0 * ((1 + b.1) * x * (1 - b.1)) * P.idem 1 = _
      rw [(by noncomm_ring : P.idem 0 * ((1 + b.1) * x * (1 - b.1)) * P.idem 1 =
        P.idem 0 * x * P.idem 1 - P.idem 0 * (x * b.1) * P.idem 1 +
          P.idem 0 * (b.1 * x) * P.idem 1 - P.idem 0 * (b.1 * x * b.1) * P.idem 1),
        hterm_xb, hterm_bx, hterm_bxb, sub_smul]; abel,
    map_sub, map_sub, (GmaExtensionModule.mkLinearMap_eq_zero_iff _).mpr
      (Submodule.smul_mem_smul hby_diag Submodule.mem_top), sub_zero,
    GmaExtensionModule.mkLinearMap_smul_eq_quot_smul, map_sub]

/-- **Coboundary vs. Unipotent Splitting Equivalence**: `gmaExtensionCocycle P hP J hJ ρ` is a
$1$-coboundary iff there exists `b ∈ A_{0, 1}` whose unipotent conjugation `1 + b ∈ Aˣ` kills
the `(0, 1)`-corner of `ρ` modulo `J • A_{0, 1}`. -/
theorem gmaExtensionCocycle_mem_coboundary_iff_unipotent_split :
    gmaExtensionCocycle P hP J hJ ρ ∈
        NumberTheory.oneCoboundaryAddSubgroup G (GmaExtensionModule P hP J hJ ρ) ↔
      ∃ b : peirceCornerSubmodule R P.idem 0 1, ∀ g : G,
        peirceCornerElem hP 0 1 ((unipotentCornerUnit hP b).val * (ρ g : A) *
            (unipotentCornerUnit hP b)⁻¹.val) ∈
          (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1))) := by
  rw [NumberTheory.mem_oneCoboundaryAddSubgroup_iff]
  have hiff_b : ∀ (b : peirceCornerSubmodule R P.idem 0 1) (g : G),
      NumberTheory.principalOneCoboundary G (GmaExtensionModule.mkLinearMap P hP J hJ ρ b) g =
          gmaExtensionCocycle P hP J hJ ρ g ↔
        peirceCornerElem hP 0 1 ((unipotentCornerUnit hP b).val * (ρ g : A) *
            (unipotentCornerUnit hP b)⁻¹.val) ∈
          (J • (⊤ : Submodule R (peirceCornerSubmodule R P.idem 0 1))) := fun b g ↦ by
    let m := GmaExtensionModule.mkLinearMap P hP J hJ ρ b
    let u₁ := peirceDiagChar P hP J hJ ρ 1 g; let u₀ := peirceDiagChar P hP J hJ ρ 0 g
    let d := Ideal.Quotient.mk J (P.diagCoord 0 (ρ g : A)) -
      Ideal.Quotient.mk J (P.diagCoord 1 (ρ g : A))
    rw [← GmaExtensionModule.mkLinearMap_eq_zero_iff (hP := hP) (hJ := hJ) (ρ := ρ),
      mkLinearMap_unipotent_conj P hP J hJ ρ b (ρ g : A), sub_eq_zero,
      show NumberTheory.principalOneCoboundary G m g = ((u₁⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) • (d • m) by
        rw [NumberTheory.principalOneCoboundary_apply, smul_smul]
        change ((u₀ * u₁⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) • m - m = _
        rw [show ((u₁⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) * d = ((u₀ * u₁⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) - 1 by
          dsimp only [d]; rw [← coe_peirceDiagChar_apply P hP J hJ ρ 0 g,
            ← coe_peirceDiagChar_apply P hP J hJ ρ 1 g]
          change ((u₁⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) * ((u₀ : R ⧸ J) - (u₁ : R ⧸ J)) = _
          rw [mul_sub, mul_comm _ (u₀ : R ⧸ J), ← Units.val_mul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one], sub_smul, one_smul]]
    change ((u₁⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) • (d • m) =
        ((u₁⁻¹ : (R ⧸ J)ˣ) : R ⧸ J) •
          GmaExtensionModule.mkLinearMap P hP J hJ ρ (peirceCornerElem hP 0 1 (ρ g : A)) ↔ _
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hmul := congrArg (((u₁ : (R ⧸ J)ˣ) : R ⧸ J) • ·) h
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
      smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul] at hmul
    exact hmul.symm
  exact ⟨fun ⟨m, hm⟩ ↦ let ⟨b, hb⟩ := GmaExtensionModule.mkLinearMap_surjective m
      ⟨b, fun g ↦ (hiff_b b g).mp (hb ▸ congrFun hm g)⟩,
    fun ⟨b, hb⟩ ↦
      ⟨GmaExtensionModule.mkLinearMap P hP J hJ ρ b, funext fun g ↦ (hiff_b b g).mpr (hb g)⟩⟩

/-- **Algebraic Obstruction to Splitting**: if `ρ : G →* Aˣ` spans `A` over `R` and
`gmaExtensionCocycle` is a coboundary, then `cornerTraceIdeal P 0 1 ≤ J * cornerTraceIdeal P 0 1`.
-/
theorem cornerTraceIdeal_le_mul_of_coboundary
    (hspan : Submodule.span R (Set.range fun g : G ↦ (ρ g : A)) = ⊤)
    (hcob : gmaExtensionCocycle P hP J hJ ρ ∈
      NumberTheory.oneCoboundaryAddSubgroup G (GmaExtensionModule P hP J hJ ρ)) :
    cornerTraceIdeal P 0 1 ≤ J * cornerTraceIdeal P 0 1 := by
  obtain ⟨b, hb⟩ := (gmaExtensionCocycle_mem_coboundary_iff_unipotent_split P hP J hJ ρ).mp hcob
  let u := unipotentCornerUnit hP b
  let F : A →ₗ[R] GmaExtensionModule P hP J hJ ρ :=
    ⟨⟨fun x ↦ GmaExtensionModule.mkLinearMap P hP J hJ ρ
        (peirceCornerElem hP 0 1 (u.val * x * u⁻¹.val)), fun x y ↦ by
      rw [← map_add]; congr 1; exact Subtype.ext <| by
        simp only [Submodule.coe_add, peirceCornerElem]; noncomm_ring⟩, fun r x ↦ by
      simp only [RingHom.id_apply]; rw [← map_smul]; congr 1; exact Subtype.ext <| by
        simp only [SetLike.val_smul, peirceCornerElem, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc]⟩
  have hF_zero : ∀ x : A, F x = 0 := fun x ↦
    (Submodule.span_le (p := LinearMap.ker F)).mpr (by
      rintro _ ⟨g, rfl⟩; exact (GmaExtensionModule.mkLinearMap_eq_zero_iff _).mpr (hb g))
      (hspan ▸ Submodule.mem_top)
  rw [cornerTraceIdeal_le_iff]; intro x hx y hy
  let evalY : peirceCornerSubmodule R P.idem 0 1 →ₗ[R] R :=
    ⟨⟨fun a ↦ P.diagCoord 0 (a.1 * y), fun _ _ ↦ by simp [add_mul]⟩,
      fun _ _ ↦ by simp [Algebra.smul_mul_assoc]⟩
  exact (Submodule.smul_le (P := Submodule.comap evalY (J * cornerTraceIdeal P 0 1))).mpr
    (fun r hr a _ ↦ by
      change P.diagCoord 0 ((r • a.1) * y) ∈ J * cornerTraceIdeal P 0 1
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_mul hr (diagCoord_mul_mem_cornerTraceIdeal P a.2 hy))
    ((GmaExtensionModule.mkLinearMap_eq_zero_iff (hP := hP) (hJ := hJ) (ρ := ρ) ⟨x, hx⟩).mp <| by
      rw [show (⟨x, hx⟩ : peirceCornerSubmodule R P.idem 0 1) =
          peirceCornerElem hP 0 1 (u.val * (u⁻¹.val * x * u.val) * u⁻¹.val) from Subtype.ext <| by
        change x = P.idem 0 * (u.val * (u⁻¹.val * x * u.val) * u⁻¹.val) * P.idem 1
        rw [show u.val * (u⁻¹.val * x * u.val) * u⁻¹.val = x by
          rw [← mul_assoc u.val, ← mul_assoc u.val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            one_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one],
          idem_mul_eq_self_of_mem_corner hx]]
      exact hF_zero (u⁻¹.val * x * u.val))

/-- **Non-Split Extension Guarantee**: whenever `ρ : G →* Aˣ` spans `A` over `R` and
`¬ cornerTraceIdeal P 0 1 ≤ J * cornerTraceIdeal P 0 1`, `gmaExtensionClass P hP J hJ ρ ≠ 0`. -/
theorem gmaExtensionClass_ne_zero_of_not_le_mul
    (hspan : Submodule.span R (Set.range fun g : G ↦ (ρ g : A)) = ⊤)
    (hnot : ¬ cornerTraceIdeal P 0 1 ≤ J * cornerTraceIdeal P 0 1) :
    gmaExtensionClass P hP J hJ ρ ≠ 0 := fun hzero ↦
  hnot (cornerTraceIdeal_le_mul_of_coboundary P hP J hJ ρ hspan
    ((gmaExtensionClass_eq_zero_iff P hP J hJ ρ).mp hzero))

/-- **Local-Ring Non-Split Extension Guarantee (Nakayama)**: over local `(R, 𝔪)` with finitely
generated `cornerTraceIdeal P 0 1 ≰ 𝔪 ^ k` and proper `J ≥ totalReducibilityIdeal P`,
`gmaExtensionClass ≠ 0`. -/
theorem gmaExtensionClass_ne_zero_of_local_not_le_pow [IsLocalRing R] (hJ_ne : J ≠ ⊤)
    (hspan : Submodule.span R (Set.range fun g : G ↦ (ρ g : A)) = ⊤)
    (hfg : (cornerTraceIdeal P 0 1).FG) {k : ℕ}
    (hnot : ¬ cornerTraceIdeal P 0 1 ≤ IsLocalRing.maximalIdeal R ^ k) :
    gmaExtensionClass P hP J hJ ρ ≠ 0 :=
  gmaExtensionClass_ne_zero_of_not_le_mul P hP J hJ ρ hspan fun hle ↦ hnot <| by
    have hbot : cornerTraceIdeal P 0 1 = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson J (cornerTraceIdeal P 0 1) hfg
        (by rwa [smul_eq_mul]) ((IsLocalRing.le_maximalIdeal hJ_ne).trans
          (Ideal.jacobson_bot (R := R) ▸
            IsLocalRing.jacobson_eq_maximalIdeal (R := R) ⊥ bot_ne_top).ge)
    rw [hbot]; exact bot_le

end RankTwoCocycle

/-- **DVR Uniformizer-Power Non-Split Extension Guarantee**: over a DVR `O` with
`cornerTraceIdeal P 0 1 = Ideal.span {ϖ ^ m}` (`Irreducible ϖ`), `O ⧸ cornerTraceIdeal P 0 1` has
exact length `m` and `gmaExtensionClass ≠ 0` modulo any proper `J ≥ totalReducibilityIdeal P`. -/
theorem gmaExtensionClass_ne_zero_of_dvr_pow {G O A : Type*} [Group G] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Ring A] [Algebra O A] (P : PeirceSplitting O A (Fin 2))
    (hP : IsScalarPeirceDecomposition P) {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    (hI : cornerTraceIdeal P 0 1 = Ideal.span {ϖ ^ m})
    (J : Ideal O) (hJ_ne : J ≠ ⊤) (hJ : totalReducibilityIdeal P ≤ J) (ρ : G →* Aˣ)
    (hspan : Submodule.span O (Set.range fun g : G ↦ (ρ g : A)) = ⊤) :
    Module.length O (O ⧸ cornerTraceIdeal P 0 1) = (m : ℕ∞) ∧
      gmaExtensionClass P hP J hJ ρ ≠ 0 :=
  ⟨hI ▸ (Ring.ord_eq_addVal (ϖ ^ m)).trans (by rw [addVal_pow, addVal_uniformizer hϖ]; simp),
    gmaExtensionClass_ne_zero_of_not_le_mul P hP J hJ ρ hspan fun hle ↦
      pow_ne_zero m hϖ.ne_zero <| Ideal.mem_bot.mp <|
        (Submodule.eq_bot_of_le_smul_of_le_jacobson J (Ideal.span {ϖ ^ m}) ⟨{ϖ ^ m}, by simp⟩
          (by rwa [smul_eq_mul, ← hI]) ((IsLocalRing.le_maximalIdeal hJ_ne).trans
            (Ideal.jacobson_bot (R := O) ▸
              IsLocalRing.jacobson_eq_maximalIdeal (R := O) ⊥ bot_ne_top).ge)) ▸
          Ideal.mem_span_singleton_self (ϖ ^ m)⟩

/-- **DVR GMA Reducibility-Length Bridge to `Automorphic.dvr_gma_congruence_length_le`**:
bounds `Module.length O (O ⧸ totalReducibilityIdeal P)` and
`Module.length O (O ⧸ cornerTraceIdeal P 0 1)` by the sum of divisible block relation-kernel
lengths. -/
theorem dvr_gma_reducibility_length_le_of_block_relations {O A J : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Ring A] [Algebra O A] [Fintype J]
    (P : PeirceSplitting O A (Fin 2)) (d : J → ℕ)
    (ψ : ∀ j, A →ₐ[O] Matrix (Fin (d j)) (Fin (d j)) O) (hψ : ∀ j, Function.Surjective (ψ j))
    (g : ℕ) (Rel : Submodule A (Fin g → A))
    (hI : ∀ (n : ℕ) (θ : Fin n → Fin g → Fin g → A), (∀ k p, θ k p ∈ Rel) →
      ∀ m : Fin n →₀ ℕ,
        (∏ j, Matrix.det (Matrix.of fun (pa qb : Fin g × Fin (d j)) ↦
          ∑ k, (MvPolynomial.X k : MvPolynomial (Fin n) O) *
            MvPolynomial.C (ψ j (θ k pa.1 qb.1) pa.2 qb.2))).coeff m ∈ cornerTraceIdeal P 0 1) :
    Module.length O (O ⧸ totalReducibilityIdeal P) ≤
        Module.length O (O ⧸ cornerTraceIdeal P 0 1) ∧
      Module.length O (O ⧸ cornerTraceIdeal P 0 1) ≤
        ∑ j, Module.length O ↥(⨅ θ ∈ Rel, LinearMap.ker
          (∑ q : Fin g, (Automorphic.matDvrDivMod (ψ j (θ q))).comp
            (LinearMap.proj q : (Fin g → Automorphic.DvrDivMod O (d j)) →ₗ[O]
              Automorphic.DvrDivMod O (d j)))) :=
  let hle := cornerTraceIdeal_le_totalReducibilityIdeal P (by decide : (0 : Fin 2) ≠ 1)
  ⟨Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle),
    Automorphic.dvr_gma_congruence_length_le O A J d ψ hψ g Rel (cornerTraceIdeal P 0 1) hI⟩

/-- **Cohomology-Class Invariance of `Automorphic.IsGreenbergAdjointCocycle`**: adding a locally
constant principal $1$-coboundary `g ↦ g • Y - Y` preserves `IsGreenbergAdjointCocycle`. -/
theorem isGreenbergAdjointCocycle_add_principalOneCoboundary {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {r : ℕ}
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ₀ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) ℤ_[ℓ])
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (c : Field.absoluteGaloisGroup E → Automorphic.AdjointDivMod ℓ ρ₀)
    (hc : Automorphic.IsGreenbergAdjointCocycle ℓ S_ram ρ₀ χ_ord c)
    (Y : Automorphic.AdjointDivMod ℓ ρ₀)
    (hlc : IsLocallyConstant
      (NumberTheory.principalOneCoboundary (Field.absoluteGaloisGroup E) Y)) :
    Automorphic.IsGreenbergAdjointCocycle ℓ S_ram ρ₀ χ_ord
      (c + NumberTheory.principalOneCoboundary (Field.absoluteGaloisGroup E) Y) := by
  rw [Automorphic.isGreenbergAdjointCocycle_def] at hc ⊢
  refine ⟨hc.1.add (NumberTheory.isOneCocycle_principalOneCoboundary Y),
    (hc.2.1.prodMk hlc).comp (fun p ↦ p.1 + p.2), fun v hv hℓ τ ↦ ?_, fun v hℓ τ u hu hχ ↦ ?_⟩
  · obtain ⟨Y₀, hY₀⟩ := hc.2.2.1 v hv hℓ τ
    exact ⟨Y₀ + Y, fun g hg ↦ by
      simp only [Pi.add_apply, NumberTheory.principalOneCoboundary_apply, smul_add, ← hY₀ g hg]
      abel⟩
  · obtain ⟨Y₀, hup, hdiag⟩ := hc.2.2.2 v hℓ τ u hu hχ
    have hdiff : ∀ g,
        (c + NumberTheory.principalOneCoboundary (Field.absoluteGaloisGroup E) Y)
          (Automorphic.localGalHom v τ g) -
          (Automorphic.localGalHom v τ g • (Y₀ + Y) - (Y₀ + Y)) =
        c (Automorphic.localGalHom v τ g) - (Automorphic.localGalHom v τ g • Y₀ - Y₀) := fun g ↦ by
      simp only [Pi.add_apply, NumberTheory.principalOneCoboundary_apply, smul_add]; abel
    exact ⟨Y₀ + Y, fun g i j hij ↦ hdiff g ▸ hup g i j hij, fun g hg i ↦ hdiff g ▸ hdiag g hg i⟩

/-- **Hida–Bellaïche–Chenevier GMA Reducibility-to-Selmer Bound and Nontriviality**:
for any reducibility ideal `I_red ≥ hidaCongruenceIdeal ℤ_[ℓ] T lam`,
`Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ I_red)` is bounded above by the length of
`Automorphic.greenbergAdjointSelmer`; when `1 ∉ hidaCongruenceIdeal`, the Selmer module is
nontrivial and yields a non-coboundary cocycle in `Automorphic.greenbergAdjointCocycleSubmodule`. -/
theorem hida_gma_reducibility_selmer_bound_and_nontriviality
    (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (T : Type*) [CommRing T] [IsReduced T] [Algebra ℤ_[ℓ] T] [Module.Free ℤ_[ℓ] T]
    [Module.Finite ℤ_[ℓ] T] (lam : T →ₐ[ℤ_[ℓ]] ℤ_[ℓ]) {r : ℕ} (hr : 1 ≤ r) (hrℓ : ¬ ℓ ∣ r)
    (S_ram : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (ρ : Field.absoluteGaloisGroup E →* Matrix.GeneralLinearGroup (Fin r) T)
    (χ_ord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), (ℓ : 𝓞 E) ∈ v.asIdeal →
      Fin r → Field.absoluteGaloisGroup (v.adicCompletion E) →* (ZMod ℓ)ˣ)
    (hcont : ∀ (n : ℕ) (i j : Fin r), IsLocallyConstant fun g : Field.absoluteGaloisGroup E ↦
      Submodule.Quotient.mk
        (p := LinearMap.range (LinearMap.lsmul ℤ_[ℓ] T ((ℓ : ℤ_[ℓ]) ^ n))) ((ρ g).1 i j))
    (hgen : Algebra.adjoin ℤ_[ℓ]
      (Set.range fun g : Field.absoluteGaloisGroup E ↦ Matrix.trace (ρ g).1) = ⊤)
    (hirr : Submodule.span (ZMod ℓ) (Set.range fun g : Field.absoluteGaloisGroup E ↦
      (ρ g).1.map ((PadicInt.toZMod (p := ℓ)).comp lam.toRingHom)) = ⊤)
    (hunr : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)),
      v ∉ S_ram → (ℓ : 𝓞 E) ∉ v.asIdeal →
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∀ g ∈ TauCeti.inertiaSubgroup (v.adicCompletion E), ρ (Automorphic.localGalHom v τ g) = 1)
    (hord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hv : (ℓ : 𝓞 E) ∈ v.asIdeal),
      (∀ i j : Fin r, i ≠ j → χ_ord v hv i ≠ χ_ord v hv j) ∧
      ∀ (τ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E)),
      ∃ (u : Matrix.GeneralLinearGroup (Fin r) T)
        (χ_inert : Fin r → TauCeti.inertiaSubgroup (v.adicCompletion E) →* ℤ_[ℓ]ˣ),
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i j : Fin r, i < j →
          (u⁻¹ * ρ (Automorphic.localGalHom v τ g) * u).1 i j = 0) ∧
        (∀ g : Field.absoluteGaloisGroup (v.adicCompletion E), ∀ i : Fin r,
          (PadicInt.toZMod (lam ((u⁻¹ * ρ (Automorphic.localGalHom v τ g) * u).1 i i)) : ZMod ℓ) =
            ((χ_ord v hv i g : (ZMod ℓ)ˣ) : ZMod ℓ)) ∧
        (∀ g : TauCeti.inertiaSubgroup (v.adicCompletion E), ∀ i : Fin r,
          (u⁻¹ * ρ (Automorphic.localGalHom v τ g.1) * u).1 i i =
            algebraMap ℤ_[ℓ] T ((χ_inert i g : ℤ_[ℓ]ˣ) : ℤ_[ℓ])))
    (I_red : Ideal ℤ_[ℓ]) (hI_red : Automorphic.hidaCongruenceIdeal ℤ_[ℓ] T lam ≤ I_red) :
    Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ I_red) ≤
        Module.length ℤ_[ℓ]
          (Automorphic.greenbergAdjointSelmer E ℓ S_ram
            (Automorphic.specializeGL lam.toRingHom ρ) χ_ord) ∧
      ((1 : ℤ_[ℓ]) ∉ Automorphic.hidaCongruenceIdeal ℤ_[ℓ] T lam →
        Nontrivial (Automorphic.greenbergAdjointSelmer E ℓ S_ram
          (Automorphic.specializeGL lam.toRingHom ρ) χ_ord) ∧
        ∃ c ∈ Automorphic.greenbergAdjointCocycleSubmodule ℓ S_ram
            (Automorphic.specializeGL lam.toRingHom ρ) χ_ord,
          c ∉ NumberTheory.oneCoboundarySubmodule ℤ_[ℓ] (Field.absoluteGaloisGroup E)
            (Automorphic.AdjointDivMod ℓ (Automorphic.specializeGL lam.toRingHom ρ))) := by
  refine ⟨(Module.length_le_of_surjective (Submodule.factor hI_red)
      (Submodule.factor_surjective hI_red)).trans
    (Automorphic.hida_bellaiche_chenevier_congruence_ideal_selmer E ℓ hℓ T lam hr hrℓ S_ram ρ
      χ_ord hcont hgen hirr hunr hord), fun hcong ↦ ?_⟩
  have hnot_sub := mt Module.length_eq_zero_iff.mpr (ne_of_gt <|
    Automorphic.hida_congruence_selmer_lower_bound_of_pow_not_mem E ℓ hℓ T lam hr hrℓ S_ram ρ
      χ_ord hcont hgen hirr hunr hord (by simpa using hcong : ((ℓ : ℤ_[ℓ]) ^ 0) ∉ _))
  obtain ⟨q, hq_ne⟩ : ∃ q : Automorphic.greenbergAdjointSelmer E ℓ S_ram
      (Automorphic.specializeGL lam.toRingHom ρ) χ_ord, q ≠ 0 := by
    by_contra hall; push Not at hall; exact hnot_sub ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨⟨⟨Submodule.Quotient.mk ⟨c, hc⟩, 0, hq_ne⟩⟩, c, hc,
    fun hcob ↦ hq_ne ((Submodule.Quotient.mk_eq_zero _).mpr hcob)⟩

end RibetExtensionCocycleAndCongruenceBounds

/-! ### 5. Concrete Non-Vacuous Witnesses and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- Rank-$2$ upper-Iwahori ideal array `L_{0, 0} = L_{1, 1} = L_{0, 1} = ⊤`, `L_{1, 0} = (ϖ)`. -/
@[expose] def rankTwoIwahoriIdealArray {R : Type*} [CommRing R] (ϖ : R) (i j : Fin 2) : Ideal R :=
  if i = 1 ∧ j = 0 then Ideal.span {ϖ} else ⊤

/-- Rank-$2$ GMA subalgebra `((R, R), ((ϖ), R))` inside `Matrix (Fin 2) (Fin 2) R`. -/
abbrev rankTwoIwahoriSubalgebra (R : Type*) [CommRing R] (ϖ : R) :
    Subalgebra R (Matrix (Fin 2) (Fin 2) R) :=
  idealMatrixSubalgebra (rankTwoIwahoriIdealArray ϖ)
    (fun i ↦ by fin_cases i <;> simp [rankTwoIwahoriIdealArray])
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rankTwoIwahoriIdealArray])

/-- Canonical scalar Peirce splitting on `rankTwoIwahoriSubalgebra R ϖ`. -/
@[expose] def rankTwoIwahoriPeirce (R : Type*) [CommRing R] (ϖ : R) :
    PeirceSplitting R (rankTwoIwahoriSubalgebra R ϖ) (Fin 2) :=
  idealMatrixPeirce (rankTwoIwahoriIdealArray ϖ)
    (fun i ↦ by fin_cases i <;> simp [rankTwoIwahoriIdealArray])
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rankTwoIwahoriIdealArray])

/-- Exact ideals `cornerTraceIdeal 0 1 = totalReducibilityIdeal = (ϖ)` for
`rankTwoIwahoriPeirce`. -/
theorem rankTwoIwahoriPeirce_ideals {R : Type*} [CommRing R] (ϖ : R) :
    cornerTraceIdeal (rankTwoIwahoriPeirce R ϖ) 0 1 = Ideal.span {ϖ} ∧
      totalReducibilityIdeal (rankTwoIwahoriPeirce R ϖ) = Ideal.span {ϖ} := by
  have h01 : cornerTraceIdeal (rankTwoIwahoriPeirce R ϖ) 0 1 = Ideal.span {ϖ} := by
    rw [rankTwoIwahoriPeirce, cornerTraceIdeal_idealMatrixPeirce]; simp [rankTwoIwahoriIdealArray]
  exact ⟨h01, (totalReducibilityIdeal_finTwo_eq_zero_one (rankTwoIwahoriPeirce R ϖ)
    (isScalarPeirceDecomposition_idealMatrixPeirce _ _ _)
    (peirceSumTrace_idealMatrixPeirce_comm _ _ _)).trans h01⟩

/-- Canonical polarized anti-involution on `rankTwoIwahoriSubalgebra R ϖ` (`σ = Equiv.swap 0 1`). -/
@[expose] def rankTwoIwahoriAntiInvolution (R : Type*) [CommRing R] (ϖ : R) :
    PolarizedGmaAntiInvolution (rankTwoIwahoriPeirce R ϖ) :=
  monomialIdealGmaAntiInvolution (Equiv.swap 0 1) (fun i ↦ Equiv.swap_apply_self 0 1 i) (fun _ ↦ 1)
    (rankTwoIwahoriIdealArray ϖ)
    (fun i ↦ by fin_cases i <;> simp [rankTwoIwahoriIdealArray])
    (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rankTwoIwahoriIdealArray])
    1 (fun _ ↦ by simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [rankTwoIwahoriIdealArray])

/-- **Concrete Rank-$2$ DVR GMA Witness over `ℤ_(5)`**: `O = Localization.AtPrime (span {5})`
with uniformizer `ϖ = algebraMap ℤ O 5` yields a DVR GMA with `cornerTraceIdeal 0 1 = (ϖ) < ⊤`,
length `1`, polarized anti-involution `σ = Equiv.swap 0 1`, and an explicit non-coboundary Ribet
$1$-cocycle modulo `ϖ`. -/
theorem rankTwoDvrGmaWitness_z5 :
    let P5 : Ideal ℤ := Ideal.span {(5 : ℤ)}
    have _ : P5.IsPrime := (Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
    let O := Localization.AtPrime P5
    let ϖ : O := algebraMap ℤ O 5
    let P := rankTwoIwahoriPeirce O ϖ
    let hP : IsScalarPeirceDecomposition P := isScalarPeirceDecomposition_idealMatrixPeirce _ _ _
    let htot : totalReducibilityIdeal P ≤ Ideal.span {ϖ} := (rankTwoIwahoriPeirce_ideals ϖ).2.le
    IsDiscreteValuationRing O ∧ Irreducible ϖ ∧ cornerTraceIdeal P 0 1 = Ideal.span {ϖ} ∧
      Ideal.span {ϖ} < ⊤ ∧ Module.length O (O ⧸ cornerTraceIdeal P 0 1) = 1 ∧
      (rankTwoIwahoriAntiInvolution O ϖ).perm = Equiv.swap 0 1 ∧
      gmaExtensionCocycle P hP (Ideal.span {ϖ}) htot (MonoidHom.id _) ∉
        NumberTheory.oneCoboundaryAddSubgroup (rankTwoIwahoriSubalgebra O ϖ)ˣ
          (GmaExtensionModule P hP (Ideal.span {ϖ}) htot (MonoidHom.id _)) ∧
      gmaExtensionClass P hP (Ideal.span {ϖ}) htot (MonoidHom.id _) ≠ 0 := by
  intro P5 hP5_prime O ϖ P hP htot
  have _ : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
      (fun h ↦ (by decide : (5 : ℤ) ≠ 0) (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self 5))) O
  have hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P5), Ideal.map_span, Set.image_singleton]
  have hϖ_irr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hmax
  have hspan_lt : Ideal.span {ϖ} < ⊤ :=
    hmax ▸ lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal O).ne_top
  obtain ⟨u2, hu2⟩ : IsUnit (algebraMap ℤ O 2) :=
    IsLocalization.map_units (S := O) (M := P5.primeCompl)
      ⟨2, fun h2 ↦ by have := Ideal.mem_span_singleton.mp h2; omega⟩
  have hspan_A : Submodule.span O (Set.range fun u : (rankTwoIwahoriSubalgebra O ϖ)ˣ ↦
      (u : rankTwoIwahoriSubalgebra O ϖ)) = ⊤ := by
    have hPidem : ∀ i : Fin 2, (P.idem i).1 = Matrix.single i i (1 : O) := fun _ ↦ rfl
    let e01 : peirceCornerSubmodule O P.idem 0 1 :=
      ⟨⟨Matrix.single 0 1 1,
        single_mem_idealMatrixSubalgebra _ _ _ (by simp [rankTwoIwahoriIdealArray])⟩,
        ⟨Subtype.ext (by simp [hPidem, Matrix.single_mul_single_same]),
         Subtype.ext (by simp [hPidem, Matrix.single_mul_single_same])⟩⟩
    let e10 : rankTwoIwahoriSubalgebra O ϖ :=
      ⟨Matrix.single 1 0 ϖ,
        single_mem_idealMatrixSubalgebra _ _ _ (by simp [rankTwoIwahoriIdealArray])⟩
    have he10 : e10 * e10 = 0 := Subtype.ext <|
      Matrix.single_mul_single_of_ne ϖ (1 : Fin 2) 0 1 (by decide) ϖ
    let g2 : (rankTwoIwahoriSubalgebra O ϖ)ˣ := ⟨1 + e10, 1 - e10,
      by rw [mul_sub, mul_one, add_mul, one_mul, he10, add_zero, add_sub_cancel_right],
      by rw [mul_add, mul_one, sub_mul, one_mul, he10, sub_zero, sub_add_cancel]⟩
    let g3 : (rankTwoIwahoriSubalgebra O ϖ)ˣ :=
      ⟨⟨Matrix.diagonal ![((u2 : O)), 1], fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [rankTwoIwahoriIdealArray]⟩,
       ⟨Matrix.diagonal ![((u2⁻¹ : Oˣ) : O), 1], fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [rankTwoIwahoriIdealArray]⟩,
       Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, Units.mul_inv],
       Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, Units.inv_mul]⟩
    let S := Submodule.span O (Set.range fun u : (rankTwoIwahoriSubalgebra O ϖ)ˣ ↦
      (u : rankTwoIwahoriSubalgebra O ϖ))
    have h1S : (1 : rankTwoIwahoriSubalgebra O ϖ) ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hE00 : P.idem 0 ∈ S := (show P.idem 0 = (g3 : rankTwoIwahoriSubalgebra O ϖ) - 1 from
      Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j
        · simp [hPidem, g3, hu2, show algebraMap ℤ O 2 = (1 : O) + 1 by
            rw [← map_one (algebraMap ℤ O), ← map_add]; norm_num]
        all_goals simp [hPidem, g3]) ▸ S.sub_mem (Submodule.subset_span ⟨g3, rfl⟩) h1S
    have hE11 : P.idem 1 ∈ S := (show P.idem 1 = 1 - P.idem 0 from Subtype.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hPidem]) ▸ S.sub_mem h1S hE00
    rw [eq_top_iff]; intro M _; obtain ⟨c10, hc10⟩ := Ideal.mem_span_singleton.mp (M.2 1 0)
    exact (show M = M.1 0 0 • P.idem 0 + M.1 1 1 • P.idem 1 + M.1 0 1 • e01.1 + c10 • e10 from
      Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hPidem, e01, e10, hc10, mul_comm]) ▸
      S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hE00) (S.smul_mem _ hE11))
        (S.smul_mem _ <| (show e01.1 = (unipotentCornerUnit hP e01 : _) - 1 by
          change _ = (1 + _) - 1; abel) ▸ S.sub_mem (Submodule.subset_span ⟨_, rfl⟩) h1S))
        (S.smul_mem _ <| (show e10 = (g2 : _) - 1 by change _ = (1 + _) - 1; abel) ▸
          S.sub_mem (Submodule.subset_span ⟨g2, rfl⟩) h1S)
  have hMain := gmaExtensionClass_ne_zero_of_dvr_pow P hP hϖ_irr (m := 1)
    (by simpa [pow_one] using (rankTwoIwahoriPeirce_ideals ϖ).1) (Ideal.span {ϖ})
    (ne_of_lt hspan_lt) htot (MonoidHom.id _) hspan_A
  exact ⟨inferInstance, hϖ_irr, (rankTwoIwahoriPeirce_ideals ϖ).1, hspan_lt, hMain.1, rfl,
    fun hcob ↦ hMain.2 ((gmaExtensionClass_eq_zero_iff P hP _ htot _).mpr hcob), hMain.2⟩

/-- Rank-$3$ symmetric parabolic ideal array `L_{i, j} = (ϖ^(i - j))` for `j ≤ i` and `⊤`
otherwise, invariant under `σ = (0 2)(1)`. -/
@[expose] def rankThreePolarizedIdealArray {R : Type*} [CommRing R] (ϖ : R) (i j : Fin 3) :
    Ideal R :=
  if j.1 ≤ i.1 then Ideal.span {ϖ ^ (i.1 - j.1)} else ⊤

/-- **Concrete Rank-$3$ Polarized GMA Witness with `σ = (0 2)(1)`**: over `ℤ` with `ϖ = 5`,
exhibits exact symmetry `cornerTraceIdeal 0 1 = cornerTraceIdeal 1 2 = (5)` and strict parabolic
depth `cornerTraceIdeal 0 2 = (25) < (5) = totalReducibilityIdeal`. -/
theorem rankThreePolarizedGmaWitness_int :
    let hdiag : ∀ i : Fin 3, rankThreePolarizedIdealArray (5 : ℤ) i i = ⊤ :=
      fun i ↦ by fin_cases i <;> simp [rankThreePolarizedIdealArray]
    let hmul : ∀ i j k : Fin 3, rankThreePolarizedIdealArray (5 : ℤ) i j *
        rankThreePolarizedIdealArray (5 : ℤ) j k ≤ rankThreePolarizedIdealArray (5 : ℤ) i k :=
      fun i j k ↦ by
        have h5 : (25 : ℤ) ∈ Ideal.span {(5 : ℤ)} := Ideal.mem_span_singleton.mpr ⟨5, by norm_num⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [rankThreePolarizedIdealArray, Ideal.span_singleton_mul_span_singleton, h5]
    let P := idealMatrixPeirce (rankThreePolarizedIdealArray (5 : ℤ)) hdiag hmul
    ∃ τ : PolarizedGmaAntiInvolution P, τ.perm = Equiv.swap 0 2 ∧
      cornerTraceIdeal P 0 1 = Ideal.span {(5 : ℤ)} ∧
      cornerTraceIdeal P 1 2 = Ideal.span {(5 : ℤ)} ∧
      cornerTraceIdeal P 0 1 = cornerTraceIdeal P 1 2 ∧
      cornerTraceIdeal P 0 2 = Ideal.span {(25 : ℤ)} ∧
      totalReducibilityIdeal P = Ideal.span {(5 : ℤ)} ∧
      cornerTraceIdeal P 0 2 < cornerTraceIdeal P 0 1 := by
  intro hdiag hmul P
  have hs : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  let τ := monomialIdealGmaAntiInvolution (Equiv.swap 0 2) (fun i ↦ Equiv.swap_apply_self 0 2 i)
    (fun _ ↦ 1) (rankThreePolarizedIdealArray (5 : ℤ)) hdiag hmul 1 (fun _ ↦ by simp) (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [rankThreePolarizedIdealArray, hs.1, hs.2.1, hs.2.2])
  have hP := isScalarPeirceDecomposition_idealMatrixPeirce _ hdiag hmul
  have hcent := peirceSumTrace_idealMatrixPeirce_comm _ hdiag hmul
  have h01 : cornerTraceIdeal P 0 1 = Ideal.span {(5 : ℤ)} := by
    rw [cornerTraceIdeal_idealMatrixPeirce]; simp [rankThreePolarizedIdealArray]
  have hsym : cornerTraceIdeal P 0 1 = cornerTraceIdeal P 1 2 := by
    have h := τ.cornerTraceIdeal_perm_swap hP hcent 0 1
    change cornerTraceIdeal P 0 1 = cornerTraceIdeal P (Equiv.swap 0 2 1) (Equiv.swap 0 2 0) at h
    rwa [hs.2.1, hs.1] at h
  have h02 : cornerTraceIdeal P 0 2 = Ideal.span {(25 : ℤ)} := by
    rw [cornerTraceIdeal_idealMatrixPeirce]; simp [rankThreePolarizedIdealArray]
  have hle25 : Ideal.span {(25 : ℤ)} ≤ Ideal.span {(5 : ℤ)} :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨5, by norm_num⟩
  refine ⟨τ, rfl, h01, hsym.symm.trans h01, hsym, h02, le_antisymm
    ((totalReducibilityIdeal_le_iff_forall P _).mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim (hij rfl) | exact h01.le | exact (hsym.symm.trans h01).le
        | exact h02.le.trans hle25 | exact ((cornerTraceIdeal_symm hP hcent _ _).trans h01).le
        | exact ((cornerTraceIdeal_symm hP hcent _ _).trans (hsym.symm.trans h01)).le
        | exact ((cornerTraceIdeal_symm hP hcent _ _).trans h02).le.trans hle25)
    (h01 ▸ cornerTraceIdeal_le_totalReducibilityIdeal P (by decide : (0 : Fin 3) ≠ 1)), by
      rw [h02, h01]; exact lt_of_le_not_ge hle25 fun h ↦ by
        obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp h; omega⟩

/-- **Sharpness Counterexample (a) — Split Diagonal GMA (`I_{0, 1} = ⊥`)**:
when off-diagonal corners vanish, `totalReducibilityIdeal = ⊥`, the GMA splits as
`≃ₐ[R] (Fin 2 → R)`, and every resulting off-diagonal cocycle is identically `0`. -/
theorem sharpness_splitDiagonalGma_zero_cocycle (R : Type*) [CommRing R] :
    let L : Fin 2 → Fin 2 → Ideal R := fun i j ↦ if i = j then ⊤ else ⊥
    have hdiag : ∀ i : Fin 2, L i i = ⊤ := fun i ↦ by simp [L]
    have hmul : ∀ i j k : Fin 2, L i j * L j k ≤ L i k := fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [L]
    let A := idealMatrixSubalgebra L hdiag hmul
    let P := idealMatrixPeirce L hdiag hmul
    let hP : IsScalarPeirceDecomposition P :=
      isScalarPeirceDecomposition_idealMatrixPeirce L hdiag hmul
    peirceCornerSubmodule R P.idem 0 1 = ⊥ ∧ totalReducibilityIdeal P = ⊥ ∧
      Nonempty (A ≃ₐ[R] (Fin 2 → R)) ∧
      ∀ (G : Type*) [Group G] (ρ : G →* Aˣ) (J : Ideal R) (hJ : totalReducibilityIdeal P ≤ J),
        gmaExtensionCocycle P hP J hJ ρ = 0 ∧ gmaExtensionClass P hP J hJ ρ = 0 := by
  intro L hdiag hmul A P hP
  have hPidem : ∀ k : Fin 2, (P.idem k).1 = Matrix.single k k (1 : R) := fun _ ↦ rfl
  have hfaith : IsFaithfulTraceForm (peirceSumTrace P) := fun M hM ↦ Subtype.ext <|
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have h01 : M.1 0 1 = 0 := Ideal.mem_bot.mp (by simpa [L] using M.2 0 1)
        have h10 : M.1 1 0 = 0 := Ideal.mem_bot.mp (by simpa [L] using M.2 1 0)
        have hi := hM (P.idem i)
        rw [peirceSumTrace_apply, Fin.sum_univ_two, idealMatrixPeirce_diagCoord_apply,
          idealMatrixPeirce_diagCoord_apply] at hi
        simp only [Subalgebra.coe_mul, hPidem, Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at hi
        fin_cases i <;> simpa using hi
      · exact Ideal.mem_bot.mp (by simpa [L, hij] using M.2 i j)
  have htot : totalReducibilityIdeal P = ⊥ := by
    rw [totalReducibilityIdeal_finTwo_eq_zero_one P hP
        (peirceSumTrace_idealMatrixPeirce_comm L hdiag hmul), cornerTraceIdeal_idealMatrixPeirce]
    simp [L]
  have hA01 : peirceCornerSubmodule R P.idem 0 1 = ⊥ :=
    (peirceCornerSubmodule_eq_bot_of_faithful_total_eq_bot P hP hfaith).mp htot 0 1 (by decide)
  refine ⟨hA01, htot, ⟨gmaSplitProductAlgEquiv P hP hfaith htot⟩, fun G _ ρ J hJ ↦ ?_⟩
  have hzero : gmaExtensionCocycle P hP J hJ ρ = 0 := funext fun g ↦ by
    rw [Pi.zero_apply]; change _ • GmaExtensionModule.mkLinearMap P hP J hJ ρ _ = 0
    rw [show peirceCornerElem hP 0 1 (ρ g : A) = 0 from
      Subtype.ext ((Submodule.eq_bot_iff _).mp hA01 _ (peirceCornerElem hP 0 1 (ρ g : A)).2),
      map_zero, smul_zero]
  exact ⟨hzero, (gmaExtensionClass_eq_zero_iff P hP J hJ ρ).mpr
    (hzero ▸ (NumberTheory.oneCoboundaryAddSubgroup G _).zero_mem)⟩

/-- **Sharpness Counterexample (b) — Unit Reducibility Ideal (`I_{0, 1} = ⊤`, Full `M_2(k)`)**:
over any field `k`, `matrixPeirce k (Fin 2)` has `cornerTraceIdeal 0 1 = ⊤` and
`totalReducibilityIdeal = ⊤`, so no proper ideal `J < ⊤` contains it, and `GL (Fin 2) k` acts
irreducibly on `Fin 2 → k`. -/
theorem sharpness_fullMatrixAlgebra_unit_reducibility_irreducible (k : Type*) [Field k] :
    let P := matrixPeirce k (Fin 2)
    cornerTraceIdeal P 0 1 = ⊤ ∧ totalReducibilityIdeal P = ⊤ ∧
      (∀ J : Ideal k, cornerTraceIdeal P 0 1 ≤ J → J = ⊤) ∧
      (∀ W : Submodule k (Fin 2 → k),
        (∀ g : GL (Fin 2) k, ∀ v ∈ W, g.val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) := by
  intro P
  have h01 : cornerTraceIdeal P 0 1 = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hE : ∀ a b : Fin 2, Matrix.single a b (1 : k) ∈ peirceCornerSubmodule k P.idem a b :=
      fun a b ↦ ⟨by rw [matrixPeirce_idem_apply, Matrix.single_mul_single_same, one_mul],
        by rw [matrixPeirce_idem_apply, Matrix.single_mul_single_same, mul_one]⟩
    have hmem := diagCoord_mul_mem_cornerTraceIdeal P (hE 0 1) (hE 1 0)
    rwa [matrixPeirce_diagCoord_apply, Matrix.single_mul_single_same, one_mul,
      Matrix.single_apply_same] at hmem
  refine ⟨h01, top_unique (h01 ▸ cornerTraceIdeal_le_totalReducibilityIdeal P (by decide)),
    fun J hJ ↦ top_unique (h01 ▸ hJ), fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall; push Not at hall; exact hbot ((Submodule.eq_bot_iff W).mpr hall)
    let uL : GL (Fin 2) k := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let uU : GL (Fin 2) k := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hE0_E1 : Pi.single (0 : Fin 2) (1 : k) ∈ W ∧ Pi.single (1 : Fin 2) (1 : k) ∈ W := by
      by_cases hv00 : v 0 ≠ 0
      · have he1 : Pi.single (1 : Fin 2) (1 : k) ∈ W := by
          have hsm := W.smul_mem (v 0)⁻¹ ((show uL.val *ᵥ v - v =
            v 0 • Pi.single (1 : Fin 2) (1 : k) by
              ext i; fin_cases i <;> simp [uL, dotProduct, Fin.sum_univ_two]) ▸
            W.sub_mem (hW uL v hvW) hvW)
          rwa [smul_smul, inv_mul_cancel₀ hv00, one_smul] at hsm
        exact ⟨(show uU.val *ᵥ Pi.single (1 : Fin 2) (1 : k) - Pi.single (1 : Fin 2) (1 : k) =
          Pi.single (0 : Fin 2) (1 : k) by ext i; fin_cases i <;> simp [uU]) ▸
            W.sub_mem (hW uU _ he1) he1, he1⟩
      · push Not at hv00
        have hv1 : v 1 ≠ 0 := fun h1 ↦ hv0 (by ext i; fin_cases i <;> simp [hv00, h1])
        have he0 : Pi.single (0 : Fin 2) (1 : k) ∈ W := by
          have hsm := W.smul_mem (v 1)⁻¹ ((show uU.val *ᵥ v - v =
            v 1 • Pi.single (0 : Fin 2) (1 : k) by
              ext i; fin_cases i <;> simp [uU, dotProduct, Fin.sum_univ_two]) ▸
            W.sub_mem (hW uU v hvW) hvW)
          rwa [smul_smul, inv_mul_cancel₀ hv1, one_smul] at hsm
        exact ⟨he0, (show uL.val *ᵥ Pi.single (0 : Fin 2) (1 : k) - Pi.single (0 : Fin 2) (1 : k) =
          Pi.single (1 : Fin 2) (1 : k) by ext i; fin_cases i <;> simp [uL]) ▸
            W.sub_mem (hW uL _ he0) he0⟩
    rw [eq_top_iff]; intro x _
    exact (show x = x 0 • Pi.single (0 : Fin 2) (1 : k) + x 1 • Pi.single (1 : Fin 2) (1 : k) by
      ext i; fin_cases i <;> simp) ▸ W.add_mem (W.smul_mem _ hE0_E1.1) (W.smul_mem _ hE0_E1.2)

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
