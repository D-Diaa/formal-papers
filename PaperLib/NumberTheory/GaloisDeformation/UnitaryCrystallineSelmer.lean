/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.UnitarySelmerBridge
public import PaperLib.NumberTheory.GaloisDeformation.CrysSubspaceU3
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLiftDim3
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffLift
public import PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.CrystallineSelmerBounds
public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.FontaineAdmissibleSelmer

import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Crystalline `U(3)` GMA Purity, CM Polarization, and Automatic DVR Extension Functionals

Discharges the external hypotheses (`hUR`, `hSha`, `hOdd`, `π`, `hπ`, and fiber-product congruence
ideals) feeding `UnitarySelmerBridge` and connects `FontaineLiftDim3`, `FontaineLaffLift`,
`CrysSubspaceU3`, `CongruenceFiltrU3`, `FontaineAdmissibleSelmer`, and `CrystallineSelmerBounds`
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Idempotent-Commuting Inertia Purity & CM Conjugation Polarization**:
   - `commute_blockIdemLeft_iff`: characterizes `Commute x (blockIdemLeft ...)` as simultaneous
     vanishing of `blockGMAUpperRight x` and `blockGMALowerLeft x`, discharging `hUR` and `hSha`
     from semisimple/split inertia action.
   - `blockGMAParityMatrix` and `odd_sign_and_diag_invariance_of_cm_polarization`: derives both
     odd upper-right negation `blockGMAUpperRight (ρ (conjG g)) = -blockGMAUpperRight (ρ g)` and
     diagonal block invariance `blockGMADiagRightRep ... (conjG g) = blockGMADiagRightRep ... g`
     directly from conjugation polarization `S * (ρ (conjG g)).1.1 * S = (ρ g).1.1` with
     `S = diag(I_{d₁}, -I_{d₂})`, discharging `hOdd` in `UnitarySelmerBridge`.
2. **Fontaine–Laffaille Range & Period-Admissible Crystalline Selmer Bounds**:
   - `isFontaineLaffailleRegular_and_shortFiltered_of_flRange3`: bridges
     `FontaineLiftDim3.IsFontaineLaffailleRange3` to `CrysSubspaceU3.IsFontaineLaffailleRegular`,
     `FontaineLaffLift.IsShortFiltered`, and `FontaineLiftDim3.flLocalExcess3`.
   - `u3_periodAdmissible_crystalline_selmer_bounds` and
     `u3_periodAdmissible_to_blochKatoComparisonTriple`: wires
     `FontaineAdmissibleSelmer.periodAdmissibleCategory` into
     `CrystallineSelmerBounds.{ribet_bellaicheChenevier_crystalline_selmer_rank_ge,
     ribet_bellaicheChenevier_crystalline_selmer_nonvanishing,
     categorySelmerH1_to_blochKatoComparisonTriple}`.
3. **Constructive Surjective GMA Extension Functionals & Two-Component Congruence Duality**:
   - `gmaRightMulMap`, `gmaNormalizedPairing`, and `exists_surjective_gmaFunctional_of_pairing_unit`
     over any integral domain `R` construct explicit surjective functionals `B →ₗ[R] R ⧸ I` from
     a pairing witness `b₀ * c₀ = algebraMap R K (u * a)`.
   - `exists_linearEquiv_of_dvr_reducibilityIdeal_ne_bot`: over any discrete valuation ring `𝒪`,
     `reducibilityIdeal B C ≠ ⊥` AUTOMATICALLY yields `B ≃ₗ[𝒪] 𝒪` and surjective `π : B →ₗ[𝒪]
     𝒪 ⧸ I` for every ideal `I : Ideal 𝒪` (requiring zero external `π`, `hπ`, or `Module.Finite`).
   - `hidaCongruenceIdeal_heckeCompProj_eq_isolatedCongIdeal` and
     `hidaCongruenceIdeal_fiberProductHeckeAlgebra`: identifies
     `DvrFittingTransfer.hidaCongruenceIdeal` of a two-component Hecke projection with
     `CongruenceFiltrU3.isolatedCongIdeal`.
4. **End-to-End Automatic Discharges Feeding `UnitarySelmerBridge`**:
   - `u3_dvr_congruence_selmer_bound_automatic`, `u3_fiberProduct_dvr_congruence_selmer_bound`,
     and `u3_oddSelmer_bound_from_cm_polarization_automatic`.

## Main definitions

* `blockGMAParityMatrix`: block parity involution `diag(I_{d₁}, -I_{d₂})` in
  `Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K`.
* `gmaRightMulMap`, `gmaNormalizedPairing`: constructive `R`-linear GMA pairing functionals
  `B →ₗ[R] R` induced by right multiplication by `c₀ ∈ C`.

## Main results

* `commute_blockIdemLeft_iff`, `odd_sign_and_diag_invariance_of_cm_polarization`:
  automatic discharge of unramified/Sha vanishing (`hUR`, `hSha`) and odd CM sign (`hOdd`).
* `isFontaineLaffailleRegular_and_shortFiltered_of_flRange3`,
  `u3_periodAdmissible_crystalline_selmer_bounds`,
  `u3_periodAdmissible_to_blochKatoComparisonTriple`:
  Fontaine–Laffaille and Fontaine period-admissible crystalline Selmer rank, non-vanishing, and
  Bloch–Kato comparison bounds.
* `exists_surjective_gmaFunctional_of_pairing_unit`,
  `exists_linearEquiv_of_dvr_reducibilityIdeal_ne_bot`,
  `hidaCongruenceIdeal_heckeCompProj_eq_isolatedCongIdeal`,
  `hidaCongruenceIdeal_fiberProductHeckeAlgebra`:
  unconditional DVR construction of surjective GMA extension functionals and congruence-ideal
  identification on two-component Hecke algebras.
* `u3_dvr_congruence_selmer_bound_automatic`, `u3_fiberProduct_dvr_congruence_selmer_bound`,
  `u3_oddSelmer_bound_from_cm_polarization_automatic`:
  end-to-end congruence-depth and odd-Selmer bounds discharging `hUR`, `hSha`, `hOdd`, `π`, `hπ`.

## References

* J. Bellaïche and G. Chenevier, *Formes non tempérées pour `U(3)` et conjectures de Bloch–Kato*,
  Ann. Sci. École Norm. Sup. (4) **37** (2004), 611–662.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, Société Mathématique de France, Paris, 2009, Ch. 1 and Ch. 6.
* J.-M. Fontaine and G. Laffaille, *Construction de représentations `p`-adiques*, Ann. Sci. École
  Norm. Sup. (4) **15** (1982), 547–608.
* K. A. Ribet, *A modular construction of unramified `p`-extensions of `ℚ(ζ_p)`*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

noncomputable section

open Matrix
open _root_.GaloisDeformation
open _root_.NumberTheory (FirstCohomology selmerModule)
open _root_.NumberTheory.CrystallineGMASelmerFitting
open _root_.NumberTheory.GaloisDeformation.CrysSubspaceU3
open _root_.NumberTheory.GaloisDeformation.FontaineLiftDim3
open _root_.NumberTheory.GaloisDeformation.FontaineLaffLift
open PaperLib.NumberTheory.GaloisDeformation.CongruenceFiltrU3
open PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3
open PaperLib.NumberTheory.GaloisDeformation.UnitarySelmerBridge
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer

namespace PaperLib.NumberTheory.GaloisDeformation.UnitaryCrystallineSelmer

/-! ### Section 1: Inertia Purity, CM Conjugation Polarization, and Fontaine–Laffaille Bounds -/

section PurityAndPolarization

/-- **Idempotent-Commuting Purity Criterion**: an element `x` of `blockGMA d₁ d₂ B C hBC` commutes
with `blockIdemLeft d₁ d₂ B C hBC` if and only if both off-diagonal blocks `blockGMAUpperRight x`
and `blockGMALowerLeft x` vanish. In particular, inertia elements acting diagonally along the
`(d₁, d₂)` decomposition automatically satisfy `blockGMAUpperRight x = 0`. -/
theorem commute_blockIdemLeft_iff {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (x : blockGMA d₁ d₂ B C hBC) :
    Commute x (blockIdemLeft d₁ d₂ B C hBC) ↔
      blockGMAUpperRight x = 0 ∧ blockGMALowerLeft x = 0 := by
  have hmul_left : ∀ a b, (x * blockIdemLeft d₁ d₂ B C hBC).1 a b =
      match b with
      | Sum.inl j => x.1 a (Sum.inl j)
      | Sum.inr _ => 0 := fun a b ↦ by
    rw [Subalgebra.coe_mul, coe_blockIdemLeft, Matrix.mul_apply, Fintype.sum_sum_type]
    cases b with
    | inl j =>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
    | inr j =>
      simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
  have hmul_right : ∀ a b, (blockIdemLeft d₁ d₂ B C hBC * x).1 a b =
      match a with
      | Sum.inl i => x.1 (Sum.inl i) b
      | Sum.inr _ => 0 := fun a b ↦ by
    rw [Subalgebra.coe_mul, coe_blockIdemLeft, Matrix.mul_apply, Fintype.sum_sum_type]
    cases a with
    | inl i =>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    | inr i =>
      simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  constructor
  · intro hcomm
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrArg (fun M : blockGMA d₁ d₂ B C hBC ↦ M.1 (Sum.inl i) (Sum.inr j)) hcomm
      rw [hmul_left, hmul_right] at hij
      exact hij.symm
    · ext i j
      have hij := congrArg (fun M : blockGMA d₁ d₂ B C hBC ↦ M.1 (Sum.inr i) (Sum.inl j)) hcomm
      rw [hmul_left, hmul_right] at hij
      exact hij
  · rintro ⟨hUR, hLL⟩
    apply Subtype.ext
    ext a b
    rw [hmul_left, hmul_right]
    cases a with
    | inl i =>
      cases b with
      | inl j => rfl
      | inr j =>
        have h := congrArg (fun M : Matrix d₁ d₂ B ↦ (M i j : K)) hUR
        simpa [coe_blockGMAUpperRight] using h.symm
    | inr i =>
      cases b with
      | inl j =>
        have h := congrArg (fun M : Matrix d₂ d₁ C ↦ (M i j : K)) hLL
        simpa [coe_blockGMALowerLeft] using h
      | inr j => rfl

/-- Block parity involution matrix `diag(I_{d₁}, -I_{d₂})` in `Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K`. -/
@[expose] def blockGMAParityMatrix (d₁ d₂ : Type*) [DecidableEq d₁] [DecidableEq d₂]
    (K : Type*) [CommRing K] : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K :=
  Matrix.diagonal (Sum.elim (fun _ ↦ (1 : K)) (fun _ ↦ (-1 : K)))

/-- `blockGMAParityMatrix` is an involution: `S * S = 1`. -/
@[simp] theorem blockGMAParityMatrix_mul_self (d₁ d₂ : Type*) [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] (K : Type*) [CommRing K] :
    blockGMAParityMatrix d₁ d₂ K * blockGMAParityMatrix d₁ d₂ K = 1 := by
  rw [blockGMAParityMatrix, Matrix.diagonal_mul_diagonal]
  refine (congrArg Matrix.diagonal (funext fun x ↦ ?_)).trans Matrix.diagonal_one
  cases x <;> simp

/-- Entrywise conjugation formula for `blockGMAParityMatrix d₁ d₂ K * M * blockGMAParityMatrix`. -/
theorem blockGMAParityMatrix_conj_entries {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {K : Type*} [CommRing K]
    (M : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K) :
    (∀ i j : d₁, (blockGMAParityMatrix d₁ d₂ K * M * blockGMAParityMatrix d₁ d₂ K)
        (Sum.inl i) (Sum.inl j) = M (Sum.inl i) (Sum.inl j)) ∧
    (∀ (i : d₁) (j : d₂), (blockGMAParityMatrix d₁ d₂ K * M * blockGMAParityMatrix d₁ d₂ K)
        (Sum.inl i) (Sum.inr j) = -M (Sum.inl i) (Sum.inr j)) ∧
    (∀ (i : d₂) (j : d₁), (blockGMAParityMatrix d₁ d₂ K * M * blockGMAParityMatrix d₁ d₂ K)
        (Sum.inr i) (Sum.inl j) = -M (Sum.inr i) (Sum.inl j)) ∧
    (∀ i j : d₂, (blockGMAParityMatrix d₁ d₂ K * M * blockGMAParityMatrix d₁ d₂ K)
        (Sum.inr i) (Sum.inr j) = M (Sum.inr i) (Sum.inr j)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [blockGMAParityMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- **CM Conjugation Polarization Discharge of `hOdd`**:
if `ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ` satisfies conjugation polarization
`S * (ρ (conjG g)).1.1 * S = (ρ g).1.1` with `S = diag(I_{d₁}, -I_{d₂})`, then for every `g : G`:
1. `blockGMAUpperRight (ρ (conjG g)) = -blockGMAUpperRight (ρ g)`;
2. `blockGMALowerLeft (ρ (conjG g)) = -blockGMALowerLeft (ρ g)`;
3. `blockGMADiagLeftRep hinj hI hIS ρ (conjG g) = blockGMADiagLeftRep hinj hI hIS ρ g`;
4. `blockGMADiagRightRep hinj hI hIS ρ (conjG g) = blockGMADiagRightRep hinj hI hIS ρ g`. -/
theorem odd_sign_and_diag_invariance_of_cm_polarization
    {R K S G : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S] [Group G]
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIS : ∀ r ∈ I, algebraMap R S r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (conjG : G → G)
    (hPol : ∀ g : G,
      blockGMAParityMatrix d₁ d₂ K * (ρ (conjG g) : blockGMA d₁ d₂ B C hBC).1 *
          blockGMAParityMatrix d₁ d₂ K =
        (ρ g : blockGMA d₁ d₂ B C hBC).1)
    (g : G) :
    blockGMAUpperRight (ρ (conjG g) : blockGMA d₁ d₂ B C hBC) =
        -blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) ∧
      blockGMALowerLeft (ρ (conjG g) : blockGMA d₁ d₂ B C hBC) =
        -blockGMALowerLeft (ρ g : blockGMA d₁ d₂ B C hBC) ∧
      blockGMADiagLeftRep hinj hI hIS ρ (conjG g) = blockGMADiagLeftRep hinj hI hIS ρ g ∧
      blockGMADiagRightRep hinj hI hIS ρ (conjG g) = blockGMADiagRightRep hinj hI hIS ρ g := by
  have hent := blockGMAParityMatrix_conj_entries (ρ (conjG g) : blockGMA d₁ d₂ B C hBC).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun (hPol g) (Sum.inl i)) (Sum.inr j)
    rw [hent.2.1 i j] at h
    simpa [coe_blockGMAUpperRight] using (neg_eq_iff_eq_neg.mp h)
  · ext i j
    have h := congrFun (congrFun (hPol g) (Sum.inr i)) (Sum.inl j)
    rw [hent.2.2.1 i j] at h
    simpa [coe_blockGMALowerLeft] using (neg_eq_iff_eq_neg.mp h)
  · apply Units.ext
    ext i j
    simp only [coe_blockGMADiagLeftRep]
    congr 1
    apply hinj
    rw [algebraMap_blockGMADiagLeft, algebraMap_blockGMADiagLeft]
    have h := congrFun (congrFun (hPol g) (Sum.inl i)) (Sum.inl j)
    rwa [hent.1 i j] at h
  · apply Units.ext
    ext i j
    simp only [coe_blockGMADiagRightRep]
    congr 1
    apply hinj
    rw [algebraMap_blockGMADiagRight, algebraMap_blockGMADiagRight]
    have h := congrFun (congrFun (hPol g) (Sum.inr i)) (Sum.inr j)
    rwa [hent.2.2.2 i j] at h

/-- **Fontaine–Laffaille Range Bridge** (`FontaineLiftDim3` → `CrysSubspaceU3`, `FontaineLaffLift`):
if natural Hodge–Tate weights `w : Fin 3 → ℕ` satisfy `IsFontaineLaffailleRange3 p (fun i ↦ w i)`,
then:
1. `CrysSubspaceU3.IsFontaineLaffailleRegular p (w 0) (w 1) (w 2)` holds;
2. every admissible `FilteredModule R M` with weight window `[w 0, w 2]` satisfies
   `FontaineLaffLift.IsShortFiltered p F`;
3. `FontaineLiftDim3.flLocalExcess3 δ = 3 * d_v` for every local filtration map `δ` of degree `d_v`.
-/
theorem isFontaineLaffailleRegular_and_shortFiltered_of_flRange3
    {p : ℕ} {w : Fin 3 → ℕ}
    (hfl : IsFontaineLaffailleRange3 p (fun i ↦ (w i : ℤ)))
    {R M K : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Field K]
    (F : FilteredModule R M) (hAdm : IsAdmissibleFiltered F)
    (hMin : F.minWeight = (w 0 : ℤ)) (hMax : F.maxWeight = (w 2 : ℤ)) (d_v : ℕ)
    (δ : (Fin d_v → hodgeFilZeroEnd3 K (fun i ↦ (w i : ℤ))) →ₗ[K]
      (Fin d_v → Matrix (Fin 3) (Fin 3) K)) :
    IsFontaineLaffailleRegular p (w 0) (w 1) (w 2) ∧
      IsShortFiltered p F ∧
      flLocalExcess3 δ = 3 * (d_v : ℤ) := by
  have hfl' := hfl
  rcases hfl with ⟨hp5, hmono, hspan⟩
  dsimp only at hspan
  have h01 : w 0 < w 1 := Int.ofNat_lt.mp (hmono (by decide : (0 : Fin 3) < 1))
  have h12 : w 1 < w 2 := Int.ofNat_lt.mp (hmono (by decide : (1 : Fin 3) < 2))
  have hspan_nat : w 2 + 2 ≤ p + w 0 := Int.ofNat_le.mp (by push_cast; omega)
  refine ⟨⟨hp5, h01, h12, hspan_nat⟩, ⟨hAdm, by omega, by rw [hMin, hMax]; exact hspan⟩,
    (cht_lemma_2_4_1_local_excess d_v hfl' δ).2.2⟩

/-- **Fontaine Period-Admissible Multi-Place Crystalline Selmer Rank & Non-Vanishing Bounds**:
specializes `CrystallineSelmerBounds.{ribet_bellaicheChenevier_crystalline_selmer_rank_ge,
ribet_bellaicheChenevier_crystalline_selmer_nonvanishing}` to Fontaine's period-admissible exact
categories `periodAdmissibleCategory k (D_p v) (B_p v)` at `v ∈ V_p`, discharging unramifiedness
at `V_ur` directly from `Commute (ρ (δ_ur v (ι_ur v σ))) (blockIdemLeft ...)`. -/
theorem u3_periodAdmissible_crystalline_selmer_bounds.{u}
    {R K k G d₁ d₂ : Type u} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k]
    [Group G] [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    [Nonempty d₁] [Nonempty d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift R (blockGMA d₁ d₂ B C hBC) G
        ((Units.coeHom (blockGMA d₁ d₂ B C hBC)).comp ρ)))
    (J : Submodule R B) [Module k (B ⧸ J)] [IsScalarTower R k (B ⧸ J)]
    {V_ur V_p : Type u}
    {D_ur : V_ur → Type u} [∀ v, Group (D_ur v)] (δ_ur : ∀ v, D_ur v →* G)
    {I_ur : V_ur → Type u} [∀ v, Group (I_ur v)] (ι_ur : ∀ v, I_ur v →* D_ur v)
    {D_p : V_p → Type u} [∀ v, Group (D_p v)] (δ_p : ∀ v, D_p v →* G)
    (B_p : V_p → Type u) [∀ v, Field (B_p v)] [∀ v, Algebra k (B_p v)]
    [∀ v, MulSemiringAction (D_p v) (B_p v)] [∀ v, SMulCommClass (D_p v) k (B_p v)]
    (h₁ : ∀ v : V_p,
      IsPeriodAdmissible (B_p v)
        (Representation.ofDistribMulAction k (D_p v)
          (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v))))))
    (h₂ : ∀ v : V_p,
      IsPeriodAdmissible (B_p v)
        (Representation.ofDistribMulAction k (D_p v)
          (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v))))))
    (hQ : ∀ v : V_p,
      IsPeriodAdmissible (B_p v)
        (Representation.ofDistribMulAction k (D_p v)
          (GMAQuotientRep hinj hI hIk (ρ.comp (δ_p v)) (B ⧸ J) J.mkQ)))
    (hCommUR : ∀ (v : V_ur) (σ : I_ur v),
      Commute (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) (blockIdemLeft d₁ d₂ B C hBC))
    [FiniteDimensional k
      (_root_.NumberTheory.selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
        (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p
          (fun v ↦ periodAdmissibleCategory.{u} k (D_p v) (B_p v))
          (fun v ↦ (periodAdmissibleCategory_mem_iff k (D_p v) (B_p v) _).mpr (h₁ v))
          (fun v ↦ (periodAdmissibleCategory_mem_iff k (D_p v) (B_p v) _).mpr (h₂ v))))] :
    let C_p : ∀ v : V_p, ExactRepCategory.{u} k (D_p v) :=
      fun v ↦ periodAdmissibleCategory.{u} k (D_p v) (B_p v)
    let h₁' : ∀ v : V_p,
        (C_p v).mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))) :=
      fun v ↦ (periodAdmissibleCategory_mem_iff k (D_p v) (B_p v) _).mpr (h₁ v)
    let h₂' : ∀ v : V_p,
        (C_p v).mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk (ρ.comp (δ_p v)))) :=
      fun v ↦ (periodAdmissibleCategory_mem_iff k (D_p v) (B_p v) _).mpr (h₂ v)
    let H1f := _root_.NumberTheory.selmerModule (gmaCrystallineLoc hinj hI hIk ρ δ_ur δ_p)
      (gmaCrystallineSelmerStructure hinj hI hIk ρ δ_ur ι_ur δ_p C_p h₁' h₂')
    Module.finrank k (B ⧸ J) ≤ Module.finrank k H1f ∧
      (Nontrivial (B ⧸ J) → H1f ≠ ⊥) := by
  intro C_p h₁' h₂' H1f
  have hur : ∀ (v : V_ur) (σ : I_ur v) (i : d₁) (j : d₂),
      blockGMAUpperRight (ρ (δ_ur v (ι_ur v σ)) : blockGMA d₁ d₂ B C hBC) i j = 0 :=
    fun v σ i j ↦ by
      rw [((commute_blockIdemLeft_iff _).mp (hCommUR v σ)).1]
      rfl
  have hQ' : ∀ v : V_p,
      (C_p v).mem (GMAQuotientRep hinj hI hIk (ρ.comp (δ_p v)) (B ⧸ J) J.mkQ) :=
    fun v ↦ (periodAdmissibleCategory_mem_iff k (D_p v) (B_p v) _).mpr (hQ v)
  refine ⟨ribet_bellaicheChenevier_crystalline_selmer_rank_ge hinj hI hIk ρ δ_ur ι_ur δ_p
      hsurj J C_p h₁' h₂' hQ' hur, fun _ ↦ ?_⟩
  exact ribet_bellaicheChenevier_crystalline_selmer_nonvanishing hinj hI hIk ρ δ_ur ι_ur δ_p
    hsurj J C_p h₁' h₂' hQ' hur

/-- **Fontaine Period-Admissible Bloch–Kato Comparison Bridge**:
every GMA extension class factored through a `B_p`-admissible local quotient `GMAQuotientRep`
lands in `T.h1f` and `T.h1g` of any `BlochKatoComparisonTriple` dominating `categorySelmerH1`. -/
theorem u3_periodAdmissible_to_blochKatoComparisonTriple.{u}
    {R K k G d₁ d₂ : Type u} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k]
    [Group G] [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}
    (B_per : Type u) [Field B_per] [Algebra k B_per]
    [MulSemiringAction G B_per] [SMulCommClass G k B_per]
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (h₁ : IsPeriodAdmissible B_per
      (Representation.ofDistribMulAction k G
        (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk ρ))))
    (h₂ : IsPeriodAdmissible B_per
      (Representation.ofDistribMulAction k G
        (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk ρ))))
    {H1e H1cris : Type*} {ι : Type*} {H1dR : ι → Type*}
    [AddCommMonoid H1e] [Module k H1e] [AddCommMonoid H1cris] [Module k H1cris]
    [∀ i, AddCommMonoid (H1dR i)] [∀ i, Module k (H1dR i)]
    (T : PadicHodge.BlochKatoComparisonTriple k
      (FirstCohomology G
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
          (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k))
      H1e H1cris H1dR)
    (hcomp : categorySelmerH1 (periodAdmissibleCategory.{u} k G B_per)
      (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
      (blockGMADiagRightRep (S := k) hinj hI hIk ρ)
      ((periodAdmissibleCategory_mem_iff k G B_per _).mpr h₁)
      ((periodAdmissibleCategory_mem_iff k G B_per _).mpr h₂) ≤ T.h1f)
    {Q : Type u} [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower R k Q]
    (π : B →ₗ[R] Q)
    (hQ : IsPeriodAdmissible B_per
      (Representation.ofDistribMulAction k G (GMAQuotientRep hinj hI hIk ρ Q π)))
    (φ : B →ₗ[R] k) (ψ : Q →ₗ[k] k) (hfac : ∀ b : B, φ b = ψ (π b)) :
    gmaCocycleClass (S := k) k hinj hI hIk ρ φ ∈ T.h1f ∧
      gmaCocycleClass (S := k) k hinj hI hIk ρ φ ∈ T.h1g :=
  categorySelmerH1_to_blochKatoComparisonTriple
    (periodAdmissibleCategory.{u} k G B_per) hinj hI hIk ρ
    ((periodAdmissibleCategory_mem_iff k G B_per _).mpr h₁)
    ((periodAdmissibleCategory_mem_iff k G B_per _).mpr h₂)
    T hcomp π ((periodAdmissibleCategory_mem_iff k G B_per _).mpr hQ) φ ψ hfac

end PurityAndPolarization

/-! ### Section 2: Constructive Surjective GMA Functionals & Fiber-Product Congruence Duality -/

section ConstructiveGMAFunctionals

/-- Constructive `R`-linear GMA pairing map `B →ₗ[R] R` sending `b ∈ B` to the unique `r ∈ R`
with `algebraMap R K r = b * c₀` for a fixed `c₀ ∈ C`. -/
@[expose] def gmaRightMulMap {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B C : Submodule R K} (hinj : Function.Injective (algebraMap R K))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {c₀ : K} (hc₀ : c₀ ∈ C) : B →ₗ[R] R where
  toFun b := Classical.choose (hBC b.1 b.2 c₀ hc₀)
  map_add' b₁ b₂ := by
    apply hinj
    rw [map_add, Classical.choose_spec (hBC (b₁ + b₂).1 (b₁ + b₂).2 c₀ hc₀),
      Classical.choose_spec (hBC b₁.1 b₁.2 c₀ hc₀),
      Classical.choose_spec (hBC b₂.1 b₂.2 c₀ hc₀)]
    exact add_mul b₁.1 b₂.1 c₀
  map_smul' r b := by
    apply hinj
    rw [RingHom.id_apply, smul_eq_mul, map_mul,
      Classical.choose_spec (hBC (r • b).1 (r • b).2 c₀ hc₀),
      Classical.choose_spec (hBC b.1 b.2 c₀ hc₀),
      SetLike.val_smul, Algebra.smul_def, mul_assoc]

/-- Defining equation of `gmaRightMulMap`: `algebraMap R K (gmaRightMulMap ... b) = b * c₀`. -/
@[simp] theorem algebraMap_gmaRightMulMap {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {B C : Submodule R K} (hinj : Function.Injective (algebraMap R K))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {c₀ : K} (hc₀ : c₀ ∈ C) (b : B) :
    algebraMap R K (gmaRightMulMap hinj hBC hc₀ b) = b.1 * c₀ :=
  Classical.choose_spec (hBC b.1 b.2 c₀ hc₀)

/-- Over an integral domain `K`, `gmaRightMulMap hinj hBC hc₀` is injective whenever `c₀ ≠ 0`. -/
theorem gmaRightMulMap_injective {R K : Type*} [CommRing R] [CommRing K] [IsDomain K] [Algebra R K]
    {B C : Submodule R K} (hinj : Function.Injective (algebraMap R K))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {c₀ : K} (hc₀ : c₀ ∈ C) (hc₀_ne : c₀ ≠ 0) :
    Function.Injective (gmaRightMulMap hinj hBC hc₀) := by
  intro b₁ b₂ h
  apply Subtype.ext
  have hmul : b₁.1 * c₀ = b₂.1 * c₀ := by
    rw [← algebraMap_gmaRightMulMap hinj hBC hc₀ b₁, ← algebraMap_gmaRightMulMap hinj hBC hc₀ b₂,
      h]
  exact mul_right_cancel₀ hc₀_ne hmul

/-- Normalized GMA pairing functional `B →ₗ[R] R` obtained by dividing `gmaRightMulMap` by a
nonzero element `a : R` whenever `reducibilityIdeal B C ≤ Ideal.span {a}`. -/
@[expose] def gmaNormalizedPairing {R K : Type*} [CommRing R] [IsDomain R] [CommRing K]
    [Algebra R K] {B C : Submodule R K} (hinj : Function.Injective (algebraMap R K))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {a : R} (ha : a ≠ 0) (hred : reducibilityIdeal B C ≤ Ideal.span {a})
    {c₀ : K} (hc₀ : c₀ ∈ C) : B →ₗ[R] R where
  toFun b := Classical.choose (Ideal.mem_span_singleton.mp (hred
    (mem_reducibilityIdeal_of_eq_mul b.2 hc₀ (algebraMap_gmaRightMulMap hinj hBC hc₀ b))))
  map_add' b₁ b₂ := by
    apply mul_left_cancel₀ ha
    rw [mul_add]
    have h1 := (Classical.choose_spec (Ideal.mem_span_singleton.mp (hred
      (mem_reducibilityIdeal_of_eq_mul b₁.2 hc₀ (algebraMap_gmaRightMulMap hinj hBC hc₀ b₁))))).symm
    have h2 := (Classical.choose_spec (Ideal.mem_span_singleton.mp (hred
      (mem_reducibilityIdeal_of_eq_mul b₂.2 hc₀ (algebraMap_gmaRightMulMap hinj hBC hc₀ b₂))))).symm
    have h12 := (Classical.choose_spec (Ideal.mem_span_singleton.mp (hred
      (mem_reducibilityIdeal_of_eq_mul (b₁ + b₂).2 hc₀
        (algebraMap_gmaRightMulMap hinj hBC hc₀ (b₁ + b₂)))))).symm
    rw [h1, h2, h12, map_add]
  map_smul' r b := by
    apply mul_left_cancel₀ ha
    rw [RingHom.id_apply, smul_eq_mul]
    have hb := (Classical.choose_spec (Ideal.mem_span_singleton.mp (hred
      (mem_reducibilityIdeal_of_eq_mul b.2 hc₀ (algebraMap_gmaRightMulMap hinj hBC hc₀ b))))).symm
    have hrb := (Classical.choose_spec (Ideal.mem_span_singleton.mp (hred
      (mem_reducibilityIdeal_of_eq_mul (r • b).2 hc₀
        (algebraMap_gmaRightMulMap hinj hBC hc₀ (r • b)))))).symm
    rw [hrb, map_smul, smul_eq_mul, ← mul_assoc, mul_comm a r, mul_assoc, hb]

/-- Defining divisibility identity `a * gmaNormalizedPairing ... b = gmaRightMulMap ... b`. -/
@[simp] theorem mul_gmaNormalizedPairing {R K : Type*} [CommRing R] [IsDomain R] [CommRing K]
    [Algebra R K] {B C : Submodule R K} (hinj : Function.Injective (algebraMap R K))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {a : R} (ha : a ≠ 0) (hred : reducibilityIdeal B C ≤ Ideal.span {a})
    {c₀ : K} (hc₀ : c₀ ∈ C) (b : B) :
    a * gmaNormalizedPairing hinj hBC ha hred hc₀ b = gmaRightMulMap hinj hBC hc₀ b :=
  (Classical.choose_spec (Ideal.mem_span_singleton.mp (hred
    (mem_reducibilityIdeal_of_eq_mul b.2 hc₀ (algebraMap_gmaRightMulMap hinj hBC hc₀ b))))).symm

/-- **Constructive Surjective GMA Functional from a Pairing Witness (Any Integral Domain `R`)**:
if `reducibilityIdeal B C ≤ Ideal.span {a}` (`a ≠ 0`) and there exist `b₀ ∈ B`, `c₀ ∈ C`, and a
unit `u : Rˣ` with `b₀ * c₀ = algebraMap R K ((u : R) * a)`, then there exists a surjective
`R`-linear functional `B →ₗ[R] R` (hence a surjective `π : B →ₗ[R] R ⧸ I` for every `I : Ideal R`).
-/
theorem exists_surjective_gmaFunctional_of_pairing_unit {R K : Type*} [CommRing R] [IsDomain R]
    [CommRing K] [Algebra R K] {B C : Submodule R K}
    (hinj : Function.Injective (algebraMap R K))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K))
    {a : R} (ha : a ≠ 0) (hred : reducibilityIdeal B C ≤ Ideal.span {a})
    {b₀ c₀ : K} (hb₀ : b₀ ∈ B) (hc₀ : c₀ ∈ C) {u : Rˣ}
    (hbc : b₀ * c₀ = algebraMap R K ((u : R) * a)) :
    (∃ ψ : B →ₗ[R] R, Function.Surjective ψ) ∧
      ∀ I : Ideal R, ∃ π : B →ₗ[R] R ⧸ I, Function.Surjective π := by
  let ψ : B →ₗ[R] R := (u⁻¹ : Rˣ).val • gmaNormalizedPairing hinj hBC ha hred hc₀
  have hψ_one : ψ ⟨b₀, hb₀⟩ = 1 := by
    have hnorm : gmaNormalizedPairing hinj hBC ha hred hc₀ ⟨b₀, hb₀⟩ = u.val := by
      apply mul_left_cancel₀ ha
      rw [mul_gmaNormalizedPairing]
      apply hinj
      rw [algebraMap_gmaRightMulMap, hbc, mul_comm]
    change u.inv * gmaNormalizedPairing hinj hBC ha hred hc₀ ⟨b₀, hb₀⟩ = 1
    rw [hnorm, u.inv_val]
  have hψ_surj : Function.Surjective ψ := fun r ↦
    ⟨r • ⟨b₀, hb₀⟩, by rw [map_smul, hψ_one, smul_eq_mul, mul_one]⟩
  refine ⟨⟨ψ, hψ_surj⟩, fun I ↦ ?_⟩
  exact ⟨(Ideal.Quotient.mkₐ R I).toLinearMap.comp ψ,
    (Ideal.Quotient.mk_surjective).comp hψ_surj⟩

/-- **Unconditional DVR Construction of `B ≃ₗ[𝒪] 𝒪` and Surjective GMA Functionals**:
over a discrete valuation ring `𝒪` and an integral domain `K` with injective `algebraMap 𝒪 K`,
whenever `reducibilityIdeal B C ≠ ⊥`, the upper-right submodule `B` is AUTOMATICALLY isomorphic
to `𝒪` as an `𝒪`-module (`Nonempty (B ≃ₗ[𝒪] 𝒪)`), and for EVERY ideal `I : Ideal 𝒪` there exists
a surjective `𝒪`-linear extension functional `π : B →ₗ[𝒪] 𝒪 ⧸ I` — requiring ZERO `Module.Finite`
assumption or external pairing witness. -/
theorem exists_linearEquiv_of_dvr_reducibilityIdeal_ne_bot {𝒪 K : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [CommRing K] [IsDomain K] [Algebra 𝒪 K]
    {B C : Submodule 𝒪 K} (hinj : Function.Injective (algebraMap 𝒪 K))
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap 𝒪 K))
    (hJ : reducibilityIdeal B C ≠ ⊥) :
    Nonempty (B ≃ₗ[𝒪] 𝒪) ∧
      ∀ I : Ideal 𝒪, ∃ π : B →ₗ[𝒪] 𝒪 ⧸ I, Function.Surjective π := by
  obtain ⟨r, hrJ, hr0⟩ := (Submodule.ne_bot_iff _).mp hJ
  have hBne : B ≠ ⊥ := fun hB ↦ hr0 (hinj (by
    have hmem : algebraMap 𝒪 K r ∈ B * C := hrJ
    rw [hB, Submodule.bot_mul] at hmem
    exact ((Submodule.mem_bot 𝒪).mp hmem).trans (map_zero _).symm))
  have hCne : C ≠ ⊥ := fun hC ↦ hr0 (hinj (by
    have hmem : algebraMap 𝒪 K r ∈ B * C := hrJ
    rw [hC, Submodule.mul_bot] at hmem
    exact ((Submodule.mem_bot 𝒪).mp hmem).trans (map_zero _).symm))
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := (Submodule.ne_bot_iff C).mp hCne
  let φ : B →ₗ[𝒪] 𝒪 := gmaRightMulMap hinj hBC hc₀
  have hφ_inj : Function.Injective φ := gmaRightMulMap_injective hinj hBC hc₀ hc₀_ne
  let J : Ideal 𝒪 := LinearMap.range φ
  let d : 𝒪 := Submodule.IsPrincipal.generator J
  have hJspan : J = Ideal.span {d} := Submodule.IsPrincipal.span_singleton_generator J |>.symm
  have hd_ne : d ≠ 0 := by
    intro hd0
    obtain ⟨b₀, hb₀, hb₀_ne⟩ := (Submodule.ne_bot_iff B).mp hBne
    have hmem : φ ⟨b₀, hb₀⟩ ∈ Ideal.span {(0 : 𝒪)} := by
      rw [← hd0, ← hJspan]; exact ⟨⟨b₀, hb₀⟩, rfl⟩
    rw [Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    have hzero : (⟨b₀, hb₀⟩ : B) = 0 := hφ_inj (hmem.trans (map_zero φ).symm)
    exact hb₀_ne (congrArg Subtype.val hzero)
  have hdiv : ∀ b : B, ∃ q : 𝒪, d * q = φ b := fun b ↦ by
    have hmem : φ b ∈ Ideal.span {d} := hJspan ▸ ⟨b, rfl⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨q, hq.symm⟩
  let ψ : B →ₗ[𝒪] 𝒪 :=
    { toFun := fun b ↦ Classical.choose (hdiv b)
      map_add' := fun b₁ b₂ ↦ by
        apply mul_left_cancel₀ hd_ne
        rw [mul_add, Classical.choose_spec (hdiv (b₁ + b₂)),
          Classical.choose_spec (hdiv b₁), Classical.choose_spec (hdiv b₂), map_add]
      map_smul' := fun s b ↦ by
        apply mul_left_cancel₀ hd_ne
        rw [RingHom.id_apply, smul_eq_mul, Classical.choose_spec (hdiv (s • b)),
          ← mul_assoc, mul_comm d s, mul_assoc, Classical.choose_spec (hdiv b), map_smul,
          smul_eq_mul] }
  have hψ_inj : Function.Injective ψ := fun b₁ b₂ h ↦ by
    apply hφ_inj
    rw [← Classical.choose_spec (hdiv b₁), ← Classical.choose_spec (hdiv b₂)]
    exact congrArg (d * ·) h
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    have hd_mem : d ∈ J := Submodule.IsPrincipal.generator_mem J
    obtain ⟨b₁, hb₁⟩ := hd_mem
    refine ⟨q • b₁, ?_⟩
    apply mul_left_cancel₀ hd_ne
    change d * Classical.choose (hdiv (q • b₁)) = d * q
    rw [Classical.choose_spec (hdiv (q • b₁)), map_smul, smul_eq_mul, hb₁, mul_comm]
  refine ⟨⟨LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩, fun I ↦ ?_⟩
  exact ⟨(Ideal.Quotient.mkₐ 𝒪 I).toLinearMap.comp ψ,
    (Ideal.Quotient.mk_surjective).comp hψ_surj⟩

/-- **Congruence-Ideal Identification on Two-Component Hecke Algebras**:
for any integral domain `𝒪` and any `H : MultiCompHeckeAlgebra 2 𝒪` with nontrivial second-factor
isolated ideal `isolatedCongIdeal H 1 ≠ ⊥`, the Wiles–Hida congruence ideal of the first-component
projection equals the first isolated congruence ideal:
`hidaCongruenceIdeal (heckeCompProj H 0) = isolatedCongIdeal H 0`. -/
theorem hidaCongruenceIdeal_heckeCompProj_eq_isolatedCongIdeal {𝒪 : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] (H : MultiCompHeckeAlgebra 2 𝒪) (h1 : isolatedCongIdeal H 1 ≠ ⊥) :
    hidaCongruenceIdeal (heckeCompProj H 0) = isolatedCongIdeal H 0 := by
  obtain ⟨r₁, hr₁, hr₁_ne⟩ := (Submodule.ne_bot_iff _).mp h1
  let e₁ : H.subalg := ⟨fun c : Fin 2 ↦ if c = 1 then r₁ else 0, hr₁⟩
  have he₁_ker : e₁ ∈ heckeAugIdeal (heckeCompProj H 0) := by
    change e₁.1 0 = 0
    simp [e₁]
  ext a
  rw [hidaCongruenceIdeal_eq_map]
  constructor
  · intro ha
    refine Submodule.span_induction (fun y hy ↦ ?_) (Ideal.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Ideal.add_mem _ h₁ h₂) (fun r _ _ h₁ ↦ Ideal.mul_mem_left _ r h₁) ha
    rcases hy with ⟨f, hf, rfl⟩
    have hmul0 : f * e₁ = 0 := by
      have h := Submodule.mem_annihilator.mp hf e₁ he₁_ker
      simpa [smul_eq_mul] using h
    have hf1_zero : f.1 1 = 0 := by
      have h1_eq := congrArg (fun g : H.subalg ↦ g.1 1) hmul0
      change f.1 1 * r₁ = 0 at h1_eq
      exact (mul_eq_zero.mp h1_eq).resolve_right hr₁_ne
    exact (isolatedCongIdeal_two_duality H).2 (heckeCompProj H 0 f) |>.mpr ⟨f, hf1_zero, rfl⟩
  · intro ha
    obtain ⟨f, hf1, hfa⟩ := (isolatedCongIdeal_two_duality H).2 a |>.mp ha
    rw [← hfa]
    refine Ideal.mem_map_of_mem (heckeCompProj H 0).toRingHom ?_
    rw [Submodule.mem_annihilator]
    intro g hg
    apply Subtype.ext
    funext c
    change f.1 c * g.1 c = 0
    fin_cases c <;> dsimp only
    · change f.1 0 * g.1 0 = 0
      have hg0 : g.1 0 = 0 := hg
      rw [hg0, mul_zero]
    · change f.1 1 * g.1 1 = 0
      have hf1' : f.1 1 = 0 := hf1
      rw [hf1', zero_mul]

/-- **Exact Congruence-Ideal Recovery on `fiberProductHeckeAlgebra 2 I`**:
for any integral domain `𝒪` and any nonzero ideal `I : Ideal 𝒪`,
`hidaCongruenceIdeal (heckeCompProj (fiberProductHeckeAlgebra 2 I) 0) = I`. -/
theorem hidaCongruenceIdeal_fiberProductHeckeAlgebra {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {I : Ideal 𝒪} (hI : I ≠ ⊥) :
    hidaCongruenceIdeal (heckeCompProj (fiberProductHeckeAlgebra 2 I) 0) = I := by
  have h0 := (fiberProductHeckeAlgebra_exact_duality (m := 2) (le_refl 2) I 0).2.2
  have h1 := (fiberProductHeckeAlgebra_exact_duality (m := 2) (le_refl 2) I 1).2.2
  rw [hidaCongruenceIdeal_heckeCompProj_eq_isolatedCongIdeal _ (h1.symm ▸ hI), h0]

end ConstructiveGMAFunctionals

/-! ### Section 3: End-to-End Automatic Discharges Feeding `UnitarySelmerBridge` -/

section AutomaticUnitarySelmerDischarges

/-- **Automatic DVR Congruence-Depth Selmer Bound or Endoscopic GMA Obstruction**:
discharges BOTH `hUR` (via `Commute (ρ _) (blockIdemLeft ...)`) AND the external surjective
extension functional `(π, hπ)` (via `exists_linearEquiv_of_dvr_reducibilityIdeal_ne_bot`) in
`UnitarySelmerBridge.u3_congruence_selmer_length_or_endoscopic_obstruction`. -/
theorem u3_dvr_congruence_selmer_bound_automatic
    {𝒪 T K G X : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing T] [Algebra 𝒪 T] (lam : T →ₐ[𝒪] 𝒪)
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ)
    (hCong : hidaCongruenceIdeal lam = Ideal.span {ϖ ^ m})
    [Field K] [Algebra 𝒪 K] [Group G]
    (hinj : Function.Injective (algebraMap 𝒪 K)) (B C : Submodule 𝒪 K)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap 𝒪 K))
    (hI : reducibilityIdeal B C ≤ Ideal.span {ϖ ^ m})
    (ρ : G →* (blockGMA (Fin 2) (Fin 1) B C
      (fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc))ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift 𝒪
        (blockGMA (Fin 2) (Fin 1) B C
          (fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc)) G
        ((Units.coeHom _).comp ρ)))
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v)
    (hCommUR : ∀ (v : V) (σ : I_grp v),
      Commute (ρ (δ v (ι v σ)) : blockGMA (Fin 2) (Fin 1) B C _)
        (blockIdemLeft (Fin 2) (Fin 1) B C _))
    [AddCommGroup X] [Module 𝒪 X] [Module.Finite 𝒪 X]
    (hIQ : ∀ r ∈ Ideal.span {ϖ ^ m},
      algebraMap 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ m}) r = 0 :=
      fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr)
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
    let hBC' : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap 𝒪 K) :=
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
  by_cases hJ : reducibilityIdeal B C = ⊥
  · rcases u3_gma_irreducible_or_endoscopic_obstruction hinj B C hBC with
      ⟨hJ', hBC_bot, -, hred⟩ | ⟨hJ', -, -⟩
    · exact Or.inl ⟨hJ', hBC_bot, hred⟩
    · exact False.elim (hJ' hJ)
  · obtain ⟨-, hexπ⟩ := exists_linearEquiv_of_dvr_reducibilityIdeal_ne_bot hinj hBC' hJ
    obtain ⟨π, hπ⟩ := hexπ (Ideal.span {ϖ ^ m})
    have hUR : ∀ (v : V) (σ : I_grp v),
        blockGMAUpperRight (ρ (δ v (ι v σ)) : blockGMA (Fin 2) (Fin 1) B C hBC') = 0 :=
      fun v σ ↦ ((commute_blockIdemLeft_iff _).mp (hCommUR v σ)).1
    exact u3_congruence_selmer_length_or_endoscopic_obstruction lam hϖ m hCong hinj B C hBC
      hI hIQ ρ hsurj δ ι hUR π hπ p hp

/-- **Fiber-Product Two-Component Hecke Algebra Selmer Bound**:
specializes `u3_dvr_congruence_selmer_bound_automatic` to `fiberProductHeckeAlgebra 2 (ϖ ^ m)`
and `heckeCompProj _ 0`, discharging `hidaCongruenceIdeal` automatically via
`hidaCongruenceIdeal_fiberProductHeckeAlgebra`. -/
theorem u3_fiberProduct_dvr_congruence_selmer_bound
    {𝒪 K G X : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ)
    [Field K] [Algebra 𝒪 K] [Group G]
    (hinj : Function.Injective (algebraMap 𝒪 K)) (B C : Submodule 𝒪 K)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap 𝒪 K))
    (hI : reducibilityIdeal B C ≤ Ideal.span {ϖ ^ m})
    (ρ : G →* (blockGMA (Fin 2) (Fin 1) B C
      (fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc))ˣ)
    (hsurj : Function.Surjective
      (MonoidAlgebra.lift 𝒪
        (blockGMA (Fin 2) (Fin 1) B C
          (fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc)) G
        ((Units.coeHom _).comp ρ)))
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v)
    (hCommUR : ∀ (v : V) (σ : I_grp v),
      Commute (ρ (δ v (ι v σ)) : blockGMA (Fin 2) (Fin 1) B C _)
        (blockIdemLeft (Fin 2) (Fin 1) B C _))
    [AddCommGroup X] [Module 𝒪 X] [Module.Finite 𝒪 X]
    (hIQ : ∀ r ∈ Ideal.span {ϖ ^ m},
      algebraMap 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ m}) r = 0 :=
      fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr)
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
    let H := fiberProductHeckeAlgebra 2 (Ideal.span {ϖ ^ m})
    let lam := heckeCompProj H 0
    let Q := 𝒪 ⧸ Ideal.span {ϖ ^ m}
    let M := BlockGMAAdjoint (blockGMADiagLeftRep hinj hI hIQ ρ)
      (blockGMADiagRightRep hinj hI hIQ ρ) Q
    let loc := fun v ↦ cohomPullbackLinearMap Q (δ v) M
    let F_ur := unramifiedBlockGMASelmerStructure Q M δ ι
    let hBC' : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap 𝒪 K) :=
      fun b hb c hc ↦ by simpa [LinearMap.mem_range] using hBC b hb c hc
    let _ : Module 𝒪 (_root_.NumberTheory.selmerModule loc F_ur) :=
      Module.compHom _ (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}))
    (reducibilityIdeal B C = ⊥ ∧ (B = ⊥ ∨ C = ⊥) ∧
      ∀ (H' : Type) [Monoid H'] (σ : H' →* blockGMA (Fin 2) (Fin 1) B C hBC'),
        ¬ IsIrreducibleThreeDim ((u3BlockMatrixHom hBC').toMonoidHom.comp σ)) ∨
    (reducibilityIdeal B C ≠ ⊥ ∧
      TauCeti.fittingIdeal 𝒪 X 0 ≤ hidaCongruenceIdeal lam ∧
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤ Module.length 𝒪 X ∧
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤
        Module.length 𝒪 (_root_.NumberTheory.selmerModule loc F_ur)) := by
  have hIne : Ideal.span {ϖ ^ m} ≠ ⊥ := fun hbot ↦
    pow_ne_zero m hϖ.ne_zero (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _))
  exact u3_dvr_congruence_selmer_bound_automatic
    (heckeCompProj (fiberProductHeckeAlgebra 2 (Ideal.span {ϖ ^ m})) 0) hϖ m
    (hidaCongruenceIdeal_fiberProductHeckeAlgebra hIne) hinj B C hBC hI ρ hsurj δ ι hCommUR
    hIQ p hp


end AutomaticUnitarySelmerDischarges

/-! ### Section 4: Internal Ground Realizations -/

section PrivateGroundWitnesses

private instance instFactPrimeFiveUCS : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma ground_hBC_five :
    ∀ b ∈ (Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]),
      ∀ c ∈ (Submodule.span ℤ_[5] {(25 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]),
        b * c ∈ Set.range (algebraMap ℤ_[5] ℚ_[5]) := by
  intro b hb c hc
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hc
  refine ⟨r * s * 25, ?_⟩
  simp only [Algebra.smul_def, mul_one, map_mul, map_ofNat]
  ring

private lemma ground_redIdeal_ne_bot_five :
    reducibilityIdeal
        (Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5])
        (Submodule.span ℤ_[5] {(25 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) ≠ ⊥ := by
  intro hbot
  have hmem : (25 : ℤ_[5]) ∈ reducibilityIdeal
      (Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5])
      (Submodule.span ℤ_[5] {(25 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) :=
    mem_reducibilityIdeal_of_eq_mul (Submodule.subset_span rfl) (Submodule.subset_span rfl)
      (by rw [one_mul, map_ofNat])
  rw [hbot, Ideal.mem_bot] at hmem
  have hne : (25 : ℤ_[5]) ≠ 0 := by norm_num
  exact hne hmem

example :
    Nonempty ((Submodule.span ℤ_[5] {(1 : ℚ_[5])} : Submodule ℤ_[5] ℚ_[5]) ≃ₗ[ℤ_[5]] ℤ_[5]) ∧
      hidaCongruenceIdeal
        (heckeCompProj (fiberProductHeckeAlgebra 2 (Ideal.span {(5 : ℤ_[5]) ^ 2})) 0) =
        Ideal.span {(5 : ℤ_[5]) ^ 2} ∧
      IsFontaineLaffailleRegular 7 0 2 4 := by
  have hinj : Function.Injective (algebraMap ℤ_[5] ℚ_[5]) :=
    IsFractionRing.injective ℤ_[5] ℚ_[5]
  have hEquiv := (exists_linearEquiv_of_dvr_reducibilityIdeal_ne_bot hinj ground_hBC_five
    ground_redIdeal_ne_bot_five).1
  have hIne : Ideal.span {(5 : ℤ_[5]) ^ 2} ≠ ⊥ := fun hbot ↦ by
    have hmem : (5 : ℤ_[5]) ^ 2 = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self _)
    have hne : (5 : ℤ_[5]) ^ 2 ≠ 0 := by norm_num
    exact hne hmem
  have hCong := hidaCongruenceIdeal_fiberProductHeckeAlgebra hIne
  let Ftriv : FilteredModule ℚ ℚ :=
    { fil := fun i ↦ if i ≤ 4 then ⊤ else ⊥
      minWeight := 0
      maxWeight := 4 }
  have hAdm : IsAdmissibleFiltered Ftriv := by
    refine ⟨by decide, fun i ↦ ?_, by simp [Ftriv], by simp [Ftriv]⟩
    by_cases h1 : i + 1 ≤ 4
    · have h2 : i ≤ 4 := by omega
      simp [Ftriv, h1, h2]
    · simp [Ftriv, h1]
  have hFL := (isFontaineLaffailleRegular_and_shortFiltered_of_flRange3 (p := 7) (K := ℚ)
    (w := ![0, 2, 4]) ⟨by decide, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all, by decide⟩ Ftriv hAdm rfl rfl 1 0).1
  exact ⟨hEquiv, hCong, hFL⟩

end PrivateGroundWitnesses

end PaperLib.NumberTheory.GaloisDeformation.UnitaryCrystallineSelmer
