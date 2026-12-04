/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.BostEvaluationSlope
public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.AdelicSlopeBound
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaGluing

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GMA Matrix-Order Congruence Indices, Twisted Selmer Bounds, and Minimal Arakelov Slopes

Connects the faithful conjugate-self-dual (CSD) glued generalized matrix algebras (GMAs) of
`AutomorphicGmaGluing` to exact `p`-adic matrix-order congruence indices, Bellaïche--Chenevier
twisted Selmer length upper bounds via `offDiagPathDepth_le_twistedSelmer_length`, and Bost
minimal Arakelov slope lower bounds on metrized source bundles (Bellaïche--Chenevier 2009, Ch. 1
Theorem 1.5.5; Shin 2011; Caraiani 2012; Tate 1962; Bost 1996, §3):

1. **Matrix-Order Congruence Index**: `gluedMatrixOrderQuotient`, `gluedMatrixOrderQuotientEquiv`,
   `length_gluedMatrixOrderQuotient_eq`, `natCard_padicInt_quotient_pow`,
   `natCard_gluedMatrixOrderQuotient_padicInt`, `log_natCard_gluedMatrixOrderQuotient_padicInt`.
2. **Path-Cover Combinatorics & GMA-to-Selmer Bridge**: `logarithmicCongruenceIndex`,
   `offDiagIdealLength_le_offDiagPathDepth_iff`, `totalOffDiagLength_eq_minPairIdealLength_rankTwo`,
   `pathEdges`, `pathWeight`, `pathCoverEdgeMult`, `totalOffDiagLength_le_sum_pathCoverEdgeMult`,
   `IsBellaicheChenevierSelmerData`, `weightedPathDepthSum_le_sum_twistedSelmerLengths`,
   `logarithmicCongruenceIndex_le_sum_selmerLengths`,
   `logarithmicCongruenceIndex_le_sum_selmerLengths_rankTwo`,
   `logarithmicCongruenceIndex_le_single_selmerLength_rankTwo`.
3. **Minimal Arakelov Slope Bounds**: `sourceBundleMinSlope`, `IsCongruenceIndexBoundedBundle`,
   `exists_quotientArakelovSlope_eq_sourceBundleMinSlope`, `sourceBundleMinSlope_rankShiftDegree`,
   `sourceBundleMinSlope_adelicTwistDegree_top`, `sourceBundle_minSlope_ge_neg_congruenceIndex`,
   `sourceBundle_minSlope_ge_neg_sum_selmerLengths`.
4. **Closed `0`-Binder Realizations & Drop-One Sharpness**: `sampleTwoBlockFreeRep`,
   `sampleTwoBlock_padicFive_twistedSelmer_ground`, `sampleThreeBlock_padicFive_pathCover_ground`,
   `sourceBundle_ratFinTwo_exact_attainment`, and four sharpness counterexamples.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324** (2009), MR2656025.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), 1645--1741, MR2776364.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), 2311--2413, MR2972460.
* J. Tate, *Duality theorems in Galois cohomology over number fields*,
  Proc. ICM Stockholm (1962), 288--295, MR0175892.
* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*,
  Duke Math. J. **82** (1996), 21--70, MR1387221.
-/

public section

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.CongruenceIndexSelmer

open scoped BigOperators PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.AutomorphicGmaGluing

/-! ### Section 1: Matrix-Order Congruence Quotient over DVRs and `ℤ_[p]` -/

section MatrixOrderCongruenceIndex

/-- Ambient matrix-order congruence quotient `M_{r_p}(𝒪) ⧸ E(D)` measuring the integral index of
the glued tiled GMA `E(D)` inside the full matrix order `M_{r_p}(𝒪)`. -/
abbrev gluedMatrixOrderQuotient (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D) : Type _ :=
  Matrix (Fin D.blockCount) (Fin D.blockCount) 𝒪 ⧸
    LinearMap.range (tiledToMatrixAlgHom (gluedTiledAlgebra 𝒪 ϖ D hD)).toLinearMap

/-- Explicit `𝒪`-linear isomorphism decomposing `gluedMatrixOrderQuotient 𝒪 ϖ D hD` into the
product of corner quotients `∏_{(i, j)} 𝒪 ⧸ (ϖ ^ a_{ij})`. -/
noncomputable def gluedMatrixOrderQuotientEquiv (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D) :
    gluedMatrixOrderQuotient 𝒪 ϖ D hD ≃ₗ[𝒪]
      ((p : Fin D.blockCount × Fin D.blockCount) →
        (𝒪 ⧸ Ideal.span {ϖ ^ D.offDiagIdealLength p.1 p.2})) := by
  let T := gluedTiledAlgebra 𝒪 ϖ D hD
  let φ : Matrix (Fin D.blockCount) (Fin D.blockCount) 𝒪 →ₗ[𝒪]
      ((p : Fin D.blockCount × Fin D.blockCount) →
        (𝒪 ⧸ Ideal.span {ϖ ^ D.offDiagIdealLength p.1 p.2})) :=
    { toFun := fun A p => Ideal.Quotient.mk (Ideal.span {ϖ ^ D.offDiagIdealLength p.1 p.2})
        (A p.1 p.2)
      map_add' := fun _ _ => by ext p; exact map_add _ _ _
      map_smul' := fun r A => by
        ext p; change Ideal.Quotient.mk _ (r * A p.1 p.2) = r • Ideal.Quotient.mk _ (A p.1 p.2)
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] }
  have hker : LinearMap.ker φ = LinearMap.range (tiledToMatrixAlgHom T).toLinearMap := by
    ext A; rw [LinearMap.mem_ker, funext_iff]; constructor
    · intro hA
      obtain ⟨x, hx⟩ := (mem_range_tiledToMatrixAlgHom_iff T A).mpr fun i j =>
        (Ideal.Quotient.eq_zero_iff_mem).mp (hA (i, j))
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩ ⟨i, j⟩; exact (Ideal.Quotient.eq_zero_iff_mem).mpr (x.entry i j).2
  have hsurj : Function.Surjective φ := fun q => by
    choose f hf using fun p : Fin D.blockCount × Fin D.blockCount =>
      Ideal.Quotient.mk_surjective (q p)
    exact ⟨Matrix.of fun i j => f (i, j), by ext ⟨i, j⟩; exact hf (i, j)⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- **Exact DVR Matrix-Order Congruence Length**: over a DVR `(𝒪, ϖ)` with uniformizer `ϖ`,
`Module.length 𝒪 (gluedMatrixOrderQuotient 𝒪 ϖ D hD) = (totalOffDiagLength D : ℕ∞)`. -/
theorem length_gluedMatrixOrderQuotient_eq {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D) :
    Module.length 𝒪 (gluedMatrixOrderQuotient 𝒪 ϖ D hD) = (totalOffDiagLength D : ℕ∞) := by
  rw [(gluedMatrixOrderQuotientEquiv 𝒪 ϖ D hD).length_eq, Module.length_pi_of_fintype]
  simp_rw [dvr_length_quotient_pow_uniformizer hϖ]
  rw [← Nat.cast_sum, Fintype.sum_prod_type]; rfl

/-- Exact cardinality of the cyclic `p`-adic quotient `ℤ_[p] ⧸ (p ^ k)` equals `p ^ k`. -/
@[simp]
theorem natCard_padicInt_quotient_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) = p ^ k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have hsurj : Function.Surjective (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := fun z =>
    ⟨(z.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let e1 : (ℤ_[p] ⧸ RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k))) ≃+*
      ZMod (p ^ k) := RingHom.quotientKerEquivOfSurjective hsurj
  let e0 : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ k}) ≃+*
      (ℤ_[p] ⧸ RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k))) :=
    Ideal.quotEquivOfEq (PadicInt.ker_toZModPow k).symm
  rw [Nat.card_congr (e0.trans e1).toEquiv, Nat.card_zmod]

/-- **Exact `p`-Adic Matrix-Order Congruence Index**:
`Nat.card (gluedMatrixOrderQuotient ℤ_[D.prime] D.prime D hD) = D.prime ^ totalOffDiagLength D`. -/
@[simp]
theorem natCard_gluedMatrixOrderQuotient_padicInt (D : AutomorphicGmaGluingDatum)
    [Fact D.prime.Prime] (hD : IsAdmissibleGluingDatum D) :
    Nat.card (gluedMatrixOrderQuotient ℤ_[D.prime] (D.prime : ℤ_[D.prime]) D hD) =
      D.prime ^ totalOffDiagLength D := by
  rw [Nat.card_congr
      (gluedMatrixOrderQuotientEquiv ℤ_[D.prime] (D.prime : ℤ_[D.prime]) D hD).toEquiv,
    Nat.card_pi]
  simp_rw [natCard_padicInt_quotient_pow]
  rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_prod_type]; rfl

/-- **Exact Logarithmic `p`-Adic Matrix-Order Index Identity**:
`Real.log |M_{r_p}(ℤ_[p]) ⧸ E(D)| = totalOffDiagLength D * Real.log p`. -/
theorem log_natCard_gluedMatrixOrderQuotient_padicInt (D : AutomorphicGmaGluingDatum)
    [Fact D.prime.Prime] (hD : IsAdmissibleGluingDatum D) :
    Real.log (Nat.card
        (gluedMatrixOrderQuotient ℤ_[D.prime] (D.prime : ℤ_[D.prime]) D hD) : ℝ) =
      (totalOffDiagLength D : ℝ) * Real.log (D.prime : ℝ) := by
  rw [natCard_gluedMatrixOrderQuotient_padicInt D hD, Nat.cast_pow, Real.log_pow]

end MatrixOrderCongruenceIndex

/-! ### Section 2: Path-Cover Combinatorics & Genuine GMA-to-Selmer Congruence-Index Bridge -/

section LogarithmicCongruenceIndex

/-- Global logarithmic congruence index `∑_{p ∈ S} totalOffDiagLength (D p) * log p`. -/
@[expose]
noncomputable def logarithmicCongruenceIndex (S : Finset ℕ)
    (D : ℕ → AutomorphicGmaGluingDatum) : ℝ :=
  ∑ p ∈ S, (totalOffDiagLength (D p) : ℝ) * Real.log (p : ℝ)

/-- Nonnegativity of `logarithmicCongruenceIndex S D` whenever every `p ∈ S` satisfies `1 ≤ p`. -/
theorem logarithmicCongruenceIndex_nonneg (S : Finset ℕ) (D : ℕ → AutomorphicGmaGluingDatum)
    (hS : ∀ p ∈ S, 1 ≤ p) : 0 ≤ logarithmicCongruenceIndex S D :=
  Finset.sum_nonneg fun p hp =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hS p hp))

/-- Product-to-sum identity `logarithmicCongruenceIndex S D = log (∏_{p ∈ S} p ^ L_off(D p))`. -/
theorem logarithmicCongruenceIndex_eq_log_prod (S : Finset ℕ) (D : ℕ → AutomorphicGmaGluingDatum)
    (hS : ∀ p ∈ S, 1 ≤ p) :
    logarithmicCongruenceIndex S D =
      Real.log (∏ p ∈ S, (p : ℝ) ^ totalOffDiagLength (D p)) := by
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) _).symm
  · intro p hp; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hS p hp; omega))

/-- Expresses `logarithmicCongruenceIndex S D` as the sum of genuine `p`-adic matrix-order
logarithmic cardinalities `∑_{p ∈ S} log |M_{r_p}(ℤ_[p]) ⧸ E(D p)|`. -/
theorem logarithmicCongruenceIndex_eq_sum_log_natCard_padicInt (S : Finset ℕ)
    (D : ℕ → AutomorphicGmaGluingDatum)
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p)) :
    logarithmicCongruenceIndex S D =
      ∑ p ∈ S.attach,
        let _ : Fact (D p.1).prime.Prime := ⟨(hD p.1 p.2).1⟩
        Real.log (Nat.card (gluedMatrixOrderQuotient ℤ_[(D p.1).prime]
          ((D p.1).prime : ℤ_[(D p.1).prime]) (D p.1) (hD p.1 p.2)) : ℝ) := by
  rw [logarithmicCongruenceIndex, ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : Fact (D p.1).prime.Prime := ⟨(hD p.1 p.2).1⟩
  rw [log_natCard_gluedMatrixOrderQuotient_padicInt (D p.1) (hD p.1 p.2), hprime p.1 p.2]

private lemma totalOffDiagLength_eq_sum_offDiag {D : AutomorphicGmaGluingDatum}
    (hdiag : ∀ i : Fin D.blockCount, D.offDiagIdealLength i i = 0) :
    totalOffDiagLength D =
      ∑ i : Fin D.blockCount, ∑ j ∈ Finset.univ.filter (· ≠ i), D.offDiagIdealLength i j := by
  rw [totalOffDiagLength_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ i)]
  have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin D.blockCount => ¬ j ≠ i),
      D.offDiagIdealLength i j) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [not_not.mp (Finset.mem_filter.mp hj).2, hdiag i]
  rw [hzero, add_zero]

/-- Lower bound `∑_{p ∈ S} minPairIdealLength (D p) * log p ≤ logarithmicCongruenceIndex S D`. -/
theorem minPairIdealLength_log_le_logarithmicCongruenceIndex (S : Finset ℕ)
    (D : ℕ → AutomorphicGmaGluingDatum)
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p)) :
    ∑ p ∈ S, (minPairIdealLength (D p) : ℝ) * Real.log (p : ℝ) ≤
      logarithmicCongruenceIndex S D := by
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_
    (Real.log_nonneg (by exact_mod_cast (hprime p hp ▸ (hD p hp).1).one_lt.le))
  norm_cast
  obtain ⟨i, j, hij, hEq⟩ := exists_pairIdealLength_eq_minPairIdealLength (hD p hp).2.1
  rw [← hEq, pairIdealLength_def, totalOffDiagLength_def,
    ← Fintype.sum_prod_type (f := fun q : Fin (D p).blockCount × Fin (D p).blockCount =>
      (D p).offDiagIdealLength q.1 q.2)]
  have hne : ((i, j) : Fin (D p).blockCount × Fin (D p).blockCount) ≠ (j, i) :=
    fun h => hij (congrArg Prod.fst h)
  rw [← Finset.sum_pair (f := fun q : Fin (D p).blockCount × Fin (D p).blockCount =>
    (D p).offDiagIdealLength q.1 q.2) hne]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **Exact Strict-Triangle-Slack Criterion**: for an admissible datum `D`, modulus `m`, and
block indices `(i, j)`, `a_{ij} ≤ offDiagPathDepth D m i j` iff `a_{ij} ≤ m` and every
intermediate block `k ∉ {i, j}` satisfies `2 * a_{ij} ≤ a_{ik} + a_{kj}`. -/
theorem offDiagIdealLength_le_offDiagPathDepth_iff {D : AutomorphicGmaGluingDatum}
    (hD : IsAdmissibleGluingDatum D) (m : ℕ) (i j : Fin D.blockCount) :
    D.offDiagIdealLength i j ≤ offDiagPathDepth D m i j ↔
      D.offDiagIdealLength i j ≤ m ∧
        ∀ k : Fin D.blockCount, k ≠ i → k ≠ j →
          2 * D.offDiagIdealLength i j ≤ D.offDiagIdealLength i k + D.offDiagIdealLength k j := by
  constructor
  · intro hle
    refine ⟨hle.trans (offDiagPathDepth_le_modulus D m i j), fun k hki hkj => ?_⟩
    have := hD.2.2.2.2.1 i k j; have := hle.trans (offDiagPathDepth_le_intermediate D m hki hkj)
    omega
  · rintro ⟨hm, hslack⟩
    rcases offDiagPathDepth_eq_modulus_or_exists_intermediate D m i j with hd | ⟨k, hki, hkj, hd⟩
    · rwa [hd]
    · have := hslack k hki hkj; have := hD.2.2.2.2.1 i k j; omega

/-- In rank `2` (`D.blockCount = 2`), `totalOffDiagLength D = minPairIdealLength D`. -/
theorem totalOffDiagLength_eq_minPairIdealLength_rankTwo {D : AutomorphicGmaGluingDatum}
    (hD : IsAdmissibleGluingDatum D) (h2 : D.blockCount = 2) :
    totalOffDiagLength D = minPairIdealLength D := by
  obtain ⟨i, j, hij, hEq⟩ := exists_pairIdealLength_eq_minPairIdealLength hD.2.1
  rw [← hEq, pairIdealLength_def, totalOffDiagLength_eq_sum_offDiag hD.2.2.2.1]
  have hmem2 : ∀ x : Fin D.blockCount, x = i ∨ x = j := fun x => by
    have : x.1 < 2 := h2 ▸ x.2; have : i.1 < 2 := h2 ▸ i.2; have : j.1 < 2 := h2 ▸ j.2
    have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases hxi : x.1 = i.1
    · exact Or.inl (Fin.ext hxi)
    · exact Or.inr (Fin.ext (by omega))
  have hflt : ∀ x : Fin D.blockCount,
      Finset.univ.filter (· ≠ x) = {if x = i then j else i} := fun x => by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hmem2 x with rfl | rfl <;> rcases hmem2 y with rfl | rfl <;> simp [hij, hij.symm]
  simp_rw [hflt, Finset.sum_singleton]
  rw [show (Finset.univ : Finset (Fin D.blockCount)) = {i, j} by ext x; simp [hmem2 x],
    Finset.sum_pair hij]; simp [hij.symm]

/-- In rank `2`, every tiling exponent `a_{uv}` is bounded by `minPairIdealLength D`. -/
theorem offDiagIdealLength_le_minPairIdealLength_rankTwo {D : AutomorphicGmaGluingDatum}
    (hD : IsAdmissibleGluingDatum D) (h2 : D.blockCount = 2) (u v : Fin D.blockCount) :
    D.offDiagIdealLength u v ≤ minPairIdealLength D := by
  rw [← totalOffDiagLength_eq_minPairIdealLength_rankTwo hD h2, totalOffDiagLength_def]
  exact (Finset.single_le_sum (f := fun b => D.offDiagIdealLength u b) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)).trans (Finset.single_le_sum (f := fun a => ∑ b, D.offDiagIdealLength a b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))

/-- Directed edges along a vertex path `u → v₁ → ... → v_t`. -/
@[expose]
def pathEdges {r : ℕ} : Fin r → List (Fin r) → List (Fin r × Fin r)
  | _, [] => []
  | u, v :: vs => (u, v) :: pathEdges v vs

/-- Total tiling-valuation weight along a directed vertex path starting at `u`. -/
@[expose]
def pathWeight (D : AutomorphicGmaGluingDatum) (u : Fin D.blockCount)
    (vs : List (Fin D.blockCount)) : ℕ :=
  ((pathEdges u vs).map fun e => D.offDiagIdealLength e.1 e.2).sum

/-- **Triangle-Inequality Path Domination**: for any admissible gluing datum `D`, start block `u`,
and path `vs`, `D.offDiagIdealLength u (vs.getLastD u) ≤ pathWeight D u vs`. -/
theorem offDiagIdealLength_le_pathWeight {D : AutomorphicGmaGluingDatum}
    (hD : IsAdmissibleGluingDatum D) (u : Fin D.blockCount) (vs : List (Fin D.blockCount)) :
    D.offDiagIdealLength u (vs.getLastD u) ≤ pathWeight D u vs := by
  induction vs generalizing u with
  | nil => simp [pathWeight, pathEdges, hD.2.2.2.1 u]
  | cons v rest ih =>
      simp only [List.getLastD_cons, pathWeight, pathEdges, List.map_cons, List.sum_cons]
      exact (hD.2.2.2.2.1 u v (rest.getLastD v)).trans (Nat.add_le_add_left (ih v) _)

/-- Total multiplicity of a directed edge `(u, v)` across a family of covering paths
`paths i j` indexed by all ordered off-diagonal block pairs `i ≠ j`. -/
@[expose]
def pathCoverEdgeMult {r : ℕ} (paths : Fin r → Fin r → List (Fin r)) (u v : Fin r) : ℕ :=
  ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (· ≠ i), (pathEdges i (paths i j)).count (u, v)

private lemma list_sum_map_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (f : α → ℕ) : (l.map f).sum = ∑ a : α, l.count a * f a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      rw [← Finset.sum_erase_add Finset.univ (fun a => xs.count a * f a) (Finset.mem_univ x),
        ← Finset.sum_erase_add Finset.univ
          (fun a => (xs.count a + if (x == a) = true then 1 else 0) * f a) (Finset.mem_univ x)]
      have h1 : (∑ a ∈ Finset.univ.erase x,
          (xs.count a + if (x == a) = true then 1 else 0) * f a) =
          ∑ a ∈ Finset.univ.erase x, xs.count a * f a :=
        Finset.sum_congr rfl fun a ha => by
          simp [beq_false_of_ne (Ne.symm (Finset.mem_erase.mp ha).1)]
      rw [h1]; simp only [beq_self_eq_true, ↓reduceIte]; ring

/-- **General-Rank Triangle-Inequality Path-Cover Bound**: for any admissible gluing datum `D`
and any family of paths `paths i j` from `i` to `j` (`i ≠ j`) using only off-diagonal steps,
`totalOffDiagLength D ≤ ∑_{u ≠ v} pathCoverEdgeMult paths u v * a_{uv}`. -/
theorem totalOffDiagLength_le_sum_pathCoverEdgeMult {D : AutomorphicGmaGluingDatum}
    (hD : IsAdmissibleGluingDatum D)
    (paths : Fin D.blockCount → Fin D.blockCount → List (Fin D.blockCount))
    (h_end : ∀ i j : Fin D.blockCount, i ≠ j → (paths i j).getLastD i = j)
    (h_off : ∀ i j : Fin D.blockCount, i ≠ j → ∀ e ∈ pathEdges i (paths i j), e.1 ≠ e.2) :
    totalOffDiagLength D ≤
      ∑ u : Fin D.blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult paths u v * D.offDiagIdealLength u v := by
  rw [totalOffDiagLength_eq_sum_offDiag hD.2.2.2.1]
  have hstep : ∀ i : Fin D.blockCount, ∀ j ∈ Finset.univ.filter (· ≠ i),
      D.offDiagIdealLength i j ≤ ∑ u : Fin D.blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        (pathEdges i (paths i j)).count (u, v) * D.offDiagIdealLength u v := fun i j hj => by
    have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
    have hle : D.offDiagIdealLength i j ≤ ∑ u, ∑ v,
        (pathEdges i (paths i j)).count (u, v) * D.offDiagIdealLength u v := by
      have h1 := offDiagIdealLength_le_pathWeight hD i (paths i j)
      rw [h_end i j hij, pathWeight,
        list_sum_map_eq_sum_count (pathEdges i (paths i j))
          (fun e => D.offDiagIdealLength e.1 e.2),
        Fintype.sum_prod_type] at h1
      exact h1
    refine hle.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ u),
      show (∑ v ∈ Finset.univ.filter (fun v : Fin D.blockCount => ¬ v ≠ u),
        (pathEdges i (paths i j)).count (u, v) * D.offDiagIdealLength u v) = 0 from
        Finset.sum_eq_zero fun v hv => by
          have hvu : v = u := not_not.mp (Finset.mem_filter.mp hv).2
          rw [List.count_eq_zero_of_not_mem (fun hm => h_off i j hij (u, v) hm hvu.symm),
            zero_mul],
      add_zero]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hstep i j hj).trans_eq ?_
  simp_rw [pathCoverEdgeMult, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]

/-- Ratio character `χ_i * χ_j⁻¹ : G →* (𝒪 ⧸ (ϖ^m))ˣ` attached to `ρ` at `m ≤ minPair`. -/
abbrev gluedRatioChar {𝒪 G : Type*} [CommRing 𝒪] [Group G]
    (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    {m : ℕ} (hm : m ≤ minPairIdealLength D) (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G)
    (i j : Fin D.blockCount) : G →* (𝒪 ⧸ Ideal.span {ϖ ^ m})ˣ :=
  ratioChar
    (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ
      (gluedGma_totalReducibilityIdeal_le 𝒪 ϖ D hD hm) i)
    (extTotalDiagChar (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) ρ
      (gluedGma_totalReducibilityIdeal_le 𝒪 ϖ D hD hm) j)

/-- Linear Selmer structure type on local cohomology for `gluedRatioChar ϖ D hD hm ρ i j`. -/
abbrev GluedSelmerStruct {𝒪 G V : Type*} [CommRing 𝒪] [Group G]
    (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    {m : ℕ} (hm : m ≤ minPairIdealLength D) (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G)
    (i j : Fin D.blockCount) (decomp : V → Subgroup G) : Type _ :=
  NumberTheory.LinearSelmerStructure (𝒪 ⧸ Ideal.span {ϖ ^ m})
    (fun v => TwistedH1 (𝒪 ⧸ Ideal.span {ϖ ^ m}) (decomp v) (𝒪 ⧸ Ideal.span {ϖ ^ m})
      ((gluedRatioChar ϖ D hD hm ρ i j).comp (decomp v).subtype))

/-- Twisted Selmer module attached to `(i, j)` for a glued GMA representation `ρ`. -/
abbrev gluedTwistedSelmer {𝒪 G V : Type*} [CommRing 𝒪] [Group G]
    (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    {m : ℕ} (hm : m ≤ minPairIdealLength D) (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G)
    (i j : Fin D.blockCount) (decomp : V → Subgroup G)
    (F : GluedSelmerStruct ϖ D hD hm ρ i j decomp) :=
  twistedSelmerModule (gluedRatioChar ϖ D hD hm ρ i j) decomp F

/-- Standalone predicate bundling local-condition membership for all off-diagonal extension
classes, diagonal-character separation at a witness `g₀ : G`, and `𝒪`-module generation of
`OffDiagQuot` by the `(i, j)`-entries of `ρ(G)`. -/
@[expose]
def IsBellaicheChenevierSelmerData {𝒪 G V : Type*} [CommRing 𝒪] [Group G]
    (ϖ : 𝒪) (D : AutomorphicGmaGluingDatum) (hD : IsAdmissibleGluingDatum D)
    {m : ℕ} (hm : m ≤ minPairIdealLength D) (ρ : GmaRepHom (gluedGma 𝒪 ϖ D hD) G)
    {i j : Fin D.blockCount} (hij : i ≠ j) (decomp : V → Subgroup G)
    (F : GluedSelmerStruct ϖ D hD hm ρ i j decomp) : Prop :=
  (∀ (φ : OffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j
      →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}] (𝒪 ⧸ Ideal.span {ϖ ^ m})) (v : V),
    twistedLocalize (𝒪 ⧸ Ideal.span {ϖ ^ m}) G (𝒪 ⧸ Ideal.span {ϖ ^ m})
      (gluedRatioChar ϖ D hD hm ρ i j) decomp v
      (totalExtClassHom (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m})
        (𝒪 ⧸ Ideal.span {ϖ ^ m}) ρ (gluedGma_totalReducibilityIdeal_le 𝒪 ϖ D hD hm)
        i j hij φ) ∈ F.localCond v) ∧
  (∃ g₀ : G,
    (ρ.rho g₀).entry i j ∈
      (gluedGma 𝒪 ϖ D hD).offDiagPathSubmodule (Ideal.span {ϖ ^ m}) i j ∧
    IsUnit (((gluedRatioChar ϖ D hD hm ρ i j g₀ : (𝒪 ⧸ Ideal.span {ϖ ^ m})ˣ) :
      𝒪 ⧸ Ideal.span {ϖ ^ m}) - 1)) ∧
  Submodule.span 𝒪 (Set.range fun g : G =>
    mkOffDiagQuot (gluedGma 𝒪 ϖ D hD) (Ideal.span {ϖ ^ m}) i j ((ρ.rho g).entry i j)) = ⊤

/-- **Weighted Path-Depth to Twisted Selmer Length Bridge**: aggregates
`AutomorphicGmaGluing.offDiagPathDepth_le_twistedSelmer_length` across primes `p ∈ S` and
off-diagonal pairs `(u, v)` with weights `w p u v` (requiring Bellaïche--Chenevier hypotheses
only on active pairs `w p u v ≠ 0`). -/
theorem weightedPathDepthSum_le_sum_twistedSelmerLengths (S : Finset ℕ)
    (D : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 G V : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (G p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p))
    (w : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → ℕ)
    (m : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → ℕ)
    (hm : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, m p u v ≤ minPairIdealLength (D p))
    (ρ : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp)) (G p))
    (decomp : ∀ p, V p → Subgroup (G p))
    (F : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount),
      GluedSelmerStruct (ϖ p) (D p) (hD p hp) (hm p hp u v) (ρ p hp) u v (decomp p))
    (hbc : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount) (huv : u ≠ v), w p u v ≠ 0 →
      IsBellaicheChenevierSelmerData (ϖ p) (D p) (hD p hp) (hm p hp u v) (ρ p hp)
        huv (decomp p) (F p hp u v))
    (hfin : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount), u ≠ v → w p u v ≠ 0 →
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp) (hm p hp u v)
        (ρ p hp) u v (decomp p) (F p hp u v)) ≠ ⊤) :
    ∑ p ∈ S, ((∑ u : Fin (D p).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        w p u v * offDiagPathDepth (D p) (m p u v) u v : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ S.attach, ((∑ u : Fin (D p.1).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        w p.1 u v * (Module.length (𝒪 p.1)
          (gluedTwistedSelmer (ϖ p.1) (D p.1) (hD p.1 p.2) (hm p.1 p.2 u v) (ρ p.1 p.2)
            u v (decomp p.1) (F p.1 p.2 u v))).toNat : ℕ) : ℝ) * Real.log (p.1 : ℝ) := by
  rw [← Finset.sum_attach S]
  refine Finset.sum_le_sum fun p _ => ?_
  have hp1 : 1 ≤ p.1 := (hprime p.1 p.2 ▸ (hD p.1 p.2).1).one_lt.le
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp1))
  norm_cast
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
  by_cases hw : w p.1 u v = 0
  · simp [hw]
  · refine Nat.mul_le_mul_left _ ?_
    have huv : u ≠ v := Ne.symm (Finset.mem_filter.mp hv).2
    obtain ⟨hloc, ⟨g₀, hdiag, hsep⟩, hgen⟩ := hbc p.1 p.2 u v huv hw
    have hle := offDiagPathDepth_le_twistedSelmer_length (hϖ p.1 p.2) (D p.1) (hD p.1 p.2)
      (m p.1 u v) (ρ p.1 p.2)
      (gluedGma_totalReducibilityIdeal_le (𝒪 p.1) (ϖ p.1) (D p.1) (hD p.1 p.2) (hm p.1 p.2 u v))
      huv (decomp p.1) (F p.1 p.2 u v) hloc hdiag hsep hgen
    rw [← ENat.natCast_toNat (hfin p.1 p.2 u v huv hw)] at hle
    exact Nat.cast_le.mp hle

/-- **Global GMA-to-Selmer Bound on the Logarithmic Congruence Index**
(`logarithmicCongruenceIndex_le_sum_selmerLengths`):
for any finite set of primes `S` and family of admissible gluing data `D p` (`(D p).prime = p`,
arbitrary `r_p ≥ 2`) with triangle-inequality path covers `paths p` whose active edges satisfy
strict triangle slack `2 * a_{uv} ≤ a_{uk} + a_{kv}` and Bellaïche--Chenevier Theorem 1.5.5
hypotheses for glued GMA representations `ρ p` over DVRs `(𝒪 p, ϖ p)`, bounds
`logarithmicCongruenceIndex S D` by the path-cover-weighted sum of `gluedTwistedSelmer` lengths
directly via `AutomorphicGmaGluing.offDiagPathDepth_le_twistedSelmer_length`. -/
theorem logarithmicCongruenceIndex_le_sum_selmerLengths (S : Finset ℕ)
    (D : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 G V : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (G p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p))
    (paths : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → List (Fin (D p).blockCount))
    (h_end : ∀ p ∈ S, ∀ i j : Fin (D p).blockCount, i ≠ j → (paths p i j).getLastD i = j)
    (h_off : ∀ p ∈ S, ∀ i j : Fin (D p).blockCount, i ≠ j →
      ∀ e ∈ pathEdges i (paths p i j), e.1 ≠ e.2)
    (m : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → ℕ)
    (hm_le : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, m p u v ≤ minPairIdealLength (D p))
    (hm_ge : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 → (D p).offDiagIdealLength u v ≤ m p u v)
    (hslack : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 → ∀ k : Fin (D p).blockCount, k ≠ u → k ≠ v →
        2 * (D p).offDiagIdealLength u v ≤
          (D p).offDiagIdealLength u k + (D p).offDiagIdealLength k v)
    (ρ : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp)) (G p))
    (decomp : ∀ p, V p → Subgroup (G p))
    (F : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount),
      GluedSelmerStruct (ϖ p) (D p) (hD p hp) (hm_le p hp u v) (ρ p hp) u v (decomp p))
    (hbc : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount) (huv : u ≠ v),
      pathCoverEdgeMult (paths p) u v ≠ 0 →
      IsBellaicheChenevierSelmerData (ϖ p) (D p) (hD p hp) (hm_le p hp u v) (ρ p hp)
        huv (decomp p) (F p hp u v))
    (hfin : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount), u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 →
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp) (hm_le p hp u v)
        (ρ p hp) u v (decomp p) (F p hp u v)) ≠ ⊤) :
    logarithmicCongruenceIndex S D ≤
      ∑ p ∈ S.attach, ((∑ u : Fin (D p.1).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p.1) u v * (Module.length (𝒪 p.1)
          (gluedTwistedSelmer (ϖ p.1) (D p.1) (hD p.1 p.2) (hm_le p.1 p.2 u v) (ρ p.1 p.2)
            u v (decomp p.1) (F p.1 p.2 u v))).toNat : ℕ) : ℝ) * Real.log (p.1 : ℝ) := by
  have h1 : logarithmicCongruenceIndex S D ≤
      ∑ p ∈ S, ((∑ u : Fin (D p).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p) u v *
          offDiagPathDepth (D p) (m p u v) u v : ℕ) : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp1 : 1 ≤ p := (hprime p hp ▸ (hD p hp).1).one_lt.le
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp1))
    norm_cast
    refine (totalOffDiagLength_le_sum_pathCoverEdgeMult (hD p hp) (paths p)
      (h_end p hp) (h_off p hp)).trans (Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun v hv => ?_)
    by_cases hw : pathCoverEdgeMult (paths p) u v = 0
    · simp [hw]
    · have huv : u ≠ v := Ne.symm (Finset.mem_filter.mp hv).2
      exact Nat.mul_le_mul_left _
        ((offDiagIdealLength_le_offDiagPathDepth_iff (hD p hp) (m p u v) u v).mpr
          ⟨hm_ge p hp u v huv hw, hslack p hp u v huv hw⟩)
  exact h1.trans (weightedPathDepthSum_le_sum_twistedSelmerLengths S D 𝒪 G V ϖ hϖ hprime hD
    (fun p => pathCoverEdgeMult (paths p)) m hm_le ρ decomp F hbc hfin)

private lemma pathCoverEdgeMult_direct {r : ℕ} {u v : Fin r} (huv : u ≠ v) :
    pathCoverEdgeMult (fun (_ : Fin r) (j : Fin r) => [j]) u v = 1 := by
  rw [pathCoverEdgeMult, Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp [pathEdges]
    · intro j _ hjv
      have hne : (u, j) ≠ (u, v) := fun h => hjv (congrArg Prod.snd h)
      simp [pathEdges, List.count_cons, beq_false_of_ne hne]
    · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.symm⟩)).elim
  · intro i _ hiu
    exact Finset.sum_eq_zero fun j _ => by
      have hne : (i, j) ≠ (u, v) := fun h => hiu (congrArg Prod.fst h)
      simp [pathEdges, List.count_cons, beq_false_of_ne hne]
  · intro hmem; exact (hmem (Finset.mem_univ u)).elim

/-- **Exact Rank-2 GMA-to-Selmer Bridge (Zero Path-Cover or Slack Hypotheses)**:
for rank-`2` admissible gluing data `(D p).blockCount = 2`, taking
`m p u v = (D p).offDiagIdealLength u v ≤ minPairIdealLength (D p)` eliminates all path-cover
and slack hypotheses, bounding `logarithmicCongruenceIndex S D` by the unweighted sum of
off-diagonal `gluedTwistedSelmer` lengths. -/
theorem logarithmicCongruenceIndex_le_sum_selmerLengths_rankTwo (S : Finset ℕ)
    (D : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 G V : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (G p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p))
    (h2 : ∀ p ∈ S, (D p).blockCount = 2)
    (ρ : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp)) (G p))
    (decomp : ∀ p, V p → Subgroup (G p))
    (F : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount),
      GluedSelmerStruct (ϖ p) (D p) (hD p hp)
        (offDiagIdealLength_le_minPairIdealLength_rankTwo (hD p hp) (h2 p hp) u v)
        (ρ p hp) u v (decomp p))
    (hbc : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount) (huv : u ≠ v),
      IsBellaicheChenevierSelmerData (ϖ p) (D p) (hD p hp)
        (offDiagIdealLength_le_minPairIdealLength_rankTwo (hD p hp) (h2 p hp) u v)
        (ρ p hp) huv (decomp p) (F p hp u v))
    (hfin : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount), u ≠ v →
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp)
        (offDiagIdealLength_le_minPairIdealLength_rankTwo (hD p hp) (h2 p hp) u v)
        (ρ p hp) u v (decomp p) (F p hp u v)) ≠ ⊤) :
    logarithmicCongruenceIndex S D ≤
      ∑ p ∈ S.attach, ((∑ u : Fin (D p.1).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        (Module.length (𝒪 p.1) (gluedTwistedSelmer (ϖ p.1) (D p.1) (hD p.1 p.2)
          (offDiagIdealLength_le_minPairIdealLength_rankTwo (hD p.1 p.2) (h2 p.1 p.2) u v)
          (ρ p.1 p.2) u v (decomp p.1) (F p.1 p.2 u v))).toNat : ℕ) : ℝ) * Real.log (p.1 : ℝ) := by
  have hmain := logarithmicCongruenceIndex_le_sum_selmerLengths S D 𝒪 G V ϖ hϖ hprime hD
    (fun p _ j => [j]) (fun _ _ _ _ _ => rfl)
    (fun _ _ i j hij e he => by
      simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he; rwa [he])
    (fun p u v => (D p).offDiagIdealLength u v)
    (fun p hp u v => offDiagIdealLength_le_minPairIdealLength_rankTwo (hD p hp) (h2 p hp) u v)
    (fun _ _ _ _ _ _ => le_rfl)
    (fun p hp u v huv _ k hku hkv => by
      have hu : u.1 < 2 := h2 p hp ▸ u.2; have hv : v.1 < 2 := h2 p hp ▸ v.2
      have hk : k.1 < 2 := h2 p hp ▸ k.2
      have : k.1 ≠ u.1 := fun h => hku (Fin.ext h)
      have : k.1 ≠ v.1 := fun h => hkv (Fin.ext h)
      have : u.1 ≠ v.1 := fun h => huv (Fin.ext h); omega)
    ρ decomp F (fun p hp u v huv _ => hbc p hp u v huv) (fun p hp u v huv _ => hfin p hp u v huv)
  refine hmain.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
  congr 1; norm_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
  rw [pathCoverEdgeMult_direct (Ne.symm (Finset.mem_filter.mp hv).2), one_mul]

/-- **Single-Corner Exact Rank-2 GMA-to-Selmer Bridge**:
for rank-`2` admissible data `(D p).blockCount = 2`, evaluating at the single corner `(0, 1)` at
modulus `m p = minPairIdealLength (D p) = totalOffDiagLength (D p)` bounds
`logarithmicCongruenceIndex S D` by a single twisted Selmer length per prime. -/
theorem logarithmicCongruenceIndex_le_single_selmerLength_rankTwo (S : Finset ℕ)
    (D : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 G V : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (G p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p))
    (h2 : ∀ p ∈ S, (D p).blockCount = 2)
    (ρ : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp)) (G p))
    (decomp : ∀ p, V p → Subgroup (G p))
    (F : ∀ p (hp : p ∈ S), GluedSelmerStruct (ϖ p) (D p) (hD p hp) le_rfl (ρ p hp)
      ⟨0, by have := h2 p hp; omega⟩ ⟨1, by have := h2 p hp; omega⟩ (decomp p))
    (hbc : ∀ p (hp : p ∈ S),
      IsBellaicheChenevierSelmerData (ϖ p) (D p) (hD p hp) le_rfl (ρ p hp)
        (show (⟨0, by have := h2 p hp; omega⟩ : Fin (D p).blockCount) ≠
            ⟨1, by have := h2 p hp; omega⟩ by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (decomp p) (F p hp))
    (hfin : ∀ p (hp : p ∈ S),
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp) le_rfl (ρ p hp)
        ⟨0, by have := h2 p hp; omega⟩ ⟨1, by have := h2 p hp; omega⟩ (decomp p) (F p hp)) ≠ ⊤) :
    logarithmicCongruenceIndex S D ≤
      ∑ p ∈ S.attach, ((Module.length (𝒪 p.1) (gluedTwistedSelmer (ϖ p.1) (D p.1) (hD p.1 p.2)
        le_rfl (ρ p.1 p.2) ⟨0, by have := h2 p.1 p.2; omega⟩ ⟨1, by have := h2 p.1 p.2; omega⟩
        (decomp p.1) (F p.1 p.2))).toNat : ℝ) * Real.log (p.1 : ℝ) := by
  rw [logarithmicCongruenceIndex, ← Finset.sum_attach S]
  refine Finset.sum_le_sum fun p _ => ?_
  have hp1 : 1 ≤ p.1 := (hprime p.1 p.2 ▸ (hD p.1 p.2).1).one_lt.le
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp1))
  norm_cast
  let i0 : Fin (D p.1).blockCount := ⟨0, by have := h2 p.1 p.2; omega⟩
  let i1 : Fin (D p.1).blockCount := ⟨1, by have := h2 p.1 p.2; omega⟩
  have h01 : i0 ≠ i1 := fun h => by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  obtain ⟨hloc, ⟨g₀, hdiag, hsep⟩, hgen⟩ := hbc p.1 p.2
  have hle := offDiagPathDepth_le_twistedSelmer_length (hϖ p.1 p.2) (D p.1) (hD p.1 p.2)
    (minPairIdealLength (D p.1)) (ρ p.1 p.2)
    (gluedGma_totalReducibilityIdeal_le (𝒪 p.1) (ϖ p.1) (D p.1) (hD p.1 p.2) le_rfl)
    h01 (decomp p.1) (F p.1 p.2) hloc hdiag hsep hgen
  have hdepth : offDiagPathDepth (D p.1) (minPairIdealLength (D p.1)) i0 i1 =
      totalOffDiagLength (D p.1) :=
    (offDiagPathDepth_rankTwo (h2 p.1 p.2) _ h01).trans
      (totalOffDiagLength_eq_minPairIdealLength_rankTwo (hD p.1 p.2) (h2 p.1 p.2)).symm
  rw [hdepth, ← ENat.natCast_toNat (hfin p.1 p.2)] at hle
  exact Nat.cast_le.mp hle

end LogarithmicCongruenceIndex

/-! ### Section 3: Minimal Arakelov Slope and Source-Bundle Congruence-Index Bound -/

section SourceBundleMinSlope

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Canonical *minimal Arakelov slope* `μ_min(W) = inf_{U < W} quotientArakelovSlope d U W` of a
submodule `W ≤ V` under an Arakelov degree functional `d : Submodule K V → ℝ`. -/
@[expose]
noncomputable def sourceBundleMinSlope (d : Submodule K V → ℝ) (W : Submodule K V) : ℝ :=
  sInf ((fun U : Submodule K V => Submodule.quotientArakelovSlope d U W) ''
    {U : Submodule K V | U < W})

section FiniteDimensionalSlope

variable [FiniteDimensional K V]

private lemma finrank_sub_pos {U W : Submodule K V} (hUW : U < W) :
    (0 : ℝ) < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

private lemma one_le_finrank_sub {U W : Submodule K V} (hUW : U < W) :
    (1 : ℝ) ≤ (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) := by
  have h1 : (Module.finrank K U : ℝ) + 1 ≤ (Module.finrank K W : ℝ) := by
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW
  linarith

/-- The set `{quotientArakelovSlope d U W | U < W}` is bounded below for any Arakelov degree. -/
theorem bddBelow_quotientArakelovSlope_image {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (W : Submodule K V) :
    BddBelow ((fun U : Submodule K V => Submodule.quotientArakelovSlope d U W) ''
      {U : Submodule K V | U < W}) := by
  by_cases hW : W = ⊥
  · subst hW
    rw [show {U : Submodule K V | U < ⊥} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun U h => not_lt_bot (show U < ⊥ from h),
      Set.image_empty]
    exact bddBelow_empty
  · let M : ℝ := max (Submodule.maximalArakelovSlope d W) 0
    refine ⟨min 0 (d W - (Module.finrank K W : ℝ) * M), ?_⟩
    rintro _ ⟨U, hUW, rfl⟩
    have hdiff_ge1 := one_le_finrank_sub hUW
    have hdU : d U ≤ (Module.finrank K W : ℝ) * M := by
      by_cases hU : U = ⊥
      · subst hU; rw [Submodule.IsArakelovDegree.map_bot (d := d)]
        exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
      · have hposU : (0 : ℝ) < (Module.finrank K U : ℝ) := by
          exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
        have hmul : d U ≤ (Module.finrank K U : ℝ) * M := by
          have := mul_le_mul_of_nonneg_left
            ((Submodule.arakelovSlope_le_maximalArakelovSlope (d := d) hU hUW.le).trans
              (le_max_left (Submodule.maximalArakelovSlope d W) 0)) hposU.le
          rwa [Submodule.arakelovSlope_def, mul_div_cancel₀ _ hposU.ne'] at this
        exact hmul.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Submodule.finrank_mono hUW.le) (le_max_right _ _))
    dsimp only
    rw [Submodule.quotientArakelovSlope_def, le_div_iff₀ (lt_of_lt_of_le zero_lt_one hdiff_ge1)]
    have := min_le_left 0 (d W - (Module.finrank K W : ℝ) * M)
    have := min_le_right 0 (d W - (Module.finrank K W : ℝ) * M)
    nlinarith

/-- Attainment of `sourceBundleMinSlope d W`: for every `W ≠ ⊥`, some proper subspace `U < W`
attains `Submodule.quotientArakelovSlope d U W = sourceBundleMinSlope d W`. -/
theorem exists_quotientArakelovSlope_eq_sourceBundleMinSlope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {W : Submodule K V} (hW : W ≠ ⊥) :
    ∃ U : Submodule K V, U < W ∧
      Submodule.quotientArakelovSlope d U W = sourceBundleMinSlope d W := by
  let b : ℝ := d W - (Module.finrank K W : ℝ) * max (Submodule.arakelovSlope d W) 0
  let T_sub : Set (Submodule K V) := {U : Submodule K V | U < W ∧ b ≤ d U}
  have hT_fin : T_sub.Finite :=
    (Submodule.IsArakelovDegree.finite_ge (d := d) b).subset fun _ hU => hU.2
  have hbot_mem : (⊥ : Submodule K V) ∈ T_sub := by
    refine ⟨bot_lt_iff_ne_bot.mpr hW, ?_⟩
    rw [Submodule.IsArakelovDegree.map_bot (d := d)]
    have hposW : (0 : ℝ) < (Module.finrank K W : ℝ) := by
      exact_mod_cast Submodule.one_le_finrank_iff.mpr hW
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (Submodule.arakelovSlope d W) 0) hposW.le
    have h2 : (Module.finrank K W : ℝ) * Submodule.arakelovSlope d W = d W := by
      rw [Submodule.arakelovSlope_def, mul_div_cancel₀ _ hposW.ne']
    linarith
  obtain ⟨_, ⟨U₀, hU₀_mem, rfl⟩, hm_le⟩ :=
    (hT_fin.image (fun U => Submodule.quotientArakelovSlope d U W)).exists_minimalFor id _
      ⟨_, ⊥, hbot_mem, rfl⟩
  have hle_all : ∀ U : Submodule K V, U < W →
      Submodule.quotientArakelovSlope d U₀ W ≤ Submodule.quotientArakelovSlope d U W := by
    intro U hUW
    by_cases hU_in : b ≤ d U
    · by_contra hlt; exact hlt (hm_le ⟨U, ⟨hUW, hU_in⟩, rfl⟩ (not_le.mp hlt).le)
    · have hU_lt : d U < b := not_le.mp hU_in
      have hbot_le : Submodule.quotientArakelovSlope d U₀ W ≤ Submodule.arakelovSlope d W := by
        rw [← Submodule.quotientArakelovSlope_bot_left (d := d) W]
        by_contra hlt; exact hlt (hm_le ⟨⊥, hbot_mem, rfl⟩ (not_le.mp hlt).le)
      have hdiff_pos := finrank_sub_pos hUW
      have hdiff_le : (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) ≤
          (Module.finrank K W : ℝ) := sub_le_self _ (Nat.cast_nonneg _)
      refine hbot_le.trans ?_
      rw [Submodule.quotientArakelovSlope_def, le_div_iff₀ hdiff_pos]
      have := (mul_le_mul_of_nonneg_right (le_max_left (Submodule.arakelovSlope d W) 0)
        hdiff_pos.le).trans (mul_le_mul_of_nonneg_left hdiff_le (le_max_right _ _))
      dsimp only [b] at hU_lt; linarith
  refine ⟨U₀, hU₀_mem.1, le_antisymm
    (le_csInf ⟨_, ⊥, bot_lt_iff_ne_bot.mpr hW, rfl⟩ fun _ ⟨U, hUW, hEq⟩ => hEq ▸ hle_all U hUW)
    (csInf_le (bddBelow_quotientArakelovSlope_image W) ⟨U₀, hU₀_mem.1, rfl⟩)⟩

/-- Every proper subspace `U < W` satisfies
`sourceBundleMinSlope d W ≤ Submodule.quotientArakelovSlope d U W`. -/
theorem sourceBundleMinSlope_le_quotientArakelovSlope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {U W : Submodule K V} (hUW : U < W) :
    sourceBundleMinSlope d W ≤ Submodule.quotientArakelovSlope d U W :=
  csInf_le (bddBelow_quotientArakelovSlope_image W) ⟨U, hUW, rfl⟩

/-- Every nonzero subspace `W ≠ ⊥` satisfies
`sourceBundleMinSlope d W ≤ Submodule.arakelovSlope d W`. -/
theorem sourceBundleMinSlope_le_arakelovSlope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {W : Submodule K V} (hW : W ≠ ⊥) :
    sourceBundleMinSlope d W ≤ Submodule.arakelovSlope d W := by
  rw [← Submodule.quotientArakelovSlope_bot_left (d := d) W]
  exact sourceBundleMinSlope_le_quotientArakelovSlope (bot_lt_iff_ne_bot.mpr hW)

/-- **Line-Bundle Shift Law for `sourceBundleMinSlope`**: twisting `d` by
`Submodule.rankShiftDegree d c` translates `sourceBundleMinSlope d W` by `+ c`. -/
@[simp]
theorem sourceBundleMinSlope_rankShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (c : ℝ) {W : Submodule K V} (hW : W ≠ ⊥) :
    sourceBundleMinSlope (Submodule.rankShiftDegree d c) W = sourceBundleMinSlope d W + c := by
  have : Submodule.IsArakelovDegree (Submodule.rankShiftDegree d c) :=
    Submodule.isArakelovDegree_rankShiftDegree c
  have hq : ∀ U : Submodule K V, U < W →
      Submodule.quotientArakelovSlope (Submodule.rankShiftDegree d c) U W =
        Submodule.quotientArakelovSlope d U W + c := fun U hUW => by
    have hpos : (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) ≠ 0 := (finrank_sub_pos hUW).ne'
    simp only [Submodule.quotientArakelovSlope_def, Submodule.rankShiftDegree_def]
    field_simp [hpos]; ring
  apply le_antisymm
  · obtain ⟨U, hUW, hEq⟩ := exists_quotientArakelovSlope_eq_sourceBundleMinSlope (d := d) hW
    rw [← hEq, ← hq U hUW]; exact sourceBundleMinSlope_le_quotientArakelovSlope hUW
  · obtain ⟨U, hUW, hEq⟩ := exists_quotientArakelovSlope_eq_sourceBundleMinSlope
      (d := Submodule.rankShiftDegree d c) hW
    rw [← hEq, hq U hUW]; linarith [sourceBundleMinSlope_le_quotientArakelovSlope (d := d) hUW]

/-- Standalone Arakelov congruence-index comparison predicate: `∀ U, d_src U ≤ d_ref U` and
`d_ref ⊤ - C ≤ d_src ⊤`. -/
@[expose]
def IsCongruenceIndexBoundedBundle (d_src d_ref : Submodule K V → ℝ) (C : ℝ) : Prop :=
  (∀ U : Submodule K V, d_src U ≤ d_ref U) ∧ d_ref ⊤ - C ≤ d_src ⊤

/-- **Abstract Congruence-Index Minimal Slope Comparison**:
under `0 ≤ C` and `IsCongruenceIndexBoundedBundle d_src d_ref C`,
`sourceBundleMinSlope d_ref ⊤ - C ≤ sourceBundleMinSlope d_src ⊤`. -/
theorem sourceBundleMinSlope_ge_ref_sub_index [Nontrivial V]
    {d_src d_ref : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d_src] [Submodule.IsArakelovDegree d_ref]
    {C : ℝ} (hC : 0 ≤ C) (hb : IsCongruenceIndexBoundedBundle d_src d_ref C) :
    sourceBundleMinSlope d_ref ⊤ - C ≤ sourceBundleMinSlope d_src ⊤ := by
  obtain ⟨U, hU, hEq⟩ := exists_quotientArakelovSlope_eq_sourceBundleMinSlope (d := d_src)
    (top_ne_bot (α := Submodule K V))
  rw [← hEq]
  have hdiff_ge1 := one_le_finrank_sub hU
  have hnum : d_ref ⊤ - d_ref U - C ≤ d_src ⊤ - d_src U := by have := hb.1 U; have := hb.2; linarith
  have hdivC := div_le_self hC hdiff_ge1
  have href := sourceBundleMinSlope_le_quotientArakelovSlope (d := d_ref) hU
  have hq : Submodule.quotientArakelovSlope d_ref U ⊤ -
      C / ((Module.finrank K (⊤ : Submodule K V) : ℝ) - (Module.finrank K U : ℝ)) ≤
      Submodule.quotientArakelovSlope d_src U ⊤ := by
    rw [Submodule.quotientArakelovSlope_def, Submodule.quotientArakelovSlope_def, ← sub_div]
    exact div_le_div_of_nonneg_right hnum (lt_of_lt_of_le zero_lt_one hdiff_ge1).le
  linarith

/-- **Source-Bundle Minimal Slope Lower Bound by Negative Congruence Index**
(`sourceBundle_minSlope_ge_neg_congruenceIndex`):
under `0 ≤ sourceBundleMinSlope d_ref ⊤`, `∀ p ∈ S, 1 ≤ p`, and
`IsCongruenceIndexBoundedBundle d_src d_ref (logarithmicCongruenceIndex S D)`,
`-logarithmicCongruenceIndex S D ≤ sourceBundleMinSlope d_src ⊤`. -/
theorem sourceBundle_minSlope_ge_neg_congruenceIndex [Nontrivial V]
    {d_src d_ref : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d_src] [Submodule.IsArakelovDegree d_ref]
    (href : 0 ≤ sourceBundleMinSlope d_ref ⊤)
    (S : Finset ℕ) (D : ℕ → AutomorphicGmaGluingDatum) (hS : ∀ p ∈ S, 1 ≤ p)
    (hb : IsCongruenceIndexBoundedBundle d_src d_ref (logarithmicCongruenceIndex S D)) :
    -logarithmicCongruenceIndex S D ≤ sourceBundleMinSlope d_src ⊤ := by
  have hge := sourceBundleMinSlope_ge_ref_sub_index (logarithmicCongruenceIndex_nonneg S D hS) hb
  linarith

/-- **Coupled Source-Bundle Minimal Slope Bound by Negative Summed Twisted Selmer Lengths**:
combines `sourceBundle_minSlope_ge_neg_congruenceIndex` with
`logarithmicCongruenceIndex_le_sum_selmerLengths`. -/
theorem sourceBundle_minSlope_ge_neg_sum_selmerLengths [Nontrivial V]
    {d_src d_ref : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d_src] [Submodule.IsArakelovDegree d_ref]
    (href : 0 ≤ sourceBundleMinSlope d_ref ⊤)
    (S : Finset ℕ) (D : ℕ → AutomorphicGmaGluingDatum)
    (𝒪 G P : ℕ → Type*) [∀ p, CommRing (𝒪 p)] [∀ p, IsDomain (𝒪 p)]
    [∀ p, IsDiscreteValuationRing (𝒪 p)] [∀ p, Group (G p)]
    (ϖ : ∀ p, 𝒪 p) (hϖ : ∀ p ∈ S, Irreducible (ϖ p))
    (hprime : ∀ p ∈ S, (D p).prime = p) (hD : ∀ p ∈ S, IsAdmissibleGluingDatum (D p))
    (paths : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → List (Fin (D p).blockCount))
    (h_end : ∀ p ∈ S, ∀ i j : Fin (D p).blockCount, i ≠ j → (paths p i j).getLastD i = j)
    (h_off : ∀ p ∈ S, ∀ i j : Fin (D p).blockCount, i ≠ j →
      ∀ e ∈ pathEdges i (paths p i j), e.1 ≠ e.2)
    (m : ∀ p, Fin (D p).blockCount → Fin (D p).blockCount → ℕ)
    (hm_le : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, m p u v ≤ minPairIdealLength (D p))
    (hm_ge : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 → (D p).offDiagIdealLength u v ≤ m p u v)
    (hslack : ∀ p ∈ S, ∀ u v : Fin (D p).blockCount, u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 → ∀ k : Fin (D p).blockCount, k ≠ u → k ≠ v →
        2 * (D p).offDiagIdealLength u v ≤
          (D p).offDiagIdealLength u k + (D p).offDiagIdealLength k v)
    (ρ : ∀ p (hp : p ∈ S), GmaRepHom (gluedGma (𝒪 p) (ϖ p) (D p) (hD p hp)) (G p))
    (decomp : ∀ p, P p → Subgroup (G p))
    (F : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount),
      GluedSelmerStruct (ϖ p) (D p) (hD p hp) (hm_le p hp u v) (ρ p hp) u v (decomp p))
    (hbc : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount) (huv : u ≠ v),
      pathCoverEdgeMult (paths p) u v ≠ 0 →
      IsBellaicheChenevierSelmerData (ϖ p) (D p) (hD p hp) (hm_le p hp u v) (ρ p hp)
        huv (decomp p) (F p hp u v))
    (hfin : ∀ p (hp : p ∈ S) (u v : Fin (D p).blockCount), u ≠ v →
      pathCoverEdgeMult (paths p) u v ≠ 0 →
      Module.length (𝒪 p) (gluedTwistedSelmer (ϖ p) (D p) (hD p hp) (hm_le p hp u v)
        (ρ p hp) u v (decomp p) (F p hp u v)) ≠ ⊤)
    (hb : IsCongruenceIndexBoundedBundle d_src d_ref (logarithmicCongruenceIndex S D)) :
    -(∑ p ∈ S.attach, ((∑ u : Fin (D p.1).blockCount, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (paths p.1) u v * (Module.length (𝒪 p.1)
          (gluedTwistedSelmer (ϖ p.1) (D p.1) (hD p.1 p.2) (hm_le p.1 p.2 u v) (ρ p.1 p.2)
            u v (decomp p.1) (F p.1 p.2 u v))).toNat : ℕ) : ℝ) * Real.log (p.1 : ℝ)) ≤
      sourceBundleMinSlope d_src ⊤ := by
  have h1 := sourceBundle_minSlope_ge_neg_congruenceIndex href S D
    (fun p hp => (hprime p hp ▸ (hD p hp).1).one_lt.le) hb
  have h2 := logarithmicCongruenceIndex_le_sum_selmerLengths S D 𝒪 G P ϖ hϖ hprime hD
    paths h_end h_off m hm_le hm_ge hslack ρ decomp F hbc hfin
  linarith

end FiniteDimensionalSlope

end SourceBundleMinSlope

section AdelicTwistMinSlope

/-- **Exact Minimal Slope of an Untwisted Adelic Bundle**: `Submodule.adelicTwistDegree g` has
exact minimal slope `0` for every number field `K` and frame automorphism `g`. -/
@[simp]
theorem sourceBundleMinSlope_adelicTwistDegree_top {K ι : Type*} [Field K] [NumberField K]
    [LinearOrder ι] [Finite ι] [Nonempty ι] (g : (ι → K) ≃ₗ[K] (ι → K)) :
    sourceBundleMinSlope (Submodule.adelicTwistDegree g) ⊤ = 0 := by
  have htop_ne : (⊤ : Submodule K (ι → K)) ≠ ⊥ := top_ne_bot
  apply le_antisymm
  · exact (sourceBundleMinSlope_le_arakelovSlope htop_ne).trans
      (Submodule.arakelovSlope_adelicTwistDegree_top g).le
  · obtain ⟨U, hU, hEq⟩ := exists_quotientArakelovSlope_eq_sourceBundleMinSlope
      (d := Submodule.adelicTwistDegree g) htop_ne
    rw [← hEq, Submodule.quotientArakelovSlope_def, Submodule.adelicTwistDegree_top, zero_sub]
    have hdiff_pos : (0 : ℝ) <
        (Module.finrank K (⊤ : Submodule K (ι → K)) : ℝ) - (Module.finrank K U : ℝ) :=
      sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hU)
    exact div_nonneg (neg_nonneg.mpr (Submodule.adelicTwistDegree_nonpos g U)) hdiff_pos.le

end AdelicTwistMinSlope

/-! ### Section 4: Concrete `0`-Binder Ground Realizations & Drop-One Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

/-- Concrete rank-`2` polarized gluing datum at `p = 5`, `r_p = 2`, off-diagonal ideal lengths
`[[0, 1], [1, 0]]`, and CSD involution `i ↦ 1 - i`. -/
@[expose]
def sampleTwoBlockDatum : AutomorphicGmaGluingDatum where
  prime := 5
  blockCount := 2
  offDiagIdealLength i j := if i = j then 0 else 1
  csdInvolution i := ⟨1 - i.1, by omega⟩

/-- Admissibility of `sampleTwoBlockDatum` (closed `0`-binder check). -/
theorem isAdmissibleGluingDatum_sampleTwoBlockDatum :
    IsAdmissibleGluingDatum sampleTwoBlockDatum := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

private noncomputable def twoBlockEntry (a00 a01 a10 a11 : ℤ_[5]) (i j : Fin 2) : ℤ_[5] :=
  match i.1, j.1 with | 0, 0 => a00 | 0, 1 => a01 | 1, 0 => a10 | _, _ => a11

private noncomputable def mkTwoBlockElem (a00 a01 a10 a11 : ℤ_[5])
    (h01 : a01 ∈ Ideal.span {(5 : ℤ_[5]) ^ 1}) (h10 : a10 ∈ Ideal.span {(5 : ℤ_[5]) ^ 1}) :
    GmaElem (gluedGma ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum
      isAdmissibleGluingDatum_sampleTwoBlockDatum) :=
  ⟨fun i j => ⟨twoBlockEntry a00 a01 a10 a11 i j, by
    fin_cases i <;> fin_cases j
    · change a00 ∈ Ideal.span {(5 : ℤ_[5]) ^ 0}; rw [pow_zero, Ideal.span_singleton_one]; trivial
    · exact h01
    · exact h10
    · change a11 ∈ Ideal.span {(5 : ℤ_[5]) ^ 0}; rw [pow_zero, Ideal.span_singleton_one]; trivial⟩⟩

private lemma mkTwoBlockElem_mul_eq_one {a00 a01 a10 a11 b00 b01 b10 b11 : ℤ_[5]}
    {ha01 ha10 hb01 hb10}
    (h00 : a00 * b00 + a01 * b10 = 1) (h01 : a00 * b01 + a01 * b11 = 0)
    (h10 : a10 * b00 + a11 * b10 = 0) (h11 : a10 * b01 + a11 * b11 = 1) :
    mkTwoBlockElem a00 a01 a10 a11 ha01 ha10 * mkTwoBlockElem b00 b01 b10 b11 hb01 hb10 = 1 := by
  apply tiledToMatrixAlgHom_injective (gluedTiledAlgebra ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum
    isAdmissibleGluingDatum_sampleTwoBlockDatum)
  apply Matrix.ext; intro i j
  rw [map_mul, map_one, Matrix.mul_apply, Matrix.one_apply]
  change (∑ k : Fin 2, twoBlockEntry a00 a01 a10 a11 i k * twoBlockEntry b00 b01 b10 b11 k j) =
    if i = j then 1 else 0
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, twoBlockEntry, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.ext_iff, zero_ne_one, one_ne_zero, ↓reduceIte]
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private noncomputable def sampleTwoBlockGen (k : Fin 3) :
    (GmaElem (gluedGma ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum
      isAdmissibleGluingDatum_sampleTwoBlockDatum))ˣ :=
  let h5 : (5 : ℤ_[5]) ∈ Ideal.span {(5 : ℤ_[5]) ^ 1} := by
    rw [pow_one]; exact Ideal.mem_span_singleton_self _
  let hm5 : (-5 : ℤ_[5]) ∈ Ideal.span {(5 : ℤ_[5]) ^ 1} :=
    Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩
  let h0 : (0 : ℤ_[5]) ∈ Ideal.span {(5 : ℤ_[5]) ^ 1} := zero_mem _
  match k with
  | ⟨0, _⟩ => ⟨mkTwoBlockElem 1 0 0 (-1) h0 h0, mkTwoBlockElem 1 0 0 (-1) h0 h0,
      mkTwoBlockElem_mul_eq_one (by ring) (by ring) (by ring) (by ring),
      mkTwoBlockElem_mul_eq_one (by ring) (by ring) (by ring) (by ring)⟩
  | ⟨1, _⟩ => ⟨mkTwoBlockElem 1 5 0 1 h5 h0, mkTwoBlockElem 1 (-5) 0 1 hm5 h0,
      mkTwoBlockElem_mul_eq_one (by ring) (by ring) (by ring) (by ring),
      mkTwoBlockElem_mul_eq_one (by ring) (by ring) (by ring) (by ring)⟩
  | ⟨2, _⟩ => ⟨mkTwoBlockElem 1 0 5 1 h0 h5, mkTwoBlockElem 1 0 (-5) 1 h0 hm5,
      mkTwoBlockElem_mul_eq_one (by ring) (by ring) (by ring) (by ring),
      mkTwoBlockElem_mul_eq_one (by ring) (by ring) (by ring) (by ring)⟩

/-- Explicit GMA representation of `FreeGroup (Fin 3)` into `gluedGma ℤ_[5] 5 sampleTwoBlockDatum`
sending the three generators to `diag(1, -1)`, `[[1, 5], [0, 1]]`, and `[[1, 0], [5, 1]]`. -/
noncomputable def sampleTwoBlockFreeRep :
    GmaRepHom
      (gluedGma ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum isAdmissibleGluingDatum_sampleTwoBlockDatum)
      (FreeGroup (Fin 3)) where
  rho g := (FreeGroup.lift sampleTwoBlockGen g).val
  rho_one := by rw [map_one]; rfl
  rho_mul g h := by rw [map_mul]; rfl

private lemma length_twistedSelmer_freeGroup_le {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ) {n : ℕ}
    (χ : FreeGroup (Fin n) →* (𝒪 ⧸ Ideal.span {ϖ ^ m})ˣ)
    {V : Type*} (decomp : V → Subgroup (FreeGroup (Fin n)))
    (F : NumberTheory.LinearSelmerStructure (𝒪 ⧸ Ideal.span {ϖ ^ m})
      (fun v => TwistedH1 (𝒪 ⧸ Ideal.span {ϖ ^ m}) (decomp v) (𝒪 ⧸ Ideal.span {ϖ ^ m})
        (χ.comp (decomp v).subtype))) :
    Module.length 𝒪 (twistedSelmerModule χ decomp F) ≤ ((n * m : ℕ) : ℕ∞) := by
  let S := 𝒪 ⧸ Ideal.span {ϖ ^ m}
  let ev : TwistedCocycle S (FreeGroup (Fin n)) S χ →ₗ[𝒪] (Fin n → S) :=
    { toFun := fun c k => c.1 (FreeGroup.of k), map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hall : ∀ g : FreeGroup (Fin n), c.1 g = 0 := fun g => by
      induction g using FreeGroup.induction_on with
      | one => exact twistedCocycle_apply_one χ c
      | of k => exact congrFun hc k
      | inv_of k ih =>
          have h0 := c.2 (FreeGroup.of k) (FreeGroup.of k)⁻¹
          rw [mul_inv_cancel, twistedCocycle_apply_one χ c, ih, add_zero] at h0
          have hsmul := congrArg ((((χ (FreeGroup.of k))⁻¹ : Sˣ) : S) • ·) h0.symm
          rw [smul_zero, smul_smul, Units.inv_mul, one_smul] at hsmul; exact hsmul
      | mul x y ihx ihy => rw [c.2 x y, ihx, ihy, smul_zero, add_zero]
    exact Subtype.ext (funext hall)
  have h123 : Module.length 𝒪 (twistedSelmerModule χ decomp F) ≤ Module.length 𝒪 (Fin n → S) :=
    (Module.length_le_of_injective ((Submodule.subtype _).restrictScalars 𝒪)
      Subtype.val_injective).trans
      ((Module.length_le_of_surjective ((mkTwistedH1 χ).restrictScalars 𝒪)
        (Submodule.Quotient.mk_surjective _)).trans (Module.length_le_of_injective ev hev_inj))
  refine h123.trans_eq ?_
  rw [Module.length_pi_of_fintype]; dsimp only [S]
  simp_rw [dvr_length_quotient_pow_uniformizer hϖ]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-- **Closed `0`-Binder Ground Realization 1 (Genuine GMA-to-Selmer Bridge over `ℤ_[5]`)**:
instantiates `logarithmicCongruenceIndex_le_sum_selmerLengths_rankTwo` on `S = {5}`,
`sampleTwoBlockDatum`, and `sampleTwoBlockFreeRep : GmaRepHom E (FreeGroup (Fin 3))`, proving
`|M_2(ℤ_[5]) ⧸ E| = 5 ^ 2`, `logarithmicCongruenceIndex = 2 * log 5`, finite length `≤ 3` on both
off-diagonal `gluedTwistedSelmer` modules, and
`2 * log 5 ≤ (len Sel_{01} + len Sel_{10}) * log 5 ≤ 6 * log 5`. -/
theorem sampleTwoBlock_padicFive_twistedSelmer_ground :
    let hD := isAdmissibleGluingDatum_sampleTwoBlockDatum
    let S : Finset ℕ := {5}
    let D : ℕ → AutomorphicGmaGluingDatum := fun _ => sampleTwoBlockDatum
    let decomp : PUnit → Subgroup (FreeGroup (Fin 3)) := fun _ => ⊤
    let hm : ∀ u v : Fin 2, sampleTwoBlockDatum.offDiagIdealLength u v ≤
        minPairIdealLength sampleTwoBlockDatum :=
      fun u v => offDiagIdealLength_le_minPairIdealLength_rankTwo hD rfl u v
    let F : ∀ u v : Fin 2, GluedSelmerStruct (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
        sampleTwoBlockFreeRep u v decomp := fun _ _ => ⟨fun _ => ⊤⟩
    Nat.card (gluedMatrixOrderQuotient ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum hD) = 5 ^ 2 ∧
      logarithmicCongruenceIndex S D = 2 * Real.log 5 ∧
      (∀ u v : Fin 2, u ≠ v →
        Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
          sampleTwoBlockFreeRep u v decomp (F u v)) ≤ (3 : ℕ∞)) ∧
      logarithmicCongruenceIndex S D ≤
        ((∑ u : Fin 2, ∑ v ∈ Finset.univ.filter (· ≠ u),
          (Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
            sampleTwoBlockFreeRep u v decomp (F u v))).toNat : ℕ) : ℝ) * Real.log 5 ∧
      ((∑ u : Fin 2, ∑ v ∈ Finset.univ.filter (· ≠ u),
        (Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
          sampleTwoBlockFreeRep u v decomp (F u v))).toNat : ℕ) : ℝ) * Real.log 5 ≤
        6 * Real.log 5 := by
  intro hD S D decomp hm F
  have h5 : Irreducible (5 : ℤ_[5]) := PadicInt.prime_p.irreducible
  have htot : totalOffDiagLength sampleTwoBlockDatum = 2 := by decide
  have hcard : Nat.card (gluedMatrixOrderQuotient ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum hD) =
      5 ^ 2 := by
    have : Fact sampleTwoBlockDatum.prime.Prime := ⟨Nat.prime_five⟩
    exact (natCard_gluedMatrixOrderQuotient_padicInt sampleTwoBlockDatum hD).trans
      (by rw [htot]; rfl)
  have hlog : logarithmicCongruenceIndex S D = 2 * Real.log 5 := by
    simp [logarithmicCongruenceIndex, S, D, htot]
  have hlen3 : ∀ u v : Fin 2, u ≠ v →
      Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
        sampleTwoBlockFreeRep u v decomp (F u v)) ≤ (3 : ℕ∞) := fun u v huv => by
    have h1 : sampleTwoBlockDatum.offDiagIdealLength u v = 1 := by simp [sampleTwoBlockDatum, huv]
    simpa [h1] using length_twistedSelmer_freeGroup_le h5
      (sampleTwoBlockDatum.offDiagIdealLength u v)
      (gluedRatioChar (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v) sampleTwoBlockFreeRep u v)
      decomp (F u v)
  have hrep : ∀ k : Fin 3, sampleTwoBlockFreeRep.rho (FreeGroup.of k) =
      (sampleTwoBlockGen k).val := fun k => by simp [sampleTwoBlockFreeRep]
  have hbc : ∀ (u v : Fin 2) (huv : u ≠ v),
      IsBellaicheChenevierSelmerData (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
        sampleTwoBlockFreeRep huv decomp (F u v) := fun u v huv => by
    let E := gluedGma ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum hD
    let I : Ideal ℤ_[5] := Ideal.span {(5 : ℤ_[5]) ^ sampleTwoBlockDatum.offDiagIdealLength u v}
    have hu_eq : sampleTwoBlockDatum.offDiagIdealLength u v = 1 := by
      simp [sampleTwoBlockDatum, huv]
    refine ⟨fun _ _ => Submodule.mem_top, ⟨FreeGroup.of 0, ?_, ?_⟩, ?_⟩
    · rw [hrep 0]; fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · change (0 : _) ∈ _; exact zero_mem _
      · change (0 : _) ∈ _; exact zero_mem _
      · exact (huv rfl).elim
    · let j0 : Fin sampleTwoBlockDatum.blockCount := ⟨0, by decide⟩
      let j1 : Fin sampleTwoBlockDatum.blockCount := ⟨1, by decide⟩
      let χ := extTotalDiagChar E I sampleTwoBlockFreeRep
        (gluedGma_totalReducibilityIdeal_le ℤ_[5] (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v))
      have hchi0 : ((χ j0 (FreeGroup.of 0) : (ℤ_[5] ⧸ I)ˣ) : ℤ_[5] ⧸ I) =
          Ideal.Quotient.mk I (1 : ℤ_[5]) := by rw [extTotalDiagChar_val, hrep 0]; rfl
      have hchi1 : ((χ j1 (FreeGroup.of 0) : (ℤ_[5] ⧸ I)ˣ) : ℤ_[5] ⧸ I) =
          Ideal.Quotient.mk I (-1 : ℤ_[5]) := by rw [extTotalDiagChar_val, hrep 0]; rfl
      have h0u : χ j0 (FreeGroup.of 0) = 1 := Units.ext (by rw [hchi0, map_one]; rfl)
      have h1inv : (χ j1 (FreeGroup.of 0))⁻¹ = χ j1 (FreeGroup.of 0) :=
        inv_eq_of_mul_eq_one_right (Units.ext (by
          rw [Units.val_mul, Units.val_one, hchi1, ← map_mul]; norm_num))
      have hneg2 : ((χ u (FreeGroup.of 0) * (χ v (FreeGroup.of 0))⁻¹ : (ℤ_[5] ⧸ I)ˣ) :
          ℤ_[5] ⧸ I) - 1 = Ideal.Quotient.mk I (-2 : ℤ_[5]) := by
        fin_cases u <;> fin_cases v
        · exact (huv rfl).elim
        · change ((χ j0 (FreeGroup.of 0) * (χ j1 (FreeGroup.of 0))⁻¹ : (ℤ_[5] ⧸ I)ˣ) :
            ℤ_[5] ⧸ I) - 1 = _
          rw [h0u, h1inv, one_mul, hchi1, ← map_one (Ideal.Quotient.mk I), ← map_sub]; norm_num
        · change ((χ j1 (FreeGroup.of 0) * (χ j0 (FreeGroup.of 0))⁻¹ : (ℤ_[5] ⧸ I)ˣ) :
            ℤ_[5] ⧸ I) - 1 = _
          rw [h0u, inv_one, mul_one, hchi1, ← map_one (Ideal.Quotient.mk I), ← map_sub]; norm_num
        · exact (huv rfl).elim
      change IsUnit (((χ u (FreeGroup.of 0) * (χ v (FreeGroup.of 0))⁻¹ : (ℤ_[5] ⧸ I)ˣ) :
        ℤ_[5] ⧸ I) - 1)
      rw [hneg2]; refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I (2 : ℤ_[5]), ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
      change (-2 : ℤ_[5]) * 2 - 1 ∈ I
      simp only [I, hu_eq, pow_one]; exact Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩
    · rw [eq_top_iff]; intro q _; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hy : y.1 ∈ Ideal.span {(5 : ℤ_[5])} := by
        have := y.2; change y.1 ∈ I at this; rwa [show I = Ideal.span {(5 : ℤ_[5])} by
          simp [I, hu_eq]] at this
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hy
      have hgen_of : ∀ g : FreeGroup (Fin 3), y = c • (sampleTwoBlockFreeRep.rho g).entry u v →
          mkOffDiagQuot E I u v y ∈ Submodule.span ℤ_[5] (Set.range fun g' : FreeGroup (Fin 3) =>
            mkOffDiagQuot E I u v ((sampleTwoBlockFreeRep.rho g').entry u v)) := fun g hg => by
        rw [hg, map_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g, rfl⟩)
      change mkOffDiagQuot E I u v y ∈ _
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · exact hgen_of (FreeGroup.of 1)
          (by rw [hrep 1]; exact Subtype.ext (by change y.1 = c * (5 : ℤ_[5]); rw [hc, mul_comm]))
      · exact hgen_of (FreeGroup.of 2)
          (by rw [hrep 2]; exact Subtype.ext (by change y.1 = c * (5 : ℤ_[5]); rw [hc, mul_comm]))
      · exact (huv rfl).elim
  have hfin : ∀ (u v : Fin 2), u ≠ v →
      Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
        sampleTwoBlockFreeRep u v decomp (F u v)) ≠ ⊤ := fun u v huv =>
    ne_top_of_le_ne_top WithTop.coe_ne_top (hlen3 u v huv)
  have hmain := logarithmicCongruenceIndex_le_sum_selmerLengths_rankTwo S D
    (fun _ => ℤ_[5]) (fun _ => FreeGroup (Fin 3)) (fun _ => PUnit)
    (fun _ => (5 : ℤ_[5])) (fun _ _ => h5)
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; rfl) (fun _ _ => hD) (fun _ _ => rfl)
    (fun _ _ => sampleTwoBlockFreeRep) (fun _ => decomp) (fun _ _ u v => F u v)
    (fun _ _ u v huv => hbc u v huv) (fun _ _ u v huv => hfin u v huv)
  have hrhs : (∑ p ∈ S.attach, ((∑ u : Fin 2, ∑ v ∈ Finset.univ.filter (· ≠ u),
        (Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
          sampleTwoBlockFreeRep u v decomp (F u v))).toNat : ℕ) : ℝ) * Real.log (p.1 : ℝ)) =
      ((∑ u : Fin 2, ∑ v ∈ Finset.univ.filter (· ≠ u),
        (Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
          sampleTwoBlockFreeRep u v decomp (F u v))).toNat : ℕ) : ℝ) * Real.log 5 := by
    rw [Finset.sum_attach S (f := fun p => ((∑ u : Fin 2, ∑ v ∈ Finset.univ.filter (· ≠ u),
        (Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
          sampleTwoBlockFreeRep u v decomp (F u v))).toNat : ℕ) : ℝ) * Real.log (p : ℝ)),
      Finset.sum_singleton]; norm_num
  have hupper : ((∑ u : Fin 2, ∑ v ∈ Finset.univ.filter (· ≠ u),
        (Module.length ℤ_[5] (gluedTwistedSelmer (5 : ℤ_[5]) sampleTwoBlockDatum hD (hm u v)
          sampleTwoBlockFreeRep u v decomp (F u v))).toNat : ℕ) : ℝ) * Real.log 5 ≤
      6 * Real.log 5 := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
    exact_mod_cast (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => by
      have huv : u ≠ v := Ne.symm (Finset.mem_filter.mp hv).2
      have hle := hlen3 u v huv
      rw [← ENat.natCast_toNat (hfin u v huv)] at hle; exact Nat.cast_le.mp hle).trans
      (by decide : (∑ u : Fin 2, ∑ _v ∈ Finset.univ.filter (· ≠ u), 3) ≤ 6)
  exact ⟨hcard, hlog, hlen3, hrhs ▸ hmain, hupper⟩

/-- **Closed `0`-Binder Ground Realization 2 (Rank-`3` Path Cover over `ℤ_[5]`)**:
on `S = {5}` and `sampleThreeBlockDatum`, verifies `|M_3(ℤ_[5]) ⧸ E| = 5 ^ 8`,
`logarithmicCongruenceIndex = 8 * log 5`, strict-slack domination on all four active edges of
the triangle-inequality path cover (`0 → 1 → 2`, `2 → 1 → 0`), and exact equality
`8 = ∑_{u ≠ v} pathCoverEdgeMult * a_{uv}`. -/
theorem sampleThreeBlock_padicFive_pathCover_ground :
    let hD := isAdmissibleGluingDatum_sampleThreeBlockDatum
    let S : Finset ℕ := {5}
    let D : ℕ → AutomorphicGmaGluingDatum := fun _ => sampleThreeBlockDatum
    let paths : Fin 3 → Fin 3 → List (Fin 3) := fun i j =>
      if i.1 = 0 ∧ j.1 = 2 then [⟨1, by decide⟩, ⟨2, by decide⟩]
      else if i.1 = 2 ∧ j.1 = 0 then [⟨1, by decide⟩, ⟨0, by decide⟩]
      else [j]
    Nat.card (gluedMatrixOrderQuotient ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD) = 5 ^ 8 ∧
      logarithmicCongruenceIndex S D = 8 * Real.log 5 ∧
      (∀ u v : Fin 3, u ≠ v → pathCoverEdgeMult paths u v ≠ 0 →
        sampleThreeBlockDatum.offDiagIdealLength u v ≤
          offDiagPathDepth sampleThreeBlockDatum 2 u v) ∧
      (∑ u : Fin 3, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult paths u v * sampleThreeBlockDatum.offDiagIdealLength u v) = 8 := by
  intro hD S D paths
  have hcard : Nat.card (gluedMatrixOrderQuotient ℤ_[5] (5 : ℤ_[5]) sampleThreeBlockDatum hD) =
      5 ^ 8 := by
    have : Fact sampleThreeBlockDatum.prime.Prime := ⟨Nat.prime_five⟩
    exact (natCard_gluedMatrixOrderQuotient_padicInt sampleThreeBlockDatum hD).trans
      (by rw [sampleThreeBlockDatum_invariants.1]; rfl)
  refine ⟨hcard, by simp [logarithmicCongruenceIndex, S, D, sampleThreeBlockDatum_invariants.1],
    fun u v huv hne => by
      fin_cases u <;> fin_cases v <;>
        first | exact (huv rfl).elim | exact (hne (by decide)).elim | decide, by decide⟩

private lemma adelicTwistDegree_refl_span_e0 :
    Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (ℚ ∙ ![(1 : ℚ), 0]) = 0 := by
  have heq : ![(1 : ℚ), 0] =
      (fun o : Option (Fin 1) => o.elim (1 : ℚ) (0 : Fin 1 → ℚ)) ∘ finSuccEquiv 1 := by
    ext i; fin_cases i <;> rfl
  rw [Submodule.adelicTwistDegree_def, show (ℚ ∙ ![(1 : ℚ), 0]).map
      (LinearEquiv.refl ℚ (Fin 2 → ℚ)).toLinearMap = (ℚ ∙ ![(1 : ℚ), 0]) from Submodule.map_id _,
    Submodule.relativeSubspaceArakelovLogHeight_span_singleton, heq,
    TauCeti.arakelovLogHeight_comp_equiv, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    ← TauCeti.arakelovMulHeightAff_def, TauCeti.arakelovMulHeightAff_zero, Real.log_one, neg_zero]

private lemma finrank_span_e0_rat : Module.finrank ℚ (ℚ ∙ ![(1 : ℚ), 0]) = 1 :=
  finrank_span_singleton (fun h => by have := congrFun h 0; norm_num at this)

private lemma span_e0_lt_top_rat : (ℚ ∙ ![(1 : ℚ), 0]) < (⊤ : Submodule ℚ (Fin 2 → ℚ)) :=
  lt_of_le_of_ne le_top fun htop => by
    have h1 := finrank_span_e0_rat; rw [htop, finrank_top, Module.finrank_fin_fun] at h1; omega

private lemma ratFinTwo_boost_props {d_ref : Submodule ℚ (Fin 2 → ℚ) → ℝ}
    [Submodule.IsArakelovDegree d_ref] {a b : ℝ} (hb : 0 ≤ b)
    (hdL : d_ref (ℚ ∙ ![(1 : ℚ), 0]) = a) (hdTop : d_ref ⊤ = 2 * a) :
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d_src := Submodule.subspaceBoostDegree (Submodule.rankShiftDegree d_ref (-b)) L₀ b
    Submodule.IsArakelovDegree d_src ∧ (∀ U : Submodule ℚ (Fin 2 → ℚ), d_src U ≤ d_ref U) ∧
      d_src ⊤ = d_ref ⊤ - b ∧ Submodule.quotientArakelovSlope d_src L₀ ⊤ = a - b := by
  intro L₀ d_src
  have : Submodule.IsArakelovDegree (Submodule.rankShiftDegree d_ref (-b)) :=
    Submodule.isArakelovDegree_rankShiftDegree (-b)
  refine ⟨Submodule.isArakelovDegree_subspaceBoostDegree L₀ hb, fun U => ?_, ?_, ?_⟩
  · simp only [d_src, Submodule.subspaceBoostDegree_def, Submodule.rankShiftDegree_def]
    have : (Module.finrank ℚ (U ⊓ L₀ : Submodule ℚ (Fin 2 → ℚ)) : ℝ) ≤ (Module.finrank ℚ U : ℝ) :=
      by exact_mod_cast Submodule.finrank_mono (inf_le_left : U ⊓ L₀ ≤ U)
    nlinarith
  · simp only [d_src, Submodule.subspaceBoostDegree_def, Submodule.rankShiftDegree_def,
      finrank_top, Module.finrank_fin_fun]
    rw [top_inf_eq L₀, finrank_span_e0_rat]; push_cast; ring
  · simp only [Submodule.quotientArakelovSlope_def, d_src, Submodule.subspaceBoostDegree_def,
      Submodule.rankShiftDegree_def, finrank_top, Module.finrank_fin_fun]
    rw [top_inf_eq L₀, inf_idem L₀, finrank_span_e0_rat, hdL, hdTop]; push_cast; ring

/-- **Closed `0`-Binder Ground Realization 3 (Exact Attainment on `ℚ²`)**:
for `C = logarithmicCongruenceIndex {5} (fun _ => sampleThreeBlockDatum) = 8 * log 5`, attains
`sourceBundleMinSlope d_src ⊤ = -C = -(8 * Real.log 5)` sharply. -/
theorem sourceBundle_ratFinTwo_exact_attainment :
    let S : Finset ℕ := {5}
    let D : ℕ → AutomorphicGmaGluingDatum := fun _ => sampleThreeBlockDatum
    let C : ℝ := logarithmicCongruenceIndex S D
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d_ref := Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    let d_src := Submodule.subspaceBoostDegree (Submodule.rankShiftDegree d_ref (-C)) L₀ C
    Submodule.IsArakelovDegree d_src ∧ sourceBundleMinSlope d_ref ⊤ = 0 ∧
      IsCongruenceIndexBoundedBundle d_src d_ref C ∧
      sourceBundleMinSlope d_src ⊤ = -C ∧ sourceBundleMinSlope d_src ⊤ = -(8 * Real.log 5) := by
  intro S D C L₀ d_ref d_src
  have hC_eq : C = 8 * Real.log 5 := sampleThreeBlock_padicFive_pathCover_ground.2.1
  obtain ⟨hd_src, hdom, htop, hq_val⟩ := ratFinTwo_boost_props (d_ref := d_ref) (a := 0) (b := C)
    (by rw [hC_eq]; positivity) adelicTwistDegree_refl_span_e0
    (by dsimp only [d_ref]; rw [Submodule.adelicTwistDegree_top]; ring)
  have href0 : sourceBundleMinSlope d_ref ⊤ = 0 := sourceBundleMinSlope_adelicTwistDegree_top _
  have hb : IsCongruenceIndexBoundedBundle d_src d_ref C := ⟨hdom, htop.ge⟩
  have hge := sourceBundle_minSlope_ge_neg_congruenceIndex href0.ge S D
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; omega) hb
  have hle : sourceBundleMinSlope d_src ⊤ ≤ -C := by
    have := sourceBundleMinSlope_le_quotientArakelovSlope (d := d_src) span_e0_lt_top_rat; linarith
  exact ⟨hd_src, href0, hb, le_antisymm hle hge, by rw [le_antisymm hle hge, hC_eq]⟩

/-- **Drop-One Sharpness 1 (Dropping Strict Triangle Slack `2 * a_{uv} ≤ a_{uk} + a_{kv}`)**:
an admissible symmetric rank-`3` datum with `(a_{01}, a_{12}, a_{02}) = (10, 6, 5)` satisfies the
triangle inequality (`10 ≤ 5 + 6`) while having `offDiagPathDepth D 11 0 1 = 1 < 10 = a_{01}`. -/
theorem sharpness_offDiagIdealLength_gt_pathDepth_without_strictSlack :
    let D₀ : AutomorphicGmaGluingDatum :=
      { prime := 5, blockCount := 3
        offDiagIdealLength := fun i j =>
          match i.1, j.1 with
          | 0, 1 | 1, 0 => 10 | 1, 2 | 2, 1 => 6 | 0, 2 | 2, 0 => 5 | _, _ => 0
        csdInvolution := id }
    IsAdmissibleGluingDatum D₀ ∧
      offDiagPathDepth D₀ 11 ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 ∧
      offDiagPathDepth D₀ 11 ⟨0, by decide⟩ ⟨1, by decide⟩ <
        D₀.offDiagIdealLength ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  refine ⟨⟨by decide, by decide, fun _ => rfl, fun i => by fin_cases i <;> rfl,
    fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide,
    fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩, by decide, by decide⟩

/-- **Drop-One Sharpness 2 (Dropping Zero Diagonal Valuations `a_{ii} = 0`)**:
introducing `a_{00} = 1` on `sampleTwoBlockDatum` makes `totalOffDiagLength = 3` strictly exceed
the off-diagonal path-cover sum `2`. -/
theorem sharpness_totalOffDiagLength_exceeds_pathCover_without_diagZero :
    let D₁ : AutomorphicGmaGluingDatum :=
      { sampleTwoBlockDatum with
        offDiagIdealLength := fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else
          sampleTwoBlockDatum.offDiagIdealLength i j }
    ¬ (∀ i : Fin D₁.blockCount, D₁.offDiagIdealLength i i = 0) ∧
      (∑ u : Fin 2, ∑ v ∈ Finset.univ.filter (· ≠ u),
        pathCoverEdgeMult (fun _ j => [j]) u v * D₁.offDiagIdealLength u v) <
      totalOffDiagLength D₁ := by
  refine ⟨fun h => (by decide : (1 : ℕ) ≠ 0) (h ⟨0, by decide⟩), by decide⟩

/-- **Drop-One Sharpness 3 (Dropping `0 ≤ sourceBundleMinSlope d_ref ⊤`)**:
twisting the reference bundle over `ℚ²` by `-1` gives `sourceBundleMinSlope d_ref ⊤ = -1 < 0`
while strictly violating `-logarithmicCongruenceIndex ≤ sourceBundleMinSlope d_src ⊤`. -/
theorem sharpness_sourceBundleMinSlope_fails_without_refMinSlope_nonneg :
    let S : Finset ℕ := {5}
    let D : ℕ → AutomorphicGmaGluingDatum := fun _ => sampleThreeBlockDatum
    let C : ℝ := logarithmicCongruenceIndex S D
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d₀ := Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    let d_ref := Submodule.rankShiftDegree d₀ (-1)
    let d_src := Submodule.subspaceBoostDegree (Submodule.rankShiftDegree d_ref (-C)) L₀ C
    Submodule.IsArakelovDegree d_ref ∧ Submodule.IsArakelovDegree d_src ∧
      sourceBundleMinSlope d_ref ⊤ = -1 ∧ IsCongruenceIndexBoundedBundle d_src d_ref C ∧
      sourceBundleMinSlope d_src ⊤ < -C := by
  intro S D C L₀ d₀ d_ref d_src
  have hC_eq : C = 8 * Real.log 5 := sampleThreeBlock_padicFive_pathCover_ground.2.1
  have hd_ref : Submodule.IsArakelovDegree d_ref := Submodule.isArakelovDegree_rankShiftDegree (-1)
  have href_val : sourceBundleMinSlope d_ref ⊤ = -1 := by
    rw [sourceBundleMinSlope_rankShiftDegree (-1) top_ne_bot,
      sourceBundleMinSlope_adelicTwistDegree_top]; ring
  obtain ⟨hd_src, hdom, htop, hq_val⟩ := ratFinTwo_boost_props (d_ref := d_ref) (a := -1) (b := C)
    (by rw [hC_eq]; positivity)
    (by dsimp only [d_ref, d₀, L₀]; rw [Submodule.rankShiftDegree_def,
      adelicTwistDegree_refl_span_e0, finrank_span_e0_rat]; norm_num)
    (by dsimp only [d_ref, d₀]; rw [Submodule.rankShiftDegree_def,
      Submodule.adelicTwistDegree_top, finrank_top, Module.finrank_fin_fun]; norm_num)
  have := sourceBundleMinSlope_le_quotientArakelovSlope (d := d_src) span_e0_lt_top_rat
  exact ⟨hd_ref, hd_src, href_val, ⟨hdom, htop.ge⟩, by linarith⟩

/-- **Drop-One Sharpness 4 (Dropping the Top-Degree Drop Bound `d_ref ⊤ - C ≤ d_src ⊤`)**:
over `ℚ²`, retaining `sourceBundleMinSlope d_ref ⊤ = 0` and `∀ U, d_src U ≤ d_ref U` while
enlarging the top-degree drop from `C` to `C + 1` strictly violates
`-logarithmicCongruenceIndex ≤ sourceBundleMinSlope d_src ⊤`. -/
theorem sharpness_sourceBundleMinSlope_fails_without_topDegreeDrop :
    let S : Finset ℕ := {5}
    let D : ℕ → AutomorphicGmaGluingDatum := fun _ => sampleThreeBlockDatum
    let C : ℝ := logarithmicCongruenceIndex S D
    let L₀ : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
    let d_ref := Submodule.adelicTwistDegree (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    let d_src := Submodule.subspaceBoostDegree (Submodule.rankShiftDegree d_ref (-(C + 1)))
      L₀ (C + 1)
    Submodule.IsArakelovDegree d_src ∧ sourceBundleMinSlope d_ref ⊤ = 0 ∧
      (∀ U : Submodule ℚ (Fin 2 → ℚ), d_src U ≤ d_ref U) ∧ ¬ (d_ref ⊤ - C ≤ d_src ⊤) ∧
      sourceBundleMinSlope d_src ⊤ < -C := by
  intro S D C L₀ d_ref d_src
  have hC_eq : C = 8 * Real.log 5 := sampleThreeBlock_padicFive_pathCover_ground.2.1
  obtain ⟨hd_src, hdom, htop, hq_val⟩ := ratFinTwo_boost_props (d_ref := d_ref) (a := 0)
    (b := C + 1) (by rw [hC_eq]; positivity) adelicTwistDegree_refl_span_e0
    (by dsimp only [d_ref]; rw [Submodule.adelicTwistDegree_top]; ring)
  have := sourceBundleMinSlope_le_quotientArakelovSlope (d := d_src) span_e0_lt_top_rat
  exact ⟨hd_src, sourceBundleMinSlope_adelicTwistDegree_top _, hdom, by linarith, by linarith⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Deformation.CongruenceIndexSelmer

end
