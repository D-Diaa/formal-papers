/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nearby-Cycle Weight-Monodromy Gradings, Frobenius Purity, and Jordan Matching

This module develops local Weil--Deligne monodromy operator pairs, internal direct-sum
weight-monodromy gradings with Hard-Lefschetz isomorphisms and Frobenius weight purity, and
Zelevinsky--Bernstein Jordan segment combinatorics under standard Lean axioms.

## Main declarations

* `MonodromyPair`, `IsTamePlace`, `IsWeilPair`, `unipotentSeries`, `frob_comp_nilp_pow`,
  `isUnit_one_sub_nilp`, `nilp_maps_eigenspace`, `nilp_maps_geom_eigenspace`,
  `trace_nilp_pow_eq_zero`.
* `MonodromyGrading`, `IsGradedShift`, `IsHardLefschetz`, `frobPieceEndo`, `IsWeightPure`,
  `IsPureMonodromy`, `lefschetzMap`, `gradeLowerMap`, `lefschetzEquiv`, `nonempty_piece_equiv_neg`,
  `gradeLowerMap_injective`, `finrank_piece_symm`, `finrank_piece_step_antitone`,
  `finrank_eq_sum_piece`, `eigen_norm_eq_rpow_half`, `hasEigenvalue_neg_of_pos`,
  `eigen_norm_mul_neg_eq_rpow`, `piece_zero_eq_top_of_nilpStep_zero`,
  `satake_unit_circle_unramified`.
* `JordanSegment`, `IsJordanSegment`, `IsSteinbergSeg`, `MatchesJordanSeg`, `nilpIndex`,
  `kerNullity`, `tailCount`, `segMult`, `steinbergWeight`, `nilpIndex_eq_one_iff`,
  `nilpIndex_eq_rankN_iff`, `segMult_eq_second_diff_int`, `perm_of_kerNullity_eq`,
  `nilp_eq_zero_iff_index_one`.
* Explicit rational producers (`steinPairTwo_weil`, `mixedPairThree_weil`, `unramGradeThree_pure`,
  `hookGradeThree_pure`, `steinGradeThree_pure`) and sharpness counterexamples
  (`ramifiedResPair_sharp`, `reversedCommPair_sharp`, `impureUnramGrade_sharp`,
  `nonLefschetzGrade_sharp`, `extraInvertible_not_matchesJordanSeg`, `nonInternalGrade_sharp`).

## References

* R. Taylor and T. Yoshida, *Compatibility of local and global Langlands correspondences*,
  *J. Amer. Math. Soc.* 20 (2007), 467--493.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  *Duke Math. J.* 161 (2012), 2311--2413.
* P. Deligne, *La conjecture de Weil : II*, *Publ. Math. Inst. Hautes Études Sci.* 52 (1980),
  137--252.
* A. V. Zelevinsky, *Induced representations of reductive $\mathfrak{p}$-adic groups II*,
  *Ann. Sci. École Norm. Sup.* (4) 13 (1980), 165--210.
-/

public section

namespace PaperLib.NumberTheory.GaloisRepresentations.NearbyMonodromyGrade

open Module

/-! ### 1. Weil-Deligne Monodromy Operator Pairs and Commutation Consequences -/

/-- Local Weil-Deligne monodromy operator pair over `V` carrying `(q_w, Φ_w, N_w)`. -/
structure MonodromyPair (K : Type*) (V : Type*)
    [CommSemiring K] [AddCommMonoid V] [Module K V] where
  /-- Residue field cardinality `q_w` at the local place `w`. -/
  resCard : ℕ
  /-- Local arithmetic Frobenius endomorphism `Φ_w` on `V`. -/
  frobEndo : V →ₗ[K] V
  /-- Local monodromy endomorphism `N_w` on `V`. -/
  nilpEndo : V →ₗ[K] V

section MonodromyBasic
variable {K : Type*} {V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- Extensionality for `MonodromyPair` across its residue cardinality and endomorphisms. -/
@[scoped ext] theorem monodromyPair_ext {P Q : MonodromyPair K V}
    (hq : P.resCard = Q.resCard) (hf : P.frobEndo = Q.frobEndo)
    (hn : P.nilpEndo = Q.nilpEndo) : P = Q :=
  match P, Q, hq, hf, hn with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Residue cardinality of `P` cast into the coefficient semiring `K`. -/
@[expose] def resScalar (P : MonodromyPair K V) : K := (P.resCard : K)
/-- Unfolding projection for `resScalar`. -/
theorem resScalar_eq (P : MonodromyPair K V) : resScalar P = (P.resCard : K) := rfl
/-- Arithmetic tameness at `w ∤ ℓ`: prime `ℓ` coprime to `q_w ≥ 2`. -/
@[expose] def IsTamePlace (ℓ : ℕ) (P : MonodromyPair K V) : Prop :=
  Nat.Prime ℓ ∧ 2 ≤ P.resCard ∧ Nat.Coprime ℓ P.resCard
/-- Under `IsTamePlace`, the residue cardinality `q_w` is strictly positive. -/
theorem resCard_pos_of_tame {ℓ : ℕ} {P : MonodromyPair K V} (ht : IsTamePlace ℓ P) :
    0 < P.resCard := lt_of_lt_of_le Nat.zero_lt_two ht.2.1
/-- Under `IsTamePlace`, the rational prime `ℓ` does not divide `q_w`. -/
theorem not_dvd_of_tame {ℓ : ℕ} {P : MonodromyPair K V} (ht : IsTamePlace ℓ P) :
    ¬ ℓ ∣ P.resCard :=
  fun hdvd ↦ ht.1.ne_one ((Nat.gcd_eq_left hdvd).symm.trans ht.2.2)

/-- Iterated Weil-Deligne commutation relation `Φ ∘ N^r = q^r • (N^r ∘ Φ)`. -/
theorem frob_comp_nilp_pow (P : MonodromyPair K V)
    (hcomm : P.frobEndo.comp P.nilpEndo = (P.resCard : K) • (P.nilpEndo.comp P.frobEndo))
    (r : ℕ) : P.frobEndo.comp (P.nilpEndo ^ r) =
      ((P.resCard : K) ^ r) • ((P.nilpEndo ^ r).comp P.frobEndo) := by
  induction r with
  | zero => ext v; simp
  | succ r ih =>
    ext v; have hs := LinearMap.congr_fun ih (P.nilpEndo v); have hc := LinearMap.congr_fun hcomm v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hs hc
    change P.frobEndo ((P.nilpEndo ^ r) (P.nilpEndo v)) =
      ((P.resCard : K) ^ (r + 1)) • (P.nilpEndo ^ r) (P.nilpEndo (P.frobEndo v))
    rw [hs, hc, map_smul, smul_smul, pow_succ]

end MonodromyBasic

section MonodromyCommRing
variable {K : Type*} {V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Full rank-`n` Weil-Deligne admissibility for `P`: `2 ≤ q_w`, invertible `Φ_w`,
commutation `Φ_w ∘ N_w = q_w • (N_w ∘ Φ_w)`, and nilpotency `N_w ^ n = 0`. -/
@[expose] def IsWeilPair (n : ℕ) (P : MonodromyPair K V) : Prop :=
  2 ≤ P.resCard ∧ IsUnit P.frobEndo ∧
    P.frobEndo.comp P.nilpEndo = (P.resCard : K) • (P.nilpEndo.comp P.frobEndo) ∧
    P.nilpEndo ^ n = 0
/-- Frobenius linear equivalence `V ≃ₗ[K] V` extracted from `IsWeilPair`. -/
@[expose] noncomputable def IsWeilPair.frobEquiv {n : ℕ} {P : MonodromyPair K V}
    (hw : IsWeilPair n P) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap P.frobEndo (hw.2.1.unit⁻¹ : (V →ₗ[K] V)ˣ).1
    ((congrArg (· * _) hw.2.1.unit_spec.symm).trans (Units.mul_inv hw.2.1.unit))
    ((congrArg (_ * ·) hw.2.1.unit_spec.symm).trans (Units.inv_mul hw.2.1.unit))
/-- Underlying linear map of `hw.frobEquiv` equals `P.frobEndo`. -/
theorem IsWeilPair.frobEquiv_toLinearMap {n : ℕ} {P : MonodromyPair K V} (hw : IsWeilPair n P) :
    (hw.frobEquiv : V →ₗ[K] V) = P.frobEndo := rfl
/-- Under `IsWeilPair n P`, every power `N^m` with `n ≤ m` vanishes identically. -/
theorem nilp_pow_eq_zero_of_le {n m : ℕ} {P : MonodromyPair K V}
    (hw : IsWeilPair n P) (hnm : n ≤ m) : P.nilpEndo ^ m = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; rw [pow_add, hw.2.2.2, zero_mul]
/-- Truncated geometric-series endomorphism `∑_{i < n} N^i` inverting `1 - N` when `N^n = 0`. -/
@[expose] def unipotentSeries (n : ℕ) (P : MonodromyPair K V) : V →ₗ[K] V :=
  ∑ i ∈ Finset.range n, P.nilpEndo ^ i
/-- At truncation `0`, `unipotentSeries` vanishes. -/
@[scoped simp] theorem unipotentSeries_zero (P : MonodromyPair K V) :
    unipotentSeries 0 P = 0 := Finset.sum_range_zero (fun i ↦ P.nilpEndo ^ i)
/-- Step expansion `unipotentSeries (n + 1) P = unipotentSeries n P + N^n`. -/
@[scoped simp] theorem unipotentSeries_succ (n : ℕ) (P : MonodromyPair K V) :
    unipotentSeries (n + 1) P = unipotentSeries n P + P.nilpEndo ^ n :=
  Finset.sum_range_succ (fun i ↦ P.nilpEndo ^ i) n
private theorem one_sub_mul_unipotentSeries (n : ℕ) (P : MonodromyPair K V) :
    (1 - P.nilpEndo) * unipotentSeries n P = 1 - P.nilpEndo ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [unipotentSeries_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
private theorem unipotentSeries_mul_one_sub (n : ℕ) (P : MonodromyPair K V) :
    unipotentSeries n P * (1 - P.nilpEndo) = 1 - P.nilpEndo ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [unipotentSeries_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]; abel

/-- Under `IsWeilPair n P`, `1 - N_w` and its determinant are units via `unipotentSeries`. -/
theorem isUnit_one_sub_nilp {n : ℕ} {P : MonodromyPair K V} (hw : IsWeilPair n P) :
    (1 - P.nilpEndo) * unipotentSeries n P = 1 ∧
      unipotentSeries n P * (1 - P.nilpEndo) = 1 ∧
      IsUnit (1 - P.nilpEndo) ∧ IsUnit (LinearMap.det (1 - P.nilpEndo)) := by
  have hL : (1 - P.nilpEndo) * unipotentSeries n P = 1 := by
    rw [one_sub_mul_unipotentSeries, hw.2.2.2, sub_zero]
  have hR : unipotentSeries n P * (1 - P.nilpEndo) = 1 := by
    rw [unipotentSeries_mul_one_sub, hw.2.2.2, sub_zero]
  have hu : IsUnit (1 - P.nilpEndo) := ⟨⟨1 - P.nilpEndo, unipotentSeries n P, hL, hR⟩, rfl⟩
  exact ⟨hL, hR, hu, hu.map LinearMap.det⟩

/-- Under `Φ ∘ N = q_w • (N ∘ Φ)`, `N` maps `V_α(Φ)` into `V_{q_w α}(Φ)`. -/
theorem nilp_maps_eigenspace (P : MonodromyPair K V)
    (hcomm : P.frobEndo.comp P.nilpEndo = (P.resCard : K) • (P.nilpEndo.comp P.frobEndo))
    (α : K) {v : V} (hv : v ∈ Module.End.eigenspace P.frobEndo α) :
    P.nilpEndo v ∈ Module.End.eigenspace P.frobEndo ((P.resCard : K) * α) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hc := LinearMap.congr_fun hcomm v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc
  change P.frobEndo (P.nilpEndo v) = ((P.resCard : K) * α) • P.nilpEndo v
  rw [hc, hv, map_smul, smul_smul]

/-- Iterated eigenspace shift: `N^r` maps `V_α(Φ)` into `V_{q_w^r α}(Φ)`. -/
theorem nilp_pow_maps_eigenspace (P : MonodromyPair K V)
    (hcomm : P.frobEndo.comp P.nilpEndo = (P.resCard : K) • (P.nilpEndo.comp P.frobEndo))
    (r : ℕ) (α : K) {v : V} (hv : v ∈ Module.End.eigenspace P.frobEndo α) :
    (P.nilpEndo ^ r) v ∈ Module.End.eigenspace P.frobEndo (((P.resCard : K) ^ r) * α) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hc := LinearMap.congr_fun (frob_comp_nilp_pow P hcomm r) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hc; rw [hc, hv, map_smul, smul_smul]

end MonodromyCommRing

section MonodromyFieldCharZero
variable {K : Type*} {V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Over a characteristic-zero field, `2 ≤ P.resCard` implies `resScalar P ≠ 0`. -/
theorem resCard_cast_ne_zero {P : MonodromyPair K V} (hq : 2 ≤ P.resCard) :
    resScalar P ≠ 0 := resScalar_eq P ▸ Nat.cast_ne_zero.mpr (by omega)
/-- Over a characteristic-zero field, `(q_w : K)^r ≠ 1` whenever `2 ≤ q_w` and `1 ≤ r`. -/
theorem resCard_pow_ne_one {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) : ((q : K) ^ r) ≠ 1 := fun heq ↦ by
  have hqr : q ^ r = 1 :=
    Nat.cast_injective (by simpa [Nat.cast_pow] using heq : ((q ^ r : ℕ) : K) = (1 : ℕ))
  have hgt1 : 1 < q ^ r := Nat.one_lt_pow (by omega) (by omega); omega

/-- Geometric-Frobenius eigenspace scaling: `N_w(V_α(Φ_w⁻¹)) ⊆ V_{q_w⁻¹ α}(Φ_w⁻¹)`. -/
theorem nilp_maps_geom_eigenspace {n : ℕ} {P : MonodromyPair K V} (hw : IsWeilPair n P)
    (α : K) {v : V} (hv : v ∈ Module.End.eigenspace hw.frobEquiv.symm.toLinearMap α) :
    P.nilpEndo v ∈
      Module.End.eigenspace hw.frobEquiv.symm.toLinearMap ((P.resCard : K)⁻¹ * α) := by
  have hq0 : (P.resCard : K) ≠ 0 := resCard_cast_ne_zero hw.1
  let e : V ≃ₗ[K] V := hw.frobEquiv; have he : (e : V →ₗ[K] V) = P.frobEndo := rfl
  by_cases hα : α = 0
  · rw [Module.End.mem_eigenspace_iff, hα, zero_smul] at hv
    have hv0 : v = 0 := e.symm.injective (by simpa using hv); subst hv0; simp
  · rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hveq : e v = α⁻¹ • v := by
      have h1 : e (e.symm v) = e (α • v) := congrArg e hv
      rw [e.apply_symm_apply, e.map_smul] at h1
      simpa [smul_smul, inv_mul_cancel₀ hα] using (congrArg (fun x ↦ α⁻¹ • x) h1).symm
    apply e.injective; change e (e.symm (P.nilpEndo v)) = e (((P.resCard : K)⁻¹ * α) • P.nilpEndo v)
    have hcomm_nv := LinearMap.congr_fun hw.2.2.1 v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, ← he, LinearEquiv.coe_coe] at hcomm_nv
    rw [e.apply_symm_apply, e.map_smul, hcomm_nv, hveq, map_smul, smul_smul, smul_smul]
    have hs : (P.resCard : K)⁻¹ * α * (P.resCard : K) * α⁻¹ = 1 := by field_simp [hq0, hα]
    rw [hs, one_smul]

/-- Trace vanishing from Weil-Deligne commutation: for `1 ≤ r` and `2 ≤ q_w`, `trace (N^r) = 0`. -/
theorem trace_nilp_pow_eq_zero (P : MonodromyPair K V)
    (hq : 2 ≤ P.resCard) (hfrob : IsUnit P.frobEndo)
    (hcomm : P.frobEndo.comp P.nilpEndo = (P.resCard : K) • (P.nilpEndo.comp P.frobEndo))
    {r : ℕ} (hr : 1 ≤ r) : LinearMap.trace K V (P.nilpEndo ^ r) = 0 := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap P.frobEndo (hfrob.unit⁻¹ : (V →ₗ[K] V)ˣ).1
    ((congrArg (· * _) hfrob.unit_spec.symm).trans (Units.mul_inv hfrob.unit))
    ((congrArg (_ * ·) hfrob.unit_spec.symm).trans (Units.inv_mul hfrob.unit))
  have hconj : e.conj (P.nilpEndo ^ r) = ((P.resCard : K) ^ r) • (P.nilpEndo ^ r) := by
    ext v; have h1 := LinearMap.congr_fun (frob_comp_nilp_pow P hcomm r) (e.symm v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
    change e ((P.nilpEndo ^ r) (e.symm v)) = ((P.resCard : K) ^ r) • (P.nilpEndo ^ r) v
    have hep : P.frobEndo (e.symm v) = e (e.symm v) := rfl
    change P.frobEndo ((P.nilpEndo ^ r) (e.symm v)) = _; rw [h1, hep, e.apply_symm_apply]
  have htr1 := LinearMap.trace_conj' (P.nilpEndo ^ r) e; rw [hconj, map_smul, smul_eq_mul] at htr1
  have hdiff : (((P.resCard : K) ^ r) - 1) * LinearMap.trace K V (P.nilpEndo ^ r) = 0 := by
    linear_combination htr1
  exact (mul_eq_zero.mp hdiff).resolve_left fun hsub ↦
    resCard_pow_ne_one (K := K) hq hr (sub_eq_zero.mp hsub)

end MonodromyFieldCharZero

/-! ### 2. Weight-Monodromy Gradings, Hard Lefschetz, and Frobenius Weight Purity -/

/-- Symmetric `ℤ`-graded weight-monodromy structure on `V` over `K`, where `frobGrade` acts as
geometric Frobenius (`N ∘ Φ = q_w • (Φ ∘ N)`) and `nilpStep` lowers degree by `2`. -/
structure MonodromyGrading (K : Type*) (V : Type*)
    [Semiring K] [AddCommMonoid V] [Module K V] where
  /-- Symmetric weight bound `m`; outside `[-m, m]` all graded pieces vanish. -/
  maxWeight : ℕ
  /-- Local residue cardinality `q_w` at the place `w`. -/
  resCard : ℕ
  /-- Graded submodule `gr_k^M ≤ V` in integer weight `k`. -/
  piece : ℤ → Submodule K V
  /-- Graded geometric Frobenius endomorphism preserving each `piece k`. -/
  frobGrade : V →ₗ[K] V
  /-- Nilpotent monodromy step lowering weight `k` into `k - 2`. -/
  nilpStep : V →ₗ[K] V

section GradingBasic
variable {K : Type*} {V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Extensionality for `MonodromyGrading` across all five structural fields. -/
@[scoped ext] theorem monodromyGrading_ext {G H : MonodromyGrading K V}
    (hm : G.maxWeight = H.maxWeight) (hq : G.resCard = H.resCard) (hp : G.piece = H.piece)
    (hf : G.frobGrade = H.frobGrade) (hn : G.nilpStep = H.nilpStep) : G = H :=
  match G, H, hm, hq, hp, hf, hn with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Graded shift compatibility: internal direct-sum decomposition, bounded support, geometric
Frobenius invariance, weight-`2` lowering, and geometric Weil-Deligne commutation
`N ∘ Φ = q_w • (Φ ∘ N)`. -/
@[expose] def IsGradedShift (G : MonodromyGrading K V) : Prop :=
  DirectSum.IsInternal G.piece ∧
    (∀ k : ℤ, (G.maxWeight : ℤ) < |k| → G.piece k = ⊥) ∧
    (∀ k : ℤ, ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k) ∧
    (∀ k : ℤ, ∀ v ∈ G.piece k, G.nilpStep v ∈ G.piece (k - 2)) ∧
    G.nilpStep.comp G.frobGrade = (G.resCard : K) • (G.frobGrade.comp G.nilpStep)
/-- Internal direct-sum decomposition extracted from `IsGradedShift`. -/
theorem IsGradedShift.isInternal {G : MonodromyGrading K V} (hs : IsGradedShift G) :
    DirectSum.IsInternal G.piece := hs.1
/-- Bounded support extracted from `IsGradedShift`. -/
theorem IsGradedShift.piece_eq_bot_of_lt_abs {G : MonodromyGrading K V} (hs : IsGradedShift G)
    {k : ℤ} (hk : (G.maxWeight : ℤ) < |k|) : G.piece k = ⊥ := hs.2.1 k hk
/-- Geometric Frobenius invariance on `G.piece k` extracted from `IsGradedShift`. -/
theorem IsGradedShift.frobGrade_mem {G : MonodromyGrading K V} (hs : IsGradedShift G)
    (k : ℤ) (v : V) (hv : v ∈ G.piece k) : G.frobGrade v ∈ G.piece k := hs.2.2.1 k v hv
/-- Degree-`(-2)` lowering of `G.nilpStep` extracted from `IsGradedShift`. -/
theorem IsGradedShift.nilpStep_mem {G : MonodromyGrading K V} (hs : IsGradedShift G)
    (k : ℤ) {v : V} (hv : v ∈ G.piece k) : G.nilpStep v ∈ G.piece (k - 2) := hs.2.2.2.1 k v hv
/-- Geometric Frobenius-monodromy commutation extracted from `IsGradedShift`. -/
theorem IsGradedShift.comm {G : MonodromyGrading K V} (hs : IsGradedShift G) :
    G.nilpStep.comp G.frobGrade = (G.resCard : K) • (G.frobGrade.comp G.nilpStep) := hs.2.2.2.2
/-- Hard-Lefschetz bijection property at ambient rank `1 ≤ n` and bound `maxWeight < n`. -/
@[expose] def IsHardLefschetz (n : ℕ) (G : MonodromyGrading K V) : Prop :=
  1 ≤ n ∧ G.maxWeight < n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ G.maxWeight →
    Set.BijOn (G.nilpStep ^ k) (G.piece (k : ℤ) : Set V) (G.piece (-(k : ℤ)) : Set V)
/-- Restriction of `G.frobGrade` to the weight-`k` graded piece `G.piece k`. -/
@[expose] def frobPieceEndo (G : MonodromyGrading K V) (k : ℤ)
    (hfrob : ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k) : Module.End K (G.piece k) :=
  G.frobGrade.restrict hfrob
/-- Pure weight-`w` Frobenius eigenvalue condition with respect to an archimedean embedding
`ι : K →+* ℂ`: `2 ≤ q_w`, `G.frobGrade` preserves every `G.piece k`, and every eigenvalue `α : K`
of `G.frobGrade` restricted to `G.piece k` has modulus `‖ι α‖ = q_w ^ ((w + k) / 2)`. -/
@[expose] def IsWeightPure (ι : K →+* ℂ) (w : ℤ) (G : MonodromyGrading K V) : Prop :=
  2 ≤ G.resCard ∧
    (∀ k : ℤ, ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k) ∧
    ∀ (k : ℤ) (α : K) (hfrob : ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k),
      Module.End.HasEigenvalue (frobPieceEndo G k hfrob) α →
        ‖ι α‖ = (G.resCard : ℝ) ^ (((w + k : ℤ) : ℝ) / 2)
/-- Unified weight-monodromy purity predicate combining graded shift, Hard Lefschetz at rank `n`,
and Frobenius weight purity centered at integer weight `w` via `ι : K →+* ℂ`. -/
@[expose] def IsPureMonodromy (n : ℕ) (ι : K →+* ℂ) (w : ℤ) (G : MonodromyGrading K V) : Prop :=
  IsGradedShift G ∧ IsHardLefschetz n G ∧ IsWeightPure ι w G
/-- Logical expansion of `IsPureMonodromy`. -/
theorem isPureMonodromy_iff (n : ℕ) (ι : K →+* ℂ) (w : ℤ) (G : MonodromyGrading K V) :
    IsPureMonodromy n ι w G ↔ IsGradedShift G ∧ IsHardLefschetz n G ∧ IsWeightPure ι w G :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Under `IsGradedShift G`, `nilpStep ^ r` lowers weight `k` into weight `k - 2 * r`. -/
theorem nilpStep_pow_mem_piece {G : MonodromyGrading K V} (hs : IsGradedShift G)
    (r : ℕ) (k : ℤ) {v : V} (hv : v ∈ G.piece k) :
    (G.nilpStep ^ r) v ∈ G.piece (k - 2 * (r : ℤ)) := by
  induction r generalizing k v with
  | zero => simpa using hv
  | succ r ih =>
    have hpow : (G.nilpStep ^ (r + 1)) v = (G.nilpStep ^ r) (G.nilpStep v) := by rw [pow_succ]; rfl
    rw [hpow, show k - 2 * ((r + 1 : ℕ) : ℤ) = (k - 2) - 2 * (r : ℤ) by push_cast; ring]
    exact ih (k - 2) (hs.nilpStep_mem k hv)

/-- Iterated geometric commutation: `N^r ∘ Φ = q_w^r • (Φ ∘ N^r)`. -/
theorem nilpStep_pow_comp_frobGrade {G : MonodromyGrading K V} (hs : IsGradedShift G) (r : ℕ) :
    (G.nilpStep ^ r).comp G.frobGrade =
      ((G.resCard : K) ^ r) • (G.frobGrade.comp (G.nilpStep ^ r)) := by
  induction r with
  | zero => ext v; simp
  | succ r ih =>
    ext v; have ihv := LinearMap.congr_fun ih v
    have hc := LinearMap.congr_fun hs.comm ((G.nilpStep ^ r) v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at ihv hc ⊢
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihv, map_smul, hc, smul_smul, ← pow_succ]

/-- Restricted Hard-Lefschetz linear map `(nilpStep ^ k) : piece k →ₗ[K] piece (-k)`. -/
@[expose] def lefschetzMap (G : MonodromyGrading K V) (hs : IsGradedShift G) (k : ℕ) :
    G.piece (k : ℤ) →ₗ[K] G.piece (-(k : ℤ)) :=
  LinearMap.restrict (G.nilpStep ^ k) fun _ hv ↦ by
    simpa [show (k : ℤ) - 2 * (k : ℤ) = -(k : ℤ) by ring] using
      nilpStep_pow_mem_piece hs k (k : ℤ) hv
/-- Evaluation of `lefschetzMap` on the underlying vector in `V`. -/
@[scoped simp] theorem lefschetzMap_coe (G : MonodromyGrading K V) (hs : IsGradedShift G)
    (k : ℕ) (x : G.piece (k : ℤ)) :
    ((lefschetzMap G hs k x : G.piece (-(k : ℤ))) : V) = (G.nilpStep ^ k) (x : V) := rfl
/-- Restricted single-step lowering linear map `nilpStep : piece k →ₗ[K] piece (k - 2)`. -/
@[expose] def gradeLowerMap (G : MonodromyGrading K V) (hs : IsGradedShift G) (k : ℤ) :
    G.piece k →ₗ[K] G.piece (k - 2) :=
  (G.nilpStep.domRestrict (G.piece k)).codRestrict (G.piece (k - 2)) fun x ↦ hs.nilpStep_mem k x.2
/-- Underlying vector evaluation of `gradeLowerMap`. -/
@[scoped simp] theorem gradeLowerMap_coe (G : MonodromyGrading K V) (hs : IsGradedShift G)
    (k : ℤ) (x : G.piece k) :
    ((gradeLowerMap G hs k x : G.piece (k - 2)) : V) = G.nilpStep (x : V) := rfl
/-- Hard-Lefschetz linear equivalence `G.piece k ≃ₗ[K] G.piece (-k)` for `1 ≤ k ≤ G.maxWeight`. -/
@[expose] noncomputable def lefschetzEquiv {n : ℕ} (G : MonodromyGrading K V)
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ G.maxWeight) : G.piece (k : ℤ) ≃ₗ[K] G.piece (-(k : ℤ)) :=
  LinearEquiv.ofBijective (lefschetzMap G hs k)
    ⟨fun _ _ hxy ↦ Subtype.ext ((hl.2.2 k hk1 hkm).injOn (by simp) (by simp)
        (congrArg Subtype.val hxy)),
      fun y ↦ by rcases (hl.2.2 k hk1 hkm).surjOn y.2 with ⟨v, hv, hv_eq⟩
                 exact ⟨⟨v, hv⟩, Subtype.ext hv_eq⟩⟩
/-- Coercion of `lefschetzEquiv` to `V` agrees with `G.nilpStep ^ k`. -/
@[scoped simp] theorem lefschetzEquiv_coe {n : ℕ} (G : MonodromyGrading K V)
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ G.maxWeight) (x : G.piece (k : ℤ)) :
    ((lefschetzEquiv G hs hl hk1 hkm x : G.piece (-(k : ℤ))) : V) = (G.nilpStep ^ k) (x : V) := rfl

/-- Symmetric linear equivalence `G.piece k ≃ₗ[K] G.piece (-k)` for every `k : ℤ`. -/
theorem nonempty_piece_equiv_neg {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (k : ℤ) :
    Nonempty (G.piece k ≃ₗ[K] G.piece (-k)) := by
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨LinearEquiv.refl K (G.piece 0)⟩
  · by_cases hbound : |k| ≤ (G.maxWeight : ℤ)
    · by_cases hkpos : 0 < k
      · lift k to ℕ using le_of_lt hkpos; rw [abs_of_nonneg (by positivity)] at hbound
        exact ⟨lefschetzEquiv G hs hl (by omega) (Int.le_of_ofNat_le_ofNat hbound)⟩
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m : ℤ) := ⟨(-k).natAbs, by omega⟩
        rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hkpos) hk0), hm] at hbound
        have he := (lefschetzEquiv G hs hl (by omega) (Int.le_of_ofNat_le_ofNat hbound)).symm
        rw [show -(m : ℤ) = k by omega, hm.symm] at he; exact ⟨he⟩
    · have hgt : (G.maxWeight : ℤ) < |k| := not_le.mp hbound
      rw [hs.piece_eq_bot_of_lt_abs hgt, hs.piece_eq_bot_of_lt_abs (by simpa [abs_neg] using hgt)]
      exact ⟨LinearEquiv.refl K (⊥ : Submodule K V)⟩

private theorem ne_bot_of_equiv {M₁ M₂ : Submodule K V} (e : M₁ ≃ₗ[K] M₂) (hne : M₁ ≠ ⊥) :
    M₂ ≠ ⊥ := fun hbot ↦ hne <| (Submodule.eq_bot_iff _).mpr fun v hv ↦ by
  have hy : (e ⟨v, hv⟩ : V) = 0 := by
    simpa using (hbot ▸ (e ⟨v, hv⟩).2 : (e ⟨v, hv⟩ : V) ∈ (⊥ : Submodule K V))
  exact congrArg Subtype.val (e.injective ((Subtype.ext hy).trans e.map_zero.symm))

/-- Graded non-triviality symmetry: `G.piece k ≠ ⊥ ↔ G.piece (-k) ≠ ⊥` for all `k : ℤ`. -/
theorem piece_ne_bot_iff_neg {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (k : ℤ) :
    G.piece k ≠ ⊥ ↔ G.piece (-k) ≠ ⊥ := by
  obtain ⟨e⟩ := nonempty_piece_equiv_neg hs hl k; exact ⟨ne_bot_of_equiv e, ne_bot_of_equiv e.symm⟩

/-- Single-step lowering `gradeLowerMap G hs (k + 2)` is injective for every `k : ℕ`. -/
theorem gradeLowerMap_injective {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (k : ℕ) :
    Function.Injective (gradeLowerMap G hs ((k : ℤ) + 2)) := by
  by_cases hkm : k + 2 ≤ G.maxWeight
  · intro x y hxy; have hbij := hl.2.2 (k + 2) (by omega) hkm
    have hx : (x : V) ∈ (G.piece ((k + 2 : ℕ) : ℤ) : Set V) := by simp [Nat.cast_add]
    have hy : (y : V) ∈ (G.piece ((k + 2 : ℕ) : ℤ) : Set V) := by simp [Nat.cast_add]
    have hd : ∀ w : V, (G.nilpStep ^ (k + 2)) w = (G.nilpStep ^ (k + 1)) (G.nilpStep w) :=
      fun w ↦ by rw [pow_succ]; rfl
    have hstep : G.nilpStep (x : V) = G.nilpStep (y : V) := congrArg Subtype.val hxy
    exact Subtype.ext (hbij.injOn hx hy (by rw [hd, hd, hstep]))
  · intro x y _
    have hbot : G.piece ((k : ℤ) + 2) = ⊥ :=
      hs.piece_eq_bot_of_lt_abs (by rw [abs_of_nonneg (by omega)]; omega)
    have hx0 : (x : V) = 0 := by simpa using (hbot ▸ x.2 : (x : V) ∈ (⊥ : Submodule K V))
    have hy0 : (y : V) = 0 := by simpa using (hbot ▸ y.2 : (y : V) ∈ (⊥ : Submodule K V))
    exact Subtype.ext (hx0.trans hy0.symm)

/-- Under `IsGradedShift G`, the graded pieces span the whole space `V`. -/
theorem piece_iSup_eq_top {G : MonodromyGrading K V} (hs : IsGradedShift G) :
    ⨆ k : ℤ, G.piece k = ⊤ := hs.isInternal.submodule_iSup_eq_top

/-- Eigenvector characterization of `Module.End.HasEigenvalue` on `frobPieceEndo G k hfrob`. -/
theorem hasEigenvalue_frobPiece_iff (G : MonodromyGrading K V) (k : ℤ)
    (hfrob : ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k) (α : K) :
    Module.End.HasEigenvalue (frobPieceEndo G k hfrob) α ↔
      ∃ v ∈ G.piece k, v ≠ 0 ∧ G.frobGrade v = α • v := by
  constructor
  · intro heig; rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig
    rcases heig with ⟨⟨v, hv⟩, hmem, hne⟩; rw [Module.End.mem_eigenspace_iff] at hmem
    exact ⟨v, hv, fun hv0 ↦ hne (Subtype.ext hv0), congrArg Subtype.val hmem⟩
  · rintro ⟨v, hv, hv0, hfv⟩; rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨⟨v, hv⟩, Module.End.mem_eigenspace_iff.mpr (Subtype.ext hfv),
      fun hsub ↦ hv0 (congrArg Subtype.val hsub)⟩

end GradingBasic

section GradingField
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Graded rank symmetry `finrank K (G.piece k) = finrank K (G.piece (-k))`. -/
theorem finrank_piece_symm {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (k : ℤ) :
    finrank K (G.piece k) = finrank K (G.piece (-k)) :=
  (Classical.choice (nonempty_piece_equiv_neg hs hl k)).finrank_eq
/-- Parity-step unimodality: `finrank K (G.piece (k + 2)) ≤ finrank K (G.piece k)` for `k : ℕ`. -/
theorem finrank_piece_step_antitone [FiniteDimensional K V] {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (k : ℕ) :
    finrank K (G.piece ((k : ℤ) + 2)) ≤ finrank K (G.piece (k : ℤ)) :=
  (congrArg G.piece (by ring : ((k : ℤ) + 2) - 2 = (k : ℤ))) ▸
    LinearMap.finrank_le_finrank_of_injective (gradeLowerMap_injective hs hl k)

/-- Internal direct-sum dimension formula: under `IsGradedShift G`, `finrank K V` equals the sum
of `finrank K (G.piece k)` over `k ∈ [-G.maxWeight, G.maxWeight]`. -/
theorem finrank_eq_sum_piece [FiniteDimensional K V] {G : MonodromyGrading K V}
    (hs : IsGradedShift G) :
    finrank K V = ∑ k ∈ Finset.Icc (-(G.maxWeight : ℤ)) (G.maxWeight : ℤ),
      finrank K (G.piece k) := by
  let s : Finset ℤ := Finset.Icc (-(G.maxWeight : ℤ)) (G.maxWeight : ℤ)
  have hbot : ∀ k ∉ s, G.piece k = ⊥ := fun k hk ↦ hs.piece_eq_bot_of_lt_abs (by
    simp only [s, Finset.mem_Icc, not_and, not_le] at hk
    by_cases hneg : -(G.maxWeight : ℤ) ≤ k
    · rw [abs_of_nonneg (by omega)]; exact hk hneg
    · rw [abs_of_neg (by omega)]; omega)
  let toFull := DirectSum.toModule K {j : ℤ // j ∈ s} (DirectSum ℤ (fun k ↦ ↥(G.piece k)))
    fun k ↦ DirectSum.lof K ℤ (fun j ↦ ↥(G.piece j)) k.1
  let toSub :
      DirectSum ℤ (fun k ↦ ↥(G.piece k)) →ₗ[K]
        DirectSum {j : ℤ // j ∈ s} (fun k ↦ ↥(G.piece k.1)) :=
    DirectSum.toModule K ℤ (DirectSum {j : ℤ // j ∈ s} (fun k ↦ ↥(G.piece k.1))) fun k ↦
      if hk : k ∈ s then DirectSum.lof K {j : ℤ // j ∈ s} (fun j ↦ ↥(G.piece j.1)) ⟨k, hk⟩ else 0
  let eSub : DirectSum {j : ℤ // j ∈ s} (fun k ↦ ↥(G.piece k.1)) ≃ₗ[K]
      DirectSum ℤ (fun k ↦ ↥(G.piece k)) :=
    LinearEquiv.ofLinearMap toFull toSub
      (DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun x ↦ by
        by_cases hk : k ∈ s
        · simp [toFull, toSub, hk]
        · have hx0 : x = 0 := Subtype.ext (by
            simpa using (hbot k hk ▸ x.2 : (x : V) ∈ (⊥ : Submodule K V)))
          subst hx0; simp [toFull, toSub])
      (DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun x ↦ by simp [toFull, toSub, k.2])
  let eFull : DirectSum ℤ (fun k ↦ ↥(G.piece k)) ≃ₗ[K] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap G.piece) hs.isInternal
  rw [← (eSub.trans eFull).finrank_eq, Module.finrank_directSum]
  exact Finset.sum_coe_sort s (fun k ↦ finrank K (G.piece k))

/-- Exact half-integer Weil weight formula on every eigenvalue `α` of `G.frobGrade` on `G.piece k`
under `IsWeightPure ι w G`. -/
theorem eigen_norm_eq_rpow_half {ι : K →+* ℂ} {w : ℤ} {G : MonodromyGrading K V}
    (hp : IsWeightPure ι w G) {k : ℤ} {α : K}
    (hfrob : ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k)
    (heig : Module.End.HasEigenvalue (frobPieceEndo G k hfrob) α) :
    ‖ι α‖ = (G.resCard : ℝ) ^ (((w + k : ℤ) : ℝ) / 2) ∧
      ‖ι α‖ ^ 2 = (G.resCard : ℝ) ^ (w + k) := by
  have hnorm := hp.2.2 k α hfrob heig
  have hqpos : (0 : ℝ) < (G.resCard : ℝ) := by
    have := hp.1; exact_mod_cast (by omega : 0 < G.resCard)
  refine ⟨hnorm, ?_⟩
  rw [hnorm, ← Real.rpow_two, ← Real.rpow_mul hqpos.le, ← Real.rpow_intCast]; congr 1; ring

/-- Hard-Lefschetz transport of Frobenius eigenvalues from `piece k` to `piece (-k)`: in
characteristic zero, if `α` is an eigenvalue on `piece k` (`1 ≤ k ≤ G.maxWeight`), then
`q_w ^ (-k) * α` is an eigenvalue on `piece (-k)`. -/
theorem hasEigenvalue_neg_of_pos [CharZero K] {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (hq : 2 ≤ G.resCard)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ G.maxWeight) {α : K}
    (heig : Module.End.HasEigenvalue (frobPieceEndo G (k : ℤ) (hs.frobGrade_mem k)) α) :
    Module.End.HasEigenvalue (frobPieceEndo G (-(k : ℤ)) (hs.frobGrade_mem (-(k : ℤ))))
      ((G.resCard : K) ^ (-(k : ℤ)) * α) := by
  rcases (hasEigenvalue_frobPiece_iff G (k : ℤ) (hs.frobGrade_mem k) α).mp heig with
    ⟨v, hv, hv0, hfv⟩
  rw [hasEigenvalue_frobPiece_iff]
  have hmem : (G.nilpStep ^ k) v ∈ G.piece (-(k : ℤ)) := by
    simpa [show (k : ℤ) - 2 * (k : ℤ) = -(k : ℤ) by ring] using
      nilpStep_pow_mem_piece hs k (k : ℤ) hv
  have hne0 : (G.nilpStep ^ k) v ≠ 0 := fun hzero ↦ hv0 <| congrArg Subtype.val <|
    (lefschetzEquiv G hs hl hk1 hkm).injective
      (Subtype.ext (by simpa [lefschetzEquiv_coe] using hzero) :
        lefschetzEquiv G hs hl hk1 hkm ⟨v, hv⟩ = lefschetzEquiv G hs hl hk1 hkm 0)
  have hq0 : (G.resCard : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc := LinearMap.congr_fun (nilpStep_pow_comp_frobGrade hs k) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hfv, map_smul] at hc
  have hscale := congrArg (fun x ↦ ((G.resCard : K) ^ k)⁻¹ • x) hc.symm
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero k hq0), one_smul, smul_smul,
    ← zpow_natCast (G.resCard : K) k, ← zpow_neg] at hscale
  exact ⟨(G.nilpStep ^ k) v, hmem, hne0, hscale⟩

/-- Dual-weight pairing across `±k`: for eigenvalues `α` on `piece k` and `β` on `piece (-k)`,
`‖ι α‖ * ‖ι β‖ = q_w ^ w` under `IsPureMonodromy n ι w G`. -/
theorem eigen_norm_mul_neg_eq_rpow {n : ℕ} {ι : K →+* ℂ} {w : ℤ} {G : MonodromyGrading K V}
    (hp : IsPureMonodromy n ι w G) {k : ℤ} {α β : K}
    (hα : Module.End.HasEigenvalue (frobPieceEndo G k (hp.1.frobGrade_mem k)) α)
    (hβ : Module.End.HasEigenvalue (frobPieceEndo G (-k) (hp.1.frobGrade_mem (-k))) β) :
    ‖ι α‖ * ‖ι β‖ = (G.resCard : ℝ) ^ (w : ℝ) := by
  have hqpos : (0 : ℝ) < (G.resCard : ℝ) := by
    have := hp.2.2.1; exact_mod_cast (by omega : 0 < G.resCard)
  rw [(eigen_norm_eq_rpow_half hp.2.2 (hp.1.frobGrade_mem k) hα).1,
    (eigen_norm_eq_rpow_half hp.2.2 (hp.1.frobGrade_mem (-k)) hβ).1, ← Real.rpow_add hqpos]
  congr 1; push_cast; ring

private theorem piece_nat_eq_bot_of_nilpStep_zero {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (hnil : G.nilpStep = 0)
    {k : ℕ} (hk1 : 1 ≤ k) : G.piece (k : ℤ) = ⊥ := by
  by_cases hkm : k ≤ G.maxWeight
  · let e := lefschetzEquiv G hs hl hk1 hkm
    refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
    have hev : (e ⟨v, hv⟩ : V) = 0 := by
      change (G.nilpStep ^ k) v = 0; rw [hnil, zero_pow (by omega), LinearMap.zero_apply]
    exact congrArg Subtype.val (e.injective ((Subtype.ext hev).trans e.map_zero.symm))
  · exact hs.piece_eq_bot_of_lt_abs (by rw [abs_of_nonneg (by positivity)]; omega)

/-- Unramified concentration: when `nilpStep = 0`, `G.piece k = ⊥` for every `k ≠ 0`. -/
theorem piece_eq_bot_of_nilpStep_zero {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (hnil : G.nilpStep = 0)
    {k : ℤ} (hk0 : k ≠ 0) : G.piece k = ⊥ := by
  rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m : ℤ) := ⟨(-k).natAbs, by omega⟩
    by_contra hne; have hne_neg := (piece_ne_bot_iff_neg hs hl k).mp hne; rw [hm] at hne_neg
    exact hne_neg (piece_nat_eq_bot_of_nilpStep_zero hs hl hnil (by omega))
  · exact False.elim (hk0 rfl)
  · lift k to ℕ using le_of_lt hkpos; exact piece_nat_eq_bot_of_nilpStep_zero hs hl hnil (by omega)

/-- Under `IsGradedShift G`, `IsHardLefschetz n G`, and `G.nilpStep = 0`, `G.piece 0 = ⊤` via
internal direct-sum exhaustion. -/
theorem piece_zero_eq_top_of_nilpStep_zero {n : ℕ} {G : MonodromyGrading K V}
    (hs : IsGradedShift G) (hl : IsHardLefschetz n G) (hnil : G.nilpStep = 0) :
    G.piece 0 = ⊤ := by
  refine eq_top_iff.mpr ((piece_iSup_eq_top hs) ▸ iSup_le fun k ↦ ?_)
  by_cases hk0 : k = 0
  · subst hk0; exact le_rfl
  · rw [piece_eq_bot_of_nilpStep_zero hs hl hnil hk0]; exact bot_le

/-- Satake unit-circle Ramanujan temperedness when `IsPureMonodromy n ι w G` and `nilpStep = 0`:
every eigenvalue `α : K` of `G.frobGrade` on `V` has modulus `q_w ^ (w / 2)` and normalized Satake
modulus `1`. -/
theorem satake_unit_circle_unramified {n : ℕ} {ι : K →+* ℂ} {w : ℤ} {G : MonodromyGrading K V}
    (hp : IsPureMonodromy n ι w G) (hnil : G.nilpStep = 0) {α : K}
    (heig : Module.End.HasEigenvalue G.frobGrade α) :
    ‖ι α‖ = (G.resCard : ℝ) ^ ((w : ℝ) / 2) ∧
      ‖ι α‖ * (G.resCard : ℝ) ^ (-((w : ℝ) / 2)) = 1 := by
  rcases hp with ⟨hs, hl, hpur⟩; have hp0 := piece_zero_eq_top_of_nilpStep_zero hs hl hnil
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig
  rcases heig with ⟨v, hv_eig, hv0⟩
  have heig0 : Module.End.HasEigenvalue (frobPieceEndo G 0 (hs.frobGrade_mem 0)) α :=
    (hasEigenvalue_frobPiece_iff G 0 (hs.frobGrade_mem 0) α).mpr
      ⟨v, hp0.symm ▸ trivial, hv0, Module.End.mem_eigenspace_iff.mp hv_eig⟩
  have hmod : ‖ι α‖ = (G.resCard : ℝ) ^ ((w : ℝ) / 2) := by
    simpa using (eigen_norm_eq_rpow_half hpur (hs.frobGrade_mem 0) heig0).1
  have hqpos : (0 : ℝ) < (G.resCard : ℝ) := by
    have := hpur.1; exact_mod_cast (by omega : 0 < G.resCard)
  refine ⟨hmod, ?_⟩; rw [hmod, ← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]

end GradingField

/-! ### 3. Zelevinsky-Bernstein Jordan Segments and Young Conjugate Nullity Duality -/

/-- Pure-data structure encoding the Jordan / Zelevinsky segment partition `(b_1, ..., b_t)`. -/
structure JordanSegment where
  /-- Ambient representation rank `n`. -/
  rankN : ℕ
  /-- List of Jordan / Zelevinsky segment lengths `[b_1, ..., b_t]`. -/
  segLens : List ℕ

/-- Extensionality for `JordanSegment`. -/
@[scoped ext] theorem jordanSegment_ext {S T : JordanSegment}
    (hr : S.rankN = T.rankN) (hl : S.segLens = T.segLens) : S = T :=
  match S, T, hr, hl with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Admissibility of a `JordanSegment` at rank `n ≥ 1`: positive segment lengths summing to `n`. -/
@[expose] def IsJordanSegment (S : JordanSegment) : Prop :=
  1 ≤ S.rankN ∧ S.segLens.sum = S.rankN ∧ ∀ b ∈ S.segLens, 1 ≤ b
/-- Single-block Steinberg segment predicate: admissible `JordanSegment` with `[rankN]`. -/
@[expose] def IsSteinbergSeg (S : JordanSegment) : Prop := IsJordanSegment S ∧ S.segLens = [S.rankN]
/-- Monodromy nilpotency index `max_j b_j` of a `JordanSegment`. -/
@[expose] def nilpIndex (S : JordanSegment) : ℕ := S.segLens.foldr max 0
/-- Young-conjugate kernel-nullity formula `∑_j min(r, b_j)` giving `dim ker(N^r)`. -/
@[expose] def kerNullity (S : JordanSegment) (r : ℕ) : ℕ :=
  (S.segLens.map (fun b ↦ min r b)).sum
/-- Tail block count `|{j : r < b_j}|`, equal to the `(r + 1)`-st Young column length. -/
@[expose] def tailCount (S : JordanSegment) (r : ℕ) : ℕ :=
  S.segLens.countP (fun b ↦ decide (r < b))
/-- Multiplicity `|{j : b_j = r}|` of segments of exact length `r`. -/
@[expose] def segMult (S : JordanSegment) (r : ℕ) : ℕ := S.segLens.count r
/-- Centered Steinberg weight `2 * j - (n - 1)` for `0 ≤ j < n`, in steps of `2`. -/
@[expose] def steinbergWeight (n j : ℕ) : ℤ := 2 * (j : ℤ) - ((n : ℤ) - 1)
/-- Operator-segment matching predicate asserting `IsJordanSegment S`, `finrank K V = S.rankN`,
`N ^ S.rankN = 0`, and `finrank K (ker (N^r)) = kerNullity S r` for all `r : ℕ`. -/
@[expose] def MatchesJordanSeg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : JordanSegment) (N : V →ₗ[K] V) : Prop :=
  IsJordanSegment S ∧ finrank K V = S.rankN ∧ N ^ S.rankN = 0 ∧
    ∀ r : ℕ, finrank K (LinearMap.ker (N ^ r)) = kerNullity S r

/-- At exponent `r = 0`, `kerNullity S 0 = 0`. -/
@[scoped simp] theorem kerNullity_zero (S : JordanSegment) : kerNullity S 0 = 0 := by
  dsimp [kerNullity]; induction S.segLens <;> simp [*]
/-- Cons recurrence for `kerNullity`. -/
@[scoped simp] theorem kerNullity_cons (n b : ℕ) (bs : List ℕ) (r : ℕ) :
    kerNullity ⟨n, b :: bs⟩ r = min r b + kerNullity ⟨n, bs⟩ r := rfl
/-- Cons recurrence for `tailCount`. -/
@[scoped simp] theorem tailCount_cons (n b : ℕ) (bs : List ℕ) (r : ℕ) :
    tailCount ⟨n, b :: bs⟩ r = (if r < b then 1 else 0) + tailCount ⟨n, bs⟩ r := by
  simp only [tailCount, List.countP_cons, decide_eq_true_eq]; omega
/-- Unfolding of `segMult` to `List.count`. -/
theorem segMult_eq_count (S : JordanSegment) (r : ℕ) : segMult S r = S.segLens.count r := rfl
/-- Lowest Steinberg weight at `j = 0` equals `1 - n`. -/
@[scoped simp] theorem steinbergWeight_zero (n : ℕ) : steinbergWeight n 0 = 1 - (n : ℤ) := by
  simp only [steinbergWeight, Nat.cast_zero, mul_zero, zero_sub]; ring
/-- Consecutive Steinberg weights differ by `2`. -/
theorem steinbergWeight_step (n j : ℕ) : steinbergWeight n (j + 1) - steinbergWeight n j = 2 := by
  simp only [steinbergWeight, Nat.cast_add, Nat.cast_one]; ring
/-- Highest Steinberg weight at `j = n - 1` (for `1 ≤ n`) equals `n - 1`. -/
theorem steinbergWeight_top {n : ℕ} (hn1 : 1 ≤ n) : steinbergWeight n (n - 1) = (n : ℤ) - 1 := by
  simp only [steinbergWeight, Nat.cast_sub hn1, Nat.cast_one]; ring
/-- Reflection symmetry of Steinberg weights for `1 ≤ n` and `j ≤ n - 1`. -/
theorem steinbergWeight_reflect {n j : ℕ} (hn1 : 1 ≤ n) (hj : j ≤ n - 1) :
    steinbergWeight n ((n - 1) - j) = -steinbergWeight n j := by
  simp only [steinbergWeight, Nat.cast_sub hj, Nat.cast_sub hn1, Nat.cast_one]; ring

private theorem foldr_max_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    by_cases has : as = []
    · subst has; simp
    · by_cases hle : as.foldr max 0 ≤ a
      · rw [List.foldr_cons, max_eq_left hle]; exact List.mem_cons_self
      · rw [List.foldr_cons, max_eq_right (le_of_not_ge hle)]
        exact List.mem_cons_of_mem a (ih has)

/-- Every segment length in `S.segLens` is bounded above by `nilpIndex S`. -/
theorem mem_le_nilpIndex {S : JordanSegment} {b : ℕ} (hb : b ∈ S.segLens) : b ≤ nilpIndex S := by
  rcases S with ⟨n, l⟩; induction l with
  | nil => simp at hb
  | cons a as ih =>
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact le_max_left b (as.foldr max 0)
    · exact le_trans (ih hmem) (le_max_right a (as.foldr max 0))

/-- For an admissible `JordanSegment`, `nilpIndex S ∈ S.segLens` and `1 ≤ nilpIndex S ≤ S.rankN`. -/
theorem nilpIndex_bounds_of_jordan {S : JordanSegment} (hS : IsJordanSegment S) :
    nilpIndex S ∈ S.segLens ∧ 1 ≤ nilpIndex S ∧ nilpIndex S ≤ S.rankN := by
  have hne : S.segLens ≠ [] := fun hnil ↦ by
    have := hS.2.1; rw [hnil, List.sum_nil] at this; have := hS.1; omega
  have hmem := foldr_max_mem_of_ne_nil hne
  exact ⟨hmem, hS.2.2 _ hmem, hS.2.1 ▸ List.le_sum_of_mem hmem⟩

/-- Unramified characterization: for admissible `S`, `nilpIndex S = 1 ↔ ∀ b ∈ S.segLens, b = 1`. -/
theorem nilpIndex_eq_one_iff {S : JordanSegment} (hS : IsJordanSegment S) :
    nilpIndex S = 1 ↔ ∀ b ∈ S.segLens, b = 1 :=
  ⟨fun h1 b hb ↦ by have := h1 ▸ mem_le_nilpIndex hb; have := hS.2.2 b hb; omega,
    fun hall ↦ hall _ (nilpIndex_bounds_of_jordan hS).1⟩

private theorem singleton_of_sum_eq_mem_pos :
    ∀ {l : List ℕ} {n : ℕ}, n ∈ l → l.sum = n → (∀ b ∈ l, 1 ≤ b) → l = [n]
  | [], _, hmem, _, _ => by simp at hmem
  | a :: as, n, hmem, hsum, hpos => by
    rcases List.mem_cons.mp hmem with rfl | hmem_tail
    · cases as with
      | nil => rfl
      | cons c cs =>
        have := hpos c (List.mem_cons_of_mem n List.mem_cons_self)
        simp only [List.sum_cons] at hsum; omega
    · have := hpos a List.mem_cons_self; have := List.le_sum_of_mem hmem_tail
      simp only [List.sum_cons] at hsum; omega

/-- Steinberg single-block characterization: `nilpIndex S = S.rankN ↔ S.segLens = [S.rankN]`. -/
theorem nilpIndex_eq_rankN_iff {S : JordanSegment} (hS : IsJordanSegment S) :
    nilpIndex S = S.rankN ↔ S.segLens = [S.rankN] :=
  ⟨fun hmax ↦ singleton_of_sum_eq_mem_pos (hmax ▸ (nilpIndex_bounds_of_jordan hS).1)
      hS.2.1 hS.2.2, fun hs ↦ by simp [nilpIndex, hs]⟩

/-- Equivalence between `IsSteinbergSeg S` and maximal nilpotency index `nilpIndex S = S.rankN`. -/
theorem isSteinbergSeg_iff_nilpIndex (S : JordanSegment) :
    IsSteinbergSeg S ↔ IsJordanSegment S ∧ nilpIndex S = S.rankN :=
  ⟨fun ⟨hS, hs⟩ ↦ ⟨hS, (nilpIndex_eq_rankN_iff hS).mpr hs⟩,
    fun ⟨hS, hm⟩ ↦ ⟨hS, (nilpIndex_eq_rankN_iff hS).mp hm⟩⟩

/-- At `r = 1`, `kerNullity S 1` equals the number of Jordan segments `S.segLens.length`. -/
theorem kerNullity_one_eq_length {S : JordanSegment} (hS : IsJordanSegment S) :
    kerNullity S 1 = S.segLens.length := by
  simp [kerNullity, List.map_congr_left fun b hb ↦ Nat.min_eq_left (hS.2.2 b hb)]

/-- For a Steinberg segment `IsSteinbergSeg S`, the kernel nullity at `r = 1` equals `1`. -/
theorem kerNullity_one_of_steinberg {S : JordanSegment} (hSt : IsSteinbergSeg S) :
    kerNullity S 1 = 1 := by simp [kerNullity_one_eq_length hSt.1, hSt.2]

/-- Young-conjugate step formula: `kerNullity S (r + 1) = kerNullity S r + tailCount S r`. -/
theorem kerNullity_succ_eq_add (S : JordanSegment) (r : ℕ) :
    kerNullity S (r + 1) = kerNullity S r + tailCount S r := by
  rcases S with ⟨n, l⟩; induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [kerNullity_cons, kerNullity_cons, tailCount_cons,
      (ih : kerNullity ⟨n, bs⟩ (r + 1) = kerNullity ⟨n, bs⟩ r + tailCount ⟨n, bs⟩ r)]
    by_cases hlt : r < b <;> simp only [hlt, ↓reduceIte] <;> omega

/-- Monotonicity of `kerNullity S` in the exponent `r`. -/
theorem kerNullity_mono (S : JordanSegment) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    kerNullity S r₁ ≤ kerNullity S r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc]; have := kerNullity_succ_eq_add S (r₁ + d); omega

/-- Guarded natural-number first-difference identity for `kerNullity`. -/
theorem kerNullity_sub_eq_tailCount (S : JordanSegment) (r : ℕ)
    (_hle : kerNullity S r ≤ kerNullity S (r + 1)) :
    kerNullity S (r + 1) - kerNullity S r = tailCount S r := by
  have := kerNullity_succ_eq_add S r; omega

/-- Once `nilpIndex S ≤ r`, no segment exceeds `r`, so `tailCount S r = 0`. -/
theorem tailCount_eq_zero_of_le {S : JordanSegment} {r : ℕ} (hr : nilpIndex S ≤ r) :
    tailCount S r = 0 := by
  simp only [tailCount, List.countP_eq_zero, decide_eq_true_eq]
  intro b hb; have := mem_le_nilpIndex hb; omega

/-- Stabilization of `kerNullity`: for `nilpIndex S ≤ r`, `kerNullity S r = S.segLens.sum`. -/
theorem kerNullity_eq_sum_of_le {S : JordanSegment} {r : ℕ} (hr : nilpIndex S ≤ r) :
    kerNullity S r = S.segLens.sum := by
  simp [kerNullity, List.map_congr_left fun b hb ↦
    Nat.min_eq_right (le_trans (mem_le_nilpIndex hb) hr)]

private theorem kerNullity_le_sum (S : JordanSegment) (r : ℕ) :
    kerNullity S r ≤ S.segLens.sum := by
  rcases S with ⟨n, l⟩; induction l with
  | nil => simp [kerNullity]
  | cons b bs ih =>
    rw [kerNullity_cons, List.sum_cons]; have : kerNullity ⟨n, bs⟩ r ≤ bs.sum := ih; omega

/-- For an admissible `JordanSegment` and `S.rankN ≤ r`, `kerNullity S r = S.rankN`. -/
theorem kerNullity_eq_rankN_of_le {S : JordanSegment} (hS : IsJordanSegment S)
    {r : ℕ} (hr : S.rankN ≤ r) : kerNullity S r = S.rankN := by
  rw [kerNullity_eq_sum_of_le (le_trans (nilpIndex_bounds_of_jordan hS).2.2 hr), hS.2.1]

/-- Exact step decomposition `tailCount S (r - 1) = tailCount S r + segMult S r` for `1 ≤ r`. -/
theorem tailCount_pred_eq_add_segMult (S : JordanSegment) {r : ℕ} (hr : 1 ≤ r) :
    tailCount S (r - 1) = tailCount S r + segMult S r := by
  rcases S with ⟨n, l⟩; induction l with
  | nil => rfl
  | cons b bs ih =>
    have ih' : tailCount ⟨n, bs⟩ (r - 1) = tailCount ⟨n, bs⟩ r + segMult ⟨n, bs⟩ r := ih
    rw [tailCount_cons, tailCount_cons]
    simp only [segMult_eq_count, List.count_cons, beq_iff_eq] at ih' ⊢
    by_cases hlt : r < b
    · simp only [show r - 1 < b by omega, hlt, show b ≠ r by omega, ↓reduceIte]; omega
    · by_cases heq : b = r
      · subst heq; simp only [show b - 1 < b by omega, Nat.lt_irrefl b, ↓reduceIte]; omega
      · simp only [show ¬ (r - 1 < b) by omega, hlt, heq, ↓reduceIte]; omega

/-- Concavity of `kerNullity` (antitonicity of kernel jumps `tailCount`). -/
theorem tailCount_antitone (S : JordanSegment) (r : ℕ) : tailCount S (r + 1) ≤ tailCount S r := by
  have h := tailCount_pred_eq_add_segMult S (r := r + 1) (Nat.succ_pos r)
  rw [Nat.add_sub_cancel r 1] at h; omega

/-- Second-difference recovery of Zelevinsky-Bernstein segment multiplicity over `ℤ` (`1 ≤ r`). -/
theorem segMult_eq_second_diff_int (S : JordanSegment) {r : ℕ} (hr : 1 ≤ r) :
    (segMult S r : ℤ) =
      2 * (kerNullity S r : ℤ) - (kerNullity S (r - 1) : ℤ) - (kerNullity S (r + 1) : ℤ) := by
  have h1 := kerNullity_succ_eq_add S (r - 1); rw [show (r - 1) + 1 = r by omega] at h1
  have h2 := kerNullity_succ_eq_add S r; have h3 := tailCount_pred_eq_add_segMult S hr; omega

/-- Guarded natural-number second-difference recovery of `segMult S r` for `1 ≤ r`. -/
theorem segMult_eq_second_diff_nat (S : JordanSegment) {r : ℕ} (hr : 1 ≤ r)
    (h1 : kerNullity S (r - 1) ≤ kerNullity S r) (h2 : kerNullity S r ≤ kerNullity S (r + 1))
    (h3 : kerNullity S (r + 1) - kerNullity S r ≤ kerNullity S r - kerNullity S (r - 1)) :
    (kerNullity S r - kerNullity S (r - 1)) - (kerNullity S (r + 1) - kerNullity S r) =
      segMult S r := by
  have hz := segMult_eq_second_diff_int S hr
  have hc3 : (((kerNullity S r - kerNullity S (r - 1)) -
      (kerNullity S (r + 1) - kerNullity S r) : ℕ) : ℤ) = (segMult S r : ℤ) := by
    rw [Nat.cast_sub h3, Nat.cast_sub h1, Nat.cast_sub h2]; omega
  exact Int.ofNat.inj hc3

/-- Complete reconstruction of the Jordan partition up to permutation from `kerNullity`. -/
theorem perm_of_kerNullity_eq {S₁ S₂ : JordanSegment}
    (h₁ : IsJordanSegment S₁) (h₂ : IsJordanSegment S₂)
    (heq : ∀ r : ℕ, kerNullity S₁ r = kerNullity S₂ r) :
    S₁.rankN = S₂.rankN ∧ S₁.segLens.Perm S₂.segLens := by
  refine ⟨(kerNullity_eq_rankN_of_le h₁ (le_max_left _ S₂.rankN)).symm.trans
      ((heq _).trans (kerNullity_eq_rankN_of_le h₂ (le_max_right S₁.rankN _))),
    List.perm_iff_count.mpr fun r ↦ ?_⟩
  cases r with
  | zero =>
    exact (List.count_eq_zero.mpr fun hm ↦ absurd (h₁.2.2 0 hm) (by decide)).trans
      (List.count_eq_zero.mpr fun hm ↦ absurd (h₂.2.2 0 hm) (by decide)).symm
  | succ m =>
    have hd1 := segMult_eq_second_diff_int S₁ (Nat.succ_pos m)
    have hd2 := segMult_eq_second_diff_int S₂ (Nat.succ_pos m)
    rw [Nat.add_sub_cancel m 1, heq (m + 1), heq m, heq (m + 2)] at hd1
    rw [Nat.add_sub_cancel m 1] at hd2; exact Int.ofNat.inj (hd1.trans hd2.symm)

/-- Operator-level unramified equivalence: `N = 0 ↔ nilpIndex S = 1` under `MatchesJordanSeg`. -/
theorem nilp_eq_zero_iff_index_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {S : JordanSegment} {N : V →ₗ[K] V}
    (hm : MatchesJordanSeg S N) : N = 0 ↔ nilpIndex S = 1 := by
  have hker1 : finrank K (LinearMap.ker N) = kerNullity S 1 := by
    have h1 := hm.2.2.2 1; rwa [pow_one] at h1
  constructor
  · intro hN0; rw [hN0, LinearMap.ker_zero, finrank_top, hm.2.1] at hker1
    have hstep : kerNullity S 2 = kerNullity S 1 + tailCount S 1 := kerNullity_succ_eq_add S 1
    have hle2 : kerNullity S 2 ≤ S.rankN := hm.1.2.1 ▸ kerNullity_le_sum S 2
    have htc0 : tailCount S 1 = 0 := by omega
    simp only [tailCount, List.countP_eq_zero, decide_eq_true_eq] at htc0
    exact (nilpIndex_eq_one_iff hm.1).mpr fun b hb ↦ by
      have := hm.1.2.2 b hb; have := htc0 b hb; omega
  · intro hidx1
    have htop := Submodule.eq_top_of_finrank_eq
      (by rw [hker1, kerNullity_eq_sum_of_le (le_of_eq hidx1), hm.1.2.1, hm.2.1])
    ext v; exact LinearMap.mem_ker.mp (htop.symm ▸ trivial)

/-! ### 4. Explicit Non-Scalar Ground Producers and Sharpness Counterexamples -/

private theorem vec2_ext {v w : Fin 2 → ℚ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> assumption
private theorem vec3_ext {v w : Fin 3 → ℚ} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) :
    v = w := by ext i; fin_cases i <;> assumption
private theorem hom2_ext {f g : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)}
    (h0 : ∀ v, f v 0 = g v 0) (h1 : ∀ v, f v 1 = g v 1) : f = g :=
  LinearMap.ext fun v ↦ vec2_ext (h0 v) (h1 v)
private theorem hom3_ext {f g : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)}
    (h0 : ∀ v, f v 0 = g v 0) (h1 : ∀ v, f v 1 = g v 1) (h2 : ∀ v, f v 2 = g v 2) : f = g :=
  LinearMap.ext fun v ↦ vec3_ext (h0 v) (h1 v) (h2 v)
private theorem pow2_eq_zero_of_apply {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f : V →ₗ[ℚ] V} (h : ∀ v, f (f v) = 0) : f ^ 2 = 0 :=
  LinearMap.ext fun v ↦ by rw [sq, mul_apply_eq_comp]; exact h v
private theorem pow3_eq_zero_of_apply {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f : V →ₗ[ℚ] V} (h : ∀ v, f (f (f v)) = 0) : f ^ 3 = 0 :=
  LinearMap.ext fun v ↦ by
    change (f ^ (2 + 1)) v = 0; rw [pow_succ', mul_apply_eq_comp, sq, mul_apply_eq_comp]; exact h v

private def lin2 (a b c d : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v i := if i = 0 then a * v 0 + b * v 1 else c * v 0 + d * v 1
  map_add' _ _ := vec2_ext (by simp; ring) (by simp; ring)
  map_smul' _ _ := vec2_ext (by simp; ring) (by simp; ring)
private theorem lin2_apply (a b c d : ℚ) (v : Fin 2 → ℚ) (i : Fin 2) :
    lin2 a b c d v i = if i = 0 then a * v 0 + b * v 1 else c * v 0 + d * v 1 := rfl
private def lin3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℚ) :
    (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := if i = 0 then a00 * v 0 + a01 * v 1 + a02 * v 2
    else if i = 1 then a10 * v 0 + a11 * v 1 + a12 * v 2 else a20 * v 0 + a21 * v 1 + a22 * v 2
  map_add' _ _ := vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)
  map_smul' _ _ := vec3_ext (by simp; ring) (by simp; ring) (by simp; ring)
private theorem lin3_apply (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℚ) (v : Fin 3 → ℚ)
    (i : Fin 3) : lin3 a00 a01 a02 a10 a11 a12 a20 a21 a22 v i =
      if i = 0 then a00 * v 0 + a01 * v 1 + a02 * v 2
      else if i = 1 then a10 * v 0 + a11 * v 1 + a12 * v 2 else a20 * v 0 + a21 * v 1 + a22 * v 2 :=
  rfl
private theorem e10_ne_zero : (![1, 0] : Fin 2 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
private theorem e01_ne_zero : (![0, 1] : Fin 2 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
private theorem e100_ne_zero : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
private theorem e001_ne_zero : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by simpa using congrFun h 2
private theorem finrank_ker_one_eq_zero (d : ℕ) :
    finrank ℚ (LinearMap.ker (1 : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ))) = 0 := by
  rw [Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]
private theorem finrank_ker_one_of_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] V) {u : V} (hu : u ≠ 0) (hk : ∀ v, f v = 0 ↔ ∃ c : ℚ, c • u = v) :
    finrank ℚ (LinearMap.ker f) = 1 := by
  have hker : LinearMap.ker f = Submodule.span ℚ {u} := by
    ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; exact hk v
  rw [hker, finrank_span_singleton hu]
private theorem finrank_ker_two_of_range_singleton (f : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
    {w : Fin 3 → ℚ} (hw : w ≠ 0)
    (hr1 : ∀ u, ∃ c : ℚ, c • w = f u) (hr2 : ∀ c : ℚ, ∃ u, f u = c • w) :
    finrank ℚ (LinearMap.ker f) = 2 := by
  have hran : LinearMap.range f = Submodule.span ℚ {w} := by
    ext v; rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ hr1 u, fun ⟨c, hc⟩ ↦ hc ▸ hr2 c⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hran, finrank_span_singleton hw, Module.finrank_fin_fun] at hrn; omega
private theorem span_map_mem {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] V) {u w : V} {s : ℚ} (hfu : f u = s • w)
    {v : V} (hv : v ∈ Submodule.span ℚ {u}) : f v ∈ Submodule.span ℚ {w} := by
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨c * s, by rw [map_smul, hfu, smul_smul]⟩
private theorem bijOn_span_singleton {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] V) {u w : V} (hw : w ≠ 0) (hfu : f u = w) :
    Set.BijOn f (Submodule.span ℚ {u} : Set V) (Submodule.span ℚ {w} : Set V) := by
  refine ⟨fun _ hv ↦ span_map_mem f (s := 1) (by rw [one_smul, hfu]) hv, fun x hx y hy hxy ↦ ?_,
    fun y hy ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨cx, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨cy, rfl⟩
    rw [map_smul, map_smul, hfu] at hxy
    rcases smul_eq_zero.mp (by rw [sub_smul, hxy, sub_self] : (cx - cy) • w = 0) with hc | hw0
    · rw [sub_eq_zero.mp hc]
    · exact False.elim (hw hw0)
  · rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    exact ⟨c • u, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, by rw [map_smul, hfu]⟩
private theorem hasEigenvalue_piece_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (G : MonodromyGrading ℚ V) {k : ℤ} {u : V} {s α : ℚ} (hu : u ≠ 0)
    (hp : G.piece k = Submodule.span ℚ {u}) (hfu : G.frobGrade u = s • u)
    (hf : ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k)
    (heig : Module.End.HasEigenvalue (frobPieceEndo G k hf) α) : α = s := by
  rcases (hasEigenvalue_frobPiece_iff G k hf α).mp heig with ⟨v, hv, hv0, hfv⟩
  rw [hp] at hv; rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun hc ↦ hv0 (by simp [hc])
  rw [map_smul, hfu, smul_smul, smul_smul] at hfv
  have hsub : (c * (s - α)) • u = 0 := by rw [mul_sub, sub_smul, hfv, mul_comm c α, sub_self]
  rcases smul_eq_zero.mp hsub with hm | hu0
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hc0)).symm
  · exact False.elim (hu hu0)
private theorem isInternal_single_top {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] :
    DirectSum.IsInternal (fun k : ℤ ↦ if k = 0 then (⊤ : Submodule K V) else ⊥) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (eq_top_iff.mpr (le_iSup_of_le 0 (by simp)))
  rw [iSupIndep_def]; intro k; rw [Submodule.disjoint_def]; intro x hxk hxs
  by_cases hk0 : k = 0
  · subst hk0
    have hle : (⨆ j : ℤ, ⨆ (_ : j ≠ 0), (if j = 0 then (⊤ : Submodule K V) else ⊥)) ≤ ⊥ :=
      iSup_le fun j ↦ iSup_le fun hj ↦ by simp [hj]
    rw [← Submodule.mem_bot (R := K) (M := V)]; exact hle hxs
  · simp only [hk0, ↓reduceIte, Submodule.mem_bot] at hxk; exact hxk
private theorem fin_basis_shift_and_pure {d : ℕ} (G : MonodromyGrading ℚ (Fin d → ℚ))
    {z : ℤ} {w : Fin d → ℤ} {u : Fin d → (Fin d → ℚ)} {s : Fin d → ℚ}
    (hq : 2 ≤ G.resCard) (hp_eq : ∀ i, G.piece (w i) = Submodule.span ℚ {u i})
    (hp_bot : ∀ k, (∀ i, k ≠ w i) → G.piece k = ⊥)
    (hspan : ∀ v : Fin d → ℚ, ∃ c : Fin d → ℚ, ∑ i, c i • u i = v)
    (hindep : ∀ c : Fin d → ℚ, ∑ i, c i • u i = 0 → ∀ i, c i = 0)
    (hw : ∀ i, |w i| ≤ (G.maxWeight : ℤ)) (hu : ∀ i, u i ≠ 0)
    (hf : ∀ i, G.frobGrade (u i) = s i • u i) (hn : ∀ i, G.nilpStep (u i) ∈ G.piece (w i - 2))
    (hcomm : G.nilpStep.comp G.frobGrade = (G.resCard : ℚ) • (G.frobGrade.comp G.nilpStep))
    (hm : ∀ i, ‖Rat.castHom ℂ (s i)‖ = (G.resCard : ℝ) ^ (((z + w i : ℤ) : ℝ) / 2)) :
    IsGradedShift G ∧ IsWeightPure (Rat.castHom ℂ) z G := by
  have hind := (Fintype.linearIndependent_iff.mpr hindep).iSupIndep_span_singleton
  have hint : DirectSum.IsInternal G.piece := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]; intro k; by_cases hk : ∃ i, k = w i
      · rcases hk with ⟨i, rfl⟩; rw [hp_eq i]
        refine (iSupIndep_def.mp hind i).mono_right (iSup_le fun j ↦ iSup_le fun hj ↦ ?_)
        by_cases hj' : ∃ i', j = w i'
        · rcases hj' with ⟨i', rfl⟩
          exact (hp_eq i').symm ▸ le_iSup₂ (f := fun j (_ : j ≠ i) ↦ Submodule.span ℚ {u j})
            i' (fun h ↦ hj (congrArg w h))
        · push Not at hj'; rw [hp_bot j hj']; exact bot_le
      · push Not at hk; rw [hp_bot k hk]; exact disjoint_bot_left
    · refine eq_top_iff.mpr fun v _ ↦ ?_; rcases hspan v with ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem (w i)
        (hp_eq i ▸ Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_singleton _)))
  have hfrob : ∀ k : ℤ, ∀ v ∈ G.piece k, G.frobGrade v ∈ G.piece k := fun k v hv ↦ by
    by_cases hk : ∃ i, k = w i
    · rcases hk with ⟨i, rfl⟩; rw [hp_eq i] at hv ⊢; exact span_map_mem G.frobGrade (hf i) hv
    · push Not at hk; rw [hp_bot k hk, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
  refine ⟨⟨hint, fun k hk ↦ hp_bot k fun i h ↦ not_lt_of_ge (hw i) (h ▸ hk), hfrob,
    fun k v hv ↦ ?_, hcomm⟩, ⟨hq, hfrob, fun k α hf_k heig ↦ ?_⟩⟩
  · by_cases hk : ∃ i, k = w i
    · rcases hk with ⟨i, rfl⟩; rw [hp_eq i] at hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      exact map_smul G.nilpStep c (u i) ▸ Submodule.smul_mem _ c (hn i)
    · push Not at hk; rw [hp_bot k hk, Submodule.mem_bot] at hv; rw [hv, map_zero]
      exact Submodule.zero_mem _
  · by_cases hk : ∃ i, k = w i
    · rcases hk with ⟨i, rfl⟩; rw [hasEigenvalue_piece_eq G (hu i) (hp_eq i) (hf i) hf_k heig]
      exact hm i
    · push Not at hk; rcases (hasEigenvalue_frobPiece_iff G k hf_k α).mp heig with ⟨v, hv, hv0, _⟩
      rw [hp_bot k hk, Submodule.mem_bot] at hv; exact False.elim (hv0 hv)
private theorem isUnramShiftAndLefschetz {V : Type*} [AddCommGroup V] [Module ℚ V]
    {n : ℕ} (hn1 : 1 ≤ n) (G : MonodromyGrading ℚ V) (hm : G.maxWeight = 0)
    (hp0 : ∀ k : ℤ, G.piece k = if k = 0 then ⊤ else ⊥) (hnil : G.nilpStep = 0) :
    IsGradedShift G ∧ IsHardLefschetz n G :=
  ⟨⟨(funext hp0 : G.piece = fun k ↦ if k = 0 then ⊤ else ⊥) ▸ isInternal_single_top,
    fun k hk ↦ by simp [hp0, show k ≠ 0 from fun h0 ↦ by simp [hm, h0] at hk],
    fun k v hv ↦ by by_cases hk0 : k = 0 <;> simp_all [Submodule.mem_bot],
    fun _ _ _ ↦ by rw [hnil, LinearMap.zero_apply]; exact Submodule.zero_mem _,
    by simp [hnil]⟩, ⟨hn1, by omega, fun _ _ _ ↦ by omega⟩⟩

/-- Ground producer 1 for `MonodromyPair`: sheared rank-2 Steinberg monodromy at `q_w = 5`. -/
def steinPairTwo : MonodromyPair ℚ (Fin 2 → ℚ) where
  resCard := 5; frobEndo := lin2 25 (-20) 0 5; nilpEndo := lin2 0 1 0 0
/-- Ground producer 2 for `MonodromyPair`: sheared rank-3 hook `(2, 1)` monodromy at `q_w = 7`. -/
def mixedPairThree : MonodromyPair ℚ (Fin 3 → ℚ) where
  resCard := 7; frobEndo := lin3 49 (-42) 42 0 7 0 0 0 7; nilpEndo := lin3 0 1 (-1) 0 0 0 0 0 0

/-- Closed ground theorem 1 for `MonodromyPair`: `steinPairTwo` satisfies `IsTamePlace 3` and
`IsWeilPair 2` with `nilpEndo ≠ 0` and non-scalar action `frobEndo ![0, 1] = ![-20, 5]`. -/
theorem steinPairTwo_weil :
    IsTamePlace 3 steinPairTwo ∧ IsWeilPair 2 steinPairTwo ∧
      steinPairTwo.nilpEndo ≠ 0 ∧ (steinPairTwo.frobEndo ![0, 1] = ![-20, 5]) := by
  let inv := lin2 (1 / 25) (4 / 25) 0 (1 / 5)
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, ⟨⟨steinPairTwo.frobEndo, inv,
      by refine hom2_ext ?_ ?_ <;> intro v <;> simp [steinPairTwo, inv, lin2_apply]; ring,
      by refine hom2_ext ?_ ?_ <;> intro v <;> simp [steinPairTwo, inv, lin2_apply]; ring⟩,
      rfl⟩,
    by refine hom2_ext ?_ ?_ <;> intro v <;> simp [steinPairTwo, lin2_apply]; ring,
    pow2_eq_zero_of_apply fun v ↦ by refine vec2_ext ?_ ?_ <;> simp [steinPairTwo, lin2_apply]⟩,
    fun h0 ↦ by
      simpa [steinPairTwo, lin2_apply] using congrFun (LinearMap.congr_fun h0 ![0, 1]) 0,
    by refine vec2_ext ?_ ?_ <;> simp [steinPairTwo, lin2_apply]⟩

/-- Closed ground theorem 2 for `MonodromyPair`: `mixedPairThree` satisfies `IsTamePlace 5` and
`IsWeilPair 3` with `nilpEndo ≠ 0` and `nilpEndo ^ 2 = 0` at `q_w = 7`. -/
theorem mixedPairThree_weil :
    IsTamePlace 5 mixedPairThree ∧ IsWeilPair 3 mixedPairThree ∧
      mixedPairThree.nilpEndo ≠ 0 ∧ (mixedPairThree.nilpEndo ^ 2 = 0) := by
  let inv := lin3 (1 / 49) (6 / 49) (-6 / 49) 0 (1 / 7) 0 0 0 (1 / 7)
  have hnil2 : mixedPairThree.nilpEndo ^ 2 = 0 := pow2_eq_zero_of_apply fun v ↦ by
    refine vec3_ext ?_ ?_ ?_ <;> simp [mixedPairThree, lin3_apply]
  have hnil3 : mixedPairThree.nilpEndo ^ 3 = 0 := by
    change mixedPairThree.nilpEndo ^ (2 + 1) = 0; rw [pow_succ, hnil2, zero_mul]
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, ⟨⟨mixedPairThree.frobEndo, inv,
      by refine hom3_ext ?_ ?_ ?_ <;> intro v <;> simp [mixedPairThree, inv, lin3_apply]; ring,
      by refine hom3_ext ?_ ?_ ?_ <;> intro v <;> simp [mixedPairThree, inv, lin3_apply]; ring⟩,
      rfl⟩,
    by refine hom3_ext ?_ ?_ ?_ <;> intro v <;> simp [mixedPairThree, lin3_apply]; ring,
    hnil3⟩, fun h0 ↦ by
      simpa [mixedPairThree, lin3_apply] using congrFun (LinearMap.congr_fun h0 ![0, 1, 0]) 0,
    hnil2⟩

/-- Ground producer 1 for `JordanSegment`: unramified principal-series partition `(1, 1, 1)`. -/
def segUnramThree : JordanSegment := ⟨3, [1, 1, 1]⟩
/-- Ground producer 2 for `JordanSegment`: mixed hook partition `(2, 1)` of rank `3`. -/
def segHookThree : JordanSegment := ⟨3, [2, 1]⟩
/-- Ground producer 3 for `JordanSegment`: regular Steinberg partition `(3)` of rank `3`. -/
def segSteinThree : JordanSegment := ⟨3, [3]⟩
/-- Ground producer 4 for `JordanSegment`: Steinberg partition `(2)` of rank `2`. -/
def segSteinTwo : JordanSegment := ⟨2, [2]⟩

/-- Closed ground theorem for `IsJordanSegment` and `IsSteinbergSeg` across the four producers. -/
theorem jordanSegment_producers :
    IsJordanSegment segUnramThree ∧ IsJordanSegment segHookThree ∧
      IsSteinbergSeg segSteinThree ∧ IsSteinbergSeg segSteinTwo :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩, rfl⟩, ⟨⟨by decide, by decide, by decide⟩, rfl⟩⟩

/-- Closed ground theorem matching `segSteinTwo` to `steinPairTwo.nilpEndo` over `ℚ^2`. -/
theorem matches_steinPairTwo :
    IsSteinbergSeg segSteinTwo ∧ MatchesJordanSeg segSteinTwo steinPairTwo.nilpEndo ∧
      nilpIndex segSteinTwo = 2 := by
  have hst := jordanSegment_producers.2.2.2
  refine ⟨hst, ⟨hst.1, Module.finrank_fin_fun ℚ, steinPairTwo_weil.2.1.2.2.2, fun r ↦ ?_⟩, rfl⟩
  match r with
  | 0 => rw [pow_zero, kerNullity_zero, finrank_ker_one_eq_zero]
  | 1 =>
    rw [pow_one, finrank_ker_one_of_span steinPairTwo.nilpEndo e10_ne_zero]
    · rfl
    · intro v; refine ⟨fun hv ↦ ⟨v 0, vec2_ext (by simp)
          (by simpa [steinPairTwo, lin2_apply] using (congrFun hv 0).symm)⟩,
        fun ⟨c, hc⟩ ↦ hc ▸ by refine vec2_ext ?_ ?_ <;> simp [steinPairTwo, lin2_apply]⟩
  | r + 2 =>
    rw [nilp_pow_eq_zero_of_le steinPairTwo_weil.2.1 (m := r + 2) (by omega), LinearMap.ker_zero,
      finrank_top, Module.finrank_fin_fun, kerNullity_eq_rankN_of_le hst.1 (Nat.le_add_left 2 r)]
    rfl

/-- Closed ground theorem matching `segHookThree` to `mixedPairThree.nilpEndo` over `ℚ^3`. -/
theorem matches_mixedPairThree :
    IsJordanSegment segHookThree ∧ MatchesJordanSeg segHookThree mixedPairThree.nilpEndo ∧
      nilpIndex segHookThree = 2 := by
  have hj := jordanSegment_producers.2.1
  refine ⟨hj, ⟨hj, Module.finrank_fin_fun ℚ, mixedPairThree_weil.2.1.2.2.2, fun r ↦ ?_⟩, rfl⟩
  match r with
  | 0 => rw [pow_zero, kerNullity_zero, finrank_ker_one_eq_zero]
  | 1 =>
    rw [pow_one]
    refine finrank_ker_two_of_range_singleton mixedPairThree.nilpEndo e100_ne_zero
      (fun u ↦ ⟨u 1 - u 2, by refine vec3_ext ?_ ?_ ?_ <;> simp [mixedPairThree, lin3_apply]; ring⟩)
      (fun c ↦ ⟨![0, c, 0], by refine vec3_ext ?_ ?_ ?_ <;> simp [mixedPairThree, lin3_apply]⟩)
  | r + 2 =>
    rw [show mixedPairThree.nilpEndo ^ (r + 2) = 0 by
        rw [Nat.add_comm r 2, pow_add, mixedPairThree_weil.2.2.2, zero_mul],
      LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun,
      kerNullity_eq_sum_of_le (Nat.le_add_left 2 r)]; rfl

/-- Ground producer 1 for `MonodromyGrading`: unramified `(1, 1, 1)` weight-`2` grading at
`q_w = 7`. -/
def unramGradeThree : MonodromyGrading ℚ (Fin 3 → ℚ) where
  maxWeight := 0; resCard := 7; piece := fun k ↦ if k = 0 then ⊤ else ⊥
  frobGrade := lin3 7 0 1 0 (-7) 0 0 0 7; nilpStep := 0
/-- Ground producer 2 for `MonodromyGrading`: non-diagonal hook `(2, 1)` grading at `q_w = 4` and
weight center `w = 2`, with geometric Frobenius eigenvalues `8, 4, 2` on weights `1, 0, -1`. -/
def hookGradeThree : MonodromyGrading ℚ (Fin 3 → ℚ) where
  maxWeight := 1; resCard := 4
  piece := fun k ↦ if k = 1 then Submodule.span ℚ {(![1, 1, 0] : Fin 3 → ℚ)}
    else if k = 0 then Submodule.span ℚ {(![0, 1, 1] : Fin 3 → ℚ)}
    else if k = -1 then Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ)} else ⊥
  frobGrade := lin3 2 6 (-6) 0 8 (-4) 0 0 4; nilpStep := mixedPairThree.nilpEndo
/-- Ground producer 3 for `MonodromyGrading`: regular Steinberg `(3)` grading in `-2, 0, 2` at
`q_w = 7` and weight center `w = 2`, with geometric Frobenius eigenvalues `49, 7, 1`. -/
def steinGradeThree : MonodromyGrading ℚ (Fin 3 → ℚ) where
  maxWeight := 2; resCard := 7
  piece := fun k ↦ if k = 2 then Submodule.span ℚ {(![0, 0, 1] : Fin 3 → ℚ)}
    else if k = 0 then Submodule.span ℚ {(![0, 1, 0] : Fin 3 → ℚ)}
    else if k = -2 then Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ)} else ⊥
  frobGrade := lin3 1 0 0 0 7 0 0 0 49; nilpStep := lin3 0 1 0 0 0 1 0 0 0

/-- Closed ground theorem 1 for `MonodromyGrading`: `unramGradeThree` is pure of type `(1,1,1)`
at weight `w = 2`. -/
theorem unramGradeThree_pure :
    IsGradedShift unramGradeThree ∧ IsHardLefschetz 3 unramGradeThree ∧
      IsWeightPure (Rat.castHom ℂ) 2 unramGradeThree ∧
      IsPureMonodromy 3 (Rat.castHom ℂ) 2 unramGradeThree ∧
      MatchesJordanSeg segUnramThree unramGradeThree.nilpStep := by
  obtain ⟨hs, hl⟩ := isUnramShiftAndLefschetz (n := 3) (by decide) unramGradeThree rfl
    (fun _ ↦ rfl) rfl
  have hc : IsWeightPure (Rat.castHom ℂ) 2 unramGradeThree := by
    refine ⟨by decide, hs.2.2.1, fun k α hf heig ↦ ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      rcases (hasEigenvalue_frobPiece_iff unramGradeThree 0 hf α).mp heig with ⟨v, _, hv0, hfv⟩
      have h0 := congrFun hfv 0; have h1 := congrFun hfv 1; have h2 := congrFun hfv 2
      simp only [unramGradeThree, lin3_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
      norm_num at h0 h1 h2
      have hα : α = 7 ∨ α = -7 := by
        by_cases hv2 : v 2 = 0
        · by_cases hv1 : v 1 = 0
          · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0 - hv2 :
              (7 - α) * v 0 = 0)).resolve_right fun hz ↦ hv0 (vec3_ext hz hv1 hv2))).symm
          · exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp
              (by linear_combination h1 : (-7 - α) * v 1 = 0)).resolve_right hv1)).symm
        · exact Or.inl ((h2.resolve_right hv2).symm)
      rcases hα with rfl | rfl <;> norm_num [unramGradeThree]
    · rcases (hasEigenvalue_frobPiece_iff unramGradeThree k hf α).mp heig with ⟨v, hv, hv0, _⟩
      rw [show unramGradeThree.piece k = ⊥ from by simp [unramGradeThree, hk0],
        Submodule.mem_bot] at hv; exact False.elim (hv0 hv)
  refine ⟨hs, hl, hc, ⟨hs, hl, hc⟩, ⟨jordanSegment_producers.1, Module.finrank_fin_fun ℚ,
    zero_pow (by decide), fun r ↦ ?_⟩⟩
  cases r with
  | zero => rw [pow_zero, kerNullity_zero, finrank_ker_one_eq_zero]
  | succ r =>
    change finrank ℚ (LinearMap.ker ((0 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) ^ (r + 1))) =
      kerNullity segUnramThree (r + 1)
    rw [zero_pow (by omega), LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun,
      kerNullity_eq_sum_of_le (Nat.le_add_left 1 r)]; rfl

/-- Closed ground theorem 2 for `MonodromyGrading`: `hookGradeThree` is pure of type `(2, 1)` at
`q_w = 4` and weight `w = 2`. -/
theorem hookGradeThree_pure :
    IsGradedShift hookGradeThree ∧ IsHardLefschetz 3 hookGradeThree ∧
      IsWeightPure (Rat.castHom ℂ) 2 hookGradeThree ∧
      IsPureMonodromy 3 (Rat.castHom ℂ) 2 hookGradeThree ∧
      MatchesJordanSeg segHookThree hookGradeThree.nilpStep := by
  let w : Fin 3 → ℤ := ![1, 0, -1]
  let u : Fin 3 → (Fin 3 → ℚ) := ![ ![1, 1, 0], ![0, 1, 1], ![1, 0, 0] ]
  let s : Fin 3 → ℚ := ![8, 4, 2]
  have hp_eq : ∀ i, hookGradeThree.piece (w i) = Submodule.span ℚ {u i} := fun i ↦ by
    fin_cases i <;> simp [hookGradeThree, w, u]
  have hp_bot : ∀ k, (∀ i, k ≠ w i) → hookGradeThree.piece k = ⊥ := fun k hk ↦ by
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp [w] at h0 h1 h2; simp [hookGradeThree, h0, h1, h2]
  have hn1 : hookGradeThree.nilpStep (u 0) = u 2 := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [hookGradeThree, mixedPairThree, u, lin3_apply]
  have hn2 : hookGradeThree.nilpStep (u 1) = 0 := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [hookGradeThree, mixedPairThree, u, lin3_apply]
  have hn3 : hookGradeThree.nilpStep (u 2) = 0 := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [hookGradeThree, mixedPairThree, u, lin3_apply]
  have h8 : ‖Rat.castHom ℂ (8 : ℚ)‖ = (4 : ℝ) ^ (((2 + (1 : ℤ) : ℤ) : ℝ) / 2) := by
    have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    simpa [hookGradeThree] using h4.symm
  obtain ⟨hs, hc⟩ := fin_basis_shift_and_pure hookGradeThree (z := 2) (s := s) (by decide)
    hp_eq hp_bot
    (fun v ↦ ⟨![v 1 - v 2, v 2, v 0 - v 1 + v 2],
      by refine vec3_ext ?_ ?_ ?_ <;> simp [u, Fin.sum_univ_three]⟩)
    (fun c hc i ↦ by
      have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
      simp [u, Fin.sum_univ_three] at h0 h1 h2; fin_cases i <;> simp <;> linarith)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i
                · exact fun h ↦ by simpa [u] using congrFun h 0
                · exact fun h ↦ by simpa [u] using congrFun h 1
                · exact e100_ne_zero)
    (fun i ↦ by fin_cases i <;> refine vec3_ext ?_ ?_ ?_ <;>
      simp [hookGradeThree, u, s, lin3_apply] <;> norm_num)
    (fun i ↦ by fin_cases i
                · simpa [w, hp_eq 2] using hn1.symm ▸ Submodule.subset_span (Set.mem_singleton _)
                · exact hn2.symm ▸ Submodule.zero_mem _
                · exact hn3.symm ▸ Submodule.zero_mem _)
    (by refine hom3_ext ?_ ?_ ?_ <;> intro v <;> simp [hookGradeThree, mixedPairThree, lin3_apply]
        ring)
    (fun i ↦ by
      fin_cases i <;> [exact h8; norm_num [hookGradeThree, w, s]; norm_num [hookGradeThree, w, s]])
  have hl : IsHardLefschetz 3 hookGradeThree := ⟨by decide, by decide, fun k hk1 hkm ↦ by
    obtain rfl : k = 1 := le_antisymm hkm hk1
    rw [pow_one]; exact bijOn_span_singleton hookGradeThree.nilpStep e100_ne_zero hn1⟩
  exact ⟨hs, hl, hc, ⟨hs, hl, hc⟩, matches_mixedPairThree.2.1⟩

/-- Closed ground theorem 3 for `MonodromyGrading`: `steinGradeThree` is pure of type `(3)` at
`q_w = 7` and weight `w = 2`. -/
theorem steinGradeThree_pure :
    IsGradedShift steinGradeThree ∧ IsHardLefschetz 3 steinGradeThree ∧
      IsWeightPure (Rat.castHom ℂ) 2 steinGradeThree ∧
      IsPureMonodromy 3 (Rat.castHom ℂ) 2 steinGradeThree ∧
      MatchesJordanSeg segSteinThree steinGradeThree.nilpStep := by
  let w : Fin 3 → ℤ := ![2, 0, -2]
  let u : Fin 3 → (Fin 3 → ℚ) := ![ ![0, 0, 1], ![0, 1, 0], ![1, 0, 0] ]
  let s : Fin 3 → ℚ := ![49, 7, 1]
  have hp_eq : ∀ i, steinGradeThree.piece (w i) = Submodule.span ℚ {u i} := fun i ↦ by
    fin_cases i <;> simp [steinGradeThree, w, u]
  have hp_bot : ∀ k, (∀ i, k ≠ w i) → steinGradeThree.piece k = ⊥ := fun k hk ↦ by
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp [w] at h0 h1 h2; simp [steinGradeThree, h0, h1, h2]
  have hn2 : steinGradeThree.nilpStep (u 0) = u 1 := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, u, lin3_apply]
  have hn0 : steinGradeThree.nilpStep (u 1) = u 2 := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, u, lin3_apply]
  have hn3 : steinGradeThree.nilpStep (u 2) = 0 := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, u, lin3_apply]
  obtain ⟨hs, hc⟩ := fin_basis_shift_and_pure steinGradeThree (z := 2) (s := s) (by decide)
    hp_eq hp_bot
    (fun v ↦ ⟨![v 2, v 1, v 0], by refine vec3_ext ?_ ?_ ?_ <;> simp [u, Fin.sum_univ_three]⟩)
    (fun c hc i ↦ by
      fin_cases i
      · simpa [u, Fin.sum_univ_three] using congrFun hc 2
      · simpa [u, Fin.sum_univ_three] using congrFun hc 1
      · simpa [u, Fin.sum_univ_three] using congrFun hc 0)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i
                · exact e001_ne_zero
                · exact fun h ↦ by simpa [u] using congrFun h 1
                · exact e100_ne_zero)
    (fun i ↦ by
      fin_cases i <;> refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, u, s, lin3_apply])
    (fun i ↦ by fin_cases i
                · simpa [w, hp_eq 1] using hn2.symm ▸ Submodule.subset_span (Set.mem_singleton _)
                · simpa [w, hp_eq 2] using hn0.symm ▸ Submodule.subset_span (Set.mem_singleton _)
                · exact hn3.symm ▸ Submodule.zero_mem _)
    (by refine hom3_ext ?_ ?_ ?_ <;> intro v <;> simp [steinGradeThree, lin3_apply]; ring)
    (fun i ↦ by fin_cases i <;> norm_num [steinGradeThree, w, s])
  have hl : IsHardLefschetz 3 steinGradeThree := ⟨by decide, by decide, fun k hk1 hkm ↦ by
    rcases (by change k ≤ 2 at hkm; omega : k = 1 ∨ k = 2) with rfl | rfl
    · refine ⟨fun v hv ↦ hs.nilpStep_mem 1 hv, fun x hx y hy _ ↦ ?_, fun y hy ↦ ?_⟩
      · suffices hx0 : x = 0 from by
          have hy0 : y = 0 := by simpa [steinGradeThree] using hy
          exact hx0.trans hy0.symm
        simpa [steinGradeThree] using hx
      · suffices hy0 : y = 0 from ⟨0, Submodule.zero_mem _, by rw [hy0, map_zero]⟩
        simpa [steinGradeThree] using hy
    · have hsq : (steinGradeThree.nilpStep ^ 2) ![0, 0, 1] = ![1, 0, 0] := by
        change steinGradeThree.nilpStep (steinGradeThree.nilpStep (u 0)) = u 2; rw [hn2, hn0]
      exact bijOn_span_singleton (steinGradeThree.nilpStep ^ 2) e100_ne_zero hsq⟩
  have hpow3 : steinGradeThree.nilpStep ^ 3 = 0 := pow3_eq_zero_of_apply fun v ↦ by
    refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, lin3_apply]
  refine ⟨hs, hl, hc, ⟨hs, hl, hc⟩, ⟨jordanSegment_producers.2.2.1.1, Module.finrank_fin_fun ℚ,
    hpow3, fun r ↦ ?_⟩⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | rfl | hr3
  · rw [pow_zero, kerNullity_zero, finrank_ker_one_eq_zero]
  · rw [pow_one, finrank_ker_one_of_span steinGradeThree.nilpStep e100_ne_zero]
    · rfl
    · intro v; refine ⟨fun hv ↦ ⟨v 0, vec3_ext (by simp)
          (by simpa [steinGradeThree, lin3_apply] using (congrFun hv 0).symm)
          (by simpa [steinGradeThree, lin3_apply] using (congrFun hv 1).symm)⟩,
        fun ⟨c, hc⟩ ↦ hc ▸ by refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, lin3_apply]⟩
  · refine finrank_ker_two_of_range_singleton (steinGradeThree.nilpStep ^ 2) e100_ne_zero
      (fun u ↦ ⟨u 2, by rw [sq, mul_apply_eq_comp]
                        refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, lin3_apply]⟩)
      (fun c ↦ ⟨![0, 0, c], by rw [sq, mul_apply_eq_comp]
                               refine vec3_ext ?_ ?_ ?_ <;> simp [steinGradeThree, lin3_apply]⟩)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr3
    rw [pow_add, hpow3, zero_mul, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun,
      kerNullity_eq_rankN_of_le jordanSegment_producers.2.2.1.1 (Nat.le_add_right 3 d)]; rfl

/-! #### Concrete Sharpness Counterexamples -/

private theorem diagTwo_isUnit {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : IsUnit (lin2 a 0 0 b) :=
  ⟨⟨lin2 a 0 0 b, lin2 a⁻¹ 0 0 b⁻¹,
    by refine hom2_ext ?_ ?_ <;> intro v <;> simp [lin2_apply] <;> field_simp [ha, hb],
    by refine hom2_ext ?_ ?_ <;> intro v <;> simp [lin2_apply] <;> field_simp [ha, hb]⟩, rfl⟩
/-- Counterexample 1 (`ℓ ∣ q_w`): Weil-Deligne pair at `q_w = 9` failing `IsTamePlace 3`. -/
def ramifiedResPair : MonodromyPair ℚ (Fin 2 → ℚ) where
  resCard := 9; frobEndo := lin2 81 0 0 9; nilpEndo := steinPairTwo.nilpEndo
/-- Sharpness theorem 1: `ramifiedResPair` satisfies `IsWeilPair 2` yet fails `IsTamePlace 3`. -/
theorem ramifiedResPair_sharp :
    IsWeilPair 2 ramifiedResPair ∧ ¬ IsTamePlace 3 ramifiedResPair :=
  ⟨⟨by decide, diagTwo_isUnit (by norm_num) (by norm_num),
      by refine hom2_ext ?_ ?_ <;> intro v <;>
        simp [ramifiedResPair, steinPairTwo, lin2_apply]; ring,
      steinPairTwo_weil.2.1.2.2.2⟩,
    fun ht ↦ absurd ht.2.2 (by decide : ¬ Nat.Coprime 3 9)⟩
/-- Counterexample 2 (`N Φ = q_w Φ N`): tame pair at `(3, 5)` with reversed commutation. -/
def reversedCommPair : MonodromyPair ℚ (Fin 2 → ℚ) where
  resCard := 5; frobEndo := lin2 5 0 0 25; nilpEndo := steinPairTwo.nilpEndo
/-- Sharpness theorem 2: `reversedCommPair` satisfies `N Φ = 5 Φ N` yet fails `IsWeilPair 2`. -/
theorem reversedCommPair_sharp :
    IsTamePlace 3 reversedCommPair ∧
      reversedCommPair.nilpEndo.comp reversedCommPair.frobEndo =
        (reversedCommPair.resCard : ℚ) •
          (reversedCommPair.frobEndo.comp reversedCommPair.nilpEndo) ∧
      reversedCommPair.nilpEndo ^ 2 = 0 ∧ ¬ IsWeilPair 2 reversedCommPair :=
  ⟨⟨by decide, by decide, by decide⟩,
    by refine hom2_ext ?_ ?_ <;> intro v <;>
      simp [reversedCommPair, steinPairTwo, lin2_apply]; ring,
    steinPairTwo_weil.2.1.2.2.2, fun hw ↦ by
      have hc := congrFun (LinearMap.congr_fun hw.2.2.1 ![0, 1]) 0
      simp [reversedCommPair, steinPairTwo, lin2_apply] at hc⟩
/-- Counterexample 3 (impure unramified weight): rank-2 unramified grading at `q_w = 5` with
eigenvalue `25` on `piece 0 = ⊤`, violating weight-`1` purity. -/
def impureUnramGrade : MonodromyGrading ℚ (Fin 2 → ℚ) where
  maxWeight := 0; resCard := 5; piece := fun k ↦ if k = 0 then ⊤ else ⊥
  frobGrade := steinPairTwo.frobEndo; nilpStep := 0
/-- Sharpness theorem 3: `impureUnramGrade` satisfies shift and Lefschetz yet fails `IsWeightPure`
at weight `1` because `25` is an eigenvalue on `piece 0`. -/
theorem impureUnramGrade_sharp :
    IsGradedShift impureUnramGrade ∧ IsHardLefschetz 2 impureUnramGrade ∧
      ¬ IsWeightPure (Rat.castHom ℂ) 1 impureUnramGrade ∧
      ‖Rat.castHom ℂ (25 : ℚ)‖ * (5 : ℝ) ^ (-((1 : ℝ) / 2)) ≠ 1 := by
  obtain ⟨hs, hl⟩ := isUnramShiftAndLefschetz (n := 2) (by decide) impureUnramGrade rfl
    (fun _ ↦ rfl) rfl
  have hf0 : ∀ v ∈ impureUnramGrade.piece 0,
      impureUnramGrade.frobGrade v ∈ impureUnramGrade.piece 0 := fun v hv ↦ hs.frobGrade_mem 0 v hv
  have heig25 : Module.End.HasEigenvalue (frobPieceEndo impureUnramGrade 0 hf0) (25 : ℚ) :=
    (hasEigenvalue_frobPiece_iff _ _ _ _).mpr ⟨![1, 0], trivial, e10_ne_zero,
      by refine vec2_ext ?_ ?_ <;> simp [impureUnramGrade, steinPairTwo, lin2_apply]⟩
  exact ⟨hs, hl, fun hc ↦ by
      have hsq := (eigen_norm_eq_rpow_half hc hf0 heig25).2; norm_num [impureUnramGrade] at hsq,
    fun h1 ↦ by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h1
      rw [show ‖Rat.castHom ℂ (25 : ℚ)‖ = 25 by norm_num, mul_pow, ← Real.rpow_two ((5 : ℝ) ^ _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5), show -((1 : ℝ) / 2) * 2 = -1 by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_one] at hsq
      norm_num at hsq⟩
/-- Counterexample 4 (non-Lefschetz grading): rank-2 grading at `q_w = 5` with
`piece 2 = ℚ(1, 0)`, `piece 0 = ℚ(0, 1)`, and `piece (-2) = ⊥`. -/
def nonLefschetzGrade : MonodromyGrading ℚ (Fin 2 → ℚ) where
  maxWeight := 2; resCard := 5
  piece := fun k ↦ if k = 2 then Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)}
    else if k = 0 then Submodule.span ℚ {(![0, 1] : Fin 2 → ℚ)} else ⊥
  frobGrade := lin2 5 0 0 1; nilpStep := 0
/-- Sharpness theorem 4: `nonLefschetzGrade` is pure (weight `0`) and shift-compatible yet fails
Hard Lefschetz. -/
theorem nonLefschetzGrade_sharp :
    IsGradedShift nonLefschetzGrade ∧ IsWeightPure (Rat.castHom ℂ) 0 nonLefschetzGrade ∧
      finrank ℚ (nonLefschetzGrade.piece 2) ≠ finrank ℚ (nonLefschetzGrade.piece (-2)) ∧
      ¬ IsHardLefschetz 3 nonLefschetzGrade := by
  let w : Fin 2 → ℤ := ![2, 0]
  let u : Fin 2 → (Fin 2 → ℚ) := ![ ![1, 0], ![0, 1] ]
  let s : Fin 2 → ℚ := ![5, 1]
  have hp_eq : ∀ i, nonLefschetzGrade.piece (w i) = Submodule.span ℚ {u i} := fun i ↦ by
    fin_cases i <;> simp [nonLefschetzGrade, w, u]
  have hp_bot : ∀ k, (∀ i, k ≠ w i) → nonLefschetzGrade.piece k = ⊥ := fun k hk ↦ by
    have h0 := hk 0; have h1 := hk 1; simp [w] at h0 h1; simp [nonLefschetzGrade, h0, h1]
  obtain ⟨hs, hc⟩ := fin_basis_shift_and_pure nonLefschetzGrade (z := 0) (s := s) (by decide)
    hp_eq hp_bot
    (fun v ↦ ⟨![v 0, v 1], by refine vec2_ext ?_ ?_ <;> simp [u, Fin.sum_univ_two]⟩)
    (fun c hc i ↦ by
      fin_cases i
      · simpa [u, Fin.sum_univ_two] using congrFun hc 0
      · simpa [u, Fin.sum_univ_two] using congrFun hc 1)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> [exact e10_ne_zero; exact e01_ne_zero])
    (fun i ↦ by
      fin_cases i <;> refine vec2_ext ?_ ?_ <;> simp [nonLefschetzGrade, u, s, lin2_apply])
    (fun _ ↦ by simp [nonLefschetzGrade]) (by simp [nonLefschetzGrade])
    (fun i ↦ by fin_cases i <;> norm_num [nonLefschetzGrade, w, s])
  have hdim_ne : finrank ℚ (nonLefschetzGrade.piece 2) ≠
      finrank ℚ (nonLefschetzGrade.piece (-2)) := by
    change finrank ℚ (Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)}) ≠
      finrank ℚ (⊥ : Submodule ℚ (Fin 2 → ℚ))
    rw [finrank_span_singleton e10_ne_zero, finrank_bot]; decide
  exact ⟨hs, hc, hdim_ne, fun hl ↦ hdim_ne (finrank_piece_symm hs hl 2)⟩

/-- Sharpness theorem 5: an operator on `ℚ^3` with an extra invertible summand `1` has identical
kernel nullities `ker (N^r)` to `segSteinTwo`, yet fails `MatchesJordanSeg segSteinTwo` because
`finrank ℚ (Fin 3 → ℚ) ≠ 2`. -/
theorem extraInvertible_not_matchesJordanSeg :
    let N : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
      { toFun := fun v i ↦ if i = 0 then v 1 else if i = 2 then v 2 else 0
        map_add' := fun _ _ ↦ by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun _ _ ↦ by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    (∀ r : ℕ, finrank ℚ (LinearMap.ker (N ^ r)) = kerNullity segSteinTwo r) ∧
      ¬ MatchesJordanSeg segSteinTwo N := by
  intro N
  have hN2 : ∀ v : Fin 3 → ℚ, (N ^ 2) v = fun i ↦ if i = 2 then v 2 else 0 := fun v ↦ by
    rw [sq, mul_apply_eq_comp]; refine vec3_ext ?_ ?_ ?_ <;> simp [N]
  have hNpow : ∀ m : ℕ, 2 ≤ m → N ^ m = N ^ 2 := fun m hm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, pow_succ', ih (by omega)]
      refine hom3_ext ?_ ?_ ?_ <;> intro v <;> (rw [mul_apply_eq_comp, hN2]; simp [N])
  have hker : ∀ r : ℕ, finrank ℚ (LinearMap.ker (N ^ r)) = kerNullity segSteinTwo r := fun r ↦ by
    match r with
    | 0 => rw [pow_zero, kerNullity_zero, finrank_ker_one_eq_zero]
    | 1 =>
      rw [pow_one, finrank_ker_one_of_span N e100_ne_zero]
      · rfl
      · intro v; refine ⟨fun hv ↦ ⟨v 0, vec3_ext (by simp)
            (by simpa [N] using (congrFun hv 0).symm)
            (by simpa [N] using (congrFun hv 2).symm)⟩,
          fun ⟨c, hc⟩ ↦ hc ▸ by refine vec3_ext ?_ ?_ ?_ <;> simp [N]⟩
    | r + 2 =>
      rw [hNpow (r + 2) (by omega),
        kerNullity_eq_rankN_of_le jordanSegment_producers.2.2.2.1 (Nat.le_add_left 2 r)]
      exact finrank_ker_two_of_range_singleton (N ^ 2) e001_ne_zero
        (fun u ↦ ⟨u 2, by rw [hN2]; refine vec3_ext ?_ ?_ ?_ <;> simp⟩)
        (fun c ↦ ⟨![0, 0, c], by rw [hN2]; refine vec3_ext ?_ ?_ ?_ <;> simp⟩)
  exact ⟨hker, fun hm ↦ by
    have hdim : finrank ℚ (Fin 3 → ℚ) = 2 := hm.2.1; rw [Module.finrank_fin_fun] at hdim; omega⟩

/-- Counterexample 6 (non-internal grading): rank-2 grading at `q_w = 5` supported only on
`ℚ(1, 0)` in degree `0`, satisfying bounded support, invariance, Lefschetz, and purity, yet
failing `DirectSum.IsInternal`. -/
def nonInternalGrade : MonodromyGrading ℚ (Fin 2 → ℚ) where
  maxWeight := 0; resCard := 5
  piece := fun k ↦ if k = 0 then Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)} else ⊥
  frobGrade := lin2 1 0 0 5; nilpStep := 0

/-- Sharpness theorem 6: `nonInternalGrade` satisfies `IsHardLefschetz 2` and `IsWeightPure`, yet
fails `DirectSum.IsInternal` (and hence `IsGradedShift`). -/
theorem nonInternalGrade_sharp :
    IsHardLefschetz 2 nonInternalGrade ∧ IsWeightPure (Rat.castHom ℂ) 0 nonInternalGrade ∧
      ¬ DirectSum.IsInternal nonInternalGrade.piece ∧ ¬ IsGradedShift nonInternalGrade := by
  have hf0 : nonInternalGrade.frobGrade ![1, 0] = (1 : ℚ) • ![1, 0] := by
    refine vec2_ext ?_ ?_ <;> simp [nonInternalGrade, lin2_apply]
  have hinv : ∀ k v, v ∈ nonInternalGrade.piece k →
      nonInternalGrade.frobGrade v ∈ nonInternalGrade.piece k := fun k v hv ↦ by
    dsimp only [nonInternalGrade] at hv ⊢; split_ifs at hv ⊢
    · exact span_map_mem _ hf0 hv
    · rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
  have hc : IsWeightPure (Rat.castHom ℂ) 0 nonInternalGrade :=
    ⟨by decide, hinv, fun k α hf heig ↦ by
      by_cases hk0 : k = 0
      · subst hk0; rw [hasEigenvalue_piece_eq _ e10_ne_zero rfl hf0 hf heig]
        norm_num [nonInternalGrade]
      · rcases (hasEigenvalue_frobPiece_iff nonInternalGrade k hf α).mp heig with ⟨v, hv, hv0, _⟩
        rw [show nonInternalGrade.piece k = ⊥ from by simp [nonInternalGrade, hk0],
          Submodule.mem_bot] at hv; exact False.elim (hv0 hv)⟩
  have hnot_int : ¬ DirectSum.IsInternal nonInternalGrade.piece := fun hint ↦ by
    have hle : (⨆ k : ℤ, nonInternalGrade.piece k) ≤
        Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)} :=
      iSup_le fun k ↦ by by_cases hk0 : k = 0 <;> simp [nonInternalGrade, hk0]
    rcases Submodule.mem_span_singleton.mp
      (hle (hint.submodule_iSup_eq_top.symm ▸ trivial) :
        (![0, 1] : Fin 2 → ℚ) ∈ Submodule.span ℚ {(![1, 0] : Fin 2 → ℚ)}) with ⟨c, hc⟩
    exact absurd (congrFun hc 1) (by simp)
  exact ⟨⟨by decide, by decide, fun k hk1 hkm ↦ by dsimp [nonInternalGrade] at hkm; omega⟩,
    hc, hnot_int, fun hs ↦ hnot_int hs.1⟩

end PaperLib.NumberTheory.GaloisRepresentations.NearbyMonodromyGrade
