/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HurwitzPrimeShell
import PaperLib.NumberTheory.ClassFieldHecke.ModSturmBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.SlashActions
import TauCeti.Algebra.Module.ZLattice.Level
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.ThetaSeries.CosetSplitting
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GaussSum
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.PrincipalCongruence

/-!
# Kohnen–Ono Weight-`6` Modular Form `H_q` and Non-Vanishing Modulo `p`

For primes `p ≥ 5` and `q ≥ 5` with `q ≡ 2 (mod p)`, this file constructs the weight-`6` modular
form `H_q` on `Γ₀(4q)` as a sum of coset theta series of the rank-`12` even lattice `√(2q) ℤ¹²`
over isotropic quadruples `(S_q)⁴`, establishes cusp integrality over `intLocalizedSubring (2 * q)`,
computes its exact `q`-expansion in terms of `r3`, and applies `ModSturmBound.sturm_bound_mod`
to produce `1 ≤ m < q` with `p ∤ r3 (q * m)`.

## Main statements

* `TauCeti.KohnenOnoForm.exists_ndvd_r3_mul`: for primes `p ≥ 5` and `q ≥ 5` with
  `q % p = 2 % p`, there exists `1 ≤ m < q` such that `¬ (p ∣ r3 (q * m))`.
-/

open Complex CongruenceSubgroup Finset Matrix.SpecialLinearGroup ModularGroup Module Submodule
open TauCeti.GaussThreeSquares TauCeti.ModSturmBound
open TauCeti.ModularForm.NormReduction UpperHalfPlane ZLattice
open scoped BigOperators MatrixGroups ModularForm Pointwise Real RealInnerProductSpace
open scoped UpperHalfPlane

namespace TauCeti.KohnenOnoForm

/-! ### Part 2: The rank-`12` scaled cubic lattice `L_q` and weight-`6` modular form `H_q` -/

private abbrev E12 := EuclideanSpace ℝ (Fin 12)

private abbrev idxEquiv : Fin 4 × Fin 3 ≃ Fin 12 := finProdFinEquiv

private noncomputable abbrev b12 : OrthonormalBasis (Fin 12) ℝ E12 :=
  EuclideanSpace.basisFun (Fin 12) ℝ

private noncomputable def L0 : Submodule ℤ E12 :=
  Submodule.span ℤ (Set.range b12)

private lemma L0_eq_toBasis : L0 = Submodule.span ℤ (Set.range b12.toBasis) := by
  simp [L0]

private noncomputable def Lq (q : ℕ) : Submodule ℤ E12 :=
  √((2 * q : ℕ) : ℝ) • L0

private lemma finrank_E12 : Module.finrank ℝ E12 = 2 * 6 := by
  simp [E12]

private lemma neZero_sqrt_two_mul {q : ℕ} (hq : q ≠ 0) : NeZero (√((2 * q : ℕ) : ℝ)) :=
  ⟨Real.sqrt_ne_zero'.mpr (by positivity)⟩

local instance instDiscreteTopologyL0 : DiscreteTopology L0 := by
  rw [L0_eq_toBasis]; infer_instance

local instance instIsZLatticeL0 : IsZLattice ℝ L0 where
  span_top := by
    rw [L0_eq_toBasis]
    exact (inferInstance : IsZLattice ℝ (Submodule.span ℤ (Set.range b12.toBasis))).span_top

local instance instDiscreteTopologyLq (q : ℕ) [NeZero q] : DiscreteTopology (Lq q) := by
  let _ : NeZero (√((2 * q : ℕ) : ℝ)) := neZero_sqrt_two_mul (NeZero.ne q)
  change DiscreteTopology ((√((2 * q : ℕ) : ℝ) • L0 : Submodule ℤ E12))
  infer_instance

local instance instIsZLatticeLq (q : ℕ) [NeZero q] : IsZLattice ℝ (Lq q) := by
  let _ : NeZero (√((2 * q : ℕ) : ℝ)) := neZero_sqrt_two_mul (NeZero.ne q)
  change IsZLattice ℝ (√((2 * q : ℕ) : ℝ) • L0)
  infer_instance

private lemma isEven_Lq (q : ℕ) : ZLattice.IsEven (Lq q) :=
  (ZLattice.isUnimodular_span_orthonormalBasis b12).isIntegral.isEven_sqrt_smul (even_two_mul q)

local instance instFiniteDiscriminantGroupLq (q : ℕ) [NeZero q] :
    Finite (ZLattice.DiscriminantGroup (Lq q)) :=
  (isEven_Lq q).isIntegral.finite_discriminantGroup

noncomputable local instance instFintypeDiscriminantGroupLq (q : ℕ) [NeZero q] :
    Fintype (ZLattice.DiscriminantGroup (Lq q)) :=
  Fintype.ofFinite (ZLattice.DiscriminantGroup (Lq q))

private lemma level_Lq (q : ℕ) : ZLattice.level (Lq q) = 4 * q := by
  rw [Lq, L0, ZLattice.level_sqrt_smul_span_orthonormalBasis b12 (m := 2 * q)]
  ring

private lemma dual_Lq {q : ℕ} (hq : q ≠ 0) :
    ZLattice.dual (Lq q) = (√((2 * q : ℕ) : ℝ))⁻¹ • L0 := by
  have hs : √((2 * q : ℕ) : ℝ) ≠ 0 := (neZero_sqrt_two_mul hq).ne
  rw [Lq, ZLattice.dual_smul L0 hs, L0, ZLattice.dual_span_orthonormalBasis]

private lemma covolume_Lq {q : ℕ} :
    ZLattice.covolume (Lq q) = ((2 * q : ℕ) : ℝ) ^ 6 := by
  have hu : ZLattice.IsUnimodular L0 := ZLattice.isUnimodular_span_orthonormalBasis b12
  rw [Lq, ZLattice.covolume_smul (L := L0) (c := √((2 * q : ℕ) : ℝ))
    (μ := MeasureTheory.volume), hu.covolume_eq_one,
    mul_one, finrank_E12, abs_of_nonneg (Real.sqrt_nonneg _), pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma natCard_discriminantGroup_Lq (q : ℕ) :
    Nat.card (ZLattice.DiscriminantGroup (Lq q)) = (2 * q) ^ 12 := by
  have h := ZLattice.natCard_discriminantGroup_sqrt_smul_span_orthonormalBasis b12 (m := 2 * q)
  simpa [Lq, L0, finrank_E12] using h

/-- Nonzero isotropic triples in `(ZMod q)³`: `u ≠ 0` and `u₀² + u₁² + u₂² = 0`. -/
private def isoTriples (q : ℕ) [NeZero q] : Finset (Fin 3 → ZMod q) :=
  Finset.univ.filter fun u ↦ u ≠ 0 ∧ ∑ j : Fin 3, u j ^ 2 = 0

/-- Quadruples of nonzero isotropic triples in `((ZMod q)³)⁴`. -/
private def isoQuadruples (q : ℕ) [NeZero q] : Finset (Fin 4 → Fin 3 → ZMod q) :=
  Finset.univ.filter fun U ↦ ∀ t : Fin 4, U t ∈ isoTriples q

/-- Canonical integer vector in `L0` associated to `x : Fin 12 → ℤ`. -/
private noncomputable def vecInt (x : Fin 12 → ℤ) : E12 :=
  ∑ i : Fin 12, (x i : ℝ) • b12 i

private lemma vecInt_mem_L0 (x : Fin 12 → ℤ) : vecInt x ∈ L0 := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hb : b12 i ∈ L0 := Submodule.subset_span ⟨i, rfl⟩
  simpa [Int.cast_smul_eq_zsmul ℝ] using L0.smul_mem (x i) hb

private lemma vecInt_apply (x : Fin 12 → ℤ) (i : Fin 12) : (vecInt x) i = (x i : ℝ) := by
  simp [vecInt, b12, EuclideanSpace.basisFun_apply, Pi.single_apply]

private lemma norm_sq_vecInt (x : Fin 12 → ℤ) :
    ‖vecInt x‖ ^ 2 = ∑ i : Fin 12, ((x i : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecInt_apply, Real.norm_eq_abs, sq_abs]

private lemma vecInt_add (x y : Fin 12 → ℤ) : vecInt (x + y) = vecInt x + vecInt y := by
  simp only [vecInt, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

private lemma vecInt_sub (x y : Fin 12 → ℤ) : vecInt (x - y) = vecInt x - vecInt y := by
  simp only [vecInt, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

private lemma vecInt_smul (a : ℤ) (x : Fin 12 → ℤ) :
    vecInt (fun i ↦ a * x i) = a • vecInt x := by
  simp only [vecInt, Int.cast_mul, mul_smul, ← Finset.smul_sum, Int.cast_smul_eq_zsmul ℝ]

private lemma vecInt_injective : Function.Injective vecInt := by
  intro x y h
  ext i
  have hi := congrArg (fun v : E12 ↦ v i) h
  rw [vecInt_apply, vecInt_apply] at hi
  exact_mod_cast hi

private lemma mem_L0_iff (v : E12) : v ∈ L0 ↔ ∃ x : Fin 12 → ℤ, v = vecInt x := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
      ext i
      rw [vecInt_apply]
      by_cases hij : i = j
      · subst hij; simp [b12, EuclideanSpace.basisFun_apply]
      · simp [b12, EuclideanSpace.basisFun_apply, hij]
    · exact ⟨0, by simp [vecInt]⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, (vecInt_add x y).symm⟩
    · rintro a _ _ ⟨x, rfl⟩
      exact ⟨fun i ↦ a * x i, (vecInt_smul a x).symm⟩
  · rintro ⟨x, rfl⟩; exact vecInt_mem_L0 x

/-- Coordinate vector `Fin 12 → ℤ` of the coset representative associated to `U ∈ ((ZMod q)³)⁴`. -/
private def cosetCoord (q : ℕ) (U : Fin 4 → Fin 3 → ZMod q) (i : Fin 12) : ℤ :=
  2 * ((U (idxEquiv.symm i).1 (idxEquiv.symm i).2).val : ℤ)

/-- Dual lattice representative `γ_U = (√(2q))⁻¹ • vecInt (cosetCoord q U) ∈ (L_q)∨`. -/
private noncomputable def cosetVec (q : ℕ) (U : Fin 4 → Fin 3 → ZMod q) : E12 :=
  (√((2 * q : ℕ) : ℝ))⁻¹ • vecInt (cosetCoord q U)

private lemma cosetVec_mem_dual {q : ℕ} (hq : q ≠ 0) (U : Fin 4 → Fin 3 → ZMod q) :
    cosetVec q U ∈ ZLattice.dual (Lq q) := by
  rw [dual_Lq hq, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨vecInt (cosetCoord q U), vecInt_mem_L0 _, rfl⟩

private lemma sqrt_two_mul_eq_inv_mul {q : ℕ} (hq : q ≠ 0) :
    √((2 * q : ℕ) : ℝ) = (√((2 * q : ℕ) : ℝ))⁻¹ * ((2 * q : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by positivity
  have hs : √((2 * q : ℕ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp [hs]
  exact Real.sq_sqrt hpos.le

private lemma norm_sq_cosetVec_add_vecInt {q : ℕ} [NeZero q] (U : Fin 4 → Fin 3 → ZMod q)
    (x : Fin 12 → ℤ) :
    ‖cosetVec q U + √((2 * q : ℕ) : ℝ) • vecInt x‖ ^ 2 =
      (2 / (q : ℝ)) *
        ∑ t : Fin 4, ∑ j : Fin 3,
          (((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j)) : ℝ) ^ 2 := by
  have hq : q ≠ 0 := NeZero.ne q
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h2qR : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by positivity
  have hvec : cosetVec q U + √((2 * q : ℕ) : ℝ) • vecInt x =
      (√((2 * q : ℕ) : ℝ))⁻¹ •
        vecInt (fun i ↦ cosetCoord q U i + (2 * q : ℤ) * x i) := by
    have h2q_smul : ((2 * q : ℕ) : ℝ) • vecInt x = vecInt (fun i ↦ (2 * q : ℤ) * x i) := by
      rw [vecInt_smul, ← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl
    calc cosetVec q U + √((2 * q : ℕ) : ℝ) • vecInt x
        = (√((2 * q : ℕ) : ℝ))⁻¹ • vecInt (cosetCoord q U) +
            ((√((2 * q : ℕ) : ℝ))⁻¹ * ((2 * q : ℕ) : ℝ)) • vecInt x := by
          rw [cosetVec, ← sqrt_two_mul_eq_inv_mul hq]
      _ = (√((2 * q : ℕ) : ℝ))⁻¹ • (vecInt (cosetCoord q U) + ((2 * q : ℕ) : ℝ) • vecInt x) := by
          rw [mul_smul, ← smul_add]
      _ = (√((2 * q : ℕ) : ℝ))⁻¹ •
            vecInt (fun i ↦ cosetCoord q U i + (2 * q : ℤ) * x i) := by
          rw [h2q_smul, ← vecInt_add]; rfl
  rw [hvec, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt h2qR.le, norm_sq_vecInt]
  have hsum_idx :
      (∑ i : Fin 12, ((cosetCoord q U i + (2 * q : ℤ) * x i : ℤ) : ℝ) ^ 2) =
        ∑ t : Fin 4, ∑ j : Fin 3,
          ((cosetCoord q U (idxEquiv (t, j)) +
            (2 * q : ℤ) * x (idxEquiv (t, j)) : ℤ) : ℝ) ^ 2 := by
    rw [← idxEquiv.sum_comp, Fintype.sum_prod_type]
  rw [hsum_idx]
  have hterm : ∀ t : Fin 4, ∀ j : Fin 3,
      ((cosetCoord q U (idxEquiv (t, j)) +
          (2 * q : ℤ) * x (idxEquiv (t, j)) : ℤ) : ℝ) ^ 2 =
        4 * (((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j)) : ℝ) ^ 2 := by
    intro t j
    simp only [cosetCoord, Equiv.symm_apply_apply]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast
  field_simp [hqR.ne']
  ring

private lemma dvd_sum_sq_of_mem_isoTriples {q : ℕ} [NeZero q] {u : Fin 3 → ZMod q}
    (hu : u ∈ isoTriples q) (y : Fin 3 → ℤ) (hy : ∀ j, (y j : ZMod q) = u j) :
    (q : ℤ) ∣ ∑ j : Fin 3, y j ^ 2 := by
  have h0 : ∑ j : Fin 3, u j ^ 2 = 0 := (Finset.mem_filter.mp hu).2.2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simpa only [hy] using h0

private lemma exists_norm_sq_cosetVec_add_eq {q : ℕ} [NeZero q] {U : Fin 4 → Fin 3 → ZMod q}
    (hU : U ∈ isoQuadruples q) {w : E12} (hw : w ∈ Lq q) :
    ∃ m : ℤ, (1 : ℝ) * ‖cosetVec q U + w‖ ^ 2 = 2 * m := by
  have hq : q ≠ 0 := NeZero.ne q
  rw [Lq, Submodule.mem_smul_pointwise_iff_exists] at hw
  obtain ⟨v, hvL0, rfl⟩ := hw
  obtain ⟨x, rfl⟩ := (mem_L0_iff v).mp hvL0
  have hdvd : ∀ t : Fin 4, (q : ℤ) ∣
      ∑ j : Fin 3, (((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j))) ^ 2 := by
    intro t
    refine dvd_sum_sq_of_mem_isoTriples ((Finset.mem_filter.mp hU).2 t) _ fun j ↦ ?_
    simp
  have htot : (q : ℤ) ∣ ∑ t : Fin 4,
      ∑ j : Fin 3, (((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j))) ^ 2 :=
    Finset.dvd_sum fun t _ ↦ hdvd t
  obtain ⟨m, hm⟩ := htot
  refine ⟨m, ?_⟩
  rw [one_mul, norm_sq_cosetVec_add_vecInt]
  have hmR : ∑ t : Fin 4, ∑ j : Fin 3,
      ((((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j)) : ℝ) ^ 2) =
        (q : ℝ) * (m : ℝ) := by
    have hcast : ((∑ t : Fin 4, ∑ j : Fin 3,
        (((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j))) ^ 2 : ℤ) : ℝ) =
        ((q : ℤ) * m : ℤ) := by rw [hm]
    simpa using hcast
  rw [hmR]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp [hqR]

private lemma exists_half_norm_sq_cosetVec {q : ℕ} [NeZero q] {U : Fin 4 → Fin 3 → ZMod q}
    (hU : U ∈ isoQuadruples q) :
    ∃ m : ℤ, ‖cosetVec q U‖ ^ 2 / 2 = m := by
  obtain ⟨m, hm⟩ := exists_norm_sq_cosetVec_add_eq hU (Lq q).zero_mem
  rw [one_mul, add_zero] at hm
  exact ⟨m, by rw [hm]; ring⟩

private lemma smul_cosetVec_sub_mem_Lq {q : ℕ} [NeZero q] (a : ℤ) (U : Fin 4 → Fin 3 → ZMod q) :
    a • cosetVec q U - cosetVec q ((a : ZMod q) • U) ∈ Lq q := by
  have hq : q ≠ 0 := NeZero.ne q
  have hmod : ∀ i : Fin 12,
      (q : ℤ) ∣ a * ((U (idxEquiv.symm i).1 (idxEquiv.symm i).2).val : ℤ) -
        ((((a : ZMod q) • U) (idxEquiv.symm i).1 (idxEquiv.symm i).2).val : ℤ) := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  choose k hk using hmod
  have hdiff : a • cosetVec q U - cosetVec q ((a : ZMod q) • U) =
      √((2 * q : ℕ) : ℝ) • vecInt k := by
    have h2q : ((2 * q : ℕ) : ℝ) • vecInt k = vecInt (fun i ↦ (2 * q : ℤ) * k i) := by
      rw [vecInt_smul, ← Int.cast_smul_eq_zsmul ℝ]; push_cast; rfl
    calc a • cosetVec q U - cosetVec q ((a : ZMod q) • U)
        = (√((2 * q : ℕ) : ℝ))⁻¹ • (a • vecInt (cosetCoord q U) -
            vecInt (cosetCoord q ((a : ZMod q) • U))) := by
          rw [cosetVec, cosetVec, ← Int.cast_smul_eq_zsmul ℝ, smul_comm, ← smul_sub,
            Int.cast_smul_eq_zsmul ℝ]
      _ = (√((2 * q : ℕ) : ℝ))⁻¹ • (((2 * q : ℕ) : ℝ) • vecInt k) := by
          congr 1
          rw [← vecInt_smul, ← vecInt_sub, h2q]
          congr 1
          ext i
          simp only [Pi.sub_apply, cosetCoord]
          linarith [hk i]
      _ = √((2 * q : ℕ) : ℝ) • vecInt k := by
          rw [← mul_smul, ← sqrt_two_mul_eq_inv_mul hq]
  rw [hdiff, Lq, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨vecInt k, vecInt_mem_L0 k, rfl⟩

/-- The underlying function `H_q : ℍ → ℂ` summed over isotropic quadruples `U ∈ (S_q)⁴`. -/
private noncomputable def HqFun (q : ℕ) [NeZero q] : ℍ → ℂ :=
  ∑ U ∈ isoQuadruples q, ZLattice.thetaCoset (Lq q) (cosetVec q U)

private lemma HqFun_slash_T {q : ℕ} [NeZero q] :
    HqFun q ∣[(6 : ℤ)] ModularGroup.T = HqFun q := by
  have hq : q ≠ 0 := NeZero.ne q
  have hEven := isEven_Lq q
  rw [HqFun, SlashAction.sum_slash]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hT := hEven.thetaCoset_slash_T_zpow_eq_self (cosetVec_mem_dual hq U) 6 (N := 1)
    (by
      obtain ⟨m, hm⟩ := exists_half_norm_sq_cosetVec hU
      exact ⟨m, by push_cast; linarith⟩)
  simpa using hT

private lemma smul_mem_isoQuadruples {q : ℕ} [NeZero q] {u : ZMod q} (hu : IsUnit u)
    {U : Fin 4 → Fin 3 → ZMod q} (hU : U ∈ isoQuadruples q) :
    u • U ∈ isoQuadruples q := by
  rw [isoQuadruples, Finset.mem_filter] at hU ⊢
  refine ⟨Finset.mem_univ _, fun t ↦ ?_⟩
  have hUt := Finset.mem_filter.mp (hU.2 t)
  rw [isoTriples, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro h0
    apply hUt.2.1
    ext j
    have hj : u * U t j = 0 := congrFun h0 j
    exact hu.mul_right_eq_zero.mp hj
  · have : ∑ j : Fin 3, (u * U t j) ^ 2 = u ^ 2 * ∑ j : Fin 3, U t j ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
    simpa [Pi.smul_apply, smul_eq_mul, hUt.2.2] using this

private lemma HqFun_slash_pos_odd {q : ℕ} [NeZero q] {B : SL(2, ℤ)}
    (hB : B ∈ Gamma0 (4 * q)) (hBc : 0 < B 1 0) (hBa : 0 < B 0 0) (hBodd : Odd (B 0 0)) :
    HqFun q ∣[(6 : ℤ)] B = HqFun q := by
  have hq : q ≠ 0 := NeZero.ne q
  have hEven := isEven_Lq q
  lift B 1 0 to ℕ using hBc.le with c hc
  lift B 0 0 to ℕ using hBa.le with a ha
  have hc_pos : 0 < c := by exact_mod_cast hBc
  have : NeZero c := ⟨hc_pos.ne'⟩
  have ha_odd : Odd a := by
    obtain ⟨k, hk⟩ := hBodd
    have hk0 : 0 ≤ k := by omega
    lift k to ℕ using hk0
    exact ⟨k, by omega⟩
  have h4q_dvd : 4 * q ∣ c := by
    have hmem := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hB
    rw [← hc] at hmem
    exact Int.natCast_dvd_natCast.mp hmem
  have hlevel_dvd : ZLattice.level (Lq q) ∣ c := by rw [level_Lq]; exact h4q_dvd
  have hcop : a.Coprime c := by
    have h := B.isCoprime_col 0
    rw [← ha, ← hc] at h
    exact h.natCoprime
  have hcop_2q : a.Coprime (2 * q) := hcop.coprime_dvd_right (dvd_trans ⟨2, by ring⟩ h4q_dvd)
  have hcop_q : a.Coprime q := hcop.coprime_dvd_right (dvd_trans (dvd_mul_left q 4) h4q_dvd)
  have hunit : IsUnit ((a : ℤ) : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime a q).mpr hcop_q
  have hjac : jacobiSym ((-1 : ℤ) ^ 6 * (Nat.card (ZLattice.DiscriminantGroup (Lq q)) : ℤ)) a =
      1 := by
    rw [natCard_discriminantGroup_Lq q]
    have hsq : (-1 : ℤ) ^ 6 * (((2 * q) ^ 12 : ℕ) : ℤ) = (((2 * q) ^ 6 : ℕ) : ℤ) ^ 2 := by
      push_cast; ring
    have hgcd : ((((2 * q) ^ 6 : ℕ) : ℤ)).gcd a = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (hcop_2q.symm).pow_left 6
    rw [hsq, jacobiSym.sq_one' hgcd]
  rw [HqFun, SlashAction.sum_slash]
  have hterm : ∀ U ∈ isoQuadruples q,
      ZLattice.thetaCoset (Lq q) (cosetVec q U) ∣[(6 : ℤ)] B =
        ZLattice.thetaCoset (Lq q) (cosetVec q (((a : ℤ) : ZMod q) • U)) := by
    intro U hU
    have hslash := hEven.thetaCoset_slash_eq_gaussSum_smul finrank_E12 B hc.symm hlevel_dvd
      ⟨cosetVec q U, cosetVec_mem_dual hq U⟩
    rw [← ha] at hslash
    have hgs := hEven.normalized_gaussSum_eq_jacobiSym finrank_E12 ha_odd hlevel_dvd hcop
    rw [hjac, Int.cast_one] at hgs
    obtain ⟨m, hm⟩ := exists_half_norm_sq_cosetVec hU
    have hexp : Complex.exp
        (2 * Real.pi * Complex.I *
          ((((a : ℤ) : ℝ) * (B 0 1 : ℝ) * ‖cosetVec q U‖ ^ 2 / 2 : ℝ) : ℂ)) = 1 := by
      have harg : (((a : ℤ) : ℝ) * (B 0 1 : ℝ) * ‖cosetVec q U‖ ^ 2 / 2 : ℝ) =
          (((a : ℤ) * B 0 1 * m : ℤ) : ℝ) := by
        have h1 : ((a : ℤ) : ℝ) * (B 0 1 : ℝ) * ‖cosetVec q U‖ ^ 2 / 2 =
            ((a : ℤ) : ℝ) * (B 0 1 : ℝ) * (‖cosetVec q U‖ ^ 2 / 2) := by ring
        rw [h1, hm]; push_cast; ring
      rw [harg]
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) * B 0 1 * m)
    have hcoset : ZLattice.thetaCoset (Lq q) ((a : ℤ) • cosetVec q U) =
        ZLattice.thetaCoset (Lq q) (cosetVec q (((a : ℤ) : ZMod q) • U)) :=
      ZLattice.thetaCoset_eq_of_sub_mem (Lq q) (smul_cosetVec_sub_mem_Lq (a : ℤ) U)
    have hslash' : ZLattice.thetaCoset (Lq q) (cosetVec q U) ∣[(6 : ℤ)] B =
        ((-Complex.I) ^ 6 * ((c : ℂ) ^ 6)⁻¹ * (ZLattice.covolume (Lq q) : ℂ)⁻¹ *
            ZLattice.gaussSum (Lq q) hEven (a : ℤ) c *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((a : ℤ) : ℝ) * (B 0 1 : ℝ) * ‖cosetVec q U‖ ^ 2 / 2 : ℝ) : ℂ))) •
          ZLattice.thetaCoset (Lq q) ((a : ℤ) • cosetVec q U) := hslash
    rw [hslash']
    have hcoeff : (-Complex.I) ^ 6 * ((c : ℂ) ^ 6)⁻¹ * (ZLattice.covolume (Lq q) : ℂ)⁻¹ *
        ZLattice.gaussSum (Lq q) hEven (a : ℤ) c = 1 := by
      simpa using hgs
    rw [hcoeff, one_mul, hexp, one_smul, hcoset]
  rw [Finset.sum_congr rfl hterm]
  have hunit' := hunit
  obtain ⟨u, hu⟩ := hunit
  refine Finset.sum_bij (fun U _ ↦ ((a : ℤ) : ZMod q) • U)
    (fun U hU ↦ smul_mem_isoQuadruples hunit' hU)
    (fun U₁ _ U₂ _ h ↦ by
      ext t j
      have ht : (u : ZMod q) * U₁ t j = (u : ZMod q) * U₂ t j := by
        have h' := congrFun (congrFun h t) j
        simpa only [Pi.smul_apply, smul_eq_mul, ← hu] using h'
      have hmul := congrArg (fun z : ZMod q ↦ (↑u⁻¹ : ZMod q) * z) ht
      simpa [← mul_assoc] using hmul)
    (fun V hV ↦ ⟨(↑u⁻¹ : ZMod q) • V,
      smul_mem_isoQuadruples u⁻¹.isUnit hV, by
        ext t j
        have hu' : ((a : ℤ) : ZMod q) = (u : ZMod q) := hu.symm
        simp only [Pi.smul_apply, smul_eq_mul, hu', ← mul_assoc, Units.mul_inv, one_mul]⟩)
    (fun _ _ ↦ rfl)

private lemma isUnit_entry_one_one_of_mem_Gamma0 {N : ℕ} {A : SL(2, ℤ)} (hA : A ∈ Gamma0 N) :
    IsUnit ((A 1 1 : ℤ) : ZMod N) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.prop
    rw [Matrix.det_fin_two] at h
    exact h
  have hc0 : ((A 1 0 : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (mem_Gamma0_iff_dvd.mp hA)
  have hmul : ((A 0 0 : ℤ) : ZMod N) * ((A 1 1 : ℤ) : ZMod N) = 1 := by
    have := congrArg (Int.cast (R := ZMod N)) hdet
    simpa [hc0] using this
  exact isUnit_iff_exists_inv.mpr ⟨((A 0 0 : ℤ) : ZMod N), by rw [mul_comm]; exact hmul⟩

private lemma HqFun_slash_Gamma0 {q : ℕ} [NeZero q] {A : SL(2, ℤ)} (hA : A ∈ Gamma0 (4 * q)) :
    HqFun q ∣[(6 : ℤ)] A = HqFun q := by
  have h := TauCeti.ModularForm.slash_eq_smul_of_mem_Gamma0_of_pos_odd
    (N := 4 * q) (k := (6 : ℤ)) (f := HqFun q) (χ := (1 : DirichletCharacter ℂ (4 * q)))
    (by
      rw [MulChar.one_apply isUnit_one.neg]
      norm_num)
    HqFun_slash_T
    (fun B hB hBc hBa hBodd ↦ by
      rw [MulChar.one_apply (isUnit_entry_one_one_of_mem_Gamma0 hB), one_smul]
      exact HqFun_slash_pos_odd hB hBc hBa hBodd) hA
  simpa [MulChar.one_apply (isUnit_entry_one_one_of_mem_Gamma0 hA)] using h

/-- The weight-`6` modular form `H_q` on `Γ₀(4q)` built from `√(2q) ℤ¹²` coset theta series. -/
private noncomputable def HqForm (q : ℕ) [NeZero q] :
    ModularForm (G (Gamma0 (4 * q))) (6 : ℤ) where
  toFun := HqFun q
  slash_action_eq' g hg := by
    obtain ⟨A, hA, rfl⟩ := hg
    exact HqFun_slash_Gamma0 hA
  holo' :=
    MDifferentiable.sum fun U _ ↦ ZLattice.mdifferentiable_thetaCoset (Lq q) (cosetVec q U)
  bdd_at_cusps' hc := by
    have hq : q ≠ 0 := NeZero.ne q
    have hEven := isEven_Lq q
    intro γ hγ
    subst hγ
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, HqFun, SlashAction.sum_slash, Finset.sum_fn]
    refine .fun_sum fun U _ ↦ ?_
    exact hEven.isBoundedAt_thetaCoset finrank_E12 (cosetVec_mem_dual hq U)
      (hc.mono (Subgroup.map_le_range _ _)) γ rfl

/-! ### Part 3: Cusp integrality of `H_q` over `intLocalizedSubring (2 * q)` -/

private lemma isIntegral_expCircle (z : AddCircle (1 : ℚ)) :
    IsIntegral ℤ (TauCeti.expCircle z) := by
  induction z using QuotientAddGroup.induction_on with
  | H r =>
    rw [TauCeti.expCircle_coe]
    exact isIntegral_exp_two_pi_mul_I_rat r

private lemma inv_expCircle_eq (z : AddCircle (1 : ℚ)) :
    (TauCeti.expCircle z)⁻¹ = TauCeti.expCircle (-z) := by
  induction z using QuotientAddGroup.induction_on with
  | H r =>
    rw [← QuotientAddGroup.mk_neg, TauCeti.expCircle_coe, TauCeti.expCircle_coe,
      Rat.cast_neg, mul_neg, Complex.exp_neg]

private lemma S_inv_eq_neg_S : (ModularGroup.S : SL(2, ℤ))⁻¹ = -ModularGroup.S := by
  have h : ModularGroup.S * (-ModularGroup.S) = 1 := by
    rw [mul_neg, ModularGroup.S_mul_S_eq, neg_neg]
  exact inv_eq_of_mul_eq_one_right h

private lemma slash_neg_even {f : ℍ → ℂ} (A : SL(2, ℤ)) :
    f ∣[(6 : ℤ)] (-A) = f ∣[(6 : ℤ)] A := by
  rw [TauCeti.ModularForm.SL_slash_neg]
  have h1 : (-1 : ℂ) ^ (6 : ℤ) = 1 := by norm_num
  rw [h1, one_smul]

private lemma thetaCosetClass_slash_mem_span {q : ℕ} [NeZero q] (A : SL(2, ℤ))
    (δ : ZLattice.DiscriminantGroup (Lq q)) :
    ∃ c : ZLattice.DiscriminantGroup (Lq q) → ℂ,
      (∀ δ', c δ' ∈ intLocalizedSubring (2 * q)) ∧
      ZLattice.thetaCosetClass (Lq q) δ ∣[(6 : ℤ)] A =
        ∑ δ' : ZLattice.DiscriminantGroup (Lq q),
          c δ' • ZLattice.thetaCosetClass (Lq q) δ' := by
  classical
  have h2q : 2 * q ≠ 0 := by have := NeZero.ne q; omega
  have hEven := isEven_Lq q
  set R := intLocalizedSubring (2 * q)
  let P : SL(2, ℤ) → Prop := fun B ↦
    ∀ δ : ZLattice.DiscriminantGroup (Lq q),
      ∃ c : ZLattice.DiscriminantGroup (Lq q) → ℂ,
        (∀ δ', c δ' ∈ R) ∧
        ZLattice.thetaCosetClass (Lq q) δ ∣[(6 : ℤ)] B =
          ∑ δ' : ZLattice.DiscriminantGroup (Lq q),
            c δ' • ZLattice.thetaCosetClass (Lq q) δ'
  have hP_one : P 1 := by
    intro δ
    refine ⟨fun δ' ↦ if δ' = δ then 1 else 0,
      fun δ' ↦ by dsimp only; split_ifs; exacts [R.one_mem, R.zero_mem], ?_⟩
    rw [SlashAction.slash_one]
    simp
  have hP_mul : ∀ {B₁ B₂ : SL(2, ℤ)}, P B₁ → P B₂ → P (B₁ * B₂) := by
    intro B₁ B₂ h₁ h₂ δ
    obtain ⟨c₁, hc₁R, hB₁⟩ := h₁ δ
    choose c₂ hc₂R hB₂ using h₂
    refine ⟨fun δ'' ↦ ∑ δ', c₁ δ' * c₂ δ' δ'',
      fun δ'' ↦ R.sum_mem fun δ' _ ↦ R.mul_mem (hc₁R δ') (hc₂R δ' δ''), ?_⟩
    rw [SlashAction.slash_mul, hB₁, SlashAction.sum_slash]
    have hstep : ∀ δ' : ZLattice.DiscriminantGroup (Lq q),
        (c₁ δ' • ZLattice.thetaCosetClass (Lq q) δ') ∣[(6 : ℤ)] B₂ =
          ∑ δ'', (c₁ δ' * c₂ δ' δ'') • ZLattice.thetaCosetClass (Lq q) δ'' := by
      intro δ'
      rw [ModularForm.SL_smul_slash, hB₂ δ', Finset.smul_sum]
      refine Finset.sum_congr rfl fun δ'' _ ↦ ?_
      rw [smul_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ'' _ ↦ ?_
    rw [Finset.sum_smul]
  have hP_S : P ModularGroup.S := by
    intro δ
    induction δ using Submodule.Quotient.induction_on with
    | H γ =>
      have hS := hEven.isIntegral.thetaCoset_slash_S finrank_E12 γ
      refine ⟨fun δ' ↦ ((-Complex.I) ^ 6 * (ZLattice.covolume (Lq q) : ℂ)⁻¹) *
          hEven.isIntegral.discriminantPairingChar (Submodule.Quotient.mk γ) δ',
        fun δ' ↦ ?_, ?_⟩
      · have hI6 : (-Complex.I) ^ 6 = (-1 : ℂ) := by
          have : (-Complex.I) ^ 2 = -1 := by simp
          calc (-Complex.I) ^ 6 = ((-Complex.I) ^ 2) ^ 3 := by ring
            _ = (-1 : ℂ) ^ 3 := by rw [this]
            _ = -1 := by norm_num
        have hcov : (ZLattice.covolume (Lq q) : ℂ)⁻¹ ∈ R := by
          rw [covolume_Lq, Complex.ofReal_pow, Complex.ofReal_natCast, ← inv_pow]
          exact R.pow_mem (intLocalizedSubring_inv_nat_mem h2q) 6
        have hchar : (hEven.isIntegral.discriminantPairingChar (Submodule.Quotient.mk γ) δ' : ℂ) ∈
            R := by
          rw [ZLattice.IsIntegral.discriminantPairingChar_apply]
          exact intLocalizedSubring_of_isIntegral (isIntegral_expCircle _)
        exact R.mul_mem (R.mul_mem (by rw [hI6]; exact R.neg_mem R.one_mem) hcov) hchar
      · rw [ZLattice.thetaCosetClass_mk]
        change ZLattice.thetaCoset (Lq q) (γ : E12) ∣[((6 : ℕ) : ℤ)] ModularGroup.S = _
        rw [hS, Finset.smul_sum]
        refine Finset.sum_congr rfl fun δ' _ ↦ ?_
        rw [smul_smul]
  have hP_S_inv : P (ModularGroup.S)⁻¹ := by
    intro δ
    obtain ⟨c, hcR, hc⟩ := hP_S δ
    exact ⟨c, hcR, by rw [S_inv_eq_neg_S, slash_neg_even, hc]⟩
  have hP_T : P ModularGroup.T := by
    intro δ
    refine ⟨fun δ' ↦ if δ' = δ then hEven.discriminantQuadraticChar δ else 0, fun δ' ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [ZLattice.IsEven.discriminantQuadraticChar_apply]
        exact intLocalizedSubring_of_isIntegral (isIntegral_expCircle _)
      · exact R.zero_mem
    · rw [hEven.thetaCosetClass_slash_T]
      simp
  have hP_T_inv : P (ModularGroup.T)⁻¹ := by
    intro δ
    refine ⟨fun δ' ↦ if δ' = δ then (hEven.discriminantQuadraticChar δ)⁻¹ else 0, fun δ' ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [ZLattice.IsEven.discriminantQuadraticChar_apply, inv_expCircle_eq]
        exact intLocalizedSubring_of_isIntegral (isIntegral_expCircle _)
      · exact R.zero_mem
    · have hTinv := hEven.thetaCosetClass_slash_T_zpow δ 6 (-1)
      rw [zpow_neg_one, zpow_neg_one] at hTinv
      rw [hTinv]
      simp
  have hmem : A ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [_root_.SpecialLinearGroup.SL2Z_generators]
    trivial
  have hQ : P A ∧ P A⁻¹ := by
    refine Subgroup.closure_induction (p := fun B _ ↦ P B ∧ P B⁻¹) ?_ ?_ ?_ ?_ hmem
    · rintro B (rfl | rfl)
      · exact ⟨hP_S, hP_S_inv⟩
      · exact ⟨hP_T, hP_T_inv⟩
    · exact ⟨hP_one, by simpa using hP_one⟩
    · rintro B₁ B₂ _ _ ⟨h1, h1'⟩ ⟨h2, h2'⟩
      exact ⟨hP_mul h1 h2, by rw [mul_inv_rev]; exact hP_mul h2' h1'⟩
    · rintro B _ ⟨h1, h1'⟩
      exact ⟨h1', by simpa using h1⟩
  exact hQ.1 δ

private lemma quotientFunc_HqForm_mem_span {q : ℕ} [NeZero q]
    (c : Q (Gamma0 (4 * q))) :
    ∃ coef : ZLattice.DiscriminantGroup (Lq q) → ℂ,
      (∀ δ, coef δ ∈ intLocalizedSubring (2 * q)) ∧
      SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G (Gamma0 (4 * q))) (HqForm q) c =
        ∑ δ : ZLattice.DiscriminantGroup (Lq q),
          coef δ • ZLattice.thetaCosetClass (Lq q) δ := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  set R := intLocalizedSubring (2 * q)
  refine Quotient.inductionOn c fun ⟨g, hg⟩ ↦ ?_
  obtain ⟨A, rfl⟩ := hg
  have hqfun :
      SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G (Gamma0 (4 * q))) (HqForm q)
        ⟦⟨mapGL ℝ A, ⟨A, rfl⟩⟩⟧ = HqFun q ∣[(6 : ℤ)] A⁻¹ := by
    rw [SlashInvariantForm.quotientFunc_mk]
    change HqFun q ∣[(6 : ℤ)] (mapGL ℝ A)⁻¹ = HqFun q ∣[(6 : ℤ)] A⁻¹
    rw [← map_inv]
    rfl
  rw [hqfun, HqFun, SlashAction.sum_slash]
  have hA := thetaCosetClass_slash_mem_span (q := q) A⁻¹
  choose coefU hcoefU_R hcoefU_eq using hA
  let cls : (Fin 4 → Fin 3 → ZMod q) → ZLattice.DiscriminantGroup (Lq q) :=
    fun U ↦ Submodule.Quotient.mk ⟨cosetVec q U, cosetVec_mem_dual hq U⟩
  refine ⟨fun δ ↦ ∑ U ∈ isoQuadruples q, coefU (cls U) δ,
    fun δ ↦ R.sum_mem fun U _ ↦ hcoefU_R (cls U) δ, ?_⟩
  have hterm : ∀ U ∈ isoQuadruples q,
      ZLattice.thetaCoset (Lq q) (cosetVec q U) ∣[(6 : ℤ)] A⁻¹ =
        ∑ δ : ZLattice.DiscriminantGroup (Lq q),
          coefU (cls U) δ • ZLattice.thetaCosetClass (Lq q) δ := by
    intro U _
    have hmk : ZLattice.thetaCosetClass (Lq q) (cls U) =
        ZLattice.thetaCoset (Lq q) (cosetVec q U) :=
      ZLattice.thetaCosetClass_mk (Lq q) ⟨cosetVec q U, cosetVec_mem_dual hq U⟩
    rw [← hmk]
    exact hcoefU_eq (cls U)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [Finset.sum_smul]

private lemma quotientFunc_HqForm_periodic {q : ℕ} [NeZero q] (c : Q (Gamma0 (4 * q))) :
    Function.Periodic
      (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G (Gamma0 (4 * q))) (HqForm q) c ∘
        UpperHalfPlane.ofComplex)
      ((4 * q : ℕ) : ℝ) := by
  have hEven := isEven_Lq q
  obtain ⟨coef, _, hspan⟩ := quotientFunc_HqForm_mem_span (q := q) c
  rw [hspan]
  intro z
  change (∑ δ : ZLattice.DiscriminantGroup (Lq q),
      coef δ • ZLattice.thetaCosetClass (Lq q) δ)
        (UpperHalfPlane.ofComplex (z + ((4 * q : ℕ) : ℝ))) =
    (∑ δ : ZLattice.DiscriminantGroup (Lq q),
      coef δ • ZLattice.thetaCosetClass (Lq q) δ) (UpperHalfPlane.ofComplex z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1
  have hper := UpperHalfPlane.periodic_comp_ofComplex
    (h := ((4 * q : ℕ) : ℝ))
    (fun τ ↦ by rw [← level_Lq q]; exact hEven.thetaCosetClass_level_vadd δ τ)
  exact hper z

private lemma analyticAt_cuspFunction_finset_sum {ι : Type*} {h : ℝ} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (F i)) 0) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (∑ i ∈ s, F i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : UpperHalfPlane.cuspFunction h (0 : ℍ → ℂ) = Function.const ℂ (0 : ℂ) := by
      ext z; simp [UpperHalfPlane.cuspFunction]
    rw [h0]
    exact analyticAt_const (v := (0 : ℂ)) (x := (0 : ℂ))
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have ha : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (F a)) 0 :=
      hF a (Finset.mem_insert_self a t)
    have ht : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (∑ i ∈ t, F i)) 0 :=
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [UpperHalfPlane.cuspFunction_add ha.continuousAt ht.continuousAt]
    exact ha.add ht

private lemma qExpansion_finset_sum {ι : Type*} {h : ℝ} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (F i)) 0) :
    UpperHalfPlane.qExpansion h (∑ i ∈ s, F i) = ∑ i ∈ s, UpperHalfPlane.qExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UpperHalfPlane.qExpansion_zero]
  | insert a t hat ih =>
    have ha : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (F a)) 0 :=
      hF a (Finset.mem_insert_self a t)
    have ht : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (∑ i ∈ t, F i)) 0 :=
      analyticAt_cuspFunction_finset_sum t F (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hat, UpperHalfPlane.qExpansion_add ha ht, Finset.sum_insert hat,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private lemma quotientFunc_HqForm_qExpansion_mem {q : ℕ} [NeZero q] (c : Q (Gamma0 (4 * q)))
    (n : ℕ) :
    (UpperHalfPlane.qExpansion ((4 * q : ℕ) : ℝ)
      (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G (Gamma0 (4 * q))) (HqForm q) c)).coeff n
      ∈ intLocalizedSubring (2 * q) := by
  have hEven := isEven_Lq q
  obtain ⟨coef, hcoefR, hspan⟩ := quotientFunc_HqForm_mem_span (q := q) c
  rw [hspan]
  have h4q_pos : (0 : ℝ) < ((4 * q : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (NeZero.pos q))
  have han : ∀ δ : ZLattice.DiscriminantGroup (Lq q),
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction ((4 * q : ℕ) : ℝ)
        (ZLattice.thetaCosetClass (Lq q) δ)) 0 := by
    intro δ
    refine UpperHalfPlane.analyticAt_cuspFunction_zero h4q_pos
      (UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
        rw [← level_Lq q]; exact hEven.thetaCosetClass_level_vadd δ τ) ?_ ?_
    · induction δ using Submodule.Quotient.induction_on with
      | H γ =>
        rw [ZLattice.thetaCosetClass_mk]
        exact ZLattice.mdifferentiable_thetaCoset (Lq q) (γ : E12)
    · induction δ using Submodule.Quotient.induction_on with
      | H γ =>
        rw [ZLattice.thetaCosetClass_mk]
        exact ZLattice.isBoundedAtImInfty_thetaCoset (Lq q) (γ : E12)
  have hq_sum : UpperHalfPlane.qExpansion ((4 * q : ℕ) : ℝ)
      (∑ δ : ZLattice.DiscriminantGroup (Lq q),
        coef δ • ZLattice.thetaCosetClass (Lq q) δ) =
      ∑ δ : ZLattice.DiscriminantGroup (Lq q),
        coef δ • UpperHalfPlane.qExpansion ((4 * q : ℕ) : ℝ)
          (ZLattice.thetaCosetClass (Lq q) δ) := by
    rw [qExpansion_finset_sum]
    · refine Finset.sum_congr rfl fun δ _ ↦ UpperHalfPlane.qExpansion_smul (han δ) (coef δ)
    · intro δ _
      rw [UpperHalfPlane.cuspFunction_smul (han δ).continuousAt]
      exact (han δ).const_smul
  rw [hq_sum, map_sum]
  refine (intLocalizedSubring (2 * q)).sum_mem fun δ _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, ← level_Lq q,
    hEven.qExpansion_level_thetaCosetClass_coeff δ n]
  exact (intLocalizedSubring (2 * q)).mul_mem (hcoefR δ)
    (intLocalizedSubring_of_isIntegral (isIntegral_natCast _))

/-! ### Part 4: Exact `q`-expansion of `H_q`, Sturm bound, and non-vanishing of `r3 (q * m)` -/

private def primModSet (q m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (threeSquareFinset (q * m)).filter fun y ↦
    ¬ ((q : ℤ) ∣ y.1 ∧ (q : ℤ) ∣ y.2.1 ∧ (q : ℤ) ∣ y.2.2)

private def aq (q m : ℕ) : ℕ :=
  r3 (q * m) - if q ∣ m then r3 (m / q) else 0

private lemma card_primModSet {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (primModSet q m).card = aq q m := by
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  have hsplit := Finset.card_filter_add_card_filter_not (s := threeSquareFinset (q * m))
    (p := fun y : ℤ × ℤ × ℤ ↦ (q : ℤ) ∣ y.1 ∧ (q : ℤ) ∣ y.2.1 ∧ (q : ℤ) ∣ y.2.2)
  change _ + (primModSet q m).card = (threeSquareFinset (q * m)).card at hsplit
  rw [← r3_def] at hsplit
  have himp :
      ((threeSquareFinset (q * m)).filter
        fun y : ℤ × ℤ × ℤ ↦ (q : ℤ) ∣ y.1 ∧ (q : ℤ) ∣ y.2.1 ∧ (q : ℤ) ∣ y.2.2).card =
      if q ∣ m then r3 (m / q) else 0 := by
    by_cases hqm : q ∣ m
    · rw [ite_eq_left hqm, r3_def]
      obtain ⟨k, rfl⟩ := hqm
      rw [Nat.mul_div_cancel_left k hq]
      refine Finset.card_bij
        (fun y _ ↦ (y.1 / (q : ℤ), y.2.1 / (q : ℤ), y.2.2 / (q : ℤ))) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hsq, h1, h2, h3⟩ := Finset.mem_filter.mp hy
        rw [mem_threeSquareFinset] at hsq ⊢
        obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; obtain ⟨c, hc⟩ := h3
        rw [ha, hb, hc, Int.mul_ediv_cancel_left _ hq0, Int.mul_ediv_cancel_left _ hq0,
          Int.mul_ediv_cancel_left _ hq0]
        rw [ha, hb, hc] at hsq
        have hq2 : (q : ℤ) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) = (q : ℤ) ^ 2 * (k : ℤ) := by
          push_cast at hsq; linarith
        exact mul_left_cancel₀ (pow_ne_zero 2 hq0) hq2
      · intro y₁ hy₁ y₂ hy₂ heq
        obtain ⟨_, h11, h12, h13⟩ := Finset.mem_filter.mp hy₁
        obtain ⟨_, h21, h22, h23⟩ := Finset.mem_filter.mp hy₂
        simp only [Prod.mk.injEq] at heq
        have e1 : y₁.1 = y₂.1 := by
          rw [← Int.mul_ediv_cancel' h11, ← Int.mul_ediv_cancel' h21, heq.1]
        have e2 : y₁.2.1 = y₂.2.1 := by
          rw [← Int.mul_ediv_cancel' h12, ← Int.mul_ediv_cancel' h22, heq.2.1]
        have e3 : y₁.2.2 = y₂.2.2 := by
          rw [← Int.mul_ediv_cancel' h13, ← Int.mul_ediv_cancel' h23, heq.2.2]
        exact Prod.ext e1 (Prod.ext e2 e3)
      · intro z hz
        rw [mem_threeSquareFinset] at hz
        refine ⟨((q : ℤ) * z.1, (q : ℤ) * z.2.1, (q : ℤ) * z.2.2), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_threeSquareFinset]
          refine ⟨?_, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
          push_cast; linear_combination (q : ℤ) ^ 2 * hz
        · simp [Int.mul_ediv_cancel_left _ hq0]
    · rw [ite_eq_right hqm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
      rw [mem_threeSquareFinset, ha, hb, hc] at hy
      have hdvd : (q : ℤ) ∣ (m : ℤ) := by
        refine ⟨a ^ 2 + b ^ 2 + c ^ 2, ?_⟩
        have h1 : (q : ℤ) * (m : ℤ) = (q : ℤ) * ((q : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2)) := by
          push_cast at hy; linarith
        have h2 := mul_left_cancel₀ hq0 h1
        linarith
      exact hqm (Int.natCast_dvd_natCast.mp hdvd)
  rw [aq]; omega

private lemma aq_zero (q : ℕ) (hq : 0 < q) : aq q 0 = 0 := by
  rw [← card_primModSet hq 0, Finset.card_eq_zero, primModSet, Finset.filter_eq_empty_iff]
  intro y hy
  rw [mem_threeSquareFinset] at hy
  push_cast at hy
  have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
  have h2 : y.2.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
  have h3 : y.2.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2.1, sq_nonneg y.2.2]
  simp [h1, h2, h3]

private lemma r3_one : r3 1 = 6 := by
  rw [r3_def]
  have heq : threeSquareFinset 1 =
      {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)} := by
    ext ⟨x, y, z⟩
    simp only [mem_threeSquareFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have h' : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by exact_mod_cast h
      have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hz1 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hz2 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
      interval_cases x <;> interval_cases y <;> interval_cases z <;> omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  rw [heq]; decide

private lemma aq_self {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    aq q q = 6 * (if q % 4 = 1 then q - 1 else q + 1) := by
  rw [aq, ite_eq_left dvd_rfl, Nat.div_self hq.pos, r3_one, ← sq]
  exact r3_prime_sq_sub_six hq hq2

private def comp4 (n : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1)).filter fun m ↦ ∑ t : Fin 4, m t = n

private lemma mem_comp4 {n : ℕ} {m : Fin 4 → ℕ} : m ∈ comp4 n ↔ ∑ t : Fin 4, m t = n := by
  simp only [comp4, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun t ↦ ?_, h⟩⟩
  have hle : m t ≤ ∑ s : Fin 4, m s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  omega

private def tripleCoord (y : ℤ × ℤ × ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => y.1
  | ⟨1, _⟩ => y.2.1
  | ⟨2, _⟩ => y.2.2

private lemma sum_sq_tripleCoord (y : ℤ × ℤ × ℤ) :
    ∑ j : Fin 3, tripleCoord y j ^ 2 = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 := by
  rw [Fin.sum_univ_three]; rfl

private lemma qExpansion_HqForm_coeff {q : ℕ} [NeZero q] (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (HqForm q)).coeff n =
      ((∑ m ∈ comp4 n, ∏ t : Fin 4, aq q (m t) : ℕ) : ℂ) := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  have hqpos : 0 < q := NeZero.pos q
  have hq0 : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq
  have han : ∀ U ∈ isoQuadruples q,
      AnalyticAt ℂ
        (UpperHalfPlane.cuspFunction 1 (ZLattice.thetaCoset (Lq q) (cosetVec q U))) 0 := by
    intro U hU
    exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (UpperHalfPlane.periodic_comp_ofComplex
        (ZLattice.thetaCoset_vadd_eq_self (Lq q) (cosetVec q U)
          (fun _ hw ↦ exists_norm_sq_cosetVec_add_eq hU hw)))
      (ZLattice.mdifferentiable_thetaCoset (Lq q) (cosetVec q U))
      (ZLattice.isBoundedAtImInfty_thetaCoset (Lq q) (cosetVec q U))
  have hqsum : (UpperHalfPlane.qExpansion 1 (HqForm q)).coeff n =
      ((∑ U ∈ isoQuadruples q,
        ZLattice.cosetRepresentationNumber (Lq q) (cosetVec q U) (2 * n) : ℕ) : ℂ) := by
    change (UpperHalfPlane.qExpansion 1 (HqFun q)).coeff n = _
    rw [HqFun, qExpansion_finset_sum _ _ han, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    simpa using ZLattice.qExpansion_thetaCoset_coeff (L := Lq q) (γ := cosetVec q U)
      one_pos (fun _ hw ↦ exists_norm_sq_cosetVec_add_eq hU hw) n
  rw [hqsum]
  congr 1
  -- Biject the disjoint union of coset shells with `TotSet`.
  set TotSet : Finset (Σ _ : Fin 4 → ℕ, Fin 4 → ℤ × ℤ × ℤ) :=
    (comp4 n).sigma fun m ↦ Fintype.piFinset fun t : Fin 4 ↦ primModSet q (m t)
  have hTot_card : TotSet.card = ∑ m ∈ comp4 n, ∏ t : Fin 4, aq q (m t) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun t _ ↦ card_primModSet hqpos (m t)
  rw [← hTot_card]
  let redU : (Σ _ : Fin 4 → ℕ, Fin 4 → ℤ × ℤ × ℤ) → (Fin 4 → Fin 3 → ZMod q) :=
    fun p t j ↦ (tripleCoord (p.2 t) j : ZMod q)
  have hTot_part : TotSet.card =
      ∑ U ∈ isoQuadruples q, (TotSet.filter fun p ↦ redU p = U).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hp ↦ ⟨redU p, ?_, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      rw [isoQuadruples, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun t ↦ ?_⟩
      have hpt : p.2 t ∈ primModSet q (p.1 t) :=
        Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hp).2 t
      obtain ⟨hsq, hndvd⟩ := Finset.mem_filter.mp hpt
      rw [mem_threeSquareFinset] at hsq
      rw [isoTriples, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro h0
        apply hndvd
        have c0 : ((p.2 t).1 : ZMod q) = 0 := congrFun h0 0
        have c1 : ((p.2 t).2.1 : ZMod q) = 0 := congrFun h0 1
        have c2 : ((p.2 t).2.2 : ZMod q) = 0 := congrFun h0 2
        exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp c0,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp c1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp c2⟩
      · have hsum : ∑ j : Fin 3, (tripleCoord (p.2 t) j : ZMod q) ^ 2 =
            (((p.2 t).1 ^ 2 + (p.2 t).2.1 ^ 2 + (p.2 t).2.2 ^ 2 : ℤ) : ZMod q) := by
          rw [Fin.sum_univ_three]; push_cast; rfl
        rw [show (∑ j : Fin 3, redU p t j ^ 2) =
            ∑ j : Fin 3, (tripleCoord (p.2 t) j : ZMod q) ^ 2 from rfl, hsum, hsq]
        simp
    · intro U₁ _ U₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hTot_part]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [ZLattice.cosetRepresentationNumber_def]
  let φ : (Σ _ : Fin 4 → ℕ, Fin 4 → ℤ × ℤ × ℤ) → E12 := fun p ↦
    √((2 * q : ℕ) : ℝ) • vecInt fun i ↦
      (tripleCoord (p.2 (idxEquiv.symm i).1) (idxEquiv.symm i).2 -
        ((U (idxEquiv.symm i).1 (idxEquiv.symm i).2).val : ℤ)) / (q : ℤ)
  have hbij : Set.BijOn φ ((TotSet.filter fun p ↦ redU p = U) : Set _)
      (ZLattice.cosetShell (Lq q) (cosetVec q U) (2 * n)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hpTot, hpU⟩ := hp
      obtain ⟨hm, hy⟩ := Finset.mem_sigma.mp hpTot
      rw [ZLattice.mem_cosetShell]
      refine ⟨Submodule.smul_mem_pointwise_smul _ _ _ (vecInt_mem_L0 _), ?_⟩
      rw [norm_sq_cosetVec_add_vecInt]
      have hcoord : ∀ t j,
          ((U t j).val : ℤ) + (q : ℤ) *
            ((tripleCoord (p.2 t) j - ((U t j).val : ℤ)) / (q : ℤ)) =
            tripleCoord (p.2 t) j := by
        intro t j
        have hdvd : (q : ℤ) ∣ tripleCoord (p.2 t) j - ((U t j).val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have htj := congrFun (congrFun hpU t) j
          simp [redU, htj]
        linarith [Int.mul_ediv_cancel' hdvd]
      let xVec : Fin 12 → ℤ := fun i ↦
        (tripleCoord (p.2 (idxEquiv.symm i).1) (idxEquiv.symm i).2 -
          ((U (idxEquiv.symm i).1 (idxEquiv.symm i).2).val : ℤ)) / (q : ℤ)
      have hsum_eq : ∑ t : Fin 4, ∑ j : Fin 3,
          (((U t j).val : ℤ) + (q : ℤ) * xVec (idxEquiv (t, j)) : ℝ) ^ 2 =
          (q : ℝ) * (n : ℝ) := by
        have hinner : ∀ t : Fin 4, ∑ j : Fin 3,
            (((U t j).val : ℤ) + (q : ℤ) * xVec (idxEquiv (t, j)) : ℝ) ^ 2 =
            (q : ℝ) * (p.1 t : ℝ) := by
          intro t
          have hsq := mem_threeSquareFinset.mp
            (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy t)).1
          have hterms : ∀ j : Fin 3,
              (((U t j).val : ℤ) + (q : ℤ) * xVec (idxEquiv (t, j)) : ℝ) =
              (tripleCoord (p.2 t) j : ℝ) := by
            intro j
            have hZ : ((U t j).val : ℤ) + (q : ℤ) * xVec (idxEquiv (t, j)) =
                tripleCoord (p.2 t) j := by
              simpa only [xVec, Equiv.symm_apply_apply] using hcoord t j
            have hR := congrArg (Int.cast (R := ℝ)) hZ
            simpa using hR
          simp_rw [hterms]
          have hcast : ((∑ j : Fin 3, tripleCoord (p.2 t) j ^ 2 : ℤ) : ℝ) =
              ((q * p.1 t : ℕ) : ℝ) := by
            rw [sum_sq_tripleCoord, hsq]; push_cast; rfl
          simpa using hcast
        simp_rw [hinner, ← Finset.mul_sum]
        have hsum_m : (∑ t : Fin 4, (p.1 t : ℝ)) = (n : ℝ) := by
          exact_mod_cast mem_comp4.mp hm
        rw [hsum_m]
      change (2 / (q : ℝ)) *
          (∑ t : Fin 4, ∑ j : Fin 3,
            (((U t j).val : ℤ) + (q : ℤ) * xVec (idxEquiv (t, j)) : ℝ) ^ 2) = 2 * (n : ℝ)
      rw [hsum_eq]
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      field_simp [hqR]
    · intro p₁ hp₁ p₂ hp₂ hφ
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hs : √((2 * q : ℕ) : ℝ) ≠ 0 := (neZero_sqrt_two_mul hq).ne
      have hv := vecInt_injective (smul_right_injective E12 hs hφ)
      have hy_eq : p₁.2 = p₂.2 := by
        have hc : ∀ t j, tripleCoord (p₁.2 t) j = tripleCoord (p₂.2 t) j := by
          intro t j
          have hi := congrFun hv (idxEquiv (t, j))
          simp only [Equiv.symm_apply_apply] at hi
          have hd1 : (q : ℤ) ∣ tripleCoord (p₁.2 t) j - ((U t j).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp [← congrFun (congrFun hp₁.2 t) j, redU]
          have hd2 : (q : ℤ) ∣ tripleCoord (p₂.2 t) j - ((U t j).val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp [← congrFun (congrFun hp₂.2 t) j, redU]
          linarith [Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2,
            congrArg (fun z : ℤ ↦ (q : ℤ) * z) hi]
        ext t
        · exact hc t 0
        · exact hc t 1
        · exact hc t 2
      have hm_eq : p₁.1 = p₂.1 := by
        ext t
        have hsq1 := mem_threeSquareFinset.mp
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hp₁.1).2 t)).1
        have hsq2 := mem_threeSquareFinset.mp
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hp₂.1).2 t)).1
        rw [hy_eq] at hsq1
        have hmul : q * p₁.1 t = q * p₂.1 t := by exact_mod_cast hsq1.symm.trans hsq2
        exact Nat.eq_of_mul_eq_mul_left hqpos hmul
      cases p₁; cases p₂; simp only at hm_eq hy_eq; subst hm_eq; subst hy_eq; rfl
    · intro w hw
      obtain ⟨hwL, hwnorm⟩ := ZLattice.mem_cosetShell.mp hw
      rw [Lq, Submodule.mem_smul_pointwise_iff_exists] at hwL
      obtain ⟨v, hvL0, rfl⟩ := hwL
      obtain ⟨x, rfl⟩ := (mem_L0_iff v).mp hvL0
      let y : Fin 4 → ℤ × ℤ × ℤ := fun t ↦
        (((U t 0).val : ℤ) + (q : ℤ) * x (idxEquiv (t, 0)),
         ((U t 1).val : ℤ) + (q : ℤ) * x (idxEquiv (t, 1)),
         ((U t 2).val : ℤ) + (q : ℤ) * x (idxEquiv (t, 2)))
      have hcoord : ∀ t j, tripleCoord (y t) j =
          ((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j)) := by
        intro t j; fin_cases j <;> rfl
      have hdiv_sq : ∀ t, (q : ℤ) ∣ (y t).1 ^ 2 + (y t).2.1 ^ 2 + (y t).2.2 ^ 2 := by
        intro t
        rw [← sum_sq_tripleCoord]
        refine dvd_sum_sq_of_mem_isoTriples ((Finset.mem_filter.mp hU).2 t) _ fun j ↦ ?_
        rw [hcoord]; simp
      let m : Fin 4 → ℕ := fun t ↦ (((y t).1 ^ 2 + (y t).2.1 ^ 2 + (y t).2.2 ^ 2) / (q : ℤ)).toNat
      have hm_eq : ∀ t, (y t).1 ^ 2 + (y t).2.1 ^ 2 + (y t).2.2 ^ 2 = ((q * m t : ℕ) : ℤ) := by
        intro t
        have hnn : 0 ≤ (y t).1 ^ 2 + (y t).2.1 ^ 2 + (y t).2.2 ^ 2 := by positivity
        have hqnn : 0 ≤ ((y t).1 ^ 2 + (y t).2.1 ^ 2 + (y t).2.2 ^ 2) / (q : ℤ) :=
          Int.ediv_nonneg hnn (Int.natCast_nonneg q)
        push_cast [m]
        rw [Int.toNat_of_nonneg hqnn, Int.mul_ediv_cancel' (hdiv_sq t)]
      have hmsum : ∑ t : Fin 4, m t = n := by
        rw [norm_sq_cosetVec_add_vecInt] at hwnorm
        have hsum_r : ∑ t : Fin 4, ∑ j : Fin 3,
            (((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j)) : ℝ) ^ 2 =
            (q : ℝ) * ∑ t : Fin 4, (m t : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hterms : ∀ j : Fin 3,
              (((U t j).val : ℤ) + (q : ℤ) * x (idxEquiv (t, j)) : ℝ) =
              (tripleCoord (y t) j : ℝ) := by
            intro j
            have hR := congrArg (Int.cast (R := ℝ)) (hcoord t j).symm
            simpa using hR
          simp_rw [hterms]
          have hcast : ((∑ j : Fin 3, tripleCoord (y t) j ^ 2 : ℤ) : ℝ) =
              ((q * m t : ℕ) : ℝ) := by
            rw [sum_sq_tripleCoord, hm_eq t]; push_cast; rfl
          simpa using hcast
        rw [hsum_r] at hwnorm
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
        have hEqR : (∑ t : Fin 4, (m t : ℝ)) = (n : ℝ) := by
          field_simp [hqR] at hwnorm; linarith
        exact_mod_cast hEqR
      refine ⟨⟨m, y⟩, ?_, ?_⟩
      · simp only [TotSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, mem_comp4,
          Fintype.mem_piFinset, primModSet, mem_threeSquareFinset]
        refine ⟨⟨hmsum, fun t ↦ ⟨hm_eq t, fun ⟨h1, h2, h3⟩ ↦ ?_⟩⟩, ?_⟩
        · have hUt0 : U t ≠ 0 := (Finset.mem_filter.mp ((Finset.mem_filter.mp hU).2 t)).2.1
          apply hUt0; ext j
          have hj : (tripleCoord (y t) j : ZMod q) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            fin_cases j <;> assumption
          rw [hcoord] at hj
          simpa using hj
        · ext t j; simp [redU, hcoord]
      · dsimp [φ]; congr 1; congr 1; ext i
        rw [hcoord, Equiv.apply_symm_apply, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hq0]
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_congr' (hbij.equiv _)).symm

private lemma index_Gamma0_four_mul_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (Gamma0 (4 * q)).index = 6 * (q + 1) := by
  have hcop : Nat.Coprime 4 q := by
    have h2 : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h ↦
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
    exact h2.pow_left 2
  rw [Gamma0_index_mul_of_coprime hcop]
  have h4 : (Gamma0 4).index = 6 := by
    have := Gamma0_prime_power_index 2 Nat.prime_two 2 (by omega)
    simpa using this
  have hq_idx : (Gamma0 q).index = q + 1 := by
    have := Gamma0_prime_power_index q hq 1 (by omega)
    simpa using this
  rw [h4, hq_idx]

/-- **Kohnen–Ono key non-vanishing lemma**: for primes `p ≥ 5` and `q ≥ 5` with `q ≡ 2 (mod p)`,
there exists `1 ≤ m < q` such that `p ∤ r3 (q * m)`. -/
public theorem exists_ndvd_r3_mul {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q % p = 2 % p) :
    ∃ m : ℕ, 1 ≤ m ∧ m < q ∧ ¬ (p ∣ r3 (q * m)) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero (4 * q) := ⟨by omega⟩
  have hq2 : q ≠ 2 := by omega
  by_contra hall
  push Not at hall
  have haq_dvd : ∀ m < q, p ∣ aq q m := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [aq_zero q hq.pos]; exact dvd_zero p
    · have hndvd : ¬ q ∣ m := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) hm
      rw [aq, ite_eq_right hndvd, Nat.sub_zero]
      exact hall m (by omega) hm
  have hp2q : ¬ p ∣ 2 * q := by
    intro h
    rcases hp.dvd_mul.mp h with h2 | hq'
    · have := Nat.le_of_dvd (by omega) h2; omega
    · have : q % p = 0 := Nat.mod_eq_zero_of_dvd hq'
      have h2p : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
      omega
  obtain ⟨𝔭, h𝔭max, h𝔭int⟩ := exists_maximal_ideal_above_prime hp hp2q
  have h1_per : (1 : ℝ) ∈ (G (Gamma0 (4 * q))).strictPeriods := by
    have hsp := CongruenceSubgroup.strictPeriods_Gamma0 (4 * q)
    change (1 : ℝ) ∈ (Gamma0 (4 * q) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [hsp]
    exact AddSubgroup.mem_zmultiples 1
  have hR1 : ∀ n : ℕ,
      (UpperHalfPlane.qExpansion 1 (HqForm q)).coeff n ∈ intLocalizedSubring (2 * q) := by
    intro n
    rw [qExpansion_HqForm_coeff]
    exact intLocalizedSubring_of_isIntegral (isIntegral_natCast _)
  have hvan : ∀ n ≤ 6 * (Gamma0 (4 * q)).index / 12,
      (⟨(UpperHalfPlane.qExpansion 1 (HqForm q)).coeff n, hR1 n⟩ :
        intLocalizedSubring (2 * q)) ∈ 𝔭 := by
    intro n hn
    rw [index_Gamma0_four_mul_prime hq hq2] at hn
    have hn_lt : n < 4 * q := by omega
    have hdvd_n : p ∣ ∑ m ∈ comp4 n, ∏ t : Fin 4, aq q (m t) := by
      refine Finset.dvd_sum fun m hm ↦ ?_
      have hsum := mem_comp4.mp hm
      have hex : ∃ t : Fin 4, m t < q := by
        by_contra hge
        push Not at hge
        have : 4 * q ≤ ∑ t : Fin 4, m t := by
          rw [Fin.sum_univ_four]
          have h0 := hge 0; have h1 := hge 1; have h2 := hge 2; have h3 := hge 3; omega
        omega
      obtain ⟨t, ht⟩ := hex
      exact dvd_trans (haq_dvd (m t) ht) (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))
    have hval : (⟨(UpperHalfPlane.qExpansion 1 (HqForm q)).coeff n, hR1 n⟩ :
        intLocalizedSubring (2 * q)) =
        ((∑ m ∈ comp4 n, ∏ t : Fin 4, aq q (m t) : ℕ) : ℤ) := by
      apply Subtype.ext
      simpa using qExpansion_HqForm_coeff (q := q) n
    rw [hval, h𝔭int]
    exact Int.natCast_dvd_natCast.mpr hdvd_n
  have hall_mem := sturm_bound_mod (Γ := Gamma0 (4 * q)) (k := 6) (N := 4 * q) (by omega)
    h𝔭max.isPrime (HqForm q) h1_per quotientFunc_HqForm_periodic
    quotientFunc_HqForm_qExpansion_mem hR1 hvan
  have h4q_mem := hall_mem (4 * q)
  have hval4q : (⟨(UpperHalfPlane.qExpansion 1 (HqForm q)).coeff (4 * q), hR1 (4 * q)⟩ :
      intLocalizedSubring (2 * q)) =
      ((∑ m ∈ comp4 (4 * q), ∏ t : Fin 4, aq q (m t) : ℕ) : ℤ) := by
    apply Subtype.ext
    simpa using qExpansion_HqForm_coeff (q := q) (4 * q)
  rw [hval4q, h𝔭int] at h4q_mem
  have hdvd_4q : p ∣ ∑ m ∈ comp4 (4 * q), ∏ t : Fin 4, aq q (m t) :=
    Int.natCast_dvd_natCast.mp h4q_mem
  let m₀ : Fin 4 → ℕ := fun _ ↦ q
  have hm₀ : m₀ ∈ comp4 (4 * q) := mem_comp4.mpr (by simp [m₀])
  rw [← Finset.add_sum_erase _ _ hm₀] at hdvd_4q
  have hdvd_rest : p ∣ ∑ m ∈ (comp4 (4 * q)).erase m₀, ∏ t : Fin 4, aq q (m t) := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    obtain ⟨hne, hm_mem⟩ := Finset.mem_erase.mp hm
    have hsum := mem_comp4.mp hm_mem
    have hex : ∃ t : Fin 4, m t < q := by
      by_contra hge
      push Not at hge
      apply hne
      ext t
      have h0 := hge 0; have h1 := hge 1; have h2 := hge 2; have h3 := hge 3
      rw [Fin.sum_univ_four] at hsum
      fin_cases t <;> dsimp [m₀] <;> omega
    obtain ⟨t, ht⟩ := hex
    exact dvd_trans (haq_dvd (m t) ht) (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))
  have hdvd_pow : p ∣ aq q q ^ 4 := by
    have hprod : ∏ t : Fin 4, aq q (m₀ t) = aq q q ^ 4 := by simp [m₀]
    rw [← hprod]
    exact (Nat.dvd_add_left hdvd_rest).mp hdvd_4q
  have hdvd_aq : p ∣ aq q q := hp.dvd_of_dvd_pow hdvd_pow
  rw [aq_self hq hq2] at hdvd_aq
  rcases hp.dvd_mul.mp hdvd_aq with h6 | hpm
  · have hle : p ≤ 6 := Nat.le_of_dvd (by omega) h6
    have hp56 : p = 5 ∨ p = 6 := by omega
    rcases hp56 with rfl | rfl
    · norm_num at h6
    · exact absurd hp (by decide)
  · have h2p : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
    rw [h2p] at hqp
    split_ifs at hpm with hmod4
    · have h0 : (q - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hpm
      have hqeq : q = (q - 1) + 1 := by omega
      rw [hqeq, Nat.add_mod, h0, zero_add, Nat.mod_mod_of_dvd _ dvd_rfl,
        Nat.mod_eq_of_lt (by omega : 1 < p)] at hqp
      omega
    · have h0 : (q + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hpm
      rw [Nat.add_mod, hqp, Nat.mod_eq_of_lt (by omega : 1 < p),
        Nat.mod_eq_of_lt (by omega : 2 + 1 < p)] at h0
      omega


end TauCeti.KohnenOnoForm
