module

public import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
public import PaperLib.GroupTheory.Index.Commensurable
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticSubgroups
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Rat

/-!
# Borel Rational Commensurator Containment, Real Weak Approximation, and Density

This module proves unconditional commensurator-containment and topological density theorems for
arithmetic subgroups of linear algebraic `ℚ`-groups under standard Lean axioms:

1. **General Borel rational-points commensurator containment**:
   for any finite index type `ι`, any characteristic-zero field `K`, and any subgroup
   `G ≤ GL(ι, K)`, the rational points `G ∩ GL(ι, ℚ)` are contained in the commensurator in `G` of
   the integral points `G ∩ GL(ι, ℤ)`
   (`Matrix.GeneralLinearGroup.ratPoints_le_commensurator_integral_subgroupOf`). Consequently, for
   any Hopf ideal `I` of `O(GL_{n, ℚ})` and any arithmetic subgroup `Γ` of
   `HopfAlgebra.realPointsSubgroup I`, `HopfAlgebra.ratPointsSubgroup I` lies in
   `Subgroup.Commensurable.commensurator Γ`, so density of rational points implies density of the
   commensurator (`HopfAlgebra.dense_commensurator_of_dense_ratPointsSubgroup`).
2. **Unconditional density for `SL_n`**:
   for every finite index type `ι`, `SL(ι, ℚ)` is dense in `SL(ι, ℝ)`
   (`Matrix.SpecialLinearGroup.dense_range_map_ratCast`), whence every arithmetic subgroup of
   `SL(ι, ℝ)` (and of `HopfAlgebra.realPointsSubgroup` for
   `TauCeti.SpecialLinear.definingHopfIdeal ℚ n`) has dense commensurator.
3. **Cayley transform real weak approximation for rational bilinear forms**:
   for any invertible rational matrix `J : Matrix ι ι ℚ`, the special orthogonal/bilinear form
   group `soRatFormGroup J ≤ SL(ι, ℝ)` satisfies real weak approximation on its identity component
   via the Cayley transform `A ↦ (1 + A) (1 - A)⁻¹` from the rational skew subspace
   `soRatFormSkewSubspace J`, yielding density of `commensurator Γ` in `connectedComponent 1` for
   every subgroup `Γ` commensurable with `soRatFormIntSubgroup J`, together with non-degenerate
   witnesses for `SL(2, ℤ)`, Lorentz `SO(1, 2)`, and anisotropic Fuchsian `SO(1, 1, -3)`.

## Source correspondence

* 1-to-1 TeX fragment (`CommensuratorDensity.tex`):
  - `\label{sec:rg-sbc-cd}`: module overview.
  - `\label{thm:rg-sbc-cd-borel-general}`:
    `Matrix.GeneralLinearGroup.finiteIndex_principalCongruenceSubgroupZMod_of_pos`,
    `Matrix.GeneralLinearGroup.ratPoints_le_commensurator_integral_subgroupOf`.
  - `\label{def:rg-sbc-cd-hopf-rat}` and `\label{thm:rg-sbc-cd-hopf-commensurator}`:
    `HopfAlgebra.ratPointsSubgroup`, `HopfAlgebra.ratPointsSubgroup_def`,
    `HopfAlgebra.mem_ratPointsSubgroup_iff`, `HopfAlgebra.integralSubgroup_le_ratPointsSubgroup`,
    `HopfAlgebra.ratPointsSubgroup_le_commensurator_integralSubgroup`,
    `HopfAlgebra.ratPointsSubgroup_le_commensurator_of_isArithmeticSubgroupOf`,
    `HopfAlgebra.dense_commensurator_of_dense_ratPointsSubgroup`.
  - `\label{thm:rg-sbc-cd-sl-dense}`:
    `Matrix.SpecialLinearGroup.dense_range_map_ratCast`,
    `Matrix.SpecialLinearGroup.range_map_ratCast_le_commensurator_of_isArithmeticSubgroup`,
    `Matrix.SpecialLinearGroup.dense_commensurator_of_isArithmeticSubgroup`,
    `HopfAlgebra.realPointsSubgroup_specialLinear`,
    `HopfAlgebra.dense_ratPointsSubgroup_specialLinear`,
    `Matrix.SpecialLinearGroup.dense_commensurator_of_isArithmeticSubgroupOf_specialLinear`.
  - `\label{def:rg-sbc-cd-so-form}`, `\label{prop:rg-sbc-cd-cayley}`,
    `\label{thm:rg-sbc-cd-so-weak-approx}`, and `\label{ex:rg-sbc-cd-witnesses}`:
    `Matrix.SpecialLinearGroup.soRatFormGroup`, `Matrix.SpecialLinearGroup.soRatFormGroup_def`,
    `Matrix.SpecialLinearGroup.mem_soRatFormGroup_iff`,
    `Matrix.SpecialLinearGroup.isClosed_soRatFormGroup`,
    `Matrix.SpecialLinearGroup.soRatFormRatSubgroup`,
    `Matrix.SpecialLinearGroup.soRatFormRatSubgroup_def`,
    `Matrix.SpecialLinearGroup.mem_soRatFormRatSubgroup_iff`,
    `Matrix.SpecialLinearGroup.soRatFormIntSubgroup`,
    `Matrix.SpecialLinearGroup.soRatFormIntSubgroup_def`,
    `Matrix.SpecialLinearGroup.mem_soRatFormIntSubgroup_iff`,
    `Matrix.SpecialLinearGroup.soRatFormIntSubgroup_le_soRatFormRatSubgroup`,
    `Matrix.SpecialLinearGroup.soRatFormRatSubgroup_le_commensurator_soRatFormIntSubgroup`,
    `Matrix.SpecialLinearGroup.soRatFormSkewSubspace`,
    `Matrix.SpecialLinearGroup.soRatFormSkewSubspace_def`,
    `Matrix.SpecialLinearGroup.mem_soRatFormSkewSubspace_iff`,
    `Matrix.SpecialLinearGroup.cayleyTransform`, `Matrix.SpecialLinearGroup.cayleyTransform_def`,
    `Matrix.SpecialLinearGroup.det_cayleyTransform_eq_one`,
    `Matrix.SpecialLinearGroup.cayleyTransform_mem_soRatFormGroup`,
    `Matrix.SpecialLinearGroup.cayleyTransform_rat_mem_soRatFormRatSubgroup`,
    `Matrix.SpecialLinearGroup.invCayleyTransform_mem_soRatFormSkewSubspace`,
    `Matrix.SpecialLinearGroup.isUnit_det_one_sub_invCayleyTransform`,
    `Matrix.SpecialLinearGroup.cayleyTransform_invCayleyTransform`,
    `Matrix.SpecialLinearGroup.dense_rat_soRatFormSkewSubspace`,
    `Matrix.SpecialLinearGroup.mem_closure_soRatFormRatSubgroup_of_isUnit_det_one_add`,
    `Matrix.SpecialLinearGroup.connectedComponent_one_subset_closure_soRatFormRatSubgroup`,
    `Matrix.SpecialLinearGroup.connectedComponent_one_subset_closure_commensurator_soRatForm`,
    `Matrix.SpecialLinearGroup.sl2_commensurator_dense_witness`,
    `Matrix.SpecialLinearGroup.lorentz_so12_commensurator_witness`.
-/

public section

open Finset Matrix Topology
open scoped Pointwise

/-! ### 1. General Borel rational-points commensurator containment -/

namespace PaperLib.Matrix.GeneralLinearGroup

open _root_.Matrix.GeneralLinearGroup

section CongruenceBorel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every positive level `N > 0`, `principalCongruenceSubgroupZMod ι N` has finite index in
`GL(ι, ℤ)`. -/
theorem finiteIndex_principalCongruenceSubgroupZMod_of_pos {N : ℕ} (hN : 0 < N) :
    (principalCongruenceSubgroupZMod ι N).FiniteIndex := by
  have : NeZero N := ⟨hN.ne'⟩
  infer_instance

private lemma exists_nat_ne_zero_rat_matrix_eq (A : Matrix ι ι ℚ) :
    ∃ (D : ℕ) (P : Matrix ι ι ℤ),
      D ≠ 0 ∧ (Int.castRingHom ℚ).mapMatrix P = (D : ℚ) • A := by
  set D : ℕ := ∏ p : ι × ι, (A p.1 p.2).den with hD
  have hmem : ∀ i j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * A i j := fun i j ↦ by
    obtain ⟨k, hk⟩ : (A i j).den ∣ D := hD ▸
      Finset.dvd_prod_of_mem (fun p : ι × ι ↦ (A p.1 p.2).den) (mem_univ (i, j))
    refine ⟨(k : ℤ) * (A i j).num, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul, mul_comm ((A i j).den : ℚ), mul_assoc,
      mul_comm _ (A i j), Rat.mul_den_eq_num]
  choose P hP using hmem
  refine ⟨D, Matrix.of P, (Finset.prod_pos fun p _ ↦ (A p.1 p.2).den_pos).ne', ?_⟩
  exact Matrix.ext fun i j ↦ by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,
      Matrix.smul_apply, smul_eq_mul, hP i j]

private lemma mapMatrix_conj_congruence_eq {D₁ D₂ : ℕ} {q : GL ι ℚ} {P₁ P₂ : Matrix ι ι ℤ}
    (hP₁ : (Int.castRingHom ℚ).mapMatrix P₁ = (D₁ : ℚ) • (q : Matrix ι ι ℚ))
    (hP₂ : (Int.castRingHom ℚ).mapMatrix P₂ = (D₂ : ℚ) • (↑q⁻¹ : Matrix ι ι ℚ))
    {u : GL ι ℤ} (hu : u ∈ principalCongruenceSubgroupZMod ι (D₁ * D₂)) :
    let B : Matrix ι ι ℤ := fun i j ↦
      ((u : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) / ((D₁ * D₂ : ℕ) : ℤ)
    (Int.castRingHom ℚ).mapMatrix (1 + P₁ * B * P₂) =
      (q : Matrix ι ι ℚ) * (Int.castRingHom ℚ).mapMatrix (u : Matrix ι ι ℤ) *
        (↑q⁻¹ : Matrix ι ι ℚ) := by
  intro B
  have hu_eq : (Int.castRingHom ℚ).mapMatrix (u : Matrix ι ι ℤ) =
      1 + ((D₁ : ℚ) * (D₂ : ℚ)) • (Int.castRingHom ℚ).mapMatrix B := by
    refine Matrix.ext fun i j ↦ ?_
    have hij_int : (u : Matrix ι ι ℤ) i j =
        (1 : Matrix ι ι ℤ) i j + ((D₁ * D₂ : ℕ) : ℤ) * B i j := by
      have hdvd := mem_principalCongruenceSubgroupZMod_iff_dvd.mp hu i j
      linarith [Int.mul_ediv_cancel' hdvd]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hij_int]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [map_add, map_one, map_mul, map_mul, hP₁, hP₂, hu_eq, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul, Units.mul_inv]
  congr 1
  ext i j
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma isFiniteRelIndex_conj_integral_subgroupOf {K : Type*} [Field K] [CharZero K]
    (G : Subgroup (GL ι K)) {g : G}
    (hg : g ∈ (map (Rat.castHom K) : GL ι ℚ →* GL ι K).range.subgroupOf G) :
    let Γ := (map (Int.castRingHom K) : GL ι ℤ →* GL ι K).range.subgroupOf G
    Γ.IsFiniteRelIndex (MulAut.conj g • Γ) := by
  intro Γ
  obtain ⟨q, hq⟩ := Subgroup.mem_subgroupOf.mp hg
  obtain ⟨D₁, P₁, hD₁, hP₁⟩ := exists_nat_ne_zero_rat_matrix_eq (q : Matrix ι ι ℚ)
  obtain ⟨D₂, P₂, hD₂, hP₂⟩ := exists_nat_ne_zero_rat_matrix_eq (↑q⁻¹ : Matrix ι ι ℚ)
  have : NeZero (D₁ * D₂) := ⟨Nat.mul_ne_zero hD₁ hD₂⟩
  let H₀ : Subgroup (GL ι K) :=
    (principalCongruenceSubgroupZMod ι (D₁ * D₂)).map (map (Int.castRingHom K))
  let K_N : Subgroup G := H₀.subgroupOf G
  have hH₀ : H₀.Commensurable (map (Int.castRingHom K) : GL ι ℤ →* GL ι K).range := by
    simpa only [H₀, MonoidHom.range_eq_map] using
      (Subgroup.Commensurable.top_right_iff.mpr
        (inferInstance : (principalCongruenceSubgroupZMod ι (D₁ * D₂)).FiniteIndex)).map
        (map (Int.castRingHom K))
  have hKN : K_N.Commensurable Γ := hH₀.comap G.subtype
  have hle : MulAut.conj g • K_N ≤ Γ := by
    intro x hx
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply] at hx
    obtain ⟨h₀, hh₀, hmap⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hx)
    have hx_eq : (x : GL ι K) = (g : GL ι K) * map (Int.castRingHom K) h₀ * (g : GL ι K)⁻¹ := by
      have hsub : (g : GL ι K)⁻¹ * (x : GL ι K) * (g : GL ι K) = map (Int.castRingHom K) h₀ := by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hmap.symm
      rw [← hsub]
      group
    let B : Matrix ι ι ℤ := fun i j ↦
      ((h₀ : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) / ((D₁ * D₂ : ℕ) : ℤ)
    let B' : Matrix ι ι ℤ := fun i j ↦
      ((↑h₀⁻¹ : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) / ((D₁ * D₂ : ℕ) : ℤ)
    let M : Matrix ι ι ℤ := 1 + P₁ * B * P₂
    let M' : Matrix ι ι ℤ := 1 + P₁ * B' * P₂
    have hM_rat : (Int.castRingHom ℚ).mapMatrix M =
        (q : Matrix ι ι ℚ) * (Int.castRingHom ℚ).mapMatrix (h₀ : Matrix ι ι ℤ) *
          (↑q⁻¹ : Matrix ι ι ℚ) :=
      mapMatrix_conj_congruence_eq hP₁ hP₂ hh₀
    have hM'_rat : (Int.castRingHom ℚ).mapMatrix M' =
        (q : Matrix ι ι ℚ) * (Int.castRingHom ℚ).mapMatrix (↑h₀⁻¹ : Matrix ι ι ℤ) *
          (↑q⁻¹ : Matrix ι ι ℚ) :=
      mapMatrix_conj_congruence_eq hP₁ hP₂ (inv_mem hh₀)
    have hMM' : M * M' = 1 := by
      refine Matrix.ext fun i j ↦ Int.cast_injective (α := ℚ) ?_
      change ((Int.castRingHom ℚ).mapMatrix (M * M')) i j =
        ((Int.castRingHom ℚ).mapMatrix (1 : Matrix ι ι ℤ)) i j
      rw [map_mul, map_one, hM_rat, hM'_rat]
      have hprod : ((q : Matrix ι ι ℚ) * (Int.castRingHom ℚ).mapMatrix (h₀ : Matrix ι ι ℤ) *
          (↑q⁻¹ : Matrix ι ι ℚ)) * ((q : Matrix ι ι ℚ) *
          (Int.castRingHom ℚ).mapMatrix (↑h₀⁻¹ : Matrix ι ι ℤ) * (↑q⁻¹ : Matrix ι ι ℚ)) = 1 := by
        calc _ = (q : Matrix ι ι ℚ) * (Int.castRingHom ℚ).mapMatrix (h₀ : Matrix ι ι ℤ) *
              ((↑q⁻¹ : Matrix ι ι ℚ) * (q : Matrix ι ι ℚ)) *
              (Int.castRingHom ℚ).mapMatrix (↑h₀⁻¹ : Matrix ι ι ℤ) * (↑q⁻¹ : Matrix ι ι ℚ) := by
                simp only [Matrix.mul_assoc]
          _ = (q : Matrix ι ι ℚ) * ((Int.castRingHom ℚ).mapMatrix (h₀ : Matrix ι ι ℤ) *
              (Int.castRingHom ℚ).mapMatrix (↑h₀⁻¹ : Matrix ι ι ℤ)) * (↑q⁻¹ : Matrix ι ι ℚ) := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (q : Matrix ι ι ℚ) * (↑q⁻¹ : Matrix ι ι ℚ) := by
                rw [← map_mul, Units.mul_inv, map_one, Matrix.mul_one]
          _ = 1 := Units.mul_inv q
      rw [hprod]
    have hM'M : M' * M = 1 := by
      refine Matrix.ext fun i j ↦ Int.cast_injective (α := ℚ) ?_
      change ((Int.castRingHom ℚ).mapMatrix (M' * M)) i j =
        ((Int.castRingHom ℚ).mapMatrix (1 : Matrix ι ι ℤ)) i j
      rw [map_mul, map_one, hM'_rat, hM_rat]
      have hprod : ((q : Matrix ι ι ℚ) * (Int.castRingHom ℚ).mapMatrix (↑h₀⁻¹ : Matrix ι ι ℤ) *
          (↑q⁻¹ : Matrix ι ι ℚ)) * ((q : Matrix ι ι ℚ) *
          (Int.castRingHom ℚ).mapMatrix (h₀ : Matrix ι ι ℤ) * (↑q⁻¹ : Matrix ι ι ℚ)) = 1 := by
        calc _ = (q : Matrix ι ι ℚ) * (Int.castRingHom ℚ).mapMatrix (↑h₀⁻¹ : Matrix ι ι ℤ) *
              ((↑q⁻¹ : Matrix ι ι ℚ) * (q : Matrix ι ι ℚ)) *
              (Int.castRingHom ℚ).mapMatrix (h₀ : Matrix ι ι ℤ) * (↑q⁻¹ : Matrix ι ι ℚ) := by
                simp only [Matrix.mul_assoc]
          _ = (q : Matrix ι ι ℚ) * ((Int.castRingHom ℚ).mapMatrix (↑h₀⁻¹ : Matrix ι ι ℤ) *
              (Int.castRingHom ℚ).mapMatrix (h₀ : Matrix ι ι ℤ)) * (↑q⁻¹ : Matrix ι ι ℚ) := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (q : Matrix ι ι ℚ) * (↑q⁻¹ : Matrix ι ι ℚ) := by
                rw [← map_mul, Units.inv_mul, map_one, Matrix.mul_one]
          _ = 1 := Units.mul_inv q
      rw [hprod]
    refine Subgroup.mem_subgroupOf.mpr ⟨⟨M, M', hMM', hM'M⟩, ?_⟩
    refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
    have hK_eq : ((Rat.castHom K).mapMatrix ((Int.castRingHom ℚ).mapMatrix M)) i j =
        ((x : GL ι K) : Matrix ι ι K) i j := by
      rw [hM_rat, map_mul, map_mul, hx_eq, GeneralLinearGroup.coe_mul,
        GeneralLinearGroup.coe_mul, ← hq, ← map_inv]
      have hcomp : ∀ (A : Matrix ι ι ℤ),
          (Rat.castHom K).mapMatrix ((Int.castRingHom ℚ).mapMatrix A) =
            (Int.castRingHom K).mapMatrix A := fun A ↦ by
        ext a b; simp [RingHom.mapMatrix_apply]
      rw [hcomp]
      rfl
    simpa [RingHom.mapMatrix_apply] using hK_eq
  have := (hKN.smul (MulAut.conj g)).1
  exact Subgroup.isFiniteRelIndex_of_le_left (MulAut.conj g • Γ) hle

/-- **General Borel rational-points commensurator containment**: for any subgroup `G ≤ GL(ι, K)`
over a characteristic-zero field `K`, the rational subgroup `G ∩ GL(ι, ℚ)` is contained in the
commensurator in `G` of the integral subgroup `G ∩ GL(ι, ℤ)`. -/
theorem ratPoints_le_commensurator_integral_subgroupOf {K : Type*} [Field K] [CharZero K]
    (G : Subgroup (GL ι K)) :
    (map (Rat.castHom K) : GL ι ℚ →* GL ι K).range.subgroupOf G ≤
      Subgroup.Commensurable.commensurator
        ((map (Int.castRingHom K) : GL ι ℤ →* GL ι K).range.subgroupOf G) := by
  intro g hg
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  let Γ := (map (Int.castRingHom K) : GL ι ℤ →* GL ι K).range.subgroupOf G
  have h1 : Γ.IsFiniteRelIndex (MulAut.conj g • Γ) :=
    isFiniteRelIndex_conj_integral_subgroupOf G hg
  have h2 := Subgroup.IsFiniteRelIndex.map (MulAut.conj g).toMonoidHom
    (isFiniteRelIndex_conj_integral_subgroupOf G (inv_mem hg))
  change (MulAut.conj g • Γ).IsFiniteRelIndex (MulAut.conj g • (MulAut.conj g⁻¹ • Γ)) at h2
  rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h2
  exact ⟨h2, h1⟩

end CongruenceBorel

end PaperLib.Matrix.GeneralLinearGroup

namespace PaperLib.HopfAlgebra

open PaperLib _root_.HopfAlgebra

section RatPoints

variable {n : ℕ} (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))

/-- The `ℚ`-rational subgroup `G(ℝ) ∩ GL_n(ℚ)` inside `↥(realPointsSubgroup I)`. -/
noncomputable def ratPointsSubgroup : Subgroup ↥(realPointsSubgroup I) :=
  (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)).range.subgroupOf (realPointsSubgroup I)

/-- Unfolding of `ratPointsSubgroup I`. -/
theorem ratPointsSubgroup_def :
    ratPointsSubgroup I =
      (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)).range.subgroupOf
        (realPointsSubgroup I) := by rfl

/-- `g ∈ ratPointsSubgroup I` iff `(g : GL(Fin n, ℝ))` lies in the image of `GL(Fin n, ℚ)`. -/
@[simp, grind =]
theorem mem_ratPointsSubgroup_iff {I : TauCeti.HopfIdeal ℚ
    (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)} {g : ↥(realPointsSubgroup I)} :
    g ∈ ratPointsSubgroup I ↔
      (g : Matrix.GeneralLinearGroup (Fin n) ℝ) ∈
        (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)).range := by rfl

/-- Every integral point of `realPointsSubgroup I` is a rational point. -/
theorem integralSubgroup_le_ratPointsSubgroup :
    integralSubgroup I ≤ ratPointsSubgroup I := by
  intro g hg
  rw [mem_integralSubgroup_iff] at hg
  rw [mem_ratPointsSubgroup_iff]
  obtain ⟨g₀, hg₀⟩ := hg
  refine ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) g₀, ?_⟩
  rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
    ext; simp
  rw [hcomp, hg₀]

/-- `ratPointsSubgroup I` is contained in the commensurator of `integralSubgroup I`. -/
theorem ratPointsSubgroup_le_commensurator_integralSubgroup :
    ratPointsSubgroup I ≤ Subgroup.Commensurable.commensurator (integralSubgroup I) := by
  rw [ratPointsSubgroup_def, integralSubgroup_def]
  exact Matrix.GeneralLinearGroup.ratPoints_le_commensurator_integral_subgroupOf
    (realPointsSubgroup I)

/-- For every arithmetic subgroup `Γ` of `realPointsSubgroup I`, `ratPointsSubgroup I` lies in
`Subgroup.Commensurable.commensurator Γ`. -/
theorem ratPointsSubgroup_le_commensurator_of_isArithmeticSubgroupOf
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    {Γ : Subgroup ↥(realPointsSubgroup I)} (hΓ : IsArithmeticSubgroupOf I Γ) :
    ratPointsSubgroup I ≤ Subgroup.Commensurable.commensurator Γ := by
  rw [Subgroup.Commensurable.eq (isArithmeticSubgroupOf_iff.mp hΓ)]
  exact ratPointsSubgroup_le_commensurator_integralSubgroup I

/-- If `ratPointsSubgroup I` is dense in `↥(realPointsSubgroup I)`, then every arithmetic subgroup
`Γ` of `(n, I)` has dense commensurator. -/
theorem dense_commensurator_of_dense_ratPointsSubgroup
    {I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)}
    {Γ : Subgroup ↥(realPointsSubgroup I)}
    (hQ : Dense (ratPointsSubgroup I : Set ↥(realPointsSubgroup I)))
    (hΓ : IsArithmeticSubgroupOf I Γ) :
    Dense (Subgroup.Commensurable.commensurator Γ : Set ↥(realPointsSubgroup I)) :=
  hQ.mono (SetLike.coe_subset_coe.mpr
    (ratPointsSubgroup_le_commensurator_of_isArithmeticSubgroupOf hΓ))

end RatPoints

end PaperLib.HopfAlgebra

/-! ### 2. Unconditional density of `SL_n(ℚ)` and commensurator density for `SL_n` -/

namespace PaperLib.Matrix.SpecialLinearGroup

open PaperLib _root_.Matrix.SpecialLinearGroup

section DenseRatSL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toGL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : SpecialLinearGroup ι R) :
    GeneralLinearGroup.map f (toGL g) = toGL (map f g) := by
  ext i j
  simp [map_apply_coe]

private lemma continuous_transvection_real {i j : ι} (hij : i ≠ j) :
    Continuous (fun r : ℝ ↦ transvection hij r) := by
  refine isClosedEmbedding_val.isInducing.continuous_iff.mpr ?_
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  have hfun : (fun r : ℝ ↦ (transvection hij r : Matrix ι ι ℝ) p q) =
      fun r : ℝ ↦ (1 : Matrix ι ι ℝ) p q + (if i = p ∧ j = q then r else 0) := by
    ext r
    simp [transvection_coe, Matrix.single_apply]
  change Continuous (fun r : ℝ ↦ (transvection hij r : Matrix ι ι ℝ) p q)
  rw [hfun]
  by_cases hpq : i = p ∧ j = q
  · have h1 : (fun r : ℝ ↦ (1 : Matrix ι ι ℝ) p q + (if i = p ∧ j = q then r else 0)) =
        fun r ↦ (1 : Matrix ι ι ℝ) p q + r := by ext r; simp [hpq]
    rw [h1]
    exact continuous_const.add continuous_id
  · have h0 : (fun r : ℝ ↦ (1 : Matrix ι ι ℝ) p q + (if i = p ∧ j = q then r else 0)) =
        fun _ ↦ (1 : Matrix ι ι ℝ) p q := by ext r; simp [hpq]
    rw [h0]
    exact continuous_const

private lemma transvection_mem_topologicalClosure_rat {i j : ι} (hij : i ≠ j) (a : ℝ) :
    transvection hij a ∈
      (map (Rat.castHom ℝ) :
        SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range.topologicalClosure := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  have hmem : a ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast a
  have hsub : (fun r : ℝ ↦ transvection hij r) '' Set.range (Rat.cast : ℚ → ℝ) ⊆
      ((map (Rat.castHom ℝ) : SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range :
        Set (SpecialLinearGroup ι ℝ)) := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨transvection hij q, Subtype.ext (Matrix.ext fun p r ↦ ?_)⟩
    change ((map (Rat.castHom ℝ) (transvection hij q) : SpecialLinearGroup ι ℝ)
      : Matrix ι ι ℝ) p r =
      (transvection hij (q : ℝ) : Matrix ι ι ℝ) p r
    rw [map_apply_coe]
    simp only [Matrix.map_apply, Rat.coe_castHom, transvection_coe, Matrix.add_apply,
      Matrix.single_apply, Matrix.one_apply]
    split_ifs <;> simp
  exact closure_mono hsub
    (image_closure_subset_closure_image (continuous_transvection_real hij) ⟨a, hmem, rfl⟩)

private lemma diag2n_mem_topologicalClosure_rat {i j : ι} (hij : i ≠ j) {c : ℝ} (hc : c ≠ 0) :
    diag2n hij c hc ∈
      (map (Rat.castHom ℝ) :
        SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range.topologicalClosure := by
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  let f : {x : ℝ // x ≠ 0} → SpecialLinearGroup ι ℝ := fun x ↦ diag2n hij x.1 x.2
  have hf_cont : Continuous f := by
    refine isClosedEmbedding_val.isInducing.continuous_iff.mpr ?_
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    have hfun : (fun x : {x : ℝ // x ≠ 0} ↦ (f x : Matrix ι ι ℝ) p q) =
        fun x ↦ if p = q then (if p = i then x.1 else if p = j then x.1⁻¹ else 1) else 0 := by
      ext x
      simp [f, diag2n_coe, Matrix.diagonal_apply]
    change Continuous (fun x : {x : ℝ // x ≠ 0} ↦ (f x : Matrix ι ι ℝ) p q)
    rw [hfun]
    by_cases hpq : p = q
    · subst hpq
      by_cases hpi : p = i
      · have h1 : (fun x : {x : ℝ // x ≠ 0} ↦ if p = p then
            (if p = i then x.1 else if p = j then x.1⁻¹ else 1) else 0) =
            fun x ↦ x.1 := by ext x; simp [hpi]
        rw [h1]
        exact continuous_subtype_val
      · by_cases hpj : p = j
        · subst hpj
          have h2 : (fun x : {x : ℝ // x ≠ 0} ↦ if p = p then
              (if p = i then x.1 else if p = p then x.1⁻¹ else 1) else 0) =
              fun x ↦ x.1⁻¹ := by ext x; simp [hij.symm]
          rw [h2]
          exact continuous_subtype_val.inv₀ fun x ↦ x.2
        · have h3 : (fun x : {x : ℝ // x ≠ 0} ↦ if p = p then
              (if p = i then x.1 else if p = j then x.1⁻¹ else 1) else 0) =
              fun _ ↦ 1 := by ext x; simp [hpi, hpj]
          rw [h3]
          exact continuous_const
    · have h0 : (fun x : {x : ℝ // x ≠ 0} ↦ if p = q then
          (if p = i then x.1 else if p = j then x.1⁻¹ else 1) else 0) =
          fun _ ↦ 0 := by ext x; simp [hpq]
      rw [h0]
      exact continuous_const
  let S : Set {x : ℝ // x ≠ 0} := {x | ∃ q : ℚ, (q : ℝ) = x.1}
  have hmem : (⟨c, hc⟩ : {x : ℝ // x ≠ 0}) ∈ closure S := by
    rw [mem_closure_iff]
    intro U hU hUc
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    have hopen : IsOpen (V ∩ {x : ℝ | x ≠ 0}) := hV.inter isOpen_ne
    have hne : (V ∩ {x : ℝ | x ≠ 0}).Nonempty := ⟨c, hUc, hc⟩
    obtain ⟨q, hqV, hq0⟩ := Rat.denseRange_cast.exists_mem_open hopen hne
    exact ⟨⟨(q : ℝ), hq0⟩, hqV, ⟨q, rfl⟩⟩
  have hsub : f '' S ⊆
      ((map (Rat.castHom ℝ) : SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range :
        Set (SpecialLinearGroup ι ℝ)) := by
    rintro _ ⟨x, ⟨q, hq⟩, rfl⟩
    have hq0 : q ≠ 0 := fun h0 ↦ x.2 (by rw [← hq, h0, Rat.cast_zero])
    refine ⟨diag2n hij q hq0, Subtype.ext (Matrix.ext fun p r ↦ ?_)⟩
    change ((map (Rat.castHom ℝ) (diag2n hij q hq0) : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) p r =
      (f x : Matrix ι ι ℝ) p r
    rw [map_apply_coe]
    simp only [f, Matrix.map_apply, Rat.coe_castHom, diag2n_coe, Matrix.diagonal_apply]
    split_ifs <;> simp [hq]
  exact closure_mono hsub
    (image_closure_subset_closure_image hf_cont ⟨⟨c, hc⟩, hmem, rfl⟩)

/-- **Density of `SL(ι, ℚ)` in `SL(ι, ℝ)`**: for every finite index type `ι`, the image of
`SL(ι, ℚ)` under `Rat.castHom ℝ` is dense in `SL(ι, ℝ)`. -/
theorem dense_range_map_ratCast :
    Dense ((map (Rat.castHom ℝ) : SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range :
      Set (SpecialLinearGroup ι ℝ)) := by
  intro M
  rw [← Subgroup.topologicalClosure_coe]
  by_cases hsub : Subsingleton ι
  · have hM1 : M = 1 := by
      refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
      have hij : i = j := hsub.elim i j
      subst hij
      have hdet := Matrix.det_eq_elem_of_subsingleton (M : Matrix ι ι ℝ) i
      simpa [Matrix.one_apply] using hdet.symm.trans M.2
    rw [hM1]
    exact one_mem _
  · rw [not_subsingleton_iff_nontrivial] at hsub
    exact diagonal_transvection_induction'
      (fun X ↦ X ∈ (map (Rat.castHom ℝ) :
        SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range.topologicalClosure)
      M
      (fun _ _ hij _ hc ↦ diag2n_mem_topologicalClosure_rat hij hc)
      (fun _ _ hij a ↦ transvection_mem_topologicalClosure_rat hij a)
      (fun _ _ hA hB ↦ mul_mem hA hB)

/-- Over any characteristic-zero field `K`, every arithmetic subgroup `Γ ≤ SL(ι, K)` is
commensurated by the image of `SL(ι, ℚ)`. -/
theorem range_map_ratCast_le_commensurator_of_isArithmeticSubgroup {K : Type*} [Field K]
    [CharZero K] (Γ : Subgroup (SpecialLinearGroup ι K)) [IsArithmeticSubgroup Γ] :
    (map (Rat.castHom K) : SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι K).range ≤
      Subgroup.Commensurable.commensurator Γ := by
  rw [Subgroup.Commensurable.eq (IsArithmeticSubgroup.is_commensurable (Γ := Γ))]
  rintro _ ⟨q, rfl⟩
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  let S₀ : Subgroup (SpecialLinearGroup ι ℚ) := (SpecialLinearGroup.map (Int.castRingHom ℚ)).range
  have hq : q ∈ Subgroup.Commensurable.commensurator S₀ := by
    rw [commensurator_range_map_intCast_rat]
    exact Subgroup.mem_top q
  have hcomm := ((Subgroup.Commensurable.commensurator_mem_iff S₀ q).mp hq).map
    (map (Rat.castHom K))
  have hconj : (MulAut.conj q • S₀).map (map (Rat.castHom K)) =
      MulAut.conj (map (Rat.castHom K) q) • (S₀.map (map (Rat.castHom K))) := by
    change (S₀.map (MulAut.conj q).toMonoidHom).map (map (Rat.castHom K)) =
      (S₀.map (map (Rat.castHom K))).map (MulAut.conj (map (Rat.castHom K) q)).toMonoidHom
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext x
    simp
  have hS : S₀.map (SpecialLinearGroup.map (Rat.castHom K)) =
      (SpecialLinearGroup.map (Int.castRingHom K)).range := by
    rw [← MonoidHom.range_comp]
    congr 1
    ext σ i j
    simp [map_apply_coe]
  rwa [hconj, hS] at hcomm

/-- Every arithmetic subgroup `Γ ≤ SL(ι, ℝ)` has dense commensurator in `SL(ι, ℝ)`. -/
theorem dense_commensurator_of_isArithmeticSubgroup (Γ : Subgroup (SpecialLinearGroup ι ℝ))
    [IsArithmeticSubgroup Γ] :
    Dense (Subgroup.Commensurable.commensurator Γ : Set (SpecialLinearGroup ι ℝ)) :=
  dense_range_map_ratCast.mono
    (SetLike.coe_subset_coe.mpr (range_map_ratCast_le_commensurator_of_isArithmeticSubgroup Γ))

end DenseRatSL

end PaperLib.Matrix.SpecialLinearGroup

namespace PaperLib.HopfAlgebra

open PaperLib _root_.HopfAlgebra

/-- The real points subgroup cut out by `TauCeti.SpecialLinear.definingHopfIdeal ℚ n` is the
determinant-one kernel in `GL(Fin n, ℝ)`. -/
theorem realPointsSubgroup_specialLinear (n : ℕ) :
    realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) =
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) ℝ →* ℝˣ).ker := by
  ext g
  have h := TauCeti.SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one ℚ n
    ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g)
  rw [MulEquiv.apply_symm_apply, TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
  rw [mem_realPointsSubgroup_iff, MonoidHom.mem_ker, ← Units.val_eq_one,
    Matrix.GeneralLinearGroup.val_det_apply]
  exact h

/-- The rational points of `realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n)` are
dense in `↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))`. -/
theorem dense_ratPointsSubgroup_specialLinear (n : ℕ) :
    Dense (ratPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) :
      Set ↥(realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))) := by
  let I := TauCeti.SpecialLinear.definingHopfIdeal ℚ n
  let φ : Matrix.SpecialLinearGroup (Fin n) ℝ → ↥(realPointsSubgroup I) :=
    fun g ↦ ⟨Matrix.SpecialLinearGroup.toGL g, by
      rw [realPointsSubgroup_specialLinear, MonoidHom.mem_ker, ← Units.val_eq_one,
        Matrix.GeneralLinearGroup.val_det_apply]
      exact g.2⟩
  have hφ_cont : Continuous φ :=
    Matrix.SpecialLinearGroup.continuous_toGL.subtype_mk _
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    rw [realPointsSubgroup_specialLinear, MonoidHom.mem_ker, ← Units.val_eq_one,
      Matrix.GeneralLinearGroup.val_det_apply] at hg
    refine ⟨⟨(g : Matrix (Fin n) (Fin n) ℝ), hg⟩, Subtype.ext ?_⟩
    exact Units.ext rfl
  have hsub : φ '' ((Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) :
      Matrix.SpecialLinearGroup (Fin n) ℚ →* Matrix.SpecialLinearGroup (Fin n) ℝ).range :
      Set (Matrix.SpecialLinearGroup (Fin n) ℝ)) ⊆
      (ratPointsSubgroup I : Set ↥(realPointsSubgroup I)) := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨Matrix.SpecialLinearGroup.toGL q, ?_⟩
    exact Matrix.SpecialLinearGroup.toGL_map (Rat.castHom ℝ) q
  have hdense_img : Dense (φ '' ((Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) :
      Matrix.SpecialLinearGroup (Fin n) ℚ →* Matrix.SpecialLinearGroup (Fin n) ℝ).range :
      Set (Matrix.SpecialLinearGroup (Fin n) ℝ))) :=
    hφ_surj.denseRange.dense_image hφ_cont Matrix.SpecialLinearGroup.dense_range_map_ratCast
  exact hdense_img.mono hsub

end PaperLib.HopfAlgebra

namespace PaperLib.Matrix.SpecialLinearGroup

open PaperLib _root_.Matrix.SpecialLinearGroup

/-- Every arithmetic subgroup of `HopfAlgebra.realPointsSubgroup` for
`TauCeti.SpecialLinear.definingHopfIdeal ℚ n` has dense commensurator. -/
theorem dense_commensurator_of_isArithmeticSubgroupOf_specialLinear {n : ℕ}
    {Γ : Subgroup ↥(HopfAlgebra.realPointsSubgroup
      (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))}
    (hΓ : HopfAlgebra.IsArithmeticSubgroupOf (TauCeti.SpecialLinear.definingHopfIdeal ℚ n) Γ) :
    Dense (Subgroup.Commensurable.commensurator Γ :
      Set ↥(HopfAlgebra.realPointsSubgroup (TauCeti.SpecialLinear.definingHopfIdeal ℚ n))) :=
  HopfAlgebra.dense_commensurator_of_dense_ratPointsSubgroup
    (HopfAlgebra.dense_ratPointsSubgroup_specialLinear n) hΓ

end PaperLib.Matrix.SpecialLinearGroup

/-! ### 3. Cayley transform real weak approximation for rational bilinear forms -/

namespace PaperLib.Matrix.SpecialLinearGroup

open PaperLib _root_.Matrix.SpecialLinearGroup

section RatForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real special bilinear-form group `SO(J, ℝ) := {g ∈ SL(ι, ℝ) | gᵀ J_ℝ g = J_ℝ}` attached to
a rational matrix `J : Matrix ι ι ℚ`. -/
noncomputable def soRatFormGroup (J : Matrix ι ι ℚ) : Subgroup (SpecialLinearGroup ι ℝ) where
  carrier := {g | (g : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) * (g : Matrix ι ι ℝ) =
    J.map (Rat.castHom ℝ)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have hmul : ((a * b : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) =
        (a : Matrix ι ι ℝ) * (b : Matrix ι ι ℝ) := coe_mul a b
    change ((a * b : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) *
      ((a * b : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) = J.map (Rat.castHom ℝ)
    rw [hmul, Matrix.transpose_mul]
    calc (b : Matrix ι ι ℝ)ᵀ * (a : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) *
          ((a : Matrix ι ι ℝ) * (b : Matrix ι ι ℝ))
        = (b : Matrix ι ι ℝ)ᵀ *
            ((a : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) * (a : Matrix ι ι ℝ)) *
            (b : Matrix ι ι ℝ) := by simp only [Matrix.mul_assoc]
      _ = (b : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) * (b : Matrix ι ι ℝ) := by rw [ha]
      _ = J.map (Rat.castHom ℝ) := hb
  inv_mem' {a} ha := by
    change ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) *
      ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) = J.map (Rat.castHom ℝ)
    have hmul : (a : Matrix ι ι ℝ) * ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) = 1 := by
      simpa only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] using
        congrArg Subtype.val (mul_inv_cancel a)
    have hmulT : ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ * (a : Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    calc ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) *
          ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)
        = ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ *
            ((a : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) * (a : Matrix ι ι ℝ)) *
            ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) := by rw [ha]
      _ = (((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ * (a : Matrix ι ι ℝ)ᵀ) *
            J.map (Rat.castHom ℝ) *
            ((a : Matrix ι ι ℝ) * ((a⁻¹ : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = J.map (Rat.castHom ℝ) := by rw [hmulT, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Unfolding of the carrier of `soRatFormGroup J`. -/
theorem soRatFormGroup_def (J : Matrix ι ι ℚ) :
    (soRatFormGroup J : Set (SpecialLinearGroup ι ℝ)) =
      {g : SpecialLinearGroup ι ℝ |
        (g : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) * (g : Matrix ι ι ℝ) =
          J.map (Rat.castHom ℝ)} := by rfl

/-- Membership characterization for `soRatFormGroup J`. -/
@[simp, grind =]
theorem mem_soRatFormGroup_iff {J : Matrix ι ι ℚ} {g : SpecialLinearGroup ι ℝ} :
    g ∈ soRatFormGroup J ↔
      (g : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) * (g : Matrix ι ι ℝ) =
        J.map (Rat.castHom ℝ) := by rfl

/-- `soRatFormGroup J` is a closed subgroup of `SL(ι, ℝ)`. -/
theorem isClosed_soRatFormGroup (J : Matrix ι ι ℚ) :
    IsClosed (soRatFormGroup J : Set (SpecialLinearGroup ι ℝ)) := by
  have hcont_val : Continuous (fun g : SpecialLinearGroup ι ℝ ↦ (g : Matrix ι ι ℝ)) :=
    isClosedEmbedding_val.continuous
  have hcont : Continuous (fun g : SpecialLinearGroup ι ℝ ↦
      (g : Matrix ι ι ℝ)ᵀ * J.map (Rat.castHom ℝ) * (g : Matrix ι ι ℝ)) :=
    (hcont_val.matrix_transpose.mul continuous_const).mul hcont_val
  rw [soRatFormGroup_def]
  exact isClosed_singleton.preimage hcont

/-- The rational points subgroup `SO(J, ℚ)` inside `↥(soRatFormGroup J)`. -/
noncomputable def soRatFormRatSubgroup (J : Matrix ι ι ℚ) : Subgroup ↥(soRatFormGroup J) :=
  (map (Rat.castHom ℝ) : SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range.subgroupOf
    (soRatFormGroup J)

/-- Unfolding of `soRatFormRatSubgroup J`. -/
theorem soRatFormRatSubgroup_def (J : Matrix ι ι ℚ) :
    soRatFormRatSubgroup J =
      (map (Rat.castHom ℝ) : SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range.subgroupOf
        (soRatFormGroup J) := by rfl

/-- Membership characterization for `soRatFormRatSubgroup J`. -/
@[simp, grind =]
theorem mem_soRatFormRatSubgroup_iff {J : Matrix ι ι ℚ} {g : ↥(soRatFormGroup J)} :
    g ∈ soRatFormRatSubgroup J ↔
      (g : SpecialLinearGroup ι ℝ) ∈
        (map (Rat.castHom ℝ) : SpecialLinearGroup ι ℚ →* SpecialLinearGroup ι ℝ).range := by rfl

/-- The integral points subgroup `SO(J, ℤ)` inside `↥(soRatFormGroup J)`. -/
noncomputable def soRatFormIntSubgroup (J : Matrix ι ι ℚ) : Subgroup ↥(soRatFormGroup J) :=
  (map (Int.castRingHom ℝ) : SpecialLinearGroup ι ℤ →* SpecialLinearGroup ι ℝ).range.subgroupOf
    (soRatFormGroup J)

/-- Unfolding of `soRatFormIntSubgroup J`. -/
theorem soRatFormIntSubgroup_def (J : Matrix ι ι ℚ) :
    soRatFormIntSubgroup J =
      (map (Int.castRingHom ℝ) : SpecialLinearGroup ι ℤ →* SpecialLinearGroup ι ℝ).range.subgroupOf
        (soRatFormGroup J) := by rfl

/-- Membership characterization for `soRatFormIntSubgroup J`. -/
@[simp, grind =]
theorem mem_soRatFormIntSubgroup_iff {J : Matrix ι ι ℚ} {g : ↥(soRatFormGroup J)} :
    g ∈ soRatFormIntSubgroup J ↔
      (g : SpecialLinearGroup ι ℝ) ∈
        (map (Int.castRingHom ℝ) : SpecialLinearGroup ι ℤ →* SpecialLinearGroup ι ℝ).range := by
  rfl

/-- Every integral element of `soRatFormGroup J` is a rational element. -/
theorem soRatFormIntSubgroup_le_soRatFormRatSubgroup (J : Matrix ι ι ℚ) :
    soRatFormIntSubgroup J ≤ soRatFormRatSubgroup J := by
  rintro g ⟨g₀, hg₀⟩
  refine ⟨map (Int.castRingHom ℚ) g₀, ?_⟩
  rw [← hg₀]
  ext i j
  simp [map_apply_coe]

/-- `soRatFormRatSubgroup J` is contained in the commensurator of `soRatFormIntSubgroup J`. -/
theorem soRatFormRatSubgroup_le_commensurator_soRatFormIntSubgroup (J : Matrix ι ι ℚ) :
    soRatFormRatSubgroup J ≤ Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J) := by
  let G : Subgroup (GL ι ℝ) := (soRatFormGroup J).map toGL
  let e : ↥(soRatFormGroup J) ≃* ↥G :=
    (soRatFormGroup J).equivMapOfInjective toGL toGL_injective
  have hint : (soRatFormIntSubgroup J).map e.toMonoidHom =
      (GeneralLinearGroup.map (Int.castRingHom ℝ) : GL ι ℤ →* GL ι ℝ).range.subgroupOf G := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨g, ⟨g₀, hg₀⟩, hge⟩
      have hx_eq : x = toGL (g : SpecialLinearGroup ι ℝ) :=
        (congrArg Subtype.val hge).symm
      rw [Subgroup.coe_subtype] at hg₀
      rw [hx_eq, ← hg₀, ← toGL_map]
      exact ⟨toGL g₀, rfl⟩
    · rintro ⟨h₀, hh₀⟩
      obtain ⟨g, hg, rfl⟩ := hx
      have hdet_int : (h₀ : Matrix ι ι ℤ).det = 1 := by
        apply Int.cast_injective (α := ℝ)
        have hmap := congrArg (fun u : GL ι ℝ ↦ (u : Matrix ι ι ℝ).det) hh₀
        have h1 : ((GeneralLinearGroup.map (Int.castRingHom ℝ) h₀ : GL ι ℝ) :
            Matrix ι ι ℝ).det = ((h₀ : Matrix ι ι ℤ).det : ℝ) := by
          change ((Int.castRingHom ℝ).mapMatrix (h₀ : Matrix ι ι ℤ)).det = _
          rw [← RingHom.map_det]
          rfl
        rw [h1] at hmap
        simpa using hmap.trans g.2
      let s₀ : SpecialLinearGroup ι ℤ := ⟨(h₀ : Matrix ι ι ℤ), hdet_int⟩
      refine ⟨⟨g, hg⟩, ⟨s₀, ?_⟩, rfl⟩
      refine toGL_injective ?_
      rw [Subgroup.coe_subtype, ← hh₀, ← toGL_map]
      congr 1
      exact Units.ext rfl
  have hrat : (soRatFormRatSubgroup J).map e.toMonoidHom =
      (GeneralLinearGroup.map (Rat.castHom ℝ) : GL ι ℚ →* GL ι ℝ).range.subgroupOf G := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨g, ⟨g₀, hg₀⟩, hge⟩
      have hx_eq : x = toGL (g : SpecialLinearGroup ι ℝ) :=
        (congrArg Subtype.val hge).symm
      rw [Subgroup.coe_subtype] at hg₀
      rw [hx_eq, ← hg₀, ← toGL_map]
      exact ⟨toGL g₀, rfl⟩
    · rintro ⟨h₀, hh₀⟩
      obtain ⟨g, hg, rfl⟩ := hx
      have hdet_rat : (h₀ : Matrix ι ι ℚ).det = 1 := by
        apply Rat.cast_injective (α := ℝ)
        have hmap := congrArg (fun u : GL ι ℝ ↦ (u : Matrix ι ι ℝ).det) hh₀
        have h1 : ((GeneralLinearGroup.map (Rat.castHom ℝ) h₀ : GL ι ℝ) :
            Matrix ι ι ℝ).det = ((h₀ : Matrix ι ι ℚ).det : ℝ) := by
          change ((Rat.castHom ℝ).mapMatrix (h₀ : Matrix ι ι ℚ)).det = _
          rw [← RingHom.map_det]
          rfl
        rw [h1] at hmap
        simpa using hmap.trans g.2
      let s₀ : SpecialLinearGroup ι ℚ := ⟨(h₀ : Matrix ι ι ℚ), hdet_rat⟩
      refine ⟨⟨g, hg⟩, ⟨s₀, ?_⟩, rfl⟩
      refine toGL_injective ?_
      rw [Subgroup.coe_subtype, ← hh₀, ← toGL_map]
      congr 1
      exact Units.ext rfl
  intro g hg
  rw [Subgroup.Commensurable.commensurator_mem_iff,
    ← Subgroup.Commensurable.map_injective_iff (f := e.toMonoidHom) e.injective]
  have hconj : (MulAut.conj g • soRatFormIntSubgroup J).map e.toMonoidHom =
      MulAut.conj (e g) • ((soRatFormIntSubgroup J).map e.toMonoidHom) := by
    change ((soRatFormIntSubgroup J).map (MulAut.conj g).toMonoidHom).map e.toMonoidHom =
      ((soRatFormIntSubgroup J).map e.toMonoidHom).map (MulAut.conj (e g)).toMonoidHom
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext y
    simp
  rw [hconj, hint]
  have heg : e g ∈
      (GeneralLinearGroup.map (Rat.castHom ℝ) : GL ι ℚ →* GL ι ℝ).range.subgroupOf G := by
    rw [← hrat]
    exact ⟨g, hg, rfl⟩
  exact (Subgroup.Commensurable.commensurator_mem_iff _ _).mp
    (GeneralLinearGroup.ratPoints_le_commensurator_integral_subgroupOf G heg)

/-- The real Lie-algebra skew subspace `{A ∈ Mat(ι, ℝ) | Aᵀ J_ℝ + J_ℝ A = 0}` attached to
`J : Matrix ι ι ℚ`. -/
noncomputable def soRatFormSkewSubspace (J : Matrix ι ι ℚ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | Aᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * A = 0}
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * (A + B) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc Aᵀ * J.map (Rat.castHom ℝ) + Bᵀ * J.map (Rat.castHom ℝ) +
          (J.map (Rat.castHom ℝ) * A + J.map (Rat.castHom ℝ) * B)
        = (Aᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * A) +
            (Bᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  zero_mem' := by simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * (c • A) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]

/-- Unfolding of the carrier of `soRatFormSkewSubspace J`. -/
theorem soRatFormSkewSubspace_def (J : Matrix ι ι ℚ) :
    (soRatFormSkewSubspace J : Set (Matrix ι ι ℝ)) =
      {A | Aᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * A = 0} := by rfl

/-- Membership characterization for `soRatFormSkewSubspace J`. -/
@[simp, grind =]
theorem mem_soRatFormSkewSubspace_iff {J : Matrix ι ι ℚ} {A : Matrix ι ι ℝ} :
    A ∈ soRatFormSkewSubspace J ↔
      Aᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * A = 0 := by rfl

/-- The Cayley transform `A ↦ (1 + A) (1 - A)⁻¹` on square matrices over a commutative ring. -/
noncomputable def cayleyTransform {R : Type*} [CommRing R] (A : Matrix ι ι R) : Matrix ι ι R :=
  (1 + A) * (1 - A)⁻¹

/-- Defining formula for `cayleyTransform`. -/
theorem cayleyTransform_def {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    cayleyTransform A = (1 + A) * (1 - A)⁻¹ := by rfl

private lemma commute_one_add_one_sub {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
  noncomm_ring

private lemma det_cayleyTransform_eq_one_ring {R : Type*} [Field R] {J A : Matrix ι ι R}
    (hJ : IsUnit J.det) (hA : A.transpose * J + J * A = 0) (h1A : IsUnit (1 - A).det) :
    (cayleyTransform A).det = 1 := by
  have h1A_eq : (1 + A).transpose * J = J * (1 - A) := by
    have hAtJ : A.transpose * J = -(J * A) := eq_neg_of_add_eq_zero_left hA
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul, hAtJ,
      Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]
  have hdet_eq : (1 + A).det = (1 - A).det := by
    have hmul : (1 + A).det * J.det = (1 - A).det * J.det := by
      calc (1 + A).det * J.det
          = (1 + A).transpose.det * J.det := by rw [Matrix.det_transpose]
        _ = ((1 + A).transpose * J).det := (Matrix.det_mul _ _).symm
        _ = (J * (1 - A)).det := by rw [h1A_eq]
        _ = J.det * (1 - A).det := Matrix.det_mul _ _
        _ = (1 - A).det * J.det := mul_comm _ _
    exact hJ.mul_right_cancel hmul
  rw [cayleyTransform_def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet_eq,
    mul_inv_cancel₀ h1A.ne_zero]

/-- For `A ∈ soRatFormSkewSubspace J` with invertible `1 - A` and invertible `J`,
`cayleyTransform A` has determinant `1`. -/
theorem det_cayleyTransform_eq_one {J : Matrix ι ι ℚ} (hJ : IsUnit J.det)
    {A : Matrix ι ι ℝ} (hA : A ∈ soRatFormSkewSubspace J) (h1A : IsUnit (1 - A).det) :
    (cayleyTransform A).det = 1 := by
  have hJℝ : IsUnit (J.map (Rat.castHom ℝ)).det := by
    rw [← RingHom.mapMatrix_apply, ← (Rat.castHom ℝ).map_det]
    exact hJ.map (Rat.castHom ℝ)
  exact det_cayleyTransform_eq_one_ring hJℝ hA h1A

/-- For `A ∈ soRatFormSkewSubspace J` with invertible `1 - A` and invertible `J`,
`cayleyTransform A` defines an element of `soRatFormGroup J`. -/
theorem cayleyTransform_mem_soRatFormGroup {J : Matrix ι ι ℚ} (hJ : IsUnit J.det)
    {A : Matrix ι ι ℝ} (hA : A ∈ soRatFormSkewSubspace J) (h1A : IsUnit (1 - A).det) :
    (⟨cayleyTransform A, det_cayleyTransform_eq_one hJ hA h1A⟩ : SpecialLinearGroup ι ℝ) ∈
      soRatFormGroup J := by
  let Jℝ := J.map (Rat.castHom ℝ)
  have hAtJ : A.transpose * Jℝ = -(Jℝ * A) := eq_neg_of_add_eq_zero_left hA
  have hplus : (1 + A).transpose * Jℝ = Jℝ * (1 - A) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul, hAtJ,
      Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]
  have hminus : (1 - A).transpose * Jℝ = Jℝ * (1 + A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, hAtJ,
      Matrix.mul_add, Matrix.mul_one, sub_neg_eq_add]
  have hinv_r : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h1A
  have hinvT : (1 - A)⁻¹.transpose * (1 - A).transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv_r, Matrix.transpose_one]
  change (cayleyTransform A).transpose * Jℝ * cayleyTransform A = Jℝ
  rw [cayleyTransform_def, Matrix.transpose_mul]
  calc (1 - A)⁻¹.transpose * (1 + A).transpose * Jℝ * ((1 + A) * (1 - A)⁻¹)
      = (1 - A)⁻¹.transpose * ((1 + A).transpose * Jℝ) * (1 + A) * (1 - A)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (1 - A)⁻¹.transpose * Jℝ * ((1 - A) * (1 + A)) * (1 - A)⁻¹ := by
          rw [hplus]; simp only [Matrix.mul_assoc]
    _ = (1 - A)⁻¹.transpose * Jℝ * ((1 + A) * (1 - A)) * (1 - A)⁻¹ := by
          rw [commute_one_add_one_sub]
    _ = (1 - A)⁻¹.transpose * (Jℝ * (1 + A)) * ((1 - A) * (1 - A)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = ((1 - A)⁻¹.transpose * (1 - A).transpose) * Jℝ := by
          rw [hinv_r, Matrix.mul_one, ← hminus, Matrix.mul_assoc]
    _ = Jℝ := by rw [hinvT, Matrix.one_mul]

/-- The Cayley transform of a rational skew matrix `A_ℚ` with invertible `1 - A_ℚ` lies in
`soRatFormRatSubgroup J`. -/
theorem cayleyTransform_rat_mem_soRatFormRatSubgroup {J A_ℚ : Matrix ι ι ℚ} (hJ : IsUnit J.det)
    (hA : A_ℚᵀ * J + J * A_ℚ = 0) (h1A : IsUnit (1 - A_ℚ).det) :
    have hAℝ : A_ℚ.map (Rat.castHom ℝ) ∈ soRatFormSkewSubspace J := by
      change (A_ℚ.map (Rat.castHom ℝ))ᵀ * J.map (Rat.castHom ℝ) +
        J.map (Rat.castHom ℝ) * A_ℚ.map (Rat.castHom ℝ) = 0
      rw [← Matrix.transpose_map]
      simpa only [RingHom.mapMatrix_apply, map_add, map_mul, map_zero] using
        congrArg (Rat.castHom ℝ).mapMatrix hA
    have h1Aℝ : IsUnit (1 - A_ℚ.map (Rat.castHom ℝ)).det := by
      have heq : (1 - A_ℚ.map (Rat.castHom ℝ)) = (1 - A_ℚ).map (Rat.castHom ℝ) := by
        simp [Matrix.map_sub, Matrix.map_one]
      rw [heq, ← RingHom.mapMatrix_apply, ← (Rat.castHom ℝ).map_det]
      exact h1A.map (Rat.castHom ℝ)
    (⟨⟨cayleyTransform (A_ℚ.map (Rat.castHom ℝ)), det_cayleyTransform_eq_one hJ hAℝ h1Aℝ⟩,
      cayleyTransform_mem_soRatFormGroup hJ hAℝ h1Aℝ⟩ : ↥(soRatFormGroup J)) ∈
      soRatFormRatSubgroup J := by
  intro hAℝ h1Aℝ
  refine ⟨⟨cayleyTransform A_ℚ, det_cayleyTransform_eq_one_ring hJ hA h1A⟩, ?_⟩
  refine Subtype.ext ?_
  change (cayleyTransform A_ℚ).map (Rat.castHom ℝ) = cayleyTransform (A_ℚ.map (Rat.castHom ℝ))
  have h1A_map : (1 - A_ℚ).map (Rat.castHom ℝ) = 1 - A_ℚ.map (Rat.castHom ℝ) := by
    simp [Matrix.map_sub, Matrix.map_one]
  have h1Ap_map : (1 + A_ℚ).map (Rat.castHom ℝ) = 1 + A_ℚ.map (Rat.castHom ℝ) := by
    simp [Matrix.map_add, Matrix.map_one]
  have hinv_map : ((1 - A_ℚ)⁻¹).map (Rat.castHom ℝ) = (1 - A_ℚ.map (Rat.castHom ℝ))⁻¹ := by
    have hmul : (1 - A_ℚ.map (Rat.castHom ℝ)) * ((1 - A_ℚ)⁻¹).map (Rat.castHom ℝ) = 1 := by
      rw [← h1A_map]
      simpa only [RingHom.mapMatrix_apply, map_mul, map_one] using
        congrArg (Rat.castHom ℝ).mapMatrix (Matrix.mul_nonsing_inv (1 - A_ℚ) h1A)
    calc ((1 - A_ℚ)⁻¹).map (Rat.castHom ℝ)
        = (1 - A_ℚ.map (Rat.castHom ℝ))⁻¹ *
            ((1 - A_ℚ.map (Rat.castHom ℝ)) * ((1 - A_ℚ)⁻¹).map (Rat.castHom ℝ)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1Aℝ, Matrix.one_mul]
      _ = (1 - A_ℚ.map (Rat.castHom ℝ))⁻¹ := by rw [hmul, Matrix.mul_one]
  rw [cayleyTransform_def, cayleyTransform_def, ← RingHom.mapMatrix_apply, map_mul]
  change (1 + A_ℚ).map (Rat.castHom ℝ) * ((1 - A_ℚ)⁻¹).map (Rat.castHom ℝ) = _
  rw [h1Ap_map, hinv_map]

/-- For `g ∈ soRatFormGroup J` with invertible `1 + g`, the inverse Cayley transform
`(g - 1)(g + 1)⁻¹` belongs to `soRatFormSkewSubspace J`. -/
theorem invCayleyTransform_mem_soRatFormSkewSubspace {J : Matrix ι ι ℚ}
    {g : SpecialLinearGroup ι ℝ} (hg : g ∈ soRatFormGroup J)
    (h1g : IsUnit (1 + (g : Matrix ι ι ℝ)).det) :
    ((g : Matrix ι ι ℝ) - 1) * ((g : Matrix ι ι ℝ) + 1)⁻¹ ∈ soRatFormSkewSubspace J := by
  let G : Matrix ι ι ℝ := g
  let Jℝ := J.map (Rat.castHom ℝ)
  have hG1 : IsUnit (G + 1).det := by simpa [add_comm] using h1g
  have hG1T : IsUnit (G + 1).transpose.det := by rwa [Matrix.det_transpose]
  let A := (G - 1) * (G + 1)⁻¹
  have hprod : (G + 1).transpose * (A.transpose * Jℝ + Jℝ * A) * (G + 1) = 0 := by
    have hAT : (G + 1).transpose * A.transpose = (G - 1).transpose := by
      dsimp only [A]
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.nonsing_inv_mul _ hG1, Matrix.transpose_one, Matrix.one_mul]
    have hAG : A * (G + 1) = G - 1 := by
      dsimp only [A]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG1, Matrix.mul_one]
    have h1 : (G + 1).transpose * (A.transpose * Jℝ + Jℝ * A) * (G + 1) =
        (G - 1).transpose * Jℝ * (G + 1) + (G + 1).transpose * Jℝ * (G - 1) := by
      rw [Matrix.mul_add (G + 1).transpose, Matrix.add_mul]
      congr 1
      · calc (G + 1).transpose * (A.transpose * Jℝ) * (G + 1)
            = ((G + 1).transpose * A.transpose) * Jℝ * (G + 1) := by simp only [Matrix.mul_assoc]
          _ = (G - 1).transpose * Jℝ * (G + 1) := by rw [hAT]
      · calc (G + 1).transpose * (Jℝ * A) * (G + 1)
            = (G + 1).transpose * Jℝ * (A * (G + 1)) := by simp only [Matrix.mul_assoc]
          _ = (G + 1).transpose * Jℝ * (G - 1) := by rw [hAG]
    rw [h1, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
    have hg' : G.transpose * Jℝ * G = Jℝ := hg
    calc (G.transpose - 1) * Jℝ * (G + 1) + (G.transpose + 1) * Jℝ * (G - 1)
        = (G.transpose * Jℝ * G + G.transpose * Jℝ - Jℝ * G - Jℝ) +
            (G.transpose * Jℝ * G - G.transpose * Jℝ + Jℝ * G - Jℝ) := by noncomm_ring
      _ = (Jℝ + G.transpose * Jℝ - Jℝ * G - Jℝ) + (Jℝ - G.transpose * Jℝ + Jℝ * G - Jℝ) := by
            rw [hg']
      _ = 0 := by abel
  change A.transpose * Jℝ + Jℝ * A = 0
  have h1 := congrArg (fun X ↦ (G + 1).transpose⁻¹ * X * (G + 1)⁻¹) hprod
  simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
  rw [← Matrix.mul_assoc (G + 1).transpose⁻¹, ← Matrix.mul_assoc (G + 1).transpose⁻¹,
    Matrix.nonsing_inv_mul _ hG1T, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hG1, Matrix.mul_one] at h1
  exact h1

/-- For `g : SL(ι, ℝ)` with invertible `1 + g`, the matrix `1 - (g - 1)(g + 1)⁻¹` equals
`2 • (g + 1)⁻¹` and is therefore invertible. -/
theorem isUnit_det_one_sub_invCayleyTransform {g : SpecialLinearGroup ι ℝ}
    (h1g : IsUnit (1 + (g : Matrix ι ι ℝ)).det) :
    IsUnit (1 - ((g : Matrix ι ι ℝ) - 1) * ((g : Matrix ι ι ℝ) + 1)⁻¹).det := by
  let G : Matrix ι ι ℝ := g
  have hG1 : IsUnit (G + 1).det := by simpa [add_comm] using h1g
  have h1sub : 1 - (G - 1) * (G + 1)⁻¹ = (2 : ℝ) • (G + 1)⁻¹ := by
    calc 1 - (G - 1) * (G + 1)⁻¹
        = (G + 1) * (G + 1)⁻¹ - (G - 1) * (G + 1)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hG1]
      _ = ((G + 1) - (G - 1)) * (G + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = ((2 : ℝ) • (1 : Matrix ι ι ℝ)) * (G + 1)⁻¹ := by
            congr 1; ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = (2 : ℝ) • (G + 1)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [h1sub, Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)).mul hG1.inv

/-- The Cayley transform is a left inverse to `g ↦ (g - 1)(g + 1)⁻¹` whenever `1 + g` is
invertible. -/
theorem cayleyTransform_invCayleyTransform {g : SpecialLinearGroup ι ℝ}
    (h1g : IsUnit (1 + (g : Matrix ι ι ℝ)).det) :
    cayleyTransform (((g : Matrix ι ι ℝ) - 1) * ((g : Matrix ι ι ℝ) + 1)⁻¹) =
      (g : Matrix ι ι ℝ) := by
  let G : Matrix ι ι ℝ := g
  have hG1 : IsUnit (G + 1).det := by simpa [add_comm] using h1g
  have h1sub : 1 - (G - 1) * (G + 1)⁻¹ = (2 : ℝ) • (G + 1)⁻¹ := by
    calc 1 - (G - 1) * (G + 1)⁻¹
        = (G + 1) * (G + 1)⁻¹ - (G - 1) * (G + 1)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hG1]
      _ = ((G + 1) - (G - 1)) * (G + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = ((2 : ℝ) • (1 : Matrix ι ι ℝ)) * (G + 1)⁻¹ := by
            congr 1; ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = (2 : ℝ) • (G + 1)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h1add : 1 + (G - 1) * (G + 1)⁻¹ = (2 : ℝ) • (G * (G + 1)⁻¹) := by
    calc 1 + (G - 1) * (G + 1)⁻¹
        = (G + 1) * (G + 1)⁻¹ + (G - 1) * (G + 1)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hG1]
      _ = ((G + 1) + (G - 1)) * (G + 1)⁻¹ := (Matrix.add_mul _ _ _).symm
      _ = ((2 : ℝ) • G) * (G + 1)⁻¹ := by congr 1; ext i j; simp [two_mul]
      _ = (2 : ℝ) • (G * (G + 1)⁻¹) := Matrix.smul_mul _ _ _
  have hinv_eq : (1 - (G - 1) * (G + 1)⁻¹)⁻¹ = (2⁻¹ : ℝ) • (G + 1) := by
    have hmul : (1 - (G - 1) * (G + 1)⁻¹) * ((2⁻¹ : ℝ) • (G + 1)) = 1 := by
      rw [h1sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul, Matrix.nonsing_inv_mul _ hG1]
    have h1sub_u := isUnit_det_one_sub_invCayleyTransform h1g
    calc (1 - (G - 1) * (G + 1)⁻¹)⁻¹
        = (1 - (G - 1) * (G + 1)⁻¹)⁻¹ *
            ((1 - (G - 1) * (G + 1)⁻¹) * ((2⁻¹ : ℝ) • (G + 1))) := by
            rw [hmul, Matrix.mul_one]
      _ = (2⁻¹ : ℝ) • (G + 1) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1sub_u, Matrix.one_mul]
  rw [cayleyTransform_def, h1add, hinv_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hG1, Matrix.mul_one]

/-- **Density of rational skew matrices**: every real matrix `A ∈ soRatFormSkewSubspace J` lies in
the closure of the image of rational solutions `{Q ∈ Mat(ι, ℚ) | Qᵀ J + J Q = 0}`. -/
theorem dense_rat_soRatFormSkewSubspace (J : Matrix ι ι ℚ) :
    ∀ A ∈ soRatFormSkewSubspace J,
      A ∈ closure {B : Matrix ι ι ℝ |
        ∃ Q : Matrix ι ι ℚ, Qᵀ * J + J * Q = 0 ∧ Q.map (Rat.castHom ℝ) = B} := by
  intro A hA
  let E : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun p : ι × ι ↦ A p.1 p.2)
  have hfin : FiniteDimensional ℚ E :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let r : ℕ := Module.finrank ℚ E
  let b : Module.Basis (Fin r) ℚ E := Module.finBasis ℚ E
  let C : Fin r → Matrix ι ι ℚ := fun k i j ↦
    b.repr ⟨A i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩ k
  have hA_decomp : A = ∑ k : Fin r, (b k : ℝ) • (C k).map (Rat.castHom ℝ) := by
    refine Matrix.ext fun i j ↦ ?_
    have hsum := congrArg Subtype.val
      (b.sum_repr ⟨A i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Rat.coe_castHom, smul_eq_mul] at hsum ⊢
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hC_skew : ∀ k : Fin r, (C k)ᵀ * J + J * (C k) = 0 := by
    have hskew_sum : ∑ k : Fin r, (b k : ℝ) •
        (((C k)ᵀ * J + J * (C k)).map (Rat.castHom ℝ)) = 0 := by
      have hT : Aᵀ = ∑ k : Fin r, (b k : ℝ) • ((C k)ᵀ).map (Rat.castHom ℝ) := by
        rw [hA_decomp, Matrix.transpose_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.transpose_smul, Matrix.transpose_map]
      have h1 : Aᵀ * J.map (Rat.castHom ℝ) + J.map (Rat.castHom ℝ) * A = 0 := hA
      rw [hT, hA_decomp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.map_apply]
    have hEntry : ∀ i j, ∀ k : Fin r, ((C k)ᵀ * J + J * (C k)) i j = 0 := by
      intro i j
      have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
      refine hlin (fun k ↦ ((C k)ᵀ * J + J * (C k)) i j) ?_
      apply Subtype.ext
      have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hskew_sum
      simp only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def,
        ZeroMemClass.coe_zero, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
        Rat.coe_castHom, smul_eq_mul, Matrix.zero_apply] at hij ⊢
      rw [← hij]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    intro k
    exact Matrix.ext fun i j ↦ hEntry i j k
  let f : (Fin r → ℝ) → Matrix ι ι ℝ := fun c ↦ ∑ k : Fin r, c k • (C k).map (Rat.castHom ℝ)
  have hf_cont : Continuous f := by
    have hsum : ∀ s : Finset (Fin r),
        Continuous (fun c : Fin r → ℝ ↦ ∑ k ∈ s, c k • (C k).map (Rat.castHom ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((_root_.continuous_apply a).smul continuous_const).add ih
    exact hsum Finset.univ
  have hdense : DenseRange (fun q : Fin r → ℚ ↦ fun k : Fin r ↦ (q k : ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hb_mem : (fun k : Fin r ↦ (b k : ℝ)) ∈
      closure (Set.range fun q : Fin r → ℚ ↦ fun k : Fin r ↦ (q k : ℝ)) :=
    hdense _
  have hsub : f '' (Set.range fun q : Fin r → ℚ ↦ fun k : Fin r ↦ (q k : ℝ)) ⊆
      {B : Matrix ι ι ℝ |
        ∃ Q : Matrix ι ι ℚ, Qᵀ * J + J * Q = 0 ∧ Q.map (Rat.castHom ℝ) = B} := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨∑ k : Fin r, q k • C k, ?_, ?_⟩
    · rw [Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hC_skew k, smul_zero]
    · ext i j
      simp [f, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
  have hfb : f (fun k : Fin r ↦ (b k : ℝ)) = A := hA_decomp.symm
  rw [← hfb]
  exact closure_mono hsub
    (image_closure_subset_closure_image hf_cont ⟨fun k ↦ (b k : ℝ), hb_mem, rfl⟩)

/-- Every element `g ∈ soRatFormGroup J` with invertible `1 + g` lies in the topological closure of
`soRatFormRatSubgroup J`. -/
theorem mem_closure_soRatFormRatSubgroup_of_isUnit_det_one_add {J : Matrix ι ι ℚ}
    (hJ : IsUnit J.det) {g : ↥(soRatFormGroup J)}
    (h1g : IsUnit (1 + ((g : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)).det) :
    g ∈ closure (soRatFormRatSubgroup J : Set ↥(soRatFormGroup J)) := by
  let A : Matrix ι ι ℝ :=
    (((g : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) - 1) *
      (((g : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) + 1)⁻¹
  have hA : A ∈ soRatFormSkewSubspace J := invCayleyTransform_mem_soRatFormSkewSubspace g.2 h1g
  have h1A : IsUnit (1 - A).det := isUnit_det_one_sub_invCayleyTransform h1g
  have hcg : cayleyTransform A = ((g : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ) :=
    cayleyTransform_invCayleyTransform h1g
  rw [mem_closure_iff]
  intro U hU hgU
  rw [isOpen_induced_iff] at hU
  obtain ⟨U₁, hU₁, rfl⟩ := hU
  have hU₁' : @IsOpen (SpecialLinearGroup ι ℝ)
      (TopologicalSpace.induced (fun M : SpecialLinearGroup ι ℝ ↦ (M : Matrix ι ι ℝ))
        inferInstance) U₁ := hU₁
  rw [isOpen_induced_iff] at hU₁'
  obtain ⟨V, hV, rfl⟩ := hU₁'
  let ψ : Matrix ι ι ℝ → Matrix ι ι ℝ := fun X ↦
    (1 + X) * ((1 - X).det⁻¹ • (1 - X).adjugate)
  have hψ_eq : ∀ X : Matrix ι ι ℝ, IsUnit (1 - X).det → ψ X = cayleyTransform X := fun X _ ↦ by
    simp only [ψ, cayleyTransform_def, Matrix.inv_def, Ring.inverse_eq_inv']
  have hψ_cont : ContinuousAt ψ A := by
    have h1sub : Continuous (fun X : Matrix ι ι ℝ ↦ 1 - X) := continuous_const.sub continuous_id
    have h1add : Continuous (fun X : Matrix ι ι ℝ ↦ 1 + X) := continuous_const.add continuous_id
    exact h1add.continuousAt.mul
      (((continuous_id.matrix_det.comp h1sub).continuousAt.inv₀ h1A.ne_zero).smul
        (continuous_id.matrix_adjugate.comp h1sub).continuousAt)
  have hψA : ψ A ∈ V := by
    rw [hψ_eq A h1A, hcg]
    exact hgU
  have hW : ψ ⁻¹' V ∩ {X : Matrix ι ι ℝ | (1 - X).det ≠ 0} ∈ 𝓝 A :=
    Filter.inter_mem (hψ_cont.preimage_mem_nhds (hV.mem_nhds hψA))
      ((isOpen_ne.preimage (continuous_id.matrix_det.comp
        (continuous_const.sub continuous_id))).mem_nhds h1A.ne_zero)
  have hA_cl := dense_rat_soRatFormSkewSubspace J A hA
  obtain ⟨B, ⟨hBV, hBdet⟩, Q, hQ_skew, rfl⟩ := mem_closure_iff_nhds.mp hA_cl _ hW
  have h1Q : IsUnit (1 - Q).det := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hBdet ?_
    have heq : (1 - Q.map (Rat.castHom ℝ)) = (1 - Q).map (Rat.castHom ℝ) := by
      simp [Matrix.map_sub, Matrix.map_one]
    rw [heq, ← RingHom.mapMatrix_apply, ← (Rat.castHom ℝ).map_det, h0, map_zero]
  have hB_skew : Q.map (Rat.castHom ℝ) ∈ soRatFormSkewSubspace J := by
    change (Q.map (Rat.castHom ℝ))ᵀ * J.map (Rat.castHom ℝ) +
      J.map (Rat.castHom ℝ) * Q.map (Rat.castHom ℝ) = 0
    rw [← Matrix.transpose_map]
    simpa only [RingHom.mapMatrix_apply, map_add, map_mul, map_zero] using
      congrArg (Rat.castHom ℝ).mapMatrix hQ_skew
  have h1B : IsUnit (1 - Q.map (Rat.castHom ℝ)).det := isUnit_iff_ne_zero.mpr hBdet
  let x : ↥(soRatFormGroup J) :=
    ⟨⟨cayleyTransform (Q.map (Rat.castHom ℝ)), det_cayleyTransform_eq_one hJ hB_skew h1B⟩,
      cayleyTransform_mem_soRatFormGroup hJ hB_skew h1B⟩
  refine ⟨x, ?_, cayleyTransform_rat_mem_soRatFormRatSubgroup hJ hQ_skew h1Q⟩
  change cayleyTransform (Q.map (Rat.castHom ℝ)) ∈ V
  rwa [← hψ_eq (Q.map (Rat.castHom ℝ)) h1B]

/-- **Real weak approximation on the identity component**: for any invertible rational matrix
`J : Matrix ι ι ℚ`, the identity component `connectedComponent 1` of `soRatFormGroup J` lies in the
topological closure of the rational subgroup `soRatFormRatSubgroup J`. -/
theorem connectedComponent_one_subset_closure_soRatFormRatSubgroup {J : Matrix ι ι ℚ}
    (hJ : IsUnit J.det) :
    connectedComponent (1 : ↥(soRatFormGroup J)) ⊆
      closure (soRatFormRatSubgroup J : Set ↥(soRatFormGroup J)) := by
  let H : Subgroup ↥(soRatFormGroup J) := (soRatFormRatSubgroup J).topologicalClosure
  let U₀ : Set ↥(soRatFormGroup J) :=
    {g | (1 + ((g : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)).det ≠ 0}
  have hval : Continuous (fun g : SpecialLinearGroup ι ℝ ↦ (g : Matrix ι ι ℝ)) :=
    continuous_subtype_val
  have hdet : Continuous (fun g : ↥(soRatFormGroup J) ↦
      (1 + ((g : SpecialLinearGroup ι ℝ) : Matrix ι ι ℝ)).det) :=
    (continuous_const.add (hval.comp continuous_subtype_val)).matrix_det
  have hU₀_open : IsOpen U₀ := isOpen_ne.preimage hdet
  have h1U₀ : (1 : ↥(soRatFormGroup J)) ∈ U₀ := by
    change (1 + (1 : Matrix ι ι ℝ)).det ≠ 0
    have h2 : (1 + (1 : Matrix ι ι ℝ)) = (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h2, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ two_ne_zero
  have hU₀_sub : U₀ ⊆ (H : Set ↥(soRatFormGroup J)) := fun g hg ↦ by
    change g ∈ closure (soRatFormRatSubgroup J : Set ↥(soRatFormGroup J))
    exact mem_closure_soRatFormRatSubgroup_of_isUnit_det_one_add hJ (isUnit_iff_ne_zero.mpr hg)
  have hH_open : IsOpen (H : Set ↥(soRatFormGroup J)) :=
    H.isOpen_of_mem_nhds (Filter.mem_of_superset (hU₀_open.mem_nhds h1U₀) hU₀_sub)
  have hH_clopen : IsClopen (H : Set ↥(soRatFormGroup J)) :=
    ⟨isClosed_closure, hH_open⟩
  exact hH_clopen.connectedComponent_subset (one_mem H)

/-- **Borel commensurator density on the identity component**: for any invertible rational matrix
`J : Matrix ι ι ℚ` and any subgroup `Γ ≤ soRatFormGroup J` commensurable with
`soRatFormIntSubgroup J`, the identity component `connectedComponent 1` is contained in the closure
of `Subgroup.Commensurable.commensurator Γ`. -/
theorem connectedComponent_one_subset_closure_commensurator_soRatForm {J : Matrix ι ι ℚ}
    (hJ : IsUnit J.det) {Γ : Subgroup ↥(soRatFormGroup J)}
    (hΓ : Γ.Commensurable (soRatFormIntSubgroup J)) :
    connectedComponent (1 : ↥(soRatFormGroup J)) ⊆
      closure (Subgroup.Commensurable.commensurator Γ : Set ↥(soRatFormGroup J)) := by
  have hle : soRatFormRatSubgroup J ≤ Subgroup.Commensurable.commensurator Γ := by
    rw [Subgroup.Commensurable.eq hΓ]
    exact soRatFormRatSubgroup_le_commensurator_soRatFormIntSubgroup J
  exact (connectedComponent_one_subset_closure_soRatFormRatSubgroup hJ).trans
    (closure_mono (SetLike.coe_subset_coe.mpr hle))

end RatForm

/-! ### 4. Non-degenerate witnesses -/

/-- Non-degenerate `SL(2, ℝ)` witness: `SL(2, ℤ)` has dense commensurator in `SL(2, ℝ)`, and its
commensurator strictly contains `SL(2, ℤ)`. -/
private theorem sl2_commensurator_dense_witness :
    let Γ : Subgroup (SpecialLinearGroup (Fin 2) ℝ) :=
      (SpecialLinearGroup.map (Int.castRingHom ℝ)).range
    Dense (Subgroup.Commensurable.commensurator Γ : Set (SpecialLinearGroup (Fin 2) ℝ)) ∧
      ∃ g ∈ Subgroup.Commensurable.commensurator Γ, g ∉ Γ := by
  intro Γ
  refine ⟨dense_commensurator_of_isArithmeticSubgroup Γ, ?_⟩
  let q : SpecialLinearGroup (Fin 2) ℚ := transvection (by decide : (0 : Fin 2) ≠ 1) (1 / 2 : ℚ)
  refine ⟨map (Rat.castHom ℝ) q,
    range_map_ratCast_le_commensurator_of_isArithmeticSubgroup Γ ⟨q, rfl⟩, ?_⟩
  rintro ⟨γ, hγ⟩
  have h01 := congrArg (fun M : SpecialLinearGroup (Fin 2) ℝ ↦
    (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hγ
  simp only [q, map_apply_coe, Matrix.map_apply, Int.coe_castRingHom,
    Rat.coe_castHom, transvection_coe, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
    Fin.isValue, zero_ne_one, ↓reduceIte, and_self, zero_add] at h01
  have h2 : (2 : ℝ) * ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) = 1 := by
    rw [h01]; norm_num
  have h2z : (2 : ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1 := by
    exact_mod_cast h2
  omega

/-- Non-degenerate Lorentz `SO(1, 2)` and anisotropic Fuchsian `SO(1, 1, -3)` witness: both
bilinear forms are symmetric and invertible over `ℚ`, satisfy identity-component commensurator
density, and admit explicit non-integral rational elements commensurating the integral subgroup. -/
private theorem lorentz_so12_commensurator_witness :
    let J₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![-1, 1, 1]
    let J₂ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -3]
    J₁.IsSymm ∧ IsUnit J₁.det ∧ J₂.IsSymm ∧ IsUnit J₂.det ∧
      connectedComponent (1 : ↥(soRatFormGroup J₁)) ⊆
        closure (Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J₁) :
          Set ↥(soRatFormGroup J₁)) ∧
      connectedComponent (1 : ↥(soRatFormGroup J₂)) ⊆
        closure (Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J₂) :
          Set ↥(soRatFormGroup J₂)) ∧
      (∃ g ∈ Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J₁),
        g ∉ soRatFormIntSubgroup J₁) ∧
      (∃ g ∈ Subgroup.Commensurable.commensurator (soRatFormIntSubgroup J₂),
        g ∉ soRatFormIntSubgroup J₂) := by
  intro J₁ J₂
  have hJ₁_sym : J₁.IsSymm := Matrix.isSymm_diagonal _
  have hJ₂_sym : J₂.IsSymm := Matrix.isSymm_diagonal _
  have hJ₁_det : IsUnit J₁.det := by
    rw [isUnit_iff_ne_zero]
    simp [J₁, Matrix.det_diagonal, Fin.prod_univ_three]
  have hJ₂_det : IsUnit J₂.det := by
    rw [isUnit_iff_ne_zero]
    simp [J₂, Matrix.det_diagonal, Fin.prod_univ_three]
  let Q₁ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 3 / 5, 4 / 5; 0, -4 / 5, 3 / 5]
  let Q₂ : Matrix (Fin 3) (Fin 3) ℚ := !![3 / 5, 4 / 5, 0; -4 / 5, 3 / 5, 0; 0, 0, 1]
  have hQ₁_det : Q₁.det = 1 := by
    simp [Q₁, Matrix.det_fin_three]; norm_num
  have hQ₂_det : Q₂.det = 1 := by
    simp [Q₂, Matrix.det_fin_three]; norm_num
  let q₁ : SpecialLinearGroup (Fin 3) ℚ := ⟨Q₁, hQ₁_det⟩
  let q₂ : SpecialLinearGroup (Fin 3) ℚ := ⟨Q₂, hQ₂_det⟩
  have hq₁_mem : map (Rat.castHom ℝ) q₁ ∈ soRatFormGroup J₁ := by
    rw [mem_soRatFormGroup_iff, map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q₁, Q₁, J₁, Matrix.mul_apply, Matrix.map_apply,
        Fin.sum_univ_three, Matrix.diagonal_apply] <;> norm_num
  have hq₂_mem : map (Rat.castHom ℝ) q₂ ∈ soRatFormGroup J₂ := by
    rw [mem_soRatFormGroup_iff, map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q₂, Q₂, J₂, Matrix.mul_apply, Matrix.map_apply,
        Fin.sum_univ_three, Matrix.diagonal_apply] <;> norm_num
  let g₁ : ↥(soRatFormGroup J₁) := ⟨map (Rat.castHom ℝ) q₁, hq₁_mem⟩
  let g₂ : ↥(soRatFormGroup J₂) := ⟨map (Rat.castHom ℝ) q₂, hq₂_mem⟩
  have hg₁_not_int : g₁ ∉ soRatFormIntSubgroup J₁ := by
    rintro ⟨γ, hγ⟩
    rw [Subgroup.coe_subtype] at hγ
    have h11 := congrArg (fun M : SpecialLinearGroup (Fin 3) ℝ ↦
      (M : Matrix (Fin 3) (Fin 3) ℝ) 1 1) hγ
    dsimp only [g₁] at h11
    rw [map_apply_coe, map_apply_coe] at h11
    have h11' : ((γ : Matrix (Fin 3) (Fin 3) ℤ) 1 1 : ℝ) = 3 / 5 := by
      simpa [q₁, Q₁] using h11
    have h5 : (5 : ℝ) * ((γ : Matrix (Fin 3) (Fin 3) ℤ) 1 1 : ℝ) = 3 := by
      rw [h11']; norm_num
    have h5z : (5 : ℤ) * (γ : Matrix (Fin 3) (Fin 3) ℤ) 1 1 = 3 := by
      exact_mod_cast h5
    omega
  have hg₂_not_int : g₂ ∉ soRatFormIntSubgroup J₂ := by
    rintro ⟨γ, hγ⟩
    rw [Subgroup.coe_subtype] at hγ
    have h00 := congrArg (fun M : SpecialLinearGroup (Fin 3) ℝ ↦
      (M : Matrix (Fin 3) (Fin 3) ℝ) 0 0) hγ
    dsimp only [g₂] at h00
    rw [map_apply_coe, map_apply_coe] at h00
    have h00' : ((γ : Matrix (Fin 3) (Fin 3) ℤ) 0 0 : ℝ) = 3 / 5 := by
      simpa [q₂, Q₂] using h00
    have h5 : (5 : ℝ) * ((γ : Matrix (Fin 3) (Fin 3) ℤ) 0 0 : ℝ) = 3 := by
      rw [h00']; norm_num
    have h5z : (5 : ℤ) * (γ : Matrix (Fin 3) (Fin 3) ℤ) 0 0 = 3 := by
      exact_mod_cast h5
    omega
  exact ⟨hJ₁_sym, hJ₁_det, hJ₂_sym, hJ₂_det,
    connectedComponent_one_subset_closure_commensurator_soRatForm hJ₁_det (.refl _),
    connectedComponent_one_subset_closure_commensurator_soRatForm hJ₂_det (.refl _),
    ⟨g₁, soRatFormRatSubgroup_le_commensurator_soRatFormIntSubgroup J₁ ⟨q₁, rfl⟩, hg₁_not_int⟩,
    ⟨g₂, soRatFormRatSubgroup_le_commensurator_soRatFormIntSubgroup J₂ ⟨q₂, rfl⟩, hg₂_not_int⟩⟩

end PaperLib.Matrix.SpecialLinearGroup
