/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.MorganNilpotent

import PaperLib.AlgebraicGeometry.Analytification.Affine
import PaperLib.AlgebraicGeometry.Cohomology.KollarSubmanifoldBase
import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergBundleTopology
import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergLatticeClassification
import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CountableFundamentalGroup
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Polynomial.Laurent.Smooth
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.ComplexProjectiveSpace.Basic
import TauCeti.Topology.Homotopy.PuncturedStarConvex
import TauCeti.Topology.JordanCurve.Basic

/-!
# Quasi-Projective Realization of Heisenberg Uniform Lattices

This module proves under standard Lean axioms that every uniform lattice in the three-dimensional
real Heisenberg group `U_3(ℝ)` occurs as the topological fundamental group of a smooth
quasi-projective complex algebraic variety, derives its standard corollaries (including
operator-norm topology transport and the integral lattice `U_3(ℤ)`), and establishes joint
hypothesis non-vacuity, the `k = 2` base case `U_2(ℤ) ≃* π₁(𝔾_{m,ℂ}^{an})`, countability of
fundamental groups of smooth quasi-projective complex varieties, and sharpness of both discreteness
(`⊤ ≤ U_3(ℝ)`) and cocompactness (`⊥ ≤ U_3(ℝ)`).

## Main declarations

* `PaperLib.HodgeTheory.heisenberg_uniformLattice_isQuasiProjectiveFundamentalGroup`: every
  uniform lattice `Γ ≤ U_3(ℝ)` is a quasi-projective fundamental group (Morgan 1978,
  Hain–Zucker 1987, Aguilar Aguilar–Campana 2025).
* `PaperLib.HodgeTheory.isQuasiProjectiveFundamentalGroup_of_isUniformLattice_fin3_linftyOp`,
  `PaperLib.HodgeTheory.isQuasiProjectiveFundamentalGroup_integralUpperUnitriangular_fin3`,
  `PaperLib.HodgeTheory.isQuasiProjectiveFundamentalGroup_upperUnitriangular_int_fin3`,
  `PaperLib.HodgeTheory.isQuasiProjectiveFundamentalGroup_of_mulEquiv_uniformLattice_fin3`:
  corollaries for operator-norm lattices, `U_3(ℤ)`, and abstract isomorphic groups.
* `PaperLib.HodgeTheory.exists_isUniformLattice_nonabelian_fin3`: joint non-vacuity and
  non-abelianness witness on `U_3(ℤ) ≤ U_3(ℝ)`.
* `PaperLib.HodgeTheory.upperUnitriangularFin2MulEquiv`,
  `PaperLib.HodgeTheory.isQuasiProjectiveFundamentalGroup_multiplicative_int`,
  `PaperLib.HodgeTheory.isQuasiProjectiveFundamentalGroup_upperUnitriangular_int_fin2`,
  `PaperLib.HodgeTheory.isQuasiProjectiveFundamentalGroup_integralUpperUnitriangular_fin2`: `k = 2`
  base-case realization via `𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]`.
* `PaperLib.HodgeTheory.countable_fundamentalGroup_of_isSmooth_isQuasiProjective`,
  `PaperLib.HodgeTheory.countable_of_isQuasiProjectiveFundamentalGroup`,
  `PaperLib.HodgeTheory.not_isQuasiProjectiveFundamentalGroup_top_upperUnitriangular_fin3`, and
`PaperLib.HodgeTheory.not_isUniformLattice_bot_upperUnitriangular_fin3_and_realized_by_spec_complex`
  establish countability of quasi-projective fundamental groups and sharpness of discreteness
  (`⊤ ≤ U_3(ℝ)`) and cocompactness (`⊥ ≤ U_3(ℝ)`).

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, *Publ. Math. IHÉS* **48**
  (1978), 137–204, §10. DOI: `10.1007/BF02684316`.
* R. M. Hain and S. Zucker, *Unipotent variations of mixed Hodge structure*, *Invent. Math.* **88**
  (1987), no. 1, 83–124, §7. DOI: `10.1007/BF01405093`.
* R. Aguilar Aguilar and F. Campana, *The nilpotent quotients of normal quasi-projective varieties
  with proper quasi-Albanese map*, *Pure Appl. Math. Q.* **21** (2025), no. 3, 911–929.
  DOI: `10.4310/PAMQ.250113231922`.
-/

public section

open AlgebraicGeometry
open scoped Manifold

namespace PaperLib.HodgeTheory

/-! ### 1. Quasi-projective realization of Heisenberg lattices -/

section HeisenbergRealization

/-- **Quasi-projective realization of Heisenberg uniform lattices** (J. W. Morgan 1978,
*Publ. Math. IHÉS* **48**, 137–204; R. M. Hain and S. Zucker 1987, *Invent. Math.* **88**,
no. 1, 83–124; R. Aguilar Aguilar and F. Campana 2025, *Pure Appl. Math. Q.* **21**, no. 3,
911–929): every uniform lattice `Γ ≤ U_3(ℝ)` in the three-dimensional real Heisenberg group is
isomorphic to the topological fundamental group `π₁(X^{an}, x)` of a smooth quasi-projective
complex algebraic variety `X` (constructed as the punctured total space of a degree-`d` ample line
bundle over a complex elliptic curve for `Γ ≅ H_d`, `d ≥ 1`). -/
theorem heisenberg_uniformLattice_isQuasiProjectiveFundamentalGroup
    (Γ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ))
    [Γ.IsUniformLattice] :
    IsQuasiProjectiveFundamentalGroup Γ := by
  obtain ⟨d, hd, ⟨e⟩⟩ :=
    PaperLib.HeisenbergRealization.exists_heisenbergLattice_mulEquiv_of_isUniformLattice Γ
  exact (isQuasiProjectiveFundamentalGroup_iff_of_mulEquiv e).mp
    (PaperLib.HeisenbergRealization.isQuasiProjectiveFundamentalGroup_heisenbergLattice d hd)

section LinftyOpTopology

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Operator-norm specialization**: under the matrix operator-norm topology
`Matrix.linftyOpTopologicalSpace` on `U_3(ℝ)`, every uniform lattice `Γ ≤ U_3(ℝ)` is a
quasi-projective fundamental group. -/
theorem isQuasiProjectiveFundamentalGroup_of_isUniformLattice_fin3_linftyOp
    (Γ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ))
    [hΓ : Γ.IsUniformLattice] :
    IsQuasiProjectiveFundamentalGroup Γ := by
  have htop : (@Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) _ _ ℝ _ :
      TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ)) = Pi.topologicalSpace :=
    Matrix.linftyOpTopologicalSpace_eq (Fin 3) (Fin 3) ℝ
  have hpi : @Subgroup.IsUniformLattice (TauCeti.upperUnitriangularGroup (Fin 3) ℝ) _
      (@instTopologicalSpaceSubtype _ _
        (@Units.instTopologicalSpaceUnits (Matrix (Fin 3) (Fin 3) ℝ)
          Pi.topologicalSpace Matrix.semiring.toMonoid)) Γ :=
    @Eq.rec (TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ))
      (@Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) _ _ ℝ _)
      (fun τ _ ↦ @Subgroup.IsUniformLattice (TauCeti.upperUnitriangularGroup (Fin 3) ℝ) _
        (@instTopologicalSpaceSubtype _ _
          (@Units.instTopologicalSpaceUnits (Matrix (Fin 3) (Fin 3) ℝ) τ Matrix.semiring.toMonoid))
        Γ)
      hΓ Pi.topologicalSpace htop
  exact @heisenberg_uniformLattice_isQuasiProjectiveFundamentalGroup Γ hpi

end LinftyOpTopology

/-- **Integral Heisenberg lattice**: `U_3(ℤ) ≤ U_3(ℝ)` is a quasi-projective fundamental group. -/
theorem isQuasiProjectiveFundamentalGroup_integralUpperUnitriangular_fin3 :
    IsQuasiProjectiveFundamentalGroup (TauCeti.integralUpperUnitriangularSubgroup (Fin 3)) :=
  heisenberg_uniformLattice_isQuasiProjectiveFundamentalGroup
    (TauCeti.integralUpperUnitriangularSubgroup (Fin 3))

/-- **Abstract integral Heisenberg group**: `TauCeti.upperUnitriangularGroup (Fin 3) ℤ` is a
quasi-projective fundamental group. -/
theorem isQuasiProjectiveFundamentalGroup_upperUnitriangular_int_fin3 :
    IsQuasiProjectiveFundamentalGroup (TauCeti.upperUnitriangularGroup (Fin 3) ℤ) :=
  (isQuasiProjectiveFundamentalGroup_iff_of_mulEquiv
    (TauCeti.integralUpperUnitriangularMulEquiv (Fin 3))).mpr
    isQuasiProjectiveFundamentalGroup_integralUpperUnitriangular_fin3

/-- **Transfer along group isomorphism**: any group isomorphic to a uniform lattice in `U_3(ℝ)` is
a quasi-projective fundamental group. -/
theorem isQuasiProjectiveFundamentalGroup_of_mulEquiv_uniformLattice_fin3
    {G : Type*} [Group G] (Γ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ))
    [Γ.IsUniformLattice] (e : G ≃* Γ) :
    IsQuasiProjectiveFundamentalGroup G :=
  (isQuasiProjectiveFundamentalGroup_iff_of_mulEquiv e).mpr
    (heisenberg_uniformLattice_isQuasiProjectiveFundamentalGroup Γ)

end HeisenbergRealization

/-! ### 2. Non-vacuity and base cases under standard Lean axioms -/

section NonVacuityAndBaseCases

private noncomputable def fin3Elementary (i j : Fin 3) (hij : i < j) (r : ℝ) :
    TauCeti.upperUnitriangularGroup (Fin 3) ℝ :=
  have hunitri : (1 + Matrix.single i j r).IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
    · have hba' : b < a := hba
      simp only [Matrix.add_apply, Matrix.one_apply_ne hba'.ne', zero_add, Matrix.single_apply,
        ite_eq_right_iff, and_imp]
      rintro rfl rfl
      exact absurd hba' hij.not_gt
    · simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, add_eq_left,
        ite_eq_right_iff, and_imp]
      rintro rfl hji
      exact absurd hji.symm hij.ne
  ⟨hunitri.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hunitri⟩

private lemma coe_fin3Elementary (i j : Fin 3) (hij : i < j) (r : ℝ) :
    ((fin3Elementary i j hij r : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      1 + Matrix.single i j r :=
  Matrix.IsUpperUnitriangular.coe_toGL _

private lemma fin3Elementary_mem_integral (i j : Fin 3) (hij : i < j) (z : ℤ) :
    fin3Elementary i j hij (z : ℝ) ∈ TauCeti.integralUpperUnitriangularSubgroup (Fin 3) := by
  rw [TauCeti.mem_integralUpperUnitriangularSubgroup_iff]
  intro a b
  rw [coe_fin3Elementary, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs
  · exact ⟨1 + z, by rw [Int.cast_add, Int.cast_one]⟩
  · exact ⟨1, (add_zero (1 : ℝ)).trans Int.cast_one.symm⟩
  · exact ⟨z, zero_add (z : ℝ)⟩
  · exact ⟨0, (add_zero (0 : ℝ)).trans Int.cast_zero.symm⟩

/-- **Joint-hypothesis non-vacuity and non-abelianness witness**: under standard Lean axioms, the
integral Heisenberg subgroup `U_3(ℤ) ≤ U_3(ℝ)` satisfies `Subgroup.IsUniformLattice`, is proper
and nontrivial (`≠ ⊥`, `≠ ⊤`), and is non-abelian. -/
theorem exists_isUniformLattice_nonabelian_fin3 :
    (TauCeti.integralUpperUnitriangularSubgroup (Fin 3)).IsUniformLattice ∧
    TauCeti.integralUpperUnitriangularSubgroup (Fin 3) ≠ ⊥ ∧
    TauCeti.integralUpperUnitriangularSubgroup (Fin 3) ≠ ⊤ ∧
    ∃ x y : TauCeti.integralUpperUnitriangularSubgroup (Fin 3), x * y ≠ y * x := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro hbot
    obtain ⟨⟨g, hg1, hgmem⟩, _⟩ :=
      TauCeti.exists_mem_and_not_mem_integralUpperUnitriangularSubgroup_fin3
    rw [hbot, Subgroup.mem_bot] at hgmem
    exact hg1 hgmem
  · intro htop
    obtain ⟨_, ⟨h, hnot⟩⟩ :=
      TauCeti.exists_mem_and_not_mem_integralUpperUnitriangularSubgroup_fin3
    exact hnot (htop ▸ Subgroup.mem_top h)
  · let a := fin3Elementary 0 1 (by decide) ((1 : ℤ) : ℝ)
    let b := fin3Elementary 1 2 (by decide) ((1 : ℤ) : ℝ)
    have ha : a ∈ TauCeti.integralUpperUnitriangularSubgroup (Fin 3) :=
      fin3Elementary_mem_integral 0 1 (by decide) 1
    have hb : b ∈ TauCeti.integralUpperUnitriangularSubgroup (Fin 3) :=
      fin3Elementary_mem_integral 1 2 (by decide) 1
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hcomm ↦ ?_⟩
    have hent := congrArg (fun x : TauCeti.integralUpperUnitriangularSubgroup (Fin 3) ↦
      (((x : TauCeti.upperUnitriangularGroup (Fin 3) ℝ) : GL (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) 0 2) hcomm
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three] at hent
    dsimp only [a, b] at hent
    simp only [coe_fin3Elementary, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      Int.cast_one] at hent
    norm_num at hent

private noncomputable def fin2UpperUnitriangularOf (R : Type*) [CommRing R] (r : R) :
    TauCeti.upperUnitriangularGroup (Fin 2) R :=
  ⟨Matrix.IsUpperUnitriangular.toGL (M := (1 : Matrix (Fin 2) (Fin 2) R) + Matrix.single 0 1 r)
    (by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases a <;> simp),
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩

private lemma coe_fin2UpperUnitriangularOf (R : Type*) [CommRing R] (r : R) :
    ((fin2UpperUnitriangularOf R r : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      1 + Matrix.single 0 1 r := by
  simp [fin2UpperUnitriangularOf, Matrix.IsUpperUnitriangular.coe_toGL]

/-- Canonical isomorphism `U_2(R) ≃* Multiplicative R` reading off the `(0, 1)`-entry for any
commutative ring `R`. -/
noncomputable def upperUnitriangularFin2MulEquiv (R : Type*) [CommRing R] :
    TauCeti.upperUnitriangularGroup (Fin 2) R ≃* Multiplicative R where
  toFun A := Multiplicative.ofAdd (((A : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)
  invFun r := fin2UpperUnitriangularOf R (Multiplicative.toAdd r)
  left_inv A := by
    apply TauCeti.UpperUnitriangularGroup.ext
    intro i j hij
    have hi : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rcases hi with ⟨rfl, rfl⟩
    simp [coe_fin2UpperUnitriangularOf]
  right_inv r := by
    change Multiplicative.ofAdd (((fin2UpperUnitriangularOf R (Multiplicative.toAdd r) :
      GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) = r
    simp [coe_fin2UpperUnitriangularOf]
  map_mul' A B := by
    rw [← ofAdd_add]
    congr 1
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [TauCeti.UpperUnitriangularGroup.apply_diag A 0,
      TauCeti.UpperUnitriangularGroup.apply_diag B 1, one_mul, mul_one, add_comm]

private noncomputable def laurentEvalAlgHom (z : ({(0 : ℂ)}ᶜ : Set ℂ)) :
    LaurentPolynomial ℂ →ₐ[ℂ] ℂ where
  __ := LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (Units.mk0 z.1 (Set.mem_compl_singleton_iff.mp z.2))
  commutes' c := by
    change LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (Units.mk0 z.1 (Set.mem_compl_singleton_iff.mp z.2)) (LaurentPolynomial.C c) = c
    simp

private lemma laurentEvalAlgHom_T (z : ({(0 : ℂ)}ᶜ : Set ℂ)) (n : ℤ) :
    laurentEvalAlgHom z (LaurentPolynomial.T n) = z.1 ^ n := by
  change LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (Units.mk0 z.1 (Set.mem_compl_singleton_iff.mp z.2)) (LaurentPolynomial.T n) = _
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

private lemma laurentAlgHom_T_one_ne_zero (φ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    φ (LaurentPolynomial.T 1) ≠ 0 := by
  intro h0
  have h1 : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma laurentAlgHom_T_eq_zpow (φ : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (n : ℤ) :
    φ (LaurentPolynomial.T n) = φ (LaurentPolynomial.T 1) ^ n := by
  have hu : φ (LaurentPolynomial.T 1) ≠ 0 := laurentAlgHom_T_one_ne_zero φ
  induction n using Int.induction_on with
  | zero =>
    rw [show (LaurentPolynomial.T 0 : LaurentPolynomial ℂ) = 1 from LaurentPolynomial.T_zero,
      map_one, zpow_zero]
  | succ k ih =>
    have hmul : (LaurentPolynomial.T ((k : ℤ) + 1) : LaurentPolynomial ℂ) =
        LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T 1 :=
      LaurentPolynomial.T_add (k : ℤ) 1
    rw [hmul, map_mul, ih, zpow_add_one₀ hu]
  | pred k ih =>
    have hmul : (LaurentPolynomial.T (-(k : ℤ) - 1) : LaurentPolynomial ℂ) *
        LaurentPolynomial.T 1 = LaurentPolynomial.T (-(k : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
      omega
    have hEq := congrArg φ hmul
    rw [map_mul, ih] at hEq
    calc
      φ (LaurentPolynomial.T (-(k : ℤ) - 1))
        = φ (LaurentPolynomial.T (-(k : ℤ) - 1)) * φ (LaurentPolynomial.T 1) *
            (φ (LaurentPolynomial.T 1))⁻¹ := by rw [mul_inv_cancel_right₀ hu]
      _ = φ (LaurentPolynomial.T 1) ^ (-(k : ℤ)) * (φ (LaurentPolynomial.T 1))⁻¹ := by rw [hEq]
      _ = φ (LaurentPolynomial.T 1) ^ (-(k : ℤ) - 1) := by rw [zpow_sub_one₀ hu]

private noncomputable def puncturedAffineLineHomeomorph :
    (Spec (.of (LaurentPolynomial ℂ))).Analytification ℂ ≃ₜ ({(0 : ℂ)}ᶜ : Set ℂ) where
  toFun p := ⟨Spec.analytificationEquivAlgHom p (LaurentPolynomial.T 1),
    laurentAlgHom_T_one_ne_zero (Spec.analytificationEquivAlgHom p)⟩
  invFun z := Spec.analytificationEquivAlgHom.symm (laurentEvalAlgHom z)
  left_inv p := Spec.analytificationEquivAlgHom.injective <| by
    rw [Equiv.apply_symm_apply]
    refine AlgHom.ext fun P ↦ ?_
    induction P using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | C_mul_T n a =>
      have hC : LaurentPolynomial.C a = algebraMap ℂ (LaurentPolynomial ℂ) a := rfl
      rw [map_mul, map_mul, hC, AlgHom.commutes, AlgHom.commutes, laurentEvalAlgHom_T,
        laurentAlgHom_T_eq_zpow]
  right_inv z := by
    ext
    change Spec.analytificationEquivAlgHom
      (Spec.analytificationEquivAlgHom.symm (laurentEvalAlgHom z)) (LaurentPolynomial.T 1) = z.1
    rw [Equiv.apply_symm_apply, laurentEvalAlgHom_T, zpow_one]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply (LaurentPolynomial.T 1)).comp
      (Spec.isEmbedding_analytificationEquivAlgHom
        (K := ℂ) (A := LaurentPolynomial ℂ)).continuous
  continuous_invFun := by
    change Continuous fun z : ({(0 : ℂ)}ᶜ : Set ℂ) ↦
      Spec.analytificationEquivAlgHom.symm (laurentEvalAlgHom z)
    rw [(Spec.isEmbedding_analytificationEquivAlgHom
      (K := ℂ) (A := LaurentPolynomial ℂ)).continuous_iff, continuous_pi_iff]
    have hcomp :
        ((fun (p : (Spec (.of (LaurentPolynomial ℂ))).Analytification ℂ)
            (a : LaurentPolynomial ℂ) ↦ Spec.analytificationEquivAlgHom p a) ∘
          fun z : ({(0 : ℂ)}ᶜ : Set ℂ) ↦
            Spec.analytificationEquivAlgHom.symm (laurentEvalAlgHom z)) =
          fun z a ↦ laurentEvalAlgHom z a := by
      ext z a
      exact DFunLike.congr_fun
        (Spec.analytificationEquivAlgHom.apply_symm_apply (laurentEvalAlgHom z)) a
    intro P
    rw [hcomp]
    induction P using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | C_mul_T n a =>
      have hfn : (fun z : ({(0 : ℂ)}ᶜ : Set ℂ) ↦
          laurentEvalAlgHom z (LaurentPolynomial.C a * LaurentPolynomial.T n)) =
          fun z ↦ a * (z.1 : ℂ) ^ n := by
        ext z
        have hC : LaurentPolynomial.C a = algebraMap ℂ (LaurentPolynomial ℂ) a := rfl
        rw [map_mul, hC, AlgHom.commutes, laurentEvalAlgHom_T]
        rfl
      rw [hfn]
      exact continuous_const.mul
        (continuous_subtype_val.zpow₀ n fun z ↦ Or.inl (Set.mem_compl_singleton_iff.mp z.2))

/-- **Base case `ℤ` (`𝔾_{m,ℂ} = Spec ℂ[T, T⁻¹]`)**: under standard Lean axioms, `Multiplicative ℤ`
is realized as the fundamental group `π₁(𝔾_{m,ℂ}^{an}, x)` of the smooth quasi-projective complex
variety `Spec ℂ[T, T⁻¹]`. -/
theorem isQuasiProjectiveFundamentalGroup_multiplicative_int :
    IsQuasiProjectiveFundamentalGroup (Multiplicative ℤ) := by
  let X : Scheme.{0} := Spec (.of (LaurentPolynomial ℂ))
  have hDom : IsDomain (LaurentPolynomial ℂ) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (R := Polynomial ℂ)
      (M := Submonoid.powers (Polynomial.X : Polynomial ℂ)) (S := LaurentPolynomial ℂ)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := ℂ))))
  have hSmAlg : Algebra.Smooth ℂ (LaurentPolynomial ℂ) := inferInstance
  have hFT : Algebra.FiniteType ℂ (LaurentPolynomial ℂ) := inferInstance
  have hAff : X.IsAffineVarietyOver ℂ :=
    (Scheme.isAffineVarietyOver_spec_iff ℂ (LaurentPolynomial ℂ)).mpr ⟨hDom, hFT⟩
  have hSmMor : Smooth (X ↘ Spec (.of ℂ)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @Smooth)]
    simpa only [CommRingCat.hom_ofHom, RingHom.smooth_algebraMap] using hSmAlg
  have hSm : X.IsSmoothVarietyOver ℂ := by
    have _ : X.IsVarietyOver ℂ := hAff.toIsVarietyOver
    exact ⟨⟩
  have hQP : X.IsQuasiProjectiveVarietyOver ℂ := inferInstance
  let he : ContinuousMap.HomotopyEquiv (X.Analytification ℂ) Circle :=
    (puncturedAffineLineHomeomorph.toHomotopyEquiv.trans
      (TauCeti.complSingletonHomotopyEquivSphere (0 : ℂ))).trans
      (TauCeti.sphereCircleHomeomorph (0 : ℂ) one_pos).toHomotopyEquiv
  let x₀ : X.Analytification ℂ :=
    puncturedAffineLineHomeomorph.symm ⟨1, Set.mem_compl_singleton_iff.mpr one_ne_zero⟩
  exact ⟨X, inferInstance, hSm, hQP, x₀,
    ⟨(he.fundamentalGroupMulEquiv x₀).trans (Circle.fundamentalGroupMulEquiv (he.toFun x₀))⟩⟩

/-- **Base case `k = 2` (`U_2(ℤ)`)**: under standard Lean axioms, `U_2(ℤ)` is realized as
`π₁(𝔾_{m,ℂ}^{an}, x)` via `U_2(ℤ) ≃* Multiplicative ℤ`. -/
theorem isQuasiProjectiveFundamentalGroup_upperUnitriangular_int_fin2 :
    IsQuasiProjectiveFundamentalGroup (TauCeti.upperUnitriangularGroup (Fin 2) ℤ) :=
  (isQuasiProjectiveFundamentalGroup_iff_of_mulEquiv
    (upperUnitriangularFin2MulEquiv ℤ)).mpr
    isQuasiProjectiveFundamentalGroup_multiplicative_int

/-- **Integral `k = 2` lattice (`U_2(ℤ) ≤ U_2(ℝ)`)**: under standard Lean axioms, the uniform
lattice `TauCeti.integralUpperUnitriangularSubgroup (Fin 2)` is a quasi-projective fundamental
group. -/
theorem isQuasiProjectiveFundamentalGroup_integralUpperUnitriangular_fin2 :
    IsQuasiProjectiveFundamentalGroup (TauCeti.integralUpperUnitriangularSubgroup (Fin 2)) :=
  (isQuasiProjectiveFundamentalGroup_iff_of_mulEquiv
    (TauCeti.integralUpperUnitriangularMulEquiv (Fin 2))).mp
    isQuasiProjectiveFundamentalGroup_upperUnitriangular_int_fin2

end NonVacuityAndBaseCases

/-! ### 3. Countability and hypothesis-sharpness counterexamples under standard Lean axioms -/

section CountabilityAndSharpness

/-- **Countability of quasi-projective fundamental groups**: under standard Lean axioms, for any
smooth quasi-projective complex variety `X` and any basepoint `x : X.Analytification ℂ`, the
fundamental group `π₁(X^{an}, x)` is countable (since `X.Analytification ℂ` embeds into `ℂℙⁿ` as
a second-countable complex manifold). -/
theorem countable_fundamentalGroup_of_isSmooth_isQuasiProjective
    (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))]
    [hSm : X.IsSmoothVarietyOver ℂ] [hQP : X.IsQuasiProjectiveVarietyOver ℂ]
    (x : X.Analytification ℂ) :
    Countable (FundamentalGroup (X.Analytification ℂ) x) := by
  have hInt : IsIntegral X := hSm.toIsIntegral
  let d : ℕ := X.varietyDim ℂ
  have hSmDim : SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ)) :=
    hSm.smoothOfRelativeDimension ℂ
  let _ : ChartedSpace (Fin d → ℂ) (X.Analytification ℂ) :=
    Kollar.instChartedSpaceSmoothAnalytification X d
  have _ : LocallyPathConnectedSpace (X.Analytification ℂ) :=
    ChartedSpace.locallyPathConnectedSpace (Fin d → ℂ) (X.Analytification ℂ)
  have _ : TauCeti.SemilocallySimplyConnectedSpace (X.Analytification ℂ) :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ, Fin d → ℂ) (X.Analytification ℂ)
  obtain ⟨Y, oY, hY, j, hjOpen, -, hjOver⟩ :=
    (Scheme.isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_of_isIntegral ℂ).mp hQP
  have _ : Y.IsProjectiveOver ℂ := hY.toIsProjectiveOver
  obtain ⟨n, i, hiClosed, hiOver⟩ :=
    Kollar.exists_isClosedImmersion_projectiveSpace_of_isProjectiveOver Y
  let f : X.Analytification ℂ → TauCeti.ComplexProjectiveSpace n :=
    Kollar.projectiveSubmanifoldMap i ∘ j.analytificationMap (K := ℂ)
  have hf_emb : Topology.IsEmbedding f :=
    (Kollar.isClosedEmbedding_projectiveSubmanifoldMap i).isEmbedding.comp
      (j.isOpenEmbedding_analytificationMap (K := ℂ)).isEmbedding
  have _ : SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n)
  have _ : SecondCountableTopology (X.Analytification ℂ) :=
    hf_emb.secondCountableTopology
  exact FundamentalGroup.instCountable x

/-- Every quasi-projective fundamental group is countable (proved under standard Lean axioms). -/
theorem countable_of_isQuasiProjectiveFundamentalGroup
    {Γ : Type*} [Group Γ] (hΓ : IsQuasiProjectiveFundamentalGroup Γ) :
    Countable Γ := by
  obtain ⟨X, oX, hSm, hQP, x, ⟨e⟩⟩ := hΓ
  have _ : Countable (FundamentalGroup (X.Analytification ℂ) x) :=
    countable_fundamentalGroup_of_isSmooth_isQuasiProjective X x
  exact Countable.of_equiv _ e.toEquiv

private noncomputable def realEmbedTopFin3 (r : ℝ) :
    (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) :=
  ⟨fin3Elementary 0 1 (by decide) r, trivial⟩

private lemma injective_realEmbedTopFin3 : Function.Injective realEmbedTopFin3 := by
  intro r s hrs
  have hent := congrArg (fun x : (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) ↦
    (((x : TauCeti.upperUnitriangularGroup (Fin 3) ℝ) : GL (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) 0 1) hrs
  simp only [realEmbedTopFin3, coe_fin3Elementary] at hent
  simpa using hent

private lemma continuous_realEmbedTopFin3 : Continuous realEmbedTopFin3 := by
  refine Continuous.subtype_mk ?_ _
  rw [TauCeti.UpperUnitriangularGroup.continuous_iff]
  refine continuous_matrix fun i j ↦ ?_
  have hfun : (fun r : ℝ ↦
      ((fin3Elementary 0 1 (by decide) r : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      fun r ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + if i = 0 ∧ j = 1 then r else 0 := by
    ext r
    rw [coe_fin3Elementary]
    simp [Matrix.single_apply, eq_comm]
  rw [hfun]
  by_cases hij : i = 0 ∧ j = 1
  · simp only [hij, and_self, ↓reduceIte]
    exact continuous_const.add continuous_id
  · simp only [hij, ↓reduceIte, add_zero]
    exact continuous_const

/-- **Sharpness of `DiscreteTopology` in `Subgroup.IsUniformLattice`** (under standard Lean
axioms): in `U_3(ℝ)`, the ambient subgroup `⊤` satisfies cocompactness (`IsCocompact`), yet
discreteness fails, `IsUniformLattice` fails, and `IsQuasiProjectiveFundamentalGroup ⊤` is **false**
(since `⊤` is uncountable whereas every quasi-projective fundamental group is countable). -/
theorem not_isQuasiProjectiveFundamentalGroup_top_upperUnitriangular_fin3 :
    (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)).IsCocompact ∧
    ¬ DiscreteTopology (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) ∧
    ¬ (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)).IsUniformLattice ∧
    ¬ IsQuasiProjectiveFundamentalGroup
        (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) := by
  have hnot_disc :
      ¬ DiscreteTopology (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) := by
    intro hdisc
    have _ : DiscreteTopology ℝ :=
      DiscreteTopology.of_continuous_injective
        continuous_realEmbedTopFin3 injective_realEmbedTopFin3
    have h0 : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h0 0 rfl
    have hmem : ε / 2 ∈ ({(0 : ℝ)} : Set ℝ) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith)
    have : ε / 2 = 0 := Set.mem_singleton_iff.mp hmem
    linarith
  have hnot_lat :
      ¬ (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)).IsUniformLattice :=
    fun h ↦ hnot_disc h.discreteTopology
  have hnot_qp :
      ¬ IsQuasiProjectiveFundamentalGroup
          (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) := by
    intro hqp
    have _ : Countable (⊤ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) :=
      countable_of_isQuasiProjectiveFundamentalGroup hqp
    have _ : Countable ℝ := injective_realEmbedTopFin3.countable
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr inferInstance)
  exact ⟨inferInstance, hnot_disc, hnot_lat, hnot_qp⟩

/-- **Sharpness of cocompactness on `U_3(ℝ)`** (under standard Lean axioms): the trivial subgroup
`⊥ ≤ U_3(ℝ)` is discrete and realized as `π₁((Spec ℂ)^{an}, x)`, yet fails cocompactness and is
therefore not a uniform lattice. -/
theorem not_isUniformLattice_bot_upperUnitriangular_fin3_and_realized_by_spec_complex :
    DiscreteTopology (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) ∧
    ¬ (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)).IsCocompact ∧
    ¬ (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)).IsUniformLattice ∧
    IsQuasiProjectiveFundamentalGroup
      (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)) := by
  have hnot_comp : ¬ CompactSpace (TauCeti.upperUnitriangularGroup (Fin 3) ℝ) := fun hcomp ↦ by
    have _ : CompactSpace (TauCeti.strictUpperTriangular ℝ (Fin 3)) :=
      (TauCeti.strictUpperTriangularHomeomorph (Fin 3)).symm.compactSpace
    let f : TauCeti.strictUpperTriangular ℝ (Fin 3) → ℝ :=
      fun A ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1
    have hf_cont : Continuous f :=
      (continuous_apply (1 : Fin 3)).comp
        ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val)
    have hf_surj : Function.Surjective f := fun r ↦
      ⟨⟨Matrix.single 0 1 r, TauCeti.single_mem_strictUpperTriangular (by decide) r⟩, by simp [f]⟩
    exact not_compactSpace_iff.mpr inferInstance (hf_surj.compactSpace hf_cont)
  have hnot_coc : ¬ (⊥ : Subgroup (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)).IsCocompact :=
    fun h ↦ hnot_comp (Subgroup.isCocompact_bot_iff.mp h)
  obtain ⟨X, oX, hSm, hQP, x₀, ⟨e₁⟩⟩ :=
    isQuasiProjectiveFundamentalGroup_upperUnitriangular_fin1_top.2
  have _ : Subsingleton (TauCeti.upperUnitriangularGroup (Fin 1) ℝ) :=
    ⟨fun g h ↦ Subtype.ext (Units.ext (Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      rw [TauCeti.UpperUnitriangularGroup.apply_diag g,
        TauCeti.UpperUnitriangularGroup.apply_diag h]))⟩
  have _ : Subsingleton (FundamentalGroup (X.Analytification ℂ) x₀) := e₁.toEquiv.subsingleton
  refine ⟨inferInstance, hnot_coc, fun h ↦ hnot_coc h.toIsCocompact, ?_⟩
  exact ⟨X, oX, hSm, hQP, x₀,
    ⟨{ toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
       right_inv := fun _ ↦ Subsingleton.elim _ _, map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩

end CountabilityAndSharpness

end PaperLib.HodgeTheory
