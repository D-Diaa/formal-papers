/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.MorganNilpotent
public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.Algebra.Lie.GeneralLinear.Borel

import PaperLib.AlgebraicGeometry.HodgeStructure.HeisenbergRealization
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Nilpotent

/-!
# Morgan's Malcev Mixed Hodge Realization for Simply Connected Nilpotent Lie Groups

This module supplies the published external pillar establishing Morgan's Malcev mixed Hodge
property (`PaperLib.HodgeTheory.HasMorganMalcevProperty`) for every finite-dimensional, Hausdorff,
simply connected, nilpotent real Lie group, derives its `@[megatheorem_corollary]` consequences
(including specialization to `GroupLieAlgebra`, real-splitting bigradings, the real upper
unitriangular Lie groups `U_n(ℝ)` under operator-norm manifold topology, and `𝔫_n(ℝ)`), and proves
unconditionally under standard Lean axioms:

1. `PaperLib.HodgeTheory.HasMorganMalcevProperty` on `U_1(ℝ)`, `U_2(ℝ)`, and `U_3(ℝ)`.
2. A positive witness for `PaperLib.HodgeTheory.HasProperMorganH1Weights` on
   `LieAlgebra.TrivialCohomology.heisenbergBigrading`.
3. A joint non-vacuity and nontriviality witness on `U_2(ℤ) ≤ U_2(ℝ)` verifying all hypotheses of
   the pillar together with `Subgroup.IsUniformLattice` and `IsQuasiProjectiveFundamentalGroup`.
4. Sharpness of nilpotency (`[Group.IsNilpotent G]`): every real Lie algebra admitting a Morgan
   mixed Hodge structure is nilpotent (`LieRing.IsNilpotent`), and the solvable non-nilpotent
   upper triangular Lie algebra `TauCeti.upperTriangular ℝ (Fin 2)` admits no Morgan mixed Hodge
   structure.

## Main declarations

* `PaperLib.HodgeTheory.simplyConnected_nilpotent_hasMorganMalcevProperty`: canonical `megatheorem`
  establishing `PaperLib.HodgeTheory.HasMorganMalcevProperty I G` for every finite-dimensional,
  Hausdorff, simply connected, nilpotent real Lie group `G` (Morgan 1978, Theorem 9.4; Malcev
  1949).
* `PaperLib.HodgeTheory.admitsMorganMixedHodgeStructure_leftInvariantDerivation_of_isUniformLattice`
  and its variants
  `PaperLib.HodgeTheory.admitsMorganMixedHodgeStructure_groupLieAlgebra_of_isUniformLattice`,
  `PaperLib.HodgeTheory.exists_realBigradedLieAlgebra_of_isUniformLattice_isQuasiProjective`,
  `PaperLib.HodgeTheory.hasMorganMalcevProperty_upperUnitriangular`,
  `PaperLib.HodgeTheory.admitsMorganMixedHodgeStructure_strictUpperTriangular_of_isUniformLattice`:
  `@[megatheorem_corollary]` specializations to `LeftInvariantDerivation`, `GroupLieAlgebra`,
  real-splitting bigradings, and `U_n(ℝ)` / `𝔫_n(ℝ)`.
* `PaperLib.HodgeTheory.hasMorganMalcevProperty_upperUnitriangular_fin1`,
  `PaperLib.HodgeTheory.hasMorganMalcevProperty_upperUnitriangular_fin2`,
  `PaperLib.HodgeTheory.hasMorganMalcevProperty_upperUnitriangular_fin3`: unconditional proofs under
  standard Lean axioms of `PaperLib.HodgeTheory.HasMorganMalcevProperty` for `U_1(ℝ)`, `U_2(ℝ)`,
  and `U_3(ℝ)`.
* `PaperLib.HodgeTheory.hasProperMorganH1Weights_heisenbergBigrading`,
  `PaperLib.HodgeTheory.isNilpotent_of_admitsMorganMixedHodgeStructure`,
  `PaperLib.HodgeTheory.not_admitsMorganMixedHodgeStructure_upperTriangular_fin2`: unconditional
  witnesses and sharpness results under standard Lean axioms.
-/

public section

open AlgebraicGeometry Manifold TauCeti.Hodge
open scoped ContDiff Manifold TensorProduct

namespace PaperLib.HodgeTheory

/-! ### 1. Published external pillar: Morgan's Malcev mixed Hodge realization -/

section MorganMalcevPillar

/-- **Morgan's Malcev mixed Hodge realization** (J. W. Morgan, *The algebraic topology of smooth
algebraic varieties*, *Publ. Math. IHÉS* **48** (1978), 137–204, Theorem 9.4; A. I. Malcev, *On a
class of homogeneous spaces*, *Izvestiya Akad. Nauk SSSR Ser. Mat.* **13** (1949), 9–32): every
finite-dimensional, Hausdorff, simply connected, nilpotent real Lie group `G` satisfies Morgan's
Malcev mixed Hodge property: whenever a uniform lattice `Γ ≤ G` is isomorphic to the topological
fundamental group `π₁(X^{an}, x)` of a smooth quasi-projective complex variety `X`, the real Lie
algebra `LeftInvariantDerivation I G` admits a Morgan mixed Hodge structure. -/
megatheorem simplyConnected_nilpotent_hasMorganMalcevProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    HasMorganMalcevProperty I G

section GeneralCorollaries

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Direct specialization of Morgan's Malcev theorem to `LeftInvariantDerivation I G`. -/
@[megatheorem_corollary]
theorem admitsMorganMixedHodgeStructure_leftInvariantDerivation_of_isUniformLattice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (Γ : Subgroup G) [Γ.IsUniformLattice] (hΓ : IsQuasiProjectiveFundamentalGroup Γ) :
    AdmitsMorganMixedHodgeStructure (LeftInvariantDerivation I G) :=
  simplyConnected_nilpotent_hasMorganMalcevProperty I G Γ hΓ

/-- Direct specialization of Morgan's Malcev theorem to the tangent Lie algebra
`GroupLieAlgebra I G`. -/
@[megatheorem_corollary]
theorem admitsMorganMixedHodgeStructure_groupLieAlgebra_of_isUniformLattice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (Γ : Subgroup G) [Γ.IsUniformLattice] (hΓ : IsQuasiProjectiveFundamentalGroup Γ) :
    AdmitsMorganMixedHodgeStructure (GroupLieAlgebra I G) :=
  (admitsMorganMixedHodgeStructure_iff_of_lieEquiv
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (BoundarylessManifold.isInteriorPoint (x := (1 : G))))).mp
    (simplyConnected_nilpotent_hasMorganMalcevProperty I G Γ hΓ)

/-- Extraction of a conjugate-symmetric negative real Lie algebra bigrading satisfying `(W)` and
`(H)` on `ℂ ⊗[ℝ] LeftInvariantDerivation I G` for any uniform lattice `Γ ≤ G` realized as a
quasi-projective fundamental group. -/
@[megatheorem_corollary]
theorem exists_realBigradedLieAlgebra_of_isUniformLattice_isQuasiProjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (Γ : Subgroup G) [Γ.IsUniformLattice] (hΓ : IsQuasiProjectiveFundamentalGroup Γ) :
    ∃ 𝔤 : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G),
      LieAlgebra.TrivialCohomology.IsRealBigradedLieAlgebra
        (complexificationConjugation (LeftInvariantDerivation I G)) 𝔤 ∧
      LieAlgebra.TrivialCohomology.HasNegativeBidegrees 𝔤 ∧
      LieAlgebra.TrivialCohomology.HasMorganCohomologyWeights 𝔤 ∧
      (∀ pq : ℤ × ℤ, Module.finrank ℂ (𝔤 pq) = Module.finrank ℂ (𝔤 pq.swap)) ∧
      (∀ (n : ℕ) (pq : ℤ × ℤ),
        Module.finrank ℂ (LieAlgebra.TrivialCohomology.cohomologySubspace 𝔤 n pq) =
          Module.finrank ℂ (LieAlgebra.TrivialCohomology.cohomologySubspace 𝔤 n pq.swap)) :=
  (simplyConnected_nilpotent_hasMorganMalcevProperty I G Γ hΓ).exists_realBigradedLieAlgebra

end GeneralCorollaries

section UpperUnitriangularMalcev

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem simplyConnectedSpace_upperUnitriangularGroup_linftyOp
    (n : Type*) [Fintype n] [LinearOrder n] :
    SimplyConnectedSpace (TauCeti.upperUnitriangularGroup n ℝ) := by
  have htop : (Pi.topologicalSpace : TopologicalSpace (Matrix n n ℝ)) =
      @Matrix.linftyOpTopologicalSpace n n _ _ ℝ _ :=
    (Matrix.linftyOpTopologicalSpace_eq n n ℝ).symm
  have hpi : @SimplyConnectedSpace (TauCeti.upperUnitriangularGroup n ℝ)
      (@instTopologicalSpaceSubtype _ _
        (@Units.instTopologicalSpaceUnits (Matrix n n ℝ)
          Pi.topologicalSpace Matrix.semiring.toMonoid)) :=
    TauCeti.instSimplyConnectedSpaceUpperUnitriangularGroup
  exact @Eq.rec (TopologicalSpace (Matrix n n ℝ)) Pi.topologicalSpace
    (fun τ _ ↦ @SimplyConnectedSpace (TauCeti.upperUnitriangularGroup n ℝ)
      (@instTopologicalSpaceSubtype _ _
        (@Units.instTopologicalSpaceUnits (Matrix n n ℝ) τ Matrix.semiring.toMonoid)))
    hpi (@Matrix.linftyOpTopologicalSpace n n _ _ ℝ _) htop

/-- Morgan's Malcev property for the real upper-unitriangular Lie group `U_n(ℝ)` under its
operator-norm manifold topology. -/
@[megatheorem_corollary]
theorem hasMorganMalcevProperty_upperUnitriangular (n : Type*) [Fintype n] [LinearOrder n] :
    HasMorganMalcevProperty
      𝓘(ℝ, LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix n n ℝ)) (TauCeti.upperUnitriangularGroup n ℝ)))
      (TauCeti.upperUnitriangularGroup n ℝ) := by
  have _ : SimplyConnectedSpace (TauCeti.upperUnitriangularGroup n ℝ) :=
    simplyConnectedSpace_upperUnitriangularGroup_linftyOp n
  have _ : Group.IsNilpotent (TauCeti.upperUnitriangularGroup n ℝ) :=
    TauCeti.UpperUnitriangularGroup.instIsNilpotent
  exact simplyConnected_nilpotent_hasMorganMalcevProperty
    𝓘(ℝ, LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n ℝ)) (TauCeti.upperUnitriangularGroup n ℝ)))
    (TauCeti.upperUnitriangularGroup n ℝ)

@[megatheorem_corollary]
private theorem admitsMorganMixedHodgeStructure_strictUpperTriangular_linftyOp
    {n : Type*} [Fintype n] [LinearOrder n]
    (Γ : Subgroup (TauCeti.upperUnitriangularGroup n ℝ)) [Γ.IsUniformLattice]
    (hQP : IsQuasiProjectiveFundamentalGroup Γ) :
    AdmitsMorganMixedHodgeStructure (TauCeti.strictUpperTriangular ℝ n) :=
  (admitsMorganMixedHodgeStructure_iff_of_lieEquiv
    (TauCeti.Lie.upperUnitriangularLieEquiv n)).mp
    (hasMorganMalcevProperty_upperUnitriangular n Γ hQP)

end UpperUnitriangularMalcev

/-- Every uniform lattice `Γ ≤ U_n(ℝ)` (under the canonical product topology on `U_n(ℝ)`) that is
a quasi-projective fundamental group induces a Morgan mixed Hodge structure on
`TauCeti.strictUpperTriangular ℝ n`. -/
@[megatheorem_corollary]
theorem admitsMorganMixedHodgeStructure_strictUpperTriangular_of_isUniformLattice
    {n : Type*} [Fintype n] [LinearOrder n]
    (Γ : Subgroup (TauCeti.upperUnitriangularGroup n ℝ)) [hΓ : Γ.IsUniformLattice]
    (hQP : IsQuasiProjectiveFundamentalGroup Γ) :
    AdmitsMorganMixedHodgeStructure (TauCeti.strictUpperTriangular ℝ n) := by
  open scoped Matrix.Norms.Operator in
  have htop : (Pi.topologicalSpace : TopologicalSpace (Matrix n n ℝ)) =
      @Matrix.linftyOpTopologicalSpace n n _ _ ℝ _ :=
    (Matrix.linftyOpTopologicalSpace_eq n n ℝ).symm
  open scoped Matrix.Norms.Operator in
  have hlat : @Subgroup.IsUniformLattice (TauCeti.upperUnitriangularGroup n ℝ) _
      (@instTopologicalSpaceSubtype _ _ (@Units.instTopologicalSpaceUnits (Matrix n n ℝ)
        (@Matrix.linftyOpTopologicalSpace n n _ _ ℝ _) Matrix.semiring.toMonoid)) Γ :=
    @Eq.rec (TopologicalSpace (Matrix n n ℝ)) Pi.topologicalSpace
      (fun τ _ ↦ @Subgroup.IsUniformLattice (TauCeti.upperUnitriangularGroup n ℝ) _
        (@instTopologicalSpaceSubtype _ _ (@Units.instTopologicalSpaceUnits (Matrix n n ℝ)
          τ Matrix.semiring.toMonoid)) Γ)
      hΓ (@Matrix.linftyOpTopologicalSpace n n _ _ ℝ _) htop
  exact @admitsMorganMixedHodgeStructure_strictUpperTriangular_linftyOp n _ _ Γ hlat hQP

end MorganMalcevPillar

/-! ### 2. Unconditional base cases and witnesses under standard Lean axioms -/

section StandardAxiomsWitnesses

section UpperUnitriangularBaseCases

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Unconditional base case `k = 1`**: under standard Lean axioms, `U_1(ℝ)` satisfies Morgan's
Malcev mixed Hodge property unconditionally (via
`admitsMorganMixedHodgeStructure_strictUpperTriangular_fin1`). -/
theorem hasMorganMalcevProperty_upperUnitriangular_fin1 :
    HasMorganMalcevProperty
      𝓘(ℝ, LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin 1) (Fin 1) ℝ)) (TauCeti.upperUnitriangularGroup (Fin 1) ℝ)))
      (TauCeti.upperUnitriangularGroup (Fin 1) ℝ) :=
  fun _ _ _ ↦
    (admitsMorganMixedHodgeStructure_iff_of_lieEquiv
      (TauCeti.Lie.upperUnitriangularLieEquiv (Fin 1))).mpr
      admitsMorganMixedHodgeStructure_strictUpperTriangular_fin1

/-- **Unconditional base case `k = 2`**: under standard Lean axioms, `U_2(ℝ)` satisfies Morgan's
Malcev mixed Hodge property unconditionally (via
`admitsMorganMixedHodgeStructure_strictUpperTriangular_fin2`). -/
theorem hasMorganMalcevProperty_upperUnitriangular_fin2 :
    HasMorganMalcevProperty
      𝓘(ℝ, LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (TauCeti.upperUnitriangularGroup (Fin 2) ℝ)))
      (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) :=
  fun _ _ _ ↦
    (admitsMorganMixedHodgeStructure_iff_of_lieEquiv
      (TauCeti.Lie.upperUnitriangularLieEquiv (Fin 2))).mpr
      admitsMorganMixedHodgeStructure_strictUpperTriangular_fin2

/-- **Unconditional base case `k = 3` (Heisenberg)**: under standard Lean axioms, `U_3(ℝ)` satisfies
Morgan's Malcev mixed Hodge property unconditionally (via
`admitsMorganMixedHodgeStructure_strictUpperTriangular_fin3`). -/
theorem hasMorganMalcevProperty_upperUnitriangular_fin3 :
    HasMorganMalcevProperty
      𝓘(ℝ, LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (TauCeti.upperUnitriangularGroup (Fin 3) ℝ)))
      (TauCeti.upperUnitriangularGroup (Fin 3) ℝ) :=
  fun _ _ _ ↦
    (admitsMorganMixedHodgeStructure_iff_of_lieEquiv
      (TauCeti.Lie.upperUnitriangularLieEquiv (Fin 3))).mpr
      admitsMorganMixedHodgeStructure_strictUpperTriangular_fin3

private noncomputable def fin2UpperElementary (r : ℝ) :
    TauCeti.upperUnitriangularGroup (Fin 2) ℝ :=
  have hunitri : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Matrix.single 0 1 r).IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun a b hba ↦ ?_, fun a ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases a <;> simp
  ⟨hunitri.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hunitri⟩

private lemma coe_fin2UpperElementary (r : ℝ) :
    ((fin2UpperElementary r : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      1 + Matrix.single 0 1 r :=
  Matrix.IsUpperUnitriangular.coe_toGL _

/-- **Joint-hypothesis non-vacuity witness**: under standard Lean axioms, the real Lie group
`G = U_2(ℝ)` (with operator-norm manifold topology) and its integral lattice `Γ = U_2(ℤ)` satisfy
every hypothesis of `simplyConnected_nilpotent_hasMorganMalcevProperty` together with
`Subgroup.IsUniformLattice`, `IsQuasiProjectiveFundamentalGroup`, and nontriviality (`Nontrivial G`,
`Γ ≠ ⊥`, `Γ ≠ ⊤`). -/
private theorem exists_simplyConnected_nilpotent_lieGroup_and_quasiProjective_lattice_witness :
    FiniteDimensional ℝ (LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (TauCeti.upperUnitriangularGroup (Fin 2) ℝ))) ∧
    T2Space (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) ∧
    SimplyConnectedSpace (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) ∧
    Group.IsNilpotent (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) ∧
    Nontrivial (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) ∧
    (TauCeti.integralUpperUnitriangularSubgroup (Fin 2)).IsUniformLattice ∧
    TauCeti.integralUpperUnitriangularSubgroup (Fin 2) ≠ ⊥ ∧
    TauCeti.integralUpperUnitriangularSubgroup (Fin 2) ≠ ⊤ ∧
    IsQuasiProjectiveFundamentalGroup (TauCeti.integralUpperUnitriangularSubgroup (Fin 2)) := by
  have htop : (Pi.topologicalSpace : TopologicalSpace (Matrix (Fin 2) (Fin 2) ℝ)) =
      @Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) _ _ ℝ _ :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ).symm
  have hpiLat : @Subgroup.IsUniformLattice (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) _
      (@instTopologicalSpaceSubtype _ _
        (@Units.instTopologicalSpaceUnits (Matrix (Fin 2) (Fin 2) ℝ)
          Pi.topologicalSpace Matrix.semiring.toMonoid))
      (TauCeti.integralUpperUnitriangularSubgroup (Fin 2)) :=
    TauCeti.instIsUniformLatticeIntegralUpperUnitriangularSubgroup (n := Fin 2)
  have hlat : (TauCeti.integralUpperUnitriangularSubgroup (Fin 2)).IsUniformLattice :=
    @Eq.rec (TopologicalSpace (Matrix (Fin 2) (Fin 2) ℝ)) Pi.topologicalSpace
      (fun τ _ ↦ @Subgroup.IsUniformLattice (TauCeti.upperUnitriangularGroup (Fin 2) ℝ) _
        (@instTopologicalSpaceSubtype _ _
          (@Units.instTopologicalSpaceUnits (Matrix (Fin 2) (Fin 2) ℝ) τ
            Matrix.semiring.toMonoid))
        (TauCeti.integralUpperUnitriangularSubgroup (Fin 2)))
      hpiLat (@Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) _ _ ℝ _) htop
  have hne1 : fin2UpperElementary 1 ≠ 1 := by
    intro heq
    have hent := congrArg (fun g : TauCeti.upperUnitriangularGroup (Fin 2) ℝ ↦
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) heq
    rw [coe_fin2UpperElementary] at hent
    simp at hent
  have hmem1 : fin2UpperElementary 1 ∈ TauCeti.integralUpperUnitriangularSubgroup (Fin 2) := by
    rw [TauCeti.mem_integralUpperUnitriangularSubgroup_iff]
    intro i j
    rw [coe_fin2UpperElementary]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.isValue]
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  have hnotMemHalf :
      fin2UpperElementary (1 / 2) ∉ TauCeti.integralUpperUnitriangularSubgroup (Fin 2) := by
    rw [TauCeti.mem_integralUpperUnitriangularSubgroup_iff]
    intro h
    obtain ⟨z, hz⟩ := h 0 1
    rw [coe_fin2UpperElementary] at hz
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
      Matrix.single_apply_same] at hz
    have h2z : ((1 : ℤ) : ℝ) = ((2 * z : ℤ) : ℝ) := by push_cast; linarith
    have h12 : (1 : ℤ) = 2 * z := Int.cast_injective h2z
    omega
  refine ⟨inferInstance, inferInstance, simplyConnectedSpace_upperUnitriangularGroup_linftyOp _,
    TauCeti.UpperUnitriangularGroup.instIsNilpotent, ⟨⟨fin2UpperElementary 1, 1, hne1⟩⟩,
    hlat, ?_, ?_, isQuasiProjectiveFundamentalGroup_integralUpperUnitriangular_fin2⟩
  · intro hbot
    rw [hbot, Subgroup.mem_bot] at hmem1
    exact hne1 hmem1
  · intro htopSub
    exact hnotMemHalf (htopSub ▸ Subgroup.mem_top _)

end UpperUnitriangularBaseCases

open LieAlgebra.TrivialCohomology in
/-- **Positive witness for `HasProperMorganH1Weights`**: under standard Lean axioms, the standard
Morgan bigrading on the complex Heisenberg Lie algebra `TauCeti.heisenberg ℂ` (in which
`E_{01} ∈ 𝔤_{-1, 0}`, `E_{12} ∈ 𝔤_{0, -1}`, and `E_{02} ∈ 𝔤_{-1, -1}`) satisfies proper Morgan
weight bounds (`H¹` is supported strictly in `{(1, 0), (0, 1)}`). -/
theorem hasProperMorganH1Weights_heisenbergBigrading :
    HasProperMorganH1Weights heisenbergBigrading := by
  intro pq hpq
  rw [cohomologySubspace_one_eq_bot_iff, Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨hφ_bd, hφ_coc⟩ := mem_cocycleBidegree_iff.mp hφ
  have hbd := mem_cochainBidegree_iff.mp hφ_bd
  have h10 : pq ≠ (1, 0) := fun h ↦ hpq (by simp [h])
  have h01 : pq ≠ (0, 1) := fun h ↦ hpq (by simp [h])
  have hφX : φ ![TauCeti.heisenbergX ℂ] = 0 := by
    refine hbd ![(-1, 0)] ![TauCeti.heisenbergX ℂ] (fun i ↦ ?_) ?_
    · fin_cases i
      change TauCeti.heisenbergX ℂ ∈ heisenbergBigrading (-1, 0)
      rw [heisenbergBigrading_neg_one_zero]
      exact Submodule.mem_span_singleton_self _
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
      intro heq
      exact h10 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
        simp at this <;> omega)
  have hφY : φ ![TauCeti.heisenbergY ℂ] = 0 := by
    refine hbd ![(0, -1)] ![TauCeti.heisenbergY ℂ] (fun i ↦ ?_) ?_
    · fin_cases i
      change TauCeti.heisenbergY ℂ ∈ heisenbergBigrading (0, -1)
      rw [heisenbergBigrading_zero_neg_one]
      exact Submodule.mem_span_singleton_self _
    · simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
      intro heq
      exact h01 (by ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
        simp at this <;> omega)
  have hφZ : φ ![TauCeti.heisenbergZ ℂ] = 0 := by
    have hdiff := congrArg (fun ψ : Cochain ℂ (TauCeti.heisenberg ℂ) 2 ↦
      ψ ![TauCeti.heisenbergX ℂ, TauCeti.heisenbergY ℂ]) hφ_coc
    rw [ceDiff_one_apply, TauCeti.lie_heisenbergX_heisenbergY] at hdiff
    exact neg_eq_zero.mp hdiff
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, zero_apply]
  conv_lhs => rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ (v 0)]
  rw [cochain_one_add, cochain_one_add, cochain_one_smul, cochain_one_smul, cochain_one_smul,
    hφX, hφY, hφZ]
  ring

end StandardAxiomsWitnesses

/-! ### 3. Sharpness of nilpotency under standard Lean axioms -/

section NilpotencySharpness

private theorem lowerCentralSeries_ratForm_le {𝔤ℚ : Type*} [LieRing 𝔤ℚ] [LieAlgebra ℚ 𝔤ℚ]
    {mhs : MixedHodgeStructure (TauCeti.isBaseChange_restrictScalars_id ℤ ℚ 𝔤ℚ)
      (TauCeti.isBaseChange_ratTensorMap ℂ 𝔤ℚ)}
    (hlie : MixedHodgeStructure.IsLieCompatible mhs) (hW : mhs.WQ (-1) = ⊤) (n : ℕ) :
    (LieModule.lowerCentralSeries ℚ 𝔤ℚ 𝔤ℚ n).toSubmodule ≤ mhs.WQ (-((n : ℤ) + 1)) := by
  induction n with
  | zero =>
    simp only [LieModule.lowerCentralSeries_zero, CharP.cast_eq_zero, zero_add, hW, le_top]
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    have hx : (x : 𝔤ℚ) ∈ mhs.WQ (-1) := hW ▸ Submodule.mem_top
    have hy : (y : 𝔤ℚ) ∈ mhs.WQ (-((k : ℤ) + 1)) := ih y.2
    have hmem := hlie.lie_mem_WQ (-1) (-((k : ℤ) + 1)) x y hx hy
    have hidx : (-1 : ℤ) + -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ) + 1) := by
      push_cast; ring
    exact hidx ▸ hmem

private theorem lowerCentralSeries_extendScalars_le {𝔤ℚ : Type*} [LieRing 𝔤ℚ] [LieAlgebra ℚ 𝔤ℚ]
    (n : ℕ) :
    (LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] 𝔤ℚ) (ℝ ⊗[ℚ] 𝔤ℚ) n).toSubmodule ≤
      Submodule.span ℝ { x : ℝ ⊗[ℚ] 𝔤ℚ |
        ∃ (r : ℝ) (a : 𝔤ℚ), a ∈ LieModule.lowerCentralSeries ℚ 𝔤ℚ 𝔤ℚ n ∧ x = r ⊗ₜ[ℚ] a } := by
  induction n with
  | zero =>
    suffices ∀ x : ℝ ⊗[ℚ] 𝔤ℚ, x ∈ Submodule.span ℝ { x : ℝ ⊗[ℚ] 𝔤ℚ |
        ∃ (r : ℝ) (a : 𝔤ℚ), a ∈ LieModule.lowerCentralSeries ℚ 𝔤ℚ 𝔤ℚ 0 ∧ x = r ⊗ₜ[ℚ] a } from
      fun x _ ↦ this x
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      exact Submodule.subset_span ⟨r, a, by simp only [LieModule.lowerCentralSeries_zero,
        LieSubmodule.mem_top], rfl⟩
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, rfl⟩
    change ⁅(u : ℝ ⊗[ℚ] 𝔤ℚ), (v : ℝ ⊗[ℚ] 𝔤ℚ)⁆ ∈ _
    have hv : (v : ℝ ⊗[ℚ] 𝔤ℚ) ∈ Submodule.span ℝ { x : ℝ ⊗[ℚ] 𝔤ℚ |
        ∃ (r : ℝ) (a : 𝔤ℚ), a ∈ LieModule.lowerCentralSeries ℚ 𝔤ℚ 𝔤ℚ k ∧ x = r ⊗ₜ[ℚ] a } :=
      ih v.2
    set u₀ : ℝ ⊗[ℚ] 𝔤ℚ := (u : ℝ ⊗[ℚ] 𝔤ℚ)
    clear_value u₀
    induction u₀ using TensorProduct.inductionOn with
    | tmul r₁ a =>
      refine Submodule.span_induction (p := fun w _ ↦ ⁅r₁ ⊗ₜ[ℚ] a, w⁆ ∈ Submodule.span ℝ
          { x : ℝ ⊗[ℚ] 𝔤ℚ | ∃ (r : ℝ) (b : 𝔤ℚ),
            b ∈ LieModule.lowerCentralSeries ℚ 𝔤ℚ 𝔤ℚ (k + 1) ∧ x = r ⊗ₜ[ℚ] b })
        ?_ (by simp only [lie_zero, zero_mem])
        (fun _ _ _ _ hw₁ hw₂ ↦ by rw [lie_add]; exact Submodule.add_mem _ hw₁ hw₂)
        (fun s _ _ hw ↦ by rw [lie_smul]; exact Submodule.smul_mem _ s hw) hv
      rintro _ ⟨r₂, b, hb, rfl⟩
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      exact Submodule.subset_span ⟨r₁ * r₂, ⁅a, b⁆, by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (by trivial) hb, rfl⟩
    | add u₁ u₂ hu₁ hu₂ =>
      rw [add_lie]
      exact Submodule.add_mem _ hu₁ hu₂

/-- **Sharpness of nilpotency**: under standard Lean axioms, every real Lie algebra admitting a
Morgan mixed Hodge structure is nilpotent (`LieRing.IsNilpotent`). -/
theorem isNilpotent_of_admitsMorganMixedHodgeStructure
    {𝔤ℝ : Type*} [LieRing 𝔤ℝ] [LieAlgebra ℝ 𝔤ℝ]
    (h : AdmitsMorganMixedHodgeStructure 𝔤ℝ) :
    LieRing.IsNilpotent 𝔤ℝ := by
  obtain ⟨𝔤ℚ, hLR, hLA, _, eℝ, mhs, hlie, hW, _, _⟩ := h
  obtain ⟨m, hm⟩ := mhs.WQ_bot
  let N : ℕ := Int.toNat (-m)
  have hle_rat : (LieModule.lowerCentralSeries ℚ 𝔤ℚ 𝔤ℚ N).toSubmodule ≤ ⊥ := by
    refine (lowerCentralSeries_ratForm_le hlie hW N).trans ?_
    have hNm : -((N : ℤ) + 1) ≤ m := by
      have : (-m : ℤ) ≤ (N : ℤ) := Int.self_le_toNat (-m)
      omega
    exact (mhs.WQ_monotone hNm).trans hm.le
  have hlcs_rat : LieModule.lowerCentralSeries ℚ 𝔤ℚ 𝔤ℚ N = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ (LieSubmodule.mem_bot _).mpr
      ((Submodule.mem_bot ℚ).mp (hle_rat hx))
  have hlcs_real : LieModule.lowerCentralSeries ℝ (ℝ ⊗[ℚ] 𝔤ℚ) (ℝ ⊗[ℚ] 𝔤ℚ) N = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ (LieSubmodule.mem_bot _).mpr <|
      (Submodule.mem_bot ℝ).mp <|
        (Submodule.span_le.mpr ?_) (lowerCentralSeries_extendScalars_le N hx)
    rintro _ ⟨r, a, ha, rfl⟩
    rw [hlcs_rat, LieSubmodule.mem_bot] at ha
    rw [ha, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  have _ : LieModule.IsNilpotent (ℝ ⊗[ℚ] 𝔤ℚ) (ℝ ⊗[ℚ] 𝔤ℚ) :=
    (LieModule.isNilpotent_iff ℝ (ℝ ⊗[ℚ] 𝔤ℚ) (ℝ ⊗[ℚ] 𝔤ℚ)).mpr ⟨N, hlcs_real⟩
  exact Function.Injective.lieModuleIsNilpotent (R := ℝ)
    (f := eℝ.symm.toLieHom) (g := eℝ.symm.toLinearEquiv.toLinearMap)
    (fun x y ↦ (eℝ.symm.map_lie x y).symm) eℝ.symm.injective

/-- **Counterexample showing sharpness of `[Group.IsNilpotent G]`**: under standard Lean axioms, the
solvable non-nilpotent three-dimensional real upper-triangular Borel Lie algebra
`TauCeti.upperTriangular ℝ (Fin 2)` admits no Morgan mixed Hodge structure. -/
theorem not_admitsMorganMixedHodgeStructure_upperTriangular_fin2 :
    ¬ AdmitsMorganMixedHodgeStructure (TauCeti.upperTriangular ℝ (Fin 2)) := by
  intro hmhs
  have hnil := isNilpotent_of_admitsMorganMixedHodgeStructure hmhs
  obtain ⟨N, hN⟩ := (LieModule.isNilpotent_iff ℝ (TauCeti.upperTriangular ℝ (Fin 2))
    (TauCeti.upperTriangular ℝ (Fin 2))).mp hnil
  let H : TauCeti.upperTriangular ℝ (Fin 2) :=
    ⟨Matrix.single 0 0 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩
  let E : TauCeti.upperTriangular ℝ (Fin 2) :=
    ⟨Matrix.single 0 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩
  have hHE : ⁅H, E⁆ = E := by
    apply Subtype.ext
    ext i j
    change (H.1 * E.1 - E.1 * H.1) i j = E.1 i j
    fin_cases i <;> fin_cases j <;>
      simp only [H, E, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single_apply] <;>
      norm_num
  have hmem : ∀ n : ℕ,
      E ∈ LieModule.lowerCentralSeries ℝ (TauCeti.upperTriangular ℝ (Fin 2))
        (TauCeti.upperTriangular ℝ (Fin 2)) n := by
    intro n
    induction n with
    | zero => simp only [LieModule.lowerCentralSeries_zero, LieSubmodule.mem_top]
    | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, ← hHE]
      exact LieSubmodule.lie_mem_lie (by trivial) ih
  have hE0 := hmem N
  rw [hN, LieSubmodule.mem_bot] at hE0
  have hent := congrArg (fun A : TauCeti.upperTriangular ℝ (Fin 2) ↦
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hE0
  simp [E] at hent

end NilpotencySharpness

end PaperLib.HodgeTheory
