/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DiscreteValuationRing.NonarchimedeanNorm.Basic
public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Int.LeastGreatest
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Lattice

/-!
# DVR Lattice Norms, Central-Fiber Reduction, Simultaneous Diagonalization, and Lifting

Theory (under standard Lean axioms) of lattice norms, central-fiber reduction to the residue field,
simultaneous
diagonalization, filtration lifting, and unconditional basis lifting over a discrete valuation ring
`R` with fraction field `K` and residue field `κ(R) = IsLocalRing.ResidueField R`:

## Main declarations

- `IsDiscreteValuationRing.latticeNorm`, `IsDiscreteValuationRing.IsPrimitive`,
  `IsDiscreteValuationRing.diagonalizes_latticeNorm_tfae`: lattice norm `χ_Λ`, primitive vectors,
  and the three-way basis characterization of `χ_Λ`-diagonalizing bases.
- `IsDiscreteValuationRing.fiberSpace`, `IsDiscreteValuationRing.res₀`,
  `IsDiscreteValuationRing.res₀_surjective`, `IsDiscreteValuationRing.basisOfRes₀Lift`,
  `IsDiscreteValuationRing.basisOfRes₀`: central fiber `Λ ⧸ 𝔪Λ` over `κ(R)` and Nakayama
  lifting/reduction of bases.
- `IsDiscreteValuationRing.reduceNorm`,
  `IsDiscreteValuationRing.exists_simultaneous_diagonalizes_latticeNorm`,
  `IsDiscreteValuationRing.reduceNorm_diagonalizes_of_simultaneous`,
  `IsDiscreteValuationRing.relativeWeightMultiset_reduceNorm_eq`: central-fiber reduction `χ₀`,
  simultaneous diagonalization of `(χ, χ_Λ)`, and invariance of relative weights under reduction.
- `IsDiscreteValuationRing.HasUnitSpread`, `IsDiscreteValuationRing.liftFiltration`,
  `IsDiscreteValuationRing.liftNorm`, `IsDiscreteValuationRing.reduceNorm_liftNorm`,
  `IsDiscreteValuationRing.liftNorm_reduceNorm`,
  `IsDiscreteValuationRing.relativeWeightMultiset_liftNorm_eq`: canonical filtration lifting and the
  exact mutual-inverse bijection with `reduceNorm` on unit-spread norms.
- `IsDiscreteValuationRing.basisLiftNorm`, `IsDiscreteValuationRing.reduceNorm_basisLiftNorm`,
  `IsDiscreteValuationRing.relativeWeightMultiset_basisLiftNorm_eq`: unconditional basis-lifted
  right-inverse to `reduceNorm` preserving relative weights for arbitrary norms `η` on `fiberSpace`.
-/

@[expose] public section

open scoped Pointwise

namespace IsDiscreteValuationRing

/-! ### Central fiber `Λ ⧸ 𝔪Λ` over the residue field -/

section FiberSpace

variable {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

/-- The central fiber `Λ ⧸ 𝔪Λ` of an `R`-lattice `Λ` over the residue field `κ(R)`. -/
abbrev fiberSpace (Λ : Submodule R V) : Type _ :=
  Λ ⧸ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R Λ))

instance instModuleResidueFieldFiberSpace (Λ : Submodule R V) :
    Module (IsLocalRing.ResidueField R) (fiberSpace Λ) :=
  (Module.isTorsionBySet_quotient_ideal_smul Λ (IsLocalRing.maximalIdeal R)).module

instance instIsScalarTowerResidueFieldFiberSpace (Λ : Submodule R V) :
    IsScalarTower R (IsLocalRing.ResidueField R) (fiberSpace Λ) :=
  ⟨fun r c x ↦ by
    change (IsLocalRing.residue R r * c) • x = r • (c • x)
    rw [mul_smul]; rfl⟩

/-- Canonical reduction map `res₀ : Λ →ₗ[R] fiberSpace Λ`. -/
def res₀ (Λ : Submodule R V) : Λ →ₗ[R] fiberSpace Λ := Submodule.mkQ _

@[simp] lemma res₀_smul (Λ : Submodule R V) (r : R) (s : Λ) :
    res₀ Λ (r • s) = IsLocalRing.residue R r • res₀ Λ s := rfl

/-- The central-fiber reduction map `res₀ Λ : Λ →ₗ[R] fiberSpace Λ` is surjective. -/
lemma res₀_surjective (Λ : Submodule R V) : Function.Surjective (res₀ Λ) :=
  Submodule.mkQ_surjective _

theorem instFiniteFiberSpace {K : Type*} [Field K] [Algebra R K] [Module K V]
    [IsScalarTower R K V] (Λ : Submodule R V) [Submodule.IsFullLattice K Λ] :
    Module.Finite (IsLocalRing.ResidueField R) (fiberSpace Λ) :=
  have := Submodule.IsLattice.finite K Λ
  Module.Finite.of_restrictScalars_finite R _ _

instance instFiniteFiberSpaceOfFinite (Λ : Submodule R V) [Module.Finite R Λ] :
    Module.Finite (IsLocalRing.ResidueField R) (fiberSpace Λ) :=
  Module.Finite.of_restrictScalars_finite R _ _

end FiberSpace

/-! ### DVR lattice norms, basis characterization, reduction, and lifting -/

section LatticeNorms

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma algebraMap_ne_zero_of_ne_zero {r : R} (hr : r ≠ 0) : algebraMap R K r ≠ 0 := by
  simpa [map_eq_zero_iff _ (IsFractionRing.injective R K)] using hr

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private lemma extendOfIsLattice_repr_of_mem {Λ : Submodule R V} [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) (s : Λ) (i : ι) :
    (b.extendOfIsFullLattice K).repr s.1 i = algebraMap R K (b.repr s i) := by
  have := Fintype.ofFinite ι
  have hsum : s.1 = ∑ j : ι, algebraMap R K (b.repr s j) • b.extendOfIsFullLattice K j := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, algebraMap_smul,
      Module.Basis.extendOfIsFullLattice_apply] using congrArg Subtype.val (b.sum_repr s).symm
  have hrep := congrArg (fun x ↦ (b.extendOfIsFullLattice K).repr x i) hsum
  classical
  simp only [map_sum, LinearEquiv.map_smul, Module.Basis.repr_self] at hrep
  simpa [Finsupp.single_apply, Algebra.algebraMap_eq_smul_one] using hrep

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private lemma mem_lattice_iff_repr_mem_range {Λ : Submodule R V} [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) (s : V) :
    s ∈ Λ ↔ ∀ i, (b.extendOfIsFullLattice K).repr s i ∈ Set.range (algebraMap R K) := by
  have := Fintype.ofFinite ι
  refine ⟨fun hs i ↦ ⟨b.repr ⟨s, hs⟩ i, (extendOfIsLattice_repr_of_mem R K b ⟨s, hs⟩ i).symm⟩,
    fun h ↦ ?_⟩
  choose r hr using h
  rw [← (b.extendOfIsFullLattice K).sum_repr s]
  exact Λ.sum_mem fun i _ ↦ by
    rw [← hr i, algebraMap_smul, Module.Basis.extendOfIsFullLattice_apply]
    exact Λ.smul_mem (r i) (b i).2

private lemma ofBasis_extend_nonneg_iff {Λ : Submodule R V} [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) (s : V) :
    (0 : WithTop ℝ) ≤ NonarchimedeanNorm.ofBasis (dvrAddVal R K) (b.extendOfIsFullLattice K)
      (fun _ ↦ 0) s ↔ s ∈ Λ := by
  rw [NonarchimedeanNorm.ofBasis_def, NonarchimedeanNorm.le_iInf_withTop_iff,
    mem_lattice_iff_repr_mem_range R K b]
  simp [dvrAddVal_nonneg_iff_mem_range]

private lemma ofBasis_extend_ge_int_iff {Λ : Submodule R V} [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) {ϖ : R} (hϖ : Irreducible ϖ) (n : ℤ) (s : V) :
    ((n : ℝ) : WithTop ℝ) ≤ NonarchimedeanNorm.ofBasis (dvrAddVal R K) (b.extendOfIsFullLattice K)
      (fun _ ↦ 0) s ↔ ∃ t : Λ, s = algebraMap R K ϖ ^ n • t.1 := by
  have hϖK := algebraMap_ne_zero_of_ne_zero R K hϖ.ne_zero
  set ψ := NonarchimedeanNorm.ofBasis (dvrAddVal R K) (b.extendOfIsFullLattice K) (fun _ ↦ 0)
  have hiff : ((n : ℝ) : WithTop ℝ) ≤ ψ s ↔ (0 : WithTop ℝ) ≤ ψ (algebraMap R K ϖ ^ (-n) • s) := by
    rw [ψ.map_smul, dvrAddVal_zpow_uniformizer R K hϖ]
    cases ψ s with
    | top => simp
    | coe r =>
      simp only [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      push_cast; constructor <;> intro h <;> linarith
  rw [hiff, ofBasis_extend_nonneg_iff]
  refine ⟨fun hm ↦ ⟨⟨_, hm⟩, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  · rw [smul_smul, ← zpow_add₀ hϖK, add_neg_cancel, zpow_zero, one_smul]
  · rw [ht, smul_smul, ← zpow_add₀ hϖK, neg_add_cancel, zpow_zero, one_smul]; exact t.2

private lemma ofBasis_extend_eq_int {Λ : Submodule R V} [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) {s : V} (hs : s ≠ 0) :
    ∃ n : ℤ, NonarchimedeanNorm.ofBasis (dvrAddVal R K) (b.extendOfIsFullLattice K)
      (fun _ ↦ 0) s = (n : ℝ) := by
  have hne : Nonempty ι := by
    by_contra h; have : IsEmpty ι := not_nonempty_iff.mp h
    exact hs ((b.extendOfIsFullLattice K).repr.injective (by ext i; exact (IsEmpty.false i).elim))
  set ψ := NonarchimedeanNorm.ofBasis (dvrAddVal R K) (b.extendOfIsFullLattice K) (fun _ ↦ 0)
  obtain ⟨i, hi⟩ := NonarchimedeanNorm.exists_eq_iInf_withTop
    (fun j ↦ dvrAddVal R K ((b.extendOfIsFullLattice K).repr s j) + ((0 : ℝ) : WithTop ℝ))
  have hval : ψ s = dvrAddVal R K ((b.extendOfIsFullLattice K).repr s i) := by
    rw [show ψ s = _ from rfl, NonarchimedeanNorm.ofBasis_def, ← hi, WithTop.coe_zero, add_zero]
  have hci : (b.extendOfIsFullLattice K).repr s i ≠ 0 := fun h0 ↦
    hs (ψ.map_eq_top_iff.mp (by rw [hval, h0, dvrAddVal_zero]))
  obtain ⟨n, hn⟩ := dvrAddVal_eq_int_of_ne_zero R K hci
  exact ⟨n, hval.trans hn⟩

/-- The non-Archimedean lattice norm `χ_Λ` associated to a full `R`-lattice `Λ ⊂ V`. -/
noncomputable def latticeNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ] :
    NonarchimedeanNorm (dvrAddVal R K) V :=
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  have : Module.Free R Λ := Submodule.IsLattice.free K Λ
  NonarchimedeanNorm.ofBasis (dvrAddVal R K) ((Module.Free.chooseBasis R Λ).extendOfIsFullLattice K)
    (fun _ ↦ 0)

/-- A vector `s ∈ V` lies in `Λ` if and only if its lattice norm is nonnegative. -/
theorem latticeNorm_nonneg_iff (Λ : Submodule R V) [Submodule.IsFullLattice K Λ] (s : V) :
    (0 : WithTop ℝ) ≤ latticeNorm R K Λ s ↔ s ∈ Λ := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  have : Module.Free R Λ := Submodule.IsLattice.free K Λ
  exact ofBasis_extend_nonneg_iff R K (Module.Free.chooseBasis R Λ) s

/-- A vector `s ∈ V` has lattice norm `≥ n` if and only if `s ∈ ϖ^n Λ`. -/
theorem latticeNorm_ge_int_iff (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ϖ : R} (hϖ : Irreducible ϖ) (n : ℤ) (s : V) :
    ((n : ℝ) : WithTop ℝ) ≤ latticeNorm R K Λ s ↔ ∃ t : Λ, s = algebraMap R K ϖ ^ n • t.1 := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  have : Module.Free R Λ := Submodule.IsLattice.free K Λ
  exact ofBasis_extend_ge_int_iff R K (Module.Free.chooseBasis R Λ) hϖ n s

/-- Every nonzero vector has integer-valued lattice norm. -/
theorem latticeNorm_eq_int_of_ne_zero (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {s : V} (hs : s ≠ 0) : ∃ n : ℤ, latticeNorm R K Λ s = (n : ℝ) := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  have : Module.Free R Λ := Submodule.IsLattice.free K Λ
  exact ofBasis_extend_eq_int R K (Module.Free.chooseBasis R Λ) hs

/-- The lattice norm equals `ofBasis` for the `K`-extension of any finite `R`-basis of `Λ`. -/
theorem latticeNorm_eq_ofBasis (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) :
    latticeNorm R K Λ = NonarchimedeanNorm.ofBasis (dvrAddVal R K) (b.extendOfIsFullLattice K)
      (fun _ ↦ 0) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R; ext s
  by_cases hs : s = 0; · simp [hs]
  obtain ⟨n, hn⟩ := latticeNorm_eq_int_of_ne_zero R K Λ hs
  obtain ⟨m, hm⟩ := ofBasis_extend_eq_int R K b hs
  have hiff : ∀ k : ℤ, ((k : ℝ) : WithTop ℝ) ≤ latticeNorm R K Λ s ↔
      ((k : ℝ) : WithTop ℝ) ≤ NonarchimedeanNorm.ofBasis (dvrAddVal R K)
        (b.extendOfIsFullLattice K) (fun _ ↦ 0) s := fun k ↦
    (latticeNorm_ge_int_iff R K Λ hϖ k s).trans (ofBasis_extend_ge_int_iff R K b hϖ k s).symm
  have h1 : n ≤ m := by
    have := (hiff n).mp (hn ▸ le_rfl); rw [hm, WithTop.coe_le_coe] at this; exact_mod_cast this
  have h2 : m ≤ n := by
    have := (hiff m).mpr (hm ▸ le_rfl); rw [hn, WithTop.coe_le_coe] at this; exact_mod_cast this
  rw [hn, hm, le_antisymm h1 h2]

/-- The `K`-extension of any finite `R`-basis of `Λ` diagonalizes `latticeNorm R K Λ`. -/
theorem latticeNorm_diagonalizes_extendOfIsLattice (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) :
    (latticeNorm R K Λ).Diagonalizes (b.extendOfIsFullLattice K) := by
  rw [latticeNorm_eq_ofBasis R K Λ b]; exact NonarchimedeanNorm.diagonalizes_ofBasis _ _

@[simp, grind =] lemma latticeNorm_apply_basis (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R Λ) (i : ι) :
    latticeNorm R K Λ (b i).1 = 0 := by
  rw [latticeNorm_eq_ofBasis R K Λ b, ← Module.Basis.extendOfIsFullLattice_apply K b i,
    NonarchimedeanNorm.ofBasis_apply_basis]; rfl

/-- The filtration level `l` of `latticeNorm R K Λ` equals `ϖ^{⌈l⌉} Λ`. -/
theorem latticeNorm_toFiltration_eq (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ϖ : R} (hϖ : Irreducible ϖ) (l : ℝ) :
    ((latticeNorm R K Λ).toFiltration l : Set V) =
      {s : V | ∃ t : Λ, s = algebraMap R K ϖ ^ ⌈l⌉ • t.1} := by
  ext s
  change (l : WithTop ℝ) ≤ latticeNorm R K Λ s ↔ ∃ t : Λ, s = algebraMap R K ϖ ^ ⌈l⌉ • t.1
  rw [← latticeNorm_ge_int_iff R K Λ hϖ ⌈l⌉ s]
  by_cases hs : s = 0; · subst hs; simp
  obtain ⟨n, hn⟩ := latticeNorm_eq_int_of_ne_zero R K Λ hs
  rw [hn, WithTop.coe_le_coe, WithTop.coe_le_coe, Int.cast_le, Int.ceil_le]

/-- An element `s ∈ Λ` is primitive if `s ≠ 0` and `a • s ∈ Λ → a ∈ R` for all `a ∈ K`. -/
def IsPrimitive (Λ : Submodule R V) (s : V) : Prop :=
  s ∈ Λ ∧ s ≠ 0 ∧ ∀ a : K, a • s ∈ Λ → a ∈ Set.range (algebraMap R K)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [IsScalarTower R K V] in
lemma isPrimitive_def (Λ : Submodule R V) (s : V) :
    IsPrimitive R K Λ s ↔ s ∈ Λ ∧ s ≠ 0 ∧ ∀ a : K, a • s ∈ Λ → a ∈ Set.range (algebraMap R K) :=
  Iff.rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [IsScalarTower R K V] in
@[simp, grind =] lemma isPrimitive_iff (Λ : Submodule R V) (s : V) :
    IsPrimitive R K Λ s ↔ s ∈ Λ ∧ s ≠ 0 ∧ ∀ a : K, a • s ∈ Λ → a ∈ Set.range (algebraMap R K) :=
  Iff.rfl

/-- An element `s ∈ V` is primitive in `Λ` if and only if `latticeNorm R K Λ s = 0`. -/
theorem isPrimitive_iff_latticeNorm_eq_zero (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {s : V} : IsPrimitive R K Λ s ↔ latticeNorm R K Λ s = 0 := by
  refine ⟨fun ⟨hsΛ, hs0, hprim⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨n, hn⟩ := latticeNorm_eq_int_of_ne_zero R K Λ hs0
    have hn0 : (0 : ℤ) ≤ n := by
      have := (latticeNorm_nonneg_iff R K Λ s).mpr hsΛ
      rw [hn, ← WithTop.coe_zero, WithTop.coe_le_coe] at this; exact_mod_cast this
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
    have hmem : algebraMap R K ϖ ^ (-n) • s ∈ Λ := by
      rw [← latticeNorm_nonneg_iff R K Λ, (latticeNorm R K Λ).map_smul,
        dvrAddVal_zpow_uniformizer R K hϖ, hn, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_le_coe]; push_cast; linarith
    have hr := (dvrAddVal_nonneg_iff_mem_range R K _).mpr (hprim _ hmem)
    rw [dvrAddVal_zpow_uniformizer R K hϖ, ← WithTop.coe_zero, WithTop.coe_le_coe] at hr
    have hnle : n ≤ 0 := by
      have : (0 : ℝ) ≤ (-n : ℤ) := hr; push_cast at this
      exact_mod_cast (by linarith : (n : ℝ) ≤ 0)
    rw [hn, show n = 0 by omega]; simp
  · refine ⟨(latticeNorm_nonneg_iff R K Λ s).mp (h0 ▸ le_rfl),
      fun hs0 ↦ by simp [hs0] at h0, fun a ha ↦ ?_⟩
    rw [← dvrAddVal_nonneg_iff_mem_range R K]
    simpa [(latticeNorm R K Λ).map_smul, h0] using (latticeNorm_nonneg_iff R K Λ _).mpr ha

lemma res₀_eq_zero_iff_latticeNorm_pos (Λ : Submodule R V) [Submodule.IsFullLattice K Λ] (s : Λ) :
    res₀ Λ s = 0 ↔ (0 : WithTop ℝ) < latticeNorm R K Λ s.1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [res₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hϖ.maximalIdeal_eq,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  have h1 : (∃ t ∈ (⊤ : Submodule R Λ), ϖ • t = s) ↔
      ((1 : ℤ) : ℝ) ≤ latticeNorm R K Λ s.1 := by
    rw [latticeNorm_ge_int_iff R K Λ hϖ 1 s.1]
    exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, by simpa [algebraMap_smul] using congrArg Subtype.val ht.symm⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, trivial, Subtype.ext (by simpa [algebraMap_smul] using ht.symm)⟩⟩
  rw [h1]; by_cases hs : s.1 = 0; · simp [hs]
  obtain ⟨n, hn⟩ := latticeNorm_eq_int_of_ne_zero R K Λ hs
  rw [hn, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_lt_coe]
  exact ⟨fun h ↦ by push_cast at h ⊢; linarith, fun h ↦ by
    have : (0 : ℤ) < n := by exact_mod_cast h
    have : (1 : ℤ) ≤ n := this; exact_mod_cast this⟩

/-- A lattice vector `s ∈ Λ` is primitive if and only if its central-fiber image is nonzero. -/
theorem isPrimitive_iff_res₀_ne_zero (Λ : Submodule R V) [Submodule.IsFullLattice K Λ] (s : Λ) :
    IsPrimitive R K Λ s.1 ↔ res₀ Λ s ≠ 0 := by
  rw [isPrimitive_iff_latticeNorm_eq_zero, ne_eq, res₀_eq_zero_iff_latticeNorm_pos R K Λ, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h ((latticeNorm_nonneg_iff R K Λ s.1).mpr s.2)⟩

/-- Every nonzero vector in `V` can be scaled by a unit of `K` to a primitive element of `Λ`. -/
theorem exists_scale_primitive (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {s : V} (hs : s ≠ 0) : ∃ a : Kˣ, IsPrimitive R K Λ ((a : K) • s) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨n, hn⟩ := latticeNorm_eq_int_of_ne_zero R K Λ hs
  have hne : algebraMap R K ϖ ^ (-n) ≠ 0 :=
    zpow_ne_zero _ (algebraMap_ne_zero_of_ne_zero R K hϖ.ne_zero)
  refine ⟨Units.mk0 _ hne, (isPrimitive_iff_latticeNorm_eq_zero R K Λ).mpr ?_⟩
  rw [Units.val_mk0, (latticeNorm R K Λ).map_smul, dvrAddVal_zpow_uniformizer R K hϖ, hn,
    ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe]; push_cast; ring

/-- **Characterization of bases diagonalizing the lattice norm**: a `K`-basis `s` of `V`
diagonalizes `latticeNorm R K Λ` iff it is a `Kˣ`-rescaling of an `R`-basis of `Λ`, iff
membership in `Λ` is detected coordinatewise. -/
theorem diagonalizes_latticeNorm_tfae (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Fintype ι] (s : Module.Basis ι K V) :
    List.TFAE
      [ ∃ (b : ι → Kˣ) (s' : Module.Basis ι R Λ), ∀ i, s i = (b i : K) • (s' i : V),
        ∀ a : ι → K, (∑ i, a i • s i ∈ Λ ↔ ∀ i, a i • s i ∈ Λ),
        (latticeNorm R K Λ).Diagonalizes s ] := by
  tfae_have 1 → 3 := by
    rintro ⟨b, s', hs⟩
    have hseq : s = (s'.extendOfIsFullLattice K).unitsSMul b := by
      ext i; simp [hs i, Module.Basis.unitsSMul_apply, Units.smul_def]
    rw [hseq]
    exact NonarchimedeanNorm.diagonalizes_scale
      (latticeNorm_diagonalizes_extendOfIsLattice R K Λ s') b
  tfae_have 3 → 2 := fun hdiag a ↦ by
    classical
    rw [← latticeNorm_nonneg_iff R K Λ, hdiag, NonarchimedeanNorm.le_iInf_withTop_iff]
    refine forall_congr' fun i ↦ ?_
    rw [← latticeNorm_nonneg_iff R K Λ, (latticeNorm R K Λ).map_smul]
    have hrep : s.repr (∑ j, a j • s j) i = a i := by
      simp [map_sum, Finsupp.single_apply]
    rw [hrep]
  tfae_have 2 → 1 := fun hcond ↦ by
    choose c hc using fun i ↦ exists_scale_primitive R K Λ (s.ne_zero i)
    let t : ι → Λ := fun i ↦ ⟨(c i : K) • s i, (hc i).1⟩
    have hli : LinearIndependent R t := by
      rw [linearIndependent_iff']; intro u g hsum i hi
      have hK : ∑ j ∈ u, (algebraMap R K (g j) * (c j : K)) • s j = 0 := by
        simpa [t, Submodule.coe_sum, algebraMap_smul, mul_smul] using congrArg Subtype.val hsum
      have h0 := linearIndependent_iff'.mp s.linearIndependent u _ hK i hi
      exact IsFractionRing.injective R K (by
        rw [_root_.map_zero]; exact (mul_eq_zero.mp h0).resolve_right (c i).ne_zero)
    have hsp : ⊤ ≤ Submodule.span R (Set.range t) := by
      intro x _
      have hmem : ∀ i, s.repr x.1 i • s i ∈ Λ :=
        (hcond (s.repr x.1)).mp (by rw [s.sum_repr]; exact x.2)
      have hrange : ∀ i, s.repr x.1 i * ((c i)⁻¹ : K) ∈ Set.range (algebraMap R K) := fun i ↦
        (hc i).2.2 _ (by
          have : (s.repr x.1 i * ((c i)⁻¹ : K)) • (t i).1 = s.repr x.1 i • s i := by
            simp [t, smul_smul]
          rw [this]; exact hmem i)
      choose r hr using hrange
      have hx_eq : x = ∑ i : ι, r i • t i := Subtype.ext <| by
        rw [Submodule.coe_sum, ← s.sum_repr x.1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K (r i), hr i]; simp [t, smul_smul]
      rw [hx_eq]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨fun i ↦ (c i)⁻¹, Module.Basis.mk hli hsp, fun i ↦ ?_⟩; simp [t, smul_smul]
  tfae_finish

omit [IsFractionRing R K] in
lemma span_eq_top_of_res₀Lift (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) : ⊤ ≤ Submodule.span R (Set.range E) := by
  have := Fintype.ofFinite ι
  let N := Submodule.span R (Set.range E)
  have hle : (⊤ : Submodule R Λ) ≤ N ⊔ IsLocalRing.maximalIdeal R • (⊤ : Submodule R Λ) := by
    intro x _
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (e.repr (res₀ Λ x) i)
    let y : Λ := ∑ i : ι, r i • E i
    have hyN : y ∈ N := Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hres : res₀ Λ (x - y) = 0 := by
      rw [map_sub, sub_eq_zero, map_sum]; conv_lhs => rw [← e.sum_repr (res₀ Λ x)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [res₀_smul, hE i]; exact congrArg (· • e i) (hr i).symm
    rw [res₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hres
    rw [show x = y + (x - y) by abel]; exact Submodule.add_mem_sup hyN hres
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  have hfg : (⊤ : Submodule R Λ).FG :=
    (Module.Finite.iff_fg (N := (⊤ : Submodule R Λ))).mp inferInstance
  exact Submodule.le_of_le_smul_of_le_jacobson hfg
    (le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal (R := R)).symm) hle

include K in
lemma linearIndependent_of_res₀Lift (Λ : Submodule R V)
    {ι : Type*} (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) : LinearIndependent R E := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [linearIndependent_iff']; intro u g hsum; by_contra hall; push Not at hall
  let t := u.filter fun i ↦ g i ≠ 0
  have htne : t.Nonempty := by obtain ⟨i, hi, hg⟩ := hall; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hg⟩⟩
  obtain ⟨i₀, hi₀t, hmin⟩ :=
    Finset.exists_min_image t (fun i ↦ dvrAddVal R K (algebraMap R K (g i))) htne
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀t).2
  obtain ⟨m, hm⟩ := dvrAddVal_eq_int_of_ne_zero R K (algebraMap_ne_zero_of_ne_zero R K hgi₀)
  have hq : ∀ i ∈ u,
      algebraMap R K ϖ ^ (-m) * algebraMap R K (g i) ∈ Set.range (algebraMap R K) := by
    intro i hi; rw [← dvrAddVal_nonneg_iff_mem_range R K]
    by_cases hgi : g i = 0; · simp [hgi]
    have hge := hmin i (Finset.mem_filter.mpr ⟨hi, hgi⟩)
    rw [dvrAddVal_mul, dvrAddVal_zpow_uniformizer R K hϖ]
    obtain ⟨k, hk⟩ := dvrAddVal_eq_int_of_ne_zero R K (algebraMap_ne_zero_of_ne_zero R K hgi)
    rw [hm, hk, WithTop.coe_le_coe] at hge
    rw [hk, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
    push_cast at hge ⊢; linarith
  choose q hq using hq
  have hsum_q : ∑ i ∈ u.attach, q i.1 i.2 • E i.1 = 0 := Subtype.ext <| by
    have h0 : ∑ i ∈ u, algebraMap R K (g i) • (E i).1 = 0 := by
      simpa [Submodule.coe_sum, algebraMap_smul] using congrArg Subtype.val hsum
    have hV : ∑ i ∈ u, (algebraMap R K ϖ ^ (-m) * algebraMap R K (g i)) • (E i).1 = 0 := by
      simpa only [Finset.smul_sum, smul_smul, smul_zero] using
        congrArg (algebraMap R K ϖ ^ (-m) • ·) h0
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hV, ← Finset.sum_attach u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K (q i.1 i.2), hq i.1 i.2]
  have hres_q : ∑ i ∈ u.attach, IsLocalRing.residue R (q i.1 i.2) • e i.1 = 0 := by
    have h1 := congrArg (res₀ Λ) hsum_q
    rw [map_sum, _root_.map_zero] at h1
    simpa only [res₀_smul, hE] using h1
  have hq0 : IsLocalRing.residue R (q i₀ (Finset.mem_filter.mp hi₀t).1) = 0 := by
    have := linearIndependent_iff'.mp e.linearIndependent u (fun i ↦
      if hi : i ∈ u then IsLocalRing.residue R (q i hi) else 0)
      (by rw [← hres_q, ← Finset.sum_attach]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2])
      i₀ (Finset.mem_filter.mp hi₀t).1
    simpa [(Finset.mem_filter.mp hi₀t).1] using this
  have hunit : IsUnit (q i₀ (Finset.mem_filter.mp hi₀t).1) := by
    rw [← dvrAddVal_eq_zero_iff_isUnit R K, hq, dvrAddVal_mul,
      dvrAddVal_zpow_uniformizer R K hϖ, hm, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_eq_coe]; push_cast; ring
  exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0) hunit

/-- Lifting a `κ(R)`-basis of `fiberSpace Λ` to `Λ` yields an `R`-basis of `Λ` (Nakayama). -/
noncomputable def basisOfRes₀Lift (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) : Module.Basis ι R Λ :=
  Module.Basis.mk (linearIndependent_of_res₀Lift R K Λ e E hE)
    (span_eq_top_of_res₀Lift R K Λ e E hE)

@[simp] lemma basisOfRes₀Lift_apply (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) (i : ι) :
    basisOfRes₀Lift R K Λ e E hE i = E i := by simp [basisOfRes₀Lift]

lemma span_eq_top_of_res₀ (Λ : Submodule R V)
    {ι : Type*} [Finite ι] (E : Module.Basis ι R Λ) :
    ⊤ ≤ Submodule.span (IsLocalRing.ResidueField R) (Set.range (fun i ↦ res₀ Λ (E i))) := by
  have := Fintype.ofFinite ι
  intro σ _; obtain ⟨x, rfl⟩ := res₀_surjective Λ σ
  rw [← E.sum_repr x, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ by
    rw [res₀_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma linearIndependent_of_res₀ (Λ : Submodule R V)
    {ι : Type*} (E : Module.Basis ι R Λ) :
    LinearIndependent (IsLocalRing.ResidueField R) (fun i ↦ res₀ Λ (E i)) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [linearIndependent_iff']; intro u c hsum i hi
  choose r hr using fun j ↦ Ideal.Quotient.mk_surjective (c j)
  have hres : res₀ Λ (∑ j ∈ u, r j • E j) = 0 := by
    rw [map_sum, ← hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [res₀_smul]; exact congrArg (· • res₀ Λ (E j)) (hr j)
  rw [res₀, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hϖ.maximalIdeal_eq,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hres
  obtain ⟨t, _, ht⟩ := hres
  have hcoord : ϖ * E.repr t i = r i := by
    have h1 := congrArg (fun z ↦ E.repr z i) ht
    simp only [map_sum, LinearEquiv.map_smul, Module.Basis.repr_self] at h1
    simpa [Finsupp.single_apply, hi] using h1
  rw [← hr i]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [hϖ.maximalIdeal_eq, ← hcoord, Ideal.mem_span_singleton]; exact dvd_mul_right _ _)

/-- Reduction of an `R`-basis of `Λ` to a `κ(R)`-basis of `fiberSpace Λ`. -/
noncomputable def basisOfRes₀ (Λ : Submodule R V)
    {ι : Type*} [Finite ι] (E : Module.Basis ι R Λ) :
    Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ) :=
  Module.Basis.mk (linearIndependent_of_res₀ R Λ E) (span_eq_top_of_res₀ R Λ E)

@[simp] lemma basisOfRes₀_apply (Λ : Submodule R V)
    {ι : Type*} [Finite ι] (E : Module.Basis ι R Λ) (i : ι) :
    basisOfRes₀ R Λ E i = res₀ Λ (E i) := by simp [basisOfRes₀]

lemma finrank_fiberSpace_eq (Λ : Submodule R V) [Submodule.IsFullLattice K Λ] :
    Module.finrank (IsLocalRing.ResidueField R) (fiberSpace Λ) = Module.finrank K V := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  have : Module.Free R Λ := Submodule.IsLattice.free K Λ
  let b := Module.Free.chooseBasis R Λ
  have := Fintype.ofFinite (Module.Free.ChooseBasisIndex R Λ)
  rw [Module.finrank_eq_card_basis (basisOfRes₀ R Λ b),
    Module.finrank_eq_card_basis (b.extendOfIsFullLattice K)]

/-! ### Reduction of norms and simultaneous diagonalization -/

lemma exists_max_on_coset (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {χ : NonarchimedeanNorm (dvrAddVal R K) V} (hχ : χ.IsDiagonalizable)
    {σ : fiberSpace Λ} (hσ : σ ≠ 0) :
    ∃ s₀ : Λ, res₀ Λ s₀ = σ ∧ ∀ s : Λ, res₀ Λ s = σ → χ s.1 ≤ χ s₀.1 := by
  classical
  obtain ⟨b, hb⟩ := hχ
  obtain ⟨M, hM⟩ := NonarchimedeanNorm.bddAbove_relDiff_of_diagonalizes χ (latticeNorm R K Λ) hb
  let S : Set ℝ := {r : ℝ | ∃ s : Λ, res₀ Λ s = σ ∧ χ s.1 = (r : WithTop ℝ)}
  obtain ⟨s_init, hs_init⟩ := res₀_surjective Λ σ
  have hs_ne : ∀ s : Λ, res₀ Λ s = σ → s.1 ≠ 0 := fun s hs h0 ↦
    hσ (hs ▸ by rw [show s = 0 from Subtype.ext h0, _root_.map_zero])
  have hS_ne : S.Nonempty := by
    have hnt := χ.map_ne_top_iff.mpr (hs_ne s_init hs_init)
    lift χ s_init.1 to ℝ using hnt with r hr
    exact ⟨r, s_init, hs_init, hr.symm⟩
  have hS_bdd : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨s, hs, hr⟩
    have h0 : latticeNorm R K Λ s.1 = 0 :=
      (isPrimitive_iff_latticeNorm_eq_zero R K Λ).mp
        ((isPrimitive_iff_res₀_ne_zero R K Λ s).mpr (hs ▸ hσ))
    have hmem : r = (χ s.1).untopD 0 - (latticeNorm R K Λ s.1).untopD 0 := by
      rw [hr, h0, WithTop.untopD_coe, ← WithTop.coe_zero, WithTop.untopD_coe, sub_zero]
    exact hM ⟨s.1, hs_ne s hs, hmem⟩
  have hS_mem_coset : ∀ r ∈ S, ∃ (i : Fin (Module.finrank K V)) (n : ℤ),
      r = (n : ℝ) + (χ (b i)).untopD 0 := by
    rintro r ⟨s, hs, hr⟩
    have hfin_ne : Nonempty (Fin (Module.finrank K V)) := by
      by_contra h; have : IsEmpty _ := not_nonempty_iff.mp h
      exact hs_ne s hs (b.repr.injective (by ext i; exact (IsEmpty.false i).elim))
    obtain ⟨i, hi⟩ := NonarchimedeanNorm.exists_eq_iInf_withTop
      (fun j ↦ dvrAddVal R K (b.repr s.1 j) + χ (b j))
    have hval : (r : WithTop ℝ) = dvrAddVal R K (b.repr s.1 i) + χ (b i) := by
      rw [← hr, hb s.1, ← hi]
    have hci : b.repr s.1 i ≠ 0 := fun h0 ↦
      WithTop.coe_ne_top (hval.trans (by rw [h0, dvrAddVal_zero, top_add]))
    obtain ⟨n, hn⟩ := dvrAddVal_eq_int_of_ne_zero R K hci
    have hbi : χ (b i) = ((χ (b i)).untopD 0 : ℝ) := by
      cases hv : χ (b i) with
      | top => exact (b.ne_zero i (χ.map_eq_top_iff.mp hv)).elim
      | coe c => simp
    rw [hn, hbi, ← WithTop.coe_add, WithTop.coe_eq_coe] at hval
    exact ⟨i, n, hval⟩
  let Z : Fin (Module.finrank K V) → Set ℤ := fun i ↦ {n : ℤ | (n : ℝ) + (χ (b i)).untopD 0 ∈ S}
  let I : Finset (Fin (Module.finrank K V)) := Finset.univ.filter fun i ↦ (Z i).Nonempty
  have hIne : I.Nonempty := by
    obtain ⟨r, hr⟩ := hS_ne; obtain ⟨i, n, rfl⟩ := hS_mem_coset r hr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨n, hr⟩⟩⟩
  have hmaxZ : ∀ i ∈ I, ∃ m : ℤ, m ∈ Z i ∧ ∀ n ∈ Z i, n ≤ m := fun i hi ↦ by
    refine Int.exists_greatest_of_bdd ⟨⌈M - (χ (b i)).untopD 0⌉, fun n hn ↦ ?_⟩
      (Finset.mem_filter.mp hi).2
    have hnb : (n : ℝ) ≤ M - (χ (b i)).untopD 0 := by have := hS_bdd _ hn; linarith
    exact Int.cast_le (R := ℝ).mp (hnb.trans (Int.le_ceil _))
  choose m hm_mem hm_max using hmaxZ
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image I.attach
    (fun i ↦ (m i.1 i.2 : ℝ) + (χ (b i.1)).untopD 0) (by simpa using hIne)
  obtain ⟨s₀, hs₀, hχs₀⟩ := hm_mem i₀.1 i₀.2
  refine ⟨s₀, hs₀, fun s hs ↦ ?_⟩
  lift χ s.1 to ℝ using χ.map_ne_top_iff.mpr (hs_ne s hs) with r hr
  obtain ⟨i, n, rfl⟩ := hS_mem_coset r ⟨s, hs, hr.symm⟩
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨n, s, hs, hr.symm⟩⟩
  rw [hχs₀, WithTop.coe_le_coe]
  have h1 : (n : ℝ) ≤ (m i hiI : ℝ) := by exact_mod_cast hm_max i hiI n ⟨s, hs, hr.symm⟩
  have h2 := hmax ⟨i, hiI⟩ (Finset.mem_attach _ _)
  linarith

/-- The reduced norm `χ₀` on the central fiber `fiberSpace Λ` over the trivially valued residue
field `κ(R)`, given by `χ₀(σ) = sup { χ(s) | s ∈ Λ, res₀(s) = σ }` for `σ ≠ 0`. -/
noncomputable def reduceNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (χ : NonarchimedeanNorm (dvrAddVal R K) V) (hχ : χ.IsDiagonalizable) :
    NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ) where
  toFun σ := by
    classical
    exact if h : σ = 0 then ⊤ else χ (exists_max_on_coset R K Λ hχ h).choose.1
  map_zero' := by simp
  map_eq_top_iff' σ := by
    classical split_ifs with h; · simp [h]
    · simp only [h, iff_false, χ.map_ne_top_iff]
      intro h0
      let s₀ := (exists_max_on_coset R K Λ hχ h).choose
      have hs₀ : res₀ Λ s₀ = σ := (exists_max_on_coset R K Λ hχ h).choose_spec.1
      exact h (hs₀ ▸ by rw [show s₀ = 0 from Subtype.ext h0, _root_.map_zero])
  map_smul' a σ := by
    classical
    by_cases ha : a = 0; · subst ha; simp
    by_cases hσ : σ = 0; · subst hσ; simp
    have haσ : a • σ ≠ 0 := smul_ne_zero ha hσ
    simp only [hσ, haσ, ↓reduceDIte, NonarchimedeanNorm.trivAddVal_of_ne_zero ha, zero_add]
    obtain ⟨u_r, hu_r⟩ := IsLocalRing.residue_surjective a
    have hu_unit : IsUnit u_r := by
      by_contra hnu
      exact ha (hu_r ▸ Ideal.Quotient.eq_zero_iff_mem.mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    obtain ⟨u, rfl⟩ := hu_unit
    set s₁ := (exists_max_on_coset R K Λ hχ hσ).choose
    set s₂ := (exists_max_on_coset R K Λ hχ haσ).choose
    have hs₁ := (exists_max_on_coset R K Λ hχ hσ).choose_spec
    have hs₂ := (exists_max_on_coset R K Λ hχ haσ).choose_spec
    have hval_u : dvrAddVal R K (algebraMap R K (u : R)) = 0 :=
      (dvrAddVal_eq_zero_iff_isUnit R K _).mpr u.isUnit
    have hval_uinv : dvrAddVal R K (algebraMap R K ((u⁻¹ : Rˣ) : R)) = 0 :=
      (dvrAddVal_eq_zero_iff_isUnit R K _).mpr u⁻¹.isUnit
    refine le_antisymm ?_ ?_
    · have hle := hs₁.2 (((u⁻¹ : Rˣ) : R) • s₂) (by
        rw [res₀_smul, hs₂.1, ← hu_r, ← smul_assoc, smul_eq_mul, ← map_mul, Units.inv_mul,
          map_one, one_smul])
      rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K, χ.map_smul, hval_uinv, zero_add] at hle
      exact hle
    · have hle := hs₂.2 ((u : R) • s₁) (by rw [res₀_smul, hs₁.1, hu_r])
      rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K, χ.map_smul, hval_u, zero_add] at hle
      exact hle
  min_le_map_add' σ₁ σ₂ := by
    classical
    by_cases h1 : σ₁ = 0; · subst h1; simp
    by_cases h2 : σ₂ = 0; · subst h2; simp
    by_cases h12 : σ₁ + σ₂ = 0; · rw [h12]; simp
    simp only [h1, h2, h12, ↓reduceDIte]
    set s₁ := (exists_max_on_coset R K Λ hχ h1).choose
    set s₂ := (exists_max_on_coset R K Λ hχ h2).choose
    have hres : res₀ Λ (s₁ + s₂) = σ₁ + σ₂ := by
      rw [map_add, (exists_max_on_coset R K Λ hχ h1).choose_spec.1,
        (exists_max_on_coset R K Λ hχ h2).choose_spec.1]
    exact le_trans (χ.min_le_map_add s₁.1 s₂.1)
      ((exists_max_on_coset R K Λ hχ h12).choose_spec.2 (s₁ + s₂) hres)

lemma le_reduceNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {χ : NonarchimedeanNorm (dvrAddVal R K) V} (hχ : χ.IsDiagonalizable)
    {s : Λ} (hs : res₀ Λ s ≠ 0) :
    χ s.1 ≤ reduceNorm R K Λ χ hχ (res₀ Λ s) := by
  classical
  change χ s.1 ≤ if h : res₀ Λ s = 0 then ⊤ else _
  simp only [hs, ↓reduceDIte]
  exact (exists_max_on_coset R K Λ hχ hs).choose_spec.2 s rfl

/-- Every nonzero vector in `fiberSpace Λ` admits a lattice lift attaining `reduceNorm`. -/
theorem exists_lift_eq_reduceNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {χ : NonarchimedeanNorm (dvrAddVal R K) V} (hχ : χ.IsDiagonalizable)
    {σ : fiberSpace Λ} (hσ : σ ≠ 0) :
    ∃ s : Λ, res₀ Λ s = σ ∧ χ s.1 = reduceNorm R K Λ χ hχ σ := by
  classical
  refine ⟨(exists_max_on_coset R K Λ hχ hσ).choose,
    (exists_max_on_coset R K Λ hχ hσ).choose_spec.1, ?_⟩
  change _ = if h : σ = 0 then ⊤ else _
  simp only [hσ, ↓reduceDIte]

/-- **Simultaneous diagonalization with a lattice norm**: every diagonalizable norm `χ` on `V`
admits an `R`-basis `E` of `Λ` whose `K`-extension simultaneously diagonalizes `χ` and
`latticeNorm R K Λ`, attaining `reduceNorm R K Λ χ hχ` on every basis vector. -/
theorem exists_simultaneous_diagonalizes_latticeNorm (Λ : Submodule R V)
    [Submodule.IsFullLattice K Λ]
    (χ : NonarchimedeanNorm (dvrAddVal R K) V) (hχ : χ.IsDiagonalizable) :
    ∃ E : Module.Basis (Fin (Module.finrank K V)) R Λ,
      χ.Diagonalizes (E.extendOfIsFullLattice K) ∧
      (latticeNorm R K Λ).Diagonalizes (E.extendOfIsFullLattice K) ∧
      ∀ i, χ (E i).1 = reduceNorm R K Λ χ hχ (res₀ Λ (E i)) := by
  classical
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  set χ₀ := reduceNorm R K Λ χ hχ
  obtain ⟨e0, he0⟩ := NonarchimedeanNorm.exists_diagonalizes_trivAddVal χ₀
  let e := e0.reindex (Fin.castOrderIso (finrank_fiberSpace_eq R K Λ)).toEquiv
  have he : χ₀.Diagonalizes e := NonarchimedeanNorm.diagonalizes_reindex he0 _
  choose E hE_res hE_val using fun i ↦ exists_lift_eq_reduceNorm R K Λ hχ (e.ne_zero i)
  let Eb := basisOfRes₀Lift R K Λ e E hE_res
  let EK := Eb.extendOfIsFullLattice K
  refine ⟨Eb, fun s ↦ ?_, latticeNorm_diagonalizes_extendOfIsLattice R K Λ Eb,
    fun i ↦ by simp [Eb, hE_res i, hE_val i]; rfl⟩
  refine le_antisymm ?_ ?_
  · by_cases hs : s = 0
    · subst hs; exact (NonarchimedeanNorm.le_iInf_withTop_iff _ _).mpr fun _ ↦ by simp
    have hne : Nonempty (Fin (Module.finrank K V)) := by
      by_contra h; have : IsEmpty _ := not_nonempty_iff.mp h
      exact hs (EK.repr.injective (by ext i; exact (IsEmpty.false i).elim))
    set a := EK.repr s
    set μ := ⨅ i, (dvrAddVal R K (a i) + χ (EK i))
    have hμ_ne : μ ≠ ⊤ := by
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra hall; push Not at hall
        exact hs (EK.repr.injective (by ext i; rw [_root_.map_zero]; exact hall i))
      exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr
        ⟨(dvrAddVal_ne_top_iff R K).mpr hj, χ.map_ne_top_iff.mpr (EK.ne_zero j)⟩)
        (NonarchimedeanNorm.iInf_withTop_le _ j)
    let S : Finset (Fin (Module.finrank K V)) :=
      Finset.univ.filter fun i ↦ dvrAddVal R K (a i) + χ (EK i) = μ
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := NonarchimedeanNorm.exists_eq_iInf_withTop
        (fun j ↦ dvrAddVal R K (a j) + χ (EK j))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀S, hmin_a⟩ := Finset.exists_min_image S (fun i ↦ dvrAddVal R K (a i)) hSne
    have hai₀ : a i₀ ≠ 0 := fun h0 ↦
      hμ_ne ((Finset.mem_filter.mp hi₀S).2 ▸ by rw [h0, dvrAddVal_zero, top_add])
    obtain ⟨n₀, hn₀⟩ := dvrAddVal_eq_int_of_ne_zero R K hai₀
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
    have hϖK := algebraMap_ne_zero_of_ne_zero R K hϖ.ne_zero
    have hr_ex : ∀ i ∈ S, algebraMap R K ϖ ^ (-n₀) * a i ∈ Set.range (algebraMap R K) := by
      intro i hi; rw [← dvrAddVal_nonneg_iff_mem_range R K, dvrAddVal_mul,
        dvrAddVal_zpow_uniformizer R K hϖ]
      have hge := hmin_a i hi
      cases hv : dvrAddVal R K (a i) with
      | top => simp
      | coe c =>
        rw [hn₀, hv, WithTop.coe_le_coe] at hge
        rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]; push_cast; linarith
    choose r hr using hr_ex
    let t : Λ := ∑ i ∈ S.attach, r i.1 i.2 • Eb i.1
    have ht_eq : algebraMap R K ϖ ^ n₀ • t.1 = ∑ i ∈ S, a i • EK i := by
      rw [Submodule.coe_sum, Finset.smul_sum, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, ← algebraMap_smul K (r i.1 i.2), hr i.1 i.2, smul_smul,
        ← mul_assoc, ← zpow_add₀ hϖK, add_neg_cancel, zpow_zero, one_mul,
        Module.Basis.extendOfIsFullLattice_apply]
    have hres_t : res₀ Λ t = ∑ i ∈ S.attach, IsLocalRing.residue R (r i.1 i.2) • e i.1 := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [res₀_smul]; simp [Eb, hE_res]
    have hunit : IsUnit (r i₀ hi₀S) := by
      rw [← dvrAddVal_eq_zero_iff_isUnit R K, hr i₀ hi₀S, dvrAddVal_mul,
        dvrAddVal_zpow_uniformizer R K hϖ, hn₀, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_eq_coe]; push_cast; ring
    have hres_i₀_ne : IsLocalRing.residue R (r i₀ hi₀S) ≠ 0 := fun h0 ↦
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) hunit
    have hrepr_i₀ : e.repr (res₀ Λ t) i₀ = IsLocalRing.residue R (r i₀ hi₀S) := by
      rw [hres_t, map_sum]
      simp only [LinearEquiv.map_smul, Module.Basis.repr_self]
      have : (∑ x ∈ S.attach, (IsLocalRing.residue R (r x.1 x.2)) • Finsupp.single x.1 (1 : _)) i₀ =
          ∑ x ∈ S.attach, if x.1 = i₀ then IsLocalRing.residue R (r x.1 x.2) else 0 := by
        simp [Finsupp.single_apply]
      rw [this, Finset.sum_eq_single ⟨i₀, hi₀S⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ i₀ from fun h ↦ hb (Subtype.ext h)]
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    have hrest_ne : res₀ Λ t ≠ 0 := fun h0 ↦
      hres_i₀_ne (by rw [← hrepr_i₀, h0, _root_.map_zero]; rfl)
    have hχt_le : χ t.1 ≤ χ (EK i₀) := by
      calc χ t.1 ≤ χ₀ (res₀ Λ t) := le_reduceNorm R K Λ hχ hrest_ne
        _ ≤ NonarchimedeanNorm.trivAddVal _ (e.repr (res₀ Λ t) i₀) + χ₀ (e i₀) := by
            rw [he (res₀ Λ t)]; exact NonarchimedeanNorm.iInf_withTop_le _ i₀
        _ = χ (EK i₀) := by
            rw [hrepr_i₀, NonarchimedeanNorm.trivAddVal_of_ne_zero hres_i₀_ne, zero_add,
              ← hE_val i₀, Module.Basis.extendOfIsFullLattice_apply, basisOfRes₀Lift_apply]
    have hχS_le : χ (∑ i ∈ S, a i • EK i) ≤ μ := by
      rw [← ht_eq, χ.map_smul, dvrAddVal_zpow_uniformizer R K hϖ, ← hn₀,
        ← (Finset.mem_filter.mp hi₀S).2]
      exact add_le_add_right hχt_le _
    have hχSc_gt : μ < χ (∑ i ∈ Sᶜ, a i • EK i) := by
      refine χ.lt_map_sum _ _ (lt_top_iff_ne_top.mpr hμ_ne) fun i hi ↦ ?_
      rw [χ.map_smul]
      exact lt_of_le_of_ne (NonarchimedeanNorm.iInf_withTop_le _ i)
        (Ne.symm (by simpa [S] using hi))
    have hs_split : s = (∑ i ∈ S, a i • EK i) + (∑ i ∈ Sᶜ, a i • EK i) := by
      rw [Finset.sum_add_sum_compl, EK.sum_repr]
    rw [hs_split, χ.map_add_eq_left_of_lt (lt_of_le_of_lt hχS_le hχSc_gt)]
    exact hχS_le
  · conv_rhs => rw [← EK.sum_repr s]
    exact χ.le_map_sum Finset.univ _ fun i _ ↦ by
      rw [χ.map_smul]; exact NonarchimedeanNorm.iInf_withTop_le _ i

/-- **Reduction preserves diagonalizing bases**: any `R`-basis `E` of `Λ` whose `K`-extension
diagonalizes `χ` projects to a `κ(R)`-basis diagonalizing `reduceNorm R K Λ χ hχ` with
`reduceNorm (res₀ (E i)) = χ (E i)`. -/
theorem reduceNorm_diagonalizes_of_simultaneous (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {χ : NonarchimedeanNorm (dvrAddVal R K) V} (hχ : χ.IsDiagonalizable)
    {ι : Type*} [Finite ι] {E : Module.Basis ι R Λ}
    (hE : χ.Diagonalizes (E.extendOfIsFullLattice K)) :
    (reduceNorm R K Λ χ hχ).Diagonalizes (basisOfRes₀ R Λ E) ∧
    ∀ i, reduceNorm R K Λ χ hχ (res₀ Λ (E i)) = χ (E i).1 := by
  classical
  have := Fintype.ofFinite ι
  set χ₀ := reduceNorm R K Λ χ hχ
  set e := basisOfRes₀ R Λ E
  have hval_le : ∀ (s : Λ) (i : ι), e.repr (res₀ Λ s) i ≠ 0 → χ s.1 ≤ χ (E i).1 := by
    intro s i hci
    have hres_eq : IsLocalRing.residue R (E.repr s i) = e.repr (res₀ Λ s) i := by
      have h1 := congrArg (fun σ ↦ e.repr σ i) (congrArg (res₀ Λ) (E.sum_repr s).symm)
      simp only [map_sum, res₀_smul, LinearEquiv.map_smul] at h1
      have h2 : ∀ j, e.repr (res₀ Λ (E j)) = Finsupp.single j 1 := fun j ↦ by
        rw [← basisOfRes₀_apply R Λ E j]; exact e.repr_self j
      simp only [h2] at h1
      simpa [Finsupp.single_apply] using h1.symm
    have hunit : IsUnit (E.repr s i) := by
      by_contra hnu
      exact hci (hres_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    have hreprK := extendOfIsLattice_repr_of_mem R K E s i
    calc χ s.1 ≤ dvrAddVal R K ((E.extendOfIsFullLattice K).repr s.1 i) + χ (E i).1 := by
            rw [hE s.1]
            exact (NonarchimedeanNorm.iInf_withTop_le _ i).trans_eq
              (by rw [Module.Basis.extendOfIsFullLattice_apply])
      _ = χ (E i).1 := by rw [hreprK, (dvrAddVal_eq_zero_iff_isUnit R K _).mpr hunit, zero_add]
  have hval_i : ∀ i, χ₀ (res₀ Λ (E i)) = χ (E i).1 := fun i ↦ by
    have hne : res₀ Λ (E i) ≠ 0 := by
      rw [← basisOfRes₀_apply R Λ E i]; exact e.ne_zero i
    obtain ⟨s, hs_res, hs_val⟩ := exists_lift_eq_reduceNorm R K Λ hχ hne
    refine le_antisymm ?_ (le_reduceNorm R K Λ hχ hne)
    rw [← hs_val]; exact hval_le s i (by
      rw [hs_res, ← basisOfRes₀_apply R Λ E i, e.repr_self]; simp)
  refine ⟨fun σ ↦ ?_, hval_i⟩
  refine le_antisymm ?_ ?_
  · by_cases hσ : σ = 0
    · subst hσ; exact (NonarchimedeanNorm.le_iInf_withTop_iff _ _).mpr fun _ ↦ by simp
    obtain ⟨s, hs_res, hs_val⟩ := exists_lift_eq_reduceNorm R K Λ hχ hσ
    rw [NonarchimedeanNorm.le_iInf_withTop_iff]; intro i
    by_cases hci : e.repr σ i = 0; · simp [hci]
    rw [NonarchimedeanNorm.trivAddVal_of_ne_zero hci, zero_add, basisOfRes₀_apply, hval_i i,
      ← hs_val]
    exact hval_le s i (hs_res.symm ▸ hci)
  · conv_rhs => rw [← e.sum_repr σ]
    exact χ₀.le_map_sum Finset.univ _ fun i _ ↦ by
      rw [χ₀.map_smul]; exact NonarchimedeanNorm.iInf_withTop_le _ i

/-- **Invariance of relative weights under central-fiber reduction**. -/
theorem relativeWeightMultiset_reduceNorm_eq (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (χ : NonarchimedeanNorm (dvrAddVal R K) V) (hχ : χ.IsDiagonalizable) :
    NonarchimedeanNorm.relativeWeightMultiset χ (latticeNorm R K Λ) =
      NonarchimedeanNorm.relativeWeightMultiset (reduceNorm R K Λ χ hχ)
        (NonarchimedeanNorm.trivial (IsLocalRing.ResidueField R) (fiberSpace Λ)) := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  obtain ⟨E, hEχ, hEΛ, hEval⟩ := exists_simultaneous_diagonalizes_latticeNorm R K Λ χ hχ
  have hred := (reduceNorm_diagonalizes_of_simultaneous R K Λ hχ hEχ).1
  rw [NonarchimedeanNorm.relativeWeightMultiset_eq_of_diagonalizes hEχ hEΛ,
    NonarchimedeanNorm.relativeWeightMultiset_eq_of_diagonalizes hred
      (NonarchimedeanNorm.trivial_diagonalizes _),
    NonarchimedeanNorm.relativeWeightMultisetOfBasis_def,
    NonarchimedeanNorm.relativeWeightMultisetOfBasis_def]
  congr 1; ext i
  rw [Module.Basis.extendOfIsFullLattice_apply, latticeNorm_apply_basis, basisOfRes₀_apply, hEval i,
    NonarchimedeanNorm.trivial_of_ne_zero (by
      rw [← basisOfRes₀_apply R Λ E i]; exact (basisOfRes₀ R Λ E).ne_zero i)]

/-! ### Lifting of norms, unit-spread bijection, and unconditional basis lifting -/

/-- A norm `η` over a trivially valued field has *unit spread* (maximal jump width `≤ 1`) when
`η(σ₁) - η(σ₂) ≤ 1` for all nonzero `σ₁, σ₂`. -/
def HasUnitSpread {κ U : Type*} [Field κ] [AddCommGroup U] [Module κ U]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal κ) U) : Prop :=
  ∀ σ₁ σ₂ : U, σ₁ ≠ 0 → σ₂ ≠ 0 → η σ₁ ≤ (1 : WithTop ℝ) + η σ₂

lemma hasUnitSpread_def {κ U : Type*} [Field κ] [AddCommGroup U] [Module κ U]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal κ) U) :
    HasUnitSpread η ↔ ∀ σ₁ σ₂ : U, σ₁ ≠ 0 → σ₂ ≠ 0 → η σ₁ ≤ (1 : WithTop ℝ) + η σ₂ := Iff.rfl

@[simp, grind =] lemma hasUnitSpread_iff {κ U : Type*} [Field κ] [AddCommGroup U] [Module κ U]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal κ) U) :
    HasUnitSpread η ↔ ∀ σ₁ σ₂ : U, σ₁ ≠ 0 → σ₂ ≠ 0 → η σ₁ ≤ (1 : WithTop ℝ) + η σ₂ := Iff.rfl

lemma hasUnitSpread_iff_of_diagonalizes {κ U ι : Type*} [Field κ] [AddCommGroup U] [Module κ U]
    [Finite ι] {η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal κ) U}
    {e : Module.Basis ι κ U} (he : η.Diagonalizes e) :
    HasUnitSpread η ↔ ∀ i j : ι, η (e i) ≤ (1 : WithTop ℝ) + η (e j) := by
  have := Fintype.ofFinite ι
  refine ⟨fun h i j ↦ h (e i) (e j) (e.ne_zero i) (e.ne_zero j), fun h σ₁ σ₂ h1 h2 ↦ ?_⟩
  have hne : Nonempty ι := by
    by_contra hem; have : IsEmpty ι := not_nonempty_iff.mp hem
    exact h1 (e.repr.injective (by ext i; exact (IsEmpty.false i).elim))
  obtain ⟨i, hi⟩ : ∃ i, e.repr σ₁ i ≠ 0 := by
    by_contra hall; push Not at hall
    exact h1 (e.repr.injective (by ext i; rw [_root_.map_zero]; exact hall i))
  obtain ⟨j, hj⟩ := NonarchimedeanNorm.exists_eq_iInf_withTop
    (fun k ↦ NonarchimedeanNorm.trivAddVal κ (e.repr σ₂ k) + η (e k))
  have h2_eq : η σ₂ = η (e j) := by
    have hcj : e.repr σ₂ j ≠ 0 := fun h0 ↦ η.map_ne_top_iff.mpr h2 <| by
      rw [he σ₂, ← hj, h0, NonarchimedeanNorm.trivAddVal_zero, top_add]
    rw [he σ₂, ← hj, NonarchimedeanNorm.trivAddVal_of_ne_zero hcj, zero_add]
  have h1_le : η σ₁ ≤ η (e i) := by
    rw [he σ₁]
    exact (NonarchimedeanNorm.iInf_withTop_le _ i).trans_eq
      (by rw [NonarchimedeanNorm.trivAddVal_of_ne_zero hi, zero_add])
  exact h1_le.trans (h2_eq ▸ h i j)

/-- The lifted filtration `ℱ_η(λ)` on `V` generated by
`{ a • t | res₀(t) ≠ 0, λ ≤ v(a) + η(res₀(t)) }`. -/
def liftFiltration (Λ : Submodule R V)
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) (l : ℝ) : AddSubgroup V :=
  AddSubgroup.closure {x : V | ∃ (a : K) (t : Λ), res₀ Λ t ≠ 0 ∧
    (l : WithTop ℝ) ≤ dvrAddVal R K a + η (res₀ Λ t) ∧ x = a • t.1}

omit [IsScalarTower R K V] in
lemma mem_liftFiltration_iff (Λ : Submodule R V)
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) (l : ℝ) (s : V) :
    s ∈ liftFiltration R K Λ η l ↔
      ∃ (m : ℕ) (a : Fin m → K) (t : Fin m → Λ), (∀ j, res₀ Λ (t j) ≠ 0) ∧
        s = ∑ j, a j • (t j).1 ∧
        ∀ j, (l : WithTop ℝ) ≤ dvrAddVal R K (a j) + η (res₀ Λ (t j)) := by
  refine ⟨fun hs ↦ ?_, fun ⟨m, a, t, hres, hsum, hle⟩ ↦ ?_⟩
  · refine AddSubgroup.closure_induction (fun x hx ↦ ?_) ?_ (fun x y _ _ hx hy ↦ ?_)
      (fun x _ hx ↦ ?_) hs
    · rcases hx with ⟨a, t, hres, hle, rfl⟩
      exact ⟨1, fun _ ↦ a, fun _ ↦ t, fun _ ↦ hres, by simp, fun _ ↦ hle⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, by simp, fun j ↦ j.elim0⟩
    · rcases hx with ⟨m₁, a₁, t₁, hr₁, rfl, hl₁⟩
      rcases hy with ⟨m₂, a₂, t₂, hr₂, rfl, hl₂⟩
      refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append t₁ t₂,
        fun j ↦ Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hr₁ i)
          (fun i ↦ by simpa [Fin.append_right] using hr₂ i) j, ?_,
        fun j ↦ Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hl₁ i)
          (fun i ↦ by simpa [Fin.append_right] using hl₂ i) j⟩
      rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by
        simp [Fin.append_left, Fin.append_right]
    · rcases hx with ⟨m, a, t, hr, rfl, hl⟩
      refine ⟨m, fun j ↦ -a j, t, hr, ?_, fun j ↦ by simpa [(dvrAddVal R K).map_neg] using hl j⟩
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  · rw [hsum]
    exact AddSubgroup.sum_mem _ fun j _ ↦
      AddSubgroup.subset_closure ⟨a j, t j, hres j, hle j, rfl⟩

omit [IsScalarTower R K V] in
/-- Generator membership for `liftFiltration`: if `t ∈ Λ` has nonzero central-fiber reduction and
`l ≤ v(a) + η(res₀ t)`, then `a • t.1 ∈ liftFiltration R K Λ η l`. -/
lemma mem_liftFiltration_of_smul (Λ : Submodule R V)
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) {l : ℝ} (a : K) (t : Λ) (hres : res₀ Λ t ≠ 0)
    (hle : (l : WithTop ℝ) ≤ dvrAddVal R K a + η (res₀ Λ t)) :
    a • t.1 ∈ liftFiltration R K Λ η l :=
  AddSubgroup.subset_closure ⟨a, t, hres, hle, rfl⟩

omit [IsScalarTower R K V] in
/-- Induction principle for membership in `liftFiltration R K Λ η l`, avoiding direct unfolding of
the underlying `AddSubgroup.closure`. -/
lemma liftFiltration_induction (Λ : Submodule R V)
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) {l : ℝ} {p : (x : V) → x ∈ liftFiltration R K Λ η l → Prop}
    (hgen : ∀ (a : K) (t : Λ) (hres : res₀ Λ t ≠ 0)
      (hle : (l : WithTop ℝ) ≤ dvrAddVal R K a + η (res₀ Λ t)),
      p (a • t.1) (mem_liftFiltration_of_smul R K Λ η a t hres hle))
    (hzero : p 0 (AddSubgroup.zero_mem _))
    (hadd : ∀ x y hx hy, p x hx → p y hy → p (x + y) (AddSubgroup.add_mem _ hx hy))
    (hneg : ∀ x hx, p x hx → p (-x) (AddSubgroup.neg_mem _ hx))
    {s : V} (hs : s ∈ liftFiltration R K Λ η l) : p s hs :=
  AddSubgroup.closure_induction
    (fun _ ⟨a, t, hres, hle, hx⟩ ↦ hx ▸ hgen a t hres hle) hzero hadd hneg hs

/-- The lifted filtration `liftFiltration R K Λ η` is a valid vector-space filtration on `V`. -/
theorem isVectorSpaceFiltration_liftFiltration (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) :
    NonarchimedeanNorm.IsVectorSpaceFiltration (dvrAddVal R K) (liftFiltration R K Λ η) := by
  classical
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  obtain ⟨e, he⟩ := NonarchimedeanNorm.exists_diagonalizes_trivAddVal η
  have hanti : Antitone (liftFiltration R K Λ η) := fun l₁ l₂ hle ↦
    AddSubgroup.closure_mono fun x ⟨a, t, hres, hl, hx⟩ ↦
      ⟨a, t, hres, le_trans (WithTop.coe_le_coe.mpr hle) hl, hx⟩
  have hval_compat : ∀ (a : K) (s : V) (μ l : ℝ), (μ : WithTop ℝ) ≤ dvrAddVal R K a →
      s ∈ liftFiltration R K Λ η l → a • s ∈ liftFiltration R K Λ η (μ + l) := by
    intro a s μ l hμ hs
    refine AddSubgroup.closure_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [smul_add]; exact AddSubgroup.add_mem _ hx hy)
      (fun x _ hx ↦ by rw [smul_neg]; exact AddSubgroup.neg_mem _ hx) hs
    rcases hx with ⟨c, t, hres, hl, rfl⟩
    refine AddSubgroup.subset_closure ⟨a * c, t, hres, ?_, by rw [smul_smul]⟩
    rw [WithTop.coe_add, dvrAddVal_mul, add_assoc]
    exact add_le_add hμ hl
  have hη_mem : ∀ σ : fiberSpace Λ, σ ≠ 0 → ∃ i, η σ = η (e i) := fun σ hσ ↦ by
    have hne : Nonempty (Fin (Module.finrank (IsLocalRing.ResidueField R) (fiberSpace Λ))) := by
      by_contra h; have : IsEmpty _ := not_nonempty_iff.mp h
      exact hσ (e.repr.injective (by ext i; exact (IsEmpty.false i).elim))
    obtain ⟨i, hi⟩ := NonarchimedeanNorm.exists_eq_iInf_withTop
      (fun j ↦ NonarchimedeanNorm.trivAddVal _ (e.repr σ j) + η (e j))
    have hci : e.repr σ i ≠ 0 := fun h0 ↦ η.map_ne_top_iff.mpr hσ <| by
      rw [he σ, ← hi, h0, NonarchimedeanNorm.trivAddVal_zero, top_add]
    exact ⟨i, by rw [he σ, ← hi, NonarchimedeanNorm.trivAddVal_of_ne_zero hci, zero_add]⟩
  have hleft : ∀ l : ℝ, (⨅ μ : {μ : ℝ // μ < l}, liftFiltration R K Λ η μ.1) =
      liftFiltration R K Λ η l := fun l ↦ by
    refine le_antisymm ?_ (le_iInf fun ⟨μ, hμ⟩ ↦ hanti hμ.le)
    by_cases hfin : Module.finrank (IsLocalRing.ResidueField R) (fiberSpace Λ) = 0
    · intro x hx
      have h0 : liftFiltration R K Λ η (l - 1) = ⊥ := by
        rw [eq_bot_iff]; intro y hy
        obtain ⟨m, a, t, hres, rfl, _⟩ := (mem_liftFiltration_iff R K Λ η _ y).mp hy
        have hsub : Subsingleton (fiberSpace Λ) := Module.finrank_zero_iff.mp hfin
        have hm0 : m = 0 := by
          by_contra hm; exact hres ⟨0, Nat.pos_of_ne_zero hm⟩ (Subsingleton.elim _ _)
        subst hm0; simp
      have hmem : x ∈ liftFiltration R K Λ η (l - 1) :=
        AddSubgroup.mem_iInf.mp hx ⟨l - 1, by linarith⟩
      rw [h0, AddSubgroup.mem_bot] at hmem; subst hmem; exact AddSubgroup.zero_mem _
    · have hne : Nonempty (Fin (Module.finrank (IsLocalRing.ResidueField R) (fiberSpace Λ))) :=
        ⟨⟨0, Nat.pos_of_ne_zero hfin⟩⟩
      let g := fun i : Fin (Module.finrank (IsLocalRing.ResidueField R) (fiberSpace Λ)) ↦
        (η (e i)).untopD 0 + ((⌈l - (η (e i)).untopD 0⌉ - 1 : ℤ) : ℝ)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
      have hlt : g i₀ < l := by
        dsimp [g]; push_cast
        have := Int.ceil_lt_add_one (l - (η (e i₀)).untopD 0); linarith
      set μ : ℝ := (g i₀ + l) / 2 with hμ_def
      have hμlt : μ < l := by linarith
      have hsub : liftFiltration R K Λ η μ ≤ liftFiltration R K Λ η l := by
        refine AddSubgroup.closure_mono fun x ⟨a, t, hres, hμle, hx⟩ ↦ ⟨a, t, hres, ?_, hx⟩
        by_cases ha : a = 0; · subst ha; simp
        obtain ⟨n, hn⟩ := dvrAddVal_eq_int_of_ne_zero R K ha
        obtain ⟨i, hi⟩ := hη_mem (res₀ Λ t) hres
        have hei : η (e i) = ((η (e i)).untopD 0 : ℝ) := by
          cases hv : η (e i) with
          | top => exact (e.ne_zero i (η.map_eq_top_iff.mp hv)).elim
          | coe r => simp
        rw [hn, hi, hei, ← WithTop.coe_add, WithTop.coe_le_coe] at hμle ⊢
        have hgi : g i ≤ g i₀ := hi₀ i (Finset.mem_univ i)
        have hstrict : (⌈l - (η (e i)).untopD 0⌉ - 1 : ℤ) < n := by
          have hreal : ((⌈l - (η (e i)).untopD 0⌉ - 1 : ℤ) : ℝ) < (n : ℝ) := by
            have h1 : g i < μ := by linarith
            dsimp [g] at h1; linarith
          exact_mod_cast hreal
        have hceil : ⌈l - (η (e i)).untopD 0⌉ ≤ n := by omega
        have hceilR : (⌈l - (η (e i)).untopD 0⌉ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hceil
        linarith [Int.le_ceil (l - (η (e i)).untopD 0)]
      exact le_trans (iInf_le (fun ν : {ν : ℝ // ν < l} ↦ liftFiltration R K Λ η ν.1) ⟨μ, hμlt⟩)
        hsub
  have hexh : (⨆ l : ℝ, liftFiltration R K Λ η l) = ⊤ := by
    rw [eq_top_iff]; intro s _
    have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
    have : Module.Free R Λ := Submodule.IsLattice.free K Λ
    let b := Module.Free.chooseBasis R Λ
    have := Fintype.ofFinite (Module.Free.ChooseBasisIndex R Λ)
    let bK := b.extendOfIsFullLattice K
    let f : Module.Free.ChooseBasisIndex R Λ → ℝ := fun i ↦
      if h : bK.repr s i = 0 then 0
      else (dvrAddVal R K (bK.repr s i)).untopD 0 + (η (res₀ Λ (b i))).untopD 0
    obtain ⟨l, hl⟩ : ∃ l : ℝ, ∀ i, l ≤ f i := by
      by_cases hne : (Finset.univ : Finset (Module.Free.ChooseBasisIndex R Λ)).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ f hne
        exact ⟨f i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
      · exact ⟨0, fun i ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩
    refine le_iSup (liftFiltration R K Λ η) l ?_
    rw [← bK.sum_repr s]
    refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
    by_cases hci : bK.repr s i = 0; · simp [hci]
    have hbi_ne : res₀ Λ (b i) ≠ 0 := by
      rw [← basisOfRes₀_apply R Λ b i]; exact (basisOfRes₀ R Λ b).ne_zero i
    refine AddSubgroup.subset_closure ⟨bK.repr s i, b i, hbi_ne, ?_, by
      rw [Module.Basis.extendOfIsFullLattice_apply]⟩
    have h1 := hl i; simp only [f, hci, ↓reduceDIte] at h1
    have hv1 : dvrAddVal R K (bK.repr s i) = ((dvrAddVal R K (bK.repr s i)).untopD 0 : ℝ) := by
      cases hv : dvrAddVal R K (bK.repr s i) with
      | top => exact (hci ((dvrAddVal_eq_top_iff R K).mp hv)).elim
      | coe r => simp
    have hv2 : η (res₀ Λ (b i)) = ((η (res₀ Λ (b i))).untopD 0 : ℝ) := by
      cases hv : η (res₀ Λ (b i)) with
      | top => exact (hbi_ne (η.map_eq_top_iff.mp hv)).elim
      | coe r => simp
    rw [hv1, hv2, ← WithTop.coe_add, WithTop.coe_le_coe]; exact h1
  have hsep : (⨅ l : ℝ, liftFiltration R K Λ η l) = ⊥ := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ σ : fiberSpace Λ, σ ≠ 0 → η σ ≤ (M : WithTop ℝ) := by
      by_cases hne : (Finset.univ : Finset (Fin (Module.finrank (IsLocalRing.ResidueField R)
          (fiberSpace Λ)))).Nonempty
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (η (e i)).untopD 0) hne
        refine ⟨(η (e i₀)).untopD 0, fun σ hσ ↦ ?_⟩
        obtain ⟨i, hi⟩ := hη_mem σ hσ
        cases hv : η (e i) with
        | top => exact (e.ne_zero i (η.map_eq_top_iff.mp hv)).elim
        | coe r =>
          rw [hi, hv, WithTop.coe_le_coe]
          have := hi₀ i (Finset.mem_univ i); simpa [hv] using this
      · refine ⟨0, fun σ hσ ↦ ?_⟩
        obtain ⟨i, _⟩ := hη_mem σ hσ; exact (hne ⟨i, Finset.mem_univ i⟩).elim
    have hle_lat : ∀ l : ℝ,
        liftFiltration R K Λ η l ≤ (latticeNorm R K Λ).toFiltration (l - M) := by
      intro l; rw [liftFiltration, AddSubgroup.closure_le]
      rintro x ⟨a, t, hres, hl, rfl⟩
      have ht0 : latticeNorm R K Λ t.1 = 0 :=
        (isPrimitive_iff_latticeNorm_eq_zero R K Λ).mp
          ((isPrimitive_iff_res₀_ne_zero R K Λ t).mpr hres)
      rw [SetLike.mem_coe, NonarchimedeanNorm.mem_toFiltration_iff, (latticeNorm R K Λ).map_smul,
        ht0, add_zero]
      have h1 : (l : WithTop ℝ) ≤ dvrAddVal R K a + (M : WithTop ℝ) :=
        hl.trans (add_le_add_right (hM _ hres) _)
      cases hv : dvrAddVal R K a with
      | top => exact le_top
      | coe r =>
        rw [hv, ← WithTop.coe_add, WithTop.coe_le_coe] at h1
        exact WithTop.coe_le_coe.mpr (by linarith)
    rw [eq_bot_iff]; intro s hs
    have hall : ∀ l : ℝ, s ∈ (latticeNorm R K Λ).toFiltration l := fun l ↦ by
      simpa [add_sub_cancel_right] using hle_lat (l + M) (AddSubgroup.mem_iInf.mp hs (l + M))
    have hbot :=
      (NonarchimedeanNorm.isVectorSpaceFiltration_toFiltration (latticeNorm R K Λ)).2.2.2.1
    exact hbot ▸ AddSubgroup.mem_iInf.mpr hall
  exact ⟨hanti, hleft, hexh, hsep, hval_compat⟩

/-- The lifted norm `χ_η` on `V` associated to a norm `η` on the central fiber `fiberSpace Λ`. -/
noncomputable def liftNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) : NonarchimedeanNorm (dvrAddVal R K) V :=
  NonarchimedeanNorm.ofFiltration (liftFiltration R K Λ η)
    (isVectorSpaceFiltration_liftFiltration R K Λ η)

@[simp] lemma liftNorm_toFiltration_eq (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) :
    (liftNorm R K Λ η).toFiltration = liftFiltration R K Λ η :=
  NonarchimedeanNorm.toFiltration_ofFiltration _ _

/-- Explicit presentation supremum formula for `liftNorm R K Λ η`. -/
theorem liftNorm_eq_sSup_presentations (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)) {s : V} (hs : s ≠ 0) :
    liftNorm R K Λ η s = (sSup {l : ℝ | ∃ (m : ℕ) (a : Fin m → K) (t : Fin m → Λ),
      (∀ j, res₀ Λ (t j) ≠ 0) ∧ s = ∑ j, a j • (t j).1 ∧
      ∀ j, (l : WithTop ℝ) ≤ dvrAddVal R K (a j) + η (res₀ Λ (t j))} : ℝ) := by
  rw [liftNorm, NonarchimedeanNorm.ofFiltration_def]; simp only [hs, ↓reduceIte]
  congr 2; ext l; exact mem_liftFiltration_iff R K Λ η l s

/-- Under `HasUnitSpread η`, lifting any `κ(R)`-basis `e` diagonalizing `η` to `E : ι → Λ`
yields an explicit diagonal formula `liftNorm Λ η = ofBasis (E.extendOfIsLattice K) (η ∘ e)`. -/
theorem liftNorm_eq_ofBasis_of_hasUnitSpread (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)} (hη : HasUnitSpread η)
    {ι : Type*} [Finite ι] {e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ)}
    (he : η.Diagonalizes e) (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    liftNorm R K Λ η =
      NonarchimedeanNorm.ofBasis (dvrAddVal R K)
        ((basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K) (fun i ↦ (η (e i)).untopD 0) := by
  classical
  have := Fintype.ofFinite ι
  let Eb := basisOfRes₀Lift R K Λ e E hE
  let EK := Eb.extendOfIsFullLattice K
  let ψ := NonarchimedeanNorm.ofBasis (dvrAddVal R K) EK (fun i ↦ (η (e i)).untopD 0)
  have hψ_apply : ∀ i, ψ (EK i) = η (e i) := fun i ↦ by
    rw [NonarchimedeanNorm.ofBasis_apply_basis]
    cases hv : η (e i) with
    | top => exact (e.ne_zero i (η.map_eq_top_iff.mp hv)).elim
    | coe r => simp
  have hfilt : (liftNorm R K Λ η).toFiltration = ψ.toFiltration := by
    ext l s; rw [liftNorm_toFiltration_eq, NonarchimedeanNorm.mem_toFiltration_iff]
    refine ⟨fun hs ↦ ?_, fun hle ↦ ?_⟩
    · refine AddSubgroup.closure_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ le_trans (le_min hx hy) (ψ.min_le_map_add x y))
        (fun x _ hx ↦ by simpa [ψ.map_neg] using hx) hs
      rcases hx with ⟨a, t, hres, hl, rfl⟩
      rw [ψ.map_smul]; refine hl.trans (add_le_add_right ?_ _)
      rw [NonarchimedeanNorm.ofBasis_def, NonarchimedeanNorm.le_iInf_withTop_iff]; intro i
      rw [extendOfIsLattice_repr_of_mem R K Eb t i]
      have hei : (((η (e i)).untopD 0 : ℝ) : WithTop ℝ) = η (e i) := by
        cases hv : η (e i) with
        | top => exact (e.ne_zero i (η.map_eq_top_iff.mp hv)).elim
        | coe r => simp
      rw [hei]
      by_cases hu : IsUnit (Eb.repr t i)
      · rw [(dvrAddVal_eq_zero_iff_isUnit R K _).mpr hu, zero_add]
        have hres_coord : e.repr (res₀ Λ t) i = IsLocalRing.residue R (Eb.repr t i) := by
          have h1 := congrArg (fun σ ↦ e.repr σ i) (congrArg (res₀ Λ) (Eb.sum_repr t).symm)
          simp only [map_sum, res₀_smul, LinearEquiv.map_smul, Eb, basisOfRes₀Lift_apply, hE,
            Module.Basis.repr_self] at h1
          simpa [Finsupp.single_apply] using h1
        have hne_c : e.repr (res₀ Λ t) i ≠ 0 := fun h0 ↦
          (IsLocalRing.mem_maximalIdeal _).mp
            (Ideal.Quotient.eq_zero_iff_mem.mp (hres_coord ▸ h0)) hu
        rw [he (res₀ Λ t)]
        exact (NonarchimedeanNorm.iInf_withTop_le _ i).trans_eq
          (by rw [NonarchimedeanNorm.trivAddVal_of_ne_zero hne_c, zero_add])
      · have hpos : (1 : WithTop ℝ) ≤ dvrAddVal R K (algebraMap R K (Eb.repr t i)) := by
          by_cases h0 : Eb.repr t i = 0; · simp [h0]
          obtain ⟨n, hn⟩ := dvrAddVal_eq_int_of_ne_zero R K (algebraMap_ne_zero_of_ne_zero R K h0)
          have hgt : (0 : WithTop ℝ) < dvrAddVal R K (algebraMap R K (Eb.repr t i)) :=
            (dvrAddVal_pos_iff R K _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hu)
          rw [hn, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hgt
          have hn1 : (1 : ℤ) ≤ n := by
            have : (0 : ℤ) < n := by exact_mod_cast hgt
            omega
          rw [hn, ← WithTop.coe_one, WithTop.coe_le_coe]; exact_mod_cast hn1
        exact (hη (res₀ Λ t) (e i) hres (e.ne_zero i)).trans (add_le_add_left hpos _)
    · rw [← EK.sum_repr s]
      refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
      have hle_i : (l : WithTop ℝ) ≤ dvrAddVal R K (EK.repr s i) + η (e i) := by
        have h1 : (l : WithTop ℝ) ≤ dvrAddVal R K (EK.repr s i) + ψ (EK i) :=
          hle.trans ((NonarchimedeanNorm.diagonalizes_ofBasis EK _ s).le.trans
            (NonarchimedeanNorm.iInf_withTop_le _ i))
        simpa [hψ_apply i] using h1
      exact AddSubgroup.subset_closure ⟨EK.repr s i, Eb i, by simp [Eb, hE, e.ne_zero i],
        by simpa [Eb, hE] using hle_i, by rw [Module.Basis.extendOfIsFullLattice_apply]⟩
  ext s
  change liftNorm R K Λ η s = ψ s
  by_cases hs : s = 0; · simp [hs]
  have hiff : ∀ l : ℝ, (l : WithTop ℝ) ≤ liftNorm R K Λ η s ↔ (l : WithTop ℝ) ≤ ψ s := fun l ↦ by
    have hmem : s ∈ (liftNorm R K Λ η).toFiltration l ↔ s ∈ ψ.toFiltration l :=
      iff_of_eq (congrArg (fun ℱ : ℝ → AddSubgroup V ↦ s ∈ ℱ l) hfilt)
    simpa only [NonarchimedeanNorm.mem_toFiltration_iff] using hmem
  lift liftNorm R K Λ η s to ℝ using (liftNorm R K Λ η).map_ne_top_iff.mpr hs with a ha
  lift ψ s to ℝ using ψ.map_ne_top_iff.mpr hs with b hb
  rw [WithTop.coe_eq_coe]
  exact le_antisymm (WithTop.coe_le_coe.mp ((hiff a).mp (by rw [ha])))
    (WithTop.coe_le_coe.mp ((hiff b).mpr (by rw [hb])))

/-- Every lifted norm under `HasUnitSpread η` is diagonalized by any lift of a basis diagonalizing
`η`. -/
theorem liftNorm_diagonalizes (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)} (hη : HasUnitSpread η)
    {ι : Type*} [Finite ι] {e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ)}
    (he : η.Diagonalizes e) (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    (liftNorm R K Λ η).Diagonalizes ((basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K) ∧
    ∀ i, liftNorm R K Λ η (E i).1 = η (e i) := by
  rw [liftNorm_eq_ofBasis_of_hasUnitSpread R K Λ hη he E hE]
  refine ⟨NonarchimedeanNorm.diagonalizes_ofBasis _ _, fun i ↦ ?_⟩
  have h1 : (E i).1 = (basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K i := by
    rw [Module.Basis.extendOfIsFullLattice_apply, basisOfRes₀Lift_apply]
  rw [h1, NonarchimedeanNorm.ofBasis_apply_basis]
  cases hv : η (e i) with
  | top => exact (e.ne_zero i (η.map_eq_top_iff.mp hv)).elim
  | coe r => simp

lemma liftNorm_isDiagonalizable (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)} (hη : HasUnitSpread η) : (liftNorm R K Λ η).IsDiagonalizable := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  obtain ⟨e0, he0⟩ := NonarchimedeanNorm.exists_diagonalizes_trivAddVal η
  let σe := (Fin.castOrderIso (finrank_fiberSpace_eq R K Λ)).toEquiv
  let e := e0.reindex σe
  have he : η.Diagonalizes e := NonarchimedeanNorm.diagonalizes_reindex he0 σe
  choose E hE using fun i ↦ res₀_surjective Λ (e i)
  exact ⟨(basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K,
    (liftNorm_diagonalizes R K Λ hη he E hE).1⟩

/-- **Left inverse of lifting**: reducing the lift of a unit-spread norm `η` recovers `η`
identically. -/
theorem reduceNorm_liftNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)} (hη : HasUnitSpread η) :
    reduceNorm R K Λ (liftNorm R K Λ η) (liftNorm_isDiagonalizable R K Λ hη) = η := by
  have : Module.Finite R Λ := Submodule.IsLattice.finite K Λ
  obtain ⟨e0, he0⟩ := NonarchimedeanNorm.exists_diagonalizes_trivAddVal η
  choose E hE using fun i ↦ res₀_surjective Λ (e0 i)
  let Eb := basisOfRes₀Lift R K Λ e0 E hE
  obtain ⟨hdiag, hval⟩ := liftNorm_diagonalizes R K Λ hη he0 E hE
  obtain ⟨hred_diag, hred_val⟩ := reduceNorm_diagonalizes_of_simultaneous R K Λ
    (liftNorm_isDiagonalizable R K Λ hη) hdiag
  have hbeq : basisOfRes₀ R Λ Eb = e0 := by ext i; simp [Eb, hE]
  ext σ; rw [hred_diag σ, he0 σ, hbeq]
  congr 1; ext i; congr 1
  rw [← hbeq, basisOfRes₀_apply, hred_val i]; simpa [Eb, hE] using hval i

/-- **Right inverse of lifting**: lifting the reduction of a diagonalizable norm `χ` whose
reduction has unit spread recovers `χ` identically. -/
theorem liftNorm_reduceNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {χ : NonarchimedeanNorm (dvrAddVal R K) V} (hχ : χ.IsDiagonalizable)
    (hspread : HasUnitSpread (reduceNorm R K Λ χ hχ)) :
    liftNorm R K Λ (reduceNorm R K Λ χ hχ) = χ := by
  obtain ⟨E, hEχ, _, hEval⟩ := exists_simultaneous_diagonalizes_latticeNorm R K Λ χ hχ
  have hred := (reduceNorm_diagonalizes_of_simultaneous R K Λ hχ hEχ).1
  have hres : ∀ i, res₀ Λ (E i) = basisOfRes₀ R Λ E i :=
    fun i ↦ (basisOfRes₀_apply R Λ E i).symm
  rw [liftNorm_eq_ofBasis_of_hasUnitSpread R K Λ hspread hred E hres]
  have hEb : basisOfRes₀Lift R K Λ (basisOfRes₀ R Λ E) E hres = E := by ext i; simp
  rw [hEb]; ext s; rw [NonarchimedeanNorm.ofBasis_def, hEχ s]
  congr 1; ext i
  rw [basisOfRes₀_apply, ← hEval i, Module.Basis.extendOfIsFullLattice_apply]
  cases hv : χ (E i).1 with
  | top => exact ((E.extendOfIsFullLattice K).ne_zero i
      (χ.map_eq_top_iff.mp (by rw [Module.Basis.extendOfIsFullLattice_apply]; exact hv))).elim
  | coe r => simp

/-- **Invariance of relative weights under lifting**. -/
theorem relativeWeightMultiset_liftNorm_eq (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    {η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ)} (hη : HasUnitSpread η) :
    NonarchimedeanNorm.relativeWeightMultiset (liftNorm R K Λ η) (latticeNorm R K Λ) =
      NonarchimedeanNorm.relativeWeightMultiset η
        (NonarchimedeanNorm.trivial (IsLocalRing.ResidueField R) (fiberSpace Λ)) := by
  rw [relativeWeightMultiset_reduceNorm_eq R K Λ (liftNorm R K Λ η)
    (liftNorm_isDiagonalizable R K Λ hη), reduceNorm_liftNorm R K Λ hη]

/-- **Unconditional basis-lifted norm** attached to any norm `η` on `fiberSpace Λ` via a chosen
`η`-diagonalizing `κ(R)`-basis `e` and any `R`-basis lift `E` with `res₀ (E i) = e i`. Unlike
`liftNorm`, this requires no unit-spread hypothesis. -/
noncomputable def basisLiftNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ))
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    NonarchimedeanNorm (dvrAddVal R K) V :=
  NonarchimedeanNorm.ofBasis (dvrAddVal R K)
    ((basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K) (fun i ↦ (η (e i)).untopD 0)

lemma basisLiftNorm_def (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ))
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    basisLiftNorm R K Λ η e E hE =
      NonarchimedeanNorm.ofBasis (dvrAddVal R K)
        ((basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K) (fun i ↦ (η (e i)).untopD 0) := rfl

lemma basisLiftNorm_diagonalizes (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ))
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    (basisLiftNorm R K Λ η e E hE).Diagonalizes
      ((basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K) :=
  NonarchimedeanNorm.diagonalizes_ofBasis _ _

@[simp] lemma basisLiftNorm_apply_basis (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ))
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) (i : ι) :
    basisLiftNorm R K Λ η e E hE (E i).1 = η (e i) := by
  have h1 : (E i).1 = (basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K i := by
    rw [Module.Basis.extendOfIsFullLattice_apply, basisOfRes₀Lift_apply]
  rw [basisLiftNorm_def, h1, NonarchimedeanNorm.ofBasis_apply_basis]
  cases hv : η (e i) with
  | top => exact (e.ne_zero i (η.map_eq_top_iff.mp hv)).elim
  | coe r => simp

lemma basisLiftNorm_isDiagonalizable (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ))
    {ι : Type*} [Finite ι] (e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ))
    (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    (basisLiftNorm R K Λ η e E hE).IsDiagonalizable := by
  have := Fintype.ofFinite ι
  let EK := (basisOfRes₀Lift R K Λ e E hE).extendOfIsFullLattice K
  let σ := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis EK).symm
  exact ⟨EK.reindex σ,
    NonarchimedeanNorm.diagonalizes_reindex (basisLiftNorm_diagonalizes R K Λ η e E hE) σ⟩

/-- **Unconditional right inverse to reduction**: for any norm `η` on `fiberSpace Λ` (without any
unit-spread restriction), reducing `basisLiftNorm R K Λ η e E hE` recovers `η` identically. -/
theorem reduceNorm_basisLiftNorm (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ))
    {ι : Type*} [Finite ι] {e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ)}
    (he : η.Diagonalizes e) (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    reduceNorm R K Λ (basisLiftNorm R K Λ η e E hE)
      (basisLiftNorm_isDiagonalizable R K Λ η e E hE) = η := by
  let Eb := basisOfRes₀Lift R K Λ e E hE
  obtain ⟨hred_diag, hred_val⟩ := reduceNorm_diagonalizes_of_simultaneous R K Λ
    (basisLiftNorm_isDiagonalizable R K Λ η e E hE) (basisLiftNorm_diagonalizes R K Λ η e E hE)
  have hbeq : basisOfRes₀ R Λ Eb = e := by ext i; simp [Eb, hE]
  ext σ; rw [hred_diag σ, he σ, hbeq]
  congr 1; ext i; congr 1
  have hval := hred_val i
  simpa [basisOfRes₀Lift_apply, hE i] using hval

/-- **Unconditional relative-weight preservation for `basisLiftNorm`**: for any norm `η` on
`fiberSpace Λ`, `basisLiftNorm R K Λ η e E hE` has the exact same relative weight multiset against
`latticeNorm R K Λ` as `η` has against the trivial norm. -/
theorem relativeWeightMultiset_basisLiftNorm_eq (Λ : Submodule R V) [Submodule.IsFullLattice K Λ]
    (η : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal (IsLocalRing.ResidueField R))
      (fiberSpace Λ))
    {ι : Type*} [Finite ι] {e : Module.Basis ι (IsLocalRing.ResidueField R) (fiberSpace Λ)}
    (he : η.Diagonalizes e) (E : ι → Λ) (hE : ∀ i, res₀ Λ (E i) = e i) :
    NonarchimedeanNorm.relativeWeightMultiset (basisLiftNorm R K Λ η e E hE) (latticeNorm R K Λ) =
      NonarchimedeanNorm.relativeWeightMultiset η
        (NonarchimedeanNorm.trivial (IsLocalRing.ResidueField R) (fiberSpace Λ)) := by
  rw [relativeWeightMultiset_reduceNorm_eq R K Λ (basisLiftNorm R K Λ η e E hE)
      (basisLiftNorm_isDiagonalizable R K Λ η e E hE),
    reduceNorm_basisLiftNorm R K Λ η he E hE]

end LatticeNorms

end IsDiscreteValuationRing
