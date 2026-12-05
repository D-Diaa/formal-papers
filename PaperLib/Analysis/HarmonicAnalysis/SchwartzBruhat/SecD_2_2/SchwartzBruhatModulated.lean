/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.HardySobolev
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.IsotypeCoarsening
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.SchwartzRange
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_2_2.StrictInductiveComplete
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Topology.Bases
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UniformSpace.Pi
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Genuine Schwartz–Bruhat Space of a Modulated LCA Group and `G^1`-Isotypes

Constructs `SchwartzBruhatSpace M τ hτ` for a modulated LCA group `(G, M)` with continuous
homomorphic section `τ : M.moduleRange →ₜ* G`, proves character orthogonality, equips it with the
canonical countable strict inductive limit locally convex topology (Hausdorff and complete), builds
its strongly continuous and compact-equicontinuous left-translation action, and establishes the
`G^1`-isotype topological isomorphisms (Lemma D.2.2.2 and Corollary D.2.2.3(1)).

## Main declarations

* `SchwartzBruhat.countable_pontryaginDual_of_compactSpace`,
  `SchwartzBruhat.integral_pontryaginDual_haarProb`,
  `SchwartzBruhat.integral_pontryaginDual_mul_inv_haarProb`: dual countability and character
  orthogonality against `TauCeti.haarProb`.
* `SchwartzBruhat.SchwartzBruhatSpace`: genuine Schwartz–Bruhat functions on `G`, with
  `integral_inv_mul_apply_eq_coeff`, `singleCLM`, `coeffCLM`,
  `continuous_iff_continuous_comp_single`, and complete Hausdorff locally convex structure.
* `SchwartzBruhat.schwartzBruhatLeftAction`: strongly continuous, compact-equicontinuous left
  translation.
* `SchwartzBruhat.schwartzBruhatMulChar`, `SchwartzBruhat.isotypeAverageOp_schwartzBruhat_apply`,
  `SchwartzBruhat.range_singleCLM_eq_isotypeInvariants`,
  `SchwartzBruhat.map_isotypeInvariants_one_mulChar`,
  `SchwartzBruhat.schwartzModuleRangeEquivInvariants`,
  `SchwartzBruhat.schwartzModuleRangeEquivCoinvariants`,
  `SchwartzBruhat.mulCharRangeSubmoduleEquivCoinvariants`: character multiplication and
  `G^1`-isotype topological isomorphisms.
* `SchwartzBruhat.sectionRangeOfSection`, `SchwartzBruhat.schwartzPosRealEquivInvariants`,
  `SchwartzBruhat.schwartzPosRealEquivCoinvariants`,
  `SchwartzBruhat.schwartzMapEquivCoinvariants`: `ℝ_{>0}`-modulated specializations and
  `Circle × ℝ≥0ˣ` witness.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal SchwartzMap Uniformity

namespace SchwartzBruhat

open scoped PaperLib.SchwartzBruhat

/-! ### Section 1: Countability of `PontryaginDual` and character orthogonality on compact groups -/

section CompactPontryaginDual

/-- The Pontryagin dual of a compact second-countable locally compact topological monoid is
countable. -/
theorem countable_pontryaginDual_of_compactSpace (K : Type*) [Monoid K] [TopologicalSpace K]
    [CompactSpace K] [LocallyCompactSpace K] [SecondCountableTopology K] :
    Countable (PontryaginDual K) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- Character integral on a compact topological group against normalized Haar measure:
`∫ k, ω k dk` is `1` when `ω = 1` and `0` otherwise. -/
theorem integral_pontryaginDual_haarProb {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ω : PontryaginDual K) :
    ∫ k : K, (ω k : ℂ) ∂(TauCeti.haarProb K) =
      let _ := Classical.decEq (PontryaginDual K); if ω = 1 then 1 else 0 := by
  classical
  split_ifs with hω
  · subst hω
    simp only [PontryaginDual.one_apply, Circle.coe_one, integral_const, probReal_univ, one_smul]
  · have hne : ∃ h : K, ω h ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hω (PontryaginDual.ext hall)
    obtain ⟨h, hh⟩ := hne
    set I : ℂ := ∫ k : K, (ω k : ℂ) ∂(TauCeti.haarProb K)
    have hmul : (ω h : ℂ) * I = I := by
      calc (ω h : ℂ) * I
          = ∫ k : K, (ω h : ℂ) * (ω k : ℂ) ∂(TauCeti.haarProb K) :=
            (integral_const_mul (ω h : ℂ) _).symm
        _ = ∫ k : K, (ω (h * k) : ℂ) ∂(TauCeti.haarProb K) := by
            congr 1; ext k; rw [map_mul, Circle.coe_mul]
        _ = I := integral_mul_left_eq_self (fun k : K ↦ (ω k : ℂ)) h
    have hsub : ((ω h : ℂ) - 1) * I = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h1 ↦ hh (Subtype.ext h1))

/-- Character orthogonality on a compact topological group against normalized Haar measure:
`∫ k, ω₁ k * (ω₂ k)⁻¹ dk` is `1` when `ω₁ = ω₂` and `0` otherwise. -/
theorem integral_pontryaginDual_mul_inv_haarProb {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ω₁ ω₂ : PontryaginDual K) :
    ∫ k : K, (ω₁ k : ℂ) * (((ω₂ k)⁻¹ : Circle) : ℂ) ∂(TauCeti.haarProb K) =
      let _ := Classical.decEq (PontryaginDual K); if ω₁ = ω₂ then 1 else 0 := by
  classical
  have hfun : (fun k : K ↦ (ω₁ k : ℂ) * (((ω₂ k)⁻¹ : Circle) : ℂ)) =
      fun k : K ↦ ((ω₁ * ω₂⁻¹) k : ℂ) := by
    ext k; simp only [PontryaginDual.mul_apply, PontryaginDual.inv_apply, Circle.coe_mul]
  rw [hfun, integral_pontryaginDual_haarProb (ω₁ * ω₂⁻¹)]; simp only [mul_inv_eq_one]

end CompactPontryaginDual

/-! ### Section 2: Genuine Schwartz–Bruhat space `SchwartzBruhatSpace M τ hτ` -/

section SchwartzBruhatSpaceDef

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The genuine Schwartz–Bruhat space `S(G)` of a modulated LCA group `(G, M)` with continuous
homomorphic section `τ : M.moduleRange →ₜ* G`. Elements are finite Fourier sums
`g ↦ ∑ ω, (M.extendCharRange τ hτ ω g : ℂ) * coeff ω (M.moduleHomRange g)` with Schwartz
coefficients on `M.moduleRange`. -/
structure SchwartzBruhatSpace (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) where
  /-- The finitely supported family of Fourier coefficients on `M.moduleRange`. -/
  coeff : PontryaginDual M.unitSubgroup →₀ SchwartzModuleRange M.moduleRange

namespace SchwartzBruhatSpace

section Algebraic

variable {M : ModulatedGroup G} {τ : M.moduleRange →ₜ* G}
  {hτ : Function.RightInverse τ M.moduleHomRange}

/-- Pointwise evaluation of a Schwartz–Bruhat function `f` at `g : G`. -/
noncomputable def evalFun (f : SchwartzBruhatSpace M τ hτ) (g : G) : ℂ :=
  ∑ ω ∈ f.coeff.support, (M.extendCharRange τ hτ ω g : ℂ) * f.coeff ω (M.moduleHomRange g)

/-- Evaluation of `evalFun` as a sum over any finset containing `f.coeff.support`. -/
theorem evalFun_eq_sum_of_subset (f : SchwartzBruhatSpace M τ hτ)
    {s : Finset (PontryaginDual M.unitSubgroup)} (hs : f.coeff.support ⊆ s) (g : G) :
    evalFun f g = ∑ ω ∈ s, (M.extendCharRange τ hτ ω g : ℂ) * f.coeff ω (M.moduleHomRange g) := by
  refine Finset.sum_subset hs fun ω _ hω ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hω, zero_apply, mul_zero]

/-- Evaluation of `evalFun` at a product `g₁ * τ γ` with `g₁ ∈ M.unitSubgroup`. -/
theorem evalFun_apply_mul_section (f : SchwartzBruhatSpace M τ hτ)
    (g₁ : M.unitSubgroup) (γ : M.moduleRange) :
    evalFun f ((g₁ : G) * τ γ) = ∑ ω ∈ f.coeff.support, (ω g₁ : ℂ) * f.coeff ω γ := by
  have hmod : M.moduleHomRange ((g₁ : G) * τ γ) = γ := by
    rw [map_mul, hτ γ]
    have h1 : M.moduleHomRange g₁ = 1 := Subtype.ext (M.mem_unitSubgroup_iff.mp g₁.2)
    rw [h1, one_mul]
  simp only [evalFun, M.extendCharRange_apply_mul_section τ hτ, hmod]

/-- Fourier coefficient extraction formula on `evalFun` via normalized Haar integration on
`M.unitSubgroup`. -/
private theorem integral_inv_mul_evalFun_eq_coeff [MeasurableSpace G] [BorelSpace G]
    (f : SchwartzBruhatSpace M τ hτ) (ω₀ : PontryaginDual M.unitSubgroup) (γ : M.moduleRange) :
    ∫ g₁ : M.unitSubgroup, (((ω₀ g₁)⁻¹ : Circle) : ℂ) * evalFun f ((g₁ : G) * τ γ)
        ∂(TauCeti.haarProb M.unitSubgroup) = f.coeff ω₀ γ := by
  classical
  have hrew : (fun g₁ : M.unitSubgroup ↦ (((ω₀ g₁)⁻¹ : Circle) : ℂ) * evalFun f ((g₁ : G) * τ γ)) =
      fun g₁ : M.unitSubgroup ↦
        ∑ ω ∈ f.coeff.support, ((ω g₁ : ℂ) * (((ω₀ g₁)⁻¹ : Circle) : ℂ)) * f.coeff ω γ := by
    ext g₁; rw [evalFun_apply_mul_section, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hrew, integral_finsetSum]
  · have hterm : ∀ ω ∈ f.coeff.support,
        ∫ g₁ : M.unitSubgroup, ((ω g₁ : ℂ) * (((ω₀ g₁)⁻¹ : Circle) : ℂ)) * f.coeff ω γ
            ∂(TauCeti.haarProb M.unitSubgroup) =
          (if ω = ω₀ then 1 else 0) * f.coeff ω γ := fun ω _ ↦ by
      rw [integral_mul_const, integral_pontryaginDual_mul_inv_haarProb ω ω₀]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : ω₀ ∈ f.coeff.support
    · rw [Finset.sum_eq_single ω₀]
      · simp
      · intro ω _ hne; simp [hne]
      · intro habs; exact absurd hmem habs
    · rw [Finsupp.notMem_support_iff.mp hmem, zero_apply]
      exact Finset.sum_eq_zero fun ω hω ↦ by simp [show ω ≠ ω₀ from fun heq ↦ hmem (heq ▸ hω)]
  · intro ω _
    refine TauCeti.integrable_continuousMap M.unitSubgroup
      ⟨fun g₁ : M.unitSubgroup ↦ ((ω g₁ : ℂ) * (((ω₀ g₁)⁻¹ : Circle) : ℂ)) * f.coeff ω γ, ?_⟩
    have hinv : Continuous (fun g₁ : M.unitSubgroup ↦ (((ω₀ g₁)⁻¹ : Circle) : ℂ)) := by
      have hfn : (fun g₁ : M.unitSubgroup ↦ (((ω₀ g₁)⁻¹ : Circle) : ℂ)) =
          fun g₁ ↦ star ((ω₀ g₁ : Circle) : ℂ) := funext fun g₁ ↦ Circle.coe_inv_eq_conj (ω₀ g₁)
      rw [hfn]; exact (continuous_subtype_val.comp (map_continuous ω₀)).star
    exact (((continuous_subtype_val.comp (map_continuous ω)).mul hinv).mul continuous_const)

/-- Coerce `f : SchwartzBruhatSpace M τ hτ` to its genuine function `G → ℂ`. -/
noncomputable instance instFunLike [MeasurableSpace G] [BorelSpace G] :
    FunLike (SchwartzBruhatSpace M τ hτ) G ℂ where
  coe := evalFun
  coe_injective f₁ f₂ h := by
    rcases f₁ with ⟨c₁⟩; rcases f₂ with ⟨c₂⟩; congr 1; ext ω γ
    have h1 := integral_inv_mul_evalFun_eq_coeff (M := M) (τ := τ) (hτ := hτ) ⟨c₁⟩ ω γ
    have h2 := integral_inv_mul_evalFun_eq_coeff (M := M) (τ := τ) (hτ := hτ) ⟨c₂⟩ ω γ
    rw [← h1, ← h2]; congr 1; ext g₁; rw [congr_fun h ((g₁ : G) * τ γ)]

/-- Explicit evaluation formula for `f : SchwartzBruhatSpace M τ hτ`. -/
theorem coe_apply [MeasurableSpace G] [BorelSpace G] (f : SchwartzBruhatSpace M τ hτ) (g : G) :
    f g = ∑ ω ∈ f.coeff.support,
      (M.extendCharRange τ hτ ω g : ℂ) * f.coeff ω (M.moduleHomRange g) := rfl

/-- Evaluation of `f : SchwartzBruhatSpace M τ hτ` over any finset containing `f.coeff.support`. -/
theorem coe_apply_eq_sum_of_subset [MeasurableSpace G] [BorelSpace G]
    (f : SchwartzBruhatSpace M τ hτ) {s : Finset (PontryaginDual M.unitSubgroup)}
    (hs : f.coeff.support ⊆ s) (g : G) :
    f g = ∑ ω ∈ s, (M.extendCharRange τ hτ ω g : ℂ) * f.coeff ω (M.moduleHomRange g) :=
  evalFun_eq_sum_of_subset f hs g

/-- Evaluation of `f : SchwartzBruhatSpace M τ hτ` on `g₁ * τ γ`. -/
theorem apply_mul_section [MeasurableSpace G] [BorelSpace G]
    (f : SchwartzBruhatSpace M τ hτ) (g₁ : M.unitSubgroup) (γ : M.moduleRange) :
    f ((g₁ : G) * τ γ) = ∑ ω ∈ f.coeff.support, (ω g₁ : ℂ) * f.coeff ω γ :=
  evalFun_apply_mul_section f g₁ γ

/-- **Fourier extraction formula**: integrating `g₁ ↦ (ω₀ g₁)⁻¹ * f (g₁ * τ γ)` over the unit
subgroup `M.unitSubgroup` against normalized Haar measure extracts `f.coeff ω₀ γ`. -/
theorem integral_inv_mul_apply_eq_coeff [MeasurableSpace G] [BorelSpace G]
    (f : SchwartzBruhatSpace M τ hτ) (ω₀ : PontryaginDual M.unitSubgroup) (γ : M.moduleRange) :
    ∫ g₁ : M.unitSubgroup, (((ω₀ g₁)⁻¹ : Circle) : ℂ) * f ((g₁ : G) * τ γ)
        ∂(TauCeti.haarProb M.unitSubgroup) = f.coeff ω₀ γ :=
  integral_inv_mul_evalFun_eq_coeff f ω₀ γ

/-- Extensionality by pointwise equality on `G`. -/
@[ext] theorem ext [MeasurableSpace G] [BorelSpace G] {f₁ f₂ : SchwartzBruhatSpace M τ hτ}
    (h : ∀ g : G, f₁ g = f₂ g) : f₁ = f₂ := DFunLike.ext f₁ f₂ h

/-- Extensionality by equality of Fourier coefficients. -/
theorem ext_coeff {f₁ f₂ : SchwartzBruhatSpace M τ hτ} (h : f₁.coeff = f₂.coeff) : f₁ = f₂ := by
  cases f₁; cases f₂; congr

/-- Every genuine Schwartz–Bruhat function is continuous on `G`. -/
instance instContinuousMapClass [MeasurableSpace G] [BorelSpace G] :
    ContinuousMapClass (SchwartzBruhatSpace M τ hτ) G ℂ where
  map_continuous f := by
    change Continuous fun g : G ↦
      ∑ ω ∈ f.coeff.support, (M.extendCharRange τ hτ ω g : ℂ) * f.coeff ω (M.moduleHomRange g)
    refine continuous_finsetSum _ fun ω _ ↦ ?_
    exact (continuous_subtype_val.comp (map_continuous (M.extendCharRange τ hτ ω))).mul
      ((SchwartzModuleRange.continuous_of_isClosed M.isClosed_moduleRange (f.coeff ω)).comp
        (map_continuous M.moduleHomRange))

noncomputable instance instZero : Zero (SchwartzBruhatSpace M τ hτ) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (SchwartzBruhatSpace M τ hτ) := ⟨fun a b ↦ ⟨a.coeff + b.coeff⟩⟩

noncomputable instance instNeg : Neg (SchwartzBruhatSpace M τ hτ) := ⟨fun a ↦ ⟨-a.coeff⟩⟩

noncomputable instance instSub : Sub (SchwartzBruhatSpace M τ hτ) := ⟨fun a b ↦ ⟨a.coeff - b.coeff⟩⟩

noncomputable instance instNSMul : SMul ℕ (SchwartzBruhatSpace M τ hτ) := ⟨fun n a ↦ ⟨n • a.coeff⟩⟩

noncomputable instance instZSMul : SMul ℤ (SchwartzBruhatSpace M τ hτ) := ⟨fun n a ↦ ⟨n • a.coeff⟩⟩

noncomputable instance instSMulReal : SMul ℝ (SchwartzBruhatSpace M τ hτ) :=
  ⟨fun c a ↦ ⟨c • a.coeff⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (SchwartzBruhatSpace M τ hτ) :=
  ⟨fun c a ↦ ⟨c • a.coeff⟩⟩

/-- Coefficient of `0`. -/
@[simp] theorem zero_coeff : (0 : SchwartzBruhatSpace M τ hτ).coeff = 0 := rfl

/-- Coefficient of `f₁ + f₂`. -/
@[simp] theorem add_coeff (f₁ f₂ : SchwartzBruhatSpace M τ hτ) :
    (f₁ + f₂).coeff = f₁.coeff + f₂.coeff := rfl

/-- Coefficient of `-f`. -/
@[simp] theorem neg_coeff (f : SchwartzBruhatSpace M τ hτ) : (-f).coeff = -f.coeff := rfl

/-- Coefficient of `f₁ - f₂`. -/
@[simp] theorem sub_coeff (f₁ f₂ : SchwartzBruhatSpace M τ hτ) :
    (f₁ - f₂).coeff = f₁.coeff - f₂.coeff := rfl

/-- Coefficient of `n • f` for `n : ℕ`. -/
@[simp] theorem nsmul_coeff (n : ℕ) (f : SchwartzBruhatSpace M τ hτ) :
    (n • f).coeff = n • f.coeff := rfl

/-- Coefficient of `n • f` for `n : ℤ`. -/
@[simp] theorem zsmul_coeff (n : ℤ) (f : SchwartzBruhatSpace M τ hτ) :
    (n • f).coeff = n • f.coeff := rfl

/-- Coefficient of `c • f` for `c : ℝ`. -/
@[simp] theorem smul_real_coeff (c : ℝ) (f : SchwartzBruhatSpace M τ hτ) :
    (c • f).coeff = c • f.coeff := rfl

/-- Coefficient of `c • f` for `c : ℂ`. -/
@[simp] theorem smul_complex_coeff (c : ℂ) (f : SchwartzBruhatSpace M τ hτ) :
    (c • f).coeff = c • f.coeff := rfl

section PointwiseOps

variable [MeasurableSpace G] [BorelSpace G]

instance instIsZeroApply : IsZeroApply (SchwartzBruhatSpace M τ hτ) where
  zero_apply g := by simp only [coe_apply, zero_coeff, Finsupp.support_zero, Finset.sum_empty]

instance instIsAddApply : IsAddApply (SchwartzBruhatSpace M τ hτ) where
  add_apply f₁ f₂ g := by
    classical
    rw [coe_apply_eq_sum_of_subset (f₁ + f₂)
        (by simpa only [add_coeff] using Finsupp.support_add (g₁ := f₁.coeff) (g₂ := f₂.coeff)) g,
      coe_apply_eq_sum_of_subset f₁ Finset.subset_union_left g,
      coe_apply_eq_sum_of_subset f₂ Finset.subset_union_right g, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [add_coeff, Finsupp.add_apply, add_apply, mul_add]

instance instIsNegApply : IsNegApply (SchwartzBruhatSpace M τ hτ) where
  neg_apply f g := by
    rw [coe_apply, coe_apply, ← Finset.sum_neg_distrib]
    simp only [neg_coeff, Finsupp.support_neg, Finsupp.neg_apply, neg_apply, mul_neg]

instance instIsSubApply : IsSubApply (SchwartzBruhatSpace M τ hτ) where
  sub_apply f₁ f₂ g := by
    classical
    have hsub : (f₁ - f₂).coeff.support ⊆ f₁.coeff.support ∪ f₂.coeff.support := by
      rw [sub_coeff, sub_eq_add_neg]; exact (Finsupp.support_add).trans (by simp)
    rw [coe_apply_eq_sum_of_subset (f₁ - f₂) hsub g,
      coe_apply_eq_sum_of_subset f₁ Finset.subset_union_left g,
      coe_apply_eq_sum_of_subset f₂ Finset.subset_union_right g, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [sub_coeff, Finsupp.sub_apply, sub_apply, mul_sub]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma smul_apply_helper {α : Type*} [DistribSMul α ℂ]
    [SMulZeroClass α (SchwartzModuleRange M.moduleRange)]
    [IsSMulApply α (SchwartzModuleRange M.moduleRange)] [SMul α (SchwartzBruhatSpace M τ hτ)]
    [SMulCommClass α ℂ ℂ] (a : α) (f : SchwartzBruhatSpace M τ hτ) (g : G)
    (hcoeff : (a • f).coeff = a • f.coeff) : evalFun (a • f) g = a • evalFun f g := by
  have hsub : (a • f).coeff.support ⊆ f.coeff.support := by
    rw [hcoeff]; exact Finsupp.support_smul
  rw [evalFun_eq_sum_of_subset (a • f) hsub g, evalFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hcoeff, Finsupp.coe_smul, Pi.smul_apply, smul_apply, mul_smul_comm]

instance instIsSMulApplyNat : IsSMulApply ℕ (SchwartzBruhatSpace M τ hτ) where
  smul_apply f n g := smul_apply_helper n f g (nsmul_coeff n f)

instance instIsSMulApplyInt : IsSMulApply ℤ (SchwartzBruhatSpace M τ hτ) where
  smul_apply f n g := smul_apply_helper n f g (zsmul_coeff n f)

instance instIsSMulApplyReal : IsSMulApply ℝ (SchwartzBruhatSpace M τ hτ) where
  smul_apply f c g := smul_apply_helper c f g (smul_real_coeff c f)

instance instIsSMulApplyComplex : IsSMulApply ℂ (SchwartzBruhatSpace M τ hτ) where
  smul_apply f c g := smul_apply_helper c f g (smul_complex_coeff c f)

end PointwiseOps

/-- Additive commutative group structure on `SchwartzBruhatSpace M τ hτ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (SchwartzBruhatSpace M τ hτ) :=
  Function.Injective.addCommGroup coeff (fun _ _ h ↦ ext_coeff h) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `SchwartzBruhatSpace M τ hτ`. -/
noncomputable instance instModuleReal : Module ℝ (SchwartzBruhatSpace M τ hτ) :=
  Function.Injective.module ℝ
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ext_coeff h) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `SchwartzBruhatSpace M τ hτ`. -/
noncomputable instance instModuleComplex : Module ℂ (SchwartzBruhatSpace M τ hτ) :=
  Function.Injective.module ℂ
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ext_coeff h) (fun _ _ ↦ rfl)

/-- Compatibility of real and complex scalar multiplication on `SchwartzBruhatSpace M τ hτ`. -/
instance instIsScalarTower : IsScalarTower ℝ ℂ (SchwartzBruhatSpace M τ hτ) where
  smul_assoc r c f := ext_coeff (smul_assoc r c f.coeff)

variable (M τ hτ)

/-- The canonical `ℂ`-linear inclusion of the `ω`-isotype `SchwartzModuleRange M.moduleRange`
into `SchwartzBruhatSpace M τ hτ`. -/
noncomputable def singleLinearMap (ω : PontryaginDual M.unitSubgroup) :
    SchwartzModuleRange M.moduleRange →ₗ[ℂ] SchwartzBruhatSpace M τ hτ where
  toFun φ := ⟨Finsupp.single ω φ⟩
  map_add' φ₁ φ₂ := ext_coeff (Finsupp.single_add ω φ₁ φ₂)
  map_smul' c φ := ext_coeff (Finsupp.smul_single c ω φ).symm

/-- The canonical `ℂ`-linear projection extracting the `ω`-th Fourier coefficient. -/
noncomputable def coeffLinearMap (ω : PontryaginDual M.unitSubgroup) :
    SchwartzBruhatSpace M τ hτ →ₗ[ℂ] SchwartzModuleRange M.moduleRange where
  toFun f := f.coeff ω; map_add' _ _ := rfl; map_smul' _ _ := rfl

variable {M τ hτ}

/-- Coefficient of `singleLinearMap M τ hτ ω φ`. -/
@[simp] theorem singleLinearMap_coeff (ω : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    (singleLinearMap M τ hτ ω φ).coeff = Finsupp.single ω φ := rfl

/-- Evaluation of `coeffLinearMap M τ hτ ω`. -/
@[simp] theorem coeffLinearMap_apply (ω : PontryaginDual M.unitSubgroup)
    (f : SchwartzBruhatSpace M τ hτ) : coeffLinearMap M τ hτ ω f = f.coeff ω := rfl

/-- Kronecker-delta identity for `coeffLinearMap` composed with `singleLinearMap`. -/
theorem coeffLinearMap_singleLinearMap (ω ω' : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    coeffLinearMap M τ hτ ω (singleLinearMap M τ hτ ω' φ) =
      let _ := Classical.decEq (PontryaginDual M.unitSubgroup); if ω' = ω then φ else 0 := by
  classical
  simp only [coeffLinearMap_apply, singleLinearMap_coeff, Finsupp.single_apply]

/-- Pointwise evaluation of `singleLinearMap M τ hτ ω φ`. -/
theorem singleLinearMap_apply [MeasurableSpace G] [BorelSpace G]
    (ω : PontryaginDual M.unitSubgroup) (φ : SchwartzModuleRange M.moduleRange) (g : G) :
    singleLinearMap M τ hτ ω φ g = (M.extendCharRange τ hτ ω g : ℂ) * φ (M.moduleHomRange g) := by
  have hsub : (singleLinearMap M τ hτ ω φ).coeff.support ⊆ {ω} := by
    simpa only [singleLinearMap_coeff] using Finsupp.support_single_subset
  rw [coe_apply_eq_sum_of_subset _ hsub g]
  simp only [Finset.sum_singleton, singleLinearMap_coeff, Finsupp.single_eq_same]

/-- Finite Fourier decomposition of `f : SchwartzBruhatSpace M τ hτ`. -/
theorem sum_singleLinearMap_coeffLinearMap (f : SchwartzBruhatSpace M τ hτ) :
    ∑ ω ∈ f.coeff.support, singleLinearMap M τ hτ ω (coeffLinearMap M τ hτ ω f) = f := by
  apply ext_coeff
  have hsum : (∑ ω ∈ f.coeff.support,
      singleLinearMap M τ hτ ω (coeffLinearMap M τ hτ ω f)).coeff =
      ∑ ω ∈ f.coeff.support, Finsupp.single ω (f.coeff ω) := by
    let L : SchwartzBruhatSpace M τ hτ →+
        (PontryaginDual M.unitSubgroup →₀ SchwartzModuleRange M.moduleRange) :=
      { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact map_sum L _ _
  rw [hsum]; exact Finsupp.sum_single f.coeff

end Algebraic

/-! #### Canonical direct-sum / countable strict inductive limit topology and completeness -/

section TopologyAndCompleteness

variable {M : ModulatedGroup G} {τ : M.moduleRange →ₜ* G}
  {hτ : Function.RightInverse τ M.moduleHomRange}

/-- The canonical direct-sum final locally convex topology on `SchwartzBruhatSpace M τ hτ`. -/
@[instance_reducible]
noncomputable def directSumTopology (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
    (hτ : Function.RightInverse τ M.moduleHomRange) :
    TopologicalSpace (SchwartzBruhatSpace M τ hτ) :=
  TauCeti.finalLocallyConvexTopology
    (fun ω : PontryaginDual M.unitSubgroup ↦ (singleLinearMap M τ hτ ω).restrictScalars ℝ)

private lemma isTopologicalAddGroup_directSum :
    @IsTopologicalAddGroup (SchwartzBruhatSpace M τ hτ) (directSumTopology M τ hτ) _ :=
  let _ : TopologicalSpace (SchwartzBruhatSpace M τ hτ) := directSumTopology M τ hτ
  inferInstance

/-- Canonical right additive uniform structure on `SchwartzBruhatSpace M τ hτ` induced by
`directSumTopology M τ hτ` (whose underlying `TopologicalSpace` is definitionally
`directSumTopology M τ hτ`, avoiding topology/uniformity diamonds). -/
noncomputable instance instUniformSpace : UniformSpace (SchwartzBruhatSpace M τ hτ) :=
  @IsTopologicalAddGroup.rightUniformSpace (SchwartzBruhatSpace M τ hτ) _
    (directSumTopology M τ hτ) <|
    let _ : TopologicalSpace (SchwartzBruhatSpace M τ hτ) := directSumTopology M τ hτ
    inferInstance

/-- `SchwartzBruhatSpace M τ hτ` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SchwartzBruhatSpace M τ hτ) :=
  let _ : TopologicalSpace (SchwartzBruhatSpace M τ hτ) := directSumTopology M τ hτ
  inferInstance

/-- `SchwartzBruhatSpace M τ hτ` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SchwartzBruhatSpace M τ hτ) :=
  isUniformAddGroup_of_addCommGroup

/-- Scalar multiplication by `ℝ` is jointly continuous on `SchwartzBruhatSpace M τ hτ`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SchwartzBruhatSpace M τ hτ) :=
  show @ContinuousSMul ℝ (SchwartzBruhatSpace M τ hτ) _ _ (directSumTopology M τ hτ) from
    let _ : TopologicalSpace (SchwartzBruhatSpace M τ hτ) := directSumTopology M τ hτ
    inferInstance

/-- `SchwartzBruhatSpace M τ hτ` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SchwartzBruhatSpace M τ hτ) :=
  show @LocallyConvexSpace ℝ (SchwartzBruhatSpace M τ hτ) _ _ _ _ (directSumTopology M τ hτ) from
    let _ : TopologicalSpace (SchwartzBruhatSpace M τ hτ) := directSumTopology M τ hτ
    inferInstance

/-- Scalar multiplication by `ℂ` is jointly continuous on `SchwartzBruhatSpace M τ hτ`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (SchwartzBruhatSpace M τ hτ) :=
  continuousSMul_complex_finalLocallyConvexTopology (singleLinearMap M τ hτ)

variable (M τ hτ)

/-- Continuous `ℂ`-linear inclusion of the `ω`-isotype into `SchwartzBruhatSpace M τ hτ`. -/
noncomputable def singleCLM (ω : PontryaginDual M.unitSubgroup) :
    SchwartzModuleRange M.moduleRange →L[ℂ] SchwartzBruhatSpace M τ hτ where
  toLinearMap := singleLinearMap M τ hτ ω
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun ω' ↦ (singleLinearMap M τ hτ ω').restrictScalars ℝ) ω

/-- Continuous `ℂ`-linear projection extracting the `ω`-th Fourier coefficient. -/
noncomputable def coeffCLM (ω : PontryaginDual M.unitSubgroup) :
    SchwartzBruhatSpace M τ hτ →L[ℂ] SchwartzModuleRange M.moduleRange where
  toLinearMap := coeffLinearMap M τ hτ ω
  cont := by
    classical
    refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun ω' ↦ (singleLinearMap M τ hτ ω').restrictScalars ℝ)
      (coeffLinearMap M τ hτ ω)).2 fun ω' ↦ ?_
    by_cases h : ω' = ω
    · subst h
      have hcomp : (coeffLinearMap M τ hτ ω' ∘
          (singleLinearMap M τ hτ ω').restrictScalars ℝ) = id := by
        ext φ; simp
      rw [hcomp]; exact continuous_id
    · have hcomp : (coeffLinearMap M τ hτ ω ∘
          (singleLinearMap M τ hτ ω').restrictScalars ℝ) = 0 := by
        ext φ; simp [h]
      rw [hcomp]; exact continuous_const

variable {M τ hτ}

/-- Underlying `coeff` of `singleCLM`. -/
@[simp] theorem singleCLM_coeff (ω : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    (singleCLM M τ hτ ω φ).coeff = Finsupp.single ω φ := rfl

/-- Pointwise evaluation of `singleCLM M τ hτ ω φ`. -/
theorem singleCLM_apply [MeasurableSpace G] [BorelSpace G]
    (ω : PontryaginDual M.unitSubgroup) (φ : SchwartzModuleRange M.moduleRange) (g : G) :
    singleCLM M τ hτ ω φ g = (M.extendCharRange τ hτ ω g : ℂ) * φ (M.moduleHomRange g) :=
  singleLinearMap_apply ω φ g

/-- Evaluation of `coeffCLM M τ hτ ω`. -/
@[simp] theorem coeffCLM_apply (ω : PontryaginDual M.unitSubgroup)
    (f : SchwartzBruhatSpace M τ hτ) : coeffCLM M τ hτ ω f = f.coeff ω := rfl

/-- Kronecker-delta identity for `coeffCLM` composed with `singleCLM`. -/
theorem coeffCLM_singleCLM (ω ω' : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    coeffCLM M τ hτ ω (singleCLM M τ hτ ω' φ) =
      let _ := Classical.decEq (PontryaginDual M.unitSubgroup); if ω' = ω then φ else 0 :=
  coeffLinearMap_singleLinearMap ω ω' φ

/-- Finite Fourier decomposition of `f : SchwartzBruhatSpace M τ hτ` via `singleCLM` and
`coeffCLM`. -/
theorem sum_singleCLM_coeffCLM (f : SchwartzBruhatSpace M τ hτ) :
    ∑ ω ∈ f.coeff.support, singleCLM M τ hτ ω (coeffCLM M τ hτ ω f) = f :=
  sum_singleLinearMap_coeffLinearMap f

/-- Universal property of the direct-sum topology on `SchwartzBruhatSpace M τ hτ`: a `ℂ`-linear
map into a real locally convex space is continuous if and only if its composition with every
`singleCLM M τ hτ ω` is continuous. -/
theorem continuous_iff_continuous_comp_single {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module ℂ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    (L : SchwartzBruhatSpace M τ hτ →ₗ[ℂ] F) :
    Continuous L ↔ ∀ ω : PontryaginDual M.unitSubgroup, Continuous (L ∘ singleCLM M τ hτ ω) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun ω ↦ (singleLinearMap M τ hτ ω).restrictScalars ℝ) L

section CountableStrictInductive

/-- Auxiliary countable strict inductive limit presentation of `SchwartzBruhatSpace M τ hτ`
along a surjective enumeration `enum : ℕ → PontryaginDual M.unitSubgroup`. -/
private noncomputable def stepFinset (enum : ℕ → PontryaginDual M.unitSubgroup) (n : ℕ) :
    Finset (PontryaginDual M.unitSubgroup) := by
  classical
  exact (Finset.range (n + 1)).image enum

private abbrev StepSpace (M : ModulatedGroup G) (enum : ℕ → PontryaginDual M.unitSubgroup)
    (n : ℕ) : Type _ :=
  stepFinset enum n → SchwartzModuleRange M.moduleRange

private noncomputable def stepIncl (enum : ℕ → PontryaginDual M.unitSubgroup) (n : ℕ) :
    StepSpace M enum n →ₗ[ℂ] SchwartzBruhatSpace M τ hτ where
  toFun y := ∑ ω : stepFinset enum n, singleLinearMap M τ hτ ω.1 (y ω)
  map_add' y₁ y₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

private noncomputable def stepProj (enum : ℕ → PontryaginDual M.unitSubgroup) (n : ℕ) :
    SchwartzBruhatSpace M τ hτ →ₗ[ℂ] StepSpace M enum n where
  toFun f ω := coeffLinearMap M τ hτ ω.1 f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem stepProj_stepIncl (enum : ℕ → PontryaginDual M.unitSubgroup) (n : ℕ)
    (y : StepSpace M enum n) :
    stepProj (τ := τ) (hτ := hτ) enum n (stepIncl (τ := τ) (hτ := hτ) enum n y) = y := by
  ext ω γ
  change coeffLinearMap M τ hτ ω.1
      (∑ ω' : stepFinset enum n, singleLinearMap M τ hτ ω'.1 (y ω')) γ = y ω γ
  rw [map_sum]
  have hsum : (∑ ω' : stepFinset enum n,
      coeffLinearMap M τ hτ ω.1 (singleLinearMap M τ hτ ω'.1 (y ω'))) = y ω := by
    rw [Finset.sum_eq_single ω]
    · simp
    · intro ω' _ hne; have hne' : ω'.1 ≠ ω.1 := fun h ↦ hne (Subtype.ext h); simp [hne']
    · intro h; exact absurd (Finset.mem_univ ω) h
  rw [hsum]

private theorem stepProj_comp_stepIncl_continuous (enum : ℕ → PontryaginDual M.unitSubgroup)
    (n m : ℕ) :
    Continuous (stepProj (τ := τ) (hτ := hτ) enum n ∘ stepIncl (τ := τ) (hτ := hτ) enum m) := by
  classical
  refine continuous_pi fun ω ↦ ?_
  have hrew : (fun y : StepSpace M enum m ↦
      coeffLinearMap M τ hτ ω.1
        (∑ ω' : stepFinset enum m, singleLinearMap M τ hτ ω'.1 (y ω'))) =
      fun y ↦ ∑ ω' : stepFinset enum m, if ω'.1 = ω.1 then y ω' else 0 := by
    funext y; rw [map_sum]
    exact Finset.sum_congr rfl fun ω' _ ↦ by simp only [coeffLinearMap_singleLinearMap]
  change Continuous (fun y : StepSpace M enum m ↦
    coeffLinearMap M τ hτ ω.1 (∑ ω' : stepFinset enum m, singleLinearMap M τ hτ ω'.1 (y ω')))
  rw [hrew]
  refine continuous_finsetSum _ fun ω' _ ↦ ?_
  by_cases h : ω'.1 = ω.1 <;> simp only [h, ↓reduceIte]
  · exact continuous_apply ω'
  · exact continuous_const

private theorem stepIncl_chain (enum : ℕ → PontryaginDual M.unitSubgroup) {m n : ℕ} (hmn : m ≤ n)
    (y : StepSpace M enum m) :
    ∃ z : StepSpace M enum n,
      stepIncl (τ := τ) (hτ := hτ) enum n z = stepIncl (τ := τ) (hτ := hτ) enum m y := by
  classical
  have hsub : stepFinset enum m ⊆ stepFinset enum n := by
    intro ω hω; simp only [stepFinset, Finset.mem_image, Finset.mem_range] at hω ⊢
    rcases hω with ⟨k, hk, rfl⟩
    exact ⟨k, lt_of_lt_of_le hk (Nat.add_le_add_right hmn 1), rfl⟩
  let z : StepSpace M enum n := fun ω ↦ if h : ω.1 ∈ stepFinset enum m then y ⟨ω.1, h⟩ else 0
  refine ⟨z, ?_⟩
  change (∑ ω : stepFinset enum n, singleLinearMap M τ hτ ω.1 (z ω)) =
    ∑ ω : stepFinset enum m, singleLinearMap M τ hτ ω.1 (y ω)
  rw [Finset.univ_eq_attach, Finset.univ_eq_attach]
  have hl : ∑ ω ∈ (stepFinset enum n).attach, singleLinearMap M τ hτ ω.1 (z ω) =
      ∑ ω ∈ stepFinset enum n,
        if h : ω ∈ stepFinset enum m then singleLinearMap M τ hτ ω (y ⟨ω, h⟩) else 0 := by
    rw [← Finset.sum_attach (stepFinset enum n)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_; dsimp only [z]; split_ifs <;> simp
  have hr : ∑ ω ∈ (stepFinset enum m).attach, singleLinearMap M τ hτ ω.1 (y ω) =
      ∑ ω ∈ stepFinset enum m,
        if h : ω ∈ stepFinset enum m then singleLinearMap M τ hτ ω (y ⟨ω, h⟩) else 0 := by
    rw [← Finset.sum_attach (stepFinset enum m)]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [ω.2]
  rw [hl, hr]; symm; exact Finset.sum_subset hsub fun ω _ hω ↦ by simp [hω]

private theorem stepIncl_cover {enum : ℕ → PontryaginDual M.unitSubgroup}
    (henum : Function.Surjective enum) (f : SchwartzBruhatSpace M τ hτ) :
    ∃ (n : ℕ) (y : StepSpace M enum n), stepIncl (τ := τ) (hτ := hτ) enum n y = f := by
  classical
  choose idx hidx using henum
  let n : ℕ := f.coeff.support.sup idx
  have hsub : f.coeff.support ⊆ stepFinset enum n := fun ω hω ↦ by
    simp only [stepFinset, Finset.mem_image, Finset.mem_range]
    exact ⟨idx ω, Nat.lt_succ_of_le (Finset.le_sup (f := idx) hω), hidx ω⟩
  refine ⟨n, fun ω ↦ f.coeff ω.1, ext_coeff ?_⟩
  have hL : (stepIncl (τ := τ) (hτ := hτ) enum n (fun ω ↦ f.coeff ω.1)).coeff =
      ∑ ω : stepFinset enum n, Finsupp.single ω.1 (f.coeff ω.1) := by
    let L : SchwartzBruhatSpace M τ hτ →+
        (PontryaginDual M.unitSubgroup →₀ SchwartzModuleRange M.moduleRange) :=
      { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact map_sum L _ _
  rw [hL, Finset.univ_eq_attach, Finset.sum_attach (stepFinset enum n)
    (fun ω ↦ Finsupp.single ω (f.coeff ω)), ← Finset.sum_subset hsub (fun ω _ hω ↦ by
    rw [Finsupp.notMem_support_iff.mp hω, Finsupp.single_zero])]
  exact Finsupp.sum_single f.coeff

private theorem directSumTopology_eq_stepTopology {enum : ℕ → PontryaginDual M.unitSubgroup}
    (henum : Function.Surjective enum) :
    directSumTopology M τ hτ =
      TauCeti.finalLocallyConvexTopology
        (fun n : ℕ ↦ (stepIncl (τ := τ) (hτ := hτ) enum n).restrictScalars ℝ) := by
  classical
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ ?_ ?_
  · intro ω; obtain ⟨n, hn⟩ := henum ω
    have hmem : ω ∈ stepFinset enum n := by
      simp only [stepFinset, Finset.mem_image, Finset.mem_range]
      exact ⟨n, Nat.lt_succ_self n, hn⟩
    let a : ∀ k : ℕ, SchwartzModuleRange M.moduleRange →ₗ[ℝ] StepSpace M enum k := fun k ↦
      { toFun := fun φ ω' ↦ if ω'.1 = ω then φ else 0
        map_add' := fun φ₁ φ₂ ↦ by funext ω'; by_cases h : ω'.1 = ω <;> simp [h]
        map_smul' := fun r φ ↦ by funext ω'; by_cases h : ω'.1 = ω <;> simp [h] }
    refine ⟨{n}, a, fun k _ ↦ continuous_pi fun ω' ↦ ?_, ?_⟩
    · change Continuous fun φ : SchwartzModuleRange M.moduleRange ↦ if ω'.1 = ω then φ else 0
      split_ifs
      · exact continuous_id
      · exact continuous_const
    · rw [Finset.sum_singleton]; ext φ
      change (∑ ω' : stepFinset enum n, singleLinearMap M τ hτ ω'.1 (a n φ ω')) =
        singleLinearMap M τ hτ ω φ
      rw [Finset.sum_eq_single (⟨ω, hmem⟩ : stepFinset enum n)]
      · simp [a]
      · intro ω' _ hne; have hne' : ω'.1 ≠ ω := fun h ↦ hne (Subtype.ext h); simp [a, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro n
    let a : ∀ ω : PontryaginDual M.unitSubgroup,
        StepSpace M enum n →ₗ[ℝ] SchwartzModuleRange M.moduleRange := fun ω ↦
      if h : ω ∈ stepFinset enum n then LinearMap.proj (R := ℝ) (⟨ω, h⟩ : stepFinset enum n) else 0
    refine ⟨stepFinset enum n, a, fun ω hω ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
    · simp only [a, dite_eq_left, hω]; exact continuous_apply (⟨ω, hω⟩ : stepFinset enum n)
    · simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
        LinearMap.coe_restrictScalars, Function.comp_apply]
      change (∑ ω ∈ stepFinset enum n, singleLinearMap M τ hτ ω (a ω y)) =
        ∑ ω : stepFinset enum n, singleLinearMap M τ hτ ω.1 (y ω)
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (stepFinset enum n)]
      exact Finset.sum_congr rfl fun ω _ ↦ by simp [a, ω.2]

private theorem exists_enum_pontryaginDual [SecondCountableTopology G] (M : ModulatedGroup G) :
    ∃ enum : ℕ → PontryaginDual M.unitSubgroup, Function.Surjective enum := by
  have _ : SecondCountableTopology M.unitSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (M.unitSubgroup : Set G)
  have _ : Countable (PontryaginDual M.unitSubgroup) :=
    countable_pontryaginDual_of_compactSpace M.unitSubgroup
  exact exists_surjective_nat (PontryaginDual M.unitSubgroup)

/-- `SchwartzBruhatSpace M τ hτ` is Hausdorff. -/
instance instT2Space [SecondCountableTopology G] :
    T2Space (SchwartzBruhatSpace M τ hτ) := by
  obtain ⟨enum, henum⟩ := exists_enum_pontryaginDual M
  have htop := directSumTopology_eq_stepTopology (M := M) (τ := τ) (hτ := hτ) henum
  have ht2 := t2Space_of_projections (stepIncl (τ := τ) (hτ := hτ) enum) (stepIncl_chain enum)
    (stepIncl_cover henum) (stepProj (τ := τ) (hτ := hτ) enum) (stepProj_stepIncl enum)
    (stepProj_comp_stepIncl_continuous enum)
  change @T2Space (SchwartzBruhatSpace M τ hτ) (directSumTopology M τ hτ); rwa [htop]

/-- `SchwartzBruhatSpace M τ hτ` is complete with respect to its canonical locally convex
uniformity. -/
instance instCompleteSpace [SecondCountableTopology G] :
    CompleteSpace (SchwartzBruhatSpace M τ hτ) := by
  obtain ⟨enum, henum⟩ := exists_enum_pontryaginDual M
  have htop := directSumTopology_eq_stepTopology (M := M) (τ := τ) (hτ := hτ) henum
  have hcomp := completeSpace_strictInductive (stepIncl (τ := τ) (hτ := hτ) enum)
    (stepIncl_chain enum) (stepIncl_cover henum) (stepProj (τ := τ) (hτ := hτ) enum)
    (stepProj_stepIncl enum) (stepProj_comp_stepIncl_continuous enum)
  change @CompleteSpace (SchwartzBruhatSpace M τ hτ)
    (@IsTopologicalAddGroup.rightUniformSpace (SchwartzBruhatSpace M τ hτ) _
      (directSumTopology M τ hτ) isTopologicalAddGroup_directSum)
  have hheq : ∀ (t₁ t₂ : TopologicalSpace (SchwartzBruhatSpace M τ hτ))
      (h₁ : @IsTopologicalAddGroup (SchwartzBruhatSpace M τ hτ) t₁ _)
      (h₂ : @IsTopologicalAddGroup (SchwartzBruhatSpace M τ hτ) t₂ _), t₁ = t₂ →
      @CompleteSpace (SchwartzBruhatSpace M τ hτ)
        (@IsTopologicalAddGroup.rightUniformSpace _ _ t₂ h₂) →
      @CompleteSpace (SchwartzBruhatSpace M τ hτ)
        (@IsTopologicalAddGroup.rightUniformSpace _ _ t₁ h₁) := by
    rintro t _ h₁ h₂ rfl hc; exact hc
  exact hheq _ _ _ _ htop hcomp

end CountableStrictInductive

end TopologyAndCompleteness

end SchwartzBruhatSpace

end SchwartzBruhatSpaceDef

/-! ### Section 3: Left-translation action on `SchwartzBruhatSpace M τ hτ` -/

section SchwartzBruhatLeftAction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
  (hτ : Function.RightInverse τ M.moduleHomRange)

/-- Left translation `L_g` on `SchwartzBruhatSpace M τ hτ` acting on Fourier coefficients by
`ω ↦ ((extendCharRange ω g)⁻¹) • SchwartzModuleRange.leftAction |g|_G (f.coeff ω)`. -/
noncomputable def schwartzBruhatLeftTranslateLM (g : G) :
    SchwartzBruhatSpace M τ hτ →ₗ[ℂ] SchwartzBruhatSpace M τ hτ where
  toFun f :=
    ⟨Finsupp.onFinset f.coeff.support
      (fun ω ↦ (((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ) •
        SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g) (f.coeff ω))
      (fun ω hω ↦ by
        by_contra hnot; apply hω; rw [Finsupp.notMem_support_iff.mp hnot, map_zero, smul_zero])⟩
  map_add' f₁ f₂ := SchwartzBruhatSpace.ext_coeff <| by
    ext ω γ; simp [Finsupp.onFinset_apply, map_add, smul_add]
  map_smul' c f := SchwartzBruhatSpace.ext_coeff <| by
    ext ω γ; simp [Finsupp.onFinset_apply, map_smul]; ring

private lemma schwartzBruhatLeftTranslateLM_coeff (g : G) (f : SchwartzBruhatSpace M τ hτ)
    (ω : PontryaginDual M.unitSubgroup) :
    (schwartzBruhatLeftTranslateLM M τ hτ g f).coeff ω =
      (((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ) •
        SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g) (f.coeff ω) := rfl

private lemma schwartzBruhatLeftTranslateLM_single (g : G)
    (ω : PontryaginDual M.unitSubgroup) (φ : SchwartzModuleRange M.moduleRange) :
    schwartzBruhatLeftTranslateLM M τ hτ g (SchwartzBruhatSpace.singleCLM M τ hτ ω φ) =
      SchwartzBruhatSpace.singleCLM M τ hτ ω
        ((((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ) •
          SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g) φ) := by
  classical
  apply SchwartzBruhatSpace.ext_coeff; ext ω' γ
  rw [schwartzBruhatLeftTranslateLM_coeff, SchwartzBruhatSpace.singleCLM_coeff,
    SchwartzBruhatSpace.singleCLM_coeff, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Left translation as a continuous `ℂ`-linear endomorphism of `SchwartzBruhatSpace M τ hτ`. -/
noncomputable def schwartzBruhatLeftTranslateCLM (g : G) :
    SchwartzBruhatSpace M τ hτ →L[ℂ] SchwartzBruhatSpace M τ hτ where
  toLinearMap := schwartzBruhatLeftTranslateLM M τ hτ g
  cont := by
    refine (SchwartzBruhatSpace.continuous_iff_continuous_comp_single
      (schwartzBruhatLeftTranslateLM M τ hτ g)).2 fun ω ↦ ?_
    have hcomp : (schwartzBruhatLeftTranslateLM M τ hτ g ∘
        SchwartzBruhatSpace.singleCLM M τ hτ ω) =
        fun φ ↦ SchwartzBruhatSpace.singleCLM M τ hτ ω
          ((((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ) •
            SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g) φ) :=
      funext fun φ ↦ schwartzBruhatLeftTranslateLM_single M τ hτ g ω φ
    rw [hcomp]
    let c : ℂ := (((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ)
    exact (SchwartzBruhatSpace.singleCLM M τ hτ ω).continuous.comp ((continuous_const_smul c).comp
      (SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g)).continuous)

/-- Left-translation continuous linear action of `G` on `SchwartzBruhatSpace M τ hτ`. -/
noncomputable def schwartzBruhatLeftAction : ContLinAction G (SchwartzBruhatSpace M τ hτ) where
  toMonoidHom :=
    { toFun := schwartzBruhatLeftTranslateCLM M τ hτ
      map_one' := by
        ext f; apply SchwartzBruhatSpace.ext_coeff; ext ω γ
        change (schwartzBruhatLeftTranslateLM M τ hτ 1 f).coeff ω γ = f.coeff ω γ
        rw [schwartzBruhatLeftTranslateLM_coeff]
        simp only [map_one, inv_one, Circle.coe_one, one_smul]; rfl
      map_mul' := fun g₁ g₂ ↦ by
        ext f; apply SchwartzBruhatSpace.ext_coeff; ext ω γ
        change (schwartzBruhatLeftTranslateLM M τ hτ (g₁ * g₂) f).coeff ω γ =
          (schwartzBruhatLeftTranslateLM M τ hτ g₁
            (schwartzBruhatLeftTranslateLM M τ hτ g₂ f)).coeff ω γ
        rw [schwartzBruhatLeftTranslateLM_coeff, schwartzBruhatLeftTranslateLM_coeff,
          schwartzBruhatLeftTranslateLM_coeff, map_mul, map_mul, mul_inv, Circle.coe_mul,
          map_smul, ContLinAction.act_mul, mul_smul] }

/-- Fourier coefficient formula for `schwartzBruhatLeftAction`. -/
@[simp] theorem schwartzBruhatLeftAction_coeff (g : G) (f : SchwartzBruhatSpace M τ hτ)
    (ω : PontryaginDual M.unitSubgroup) :
    (schwartzBruhatLeftAction M τ hτ g f).coeff ω =
      (((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ) •
        SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g) (f.coeff ω) := rfl

/-- Action of `schwartzBruhatLeftAction` on a single Fourier mode `singleCLM M τ hτ ω φ`. -/
theorem schwartzBruhatLeftAction_singleCLM (g : G) (ω : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    schwartzBruhatLeftAction M τ hτ g (SchwartzBruhatSpace.singleCLM M τ hτ ω φ) =
      SchwartzBruhatSpace.singleCLM M τ hτ ω
        ((((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ) •
          SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g) φ) :=
  schwartzBruhatLeftTranslateLM_single M τ hτ g ω φ

/-- Pointwise evaluation formula: `(schwartzBruhatLeftAction M τ hτ g f) x = f (g⁻¹ * x)`. -/
@[simp] theorem schwartzBruhatLeftAction_apply [MeasurableSpace G] [BorelSpace G]
    (g : G) (f : SchwartzBruhatSpace M τ hτ) (x : G) :
    schwartzBruhatLeftAction M τ hτ g f x = f (g⁻¹ * x) := by
  have hsupp : (schwartzBruhatLeftAction M τ hτ g f).coeff.support ⊆ f.coeff.support := by
    intro ω hω; rw [Finsupp.mem_support_iff] at hω ⊢; intro h0; apply hω
    rw [schwartzBruhatLeftAction_coeff, h0, map_zero, smul_zero]
  rw [SchwartzBruhatSpace.coe_apply_eq_sum_of_subset _ hsupp x, SchwartzBruhatSpace.coe_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hchar : M.extendCharRange τ hτ ω (g⁻¹ * x) =
      (M.extendCharRange τ hτ ω g)⁻¹ * M.extendCharRange τ hτ ω x := by rw [map_mul, map_inv]
  have hmod : M.moduleHomRange (g⁻¹ * x) = (M.moduleHomRange g)⁻¹ * M.moduleHomRange x := by
    rw [map_mul, map_inv]
  rw [schwartzBruhatLeftAction_coeff, smul_apply, SchwartzModuleRange.leftAction_apply,
    hchar, hmod, Circle.coe_mul, smul_eq_mul]; ring

/-- `schwartzBruhatLeftAction M τ hτ` is strongly continuous. -/
theorem schwartzBruhatLeftAction_isStronglyContinuous :
    (schwartzBruhatLeftAction M τ hτ).IsStronglyContinuous := by
  intro f
  have hsum : (fun g : G ↦ schwartzBruhatLeftAction M τ hτ g f) = fun g : G ↦
      ∑ ω ∈ f.coeff.support,
        schwartzBruhatLeftAction M τ hτ g (SchwartzBruhatSpace.singleCLM M τ hτ ω (f.coeff ω)) := by
    ext g; conv_lhs => rw [← SchwartzBruhatSpace.sum_singleCLM_coeffCLM f]
    rw [map_sum]; rfl
  rw [hsum]
  refine continuous_finsetSum _ fun ω _ ↦ ?_
  have hmode : (fun g : G ↦
      schwartzBruhatLeftAction M τ hτ g (SchwartzBruhatSpace.singleCLM M τ hτ ω (f.coeff ω))) =
      fun g : G ↦ SchwartzBruhatSpace.singleCLM M τ hτ ω
        ((((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ) •
          SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g) (f.coeff ω)) :=
    funext fun g ↦ schwartzBruhatLeftAction_singleCLM M τ hτ g ω (f.coeff ω)
  rw [hmode]
  have hinv : Continuous (fun g : G ↦ (((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ)) := by
    have hfn : (fun g : G ↦ (((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ)) =
        fun g ↦ star ((M.extendCharRange τ hτ ω g : Circle) : ℂ) :=
      funext fun g ↦ Circle.coe_inv_eq_conj (M.extendCharRange τ hτ ω g)
    rw [hfn]; exact (continuous_subtype_val.comp (map_continuous (M.extendCharRange τ hτ ω))).star
  exact (SchwartzBruhatSpace.singleCLM M τ hτ ω).continuous.comp (hinv.smul
    ((SchwartzModuleRange.leftAction_isStronglyContinuous M.isClosed_moduleRange (f.coeff ω)).comp
      (map_continuous M.moduleHomRange)))

private lemma seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (q : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add q _ _).trans (add_le_add_right ih _)

/-- `schwartzBruhatLeftAction M τ hτ` is uniformly continuous (equicontinuous) on every compact
subset `K ⊆ G`. -/
theorem schwartzBruhatLeftAction_isUniformlyContinuousOn_compact
    [SecondCountableTopology G] {K : Set G} (hK : IsCompact K) :
    (schwartzBruhatLeftAction M τ hτ).IsUniformlyContinuousOn K := by
  obtain ⟨enum, henum⟩ := SchwartzBruhatSpace.exists_enum_pontryaginDual M
  have htop : SchwartzBruhatSpace.directSumTopology M τ hτ =
      TauCeti.finalLocallyConvexTopology
        (fun n : ℕ ↦ (SchwartzBruhatSpace.stepIncl (τ := τ) (hτ := hτ) enum n).restrictScalars ℝ) :=
    SchwartzBruhatSpace.directSumTopology_eq_stepTopology henum
  have hKimg : IsCompact (M.moduleHomRange '' K) :=
    hK.image (map_continuous M.moduleHomRange)
  have huc_range : (SchwartzModuleRange.leftAction M.moduleRange).IsUniformlyContinuousOn
      (M.moduleHomRange '' K) :=
    SchwartzModuleRange.leftAction_isUniformlyContinuousOn_compact hKimg
  let T : K → (SchwartzBruhatSpace M τ hτ →ₗ[ℝ] SchwartzBruhatSpace M τ hτ) :=
    fun g ↦ (schwartzBruhatLeftAction M τ hτ g.1).toLinearMap.restrictScalars ℝ
  have hbound : ∀ (q : Seminorm ℝ (SchwartzBruhatSpace M τ hτ)),
      @Continuous (SchwartzBruhatSpace M τ hτ) ℝ
        (TauCeti.finalLocallyConvexTopology
          (fun k : ℕ ↦ (SchwartzBruhatSpace.stepIncl (τ := τ) (hτ := hτ) enum k).restrictScalars ℝ))
        inferInstance q →
      ∀ n : ℕ, ∃ r : Seminorm ℝ (SchwartzBruhatSpace.StepSpace M enum n), Continuous r ∧
        ∀ (σ : K) (y : SchwartzBruhatSpace.StepSpace M enum n),
          q (T σ (SchwartzBruhatSpace.stepIncl (τ := τ) (hτ := hτ) enum n y)) ≤ r y := by
    intro q hq n
    have hq' : Continuous q := by
      change @Continuous (SchwartzBruhatSpace M τ hτ) ℝ
        (SchwartzBruhatSpace.directSumTopology M τ hτ) inferInstance q
      rwa [htop]
    have hmode : ∀ ω : SchwartzBruhatSpace.stepFinset enum n,
        ∃ rω : Seminorm ℝ (SchwartzModuleRange M.moduleRange), Continuous rω ∧
          ∀ (σ : K) (φ : SchwartzModuleRange M.moduleRange),
            q (schwartzBruhatLeftAction M τ hτ σ.1
              (SchwartzBruhatSpace.singleCLM M τ hτ ω.1 φ)) ≤ rω φ := by
      intro ω
      let pω : Seminorm ℝ (SchwartzModuleRange M.moduleRange) :=
        q.comp ((SchwartzBruhatSpace.singleCLM M τ hτ ω.1).toLinearMap.restrictScalars ℝ)
      have hpω_cont : Continuous pω :=
        hq'.comp (SchwartzBruhatSpace.singleCLM M τ hτ ω.1).continuous
      have hcircle : ∀ c : Circle, ∀ φ : SchwartzModuleRange M.moduleRange,
          pω ((c : ℂ) • φ) ≤ pω φ + pω (Complex.I • φ) := fun c φ ↦ by
        have hdecomp : (c : ℂ) • φ = (c : ℂ).re • φ + (c : ℂ).im • (Complex.I • φ) := by
          conv_lhs => rw [← Complex.re_add_im (c : ℂ)]
          rw [add_smul, ← Complex.coe_algebraMap, algebraMap_smul, mul_smul, algebraMap_smul]
        have hre : |(c : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm (c : ℂ)).trans_eq (Circle.norm_coe c)
        have him : |(c : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm (c : ℂ)).trans_eq (Circle.norm_coe c)
        rw [hdecomp]
        calc pω ((c : ℂ).re • φ + (c : ℂ).im • (Complex.I • φ))
            ≤ pω ((c : ℂ).re • φ) + pω ((c : ℂ).im • (Complex.I • φ)) := map_add_le_add pω _ _
          _ = |(c : ℂ).re| * pω φ + |(c : ℂ).im| * pω (Complex.I • φ) := by
              rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * pω φ + 1 * pω (Complex.I • φ) :=
              add_le_add (mul_le_mul_of_nonneg_right hre (apply_nonneg _ _))
                (mul_le_mul_of_nonneg_right him (apply_nonneg _ _))
          _ = pω φ + pω (Complex.I • φ) := by rw [one_mul, one_mul]
      let mulI : SchwartzModuleRange M.moduleRange →ₗ[ℝ] SchwartzModuleRange M.moduleRange :=
        { toFun := fun φ ↦ Complex.I • φ
          map_add' := fun φ₁ φ₂ ↦ smul_add Complex.I φ₁ φ₂
          map_smul' := fun r φ ↦ by
            simp only [RingHom.id_apply]
            rw [← algebraMap_smul ℂ r φ, ← algebraMap_smul ℂ r (Complex.I • φ), smul_comm] }
      let pω' : Seminorm ℝ (SchwartzModuleRange M.moduleRange) := pω + pω.comp mulI
      have hpω'_cont : Continuous pω' :=
        hpω_cont.add (hpω_cont.comp (continuous_const_smul Complex.I))
      obtain ⟨rω, hrω_cont, hrω⟩ :=
        huc_range.exists_continuous_seminorm_bound pω' hpω'_cont
      refine ⟨rω, hrω_cont, fun σ φ ↦ ?_⟩
      rw [schwartzBruhatLeftAction_singleCLM]
      exact (hcircle _ _).trans (hrω (M.moduleHomRange σ.1) ⟨σ.1, σ.2, rfl⟩ φ)
    choose rω hrω_cont hrω using hmode
    let r : Seminorm ℝ (SchwartzBruhatSpace.StepSpace M enum n) :=
      ∑ ω : SchwartzBruhatSpace.stepFinset enum n, (rω ω).comp (LinearMap.proj (R := ℝ) ω)
    have hr_apply : ∀ y : SchwartzBruhatSpace.StepSpace M enum n,
        r y = ∑ ω : SchwartzBruhatSpace.stepFinset enum n, rω ω (y ω) := fun y ↦ by simp [r]
    have hr_cont : Continuous r := by
      have hfun : (r : SchwartzBruhatSpace.StepSpace M enum n → ℝ) =
          fun y ↦ ∑ ω : SchwartzBruhatSpace.stepFinset enum n, rω ω (y ω) := funext hr_apply
      rw [hfun]; exact continuous_finsetSum _ fun ω _ ↦ (hrω_cont ω).comp (continuous_apply ω)
    refine ⟨r, hr_cont, fun σ y ↦ ?_⟩
    have hsum : T σ (SchwartzBruhatSpace.stepIncl (τ := τ) (hτ := hτ) enum n y) =
        ∑ ω : SchwartzBruhatSpace.stepFinset enum n,
          schwartzBruhatLeftAction M τ hτ σ.1
            (SchwartzBruhatSpace.singleCLM M τ hτ ω.1 (y ω)) :=
      map_sum (schwartzBruhatLeftAction M τ hτ σ.1) _ _
    rw [hsum]
    calc q (∑ ω : SchwartzBruhatSpace.stepFinset enum n,
            schwartzBruhatLeftAction M τ hτ σ.1
              (SchwartzBruhatSpace.singleCLM M τ hτ ω.1 (y ω)))
        ≤ ∑ ω : SchwartzBruhatSpace.stepFinset enum n,
            q (schwartzBruhatLeftAction M τ hτ σ.1
              (SchwartzBruhatSpace.singleCLM M τ hτ ω.1 (y ω))) := seminorm_sum_le q _ _
      _ ≤ ∑ ω : SchwartzBruhatSpace.stepFinset enum n, rω ω (y ω) :=
          Finset.sum_le_sum fun ω _ ↦ hrω ω σ (y ω)
      _ = r y := (hr_apply y).symm
  have heq := equicontinuous_finalLocallyConvexTopology
    (SchwartzBruhatSpace.stepIncl (τ := τ) (hτ := hτ) enum)
    (SchwartzBruhatSpace.stepIncl_cover henum) T hbound
  intro U hU
  have hU' : U ∈ @nhds (SchwartzBruhatSpace M τ hτ)
      (TauCeti.finalLocallyConvexTopology (fun k : ℕ ↦
        (SchwartzBruhatSpace.stepIncl (τ := τ) (hτ := hτ) enum k).restrictScalars ℝ)) 0 := by
    rw [← htop]; exact hU
  obtain ⟨V, hV, hVsub⟩ := heq U hU'
  have hV' : V ∈ 𝓝 (0 : SchwartzBruhatSpace M τ hτ) := by
    change V ∈ @nhds (SchwartzBruhatSpace M τ hτ) (SchwartzBruhatSpace.directSumTopology M τ hτ) 0
    rwa [htop]
  exact ⟨V, hV', fun σ hσ x hx ↦ hVsub ⟨σ, hσ⟩ x hx⟩

/-- `schwartzBruhatLeftAction M τ hτ` is uniformly continuous on the compact unit subgroup
`M.unitSubgroup`. -/
theorem schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup
    [SecondCountableTopology G] :
    (schwartzBruhatLeftAction M τ hτ).IsUniformlyContinuousOn (M.unitSubgroup : Set G) :=
  schwartzBruhatLeftAction_isUniformlyContinuousOn_compact M τ hτ M.isCompact_unitSubgroup

end SchwartzBruhatLeftAction

/-! ### Section 4: Character multiplication and `G^1`-isotype isomorphisms -/

section CharacterMulAndIsotypes

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G) (τ : M.moduleRange →ₜ* G)
  (hτ : Function.RightInverse τ M.moduleHomRange)

/-- Shifting Fourier coefficients by `ω₀` as a `ℂ`-linear map on `SchwartzBruhatSpace M τ hτ`. -/
noncomputable def schwartzBruhatMulCharLM (ω₀ : PontryaginDual M.unitSubgroup) :
    SchwartzBruhatSpace M τ hτ →ₗ[ℂ] SchwartzBruhatSpace M τ hτ where
  toFun f := ⟨f.coeff.mapDomain (fun ω ↦ ω₀ * ω)⟩
  map_add' _ _ := SchwartzBruhatSpace.ext_coeff Finsupp.mapDomain_add
  map_smul' c f := SchwartzBruhatSpace.ext_coeff (Finsupp.mapDomain_smul c f.coeff)

private theorem schwartzBruhatMulCharLM_single (ω₀ ω : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    schwartzBruhatMulCharLM M τ hτ ω₀ (SchwartzBruhatSpace.singleCLM M τ hτ ω φ) =
      SchwartzBruhatSpace.singleCLM M τ hτ (ω₀ * ω) φ :=
  SchwartzBruhatSpace.ext_coeff Finsupp.mapDomain_single

private lemma schwartzBruhatMulCharLM_comp (ω₁ ω₂ : PontryaginDual M.unitSubgroup)
    (f : SchwartzBruhatSpace M τ hτ) :
    schwartzBruhatMulCharLM M τ hτ ω₁ (schwartzBruhatMulCharLM M τ hτ ω₂ f) =
      schwartzBruhatMulCharLM M τ hτ (ω₁ * ω₂) f := by
  apply SchwartzBruhatSpace.ext_coeff
  change (f.coeff.mapDomain (fun ω ↦ ω₂ * ω)).mapDomain (fun ω ↦ ω₁ * ω) =
    f.coeff.mapDomain (fun ω ↦ (ω₁ * ω₂) * ω)
  rw [← Finsupp.mapDomain_comp]
  have hfn : ((fun ω ↦ ω₁ * ω) ∘ fun ω ↦ ω₂ * ω) = fun ω ↦ (ω₁ * ω₂) * ω :=
    funext fun ω ↦ (mul_assoc ω₁ ω₂ ω).symm
  rw [hfn]

private lemma schwartzBruhatMulCharLM_one (f : SchwartzBruhatSpace M τ hτ) :
    schwartzBruhatMulCharLM M τ hτ 1 f = f := by
  apply SchwartzBruhatSpace.ext_coeff
  change f.coeff.mapDomain (fun ω ↦ 1 * ω) = f.coeff
  rw [show (fun ω : PontryaginDual M.unitSubgroup ↦ 1 * ω) = id from funext one_mul,
    Finsupp.mapDomain_id]

/-- Continuity of `schwartzBruhatMulCharLM M τ hτ ω₀`. -/
theorem continuous_schwartzBruhatMulCharLM (ω₀ : PontryaginDual M.unitSubgroup) :
    Continuous (schwartzBruhatMulCharLM M τ hτ ω₀) := by
  rw [SchwartzBruhatSpace.continuous_iff_continuous_comp_single]
  intro ω
  have hcomp : (schwartzBruhatMulCharLM M τ hτ ω₀ ∘ SchwartzBruhatSpace.singleCLM M τ hτ ω) =
      SchwartzBruhatSpace.singleCLM M τ hτ (ω₀ * ω) :=
    funext fun φ ↦ schwartzBruhatMulCharLM_single M τ hτ ω₀ ω φ
  rw [hcomp]; exact (SchwartzBruhatSpace.singleCLM M τ hτ (ω₀ * ω)).continuous

/-- Pointwise multiplication by the extended unitary character `M.extendCharRange τ hτ ω₀` as a
continuous `ℂ`-linear automorphism of `SchwartzBruhatSpace M τ hτ`. -/
noncomputable def schwartzBruhatMulChar (ω₀ : PontryaginDual M.unitSubgroup) :
    SchwartzBruhatSpace M τ hτ ≃L[ℂ] SchwartzBruhatSpace M τ hτ where
  toLinearEquiv :=
    { toLinearMap := schwartzBruhatMulCharLM M τ hτ ω₀
      invFun := schwartzBruhatMulCharLM M τ hτ ω₀⁻¹
      left_inv := fun f ↦ by
        change schwartzBruhatMulCharLM M τ hτ ω₀⁻¹ (schwartzBruhatMulCharLM M τ hτ ω₀ f) = f
        rw [schwartzBruhatMulCharLM_comp, inv_mul_cancel, schwartzBruhatMulCharLM_one]
      right_inv := fun f ↦ by
        change schwartzBruhatMulCharLM M τ hτ ω₀ (schwartzBruhatMulCharLM M τ hτ ω₀⁻¹ f) = f
        rw [schwartzBruhatMulCharLM_comp, mul_inv_cancel, schwartzBruhatMulCharLM_one] }
  continuous_toFun := continuous_schwartzBruhatMulCharLM M τ hτ ω₀
  continuous_invFun := continuous_schwartzBruhatMulCharLM M τ hτ ω₀⁻¹

/-- Action of `schwartzBruhatMulChar` on a single Fourier mode `singleCLM M τ hτ ω φ`. -/
@[simp] theorem schwartzBruhatMulChar_singleCLM (ω₀ ω : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    schwartzBruhatMulChar M τ hτ ω₀ (SchwartzBruhatSpace.singleCLM M τ hτ ω φ) =
      SchwartzBruhatSpace.singleCLM M τ hτ (ω₀ * ω) φ :=
  schwartzBruhatMulCharLM_single M τ hτ ω₀ ω φ

/-- Inverse of `schwartzBruhatMulChar ω₀` is `schwartzBruhatMulChar ω₀⁻¹`. -/
@[simp] theorem schwartzBruhatMulChar_symm (ω₀ : PontryaginDual M.unitSubgroup) :
    (schwartzBruhatMulChar M τ hτ ω₀).symm = schwartzBruhatMulChar M τ hτ ω₀⁻¹ := by
  ext f; rfl

/-- Pointwise evaluation formula: `(schwartzBruhatMulChar M τ hτ ω₀ f) x =
(M.extendCharRange τ hτ ω₀ x : ℂ) * f x`. -/
@[simp] theorem schwartzBruhatMulChar_apply [MeasurableSpace G] [BorelSpace G]
    (ω₀ : PontryaginDual M.unitSubgroup) (f : SchwartzBruhatSpace M τ hτ) (x : G) :
    schwartzBruhatMulChar M τ hτ ω₀ f x = (M.extendCharRange τ hτ ω₀ x : ℂ) * f x := by
  have hconv : f = ∑ ω ∈ f.coeff.support, SchwartzBruhatSpace.singleCLM M τ hτ ω (f.coeff ω) :=
    (SchwartzBruhatSpace.sum_singleCLM_coeffCLM f).symm
  conv_lhs => rw [hconv]
  conv_rhs => rw [hconv]
  rw [map_sum]
  have heval : ∀ (s : Finset (PontryaginDual M.unitSubgroup))
      (F : PontryaginDual M.unitSubgroup → SchwartzBruhatSpace M τ hτ),
      (∑ ω ∈ s, F ω) x = ∑ ω ∈ s, F ω x := fun s F ↦ by
    let ev : SchwartzBruhatSpace M τ hτ →+ ℂ :=
      { toFun := fun h ↦ h x, map_zero' := zero_apply x, map_add' := fun h₁ h₂ ↦ add_apply h₁ h₂ x }
    exact map_sum ev F s
  rw [heval, heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [schwartzBruhatMulChar_singleCLM, SchwartzBruhatSpace.singleCLM_apply,
    SchwartzBruhatSpace.singleCLM_apply]
  have hchar : M.extendCharRange τ hτ (ω₀ * ω) x =
      M.extendCharRange τ hτ ω₀ x * M.extendCharRange τ hτ ω x := by
    simp only [ModulatedGroup.extendCharRange_apply, PontryaginDual.mul_apply]
  rw [hchar, Circle.coe_mul, mul_assoc]

/-- Intertwining of character multiplication with left translation:
`L_g (M_χ f) = (χ g)⁻¹ • M_χ (L_g f)`. -/
theorem schwartzBruhatLeftAction_mulChar (ω₀ : PontryaginDual M.unitSubgroup) (g : G)
    (f : SchwartzBruhatSpace M τ hτ) :
    schwartzBruhatLeftAction M τ hτ g (schwartzBruhatMulChar M τ hτ ω₀ f) =
      (((M.extendCharRange τ hτ ω₀ g)⁻¹ : Circle) : ℂ) •
        schwartzBruhatMulChar M τ hτ ω₀ (schwartzBruhatLeftAction M τ hτ g f) := by
  have hconv : f = ∑ ω ∈ f.coeff.support, SchwartzBruhatSpace.singleCLM M τ hτ ω (f.coeff ω) :=
    (SchwartzBruhatSpace.sum_singleCLM_coeffCLM f).symm
  conv_lhs => rw [hconv]
  conv_rhs => rw [hconv]
  rw [map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [schwartzBruhatMulChar_singleCLM, schwartzBruhatLeftAction_singleCLM,
    schwartzBruhatLeftAction_singleCLM, schwartzBruhatMulChar_singleCLM]
  set c₀ : ℂ := (((M.extendCharRange τ hτ ω₀ g)⁻¹ : Circle) : ℂ)
  set c₁ : ℂ := (((M.extendCharRange τ hτ ω g)⁻¹ : Circle) : ℂ)
  set c₀₁ : ℂ := (((M.extendCharRange τ hτ (ω₀ * ω) g)⁻¹ : Circle) : ℂ)
  have hc : c₀₁ = c₀ * c₁ := by
    have hchar : M.extendCharRange τ hτ (ω₀ * ω) g =
        M.extendCharRange τ hτ ω₀ g * M.extendCharRange τ hτ ω g := by
      simp only [ModulatedGroup.extendCharRange_apply, PontryaginDual.mul_apply]
    simp only [c₀₁, c₀, c₁, hchar, mul_inv, Circle.coe_mul]
  let L := SchwartzModuleRange.leftAction M.moduleRange (M.moduleHomRange g)
  let S := SchwartzBruhatSpace.singleCLM M τ hτ (ω₀ * ω)
  change S (L (c₀₁ • f.coeff ω)) = c₀ • S (c₁ • L (f.coeff ω))
  rw [hc, mul_smul, map_smul L c₀, map_smul L c₁, map_smul S c₀]

/-- Every element of the image of `singleCLM M τ hτ ω` belongs to the `ω`-isotype invariants of
`schwartzBruhatLeftAction M τ hτ`. -/
theorem singleCLM_mem_isotypeInvariants (ω : PontryaginDual M.unitSubgroup)
    (φ : SchwartzModuleRange M.moduleRange) :
    SchwartzBruhatSpace.singleCLM M τ hτ ω φ ∈
      isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ω := by
  rw [mem_isotypeInvariants_iff]; intro g₁; rw [schwartzBruhatLeftAction_singleCLM]
  have hmod : M.moduleHomRange g₁ = 1 := Subtype.ext (M.mem_unitSubgroup_iff.mp g₁.2)
  rw [M.extendCharRange_apply_unitSubgroup τ hτ ω g₁, hmod, ContLinAction.act_one,
    ← map_smul, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]

section IsotypeIdentifications

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Explicit formula for the `G^1`-isotype averaging projection on `SchwartzBruhatSpace M τ hτ`:
it projects `f` onto its `ω`-th Fourier mode `singleCLM M τ hτ ω (coeffCLM M τ hτ ω f)`. -/
theorem isotypeAverageOp_schwartzBruhat_apply (ω : PontryaginDual M.unitSubgroup)
    (f : SchwartzBruhatSpace M τ hτ) :
    isotypeAverageOp M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω f =
      SchwartzBruhatSpace.singleCLM M τ hτ ω (SchwartzBruhatSpace.coeffCLM M τ hτ ω f) := by
  classical
  let P := isotypeAverageOp M (schwartzBruhatLeftAction M τ hτ)
    (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
    (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω
  have hconv : f = ∑ ω' ∈ f.coeff.support, SchwartzBruhatSpace.singleCLM M τ hτ ω' (f.coeff ω') :=
    (SchwartzBruhatSpace.sum_singleCLM_coeffCLM f).symm
  conv_lhs => rw [hconv]
  rw [map_sum]
  have hmode : ∀ ω' : PontryaginDual M.unitSubgroup, ∀ φ : SchwartzModuleRange M.moduleRange,
      P (SchwartzBruhatSpace.singleCLM M τ hτ ω' φ) =
        if ω' = ω then SchwartzBruhatSpace.singleCLM M τ hτ ω φ else 0 := fun ω' φ ↦ by
    split_ifs with h
    · subst h
      exact isotypeAverageOp_of_mem_invariants M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω'
        (singleCLM_mem_isotypeInvariants M τ hτ ω' φ)
    · have hne : ∃ g₁ : M.unitSubgroup, ω g₁ ≠ ω' g₁ := by
        by_contra hall; push Not at hall; exact h (PontryaginDual.ext fun g₁ ↦ (hall g₁).symm)
      obtain ⟨g₁, hg₁⟩ := hne
      have hact := isotypeAverageOp_apply_act M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω g₁
        (SchwartzBruhatSpace.singleCLM M τ hτ ω' φ)
      have hmod : M.moduleHomRange g₁ = 1 := Subtype.ext (M.mem_unitSubgroup_iff.mp g₁.2)
      rw [schwartzBruhatLeftAction_singleCLM, M.extendCharRange_apply_unitSubgroup τ hτ ω' g₁,
        hmod, ContLinAction.act_one, ← map_smul, smul_smul, ← Circle.coe_mul] at hact
      set c : ℂ := ((ω g₁ * (ω' g₁)⁻¹ : Circle) : ℂ)
      have hc_ne : c ≠ 1 := fun hc1 ↦ hg₁ (mul_inv_eq_one.mp (Subtype.ext hc1))
      have hact' : c • P (SchwartzBruhatSpace.singleCLM M τ hτ ω' φ) =
          P (SchwartzBruhatSpace.singleCLM M τ hτ ω' φ) := by
        simpa only [map_smul] using hact
      have hsub : (c - 1) • P (SchwartzBruhatSpace.singleCLM M τ hτ ω' φ) = 0 := by
        rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hact'
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc_ne)
  rw [Finset.sum_congr rfl fun ω' _ ↦ hmode ω' (f.coeff ω')]
  by_cases hmem : ω ∈ f.coeff.support
  · rw [Finset.sum_eq_single ω]
    · simp
    · intro ω' _ hne; simp [hne]
    · intro habs; exact absurd hmem habs
  · rw [SchwartzBruhatSpace.coeffCLM_apply, Finsupp.notMem_support_iff.mp hmem, map_zero]
    exact Finset.sum_eq_zero fun ω' hω' ↦ by simp [show ω' ≠ ω from fun heq ↦ hmem (heq ▸ hω')]

/-- The range of `singleCLM M τ hτ ω` equals the `ω`-isotype invariant submodule of
`SchwartzBruhatSpace M τ hτ`. -/
theorem range_singleCLM_eq_isotypeInvariants (ω : PontryaginDual M.unitSubgroup) :
    (SchwartzBruhatSpace.singleCLM M τ hτ ω).toLinearMap.range =
      isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ω := by
  refine le_antisymm ?_ fun f hf ↦ ⟨SchwartzBruhatSpace.coeffCLM M τ hτ ω f, ?_⟩
  · rintro _ ⟨φ, rfl⟩; exact singleCLM_mem_isotypeInvariants M τ hτ ω φ
  · change SchwartzBruhatSpace.singleCLM M τ hτ ω (SchwartzBruhatSpace.coeffCLM M τ hτ ω f) = f
    rw [← isotypeAverageOp_schwartzBruhat_apply M τ hτ ω f]
    exact isotypeAverageOp_of_mem_invariants M (schwartzBruhatLeftAction M τ hτ)
      (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
      (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω hf

/-- Character multiplication `schwartzBruhatMulChar M τ hτ ω` maps the trivial-isotype
invariants (`S(Γ)`) onto the `ω`-isotype invariants. -/
theorem map_isotypeInvariants_one_mulChar (ω : PontryaginDual M.unitSubgroup) :
    (isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) 1).map
        (schwartzBruhatMulChar M τ hτ ω).toLinearMap =
      isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ω := by
  rw [← range_singleCLM_eq_isotypeInvariants M τ hτ 1,
    ← range_singleCLM_eq_isotypeInvariants M τ hτ ω]
  ext f
  simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩; refine ⟨φ, ?_⟩
    change SchwartzBruhatSpace.singleCLM M τ hτ ω φ =
      schwartzBruhatMulChar M τ hτ ω (SchwartzBruhatSpace.singleCLM M τ hτ 1 φ)
    rw [schwartzBruhatMulChar_singleCLM, mul_one]
  · rintro ⟨φ, rfl⟩; refine ⟨SchwartzBruhatSpace.singleCLM M τ hτ 1 φ, ⟨φ, rfl⟩, ?_⟩
    change schwartzBruhatMulChar M τ hτ ω (SchwartzBruhatSpace.singleCLM M τ hτ 1 φ) =
      SchwartzBruhatSpace.singleCLM M τ hτ ω φ
    rw [schwartzBruhatMulChar_singleCLM, mul_one]

/-- Canonical `ℂ`-linear topological isomorphism from `SchwartzModuleRange M.moduleRange` onto
`isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ω`. -/
noncomputable def schwartzModuleRangeEquivInvariants (ω : PontryaginDual M.unitSubgroup) :
    SchwartzModuleRange M.moduleRange ≃L[ℂ]
      isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ω where
  toLinearEquiv :=
    { toFun := fun φ ↦ ⟨SchwartzBruhatSpace.singleCLM M τ hτ ω φ,
        singleCLM_mem_isotypeInvariants M τ hτ ω φ⟩
      invFun := fun f ↦ SchwartzBruhatSpace.coeffCLM M τ hτ ω f.1
      left_inv := fun φ ↦ by
        change SchwartzBruhatSpace.coeffCLM M τ hτ ω (SchwartzBruhatSpace.singleCLM M τ hτ ω φ) = φ
        rw [SchwartzBruhatSpace.coeffCLM_singleCLM]; simp
      right_inv := fun f ↦ Subtype.ext <| by
        change SchwartzBruhatSpace.singleCLM M τ hτ ω
          (SchwartzBruhatSpace.coeffCLM M τ hτ ω f.1) = f.1
        rw [← isotypeAverageOp_schwartzBruhat_apply M τ hτ ω f.1]
        exact isotypeAverageOp_of_mem_invariants M (schwartzBruhatLeftAction M τ hτ)
          (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
          (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω f.2
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (map_add _ φ₁ φ₂)
      map_smul' := fun c φ ↦ Subtype.ext (map_smul _ c φ) }
  continuous_toFun := (SchwartzBruhatSpace.singleCLM M τ hτ ω).continuous.subtype_mk _
  continuous_invFun :=
    (SchwartzBruhatSpace.coeffCLM M τ hτ ω).continuous.comp continuous_subtype_val

/-- Underlying value of `schwartzModuleRangeEquivInvariants`. -/
@[simp] theorem coe_schwartzModuleRangeEquivInvariants_apply
    (ω : PontryaginDual M.unitSubgroup) (φ : SchwartzModuleRange M.moduleRange) :
    (schwartzModuleRangeEquivInvariants M τ hτ ω φ : SchwartzBruhatSpace M τ hτ) =
      SchwartzBruhatSpace.singleCLM M τ hτ ω φ := rfl

/-- Evaluation of `(schwartzModuleRangeEquivInvariants M τ hτ ω).symm`. -/
@[simp] theorem schwartzModuleRangeEquivInvariants_symm_apply
    (ω : PontryaginDual M.unitSubgroup)
    (f : isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) ω) :
    (schwartzModuleRangeEquivInvariants M τ hτ ω).symm f =
      SchwartzBruhatSpace.coeffCLM M τ hτ ω f.1 := rfl

/-- Canonical `ℂ`-linear topological isomorphism
`SchwartzModuleRange M.moduleRange ≃L[ℂ] isotypeCoinvariants ... ω` (Lemma D.2.2.2). -/
noncomputable def schwartzModuleRangeEquivCoinvariants (ω : PontryaginDual M.unitSubgroup) :
    SchwartzModuleRange M.moduleRange ≃L[ℂ]
      isotypeCoinvariants M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω :=
  (schwartzModuleRangeEquivInvariants M τ hτ ω).trans
    (isotypeAverageEquiv M (schwartzBruhatLeftAction M τ hτ)
      (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
      (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω).symm

/-- Explicit quotient formula for `schwartzModuleRangeEquivCoinvariants`. -/
@[simp] theorem schwartzModuleRangeEquivCoinvariants_apply
    (ω : PontryaginDual M.unitSubgroup) (φ : SchwartzModuleRange M.moduleRange) :
    schwartzModuleRangeEquivCoinvariants M τ hτ ω φ =
      Submodule.Quotient.mk (SchwartzBruhatSpace.singleCLM M τ hτ ω φ) := by
  change (isotypeAverageEquiv _ _ _ _ ω).symm (schwartzModuleRangeEquivInvariants M τ hτ ω φ) = _
  rw [isotypeAverageEquiv_symm_apply]; rfl

/-- Character-multiplication presentation of `schwartzModuleRangeEquivCoinvariants`:
`φ ↦ Submodule.Quotient.mk (M_χ (singleCLM 1 φ))`. -/
theorem schwartzModuleRangeEquivCoinvariants_apply_mulChar
    (ω : PontryaginDual M.unitSubgroup) (φ : SchwartzModuleRange M.moduleRange) :
    schwartzModuleRangeEquivCoinvariants M τ hτ ω φ =
      Submodule.Quotient.mk (schwartzBruhatMulChar M τ hτ ω
        (SchwartzBruhatSpace.singleCLM M τ hτ 1 φ)) := by
  rw [schwartzModuleRangeEquivCoinvariants_apply, schwartzBruhatMulChar_singleCLM, mul_one]

/-- Evaluation of `(schwartzModuleRangeEquivCoinvariants M τ hτ ω).symm` on a quotient class. -/
@[simp] theorem schwartzModuleRangeEquivCoinvariants_symm_mk
    (ω : PontryaginDual M.unitSubgroup) (f : SchwartzBruhatSpace M τ hτ) :
    (schwartzModuleRangeEquivCoinvariants M τ hτ ω).symm (Submodule.Quotient.mk f) =
      SchwartzBruhatSpace.coeffCLM M τ hτ ω f := by
  change SchwartzBruhatSpace.coeffCLM M τ hτ ω
      (isotypeAverageEquiv _ _ _ _ ω (Submodule.Quotient.mk f)).1 = _
  rw [isotypeAverageEquiv_mk, isotypeAverageOp_schwartzBruhat_apply,
    SchwartzBruhatSpace.coeffCLM_singleCLM]; simp

/-- Restricting the quotient projection `S(G) → S(G)(ω)` to the submodule
`M_χ(S(Γ)) = (isotypeInvariants ... 1).map (schwartzBruhatMulChar ω)` is a topological
`ℂ`-linear isomorphism onto `isotypeCoinvariants ... ω`. -/
noncomputable def mulCharRangeSubmoduleEquivCoinvariants (ω : PontryaginDual M.unitSubgroup) :
    ((isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) 1).map
        (schwartzBruhatMulChar M τ hτ ω).toLinearMap) ≃L[ℂ]
      isotypeCoinvariants M (schwartzBruhatLeftAction M τ hτ)
        (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω :=
  (ContinuousLinearEquiv.ofEq _ _ (map_isotypeInvariants_one_mulChar M τ hτ ω)).trans
    (isotypeAverageEquiv M (schwartzBruhatLeftAction M τ hτ)
      (schwartzBruhatLeftAction_isStronglyContinuous M τ hτ)
      (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M τ hτ) ω).symm

/-- `mulCharRangeSubmoduleEquivCoinvariants` is the restriction of the quotient map
`Submodule.Quotient.mk`. -/
@[simp] theorem mulCharRangeSubmoduleEquivCoinvariants_apply
    (ω : PontryaginDual M.unitSubgroup)
    (f : (isotypeInvariants M (schwartzBruhatLeftAction M τ hτ) 1).map
      (schwartzBruhatMulChar M τ hτ ω).toLinearMap) :
    mulCharRangeSubmoduleEquivCoinvariants M τ hτ ω f = Submodule.Quotient.mk f.1 := by
  change (isotypeAverageEquiv _ _ _ _ ω).symm
      (ContinuousLinearEquiv.ofEq _ _ (map_isotypeInvariants_one_mulChar M τ hτ ω) f) = _
  rw [isotypeAverageEquiv_symm_apply]; rfl

end IsotypeIdentifications

end CharacterMulAndIsotypes

/-! ### Section 5: Specialization to `ℝ_{>0}`-modulated groups and concrete witness -/

section RPosSpecialization

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : ModulatedGroup G) (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ M.moduleHom)

/-- Restrict a continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G` of `M.moduleHom` to a continuous
homomorphic section `M.moduleRange →ₜ* G` of `M.moduleHomRange`. -/
def sectionRangeOfSection : M.moduleRange →ₜ* G :=
  τ.comp ⟨M.moduleRange.subtype, continuous_subtype_val⟩

/-- Evaluation formula for `sectionRangeOfSection`. -/
@[simp] theorem sectionRangeOfSection_apply (γ : M.moduleRange) :
    sectionRangeOfSection M τ γ = τ γ.1 := rfl

include hτ in
/-- `sectionRangeOfSection M τ` is right inverse to `M.moduleHomRange`. -/
theorem sectionRangeOfSection_rightInverse :
    Function.RightInverse (sectionRangeOfSection M τ) M.moduleHomRange := fun γ ↦
  Subtype.ext (hτ γ.1)

include hτ in
/-- For an `ℝ_{>0}`-modulated group with section `τ : ℝ≥0ˣ →ₜ* G`, `M.moduleRange = ⊤`. -/
theorem moduleRange_eq_top_of_section : M.moduleRange = ⊤ :=
  eq_top_iff.mpr fun t _ ↦ ⟨τ t, hτ t⟩

section RPosEquivs

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Canonical `ℂ`-linear topological isomorphism `SchwartzPosReal ≃L[ℂ] isotypeInvariants ... ω`
for an `ℝ_{>0}`-modulated group with section `τ : ℝ≥0ˣ →ₜ* G`. -/
noncomputable def schwartzPosRealEquivInvariants (ω : PontryaginDual M.unitSubgroup) :
    SchwartzPosReal ≃L[ℂ]
      isotypeInvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ)) ω :=
  (SchwartzModuleRange.equivPosReal (moduleRange_eq_top_of_section M τ hτ)).symm.trans
    (schwartzModuleRangeEquivInvariants M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)

/-- Canonical `ℂ`-linear topological isomorphism `SchwartzPosReal ≃L[ℂ] isotypeCoinvariants ... ω`
for an `ℝ_{>0}`-modulated group with section `τ : ℝ≥0ˣ →ₜ* G` (Corollary D.2.2.3(1)). -/
noncomputable def schwartzPosRealEquivCoinvariants (ω : PontryaginDual M.unitSubgroup) :
    SchwartzPosReal ≃L[ℂ]
      isotypeCoinvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
          (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω :=
  (SchwartzModuleRange.equivPosReal (moduleRange_eq_top_of_section M τ hτ)).symm.trans
    (schwartzModuleRangeEquivCoinvariants M (sectionRangeOfSection M τ)
      (sectionRangeOfSection_rightInverse M τ hτ) ω)

/-- Canonical `ℂ`-linear topological isomorphism `𝓢(ℝ, ℂ) ≃L[ℂ] isotypeCoinvariants ... ω`
identifying the classical Schwartz space `𝓢(ℝ, ℂ)` with each `G^1`-isotype coinvariant space
(Corollary D.2.2.3(1)). -/
noncomputable def schwartzMapEquivCoinvariants (ω : PontryaginDual M.unitSubgroup) :
    𝓢(ℝ, ℂ) ≃L[ℂ]
      isotypeCoinvariants M
        (schwartzBruhatLeftAction M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isStronglyContinuous M (sectionRangeOfSection M τ)
          (sectionRangeOfSection_rightInverse M τ hτ))
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup M
          (sectionRangeOfSection M τ) (sectionRangeOfSection_rightInverse M τ hτ)) ω :=
  schwartzPosRealEquiv.symm.trans (schwartzPosRealEquivCoinvariants M τ hτ ω)

end RPosEquivs

end RPosSpecialization

section ConcreteWitness

/-- `Circle` is second countable as a subspace of `ℂ`. -/
instance instSecondCountableTopologyCircle : SecondCountableTopology Circle :=
  TopologicalSpace.Subtype.secondCountableTopology (Metric.sphere (0 : ℂ) 1)

/-- Concrete non-vacuity witness on `Circle × ℝ≥0ˣ`: for every unitary character `ω` of the unit
subgroup `(ModulatedGroup.ofProdCompact Circle).unitSubgroup`, the `ω`-isotype coinvariants of the
genuine Schwartz–Bruhat space of `Circle × ℝ≥0ˣ` are canonically topologically isomorphic to
`SchwartzPosReal`. -/
noncomputable def circleProdPosRealIsotypeWitness
    (ω : PontryaginDual (ModulatedGroup.ofProdCompact Circle).unitSubgroup) :
    SchwartzPosReal ≃L[ℂ]
      isotypeCoinvariants (ModulatedGroup.ofProdCompact Circle)
        (schwartzBruhatLeftAction (ModulatedGroup.ofProdCompact Circle)
          (sectionRangeOfSection (ModulatedGroup.ofProdCompact Circle)
            (ModulatedGroup.ofProdCompactSection Circle))
          (sectionRangeOfSection_rightInverse (ModulatedGroup.ofProdCompact Circle)
            (ModulatedGroup.ofProdCompactSection Circle)
            (ModulatedGroup.ofProdCompactSection_rightInverse Circle)))
        (schwartzBruhatLeftAction_isStronglyContinuous _ _ _)
        (schwartzBruhatLeftAction_isUniformlyContinuousOn_unitSubgroup _ _ _) ω :=
  schwartzPosRealEquivCoinvariants (ModulatedGroup.ofProdCompact Circle)
    (ModulatedGroup.ofProdCompactSection Circle)
    (ModulatedGroup.ofProdCompactSection_rightInverse Circle) ω

end ConcreteWitness

end SchwartzBruhat
