module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.DualGradeNonvanishing
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.FiniteLength
public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Multiplicity
public import TauCeti.RingTheory.GlobalDimension

import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Roos–Bernstein Grade Theorem, Holonomic Purity, and Exact Weyl Global Dimension

This module combines `DualGradeNonvanishing`, `RoosDualComplex`, and `RegularGradeBounds` with
Bernstein's polynomial growth inequality to establish under standard Lean axioms:

- Homological grade and the Roos–Bernstein grade equality `weylGrade K σ M + d(M) = 2 * |σ|`
  (`PaperLib.WeylAlgebra.grade_add_supportDim_eq`,
  `PaperLib.WeylAlgebra.weylGrade_add_supportDim_eq`);
- Bernstein's dimension lower bound `Fintype.card σ ≤ supportDim (gr(Γ))` for any good
  Bernstein filtration on a nontrivial module
  (`PaperLib.WeylAlgebra.card_le_supportDim_of_isGoodModuleFiltration`), the grade inequality
  (`PaperLib.WeylAlgebra.roos_bernstein_grade_inequality`), and vanishing of `WeylExt K σ M j`
  above `Fintype.card σ` (`PaperLib.WeylAlgebra.subsingleton_weylExt_of_gt_card`);
- Holonomic support dimension characterization
  (`PaperLib.WeylAlgebra.supportDim_le_card_of_isHolonomic`,
  `PaperLib.WeylAlgebra.isHolonomic_of_supportDim_le`) and holonomic purity
  (`PaperLib.WeylAlgebra.subsingleton_weylExt_of_isHolonomic_of_ne_proved`);
- Exact projective dimension and global dimension of the Weyl algebra in characteristic zero:
  `globalDimension (WeylAlgebra K σ) = Fintype.card σ` and
  `globalDimension (WeylAlgebra K σ)ᵐᵒᵖ = Fintype.card σ`
  (`PaperLib.WeylAlgebra.globalDimension_eq_card`,
  `PaperLib.WeylAlgebra.globalDimension_mulOpposite_eq_card`).
-/

public section

open WeylAlgebra CategoryTheory Algebra.Filtration
open scoped DirectSum Pointwise Polynomial

namespace PaperLib.WeylAlgebra

/-! ### 1. Homological Grade and the Roos–Bernstein Grade Equality -/

section GradeAndEquality

universe u
variable (K σ M : Type u) [Field K]
  [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] [AddCommGroup M] [Module (WeylAlgebra K σ) M]

/-- The homological *grade* `j(M) := inf { j : ℕ | WeylExt K σ M j ≠ 0 }` of a left
`WeylAlgebra K σ`-module `M`. -/
@[expose] noncomputable def weylGrade : ℕ :=
  sInf { j : ℕ | Nontrivial (WeylExt K σ M j) }

/-- Definitional expansion of `WeylAlgebra.weylGrade`. -/
theorem weylGrade_def :
    weylGrade K σ M = sInf { j : ℕ | Nontrivial (WeylExt K σ M j) } := rfl

variable {K σ M}

/-- Every `WeylExt K σ M j` below `weylGrade K σ M` vanishes (`Subsingleton`). -/
theorem subsingleton_weylExt_of_lt_grade {j : ℕ} (hj : j < weylGrade K σ M) :
    Subsingleton (WeylExt K σ M j) := by
  by_contra hnt; rw [not_subsingleton_iff_nontrivial] at hnt
  exact (Nat.sInf_le hnt).not_gt hj

/-- Every `Abelian.Ext M D j` below `weylGrade K σ M` vanishes (`Subsingleton`). -/
theorem subsingleton_ext_of_lt_grade {j : ℕ} (hj : j < weylGrade K σ M) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of (WeylAlgebra K σ) M)
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) j) :=
  (WeylExt.toExtAddEquiv K σ M j).symm.toEquiv.subsingleton_congr.mpr
    (subsingleton_weylExt_of_lt_grade hj)

/-- Graded vanishing: if `j + supportDim (gr(Γ)) < 2 * Fintype.card σ`, then `WeylExt K σ M j`
vanishes (`Subsingleton`). -/
theorem subsingleton_weylExt_of_add_supportDim_lt [CharZero K] [Fintype σ] [Module K M]
    [IsScalarTower K (WeylAlgebra K σ) M] (Γ : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) (j : ℕ)
    (hlt : (j : WithBot ℕ∞) + Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
      (AssociatedGradedModule Γ) < ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞)) :
    Subsingleton (WeylExt K σ M j) := by
  by_cases hj : j ≤ 2 * Fintype.card σ + 1
  · let P := AssociatedGraded (bernsteinFiltration K σ)
    have _ : IsDomain P := isDomain_associatedGradedBernstein K σ
    have _ : Algebra.FiniteType K P := finiteType_associatedGradedBernstein K σ
    have _ : IsRegularRing P := isRegularRing_associatedGradedBernstein K σ
    have _ : Module.Finite P (AssociatedGradedModule Γ) :=
      ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) Γ).mp hΓ).2
    let init : FilteredFreeResolution K σ := ⟨M, Γ, hΓ⟩
    have hsub := subsingleton_dualCohom_of_subsingleton_ext_graded init hj
      (ext_subsingleton_of_add_supportDim_lt_reg K P (ringKrullDim_associatedGradedBernstein K σ)
        (AssociatedGradedModule Γ) j hlt)
    exact (dualCohomEquivWeylExt init j).symm.toEquiv.subsingleton_congr.mpr hsub
  · have _ : Module.Finite (WeylAlgebra K σ) M := moduleFinite_of_isGoodModuleFiltration hΓ
    have _ := module_hasProjectiveDimensionLE_two_mul_card K σ (ModuleCat.of (WeylAlgebra K σ) M)
    have _ : HasProjectiveDimensionLT (ModuleCat.of (WeylAlgebra K σ) M)
        (2 * Fintype.card σ + 1) := inferInstance
    exact WeylExt.valEquiv.subsingleton_congr.mpr (subsingleton_iff_forall_eq 0 |>.mpr fun x ↦
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT x (2 * Fintype.card σ + 1) (by omega))

/-- **Roos–Bernstein grade equality** (natural-number form): for any nontrivial finitely
generated module `M` with good Bernstein filtration `Γ`, there exists `d ≤ 2 * Fintype.card σ`
with `supportDim (gr(Γ)) = d` and `weylGrade K σ M + d = 2 * Fintype.card σ`. -/
theorem grade_add_supportDim_eq [CharZero K] [Fintype σ] [Module K M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M] (Γ : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    ∃ d : ℕ, d ≤ 2 * Fintype.card σ ∧
      Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule Γ) = (d : WithBot ℕ∞) ∧
      weylGrade K σ M + d = 2 * Fintype.card σ := by
  let init : FilteredFreeResolution K σ := ⟨M, Γ, hΓ⟩
  obtain ⟨d, hd, hdim, hnt_cohom⟩ := nontrivial_dualCohom_of_supportDim init
  have hnt : Nontrivial (WeylExt K σ M (2 * Fintype.card σ - d)) :=
    ⟨let ⟨a, b, h⟩ := hnt_cohom
     ⟨_, _, (dualCohomEquivWeylExt init (2 * Fintype.card σ - d)).injective.ne h⟩⟩
  have hgrade : weylGrade K σ M = 2 * Fintype.card σ - d := by
    refine le_antisymm (Nat.sInf_le hnt) (le_csInf ⟨_, hnt⟩ fun k hk ↦ ?_)
    by_contra hlt; push Not at hlt
    exact (not_subsingleton_iff_nontrivial.mpr hk)
      (subsingleton_weylExt_of_add_supportDim_lt Γ hΓ k
        (by rw [hdim]; exact_mod_cast (by omega : k + d < 2 * Fintype.card σ)))
  exact ⟨d, hd, hdim, by omega⟩

/-- **Roos–Bernstein grade equality** (`WithBot ℕ∞` form):
`weylGrade K σ M + supportDim (gr(Γ)) = 2 * Fintype.card σ`. -/
theorem weylGrade_add_supportDim_eq [CharZero K] [Fintype σ] [Module K M]
    [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M] (Γ : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    (weylGrade K σ M : WithBot ℕ∞) +
      Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule Γ) = ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  obtain ⟨d, _, hdim, hsum⟩ := grade_add_supportDim_eq Γ hΓ
  rw [hdim]; exact_mod_cast hsum

end GradeAndEquality

/-! ### 2. Bernstein Growth Bound, Grade Inequality, and Ext Vanishing Above `|σ|` -/

section BernsteinDimensionBound

universe u
variable {K σ : Type u} [Field K]

private theorem isBernsteinFiltration_of_isModuleFiltration {N : Type*} [AddCommGroup N]
    [Module K N] [Module (WeylAlgebra K σ) N] (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)] :
    IsBernsteinFiltration K σ Γ :=
  (isBernsteinFiltration_iff K σ Γ).mpr
    ⟨moduleMono Γ, fun _ _ _ ha _ hx ↦ SetLike.GradedSMul.smul_mem ha hx⟩

private theorem directSum_sum_apply_local {G : ℕ → Type*} [∀ k, AddCommGroup (G k)]
    {ι : Type*} (s : Finset ι) (f : ι → ⨁ k, G k) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

private theorem associatedGradedBernsteinEquiv_homogeneousComponent [CharZero K]
    (f : MvPolynomial (σ ⊕ σ) K) (p : ℕ) :
    associatedGradedBernsteinEquiv K σ (MvPolynomial.homogeneousComponent p f) =
      DirectSum.of (GradedPiece (bernsteinFiltration K σ)) p
        ((associatedGradedBernsteinEquiv K σ f) p) := by
  let e := associatedGradedBernsteinEquiv K σ
  have hmem : ∀ q, e (MvPolynomial.homogeneousComponent q f) ∈ LinearMap.range
      (DirectSum.lof K ℕ (GradedPiece (bernsteinFiltration K σ)) q) := fun q ↦ by
    rw [← map_homogeneousSubmodule_associatedGradedBernsteinEquiv K σ q]
    exact ⟨MvPolynomial.homogeneousComponent q f, MvPolynomial.homogeneousComponent_mem q f, rfl⟩
  have hvan : ∀ q r, q ≠ r → (e (MvPolynomial.homogeneousComponent q f)) r = 0 := fun q r hqr ↦ by
    obtain ⟨u, hu⟩ := hmem q
    rw [← hu, DirectSum.lof_eq_of K]
    exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqr)
  have hf_eq : (e f) p = (e (MvPolynomial.homogeneousComponent p f)) p := by
    let N := max f.totalDegree p
    have hpN : p ≤ N := le_max_right _ _
    have hsum : (∑ q ∈ Finset.range (N + 1), MvPolynomial.homogeneousComponent q f) = f := by
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := f)]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))
        fun q _ hnq ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hnq
      exact MvPolynomial.homogeneousComponent_eq_zero _ _ hnq
    conv_lhs => rw [← hsum, map_sum]
    rw [directSum_sum_apply_local, Finset.sum_eq_single p
      (fun q _ hqp ↦ hvan q p hqp) (fun hnp ↦ absurd (Finset.mem_range.mpr (by omega)) hnp)]
  ext r; by_cases hrp : r = p
  · subst hrp; rw [DirectSum.of_eq_same, hf_eq]
  · exact (hvan p r (Ne.symm hrp)).trans (DirectSum.of_eq_of_ne _ _ _ hrp).symm

private theorem smul_moduleSymbol_apply_lt_local {N : Type*} [AddCommGroup N] [Module K N]
    [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
    (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (s : AssociatedGraded (bernsteinFiltration K σ)) {k n : ℕ} (hlt : n < k) (m : Γ k) :
    (s • moduleSymbol Γ k m) n = 0 := by
  induction s using DirectSum.induction_on with
  | zero => simp
  | add u v ih₁ ih₂ => rw [add_smul, DirectSum.add_apply, ih₁, ih₂, add_zero]
  | of j u =>
    obtain ⟨b, rfl⟩ := principalSymbol_surjective (bernsteinFiltration K σ) j u
    rw [← DirectSum.lof_eq_of K, lof_principalSymbol, symbol_smul_moduleSymbol, moduleSymbol_def,
      LinearMap.comp_apply, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- Every filtration step `Γ m` of a good Bernstein filtration is finite-dimensional over `K`. -/
theorem moduleFinite_step_of_isGoodModuleFiltration [CharZero K] [Finite σ] {N : Type*}
    [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
    (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) (m : ℕ) :
    Module.Finite K (Γ m) := by
  let _ := Fintype.ofFinite σ
  have _ : IsExhaustiveModule Γ := ((isGoodModuleFiltration_iff _ _).mp hΓ).1
  obtain ⟨r, k, v, hgen⟩ :=
    (isGoodModuleFiltration_iff_exists_generators (bernsteinFiltration K σ) Γ).mp hΓ
  rw [hgen m]
  refine Module.Finite.iff_fg.mpr (Submodule.fg_iSup _ fun i ↦ ?_)
  by_cases hki : k i ≤ m
  · rw [iSup_pos hki]; exact Module.Finite.iff_fg.mp (Module.Finite.map _ _)
  · rw [iSup_neg hki]; exact Submodule.fg_bot

/-- Telescoping dimension identity `finrank K (Γ N) = ∑ m ∈ range (N + 1), finrank K (gr_m Γ)`. -/
theorem finrank_eq_sum_gradedModulePiece {N : Type*} [AddCommGroup N] [Module K N]
    (Γ : ℕ → Submodule K N) (hmono : Monotone Γ) [∀ m : ℕ, Module.Finite K (Γ m)] (n : ℕ) :
    Module.finrank K (Γ n) =
      ∑ m ∈ Finset.range (n + 1), Module.finrank K (GradedModulePiece Γ m) := by
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    have hbot : (modulePrev Γ 0).comap (Γ 0).subtype = ⊥ := by
      rw [modulePrev_zero, Submodule.comap_bot, Submodule.ker_subtype]
    exact (Submodule.quotEquivOfEqBot _ hbot).finrank_eq.symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle : Γ n ≤ Γ (n + 1) := hmono (Nat.le_succ n)
    have hprev : modulePrev Γ (n + 1) = Γ n := modulePrev_succ Γ n
    let eSub : ((modulePrev Γ (n + 1)).comap (Γ (n + 1)).subtype) ≃ₗ[K] Γ n :=
      { toFun := fun x ↦ ⟨x.1.1, hprev ▸ x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, hprev.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsum := Submodule.finrank_quotient_add_finrank
      ((modulePrev Γ (n + 1)).comap (Γ (n + 1)).subtype)
    change Module.finrank K (GradedModulePiece Γ (n + 1)) +
      Module.finrank K ↥((modulePrev Γ (n + 1)).comap (Γ (n + 1)).subtype) =
      Module.finrank K (Γ (n + 1)) at hsum
    rw [eSub.finrank_eq] at hsum; omega

/-- **Polynomial growth bound from graded support Krull dimension**: for any good Bernstein
filtration `Γ` on a `WeylAlgebra K σ`-module `N` with `supportDim (gr(Γ)) ≤ d`, there exists `C`
such that `finrank K (Γ m) ≤ C * (m + 1) ^ d` for every `m : ℕ`. -/
theorem exists_finrank_bound_of_supportDim_le [CharZero K] [Finite σ] {N : Type*} [AddCommGroup N]
    [Module K N] [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
    (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) {d : ℕ}
    (hdim : Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
      (AssociatedGradedModule Γ) ≤ (d : WithBot ℕ∞)) :
    ∃ C : ℕ, ∀ m : ℕ, Module.finrank K (Γ m) ≤ C * (m + 1) ^ d := by
  classical
  let _ := Fintype.ofFinite σ
  have _ : ∀ m : ℕ, Module.Finite K (Γ m) := moduleFinite_step_of_isGoodModuleFiltration Γ hΓ
  let P := AssociatedGraded (bernsteinFiltration K σ)
  let e := associatedGradedBernsteinEquiv K σ
  by_cases hsub : Subsingleton (AssociatedGradedModule Γ)
  · refine ⟨0, fun m ↦ ?_⟩
    rw [finrank_eq_sum_gradedModulePiece Γ (moduleMono Γ) m, Finset.sum_eq_zero fun t _ ↦ by
      have hpiece : Subsingleton (GradedModulePiece Γ t) :=
        ⟨fun a b ↦ by
          have := @Subsingleton.elim _ hsub (DirectSum.of (GradedModulePiece Γ) t a)
            (DirectSum.of (GradedModulePiece Γ) t b)
          simpa only [DirectSum.of_eq_same] using congrArg (· t) this⟩
      exact Module.finrank_zero_of_subsingleton, Nat.zero_mul]
  have _ : Nontrivial (AssociatedGradedModule Γ) := not_subsingleton_iff_nontrivial.mp hsub
  have _ : Module.Finite P (AssociatedGradedModule Γ) :=
    ((isGoodModuleFiltration_iff _ _).mp hΓ).2
  obtain ⟨r, k, v, hspan⟩ :=
    exists_homogeneous_generators_of_finite (bernsteinFiltration K σ) Γ
  let vSym : Fin r → AssociatedGradedModule Γ := fun i ↦ moduleSymbol Γ (k i) (v i)
  let J : Fin r → Ideal P := fun i ↦ Module.annihilator P (Submodule.span P {vSym i})
  let I : Fin r → Ideal (MvPolynomial (σ ⊕ σ) K) := fun i ↦ (J i).comap e.toRingHom
  have hI_hom : ∀ (i : Fin r) (f : MvPolynomial (σ ⊕ σ) K), f ∈ I i →
      ∀ p : ℕ, MvPolynomial.homogeneousComponent p f ∈ I i := fun i f hf p ↦ by
    change e (MvPolynomial.homogeneousComponent p f) ∈ J i
    rw [Module.mem_annihilator]; intro z
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2
    apply Subtype.ext; change (e (MvPolynomial.homogeneousComponent p f)) • z.1 = 0
    rw [← hc, smul_comm (e (MvPolynomial.homogeneousComponent p f)) c (vSym i)]
    suffices h0 : (e (MvPolynomial.homogeneousComponent p f)) • vSym i = 0 by rw [h0, smul_zero]
    rw [associatedGradedBernsteinEquiv_homogeneousComponent]
    obtain ⟨a, ha⟩ := principalSymbol_surjective (bernsteinFiltration K σ) p ((e f) p)
    rw [← DirectSum.lof_eq_of K, ← ha, lof_principalSymbol,
      show vSym i = moduleSymbol Γ (k i) (v i) from rfl, symbol_smul_moduleSymbol,
      ← lof_modulePrincipalSymbol, DirectSum.lof_eq_of K]
    have hsm : (e f) • vSym i = 0 := congrArg Subtype.val
      (Module.mem_annihilator.mp hf ⟨vSym i, Submodule.subset_span rfl⟩)
    have hdeg := congrArg (fun z : AssociatedGradedModule Γ ↦ z (p + k i)) hsm
    rw [DirectSum.zero_apply, smul_moduleSymbol_apply_add, ← ha,
      gradedModuleSMul_principalSymbol] at hdeg
    rw [hdeg, show DirectSum.of (GradedModulePiece Γ) (p + k i) 0 = 0 from
      DFinsupp.single_zero _]
  have hI_dim : ∀ i : Fin r,
      ringKrullDim (MvPolynomial (σ ⊕ σ) K ⧸ I i) ≤ (d : WithBot ℕ∞) := fun i ↦ by
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (I i) (J i) e.toRingEquiv
      (Ideal.map_comap_of_surjective _ e.surjective _).symm)]
    have hle : Module.annihilator P (AssociatedGradedModule Γ) ≤ J i := fun a ha ↦
      Module.mem_annihilator.mpr fun z ↦ Subtype.ext (Module.mem_annihilator.mp ha z.1)
    calc ringKrullDim (P ⧸ J i)
        ≤ ringKrullDim (P ⧸ Module.annihilator P (AssociatedGradedModule Γ)) := by
          rw [ringKrullDim_quotient, ringKrullDim_quotient]
          exact Order.krullDim_le_of_strictMono (fun p ↦ ⟨p.1, hle.trans p.2⟩) (fun _ _ h ↦ h)
      _ = Module.supportDim P (AssociatedGradedModule Γ) := by
          rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
      _ ≤ d := hdim
  have hC := fun i : Fin r ↦
    cumulative_finrank_quotient_homogeneous_le K (σ ⊕ σ) d (I i) (hI_hom i) (hI_dim i)
  choose C hC using hC
  refine ⟨∑ i : Fin r, C i, fun M ↦ ?_⟩
  rw [finrank_eq_sum_gradedModulePiece Γ (moduleMono Γ) M]
  have hpiece_le : ∀ m : ℕ, Module.finrank K (GradedModulePiece Γ m) ≤
      ∑ i : Fin r, if k i ≤ m then
        Module.finrank K ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i)).map
          (Ideal.Quotient.mkₐ K (I i)).toLinearMap) else 0 := fun m ↦ by
    let Q := fun (i : {i : Fin r // k i ≤ m}) ↦
      ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i.1)).map
        (Ideal.Quotient.mkₐ K (I i.1)).toLinearMap)
    let qm : ∀ i : {i : Fin r // k i ≤ m},
        MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i.1) →ₗ[K] Q i := fun i ↦
      ((Ideal.Quotient.mkₐ K (I i.1)).toLinearMap.comp
        (MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i.1)).subtype).codRestrict (Q i)
        fun h ↦ Submodule.mem_map.mpr ⟨h.1, h.2, rfl⟩
    have hqm_surj : ∀ i, Function.Surjective (qm i) := fun i ⟨y, hy⟩ ↦ by
      rcases Submodule.mem_map.mp hy with ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, Subtype.ext rfl⟩
    let πi : ∀ i : {i : Fin r // k i ≤ m},
        MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i.1) →ₗ[K] GradedModulePiece Γ m :=
      fun i ↦
      { toFun := fun h ↦ ((e h.1) • vSym i.1) m
        map_add' := fun a b ↦ by simp [map_add, add_smul, DirectSum.add_apply]
        map_smul' := fun c a ↦ by simp [map_smul, smul_assoc, DirectSum.smul_apply] }
    have hker_le : ∀ i, LinearMap.ker (qm i) ≤ LinearMap.ker (πi i) := fun i h hh ↦ by
      rw [LinearMap.mem_ker] at hh ⊢
      have hh0 : Ideal.Quotient.mk (I i.1) h.1 = 0 := congrArg Subtype.val hh
      rw [Ideal.Quotient.eq_zero_iff_mem] at hh0
      have h0 : (e h.1) • vSym i.1 = 0 := congrArg Subtype.val
        (Module.mem_annihilator.mp hh0 ⟨vSym i.1, Submodule.subset_span rfl⟩)
      change ((e h.1) • vSym i.1) m = 0; rw [h0, DirectSum.zero_apply]
    let φi : ∀ i : {i : Fin r // k i ≤ m}, Q i →ₗ[K] GradedModulePiece Γ m := fun i ↦
      (Submodule.liftQ (LinearMap.ker (qm i)) (πi i) (hker_le i)).comp
        (LinearMap.quotKerEquivOfSurjective (qm i) (hqm_surj i)).symm.toLinearMap
    let Φ : (∀ i : {i : Fin r // k i ≤ m}, Q i) →ₗ[K] GradedModulePiece Γ m :=
      { toFun := fun f ↦ ∑ i : {i : Fin r // k i ≤ m}, φi i (f i)
        map_add' := fun a b ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum] }
    have hΦ_surj : Function.Surjective Φ := fun u ↦ by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp
        (show DirectSum.of (GradedModulePiece Γ) m u ∈ _ from hspan ▸ Submodule.mem_top)
      have hcu : u = ∑ i : Fin r, (c i • vSym i) m := by
        have := congrArg (fun z : AssociatedGradedModule Γ ↦ z m) hc
        rw [DirectSum.of_eq_same, directSum_sum_apply_local] at this
        exact this.symm
      let g : ∀ i : {i : Fin r // k i ≤ m}, Q i := fun i ↦ qm i
        ⟨MvPolynomial.homogeneousComponent (m - k i.1) (e.symm (c i.1)),
          MvPolynomial.homogeneousComponent_mem _ _⟩
      refine ⟨g, ?_⟩
      change ∑ i : {i : Fin r // k i ≤ m}, φi i (g i) = u
      have hφ_eq : ∀ i : {i : Fin r // k i ≤ m}, φi i (g i) = (c i.1 • vSym i.1) m := fun i ↦ by
        have hlift : φi i (qm i ⟨MvPolynomial.homogeneousComponent (m - k i.1) (e.symm (c i.1)),
            MvPolynomial.homogeneousComponent_mem _ _⟩) =
            πi i ⟨MvPolynomial.homogeneousComponent (m - k i.1) (e.symm (c i.1)),
              MvPolynomial.homogeneousComponent_mem _ _⟩ := by
          dsimp only [φi]
          rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
            show ((qm i).quotKerEquivOfSurjective (hqm_surj i)).symm (qm i _) =
              Submodule.Quotient.mk _ from (LinearEquiv.symm_apply_eq _).mpr rfl,
            Submodule.liftQ_apply]
        rw [hlift]
        suffices hq : ∀ q, q = m - k i.1 + k i.1 →
            ((e (MvPolynomial.homogeneousComponent (m - k i.1) (e.symm (c i.1)))) •
              vSym i.1) q = (c i.1 • vSym i.1) q from hq m (Nat.sub_add_cancel i.2).symm
        rintro q rfl
        rw [associatedGradedBernsteinEquiv_homogeneousComponent, e.apply_symm_apply]
        obtain ⟨a, ha⟩ :=
          principalSymbol_surjective (bernsteinFiltration K σ) (m - k i.1) (c i.1 (m - k i.1))
        rw [← DirectSum.lof_eq_of K, ← ha, lof_principalSymbol,
          show vSym i.1 = moduleSymbol Γ (k i.1) (v i.1) from rfl, symbol_smul_moduleSymbol,
          moduleSymbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of K, DirectSum.of_eq_same,
          smul_moduleSymbol_apply_add, ← ha, gradedModuleSMul_principalSymbol]
      simp_rw [hφ_eq]
      rw [hcu, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ k i ≤ m)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ ¬k i ≤ m), (c i • vSym i) m = 0 :=
        Finset.sum_eq_zero fun i hi ↦ smul_moduleSymbol_apply_lt_local Γ (c i)
          (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2) (v i)
      rw [hzero, add_zero]
      exact (Finset.sum_subtype (Finset.univ.filter fun i : Fin r ↦ k i ≤ m)
        (fun _ ↦ by simp) (fun i ↦ (c i • vSym i) m)).symm
    have hfin_Q : ∀ i : {i : Fin r // k i ≤ m}, Module.Finite K (Q i) := fun i ↦
      Module.Finite.map _ _
    calc Module.finrank K (GradedModulePiece Γ m)
        ≤ Module.finrank K (∀ i : {i : Fin r // k i ≤ m}, Q i) :=
          LinearMap.finrank_le_finrank_of_surjective hΦ_surj
      _ = ∑ i : {i : Fin r // k i ≤ m}, Module.finrank K (Q i) := Module.finrank_pi_fintype K
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ k i ≤ m),
            Module.finrank K ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i)).map
              (Ideal.Quotient.mkₐ K (I i)).toLinearMap) :=
          (Finset.sum_subtype (Finset.univ.filter fun i : Fin r ↦ k i ≤ m)
            (fun _ ↦ by simp) (fun i ↦ Module.finrank K
              ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i)).map
                (Ideal.Quotient.mkₐ K (I i)).toLinearMap))).symm
      _ = ∑ i : Fin r, if k i ≤ m then
            Module.finrank K ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i)).map
              (Ideal.Quotient.mkₐ K (I i)).toLinearMap) else 0 := by
          rw [Finset.sum_filter]
  calc ∑ m ∈ Finset.range (M + 1), Module.finrank K (GradedModulePiece Γ m)
      ≤ ∑ m ∈ Finset.range (M + 1), ∑ i : Fin r, if k i ≤ m then
          Module.finrank K ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i)).map
            (Ideal.Quotient.mkₐ K (I i)).toLinearMap) else 0 :=
        Finset.sum_le_sum fun m _ ↦ hpiece_le m
    _ = ∑ i : Fin r, ∑ m ∈ Finset.range (M + 1), if k i ≤ m then
          Module.finrank K ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K (m - k i)).map
            (Ideal.Quotient.mkₐ K (I i)).toLinearMap) else 0 := Finset.sum_comm
    _ ≤ ∑ i : Fin r, C i * (M + 1) ^ d := by
        refine Finset.sum_le_sum fun i _ ↦ le_trans ?_ (hC i M)
        let f_i := fun t ↦ Module.finrank K ((MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K t).map
          (Ideal.Quotient.mkₐ K (I i)).toLinearMap)
        let S := (Finset.range (M + 1)).filter fun m ↦ k i ≤ m
        have hinj : ∀ a ∈ (S : Set ℕ), ∀ b ∈ (S : Set ℕ), a - k i = b - k i → a = b := by
          intro a ha b hb hab; simp only [S, Finset.mem_coe, Finset.mem_filter] at ha hb; omega
        calc ∑ m ∈ Finset.range (M + 1), (if k i ≤ m then f_i (m - k i) else 0)
            = ∑ m ∈ S, f_i (m - k i) := (Finset.sum_filter (fun m ↦ k i ≤ m) _).symm
          _ = ∑ t ∈ S.image (fun m ↦ m - k i), f_i t := (Finset.sum_image hinj).symm
          _ ≤ ∑ t ∈ Finset.range (M + 1), f_i t := Finset.sum_le_sum_of_subset
              (Finset.image_subset_iff.mpr fun m hm ↦ Finset.mem_range.mpr (by
                have hm' := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega))
    _ = (∑ i : Fin r, C i) * (M + 1) ^ d := (Finset.sum_mul Finset.univ C _).symm

/-- **Bernstein's dimension lower bound** (`|σ| ≤ supportDim (gr(Γ))`): for any nontrivial
module `N` with a good Bernstein filtration `Γ`, the Krull dimension of `AssociatedGradedModule Γ`
is at least `Fintype.card σ`. -/
theorem card_le_supportDim_of_isGoodModuleFiltration [CharZero K] [Fintype σ] {N : Type u}
    [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N]
    [Nontrivial N] (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    ((Fintype.card σ : ℕ) : WithBot ℕ∞) ≤
      Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule Γ) := by
  let P := AssociatedGraded (bernsteinFiltration K σ)
  have _ : IsNoetherianRing P := isNoetherianRing_associatedGradedBernstein K σ
  have _ : IsExhaustiveModule Γ := ((isGoodModuleFiltration_iff _ _).mp hΓ).1
  have _ : Module.Finite P (AssociatedGradedModule Γ) :=
    ((isGoodModuleFiltration_iff _ _).mp hΓ).2
  have _ : Nontrivial (AssociatedGradedModule Γ) :=
    nontrivial_associatedGradedModule_of_nontrivial (K := K) (σ := σ) Γ
  have _ : Algebra.FiniteType K P := finiteType_associatedGradedBernstein K σ
  have _ : FiniteRingKrullDim P := TauCeti.finiteRingKrullDim_of_finiteType K P
  obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast (R := P) (M := AssociatedGradedModule Γ)
  rw [hd]
  obtain ⟨C, hC⟩ := exists_finrank_bound_of_supportDim_le Γ hΓ hd.le
  obtain ⟨x, hx0⟩ := exists_ne (0 : N)
  obtain ⟨m₀, hm₀⟩ := exists_mem_module Γ x
  let Γ' : ℕ → Submodule K N := shiftModuleFiltration Γ m₀
  have hΓ'_bern : IsBernsteinFiltration K σ Γ' := isBernsteinFiltration_of_isModuleFiltration Γ'
  have hΓ'0 : Γ' 0 ≠ ⊥ := fun hbot ↦ by
    have hx_mem : x ∈ Γ' 0 := by simpa [Γ', shiftModuleFiltration_apply] using hm₀
    rw [hbot, Submodule.mem_bot] at hx_mem; exact hx0 hx_mem
  have _ : ∀ k : ℕ, Module.Finite K (Γ' k) := fun k ↦ by
    have _ : Module.Finite K (Γ (k + m₀)) :=
      moduleFinite_step_of_isGoodModuleFiltration Γ hΓ (k + m₀)
    exact Module.Finite.equiv (LinearEquiv.ofEq _ _ (shiftModuleFiltration_apply Γ m₀ k)).symm
  have hbound : ∀ k ≥ 0, Module.finrank K (Γ' k) ≤ (C * (m₀ + 1) ^ d) * (k + 1) ^ d :=
    fun k _ ↦ by
      rw [(LinearEquiv.ofEq _ _ (shiftModuleFiltration_apply Γ m₀ k)).finrank_eq]
      calc Module.finrank K (Γ (k + m₀))
          ≤ C * (k + m₀ + 1) ^ d := hC (k + m₀)
        _ ≤ C * ((m₀ + 1) * (k + 1)) ^ d :=
            Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by nlinarith) d)
        _ = (C * (m₀ + 1) ^ d) * (k + 1) ^ d := by rw [mul_pow, mul_assoc]
  exact_mod_cast (bernstein_inequality_growth hΓ'_bern hΓ'0 hbound).2

/-- **Roos–Bernstein grade inequality**: for any nontrivial finitely generated
`WeylAlgebra K σ`-module `M`, `weylGrade K σ M ≤ Fintype.card σ`. -/
theorem roos_bernstein_grade_inequality [CharZero K] [Fintype σ] (M : Type u) [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    [Module.Finite (WeylAlgebra K σ) M] [Nontrivial M]
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] :
    weylGrade K σ M ≤ Fintype.card σ := by
  obtain ⟨Γ, _, hgood⟩ :=
    (exists_isGoodModuleFiltration_iff_moduleFinite (bernsteinFiltration K σ) (M := M)).mpr
      inferInstance
  obtain ⟨d, hd_le, hdim, hsum⟩ := grade_add_supportDim_eq Γ hgood
  have hcard : Fintype.card σ ≤ d := by
    have := card_le_supportDim_of_isGoodModuleFiltration Γ hgood
    rw [hdim] at this; exact_mod_cast this
  omega

/-- **Roos–Bernstein vanishing above `Fintype.card σ`**: for any finitely generated
`WeylAlgebra K σ`-module `M`, `WeylExt K σ M j` vanishes (`Subsingleton`) for all
`j > Fintype.card σ`. -/
theorem subsingleton_weylExt_of_gt_card [CharZero K] [Fintype σ] (M : Type u) [AddCommGroup M]
    [Module K M] [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    [Module.Finite (WeylAlgebra K σ) M] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))]
    {j : ℕ} (hj : Fintype.card σ < j) :
    Subsingleton (WeylExt K σ M j) := by
  by_cases hj2 : j ≤ 2 * Fintype.card σ
  · by_contra hnt; rw [not_subsingleton_iff_nontrivial] at hnt
    obtain ⟨Γ, _, hgood⟩ :=
      (exists_isGoodModuleFiltration_iff_moduleFinite (bernsteinFiltration K σ) (M := M)).mpr
        inferInstance
    let init : FilteredFreeResolution K σ := ⟨M, Γ, hgood⟩
    have _ : Nontrivial (DualCohom init j) :=
      ⟨let ⟨a, b, h⟩ := hnt
       ⟨_, _, (dualCohomEquivWeylExt init j).symm.injective.ne h⟩⟩
    have hlow := card_le_supportDim_of_isGoodModuleFiltration (dualCohomFilt init j)
      (isGoodModuleFiltration_dualCohomFilt init j)
    let P := AssociatedGraded (bernsteinFiltration K σ)
    have _ : IsDomain P := isDomain_associatedGradedBernstein K σ
    have _ : Algebra.FiniteType K P := finiteType_associatedGradedBernstein K σ
    have _ : IsRegularRing P := isRegularRing_associatedGradedBernstein K σ
    have _ : Module.Finite P (AssociatedGradedModule Γ) :=
      ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) Γ).mp hgood).2
    have hup := (supportDim_gr_dualCohom_le_ext init (by omega)).trans
      (supportDim_ext_le_reg K P (ringKrullDim_associatedGradedBernstein K σ)
        (AssociatedGradedModule Γ) j)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h)] at hup
    have hle : ((Fintype.card σ : ℕ) : WithBot ℕ∞) ≤
        ((2 * Fintype.card σ - j : ℕ) : WithBot ℕ∞) := hlow.trans hup
    have hle' : Fintype.card σ ≤ 2 * Fintype.card σ - j := by exact_mod_cast hle
    omega
  · have _ := module_hasProjectiveDimensionLE_two_mul_card K σ (ModuleCat.of (WeylAlgebra K σ) M)
    have _ : HasProjectiveDimensionLT (ModuleCat.of (WeylAlgebra K σ) M)
        (2 * Fintype.card σ + 1) := inferInstance
    exact WeylExt.valEquiv.subsingleton_congr.mpr (subsingleton_iff_forall_eq 0 |>.mpr fun x ↦
      Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT x (2 * Fintype.card σ + 1) (by omega))

end BernsteinDimensionBound

/-! ### 3. Holonomic Purity and Exact Global Dimension of the Weyl Algebra -/

section HolonomicPurity

universe u
variable {K σ : Type u} [Field K] [CharZero K] [Fintype σ]

/-- A `WeylAlgebra K σ`-module admitting a good Bernstein filtration `Γ` whose associated graded
module has `supportDim ≤ Fintype.card σ` is holonomic. -/
theorem isHolonomic_of_supportDim_le {N : Type u} [AddCommGroup N] [Module K N]
    [Module (WeylAlgebra K σ) N] [IsScalarTower K (WeylAlgebra K σ) N] (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ)
    (hdim : Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
      (AssociatedGradedModule Γ) ≤ ((Fintype.card σ : ℕ) : WithBot ℕ∞)) :
    IsHolonomic K σ N := by
  have _ : IsExhaustiveModule Γ := ((isGoodModuleFiltration_iff _ _).mp hΓ).1
  obtain ⟨C, hC⟩ := exists_finrank_bound_of_supportDim_le Γ hΓ hdim
  exact (isHolonomic_iff K σ N).mpr ⟨Γ, (isHolonomicFiltration_iff K σ Γ).mpr
    ⟨isBernsteinFiltration_of_isModuleFiltration Γ, iSup_eq_top_of_isExhaustiveModule Γ,
      moduleFinite_step_of_isGoodModuleFiltration Γ hΓ, C, 0, fun k _ ↦ hC k⟩⟩

private theorem choose_add_le_choose_add_of_le (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (k + a).choose a ≤ (k + b).choose b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction t with
  | zero => simp
  | succ t ih =>
    refine ih.trans ?_
    rw [show k + (a + (t + 1)) = (k + (a + t)) + 1 by omega,
      show a + (t + 1) = (a + t) + 1 by omega, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

/-- For any holonomic `WeylAlgebra K σ`-module `M` and good Bernstein filtration `Γ`, the graded
support dimension of `AssociatedGradedModule Γ` is at most `Fintype.card σ`. -/
theorem supportDim_le_card_of_isHolonomic {M : Type u} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M)
    (Γ : ℕ → Submodule K M)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    (hΓ : IsGoodModuleFiltration (bernsteinFiltration K σ) Γ) :
    Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
      (AssociatedGradedModule Γ) ≤ ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  classical
  let P := AssociatedGraded (bernsteinFiltration K σ)
  let e := associatedGradedBernsteinEquiv K σ
  set n := Fintype.card σ
  by_contra hlt; push Not at hlt
  have hnt : Nontrivial (AssociatedGradedModule Γ) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hsup : Module.support P (AssociatedGradedModule Γ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hloc : Subsingleton
            (LocalizedModule p.asIdeal.primeCompl (AssociatedGradedModule Γ)) :=
          ⟨fun x y ↦ by
            induction x using LocalizedModule.induction_on with | h a₁ s₁ => ?_
            induction y using LocalizedModule.induction_on with | h a₂ s₂ => ?_
            rw [@Subsingleton.elim _ hsub a₁ 0, @Subsingleton.elim _ hsub a₂ 0,
              LocalizedModule.zero_mk, LocalizedModule.zero_mk]⟩
        exact (not_nontrivial_iff_subsingleton.mpr hloc) (Module.mem_support_iff.mp hp)
    rw [Module.supportDim, hsup, Order.krullDim_eq_bot_iff.mpr inferInstance] at hlt
    exact not_lt_bot hlt
  obtain ⟨Γ₀, hΓ₀⟩ := (isHolonomic_iff K σ M).mp hM
  obtain ⟨hΓ₀_bern, hΓ₀_top, hΓ₀_fin, C, k₀, hC⟩ := (isHolonomicFiltration_iff K σ Γ₀).mp hΓ₀
  have _ : IsExhaustiveModule Γ := ((isGoodModuleFiltration_iff _ _).mp hΓ).1
  obtain ⟨r₁, k₁, v₁, hgen⟩ :=
    (isGoodModuleFiltration_iff_exists_generators (bernsteinFiltration K σ) Γ).mp hΓ
  have hv₁_mem : ∀ i : Fin r₁, ∃ d₀, (v₁ i).1 ∈ Γ₀ d₀ := fun i ↦
    (Submodule.mem_iSup_of_directed Γ₀ hΓ₀_bern.mono.directed_le).mp (hΓ₀_top ▸ Submodule.mem_top)
  choose d₀ hd₀ using hv₁_mem
  let D₀ : ℕ := Finset.univ.sup d₀
  have hΓ_le_Γ₀ : ∀ m : ℕ, Γ m ≤ Γ₀ (m + D₀) := fun m ↦ by
    rw [hgen m]
    refine iSup₂_le fun i hi ↦ Submodule.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    have hv : (v₁ i).1 ∈ Γ₀ D₀ := hΓ₀_bern.mono (Finset.le_sup (Finset.mem_univ i)) (hd₀ i)
    exact hΓ₀_bern.mono (by omega : m - k₁ i + D₀ ≤ m + D₀) (hΓ₀_bern.smul_mem ha hv)
  have _ : IsDomain P := isDomain_associatedGradedBernstein K σ
  have _ : Algebra.FiniteType K P := finiteType_associatedGradedBernstein K σ
  have _ : IsNoetherianRing P := isNoetherianRing_associatedGradedBernstein K σ
  have _ : Module.Finite P (AssociatedGradedModule Γ) :=
    ((isGoodModuleFiltration_iff _ _).mp hΓ).2
  obtain ⟨d, p, hp_prime, hd_le, hdim, hp_min, hht⟩ :=
    exists_minimalPrime_dim_eq (K := K) P (ringKrullDim_associatedGradedBernstein K σ)
      (AssociatedGradedModule Γ)
  have hd_gt : n < d := by rw [hdim] at hlt; exact_mod_cast hlt
  obtain ⟨r₂, k₂, v₂, hspan⟩ := exists_homogeneous_generators_of_finite (bernsteinFiltration K σ) Γ
  let vSym : Fin r₂ → AssociatedGradedModule Γ := fun i ↦ moduleSymbol Γ (k₂ i) (v₂ i)
  let J : Fin r₂ → Ideal P := fun i ↦ Module.annihilator P (Submodule.span P {vSym i})
  have hi₀ : ∃ i₀ : Fin r₂, J i₀ ≤ p := by
    by_contra hnone; push Not at hnone
    have hpick : ∀ i : Fin r₂, ∃ a ∈ J i, a ∉ p := fun i ↦ Set.not_subset.mp (hnone i)
    choose a haJ hap using hpick
    let prodA : P := ∏ i : Fin r₂, a i
    have hprod_nmem : prodA ∉ p := p.primeCompl.prod_mem fun i _ ↦ hap i
    have hprod_ann : prodA ∈ Module.annihilator P (AssociatedGradedModule Γ) := by
      rw [Module.mem_annihilator]; intro z
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp
        (show z ∈ _ from hspan ▸ Submodule.mem_top)
      rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfac : prodA = (∏ j ∈ Finset.univ.erase i, a j) * a i :=
        (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)).symm
      have hai : a i • vSym i = 0 :=
        congrArg Subtype.val (Module.mem_annihilator.mp (haJ i) ⟨vSym i, Submodule.subset_span rfl⟩)
      rw [hfac, mul_smul, smul_comm (a i) (c i), hai, smul_zero, smul_zero]
    exact hprod_nmem (hp_min.1.2 hprod_ann)
  obtain ⟨i₀, hi₀⟩ := hi₀
  let I : Ideal (MvPolynomial (σ ⊕ σ) K) := (J i₀).comap e.toRingHom
  have hI_dim : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (σ ⊕ σ) K ⧸ I) := by
    obtain ⟨a, b, ha, hb, hab⟩ :=
      height_and_quotient_dim_of_finiteType K P (ringKrullDim_associatedGradedBernstein K σ) p
    have ha_eq : a = 2 * Fintype.card σ - d := by exact_mod_cast ha.symm.trans hht
    have hdim_p : ringKrullDim (P ⧸ p) = (d : WithBot ℕ∞) := by
      rw [hb]; exact_mod_cast (by omega : b = d)
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I (J i₀) e.toRingEquiv
      (Ideal.map_comap_of_surjective _ e.surjective _).symm),
      ← hdim_p, ringKrullDim_quotient, ringKrullDim_quotient]
    exact Order.krullDim_le_of_strictMono
      (fun q ↦ ⟨q.1, by
        have hq2 := q.2
        rw [PrimeSpectrum.mem_zeroLocus] at hq2 ⊢
        exact (SetLike.coe_subset_coe.mpr hi₀).trans hq2⟩)
      (fun _ _ h ↦ h)
  let σEquiv := Fintype.equivFin (σ ⊕ σ)
  let eFin := MvPolynomial.renameEquiv K σEquiv
  let Jfin : Ideal (MvPolynomial (Fin (Fintype.card (σ ⊕ σ))) K) := I.map eFin.toRingHom
  have hJfin_ne : Jfin ≠ ⊤ := fun htop ↦ by
    have hI_top : I = ⊤ := Ideal.ext fun x ↦
      ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ by
        have hx : eFin x ∈ Jfin := htop ▸ Submodule.mem_top
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ eFin.surjective).mp hx
        exact (eFin.injective hyx) ▸ hy⟩
    have hbot_lt : (d : WithBot ℕ∞) ≤ ⊥ := by
      rwa [hI_top, ringKrullDim_eq_bot_iff_subsingleton.mpr inferInstance] at hI_dim
    exact not_lt_bot (lt_of_lt_of_le (WithBot.bot_lt_coe (d : ℕ∞)) hbot_lt)
  obtain ⟨s, _, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_quotient Jfin hJfin_ne
  have hs_eq : ringKrullDim (MvPolynomial (Fin (Fintype.card (σ ⊕ σ))) K ⧸ Jfin) = (s : ℕ∞) := by
    simpa [Nat.card_eq_fintype_card] using
      TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hg_inj hg_int
  have hds : d ≤ s := by
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I Jfin eFin.toRingEquiv rfl), hs_eq]
      at hI_dim
    exact_mod_cast hI_dim
  have hs_ge : n + 1 ≤ s := by omega
  let qEquiv : (MvPolynomial (Fin (Fintype.card (σ ⊕ σ))) K ⧸ Jfin) ≃ₐ[K]
      (MvPolynomial (σ ⊕ σ) K ⧸ I) :=
    { Ideal.quotientEquiv Jfin I eFin.symm.toRingEquiv (Ideal.ext fun x ↦
        ⟨fun hx ↦ (Ideal.mem_map_iff_of_surjective _ eFin.symm.surjective).mpr
          ⟨eFin x, Ideal.mem_map_of_mem _ hx, eFin.symm_apply_apply x⟩,
         fun hx ↦ by
           obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ eFin.symm.surjective).mp hx
           obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ eFin.surjective).mp hy
           rw [← hzy, eFin.symm_apply_apply]; exact hz⟩) with
      commutes' := fun c ↦ by
        change Ideal.Quotient.mk I (eFin.symm (algebraMap K _ c)) = algebraMap K _ c
        rw [AlgEquiv.commutes]; rfl }
  let gI : MvPolynomial (Fin s) K →ₐ[K] (MvPolynomial (σ ⊕ σ) K ⧸ I) := qEquiv.toAlgHom.comp g
  have hgI_inj : Function.Injective gI := qEquiv.injective.comp hg_inj
  have hlift : ∀ j : Fin s,
      ∃ fj : MvPolynomial (σ ⊕ σ) K, Ideal.Quotient.mk I fj = gI (MvPolynomial.X j) :=
    fun j ↦ Ideal.Quotient.mk_surjective _
  choose fj hfj using hlift
  let φ : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (σ ⊕ σ) K := MvPolynomial.aeval fj
  have hφ_comp : (Ideal.Quotient.mkₐ K I).comp φ = gI :=
    MvPolynomial.algHom_ext fun j ↦ by simp [φ, hfj]
  let D : ℕ := Finset.univ.sup (fun j : Fin s ↦ (fj j).totalDegree) + 1
  let B : ℕ := (n + 1).factorial * C * (D + k₂ i₀ + D₀ + 2) ^ n
  let k : ℕ := max k₀ (B + 1)
  have hdeg_bound : ∀ p ∈ MvPolynomial.restrictTotalDegree (Fin s) K k,
      φ p ∈ MvPolynomial.restrictTotalDegree (σ ⊕ σ) K (D * k) := fun p hp ↦ by
    rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.mem_span_image_iff_exists_fun] at hp
    obtain ⟨U, hU_sub, coeff, rfl⟩ := hp
    rw [map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    have hα_deg : α.1.degree ≤ k := hU_sub α.2
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod]
    simp only [map_pow]
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hprod_deg : ∀ S : Finset (Fin s), (∏ x ∈ S, φ (MvPolynomial.X x) ^ α.1 x).totalDegree ≤
        ∑ x ∈ S, (fj x ^ α.1 x).totalDegree := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
          (le_of_eq (by simp [φ])) ih)
    calc (∏ x ∈ α.1.support, φ (MvPolynomial.X x) ^ α.1 x).totalDegree
        ≤ ∑ x ∈ α.1.support, (fj x ^ α.1 x).totalDegree := hprod_deg α.1.support
      _ ≤ ∑ x ∈ α.1.support, α.1 x * (fj x).totalDegree :=
          Finset.sum_le_sum fun x _ ↦ MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ x ∈ α.1.support, α.1 x * D :=
          Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_left _
            ((Finset.le_sup (f := fun j : Fin s ↦ (fj j).totalDegree)
              (Finset.mem_univ x)).trans (Nat.le_succ _))
      _ = (∑ x ∈ α.1.support, α.1 x) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ k * D := Nat.mul_le_mul_right D hα_deg
      _ = D * k := mul_comm k D
  let L : MvPolynomial.restrictTotalDegree (Fin s) K k →ₗ[K]
      (∀ t : Fin (D * k + k₂ i₀ + 1), GradedModulePiece Γ t.1) :=
    { toFun := fun p t ↦ (((e (φ p.1)) • vSym i₀) t.1)
      map_add' := fun a b ↦ by ext t; simp [map_add, add_smul, DirectSum.add_apply]
      map_smul' := fun c a ↦ by ext t; simp [map_smul, smul_assoc, DirectSum.smul_apply] }
  have hL_inj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun p hp ↦ by
    have hvan_hi : ∀ m, D * k + k₂ i₀ < m → ((e (φ p.1)) • vSym i₀) m = 0 := fun m hm ↦ by
      have hmem := hdeg_bound p.1 p.2
      rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.mem_span_image_iff_exists_fun] at hmem
      obtain ⟨U, hU_sub, coeff, heq⟩ := hmem
      rw [← heq, map_sum, Finset.sum_smul, directSum_sum_apply_local]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [map_smul, smul_assoc, DirectSum.smul_apply]
      have hα_deg : α.1.degree ≤ D * k := hU_sub α.2
      have hhom : (MvPolynomial.monomial α.1 (1 : K)).IsHomogeneous α.1.degree :=
        MvPolynomial.isHomogeneous_monomial (1 : K) rfl
      have hcomp := (MvPolynomial.homogeneousComponent_eq_self hhom).symm
      have he_mon : e (MvPolynomial.monomial α.1 1) =
          DirectSum.of (GradedPiece (bernsteinFiltration K σ)) α.1.degree
            ((e (MvPolynomial.monomial α.1 1)) α.1.degree) := by
        conv_lhs => rw [hcomp]
        exact associatedGradedBernsteinEquiv_homogeneousComponent _ _
      obtain ⟨a, ha⟩ := principalSymbol_surjective (bernsteinFiltration K σ) α.1.degree
        ((e (MvPolynomial.monomial α.1 1)) α.1.degree)
      suffices h0 : (e (MvPolynomial.monomial α.1 1) • vSym i₀) m = 0 by rw [h0, smul_zero]
      rw [he_mon, ← DirectSum.lof_eq_of K, ← ha, lof_principalSymbol,
        show vSym i₀ = moduleSymbol Γ (k₂ i₀) (v₂ i₀) from rfl, symbol_smul_moduleSymbol,
        moduleSymbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of K,
        DirectSum.of_eq_of_ne _ _ _ (by omega)]
    have hzero_all : (e (φ p.1)) • vSym i₀ = 0 := by
      ext m; by_cases hm : m < D * k + k₂ i₀ + 1
      · exact congrFun hp ⟨m, hm⟩
      · exact hvan_hi m (by omega)
    have hmem_J : e (φ p.1) ∈ J i₀ :=
      Module.mem_annihilator.mpr fun z ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2
        apply Subtype.ext; change (e (φ p.1)) • z.1 = 0
        rw [← hc, smul_comm (e (φ p.1)) c (vSym i₀), hzero_all, smul_zero]
    have hmem_I : φ p.1 ∈ I := hmem_J
    have hg0 : gI p.1 = 0 := by
      rw [← hφ_comp]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem_I
    exact Subtype.ext (hgI_inj (hg0.trans (map_zero gI).symm))
  have _ : ∀ m : ℕ, Module.Finite K (Γ m) := moduleFinite_step_of_isGoodModuleFiltration Γ hΓ
  have hfin_left : (k + s).choose s ≤ Module.finrank K (Γ (D * k + k₂ i₀)) := by
    rw [← Fintype.card_fin s, ← TauCeti.finrank_restrictTotalDegree (Fin s) K k]
    have _ : Module.Finite K (∀ t : Fin (D * k + k₂ i₀ + 1), GradedModulePiece Γ t.1) :=
      Module.Finite.pi
    calc Module.finrank K (MvPolynomial.restrictTotalDegree (Fin s) K k)
        ≤ Module.finrank K (∀ t : Fin (D * k + k₂ i₀ + 1), GradedModulePiece Γ t.1) :=
          LinearMap.finrank_le_finrank_of_injective hL_inj
      _ = ∑ t : Fin (D * k + k₂ i₀ + 1), Module.finrank K (GradedModulePiece Γ t.1) :=
          Module.finrank_pi_fintype K
      _ = ∑ m ∈ Finset.range (D * k + k₂ i₀ + 1), Module.finrank K (GradedModulePiece Γ m) :=
          (Finset.sum_fin_eq_sum_range (fun t : Fin (D * k + k₂ i₀ + 1) ↦
            Module.finrank K (GradedModulePiece Γ t.1))).trans
            (Finset.sum_congr rfl fun m hm ↦ by simp only [Finset.mem_range.mp hm, ↓reduceDIte])
      _ = Module.finrank K (Γ (D * k + k₂ i₀)) :=
          (finrank_eq_sum_gradedModulePiece Γ (moduleMono Γ) _).symm
  have hfin_right : Module.finrank K (Γ (D * k + k₂ i₀)) ≤
      C * (D + k₂ i₀ + D₀ + 2) ^ n * k ^ n := by
    have h1 : Module.finrank K (Γ (D * k + k₂ i₀)) ≤ Module.finrank K (Γ₀ (D * k + k₂ i₀ + D₀)) :=
      Submodule.finrank_mono (hΓ_le_Γ₀ _)
    have hk0 : k₀ ≤ D * k + k₂ i₀ + D₀ := by
      have : k₀ ≤ k := le_max_left _ _; have : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _); nlinarith
    have hk1 : 1 ≤ k := (by omega : 1 ≤ B + 1).trans (le_max_right _ _)
    have h2 := hC (D * k + k₂ i₀ + D₀) hk0
    have h3 : D * k + k₂ i₀ + D₀ + 1 ≤ (D + k₂ i₀ + D₀ + 2) * k := by nlinarith
    exact h1.trans (h2.trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left h3 n)).trans_eq (by
      rw [mul_pow, mul_assoc])))
  have hk_pow : k ^ (n + 1) ≤ (n + 1).factorial * (k + s).choose s :=
    (pow_le_factorial_mul_choose k (n + 1)).trans
      (Nat.mul_le_mul_left _ (choose_add_le_choose_add_of_le k hs_ge))
  have hcontra : k ^ (n + 1) ≤ B * k ^ n :=
    hk_pow.trans ((Nat.mul_le_mul_left _ (hfin_left.trans hfin_right)).trans_eq (by ring))
  rw [pow_succ'] at hcontra
  have hB : B + 1 ≤ k := le_max_right _ _
  have hpos : 0 < k ^ n := pow_pos (by omega) n
  nlinarith

/-- **Holonomic purity** (proved purely under standard Lean axioms): if `M` is holonomic over
`WeylAlgebra K σ`, then `WeylExt K σ M j` vanishes (`Subsingleton`) for all `j ≠ Fintype.card σ`. -/
theorem subsingleton_weylExt_of_isHolonomic_of_ne_proved {M : Type u} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] (hM : IsHolonomic K σ M)
    [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] {j : ℕ} (hj : j ≠ Fintype.card σ) :
    Subsingleton (WeylExt K σ M j) := by
  have _ : Module.Finite (WeylAlgebra K σ) M := hM.moduleFinite
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · obtain ⟨Γ, _, hgood⟩ :=
      (exists_isGoodModuleFiltration_iff_moduleFinite (bernsteinFiltration K σ) (M := M)).mpr
        inferInstance
    have hdim := supportDim_le_card_of_isHolonomic hM Γ hgood
    have hlt_cast : (j : WithBot ℕ∞) + ((Fintype.card σ : ℕ) : WithBot ℕ∞) <
        ((2 * Fintype.card σ : ℕ) : WithBot ℕ∞) := by
      rw [← Nat.cast_add]
      exact_mod_cast (by omega : j + Fintype.card σ < 2 * Fintype.card σ)
    exact subsingleton_weylExt_of_add_supportDim_lt Γ hgood j
      (lt_of_le_of_lt (add_le_add (le_refl (j : WithBot ℕ∞)) hdim) hlt_cast)
  · exact subsingleton_weylExt_of_gt_card M hgt

/-- **Exact projective dimension of finite modules** (`≤ Fintype.card σ`): every finitely generated
left `WeylAlgebra K σ`-module has projective dimension at most `Fintype.card σ`. -/
theorem hasProjectiveDimensionLE_card_of_finite (M : ModuleCat.{u} (WeylAlgebra K σ))
    [Module.Finite (WeylAlgebra K σ) M] [HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ))] :
    HasProjectiveDimensionLE M (Fintype.card σ) := by
  have _ := module_hasProjectiveDimensionLE_two_mul_card K σ M
  let _ : Module K M := Module.compHom M (algebraMap K (WeylAlgebra K σ))
  let _ : IsScalarTower K (WeylAlgebra K σ) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hself : ∀ j ≥ Fintype.card σ + 1, Subsingleton (Abelian.Ext.{u} M
      (ModuleCat.of (WeylAlgebra K σ) (WeylAlgebra K σ)) j) := fun j hj ↦
    (WeylExt.toExtAddEquiv K σ M j).symm.toEquiv.subsingleton_congr.mpr
      (subsingleton_weylExt_of_gt_card M (by omega))
  exact ModuleCat.hasProjectiveDimensionLT_of_subsingleton_ext_finite M (Fintype.card σ + 1)
    fun L hL ↦ subsingleton_ext_finite_of_forall_ge M (2 * Fintype.card σ) (Fintype.card σ + 1)
      hself L hL (Fintype.card σ + 1) le_rfl

end HolonomicPurity

section ExactGlobalDimension

universe u v w

/-- **Exact global dimension of the Weyl algebra** (`gl.dim(W_σ(K)) = |σ|`): over any
characteristic-zero field `K : Type u` and finite index set `σ : Type w`, the left global dimension
of `WeylAlgebra K σ` equals `Fintype.card σ` under standard Lean axioms. -/
theorem globalDimension_eq_card (K : Type u) (σ : Type w) [Field K] [CharZero K] [Fintype σ]
    [Small.{v} (WeylAlgebra K σ)] :
    TauCeti.globalDimension.{v} (WeylAlgebra K σ) = ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  let σ' : Type u := ULift.{u, 0} (Fin (Fintype.card σ))
  let e : WeylAlgebra K σ ≃ₐ[K] WeylAlgebra K σ' :=
    renameAlgEquiv K ((Fintype.equivFin σ).trans Equiv.ulift.{u, 0}.symm)
  have _ : Small.{u} (WeylAlgebra K σ) := small_map e.toEquiv
  have hup_σ' : TauCeti.globalDimension.{u} (WeylAlgebra K σ') ≤
      ((Fintype.card σ' : ℕ) : WithBot ℕ∞) := by
    refine ((TauCeti.globalDimension_le_tfae.{u} (WeylAlgebra K σ')
      (Fintype.card σ')).out 2 1).mp fun M hM ↦ ?_
    have _ : Module.Finite (WeylAlgebra K σ') M := hM
    have _ : HasExt.{u} (ModuleCat.{u} (WeylAlgebra K σ')) := hasExt_of_enoughProjectives.{u} _
    exact hasProjectiveDimensionLE_card_of_finite M
  have hup : TauCeti.globalDimension.{v} (WeylAlgebra K σ) ≤
      ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
    rw [TauCeti.globalDimension_eq_globalDimension.{v, u} (WeylAlgebra K σ),
      globalDimension_eq_of_algEquiv.{u} e]
    simpa [σ'] using hup_σ'
  exact le_antisymm hup
    (@card_le_globalDimension K σ _ _ _ ‹Small.{v} (WeylAlgebra K σ)›)

/-- **Exact opposite-ring global dimension** (`gl.dim(W_σ(K)ᵐᵒᵖ) = |σ|`). -/
theorem globalDimension_mulOpposite_eq_card (K : Type u) (σ : Type w) [Field K] [CharZero K]
    [Fintype σ] [Small.{v} (WeylAlgebra K σ)] :
    TauCeti.globalDimension.{v} (WeylAlgebra K σ)ᵐᵒᵖ = ((Fintype.card σ : ℕ) : WithBot ℕ∞) := by
  have _ : Small.{v} (WeylAlgebra K σ)ᵐᵒᵖ := small_map MulOpposite.opEquiv.symm
  rw [globalDimension_eq_of_algEquiv.{v} (transposeAlgEquiv K σ).symm]
  exact globalDimension_eq_card K σ

/-- Every `WeylAlgebra K σ`-module `M` (not necessarily finite) has projective dimension at most
`Fintype.card σ`. -/
theorem hasProjectiveDimensionLE_card (K : Type u) (σ : Type w) [Field K] [CharZero K] [Fintype σ]
    [Small.{v} (WeylAlgebra K σ)] (M : ModuleCat.{v} (WeylAlgebra K σ)) :
    HasProjectiveDimensionLE M (Fintype.card σ) :=
  (TauCeti.globalDimension_le_iff_hasProjectiveDimensionLE (WeylAlgebra K σ)
    (Fintype.card σ)).mp (globalDimension_eq_card K σ).le M

end ExactGlobalDimension

/-! ### 4. Non-Degenerate Witnesses over `ℚ` and `Fin 2` -/

section ConcreteWitnesses

/-- Concrete witness: `TauCeti.globalDimension.{0} (WeylAlgebra ℚ (Fin 2)) = 2`. -/
theorem globalDimension_weylAlgebra_rat_fin_two :
    TauCeti.globalDimension.{0} (WeylAlgebra ℚ (Fin 2)) = (2 : WithBot ℕ∞) := by
  simpa using globalDimension_eq_card ℚ (Fin 2)

/-- Concrete non-degenerate grade witness: for `M := MvPolynomial (Fin 2) ℚ` over
`WeylAlgebra ℚ (Fin 2)`, `weylGrade ℚ (Fin 2) M = 2`, `supportDim (gr Γ) = 2`, and
`weylGrade + 2 = 4`. -/
theorem grade_and_supportDim_mvPolynomial_rat_fin_two :
    let _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_of_enoughProjectives.{0} _
    ∃ (Γ : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ))
      (_ : IsModuleFiltration (bernsteinFiltration ℚ (Fin 2))
        (prev (bernsteinFiltration ℚ (Fin 2))) Γ (modulePrev Γ)),
      IsGoodModuleFiltration (bernsteinFiltration ℚ (Fin 2)) Γ ∧
      Module.supportDim (AssociatedGraded (bernsteinFiltration ℚ (Fin 2)))
        (AssociatedGradedModule Γ) = (2 : WithBot ℕ∞) ∧
      weylGrade ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ) = 2 := by
  have _ : HasExt.{0} (ModuleCat.{0} (WeylAlgebra ℚ (Fin 2))) := hasExt_of_enoughProjectives.{0} _
  have hhol : IsHolonomic ℚ (Fin 2) (MvPolynomial (Fin 2) ℚ) := isHolonomic_mvPolynomial ℚ (Fin 2)
  have _ : Module.Finite (WeylAlgebra ℚ (Fin 2)) (MvPolynomial (Fin 2) ℚ) := hhol.moduleFinite
  obtain ⟨Γ, hmod, hgood⟩ :=
    (exists_isGoodModuleFiltration_iff_moduleFinite (bernsteinFiltration ℚ (Fin 2))
      (M := MvPolynomial (Fin 2) ℚ)).mpr inferInstance
  have hup := supportDim_le_card_of_isHolonomic hhol Γ hgood
  have hlow := card_le_supportDim_of_isGoodModuleFiltration Γ hgood
  simp only [Fintype.card_fin] at hup hlow
  have hdim : Module.supportDim (AssociatedGraded (bernsteinFiltration ℚ (Fin 2)))
      (AssociatedGradedModule Γ) = (2 : WithBot ℕ∞) := le_antisymm hup hlow
  obtain ⟨d, _, hd_eq, hsum⟩ := grade_add_supportDim_eq Γ hgood
  have hd2 : d = 2 := by rw [hdim] at hd_eq; exact_mod_cast hd_eq.symm
  simp only [Fintype.card_fin] at hsum
  exact ⟨Γ, hmod, hgood, hdim, by omega⟩

end ConcreteWitnesses

end PaperLib.WeylAlgebra
