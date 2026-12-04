/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity.Pullback
public import PaperLib.NumberTheory.LocalField.ArtinConductor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.RamificationGroup
public import TauCeti.NumberTheory.LocalField.Herbrand.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local-Field Swan Conductors and Equivariant Curve Sheaf Conductors

This module develops the local inertia drop and the upper-numbering Lebesgue integral formula for
the Swan wild ramification conductor of finite-dimensional Galois representations over
nonarchimedean local fields, proves short-exact additivity, inflation invariance, tame vanishing,
and the Artin–drop–Swan decomposition, and constructs equivariant $\ell$-adic sheaf cohomology and
normalized local place drop and Swan conductors on finite Galois covers of regular proper curves
under standard Lean axioms.

## Main declarations

- `PaperLib.AlgebraicGeometry.Cohomology.tameDrop`,
  `PaperLib.AlgebraicGeometry.Cohomology.tameDrop_eq_zero_iff`,
  `PaperLib.AlgebraicGeometry.Cohomology.artinConductor_eq_tameDrop_add_swanConductor`,
  `PaperLib.AlgebraicGeometry.Cohomology.tameDrop_biprod`,
  `PaperLib.AlgebraicGeometry.Cohomology.tameDrop_add_of_shortExact`,
  `PaperLib.AlgebraicGeometry.Cohomology.tameDrop_actionRes_restrictNormalHom`:
  local inertia drop $\mathrm{drop}(V) = \dim_\Lambda V - \dim_\Lambda V^{G_0(L/K)}$, its
  unramified vanishing criterion, biproduct and short-exact additivity, inflation invariance, and
  the decomposition $\mathrm{Art}(V) = \mathrm{drop}(V) + \mathrm{Sw}(V)$.
- `PaperLib.AlgebraicGeometry.Cohomology.upperSwanIntegrand`,
  `PaperLib.AlgebraicGeometry.Cohomology.upperSwanIntegrand_of_le_zero`,
  `PaperLib.AlgebraicGeometry.Cohomology.integrableOn_upperSwanIntegrand`,
  `PaperLib.AlgebraicGeometry.Cohomology.setIntegral_upperSwanIntegrand_eq_swanConductor`,
  `PaperLib.AlgebraicGeometry.Cohomology.setIntegral_upperSwanIntegrand_biprod`,
  `PaperLib.AlgebraicGeometry.Cohomology.setIntegral_upperSwanIntegrand_add_of_shortExact`,
  `PaperLib.AlgebraicGeometry.Cohomology.setIntegral_upperSwanIntegrand_restrictNormalHom`,
  `PaperLib.AlgebraicGeometry.Cohomology.setIntegral_upperSwanIntegrand_eq_zero_iff`:
  upper-numbering Lebesgue integral representation
  $\int_0^\infty (\dim_\Lambda V - \dim_\Lambda V^{G^u})\,du = \mathrm{Sw}(V)$ together with
  short-exact additivity, inflation invariance, and wild-inertia vanishing.
- `PaperLib.AlgebraicGeometry.Cohomology.curveGalAutCohomologyRep`,
  `PaperLib.AlgebraicGeometry.Cohomology.GaloisSheafCohomology`,
  `PaperLib.AlgebraicGeometry.Cohomology.galoisSheafEulerChar`,
  `PaperLib.AlgebraicGeometry.Cohomology.placeLowerGroup`,
  `PaperLib.AlgebraicGeometry.Cohomology.GaloisCurveCover`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointDropRat`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointSwanRat`,
  `PaperLib.AlgebraicGeometry.Cohomology.openCurveEulerChar`,
  `PaperLib.AlgebraicGeometry.Cohomology.compactlySupportedSheafEulerChar`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointDropRat_nonneg`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointSwanRat_nonneg`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointDropRat_eq_zero_of_unramified`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointSwanRat_eq_zero_of_tame`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointDropRat_id`,
  `PaperLib.AlgebraicGeometry.Cohomology.pointSwanRat_id`:
  equivariant $\ell$-adic sheaf cohomology, finite Galois covers of regular proper curves,
  normalized local place drop and Swan conductors, excision compactly supported Euler
  characteristic, nonnegativity, and unramified/tame/identity vanishing.
-/

public section

open CategoryTheory AlgebraicGeometry MeasureTheory ValuativeRel

universe u v

namespace PaperLib.AlgebraicGeometry.Cohomology

open PaperLib.AlgebraicGeometry.Curves (autMulEquivFunctionField equivPlace)
open scoped PaperLib.AlgebraicGeometry.Curves

/-! ### 1. Local-Field Inertia Drop and Upper-Numbering Swan Integral Formula -/

section LocalConductors

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- **Total inertia drop** $\mathrm{drop}(V) = \dim_\Lambda V - \dim_\Lambda V^{G_0(L/K)} \in
\mathbb{N}$ of $V$ across the inertia subgroup $G_0(L/K)$. -/
noncomputable def tameDrop {Λ : Type*} [Field Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) : ℕ :=
  Module.finrank Λ V -
    Module.finrank Λ
      (Representation.invariants
        (Subgroup.resFDRep (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) V).ρ)

/-- Unramified vanishing characterization: `tameDrop K L V = 0` iff the inertia subgroup
$G_0(L/K)$ acts trivially on $V$. -/
theorem tameDrop_eq_zero_iff {Λ : Type*} [Field Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) :
    tameDrop K L V = 0 ↔
      ∀ σ ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0, V.ρ σ = 1 := by
  have hle :
      Module.finrank Λ
          (Representation.invariants
            (Subgroup.resFDRep
              (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) V).ρ) ≤
        Module.finrank Λ V :=
    Submodule.finrank_le _
  rw [tameDrop, Nat.sub_eq_zero_iff_le,
    ← TauCeti.LocalFieldsRamification.invariants_res_eq_top_iff V]
  constructor
  · intro hge
    exact Submodule.eq_top_of_finrank_eq (le_antisymm hle hge)
  · intro htop
    rw [htop, finrank_top]
    rfl

variable [IsGalois K L]

/-- Decomposition $\mathrm{Art}(V) = \mathrm{drop}(V) + \mathrm{Sw}(V)$ in $\mathbb{N}$. -/
theorem artinConductor_eq_tameDrop_add_swanConductor {Λ : Type*} [Field Λ] [CharZero Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) :
    LocalFieldsRamification.artinConductor K L V =
      tameDrop K L V + LocalFieldsRamification.swanConductor K L V := by
  rw [tameDrop, LocalFieldsRamification.artinConductor_eq_swanConductor_add, Nat.add_comm]

/-- Biproduct additivity of `tameDrop`. -/
@[simp]
theorem tameDrop_biprod {Λ : Type*} [Field Λ] [CharZero Λ]
    (V W : FDRep Λ (L ≃ₐ[K] L)) :
    tameDrop K L (Limits.biprod V W) = tameDrop K L V + tameDrop K L W := by
  have hVW := artinConductor_eq_tameDrop_add_swanConductor K L (Limits.biprod V W)
  have hV := artinConductor_eq_tameDrop_add_swanConductor K L V
  have hW := artinConductor_eq_tameDrop_add_swanConductor K L W
  rw [LocalFieldsRamification.artinConductor_biprod,
    LocalFieldsRamification.swanConductor_biprod] at hVW
  omega

/-- Short-exact additivity of `tameDrop` in characteristic zero. -/
theorem tameDrop_add_of_shortExact {Λ : Type*} [Field Λ] [CharZero Λ]
    {S : ShortComplex (FDRep Λ (L ≃ₐ[K] L))} (hS : S.ShortExact) :
    tameDrop K L S.X₂ = tameDrop K L S.X₁ + tameDrop K L S.X₃ := by
  have h2 := artinConductor_eq_tameDrop_add_swanConductor K L S.X₂
  have h1 := artinConductor_eq_tameDrop_add_swanConductor K L S.X₁
  have h3 := artinConductor_eq_tameDrop_add_swanConductor K L S.X₃
  have hart := LocalFieldsRamification.artinConductor_add_of_shortExact K L hS
  have hsw := LocalFieldsRamification.swanConductor_add_of_shortExact K L hS
  omega

/-- Inflation invariance of `tameDrop` along a Galois intermediate field $E$ of $L/K$. -/
@[simp]
theorem tameDrop_actionRes_restrictNormalHom
    {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [ValuativeExtension K E] [Module.Finite K E] [IsGalois K E]
    [Algebra E L] [ValuativeExtension E L] [Module.Finite E L] [IsScalarTower K E L]
    {Λ : Type*} [Field Λ] [CharZero Λ] (W : FDRep Λ (E ≃ₐ[K] E)) :
    tameDrop K L ((Action.res (FGModuleCat Λ) (AlgEquiv.restrictNormalHom E)).obj W) =
      tameDrop K E W := by
  have hL := artinConductor_eq_tameDrop_add_swanConductor K L
    ((Action.res (FGModuleCat Λ) (AlgEquiv.restrictNormalHom E)).obj W)
  have hE := artinConductor_eq_tameDrop_add_swanConductor K E W
  rw [LocalFieldsRamification.artinConductor_actionRes_restrictNormalHom K E L W,
    LocalFieldsRamification.swanConductor_actionRes_restrictNormalHom K E L W] at hL
  omega

/-- Upper-numbering ramification codimension integrand $u \mapsto \dim_\Lambda(V / V^{G^u(L/K)})$
supported on $u > 0$. -/
noncomputable def upperSwanIntegrand {Λ : Type*} [Field Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) (u : ℝ) : ℝ :=
  if hu : 0 < u then
    (Module.finrank Λ V : ℝ) -
      (Module.finrank Λ
        (Representation.invariants
          (Subgroup.resFDRep
            (TauCeti.LocalFieldsRamification.upperRamificationGroup K L
              ⟨u, Set.mem_Ici.mpr (by linarith)⟩)
            V).ρ) : ℝ)
  else
    0

/-- `upperSwanIntegrand` vanishes on $(-\infty, 0]$. -/
@[simp]
theorem upperSwanIntegrand_of_le_zero {Λ : Type*} [Field Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) {u : ℝ} (hu : u ≤ 0) :
    upperSwanIntegrand K L V u = 0 := by
  rw [upperSwanIntegrand, dite_eq_right (not_lt.mpr hu)]

private noncomputable def herbrandAtNat (m : ℕ) : ℝ :=
  (TauCeti.LocalFieldsRamification.herbrand K L ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ)

private lemma herbrandAtNat_zero : herbrandAtNat K L 0 = 0 := by
  dsimp only [herbrandAtNat]
  have h0 : (⟨((0 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain 0⟩ :
      TauCeti.LocalFieldsRamification.RamificationIndexDomain) = ⟨0, by norm_num⟩ := by
    ext
    simp
  rw [h0, TauCeti.LocalFieldsRamification.herbrand_of_coe_le_zero K L le_rfl]

private lemma herbrandAtNat_mono : Monotone (herbrandAtNat K L) := fun _ _ hab ↦
  (TauCeti.LocalFieldsRamification.herbrand_strictMono K L).monotone
    (Subtype.coe_le_coe.mp (Nat.cast_le.mpr hab))

private lemma herbrandAtNat_sub_succ (i : ℕ) :
    herbrandAtNat K L (i + 1) - herbrandAtNat K L i =
      (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (i + 1 : ℕ)) : ℝ) /
        Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) := by
  rw [herbrandAtNat, herbrandAtNat,
    TauCeti.LocalFieldsRamification.coe_herbrand_of_coe_eq_natCast K L (i + 1) rfl,
    TauCeti.LocalFieldsRamification.coe_herbrand_of_coe_eq_natCast K L i rfl,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1)]
  ring

private lemma upperSwanIntegrand_eq_on_Ioc {Λ : Type*} [Field Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) (i : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioc (herbrandAtNat K L i) (herbrandAtNat K L (i + 1))) :
    upperSwanIntegrand K L V u =
      (Module.finrank Λ V : ℝ) -
        (Module.finrank Λ
          (Representation.invariants
            (Subgroup.resFDRep
              (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (i + 1 : ℕ))
              V).ρ) : ℝ) := by
  have h0_le : 0 ≤ herbrandAtNat K L i := by
    rw [← herbrandAtNat_zero K L]
    exact herbrandAtNat_mono K L (Nat.zero_le i)
  have hu_pos : 0 < u := lt_of_le_of_lt h0_le hu.1
  let v : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
    ⟨u, Set.mem_Ici.mpr (by linarith)⟩
  let iDom : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
    ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩
  let iSuccDom : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
    ⟨(i + 1 : ℕ), Nat.cast_mem_ramificationIndexDomain (i + 1)⟩
  have hlt : iDom < TauCeti.LocalFieldsRamification.inverseHerbrand K L v := by
    rw [← TauCeti.LocalFieldsRamification.herbrandOrderIso_symm_apply, OrderIso.lt_symm_apply,
      TauCeti.LocalFieldsRamification.herbrandOrderIso_apply]
    exact Subtype.mk_lt_mk.mpr hu.1
  have hle : TauCeti.LocalFieldsRamification.inverseHerbrand K L v ≤ iSuccDom := by
    rw [← TauCeti.LocalFieldsRamification.herbrandOrderIso_symm_apply, OrderIso.symm_apply_le,
      TauCeti.LocalFieldsRamification.herbrandOrderIso_apply]
    exact Subtype.coe_le_coe.mp hu.2
  have hgrp :
      TauCeti.LocalFieldsRamification.upperRamificationGroup K L v =
        TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (i + 1 : ℕ) := by
    rw [TauCeti.LocalFieldsRamification.upperRamificationGroup_def]
    refine TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_eq_of_sub_one_lt_of_le K L
      (i := (i + 1 : ℕ)) ?_ ?_
    · have hlt' : (i : ℝ) < (TauCeti.LocalFieldsRamification.inverseHerbrand K L v : ℝ) := hlt
      push_cast
      linarith
    · have hle' :
          (TauCeti.LocalFieldsRamification.inverseHerbrand K L v : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := hle
      exact_mod_cast hle'
  rw [upperSwanIntegrand, dite_eq_left hu_pos]
  change (Module.finrank Λ V : ℝ) -
      (Module.finrank Λ
        (Representation.invariants
          (Subgroup.resFDRep
            (TauCeti.LocalFieldsRamification.upperRamificationGroup K L v) V).ρ) : ℝ) = _
  rw [hgrp]

private lemma upperSwanIntegrand_eq_zero_of_gt {Λ : Type*} [Field Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) {N : ℕ}
    (hN : TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (N + 1 : ℕ) = ⊥)
    {u : ℝ} (hu : herbrandAtNat K L N < u) :
    upperSwanIntegrand K L V u = 0 := by
  have h0_le : 0 ≤ herbrandAtNat K L N := by
    rw [← herbrandAtNat_zero K L]
    exact herbrandAtNat_mono K L (Nat.zero_le N)
  have hu_pos : 0 < u := lt_of_le_of_lt h0_le hu
  let v : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
    ⟨u, Set.mem_Ici.mpr (by linarith)⟩
  let nDom : TauCeti.LocalFieldsRamification.RamificationIndexDomain :=
    ⟨N, Nat.cast_mem_ramificationIndexDomain N⟩
  have hlt : nDom < TauCeti.LocalFieldsRamification.inverseHerbrand K L v := by
    rw [← TauCeti.LocalFieldsRamification.herbrandOrderIso_symm_apply, OrderIso.lt_symm_apply,
      TauCeti.LocalFieldsRamification.herbrandOrderIso_apply]
    exact Subtype.mk_lt_mk.mpr hu
  have hceil :
      ((N + 1 : ℕ) : ℤ) ≤ ⌈(TauCeti.LocalFieldsRamification.inverseHerbrand K L v : ℝ)⌉ := by
    have hlt_ceil :
        (N : ℤ) < ⌈(TauCeti.LocalFieldsRamification.inverseHerbrand K L v : ℝ)⌉ :=
      Int.lt_ceil.mpr hlt
    omega
  have hbot : TauCeti.LocalFieldsRamification.upperRamificationGroup K L v = ⊥ := by
    rw [TauCeti.LocalFieldsRamification.upperRamificationGroup_def,
      TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_def]
    exact eq_bot_iff.mpr
      ((TauCeti.LocalFieldsRamification.lowerRamificationGroup_antitone K L hceil).trans hN.le)
  have htop :
      Representation.invariants
        (Subgroup.resFDRep (TauCeti.LocalFieldsRamification.upperRamificationGroup K L v) V).ρ =
          ⊤ :=
    (TauCeti.LocalFieldsRamification.invariants_res_eq_top_iff V _).mpr fun σ hσ ↦ by
      rw [hbot, Subgroup.mem_bot] at hσ
      subst hσ
      exact map_one V.ρ
  rw [upperSwanIntegrand, dite_eq_left hu_pos]
  change (Module.finrank Λ V : ℝ) -
      (Module.finrank Λ
        (Representation.invariants
          (Subgroup.resFDRep
            (TauCeti.LocalFieldsRamification.upperRamificationGroup K L v) V).ρ) : ℝ) = 0
  have hfin :
      Module.finrank Λ
        ((Subgroup.resFDRep
          (TauCeti.LocalFieldsRamification.upperRamificationGroup K L v) V).V) =
        Module.finrank Λ V := rfl
  rw [htop, finrank_top, hfin, sub_self]

private lemma biUnion_Ioc_herbrandAtNat :
    ∀ N : ℕ, (⋃ i ∈ Finset.range N,
      Set.Ioc (herbrandAtNat K L i) (herbrandAtNat K L (i + 1))) =
        Set.Ioc (0 : ℝ) (herbrandAtNat K L N)
  | 0 => by
      simp [herbrandAtNat_zero]
  | N + 1 => by
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm,
        biUnion_Ioc_herbrandAtNat N]
      exact Set.Ioc_union_Ioc_eq_Ioc
        (by rw [← herbrandAtNat_zero K L]; exact herbrandAtNat_mono K L (Nat.zero_le N))
        (herbrandAtNat_mono K L (Nat.le_succ N))

private lemma pairwise_disjoint_Ioc_herbrandAtNat (N : ℕ) :
    Set.Pairwise (↑(Finset.range N))
      (Function.onFun Disjoint
        fun i ↦ Set.Ioc (herbrandAtNat K L i) (herbrandAtNat K L (i + 1))) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : herbrandAtNat K L (i + 1) ≤ herbrandAtNat K L j :=
      herbrandAtNat_mono K L hlt
    linarith [hxi.2, hxj.1]
  · have hle : herbrandAtNat K L (j + 1) ≤ herbrandAtNat K L i :=
      herbrandAtNat_mono K L hgt
    linarith [hxj.2, hxi.1]

/-- `upperSwanIntegrand K L V` is Bochner integrable over $(0, \infty)$ with respect to Lebesgue
measure. -/
theorem integrableOn_upperSwanIntegrand {Λ : Type*} [Field Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) :
    IntegrableOn (upperSwanIntegrand K L V) (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨N, hN⟩ :=
    TauCeti.LocalFieldsRamification.exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hN1 := hN (N + 1) (Nat.le_succ N)
  have h0_le : 0 ≤ herbrandAtNat K L N := by
    rw [← herbrandAtNat_zero K L]
    exact herbrandAtNat_mono K L (Nat.zero_le N)
  rw [← Set.Ioc_union_Ioi_eq_Ioi h0_le]
  refine IntegrableOn.union ?_ ?_
  · rw [← biUnion_Ioc_herbrandAtNat K L N, integrableOn_finset_iUnion]
    intro i _
    have hconst : IntegrableOn
        (fun _ : ℝ ↦ (Module.finrank Λ V : ℝ) -
          (Module.finrank Λ
            (Representation.invariants
              (Subgroup.resFDRep
                (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (i + 1 : ℕ))
                V).ρ) : ℝ))
        (Set.Ioc (herbrandAtNat K L i) (herbrandAtNat K L (i + 1))) volume :=
      (intervalIntegrable_const (μ := volume)
        (a := herbrandAtNat K L i) (b := herbrandAtNat K L (i + 1))).1
    exact hconst.congr_fun
      (fun u hu ↦ (upperSwanIntegrand_eq_on_Ioc K L V i hu).symm) measurableSet_Ioc
  · exact (integrableOn_zero :
        IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi (herbrandAtNat K L N)) volume).congr_fun
      (fun u hu ↦ (upperSwanIntegrand_eq_zero_of_gt K L V hN1 hu).symm) measurableSet_Ioi

/-- **Upper-Numbering Integral Formula for the Swan Conductor**:
$$\int_0^\infty \bigl(\dim_\Lambda V - \dim_\Lambda V^{G^u(L/K)}\bigr)\,du = \mathrm{Sw}(V).$$ -/
theorem setIntegral_upperSwanIntegrand_eq_swanConductor {Λ : Type*} [Field Λ] [CharZero Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) :
    (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L V u) =
      (LocalFieldsRamification.swanConductor K L V : ℝ) := by
  obtain ⟨N, hN⟩ :=
    TauCeti.LocalFieldsRamification.exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hN1 := hN (N + 1) (Nat.le_succ N)
  have h0_le : 0 ≤ herbrandAtNat K L N := by
    rw [← herbrandAtNat_zero K L]
    exact herbrandAtNat_mono K L (Nat.zero_le N)
  have hint := integrableOn_upperSwanIntegrand K L V
  rw [← Set.Ioc_union_Ioi_eq_Ioi h0_le] at hint ⊢
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (herbrandAtNat K L N))
      (Set.Ioi (herbrandAtNat K L N)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  rw [setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)]
  have htail : (∫ u in Set.Ioi (herbrandAtNat K L N), upperSwanIntegrand K L V u) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      upperSwanIntegrand_eq_zero_of_gt K L V hN1 hu]
    simp
  rw [htail, add_zero, ← biUnion_Ioc_herbrandAtNat K L N,
    integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
      (pairwise_disjoint_Ioc_herbrandAtNat K L N) fun i hi ↦
        (hint.mono_set Set.subset_union_left).mono_set (by
          rw [← biUnion_Ioc_herbrandAtNat K L N]
          exact fun x hx ↦ Set.mem_biUnion hi hx)]
  have hstep : ∀ i ∈ Finset.range N,
      (∫ u in Set.Ioc (herbrandAtNat K L i) (herbrandAtNat K L (i + 1)),
        upperSwanIntegrand K L V u) =
      (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (i + 1 : ℕ)) : ℝ) /
        (Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0) : ℝ) *
        ((Module.finrank Λ V : ℝ) -
          (Module.finrank Λ
            (Representation.invariants
              (Subgroup.resFDRep
                (TauCeti.LocalFieldsRamification.lowerRamificationGroup K L (i + 1 : ℕ))
                V).ρ) : ℝ)) := by
    intro i _
    rw [setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
      upperSwanIntegrand_eq_on_Ioc K L V i hu,
      ← intervalIntegral.integral_of_le (herbrandAtNat_mono K L (Nat.le_succ i)),
      intervalIntegral.integral_const, smul_eq_mul, herbrandAtNat_sub_succ]
  rw [Finset.sum_congr rfl hstep,
    LocalFieldsRamification.natCast_swanConductor,
    TauCeti.LocalFieldsRamification.swanConductorRat_eq_sum_range K L V hN1]
  push_cast
  rfl

/-- Biproduct additivity of the upper-numbering Swan Lebesgue integral. -/
theorem setIntegral_upperSwanIntegrand_biprod {Λ : Type*} [Field Λ] [CharZero Λ]
    (V W : FDRep Λ (L ≃ₐ[K] L)) :
    (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L (Limits.biprod V W) u) =
      (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L V u) +
        (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L W u) := by
  rw [setIntegral_upperSwanIntegrand_eq_swanConductor,
    setIntegral_upperSwanIntegrand_eq_swanConductor,
    setIntegral_upperSwanIntegrand_eq_swanConductor,
    LocalFieldsRamification.swanConductor_biprod, Nat.cast_add]

/-- Short-exact additivity of the upper-numbering Swan Lebesgue integral. -/
theorem setIntegral_upperSwanIntegrand_add_of_shortExact {Λ : Type*} [Field Λ] [CharZero Λ]
    {S : ShortComplex (FDRep Λ (L ≃ₐ[K] L))} (hS : S.ShortExact) :
    (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L S.X₂ u) =
      (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L S.X₁ u) +
        (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L S.X₃ u) := by
  rw [setIntegral_upperSwanIntegrand_eq_swanConductor,
    setIntegral_upperSwanIntegrand_eq_swanConductor,
    setIntegral_upperSwanIntegrand_eq_swanConductor,
    LocalFieldsRamification.swanConductor_add_of_shortExact K L hS, Nat.cast_add]

/-- Inflation invariance of the upper-numbering Swan Lebesgue integral along a Galois intermediate
field $E$ of $L/K$. -/
theorem setIntegral_upperSwanIntegrand_restrictNormalHom
    {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra K E] [ValuativeExtension K E] [Module.Finite K E] [IsGalois K E]
    [Algebra E L] [ValuativeExtension E L] [Module.Finite E L] [IsScalarTower K E L]
    {Λ : Type*} [Field Λ] [CharZero Λ] (W : FDRep Λ (E ≃ₐ[K] E)) :
    (∫ u in Set.Ioi (0 : ℝ),
        upperSwanIntegrand K L
          ((Action.res (FGModuleCat Λ) (AlgEquiv.restrictNormalHom E)).obj W) u) =
      (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K E W u) := by
  rw [setIntegral_upperSwanIntegrand_eq_swanConductor,
    setIntegral_upperSwanIntegrand_eq_swanConductor,
    LocalFieldsRamification.swanConductor_actionRes_restrictNormalHom K E L W]

/-- Tame vanishing characterization for the upper-numbering Swan Lebesgue integral:
$\int_0^\infty \nu_V(u)\,du = 0$ iff wild inertia $G_1(L/K)$ acts trivially on $V$. -/
theorem setIntegral_upperSwanIntegrand_eq_zero_iff {Λ : Type*} [Field Λ] [CharZero Λ]
    (V : FDRep Λ (L ≃ₐ[K] L)) :
    (∫ u in Set.Ioi (0 : ℝ), upperSwanIntegrand K L V u) = 0 ↔
      ∀ σ ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 1, V.ρ σ = 1 := by
  rw [setIntegral_upperSwanIntegrand_eq_swanConductor, Nat.cast_eq_zero,
    LocalFieldsRamification.swanConductor_eq_zero_iff]

end LocalConductors

/-! ### 2. Equivariant Curve Cohomology and Local Place Conductors -/

section CurveSheafConductors

/-- Natural action of $\mathrm{Gal}(k(Y)/k(C))$ on $H^n(Y, \overline{\mathbb{Q}}_\ell)$ for a
Galois cover of regular proper curves $Y \to C$ over $k$. -/
noncomputable def curveGalAutCohomologyRep {k : Type u} [Field k]
    (Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    [IsScalarTower k C.toScheme.functionField Y.toScheme.functionField]
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField)
      (Y.toScheme.EllAdicCohomologyAlgClosed ℓ n) where
  toFun σ :=
    Scheme.Hom.ellAdicCohomologyAlgClosedPullback
      ((autMulEquivFunctionField Y).symm (σ.restrictScalars k)).asIso.inv.hom ℓ n
  map_one' := by
    have h1 : (1 : Y.toScheme.functionField ≃ₐ[C.toScheme.functionField]
        Y.toScheme.functionField).restrictScalars k = 1 :=
      map_one (AlgEquiv.restrictScalarsHom (S := C.toScheme.functionField)
        (A := Y.toScheme.functionField) k)
    rw [h1, map_one, Aut.one_asIso, Iso.refl_inv,
      TauCeti.AlgebraicGeometry.RegularProperCurveCat.id_hom]
    exact Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id Y.toScheme ℓ n
  map_mul' σ₁ σ₂ := by
    have hmul : (σ₁ * σ₂).restrictScalars k = σ₁.restrictScalars k * σ₂.restrictScalars k :=
      map_mul (AlgEquiv.restrictScalarsHom (S := C.toScheme.functionField)
        (A := Y.toScheme.functionField) k) σ₁ σ₂
    rw [hmul, map_mul, Aut.mul_asIso, Iso.trans_inv,
      TauCeti.AlgebraicGeometry.RegularProperCurveCat.comp_hom]
    exact Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp _ _ ℓ n

/-- Equivariant global $\ell$-adic sheaf cohomology $H^n(C, j_* \mathcal{F}_\rho) =
\bigl(H^n(Y, \overline{\mathbb{Q}}_\ell) \otimes_{\overline{\mathbb{Q}}_\ell} V\bigr)^G$ attached
to a $\mathrm{Gal}(k(Y)/k(C))$-representation $\rho$ on $V$. -/
noncomputable abbrev GaloisSheafCohomology {k : Type u} [Field k]
    (Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    [IsScalarTower k C.toScheme.functionField Y.toScheme.functionField]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (n : ℕ) : Type (max (u + 1) v) :=
  Representation.invariants (Representation.tprod (curveGalAutCohomologyRep Y C ℓ n) ρ)

/-- Global Euler–Poincaré characteristic $\chi(C, j_* \mathcal{F}_\rho) = \sum_{n=0}^2 (-1)^n
\dim_{\overline{\mathbb{Q}}_\ell} H^n(C, j_* \mathcal{F}_\rho)$. -/
noncomputable def galoisSheafEulerChar {k : Type u} [Field k]
    (Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    [IsScalarTower k C.toScheme.functionField Y.toScheme.functionField]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V) : ℤ :=
  ∑ n : Fin 3,
    (-1 : ℤ) ^ n.1 *
      (Module.finrank (AlgebraicClosure ℚ_[ℓ]) (GaloisSheafCohomology Y C ρ n.1) : ℤ)

/-- Image in $\mathrm{Gal}(k(Y)/k(C))$ of the $i$-th lower ramification group at a closed point
$y \in Y$. -/
noncomputable def placeLowerGroup {k : Type u} [Field k]
    (Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (y : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y.toScheme) (i : ℕ) :
    Subgroup (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) :=
  (TauCeti.Place.ramificationGroup C.toScheme.functionField (equivPlace Y y) i).map
    ((equivPlace Y y).integers.decompositionSubgroup C.toScheme.functionField).subtype

/-- A finite Galois cover $\pi : Y \to C$ of regular proper curves over $k$, equipping a dominant
curve morphism with compatibility between the function-field algebra structure and $\pi^*$ together
with `IsGalois k(C) k(Y)`. -/
structure GaloisCurveCover {k : Type u} [Field k]
    (Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    [Algebra C.toScheme.functionField Y.toScheme.functionField] where
  /-- The underlying finite dominant morphism of regular proper curves. -/
  hom : Y ⟶ C
  /-- Compatibility of `algebraMap k(C) k(Y)` with function-field pullback along `hom`. -/
  algebraMap_eq : ∀ z, algebraMap C.toScheme.functionField Y.toScheme.functionField z =
    hom.hom.functionFieldAlgHom k z
  /-- The function-field extension `k(Y)/k(C)` is Galois. -/
  isGalois : IsGalois C.toScheme.functionField Y.toScheme.functionField

namespace GaloisCurveCover

/-- The identity morphism on a regular proper curve `C` is a degree-`1` Galois cover. -/
def id {k : Type u} [Field k] (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k) :
    GaloisCurveCover C C where
  hom := 𝟙 C
  algebraMap_eq z := by
    rw [PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id, AlgHom.id_apply]
    rfl
  isGalois := inferInstance

/-- Compatibility of `π.hom` with `algebraMap` yields `IsScalarTower k k(C) k(Y)`. -/
theorem isScalarTower {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C) :
    IsScalarTower k C.toScheme.functionField Y.toScheme.functionField :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [π.algebraMap_eq, AlgHom.commutes]

/-- The function-field degree `[k(Y) : k(C)]` equals `Hom.degree π.hom`. -/
theorem finrank_eq_degree {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C) :
    Module.finrank C.toScheme.functionField Y.toScheme.functionField =
      PaperLib.AlgebraicGeometry.Curves.Hom.degree π.hom :=
  (PaperLib.AlgebraicGeometry.Curves.Hom.degree_eq_finrank π.hom π.algebraMap_eq).symm

/-- For a `GaloisCurveCover`, `k(Y)` is finite-dimensional over `k(C)`. -/
theorem finiteDimensional {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C) :
    FiniteDimensional C.toScheme.functionField Y.toScheme.functionField :=
  Module.finite_of_finrank_pos
    (π.finrank_eq_degree.symm ▸ PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos π.hom)

/-- The cardinality of `Gal(k(Y)/k(C))` equals the curve-morphism degree `Hom.degree π.hom`. -/
theorem natCard_gal_eq_degree {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C) :
    Nat.card (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) =
      PaperLib.AlgebraicGeometry.Curves.Hom.degree π.hom := by
  have := π.isGalois
  have := π.finiteDimensional
  rw [IsGalois.card_aut_eq_finrank C.toScheme.functionField Y.toScheme.functionField,
    π.finrank_eq_degree]

/-- The Galois group `Gal(k(Y)/k(C))` of a `GaloisCurveCover` has positive cardinality. -/
theorem natCard_gal_pos {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C) :
    0 < Nat.card (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField]
      Y.toScheme.functionField) :=
  π.natCard_gal_eq_degree.symm ▸ PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos π.hom

end GaloisCurveCover

/-- Local inertia drop $\mathrm{drop}_x(\mathcal{F}_\rho) \in \mathbb{Q}$ at a closed point $x$ of
$C$, normalized across the Galois fiber $\pi^{-1}(x)$. -/
noncomputable def pointDropRat {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme) : ℚ :=
  ∑ᶠ y : {y : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y.toScheme //
      π.hom.hom (y : Y.toScheme) = (x : C.toScheme)},
    (Nat.card (placeLowerGroup Y C y.1 0) : ℚ) /
      (Nat.card (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField]
        Y.toScheme.functionField) : ℚ) *
      ((Module.finrank (AlgebraicClosure ℚ_[ℓ]) V : ℚ) -
        (Module.finrank (AlgebraicClosure ℚ_[ℓ])
          (Representation.invariants (ρ.comp (placeLowerGroup Y C y.1 0).subtype)) : ℚ))

/-- Local Swan conductor $\mathrm{Sw}_x(\mathcal{F}_\rho) \in \mathbb{Q}$ at a closed point $x$ of
$C$, summed over positive lower ramification indices across $\pi^{-1}(x)$. -/
noncomputable def pointSwanRat {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme) : ℚ :=
  ∑ᶠ y : {y : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y.toScheme //
      π.hom.hom (y : Y.toScheme) = (x : C.toScheme)},
    ∑ᶠ i : ℕ,
      (Nat.card (placeLowerGroup Y C y.1 (i + 1)) : ℚ) /
        (Nat.card (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField]
          Y.toScheme.functionField) : ℚ) *
        ((Module.finrank (AlgebraicClosure ℚ_[ℓ]) V : ℚ) -
          (Module.finrank (AlgebraicClosure ℚ_[ℓ])
            (Representation.invariants (ρ.comp (placeLowerGroup Y C y.1 (i + 1)).subtype)) : ℚ))

/-- Compactly supported Euler characteristic $\chi_c(C \setminus S) = 2 - 2g(C) - |S|$ of the
punctured curve $U = C \setminus S$. -/
noncomputable def openCurveEulerChar (k : Type u) [Field k]
    (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    (S : Finset (TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme)) : ℤ :=
  2 - 2 * (C.toScheme.genus k : ℤ) - (S.card : ℤ)

/-- Excision compactly supported sheaf Euler characteristic
$\chi_c(C \setminus S, \mathcal{F}_\rho) = \chi(C, j_* \mathcal{F}_\rho) - \sum_{x \in S}
\bigl(\dim V - \mathrm{drop}_x(\mathcal{F}_\rho)\bigr)$ in $\mathbb{Q}$. -/
noncomputable def compactlySupportedSheafEulerChar {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (S : Finset (TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme)) : ℚ :=
  have := π.isScalarTower
  (galoisSheafEulerChar Y C ρ : ℚ) -
    ∑ x ∈ S, ((Module.finrank (AlgebraicClosure ℚ_[ℓ]) V : ℚ) - pointDropRat π ρ x)

/-- On an empty boundary $S = \emptyset$, `compactlySupportedSheafEulerChar` reduces to the global
sheaf Euler characteristic `galoisSheafEulerChar`. -/
@[simp]
theorem compactlySupportedSheafEulerChar_empty {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V) :
    have := π.isScalarTower
    compactlySupportedSheafEulerChar π ρ ∅ = (galoisSheafEulerChar Y C ρ : ℚ) := by
  simp [compactlySupportedSheafEulerChar]

/-- Nonnegativity of `pointDropRat` for any finite-dimensional representation $V$. -/
theorem pointDropRat_nonneg {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    [FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme) :
    0 ≤ pointDropRat π ρ x := by
  rw [pointDropRat]
  refine finsum_nonneg fun y ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  exact sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _))

/-- Nonnegativity of `pointSwanRat` for any finite-dimensional representation $V$. -/
theorem pointSwanRat_nonneg {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    [FiniteDimensional (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme) :
    0 ≤ pointSwanRat π ρ x := by
  rw [pointSwanRat]
  refine finsum_nonneg fun y ↦ finsum_nonneg fun i ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  exact sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _))

/-- **Unramified Vanishing of the Local Place Inertia Drop**: if every inertia subgroup
$G_{y, 0}$ above a closed point $x \in C$ acts trivially on $V$, then
$\mathrm{drop}_x(\mathcal{F}_\rho) = 0$. -/
theorem pointDropRat_eq_zero_of_unramified
    {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme)
    (hunram : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y.toScheme,
      π.hom.hom (y : Y.toScheme) = (x : C.toScheme) →
        ∀ σ ∈ placeLowerGroup Y C y 0, ρ σ = 1) :
    pointDropRat π ρ x = 0 := by
  rw [pointDropRat]
  refine finsum_eq_zero_of_forall_eq_zero fun y ↦ ?_
  have htop :
      Representation.invariants (ρ.comp (placeLowerGroup Y C y.1 0).subtype) = ⊤ := by
    ext v
    simp only [Representation.mem_invariants, Submodule.mem_top, iff_true, MonoidHom.comp_apply,
      Subgroup.coe_subtype]
    intro ⟨σ, hσ⟩
    exact LinearMap.congr_fun (hunram y.1 y.2 σ hσ) v
  rw [htop, finrank_top, sub_self, mul_zero]

/-- **Tame Vanishing of the Local Place Swan Conductor**: if every higher lower ramification
subgroup $G_{y, i + 1}$ above a closed point $x \in C$ acts trivially on $V$, then
$\mathrm{Sw}_x(\mathcal{F}_\rho) = 0$. -/
theorem pointSwanRat_eq_zero_of_tame
    {k : Type u} [Field k]
    {Y C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k}
    [Algebra C.toScheme.functionField Y.toScheme.functionField]
    (π : GaloisCurveCover Y C)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (Y.toScheme.functionField ≃ₐ[C.toScheme.functionField] Y.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme)
    (htame : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint Y.toScheme,
      π.hom.hom (y : Y.toScheme) = (x : C.toScheme) →
        ∀ (i : ℕ), ∀ σ ∈ placeLowerGroup Y C y (i + 1), ρ σ = 1) :
    pointSwanRat π ρ x = 0 := by
  rw [pointSwanRat]
  refine finsum_eq_zero_of_forall_eq_zero fun y ↦ finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
  have htop :
      Representation.invariants (ρ.comp (placeLowerGroup Y C y.1 (i + 1)).subtype) = ⊤ := by
    ext v
    simp only [Representation.mem_invariants, Submodule.mem_top, iff_true, MonoidHom.comp_apply,
      Subgroup.coe_subtype]
    intro ⟨σ, hσ⟩
    exact LinearMap.congr_fun (htame y.1 y.2 i σ hσ) v
  rw [htop, finrank_top, sub_self, mul_zero]

/-- On the trivial degree-$1$ cover `GaloisCurveCover.id C`, every local inertia drop vanishes. -/
@[simp]
theorem pointDropRat_id
    {k : Type u} [Field k] (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (C.toScheme.functionField ≃ₐ[C.toScheme.functionField] C.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme) :
    pointDropRat (GaloisCurveCover.id C) ρ x = 0 :=
  pointDropRat_eq_zero_of_unramified (GaloisCurveCover.id C) ρ x fun _ _ σ _ ↦ by
    have hσ : σ = 1 := AlgEquiv.ext fun z ↦ σ.commutes z
    rw [hσ, map_one]

/-- On the trivial degree-$1$ cover `GaloisCurveCover.id C`, every local Swan conductor vanishes. -/
@[simp]
theorem pointSwanRat_id
    {k : Type u} [Field k] (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V] [Module (AlgebraicClosure ℚ_[ℓ]) V]
    (ρ : Representation (AlgebraicClosure ℚ_[ℓ])
      (C.toScheme.functionField ≃ₐ[C.toScheme.functionField] C.toScheme.functionField) V)
    (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint C.toScheme) :
    pointSwanRat (GaloisCurveCover.id C) ρ x = 0 :=
  pointSwanRat_eq_zero_of_tame (GaloisCurveCover.id C) ρ x fun _ _ _ σ _ ↦ by
    have hσ : σ = 1 := AlgEquiv.ext fun z ↦ σ.commutes z
    rw [hσ, map_one]

end CurveSheafConductors

end PaperLib.AlgebraicGeometry.Cohomology
