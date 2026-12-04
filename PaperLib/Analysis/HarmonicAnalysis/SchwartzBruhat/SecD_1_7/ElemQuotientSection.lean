/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemHom
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.WeilQuotient
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Bases
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Affine-Linear Sections and Kernel Weight Integrability on Elementary Models

This module constructs an affine-linear smooth right inverse section (`ElemQuotientSection`,
`buildElemQuotientSection`) for any continuous, open, surjective homomorphism between elementary
abelian Lie models, and establishes uniform inverse-polynomial weight integrability along the
closed kernel (`uniform_kernel_ball_measure_bound`, `uniform_kernel_weight_integrable`).

## Main declarations

- `SchwartzBruhat.toContElem_zero`, `SchwartzBruhat.toContElem_add`,
  `SchwartzBruhat.toContElem_sub`, `SchwartzBruhat.liftElem`,
  `SchwartzBruhat.toContElem_liftElem`, `SchwartzBruhat.borelSpace_elemAbelianModel`,
  `SchwartzBruhat.secondCountable_sub`, `SchwartzBruhat.ker_isClosed`
- `SchwartzBruhat.ElemQuotientSection`, `SchwartzBruhat.buildElemQuotientSection`
- `SchwartzBruhat.uniform_kernel_ball_measure_bound`
- `SchwartzBruhat.uniform_kernel_weight_integrable`
- `SchwartzBruhat.continuous_iteratedFDeriv_fiber`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Complex
open scoped BigOperators ContDiff ENNReal NNReal Real

namespace SchwartzBruhat

/-! ### 1. Affine-linear section for open surjections between elementary abelian Lie models -/

section AffineSection

/-- Covering coordinates of `0` map to `0`. -/
theorem toContElem_zero {n m r : ℕ} {F : Type*} [AddCommGroup F] :
    toContElem (0 : ContPart n m) (0 : Fin r → ℤ) (0 : F) = 0 := by
  ext <;> rfl

/-- Covering coordinates commute with addition. -/
theorem toContElem_add {n m r : ℕ} {F : Type*} [AddCommGroup F]
    (p₁ p₂ : ContPart n m) (z₁ z₂ : Fin r → ℤ) (a₁ a₂ : F) :
    toContElem (p₁ + p₂) (z₁ + z₂) (a₁ + a₂) =
      toContElem p₁ z₁ a₁ + toContElem p₂ z₂ a₂ := by
  ext j
  · rfl
  · change (((p₁.2 j + p₂.2 j : ℝ) : UnitAddCircle)) =
      (p₁.2 j : UnitAddCircle) + (p₂.2 j : UnitAddCircle)
    rw [QuotientAddGroup.mk_add]
  · rfl
  · rfl

/-- Covering coordinates commute with subtraction. -/
theorem toContElem_sub {n m r : ℕ} {F : Type*} [AddCommGroup F]
    (p₁ p₂ : ContPart n m) (z₁ z₂ : Fin r → ℤ) (a₁ a₂ : F) :
    toContElem (p₁ - p₂) (z₁ - z₂) (a₁ - a₂) =
      toContElem p₁ z₁ a₁ - toContElem p₂ z₂ a₂ := by
  ext j
  · rfl
  · change (((p₁.2 j - p₂.2 j : ℝ) : UnitAddCircle)) =
      (p₁.2 j : UnitAddCircle) - (p₂.2 j : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub]
  · rfl
  · rfl

/-- Canonical fundamental-domain representative of `x` in covering coordinates. -/
def liftElem {n m r : ℕ} {F : Type*} (x : ElemLieModel n m r F) : ContPart n m :=
  (x.1, (EuclideanSpace.equiv (Fin m) ℝ).symm
    (fun j ↦ (AddCircle.equivIco (1 : ℝ) 0 (x.2.1 j) : ℝ)))

/-- Projection of `liftElem x` recovers `x`. -/
theorem toContElem_liftElem {n m r : ℕ} {F : Type*} (x : ElemLieModel n m r F) :
    toContElem (liftElem x) x.2.2.1 x.2.2.2 = x := by
  ext j
  · rfl
  · exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x.2.1 j)
  · rfl
  · rfl

/-- Borel space structure on `ElemLieModel n m r F`. -/
theorem borelSpace_elemAbelianModel (n m r : ℕ) (F : Type*)
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] :
    BorelSpace (ElemLieModel n m r F) := by
  let _ : BorelSpace (UnitAddTorus (Fin m) × (Fin r → ℤ) × F) := inferInstance
  let _ : BorelSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
  exact Prod.borelSpace

/-- Subsets of `ElemLieModel n m r F` are second-countable when `F` is. -/
theorem secondCountable_sub {n m r : ℕ} {F : Type*}
    [TopologicalSpace F] [SecondCountableTopology F] (S : Set (ElemLieModel n m r F)) :
    SecondCountableTopology S := by
  have _ : SecondCountableTopology (ElemLieModel n m r F) := inferInstance
  exact TopologicalSpace.Subtype.secondCountableTopology S

private lemma linearMap_surjective_of_lattice_covers {n₁ m₁ n₂ m₂ : ℕ}
    (L : ContPart n₁ m₁ →L[ℝ] ContPart n₂ m₂)
    (hcov : ∀ p₂ : ContPart n₂ m₂, ∃ (p₁ : ContPart n₁ m₁) (k : Fin m₂ → ℤ),
      p₂ = L p₁ + (0, (EuclideanSpace.equiv (Fin m₂) ℝ).symm (fun j ↦ (k j : ℝ)))) :
    Function.Surjective L := by
  let S : Submodule ℝ (ContPart n₂ m₂) := LinearMap.range (L : ContPart n₁ m₁ →ₗ[ℝ] ContPart n₂ m₂)
  by_contra hns
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ hns fun y ↦ by
    have hy : y ∈ S := by rw [htop]; trivial
    simpa [S] using hy
  have hS_closed : IsClosed (S : Set (ContPart n₂ m₂)) := S.isClosed_of_finiteDimensional
  have hS_int : interior (S : Set (ContPart n₂ m₂)) = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
    apply hS_ne_top; rw [eq_top_iff]; intro w _
    by_cases hw : w = 0
    · rw [hw]; exact S.zero_mem
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      set t : ℝ := ε / (2 * ‖w‖)
      have ht_pos : 0 < t := div_pos hε (by positivity)
      have hvw : v + t • w ∈ Metric.ball v ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have : t * ‖w‖ = ε / 2 := by dsimp [t]; field_simp [hw_pos.ne']
        linarith
      have h3 : t • w ∈ S := by
        simpa using S.sub_mem (hball.trans interior_subset hvw) (interior_subset hv)
      simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using S.smul_mem t⁻¹ h3
  let t : (Fin m₂ → ℤ) → ContPart n₂ m₂ := fun k ↦
    (0, (EuclideanSpace.equiv (Fin m₂) ℝ).symm (fun j ↦ (k j : ℝ)))
  let U : (Fin m₂ → ℤ) → Set (ContPart n₂ m₂) := fun k ↦
    ((Homeomorph.addLeft (t k)) '' (S : Set (ContPart n₂ m₂)))ᶜ
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦
    isOpen_compl_iff.2 ((Homeomorph.addLeft (t k)).isClosedMap _ hS_closed)
  have hU_dense : ∀ k, Dense (U k) := fun k ↦ by
    rw [dense_iff_closure_eq, ← compl_empty, ← compl_inj_iff, compl_compl, ← interior_compl,
      compl_compl, ← (Homeomorph.addLeft (t k)).image_interior]
    simp [hS_int]
  obtain ⟨y, hy⟩ := (dense_iInter_of_isOpen hU_open hU_dense).nonempty
  obtain ⟨p₁, k, hpk⟩ := hcov y
  refine Set.mem_iInter.1 hy k ⟨L p₁, ⟨p₁, rfl⟩, ?_⟩
  change t k + L p₁ = y; rw [add_comm]; exact hpk.symm

/-- Affine-linear continuous cross-section data for an open surjection `q`. -/
structure ElemQuotientSection {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂) where
  /-- Linear part of the covering map of `q`. -/
  L : ContPart n₁ m₁ →L[ℝ] ContPart n₂ m₂
  /-- Translational offset of the covering map of `q`. -/
  c : (Fin r₁ → ℤ) × F₁ → ContPart n₂ m₂
  /-- Discrete-part homomorphism induced by `q`. -/
  d : (Fin r₁ → ℤ) × F₁ →+ (Fin r₂ → ℤ) × F₂
  /-- Linear weight distortion constant for `q`. -/
  cQuotient : ℝ
  /-- Weight constant `cQuotient` is at least `1`. -/
  hC_q : 1 ≤ cQuotient
  /-- Affine lift formula for `q`. -/
  hLift : ∀ p z a, q (toContElem p z a) = toContElem (L p + c (z, a)) (d (z, a)).1 (d (z, a)).2
  /-- Weight bound along the affine lift of `q`. -/
  hWeight : ∀ p z a, elemWeight (L p + c (z, a)).1 (d (z, a)).1 ≤ cQuotient * elemWeight p.1 z
  /-- Continuous `ℝ`-linear right inverse of `L`. -/
  s : ContPart n₂ m₂ →L[ℝ] ContPart n₁ m₁
  /-- Right-inverse identity `L ∘ s = id`. -/
  hLs : ∀ p₂, L (s p₂) = p₂
  /-- Right-inverse selection on the discrete coordinates. -/
  σD : (Fin r₂ → ℤ) × F₂ → (Fin r₁ → ℤ) × F₁
  /-- Right-inverse identity `d ∘ σD = id`. -/
  hdσ : ∀ za₂, d (σD za₂) = za₂
  /-- Covering offset along `σD`. -/
  p₀ : (Fin r₂ → ℤ) × F₂ → ContPart n₁ m₁
  /-- Linear weight growth constant for the section. -/
  cSection : ℝ
  /-- Section weight constant `cSection` is at least `1`. -/
  hC_sec : 1 ≤ cSection
  /-- Affine-linear section from covering coordinates of the codomain to the domain. -/
  sec : ContPart n₂ m₂ → (Fin r₂ → ℤ) → F₂ → ElemLieModel n₁ m₁ r₁ F₁
  /-- Explicit affine formula for `sec`. -/
  hSec_def : ∀ p₂ z₂ a₂,
    sec p₂ z₂ a₂ = toContElem (s p₂ + p₀ (z₂, a₂)) (σD (z₂, a₂)).1 (σD (z₂, a₂)).2
  /-- Value of `sec` on zero discrete coordinates. -/
  hSec_zero : ∀ p₂, sec p₂ 0 0 = toContElem (s p₂) 0 0
  /-- Right-inverse identity `q (sec p₂ z₂ a₂) = toContElem p₂ z₂ a₂`. -/
  hSec_eq : ∀ p₂ z₂ a₂, q (sec p₂ z₂ a₂) = toContElem p₂ z₂ a₂
  /-- Weight control along `sec`. -/
  hSec_weight : ∀ p₂ z₂ a₂,
    elemWeight (s p₂ + p₀ (z₂, a₂)).1 (σD (z₂, a₂)).1 ≤
      cSection * (elemWeight p₂.1 z₂ + ‖p₂.2‖)

/-- Existence of an affine-linear cross-section for any open surjection `q`. -/
theorem buildElemQuotientSection {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q) :
    Nonempty (ElemQuotientSection q) := by
  classical
  obtain ⟨L, c, dFun, C_q, hC_q, hLift, hWeight⟩ := elemAbelianModel_hom_affine_lift q
  have hc0_part : toContElem (c (0, 0)) (dFun (0, 0)).1 (dFun (0, 0)).2 = 0 := by
    have h0 := (hLift 0 0 0).symm
    rwa [toContElem_zero, map_zero, map_zero, zero_add] at h0
  have hd0 : dFun (0, 0) = (0, 0) :=
    Prod.ext (congrArg (fun x ↦ x.2.2.1) hc0_part) (congrArg (fun x ↦ x.2.2.2) hc0_part)
  have hc0_fst : (c (0, 0)).1 = 0 := congrArg Prod.fst hc0_part
  have hc0_snd : (fun j ↦ ((c (0, 0)).2 j : UnitAddCircle)) = 0 :=
    congrArg (fun x ↦ x.2.1) hc0_part
  have hq0_lift : ∀ p : ContPart n₁ m₁, q (toContElem p 0 0) = toContElem (L p) 0 0 := fun p ↦ by
    rw [hLift, hd0]; ext j
    · change (L p).1 j + (c (0, 0)).1 j = (L p).1 j; rw [hc0_fst]; simp
    · change (((L p).2 j + (c (0, 0)).2 j : ℝ) : UnitAddCircle) = (((L p).2 j : ℝ) : UnitAddCircle)
      rw [QuotientAddGroup.mk_add, congrFun hc0_snd j]; simp
    · rfl
    · rfl
  have hd_add : ∀ za₁ za₂ : (Fin r₁ → ℤ) × F₁, dFun (za₁ + za₂) = dFun za₁ + dFun za₂ := by
    rintro ⟨z₁, a₁⟩ ⟨z₂, a₂⟩
    have h1 := hLift 0 (z₁ + z₂) (a₁ + a₂)
    rw [show toContElem 0 (z₁ + z₂) (a₁ + a₂) = toContElem 0 z₁ a₁ + toContElem 0 z₂ a₂ by
      rw [← toContElem_add, zero_add], map_add, hLift, hLift, map_zero, zero_add,
      ← toContElem_add] at h1
    exact Prod.ext (congrArg (fun x ↦ x.2.2.1) h1).symm (congrArg (fun x ↦ x.2.2.2) h1).symm
  let d : (Fin r₁ → ℤ) × F₁ →+ (Fin r₂ → ℤ) × F₂ :=
    { toFun := dFun, map_zero' := hd0, map_add' := hd_add }
  have hd_surj : Function.Surjective d := by
    rintro ⟨z₂, a₂⟩
    obtain ⟨x, hx⟩ := hq_surj (toContElem 0 z₂ a₂)
    rw [← toContElem_liftElem x, hLift] at hx
    exact ⟨(x.2.2.1, x.2.2.2), Prod.ext (congrArg (fun u ↦ u.2.2.1) hx)
      (congrArg (fun u ↦ u.2.2.2) hx)⟩
  let A₀ : Set (ElemLieModel n₁ m₁ r₁ F₁) := {x | x.2.2 = (0, 0)}
  have hA₀_open : IsOpen A₀ :=
    (isOpen_discrete ({(0, (0 : F₁))} : Set ((Fin r₁ → ℤ) × F₁))).preimage
      (continuous_snd.comp continuous_snd)
  let eQ₀ : EuclideanSpace ℝ (Fin n₂) × UnitAddTorus (Fin m₂) →+
      ElemLieModel n₂ m₂ r₂ F₂ :=
    { toFun := fun u ↦ (u.1, u.2, 0, 0), map_zero' := rfl,
      map_add' := fun _ _ ↦ by ext <;> simp }
  have hpre_open : IsOpen (eQ₀ ⁻¹' (q '' A₀)) :=
    (hq_open _ hA₀_open).preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  let hpre_sub : AddSubgroup (EuclideanSpace ℝ (Fin n₂) × UnitAddTorus (Fin m₂)) :=
    { carrier := eQ₀ ⁻¹' (q '' A₀), zero_mem' := ⟨0, rfl, map_zero q⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, hqx₁⟩ ⟨x₂, hx₂, hqx₂⟩
        refine ⟨x₁ + x₂, ?_, by rw [map_add, hqx₁, hqx₂, map_add]⟩
        change x₁.2.2 + x₂.2.2 = (0, 0); rw [hx₁, hx₂]; simp
      neg_mem' := by
        rintro _ ⟨x, hx, hqx⟩
        refine ⟨-x, ?_, by rw [map_neg, hqx, map_neg]⟩
        change -x.2.2 = (0, 0); rw [hx]; simp }
  have hpre_univ : (hpre_sub : Set (EuclideanSpace ℝ (Fin n₂) × UnitAddTorus (Fin m₂))) =
      Set.univ :=
    IsClopen.eq_univ (α := EuclideanSpace ℝ (Fin n₂) × UnitAddTorus (Fin m₂))
      ⟨hpre_sub.isClosed_of_isOpen hpre_open, hpre_open⟩ ⟨0, ⟨0, rfl, map_zero q⟩⟩
  have hL_surj : Function.Surjective L := by
    refine linearMap_surjective_of_lattice_covers L fun p₂ ↦ ?_
    have hmem : (p₂.1, fun j ↦ (p₂.2 j : UnitAddCircle)) ∈ (hpre_sub : Set _) :=
      hpre_univ ▸ Set.mem_univ _
    obtain ⟨x₁, hx₁, hqx₁⟩ := hmem
    have hx₁' : toContElem (liftElem x₁) 0 0 = x₁ := by
      have hz := congrArg Prod.fst hx₁; have ha := congrArg Prod.snd hx₁
      ext j
      · rfl
      · exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := x₁.2.1 j)
      · exact (congrFun hz j).symm
      · exact ha.symm
    rw [← hx₁', hq0_lift] at hqx₁
    have h1 : (L (liftElem x₁)).1 = p₂.1 := congrArg (fun u ↦ u.1) hqx₁
    have h2 : (fun j ↦ ((L (liftElem x₁)).2 j : UnitAddCircle)) =
        fun j ↦ (p₂.2 j : UnitAddCircle) := congrArg (fun x ↦ x.2.1) hqx₁
    choose k hk using fun j : Fin m₂ ↦ AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congr_fun h2 j))
    refine ⟨liftElem x₁, (-k ·), Prod.ext ?_ ?_⟩
    · change p₂.1 = (L (liftElem x₁)).1 + 0; rw [add_zero]; exact h1.symm
    · ext j; simp only [PiLp.continuousLinearEquiv_symm_apply]
      have hkj := hk j; simp only [zsmul_eq_mul, mul_one] at hkj
      change p₂.2 j = (L (liftElem x₁)).2 j + (-k j : ℤ); push_cast; linarith
  obtain ⟨sLin, hsLin⟩ :=
    (L : ContPart n₁ m₁ →ₗ[ℝ] ContPart n₂ m₂).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 hL_surj)
  let s : ContPart n₂ m₂ →L[ℝ] ContPart n₁ m₁ := sLin.toContinuousLinearMap
  have hLs : ∀ p₂, L (s p₂) = p₂ := fun p₂ ↦ DFunLike.congr_fun hsLin p₂
  choose eZ heZ using fun j : Fin r₂ ↦ hd_surj (Pi.single j (1 : ℤ), (0 : F₂))
  let eA : F₂ → (Fin r₁ → ℤ) × F₁ := fun a₂ ↦
    if a₂ = 0 then (0, 0) else (hd_surj ((0 : Fin r₂ → ℤ), a₂)).choose
  have heA : ∀ a₂ : F₂, d (eA a₂) = (0, a₂) := fun a₂ ↦ by
    dsimp [eA]; split_ifs with ha
    · subst ha; exact hd0
    · exact (hd_surj (0, a₂)).choose_spec
  let σD : (Fin r₂ → ℤ) × F₂ → (Fin r₁ → ℤ) × F₁ := fun ⟨z₂, a₂⟩ ↦
    (∑ j : Fin r₂, z₂ j • eZ j) + eA a₂
  have hσ0 : σD (0, 0) = (0, 0) := by simp [σD, eA]
  have hdσ : ∀ za₂, d (σD za₂) = za₂ := by
    rintro ⟨z₂, a₂⟩; dsimp [σD]; rw [map_add, map_sum]
    have hsum : (∑ j : Fin r₂, d (z₂ j • eZ j)) = (z₂, (0 : F₂)) := by
      have hz : ∀ j : Fin r₂, d (z₂ j • eZ j) = (z₂ j • Pi.single j (1 : ℤ), (0 : F₂)) := fun j ↦ by
        rw [map_zsmul, heZ j]; ext <;> simp
      simp_rw [hz]; ext i
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hsum, heA a₂]; ext <;> simp
  let cFrac : (Fin r₁ → ℤ) × F₁ → ContPart n₂ m₂ := fun za₁ ↦
    ((c za₁).1, (EuclideanSpace.equiv (Fin m₂) ℝ).symm
      (fun j ↦ (AddCircle.equivIco (1 : ℝ) 0 ((c za₁).2 j : UnitAddCircle) : ℝ)))
  have hcFrac0 : cFrac (0, 0) = 0 := by
    ext j
    · exact congrFun (congrArg (fun v ↦ v.ofLp) hc0_fst) j
    · simp only [cFrac, PiLp.continuousLinearEquiv_symm_apply]; rw [congrFun hc0_snd j]
      exact congrArg Subtype.val
        (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) ⟨le_rfl, by norm_num⟩)
  let p₀ : (Fin r₂ → ℤ) × F₂ → ContPart n₁ m₁ := fun za₂ ↦ -s (cFrac (σD za₂))
  have hp₀0 : p₀ (0, 0) = 0 := by dsimp [p₀]; rw [hσ0, hcFrac0, map_zero, neg_zero]
  let sec : ContPart n₂ m₂ → (Fin r₂ → ℤ) → F₂ → ElemLieModel n₁ m₁ r₁ F₁ :=
    fun p₂ z₂ a₂ ↦ toContElem (s p₂ + p₀ (z₂, a₂)) (σD (z₂, a₂)).1 (σD (z₂, a₂)).2
  have hSec_zero : ∀ p₂, sec p₂ 0 0 = toContElem (s p₂) 0 0 := fun p₂ ↦ by
    dsimp [sec]; rw [hp₀0, hσ0, add_zero]
  have hSec_eq : ∀ p₂ z₂ a₂, q (sec p₂ z₂ a₂) = toContElem p₂ z₂ a₂ := fun p₂ z₂ a₂ ↦ by
    dsimp [sec]; rw [hLift, show dFun (σD (z₂, a₂)) = (z₂, a₂) from hdσ (z₂, a₂)]
    have hLval : L (s p₂ + p₀ (z₂, a₂)) + c (σD (z₂, a₂)) =
        p₂ + (c (σD (z₂, a₂)) - cFrac (σD (z₂, a₂))) := by
      rw [map_add, hLs, show p₀ (z₂, a₂) = -s (cFrac (σD (z₂, a₂))) from rfl, map_neg, hLs]; abel
    rw [hLval]; ext j
    · change (p₂.1 + ((c (σD (z₂, a₂))).1 - (cFrac (σD (z₂, a₂))).1)) j = p₂.1 j
      simp [cFrac]
    · have hcoe : (((c (σD (z₂, a₂))).2 j -
          (AddCircle.equivIco (1 : ℝ) 0 (((c (σD (z₂, a₂))).2 j : ℝ) : UnitAddCircle) : ℝ) : ℝ) :
            UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0), sub_self]
      change ((p₂.2 j + ((c (σD (z₂, a₂))).2 j -
        (AddCircle.equivIco (1 : ℝ) 0 (((c (σD (z₂, a₂))).2 j : ℝ) : UnitAddCircle) : ℝ)) : ℝ) :
          UnitAddCircle) = (p₂.2 j : UnitAddCircle)
      rw [QuotientAddGroup.mk_add, hcoe, add_zero]
    · rfl
    · rfl
  let M_eZ : ℝ := ∑ j : Fin r₂, ∑ i : Fin r₁, |((eZ j).1 i : ℝ)|
  let M_eA : ℝ := ∑ a₂ : F₂, ∑ i : Fin r₁, |((eA a₂).1 i : ℝ)|
  let K_σ : ℝ := 1 + M_eZ + M_eA
  let K_p0 : ℝ := ‖s‖ * (C_q + Real.sqrt m₂ + 1) * K_σ
  let C_sec : ℝ := max 1 (‖s‖ + K_p0 + K_σ)
  have hσ_bound : ∀ z₂ a₂,
      (1 : ℝ) + ∑ i : Fin r₁, |((σD (z₂, a₂)).1 i : ℝ)| ≤
        K_σ * (1 + ∑ j : Fin r₂, |(z₂ j : ℝ)|) := fun z₂ a₂ ↦ by
    have h1 : ∑ i : Fin r₁, |((σD (z₂, a₂)).1 i : ℝ)| ≤
        M_eZ * (∑ j : Fin r₂, |(z₂ j : ℝ)|) + M_eA := by
      have hfst : (σD (z₂, a₂)).1 = (∑ j : Fin r₂, z₂ j • (eZ j).1) + (eA a₂).1 := by
        simp [σD, Prod.fst_sum]
      rw [hfst]
      calc ∑ i : Fin r₁, |(((∑ j : Fin r₂, z₂ j • (eZ j).1) + (eA a₂).1) i : ℝ)|
          ≤ ∑ i : Fin r₁, ((∑ j : Fin r₂, |(z₂ j : ℝ)| * |((eZ j).1 i : ℝ)|) +
              |((eA a₂).1 i : ℝ)|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [Pi.add_apply, Finset.sum_apply, zsmul_eq_mul, Int.cast_add, Int.cast_sum]
            refine (abs_add_le _ _).trans ?_; gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            simp only [Pi.mul_apply, Int.cast_mul, abs_mul]; rfl
        _ = (∑ j : Fin r₂, |(z₂ j : ℝ)| * ∑ i : Fin r₁, |((eZ j).1 i : ℝ)|) +
              ∑ i : Fin r₁, |((eA a₂).1 i : ℝ)| := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
        _ ≤ M_eZ * (∑ j : Fin r₂, |(z₂ j : ℝ)|) + M_eA := by
            refine add_le_add ?_ (Finset.single_le_sum (f := fun a' : F₂ ↦
              ∑ i : Fin r₁, |((eA a').1 i : ℝ)|) (fun _ _ ↦ Finset.sum_nonneg
              fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a₂))
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_comm M_eZ]
            exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j' : Fin r₂ ↦
              ∑ i : Fin r₁, |((eZ j').1 i : ℝ)|) (fun _ _ ↦ Finset.sum_nonneg
              fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
    have hMeZ0 : 0 ≤ M_eZ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hMeA0 : 0 ≤ M_eA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsum0 : 0 ≤ ∑ j : Fin r₂, |(z₂ j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  have hcFrac_bound : ∀ za₁ : (Fin r₁ → ℤ) × F₁,
      ‖cFrac za₁‖ ≤
        (C_q + Real.sqrt m₂ + 1) * elemWeight (0 : EuclideanSpace ℝ (Fin n₁)) za₁.1 := by
    rintro ⟨z₁, a₁⟩
    have hw1 := hWeight 0 z₁ a₁; rw [map_zero] at hw1
    have hcfst : ‖(c (z₁, a₁)).1‖ ≤ C_q * elemWeight (0 : EuclideanSpace ℝ (Fin n₁)) z₁ := by
      have : ‖(c (z₁, a₁)).1‖ ≤ elemWeight (0 + c (z₁, a₁)).1 (dFun (z₁, a₁)).1 := by
        have h0 : 0 ≤ ∑ j : Fin r₂, |((dFun (z₁, a₁)).1 j : ℝ)| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        change ‖(c (z₁, a₁)).1‖ ≤ 1 + ‖(0 + c (z₁, a₁)).1‖ + _; rw [zero_add]; linarith
      exact this.trans hw1
    have hcsnd : ‖(cFrac (z₁, a₁)).2‖ ≤ Real.sqrt m₂ := by
      rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin m₂, ‖(cFrac (z₁, a₁)).2 j‖ ^ 2 ≤ ∑ _j : Fin m₂, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := (AddCircle.equivIco (1 : ℝ) 0 ((c (z₁, a₁)).2 j : UnitAddCircle)).2
            have h0 : 0 ≤ ((AddCircle.equivIco (1 : ℝ) 0 ((c (z₁, a₁)).2 j : UnitAddCircle)) :
                ℝ) := hj.1
            have h1 : ((AddCircle.equivIco (1 : ℝ) 0 ((c (z₁, a₁)).2 j : UnitAddCircle)) : ℝ) <
                1 := by linarith [hj.2]
            change |((AddCircle.equivIco (1 : ℝ) 0 ((c (z₁, a₁)).2 j : UnitAddCircle)) : ℝ)| ^ 2 ≤
              1
            rw [abs_of_nonneg h0]; nlinarith
        _ = m₂ := by simp
    have h1w : 1 ≤ elemWeight (0 : EuclideanSpace ℝ (Fin n₁)) z₁ := one_le_elemWeight _ _
    have hCq0 : 0 ≤ C_q := le_trans zero_le_one hC_q
    have hm0 : 0 ≤ Real.sqrt m₂ := Real.sqrt_nonneg m₂
    refine max_le ?_ ?_
    · change ‖(c (z₁, a₁)).1‖ ≤ _; nlinarith
    · exact hcsnd.trans (by
        change Real.sqrt m₂ ≤ (C_q + Real.sqrt m₂ + 1) * elemWeight 0 z₁; nlinarith)
  have hSec_weight : ∀ p₂ z₂ a₂,
      elemWeight (s p₂ + p₀ (z₂, a₂)).1 (σD (z₂, a₂)).1 ≤
        C_sec * (elemWeight p₂.1 z₂ + ‖p₂.2‖) := fun p₂ z₂ a₂ ↦ by
    have hs1 : ‖(s p₂).1‖ ≤ ‖s‖ * ‖p₂‖ := (norm_fst_le _).trans (s.le_opNorm p₂)
    have hp2 : ‖p₂‖ ≤ ‖p₂.1‖ + ‖p₂.2‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hp0 : ‖(p₀ (z₂, a₂)).1‖ ≤ K_p0 * (1 + ∑ j : Fin r₂, |(z₂ j : ℝ)|) := by
      calc ‖(p₀ (z₂, a₂)).1‖ ≤ ‖p₀ (z₂, a₂)‖ := norm_fst_le _
        _ = ‖s (cFrac (σD (z₂, a₂)))‖ := by dsimp [p₀]; rw [norm_neg]
        _ ≤ ‖s‖ * ‖cFrac (σD (z₂, a₂))‖ := s.le_opNorm _
        _ ≤ ‖s‖ * ((C_q + Real.sqrt m₂ + 1) *
              elemWeight (0 : EuclideanSpace ℝ (Fin n₁)) (σD (z₂, a₂)).1) :=
            mul_le_mul_of_nonneg_left (hcFrac_bound _) (norm_nonneg _)
        _ = ‖s‖ * (C_q + Real.sqrt m₂ + 1) * (1 + ∑ i : Fin r₁, |((σD (z₂, a₂)).1 i : ℝ)|) := by
            rw [elemWeight_def, norm_zero, add_zero]; ring
        _ ≤ ‖s‖ * (C_q + Real.sqrt m₂ + 1) * (K_σ * (1 + ∑ j : Fin r₂, |(z₂ j : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (hσ_bound z₂ a₂) (by positivity)
        _ = K_p0 * (1 + ∑ j : Fin r₂, |(z₂ j : ℝ)|) := by ring
    have htri : ‖(s p₂ + p₀ (z₂, a₂)).1‖ ≤
        ‖s‖ * (‖p₂.1‖ + ‖p₂.2‖) + K_p0 * (1 + ∑ j : Fin r₂, |(z₂ j : ℝ)|) := by
      change ‖(s p₂).1 + (p₀ (z₂, a₂)).1‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add (hs1.trans (mul_le_mul_of_nonneg_left hp2
        (norm_nonneg _))) hp0)
    have hsum_σ := hσ_bound z₂ a₂
    have hsum_z2 : 0 ≤ ∑ j : Fin r₂, |(z₂ j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hK_p0 : 0 ≤ K_p0 := by positivity
    have hK_σ : 0 ≤ K_σ := by
      have : 0 ≤ M_eZ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have : 0 ≤ M_eA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp [K_σ]; positivity
    have hC1 : ‖s‖ ≤ C_sec := le_trans (by linarith) (le_max_right _ _)
    have hC2 : K_p0 + K_σ ≤ C_sec := le_trans (by linarith [norm_nonneg s]) (le_max_right _ _)
    rw [elemWeight_def, elemWeight_def]
    nlinarith [norm_nonneg p₂.1, norm_nonneg p₂.2]
  exact ⟨{
    L := L, c := c, d := d, cQuotient := C_q, hC_q := hC_q, hLift := hLift, hWeight := hWeight
    s := s, hLs := hLs, σD := σD, hdσ := hdσ, p₀ := p₀, cSection := C_sec,
    hC_sec := le_max_left _ _, sec := sec, hSec_def := fun _ _ _ ↦ rfl,
    hSec_zero := hSec_zero, hSec_eq := hSec_eq, hSec_weight := hSec_weight }⟩

end AffineSection

/-! ### 2. Uniform inverse-polynomial-weight integrability on `ker q` -/

section KernelWeightIntegrability

private def unitBox (n m r : ℕ) (F : Type*) (k : Fin n → ℤ) (z : Fin r → ℤ) :
    Set (ElemLieModel n m r F) :=
  {x | (∀ i : Fin n, (k i : ℝ) ≤ x.1 i ∧ x.1 i ≤ (k i : ℝ) + 1) ∧ x.2.2.1 = z}

private lemma isClosed_unitBox (n m r : ℕ) (F : Type*) [TopologicalSpace F]
    (k : Fin n → ℤ) (z : Fin r → ℤ) : IsClosed (unitBox n m r F k z) := by
  have h1 : IsClosed {x : ElemLieModel n m r F |
      ∀ i : Fin n, (k i : ℝ) ≤ x.1 i ∧ x.1 i ≤ (k i : ℝ) + 1} := by
    rw [show {x : ElemLieModel n m r F |
        ∀ i : Fin n, (k i : ℝ) ≤ x.1 i ∧ x.1 i ≤ (k i : ℝ) + 1} =
        ⋂ i : Fin n, (fun x : ElemLieModel n m r F ↦ x.1 i) ⁻¹'
          Icc (k i : ℝ) ((k i : ℝ) + 1) by ext x; simp [Set.mem_Icc]]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage ((EuclideanSpace.proj i).continuous.comp continuous_fst)
  have h2 : IsClosed {x : ElemLieModel n m r F | x.2.2.1 = z} := by
    let : DiscreteTopology (Fin r → ℤ) := Pi.discreteTopology
    exact isClosed_singleton.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact h1.inter h2

/-- Uniform measure bound for intersections of `K` with translated balls of radius `R`. -/
theorem uniform_kernel_ball_measure_bound {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {K : AddSubgroup (ElemLieModel n m r F)}
    (hK_closed : IsClosed (K : Set (ElemLieModel n m r F)))
    (μK : Measure K) [μK.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μK] (R : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (v : EuclideanSpace ℝ (Fin n)) (w : (Fin r → ℤ) × F),
      μK {h : K | ‖h.1.1 - v‖ ≤ R ∧ h.1.2.2 = w} ≤ C := by
  let _ : BorelSpace (ElemLieModel n m r F) := borelSpace_elemAbelianModel n m r F
  let _ : BorelSpace K := Subtype.borelSpace _
  let _ : MeasurableAdd (ElemLieModel n m r F) := ContinuousAdd.measurableAdd
  let _ : MeasurableAdd K := ContinuousAdd.measurableAdd
  let K_B : Set K :=
    (Subtype.val : K → ElemLieModel n m r F) ⁻¹' {x | ‖x.1‖ ≤ 2 * max R 0 ∧ x.2.2 = (0, 0)}
  have hbox_comp :
      IsCompact {x : ElemLieModel n m r F | ‖x.1‖ ≤ 2 * max R 0 ∧ x.2.2 = (0, 0)} := by
    rw [show {x : ElemLieModel n m r F | ‖x.1‖ ≤ 2 * max R 0 ∧ x.2.2 = (0, 0)} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * max R 0) ×ˢ
          (Set.univ ×ˢ {(0, (0 : F))}) by
      ext ⟨x, t, z, a⟩; simp [Metric.mem_closedBall, dist_zero_right]]
    exact (isCompact_closedBall 0 (2 * max R 0)).prod (isCompact_univ.prod isCompact_singleton)
  have hKB_comp : IsCompact K_B :=
    hK_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hbox_comp
  refine ⟨μK K_B, hKB_comp.measure_lt_top, fun v w ↦ ?_⟩
  by_cases hne : ({h : K | ‖h.1.1 - v‖ ≤ R ∧ h.1.2.2 = w} : Set K).Nonempty
  · obtain ⟨h₀, hh₀⟩ := hne
    have hsub : {h : K | ‖h.1.1 - v‖ ≤ R ∧ h.1.2.2 = w} ⊆ (fun h : K ↦ h₀ + h) '' K_B := by
      intro h hh
      refine ⟨h - h₀, ⟨?_, ?_⟩, by simp⟩
      · have hR0 : 0 ≤ R := (norm_nonneg _).trans hh.1
        have hdiff : (h - h₀).1.1 = (h.1.1 - v) - (h₀.1.1 - v) := by
          change h.1.1 - h₀.1.1 = _; abel
        rw [hdiff, max_eq_left hR0]
        exact (norm_sub_le _ _).trans (by linarith [hh.1, hh₀.1])
      · refine Prod.ext ?_ ?_
        · change h.1.2.2.1 - h₀.1.2.2.1 = 0
          rw [congrArg Prod.fst hh.2, congrArg Prod.fst hh₀.2, sub_self]
        · change h.1.2.2.2 - h₀.1.2.2.2 = 0
          rw [congrArg Prod.snd hh.2, congrArg Prod.snd hh₀.2, sub_self]
    calc μK {h : K | ‖h.1.1 - v‖ ≤ R ∧ h.1.2.2 = w}
        ≤ μK ((fun h : K ↦ h₀ + h) '' K_B) := measure_mono hsub
      _ = μK ((fun h : K ↦ -h₀ + h) ⁻¹' K_B) := by
          congr 1; ext h; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨a, ha, hha⟩ ↦ by simpa [← hha] using ha, fun ha ↦ ⟨-h₀ + h, ha, by simp⟩⟩
      _ = (Measure.map (fun h : K ↦ -h₀ + h) μK) K_B :=
          (Measure.map_apply (measurable_const_add _) hKB_comp.measurableSet).symm
      _ = μK K_B := by rw [map_add_left_eq_self]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; positivity

private lemma box_sum_le_elemWeight {n m r : ℕ} {F : Type*}
    {k : Fin n → ℤ} {z : Fin r → ℤ} {x : ElemLieModel n m r F}
    (hx : x ∈ unitBox n m r F k z) :
    1 + ∑ i : Fin n, |(k i : ℝ)| + ∑ j : Fin r, |(z j : ℝ)| ≤
      (n + 1 : ℝ) * elemWeight x.1 x.2.2.1 := by
  have hcoord : ∀ i : Fin n, |(k i : ℝ)| ≤ ‖x.1‖ + 1 := fun i ↦ by
    have hxi := hx.1 i
    have habs : |(k i : ℝ)| ≤ |x.1 i| + 1 := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le (x.1 i), le_abs_self (x.1 i)]
    have hnorm : |x.1 i| ≤ ‖x.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 i
    linarith
  have hsum_k : ∑ i : Fin n, |(k i : ℝ)| ≤ (n : ℝ) * ‖x.1‖ + (n : ℝ) := by
    calc ∑ i : Fin n, |(k i : ℝ)| ≤ ∑ _i : Fin n, (‖x.1‖ + 1) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * ‖x.1‖ + (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hsum_z0 : 0 ≤ ∑ j : Fin r, |(z j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [hx.2]; change 1 + ∑ i : Fin n, |(k i : ℝ)| + ∑ j : Fin r, |(z j : ℝ)| ≤
    (n + 1 : ℝ) * (1 + ‖x.1‖ + ∑ j : Fin r, |(z j : ℝ)|)
  nlinarith [norm_nonneg x.1]

private lemma summable_box_inv_pow (n r : ℕ) :
    Summable fun p : (Fin n → ℤ) × (Fin r → ℤ) ↦
      ((1 + ∑ i : Fin n, |(p.1 i : ℝ)| + ∑ j : Fin r, |(p.2 j : ℝ)|) ^ (n + r + 2))⁻¹ := by
  let e : (Fin n → ℤ) × (Fin r → ℤ) ≃ (Fin (n + r) → ℤ) :=
    { toFun := fun p ↦ Fin.addCases (fun i ↦ p.1 i) (fun j ↦ p.2 j)
      invFun := fun v ↦ (fun i ↦ v (Fin.castAdd r i), fun j ↦ v (Fin.natAdd n j))
      left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)
      right_inv := fun v ↦ funext fun k ↦
        Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k }
  have hsum : Summable fun v : Fin (n + r) → ℤ ↦
      ((1 + ∑ k : Fin (n + r), |(v k : ℝ)|) ^ (n + r + 2))⁻¹ :=
    summable_inv_one_add_sum_abs_pow (by omega : n + r < n + r + 2)
  refine (hsum.comp_injective e.injective).congr fun ⟨k, z⟩ ↦ ?_
  have hsum_eq : ∑ t : Fin (n + r), |(e (k, z) t : ℝ)| =
      ∑ i : Fin n, |(k i : ℝ)| + ∑ j : Fin r, |(z j : ℝ)| := by
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [e]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [e]
  simp only [Function.comp_def, hsum_eq, add_assoc]

/-- Uniform integrability of the inverse polynomial weight along cosets of `K`. -/
theorem uniform_kernel_weight_integrable {n₁ m₁ r₁ : ℕ} {F₁ : Type*}
    [AddCommGroup F₁] [Finite F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    {K : AddSubgroup (ElemLieModel n₁ m₁ r₁ F₁)}
    (hK_closed : IsClosed (K : Set (ElemLieModel n₁ m₁ r₁ F₁)))
    (μK : Measure K) [μK.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μK] :
    ∃ B_K : ℝ, 0 ≤ B_K ∧ ∀ x₀ : ElemLieModel n₁ m₁ r₁ F₁,
      Integrable (fun h : K ↦
        (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-((n₁ + r₁ + 2 : ℕ) : ℝ))) μK ∧
      ∫ h : K,
        (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-((n₁ + r₁ + 2 : ℕ) : ℝ)) ∂μK ≤ B_K := by
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : BorelSpace K := Subtype.borelSpace _
  let M : ℕ := n₁ + r₁ + 2
  obtain ⟨C_ball, hCball_lt, hCball⟩ :=
    uniform_kernel_ball_measure_bound hK_closed μK (Real.sqrt n₁)
  let _ : Fintype F₁ := Fintype.ofFinite F₁
  let C_K : ℝ≥0∞ := (Fintype.card F₁ : ℝ≥0∞) * C_ball
  have hCK_lt : C_K < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hCball_lt
  have hbox_le (k : Fin n₁ → ℤ) (z : Fin r₁ → ℤ) (x₀ : ElemLieModel n₁ m₁ r₁ F₁) :
      μK {h : K | h.1 + x₀ ∈ unitBox n₁ m₁ r₁ F₁ k z} ≤ C_K := by
    let v : EuclideanSpace ℝ (Fin n₁) :=
      (EuclideanSpace.equiv (Fin n₁) ℝ).symm (fun i ↦ (k i : ℝ) + 1 / 2) - x₀.1
    have hcov : {h : K | h.1 + x₀ ∈ unitBox n₁ m₁ r₁ F₁ k z} ⊆
        ⋃ a : F₁, {h : K | ‖h.1.1 - v‖ ≤ Real.sqrt n₁ ∧ h.1.2.2 = (z - x₀.2.2.1, a)} := by
      intro h hh; refine Set.mem_iUnion.2 ⟨h.1.2.2.2, ?_, ?_⟩
      · rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
        calc ∑ i : Fin n₁, ‖h.1.1 i - v i‖ ^ 2 ≤ ∑ _i : Fin n₁, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hxi := hh.1 i; have hv : v i = (k i : ℝ) + 1 / 2 - x₀.1 i := rfl
              have habs : |h.1.1 i - v i| ≤ 1 / 2 := by
                rw [hv, abs_le]
                constructor <;> linarith [show (h.1 + x₀).1 i = h.1.1 i + x₀.1 i from rfl]
              rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (h.1.1 i - v i)]
          _ = n₁ := by simp
      · have hh2 : h.1.2.2.1 + x₀.2.2.1 = z := hh.2
        refine Prod.ext ?_ rfl
        ext i; have hi := congrFun hh2 i; dsimp at hi ⊢; linarith
    calc μK {h : K | h.1 + x₀ ∈ unitBox n₁ m₁ r₁ F₁ k z}
        ≤ μK (⋃ a : F₁, {h : K | ‖h.1.1 - v‖ ≤ Real.sqrt n₁ ∧ h.1.2.2 = (z - x₀.2.2.1, a)}) :=
          measure_mono hcov
      _ ≤ ∑ a : F₁, μK {h : K | ‖h.1.1 - v‖ ≤ Real.sqrt n₁ ∧ h.1.2.2 = (z - x₀.2.2.1, a)} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _a : F₁, C_ball := Finset.sum_le_sum fun a _ ↦ hCball v (z - x₀.2.2.1, a)
      _ = C_K := by simp [C_K]
  let S_sum : ℝ := ∑' p : (Fin n₁ → ℤ) × (Fin r₁ → ℤ),
    ((1 + ∑ i : Fin n₁, |(p.1 i : ℝ)| + ∑ j : Fin r₁, |(p.2 j : ℝ)|) ^ M)⁻¹
  have hS_summ := summable_box_inv_pow n₁ r₁
  let B_K : ℝ := C_K.toReal * (n₁ + 1 : ℝ) ^ M * S_sum
  have hBK_nn : 0 ≤ B_K := by
    have h1 : 0 ≤ S_sum := tsum_nonneg fun p ↦ by
      have : 0 ≤ ∑ i : Fin n₁, |(p.1 i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have : 0 ≤ ∑ j : Fin r₁, |(p.2 j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by positivity)) h1
  refine ⟨B_K, hBK_nn, fun x₀ ↦ ?_⟩
  let f : K → ℝ := fun h ↦ (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ))
  have hf_cont : Continuous f := by
    have hadd : Continuous fun h : K ↦ h.1 + x₀ := continuous_subtype_val.add continuous_const
    have hw : Continuous fun h : K ↦ elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 := by
      let : DiscreteTopology (Fin r₁ → ℤ) := Pi.discreteTopology
      exact (continuous_const.add (continuous_norm.comp (continuous_fst.comp hadd))).add
        ((continuous_of_discreteTopology (f := fun z : Fin r₁ → ℤ ↦
          ∑ i : Fin r₁, |(z i : ℝ)|)).comp
            (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hadd))))
    exact hw.rpow continuous_const fun h ↦ Or.inl (elemWeight_pos _ _).ne'
  have hf_nn : ∀ h : K, 0 ≤ f h := fun h ↦ Real.rpow_nonneg (elemWeight_nonneg _ _) _
  let c_box : (Fin n₁ → ℤ) × (Fin r₁ → ℤ) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (((n₁ + 1 : ℝ) ^ M) *
      ((1 + ∑ i : Fin n₁, |(p.1 i : ℝ)| + ∑ j : Fin r₁, |(p.2 j : ℝ)|) ^ M)⁻¹)
  let S_box : (Fin n₁ → ℤ) × (Fin r₁ → ℤ) → Set K :=
    fun p ↦ {h : K | h.1 + x₀ ∈ unitBox n₁ m₁ r₁ F₁ p.1 p.2}
  let term : (Fin n₁ → ℤ) × (Fin r₁ → ℤ) → K → ℝ≥0∞ := fun p h ↦
    (S_box p).indicator (fun _ ↦ c_box p) h
  have hpt : ∀ h : K,
      ENNReal.ofReal (f h) ≤ ∑' p : (Fin n₁ → ℤ) × (Fin r₁ → ℤ), term p h := fun h ↦ by
    let p : (Fin n₁ → ℤ) × (Fin r₁ → ℤ) := (fun i ↦ ⌊(h.1 + x₀).1 i⌋, (h.1 + x₀).2.2.1)
    have hp : h ∈ S_box p := ⟨fun i ↦ ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, rfl⟩
    refine le_trans ?_ (le_tsum (fun q ↦ term q h) p)
    rw [show term p h = c_box p from Set.indicator_of_mem hp _]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbox := box_sum_le_elemWeight hp
    have hpow_pos : 0 < 1 + ∑ i : Fin n₁, |(p.1 i : ℝ)| + ∑ j : Fin r₁, |(p.2 j : ℝ)| := by
      have : 0 ≤ ∑ i : Fin n₁, |(p.1 i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have : 0 ≤ ∑ j : Fin r₁, |(p.2 j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hpow : (1 + ∑ i : Fin n₁, |(p.1 i : ℝ)| + ∑ j : Fin r₁, |(p.2 j : ℝ)|) ^ M ≤
        (n₁ + 1 : ℝ) ^ M * elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 ^ M := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hpow_pos.le hbox M
    have hinv : ((elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ M)⁻¹ ≤
        (n₁ + 1 : ℝ) ^ M *
          ((1 + ∑ i : Fin n₁, |(p.1 i : ℝ)| + ∑ j : Fin r₁, |(p.2 j : ℝ)|) ^ M)⁻¹ := by
      rw [inv_eq_one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (pow_pos (elemWeight_pos _ _) M) (pow_pos hpow_pos M)]
      linarith
    rwa [show f h = ((elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ M)⁻¹ by
      dsimp [f]; rw [Real.rpow_neg (elemWeight_nonneg _ _), Real.rpow_natCast]]
  have hS_meas : ∀ p, MeasurableSet (S_box p) := fun p ↦
    ((isClosed_unitBox n₁ m₁ r₁ F₁ p.1 p.2).preimage
      (continuous_subtype_val.add continuous_const)).measurableSet
  have hlint_le : ∫⁻ h : K, ENNReal.ofReal (f h) ∂μK ≤
      ∑' p : (Fin n₁ → ℤ) × (Fin r₁ → ℤ), C_K * c_box p := by
    calc ∫⁻ h : K, ENNReal.ofReal (f h) ∂μK
        ≤ ∫⁻ h : K, ∑' p, term p h ∂μK := lintegral_mono hpt
      _ = ∑' p, ∫⁻ h : K, term p h ∂μK :=
          lintegral_tsum fun p ↦ (measurable_const.indicator (hS_meas p)).aemeasurable
      _ ≤ ∑' p, C_K * c_box p := tsum_le_tsum (Pi.le_def.2 fun p ↦ by
          rw [lintegral_indicator_const (hS_meas p), mul_comm C_K]
          exact mul_le_mul_right (hbox_le p.1 p.2 x₀) (c_box p))
  have hsum_eq :
      (∑' p : (Fin n₁ → ℤ) × (Fin r₁ → ℤ), C_K * c_box p) = ENNReal.ofReal B_K := by
    have hmul : (∑' p : (Fin n₁ → ℤ) × (Fin r₁ → ℤ), C_K * c_box p) =
        C_K * ENNReal.ofReal ((n₁ + 1 : ℝ) ^ M) *
          ∑' p : (Fin n₁ → ℤ) × (Fin r₁ → ℤ), ENNReal.ofReal
            ((1 + ∑ i : Fin n₁, |(p.1 i : ℝ)| + ∑ j : Fin r₁, |(p.2 j : ℝ)|) ^ M)⁻¹ := by
      simp_rw [c_box, ENNReal.ofReal_mul (by positivity : 0 ≤ (n₁ + 1 : ℝ) ^ M), ← mul_assoc,
        ENNReal.tsum_mul_left]
    rw [hmul, ← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by
        have : 0 ≤ ∑ i : Fin n₁, |(p.1 i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have : 0 ≤ ∑ j : Fin r₁, |(p.2 j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        positivity) hS_summ,
      ← (ENNReal.ofReal_toReal hCK_lt.ne), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
  have hlt : ∫⁻ h : K, ‖f h‖ₑ ∂μK < ⊤ := by
    rw [show (fun h : K ↦ ‖f h‖ₑ) = fun h : K ↦ ENNReal.ofReal (f h) from funext fun h ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn h)]]
    exact lt_of_le_of_lt (hlint_le.trans_eq hsum_eq) ENNReal.ofReal_lt_top
  have _ := secondCountable_sub (K : Set (ElemLieModel n₁ m₁ r₁ F₁))
  refine ⟨⟨hf_cont.aestronglyMeasurable, hlt⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_cont.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hBK_nn (hlint_le.trans_eq hsum_eq)

end KernelWeightIntegrability

/-- The kernel of a continuous homomorphism between elementary models is closed. -/
theorem ker_isClosed {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂) :
    IsClosed (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁)) := by
  let _ : T1Space (UnitAddTorus (Fin m₂) × (Fin r₂ → ℤ) × F₂) := inferInstance
  let _ : T1Space (ElemLieModel n₂ m₂ r₂ F₂) := inferInstance
  exact isClosed_singleton.preimage q.continuous

/-- Continuity of iterated `p₂`-derivatives of translated fiber slices in `h ∈ K`. -/
theorem continuous_iteratedFDeriv_fiber {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ E : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (K : AddSubgroup (ElemLieModel n₁ m₁ r₁ F₁))
    (f : ElemLieModel n₁ m₁ r₁ F₁ → E)
    (hf : ∀ z a, ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦ f (toContElem p z a)))
    (z₂ : Fin r₂ → ℤ) (a₂ : F₂) (i : ℕ) (p₂ : ContPart n₂ m₂) :
    Continuous fun h : K ↦ iteratedFDeriv ℝ i (fun p₂' ↦ f (h.1 + S.sec p₂' z₂ a₂)) p₂ := by
  classical
  rw [continuous_iff_continuousAt]; intro h₀
  let z₀ := h₀.1.2.2.1; let a₀ := h₀.1.2.2.2; let t₀ := h₀.1.2.1
  let aLift : Fin m₁ → ℝ := fun j ↦ (AddCircle.equivIco (1 : ℝ) 0 (t₀ j) : ℝ) - 1 / 2
  have hne : ∀ j : Fin m₁, t₀ j ≠ (aLift j : UnitAddCircle) := fun j heq ↦ by
    have h0 : (t₀ j - (aLift j : UnitAddCircle)) = 0 := sub_eq_zero.mpr heq
    have h1 : (((AddCircle.equivIco (1 : ℝ) 0 (t₀ j) : ℝ) - aLift j : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)]; exact h0
    have hhalf : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by convert h1 using 2; dsimp [aLift]; ring
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hhalf
    obtain ⟨m, hm⟩ := hhalf
    have hm' : (m : ℝ) * 1 = 1 / 2 := by simpa [zsmul_eq_mul] using hm
    have h2 : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  let θ_loc : K → EuclideanSpace ℝ (Fin m₁) := fun h ↦
    (EuclideanSpace.equiv (Fin m₁) ℝ).symm
      (fun j ↦ (AddCircle.equivIco (1 : ℝ) (aLift j) (h.1.2.1 j) : ℝ))
  have hθ_cont : ContinuousAt θ_loc h₀ := by
    refine (EuclideanSpace.equiv (Fin m₁) ℝ).symm.continuous.continuousAt.comp
      (continuousAt_pi.2 fun j ↦ ?_)
    exact continuousAt_subtype_val.comp
      ((AddCircle.continuousAt_equivIco (1 : ℝ) (aLift j) (hne j)).comp
        (f := fun h : K ↦ h.1.2.1 j) ((continuous_apply j).comp (continuous_fst.comp
          (continuous_snd.comp continuous_subtype_val))).continuousAt)
  have hU_open : IsOpen {h : K | h.1.2.2 = (z₀, a₀)} :=
    (isOpen_discrete ({(z₀, a₀)} : Set ((Fin r₁ → ℤ) × F₁))).preimage
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  let zTot := z₀ + (S.σD (z₂, a₂)).1; let aTot := a₀ + (S.σD (z₂, a₂)).2
  let g_cont : ContPart n₁ m₁ → ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ ContPart n₂ m₂) E :=
    fun p₁ ↦ (iteratedFDeriv ℝ i (fun p ↦ f (toContElem p zTot aTot))
      (S.s p₂ + p₁ + S.p₀ (z₂, a₂))).compContinuousLinearMap (fun _ ↦ S.s)
  have hg_cont : Continuous g_cont :=
    (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
      (((hf zTot aTot).continuous_iteratedFDeriv (mod_cast le_top)).comp
        ((continuous_const.add continuous_id).add continuous_const))
  refine (hg_cont.continuousAt.comp
    ((continuous_fst.comp continuous_subtype_val).continuousAt.prodMk hθ_cont)).congr ?_
  filter_upwards [hU_open.mem_nhds rfl] with h hhU
  have hza : h.1.2.2.1 = z₀ ∧ h.1.2.2.2 = a₀ := Prod.ext_iff.1 hhU
  have hpt : toContElem (h.1.1, θ_loc h) z₀ a₀ = h.1 := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext hza.1.symm hza.2.symm))
    ext j; exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := aLift j) (y := h.1.2.1 j)
  let c_pt := (h.1.1, θ_loc h) + S.p₀ (z₂, a₂)
  have hEq : (fun p₂' : ContPart n₂ m₂ ↦ f (h.1 + S.sec p₂' z₂ a₂)) =
      ((fun p : ContPart n₁ m₁ ↦ f (toContElem (p + c_pt) zTot aTot))) ∘ S.s := by
    funext p₂'; apply congrArg f
    calc h.1 + S.sec p₂' z₂ a₂ = toContElem (h.1.1, θ_loc h) z₀ a₀ + S.sec p₂' z₂ a₂ := by rw [hpt]
      _ = toContElem ((h.1.1, θ_loc h) + (S.s p₂' + S.p₀ (z₂, a₂))) zTot aTot := by
          rw [S.hSec_def p₂' z₂ a₂, ← toContElem_add]
      _ = toContElem (S.s p₂' + c_pt) zTot aTot := by congr 1; dsimp [c_pt]; abel
  dsimp [g_cont]; rw [hEq]
  have hcd : ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦ f (toContElem (p + c_pt) zTot aTot)) :=
    (hf zTot aTot).comp (contDiff_id.add contDiff_const)
  rw [S.s.iteratedFDeriv_comp_right hcd p₂ (mod_cast le_top)]
  have htr : iteratedFDeriv ℝ i (fun p ↦ f (toContElem (p + c_pt) zTot aTot)) (S.s p₂) =
      iteratedFDeriv ℝ i (fun p ↦ f (toContElem p zTot aTot)) (S.s p₂ + c_pt) :=
    iteratedFDeriv_comp_add_right (f := fun p ↦ f (toContElem p zTot aTot)) i c_pt (S.s p₂)
  rw [htr]; congr 1; congr 1; dsimp [c_pt]; abel


end SchwartzBruhat
