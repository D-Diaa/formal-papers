/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.CompactResistanceHunt

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.KigamiTraceResistance

/-!
# Resistance Metric Geometry, Oscillation Bounds, Equicontinuity, and Energy Lower Semicontinuity

Develops the metric and variational foundations of Kigami resistance metrics and resistance forms
(`Analysis.IsKigamiResistanceMetric`, `Analysis.kigamiResistanceENNReal`,
`Analysis.kigamiPolarizedEnergy`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) (Kigami, *Analysis on Fractals*, Chapter 2):

## Main definitions

* `PaperLib.Analysis.IsKigamiResistanceMetric.toMetricSpace`: canonical `MetricSpace` induced by
  any `Analysis.IsKigamiResistanceMetric`.

## Main results

* `PaperLib.Analysis.IsKigamiResistanceMetric.nonneg`,
  `PaperLib.Analysis.IsKigamiResistanceMetric.symm`,
  `PaperLib.Analysis.IsKigamiResistanceMetric.eq_zero_iff`,
  `PaperLib.Analysis.IsKigamiResistanceMetric.triangle`,
  `PaperLib.Analysis.IsKigamiResistanceMetric.toMetricSpace_dist`: metric axioms and triangle
  inequality via 3-point trace reduction.
* `PaperLib.Analysis.IsKigamiResistanceMetric.sq_sub_le_mul_resistance`,
  `PaperLib.Analysis.IsKigamiResistanceMetric.resistance_eq_zero_iff_const`,
  `PaperLib.Analysis.IsKigamiResistanceMetric.equicontinuous_of_resistance_le`: global resistance
  oscillation inequality, zero-energy rigidity on nonempty domains, and equicontinuity of
  resistance-energy-bounded sets.
* `PaperLib.Analysis.kigamiResistanceENNReal_const`,
  `PaperLib.Analysis.kigamiResistanceENNReal_smul`,
  `PaperLib.Analysis.kigamiResistanceENNReal_liminf_le`,
  `PaperLib.Analysis.kigamiResistanceENNReal_parallelogram`,
  `PaperLib.Analysis.kigamiPolarizedEnergy_symm`,
  `PaperLib.Analysis.kigamiPolarizedEnergy_self`,
  `PaperLib.Analysis.abs_kigamiPolarizedEnergy_le`: scaling, Fatou lower semicontinuity,
  parallelogram identity, and Cauchy–Schwarz for polarized resistance forms.
* `PaperLib.Analysis.not_isKigamiResistanceMetric_of_triangle_fail`: non-triangle counterexample
  on `Fin 3`.

## References

* J. Kigami, *Analysis on Fractals*, Cambridge Tracts in Mathematics 143, Cambridge University
  Press, 2001, Chapter 2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.Analysis

section TriangleAndMetric

variable {K : Type*} {R : K → K → ℝ}

/-- Symmetry of a Kigami resistance metric `R x y = R y x`. -/
theorem IsKigamiResistanceMetric.symm (hR : IsKigamiResistanceMetric R) (x y : K) :
    R x y = R y x :=
  (isKigamiResistanceMetric_def R ▸ hR).2.1 x y

/-- Nonnegativity of a Kigami resistance metric `0 ≤ R x y`. -/
theorem IsKigamiResistanceMetric.nonneg (hR : IsKigamiResistanceMetric R) (x y : K) :
    0 ≤ R x y := by
  by_cases hxy : x = y
  · subst hxy; exact ((isKigamiResistanceMetric_def R ▸ hR).1 x).ge
  · exact ((isKigamiResistanceMetric_def R ▸ hR).2.2.1 x y hxy).le

/-- Separation of points for a Kigami resistance metric: `R x y = 0 ↔ x = y`. -/
theorem IsKigamiResistanceMetric.eq_zero_iff (hR : IsKigamiResistanceMetric R) (x y : K) :
    R x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (isKigamiResistanceMetric_def R ▸ hR).1 x⟩
  by_contra hne
  exact ((isKigamiResistanceMetric_def R ▸ hR).2.2.1 x y hne).ne' h

private lemma sq_sub_max_add_min_le (a b α : ℝ) :
    (max a α - max b α) ^ 2 + (min a α - min b α) ^ 2 ≤ (a - b) ^ 2 := by
  have hsum : (max a α - max b α) + (min a α - min b α) = a - b := by
    have h1 := max_add_min a α
    have h2 := max_add_min b α
    linarith
  have hprod : 0 ≤ (max a α - max b α) * (min a α - min b α) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (max_le_max_right α hab))
        (sub_nonpos.mpr (min_le_min_right α hab))
    · exact mul_nonneg
        (sub_nonneg.mpr (max_le_max_right α hba))
        (sub_nonneg.mpr (min_le_min_right α hba))
  rw [← hsum]
  linarith

private lemma networkEnergy_max_add_min_le {V : Type*} [Fintype V] (c : V → V → ℝ≥0)
    (f : V → ℝ) (α : ℝ) :
    networkEnergy c (fun x ↦ max (f x) α) + networkEnergy c (fun x ↦ min (f x) α) ≤
      networkEnergy c f := by
  simp only [networkEnergy_eq_half_sum_sq, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_)
    (by norm_num)
  exact mul_le_mul_of_nonneg_left (sq_sub_max_add_min_le (f u) (f v) α) (NNReal.coe_nonneg _)

/-- **Triangle inequality for every Kigami resistance metric (Kigami 2001, Theorem 2.1.6)**:
`R x z ≤ R x y + R y z` for all `x y z : K`. -/
theorem IsKigamiResistanceMetric.triangle (hR : IsKigamiResistanceMetric R) (x y z : K) :
    R x z ≤ R x y + R y z := by
  classical
  have hR_unfold := hR
  rw [isKigamiResistanceMetric_def] at hR_unfold
  by_cases hxz : x = z
  · subst hxz
    rw [hR_unfold.1 x]
    exact add_nonneg (IsKigamiResistanceMetric.nonneg hR x y)
      (IsKigamiResistanceMetric.nonneg hR y x)
  by_cases hxy : x = y
  · subst hxy
    rw [hR_unfold.1 x, zero_add]
  by_cases hyz : y = z
  · subst hyz
    rw [hR_unfold.1 y, add_zero]
  let A : Finset K := {x, y, z}
  have hA : A.Nonempty := ⟨x, by simp [A]⟩
  have _ : Nonempty A := Finset.Nonempty.coe_sort hA
  let ax : A := ⟨x, by simp [A]⟩
  let ay : A := ⟨y, by simp [A]⟩
  let az : A := ⟨z, by simp [A]⟩
  have haxz : ax ≠ az := fun h ↦ hxz (congrArg Subtype.val h)
  have haxy : ax ≠ ay := fun h ↦ hxy (congrArg Subtype.val h)
  have hayz : ay ≠ az := fun h ↦ hyz (congrArg Subtype.val h)
  let w := traceConductanceWeight R A
  have hspec := traceConductanceWeight_spec hR hA
  have hw_conn : ∀ a b : A, a ≠ b → 0 < effectiveConductance w {a} {b} :=
    fun a b hab ↦ (hspec.2 a b hab).1
  have hR_eq : ∀ {a b : A}, a ≠ b → R a.1 b.1 = (effectiveConductance w {a} {b})⁻¹ := by
    intro a b hab
    rw [(hspec.2 a b hab).2, effectiveResistance_def]
  let S : Set A := {ax, az}
  have hS : S.Nonempty := ⟨ax, by simp [S]⟩
  let u₀ : A → ℝ := fun a ↦ if a = ax then 1 else 0
  let f := harmonicExtension w S u₀
  have hfax : f ax = 1 := by
    have := harmonicExtension_mem hw_conn hS u₀ (by simp [S] : ax ∈ S)
    simpa [f, u₀] using this
  have hfaz : f az = 0 := by
    have := harmonicExtension_mem hw_conn hS u₀ (by simp [S] : az ∈ S)
    simpa [f, u₀, haxz.symm] using this
  have hf_mem : f ∈ voltageSet {ax} {az} := by
    rw [mem_voltageSet_iff]
    exact ⟨fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hfax,
      fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hfaz⟩
  have hf_energy : networkEnergy w f = effectiveConductance w {ax} {az} := by
    refine le_antisymm ?_ (effectiveConductance_le_networkEnergy w hf_mem)
    rw [effectiveConductance_def]
    refine le_csInf (Set.Nonempty.image (networkEnergy w)
      (voltageSet_nonempty (Set.disjoint_singleton.mpr haxz))) ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg' := mem_voltageSet_iff.mp hg
    refine networkEnergy_harmonicExtension_le hw_conn hS fun a ha ↦ ?_
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · simp [u₀, hg'.1 ax rfl]
    · rw [Set.mem_singleton_iff.mp ha']
      simp [u₀, hg'.2 az rfl, haxz.symm]
  have hf_Icc : f ay ∈ Icc (0 : ℝ) 1 := by
    refine harmonicExtension_mem_Icc_unit hw_conn hS (fun a _ ↦ ?_) ay
    dsimp only [u₀]; split_ifs <;> constructor <;> norm_num
  set α : ℝ := f ay
  have hCab_pos : 0 < effectiveConductance w {ax} {ay} := hw_conn ax ay haxy
  have hCbc_pos : 0 < effectiveConductance w {ay} {az} := hw_conn ay az hayz
  have hCac_pos : 0 < effectiveConductance w {ax} {az} := hw_conn ax az haxz
  rcases hf_Icc.1.eq_or_lt with hα0 | hα_pos
  · have hmem_ab : f ∈ voltageSet {ax} {ay} := by
      rw [mem_voltageSet_iff]
      exact ⟨fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hfax,
        fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hα0.symm⟩
    have hC_le : effectiveConductance w {ax} {ay} ≤ effectiveConductance w {ax} {az} :=
      (effectiveConductance_le_networkEnergy w hmem_ab).trans_eq hf_energy
    rw [hR_eq haxz, hR_eq haxy, hR_eq hayz]
    have hinv : (effectiveConductance w {ax} {az})⁻¹ ≤ (effectiveConductance w {ax} {ay})⁻¹ :=
      inv_anti₀ hCab_pos hC_le
    linarith [inv_nonneg.mpr hCbc_pos.le]
  rcases hf_Icc.2.eq_or_lt with hα1 | hα_lt1
  · have hmem_bc : f ∈ voltageSet {ay} {az} := by
      rw [mem_voltageSet_iff]
      exact ⟨fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hα1,
        fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hfaz⟩
    have hC_le : effectiveConductance w {ay} {az} ≤ effectiveConductance w {ax} {az} :=
      (effectiveConductance_le_networkEnergy w hmem_bc).trans_eq hf_energy
    rw [hR_eq haxz, hR_eq haxy, hR_eq hayz]
    have hinv : (effectiveConductance w {ax} {az})⁻¹ ≤ (effectiveConductance w {ay} {az})⁻¹ :=
      inv_anti₀ hCbc_pos hC_le
    linarith [inv_nonneg.mpr hCab_pos.le]
  let g₁ : A → ℝ := (1 - α)⁻¹ • fun u ↦ max (f u) α - α
  let g₂ : A → ℝ := α⁻¹ • fun u ↦ α - min (f u) α
  have hg₁_mem : g₁ ∈ voltageSet {ax} {ay} := by
    rw [mem_voltageSet_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp ha]
      simp only [g₁, Pi.smul_apply, smul_eq_mul, hfax, max_eq_left hα_lt1.le]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hα_lt1.ne')
    · rw [Set.mem_singleton_iff.mp ha]
      simp [g₁, α]
  have hg₂_mem : g₂ ∈ voltageSet {az} {ay} := by
    rw [mem_voltageSet_iff]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp ha]
      simp only [g₂, Pi.smul_apply, smul_eq_mul, hfaz, min_eq_left hα_pos.le, sub_zero]
      exact inv_mul_cancel₀ hα_pos.ne'
    · rw [Set.mem_singleton_iff.mp ha]
      simp [g₂, α]
  have hE1 : (1 - α) ^ 2 * effectiveConductance w {ax} {ay} ≤
      networkEnergy w (fun u ↦ max (f u) α) := by
    have hg1_en : (1 - α) ^ 2 * networkEnergy w g₁ = networkEnergy w (fun u ↦ max (f u) α) := by
      rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right,
        ← networkEnergy_def, show (fun u ↦ max (f u) α - α) = fun u ↦ max (f u) α + (-α) by
          ext; ring,
        networkEnergy_def, networkDirichlet_add_const_left, networkDirichlet_add_const_right,
        ← networkEnergy_def]
      field_simp [sub_ne_zero.mpr hα_lt1.ne']
    exact (mul_le_mul_of_nonneg_left (effectiveConductance_le_networkEnergy w hg₁_mem)
      (sq_nonneg _)).trans_eq hg1_en
  have hE2 : α ^ 2 * effectiveConductance w {ay} {az} ≤
      networkEnergy w (fun u ↦ min (f u) α) := by
    have hg2_en : α ^ 2 * networkEnergy w g₂ = networkEnergy w (fun u ↦ min (f u) α) := by
      have hneg : networkEnergy w (fun u ↦ α - min (f u) α) =
          networkEnergy w (fun u ↦ min (f u) α) := by
        rw [show (fun u ↦ α - min (f u) α) = fun u ↦ (-1 : ℝ) • min (f u) α + α by
          ext; ring, networkEnergy_def, networkDirichlet_add_const_left,
          networkDirichlet_add_const_right,
          show (fun u ↦ (-1 : ℝ) • min (f u) α) = (-1 : ℝ) • (fun u ↦ min (f u) α) from rfl,
          networkDirichlet_smul_left, networkDirichlet_smul_right, ← networkEnergy_def]
        ring
      rw [networkEnergy_def, networkDirichlet_smul_left, networkDirichlet_smul_right,
        ← networkEnergy_def, hneg]
      field_simp [hα_pos.ne']
    have hsymm : effectiveConductance w {ay} {az} = effectiveConductance w {az} {ay} :=
      effectiveConductance_symm w {ay} {az}
    rw [hsymm]
    exact (mul_le_mul_of_nonneg_left (effectiveConductance_le_networkEnergy w hg₂_mem)
      (sq_nonneg _)).trans_eq hg2_en
  have hcomb : (1 - α) ^ 2 * effectiveConductance w {ax} {ay} +
      α ^ 2 * effectiveConductance w {ay} {az} ≤ effectiveConductance w {ax} {az} :=
    (add_le_add hE1 hE2).trans ((networkEnergy_max_add_min_le w f α).trans hf_energy.le)
  let C₁ := effectiveConductance w {ax} {ay}
  let C₂ := effectiveConductance w {ay} {az}
  let C₃ := effectiveConductance w {ax} {az}
  have hpoly : C₁ * C₂ ≤ ((1 - α) ^ 2 * C₁ + α ^ 2 * C₂) * (C₁ + C₂) := by
    have hsq : 0 ≤ ((1 - α) * C₁ - α * C₂) ^ 2 := sq_nonneg _
    nlinarith
  have hprod_le : C₁ * C₂ ≤ C₃ * (C₁ + C₂) :=
    hpoly.trans (mul_le_mul_of_nonneg_right hcomb (add_nonneg hCab_pos.le hCbc_pos.le))
  rw [hR_eq haxz, hR_eq haxy, hR_eq hayz]
  change C₃⁻¹ ≤ C₁⁻¹ + C₂⁻¹
  rw [inv_add_inv hCab_pos.ne' hCbc_pos.ne']
  have hle_div : C₃⁻¹ ≤ (C₁ + C₂) / (C₁ * C₂) := by
    rw [le_div_iff₀ (mul_pos hCab_pos hCbc_pos), inv_mul_le_iff₀ hCac_pos]
    linarith
  exact hle_div

/-- Canonical `MetricSpace` structure induced by any `Analysis.IsKigamiResistanceMetric R`
(with `dist x y = R x y`). -/
@[expose, instance_reducible]
noncomputable def IsKigamiResistanceMetric.toMetricSpace (hR : IsKigamiResistanceMetric R) :
    MetricSpace K where
  dist x y := R x y
  dist_self x := (isKigamiResistanceMetric_def R ▸ hR).1 x
  dist_comm x y := IsKigamiResistanceMetric.symm hR x y
  dist_triangle x y z := IsKigamiResistanceMetric.triangle hR x y z
  edist_dist x y := by rw [ENNReal.ofReal_eq_coe_nnreal (IsKigamiResistanceMetric.nonneg hR x y)]
  eq_of_dist_eq_zero {x y} h := (IsKigamiResistanceMetric.eq_zero_iff hR x y).mp h

/-- Distance formula for `PaperLib.Analysis.IsKigamiResistanceMetric.toMetricSpace`. -/
@[simp]
theorem IsKigamiResistanceMetric.toMetricSpace_dist (hR : IsKigamiResistanceMetric R)
    (x y : K) :
    @dist K (IsKigamiResistanceMetric.toMetricSpace hR).toDist x y = R x y :=
  rfl

end TriangleAndMetric

section EnergyAndOscillation

variable {K : Type*} {R : K → K → ℝ}

/-- Global resistance-energy oscillation inequality: for any `Analysis.IsKigamiResistanceMetric R`,
any `f : K → ℝ` with finite resistance energy `kigamiResistanceENNReal R f < ⊤`, and all `x, y : K`,
`(f x - f y) ^ 2 ≤ R x y * (kigamiResistanceENNReal R f).toReal`. -/
theorem IsKigamiResistanceMetric.sq_sub_le_mul_resistance (hR : IsKigamiResistanceMetric R)
    {f : K → ℝ} (hf : kigamiResistanceENNReal R f < ⊤) (x y : K) :
    (f x - f y) ^ 2 ≤ R x y * (kigamiResistanceENNReal R f).toReal := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp [(isKigamiResistanceMetric_def R ▸ hR).1 x]
  let A : Finset K := {x, y}
  have hA : A.Nonempty := ⟨x, by simp [A]⟩
  have _ : Nonempty A := Finset.Nonempty.coe_sort hA
  let ax : A := ⟨x, by simp [A]⟩
  let ay : A := ⟨y, by simp [A]⟩
  have hspec := traceConductanceWeight_spec hR hA
  let w := traceConductanceWeight R A
  have hw_conn : ∀ a b : A, a ≠ b → 0 < effectiveConductance w {a} {b} :=
    fun a b hab ↦ (hspec.2 a b hab).1
  have hosc := sq_sub_le_effectiveResistance_mul_networkEnergy hw_conn
    (fun a : A ↦ f a.1) ax ay
  have haxay : ax ≠ ay := fun h ↦ hxy (congrArg Subtype.val h)
  have hRxy : effectiveResistance w ax ay = R x y := (hspec.2 ax ay haxay).2.symm
  rw [hRxy] at hosc
  have hle_enn : ENNReal.ofReal (networkEnergy w (fun a : A ↦ f a.1)) ≤
      kigamiResistanceENNReal R f := by
    rw [kigamiResistanceENNReal_def]
    exact le_iSup₂_of_le A hA le_rfl
  have hle_real : networkEnergy w (fun a : A ↦ f a.1) ≤ (kigamiResistanceENNReal R f).toReal := by
    have h1 := ENNReal.toReal_mono hf.ne hle_enn
    rwa [ENNReal.toReal_ofReal (networkEnergy_nonneg w _)] at h1
  exact hosc.trans (mul_le_mul_of_nonneg_left hle_real (IsKigamiResistanceMetric.nonneg hR x y))

/-- Zero resistance energy of any constant function. -/
@[simp]
theorem kigamiResistanceENNReal_const (R : K → K → ℝ) (c : ℝ) :
    kigamiResistanceENNReal R (fun _ ↦ c) = 0 := by
  rw [kigamiResistanceENNReal_def]
  simp only [networkEnergy_eq_half_sum_sq, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, ENNReal.ofReal_zero]
  simp

/-- Zero-energy rigidity on any nonempty space with a Kigami resistance metric:
`kigamiResistanceENNReal R f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c`. -/
theorem IsKigamiResistanceMetric.resistance_eq_zero_iff_const [Nonempty K]
    (hR : IsKigamiResistanceMetric R) (f : K → ℝ) :
    kigamiResistanceENNReal R f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  refine ⟨fun hf ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ kigamiResistanceENNReal_const R c⟩
  obtain ⟨x₀⟩ := ‹Nonempty K›
  refine ⟨f x₀, funext fun x ↦ ?_⟩
  have hfin : kigamiResistanceENNReal R f < ⊤ := hf ▸ ENNReal.zero_lt_top
  have hosc := IsKigamiResistanceMetric.sq_sub_le_mul_resistance hR hfin x x₀
  rw [hf, ENNReal.toReal_zero, mul_zero] at hosc
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hosc (sq_nonneg _)))

/-- Quadratic homogeneity of `kigamiResistanceENNReal`:
`kigamiResistanceENNReal R (c • f) = ENNReal.ofReal (c ^ 2) * kigamiResistanceENNReal R f`. -/
theorem kigamiResistanceENNReal_smul (R : K → K → ℝ) (c : ℝ) (f : K → ℝ) :
    kigamiResistanceENNReal R (c • f) = ENNReal.ofReal (c ^ 2) * kigamiResistanceENNReal R f := by
  rw [kigamiResistanceENNReal_def, kigamiResistanceENNReal_def]
  have heq : ∀ (A : Finset K),
      networkEnergy (traceConductanceWeight R A) (fun a : A ↦ (c • f) a.1) =
        c ^ 2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) := fun A ↦ by
    rw [networkEnergy_def, show (fun a : A ↦ (c • f) a.1) = c • fun a : A ↦ f a.1 from rfl,
      networkDirichlet_smul_left, networkDirichlet_smul_right, ← networkEnergy_def]
    ring
  simp_rw [heq, ENNReal.ofReal_mul (sq_nonneg c), ← ENNReal.mul_iSup]

/-- **Fatou lower semicontinuity of `kigamiResistanceENNReal`**: if `f_seq n x → f x` pointwise for
every `x : K`, then
`kigamiResistanceENNReal R f ≤ liminf (fun n ↦ kigamiResistanceENNReal R (f_seq n)) atTop`. -/
theorem kigamiResistanceENNReal_liminf_le (R : K → K → ℝ) {f_seq : ℕ → K → ℝ} {f : K → ℝ}
    (htend : ∀ x : K, Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f x))) :
    kigamiResistanceENNReal R f ≤ atTop.liminf (fun n ↦ kigamiResistanceENNReal R (f_seq n)) := by
  rw [kigamiResistanceENNReal_def]
  refine iSup₂_le fun A _ ↦ ?_
  have hcont : Tendsto (fun n ↦
      ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f_seq n a.1)))
      atTop (𝓝 (ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1))))
        := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simp only [networkEnergy_eq_half_sum_sq]
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun u _ ↦
      tendsto_finsetSum _ fun v _ ↦ tendsto_const_nhds.mul
        (((htend u.1).sub (htend v.1)).pow 2))
  rw [← hcont.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  rw [kigamiResistanceENNReal_def]
  exact le_iSup₂_of_le A ‹A.Nonempty› le_rfl

/-- Equicontinuity of resistance-energy-bounded sets with respect to
`PaperLib.Analysis.IsKigamiResistanceMetric.toMetricSpace hR`: if
`kigamiResistanceENNReal R f ≤ ENNReal.ofReal C` (`0 ≤ C`), then `f` is `1/2`-Hölder with
`(f x - f y) ^ 2 ≤ C * R x y`. -/
theorem IsKigamiResistanceMetric.equicontinuous_of_resistance_le
    (hR : IsKigamiResistanceMetric R) {C : ℝ} (hC : 0 ≤ C) :
    let _ : MetricSpace K := IsKigamiResistanceMetric.toMetricSpace hR
    Equicontinuous (fun f : {f : K → ℝ // kigamiResistanceENNReal R f ≤ ENNReal.ofReal C} ↦
      (f : K → ℝ)) := by
  dsimp only
  let _ : MetricSpace K := IsKigamiResistanceMetric.toMetricSpace hR
  refine UniformEquicontinuous.equicontinuous ?_
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨ε ^ 2 / (C + 1), div_pos (sq_pos_of_pos hε) (by linarith), fun x y hxy f ↦ ?_⟩
  have hfin : kigamiResistanceENNReal R f.1 < ⊤ := f.2.trans_lt ENNReal.ofReal_lt_top
  have hto : (kigamiResistanceENNReal R f.1).toReal ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top f.2
    rwa [ENNReal.toReal_ofReal hC] at h1
  have hosc := (IsKigamiResistanceMetric.sq_sub_le_mul_resistance hR hfin x y).trans
    (mul_le_mul_of_nonneg_left hto (IsKigamiResistanceMetric.nonneg hR x y))
  have hdist : R x y < ε ^ 2 / (C + 1) := by simpa using hxy
  have hlt_sq : |f.1 x - f.1 y| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    have hmul : C * R x y ≤ (C + 1) * R x y := by
      nlinarith [IsKigamiResistanceMetric.nonneg hR x y]
    have hlt : (C + 1) * R x y < ε ^ 2 := by
      have := mul_lt_mul_of_pos_left hdist (by linarith : (0 : ℝ) < C + 1)
      rwa [mul_div_cancel₀ _ (by linarith : C + 1 ≠ 0)] at this
    linarith
  simpa only [Real.dist_eq] using (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hlt_sq

private lemma networkEnergy_traceConductanceWeight_mono
    (hR : IsKigamiResistanceMetric R) {A B : Finset K} (hA : A.Nonempty) (hAB : A ⊆ B)
    (f : K → ℝ) :
    networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) ≤
      networkEnergy (traceConductanceWeight R B) (fun b : B ↦ f b.1) := by
  classical
  have hB : B.Nonempty := hA.mono hAB
  have _ : Nonempty A := Finset.Nonempty.coe_sort hA
  have _ : Nonempty B := Finset.Nonempty.coe_sort hB
  let wB := traceConductanceWeight R B
  have hspecB := traceConductanceWeight_spec hR hB
  have hwB_conn : ∀ x y : B, x ≠ y → 0 < effectiveConductance wB {x} {y} :=
    fun x y h ↦ (hspecB.2 x y h).1
  let incl : A ↪ B :=
    ⟨fun a ↦ ⟨a.1, hAB a.2⟩, fun a₁ a₂ h ↦ Subtype.ext (congrArg (Subtype.val : B → K) h)⟩
  let A_sub : Finset B := A.attach.map incl
  have hA_sub : A_sub.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA
    exact ⟨⟨a₀, hAB ha₀⟩, Finset.mem_map.mpr ⟨⟨a₀, ha₀⟩, Finset.mem_attach A ⟨a₀, ha₀⟩, rfl⟩⟩
  let e : A ≃ A_sub :=
    { toFun := fun a ↦ ⟨incl a, Finset.mem_map.mpr ⟨a, Finset.mem_attach A a, rfl⟩⟩
      invFun := fun s ↦ ⟨s.1.1, by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp s.2
        exact (congrArg Subtype.val ha) ▸ a.2⟩
      left_inv := fun a ↦ Subtype.ext rfl
      right_inv := fun s ↦ Subtype.ext (Subtype.ext rfl) }
  let w_sub : A_sub → A_sub → ℝ≥0 := traceWeight wB A_sub
  let w_pull : A → A → ℝ≥0 := fun a b ↦ w_sub (e a) (e b)
  have hw_sub_zero : IsZeroDiagConductance w_sub :=
    isZeroDiagConductance_traceWeight hspecB.1 hwB_conn hA_sub
  have hw_pull_zero : IsZeroDiagConductance w_pull := by
    rw [isZeroDiagConductance_iff] at hw_sub_zero ⊢
    exact ⟨isConductanceNetwork_iff.mpr fun a b ↦
      (isConductanceNetwork_iff.mp hw_sub_zero.1) (e a) (e b),
      fun a ↦ hw_sub_zero.2 (e a)⟩
  have henergy_pull : ∀ φ : A → ℝ,
      networkEnergy w_pull φ = networkEnergy w_sub (fun s : A_sub ↦ φ (e.symm s)) := fun φ ↦ by
    simp only [networkEnergy_eq_half_sum_sq]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [w_pull]
  have hcond_pull : ∀ a b : A,
      effectiveConductance w_pull {a} {b} = effectiveConductance w_sub {e a} {e b} := fun a b ↦ by
    rw [effectiveConductance_def, effectiveConductance_def]
    congr 1
    ext r
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      have hφ' := mem_voltageSet_iff.mp hφ
      refine ⟨fun s ↦ φ (e.symm s), mem_voltageSet_iff.mpr ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩,
        (henergy_pull φ).symm⟩
      · rw [Set.mem_singleton_iff.mp hs, e.symm_apply_apply]; exact hφ'.1 a rfl
      · rw [Set.mem_singleton_iff.mp hs, e.symm_apply_apply]; exact hφ'.2 b rfl
    · rintro ⟨ψ, hψ, rfl⟩
      have hψ' := mem_voltageSet_iff.mp hψ
      refine ⟨fun a' ↦ ψ (e a'), mem_voltageSet_iff.mpr ⟨fun a' ha' ↦ ?_, fun b' hb' ↦ ?_⟩, ?_⟩
      · rw [Set.mem_singleton_iff.mp ha']; exact hψ'.1 (e a) rfl
      · rw [Set.mem_singleton_iff.mp hb']; exact hψ'.2 (e b) rfl
      · rw [henergy_pull]
        congr 1
  have hw_pull_realizes : ∀ a b : A, a ≠ b →
      0 < effectiveConductance w_pull {a} {b} ∧ R a.1 b.1 = effectiveResistance w_pull a b := by
    intro a b hab
    have heab : e a ≠ e b := fun h ↦ hab (e.injective h)
    have hpos_sub : 0 < effectiveConductance w_sub {e a} {e b} := by
      rw [effectiveConductance_traceWeight_eq hspecB.1 hwB_conn hA_sub heab]
      exact hwB_conn (e a).1 (e b).1 fun h ↦ heab (Subtype.ext h)
    refine ⟨(hcond_pull a b).symm ▸ hpos_sub, ?_⟩
    rw [effectiveResistance_def, hcond_pull a b, ← effectiveResistance_def,
      effectiveResistance_traceWeight_eq hspecB.1 hwB_conn hA_sub (e a) (e b),
      ← (hspecB.2 (e a).1 (e b).1 fun h ↦ heab (Subtype.ext h)).2]
    rfl
  have hw_eq : traceConductanceWeight R A = w_pull :=
    (eq_traceConductanceWeight_of_realizes hR hA hw_pull_zero hw_pull_realizes).symm
  rw [hw_eq, henergy_pull]
  have hfun_eq : (fun s : A_sub ↦ f (e.symm s).1) = fun s : A_sub ↦ f s.1.1 := by
    ext s; rfl
  rw [hfun_eq, show w_sub = traceWeight wB A_sub from rfl,
    networkEnergy_traceWeight_eq hspecB.1 hwB_conn hA_sub (fun b : B ↦ f b.1)]
  exact networkEnergy_harmonicExtension_le hwB_conn (Finset.coe_nonempty.mpr hA_sub) fun _ _ ↦ rfl

private lemma networkEnergy_le_kigamiResistanceENNReal_toReal {R : K → K → ℝ}
    {f : K → ℝ} (hf : kigamiResistanceENNReal R f < ⊤) {A : Finset K} (hA : A.Nonempty) :
    networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) ≤
      (kigamiResistanceENNReal R f).toReal := by
  have h1 : ENNReal.ofReal (networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1)) ≤
      kigamiResistanceENNReal R f := by
    rw [kigamiResistanceENNReal_def]
    exact le_iSup₂_of_le A hA le_rfl
  have h2 := ENNReal.toReal_mono hf.ne h1
  rwa [ENNReal.toReal_ofReal (networkEnergy_nonneg _ _)] at h2

private lemma exists_finset_sub_lt_networkEnergy [Nonempty K] {R : K → K → ℝ}
    {f : K → ℝ} (hf : kigamiResistanceENNReal R f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Finset K, A.Nonempty ∧
      (kigamiResistanceENNReal R f).toReal - ε <
        networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) := by
  by_cases h0 : (kigamiResistanceENNReal R f).toReal ≤ 0
  · obtain ⟨x⟩ := ‹Nonempty K›
    have hA : ({x} : Finset K).Nonempty := ⟨x, Finset.mem_singleton_self x⟩
    have hnn :=
      networkEnergy_nonneg (traceConductanceWeight R {x}) (fun a : ({x} : Finset K) ↦ f a.1)
    exact ⟨{x}, hA, by linarith⟩
  · push Not at h0
    have hlt : ENNReal.ofReal ((kigamiResistanceENNReal R f).toReal - ε) <
        kigamiResistanceENNReal R f := by
      nth_rw 2 [← ENNReal.ofReal_toReal hf.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff h0).mpr (by linarith)
    rw [kigamiResistanceENNReal_def] at hlt
    obtain ⟨A, hltA⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hA, hltA'⟩ := lt_iSup_iff.mp hltA
    refine ⟨A, hA, ?_⟩
    by_contra hnot
    push Not at hnot
    rw [kigamiResistanceENNReal_def] at hnot
    exact hltA'.not_ge (ENNReal.ofReal_le_ofReal hnot)

/-- Parallelogram law for `kigamiResistanceENNReal`: for any `IsKigamiResistanceMetric R` and
finite-energy `f, g : K → ℝ`,
`(kigamiResistanceENNReal R (f + g)).toReal + (kigamiResistanceENNReal R (f - g)).toReal =
  2 * (kigamiResistanceENNReal R f).toReal + 2 * (kigamiResistanceENNReal R g).toReal`. -/
theorem kigamiResistanceENNReal_parallelogram (hR : IsKigamiResistanceMetric R) {f g : K → ℝ}
    (hf : kigamiResistanceENNReal R f < ⊤) (hg : kigamiResistanceENNReal R g < ⊤) :
    (kigamiResistanceENNReal R (f + g)).toReal + (kigamiResistanceENNReal R (f - g)).toReal =
      2 * (kigamiResistanceENNReal R f).toReal + 2 * (kigamiResistanceENNReal R g).toReal := by
  rcases isEmpty_or_nonempty K with hE | hNE
  · have hE' : ∀ A : Finset K, ¬ A.Nonempty := fun A ⟨x, _⟩ ↦ hE.false x
    simp [kigamiResistanceENNReal_def, hE']
  have hpair : ∀ (A : Finset K),
      networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) +
        networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) =
        2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) +
          2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ g a.1) := fun A ↦ by
    let w := traceConductanceWeight R A
    let fA : A → ℝ := fun a ↦ f a.1
    let gA : A → ℝ := fun a ↦ g a.1
    rw [networkEnergy_def, networkEnergy_def, networkEnergy_def, networkEnergy_def,
      show (fun a : A ↦ f a.1 + g a.1) = fA + gA from rfl,
      show (fun a : A ↦ f a.1 - g a.1) = fA - gA from rfl,
      networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right,
      networkDirichlet_sub_left, networkDirichlet_sub_right, networkDirichlet_sub_right,
      networkDirichlet_symm w gA fA]
    ring
  have hfin_add : kigamiResistanceENNReal R (f + g) < ⊤ := by
    have hle : kigamiResistanceENNReal R (f + g) ≤
        ENNReal.ofReal (2 * (kigamiResistanceENNReal R f).toReal +
          2 * (kigamiResistanceENNReal R g).toReal) := by
      rw [kigamiResistanceENNReal_def]
      refine iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal ?_
      have hnn := networkEnergy_nonneg (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1)
      have hfA := networkEnergy_le_kigamiResistanceENNReal_toReal hf hA
      have hgA := networkEnergy_le_kigamiResistanceENNReal_toReal hg hA
      change networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) ≤ _
      linarith [hpair A]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hfin_sub : kigamiResistanceENNReal R (f - g) < ⊤ := by
    have hle : kigamiResistanceENNReal R (f - g) ≤
        ENNReal.ofReal (2 * (kigamiResistanceENNReal R f).toReal +
          2 * (kigamiResistanceENNReal R g).toReal) := by
      rw [kigamiResistanceENNReal_def]
      refine iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal ?_
      have hnn := networkEnergy_nonneg (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1)
      have hfA := networkEnergy_le_kigamiResistanceENNReal_toReal hf hA
      have hgA := networkEnergy_le_kigamiResistanceENNReal_toReal hg hA
      change networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) ≤ _
      linarith [hpair A]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  classical
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨A₁, hA₁, h1⟩ := exists_finset_sub_lt_networkEnergy hfin_add (half_pos hε)
    obtain ⟨A₂, hA₂, h2⟩ := exists_finset_sub_lt_networkEnergy hfin_sub (half_pos hε)
    let A : Finset K := A₁ ∪ A₂
    have hA : A.Nonempty := hA₁.mono Finset.subset_union_left
    have hm₁ := networkEnergy_traceConductanceWeight_mono hR hA₁
      (Finset.subset_union_left : A₁ ⊆ A) (f + g)
    have hm₂ := networkEnergy_traceConductanceWeight_mono hR hA₂
      (Finset.subset_union_right : A₂ ⊆ A) (f - g)
    have hfA := networkEnergy_le_kigamiResistanceENNReal_toReal hf hA
    have hgA := networkEnergy_le_kigamiResistanceENNReal_toReal hg hA
    change (kigamiResistanceENNReal R (f + g)).toReal - ε / 2 <
      networkEnergy (traceConductanceWeight R A₁) (fun a : A₁ ↦ f a.1 + g a.1) at h1
    change (kigamiResistanceENNReal R (f - g)).toReal - ε / 2 <
      networkEnergy (traceConductanceWeight R A₂) (fun a : A₂ ↦ f a.1 - g a.1) at h2
    change networkEnergy (traceConductanceWeight R A₁) (fun a : A₁ ↦ f a.1 + g a.1) ≤
      networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) at hm₁
    change networkEnergy (traceConductanceWeight R A₂) (fun a : A₂ ↦ f a.1 - g a.1) ≤
      networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) at hm₂
    linarith [hpair A]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨B₁, hB₁, h1⟩ := exists_finset_sub_lt_networkEnergy hf (by positivity : 0 < ε / 4)
    obtain ⟨B₂, hB₂, h2⟩ := exists_finset_sub_lt_networkEnergy hg (by positivity : 0 < ε / 4)
    let B : Finset K := B₁ ∪ B₂
    have hB : B.Nonempty := hB₁.mono Finset.subset_union_left
    have hm₁ := networkEnergy_traceConductanceWeight_mono hR hB₁
      (Finset.subset_union_left : B₁ ⊆ B) f
    have hm₂ := networkEnergy_traceConductanceWeight_mono hR hB₂
      (Finset.subset_union_right : B₂ ⊆ B) g
    have haddB := networkEnergy_le_kigamiResistanceENNReal_toReal hfin_add hB
    have hsubB := networkEnergy_le_kigamiResistanceENNReal_toReal hfin_sub hB
    change networkEnergy (traceConductanceWeight R B) (fun a : B ↦ f a.1 + g a.1) ≤ _ at haddB
    change networkEnergy (traceConductanceWeight R B) (fun a : B ↦ f a.1 - g a.1) ≤ _ at hsubB
    linarith [hpair B]

/-- Symmetry of the polarized resistance form:
`kigamiPolarizedEnergy R f g = kigamiPolarizedEnergy R g f`. -/
theorem kigamiPolarizedEnergy_symm (R : K → K → ℝ) (f g : K → ℝ) :
    kigamiPolarizedEnergy R f g = kigamiPolarizedEnergy R g f := by
  rw [kigamiPolarizedEnergy_def, kigamiPolarizedEnergy_def, add_comm f g]
  have hneg : kigamiResistanceENNReal R (f - g) = kigamiResistanceENNReal R (g - f) := by
    have h1 := kigamiResistanceENNReal_smul R (-1) (g - f)
    rw [show (-1 : ℝ) • (g - f) = f - g by ext x; simp] at h1
    rw [h1, show (-1 : ℝ) ^ 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  rw [hneg]

/-- Diagonal recovery for the polarized resistance form:
`kigamiPolarizedEnergy R f f = (kigamiResistanceENNReal R f).toReal`. -/
theorem kigamiPolarizedEnergy_self (R : K → K → ℝ) (f : K → ℝ) :
    kigamiPolarizedEnergy R f f = (kigamiResistanceENNReal R f).toReal := by
  rw [kigamiPolarizedEnergy_def, sub_self, show (0 : K → ℝ) = fun _ ↦ 0 from rfl,
    kigamiResistanceENNReal_const, ENNReal.toReal_zero, sub_zero,
    show f + f = (2 : ℝ) • f by ext x; simp; ring,
    kigamiResistanceENNReal_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2)]
  ring

private lemma networkDirichlet_sq_le_mul {V : Type*} [Fintype V] (c : V → V → ℝ≥0)
    (f g : V → ℝ) :
    (networkDirichlet c f g) ^ 2 ≤ networkEnergy c f * networkEnergy c g := by
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * networkEnergy c f + 2 * t * networkDirichlet c f g + networkEnergy c g := by
    intro t
    have hnn := networkEnergy_nonneg c (t • f + g)
    rw [networkEnergy_def, networkDirichlet_add_left, networkDirichlet_add_right,
      networkDirichlet_add_right, networkDirichlet_smul_left, networkDirichlet_smul_right,
      networkDirichlet_smul_left, networkDirichlet_smul_right, networkDirichlet_symm c g f,
      ← networkEnergy_def, ← networkEnergy_def] at hnn
    linarith
  have hfa := networkEnergy_nonneg c f
  have hga := networkEnergy_nonneg c g
  rcases hfa.eq_or_lt with hfa0 | hfa_pos
  · by_contra hgt
    push Not at hgt
    rw [← hfa0, zero_mul] at hgt
    have hdne : networkDirichlet c f g ≠ 0 := fun h ↦ by simp [h] at hgt
    let t := -(networkEnergy c g + 1) / (2 * networkDirichlet c f g)
    have ht := hquad t
    rw [← hfa0, mul_zero, zero_add] at ht
    have h2 : 2 * t * networkDirichlet c f g = -(networkEnergy c g + 1) := by
      dsimp only [t]; field_simp [hdne]
    linarith
  · have ht := hquad (-(networkDirichlet c f g) / networkEnergy c f)
    have hclear : (-(networkDirichlet c f g) / networkEnergy c f) ^ 2 * networkEnergy c f +
        2 * (-(networkDirichlet c f g) / networkEnergy c f) * networkDirichlet c f g +
        networkEnergy c g =
        (networkEnergy c f * networkEnergy c g - (networkDirichlet c f g) ^ 2) /
          networkEnergy c f := by
      field_simp [hfa_pos.ne']
      ring
    rw [hclear, div_nonneg_iff] at ht
    rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- Cauchy–Schwarz inequality for `kigamiPolarizedEnergy`: for any `IsKigamiResistanceMetric R`
and finite-energy `f, g : K → ℝ`,
`|kigamiPolarizedEnergy R f g| ^ 2 ≤
  (kigamiResistanceENNReal R f).toReal * (kigamiResistanceENNReal R g).toReal`. -/
theorem abs_kigamiPolarizedEnergy_le (hR : IsKigamiResistanceMetric R) {f g : K → ℝ}
    (hf : kigamiResistanceENNReal R f < ⊤) (hg : kigamiResistanceENNReal R g < ⊤) :
    |kigamiPolarizedEnergy R f g| ^ 2 ≤
      (kigamiResistanceENNReal R f).toReal * (kigamiResistanceENNReal R g).toReal := by
  rcases isEmpty_or_nonempty K with hE | hNE
  · have hE' : ∀ A : Finset K, ¬ A.Nonempty := fun A ⟨x, _⟩ ↦ hE.false x
    simp [kigamiPolarizedEnergy_def, kigamiResistanceENNReal_def, hE']
  have hfin_add : kigamiResistanceENNReal R (f + g) < ⊤ := by
    have hle : kigamiResistanceENNReal R (f + g) ≤
        ENNReal.ofReal (2 * (kigamiResistanceENNReal R f).toReal +
          2 * (kigamiResistanceENNReal R g).toReal) := by
      rw [kigamiResistanceENNReal_def]
      refine iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal ?_
      have hnn := networkEnergy_nonneg (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1)
      have hfA := networkEnergy_le_kigamiResistanceENNReal_toReal hf hA
      have hgA := networkEnergy_le_kigamiResistanceENNReal_toReal hg hA
      have hpair : networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) +
          networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) =
          2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) +
            2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ g a.1) := by
        let w := traceConductanceWeight R A
        let fA : A → ℝ := fun a ↦ f a.1
        let gA : A → ℝ := fun a ↦ g a.1
        rw [networkEnergy_def, networkEnergy_def, networkEnergy_def, networkEnergy_def,
          show (fun a : A ↦ f a.1 + g a.1) = fA + gA from rfl,
          show (fun a : A ↦ f a.1 - g a.1) = fA - gA from rfl,
          networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right,
          networkDirichlet_sub_left, networkDirichlet_sub_right, networkDirichlet_sub_right,
          networkDirichlet_symm w gA fA]
        ring
      change networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) ≤ _
      linarith
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hfin_sub : kigamiResistanceENNReal R (f - g) < ⊤ := by
    have hle : kigamiResistanceENNReal R (f - g) ≤
        ENNReal.ofReal (2 * (kigamiResistanceENNReal R f).toReal +
          2 * (kigamiResistanceENNReal R g).toReal) := by
      rw [kigamiResistanceENNReal_def]
      refine iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal ?_
      have hnn := networkEnergy_nonneg (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1)
      have hfA := networkEnergy_le_kigamiResistanceENNReal_toReal hf hA
      have hgA := networkEnergy_le_kigamiResistanceENNReal_toReal hg hA
      have hpair : networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) +
          networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) =
          2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1) +
            2 * networkEnergy (traceConductanceWeight R A) (fun a : A ↦ g a.1) := by
        let w := traceConductanceWeight R A
        let fA : A → ℝ := fun a ↦ f a.1
        let gA : A → ℝ := fun a ↦ g a.1
        rw [networkEnergy_def, networkEnergy_def, networkEnergy_def, networkEnergy_def,
          show (fun a : A ↦ f a.1 + g a.1) = fA + gA from rfl,
          show (fun a : A ↦ f a.1 - g a.1) = fA - gA from rfl,
          networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right,
          networkDirichlet_sub_left, networkDirichlet_sub_right, networkDirichlet_sub_right,
          networkDirichlet_symm w gA fA]
        ring
      change networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) ≤ _
      linarith
    exact hle.trans_lt ENNReal.ofReal_lt_top
  let B : ℝ :=
    Real.sqrt ((kigamiResistanceENNReal R f).toReal * (kigamiResistanceENNReal R g).toReal)
  classical
  have habs_le : |kigamiPolarizedEnergy R f g| ≤ B := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨A₁, hA₁, h1⟩ := exists_finset_sub_lt_networkEnergy hfin_add hε
    obtain ⟨A₂, hA₂, h2⟩ := exists_finset_sub_lt_networkEnergy hfin_sub hε
    let A : Finset K := A₁ ∪ A₂
    have hA : A.Nonempty := hA₁.mono Finset.subset_union_left
    have hm₁ := networkEnergy_traceConductanceWeight_mono hR hA₁
      (Finset.subset_union_left : A₁ ⊆ A) (f + g)
    have hm₂ := networkEnergy_traceConductanceWeight_mono hR hA₂
      (Finset.subset_union_right : A₂ ⊆ A) (f - g)
    have hadd_le := networkEnergy_le_kigamiResistanceENNReal_toReal hfin_add hA
    have hsub_le := networkEnergy_le_kigamiResistanceENNReal_toReal hfin_sub hA
    change (kigamiResistanceENNReal R (f + g)).toReal - ε <
      networkEnergy (traceConductanceWeight R A₁) (fun a : A₁ ↦ f a.1 + g a.1) at h1
    change (kigamiResistanceENNReal R (f - g)).toReal - ε <
      networkEnergy (traceConductanceWeight R A₂) (fun a : A₂ ↦ f a.1 - g a.1) at h2
    change networkEnergy (traceConductanceWeight R A₁) (fun a : A₁ ↦ f a.1 + g a.1) ≤
      networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) at hm₁
    change networkEnergy (traceConductanceWeight R A₂) (fun a : A₂ ↦ f a.1 - g a.1) ≤
      networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) at hm₂
    change networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 + g a.1) ≤ _ at hadd_le
    change networkEnergy (traceConductanceWeight R A) (fun a : A ↦ f a.1 - g a.1) ≤ _ at hsub_le
    let w := traceConductanceWeight R A
    let fA : A → ℝ := fun a ↦ f a.1
    let gA : A → ℝ := fun a ↦ g a.1
    have hpolA : networkDirichlet w fA gA =
        (1 / 4 : ℝ) * (networkEnergy w (fun a : A ↦ f a.1 + g a.1) -
          networkEnergy w (fun a : A ↦ f a.1 - g a.1)) := by
      rw [networkEnergy_def, networkEnergy_def,
        show (fun a : A ↦ f a.1 + g a.1) = fA + gA from rfl,
        show (fun a : A ↦ f a.1 - g a.1) = fA - gA from rfl,
        networkDirichlet_add_left, networkDirichlet_add_right, networkDirichlet_add_right,
        networkDirichlet_sub_left, networkDirichlet_sub_right, networkDirichlet_sub_right,
        networkDirichlet_symm w gA fA]
      ring
    have hdiff_close : |kigamiPolarizedEnergy R f g - networkDirichlet w fA gA| < ε / 2 := by
      rw [kigamiPolarizedEnergy_def, hpolA, abs_lt]
      constructor <;> linarith
    have hcsA : |networkDirichlet w fA gA| ≤ B := by
      have hsq := networkDirichlet_sq_le_mul w fA gA
      have hmul : networkEnergy w fA * networkEnergy w gA ≤
          (kigamiResistanceENNReal R f).toReal * (kigamiResistanceENNReal R g).toReal :=
        mul_le_mul (networkEnergy_le_kigamiResistanceENNReal_toReal hf hA)
          (networkEnergy_le_kigamiResistanceENNReal_toReal hg hA) (networkEnergy_nonneg _ _)
          ENNReal.toReal_nonneg
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hsq.trans hmul)
    have htri := abs_add_le (kigamiPolarizedEnergy R f g - networkDirichlet w fA gA)
      (networkDirichlet w fA gA)
    simp only [sub_add_cancel] at htri
    linarith
  have hsq : |kigamiPolarizedEnergy R f g| ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  rwa [Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hsq

end EnergyAndOscillation

section Witnesses

/-- **Non-degenerate 3-point metric, oscillation, and polarization witness** on `Fin 3` path graph:
verifies the triangle inequality (`R 0 2 ≤ R 0 1 + R 1 2`), strict oscillation bound
`(f 0 - f 2) ^ 2 ≤ R 0 2 * ℰ(f)`, exact self-energy recovery `kigamiPolarizedEnergy`, and
strictly positive resistance energy `0 < (kigamiResistanceENNReal R f).toReal`. -/
private theorem witness_resistanceMetricBridge :
    let R := effectiveResistance (SimpleGraph.pathGraph 3).unitConductance
    let f : Fin 3 → ℝ := fun i ↦ (i : ℝ)
    R 0 2 ≤ R 0 1 + R 1 2 ∧
      (f 0 - f 2) ^ 2 ≤ R 0 2 * (kigamiResistanceENNReal R f).toReal ∧
      kigamiPolarizedEnergy R f f = (kigamiResistanceENNReal R f).toReal ∧
      0 < (kigamiResistanceENNReal R f).toReal := by
  intro R f
  have hc_zero := isZeroDiagConductance_unitConductance (SimpleGraph.pathGraph 3)
  have hc_conn : ∀ x y : Fin 3, x ≠ y →
      0 < effectiveConductance (SimpleGraph.pathGraph 3).unitConductance {x} {y} :=
    fun x y hxy ↦ (SimpleGraph.pathGraph 3).effectiveConductance_singleton_pos_of_reachable
      (SimpleGraph.connected_pathGraph_add_one 2 x y) hxy
  have hmain := effectiveResistance_isKigamiResistanceMetric_and_trace hc_zero hc_conn
  have hfin : kigamiResistanceENNReal R f < ⊤ := by
    rw [hmain.2.2 f]
    exact ENNReal.ofReal_lt_top
  have henergy_eq : networkEnergy (SimpleGraph.pathGraph 3).unitConductance f = 2 := by
    rw [networkEnergy_eq_half_sum_sq]
    simp only [Fin.sum_univ_three, SimpleGraph.unitConductance_def, SimpleGraph.pathGraph_adj,
      f]
    norm_num
  refine ⟨IsKigamiResistanceMetric.triangle hmain.1 0 1 2,
    IsKigamiResistanceMetric.sq_sub_le_mul_resistance hmain.1 hfin 0 2,
    kigamiPolarizedEnergy_self R f, ?_⟩
  rw [hmain.2.2 f, henergy_eq, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- **Negative counterexample**: a distance function on `Fin 3` that is zero on the diagonal,
symmetric, and strictly positive off-diagonal yet violates the triangle inequality (`10 > 1 + 1`)
fails `Analysis.IsKigamiResistanceMetric`. -/
theorem not_isKigamiResistanceMetric_of_triangle_fail :
    let R : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if i = j then 0 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 10 else 1
    ¬ IsKigamiResistanceMetric R := by
  intro R hR
  have htri := IsKigamiResistanceMetric.triangle hR 0 1 2
  dsimp only [R] at htri
  norm_num at htri

end Witnesses

end PaperLib.Analysis
