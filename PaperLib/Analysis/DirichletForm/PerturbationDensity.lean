/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.AdmissiblePerturbation

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Core Density and Dirichlet Form Structure of Measure Perturbations

Density of the compactly supported pre-domain `prePerturbDomain Q O` inside the Hilbert space
`(measurePerturbClosedForm Q hreg O μ hadm).FormHilbert` (`[SV96, Prop 1.1]`), characterization of
when `measurePerturbDomain Q O μ` is dense in `Lp ℝ 2 m` (`m Oᶜ = 0`), and the resulting
`DirichletForm m` bundle `measurePerturbForm`.

## Main declarations

* `Analysis.DirichletForm.dense_prePerturbDomain_in_measurePerturbClosedForm`: core density of
  `prePerturbDomain Q O` in `(measurePerturbClosedForm Q hreg O μ hadm).FormHilbert`.
* `Analysis.DirichletForm.exists_prePerturbDomain_formNorm_lt`: quantitative form-norm
  approximation in `measurePerturbClosedForm.domain` by `prePerturbDomain Q O`.
* `Analysis.DirichletForm.dense_measurePerturbDomain_iff`: `measurePerturbDomain Q O μ` is dense
  in `Lp ℝ 2 m` iff `m (O : Set X)ᶜ = 0`.
* `Analysis.DirichletForm.measurePerturbForm`: the `DirichletForm m` structure when
  `measurePerturbDomain Q O μ` is dense in `Lp ℝ 2 m`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open TopologicalSpace (Opens)
open scoped CompactlySupported ENNReal InnerProductSpace

namespace Analysis

namespace DirichletForm

section DensityAndDirichletForm

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {m : Measure X}

private lemma toLpOfCc_inf (m : Measure X) [IsFiniteMeasureOnCompacts m] (f g : C_c(X, ℝ)) :
    toLpOfCc m (f ⊓ g) = toLpOfCc m f ⊓ toLpOfCc m g := Lp.ext <| by
  filter_upwards [toLpOfCc_coeFn m (f ⊓ g), Lp.coeFn_inf (toLpOfCc m f) (toLpOfCc m g),
    toLpOfCc_coeFn m f, toLpOfCc_coeFn m g] with x h1 h2 h3 h4
  rw [h1, h2, Pi.inf_apply, h3, h4]; rfl

private lemma abs_max_sub_max_le' (a b c d : ℝ) : |max a b - max c d| ≤ |a - c| + |b - d| := by
  have h1 (p q r s : ℝ) : max p q - max r s ≤ |p - r| + |q - s| :=
    sub_le_iff_le_add'.mpr (max_le
      (by linarith [le_max_left r s, sub_le_iff_le_add'.mp (le_abs_self (p - r)),
        abs_nonneg (q - s)])
      (by linarith [le_max_right r s, sub_le_iff_le_add'.mp (le_abs_self (q - s)),
        abs_nonneg (p - r)]))
  exact abs_sub_le_iff.mpr ⟨h1 a b c d, by simpa [abs_sub_comm] using h1 c d a b⟩

private lemma abs_min_sub_min_le (a b c d : ℝ) : |min a b - min c d| ≤ |a - c| + |b - d| := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [min_eq_left hab, min_eq_left hcd]; linarith [abs_nonneg (b - d)]
  · rw [min_eq_left hab, min_eq_right hcd, abs_le]
    exact ⟨by linarith [neg_le_abs (a - c), abs_nonneg (b - d)],
      by linarith [le_abs_self (b - d), abs_nonneg (a - c)]⟩
  · rw [min_eq_right hab, min_eq_left hcd, abs_le]
    exact ⟨by linarith [neg_le_abs (b - d), abs_nonneg (a - c)],
      by linarith [le_abs_self (a - c), abs_nonneg (b - d)]⟩
  · rw [min_eq_right hab, min_eq_right hcd]; linarith [abs_nonneg (a - c)]

omit [TopologicalSpace X] [BorelSpace X] in
private lemma lp_norm_sq_eq_integral' (w : Lp ℝ 2 m) : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])

omit [MeasurableSpace X] [BorelSpace X] in
private lemma tsupport_cc_mul_subset_left (f g : C_c(X, ℝ)) :
    tsupport ((f * g : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) :=
  closure_minimal (fun _ hx ↦ subset_tsupport _ fun h0 ↦ hx
    (by rw [CompactlySupportedContinuousMap.mul_apply, h0, zero_mul])) isClosed_closure

private lemma memLp_top_toLpOfCc_of_bound (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (f : C_c(X, ℝ)) {B : ℝ} (hfB : ∀ x, |f x| ≤ B) :
    MemLp ((toLpOfCc m f : Lp ℝ 2 m) : X → ℝ) ⊤ m :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _) B
    ((toLpOfCc_coeFn m f).mono fun x hx ↦ by rw [Real.norm_eq_abs, hx]; exact hfB x)

omit [BorelSpace X] in
private lemma cap_union_eq_left_of_isPolar {Q : DirichletForm m} {A B : Set X} (hB : IsPolar Q B) :
    cap Q (A ∪ B) ≤ cap Q A := by
  rw [isPolar_iff] at hB
  let S : ℕ → Set X := fun n ↦ if n = 0 then A else B
  have hsub : A ∪ B ⊆ ⋃ n : ℕ, S n := fun x hx ↦
    hx.elim (fun h ↦ mem_iUnion.mpr ⟨0, by simpa [S] using h⟩)
      (fun h ↦ mem_iUnion.mpr ⟨1, by simpa [S] using h⟩)
  refine (cap_mono Q hsub).trans ((cap_iUnion_le Q S).trans ?_)
  have htsum : ∑' n : ℕ, cap Q (S n) = cap Q A := by
    have hrest : ∀ n ≠ 0, cap Q (S n) = 0 := fun n hn ↦ by simp [S, hn, hB]
    simpa [S] using tsum_eq_single 0 hrest
  exact le_of_eq htsum

private def truncZero (c x : ℝ) : ℝ := min (max x 0) c

private lemma truncZero_zero {c : ℝ} (hc : 0 ≤ c) : truncZero c 0 = 0 := by
  dsimp only [truncZero]; rw [max_self, min_eq_left hc]

private lemma abs_truncZero_sub_le (c x y : ℝ) : |truncZero c x - truncZero c y| ≤ |x - y| := by
  refine (abs_min_sub_min_le (max x 0) c (max y 0) c).trans ?_
  rw [sub_self, abs_zero, add_zero]
  have h := abs_max_sub_max_le' x 0 y 0; simpa only [sub_self, abs_zero, add_zero] using h

private lemma continuous_truncZero (c : ℝ) : Continuous (truncZero c) :=
  (continuous_id.max continuous_const).min continuous_const

private lemma exists_cc_bounded_approx_and_cutoff [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (u : Q.domain) (hu0 : 0 ≤ (u : Lp ℝ 2 m))
    {M : ℝ} (hM : 0 < M) (huM : ∀ᵐ x ∂m, ((u : Lp ℝ 2 m) : X → ℝ) x ≤ M) {f : X → ℝ}
    (hf_qc : IsQuasiContinuous Q f) (huf : (u : X → ℝ) =ᵐ[m] f)
    (hO : QuasiEverywhere Q (fun x ↦ x ∉ (O : Set X) → f x = 0))
    {ε δ η : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ) (hη_pos : 0 < η) (hη_le_one : η ≤ 1)
    (hη_le_r1 : η ≤ ε * δ / (10 * (M + 2))) (hη_le_r2 : η ≤ δ / (4 * (M + 2))) :
    ∃ (φ e : C_c(X, ℝ)) (hφD : toLpOfCc m φ ∈ Q.domain) (heD : toLpOfCc m e ∈ Q.domain),
      (∀ x, φ x ∈ Icc 0 M) ∧ Q.formNorm ⟨toLpOfCc m φ, hφD⟩ ≤ Q.formNorm u + 1 ∧
      ‖toLpOfCc m φ - (u : Lp ℝ 2 m)‖ < η ∧ (∀ x, e x ∈ Icc (0 : ℝ) 1) ∧
      EqOn e 1 ((tsupport (φ : X → ℝ) \ (O : Set X)) ∩ {x : X | δ ≤ φ x}) ∧
      Q.formNormSq ⟨toLpOfCc m e, heD⟩ <
        min (ε ^ 2 / (25 * (M + 2) ^ 2)) (1 / (4 * (M + 2) ^ 2)) := by
  obtain ⟨φ₀₀, hφ₀₀D, hφ₀₀_norm⟩ := (isRegularDirichletForm_iff_forall_lt.mp hreg).2 u hη_pos
  let T₁ : C(ℝ, ℝ) := ⟨truncZero M, continuous_truncZero M⟩
  let φ : C_c(X, ℝ) := φ₀₀.compLeft T₁
  obtain ⟨hφD, hφ_form⟩ :=
    toLpOfCc_compLeft_mem_domain Q hφ₀₀D (T := T₁) (truncZero_zero hM.le) (abs_truncZero_sub_le M)
  have hφ_Icc (x : X) : φ x ∈ Icc 0 M := by
    rw [CompactlySupportedContinuousMap.compLeft_apply (truncZero_zero hM.le)]
    exact ⟨le_min (le_max_right _ _) hM.le, min_le_right _ _⟩
  have hφ_L2 : ‖toLpOfCc m φ - (u : Lp ℝ 2 m)‖ ≤ ‖toLpOfCc m φ₀₀ - (u : Lp ℝ 2 m)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Lp.coeFn_sub (toLpOfCc m φ) (u : Lp ℝ 2 m), toLpOfCc_coeFn m φ,
      Lp.coeFn_sub (toLpOfCc m φ₀₀) (u : Lp ℝ 2 m), toLpOfCc_coeFn m φ₀₀,
      (Lp.coeFn_nonneg (u : Lp ℝ 2 m)).mpr hu0, huM] with x h1 h2 h3 h4 hu0x huMx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, Pi.sub_apply, h2,
      CompactlySupportedContinuousMap.compLeft_apply (truncZero_zero hM.le), h3, Pi.sub_apply, h4]
    rw [Pi.zero_apply] at hu0x
    have hTu : T₁ ((u : Lp ℝ 2 m) x) = (u : Lp ℝ 2 m) x := by
      change min (max ((u : Lp ℝ 2 m) x) 0) M = (u : Lp ℝ 2 m) x
      rw [max_eq_left hu0x, min_eq_left huMx]
    conv_lhs => rw [← hTu]
    exact abs_truncZero_sub_le M _ _
  have hφ₀₀_L2 : ‖toLpOfCc m φ₀₀ - (u : Lp ℝ 2 m)‖ < η := by
    have h1 := (Q.norm_le_formNorm _).trans_lt hφ₀₀_norm
    rwa [Submodule.coe_sub] at h1
  have hφ_L2_lt : ‖toLpOfCc m φ - (u : Lp ℝ 2 m)‖ < η := hφ_L2.trans_lt hφ₀₀_L2
  have hφ_fN : Q.formNorm ⟨toLpOfCc m φ, hφD⟩ ≤ Q.formNorm u + 1 := by
    have hnorm_le : Q.formNorm ⟨toLpOfCc m φ, hφD⟩ ≤ Q.formNorm ⟨toLpOfCc m φ₀₀, hφ₀₀D⟩ := by
      rw [ClosedMarkovForm.formNorm_def, ClosedMarkovForm.formNorm_def,
        ClosedMarkovForm.formNormSq_def, ClosedMarkovForm.formNormSq_def]
      refine Real.sqrt_le_sqrt (add_le_add hφ_form (pow_le_pow_left₀ (norm_nonneg _) ?_ 2))
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [toLpOfCc_coeFn m φ, toLpOfCc_coeFn m φ₀₀] with x h1 h2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
        CompactlySupportedContinuousMap.compLeft_apply (truncZero_zero hM.le)]
      change |truncZero M (φ₀₀ x)| ≤ |φ₀₀ x|
      simpa only [truncZero_zero hM.le, sub_zero] using abs_truncZero_sub_le M (φ₀₀ x) 0
    have htri : Q.formNorm ⟨toLpOfCc m φ₀₀, hφ₀₀D⟩ ≤
        Q.formNorm (⟨toLpOfCc m φ₀₀, hφ₀₀D⟩ - u) + Q.formNorm u := by
      let H := ClosedMarkovForm.FormHilbert Q.toClosedMarkovForm
      have h1 := norm_le_norm_sub_add (⟨⟨toLpOfCc m φ₀₀, hφ₀₀D⟩⟩ : H) ⟨u⟩
      rw [ClosedMarkovForm.FormHilbert.norm_eq_formNorm,
        ClosedMarkovForm.FormHilbert.norm_eq_formNorm,
        ClosedMarkovForm.FormHilbert.norm_eq_formNorm] at h1
      exact h1
    exact hnorm_le.trans (htri.trans (by linarith [hφ₀₀_norm, hη_le_one]))
  let F : Set X := tsupport (φ : X → ℝ) \ (O : Set X)
  let K₁ : Set X := F ∩ {x : X | δ ≤ φ x}
  have hK₁ : IsCompact K₁ :=
    φ.hasCompactSupport.of_isClosed_subset
      (((isClosed_tsupport (φ : X → ℝ)).inter O.isOpen.isClosed_compl).inter
        (isClosed_le continuous_const φ.continuous)) (Set.inter_subset_left.trans Set.sdiff_subset)
  let r_e : ℝ := min (ε ^ 2 / (25 * (M + 2) ^ 2)) (1 / (4 * (M + 2) ^ 2))
  have hr_e_pos : 0 < r_e := by positivity
  have hcap_K₁ : cap Q K₁ < ENNReal.ofReal r_e := by
    have hK₁_sub : K₁ ⊆
        {x : X | δ / 2 < |φ₀₀ x - f x|} ∪ {x : X | ¬ (x ∉ (O : Set X) → f x = 0)} := by
      intro x ⟨⟨_, hxO⟩, hxδ⟩
      by_cases hfx : f x = 0
      · left
        have hφ₀₀_ge : δ ≤ φ₀₀ x := by
          change δ ≤ φ₀₀.compLeft T₁ x at hxδ
          rw [CompactlySupportedContinuousMap.compLeft_apply (truncZero_zero hM.le)] at hxδ
          change δ ≤ min (max (φ₀₀ x) 0) M at hxδ
          by_contra! hlt
          have h1 : max (φ₀₀ x) 0 < δ := max_lt hlt hδ_pos
          linarith [min_le_left (max (φ₀₀ x) 0) M]
        change δ / 2 < |φ₀₀ x - f x|
        rw [hfx, sub_zero, abs_of_nonneg (hδ_pos.le.trans hφ₀₀_ge)]
        linarith
      · right; exact not_imp.mpr ⟨hxO, hfx⟩
    have hpol : IsPolar Q {x : X | ¬ (x ∉ (O : Set X) → f x = 0)} := (quasiEverywhere_iff Q).mp hO
    have hqc_diff : IsQuasiContinuous Q (fun x ↦ φ₀₀ x - f x) := by
      rw [show (fun x ↦ φ₀₀ x - f x) = fun x ↦ φ₀₀ x + (-1) * f x by ext x; ring]
      exact (IsQuasiContinuous.of_continuous Q (φ₀₀.continuous : Continuous fun x ↦ φ₀₀ x)).add
        (hf_qc.smul (-1))
    have hdiff_ae : (((⟨toLpOfCc m φ₀₀, hφ₀₀D⟩ - u : Q.domain) : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
        fun x ↦ φ₀₀ x - f x := by
      let u₀ : Q.domain := ⟨toLpOfCc m φ₀₀, hφ₀₀D⟩
      change ((u₀ - u : Q.domain) : Lp ℝ 2 m) =ᵐ[m] _
      rw [Submodule.coe_sub Q.domain u₀ u]
      filter_upwards [Lp.coeFn_sub (toLpOfCc m φ₀₀) (u : Lp ℝ 2 m), toLpOfCc_coeFn m φ₀₀,
        huf] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hbd := cap_setOf_gt_abs_le_of_isQuasiContinuous Q hqc_diff hdiff_ae (r := δ / 2)
      (by positivity)
    have hlt_r : Q.formNormSq (⟨toLpOfCc m φ₀₀, hφ₀₀D⟩ - u) / (δ / 2) ^ 2 < r_e := by
      have h1 : Q.formNormSq (⟨toLpOfCc m φ₀₀, hφ₀₀D⟩ - u) < η ^ 2 := by
        rw [← Q.formNorm_sq]
        exact pow_lt_pow_left₀ hφ₀₀_norm (Q.formNorm_nonneg _) two_ne_zero
      have h2 : Q.formNormSq (⟨toLpOfCc m φ₀₀, hφ₀₀D⟩ - u) / (δ / 2) ^ 2 < 4 * η ^ 2 / δ ^ 2 := by
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, div_div_eq_mul_div, mul_comm _ 4]
        exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left h1 (by norm_num)) (sq_pos_of_pos hδ_pos)
      have hM2 : M + 2 ≠ 0 := by positivity
      have h3 : 4 * η ^ 2 / δ ^ 2 ≤ r_e := by
        refine le_min ?_ ?_
        · refine (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mpr ?_
          rw [show ε ^ 2 / (25 * (M + 2) ^ 2) * δ ^ 2 = 4 * (ε * δ / (10 * (M + 2))) ^ 2 by
            field_simp; ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη_pos.le hη_le_r1 2) (by norm_num)
        · refine (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mpr ?_
          rw [show 1 / (4 * (M + 2) ^ 2) * δ ^ 2 = 4 * (δ / (4 * (M + 2))) ^ 2 by
            field_simp]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη_pos.le hη_le_r2 2) (by norm_num)
      exact h2.trans_le h3
    exact ((cap_mono Q hK₁_sub).trans (cap_union_eq_left_of_isPolar hpol)).trans_lt
      (hbd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr_e_pos).mpr hlt_r))
  rw [cap_isCompact_eq_iInf_cc Q hreg hK₁] at hcap_K₁
  obtain ⟨e₀, h1⟩ := iInf_lt_iff.mp hcap_K₁
  obtain ⟨he₀D, h2⟩ := iInf_lt_iff.mp h1
  obtain ⟨he₀K, he₀_norm⟩ := iInf_lt_iff.mp h2
  have he₀_lt : Q.formNormSq ⟨toLpOfCc m e₀, he₀D⟩ < r_e :=
    (ENNReal.ofReal_lt_ofReal_iff hr_e_pos).mp he₀_norm
  let Te : C(ℝ, ℝ) := ⟨unitCutoff, continuous_unitCutoff⟩
  let e : C_c(X, ℝ) := e₀.compLeft Te
  obtain ⟨heD, he_form⟩ :=
    toLpOfCc_compLeft_mem_domain Q he₀D (T := Te) unitCutoff_zero abs_unitCutoff_sub_le
  have he_Icc (x : X) : e x ∈ Icc (0 : ℝ) 1 := by
    rw [CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero]
    exact unitCutoff_mem_Icc _
  have he_K₁ : EqOn e 1 K₁ := fun x hxK ↦ by
    rw [CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero, Pi.one_apply]
    exact unitCutoff_of_one_le (he₀K x hxK)
  have he_norm_sq : Q.formNormSq ⟨toLpOfCc m e, heD⟩ < r_e := by
    refine lt_of_le_of_lt ?_ he₀_lt
    rw [ClosedMarkovForm.formNormSq_def, ClosedMarkovForm.formNormSq_def]
    refine add_le_add he_form (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [toLpOfCc_coeFn m e, toLpOfCc_coeFn m e₀] with x h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
      CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero]
    change |unitCutoff (e₀ x)| ≤ |e₀ x|
    simpa only [unitCutoff_zero, sub_zero] using abs_unitCutoff_sub_le (e₀ x) 0
  exact ⟨φ, e, hφD, heD, hφ_Icc, hφ_fN, hφ_L2_lt, he_Icc, he_K₁, he_norm_sq⟩

private lemma exists_cc_nonneg_tsupport_subset_of_bounded [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (u : Q.domain) (hu0 : 0 ≤ (u : Lp ℝ 2 m))
    {M : ℝ} (hM : 0 < M) (huM : ∀ᵐ x ∂m, ((u : Lp ℝ 2 m) : X → ℝ) x ≤ M) {f : X → ℝ}
    (hf_qc : IsQuasiContinuous Q f) (huf : (u : X → ℝ) =ᵐ[m] f)
    (hO : QuasiEverywhere Q (fun x ↦ x ∉ (O : Set X) → f x = 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : C_c(X, ℝ)) (hhD : toLpOfCc m h ∈ Q.domain), (∀ x, 0 ≤ h x) ∧
      tsupport (h : X → ℝ) ⊆ (O : Set X) ∧
      Q.formNormSq ⟨toLpOfCc m h, hhD⟩ ≤ 2 * (Q.formNorm u + 1) ^ 2 + 2 ∧
      ‖toLpOfCc m h - (u : Lp ℝ 2 m)‖ < ε := by
  let δn (n : ℕ) : ℝ := min (M / 2) (1 / ((n : ℝ) + 1))
  have hδn_pos (n : ℕ) : 0 < δn n := lt_min (by positivity) (by positivity)
  have htz_mem (n : ℕ) : MemLp (fun x ↦ truncZero (2 * δn n) ((u : Lp ℝ 2 m) x)) 2 m :=
    MemLp.of_le_mul (c := 1) (Lp.memLp (u : Lp ℝ 2 m))
      ((continuous_truncZero _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := abs_truncZero_sub_le (2 * δn n) ((u : Lp ℝ 2 m) x) 0
        rwa [truncZero_zero (by linarith [hδn_pos n]), sub_zero, sub_zero] at h1)
  let gn (n : ℕ) : Lp ℝ 2 m := (htz_mem n).toLp (fun x ↦ truncZero (2 * δn n) ((u : Lp ℝ 2 m) x))
  have hgn_tend : Tendsto (fun n ↦ ‖gn n‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ ∫ x, ((gn n : Lp ℝ 2 m) x) ^ 2 ∂m) atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence
        (F := fun (n : ℕ) (x : X) ↦ ((gn n : Lp ℝ 2 m) x) ^ 2)
        (fun x ↦ ((u : Lp ℝ 2 m) x) ^ 2) (fun n ↦ (Lp.aestronglyMeasurable _).pow 2)
        (Lp.memLp (u : Lp ℝ 2 m)).integrable_sq
        (fun n ↦ (htz_mem n).coeFn_toLp.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), hx, ← sq_abs, ← sq_abs ((u : Lp ℝ 2 m) x)]
          have h1 : |truncZero (2 * δn n) ((u : Lp ℝ 2 m) x)| ≤ |(u : Lp ℝ 2 m) x| := by
            have h2 := abs_truncZero_sub_le (2 * δn n) ((u : Lp ℝ 2 m) x) 0
            rwa [truncZero_zero (by linarith [hδn_pos n]), sub_zero, sub_zero] at h2
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
        ((ae_all_iff.mpr fun n ↦ (htz_mem n).coeFn_toLp).mono fun x hx ↦ by
          have h0 : Tendsto (fun n : ℕ ↦ (2 * δn n) ^ 2) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
              simpa only [mul_zero, one_div] using
                tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            exact squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by
              have hle : 0 ≤ 2 * δn n := by linarith [hδn_pos n]
              have hle2 : 2 * δn n ≤ 2 * (1 / ((n : ℝ) + 1)) := by
                dsimp only [δn]; linarith [min_le_right (M / 2) (1 / ((n : ℝ) + 1))]
              exact pow_le_pow_left₀ hle hle2 2) (by simpa using h1.pow 2)
          exact squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by
            rw [hx n, ← sq_abs]
            have hnn : 0 ≤ truncZero (2 * δn n) ((u : Lp ℝ 2 m) x) :=
              le_min (le_max_right _ _) (by linarith [hδn_pos n])
            have hle : truncZero (2 * δn n) ((u : Lp ℝ 2 m) x) ≤ 2 * δn n := min_le_right _ _
            rw [abs_of_nonneg hnn]
            exact pow_le_pow_left₀ hnn hle 2) h0)
      simpa only [integral_zero] using hdom
    have hnorm_sq : Tendsto (fun n ↦ ‖gn n‖ ^ 2) atTop (𝓝 0) := by
      refine hsq.congr fun n ↦ ?_; rw [lp_norm_sq_eq_integral']
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm_sq.sqrt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgn_tend (ε / 5) (by positivity)
  have hgnN : ‖gn N‖ < ε / 5 := by
    have h := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  let δ : ℝ := δn N
  have hδ_pos : 0 < δ := hδn_pos N
  let η : ℝ := min (min (ε / 5) 1) (min (ε * δ / (10 * (M + 2))) (δ / (4 * (M + 2))))
  have hη_pos : 0 < η := by positivity
  have hη_le_one : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_eps : η ≤ ε / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_r1 : η ≤ ε * δ / (10 * (M + 2)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_r2 : η ≤ δ / (4 * (M + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ, e, hφD, heD, hφ_Icc, hφ_fN, hφ_L2_lt, he_Icc, he_K₁, he_norm_sq⟩ :=
    exists_cc_bounded_approx_and_cutoff Q hreg O u hu0 hM huM hf_qc huf hO hε hδ_pos
      hη_pos hη_le_one hη_le_r1 hη_le_r2
  let F : Set X := tsupport (φ : X → ℝ) \ (O : Set X)
  let K₁ : Set X := F ∩ {x : X | δ ≤ φ x}
  let r_e : ℝ := min (ε ^ 2 / (25 * (M + 2) ^ 2)) (1 / (4 * (M + 2) ^ 2))
  let subShift (t : ℝ) : ℝ := max (t - 2 * δ) 0
  have hss_zero : subShift 0 = 0 := by
    dsimp only [subShift]; rw [zero_sub, max_eq_right (by linarith)]
  have hss_lip (x y : ℝ) : |subShift x - subShift y| ≤ |x - y| := by
    simpa only [subShift, sub_self, abs_zero, add_zero, sub_sub_sub_cancel_right] using
      abs_max_sub_max_le' (x - 2 * δ) 0 (y - 2 * δ) 0
  let T₀ : C(ℝ, ℝ) := ⟨subShift, (continuous_id.sub continuous_const).max continuous_const⟩
  let φ₀ : C_c(X, ℝ) := φ.compLeft T₀
  obtain ⟨hφ₀D, hφ₀_form⟩ := toLpOfCc_compLeft_mem_domain Q hφD (T := T₀) hss_zero hss_lip
  have hφ₀_le (x : X) : 0 ≤ φ₀ x ∧ φ₀ x ≤ φ x := by
    rw [CompactlySupportedContinuousMap.compLeft_apply hss_zero]
    exact ⟨le_max_right _ _, max_le (by linarith) (hφ_Icc x).1⟩
  have hφ₀_norm : Q.formNorm ⟨toLpOfCc m φ₀, hφ₀D⟩ ≤ Q.formNorm u + 1 := by
    refine le_trans ?_ hφ_fN
    rw [ClosedMarkovForm.formNorm_def, ClosedMarkovForm.formNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [ClosedMarkovForm.formNormSq_def, ClosedMarkovForm.formNormSq_def]
    refine add_le_add hφ₀_form (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [toLpOfCc_coeFn m φ₀, toLpOfCc_coeFn m φ] with x h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2, abs_of_nonneg (hφ₀_le x).1,
      abs_of_nonneg (hφ_Icc x).1]
    exact (hφ₀_le x).2
  let h : C_c(X, ℝ) := (φ₀ - (M + 1) • e) ⊔ 0
  have hhD : toLpOfCc m h ∈ Q.domain :=
    Q.isSublattice_ccSubmodule.posPart_mem
      (Q.ccSubmodule.sub_mem hφ₀D (Q.ccSubmodule.smul_mem _ heD))
  refine ⟨h, hhD, fun x ↦ le_max_right _ _, ?_, ?_, ?_⟩
  · let U₁ : Set X := {x : X | φ x < 2 * δ}
    let U₂ : Set X := {x : X | M / (M + 1) < e x}
    have hU_open : IsOpen (U₁ ∪ U₂) :=
      (isOpen_lt φ.continuous continuous_const).union (isOpen_lt continuous_const e.continuous)
    have hO_sub : (O : Set X)ᶜ ⊆ U₁ ∪ U₂ := by
      intro x hxO
      by_cases hx1 : φ x < 2 * δ
      · exact Or.inl hx1
      · right
        have hge : 2 * δ ≤ φ x := not_lt.mp hx1
        have hxF : x ∈ F := ⟨subset_tsupport _ (fun h0 ↦ by linarith [hge, hδ_pos]), hxO⟩
        have hxK₁ : x ∈ K₁ := ⟨hxF, by change δ ≤ φ x; linarith⟩
        change M / (M + 1) < e x
        rw [he_K₁ hxK₁, Pi.one_apply, div_lt_one (by positivity)]
        linarith
    have hh_zero : ∀ x ∈ U₁ ∪ U₂, h x = 0 := fun x hx ↦ by
      change max (φ₀ x - (M + 1) * e x) 0 = 0
      refine max_eq_right (sub_nonpos.mpr ?_)
      rcases hx with hx1 | hx2
      · have hx1' : φ x < 2 * δ := hx1
        have hφ₀0 : φ₀ x = 0 := by
          rw [CompactlySupportedContinuousMap.compLeft_apply hss_zero]
          exact max_eq_right (by change φ x - 2 * δ ≤ 0; linarith)
        rw [hφ₀0]; exact mul_nonneg (by positivity) (he_Icc x).1
      · have hM1 : M < (M + 1) * e x := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp hx2
          linarith
        exact ((hφ₀_le x).2.trans (hφ_Icc x).2).trans hM1.le
    refine (closure_minimal (fun x hx ↦ ?_) hU_open.isClosed_compl).trans
      fun x hx ↦ by_contra fun hxO ↦ hx (hO_sub hxO)
    intro hxU; exact hx (hh_zero x hxU)
  · let u₁ : Q.domain := ⟨toLpOfCc m φ₀, hφ₀D⟩
    let u₂ : Q.domain := ⟨toLpOfCc m e, heD⟩
    let w : Q.domain := u₁ - (M + 1) • u₂
    have hpos_form := Q.posPart_form_le w
    have hsub_lp : (w : Lp ℝ 2 m) = toLpOfCc m φ₀ - (M + 1) • toLpOfCc m e := by
      change ((u₁ - (M + 1) • u₂ : Q.domain) : Lp ℝ 2 m) = u₁.1 - (M + 1) • u₂.1
      rw [Submodule.coe_sub Q.domain u₁ ((M + 1) • u₂), Submodule.coe_smul]
    have hform_lp : (w : Lp ℝ 2 m) ⊔ 0 = toLpOfCc m h := by
      rw [hsub_lp]
      dsimp only [h]
      rw [toLpOfCc_sup, toLpOfCc_sub, toLpOfCc_smul, toLpOfCc_zero]
    have hform_eq : (⟨(w : Lp ℝ 2 m) ⊔ 0, Q.posPart_mem_domain w⟩ : Q.domain) =
        ⟨toLpOfCc m h, hhD⟩ := Subtype.ext hform_lp
    have hpos_form' : Q.form ⟨toLpOfCc m h, hhD⟩ ⟨toLpOfCc m h, hhD⟩ ≤ Q.form w w := by
      rw [← hform_eq]; exact hpos_form
    have hh_L2 : ‖toLpOfCc m h‖ ≤ ‖(w : Lp ℝ 2 m)‖ := by
      rw [hsub_lp, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [toLpOfCc_coeFn m h,
        Lp.coeFn_sub (toLpOfCc m φ₀) ((M + 1) • toLpOfCc m e),
        Lp.coeFn_smul (M + 1) (toLpOfCc m e), toLpOfCc_coeFn m φ₀,
        toLpOfCc_coeFn m e] with x hx hsub hsmul h1 h2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hx, hsub, Pi.sub_apply, hsmul, Pi.smul_apply,
        smul_eq_mul, h1, h2]
      change |max (φ₀ x - (M + 1) * e x) 0| ≤ |φ₀ x - (M + 1) * e x|
      rcases le_total (φ₀ x - (M + 1) * e x) 0 with hle | hle
      · rw [max_eq_right hle, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left hle]
    have hsq_le : Q.formNormSq ⟨toLpOfCc m h, hhD⟩ ≤ Q.formNormSq w := by
      rw [ClosedMarkovForm.formNormSq_def, ClosedMarkovForm.formNormSq_def]
      exact add_le_add hpos_form' (pow_le_pow_left₀ (norm_nonneg _) hh_L2 2)
    let H := ClosedMarkovForm.FormHilbert Q.toClosedMarkovForm
    have hH_le : Q.formNormSq w ≤ 2 * Q.formNormSq u₁ + 2 * (M + 1) ^ 2 * Q.formNormSq u₂ := by
      have h1 : ‖(⟨u₁⟩ : H) - (M + 1) • ⟨u₂⟩‖ ^ 2 ≤
          2 * ‖(⟨u₁⟩ : H)‖ ^ 2 + 2 * ‖((M + 1) • ⟨u₂⟩ : H)‖ ^ 2 := by
        have htri := norm_sub_le (⟨u₁⟩ : H) ((M + 1) • ⟨u₂⟩)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖(⟨u₁⟩ : H)‖ - ‖((M + 1) • ⟨u₂⟩ : H)‖)]
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq,
        ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq, norm_smul, Real.norm_of_nonneg
          (by positivity), mul_pow, ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq] at h1
      simpa only [mul_assoc, ClosedMarkovForm.FormHilbert.val_sub,
        ClosedMarkovForm.FormHilbert.val_smul] using h1
    have h1 : Q.formNormSq u₁ ≤ (Q.formNorm u + 1) ^ 2 := by
      rw [← Q.formNorm_sq]
      exact pow_le_pow_left₀ (Q.formNorm_nonneg _) hφ₀_norm 2
    have h2 : 2 * (M + 1) ^ 2 * Q.formNormSq u₂ ≤ 2 := by
      have hr : r_e ≤ 1 / (4 * (M + 2) ^ 2) := min_le_right _ _
      have hbd : (M + 1) ^ 2 * r_e ≤ 1 / 4 := by
        have hle := mul_le_mul_of_nonneg_left hr (sq_nonneg (M + 1))
        have hm : (M + 1) ^ 2 * (1 / (4 * (M + 2) ^ 2)) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hle.trans hm
      nlinarith [he_norm_sq]
    exact hsq_le.trans (hH_le.trans (by linarith))
  · have h_e : (M + 1) * ‖toLpOfCc m e‖ ≤ ε / 5 := by
      have hL2_le : ‖toLpOfCc m e‖ ^ 2 ≤ Q.formNormSq ⟨toLpOfCc m e, heD⟩ := by
        rw [ClosedMarkovForm.formNormSq_def]; exact le_add_of_nonneg_left (Q.nonneg _)
      have hre : r_e ≤ ε ^ 2 / (25 * (M + 2) ^ 2) := min_le_left _ _
      have hsq : ((M + 1) * ‖toLpOfCc m e‖) ^ 2 ≤ (ε / 5) ^ 2 := by
        rw [mul_pow, div_pow]
        have hlt :=
          (mul_le_mul_of_nonneg_left (hL2_le.trans he_norm_sq.le) (sq_nonneg (M + 1))).trans
            (mul_le_mul_of_nonneg_left hre (sq_nonneg (M + 1)))
        have hm : (M + 1) ^ 2 * (ε ^ 2 / (25 * (M + 2) ^ 2)) ≤ ε ^ 2 / 5 ^ 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ε]
        exact hlt.trans hm
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have h_hφ₀ : ‖toLpOfCc m h - toLpOfCc m φ₀‖ ≤ ε / 5 := by
      have hle : ‖toLpOfCc m h - toLpOfCc m φ₀‖ ≤ (M + 1) * ‖toLpOfCc m e‖ := by
        have hle' : ‖toLpOfCc m h - toLpOfCc m φ₀‖ ≤ ‖(M + 1) • toLpOfCc m e‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
          filter_upwards [Lp.coeFn_sub (toLpOfCc m h) (toLpOfCc m φ₀), toLpOfCc_coeFn m h,
            toLpOfCc_coeFn m φ₀, Lp.coeFn_smul (M + 1) (toLpOfCc m e),
            toLpOfCc_coeFn m e] with x h1 h2 h3 h4 h5
          rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, Pi.sub_apply, h2, h3, h4, Pi.smul_apply,
            smul_eq_mul, h5]
          change |max (φ₀ x - (M + 1) * e x) 0 - φ₀ x| ≤ |(M + 1) * e x|
          rw [abs_of_nonneg (mul_nonneg (by positivity) (he_Icc x).1)]
          rcases le_total (φ₀ x - (M + 1) * e x) 0 with hlt | hlt
          · rw [max_eq_right hlt, zero_sub, abs_neg, abs_of_nonneg (hφ₀_le x).1]; linarith
          · rw [max_eq_left hlt, sub_sub_cancel_left, abs_neg,
              abs_of_nonneg (mul_nonneg (by positivity) (he_Icc x).1)]
        rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at hle'
      exact hle.trans h_e
    have h_φ₀φ : ‖toLpOfCc m φ₀ - toLpOfCc m φ‖ ≤ ‖toLpOfCc m φ - (u : Lp ℝ 2 m)‖ + ‖gn N‖ := by
      have htri : ‖toLpOfCc m φ₀ - toLpOfCc m φ‖ ≤
          ‖(toLpOfCc m φ - toLpOfCc m φ₀) - gn N‖ + ‖gn N‖ := by
        rw [norm_sub_rev (toLpOfCc m φ₀) (toLpOfCc m φ)]
        exact norm_le_norm_sub_add _ _
      refine htri.trans (add_le_add ?_ le_rfl)
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [Lp.coeFn_sub (toLpOfCc m φ - toLpOfCc m φ₀) (gn N),
        Lp.coeFn_sub (toLpOfCc m φ) (toLpOfCc m φ₀), toLpOfCc_coeFn m φ, toLpOfCc_coeFn m φ₀,
        (htz_mem N).coeFn_toLp, Lp.coeFn_sub (toLpOfCc m φ) (u : Lp ℝ 2 m)]
        with x h1 h2 h3 h4 h5 h6
      rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, h6,
        Pi.sub_apply, h3, CompactlySupportedContinuousMap.compLeft_apply hss_zero]
      have hdiff : φ x - T₀ (φ x) = truncZero (2 * δ) (φ x) := by
        change φ x - subShift (φ x) = truncZero (2 * δ) (φ x)
        dsimp only [subShift, truncZero]
        rw [max_eq_left (hφ_Icc x).1]
        rcases le_total (φ x) (2 * δ) with hle | hle
        · rw [max_eq_right (by linarith), sub_zero, min_eq_left hle]
        · rw [max_eq_left (by linarith), sub_sub_cancel, min_eq_right hle]
      rw [hdiff]
      exact abs_truncZero_sub_le (2 * δ) (φ x) ((u : Lp ℝ 2 m) x)
    have htot : ‖toLpOfCc m h - (u : Lp ℝ 2 m)‖ ≤
        ‖toLpOfCc m h - toLpOfCc m φ₀‖ + (‖toLpOfCc m φ₀ - toLpOfCc m φ‖ +
          ‖toLpOfCc m φ - (u : Lp ℝ 2 m)‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (toLpOfCc m φ₀) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (toLpOfCc m φ) _))
    linarith [h_hφ₀, h_φ₀φ, hφ_L2_lt, hη_le_eps, hgnN]

/-- **Density of the compactly supported core (`[SV96, Prop 1.1]`)**: `prePerturbDomain Q O`
is dense in `(measurePerturbClosedForm Q hreg O μ hadm).FormHilbert`. -/
theorem dense_prePerturbDomain_in_measurePerturbClosedForm [LocallyCompactSpace X]
    [SecondCountableTopology X] [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] (hadm : IsAdmissiblePair Q O μ) :
    Dense {u : (measurePerturbClosedForm Q hreg O μ hadm).FormHilbert |
      (u.val : Lp ℝ 2 m) ∈ prePerturbDomain Q O} := by
  let P := measurePerturbClosedForm Q hreg O μ hadm
  let S : Submodule ℝ P.FormHilbert :=
    { carrier := {u : P.FormHilbert | (u.val : Lp ℝ 2 m) ∈ prePerturbDomain Q O}
      zero_mem' := (prePerturbDomain Q O).zero_mem
      add_mem' := fun ha hb ↦ (prePerturbDomain Q O).add_mem ha hb
      smul_mem' := fun c _ ha ↦ (prePerturbDomain Q O).smul_mem c ha }
  change Dense (S : Set P.FormHilbert)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  have hS_dom (w : P.domain) (hw0 : 0 ≤ (w : Lp ℝ 2 m)) (φ : C_c(X, ℝ))
      (hφQ : toLpOfCc m φ ∈ Q.domain) (hφO : tsupport (φ : X → ℝ) ⊆ (O : Set X))
      (hφ0 : ∀ x, 0 ≤ φ x) (hwφ : (w : Lp ℝ 2 m) ≤ toLpOfCc m φ) :
      (⟨w⟩ : P.FormHilbert) ∈ S.topologicalClosure := by
    have hw_mem : (w : Lp ℝ 2 m) ∈ measurePerturbDomain Q O μ := by
      rw [← measurePerturbClosedForm_domain Q hreg O μ hadm]; exact w.2
    have hwQ : (w : Lp ℝ 2 m) ∈ Q.domain := (mem_measurePerturbDomain_iff.mp hw_mem).1
    have happrox (n : ℕ) : ∃ (ψ : C_c(X, ℝ)) (hψQ : toLpOfCc m ψ ∈ Q.domain),
        Q.formNorm (⟨toLpOfCc m ψ, hψQ⟩ - ⟨w.1, hwQ⟩) < 1 / ((n : ℝ) + 1) :=
      (isRegularDirichletForm_iff_forall_lt.mp hreg).2 ⟨w.1, hwQ⟩ (by positivity)
    choose ψ hψQ hψ_norm using happrox
    let θ : ℕ → C_c(X, ℝ) := fun n ↦ (ψ n ⊔ 0) ⊓ φ
    have hθ_nonneg (n : ℕ) (x : X) : 0 ≤ θ n x := le_inf (le_max_right _ _) (hφ0 x)
    have hθ_le_φ (n : ℕ) (x : X) : θ n x ≤ φ x := inf_le_right
    have hθ_O (n : ℕ) : tsupport (θ n : X → ℝ) ⊆ (O : Set X) :=
      (closure_minimal (fun x hx ↦ subset_tsupport (φ : X → ℝ) fun h0 ↦
        Function.mem_support.mp hx <| by
          change ((ψ n ⊔ 0) ⊓ φ) x = 0
          rw [CompactlySupportedContinuousMap.inf_apply, h0,
            CompactlySupportedContinuousMap.sup_apply, CompactlySupportedContinuousMap.zero_apply,
            min_eq_right (le_max_right _ _)])
        isClosed_closure).trans hφO
    have hθ_Q (n : ℕ) : toLpOfCc m (θ n) ∈ Q.domain := by
      have hp : toLpOfCc m (ψ n ⊔ 0) ∈ Q.domain := Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)
      have hinf : toLpOfCc m (θ n) = toLpOfCc m (ψ n ⊔ 0) ⊓ toLpOfCc m φ := toLpOfCc_inf m _ _
      rw [hinf]; exact Q.inf_mem_domain ⟨_, hp⟩ ⟨_, hφQ⟩
    have hθ_P (n : ℕ) : (toLpOfCc m (θ n)) ∈ P.domain :=
      (measurePerturbClosedForm_domain Q hreg O μ hadm).symm ▸
        prePerturbDomain_le_measurePerturbDomain Q O μ ⟨θ n, hθ_Q n, hθ_O n, rfl⟩
    let sP : ℕ → P.FormHilbert := fun n ↦ ⟨⟨toLpOfCc m (θ n), hθ_P n⟩⟩
    have hsP_mem (n : ℕ) : sP n ∈ S := ⟨θ n, hθ_Q n, hθ_O n, rfl⟩
    have hψ_pos_L2 (n : ℕ) : ‖toLpOfCc m (ψ n ⊔ 0) - (w : Lp ℝ 2 m)‖ < 1 / ((n : ℝ) + 1) := by
      have hpos_le : ‖toLpOfCc m (ψ n ⊔ 0) - (w : Lp ℝ 2 m)‖ ≤
          ‖toLpOfCc m (ψ n) - (w : Lp ℝ 2 m)‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
        filter_upwards [Lp.coeFn_sub (toLpOfCc m (ψ n ⊔ 0)) (w : Lp ℝ 2 m),
          toLpOfCc_coeFn m (ψ n ⊔ 0), Lp.coeFn_sub (toLpOfCc m (ψ n)) (w : Lp ℝ 2 m),
          toLpOfCc_coeFn m (ψ n), (Lp.coeFn_nonneg (w : Lp ℝ 2 m)).mpr hw0] with x h1 h2 h3 h4 h5
        rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, Pi.sub_apply, h2, h3, Pi.sub_apply, h4]
        rw [Pi.zero_apply] at h5
        change |max (ψ n x) 0 - (w : Lp ℝ 2 m) x| ≤ |ψ n x - (w : Lp ℝ 2 m) x|
        conv_lhs => rw [← max_eq_left h5]
        simpa only [sub_self, abs_zero, add_zero] using
          abs_max_sub_max_le' (ψ n x) 0 ((w : Lp ℝ 2 m) x) 0
      exact hpos_le.trans_lt ((Q.norm_le_formNorm _).trans_lt (hψ_norm n))
    have hθ_Lp : Tendsto (fun n ↦ (sP n).val.1) atTop (𝓝 (w : Lp ℝ 2 m)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hle : ‖toLpOfCc m (θ n) - (w : Lp ℝ 2 m)‖ ≤
          ‖toLpOfCc m (ψ n ⊔ 0) - (w : Lp ℝ 2 m)‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
        filter_upwards [Lp.coeFn_sub (toLpOfCc m (θ n)) (w : Lp ℝ 2 m), toLpOfCc_coeFn m (θ n),
          Lp.coeFn_sub (toLpOfCc m (ψ n ⊔ 0)) (w : Lp ℝ 2 m), toLpOfCc_coeFn m (ψ n ⊔ 0),
          toLpOfCc_coeFn m φ, (Lp.coeFn_le (w : Lp ℝ 2 m) (toLpOfCc m φ)).mpr hwφ]
          with x h1 h2 h3 h4 h5 h6
        rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, Pi.sub_apply, h2, h3, Pi.sub_apply, h4]
        change |min ((ψ n ⊔ 0) x) (φ x) - (w : Lp ℝ 2 m) x| ≤ |(ψ n ⊔ 0) x - (w : Lp ℝ 2 m) x|
        have hw_le : (w : Lp ℝ 2 m) x ≤ φ x := by rwa [← h5]
        conv_lhs => rw [← min_eq_left hw_le]
        simpa only [sub_self, abs_zero, add_zero] using
          abs_min_sub_min_le ((ψ n ⊔ 0) x) (φ x) ((w : Lp ℝ 2 m) x) (φ x)
      exact hle.trans (by simpa only [one_div] using (hψ_pos_L2 n).le)
    have hμ_φ : Integrable (fun x : O ↦ φ x.1 ^ 2) μ := by
      have hK_φ : IsCompact (Subtype.val ⁻¹' tsupport (φ : X → ℝ) : Set O) := by
        have heq : (Subtype.val : O → X) '' (Subtype.val ⁻¹' tsupport (φ : X → ℝ)) =
            tsupport (φ : X → ℝ) :=
          Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hφO hx⟩, rfl⟩
        exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq.symm ▸ φ.hasCompactSupport)
      refine ((φ.continuous.comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
        (hK_φ.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_)
          hK_φ.isClosed))
      rw [Function.mem_support, Pi.pow_apply, Function.comp_apply, ne_eq, sq_eq_zero_iff] at hx
      exact subset_tsupport _ hx
    let B : ℝ := Real.sqrt
      ((Q.formNorm ⟨w.1, hwQ⟩ + 1) ^ 2 + Q.formNormSq ⟨toLpOfCc m φ, hφQ⟩ +
        ∫ x : O, φ x.1 ^ 2 ∂μ + 1)
    have hsP_bd (n : ℕ) : ‖sP n‖ ≤ B := by
      rw [ClosedMarkovForm.FormHilbert.norm_eq_formNorm, ClosedMarkovForm.formNorm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [ClosedMarkovForm.formNormSq_def, measurePerturbClosedForm_form_self Q hreg O μ hadm
        (sP n).val (hu := hθ_Q n) (IsQuasiContinuous.of_continuous Q (θ n).continuous)
        (toLpOfCc_coeFn m (θ n))]
      have hQ_bd : Q.form ⟨toLpOfCc m (θ n), hθ_Q n⟩ ⟨toLpOfCc m (θ n), hθ_Q n⟩ +
          ‖toLpOfCc m (θ n)‖ ^ 2 ≤
          Q.formNormSq ⟨toLpOfCc m (ψ n ⊔ 0), Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)⟩ +
            Q.formNormSq ⟨toLpOfCc m φ, hφQ⟩ := by
        change Q.formNormSq ⟨toLpOfCc m (θ n), hθ_Q n⟩ ≤ _
        have hinf := Q.formNormSq_sup_add_inf_le
          ⟨toLpOfCc m (ψ n ⊔ 0), Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)⟩ ⟨toLpOfCc m φ, hφQ⟩
        have heq_sub : (⟨toLpOfCc m (ψ n ⊔ 0) ⊓ toLpOfCc m φ, Q.inf_mem_domain
            ⟨toLpOfCc m (ψ n ⊔ 0), Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)⟩
            ⟨toLpOfCc m φ, hφQ⟩⟩ : Q.domain) = ⟨toLpOfCc m (θ n), hθ_Q n⟩ :=
          Subtype.ext (toLpOfCc_inf m _ _).symm
        rw [heq_sub] at hinf
        linarith [Q.formNormSq_nonneg ⟨toLpOfCc m (ψ n ⊔ 0) ⊔ toLpOfCc m φ, Q.sup_mem_domain
          ⟨toLpOfCc m (ψ n ⊔ 0), Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)⟩
          ⟨toLpOfCc m φ, hφQ⟩⟩]
      have hψ_bd : Q.formNormSq ⟨toLpOfCc m (ψ n ⊔ 0),
          Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)⟩ ≤ (Q.formNorm ⟨w.1, hwQ⟩ + 1) ^ 2 := by
        have h1 : Q.formNormSq ⟨toLpOfCc m (ψ n ⊔ 0),
            Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)⟩ ≤
            Q.formNormSq ⟨toLpOfCc m (ψ n), hψQ n⟩ := by
          rw [ClosedMarkovForm.formNormSq_def, ClosedMarkovForm.formNormSq_def]
          have hfp := Q.posPart_form_le ⟨toLpOfCc m (ψ n), hψQ n⟩
          have hfeq : (⟨(toLpOfCc m (ψ n) : Lp ℝ 2 m) ⊔ 0,
              Q.posPart_mem_domain ⟨toLpOfCc m (ψ n), hψQ n⟩⟩ : Q.domain) =
              ⟨toLpOfCc m (ψ n ⊔ 0), Q.isSublattice_ccSubmodule.posPart_mem (hψQ n)⟩ :=
            Subtype.ext (by simp only [toLpOfCc_sup, toLpOfCc_zero])
          rw [hfeq] at hfp
          refine add_le_add hfp (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
          filter_upwards [toLpOfCc_coeFn m (ψ n ⊔ 0), toLpOfCc_coeFn m (ψ n)] with x h1 h2
          rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2]
          change |max (ψ n x) 0| ≤ |ψ n x|
          rcases le_total (ψ n x) 0 with hle | hle
          · rw [max_eq_right hle, abs_zero]; exact abs_nonneg _
          · rw [max_eq_left hle]
        have h2 : Q.formNorm ⟨toLpOfCc m (ψ n), hψQ n⟩ ≤ Q.formNorm ⟨w.1, hwQ⟩ + 1 := by
          let H := ClosedMarkovForm.FormHilbert Q.toClosedMarkovForm
          have htri := norm_le_norm_sub_add (⟨⟨toLpOfCc m (ψ n), hψQ n⟩⟩ : H) ⟨⟨w.1, hwQ⟩⟩
          rw [ClosedMarkovForm.FormHilbert.norm_eq_formNorm,
            ClosedMarkovForm.FormHilbert.norm_eq_formNorm,
            ClosedMarkovForm.FormHilbert.norm_eq_formNorm] at htri
          have hsub : (⟨⟨toLpOfCc m (ψ n), hψQ n⟩⟩ - ⟨⟨w.1, hwQ⟩⟩ : H).val =
              ⟨toLpOfCc m (ψ n), hψQ n⟩ - ⟨w.1, hwQ⟩ := rfl
          rw [hsub] at htri
          have hlt : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
          exact htri.trans (by linarith [hψ_norm n])
        simp_rw [← Q.formNorm_sq] at h1 ⊢
        exact h1.trans (pow_le_pow_left₀ (Q.formNorm_nonneg _) h2 2)
      have hμ_bd : ∫ x : O, θ n x.1 ^ 2 ∂μ ≤ ∫ x : O, φ x.1 ^ 2 ∂μ := by
        refine integral_mono (hμ_φ.mono'
          (((θ n).continuous.comp continuous_subtype_val).pow 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)) hμ_φ fun x ↦ ?_
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hθ_nonneg n x.1) (hθ_le_φ n x.1) 2
        · exact pow_le_pow_left₀ (hθ_nonneg n x.1) (hθ_le_φ n x.1) 2
      change Q.form ⟨toLpOfCc m (θ n), hθ_Q n⟩ ⟨toLpOfCc m (θ n), hθ_Q n⟩ +
          ∫ x : O, θ n x.1 ^ 2 ∂μ + ‖toLpOfCc m (θ n)‖ ^ 2 ≤ _
      linarith
    exact mem_topologicalClosure_of_bounded_tendsto_Lp P S sP hsP_mem hθ_Lp hsP_bd
  have hS_bdd (w : P.domain) (hw0 : 0 ≤ (w : Lp ℝ 2 m)) {M : ℝ} (hM : 0 ≤ M)
      (hwM : ∀ᵐ x ∂m, ((w : Lp ℝ 2 m) : X → ℝ) x ≤ M) :
      (⟨w⟩ : P.FormHilbert) ∈ S.topologicalClosure := by
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · have hw_zero : (w : Lp ℝ 2 m) = 0 := Lp.ext <| by
        filter_upwards [(Lp.coeFn_nonneg (w : Lp ℝ 2 m)).mpr hw0, hwM,
          Lp.coeFn_zero ℝ 2 m] with x h1 h2 h3
        rw [Pi.zero_apply] at h1 h3; rw [h3]; exact le_antisymm h2 h1
      have h0 : (⟨w⟩ : P.FormHilbert) = 0 := ClosedMarkovForm.FormHilbert.ext (Subtype.ext hw_zero)
      rw [h0]; exact S.topologicalClosure.zero_mem
    · have hw_mem : (w : Lp ℝ 2 m) ∈ measurePerturbDomain Q O μ := by
        rw [← measurePerturbClosedForm_domain Q hreg O μ hadm]; exact w.2
      obtain ⟨hwQ, f, hf_qc, hwf, hO, hf_int⟩ := hw_mem
      have hex (n : ℕ) := exists_cc_nonneg_tsupport_subset_of_bounded Q hreg O ⟨w.1, hwQ⟩ hw0 hMpos
        hwM hf_qc hwf hO (ε := 1 / ((n : ℝ) + 1)) (by positivity)
      choose h hhQ hh0 hhO hh_norm hh_L2 using hex
      let wn_Lp : ℕ → Lp ℝ 2 m := fun n ↦ toLpOfCc m (h n) ⊓ (w : Lp ℝ 2 m)
      have hwn_Q (n : ℕ) : wn_Lp n ∈ Q.domain :=
        Q.inf_mem_domain ⟨toLpOfCc m (h n), hhQ n⟩ ⟨w.1, hwQ⟩
      have hwn_P (n : ℕ) : wn_Lp n ∈ P.domain := by
        rw [measurePerturbClosedForm_domain]
        refine ⟨hwn_Q n, fun x ↦ min (h n x) (max (f x) 0),
          IsQuasiContinuous.comp₂ continuous_min
            (IsQuasiContinuous.of_continuous Q (h n).continuous)
            (hf_qc.comp (continuous_id.max continuous_const)), ?_, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_inf (toLpOfCc m (h n)) (w : Lp ℝ 2 m), toLpOfCc_coeFn m (h n),
            hwf, (Lp.coeFn_nonneg (w : Lp ℝ 2 m)).mpr hw0] with x h1 h2 h3 h4
          rw [Pi.zero_apply] at h4
          rw [h1, Pi.inf_apply, h2, h3]
          have hf0 : 0 ≤ f x := h3 ▸ h4
          change min (h n x) (f x) = min (h n x) (max (f x) 0)
          rw [max_eq_left hf0]
        · rw [quasiEverywhere_iff] at hO ⊢
          refine hO.subset fun x hx ↦ ?_
          simp only [mem_ofPred_eq, not_imp] at hx ⊢
          refine ⟨hx.1, fun hfx ↦ hx.2 ?_⟩
          rw [hfx, max_self, min_eq_right (hh0 n x)]
        · refine hf_int.mono' (((IsQuasiContinuous.comp₂ continuous_min
            (IsQuasiContinuous.of_continuous Q (h n).continuous)
            (hf_qc.comp (continuous_id.max continuous_const))).1.comp
              continuous_subtype_val.measurable).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (min _ _), ← sq_abs (f x.1)]
          have hle : |min (h n x.1) (max (f x.1) 0)| ≤ |f x.1| := by
            have hnn : 0 ≤ min (h n x.1) (max (f x.1) 0) := le_min (hh0 n x.1) (le_max_right _ _)
            rw [abs_of_nonneg hnn]
            exact (min_le_right _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
          exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      let sP : ℕ → P.FormHilbert := fun n ↦ ⟨⟨wn_Lp n, hwn_P n⟩⟩
      have hsP_mem (n : ℕ) : sP n ∈ S.topologicalClosure :=
        hS_dom ⟨wn_Lp n, hwn_P n⟩ (le_inf ((Lp.coeFn_nonneg _).mp ((toLpOfCc_coeFn m (h n)).mono
          fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact hh0 n _)) hw0)
          (h n) (hhQ n) (hhO n) (hh0 n) inf_le_left
      have hsP_Lp : Tendsto (fun n ↦ (sP n).val.1) atTop (𝓝 (w : Lp ℝ 2 m)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hle : ‖toLpOfCc m (h n) ⊓ (w : Lp ℝ 2 m) - (w : Lp ℝ 2 m)‖ ≤
            ‖toLpOfCc m (h n) - (w : Lp ℝ 2 m)‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
          filter_upwards [Lp.coeFn_sub (toLpOfCc m (h n) ⊓ (w : Lp ℝ 2 m)) (w : Lp ℝ 2 m),
            Lp.coeFn_inf (toLpOfCc m (h n)) (w : Lp ℝ 2 m),
            Lp.coeFn_sub (toLpOfCc m (h n)) (w : Lp ℝ 2 m)] with x h1 h2 h3
          rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, Pi.sub_apply, h2, Pi.inf_apply, h3,
            Pi.sub_apply]
          calc |min (toLpOfCc m (h n) x) ((w : Lp ℝ 2 m) x) - (w : Lp ℝ 2 m) x|
              = |min (toLpOfCc m (h n) x) ((w : Lp ℝ 2 m) x) -
                  min ((w : Lp ℝ 2 m) x) ((w : Lp ℝ 2 m) x)| := by rw [min_self]
            _ ≤ |toLpOfCc m (h n) x - (w : Lp ℝ 2 m) x| +
                  |(w : Lp ℝ 2 m) x - (w : Lp ℝ 2 m) x| := abs_min_sub_min_le _ _ _ _
            _ = |toLpOfCc m (h n) x - (w : Lp ℝ 2 m) x| := by rw [sub_self, abs_zero, add_zero]
        exact hle.trans (by simpa only [one_div] using (hh_L2 n).le)
      let B : ℝ := Real.sqrt
        (2 * (Q.formNorm ⟨w.1, hwQ⟩ + 1) ^ 2 + 2 + Q.formNormSq ⟨w.1, hwQ⟩ +
          ∫ x : O, f x.1 ^ 2 ∂μ + 1)
      have hsP_bd (n : ℕ) : ‖sP n‖ ≤ B := by
        rw [ClosedMarkovForm.FormHilbert.norm_eq_formNorm, ClosedMarkovForm.formNorm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [ClosedMarkovForm.formNormSq_def, measurePerturbClosedForm_form_self Q hreg O μ hadm
          (sP n).val (hu := hwn_Q n)
          (IsQuasiContinuous.comp₂ continuous_min
            (IsQuasiContinuous.of_continuous Q (h n).continuous)
            (hf_qc.comp (continuous_id.max continuous_const)))
          (by filter_upwards [Lp.coeFn_inf (toLpOfCc m (h n)) (w : Lp ℝ 2 m),
                toLpOfCc_coeFn m (h n), hwf, (Lp.coeFn_nonneg (w : Lp ℝ 2 m)).mpr hw0]
                with x h1 h2 h3 h4
              rw [Pi.zero_apply] at h4
              change ((wn_Lp n : Lp ℝ 2 m) x) = min (h n x) (max (f x) 0)
              rw [h1, Pi.inf_apply, h2, h3]; change min (h n x) (f x) = min (h n x) (max (f x) 0)
              rw [max_eq_left (h3 ▸ h4)])]
        have hQ_bd : Q.form ⟨wn_Lp n, hwn_Q n⟩ ⟨wn_Lp n, hwn_Q n⟩ + ‖wn_Lp n‖ ^ 2 ≤
            2 * (Q.formNorm ⟨w.1, hwQ⟩ + 1) ^ 2 + 2 + Q.formNormSq ⟨w.1, hwQ⟩ := by
          change Q.formNormSq ⟨wn_Lp n, hwn_Q n⟩ ≤ _
          have hinf := Q.formNormSq_sup_add_inf_le ⟨toLpOfCc m (h n), hhQ n⟩ ⟨w.1, hwQ⟩
          have heq_sub : (⟨toLpOfCc m (h n) ⊓ (w : Lp ℝ 2 m),
              Q.inf_mem_domain ⟨toLpOfCc m (h n), hhQ n⟩ ⟨w.1, hwQ⟩⟩ : Q.domain) =
              ⟨wn_Lp n, hwn_Q n⟩ := rfl
          rw [heq_sub] at hinf
          linarith [Q.formNormSq_nonneg ⟨toLpOfCc m (h n) ⊔ (w : Lp ℝ 2 m),
            Q.sup_mem_domain ⟨toLpOfCc m (h n), hhQ n⟩ ⟨w.1, hwQ⟩⟩, hh_norm n]
        have hμ_bd : ∫ x : O, (min (h n x.1) (max (f x.1) 0)) ^ 2 ∂μ ≤ ∫ x : O, f x.1 ^ 2 ∂μ := by
          refine integral_mono (hf_int.mono' (((IsQuasiContinuous.comp₂ continuous_min
            (IsQuasiContinuous.of_continuous Q (h n).continuous)
            (hf_qc.comp (continuous_id.max continuous_const))).1.comp
              continuous_subtype_val.measurable).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_)) hf_int fun x ↦ ?_
          · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (min _ _), ← sq_abs (f x.1)]
            have hle : |min (h n x.1) (max (f x.1) 0)| ≤ |f x.1| := by
              rw [abs_of_nonneg (le_min (hh0 n x.1) (le_max_right _ _))]
              exact (min_le_right _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          · rw [← sq_abs (min _ _), ← sq_abs (f x.1)]
            have hle : |min (h n x.1) (max (f x.1) 0)| ≤ |f x.1| := by
              rw [abs_of_nonneg (le_min (hh0 n x.1) (le_max_right _ _))]
              exact (min_le_right _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        change Q.form ⟨wn_Lp n, hwn_Q n⟩ ⟨wn_Lp n, hwn_Q n⟩ +
            ∫ x : O, (min (h n x.1) (max (f x.1) 0)) ^ 2 ∂μ + ‖wn_Lp n‖ ^ 2 ≤ _
        linarith
      have hcl := mem_topologicalClosure_of_bounded_tendsto_Lp P S.topologicalClosure sP hsP_mem
        hsP_Lp hsP_bd
      have hcl_eq : S.topologicalClosure.topologicalClosure = S.topologicalClosure :=
        SetLike.coe_injective (by
          rw [Submodule.topologicalClosure_coe]
          exact S.isClosed_topologicalClosure.closure_eq)
      rwa [hcl_eq] at hcl
  have hS_nonneg (u : P.domain) (hu0 : 0 ≤ (u : Lp ℝ 2 m)) :
      (⟨u⟩ : P.FormHilbert) ∈ S.topologicalClosure := by
    let clamp0M (M x : ℝ) : ℝ := min (max x 0) M
    have hcl_mem (n : ℕ) : MemLp (fun x ↦ clamp0M (n : ℝ) ((u : Lp ℝ 2 m) x)) 2 m :=
      MemLp.of_le_mul (c := 1) (Lp.memLp (u : Lp ℝ 2 m))
        (((continuous_id.max continuous_const).min continuous_const).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ by
          rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          dsimp only [clamp0M]
          rw [abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg n))]
          exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _)))
    let un : ℕ → Lp ℝ 2 m := fun n ↦ (hcl_mem n).toLp (fun x ↦ clamp0M (n : ℝ) ((u : Lp ℝ 2 m) x))
    have hun_P (n : ℕ) :
        ∃ hmem : un n ∈ P.domain, P.form ⟨un n, hmem⟩ ⟨un n, hmem⟩ ≤ P.form u u :=
      measurePerturbClosedForm_normal_contraction Q hreg O μ hadm u (T := clamp0M (n : ℝ))
        (by dsimp only [clamp0M]; rw [max_self, min_eq_left (Nat.cast_nonneg n)])
        (fun x y ↦ by
          refine (abs_min_sub_min_le (max x 0) (n : ℝ) (max y 0) (n : ℝ)).trans ?_
          rw [sub_self, abs_zero, add_zero]
          simpa only [sub_self, abs_zero, add_zero] using abs_max_sub_max_le' x 0 y 0)
        ((hcl_mem n).coeFn_toLp)
    let sP : ℕ → P.FormHilbert := fun n ↦ ⟨⟨un n, (hun_P n).1⟩⟩
    have hsP_mem (n : ℕ) : sP n ∈ S.topologicalClosure :=
      hS_bdd (sP n).val ((Lp.coeFn_nonneg _).mp ((hcl_mem n).coeFn_toLp.mono fun _ hx ↦ by
        rw [Pi.zero_apply, hx]; exact le_min (le_max_right _ _) (Nat.cast_nonneg n)))
        (Nat.cast_nonneg n) ((hcl_mem n).coeFn_toLp.mono fun _ hx ↦ by
          rw [hx]; exact min_le_right _ _)
    have hsP_Lp : Tendsto (fun n ↦ (sP n).val.1) atTop (𝓝 (u : Lp ℝ 2 m)) := by
      have hsq : Tendsto (fun n ↦ ∫ x, ((un n - (u : Lp ℝ 2 m) : Lp ℝ 2 m) x) ^ 2 ∂m)
          atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence
          (F := fun (n : ℕ) (x : X) ↦ ((un n - (u : Lp ℝ 2 m) : Lp ℝ 2 m) x) ^ 2)
          (fun x ↦ (2 * |(u : Lp ℝ 2 m) x|) ^ 2) (fun n ↦ (Lp.aestronglyMeasurable _).pow 2)
          ((Lp.memLp (u : Lp ℝ 2 m)).abs.const_mul 2).integrable_sq
          (fun n ↦ ((Lp.coeFn_sub (un n) (u : Lp ℝ 2 m)).and (hcl_mem n).coeFn_toLp).mono
            fun x ⟨h1, h2⟩ ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), h1, Pi.sub_apply, h2, ← sq_abs]
              have hcl : |clamp0M (n : ℝ) ((u : Lp ℝ 2 m) x)| ≤ |(u : Lp ℝ 2 m) x| := by
                dsimp only [clamp0M]
                rw [abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg n))]
                exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
              exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
          (((ae_all_iff.mpr fun n ↦ (Lp.coeFn_sub (un n) (u : Lp ℝ 2 m)).and
            (hcl_mem n).coeFn_toLp).and ((Lp.coeFn_nonneg (u : Lp ℝ 2 m)).mpr hu0)).mono
            fun x ⟨hx, hx0⟩ ↦ by
              rw [Pi.zero_apply] at hx0
              refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ((u : Lp ℝ 2 m) x)) ?_
              intro n hn
              rw [(hx n).1, Pi.sub_apply, (hx n).2]
              dsimp only [clamp0M]
              rw [max_eq_left hx0, min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)),
                sub_self, zero_pow two_ne_zero])
        simpa only [integral_zero] using hdom
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : Tendsto (fun n ↦ ‖un n - (u : Lp ℝ 2 m)‖ ^ 2) atTop (𝓝 0) :=
        hsq.congr fun n ↦ (lp_norm_sq_eq_integral' _).symm
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm.sqrt
    have hsP_bd (n : ℕ) : ‖sP n‖ ≤ P.formNorm u + 1 := by
      rw [ClosedMarkovForm.FormHilbert.norm_eq_formNorm, ClosedMarkovForm.formNorm_def,
        ClosedMarkovForm.formNormSq_def]
      refine le_trans (Real.sqrt_le_sqrt (add_le_add (hun_P n).2
        (pow_le_pow_left₀ (norm_nonneg _) ?_ 2))) (by
          rw [← ClosedMarkovForm.formNormSq_def, ← ClosedMarkovForm.formNorm_def]
          linarith [P.formNorm_nonneg u])
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [(hcl_mem n).coeFn_toLp] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hx]
      dsimp only [clamp0M]
      rw [abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg n))]
      exact (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
    have hcl := mem_topologicalClosure_of_bounded_tendsto_Lp P S.topologicalClosure sP hsP_mem
      hsP_Lp hsP_bd
    have hcl_eq : S.topologicalClosure.topologicalClosure = S.topologicalClosure :=
      SetLike.coe_injective (by
        rw [Submodule.topologicalClosure_coe]
        exact S.isClosed_topologicalClosure.closure_eq)
    rwa [hcl_eq] at hcl
  intro ⟨u⟩
  have hpos_mem : MemLp (fun x ↦ max ((u : Lp ℝ 2 m) x) 0) 2 m :=
    MemLp.of_le_mul (c := 1) (Lp.memLp (u : Lp ℝ 2 m))
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h := abs_max_sub_max_le' ((u : Lp ℝ 2 m) x) 0 0 0
        simpa only [max_self, sub_zero, abs_zero, add_zero] using h)
  have hneg_mem : MemLp (fun x ↦ max (-((u : Lp ℝ 2 m) x)) 0) 2 m :=
    MemLp.of_le_mul (c := 1) (Lp.memLp (u : Lp ℝ 2 m))
      ((continuous_neg.max continuous_const).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h := abs_max_sub_max_le' (-((u : Lp ℝ 2 m) x)) 0 0 0
        simpa only [sub_zero, max_self, abs_neg, abs_zero, add_zero] using h)
  let up : Lp ℝ 2 m := hpos_mem.toLp (fun x ↦ max ((u : Lp ℝ 2 m) x) 0)
  let um : Lp ℝ 2 m := hneg_mem.toLp (fun x ↦ max (-((u : Lp ℝ 2 m) x)) 0)
  obtain ⟨hup, _⟩ := measurePerturbClosedForm_normal_contraction Q hreg O μ hadm u
    (T := fun t ↦ max t 0) (by simp) (fun x y ↦ by
      simpa only [sub_self, abs_zero, add_zero] using abs_max_sub_max_le' x 0 y 0)
    hpos_mem.coeFn_toLp
  obtain ⟨hum, _⟩ := measurePerturbClosedForm_normal_contraction Q hreg O μ hadm u
    (T := fun t ↦ max (-t) 0) (by simp) (fun x y ↦ by
      have h := abs_max_sub_max_le' (-x) 0 (-y) 0
      rw [sub_self, abs_zero, add_zero, show -x - -y = -(x - y) by ring, abs_neg] at h
      exact h) hneg_mem.coeFn_toLp
  have hup0 : 0 ≤ up := (Lp.coeFn_nonneg _).mp (hpos_mem.coeFn_toLp.mono fun _ hx ↦ by
    rw [Pi.zero_apply, hx]; exact le_max_right _ _)
  have hum0 : 0 ≤ um := (Lp.coeFn_nonneg _).mp (hneg_mem.coeFn_toLp.mono fun _ hx ↦ by
    rw [Pi.zero_apply, hx]; exact le_max_right _ _)
  have hu_Lp : (u : Lp ℝ 2 m) = up - um := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub up um, hpos_mem.coeFn_toLp, hneg_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rcases le_total ((u : Lp ℝ 2 m) x) 0 with hle | hle
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
    · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle), sub_zero]
  have hu_eq : (⟨u⟩ : P.FormHilbert) = ⟨⟨up, hup⟩⟩ - ⟨⟨um, hum⟩⟩ :=
    ClosedMarkovForm.FormHilbert.ext (Subtype.ext hu_Lp)
  rw [hu_eq]
  exact S.topologicalClosure.sub_mem (hS_nonneg ⟨up, hup⟩ hup0) (hS_nonneg ⟨um, hum⟩ hum0)

/-- Quantitative `ε`-approximation of elements in `measurePerturbClosedForm.domain` by
`prePerturbDomain Q O`. -/
theorem exists_prePerturbDomain_formNorm_lt [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] (hadm : IsAdmissiblePair Q O μ)
    (u : (measurePerturbClosedForm Q hreg O μ hadm).domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : prePerturbDomain Q O),
      (measurePerturbClosedForm Q hreg O μ hadm).formNorm
        (⟨v.1, (measurePerturbClosedForm_domain Q hreg O μ hadm).symm ▸
          prePerturbDomain_le_measurePerturbDomain Q O μ v.2⟩ - u) < ε := by
  have hd := dense_prePerturbDomain_in_measurePerturbClosedForm Q hreg O μ hadm ⟨u⟩
  rw [Metric.mem_closure_iff] at hd
  obtain ⟨w, hw, hwu⟩ := hd ε hε
  refine ⟨⟨w.val.1, hw⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, ClosedMarkovForm.FormHilbert.norm_eq_formNorm] at hwu
  exact hwu

/-- `measurePerturbDomain Q O μ` is dense in `Lp ℝ 2 m` if and only if `m (O : Set X)ᶜ = 0`. -/
theorem dense_measurePerturbDomain_iff [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] :
    Dense (measurePerturbDomain Q O μ : Set (Lp ℝ 2 m)) ↔ m (O : Set X)ᶜ = 0 := by
  constructor
  · intro hdense
    by_contra hm_ne
    let K_ex : CompactExhaustion X := CompactExhaustion.choice X
    have hcompl_eq : (O : Set X)ᶜ = ⋃ n : ℕ, (O : Set X)ᶜ ∩ K_ex n := by
      rw [← Set.inter_iUnion, K_ex.iUnion_eq, Set.inter_univ]
    have hpos : ∃ n : ℕ, 0 < m ((O : Set X)ᶜ ∩ K_ex n) := by
      by_contra hall
      push Not at hall
      have h0 : ∀ n, m ((O : Set X)ᶜ ∩ K_ex n) = 0 := fun n ↦ le_antisymm (hall n) bot_le
      exact hm_ne (hcompl_eq ▸ measure_iUnion_null h0)
    obtain ⟨n, hn⟩ := hpos
    let E : Set X := (O : Set X)ᶜ ∩ K_ex n
    have hE_meas : MeasurableSet E := O.isOpen.isClosed_compl.measurableSet.inter
      (K_ex.isClosed n).measurableSet
    have hE_lt : m E < ⊤ := (measure_mono inter_subset_right).trans_lt
      (K_ex.isCompact n).measure_lt_top
    let v : Lp ℝ 2 m := indicatorConstLp 2 hE_meas hE_lt.ne (1 : ℝ)
    have hv_inner (u : Lp ℝ 2 m) (hu : u ∈ measurePerturbDomain Q O μ) : inner ℝ u v = 0 := by
      obtain ⟨_, f, _, huf, hO, _⟩ := hu
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      have hv_ind : (v : X → ℝ) =ᵐ[m] E.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
      filter_upwards [huf, hO.ae, hv_ind] with x h1 h2 h3
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, h3]
      by_cases hxE : x ∈ E
      · have hxO : x ∉ (O : Set X) := hxE.1
        have hfx : f x = 0 := h2 hxO
        have hux : u x = 0 := h1.trans hfx
        rw [hux, mul_zero]; rfl
      · simp [Set.indicator_of_notMem hxE]
    have hv0 : inner ℝ v v = 0 := by
      have hsub : measurePerturbDomain Q O μ ≤ (Submodule.span ℝ {v})ᗮ := fun u hu ↦ by
        rw [Submodule.mem_orthogonal']
        intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [real_inner_smul_right, hv_inner u hu, mul_zero]
      have hdense' : Dense ((Submodule.span ℝ {v})ᗮ : Set (Lp ℝ 2 m)) := hdense.mono hsub
      have hbot : ((Submodule.span ℝ {v})ᗮ : Submodule ℝ (Lp ℝ 2 m)) = ⊤ :=
        SetLike.coe_injective <| by
          rw [Submodule.top_coe]
          exact ((Submodule.span ℝ {v}).isClosed_orthogonal.closure_eq).symm.trans
            hdense'.closure_eq
      have hv_mem : v ∈ (Submodule.span ℝ {v})ᗮ := hbot ▸ Submodule.mem_top
      exact (Submodule.mem_orthogonal' _ _).mp hv_mem v (Submodule.mem_span_singleton_self v)
    have hv_pos : 0 < inner ℝ v v := by
      rw [real_inner_self_eq_norm_sq, lp_norm_sq_eq_integral']
      have heq : ∫ x, (v x) ^ 2 ∂m = (m E).toReal := by
        have hv_ind : (v : X → ℝ) =ᵐ[m] E.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
        have hfn : (fun x ↦ (v x) ^ 2) =ᵐ[m] E.indicator (fun _ ↦ (1 : ℝ)) := by
          filter_upwards [hv_ind] with x hx
          rw [hx]; by_cases hxE : x ∈ E <;> simp [hxE]
        rw [integral_congr_ae hfn, integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real_def]
      rw [heq]
      exact ENNReal.toReal_pos hn.ne' hE_lt.ne
    linarith
  · intro hm
    rw [Metric.dense_iff]
    intro w ε hε
    have hw_cl : w ∈ closure (Q.domain : Set (Lp ℝ 2 m)) :=
      Q.dense_domain.closure_eq ▸ Set.mem_univ w
    obtain ⟨u, huQ, huw⟩ := Metric.mem_closure_iff.mp hw_cl (ε / 3) (by positivity)
    obtain ⟨φ, hφQ, hφ_norm⟩ :=
      (isRegularDirichletForm_iff_forall_lt.mp hreg).2 ⟨u, huQ⟩ (ε := ε / 3) (by positivity)
    have hφ_u : ‖toLpOfCc m φ - u‖ < ε / 3 := by
      have h1 := (Q.norm_le_formNorm _).trans_lt hφ_norm
      rwa [Submodule.coe_sub] at h1
    let M : ℝ := CompactlySupportedContinuousMap.supNorm φ + 1
    have hM_pos : 0 < M := by linarith [CompactlySupportedContinuousMap.supNorm_nonneg φ]
    let K : Set X := tsupport (φ : X → ℝ)
    have hK_null : m (K ∩ (O : Set X)ᶜ) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans hm.le) bot_le
    obtain ⟨U, hKU, hU_open, hmU⟩ := Set.exists_isOpen_lt_of_lt (K ∩ (O : Set X)ᶜ)
      (ENNReal.ofReal ((ε / (3 * M)) ^ 2)) (by rw [hK_null, ENNReal.ofReal_pos]; positivity)
    let L : Set X := K \ U
    have hL_comp : IsCompact L :=
      φ.hasCompactSupport.of_isClosed_subset
        ((isClosed_tsupport (φ : X → ℝ)).inter hU_open.isClosed_compl) Set.sdiff_subset
    have hLO : L ⊆ (O : Set X) := fun x ⟨hxK, hxU⟩ ↦ by
      by_contra hxO; exact hxU (hKU ⟨hxK, hxO⟩)
    obtain ⟨χ, hχQ, hχ_Icc, hχL, hχO⟩ := exists_cc_cutoff_between Q hreg hL_comp O.isOpen hLO
    let h : C_c(X, ℝ) := χ * φ
    have hh_ae : (toLpOfCc m h : X → ℝ) =ᵐ[m]
        fun x ↦ (toLpOfCc m χ : X → ℝ) x * (toLpOfCc m φ : X → ℝ) x := by
      filter_upwards [toLpOfCc_coeFn m h, toLpOfCc_coeFn m χ, toLpOfCc_coeFn m φ]
        with x h1 h2 h3
      rw [h1, h2, h3]; change (χ * φ) x = χ x * φ x; rw [CompactlySupportedContinuousMap.mul_apply]
    have hχ_top : MemLp ((toLpOfCc m χ : Lp ℝ 2 m) : X → ℝ) ⊤ m :=
      memLp_top_toLpOfCc_of_bound m χ fun x ↦ by
        rw [abs_of_nonneg (hχ_Icc x).1]; exact (hχ_Icc x).2
    have hφ_top : MemLp ((toLpOfCc m φ : Lp ℝ 2 m) : X → ℝ) ⊤ m :=
      memLp_top_toLpOfCc_of_bound m φ fun x ↦
        (CompactlySupportedContinuousMap.abs_apply_le_supNorm φ x).trans
          (le_add_of_nonneg_right zero_le_one)
    have hhQ : toLpOfCc m h ∈ Q.domain := Q.mul_mem_of_memLp_top hχQ hφQ hχ_top hφ_top hh_ae
    have hhO : tsupport (h : X → ℝ) ⊆ (O : Set X) :=
      (tsupport_cc_mul_subset_left χ φ).trans hχO
    have hh_dom : toLpOfCc m h ∈ measurePerturbDomain Q O μ :=
      prePerturbDomain_le_measurePerturbDomain Q O μ ⟨h, hhQ, hhO, rfl⟩
    have hh_L2 : ‖toLpOfCc m h - toLpOfCc m φ‖ < ε / 3 := by
      have hmU_ne : m U ≠ ⊤ := (hmU.trans_le le_top).ne
      have hsq : ‖toLpOfCc m h - toLpOfCc m φ‖ ^ 2 ≤ M ^ 2 * (m U).toReal := by
        rw [lp_norm_sq_eq_integral']
        have hfn_ae : (fun x ↦ ((toLpOfCc m h - toLpOfCc m φ : Lp ℝ 2 m) x) ^ 2) =ᵐ[m]
            fun x ↦ (h x - φ x) ^ 2 := by
          filter_upwards [Lp.coeFn_sub (toLpOfCc m h) (toLpOfCc m φ), toLpOfCc_coeFn m h,
            toLpOfCc_coeFn m φ] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        rw [integral_congr_ae hfn_ae]
        have hbd (x : X) : (h x - φ x) ^ 2 ≤ U.indicator (fun _ ↦ M ^ 2) x := by
          by_cases hxU : x ∈ U
          · rw [Set.indicator_of_mem hxU, ← sq_abs]
            have h1 : |h x - φ x| ≤ M := by
              change |χ x * φ x - φ x| ≤ M
              rw [show χ x * φ x - φ x = (χ x - 1) * φ x by ring, abs_mul]
              have hχ1 : |χ x - 1| ≤ 1 :=
                abs_le.mpr ⟨by linarith [(hχ_Icc x).1], by linarith [(hχ_Icc x).2]⟩
              have hle : |χ x - 1| * |φ x| ≤ 1 * CompactlySupportedContinuousMap.supNorm φ :=
                mul_le_mul hχ1 (CompactlySupportedContinuousMap.abs_apply_le_supNorm φ x)
                  (abs_nonneg _) zero_le_one
              linarith
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          · rw [Set.indicator_of_notMem hxU]
            have hz : h x - φ x = 0 := by
              change χ x * φ x - φ x = 0
              by_cases hxK : x ∈ K
              · rw [hχL ⟨hxK, hxU⟩, Pi.one_apply, one_mul, sub_self]
              · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero, sub_self]
            rw [hz]; norm_num
        have hintU : Integrable (U.indicator fun _ ↦ M ^ 2) m :=
          (integrableOn_const (hs := hmU_ne)).integrable_indicator hU_open.measurableSet
        have hint_lhs : Integrable (fun x ↦ (h x - φ x) ^ 2) m :=
          (Lp.memLp (toLpOfCc m h - toLpOfCc m φ)).integrable_sq.congr hfn_ae
        calc ∫ x, (h x - φ x) ^ 2 ∂m
            ≤ ∫ x, U.indicator (fun _ ↦ M ^ 2) x ∂m := integral_mono hint_lhs hintU hbd
          _ = M ^ 2 * (m U).toReal := by
              rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul,
                Measure.real_def, mul_comm]
      have hmU_lt : (m U).toReal < (ε / (3 * M)) ^ 2 := by
        have hlt : ENNReal.ofReal (m U).toReal < ENNReal.ofReal ((ε / (3 * M)) ^ 2) := by
          rwa [ENNReal.ofReal_toReal hmU_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
      have hsq_lt : ‖toLpOfCc m h - toLpOfCc m φ‖ ^ 2 < (ε / 3) ^ 2 := by
        calc ‖toLpOfCc m h - toLpOfCc m φ‖ ^ 2
            ≤ M ^ 2 * (m U).toReal := hsq
          _ < M ^ 2 * (ε / (3 * M)) ^ 2 := mul_lt_mul_of_pos_left hmU_lt (sq_pos_of_pos hM_pos)
          _ = (ε / 3) ^ 2 := by field_simp [hM_pos.ne']
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    refine ⟨toLpOfCc m h, ?_, hh_dom⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖toLpOfCc m h - w‖ ≤
        ‖toLpOfCc m h - toLpOfCc m φ‖ + (‖toLpOfCc m φ - u‖ + ‖u - w‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (toLpOfCc m φ) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ u _))
    rw [dist_comm, dist_eq_norm] at huw
    linarith

/-- The `DirichletForm m` structure on `measurePerturbClosedForm Q hreg O μ hadm` when
`measurePerturbDomain Q O μ` is dense in `Lp ℝ 2 m`. -/
@[expose] def measurePerturbForm [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m) (hreg : IsRegularDirichletForm Q)
    (O : Opens X) (μ : Measure O) (hadm : IsAdmissiblePair Q O μ)
    (hdense : Dense (measurePerturbDomain Q O μ : Set (Lp ℝ 2 m))) : DirichletForm m where
  toClosedMarkovForm := measurePerturbClosedForm Q hreg O μ hadm
  dense_domain := by
    rw [measurePerturbClosedForm_domain]; exact hdense

@[simp]
lemma measurePerturbForm_toClosedMarkovForm [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ)
    (hdense : Dense (measurePerturbDomain Q O μ : Set (Lp ℝ 2 m))) :
    (measurePerturbForm Q hreg O μ hadm hdense).toClosedMarkovForm =
      measurePerturbClosedForm Q hreg O μ hadm := rfl

theorem measurePerturbForm_domain [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ)
    (hdense : Dense (measurePerturbDomain Q O μ : Set (Lp ℝ 2 m))) :
    (measurePerturbForm Q hreg O μ hadm hdense).domain = measurePerturbDomain Q O μ :=
  measurePerturbClosedForm_domain Q hreg O μ hadm

theorem measurePerturbForm_form_eq [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ)
    (hdense : Dense (measurePerturbDomain Q O μ : Set (Lp ℝ 2 m)))
    (u v : (measurePerturbForm Q hreg O μ hadm hdense).domain)
    {hu : (u : Lp ℝ 2 m) ∈ Q.domain} {hv : (v : Lp ℝ 2 m) ∈ Q.domain}
    {f g : X → ℝ} (hf : IsQuasiContinuous Q f) (hg : IsQuasiContinuous Q g)
    (huf : (u : X → ℝ) =ᵐ[m] f) (hvg : (v : X → ℝ) =ᵐ[m] g) :
    (measurePerturbForm Q hreg O μ hadm hdense).form u v =
      Q.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ + ∫ x : O, f x.1 * g x.1 ∂μ :=
  measurePerturbClosedForm_form_eq Q hreg O μ hadm u v hf hg huf hvg

theorem measurePerturbForm_form_self [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    (hadm : IsAdmissiblePair Q O μ)
    (hdense : Dense (measurePerturbDomain Q O μ : Set (Lp ℝ 2 m)))
    (u : (measurePerturbForm Q hreg O μ hadm hdense).domain)
    {hu : (u : Lp ℝ 2 m) ∈ Q.domain} {f : X → ℝ} (hf : IsQuasiContinuous Q f)
    (huf : (u : X → ℝ) =ᵐ[m] f) :
    (measurePerturbForm Q hreg O μ hadm hdense).form u u =
      Q.form ⟨u.1, hu⟩ ⟨u.1, hu⟩ + ∫ x : O, f x.1 ^ 2 ∂μ :=
  measurePerturbClosedForm_form_self Q hreg O μ hadm u hf huf

end DensityAndDirichletForm

end DirichletForm

end Analysis
