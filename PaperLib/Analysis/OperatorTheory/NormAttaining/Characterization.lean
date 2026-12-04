module

public import PaperLib.Analysis.OperatorTheory.NormAttaining.SpectralSingleton

import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Spectral and Compact-Perturbation Characterizations of Positive `𝒜𝒩` and `𝒜ℳ` Operators

This file proves the full spectral and compact/finite-rank perturbation characterizations of
positive absolutely norm-attaining (`𝒜𝒩`) and positive absolutely minimum-attaining (`𝒜ℳ`)
operators on infinite-dimensional complex Hilbert spaces, the `T† ∘L T` equivalence for general
operators between complex Hilbert spaces, and the Bala--Golla duality between `𝒜ℳ` and `𝒜𝒩` for
continuous linear equivalences and invertible endomorphisms.

## Main declarations

In `PaperLib.ContinuousLinearMap`:
* Positive `𝒜𝒩` characterizations:
  `IsPositive.isAbsolutelyNormAttaining_tfae`,
  `IsPositive.isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton`,
  `IsPositive.isAbsolutelyNormAttaining_iff_exists_compact_sub_finiteRank`.
* Positive `𝒜ℳ` characterizations:
  `IsPositive.isAbsolutelyMinimumAttaining_tfae`,
  `IsPositive.isAbsolutelyMinimumAttaining_iff_essentialSpectrum_singleton`,
  `IsPositive.isAbsolutelyMinimumAttaining_iff_exists_sub_compact_add_finiteRank`.
* `T† ∘L T` equivalences:
  `isAbsolutelyNormAttaining_adjoint_comp_self_iff`,
  `isAbsolutelyMinimumAttaining_adjoint_comp_self_iff`.

In `PaperLib`:
* Bala--Golla invertible duality:
  `PaperLib.ContinuousLinearEquiv.isAbsolutelyMinimumAttaining_iff_symm_isAbsolutelyNormAttaining`,
  `PaperLib.ContinuousLinearEquiv.isAbsolutelyNormAttaining_iff_symm_isAbsolutelyMinimumAttaining`,
  `PaperLib.Units.isAbsolutelyMinimumAttaining_iff_inv_isAbsolutelyNormAttaining`,
  `PaperLib.Units.isAbsolutelyNormAttaining_iff_inv_isAbsolutelyMinimumAttaining`.
-/

public section

open Filter MeasureTheory Metric Set Submodule Topology _root_.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace PaperLib

namespace ContinuousLinearMap

/-! ### Section 1: Spectral and positive-operator helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_real_smul_one (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]

omit [CompleteSpace H] in
private lemma eq_zero_of_isPositive_of_re_inner_eq_zero {Q : H →L[ℂ] H} (hQ : Q.IsPositive)
    {x : H} (hx : RCLike.re ⟪Q x, x⟫_ℂ = 0) : Q x = 0 := by
  by_contra hne
  have hpos : 0 < ‖Q x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hQsym := hQ.isSymmetric
  let t : ℝ := -‖Q x‖ ^ 2 / (RCLike.re ⟪Q (Q x), Q x⟫_ℂ + 1)
  have hdenom : 0 < RCLike.re ⟪Q (Q x), Q x⟫_ℂ + 1 := by
    linarith [hQ.re_inner_nonneg_left (Q x)]
  have hnonneg := hQ.re_inner_nonneg_left (x + (t : ℂ) • Q x)
  have hcross1 : RCLike.re ⟪Q (Q x), x⟫_ℂ = ‖Q x‖ ^ 2 := by
    have hs : ⟪Q (Q x), x⟫_ℂ = ⟪Q x, Q x⟫_ℂ := hQsym (Q x) x
    rw [hs]; exact inner_self_eq_norm_sq _
  have hcross2 : RCLike.re ⟪Q x, Q x⟫_ℂ = ‖Q x‖ ^ 2 := inner_self_eq_norm_sq _
  have hexp : RCLike.re ⟪Q (x + (t : ℂ) • Q x), x + (t : ℂ) • Q x⟫_ℂ =
      2 * t * ‖Q x‖ ^ 2 + t ^ 2 * RCLike.re ⟪Q (Q x), Q x⟫_ℂ := by
    change (⟪Q (x + (t : ℂ) • Q x), x + (t : ℂ) • Q x⟫_ℂ).re =
      2 * t * ‖Q x‖ ^ 2 + t ^ 2 * (⟪Q (Q x), Q x⟫_ℂ).re
    have h0 : (⟪Q x, x⟫_ℂ).re = 0 := hx
    have h1 : (⟪Q (Q x), x⟫_ℂ).re = ‖Q x‖ ^ 2 := hcross1
    have h2 : (⟪Q x, Q x⟫_ℂ).re = ‖Q x‖ ^ 2 := hcross2
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
    rw [h0, h1, h2]
    ring
  rw [hexp] at hnonneg
  have ht_eq : t * (RCLike.re ⟪Q (Q x), Q x⟫_ℂ + 1) = -(‖Q x‖ ^ 2) :=
    div_mul_cancel₀ _ hdenom.ne'
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) hdenom
  nlinarith [sq_nonneg t, hQ.re_inner_nonneg_left (Q x)]

private lemma isPositive_comp_self_of_isPositive {A : H →L[ℂ] H} (hA : A.IsPositive) :
    (A ∘L A).IsPositive := by
  simpa only [hA.isSelfAdjoint.adjoint_eq] using isPositive_adjoint_comp_self A

private lemma finiteDimensional_biSup_finset {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : Finset ℝ) (W : ℝ → Submodule ℂ V) (hW : ∀ μ ∈ F, FiniteDimensional ℂ (W μ)) :
    FiniteDimensional ℂ ↥(⨆ μ ∈ F, W μ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hbot : (⨆ μ ∈ (∅ : Finset ℝ), W μ) = ⊥ := by simp
    rw [hbot]; infer_instance
  | @insert a s _ ih =>
    have : FiniteDimensional ℂ (W a) := hW a (Finset.mem_insert_self a s)
    have : FiniteDimensional ℂ ↥(⨆ μ ∈ s, W μ) :=
      ih fun μ hμ ↦ hW μ (Finset.mem_insert_of_mem hμ)
    rw [Finset.iSup_insert]
    infer_instance

private lemma hasFiniteRange_proj_finset {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {α : ℝ}
    (hess : essentialSpectrum ℂ A = {(α : ℂ)}) {B : Set ℝ} (hB : MeasurableSet B)
    (hB_disj : α ∉ B) (hB_fin : (realSpectrum A ∩ B).Finite) :
    (((A.realSpectralPVM hA).proj B hB : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  have := hA.isStarNormal
  let Pr := A.realSpectralPVM hA
  let F : Finset ℝ := hB_fin.toFinset
  have hproj_eq : Pr.proj B hB = Pr.proj (F : Set ℝ) F.measurableSet := by
    rw [realSpectralPVM_proj A hA, realSpectralPVM_proj A hA]
    refine A.spectralPVM.proj_congr ?_ _ _
    ext z
    have hre : (z : ℂ).re ∈ realSpectrum A := by
      rw [mem_realSpectrum_iff, ← hA.mem_spectrum_eq_re z.2]; exact z.2
    simp only [mem_preimage, Finset.mem_coe, F, Set.Finite.mem_toFinset, mem_inter_iff]
    exact ⟨fun hz ↦ ⟨hre, hz⟩, fun hz ↦ hz.2⟩
  have hker_fin : ∀ μ ∈ F, FiniteDimensional ℂ (A - (μ : ℂ) • (1 : H →L[ℂ] H)).ker :=
    fun μ hμ ↦ by
      have hmem : μ ∈ realSpectrum A ∩ B := hB_fin.mem_toFinset.mp hμ
      have hnot_ess : (μ : ℂ) ∉ essentialSpectrum ℂ A := by
        rw [hess, mem_singleton_iff]
        intro heq
        exact hB_disj (Complex.ofReal_injective heq ▸ hmem.2)
      exact ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hA).mp
        ⟨mem_realSpectrum_iff.mp hmem.1, hnot_ess⟩).2.2
  have hsum_proj : Pr.proj (F : Set ℝ) F.measurableSet =
      ∑ μ ∈ F, Pr.proj {μ} (measurableSet_singleton μ) := by
    classical
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Pr.proj_congr Finset.coe_empty _ MeasurableSet.empty, Pr.proj_empty]
    | @insert a s has ih =>
      rw [Finset.sum_insert has,
        Pr.proj_congr (by rw [Finset.coe_insert, Set.insert_eq]) _
          ((measurableSet_singleton a).union s.measurableSet),
        Pr.proj_union (measurableSet_singleton a) s.measurableSet
          (Set.disjoint_singleton_left.mpr (by simpa using has)), ih]
  have hrange_le : (Pr.proj B hB : H →ₗ[ℂ] H).range ≤
      ⨆ μ ∈ F, (A - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
    rw [hproj_eq, hsum_proj]
    rintro _ ⟨x, rfl⟩
    change (∑ μ ∈ F, Pr.proj {μ} (measurableSet_singleton μ)) x ∈ _
    rw [sum_apply]
    refine Submodule.sum_mem _ fun μ hμ ↦ Submodule.mem_iSup_of_mem μ
      (Submodule.mem_iSup_of_mem hμ ?_)
    have hker_eq : (A - (μ : ℂ) • (1 : H →L[ℂ] H)).ker =
        (Pr.proj {μ} (measurableSet_singleton μ)).range := by
      simpa only [_root_.ContinuousLinearMap.one_def] using
        ker_sub_smul_eq_range_realSpectralPVM_singleton A hA μ
    rw [hker_eq]
    exact ⟨x, rfl⟩
  have : FiniteDimensional ℂ ↥(⨆ μ ∈ F, (A - (μ : ℂ) • (1 : H →L[ℂ] H)).ker) :=
    finiteDimensional_biSup_finset F _ hker_fin
  have : FiniteDimensional ℂ (Pr.proj B hB : H →ₗ[ℂ] H).range :=
    Submodule.finiteDimensional_of_le hrange_le
  exact Module.Finite.iff_fg.mp inferInstance

private lemma isCompactOperator_of_essentialSpectrum_eq_singleton_zero
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hess : essentialSpectrum ℂ A = {0}) :
    IsCompactOperator A := by
  have := hA.isStarNormal
  have hfin_sdiff : ∀ ε : ℝ, 0 < ε → (realSpectrum A ∩ (Metric.ball 0 ε)ᶜ).Finite :=
    fun ε hε ↦ by
      set S := realSpectrum A ∩ (Metric.ball 0 ε)ᶜ
      have hS_cpct : IsCompact S :=
        (isCompact_realSpectrum A).inter_right isOpen_ball.isClosed_compl
      have hiso : ∀ μ ∈ S, ∃ r > 0, Metric.ball μ r ∩ S ⊆ {μ} := fun μ hμ ↦ by
        have hμ0 : μ ≠ 0 := fun h0 ↦ hμ.2 (by simpa [h0] using hε)
        have hnot_ess : (μ : ℂ) ∉ essentialSpectrum ℂ A := by
          rwa [hess, mem_singleton_iff, Complex.ofReal_eq_zero]
        have hnacc : ¬ AccPt (μ : ℂ) (𝓟 (spectrum ℂ A)) :=
          ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hA).mp
            ⟨mem_realSpectrum_iff.mp hμ.1, hnot_ess⟩).2.1
        rw [accPt_iff_frequently, not_frequently] at hnacc
        obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hnacc
        refine ⟨r, hr_pos, fun x ⟨hx_ball, hxS⟩ ↦ mem_singleton_iff.mpr (by_contra fun hne ↦
          hr (x : ℂ) ?_ ⟨Complex.ofReal_injective.ne hne, mem_realSpectrum_iff.mp hxS.1⟩)⟩
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact Metric.mem_ball.mp hx_ball
      choose r hr_pos hr_sub using hiso
      obtain ⟨s, hs⟩ := hS_cpct.elim_finite_subcover
        (fun μ : S ↦ Metric.ball μ.1 (r μ.1 μ.2)) (fun _ ↦ Metric.isOpen_ball)
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
      refine (s.image Subtype.val).finite_toSet.subset fun x hx ↦ ?_
      obtain ⟨μ, hμs, hxμ⟩ := Set.mem_iUnion₂.mp (hs hx)
      rw [Set.mem_singleton_iff.mp (hr_sub μ.1 μ.2 ⟨hxμ, hx⟩)]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hμs)
  let Pr := A.realSpectralPVM hA
  let projOut : ℕ → H →L[ℂ] H := fun n ↦
    Pr.proj (Metric.ball 0 (1 / ((n : ℝ) + 1)))ᶜ Metric.isOpen_ball.measurableSet.compl
  let approx : ℕ → H →L[ℂ] H := fun n ↦ A ∘L projOut n
  have hfin_rank : ∀ n : ℕ, ((approx n : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hess0 : essentialSpectrum ℂ A = {((0 : ℝ) : ℂ)} := by simpa using hess
    have hproj_fr := hasFiniteRange_proj_finset hA hess0
      Metric.isOpen_ball.measurableSet.compl (by simpa using hε) (hfin_sdiff _ hε)
    have hcomm : Commute A (projOut n) := by
      dsimp only [projOut]
      rw [realSpectralPVM_proj A hA]
      exact (A.forall_commute_spectralPVM_proj_iff A).mpr (Commute.refl A) _ _
    have hcomp_eq : approx n = projOut n ∘L A := by
      dsimp only [approx]; exact hcomm.eq
    rw [hcomp_eq]
    exact hproj_fr.comp_right (A : H →ₗ[ℂ] H)
  have hlim : Tendsto approx atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hdiff : A - approx n =
        A ∘L Pr.proj (Metric.ball 0 (1 / ((n : ℝ) + 1))) Metric.isOpen_ball.measurableSet := by
      dsimp only [approx, projOut]
      rw [Pr.proj_compl _ Metric.isOpen_ball.measurableSet, comp_sub,
        show A ∘L _root_.ContinuousLinearMap.id ℂ H = A from mul_one A, sub_sub_cancel]
    rw [norm_sub_rev, hdiff]
    let B_n : Set (spectrum ℂ A) :=
      (fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' Metric.ball 0 (1 / ((n : ℝ) + 1))
    have hB_n : MeasurableSet B_n :=
      (Complex.continuous_re.measurable.comp measurable_subtype_coe)
        Metric.isOpen_ball.measurableSet
    let φ : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
      TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)) *
        TauCeti.BoundedBorelFunction.indicator B_n hB_n 1
    have hφ_calc : A.borelCalculus φ =
        A ∘L Pr.proj (Metric.ball 0 (1 / ((n : ℝ) + 1))) Metric.isOpen_ball.measurableSet := by
      dsimp only [φ, Pr]
      rw [map_mul, A.borelCalculus_restrict_id, A.borelCalculus_indicator, realSpectralPVM_proj]
      rfl
    rw [← hφ_calc]
    refine A.norm_borelCalculus_le (by positivity) fun z ↦ ?_
    dsimp only [φ]
    rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.coe_ofContinuousMap,
      TauCeti.BoundedBorelFunction.coe_indicator]
    change ‖(z : ℂ) * B_n.indicator (1 : spectrum ℂ A → ℂ) z‖ ≤ 1 / ((n : ℝ) + 1)
    by_cases hz : z ∈ B_n
    · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, hA.mem_spectrum_eq_re z.2,
        Complex.norm_real, Real.norm_eq_abs]
      have hmem : (z : ℂ).re ∈ Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1)) := hz
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
      exact hmem.le
    · rw [Set.indicator_of_notMem hz, mul_zero, norm_zero]
      positivity
  exact isCompactOperator_of_tendsto hlim (.of_forall fun n ↦ (hfin_rank n).isCompactOperator)

private lemma realSpectrum_nonneg_of_isPositive' {P : H →L[ℂ] H} (hP : P.IsPositive)
    {t : ℝ} (ht : t ∈ realSpectrum P) : 0 ≤ t := by
  by_cases hH : Nontrivial H
  · exact (minimumModulus_nonneg P).trans
      ((IsPositive.isLeast_realSpectrum_minimumModulus hP).2 ht)
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    simp [mem_realSpectrum_iff, spectrum.of_subsingleton] at ht

private lemma norm_le_opNorm_of_mem_realSpectrum {P : H →L[ℂ] H} (hP : P.IsPositive)
    {t : ℝ} (ht : t ∈ realSpectrum P) : t ≤ ‖P‖ := by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
  have hle : ‖(t : ℂ)‖ ≤ ‖P‖ * ‖(1 : H →L[ℂ] H)‖ :=
    spectrum.norm_le_norm_mul_of_mem (mem_realSpectrum_iff.mp ht)
  rw [Complex.norm_real, Real.norm_of_nonneg (realSpectrum_nonneg_of_isPositive' hP ht)] at hle
  nlinarith [norm_nonneg P]

private lemma affine_comp_proj_isPositive {P : H →L[ℂ] H} (hP : P.IsPositive) (a b : ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) (hBa : ∀ t ∈ B, 0 ≤ a * t + b) :
    (((a : ℂ) • P + (b : ℂ) • (1 : H →L[ℂ] H)) ∘L
      (P.realSpectralPVM hP.isSelfAdjoint).proj B hB).IsPositive := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  let T : H →L[ℂ] H := (a : ℂ) • P + (b : ℂ) • (1 : H →L[ℂ] H)
  let Q : H →L[ℂ] H := (P.realSpectralPVM hPsa).proj B hB
  have hQsa : IsSelfAdjoint Q := (P.realSpectralPVM hPsa).isSelfAdjoint_proj B hB
  have hTsa : IsSelfAdjoint T := by
    refine IsSelfAdjoint.add ?_ (isSelfAdjoint_real_smul_one b)
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hPsa.star_eq]
  have hcomm : Commute T Q := by
    have hPQ : Commute P Q := by
      dsimp only [Q]; rw [realSpectralPVM_proj P hPsa]
      exact (P.forall_commute_spectralPVM_proj_iff P).mpr (Commute.refl P) _ _
    exact (hPQ.smul_left (a : ℂ)).add_left ((Commute.one_left Q).smul_left (b : ℂ))
  have hsa : IsSelfAdjoint (T ∘L Q) := by
    rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, hQsa.adjoint_eq, hTsa.adjoint_eq]
    exact hcomm.eq.symm
  refine isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩
  have hdiag_fin : IsFiniteMeasure (P.diagMeasure (Q x)) := by
    rw [← P.spectralPVM_diag (Q x)]; infer_instance
  have hint_re : Integrable (fun z : spectrum ℂ P ↦ (z : ℂ).re) (P.diagMeasure (Q x)) := by
    have : CompactSpace (spectrum ℂ P) := isCompact_iff_compactSpace.mp (spectrum.isCompact P)
    exact (Complex.continuous_re.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_int : (⟪P (Q x), Q x⟫_ℂ).re =
      ∫ z : spectrum ℂ P, (z : ℂ).re ∂(P.diagMeasure (Q x)) := by
    have hsym : ⟪P (Q x), Q x⟫_ℂ = ⟪Q x, P (Q x)⟫_ℂ := hP.isSymmetric (Q x) (Q x)
    let f : TauCeti.BoundedBorelFunction (spectrum ℂ P) :=
      TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ P))
    have hint_P : ⟪Q x, P (Q x)⟫_ℂ = ∫ z : spectrum ℂ P, (z : ℂ) ∂(P.diagMeasure (Q x)) :=
      calc ⟪Q x, P (Q x)⟫_ℂ = ⟪Q x, P.borelCalculus f (Q x)⟫_ℂ := by
            rw [P.borelCalculus_restrict_id]
        _ = ∫ z : spectrum ℂ P, f z ∂(P.diagMeasure (Q x)) := P.inner_borelCalculus_self f (Q x)
        _ = ∫ z : spectrum ℂ P, (z : ℂ) ∂(P.diagMeasure (Q x)) :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by
              rw [TauCeti.BoundedBorelFunction.coe_ofContinuousMap]; rfl)
    rw [hsym, hint_P]
    have : CompactSpace (spectrum ℂ P) := isCompact_iff_compactSpace.mp (spectrum.isCompact P)
    exact (Complex.reCLM.integral_comp_comm
      (continuous_subtype_val.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  have hae : ∀ᵐ z : spectrum ℂ P ∂(P.diagMeasure (Q x)), (z : ℂ).re ∈ B := by
    have hzero : (P.realSpectralPVM hPsa).diag (Q x) Bᶜ = 0 :=
      ((P.realSpectralPVM hPsa).proj_apply_eq_self_iff_diag_compl_eq_zero hB (Q x)).mp
        ((P.realSpectralPVM hPsa).proj_apply_proj B hB x)
    have hκ : Measurable (fun z : spectrum ℂ P ↦ (z : ℂ).re) :=
      Complex.continuous_re.measurable.comp measurable_subtype_coe
    rw [realSpectralPVM_diag P hPsa (Q x), Measure.map_apply hκ hB.compl] at hzero
    rw [ae_iff]; exact hzero
  have huniv : (P.diagMeasure (Q x)).real Set.univ = ‖Q x‖ ^ 2 := by
    rw [← P.spectralPVM_diag (Q x)]; exact P.spectralPVM.diag_real_univ (Q x)
  have hint_pos : 0 ≤ a * (⟪P (Q x), Q x⟫_ℂ).re + b * ‖Q x‖ ^ 2 := by
    rw [hre_int]
    calc 0 = ∫ _ : spectrum ℂ P, (0 : ℝ) ∂(P.diagMeasure (Q x)) := (integral_zero _ _).symm
      _ ≤ ∫ z : spectrum ℂ P, (a * (z : ℂ).re + b) ∂(P.diagMeasure (Q x)) :=
          integral_mono_ae (integrable_zero _ _ _) ((hint_re.const_mul a).add (integrable_const b))
            (hae.mono fun _ hz ↦ hBa _ hz)
      _ = a * (∫ z : spectrum ℂ P, (z : ℂ).re ∂(P.diagMeasure (Q x))) + b * ‖Q x‖ ^ 2 := by
          rw [integral_add (hint_re.const_mul a) (integrable_const b), integral_const_mul,
            integral_const, smul_eq_mul, huniv, mul_comm b]
  have hQidem : Q (Q x) = Q x := (P.realSpectralPVM hPsa).proj_apply_proj B hB x
  have hinner_eq : ⟪(T ∘L Q) x, x⟫_ℂ = ⟪T (Q x), Q x⟫_ℂ := by
    have hcomm_apply : T (Q x) = Q (T (Q x)) := by
      calc T (Q x) = T (Q (Q x)) := by rw [hQidem]
        _ = Q (T (Q x)) := DFunLike.congr_fun hcomm.eq (Q x)
    calc ⟪(T ∘L Q) x, x⟫_ℂ = ⟪Q (T (Q x)), x⟫_ℂ := by rw [comp_apply, ← hcomm_apply]
      _ = ⟪T (Q x), Q x⟫_ℂ := hQsa.isSymmetric _ x
  change 0 ≤ RCLike.re ⟪(T ∘L Q) x, x⟫_ℂ
  rw [hinner_eq]
  have hinner_id : RCLike.re ⟪T (Q x), Q x⟫_ℂ =
      a * (⟪P (Q x), Q x⟫_ℂ).re + b * ‖Q x‖ ^ 2 := by
    have hqq : (⟪Q x, Q x⟫_ℂ).re = ‖Q x‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (Q x)
    simp only [T, add_apply, smul_apply, one_apply_eq_self, inner_add_left, map_add,
      inner_smul_left, Complex.conj_ofReal, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    rw [hqq]
  rw [hinner_id]
  exact hint_pos

private lemma sub_smul_comp_proj_isPositive_of_subset {P : H →L[ℂ] H} (hP : P.IsPositive)
    {α : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hBsub : ∀ t ∈ B, α ≤ t) :
    ((P - (α : ℂ) • (1 : H →L[ℂ] H)) ∘L
      (P.realSpectralPVM hP.isSelfAdjoint).proj B hB).IsPositive := by
  have heq : P - (α : ℂ) • (1 : H →L[ℂ] H) =
      ((1 : ℝ) : ℂ) • P + ((-α : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul]; abel
  rw [heq]
  exact affine_comp_proj_isPositive hP 1 (-α) hB fun t ht ↦ by linarith [hBsub t ht]

private lemma smul_sub_comp_proj_isPositive_of_subset {P : H →L[ℂ] H} (hP : P.IsPositive)
    {α : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hBsub : ∀ t ∈ B, t ≤ α) :
    (((α : ℂ) • (1 : H →L[ℂ] H) - P) ∘L
      (P.realSpectralPVM hP.isSelfAdjoint).proj B hB).IsPositive := by
  have heq : (α : ℂ) • (1 : H →L[ℂ] H) - P =
      ((-1 : ℝ) : ℂ) • P + (α : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]; abel
  rw [heq]
  exact affine_comp_proj_isPositive hP (-1) α hB fun t ht ↦ by linarith [hBsub t ht]

private lemma le_smul_one_of_proj_Ico {P : H →L[ℂ] H} (hP : P.IsPositive) {α : ℝ} (hα : 0 ≤ α) :
    ((α : ℂ) • (1 : H →L[ℂ] H) - P) ∘L
      (P.realSpectralPVM hP.isSelfAdjoint).proj (Set.Ico 0 α) measurableSet_Ico ≤
      (α : ℂ) • (1 : H →L[ℂ] H) := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  let Pr := P.realSpectralPVM hPsa
  let E_neg := Pr.proj (Set.Ico 0 α) measurableSet_Ico
  let E_compl := Pr.proj (Set.Ico 0 α)ᶜ measurableSet_Ico.compl
  rw [_root_.ContinuousLinearMap.le_def]
  have hE_compl : (1 : H →L[ℂ] H) - E_neg = E_compl := by
    dsimp only [E_neg, E_compl]; rw [Pr.proj_compl _ measurableSet_Ico]; rfl
  have hcomm_P : Commute E_neg P := by
    dsimp only [E_neg, Pr]; rw [realSpectralPVM_proj P hPsa]
    exact ((P.forall_commute_spectralPVM_proj_iff P).mpr (Commute.refl P) _ _).symm
  have hdiff : (α : ℂ) • (1 : H →L[ℂ] H) - ((α : ℂ) • (1 : H →L[ℂ] H) - P) ∘L E_neg =
      (α : ℂ) • E_compl + P ∘L E_neg := by
    ext x
    have hEx : E_compl x = x - E_neg x := by
      rw [← hE_compl, sub_apply, one_apply_eq_self]
    simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, comp_apply, hEx, smul_sub]
    abel
  rw [hdiff]
  have h1 : ((α : ℂ) • E_compl).IsPositive := by
    have heq : (α : ℂ) • E_compl =
        (((0 : ℝ) : ℂ) • P + (α : ℂ) • (1 : H →L[ℂ] H)) ∘L E_compl := by
      ext x; simp
    rw [heq]
    exact affine_comp_proj_isPositive hP 0 α measurableSet_Ico.compl fun _ _ ↦ by linarith
  have h2 : (P ∘L E_neg).IsPositive := by
    have heq : P ∘L E_neg =
        (((1 : ℝ) : ℂ) • P + ((0 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ∘L E_neg := by
      ext x; simp
    rw [heq]
    exact affine_comp_proj_isPositive hP 1 0 measurableSet_Ico fun _ ht ↦ by linarith [ht.1]
  exact h1.add h2

private lemma sub_smul_comp_proj_singleton_eq_zero {P : H →L[ℂ] H} (hP : P.IsPositive) (α : ℝ) :
    (P - (α : ℂ) • (1 : H →L[ℂ] H)) ∘L
      (P.realSpectralPVM hP.isSelfAdjoint).proj {α} (measurableSet_singleton α) = 0 := by
  ext x
  have hker : (P - (α : ℂ) • (1 : H →L[ℂ] H)).ker =
      ((P.realSpectralPVM hP.isSelfAdjoint).proj {α} (measurableSet_singleton α)).range := by
    simpa only [_root_.ContinuousLinearMap.one_def] using
      ker_sub_smul_eq_range_realSpectralPVM_singleton P hP.isSelfAdjoint α
  have hx : (P.realSpectralPVM hP.isSelfAdjoint).proj {α} (measurableSet_singleton α) x ∈
      (P - (α : ℂ) • (1 : H →L[ℂ] H)).ker := by
    rw [hker]; exact ⟨x, rfl⟩
  exact hx

private lemma proj_Ico_add_singleton_add_Ioi_eq_one {P : H →L[ℂ] H} (hP : P.IsPositive)
    {α : ℝ} (hα : 0 ≤ α) :
    (P.realSpectralPVM hP.isSelfAdjoint).proj (Set.Ico 0 α) measurableSet_Ico +
      (P.realSpectralPVM hP.isSelfAdjoint).proj {α} (measurableSet_singleton α) +
      (P.realSpectralPVM hP.isSelfAdjoint).proj (Set.Ioi α) measurableSet_Ioi = 1 := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  let Pr := P.realSpectralPVM hPsa
  have hIio : Pr.proj (Set.Iio 0) measurableSet_Iio = 0 := by
    rw [realSpectralPVM_proj P hPsa]
    have hempty : ((fun z : spectrum ℂ P ↦ (z : ℂ).re) ⁻¹' Set.Iio 0) = ∅ := by
      ext z; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact realSpectrum_nonneg_of_isPositive' hP
        (by rw [mem_realSpectrum_iff, ← hPsa.mem_spectrum_eq_re z.2]; exact z.2)
    rw [P.spectralPVM.proj_congr hempty _ MeasurableSet.empty, P.spectralPVM.proj_empty]
  have h01 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico 0 α) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1
  have h12 : Disjoint (Set.Iio (0 : ℝ) ∪ Set.Ico 0 α) {α} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [mem_singleton_iff] at h2; subst h2
      rcases h1 with h1 | h1
      · exact not_lt.mpr hα h1
      · exact lt_irrefl _ h1.2
  have h23 : Disjoint ((Set.Iio (0 : ℝ) ∪ Set.Ico 0 α) ∪ {α}) (Set.Ioi α) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with (h1 | h1) | h1
      · exact not_lt.mpr (hα.trans (mem_Ioi.mp h2).le) h1
      · exact not_lt.mpr (mem_Ioi.mp h2).le h1.2
      · rw [mem_singleton_iff] at h1; exact (mem_Ioi.mp h2).ne' h1
  have huniv : ((Set.Iio (0 : ℝ) ∪ Set.Ico 0 α) ∪ {α}) ∪ Set.Ioi α = Set.univ := by
    ext t; simp only [mem_union, mem_Iio, mem_Ico, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
    rcases lt_trichotomy t α with hlt | rfl | hgt
    · by_cases ht0 : t < 0
      · exact Or.inl (Or.inl (Or.inl ht0))
      · exact Or.inl (Or.inl (Or.inr ⟨not_lt.mp ht0, hlt⟩))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hgt
  have hsum := Pr.proj_union
    ((measurableSet_Iio.union measurableSet_Ico).union (measurableSet_singleton α))
    measurableSet_Ioi h23
  rw [Pr.proj_union (measurableSet_Iio.union measurableSet_Ico) (measurableSet_singleton α) h12,
    Pr.proj_union measurableSet_Iio measurableSet_Ico h01, hIio, zero_add] at hsum
  rw [← hsum, Pr.proj_congr huniv _ MeasurableSet.univ, Pr.proj_univ,
    _root_.ContinuousLinearMap.one_def]

private lemma le_smul_one_of_isPositive_of_le {A : H →L[ℂ] H} (hA : A.IsPositive) {c : ℝ}
    (hle : A ≤ (c : ℂ) • (1 : H →L[ℂ] H)) :
    ((2 * c : ℂ) • A - A ∘L A).IsPositive := by
  have hA0 : (0 : H →L[ℂ] H) ≤ A := nonneg_iff_isPositive.mpr hA
  have hAsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have halg : ∀ r : ℝ, algebraMap ℝ (H →L[ℂ] H) r = (r : ℂ) • (1 : H →L[ℂ] H) := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one,
      Complex.coe_algebraMap]
  have hspec_nonneg : ∀ r ∈ spectrum ℝ A, 0 ≤ r := fun r hr ↦ spectrum_nonneg_of_nonneg hA0 hr
  have hspec_le : ∀ r ∈ spectrum ℝ A, r ≤ c :=
    (le_algebraMap_iff_spectrum_le (a := A)).mp (by rwa [halg c])
  have hcfc_eq : (2 * c : ℂ) • A - A ∘L A = cfc (fun r : ℝ ↦ 2 * c * r - r ^ 2) A := by
    have hc1 : ContinuousOn (fun r : ℝ ↦ 2 * c * r) (spectrum ℝ A) := by fun_prop
    have hc2 : ContinuousOn (fun r : ℝ ↦ r ^ 2) (spectrum ℝ A) := by fun_prop
    rw [cfc_sub _ _ A hc1 hc2, cfc_const_mul (2 * c) (fun r : ℝ ↦ r) A, cfc_id' ℝ A,
      cfc_pow_id (R := ℝ) A 2]
    ext x
    change ((2 * c : ℂ) • A) x - (A ∘L A) x = ((2 * c : ℝ) • A) x - (A ^ 2) x
    have hsm : ((2 * c : ℝ) • A) x = ((2 * c : ℂ) • A) x := by
      rw [smul_apply, smul_apply, ← algebraMap_smul ℂ (2 * c) (A x), Complex.coe_algebraMap]
      push_cast; rfl
    rw [← hsm]; rfl
  rw [hcfc_eq]
  refine nonneg_iff_isPositive.mp (cfc_nonneg fun r hr ↦ ?_)
  have hr0 := hspec_nonneg r hr
  have hrc := hspec_le r hr
  nlinarith

omit [CompleteSpace H] in
private lemma exists_unit_ker_of_hasFiniteRange {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] (hM : ¬ FiniteDimensional ℂ M) {T : M →L[ℂ] M}
    (hT : (T : M →ₗ[ℂ] M).HasFiniteRange) : ∃ u : M, ‖u‖ = 1 ∧ T u = 0 := by
  have hker : T.ker ≠ ⊥ := by
    intro hbot
    have hfin_rng : FiniteDimensional ℂ (T : M →ₗ[ℂ] M).range := .of_fg hT
    have hinj : Function.Injective (T : M →ₗ[ℂ] M) := LinearMap.ker_eq_bot.mp hbot
    exact hM (FiniteDimensional.of_injective (T : M →ₗ[ℂ] M).rangeRestrict
      fun a b hab ↦ hinj (congrArg Subtype.val hab))
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  exact ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, by simp [norm_smul, hv_pos.ne'], by simp [show T v = 0 from hv_ker]⟩

private lemma subtypeL_adjoint_comp_subtypeL {M : Submodule ℂ H} [CompleteSpace M] :
    M.subtypeL† ∘L M.subtypeL = (1 : M →L[ℂ] M) := by
  refine _root_.ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, one_apply_eq_self, M.subtypeL.adjoint_inner_left]
  rfl

end Helpers

/-! ### Section 2: Positive `𝒜𝒩` and `𝒜ℳ` 3-way TFAE characterizations -/

section PositiveTFAE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma accPt_eq_of_essentialSpectrum_singleton {P : H →L[ℂ] H} (hPsa : IsSelfAdjoint P)
    {α β : ℝ} (hα : essentialSpectrum ℂ P = {(α : ℂ)}) (hβ_mem : β ∈ realSpectrum P)
    {S : Set ℝ} (hS : S ⊆ realSpectrum P) (hβ_acc : AccPt β (𝓟 S)) : β = α := by
  by_contra hne
  have hnot_ess : (β : ℂ) ∉ essentialSpectrum ℂ P := by
    rw [hα, mem_singleton_iff]; exact Complex.ofReal_injective.ne hne
  have hnacc : ¬ AccPt (β : ℂ) (𝓟 (spectrum ℂ P)) :=
    ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hPsa).mp
      ⟨mem_realSpectrum_iff.mp hβ_mem, hnot_ess⟩).2.1
  have hmap : AccPt (β : ℂ) (𝓟 (spectrum ℂ P)) := by
    rw [accPt_iff_frequently] at hβ_acc ⊢
    intro hev
    rw [Filter.Eventually] at hev
    have hev' : ∀ᶠ t : ℝ in 𝓝 β, ¬ (t ≠ β ∧ t ∈ S) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hev] with t ht
      rintro ⟨hne_t, htS⟩
      exact ht ⟨Complex.ofReal_injective.ne hne_t, mem_realSpectrum_iff.mp (hS htS)⟩
    exact hβ_acc hev'
  exact hnacc hmap

private lemma an_i_to_ii (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive)
    (hAN : IsAbsolutelyNormAttaining P) :
    ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} ∧
      (realSpectrum P ∩ Set.Ico 0 α).Finite := by
  obtain ⟨α, hα_nn, hα⟩ := essentialSpectrum_eq_singleton_of_isAbsolutelyNormAttaining hH hP hAN
  refine ⟨α, hα_nn, hα, ?_⟩
  by_contra hinf
  have hS_inf : (realSpectrum P ∩ Set.Ico 0 α).Infinite := Set.not_finite.mp hinf
  have hcpct : IsCompact (realSpectrum P ∩ Set.Iic α) :=
    (isCompact_realSpectrum P).inter_right isClosed_Iic
  obtain ⟨β, hβ_mem, hβ_acc⟩ := hS_inf.exists_accPt_of_subset_isCompact hcpct
    (Set.inter_subset_inter_right _ fun _ h ↦ h.2.le)
  have hβ_eq : β = α := accPt_eq_of_essentialSpectrum_singleton hP.isSelfAdjoint hα hβ_mem.1
    Set.inter_subset_left hβ_acc
  rw [hβ_eq] at hβ_acc
  have hex : ∀ lo : ℝ, lo < α → ∃ x ∈ realSpectrum P ∩ Set.Ico 0 α, lo < x := fun lo hlo ↦ by
    obtain ⟨x, ⟨_, hx_mem⟩, hx_ball⟩ :=
      ((accPt_iff_frequently.mp hβ_acc).and_eventually
        (Metric.ball_mem_nhds α (sub_pos.mpr hlo))).exists
    refine ⟨x, hx_mem, ?_⟩
    have hmem : x ∈ Metric.ball α (α - lo) := hx_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem; linarith
  let Q := {x : ℝ // x ∈ realSpectrum P ∩ Set.Ico 0 α}
  have hQ0 : ∃ x, x ∈ realSpectrum P ∩ Set.Ico 0 α := by
    obtain ⟨x, hx, -⟩ := hex (α - 1) (by linarith); exact ⟨x, hx⟩
  let step (p : Q) : {x : ℝ // x ∈ realSpectrum P ∩ Set.Ico 0 α ∧ p.1 < x} := by
    have h := hex p.1 p.2.2.2; exact ⟨Classical.choose h, Classical.choose_spec h⟩
  let seq : ℕ → Q := Nat.rec ⟨Classical.choose hQ0, Classical.choose_spec hQ0⟩
    fun _ p ↦ ⟨(step p).1, (step p).2.1⟩
  exact not_exists_strictMono_realSpectrum_of_isAbsolutelyNormAttaining hP hAN
    ⟨fun n ↦ (seq n).1, strictMono_nat_of_lt_succ fun n ↦ (step (seq n)).2.2,
      fun n ↦ (seq n).2.1⟩

private lemma an_ii_to_iii {P : H →L[ℂ] H} (hP : P.IsPositive)
    {α : ℝ} (hα : 0 ≤ α) (hess : essentialSpectrum ℂ P = {(α : ℂ)})
    (hfin : (realSpectrum P ∩ Set.Ico 0 α).Finite) :
    ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
      F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧ F ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧
      K ∘L F = 0 ∧ P = (α : ℂ) • (1 : H →L[ℂ] H) + K - F := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  let A : H →L[ℂ] H := P - (α : ℂ) • (1 : H →L[ℂ] H)
  have hAsa : IsSelfAdjoint A := hPsa.sub (isSelfAdjoint_real_smul_one α)
  have hA_ess : essentialSpectrum ℂ A = {0} := by
    have heq : A = P + (-α : ℂ) • (1 : H →L[ℂ] H) := by dsimp only [A]; rw [neg_smul]; abel
    rw [heq, essentialSpectrum_add_smul P (-α : ℂ), hess, Set.image_singleton]; simp
  have hA_comp : IsCompactOperator A :=
    isCompactOperator_of_essentialSpectrum_eq_singleton_zero hAsa hA_ess
  let Pr := P.realSpectralPVM hPsa
  let E_neg := Pr.proj (Set.Ico 0 α) measurableSet_Ico
  let E_eq := Pr.proj {α} (measurableSet_singleton α)
  let E_pos := Pr.proj (Set.Ioi α) measurableSet_Ioi
  let K : H →L[ℂ] H := A ∘L E_pos
  let F : H →L[ℂ] H := (-A) ∘L E_neg
  have hK_pos : K.IsPositive :=
    sub_smul_comp_proj_isPositive_of_subset hP measurableSet_Ioi fun _ ht ↦ (Set.mem_Ioi.mp ht).le
  have hF_pos : F.IsPositive := by
    have heq : -A = (α : ℂ) • (1 : H →L[ℂ] H) - P := by dsimp only [A]; abel
    rw [show F = (-A) ∘L E_neg from rfl, heq]
    exact smul_sub_comp_proj_isPositive_of_subset hP measurableSet_Ico fun _ ht ↦ ht.2.le
  have hK_comp : IsCompactOperator K := hA_comp.comp_clm E_pos
  have hE_neg_fr : (E_neg : H →ₗ[ℂ] H).HasFiniteRange :=
    hasFiniteRange_proj_finset hPsa hess measurableSet_Ico (fun h ↦ lt_irrefl α h.2) hfin
  have hF_fr : (F : H →ₗ[ℂ] H).HasFiniteRange := hE_neg_fr.comp_left (-A : H →ₗ[ℂ] H)
  have hF_le : F ≤ (α : ℂ) • (1 : H →L[ℂ] H) := by
    have heq : F = ((α : ℂ) • (1 : H →L[ℂ] H) - P) ∘L E_neg := by
      dsimp only [F, A]; ext x; simp [sub_eq_add_neg, add_comm]
    rw [heq]; exact le_smul_one_of_proj_Ico hP hα
  have hKF : K ∘L F = 0 := by
    have hcomm_neg : Commute E_pos (-A) := by
      have h1 : Commute E_pos P := by
        dsimp only [E_pos, Pr]; rw [realSpectralPVM_proj P hPsa]
        exact ((P.forall_commute_spectralPVM_proj_iff P).mpr (Commute.refl P) _ _).symm
      exact (h1.sub_right (Commute.smul_right (Commute.one_right _) _)).neg_right
    have hdisj : E_pos ∘L E_neg = 0 := by
      rw [← _root_.ContinuousLinearMap.mul_def]
      exact Pr.proj_mul_eq_zero_of_disjoint measurableSet_Ioi measurableSet_Ico
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.2.le h1)
    calc K ∘L F = A ∘L (E_pos ∘L (-A)) ∘L E_neg := by simp only [K, F, comp_assoc]
      _ = A ∘L ((-A) ∘L E_pos) ∘L E_neg := by
          rw [show E_pos ∘L (-A) = (-A) ∘L E_pos from hcomm_neg.eq]
      _ = A ∘L (-A) ∘L (E_pos ∘L E_neg) := by simp only [comp_assoc]
      _ = 0 := by rw [hdisj, comp_zero, comp_zero]
  have hP_eq : P = (α : ℂ) • (1 : H →L[ℂ] H) + K - F := by
    have hA_eq : A = A ∘L E_neg + A ∘L E_eq + A ∘L E_pos := by
      calc A = A ∘L (1 : H →L[ℂ] H) := (mul_one A).symm
        _ = A ∘L (E_neg + E_eq + E_pos) := by rw [proj_Ico_add_singleton_add_Ioi_eq_one hP hα]
        _ = A ∘L E_neg + A ∘L E_eq + A ∘L E_pos := by simp only [comp_add]
    have hA_eq0 : A ∘L E_eq = 0 := sub_smul_comp_proj_singleton_eq_zero hP α
    have hFA : -F = A ∘L E_neg := by dsimp only [F]; rw [neg_comp, neg_neg]
    calc P = (α : ℂ) • (1 : H →L[ℂ] H) + A := by dsimp only [A]; abel
      _ = (α : ℂ) • (1 : H →L[ℂ] H) + (A ∘L E_neg + A ∘L E_eq + A ∘L E_pos) :=
          congrArg (_ + ·) hA_eq
      _ = (α : ℂ) • (1 : H →L[ℂ] H) + K - F := by
          rw [hA_eq0, add_zero, ← hFA]; dsimp only [K]; abel
  exact ⟨α, K, F, hα, hK_pos, hK_comp, hF_pos, hF_fr, hF_le, hKF, hP_eq⟩

private lemma an_iii_to_i {P : H →L[ℂ] H}
    (hdec : ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
      F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧ F ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧
      K ∘L F = 0 ∧ P = (α : ℂ) • (1 : H →L[ℂ] H) + K - F) :
    IsAbsolutelyNormAttaining P := by
  obtain ⟨α, K, F, hα, hK_pos, hK_comp, hF_pos, hF_fr, _, hKF, heqP⟩ := hdec
  rw [heqP, isAbsolutelyNormAttaining_iff]
  intro M hMcl hMne
  have : CompleteSpace M := hMcl.completeSpace_coe
  have hntM : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  let A : M →L[ℂ] H := ((α : ℂ) • (1 : H →L[ℂ] H) + K - F) ∘L M.subtypeL
  by_cases hMfin : FiniteDimensional ℂ M
  · exact (isAbsolutelyNormAttaining_of_finiteDimensional A).isNormAttaining
  · rw [← isNormAttaining_adjoint_comp_self_iff A]
    let R : M →L[ℂ] M := A† ∘L A
    have hR_pos : R.IsPositive := isPositive_adjoint_comp_self A
    have hFK : F ∘L K = 0 := by
      have h1 := congrArg adjoint hKF
      rwa [adjoint_comp, hK_pos.isSelfAdjoint.adjoint_eq, hF_pos.isSelfAdjoint.adjoint_eq,
        map_zero] at h1
    have hP_sa : IsSelfAdjoint ((α : ℂ) • (1 : H →L[ℂ] H) + K - F) :=
      ((isSelfAdjoint_real_smul_one α).add hK_pos.isSelfAdjoint).sub hF_pos.isSelfAdjoint
    let K' : H →L[ℂ] H := ((2 * α : ℝ) : ℂ) • K + K ∘L K
    let F' : H →L[ℂ] H := ((2 * α : ℝ) : ℂ) • F - F ∘L F
    have hsq : ((α : ℂ) • (1 : H →L[ℂ] H) + K - F)† ∘L ((α : ℂ) • (1 : H →L[ℂ] H) + K - F) =
        ((α ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) + K' - F' := by
      rw [hP_sa.adjoint_eq]
      ext x
      have hKFx : K (F x) = 0 := congrArg (fun T : H →L[ℂ] H ↦ T x) hKF
      have hFKx : F (K x) = 0 := congrArg (fun T : H →L[ℂ] H ↦ T x) hFK
      simp only [K', F', comp_apply, add_apply, sub_apply, smul_apply, one_apply_eq_self,
        map_add, map_sub, map_smul, hKFx, hFKx]
      push_cast
      module
    let KM : M →L[ℂ] M := M.subtypeL† ∘L K' ∘L M.subtypeL
    let FM : M →L[ℂ] M := M.subtypeL† ∘L F' ∘L M.subtypeL
    have hR_eq : R = ((α ^ 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M) + KM - FM := by
      have h1 : R = M.subtypeL† ∘L (((α : ℂ) • (1 : H →L[ℂ] H) + K - F)† ∘L
          ((α : ℂ) • (1 : H →L[ℂ] H) + K - F)) ∘L M.subtypeL := by
        dsimp only [R, A]; rw [adjoint_comp]; rfl
      rw [h1, hsq]
      ext x
      have hMx : (M.subtypeL†) (M.subtypeL x) = x :=
        congrArg (fun T : M →L[ℂ] M ↦ T x) subtypeL_adjoint_comp_subtypeL
      simp only [KM, FM, comp_apply, add_apply, sub_apply, smul_apply, one_apply_eq_self,
        map_add, map_sub, map_smul, hMx]
    have hK'_pos : K'.IsPositive :=
      (hK_pos.smul_of_nonneg (Complex.zero_le_real.mpr (by linarith))).add
        (isPositive_comp_self_of_isPositive hK_pos)
    have hKM_pos : KM.IsPositive := hK'_pos.adjoint_conj M.subtypeL
    have hKM_comp : IsCompactOperator KM :=
      ((hK_comp.smul ((2 * α : ℝ) : ℂ)).add (hK_comp.comp_clm K)).comp_clm M.subtypeL |>.clm_comp _
    have hFM_fr : (FM : M →ₗ[ℂ] M).HasFiniteRange :=
      (((hF_fr.smul ((2 * α : ℝ) : ℂ)).sub (hF_fr.comp_right (F : H →ₗ[ℂ] H))).comp_right
        (M.subtypeL : M →ₗ[ℂ] H)).comp_left (M.subtypeL† : H →ₗ[ℂ] M)
    obtain ⟨u₀, hu₀1, hFMu₀⟩ := exists_unit_ker_of_hasFiniteRange hMfin hFM_fr
    have hRu₀_ge : α ^ 2 ≤ RCLike.re ⟪R u₀, u₀⟫_ℂ := by
      have heq : R u₀ = ((α ^ 2 : ℝ) : ℂ) • u₀ + KM u₀ := by rw [hR_eq]; simp [hFMu₀]
      have huu : (⟪u₀, u₀⟫_ℂ).re = ‖u₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u₀
      rw [heq, inner_add_left, map_add, inner_smul_left, Complex.conj_ofReal,
        RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
      change α ^ 2 * (⟪u₀, u₀⟫_ℂ).re + RCLike.re ⟪KM u₀, u₀⟫_ℂ ≥ α ^ 2
      rw [huu, hu₀1, one_pow, mul_one]
      linarith [hKM_pos.re_inner_nonneg_left u₀]
    have hnorm_ge : α ^ 2 ≤ ‖R‖ := calc
      α ^ 2 ≤ RCLike.re ⟪R u₀, u₀⟫_ℂ := hRu₀_ge
      _ ≤ ‖R u₀‖ * ‖u₀‖ := re_inner_le_norm (𝕜 := ℂ) (R u₀) u₀
      _ ≤ ‖R‖ * ‖u₀‖ * ‖u₀‖ := by gcongr; exact R.le_opNorm u₀
      _ = ‖R‖ := by rw [hu₀1, mul_one, mul_one]
    have hR_ess : essentialSpectrum ℂ R = {((α ^ 2 : ℝ) : ℂ)} := by
      have h1 : R = ((α ^ 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M) + (KM - FM) := by rw [hR_eq]; abel
      rw [h1, essentialSpectrum_add_of_isCompactOperator _ (hKM_comp.sub hFM_fr.isCompactOperator),
        ← zero_add (((α ^ 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M)),
        essentialSpectrum_add_smul (0 : M →L[ℂ] M) ((α ^ 2 : ℝ) : ℂ),
        essentialSpectrum_zero_of_not_finiteDimensional hMfin, Set.image_singleton, zero_add]
    rw [IsPositive.isNormAttaining_iff_ker_sub_norm_ne_bot hR_pos]
    rcases lt_or_eq_of_le hnorm_ge with hlt | heq
    · have hmem : (‖R‖ : ℂ) ∈ spectrum ℂ R := by
        have h0 : (0 : M →L[ℂ] M) ≤ R := nonneg_iff_isPositive.mpr hR_pos
        simpa using spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg R h0)
      have hnot_ess : (‖R‖ : ℂ) ∉ essentialSpectrum ℂ R := by
        rw [hR_ess, mem_singleton_iff]
        exact fun hcon ↦ hlt.ne' (Complex.ofReal_injective hcon)
      exact Submodule.nontrivial_iff_ne_bot.mp
        (nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hR_pos.isSelfAdjoint
          ⟨hmem, hnot_ess⟩)
    · let Q : M →L[ℂ] M := (‖R‖ : ℂ) • (1 : M →L[ℂ] M) - R
      have hQ_pos : Q.IsPositive := isPositive_def'.mpr
        ⟨(isSelfAdjoint_real_smul_one ‖R‖).sub hR_pos.isSelfAdjoint, fun x ↦ by
          change 0 ≤ RCLike.re ⟪(‖R‖ : ℂ) • x - R x, x⟫_ℂ
          have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
          rw [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal,
            RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
          change 0 ≤ ‖R‖ * (⟪x, x⟫_ℂ).re - RCLike.re ⟪R x, x⟫_ℂ
          have hle1 : RCLike.re ⟪R x, x⟫_ℂ ≤ ‖R‖ * ‖x‖ ^ 2 := calc
            RCLike.re ⟪R x, x⟫_ℂ ≤ ‖R x‖ * ‖x‖ := re_inner_le_norm (𝕜 := ℂ) (R x) x
            _ ≤ ‖R‖ * ‖x‖ * ‖x‖ := by gcongr; exact R.le_opNorm x
            _ = ‖R‖ * ‖x‖ ^ 2 := by ring
          rw [hxx]; linarith⟩
      have hQu₀_inner : RCLike.re ⟪Q u₀, u₀⟫_ℂ = 0 := by
        have hle1 : RCLike.re ⟪R u₀, u₀⟫_ℂ ≤ ‖R‖ := calc
          RCLike.re ⟪R u₀, u₀⟫_ℂ ≤ ‖R u₀‖ * ‖u₀‖ := re_inner_le_norm (𝕜 := ℂ) (R u₀) u₀
          _ ≤ ‖R‖ * ‖u₀‖ * ‖u₀‖ := by gcongr; exact R.le_opNorm u₀
          _ = ‖R‖ := by rw [hu₀1, mul_one, mul_one]
        have hreq : RCLike.re ⟪R u₀, u₀⟫_ℂ = ‖R‖ := le_antisymm hle1 (heq ▸ hRu₀_ge)
        have huu : (⟪u₀, u₀⟫_ℂ).re = ‖u₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u₀
        change RCLike.re ⟪(‖R‖ : ℂ) • u₀ - R u₀, u₀⟫_ℂ = 0
        rw [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal, RCLike.re_eq_complex_re,
          Complex.re_ofReal_mul]
        change ‖R‖ * (⟪u₀, u₀⟫_ℂ).re - RCLike.re ⟪R u₀, u₀⟫_ℂ = 0
        rw [huu, hu₀1, one_pow, mul_one, hreq, sub_self]
      have hQu₀ : Q u₀ = 0 := eq_zero_of_isPositive_of_re_inner_eq_zero hQ_pos hQu₀_inner
      intro hbot
      have hu₀_ker : u₀ ∈ (R - (‖R‖ : ℂ) • (1 : M →L[ℂ] M)).ker := by
        change (R - (‖R‖ : ℂ) • (1 : M →L[ℂ] M)) u₀ = 0
        rw [show R - (‖R‖ : ℂ) • (1 : M →L[ℂ] M) = -Q by dsimp only [Q]; abel, neg_apply,
          hQu₀, neg_zero]
      have hu₀0 : u₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hu₀_ker)
      rw [hu₀0, norm_zero] at hu₀1; norm_num at hu₀1

/-- **Spectral and compact/finite-rank characterizations of positive `𝒜𝒩` operators**: on an
infinite-dimensional complex Hilbert space `H`, for a positive operator `P : H →L[ℂ] H`, the
following are equivalent:
1. `P` is absolutely norm-attaining;
2. `essentialSpectrum ℂ P = {α}` for some `α ≥ 0` and `realSpectrum P ∩ [0, α)` is finite;
3. `P = α • 1 + K - F` for some `α ≥ 0`, positive compact `K`, and positive finite-rank `F` with
   `F ≤ α • 1` and `K ∘L F = 0`. -/
theorem IsPositive.isAbsolutelyNormAttaining_tfae (hH : ¬ FiniteDimensional ℂ H)
    {P : H →L[ℂ] H} (hP : P.IsPositive) :
    List.TFAE
      [IsAbsolutelyNormAttaining P,
       ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} ∧
         (realSpectrum P ∩ Set.Ico 0 α).Finite,
       ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
         F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧
         F ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ K ∘L F = 0 ∧
         P = (α : ℂ) • (1 : H →L[ℂ] H) + K - F] := by
  tfae_have 1 → 2 := an_i_to_ii hH hP
  tfae_have 2 → 3 := fun ⟨_, hα, hess, hfin⟩ ↦ an_ii_to_iii hP hα hess hfin
  tfae_have 3 → 1 := an_iii_to_i
  tfae_finish

/-- A positive operator `P` on an infinite-dimensional complex Hilbert space is absolutely
norm-attaining iff `essentialSpectrum ℂ P = {α}` for some `α ≥ 0` with `realSpectrum P ∩ [0, α)`
finite. -/
theorem IsPositive.isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsAbsolutelyNormAttaining P ↔
      ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} ∧
        (realSpectrum P ∩ Set.Ico 0 α).Finite :=
  (IsPositive.isAbsolutelyNormAttaining_tfae hH hP).out 1 2

/-- A positive operator `P` on an infinite-dimensional complex Hilbert space is absolutely
norm-attaining iff `P = α • 1 + K - F` with `α ≥ 0`, positive compact `K`, positive finite-rank
`F ≤ α • 1`, and `K ∘L F = 0`. -/
theorem IsPositive.isAbsolutelyNormAttaining_iff_exists_compact_sub_finiteRank
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsAbsolutelyNormAttaining P ↔
      ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
        F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧
        F ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ K ∘L F = 0 ∧
        P = (α : ℂ) • (1 : H →L[ℂ] H) + K - F :=
  (IsPositive.isAbsolutelyNormAttaining_tfae hH hP).out 1 3

private lemma am_i_to_ii (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive)
    (hAM : IsAbsolutelyMinimumAttaining P) :
    ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} ∧
      (realSpectrum P ∩ Set.Ioc α ‖P‖).Finite := by
  obtain ⟨α, hα_nn, hα⟩ := essentialSpectrum_eq_singleton_of_isAbsolutelyMinimumAttaining hH hP hAM
  refine ⟨α, hα_nn, hα, ?_⟩
  by_contra hinf
  have hS_inf : (realSpectrum P ∩ Set.Ioc α ‖P‖).Infinite := Set.not_finite.mp hinf
  have hcpct : IsCompact (realSpectrum P ∩ Set.Ici α) :=
    (isCompact_realSpectrum P).inter_right isClosed_Ici
  obtain ⟨β, hβ_mem, hβ_acc⟩ := hS_inf.exists_accPt_of_subset_isCompact hcpct
    (Set.inter_subset_inter_right _ fun _ h ↦ h.1.le)
  have hβ_eq : β = α := accPt_eq_of_essentialSpectrum_singleton hP.isSelfAdjoint hα hβ_mem.1
    Set.inter_subset_left hβ_acc
  rw [hβ_eq] at hβ_acc
  have hex : ∀ hi : ℝ, α < hi → ∃ x ∈ realSpectrum P ∩ Set.Ioc α ‖P‖, x < hi := fun hi hhi ↦ by
    obtain ⟨x, ⟨_, hx_mem⟩, hx_ball⟩ :=
      ((accPt_iff_frequently.mp hβ_acc).and_eventually
        (Metric.ball_mem_nhds α (sub_pos.mpr hhi))).exists
    refine ⟨x, hx_mem, ?_⟩
    have hmem : x ∈ Metric.ball α (hi - α) := hx_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem; linarith
  let Q := {x : ℝ // x ∈ realSpectrum P ∩ Set.Ioc α ‖P‖}
  have hQ0 : ∃ x, x ∈ realSpectrum P ∩ Set.Ioc α ‖P‖ := by
    obtain ⟨x, hx, -⟩ := hex (α + 1) (by linarith); exact ⟨x, hx⟩
  let step (p : Q) : {x : ℝ // x ∈ realSpectrum P ∩ Set.Ioc α ‖P‖ ∧ x < p.1} := by
    have h := hex p.1 p.2.2.1; exact ⟨Classical.choose h, Classical.choose_spec h⟩
  let seq : ℕ → Q := Nat.rec ⟨Classical.choose hQ0, Classical.choose_spec hQ0⟩
    fun _ p ↦ ⟨(step p).1, (step p).2.1⟩
  exact not_exists_strictAnti_realSpectrum_of_isAbsolutelyMinimumAttaining hP hAM
    ⟨fun n ↦ (seq n).1, strictAnti_nat_of_succ_lt fun n ↦ (step (seq n)).2.2,
      fun n ↦ (seq n).2.1⟩

private lemma am_ii_to_iii {P : H →L[ℂ] H} (hP : P.IsPositive)
    {α : ℝ} (hα : 0 ≤ α) (hess : essentialSpectrum ℂ P = {(α : ℂ)})
    (hfin : (realSpectrum P ∩ Set.Ioc α ‖P‖).Finite) :
    ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
      K ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧
      K ∘L F = 0 ∧ P = (α : ℂ) • (1 : H →L[ℂ] H) - K + F := by
  have hPsa := hP.isSelfAdjoint
  have := hPsa.isStarNormal
  let A : H →L[ℂ] H := P - (α : ℂ) • (1 : H →L[ℂ] H)
  have hAsa : IsSelfAdjoint A := hPsa.sub (isSelfAdjoint_real_smul_one α)
  have hA_ess : essentialSpectrum ℂ A = {0} := by
    have heq : A = P + (-α : ℂ) • (1 : H →L[ℂ] H) := by dsimp only [A]; rw [neg_smul]; abel
    rw [heq, essentialSpectrum_add_smul P (-α : ℂ), hess, Set.image_singleton]; simp
  have hA_comp : IsCompactOperator A :=
    isCompactOperator_of_essentialSpectrum_eq_singleton_zero hAsa hA_ess
  let Pr := P.realSpectralPVM hPsa
  let E_neg := Pr.proj (Set.Ico 0 α) measurableSet_Ico
  let E_eq := Pr.proj {α} (measurableSet_singleton α)
  let E_pos := Pr.proj (Set.Ioi α) measurableSet_Ioi
  let K : H →L[ℂ] H := (-A) ∘L E_neg
  let F : H →L[ℂ] H := A ∘L E_pos
  have hK_pos : K.IsPositive := by
    have heq : -A = (α : ℂ) • (1 : H →L[ℂ] H) - P := by dsimp only [A]; abel
    rw [show K = (-A) ∘L E_neg from rfl, heq]
    exact smul_sub_comp_proj_isPositive_of_subset hP measurableSet_Ico fun _ ht ↦ ht.2.le
  have hF_pos : F.IsPositive :=
    sub_smul_comp_proj_isPositive_of_subset hP measurableSet_Ioi fun _ ht ↦ (Set.mem_Ioi.mp ht).le
  have hK_comp : IsCompactOperator K := hA_comp.neg.comp_clm E_neg
  have hfin_Ioi : (realSpectrum P ∩ Set.Ioi α).Finite :=
    hfin.subset fun _ ⟨ht_spec, ht_gt⟩ ↦
      ⟨ht_spec, ht_gt, norm_le_opNorm_of_mem_realSpectrum hP ht_spec⟩
  have hE_pos_fr : (E_pos : H →ₗ[ℂ] H).HasFiniteRange :=
    hasFiniteRange_proj_finset hPsa hess measurableSet_Ioi (Set.notMem_Ioi.mpr le_rfl) hfin_Ioi
  have hF_fr : (F : H →ₗ[ℂ] H).HasFiniteRange := hE_pos_fr.comp_left (A : H →ₗ[ℂ] H)
  have hK_le : K ≤ (α : ℂ) • (1 : H →L[ℂ] H) := by
    have heq : K = ((α : ℂ) • (1 : H →L[ℂ] H) - P) ∘L E_neg := by
      dsimp only [K, A]; ext x; simp [sub_eq_add_neg, add_comm]
    rw [heq]; exact le_smul_one_of_proj_Ico hP hα
  have hKF : K ∘L F = 0 := by
    have hcomm_A : Commute E_neg A := by
      have h1 : Commute E_neg P := by
        dsimp only [E_neg, Pr]; rw [realSpectralPVM_proj P hPsa]
        exact ((P.forall_commute_spectralPVM_proj_iff P).mpr (Commute.refl P) _ _).symm
      exact h1.sub_right (Commute.smul_right (Commute.one_right _) _)
    have hdisj : E_neg ∘L E_pos = 0 := by
      rw [← _root_.ContinuousLinearMap.mul_def]
      exact Pr.proj_mul_eq_zero_of_disjoint measurableSet_Ico measurableSet_Ioi
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2)
    calc K ∘L F = (-A) ∘L (E_neg ∘L A) ∘L E_pos := by simp only [K, F, comp_assoc]
      _ = (-A) ∘L (A ∘L E_neg) ∘L E_pos := by
          rw [show E_neg ∘L A = A ∘L E_neg from hcomm_A.eq]
      _ = (-A) ∘L A ∘L (E_neg ∘L E_pos) := by simp only [comp_assoc]
      _ = 0 := by rw [hdisj, comp_zero, comp_zero]
  have hP_eq : P = (α : ℂ) • (1 : H →L[ℂ] H) - K + F := by
    have hA_eq : A = A ∘L E_neg + A ∘L E_eq + A ∘L E_pos := by
      calc A = A ∘L (1 : H →L[ℂ] H) := (mul_one A).symm
        _ = A ∘L (E_neg + E_eq + E_pos) := by rw [proj_Ico_add_singleton_add_Ioi_eq_one hP hα]
        _ = A ∘L E_neg + A ∘L E_eq + A ∘L E_pos := by simp only [comp_add]
    have hA_eq0 : A ∘L E_eq = 0 := sub_smul_comp_proj_singleton_eq_zero hP α
    have hKA : -K = A ∘L E_neg := by dsimp only [K]; rw [neg_comp, neg_neg]
    calc P = (α : ℂ) • (1 : H →L[ℂ] H) + A := by dsimp only [A]; abel
      _ = (α : ℂ) • (1 : H →L[ℂ] H) + (A ∘L E_neg + A ∘L E_eq + A ∘L E_pos) :=
          congrArg (_ + ·) hA_eq
      _ = (α : ℂ) • (1 : H →L[ℂ] H) - K + F := by
          rw [hA_eq0, add_zero, ← hKA]; dsimp only [F]; abel
  exact ⟨α, K, F, hα, hK_pos, hK_comp, hK_le, hF_pos, hF_fr, hKF, hP_eq⟩

private lemma isMinimumAttaining_of_adjoint_comp_self {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (h : IsMinimumAttaining (T† ∘L T)) : IsMinimumAttaining T := by
  by_cases hE : Nontrivial E
  · rw [isMinimumAttaining_iff] at h ⊢
    obtain ⟨x, hx1, hTx⟩ := h
    refine ⟨x, hx1, ?_⟩
    rw [minimumModulus_adjoint_comp_self T] at hTx
    refine (sq_eq_sq₀ (norm_nonneg _) (minimumModulus_nonneg T)).mp ?_
    have hle : ‖T x‖ ^ 2 ≤ minimumModulus T ^ 2 := calc
      ‖T x‖ ^ 2 = RCLike.re ⟪T x, T x⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) (T x)).symm
      _ = RCLike.re ⟪(T† ∘L T) x, x⟫_𝕜 := by rw [comp_apply, adjoint_inner_left]
      _ ≤ ‖(T† ∘L T) x‖ * ‖x‖ := re_inner_le_norm (𝕜 := 𝕜) _ _
      _ = minimumModulus T ^ 2 := by rw [hTx, hx1, mul_one]
    exact le_antisymm hle
      ((sq_le_sq₀ (minimumModulus_nonneg T) (norm_nonneg _)).mpr
        (minimumModulus_le_norm_apply_of_norm_eq_one T hx1))
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    rw [isMinimumAttaining_iff] at h
    obtain ⟨x, hx1, _⟩ := h
    rw [Subsingleton.elim x 0, norm_zero] at hx1; norm_num at hx1

private lemma am_iii_to_i {P : H →L[ℂ] H}
    (hdec : ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
      K ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧
      K ∘L F = 0 ∧ P = (α : ℂ) • (1 : H →L[ℂ] H) - K + F) :
    IsAbsolutelyMinimumAttaining P := by
  obtain ⟨α, K, F, hα, hK_pos, hK_comp, hK_le, hF_pos, hF_fr, hKF, heqP⟩ := hdec
  rw [heqP, isAbsolutelyMinimumAttaining_iff]
  intro M hMcl hMne
  have : CompleteSpace M := hMcl.completeSpace_coe
  have hntM : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  let A : M →L[ℂ] H := ((α : ℂ) • (1 : H →L[ℂ] H) - K + F) ∘L M.subtypeL
  by_cases hMfin : FiniteDimensional ℂ M
  · exact (isAbsolutelyMinimumAttaining_of_finiteDimensional A).isMinimumAttaining
  · refine isMinimumAttaining_of_adjoint_comp_self (T := A) ?_
    let R : M →L[ℂ] M := A† ∘L A
    have hR_pos : R.IsPositive := isPositive_adjoint_comp_self A
    have hFK : F ∘L K = 0 := by
      have h1 := congrArg adjoint hKF
      rwa [adjoint_comp, hK_pos.isSelfAdjoint.adjoint_eq, hF_pos.isSelfAdjoint.adjoint_eq,
        map_zero] at h1
    have hP_sa : IsSelfAdjoint ((α : ℂ) • (1 : H →L[ℂ] H) - K + F) :=
      ((isSelfAdjoint_real_smul_one α).sub hK_pos.isSelfAdjoint).add hF_pos.isSelfAdjoint
    let K' : H →L[ℂ] H := ((2 * α : ℝ) : ℂ) • K - K ∘L K
    let F' : H →L[ℂ] H := ((2 * α : ℝ) : ℂ) • F + F ∘L F
    have hsq : ((α : ℂ) • (1 : H →L[ℂ] H) - K + F)† ∘L ((α : ℂ) • (1 : H →L[ℂ] H) - K + F) =
        ((α ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - K' + F' := by
      rw [hP_sa.adjoint_eq]
      ext x
      have hKFx : K (F x) = 0 := congrArg (fun T : H →L[ℂ] H ↦ T x) hKF
      have hFKx : F (K x) = 0 := congrArg (fun T : H →L[ℂ] H ↦ T x) hFK
      simp only [K', F', comp_apply, add_apply, sub_apply, smul_apply, one_apply_eq_self,
        map_add, map_sub, map_smul, hKFx, hFKx]
      push_cast
      module
    let KM : M →L[ℂ] M := M.subtypeL† ∘L K' ∘L M.subtypeL
    let FM : M →L[ℂ] M := M.subtypeL† ∘L F' ∘L M.subtypeL
    have hR_eq : R = ((α ^ 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M) - KM + FM := by
      have h1 : R = M.subtypeL† ∘L (((α : ℂ) • (1 : H →L[ℂ] H) - K + F)† ∘L
          ((α : ℂ) • (1 : H →L[ℂ] H) - K + F)) ∘L M.subtypeL := by
        dsimp only [R, A]; rw [adjoint_comp]; rfl
      rw [h1, hsq]
      ext x
      have hMx : (M.subtypeL†) (M.subtypeL x) = x :=
        congrArg (fun T : M →L[ℂ] M ↦ T x) subtypeL_adjoint_comp_subtypeL
      simp only [KM, FM, comp_apply, add_apply, sub_apply, smul_apply, one_apply_eq_self,
        map_add, map_sub, map_smul, hMx]
    have hK'_pos : K'.IsPositive := by
      simpa only [K', Complex.ofReal_mul, Complex.ofReal_ofNat] using
        le_smul_one_of_isPositive_of_le hK_pos hK_le
    have hKM_pos : KM.IsPositive := hK'_pos.adjoint_conj M.subtypeL
    have hKM_comp : IsCompactOperator KM :=
      ((hK_comp.smul ((2 * α : ℝ) : ℂ)).sub (hK_comp.comp_clm K)).comp_clm M.subtypeL |>.clm_comp _
    have hFM_fr : (FM : M →ₗ[ℂ] M).HasFiniteRange :=
      (((hF_fr.smul ((2 * α : ℝ) : ℂ)).add (hF_fr.comp_right (F : H →ₗ[ℂ] H))).comp_right
        (M.subtypeL : M →ₗ[ℂ] H)).comp_left (M.subtypeL† : H →ₗ[ℂ] M)
    obtain ⟨u₀, hu₀1, hFMu₀⟩ := exists_unit_ker_of_hasFiniteRange hMfin hFM_fr
    have hRu₀_le : RCLike.re ⟪R u₀, u₀⟫_ℂ ≤ α ^ 2 := by
      have heq : R u₀ = ((α ^ 2 : ℝ) : ℂ) • u₀ - KM u₀ := by rw [hR_eq]; simp [hFMu₀]
      have huu : (⟪u₀, u₀⟫_ℂ).re = ‖u₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u₀
      rw [heq, inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal,
        RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
      change α ^ 2 * (⟪u₀, u₀⟫_ℂ).re - RCLike.re ⟪KM u₀, u₀⟫_ℂ ≤ α ^ 2
      rw [huu, hu₀1, one_pow, mul_one]
      linarith [hKM_pos.re_inner_nonneg_left u₀]
    have hm_le_inner : ∀ x : M, minimumModulus R * ‖x‖ ^ 2 ≤ RCLike.re ⟪R x, x⟫_ℂ := fun x ↦ by
      rw [IsPositive.minimumModulus_eq_rayleighInf hR_pos]
      exact R.rayleighInf_mul_norm_sq_le_re_inner x
    have hm_le : minimumModulus R ≤ α ^ 2 := by
      have h1 := hm_le_inner u₀
      rw [hu₀1, one_pow, mul_one] at h1
      exact h1.trans hRu₀_le
    have hR_ess : essentialSpectrum ℂ R = {((α ^ 2 : ℝ) : ℂ)} := by
      have h1 : R = ((α ^ 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M) + (FM - KM) := by rw [hR_eq]; abel
      rw [h1, essentialSpectrum_add_of_isCompactOperator _ (hFM_fr.isCompactOperator.sub hKM_comp),
        ← zero_add (((α ^ 2 : ℝ) : ℂ) • (1 : M →L[ℂ] M)),
        essentialSpectrum_add_smul (0 : M →L[ℂ] M) ((α ^ 2 : ℝ) : ℂ),
        essentialSpectrum_zero_of_not_finiteDimensional hMfin, Set.image_singleton, zero_add]
    rw [IsPositive.isMinimumAttaining_iff_ker_sub_minimumModulus_ne_bot hR_pos]
    rcases lt_or_eq_of_le hm_le with hlt | heq
    · have hmem : (minimumModulus R : ℂ) ∈ spectrum ℂ R :=
        IsPositive.minimumModulus_mem_spectrum hR_pos
      have hnot_ess : (minimumModulus R : ℂ) ∉ essentialSpectrum ℂ R := by
        rw [hR_ess, mem_singleton_iff]
        exact fun hcon ↦ hlt.ne (Complex.ofReal_injective hcon)
      exact Submodule.nontrivial_iff_ne_bot.mp
        (nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hR_pos.isSelfAdjoint
          ⟨hmem, hnot_ess⟩)
    · let Q : M →L[ℂ] M := R - (minimumModulus R : ℂ) • (1 : M →L[ℂ] M)
      have hQ_pos : Q.IsPositive := isPositive_def'.mpr
        ⟨hR_pos.isSelfAdjoint.sub (isSelfAdjoint_real_smul_one _), fun x ↦ by
          change 0 ≤ RCLike.re ⟪R x - (minimumModulus R : ℂ) • x, x⟫_ℂ
          have hxx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
          rw [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal,
            RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
          change 0 ≤ RCLike.re ⟪R x, x⟫_ℂ - minimumModulus R * (⟪x, x⟫_ℂ).re
          rw [hxx]
          linarith [hm_le_inner x]⟩
      have hQu₀_inner : RCLike.re ⟪Q u₀, u₀⟫_ℂ = 0 := by
        have h1 := hm_le_inner u₀
        rw [hu₀1, one_pow, mul_one, heq] at h1
        have hreq : RCLike.re ⟪R u₀, u₀⟫_ℂ = minimumModulus R := by
          rw [heq]; exact le_antisymm hRu₀_le h1
        have huu : (⟪u₀, u₀⟫_ℂ).re = ‖u₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u₀
        change RCLike.re ⟪R u₀ - (minimumModulus R : ℂ) • u₀, u₀⟫_ℂ = 0
        rw [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal, RCLike.re_eq_complex_re,
          Complex.re_ofReal_mul]
        change (⟪R u₀, u₀⟫_ℂ).re - minimumModulus R * (⟪u₀, u₀⟫_ℂ).re = 0
        rw [huu, hu₀1, one_pow, mul_one, show (⟪R u₀, u₀⟫_ℂ).re = minimumModulus R from hreq,
          sub_self]
      have hQu₀ : Q u₀ = 0 := eq_zero_of_isPositive_of_re_inner_eq_zero hQ_pos hQu₀_inner
      intro hbot
      have hu₀_ker : u₀ ∈ (R - (minimumModulus R : ℂ) • (1 : M →L[ℂ] M)).ker := hQu₀
      have hu₀0 : u₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hu₀_ker)
      rw [hu₀0, norm_zero] at hu₀1; norm_num at hu₀1

/-- **Spectral and compact/finite-rank characterizations of positive `𝒜ℳ` operators**: on an
infinite-dimensional complex Hilbert space `H`, for a positive operator `P : H →L[ℂ] H`, the
following are equivalent:
1. `P` is absolutely minimum-attaining;
2. `essentialSpectrum ℂ P = {α}` for some `α ≥ 0` and `realSpectrum P ∩ (α, ‖P‖]` is finite;
3. `P = α • 1 - K + F` for some `α ≥ 0`, positive compact `K ≤ α • 1`, and positive finite-rank `F`
   with `K ∘L F = 0`. -/
theorem IsPositive.isAbsolutelyMinimumAttaining_tfae (hH : ¬ FiniteDimensional ℂ H)
    {P : H →L[ℂ] H} (hP : P.IsPositive) :
    List.TFAE
      [IsAbsolutelyMinimumAttaining P,
       ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} ∧
         (realSpectrum P ∩ Set.Ioc α ‖P‖).Finite,
       ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
         K ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧
         K ∘L F = 0 ∧ P = (α : ℂ) • (1 : H →L[ℂ] H) - K + F] := by
  tfae_have 1 → 2 := am_i_to_ii hH hP
  tfae_have 2 → 3 := fun ⟨_, hα, hess, hfin⟩ ↦ am_ii_to_iii hP hα hess hfin
  tfae_have 3 → 1 := am_iii_to_i
  tfae_finish

/-- A positive operator `P` on an infinite-dimensional complex Hilbert space is absolutely
minimum-attaining iff `essentialSpectrum ℂ P = {α}` for some `α ≥ 0` with
`realSpectrum P ∩ (α, ‖P‖]` finite. -/
theorem IsPositive.isAbsolutelyMinimumAttaining_iff_essentialSpectrum_singleton
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsAbsolutelyMinimumAttaining P ↔
      ∃ α : ℝ, 0 ≤ α ∧ essentialSpectrum ℂ P = {(α : ℂ)} ∧
        (realSpectrum P ∩ Set.Ioc α ‖P‖).Finite :=
  (IsPositive.isAbsolutelyMinimumAttaining_tfae hH hP).out 1 2

/-- A positive operator `P` on an infinite-dimensional complex Hilbert space is absolutely
minimum-attaining iff `P = α • 1 - K + F` with `α ≥ 0`, positive compact `K ≤ α • 1`, positive
finite-rank `F`, and `K ∘L F = 0`. -/
theorem IsPositive.isAbsolutelyMinimumAttaining_iff_exists_sub_compact_add_finiteRank
    (hH : ¬ FiniteDimensional ℂ H) {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsAbsolutelyMinimumAttaining P ↔
      ∃ (α : ℝ) (K F : H →L[ℂ] H), 0 ≤ α ∧ K.IsPositive ∧ IsCompactOperator K ∧
        K ≤ (α : ℂ) • (1 : H →L[ℂ] H) ∧ F.IsPositive ∧ (F : H →ₗ[ℂ] H).HasFiniteRange ∧
        K ∘L F = 0 ∧ P = (α : ℂ) • (1 : H →L[ℂ] H) - K + F :=
  (IsPositive.isAbsolutelyMinimumAttaining_tfae hH hP).out 1 3

end PositiveTFAE

/-! ### Section 3: `T† ∘L T` equivalences for `𝒜𝒩` and `𝒜ℳ` -/

section AdjointCompSelf

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma mem_realSpectrum_sq_iff {P : H →L[ℂ] H} (hP : P.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 ∈ realSpectrum (P ∘L P) ↔ t ∈ realSpectrum P := by
  have halg : ∀ r : ℝ, algebraMap ℝ (H →L[ℂ] H) r = (r : ℂ) • (1 : H →L[ℂ] H) := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one,
      Complex.coe_algebraMap]
  have hreal_eq : ∀ A : H →L[ℂ] H, ∀ r : ℝ, r ∈ realSpectrum A ↔ r ∈ spectrum ℝ A := fun A r ↦ by
    rw [mem_realSpectrum_iff, spectrum.mem_iff, spectrum.mem_iff, halg r,
      Algebra.algebraMap_eq_smul_one]
  rw [hreal_eq, hreal_eq, show P ∘L P = P ^ 2 from (sq P).symm,
    ← cfc_pow_id (R := ℝ) P 2 hP.isSelfAdjoint,
    cfc_map_spectrum (f := (· ^ 2 : ℝ → ℝ)) P hP.isSelfAdjoint]
  constructor
  · rintro ⟨s, hs_spec, hs_sq⟩
    have hs0 : 0 ≤ s := realSpectrum_nonneg_of_isPositive' hP ((hreal_eq P s).mpr hs_spec)
    rwa [← (sq_eq_sq₀ hs0 ht).mp hs_sq]
  · intro hmem; exact ⟨t, hmem, rfl⟩

private lemma mem_realEssentialSpectrum_sq_iff {P : H →L[ℂ] H} (hP : P.IsPositive)
    {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 ∈ realEssentialSpectrum (P ∘L P) ↔ t ∈ realEssentialSpectrum P := by
  have hfac : P ∘L P - (t ^ 2 : ℂ) • (1 : H →L[ℂ] H) =
      (P - (t : ℂ) • (1 : H →L[ℂ] H)) ∘L (P + (t : ℂ) • (1 : H →L[ℂ] H)) := by
    ext x
    simp only [sub_apply, comp_apply, add_apply, smul_apply, one_apply_eq_self, map_add,
      map_smul, smul_sub, smul_smul, ← sq]
    module
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sq, mul_zero, mem_realEssentialSpectrum_iff, Complex.ofReal_zero,
      mem_essentialSpectrum_iff, zero_smul, sub_zero, not_iff_not]
    constructor
    · intro hF
      have hker_le : (P : H →ₗ[ℂ] H).ker ≤ (P ∘L P : H →ₗ[ℂ] H).ker := fun x hx ↦ by
        simp only [LinearMap.mem_ker, coe_coe, comp_apply] at hx ⊢; rw [hx, map_zero]
      have hrng_le : (P ∘L P : H →ₗ[ℂ] H).range ≤ (P : H →ₗ[ℂ] H).range := by
        rintro _ ⟨x, rfl⟩; exact ⟨P x, rfl⟩
      have : FiniteDimensional ℂ (P ∘L P : H →ₗ[ℂ] H).ker := hF.finite_ker
      exact IsFredholm.of_finite_ker_coker P (Submodule.finiteDimensional_of_le hker_le)
        (hF.finite_coker.of_le hrng_le)
    · intro hF; exact hF.comp hF
  · have hunit : IsUnit (P + (t : ℂ) • (1 : H →L[ℂ] H)) := by
      have hneg : (-t : ℝ) ∉ realSpectrum P := fun h ↦
        not_lt.mpr (realSpectrum_nonneg_of_isPositive' hP h) (by linarith)
      rw [mem_realSpectrum_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hneg
      have heq : ((-t : ℝ) : ℂ) • (1 : H →L[ℂ] H) - P = -(P + (t : ℂ) • (1 : H →L[ℂ] H)) := by
        rw [Complex.ofReal_neg, neg_smul]; abel
      rw [← IsUnit.neg_iff, ← heq]; exact hneg
    rw [mem_realEssentialSpectrum_iff, mem_realEssentialSpectrum_iff,
      mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, Complex.ofReal_pow, hfac,
      not_iff_not]
    exact hunit.isBrowder.isFredholm.comp_iff_left

private lemma essentialSpectrum_sq_singleton_iff {P : H →L[ℂ] H} (hP : P.IsPositive)
    {α : ℝ} (hα : 0 ≤ α) :
    essentialSpectrum ℂ (P ∘L P) = {((α ^ 2 : ℝ) : ℂ)} ↔ essentialSpectrum ℂ P = {(α : ℂ)} := by
  have hP2 : (P ∘L P).IsPositive := isPositive_comp_self_of_isPositive hP
  rw [← ofReal_image_realEssentialSpectrum hP2.isSelfAdjoint,
    ← ofReal_image_realEssentialSpectrum hP.isSelfAdjoint]
  have hiff : ∀ S : Set ℝ, ∀ a : ℝ,
      Complex.ofReal '' S = {(a : ℂ)} ↔ S = {a} := fun S a ↦ by
    rw [← Set.image_singleton (f := Complex.ofReal)]
    exact Set.image_eq_image Complex.ofReal_injective
  rw [hiff, hiff]
  constructor
  · intro h
    ext t
    by_cases ht : 0 ≤ t
    · rw [← mem_realEssentialSpectrum_sq_iff hP ht, h, mem_singleton_iff, sq_eq_sq₀ ht hα,
        mem_singleton_iff]
    · exact iff_of_false (fun hm ↦ ht (realSpectrum_nonneg_of_isPositive' hP
        (realEssentialSpectrum_subset_realSpectrum P hm))) (fun hm ↦ ht (hm ▸ hα))
  · intro h
    ext s
    by_cases hs : 0 ≤ s
    · rw [← Real.sq_sqrt hs, mem_realEssentialSpectrum_sq_iff hP (Real.sqrt_nonneg s), h,
        mem_singleton_iff, mem_singleton_iff]
      exact (sq_eq_sq₀ (Real.sqrt_nonneg s) hα).symm
    · exact iff_of_false (fun hm ↦ hs (realSpectrum_nonneg_of_isPositive' hP2
        (realEssentialSpectrum_subset_realSpectrum (P ∘L P) hm))) (fun hm ↦ hs (hm ▸ sq_nonneg α))

private lemma isPositive_isAbsolutelyNormAttaining_sq_iff {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsAbsolutelyNormAttaining (P ∘L P) ↔ IsAbsolutelyNormAttaining P := by
  by_cases hH : FiniteDimensional ℂ H
  · exact ⟨fun _ ↦ isAbsolutelyNormAttaining_of_finiteDimensional P,
      fun _ ↦ isAbsolutelyNormAttaining_of_finiteDimensional (P ∘L P)⟩
  · have hP2 : (P ∘L P).IsPositive := isPositive_comp_self_of_isPositive hP
    rw [IsPositive.isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton hH hP,
      IsPositive.isAbsolutelyNormAttaining_iff_essentialSpectrum_singleton hH hP2]
    constructor
    · rintro ⟨α', hα', hess', hfin'⟩
      let α : ℝ := Real.sqrt α'
      have hα : 0 ≤ α := Real.sqrt_nonneg α'
      have hα_sq : α ^ 2 = α' := Real.sq_sqrt hα'
      refine ⟨α, hα, (essentialSpectrum_sq_singleton_iff hP hα).mp (by simpa [hα_sq] using hess'),
        (hfin'.image Real.sqrt).subset fun t ⟨ht_spec, ht0, ht_lt⟩ ↦ ?_⟩
      refine ⟨t ^ 2, ⟨(mem_realSpectrum_sq_iff hP ht0).mpr ht_spec, sq_nonneg t, ?_⟩,
        Real.sqrt_sq ht0⟩
      rw [← hα_sq]; exact (sq_lt_sq₀ ht0 hα).mpr ht_lt
    · rintro ⟨α, hα, hess, hfin⟩
      refine ⟨α ^ 2, sq_nonneg α, (essentialSpectrum_sq_singleton_iff hP hα).mpr hess,
        (hfin.image (· ^ 2)).subset fun s ⟨hs_spec, hs0, hs_lt⟩ ↦ ?_⟩
      refine ⟨Real.sqrt s, ⟨(mem_realSpectrum_sq_iff hP (Real.sqrt_nonneg s)).mp
        (by simpa [Real.sq_sqrt hs0] using hs_spec), Real.sqrt_nonneg s, ?_⟩,
        Real.sq_sqrt hs0⟩
      exact (sq_lt_sq₀ (Real.sqrt_nonneg s) hα).mp (by simpa [Real.sq_sqrt hs0] using hs_lt)

private lemma isPositive_isAbsolutelyMinimumAttaining_sq_iff {P : H →L[ℂ] H} (hP : P.IsPositive) :
    IsAbsolutelyMinimumAttaining (P ∘L P) ↔ IsAbsolutelyMinimumAttaining P := by
  by_cases hH : FiniteDimensional ℂ H
  · exact ⟨fun _ ↦ isAbsolutelyMinimumAttaining_of_finiteDimensional P,
      fun _ ↦ isAbsolutelyMinimumAttaining_of_finiteDimensional (P ∘L P)⟩
  · have hP2 : (P ∘L P).IsPositive := isPositive_comp_self_of_isPositive hP
    have hnorm_eq : ‖P ∘L P‖ = ‖P‖ ^ 2 := by
      have h1 := norm_adjoint_comp_self P; rwa [hP.isSelfAdjoint.adjoint_eq, ← sq] at h1
    rw [IsPositive.isAbsolutelyMinimumAttaining_iff_essentialSpectrum_singleton hH hP,
      IsPositive.isAbsolutelyMinimumAttaining_iff_essentialSpectrum_singleton hH hP2]
    constructor
    · rintro ⟨α', hα', hess', hfin'⟩
      let α : ℝ := Real.sqrt α'
      have hα : 0 ≤ α := Real.sqrt_nonneg α'
      have hα_sq : α ^ 2 = α' := Real.sq_sqrt hα'
      refine ⟨α, hα, (essentialSpectrum_sq_singleton_iff hP hα).mp (by simpa [hα_sq] using hess'),
        (hfin'.image Real.sqrt).subset fun t ⟨ht_spec, ht_gt, ht_le⟩ ↦ ?_⟩
      have ht0 : 0 ≤ t := hα.trans ht_gt.le
      refine ⟨t ^ 2, ⟨(mem_realSpectrum_sq_iff hP ht0).mpr ht_spec, ?_, ?_⟩, Real.sqrt_sq ht0⟩
      · rw [← hα_sq]; exact (sq_lt_sq₀ hα ht0).mpr ht_gt
      · rw [hnorm_eq]; exact pow_le_pow_left₀ ht0 ht_le 2
    · rintro ⟨α, hα, hess, hfin⟩
      refine ⟨α ^ 2, sq_nonneg α, (essentialSpectrum_sq_singleton_iff hP hα).mpr hess,
        (hfin.image (· ^ 2)).subset fun s ⟨hs_spec, hs_gt, hs_le⟩ ↦ ?_⟩
      have hs0 : 0 ≤ s := (sq_nonneg α).trans hs_gt.le
      refine ⟨Real.sqrt s, ⟨(mem_realSpectrum_sq_iff hP (Real.sqrt_nonneg s)).mp
        (by simpa [Real.sq_sqrt hs0] using hs_spec), ?_, ?_⟩, Real.sq_sqrt hs0⟩
      · exact (sq_lt_sq₀ hα (Real.sqrt_nonneg s)).mp (by simpa [Real.sq_sqrt hs0] using hs_gt)
      · rw [hnorm_eq] at hs_le
        exact (sq_le_sq₀ (Real.sqrt_nonneg s) (norm_nonneg P)).mp
          (by simpa [Real.sq_sqrt hs0] using hs_le)

/-- A bounded operator `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces is absolutely
norm-attaining iff `T† ∘L T` is absolutely norm-attaining. -/
theorem isAbsolutelyNormAttaining_adjoint_comp_self_iff (T : H₁ →L[ℂ] H₂) :
    IsAbsolutelyNormAttaining (T† ∘L T) ↔ IsAbsolutelyNormAttaining T := by
  rw [← isAbsolutelyNormAttaining_modulus_iff T, ← T.modulus_comp_modulus]
  exact isPositive_isAbsolutelyNormAttaining_sq_iff T.isPositive_modulus

/-- A bounded operator `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces is absolutely
minimum-attaining iff `T† ∘L T` is absolutely minimum-attaining. -/
theorem isAbsolutelyMinimumAttaining_adjoint_comp_self_iff (T : H₁ →L[ℂ] H₂) :
    IsAbsolutelyMinimumAttaining (T† ∘L T) ↔ IsAbsolutelyMinimumAttaining T := by
  rw [← isAbsolutelyMinimumAttaining_modulus_iff T, ← T.modulus_comp_modulus]
  exact isPositive_isAbsolutelyMinimumAttaining_sq_iff T.isPositive_modulus

end AdjointCompSelf

end ContinuousLinearMap

/-! ### Section 4: Bala--Golla duality for invertible operators -/

section InvertibleDuality

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private lemma isMinimumAttaining_comp_subtype_iff_symm_isNormAttaining
    (e : E ≃L[𝕜] F) {N : Submodule 𝕜 E} (hN : N ≠ ⊥) :
    ContinuousLinearMap.IsMinimumAttaining ((e : E →L[𝕜] F) ∘L N.subtypeL) ↔
      ContinuousLinearMap.IsNormAttaining
        ((e.symm : F →L[𝕜] E) ∘L (N.map (e : E →ₗ[𝕜] F)).subtypeL) := by
  let M : Submodule 𝕜 F := N.map (e : E →ₗ[𝕜] F)
  have hMne : M ≠ ⊥ := by
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    exact fun hbot ↦ hx0 (e.injective (by
      have he0 : e x = 0 := (Submodule.mem_bot 𝕜).mp (hbot ▸ ⟨x, hxN, rfl⟩)
      rwa [map_zero]))
  have hntN : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
  have hntM : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
  let T_N : N →L[𝕜] F := (e : E →L[𝕜] F) ∘L N.subtypeL
  let S_M : M →L[𝕜] E := (e.symm : F →L[𝕜] E) ∘L M.subtypeL
  have hS_ne : S_M ≠ 0 := by
    obtain ⟨y, hy0⟩ := exists_ne (0 : M)
    intro h0
    have h1 := DFunLike.congr_fun h0 y
    simp only [S_M, comp_apply, Submodule.subtypeL_apply, zero_apply] at h1
    exact hy0 (Subtype.ext (e.symm.injective (h1.trans (map_zero _).symm)))
  have hS_pos : 0 < ‖S_M‖ := norm_pos_iff.mpr hS_ne
  have hm_ge : ‖S_M‖⁻¹ ≤ ContinuousLinearMap.minimumModulus T_N := by
    rw [ContinuousLinearMap.le_minimumModulus_iff]; intro x
    have hS' := S_M.le_opNorm ⟨e (x : E), ⟨(x : E), x.2, rfl⟩⟩
    have hS_app : S_M ⟨e (x : E), ⟨(x : E), x.2, rfl⟩⟩ = (x : E) := e.symm_apply_apply _
    rw [hS_app] at hS'
    exact (inv_mul_le_iff₀ hS_pos).mpr hS'
  have hm_pos : 0 < ContinuousLinearMap.minimumModulus T_N := (inv_pos.mpr hS_pos).trans_le hm_ge
  have hm_eq : ContinuousLinearMap.minimumModulus T_N = ‖S_M‖⁻¹ := by
    refine le_antisymm ?_ hm_ge
    rw [le_inv_comm₀ hm_pos hS_pos]
    refine opNorm_le_bound _ (inv_nonneg.mpr (ContinuousLinearMap.minimumModulus_nonneg T_N))
      fun y ↦ ?_
    obtain ⟨x, hxN, hxy⟩ := y.2
    have h1 := ContinuousLinearMap.minimumModulus_mul_norm_le_norm_apply T_N ⟨x, hxN⟩
    have h2 : T_N ⟨x, hxN⟩ = (y : F) := hxy
    have h3 : S_M y = x := by change e.symm (y : F) = x; rw [← hxy]; exact e.symm_apply_apply x
    have hnorm_eq : ‖S_M y‖ = ‖(⟨x, hxN⟩ : N)‖ := by rw [h3]; rfl
    rw [h2] at h1
    rw [hnorm_eq, inv_mul_eq_div]
    exact (le_div_iff₀' hm_pos).mpr h1
  rw [ContinuousLinearMap.isMinimumAttaining_iff,
    ContinuousLinearMap.isNormAttaining_iff_exists_norm_eq_one]
  constructor
  · rintro ⟨x, hx1, hTx⟩
    let y₀ : M := ⟨T_N x, ⟨(x : E), x.2, rfl⟩⟩
    have hy₀_norm : ‖y₀‖ = ContinuousLinearMap.minimumModulus T_N := hTx
    have hy₀_pos : 0 < ‖y₀‖ := hy₀_norm ▸ hm_pos
    let y : M := ((‖y₀‖⁻¹ : ℝ) : 𝕜) • y₀
    have hy1 : ‖y‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y₀)),
        inv_mul_cancel₀ hy₀_pos.ne']
    have hSy : S_M y = ((‖y₀‖⁻¹ : ℝ) : 𝕜) • (x : E) := by
      change e.symm (((‖y₀‖⁻¹ : ℝ) : 𝕜) • e (x : E)) = _
      rw [map_smul, e.symm_apply_apply]
    refine ⟨y, hy1, ?_⟩
    rw [hSy, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y₀)),
      Submodule.norm_coe, hx1, mul_one, hy₀_norm, hm_eq, inv_inv]
  · rintro ⟨y, hy1, hSy⟩
    obtain ⟨z, hzN, hzy⟩ := y.2
    have hSz : S_M y = z := by
      change e.symm (y : F) = z; rw [← hzy]; exact e.symm_apply_apply z
    let x₀ : N := ⟨z, hzN⟩
    have hx₀_norm : ‖x₀‖ = ‖S_M‖ := by change ‖z‖ = ‖S_M‖; rw [← hSz, hSy]
    have hx₀_pos : 0 < ‖x₀‖ := hx₀_norm ▸ hS_pos
    let x : N := ((‖x₀‖⁻¹ : ℝ) : 𝕜) • x₀
    have hx1 : ‖x‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x₀)),
        inv_mul_cancel₀ hx₀_pos.ne']
    have hTx : T_N x = ((‖x₀‖⁻¹ : ℝ) : 𝕜) • (y : F) := by
      change (e : E →L[𝕜] F) (((‖x₀‖⁻¹ : ℝ) : 𝕜) • z) = _
      rw [map_smul, show (e : E →L[𝕜] F) z = (y : F) from hzy]
    refine ⟨x, hx1, ?_⟩
    rw [hTx, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x₀)),
      Submodule.norm_coe, hy1, mul_one, hx₀_norm, hm_eq]

/-- **Bala--Golla duality for continuous linear equivalences**: a continuous linear equivalence `e`
is absolutely minimum-attaining iff `e.symm` is absolutely norm-attaining. -/
theorem ContinuousLinearEquiv.isAbsolutelyMinimumAttaining_iff_symm_isAbsolutelyNormAttaining
    (e : E ≃L[𝕜] F) :
    ContinuousLinearMap.IsAbsolutelyMinimumAttaining (e : E →L[𝕜] F) ↔
      ContinuousLinearMap.IsAbsolutelyNormAttaining (e.symm : F →L[𝕜] E) := by
  rw [ContinuousLinearMap.isAbsolutelyMinimumAttaining_iff,
    ContinuousLinearMap.isAbsolutelyNormAttaining_iff]
  constructor
  · intro hAM M hMcl hMne
    let N : Submodule 𝕜 E := M.map (e.symm : F →ₗ[𝕜] E)
    have hNcl : IsClosed (N : Set E) := by
      have heq : (N : Set E) = e ⁻¹' (M : Set F) := by
        ext x; simp only [N, SetLike.mem_coe, Submodule.mem_map, mem_preimage]
        exact ⟨fun ⟨y, hyM, hyx⟩ ↦ by simpa [← hyx] using hyM,
          fun hxM ↦ ⟨e x, hxM, e.symm_apply_apply x⟩⟩
      rw [heq]; exact hMcl.preimage e.continuous
    have hNne : N ≠ ⊥ := by
      obtain ⟨y, hyM, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMne
      exact fun hbot ↦ hy0 (e.symm.injective (by
        have h1 : e.symm y = 0 := (Submodule.mem_bot 𝕜).mp (hbot ▸ ⟨y, hyM, rfl⟩)
        rwa [map_zero]))
    have hM_eq : N.map (e : E →ₗ[𝕜] F) = M := by
      ext y; simp only [N, Submodule.mem_map]
      exact ⟨fun ⟨x, ⟨y', hy'M, hy'x⟩, hxy⟩ ↦ by
        rw [← hxy, ← hy'x]; simpa using hy'M,
        fun hyM ↦ ⟨e.symm y, ⟨y, hyM, rfl⟩, by simp⟩⟩
    have h1 := (isMinimumAttaining_comp_subtype_iff_symm_isNormAttaining e hNne).mp
      (hAM N hNcl hNne)
    rwa [hM_eq] at h1
  · intro hAN N hNcl hNne
    let M : Submodule 𝕜 F := N.map (e : E →ₗ[𝕜] F)
    have hMcl : IsClosed (M : Set F) := by
      have heq : (M : Set F) = e.symm ⁻¹' (N : Set E) := by
        ext y; simp only [M, SetLike.mem_coe, Submodule.mem_map, mem_preimage]
        exact ⟨fun ⟨x, hxN, hxy⟩ ↦ by simpa [← hxy] using hxN,
          fun hyN ↦ ⟨e.symm y, hyN, e.apply_symm_apply y⟩⟩
      rw [heq]; exact hNcl.preimage e.symm.continuous
    have hMne : M ≠ ⊥ := by
      obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNne
      exact fun hbot ↦ hx0 (e.injective (by
        have h1 : e x = 0 := (Submodule.mem_bot 𝕜).mp (hbot ▸ ⟨x, hxN, rfl⟩)
        rwa [map_zero]))
    exact (isMinimumAttaining_comp_subtype_iff_symm_isNormAttaining e hNne).mpr (hAN M hMcl hMne)

/-- **Bala--Golla duality for continuous linear equivalences** (symmetric direction): `e` is
absolutely norm-attaining iff `e.symm` is absolutely minimum-attaining. -/
theorem ContinuousLinearEquiv.isAbsolutelyNormAttaining_iff_symm_isAbsolutelyMinimumAttaining
    (e : E ≃L[𝕜] F) :
    ContinuousLinearMap.IsAbsolutelyNormAttaining (e : E →L[𝕜] F) ↔
      ContinuousLinearMap.IsAbsolutelyMinimumAttaining (e.symm : F →L[𝕜] E) :=
  (ContinuousLinearEquiv.isAbsolutelyMinimumAttaining_iff_symm_isAbsolutelyNormAttaining
    e.symm).symm

/-- **Bala--Golla duality for invertible operators**: a unit `u : (E →L[𝕜] E)ˣ` is absolutely
minimum-attaining iff `↑u⁻¹` is absolutely norm-attaining. -/
theorem Units.isAbsolutelyMinimumAttaining_iff_inv_isAbsolutelyNormAttaining
    (u : (E →L[𝕜] E)ˣ) :
    ContinuousLinearMap.IsAbsolutelyMinimumAttaining (u : E →L[𝕜] E) ↔
      ContinuousLinearMap.IsAbsolutelyNormAttaining (↑u⁻¹ : E →L[𝕜] E) := by
  let e : E ≃L[𝕜] E :=
    { (u : E →L[𝕜] E).toLinearMap with
      invFun := (↑u⁻¹ : E →L[𝕜] E)
      left_inv := fun x ↦ DFunLike.congr_fun u.inv_val x
      right_inv := fun x ↦ DFunLike.congr_fun u.val_inv x
      continuous_toFun := (u : E →L[𝕜] E).continuous
      continuous_invFun := (↑u⁻¹ : E →L[𝕜] E).continuous }
  have he_coe : (e : E →L[𝕜] E) = (u : E →L[𝕜] E) := by ext x; rfl
  have he_symm : (e.symm : E →L[𝕜] E) = (↑u⁻¹ : E →L[𝕜] E) := by ext x; rfl
  rw [← he_coe, ← he_symm]
  exact ContinuousLinearEquiv.isAbsolutelyMinimumAttaining_iff_symm_isAbsolutelyNormAttaining e

/-- **Bala--Golla duality for invertible operators** (symmetric direction): a unit
`u : (E →L[𝕜] E)ˣ` is absolutely norm-attaining iff `↑u⁻¹` is absolutely minimum-attaining. -/
theorem Units.isAbsolutelyNormAttaining_iff_inv_isAbsolutelyMinimumAttaining
    (u : (E →L[𝕜] E)ˣ) :
    ContinuousLinearMap.IsAbsolutelyNormAttaining (u : E →L[𝕜] E) ↔
      ContinuousLinearMap.IsAbsolutelyMinimumAttaining (↑u⁻¹ : E →L[𝕜] E) := by
  simpa using (Units.isAbsolutelyMinimumAttaining_iff_inv_isAbsolutelyNormAttaining u⁻¹).symm

end InvertibleDuality

end PaperLib
