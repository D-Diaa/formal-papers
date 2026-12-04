/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.DacorognaMoser
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lusin
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measurable Jacobian Approximation for Diffeomorphisms on Bounded Domains

This module extends the smooth Dacorogna–Moser theorem
(`PaperLib.Analysis.Calculus.DacorognaMoser`) to integrable positive densities
$f \in L^1(\Omega)$ on bounded connected open sets $\Omega \subseteq \mathbb{R}^n$, approximating
prescribed Jacobian determinants in $L^1$ by smooth diffeomorphisms matching the identity (or a
given orientation-preserving diffeomorphism) outside a compact subset of $\Omega$.

## Main declarations

* `exists_diffeomorph_abs_det_fderiv_sub_lt`: measurable $L^1$ Jacobian approximation by smooth
  diffeomorphisms fixing points outside a compact subset of $\Omega$.
* `exists_openPartialHomeomorph_abs_det_fderiv_sub_lt`: extension to orientation-preserving
  diffeomorphisms between bounded domains $\Omega$ and $\Omega'$.
* `not_exists_diffeomorph_det_fderiv_eq_of_integral_ne`,
  `not_exists_diffeomorph_abs_det_fderiv_sub_lt_witness`,
  `not_exists_openPartialHomeomorph_abs_det_fderiv_sub_lt_neg_witness`: necessity counterexamples
  for the integral equality and orientation-preservation hypotheses.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution Manifold NNReal

section MeasurableJacobian

private theorem exists_contDiff_unit_integral_subset_isOpen' {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ U ∧ (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x = 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let ρ : ContDiffBump x₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  refine ⟨ρ.normed volume, ρ.contDiff_normed, ρ.hasCompactSupport_normed, fun y hy ↦ ?_,
    ρ.nonneg_normed, ρ.integral_normed⟩
  rw [ρ.tsupport_normed_eq] at hy
  exact hball ((mem_closedBall.1 hy).trans_lt (by dsimp only [ρ]; linarith))

private theorem open_diff_compact_nonempty {k : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : (Ω \ K).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h_empty
  have hcl : IsClosed Ω := (Subset.antisymm h_empty hKΩ) ▸ hK.isClosed
  have huniv : Ω = Set.univ := (isClopen_iff.1 ⟨hcl, hΩ⟩).resolve_left hΩne.ne_empty
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  let x : EuclideanSpace ℝ (Fin (k + 1)) := (max R 0 + 1) • EuclideanSpace.single 0 1
  have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) R := hR (huniv ▸ mem_univ x)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at hx
  linarith [le_max_left R 0]

private theorem exists_compact_lusin_pos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_intOn : IntegrableOn f Ω)
    (hf_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
      ContinuousOn f K ∧ ∀ x ∈ K, 0 < f x := by
  classical
  have hN0 : volume {x ∈ Ω | f x ≤ 0} = 0 := by
    have hae : ∀ᵐ x, x ∈ Ω → 0 < f x := (ae_restrict_iff' hΩ.measurableSet).1 hf_pos
    rw [ae_iff] at hae; simpa [not_imp, not_lt] using hae
  let N₀ := toMeasurable volume {x ∈ Ω | f x ≤ 0}
  have hN₀m : volume N₀ = 0 := (measure_toMeasurable _).trans hN0
  let s := Ω \ N₀
  have hs_meas : MeasurableSet s := hΩ.measurableSet.diff (measurableSet_toMeasurable _ _)
  have hs_lt : volume s ≠ ⊤ :=
    ne_top_of_le_ne_top hΩb.measure_lt_top.ne (measure_mono sdiff_subset)
  obtain ⟨K, hKs, hKcl, hKvol, hKcont⟩ :=
    (hf_intOn.integrable_indicator hΩ.measurableSet).aestronglyMeasurable
      |>.exists_isClosed_measure_sdiff_lt_continuousOn hs_meas.nullMeasurableSet hs_lt
        (ENNReal.ofReal_pos.2 hε).ne'
  have hKΩ : K ⊆ Ω := hKs.trans sdiff_subset
  refine ⟨K, hKΩ, hKcl.closure_eq ▸ (hΩb.subset hKΩ).isCompact_closure, ?_,
    hKcont.congr fun x hx ↦ (indicator_of_mem (hKΩ hx) f).symm, fun x hx ↦ by_contra fun hle ↦
      (hKs hx).2 (subset_toMeasurable _ _ ⟨hKΩ hx, not_lt.1 hle⟩)⟩
  have hsub : Ω \ K ⊆ (s \ K) ∪ N₀ := fun x hx ↦
    if hN : x ∈ N₀ then Or.inr hN else Or.inl ⟨⟨hx.1, hN⟩, hx.2⟩
  calc volume (Ω \ K) ≤ volume ((s \ K) ∪ N₀) := measure_mono hsub
    _ ≤ volume (s \ K) + volume N₀ := measure_union_le _ _
    _ < ENNReal.ofReal ε := by rwa [hN₀m, add_zero]

private theorem volume_real_ball_fin_one :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  simp only [pow_one, Nat.cast_one, ENNReal.ofReal_one, one_mul]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [show √Real.pi / (1 / 2 * √Real.pi) = 2 by field_simp [hpi],
    ENNReal.toReal_ofReal (by norm_num)]

/-- **Measurable Jacobian approximation.** Let `Ω ⊆ EuclideanSpace ℝ (Fin n)` be open,
bounded, and preconnected, and let `f ∈ L¹(Ω)` satisfy `f > 0` a.e. and
`∫ x in Ω, f x = volume.real Ω`. Then for any `ε > 0`, there exist a compact subset `K ⊆ Ω` with
`volume (Ω \ K) < ENNReal.ofReal ε`, a compact subset `K₀ ⊆ Ω`, and an orientation-preserving
`C^∞`-diffeomorphism `Ψ` fixing points outside `K₀` (hence `Ψ '' Ω = Ω`) such that
`|LinearMap.det (fderiv ℝ Ψ x : E →ₗ[ℝ] _) - f x| < ε * f x` for all `x ∈ K`. -/
theorem exists_diffeomorph_abs_det_fderiv_sub_lt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsPreconnected Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_intOn : IntegrableOn f Ω) (hf_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < f x)
    (hf_int : ∫ x in Ω, f x = volume.real Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
      ∃ K₀ ⊆ Ω, IsCompact K₀ ∧
        ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
          (∀ x ∉ K₀, Ψ x = x) ∧ Ψ '' Ω = Ω ∧
          (∀ x ∈ Ω, 0 < LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) ∧
          ∀ x ∈ K, |LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) - f x| <
            ε * f x := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · refine ⟨∅, Subset.rfl, isCompact_empty, by simp [ENNReal.ofReal_pos.2 hε],
      ∅, Subset.rfl, isCompact_empty, Diffeomorph.refl _ _ ∞, fun _ _ ↦ rfl, image_empty _,
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  cases n with
  | zero =>
    have hΩu : Ω = Set.univ := Subsingleton.eq_univ_of_nonempty hΩne
    have hf0 : f 0 = 1 := by
      have hconst : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
      rw [hΩu, hconst, setIntegral_univ, ← setIntegral_univ, setIntegral_const, Measure.real_def,
        TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty] at hf_int
      simpa [Measure.real_def, TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty] using hf_int
    have hid : ⇑(Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin 0)) ∞) = id := rfl
    refine ⟨Set.univ, hΩu.symm.subset, Set.subsingleton_of_subsingleton.isCompact,
      by simp [hΩu, ENNReal.ofReal_pos.2 hε], ∅, empty_subset _, isCompact_empty,
      Diffeomorph.refl _ _ ∞, fun _ _ ↦ rfl, by simp [hΩu], fun x _ ↦ by rw [hid, fderiv_id]; simp,
      fun x _ ↦ by rw [Subsingleton.elim x 0, hf0, hid, fderiv_id]; simpa using hε⟩
  | succ k =>
    obtain ⟨K, hKΩ, hKcpt, hKvol, hKcont, hKpos⟩ :=
      exists_compact_lusin_pos hΩ hΩb hf_intOn hf_pos hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · refine ⟨∅, empty_subset _, isCompact_empty, hKvol, ∅, empty_subset _, isCompact_empty,
        Diffeomorph.refl _ _ ∞, fun _ _ ↦ rfl, by simp, fun _ _ ↦ by simp [fderiv_id],
        fun _ h ↦ h.elim⟩
    obtain ⟨x_min, hx_minK, hmin⟩ := hKcpt.exists_isMinOn hKne hKcont
    obtain ⟨x_max, hx_maxK, hmax⟩ := hKcpt.exists_isMaxOn hKne hKcont
    let m : ℝ := f x_min; let M : ℝ := f x_max
    have hm : 0 < m := hKpos x_min hx_minK
    have hMpos : 0 < M := hm.trans_le (hmax hx_minK)
    have hDiff_ne : (Ω \ K).Nonempty := open_diff_compact_nonempty hΩ hΩne hΩb hKcpt hKΩ
    have hDiff_open : IsOpen (Ω \ K) := hΩ.sdiff hKcpt.isClosed
    have hDiff_pos : 0 < ∫ x in Ω \ K, f x := by
      have hae_pos := ae_restrict_of_ae_restrict_of_subset (sdiff_subset : Ω \ K ⊆ Ω) hf_pos
      have hnn : 0 ≤ᵐ[volume.restrict (Ω \ K)] f := hae_pos.mono fun _ h ↦ h.le
      by_contra h0
      have h0' : ∫ x in Ω \ K, f x = 0 := le_antisymm (not_lt.1 h0) (integral_nonneg_of_ae hnn)
      have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn (hf_intOn.mono_set sdiff_subset)).1 h0'
      have hfalse : ∀ᵐ x ∂volume.restrict (Ω \ K), False :=
        (hae_pos.and hae0).mono fun x ⟨hp, hz⟩ ↦ hp.ne' hz
      exact (hDiff_open.measure_pos volume hDiff_ne).ne' (by simpa using ae_iff.1 hfalse)
    have hsplit : ∫ x in Ω, f x = (∫ x in K, f x) + ∫ x in Ω \ K, f x := by
      rw [← union_sdiff_cancel hKΩ, setIntegral_union disjoint_sdiff_self_right
        hDiff_open.measurableSet (hf_intOn.mono_set hKΩ) (hf_intOn.mono_set sdiff_subset),
        union_sdiff_cancel hKΩ]
    let Δ : ℝ := volume.real Ω - ∫ x in K, f x
    have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
    let δ : ℝ := Δ / (2 * M)
    have hδ : 0 < δ := by positivity
    have h2Mδ : 2 * M * δ = Δ := by dsimp only [δ]; field_simp
    obtain ⟨L₁, hL₁cpt, _, hKL₁, hL₁Ω⟩ := exists_compact_closed_between hKcpt hΩ hKΩ
    obtain ⟨U, hKU, hUopen, hUvol⟩ := hKcpt.exists_isOpen_lt_add (μ := volume)
      (ENNReal.ofReal_pos.2 hδ).ne'
    let Ω' : Set (EuclideanSpace ℝ (Fin (k + 1))) := U ∩ interior L₁
    have hΩ'open : IsOpen Ω' := hUopen.inter isOpen_interior
    have hKΩ' : K ⊆ Ω' := subset_inter hKU hKL₁
    have hclΩ'L₁ : closure Ω' ⊆ L₁ :=
      closure_minimal (inter_subset_right.trans interior_subset) hL₁cpt.isClosed
    have hclΩ'Ω : closure Ω' ⊆ Ω := hclΩ'L₁.trans hL₁Ω
    have hclΩ'cpt : IsCompact (closure Ω') := hL₁cpt.of_isClosed_subset isClosed_closure hclΩ'L₁
    have hΩ'vol : volume (Ω' \ K) < ENNReal.ofReal δ := by
      have h1 : volume (U \ K) = volume U - volume K :=
        measure_sdiff hKU hKcpt.nullMeasurableSet hKcpt.measure_lt_top.ne
      have h2 : volume (U \ K) + volume K = volume U := by
        rw [h1, tsub_add_cancel_of_le (measure_mono hKU)]
      have hUK : volume (U \ K) < ENNReal.ofReal δ :=
        (ENNReal.add_lt_add_iff_right hKcpt.measure_lt_top.ne).1
          (by rw [h2, add_comm (ENNReal.ofReal δ)]; exact hUvol)
      exact (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans_lt hUK
    obtain ⟨L₂, hL₂cpt, _, hΩ'L₂, hL₂Ω⟩ := exists_compact_closed_between hclΩ'cpt hΩ hclΩ'Ω
    obtain ⟨L₃, hL₃Ω, hL₃cpt, hL₃vol⟩ := hΩ.measurableSet.exists_isCompact_sdiff_lt (μ := volume)
      hΩb.measure_lt_top.ne (ENNReal.ofReal_pos.2 (by positivity : 0 < δ * M / 3)).ne'
    let K₂ := L₂ ∪ L₃
    have hK₂Ω : K₂ ⊆ Ω := union_subset hL₂Ω hL₃Ω
    have hK₂cpt : IsCompact K₂ := hL₂cpt.union hL₃cpt
    have hΩ'K₂ : closure Ω' ⊆ K₂ := hΩ'L₂.trans (interior_subset.trans subset_union_left)
    have hK₂vol : volume (Ω \ K₂) < ENNReal.ofReal (δ * M / 3) :=
      (measure_mono (sdiff_subset_sdiff_right subset_union_right)).trans_lt hL₃vol
    let fK : C(K, ℝ) := ⟨fun x ↦ f x.1, hKcont.domRestrict⟩
    obtain ⟨gExt, hgExt_mem, hgExt_eq⟩ := fK.exists_restrict_eq_forall_mem_of_closed (t := Icc 0 M)
      (fun x ↦ ⟨(hKpos x.1 x.2).le, hmax x.2⟩) ⟨0, le_rfl, hMpos.le⟩ hKcpt.isClosed
    obtain ⟨χ₁, hχ₁smooth, hχ₁range, hχ₁one, hχ₁cpt, hχ₁tsupp⟩ :=
      hKcpt.exists_contDiff_cutoff hΩ'open hKΩ'
    let f₁ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun x ↦ χ₁ x * gExt x
    have hf₁_cont : Continuous f₁ := hχ₁smooth.continuous.mul gExt.continuous
    have hf₁_cpt : HasCompactSupport f₁ := hχ₁cpt.mul_right
    have hf₁_tsupp : tsupport f₁ ⊆ tsupport χ₁ := fun x hx ↦
      tsupport_mul_subset_left (f := χ₁) (g := gExt) hx
    have hf₁_bnds (x : EuclideanSpace ℝ (Fin (k + 1))) : f₁ x ∈ Icc 0 M :=
      ⟨mul_nonneg (hχ₁range (mem_range_self x)).1 (hgExt_mem x).1,
        (mul_le_mul (hχ₁range (mem_range_self x)).2 (hgExt_mem x).2 (hgExt_mem x).1
          zero_le_one).trans_eq (one_mul M)⟩
    have hf₁_onK {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ K) : f₁ x = f x := by
      have h1 : χ₁ x = 1 := interior_subset (hχ₁one hx)
      have h2 : gExt x = f x := congrArg (fun φ : C(K, ℝ) ↦ φ ⟨x, hx⟩) hgExt_eq
      simp [f₁, h1, h2]
    have hΩ'Ω : Ω' ⊆ Ω := subset_closure.trans hclΩ'Ω
    have hf₁_int : ∫ x in Ω, f₁ x < volume.real Ω - δ * M := by
      have hf₁_intOn : IntegrableOn f₁ Ω :=
        (hf₁_cont.integrable_of_hasCompactSupport hf₁_cpt).integrableOn
      have hIΩ : ∫ x in Ω, f₁ x = ∫ x in Ω', f₁ x := by
        rw [← integral_indicator hΩ.measurableSet, ← integral_indicator hΩ'open.measurableSet]
        congr 1; funext x
        by_cases hx : x ∈ Ω'
        · simp [hx, hΩ'Ω hx]
        · have hz : f₁ x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχ₁tsupp (hf₁_tsupp hm))
          by_cases hxΩ : x ∈ Ω <;> simp [hx, hxΩ, hz]
      have hIΩ' : ∫ x in Ω', f₁ x = (∫ x in K, f x) + ∫ x in Ω' \ K, f₁ x := by
        rw [← union_sdiff_cancel hKΩ', setIntegral_union disjoint_sdiff_self_right
          (hΩ'open.sdiff hKcpt.isClosed).measurableSet (hf₁_intOn.mono_set (hKΩ'.trans hΩ'Ω))
          (hf₁_intOn.mono_set (sdiff_subset.trans hΩ'Ω)), union_sdiff_cancel hKΩ',
          setIntegral_congr_fun hKcpt.measurableSet fun x hx ↦ hf₁_onK hx]
      have hdiff_le : ∫ x in Ω' \ K, f₁ x ≤ volume.real (Ω' \ K) * M := by
        have hle := setIntegral_mono_on (hf₁_intOn.mono_set (sdiff_subset.trans hΩ'Ω))
          (integrableOn_const (C := M)
            (hs := (hΩb.subset (sdiff_subset.trans hΩ'Ω)).measure_lt_top.ne))
          (hΩ'open.sdiff hKcpt.isClosed).measurableSet fun x _ ↦ (hf₁_bnds x).2
        simpa [setIntegral_const, smul_eq_mul] using hle
      have hmul_lt : volume.real (Ω' \ K) * M < δ * M :=
        mul_lt_mul_of_pos_right (ENNReal.toReal_lt_of_lt_ofReal hΩ'vol) hMpos
      linarith
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := hχ₁cpt.isCompact.exists_cthickening_subset_open hΩ'open hχ₁tsupp
    let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin (k + 1)))) hr₀
    have hconv := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) (ρ := ρ)
      (ContDiffBump.tendsto_rOut_shrinking hr₀) (hf₁_cpt.uniformContinuous_of_continuous hf₁_cont)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hconv (ε * m / 3) (by positivity))
    let f₂ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      (ρ N).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₁
    have hf₂_smooth : ContDiff ℝ ∞ f₂ :=
      (ρ N).hasCompactSupport_normed.contDiff_convolution_left _ (ρ N).contDiff_normed
        hf₁_cont.locallyIntegrable
    have hf₂_tsupp : tsupport f₂ ⊆ Ω' := by
      refine (ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (ρ N)).trans ?_
      rintro z ⟨y, hy, x, hx, rfl⟩
      refine hr₀_sub (mem_cthickening_of_dist_le _ x r₀ _ (hf₁_tsupp hx) ?_)
      rw [dist_eq_norm, add_sub_cancel_right]
      rw [ContDiffBump.rOut_shrinking] at hy
      exact (mem_closedBall_zero_iff.1 hy).trans (div_le_self hr₀.le (by simp))
    have hf₂_cpt : HasCompactSupport f₂ :=
      hclΩ'cpt.of_isClosed_subset isClosed_closure (hf₂_tsupp.trans subset_closure)
    have hf₂_nonneg (x : EuclideanSpace ℝ (Fin (k + 1))) : 0 ≤ f₂ x :=
      ((ρ N).normed_convolution_mem_Icc hf₁_cont.locallyIntegrable hf₁_bnds x).1
    have hf₂_int : ∫ x in Ω, f₂ x = ∫ x in Ω, f₁ x := by
      have h2eq : ∫ x in Ω, f₂ x = ∫ x, f₂ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΩ'Ω (hf₂_tsupp hm))
      have h1eq : ∫ x in Ω, f₁ x = ∫ x, f₁ x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΩ'Ω (hχ₁tsupp (hf₁_tsupp hm)))
      rw [h2eq, h1eq, integral_convolution _
          ((ρ N).continuous_normed.integrable_of_hasCompactSupport (ρ N).hasCompactSupport_normed)
          (hf₁_cont.integrable_of_hasCompactSupport hf₁_cpt),
        (ρ N).integral_normed, ContinuousLinearMap.lsmul_apply, one_smul]
    obtain ⟨χ₃, hχ₃smooth, hχ₃range, hχ₃one, hχ₃cpt, hχ₃tsupp⟩ :=
      hK₂cpt.exists_contDiff_cutoff hΩ hK₂Ω
    let η : ℝ := min (1 / 2) (min (ε * m / 3) (δ * M / (3 * (volume.real Ω + 1))))
    have hη_pos : 0 < η := by positivity
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_eps : η ≤ ε * m / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hη_vol : η * volume.real Ω < δ * M / 3 := by
      have h1 : η ≤ δ * M / (3 * (volume.real Ω + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hvp : 0 < volume.real Ω + 1 := by positivity
      calc η * volume.real Ω
          ≤ (δ * M / (3 * (volume.real Ω + 1))) * volume.real Ω :=
            mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
        _ = (δ * M / 3) * (volume.real Ω / (volume.real Ω + 1)) := by field_simp
        _ < δ * M / 3 := (mul_lt_mul_of_pos_left ((div_lt_one hvp).2 (by linarith))
            (by positivity)).trans_eq (mul_one _)
    let f₃ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun x ↦ 1 - (1 - η) * χ₃ x
    have hf₃_smooth : ContDiff ℝ ∞ f₃ := contDiff_const.sub (contDiff_const.mul hχ₃smooth)
    have hf₃_pos (x : EuclideanSpace ℝ (Fin (k + 1))) : 0 < f₃ x := by
      have h1 : (1 - η) * χ₃ x ≤ (1 - η) * 1 :=
        mul_le_mul_of_nonneg_left (hχ₃range (mem_range_self x)).2 (by linarith)
      dsimp only [f₃]; linarith
    have hf₃_le1 (x : EuclideanSpace ℝ (Fin (k + 1))) : f₃ x ≤ 1 := by
      have h1 : 0 ≤ (1 - η) * χ₃ x := mul_nonneg (by linarith) (hχ₃range (mem_range_self x)).1
      dsimp only [f₃]; linarith
    have hf₃_onK₂ {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ K₂) : f₃ x = η := by
      have h1 : χ₃ x = 1 := interior_subset (hχ₃one hx)
      simp [f₃, h1]
    have hf₃_out {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∉ tsupport χ₃) : f₃ x = 1 := by
      simp [f₃, image_eq_zero_of_notMem_tsupport hx]
    have hf₃_intOn : IntegrableOn f₃ Ω :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hΩb.measure_lt_top.ne)).mono'
        hf₃_smooth.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (hf₃_pos x)]; exact hf₃_le1 x)
    have hf₃_int : ∫ x in Ω, f₃ x < 2 * (δ * M / 3) := by
      have hsplit3 : ∫ x in Ω, f₃ x = (∫ x in K₂, f₃ x) + ∫ x in Ω \ K₂, f₃ x := by
        rw [← union_sdiff_cancel hK₂Ω, setIntegral_union disjoint_sdiff_self_right
          (hΩ.sdiff hK₂cpt.isClosed).measurableSet (hf₃_intOn.mono_set hK₂Ω)
          (hf₃_intOn.mono_set sdiff_subset), union_sdiff_cancel hK₂Ω]
      have hK₂_int : ∫ x in K₂, f₃ x < δ * M / 3 := by
        rw [setIntegral_congr_fun hK₂cpt.measurableSet fun x hx ↦ hf₃_onK₂ hx, setIntegral_const,
          smul_eq_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono hK₂Ω hΩb.measure_lt_top.ne)
          hη_pos.le).trans_lt hη_vol
      have hdiff3_int : ∫ x in Ω \ K₂, f₃ x < δ * M / 3 := by
        have hle := setIntegral_mono_on (hf₃_intOn.mono_set sdiff_subset)
          (integrableOn_const (C := (1 : ℝ)) (hs := (hΩb.subset sdiff_subset).measure_lt_top.ne))
          (hΩ.sdiff hK₂cpt.isClosed).measurableSet fun x _ ↦ hf₃_le1 x
        rw [setIntegral_const, smul_eq_mul, mul_one] at hle
        exact hle.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hK₂vol)
      linarith
    obtain ⟨ψ₄, hψ₄_smooth, hψ₄_cpt, hψ₄_tsupp, hψ₄_nonneg, hψ₄_int⟩ :=
      exists_contDiff_unit_integral_subset_isOpen' (hΩ.sdiff hK₂cpt.isClosed)
        (open_diff_compact_nonempty hΩ hΩne hΩb hK₂cpt hK₂Ω)
    have hf₂_intOn : IntegrableOn f₂ Ω :=
      (hf₂_smooth.continuous.integrable_of_hasCompactSupport hf₂_cpt).integrableOn
    let c₄ : ℝ := volume.real Ω - ∫ x in Ω, (f₂ x + f₃ x)
    have hc₄_pos : 0 < c₄ := by
      have hsum : ∫ x in Ω, (f₂ x + f₃ x) = (∫ x in Ω, f₂ x) + ∫ x in Ω, f₃ x :=
        integral_add hf₂_intOn hf₃_intOn
      dsimp only [c₄]; linarith
    let f₄ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun x ↦ c₄ * ψ₄ x
    let fε : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun x ↦ f₂ x + f₃ x + f₄ x
    have hfε_smooth : ContDiffOn ℝ ∞ fε Ω :=
      ((hf₂_smooth.add hf₃_smooth).add (contDiff_const.mul hψ₄_smooth)).contDiffOn
    have hfε_pos (x : EuclideanSpace ℝ (Fin (k + 1))) (_ : x ∈ Ω) : 0 < fε x := by
      have h2 := hf₂_nonneg x; have h3 := hf₃_pos x
      have h4 : 0 ≤ f₄ x := mul_nonneg hc₄_pos.le (hψ₄_nonneg x)
      dsimp only [fε]; linarith
    let K_f : Set (EuclideanSpace ℝ (Fin (k + 1))) := tsupport χ₃ ∪ closure Ω' ∪ tsupport ψ₄
    have hKf_Ω : K_f ⊆ Ω :=
      union_subset (union_subset hχ₃tsupp hclΩ'Ω) (hψ₄_tsupp.trans sdiff_subset)
    have hKf_cpt : IsCompact K_f := (hχ₃cpt.isCompact.union hclΩ'cpt).union hψ₄_cpt.isCompact
    have hfε_one : ∀ x ∈ Ω \ K_f, fε x = 1 := fun x hx ↦ by
      have h2 : f₂ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hx.2 (Or.inl (Or.inr (subset_closure (hf₂_tsupp hm))))
      have h4 : f₄ x = 0 := by simp [f₄, image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (Or.inr hm)]
      simp [fε, h2, hf₃_out fun hm ↦ hx.2 (Or.inl (Or.inl hm)), h4]
    have hfε_int : ∫ x in Ω, fε x = volume.real Ω := by
      have hf₄_intOn : IntegrableOn f₄ Ω :=
        (hψ₄_smooth.continuous.integrable_of_hasCompactSupport hψ₄_cpt).integrableOn.const_mul c₄
      have hψ₄_eq : ∫ x in Ω, ψ₄ x = 1 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (sdiff_subset (hψ₄_tsupp hm)), hψ₄_int]
      have hf₄_eq : ∫ x in Ω, f₄ x = c₄ := by
        change ∫ x in Ω, c₄ * ψ₄ x = c₄; rw [integral_const_mul, hψ₄_eq, mul_one]
      change ∫ x in Ω, (f₂ x + f₃ x) + f₄ x = volume.real Ω
      rw [integral_add (f := fun x ↦ f₂ x + f₃ x) (hf₂_intOn.add hf₃_intOn) hf₄_intOn, hf₄_eq]
      dsimp only [c₄]; linarith
    obtain ⟨K₀, hK₀Ω, hK₀cpt, Ψ, hΨ_fix, hΨ_img, hΨ_det⟩ :=
      exists_diffeomorph_det_fderiv_eq hΩ hΩb hΩc hfε_smooth hfε_pos
        ⟨K_f, hKf_Ω, hKf_cpt, hfε_one⟩ hfε_int
    refine ⟨K, hKΩ, hKcpt, hKvol, K₀, hK₀Ω, hK₀cpt, Ψ, hΨ_fix, hΨ_img,
      fun x hx ↦ (hΨ_det x hx).symm ▸ hfε_pos x hx, fun x hx ↦ ?_⟩
    have hxK₂ : x ∈ K₂ := hΩ'K₂ (subset_closure (hKΩ' hx))
    have hf₄_zero : f₄ x = 0 := by
      simp [f₄, image_eq_zero_of_notMem_tsupport fun hm ↦ (hψ₄_tsupp hm).2 hxK₂]
    have hf₂_near : |f₂ x - f x| < ε * m / 3 := by
      have hdist := hN N le_rfl x; rwa [Real.dist_eq, abs_sub_comm, hf₁_onK hx] at hdist
    have hdet_eq : LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) =
        f₂ x + η := by
      rw [hΨ_det x (hKΩ hx)]; simp [fε, hf₃_onK₂ hxK₂, hf₄_zero]
    calc |LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _) - f x|
        = |(f₂ x - f x) + η| := by rw [hdet_eq]; ring_nf
      _ ≤ |f₂ x - f x| + |η| := abs_add_le _ _
      _ < ε * m / 3 + ε * m / 3 := by rw [abs_of_pos hη_pos]; linarith
      _ < ε * m := by linarith [mul_pos hε hm]
      _ ≤ ε * f x := mul_le_mul_of_nonneg_left (hmin hx) hε.le

/-- **Measurable Jacobian approximation for orientation-preserving diffeomorphisms.**
Given an orientation-preserving `C^∞`-diffeomorphism `F` from a bounded domain `Ω` onto `Ω'` and
an integrable function `f > 0` a.e. on `Ω` with `∫ x in Ω, f x = volume.real Ω'`, for every
`ε > 0` there exist a compact `K ⊆ Ω` with `volume (Ω \ K) < ENNReal.ofReal ε`, a compact
`K₀ ⊆ Ω`, and an orientation-preserving `C^∞`-diffeomorphism `F'` from `Ω` onto `Ω'` agreeing
with `F` on `Ω \ K₀` such that `|det (fderiv ℝ F' x) - f x| < ε * f x` on `K`. -/
theorem exists_openPartialHomeomorph_abs_det_fderiv_sub_lt {n : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hΩ'b : Bornology.IsBounded Ω') (hΩ'c : IsPreconnected Ω')
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hF_src : F.source = Ω) (hF_tgt : F.target = Ω')
    (hF_sm : ContDiffOn ℝ ∞ F Ω) (hF_inv_sm : ContDiffOn ℝ ∞ F.symm Ω')
    (hF_pos : ∀ x ∈ Ω, 0 < LinearMap.det (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_intOn : IntegrableOn f Ω) (hf_pos : ∀ᵐ x ∂volume.restrict Ω, 0 < f x)
    (hf_int : ∫ x in Ω, f x = volume.real Ω') {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
      ∃ K₀ ⊆ Ω, IsCompact K₀ ∧
        ∃ F' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
          F'.source = Ω ∧ F'.target = Ω' ∧
          ContDiffOn ℝ ∞ F' Ω ∧ ContDiffOn ℝ ∞ F'.symm Ω' ∧
          (∀ x ∈ Ω \ K₀, F' x = F x) ∧
          (∀ x ∈ Ω, 0 < LinearMap.det (fderiv ℝ F' x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) ∧
          ∀ x ∈ K, |LinearMap.det (fderiv ℝ F' x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) - f x| <
            ε * f x := by
  classical
  let J : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    LinearMap.det (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (F.symm y) / J (F.symm y)
  have hF_fd : ∀ x ∈ F.source, HasFDerivAt F (fderiv ℝ F x) x := fun x hx ↦
    ((hF_sm.differentiableOn (by simp) x (hF_src ▸ hx)).differentiableAt
      (hΩ.mem_nhds (hF_src ▸ hx))).hasFDerivAt
  have hF_fd_s : ∀ x ∈ Ω, HasFDerivWithinAt F (fderiv ℝ F x) Ω x := fun x hx ↦
    (hF_fd x (hF_src ▸ hx)).hasFDerivWithinAt
  have hF_img : F '' Ω = Ω' := by rw [← hF_src, ← hF_tgt]; exact F.image_source_eq_target
  have hF_symm_img : F.symm '' Ω' = Ω := by
    rw [← hF_src, ← hF_tgt]; exact F.symm_image_target_eq_source
  have hF_symm_map {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω') : F.symm y ∈ Ω := by
    rw [← hF_src]; exact F.map_target (hF_tgt ▸ hy)
  have hF_inj : InjOn F Ω := hF_src ▸ F.injOn
  have hF_inv_inj : InjOn F.symm Ω' := hF_tgt ▸ F.symm.injOn
  have hJg_eq : ∀ x ∈ Ω, |J x| • g (F x) = f x := fun x hx ↦ by
    have hJx : 0 < J x := hF_pos x hx
    simp only [g, F.left_inv (hF_src ▸ hx), smul_eq_mul, abs_of_pos hJx]
    field_simp [hJx.ne']
  have hg_intOn : IntegrableOn g Ω' := by
    rw [← hF_img, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      hΩ.measurableSet hF_fd_s hF_inj g]
    exact hf_intOn.congr_fun (fun x hx ↦ (hJg_eq x hx).symm) hΩ.measurableSet
  have hg_int : ∫ y in Ω', g y = volume.real Ω' := by
    conv_lhs => rw [← hF_tgt]
    rw [integral_target_eq_integral_abs_det_fderiv_smul volume hF_fd g, hF_src,
      setIntegral_congr_fun hΩ.measurableSet hJg_eq, hf_int]
  have hg_pos : ∀ᵐ y ∂volume.restrict Ω', 0 < g y := by
    have hN0 : volume {x ∈ Ω | f x ≤ 0} = 0 := by
      have hae : ∀ᵐ x, x ∈ Ω → 0 < f x := (ae_restrict_iff' hΩ.measurableSet).1 hf_pos
      rw [ae_iff] at hae; simpa [not_imp, not_lt] using hae
    have hsub : {y ∈ Ω' | g y ≤ 0} ⊆ F '' {x ∈ Ω | f x ≤ 0} := fun y hy ↦ by
      refine ⟨F.symm y, ⟨hF_symm_map hy.1, ?_⟩, F.right_inv (hF_tgt ▸ hy.1)⟩
      by_contra hpos; push Not at hpos
      exact (div_pos hpos (hF_pos _ (hF_symm_map hy.1))).not_ge hy.2
    have hnull : volume (F '' {x ∈ Ω | f x ≤ 0}) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
        ((hF_sm.differentiableOn (by simp)).mono (sep_subset Ω fun x ↦ f x ≤ 0)) hN0
    rw [ae_restrict_iff' hΩ'.measurableSet, ae_iff]
    simpa [not_imp, not_lt] using measure_mono_null hsub hnull
  have hF_inv_fd : ∀ y ∈ Ω', HasFDerivWithinAt F.symm (fderiv ℝ F.symm y) Ω' y := fun y hy ↦
    ((hF_inv_sm.differentiableOn (by simp) y hy).differentiableAt
      (hΩ'.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
  let w : EuclideanSpace ℝ (Fin n) → ENNReal := fun y ↦
    if y ∈ Ω' then ENNReal.ofReal |(fderiv ℝ F.symm y).det| else 0
  have hw_int : ∫⁻ y, w y ≠ ⊤ := by
    have hlt : ∫⁻ y, w y = ∫⁻ y in Ω', ENNReal.ofReal |(fderiv ℝ F.symm y).det| := by
      rw [← lintegral_indicator hΩ'.measurableSet]
      rfl
    have hlin : ∫⁻ y in Ω', ENNReal.ofReal |(fderiv ℝ F.symm y).det| = volume Ω := by
      have h := (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hΩ'.measurableSet
        hF_inv_fd hF_inv_inj (fun _ ↦ 1)).symm
      rw [hF_symm_img] at h; simpa using h
    rw [hlt, hlin]; exact hΩb.measure_lt_top.ne
  obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := exists_pos_setLIntegral_lt_of_measure_lt hw_int
    (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨ε', hε'_pos, hε'_lt_min, hε'_vol⟩ :
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ENNReal.ofReal ε' ≤ δ' := by
    by_cases htop : δ' = ⊤
    · exact ⟨ε, hε, le_rfl, htop ▸ le_top⟩
    · have hδr : 0 < δ'.toReal := ENNReal.toReal_pos hδ'_pos.ne' htop
      refine ⟨min ε (δ'.toReal / 2), lt_min hε (by positivity), min_le_left _ _, ?_⟩
      calc ENNReal.ofReal (min ε (δ'.toReal / 2))
          ≤ ENNReal.ofReal (δ'.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ ≤ ENNReal.ofReal δ'.toReal :=
            ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = δ' := ENNReal.ofReal_toReal htop
  obtain ⟨K', hK'Ω', hK'cpt, hK'vol, K₀', hK₀'Ω', hK₀'cpt, G, hG_fix, hG_img, hG_pos, hG_est⟩ :=
    exists_diffeomorph_abs_det_fderiv_sub_lt hΩ' hΩ'b hΩ'c hg_intOn hg_pos hg_int hε'_pos
  let K : Set (EuclideanSpace ℝ (Fin n)) := F.symm '' K'
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) := F.symm '' K₀'
  have hKΩ : K ⊆ Ω := (image_mono hK'Ω').trans hF_symm_img.subset
  have hKcpt : IsCompact K :=
    hK'cpt.image_of_continuousOn (F.continuousOn_symm.mono (hF_tgt ▸ hK'Ω'))
  have hK₀Ω : K₀ ⊆ Ω := (image_mono hK₀'Ω').trans hF_symm_img.subset
  have hK₀cpt : IsCompact K₀ :=
    hK₀'cpt.image_of_continuousOn (F.continuousOn_symm.mono (hF_tgt ▸ hK₀'Ω'))
  have hKvol : volume (Ω \ K) < ENNReal.ofReal ε := by
    have hdiff_eq : Ω \ K = F.symm '' (Ω' \ K') := by
      ext x; constructor
      · rintro ⟨hxΩ, hxK⟩
        refine ⟨F x, ⟨hF_img ▸ ⟨x, hxΩ, rfl⟩, fun hFK ↦ hxK ⟨F x, hFK, F.left_inv (hF_src ▸ hxΩ)⟩⟩,
          F.left_inv (hF_src ▸ hxΩ)⟩
      · rintro ⟨y, ⟨hyΩ', hyK'⟩, rfl⟩
        refine ⟨hF_symm_map hyΩ', fun ⟨y', hy'K', heq⟩ ↦ hyK' ?_⟩
        rwa [hF_inv_inj (hK'Ω' hy'K') hyΩ' heq] at hy'K'
    have hvol_eq : volume (F.symm '' (Ω' \ K')) =
        ∫⁻ y in Ω' \ K', ENNReal.ofReal |(fderiv ℝ F.symm y).det| := by
      have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (hΩ'.measurableSet.diff hK'cpt.measurableSet)
        (fun y hy ↦ (hF_inv_fd y hy.1).mono sdiff_subset) (hF_inv_inj.mono sdiff_subset)
        (fun _ ↦ 1)
      simpa using h
    have hle : ∫⁻ y in Ω' \ K', ENNReal.ofReal |(fderiv ℝ F.symm y).det| ≤
        ∫⁻ y in Ω' \ K', w y :=
      setLIntegral_mono' (hΩ'.measurableSet.diff hK'cpt.measurableSet) fun y hy ↦ by simp [w, hy.1]
    rw [hdiff_eq, hvol_eq]
    exact hle.trans_lt (hδ'_lt (Ω' \ K') (hK'vol.trans_le hε'_vol))
  let F' := F.trans (G.toHomeomorph.toOpenPartialHomeomorphOfImageEq Ω' hΩ' Ω' hG_img)
  have hF'_src : F'.source = Ω := by
    ext x; simp only [F', OpenPartialHomeomorph.trans_source, hF_src, mem_inter_iff, mem_preimage]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hF_img ▸ ⟨x, h, rfl⟩⟩⟩
  have hF'_tgt : F'.target = Ω' := by
    ext y; simp only [F', OpenPartialHomeomorph.trans_target, hF_tgt, mem_inter_iff, mem_preimage]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    obtain ⟨z, hz, hGz⟩ := hG_img ▸ h
    have hsym : (G.toHomeomorph.toOpenPartialHomeomorphOfImageEq Ω' hΩ' Ω' hG_img).symm y = z := by
      change G.symm y = z; exact G.symm_apply_eq.2 hGz.symm
    rwa [hsym]
  have hG_sm : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.1 G.contMDiff
  have hG_inv_sm : ContDiff ℝ ∞ G.symm := contMDiff_iff_contDiff.1 G.symm.contMDiff
  have hF'_sm : ContDiffOn ℝ ∞ F' Ω := (hG_sm.comp_contDiffOn hF_sm).congr fun _ _ ↦ rfl
  have hF'_inv_sm : ContDiffOn ℝ ∞ F'.symm Ω' := by
    refine (hF_inv_sm.comp hG_inv_sm.contDiffOn fun y hy ↦ ?_).congr fun _ _ ↦ rfl
    obtain ⟨z, hz, hGz⟩ := hG_img ▸ hy
    have hsym : G.symm y = z := G.symm_apply_eq.2 hGz.symm
    rwa [hsym]
  have hF'_fix : ∀ x ∈ Ω \ K₀, F' x = F x := fun x ⟨hxΩ, hxK₀⟩ ↦
    hG_fix (F x) fun hm ↦ hxK₀ ⟨F x, hm, F.left_inv (hF_src ▸ hxΩ)⟩
  have hF'_det (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
      LinearMap.det (fderiv ℝ F' x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) =
        LinearMap.det (fderiv ℝ G (F x) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) * J x := by
    have hfd : fderiv ℝ F' x = (fderiv ℝ G (F x)).comp (fderiv ℝ F x) := by
      change fderiv ℝ (fun y ↦ G (F y)) x = _
      exact fderiv_comp x (hG_sm.differentiable (by simp) (F x))
        ((hF_sm.differentiableOn (by simp) x hx).differentiableAt (hΩ.mem_nhds hx))
    rw [hfd]; exact LinearMap.det_comp _ _
  refine ⟨K, hKΩ, hKcpt, hKvol, K₀, hK₀Ω, hK₀cpt, F', hF'_src, hF'_tgt, hF'_sm, hF'_inv_sm,
    hF'_fix, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hF'_det x hx]
    exact mul_pos (hG_pos (F x) (hF_img ▸ ⟨x, hx, rfl⟩)) (hF_pos x hx)
  · have hxΩ : x ∈ Ω := hKΩ hx
    have hFxK' : F x ∈ K' := by
      rcases hx with ⟨y, hyK', hyx⟩; rwa [← hyx, F.right_inv (hF_tgt ▸ hK'Ω' hyK')]
    have hJ : 0 < J x := hF_pos x hxΩ
    have hest := hG_est (F x) hFxK'
    have hJg : g (F x) * J x = f x := by
      have h1 := hJg_eq x hxΩ; rwa [smul_eq_mul, abs_of_pos hJ, mul_comm] at h1
    have hg0 : 0 < g (F x) := by
      have hpos := hG_pos _ (hK'Ω' hFxK')
      nlinarith [abs_nonneg (LinearMap.det (fderiv ℝ G (F x) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) -
        g (F x))]
    rw [hF'_det x hxΩ, ← hJg, ← sub_mul, abs_mul, abs_of_pos hJ]
    calc |LinearMap.det (fderiv ℝ G (F x) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) - g (F x)| * J x
        < (ε' * g (F x)) * J x := mul_lt_mul_of_pos_right hest hJ
      _ = ε' * (g (F x) * J x) := by ring
      _ ≤ ε * (g (F x) * J x) := mul_le_mul_of_nonneg_right hε'_lt_min (mul_pos hg0 hJ).le

/-- **Necessity of the integral equality hypothesis (exact version).** If `Ω` is open and
`f ≥ 0` on `Ω` satisfies `∫ x in Ω, f x ≠ volume.real Ω`, then no
`C^∞`-diffeomorphism `Ψ` mapping `Ω` onto `Ω` can satisfy `det (fderiv ℝ Ψ x) = f x` on `Ω`. -/
theorem not_exists_diffeomorph_det_fderiv_eq_of_integral_ne {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_pos : ∀ x ∈ Ω, 0 ≤ f x)
    (hf_ne : ∫ x in Ω, f x ≠ volume.real Ω) :
    ¬ ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
      Ψ '' Ω = Ω ∧ ∀ x ∈ Ω,
        LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = f x := by
  rintro ⟨Ψ, hΨ_img, hΨ_det⟩
  have hΨ_fd : ∀ x ∈ Ω, HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) Ω x := fun x _ ↦
    ((contMDiff_iff_contDiff.1 Ψ.contMDiff).differentiable
      (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hΩ.measurableSet
    hΨ_fd Ψ.injective.injOn (fun _ ↦ (1 : ℝ))
  rw [hΨ_img, setIntegral_const, smul_eq_mul, mul_one] at hcov
  have hcov' : volume.real Ω = ∫ x in Ω, f x :=
    hcov.trans (setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
      change |LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| * 1 = f x
      rw [mul_one, hΨ_det x hx, abs_of_nonneg (hf_pos x hx)])
  exact hf_ne hcov'.symm

/-- **Necessity of the integral equality hypothesis (approximate version).** On `ball 0 1 ⊆ ℝ¹`
with `f ≡ 2` and `ε = 1 / 4`, there is no compact `K ⊆ ball 0 1` with `volume (Ω \ K) < ε` and
orientation-preserving `C^∞`-diffeomorphism `Ψ` preserving `ball 0 1` with `|det DΨ - 2| < 2 * ε`
on `K`. -/
theorem not_exists_diffeomorph_abs_det_fderiv_sub_lt_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 2
    ¬ ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal (1 / 4) ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin 1) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯ EuclideanSpace ℝ (Fin 1),
        Ψ '' Ω = Ω ∧
        (∀ x ∈ Ω, 0 < LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)) ∧
        ∀ x ∈ K, |LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) - f x| <
          (1 / 4) * f x := by
  intro Ω f ⟨K, hKΩ, hKcpt, hKvol, Ψ, hΨ_img, hΨ_pos, hΨ_est⟩
  have hΩ : IsOpen Ω := isOpen_ball
  have hΩb : Bornology.IsBounded Ω := isBounded_ball
  have hΨ_fd : ∀ x ∈ Ω, HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) Ω x := fun x _ ↦
    ((contMDiff_iff_contDiff.1 Ψ.contMDiff).differentiable
      (by simp) x).hasFDerivAt.hasFDerivWithinAt
  let J : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)
  have hcov : ∫ x in Ω, J x = volume.real Ω := by
    have h := (integral_image_eq_integral_abs_det_fderiv_smul volume hΩ.measurableSet
      hΨ_fd Ψ.injective.injOn (fun _ ↦ (1 : ℝ))).symm
    rw [hΨ_img, setIntegral_const, smul_eq_mul, mul_one] at h
    exact (setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
      change J x = |J x| * 1; rw [mul_one, abs_of_pos (hΨ_pos x hx)]).trans h
  have hJ_intOn : IntegrableOn J Ω :=
    ((ContinuousLinearMap.continuous_det.comp
      ((contMDiff_iff_contDiff.1 Ψ.contMDiff).continuous_fderiv
        (by simp))).continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set
      subset_closure
  have hsplit : ∫ x in Ω, J x = (∫ x in K, J x) + ∫ x in Ω \ K, J x := by
    rw [← union_sdiff_cancel hKΩ, setIntegral_union disjoint_sdiff_self_right
      (hΩ.sdiff hKcpt.isClosed).measurableSet (hJ_intOn.mono_set hKΩ)
      (hJ_intOn.mono_set sdiff_subset), union_sdiff_cancel hKΩ]
  have hdiff_nn : 0 ≤ ∫ x in Ω \ K, J x :=
    setIntegral_nonneg (hΩ.sdiff hKcpt.isClosed).measurableSet fun x hx ↦ (hΨ_pos x hx.1).le
  have hK_lb : (3 / 2 : ℝ) * volume.real K ≤ ∫ x in K, J x := by
    have hle := setIntegral_mono_on
      (integrableOn_const (C := (3 / 2 : ℝ)) (hs := hKcpt.measure_lt_top.ne))
      (hJ_intOn.mono_set hKΩ) hKcpt.measurableSet fun x hx ↦ by
        have h := (abs_sub_lt_iff.1 (hΨ_est x hx)).2; dsimp only [f] at h; dsimp only [J]; linarith
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have hK_vol : volume.real Ω - volume.real (Ω \ K) = volume.real K := by
    rw [Measure.real_def, Measure.real_def, Measure.real_def,
      measure_sdiff hKΩ hKcpt.nullMeasurableSet hKcpt.measure_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hKΩ) hΩb.measure_lt_top.ne]
    ring
  have hdiff_lt : volume.real (Ω \ K) < 1 / 4 := ENNReal.toReal_lt_of_lt_ofReal hKvol
  linarith [volume_real_ball_fin_one]

/-- **Necessity of orientation preservation.** On `Ω = Ω' = ball 0 1 ⊆ ℝ¹` with `F = -id`
(orientation-reversing) and `f ≡ 1`, `ε = 1 / 2`, no `C^∞`-diffeomorphism `F'` from `Ω` onto `Ω`
agreeing with `F` outside a compact subset `K₀ ⊆ Ω` can satisfy `|det DF' - 1| < 1 / 2` on a
compact `K ⊆ Ω` with `volume (Ω \ K) < 1 / 2`. -/
theorem not_exists_openPartialHomeomorph_abs_det_fderiv_sub_lt_neg_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
    let F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
      (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorphOfImageEq
        Ω isOpen_ball Ω (by simp [Ω, image_neg_eq_neg])
    ¬ ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal (1 / 2) ∧
      ∃ K₀ ⊆ Ω, IsCompact K₀ ∧
        ∃ F' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)),
          F'.source = Ω ∧ F'.target = Ω ∧
          ContDiffOn ℝ ∞ F' Ω ∧ ContDiffOn ℝ ∞ F'.symm Ω ∧
          (∀ x ∈ Ω \ K₀, F' x = F x) ∧
          ∀ x ∈ K, |LinearMap.det (fderiv ℝ F' x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) - 1| <
            (1 / 2) * 1 := by
  intro Ω F ⟨K, hKΩ, hKcpt, hKvol, K₀, hK₀Ω, hK₀cpt, F', hF'_src, hF'_tgt, hF'_sm, hF'_inv_sm,
    hF'_fix, hF'_est⟩
  have hΩ : IsOpen Ω := isOpen_ball
  have hΩb : Bornology.IsBounded Ω := isBounded_ball
  have hΩc : IsPreconnected Ω := (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected
  obtain ⟨x₀, hx₀⟩ := open_diff_compact_nonempty hΩ ⟨0, mem_ball_self zero_lt_one⟩ hΩb hK₀cpt hK₀Ω
  have hdet_x₀ : LinearMap.det (fderiv ℝ F' x₀ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) = -1 := by
    have heq : F' =ᶠ[𝓝 x₀] fun x ↦ -x :=
      Filter.eventually_of_mem ((hΩ.sdiff hK₀cpt.isClosed).mem_nhds hx₀) fun x hx ↦ hF'_fix x hx
    have hfd : fderiv ℝ F' x₀ = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [heq.fderiv_eq]; exact (hasFDerivAt_id x₀).neg.fderiv
    rw [hfd, show (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id by ext; simp,
      LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have hK_ne : K.Nonempty := by_contra fun hK_empty ↦ by
    rw [not_nonempty_iff_eq_empty] at hK_empty; subst hK_empty
    have hvol : volume.real Ω < 1 / 2 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hKvol)
    linarith [volume_real_ball_fin_one]
  obtain ⟨x₁, hx₁K⟩ := hK_ne
  have hdet_x₁ : 0 < LinearMap.det (fderiv ℝ F' x₁ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) := by
    have h := (abs_sub_lt_iff.1 (hF'_est x₁ hx₁K)).2; linarith
  let J : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    LinearMap.det (fderiv ℝ F' x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _)
  have hJ_cont : ContinuousOn J Ω :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hF'_sm.continuousOn_fderivWithin hΩ.uniqueDiffOn (by simp)).congr
        fun x hx ↦ (fderivWithin_of_isOpen hΩ hx).symm)
  have hJ_ne : ∀ x ∈ Ω, J x ≠ 0 := fun x hx ↦ by
    have hF'fd : HasFDerivAt F' (fderiv ℝ F' x) x :=
      ((hF'_sm.differentiableOn (by simp) x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hF'x_tgt : F' x ∈ Ω := by rw [← hF'_tgt]; exact F'.map_source (hF'_src ▸ hx)
    have hinv_fd : HasFDerivAt F'.symm (fderiv ℝ F'.symm (F' x)) (F' x) :=
      ((hF'_inv_sm.differentiableOn (by simp) (F' x) hF'x_tgt).differentiableAt
        (hΩ.mem_nhds hF'x_tgt)).hasFDerivAt
    have hcomp_eq : F'.symm ∘ F' =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ F'.left_inv (hF'_src ▸ hy)
    have hcomp_fd : (fderiv ℝ F'.symm (F' x)).comp (fderiv ℝ F' x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [← (hinv_fd.comp x hF'fd).fderiv, hcomp_eq.fderiv_eq, fderiv_id]
    have hdet_mul : LinearMap.det (fderiv ℝ F'.symm (F' x) : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) *
        J x = 1 := by
      change _ * LinearMap.det (fderiv ℝ F' x : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) = 1
      rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, hcomp_fd]
      exact LinearMap.det_id
    exact right_ne_zero_of_mul_eq_one hdet_mul
  have hcov : Ω ⊆ (Ω ∩ J ⁻¹' Iio 0) ∪ (Ω ∩ J ⁻¹' Ioi 0) := fun x hx ↦
    (ne_iff_lt_or_gt.1 (hJ_ne x hx)).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)
  obtain ⟨_, _, ⟨_, hz1⟩, ⟨_, hz2⟩⟩ := hΩc (Ω ∩ J ⁻¹' Iio 0) (Ω ∩ J ⁻¹' Ioi 0)
    (hJ_cont.isOpen_inter_preimage hΩ isOpen_Iio) (hJ_cont.isOpen_inter_preimage hΩ isOpen_Ioi)
    hcov ⟨x₀, hx₀.1, hx₀.1, by change J x₀ < 0; rw [show J x₀ = -1 from hdet_x₀]; norm_num⟩
    ⟨x₁, hKΩ hx₁K, hKΩ hx₁K, hdet_x₁⟩
  exact hz1.asymm hz2

end MeasurableJacobian
