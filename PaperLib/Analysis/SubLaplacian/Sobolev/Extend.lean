/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SubLaplacian.Sobolev.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Zero-Extension Embeddings and Subsequential Dominated Convergence in Horizontal Sobolev Spaces

This file collects two structural utilities built on `SubLaplacian.horizSobolevZero`:

* The isometric linear zero-extension embedding
  `SubLaplacian.horizSobolevZero.extendByZeroₗᵢ :`
  $\mathring{S}_X^{1,p}(\Omega) \to_{\mathrm{li}} \mathring{S}_X^{1,p}(\Omega')$
  for nested open domains $\Omega \le \Omega'$, together with its componentwise a.e. indicator
  formulas and compatibility with `horizSobolevZero.ofCompactContMDiff`.
* Subsequential a.e. convergence with an $L^p$ integrable dominating majorant
  `SubLaplacian.exists_subseq_ae_tendsto_dom_of_tendsto_Lp`.

## Main declarations

* `SubLaplacian.HorizJetLp.extendByZeroₗᵢ`,
  `SubLaplacian.horizSobolevZero.extendByZeroₗᵢ`.
* `SubLaplacian.exists_subseq_ae_tendsto_dom_of_tendsto_Lp`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace SubLaplacian

section ExtendByZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Linear isometric extension by zero of `HorizJetLp` between nested open subsets `Ω ≤ Ω'`. -/
def HorizJetLp.extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω') :
    HorizJetLp μ Ω N p →ₗᵢ[ℝ] HorizJetLp μ Ω' N p :=
  TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)

theorem HorizJetLp.value_extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (J : HorizJetLp μ Ω N p) :
    HorizJetLp.value (HorizJetLp.extendByZeroₗᵢ hsub J) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (HorizJetLp.value J) := by
  apply Lp.ext
  have hvJ : (Ω : Set M).indicator (HorizJetLp.value J : M → ℝ) =ᵐ[μ]
      (Ω : Set M).indicator (fun x ↦ WithLp.fst (J x)) :=
    (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp (HorizJetLp.value_apply_ae J)
  have he1 := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) J
  dsimp only [HorizJetLp.extendByZeroₗᵢ] at he1 ⊢
  filter_upwards [HorizJetLp.value_apply_ae (HorizJetLp.extendByZeroₗᵢ hsub J),
    ae_restrict_of_ae hvJ, he1,
    TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
      (HorizJetLp.value J)] with x hv1 hvJ_x he1_x he2
  dsimp only [HorizJetLp.extendByZeroₗᵢ] at hv1
  rw [hv1, he1_x, he2]
  by_cases hx : x ∈ (Ω : Set M)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx] at hvJ_x
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact hvJ_x.symm
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rfl

theorem HorizJetLp.grad_extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (J : HorizJetLp μ Ω N p) :
    HorizJetLp.grad (HorizJetLp.extendByZeroₗᵢ hsub J) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (HorizJetLp.grad J) := by
  apply Lp.ext
  have hgJ : (Ω : Set M).indicator (HorizJetLp.grad J : M → EuclideanSpace ℝ (Fin N)) =ᵐ[μ]
      (Ω : Set M).indicator (fun x ↦ WithLp.snd (J x)) :=
    (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp (HorizJetLp.grad_apply_ae J)
  have he1 := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) J
  dsimp only [HorizJetLp.extendByZeroₗᵢ] at he1 ⊢
  filter_upwards [HorizJetLp.grad_apply_ae (HorizJetLp.extendByZeroₗᵢ hsub J),
    ae_restrict_of_ae hgJ, he1,
    TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
      (HorizJetLp.grad J)] with x hg1 hgJ_x he1_x he2
  dsimp only [HorizJetLp.extendByZeroₗᵢ] at hg1
  rw [hg1, he1_x, he2]
  by_cases hx : x ∈ (Ω : Set M)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx] at hgJ_x
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact hgJ_x.symm
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rfl

private theorem extendByZeroₗᵢ_mem_horizSobolevZero {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (u : horizSobolevZero I μ Ω X p) :
    HorizJetLp.extendByZeroₗᵢ hsub (u : HorizJetLp μ Ω N p) ∈
      horizSobolevZero I μ Ω' X p := by
  let L := HorizJetLp.extendByZeroₗᵢ (μ := μ) (N := N) (p := p) hsub
  have hpre : (horizSobolevZeroPreSubmodule I μ Ω X p : Set (HorizJetLp μ Ω N p)) ⊆
      L ⁻¹' (horizSobolevZero I μ Ω' X p : Set (HorizJetLp μ Ω' N p)) := by
    intro J hJ_mem
    obtain ⟨φ, hφ, hφc, hφs, hJ⟩ := (mem_horizSobolevZeroPreSubmodule_iff (I := I)).mp hJ_mem
    rw [horizSobolevZero_eq_topologicalClosure]
    apply Submodule.le_topologicalClosure
    rw [mem_horizSobolevZeroPreSubmodule_iff]
    refine ⟨φ, hφ, hφc, hφs.trans (SetLike.coe_subset_coe.mpr hsub), ?_⟩
    have hind : (Ω : Set M).indicator (J : M → HorizJet N) =ᵐ[μ.restrict (Ω' : Set M)]
        fun x ↦ WithLp.toLp 2 (φ x, horizGradAt I X φ x) := by
      have hJ' : (Ω : Set M).indicator (J : M → HorizJet N) =ᵐ[μ]
          (Ω : Set M).indicator (fun x ↦ WithLp.toLp 2 (φ x, horizGradAt I X φ x)) :=
        (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp hJ
      refine ae_restrict_of_ae (hJ'.mono fun x hx ↦ ?_)
      rw [hx]
      by_cases hxΩ : x ∈ (Ω : Set M)
      · rw [Set.indicator_of_mem hxΩ]
      · have hnt : x ∉ tsupport φ := fun h ↦ hxΩ (hφs h)
        rw [Set.indicator_of_notMem hxΩ]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hnt, horizGradAt_eq_zero_of_notMem_tsupport hnt]
        exact (WithLp.toLp_zero (p := 2) (V := ℝ × EuclideanSpace ℝ (Fin N))).symm
    exact (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub) J).trans hind
  have hclosed : IsClosed (L ⁻¹' (horizSobolevZero I μ Ω' X p : Set (HorizJetLp μ Ω' N p))) :=
    (isClosed_horizSobolevZero I μ Ω' X p).preimage L.continuous
  have hmem : (u : HorizJetLp μ Ω N p) ∈
      closure (horizSobolevZeroPreSubmodule I μ Ω X p : Set (HorizJetLp μ Ω N p)) := by
    rw [← Submodule.topologicalClosure_coe, ← horizSobolevZero_eq_topologicalClosure]
    exact u.2
  exact closure_minimal hpre hclosed hmem

/-- **Isometric linear zero-extension embedding**
$\mathring{S}_X^{1,p}(\Omega) \hookrightarrow \mathring{S}_X^{1,p}(\Omega')$ for nested open
subsets $\Omega \le \Omega'$. -/
def horizSobolevZero.extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω') :
    horizSobolevZero I μ Ω X p →ₗᵢ[ℝ] horizSobolevZero I μ Ω' X p where
  toFun u := ⟨HorizJetLp.extendByZeroₗᵢ hsub (u : HorizJetLp μ Ω N p),
    extendByZeroₗᵢ_mem_horizSobolevZero hsub u⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  norm_map' _ := (HorizJetLp.extendByZeroₗᵢ hsub).norm_map _

theorem horizSobolevZero.value_extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (u : horizSobolevZero I μ Ω X p) :
    horizSobolevZero.value (horizSobolevZero.extendByZeroₗᵢ hsub u) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (horizSobolevZero.value u) := by
  rw [horizSobolevZero.value_coe, horizSobolevZero.value_coe]
  exact HorizJetLp.value_extendByZeroₗᵢ hsub u.1

theorem horizSobolevZero.grad_extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (u : horizSobolevZero I μ Ω X p) :
    horizSobolevZero.grad (horizSobolevZero.extendByZeroₗᵢ hsub u) =
      TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (horizSobolevZero.grad u) := by
  rw [horizSobolevZero.grad_coe, horizSobolevZero.grad_coe]
  exact HorizJetLp.grad_extendByZeroₗᵢ hsub u.1

theorem horizSobolevZero.norm_value_extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (u : horizSobolevZero I μ Ω X p) :
    ‖horizSobolevZero.value (horizSobolevZero.extendByZeroₗᵢ hsub u)‖ =
      ‖horizSobolevZero.value u‖ := by
  rw [horizSobolevZero.value_extendByZeroₗᵢ]
  exact (TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)).norm_map _

theorem horizSobolevZero.norm_grad_extendByZeroₗᵢ {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (u : horizSobolevZero I μ Ω X p) :
    ‖horizSobolevZero.grad (horizSobolevZero.extendByZeroₗᵢ hsub u)‖ =
      ‖horizSobolevZero.grad u‖ := by
  rw [horizSobolevZero.grad_extendByZeroₗᵢ]
  exact (TauCeti.extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)).norm_map _

theorem horizSobolevZero.value_extendByZeroₗᵢ_ae {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (u : horizSobolevZero I μ Ω X p) :
    (horizSobolevZero.value (horizSobolevZero.extendByZeroₗᵢ hsub u) : M → ℝ) =ᵐ[μ.restrict Ω']
      (Ω : Set M).indicator (horizSobolevZero.value u) := by
  rw [horizSobolevZero.value_extendByZeroₗᵢ]
  exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (horizSobolevZero.value u)

theorem horizSobolevZero.grad_extendByZeroₗᵢ_ae {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    (u : horizSobolevZero I μ Ω X p) :
    (horizSobolevZero.grad (horizSobolevZero.extendByZeroₗᵢ hsub u) :
        M → EuclideanSpace ℝ (Fin N)) =ᵐ[μ.restrict Ω']
      (Ω : Set M).indicator (horizSobolevZero.grad u) := by
  rw [horizSobolevZero.grad_extendByZeroₗᵢ]
  exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (horizSobolevZero.grad u)

theorem horizSobolevZero.integral_norm_value_rpow_extendByZeroₗᵢ {Ω Ω' : Opens M}
    (hsub : Ω ≤ Ω') (hp : p ≠ (∞ : ℝ≥0∞)) (u : horizSobolevZero I μ Ω X p) :
    ∫ x in Ω', ‖horizSobolevZero.value (horizSobolevZero.extendByZeroₗᵢ hsub u) x‖ ^ p.toReal ∂μ =
      ∫ x in Ω, ‖horizSobolevZero.value u x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp,
    Lp.integral_norm_rpow_eq_norm_rpow hp0 hp,
    horizSobolevZero.norm_value_extendByZeroₗᵢ]

theorem horizSobolevZero.integral_norm_grad_rpow_extendByZeroₗᵢ {Ω Ω' : Opens M}
    (hsub : Ω ≤ Ω') (hp : p ≠ (∞ : ℝ≥0∞)) (u : horizSobolevZero I μ Ω X p) :
    ∫ x in Ω', ‖horizSobolevZero.grad (horizSobolevZero.extendByZeroₗᵢ hsub u) x‖ ^ p.toReal ∂μ =
      ∫ x in Ω, ‖horizSobolevZero.grad u x‖ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp,
    Lp.integral_norm_rpow_eq_norm_rpow hp0 hp,
    horizSobolevZero.norm_grad_extendByZeroₗᵢ]

theorem horizSobolevZero.extendByZeroₗᵢ_ofCompactContMDiff [IsFiniteMeasureOnCompacts μ]
    [IsManifold I 1 M] (hX : ∀ k, Continuous (T% (X k))) {Ω Ω' : Opens M} (hsub : Ω ≤ Ω')
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (Ω : Set M)) :
    horizSobolevZero.extendByZeroₗᵢ hsub
      (horizSobolevZero.ofCompactContMDiff (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p)
        hX hφ hφc hφs) =
      horizSobolevZero.ofCompactContMDiff (I := I) (μ := μ) (Ω := Ω') (X := X) (p := p)
        hX hφ hφc (hφs.trans (SetLike.coe_subset_coe.mpr hsub)) := by
  let u : horizSobolevZero I μ Ω X p :=
    horizSobolevZero.ofCompactContMDiff (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p)
      hX hφ hφc hφs
  let u' : horizSobolevZero I μ Ω' X p :=
    horizSobolevZero.ofCompactContMDiff (I := I) (μ := μ) (Ω := Ω') (X := X) (p := p)
      hX hφ hφc (hφs.trans (SetLike.coe_subset_coe.mpr hsub))
  change horizSobolevZero.extendByZeroₗᵢ hsub u = u'
  apply horizSobolevZero.ext
  · apply Lp.ext
    have hva : (Ω : Set M).indicator (horizSobolevZero.value u : M → ℝ) =ᵐ[μ]
        (Ω : Set M).indicator φ :=
      (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp
        (horizSobolevZero.value_ofCompactContMDiff_ae (I := I) (μ := μ) (Ω := Ω) (X := X)
          (p := p) hX hφ hφc hφs)
    filter_upwards [horizSobolevZero.value_extendByZeroₗᵢ_ae hsub u,
      horizSobolevZero.value_ofCompactContMDiff_ae (I := I) (μ := μ) (Ω := Ω') (X := X)
        (p := p) hX hφ hφc (hφs.trans (SetLike.coe_subset_coe.mpr hsub)),
      ae_restrict_of_ae hva] with x hx1 hx2 hx3
    rw [hx1, hx3, hx2]
    by_cases hxΩ : x ∈ (Ω : Set M)
    · simp [hxΩ]
    · simp [hxΩ, image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (hφs h)]
  · apply Lp.ext
    have hga : (Ω : Set M).indicator
        (horizSobolevZero.grad u : M → EuclideanSpace ℝ (Fin N)) =ᵐ[μ]
        (Ω : Set M).indicator (horizGradAt I X φ) :=
      (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp
        (horizSobolevZero.grad_ofCompactContMDiff_ae (I := I) (μ := μ) (Ω := Ω) (X := X)
          (p := p) hX hφ hφc hφs)
    filter_upwards [horizSobolevZero.grad_extendByZeroₗᵢ_ae hsub u,
      horizSobolevZero.grad_ofCompactContMDiff_ae (I := I) (μ := μ) (Ω := Ω') (X := X)
        (p := p) hX hφ hφc (hφs.trans (SetLike.coe_subset_coe.mpr hsub)),
      ae_restrict_of_ae hga] with x hx1 hx2 hx3
    rw [hx1, hx3, hx2]
    by_cases hxΩ : x ∈ (Ω : Set M)
    · simp [hxΩ]
    · simp [hxΩ, horizGradAt_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (hφs h)]

end ExtendByZero

section SubseqExtraction

/-- From any convergent sequence in $L^p(\nu)$ ($1 \le p < \infty$), extract a subsequence
converging $\nu$-a.e. together with a nonnegative $L^p(\nu)$ dominating function. -/
theorem exists_subseq_ae_tendsto_dom_of_tendsto_Lp {α F : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {f : ℕ → Lp F p ν} {g : Lp F p ν} (hf : Tendsto f atTop (𝓝 g)) :
    ∃ (ns : ℕ → ℕ) (H : α → ℝ),
      StrictMono ns ∧ MemLp H p ν ∧ (∀ x, ‖g x‖ ≤ H x) ∧
      (∀ᵐ x ∂ν, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x))) ∧
      (∀ k, ∀ᵐ x ∂ν, ‖f (ns k) x‖ ≤ H x) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp1 : (1 : ℝ) ≤ p.toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hp, ENNReal.ofReal_one]
    exact Fact.out
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have h_enorm : Tendsto (fun n ↦ eLpNorm (⇑(f n) - ⇑g) p ν) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).mp hf
  have h_ev : ∀ k : ℕ, ∀ᶠ n in atTop, eLpNorm (⇑(f n) - ⇑g) p ν < (2⁻¹ : ℝ≥0∞) ^ k :=
    fun k ↦ (tendsto_order.1 h_enorm).2 _ (ENNReal.pow_pos (by simp) k)
  obtain ⟨ns, hns, hbd⟩ := Filter.extraction_forall_of_eventually h_ev
  let d : ℕ → α → ℝ≥0∞ := fun k x ↦ ‖f (ns k) x - g x‖ₑ
  have hd_meas : ∀ k, AEStronglyMeasurable (fun x ↦ f (ns k) x - g x) ν := fun k ↦
    (Lp.aestronglyMeasurable (f (ns k))).sub (Lp.aestronglyMeasurable g)
  have h_partial : ∀ K : ℕ,
      ∫⁻ a, (∑ k ∈ Finset.range K, d k a) ^ p.toReal ∂ν ≤
        (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal := by
    intro K
    have heLp' : eLpNorm' (fun a ↦ ∑ k ∈ Finset.range K, ‖f (ns k) a - g a‖) p.toReal ν ≤
        ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
      have hfn : (fun a ↦ ∑ k ∈ Finset.range K, ‖f (ns k) a - g a‖) =
          ∑ k ∈ Finset.range K, (fun a ↦ ‖f (ns k) a - g a‖) := by
        ext a; simp
      rw [hfn]
      refine (eLpNorm'_sum_le (fun k _ ↦ (hd_meas k).norm) hp1).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_le_tsum _)
      rw [eLpNorm'_norm, ← eLpNorm_eq_eLpNorm' hp0 hp (hd_meas k)]
      exact (hbd k).le
    rw [← inv_inv p.toReal,
      @ENNReal.le_rpow_inv_iff _ _ p.toReal⁻¹ (by simp [hp_pos]), inv_inv p.toReal]
    have heq_int : (∫⁻ a, (∑ k ∈ Finset.range K, d k a) ^ p.toReal ∂ν) ^ (1 / p.toReal) =
        eLpNorm' (fun a ↦ ∑ k ∈ Finset.range K, ‖f (ns k) a - g a‖) p.toReal ν := by
      rw [eLpNorm'_eq_lintegral_eNorm]
      congr 2
      ext a
      congr 1
      rw [← ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [d, ofReal_norm]
    simpa only [one_div] using heq_int.trans_le heLp'
  have htsum_ne_top : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k ≠ (∞ : ℝ≥0∞) := by
    simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  have h_lim_int : ∫⁻ a, (∑' k, d k a) ^ p.toReal ∂ν ≤
      (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal := by
    have h_tsum_lim : ∀ a, (∑' k, d k a) ^ p.toReal =
        atTop.liminf (fun K ↦ (∑ k ∈ Finset.range K, d k a) ^ p.toReal) := by
      intro a
      rw [ENNReal.tsum_eq_liminf_sum_nat]
      have h_rpow_mono := ENNReal.strictMono_rpow_of_pos hp_pos
      have h_rpow_surj := (ENNReal.rpow_left_bijective hp_pos.ne').2
      exact (h_rpow_mono.orderIsoOfSurjective _ h_rpow_surj).liminf_apply
        (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault)
    simp_rw [h_tsum_lim]
    refine (lintegral_liminf_le' fun K ↦
      ((Finset.range K).aemeasurable_fun_sum fun k _ ↦ (hd_meas k).eNorm).pow_const _).trans ?_
    exact liminf_le_of_frequently_le' (.of_forall h_partial)
  have h_int_lt_top : ∫⁻ a, (∑' k, d k a) ^ p.toReal ∂ν < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt h_lim_int (ENNReal.rpow_lt_top_of_nonneg hp_pos.le htsum_ne_top)
  have h_ae_lt : ∀ᵐ a ∂ν, ∑' k, d k a < (∞ : ℝ≥0∞) := by
    have hrpow : ∀ᵐ a ∂ν, (∑' k, d k a) ^ p.toReal < (∞ : ℝ≥0∞) :=
      ae_lt_top' (AEMeasurable.pow_const (AEMeasurable.tsum fun k ↦ (hd_meas k).eNorm) _)
        h_int_lt_top.ne
    refine hrpow.mono fun a ha ↦ ?_
    rwa [← ENNReal.lt_rpow_inv_iff hp_pos,
      ENNReal.top_rpow_of_pos (by simp [hp_pos] : 0 < p.toReal⁻¹)] at ha
  let S : α → ℝ := fun x ↦ (∑' k, d k x).toReal
  have hS_meas : AEStronglyMeasurable S ν :=
    (AEMeasurable.tsum fun k ↦ (hd_meas k).eNorm).ennreal_toReal.aestronglyMeasurable
  have hS_memLp : MemLp S p ν := by
    rw [memLp_iff]
    have heLp_S : eLpNorm S p ν ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [eLpNorm_eq_eLpNorm' hp0 hp hS_meas, eLpNorm'_eq_lintegral_eNorm, one_div,
        ENNReal.rpow_inv_le_iff hp_pos]
      refine (lintegral_mono_ae (h_ae_lt.mono fun a _ ↦ ?_)).trans h_lim_int
      have hle : ‖S a‖ₑ ≤ ∑' k, d k a := by
        simpa only [S, Real.eNorm_of_nonneg ENNReal.toReal_nonneg] using ENNReal.ofReal_toReal_le
      exact ENNReal.rpow_le_rpow hle hp_pos.le
    exact lt_of_le_of_lt heLp_S htsum_ne_top.lt_top
  refine ⟨ns, fun x ↦ ‖g x‖ + S x, hns, (Lp.memLp g).norm.add hS_memLp,
    fun x ↦ le_add_of_nonneg_right ENNReal.toReal_nonneg, ?_, fun k ↦ ?_⟩
  · filter_upwards [h_ae_lt] with x hx
    have hsum_nn : Summable fun k ↦ ‖f (ns k) x - g x‖₊ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [d, eNorm_eq_nnNorm] using hx.ne)
    have hsum_r : Summable fun k ↦ ‖f (ns k) x - g x‖ := NNReal.summable_coe.mpr hsum_nn
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hsum_r.tendsto_atTop_zero
  · filter_upwards [h_ae_lt] with x hx
    have hdk_le : ‖f (ns k) x - g x‖ ≤ S x := by
      have h1 : d k x ≤ ∑' j, d j x := le_tsum (fun j ↦ d j x) k
      have h_eq : (d k x).toReal = ‖f (ns k) x - g x‖ := by
        simp only [d, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
      rw [← h_eq]
      exact ENNReal.toReal_mono hx.ne h1
    calc ‖f (ns k) x‖ ≤ ‖g x‖ + ‖f (ns k) x - g x‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖g x‖ + S x := by gcongr

end SubseqExtraction

end SubLaplacian

end
