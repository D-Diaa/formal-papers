module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Independence.MaxIdentifiability.Basic

/-!
# Kotlarski's Identifiability Theorem by Maxima

This module proves the three-variable Kotlarski identifiability theorem for coordinatewise maxima
without Fourier analysis or shift indeterminacy, together with a sharpness counterexample showing
that the common-support assumption cannot be omitted.

## Main results

* `PaperLib.ProbabilityTheory.kotlarski_max_eq_map`: three mutually independent real random
  variables `X₀, X₁, X₂` whose marginal laws share a common topological support are uniquely
  determined in law by the bivariate joint law of `(max X₀ X₁, max X₀ X₂)`.
* `PaperLib.ProbabilityTheory.kotlarski_max_identDistrib`: `IdentDistrib` version of
  `PaperLib.ProbabilityTheory.kotlarski_max_eq_map`.
* `PaperLib.ProbabilityTheory.kotlarski_max_identDistrib_of_same_support`: variant assuming
  explicitly that all six marginal supports agree with `(P.map X₀).support`.
* `PaperLib.ProbabilityTheory.exists_not_identDistrib_kotlarski_max_of_diff_support`: sharpness
  counterexample with two-point Bernoulli-like laws demonstrating that common support is essential.

## References

* I. Kotlarski, *On characterizing the gamma and the normal distribution*, Pacific J. Math. **20**
  (1967), no. 1, 69–76, doi:10.2140/pjm.1967.20.69.
* T. W. Anderson and S. G. Ghurye, *Identification of parameters by the distribution of a maximum
  random variable*, J. R. Stat. Soc. Ser. B **39** (1977), no. 3, 337–342,
  doi:10.1111/j.2517-6161.1977.tb01632.x.
* A. P. Basu and J. K. Ghosh, *Identifiability of the multinormal and other distributions under
  competing risks model*, J. Multivariate Anal. **8** (1978), no. 3, 413–429,
  doi:10.1016/0047-259x(78)90064-7.
* B. L. S. Prakasa Rao, *Identifiability in Stochastic Models*, Academic Press (1992),
  doi:10.1016/c2009-0-29097-0.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

private lemma exists_mem_support_lt_of_prod_cdf_eq {μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₀]
    (hsupp₁ : μ₀.support = μ₁.support) (hsupp₂ : μ₀.support = μ₂.support)
    (heq : ∀ s : ℝ, cdf μ₀ s * cdf μ₁ s * cdf μ₂ s = cdf ν₀ s * cdf ν₁ s * cdf ν₂ s)
    {t : ℝ} (h : ∃ y ∈ μ₀.support, y < t) :
    ∃ z ∈ ν₀.support, z < t := by
  obtain ⟨y, hy, hyt⟩ := h
  obtain ⟨s, hys, hst⟩ := exists_between hyt
  have hpos₀ : 0 < cdf μ₀ s := μ₀.cdf_pos_of_mem_support_of_lt hy hys
  have hpos₁ : 0 < cdf μ₁ s := μ₁.cdf_pos_of_mem_support_of_lt (hsupp₁ ▸ hy) hys
  have hpos₂ : 0 < cdf μ₂ s := μ₂.cdf_pos_of_mem_support_of_lt (hsupp₂ ▸ hy) hys
  have hprod_pos : 0 < cdf ν₀ s * cdf ν₁ s * cdf ν₂ s := by
    rw [← heq s]
    exact mul_pos (mul_pos hpos₀ hpos₁) hpos₂
  have hν₀_pos : 0 < cdf ν₀ s := by
    by_contra! hle
    have hzero : cdf ν₀ s = 0 := le_antisymm hle (cdf_nonneg ν₀ s)
    simp [hzero] at hprod_pos
  obtain ⟨z, hz, hzs⟩ := PaperLib.MeasureTheory.Measure.exists_mem_support_le_of_cdf_pos ν₀ hν₀_pos
  exact ⟨z, hz, hzs.trans_lt hst⟩

private lemma cdf_eq_of_lt_support_iff_of_cdf_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hlt_iff : ∀ t : ℝ, (∃ y ∈ μ.support, y < t) ↔ (∃ z ∈ ν.support, z < t))
    (hcdf : ∀ t : ℝ, (∃ y ∈ μ.support, y < t) → cdf μ t = cdf ν t) :
    cdf μ = cdf ν := by
  ext x
  by_cases hgt : ∃ y ∈ μ.support, y < x
  · exact hcdf x hgt
  · have hgt' : ¬ ∃ z ∈ ν.support, z < x := (hlt_iff x).not.mp hgt
    have hle_μ : ∀ y ∈ μ.support, x ≤ y := fun y hy ↦ not_lt.mp fun hyx ↦ hgt ⟨y, hy, hyx⟩
    have hle_ν : ∀ z ∈ ν.support, x ≤ z := fun z hz ↦ not_lt.mp fun hzx ↦ hgt' ⟨z, hz, hzx⟩
    have hx_iff : x ∈ μ.support ↔ x ∈ ν.support := by
      constructor
      · intro hx
        by_contra hnx
        obtain ⟨a, b, hxab, hab⟩ :=
          mem_nhds_iff_exists_Ioo_subset.mp (Measure.isOpen_compl_support.mem_nhds hnx)
        obtain ⟨z, hz, hzb⟩ := (hlt_iff b).mp ⟨x, hx, hxab.2⟩
        exact hab ⟨hxab.1.trans_le (hle_ν z hz), hzb⟩ hz
      · intro hx
        by_contra hnx
        obtain ⟨a, b, hxab, hab⟩ :=
          mem_nhds_iff_exists_Ioo_subset.mp (Measure.isOpen_compl_support.mem_nhds hnx)
        obtain ⟨y, hy, hyb⟩ := (hlt_iff b).mpr ⟨x, hx, hxab.2⟩
        exact hab ⟨hxab.1.trans_le (hle_μ y hy), hyb⟩ hy
    by_cases hx_mem : x ∈ μ.support
    · have hev : ∀ᶠ z in 𝓝[>] x, cdf μ z = cdf ν z :=
        eventually_nhdsWithin_of_forall fun z hz ↦ hcdf z ⟨x, hx_mem, hz⟩
      have hμ_tend : Tendsto (cdf μ) (𝓝[>] x) (𝓝 (cdf μ x)) :=
        ((cdf μ).right_continuous x).mono_left (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
      have hν_tend : Tendsto (cdf ν) (𝓝[>] x) (𝓝 (cdf ν x)) :=
        ((cdf ν).right_continuous x).mono_left (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
      exact tendsto_nhds_unique hμ_tend (hν_tend.congr' (hev.mono fun _ h ↦ h.symm))
    · have hae_μ : ∀ᵐ y ∂μ, y ∈ μ.support := Measure.support_mem_ae
      have hae_ν : ∀ᵐ z ∂ν, z ∈ ν.support := Measure.support_mem_ae
      have hlt_μ : ∀ᵐ y ∂μ, x < y :=
        hae_μ.mono fun y hy ↦ lt_of_le_of_ne (hle_μ y hy) fun heq ↦ hx_mem (heq ▸ hy)
      have hlt_ν : ∀ᵐ z ∂ν, x < z :=
        hae_ν.mono fun z hz ↦
          lt_of_le_of_ne (hle_ν z hz) fun heq ↦ hx_mem (hx_iff.mpr (heq ▸ hz))
      rw [μ.cdf_eq_zero_of_ae_lt hlt_μ, ν.cdf_eq_zero_of_ae_lt hlt_ν]

/-- **Kotlarski's identifiability theorem by maxima** (pushforward-measure form): if `(X₀, X₁, X₂)`
and `(N₀, N₁, N₂)` are each mutually independent triples of real random variables whose marginal
laws share a common topological support on each side, and `(max X₀ X₁, max X₀ X₂)` has the same
joint distribution as `(max N₀ N₁, max N₀ N₂)`, then the marginal pushforward laws coincide
componentwise. -/
theorem kotlarski_max_eq_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X₀ X₁ X₂ : Ω → ℝ}
    (hX₀ : AEMeasurable X₀ P) (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hX_indep : iIndepFun ![X₀, X₁, X₂] P)
    (hX_supp₁ : (P.map X₀).support = (P.map X₁).support)
    (hX_supp₂ : (P.map X₀).support = (P.map X₂).support)
    {N₀ N₁ N₂ : Ω' → ℝ}
    (hN₀ : AEMeasurable N₀ Q) (hN₁ : AEMeasurable N₁ Q) (hN₂ : AEMeasurable N₂ Q)
    (hN_indep : iIndepFun ![N₀, N₁, N₂] Q)
    (hN_supp₁ : (Q.map N₀).support = (Q.map N₁).support)
    (hN_supp₂ : (Q.map N₀).support = (Q.map N₂).support)
    (hpair : IdentDistrib (fun ω ↦ (max (X₀ ω) (X₁ ω), max (X₀ ω) (X₂ ω)))
      (fun ω' ↦ (max (N₀ ω') (N₁ ω'), max (N₀ ω') (N₂ ω'))) P Q) :
    P.map X₀ = Q.map N₀ ∧ P.map X₁ = Q.map N₁ ∧ P.map X₂ = Q.map N₂ := by
  have hjoint (t₁ t₂ : ℝ) :
      cdf (P.map X₀) (min t₁ t₂) * cdf (P.map X₁) t₁ * cdf (P.map X₂) t₂ =
        cdf (Q.map N₀) (min t₁ t₂) * cdf (Q.map N₁) t₁ * cdf (Q.map N₂) t₂ := by
    rw [← jointCdf_max_triple hX₀ hX₁ hX₂ hX_indep t₁ t₂,
      ← jointCdf_max_triple hN₀ hN₁ hN₂ hN_indep t₁ t₂, hpair.map_eq]
  have h01 (t : ℝ) :
      cdf (P.map X₀) t * cdf (P.map X₁) t = cdf (Q.map N₀) t * cdf (Q.map N₁) t := by
    have hev : ∀ᶠ t₂ in atTop,
        cdf (P.map X₀) t * cdf (P.map X₁) t * cdf (P.map X₂) t₂ =
          cdf (Q.map N₀) t * cdf (Q.map N₁) t * cdf (Q.map N₂) t₂ := by
      refine eventually_atTop.mpr ⟨t, fun t₂ ht₂ ↦ ?_⟩
      simpa [min_eq_left ht₂] using hjoint t t₂
    have htend₁ : Tendsto (fun t₂ ↦ cdf (P.map X₀) t * cdf (P.map X₁) t * cdf (P.map X₂) t₂)
        atTop (𝓝 (cdf (P.map X₀) t * cdf (P.map X₁) t * 1)) :=
      tendsto_const_nhds.mul (tendsto_cdf_atTop (P.map X₂))
    have htend₂ : Tendsto (fun t₂ ↦ cdf (Q.map N₀) t * cdf (Q.map N₁) t * cdf (Q.map N₂) t₂)
        atTop (𝓝 (cdf (Q.map N₀) t * cdf (Q.map N₁) t * 1)) :=
      tendsto_const_nhds.mul (tendsto_cdf_atTop (Q.map N₂))
    simpa using tendsto_nhds_unique htend₁ (htend₂.congr' (hev.mono fun _ h ↦ h.symm))
  have h02 (t : ℝ) :
      cdf (P.map X₀) t * cdf (P.map X₂) t = cdf (Q.map N₀) t * cdf (Q.map N₂) t := by
    have hev : ∀ᶠ t₁ in atTop,
        cdf (P.map X₀) t * cdf (P.map X₁) t₁ * cdf (P.map X₂) t =
          cdf (Q.map N₀) t * cdf (Q.map N₁) t₁ * cdf (Q.map N₂) t := by
      refine eventually_atTop.mpr ⟨t, fun t₁ ht₁ ↦ ?_⟩
      simpa [min_eq_right ht₁] using hjoint t₁ t
    have htend₁ : Tendsto (fun t₁ ↦ cdf (P.map X₀) t * cdf (P.map X₁) t₁ * cdf (P.map X₂) t)
        atTop (𝓝 (cdf (P.map X₀) t * 1 * cdf (P.map X₂) t)) :=
      (tendsto_const_nhds.mul (tendsto_cdf_atTop (P.map X₁))).mul_const _
    have htend₂ : Tendsto (fun t₁ ↦ cdf (Q.map N₀) t * cdf (Q.map N₁) t₁ * cdf (Q.map N₂) t)
        atTop (𝓝 (cdf (Q.map N₀) t * 1 * cdf (Q.map N₂) t)) :=
      (tendsto_const_nhds.mul (tendsto_cdf_atTop (Q.map N₁))).mul_const _
    simpa using tendsto_nhds_unique htend₁ (htend₂.congr' (hev.mono fun _ h ↦ h.symm))
  have hdiag (s : ℝ) :
      cdf (P.map X₀) s * cdf (P.map X₁) s * cdf (P.map X₂) s =
        cdf (Q.map N₀) s * cdf (Q.map N₁) s * cdf (Q.map N₂) s := by
    simpa using hjoint s s
  have hlt_iff (t : ℝ) :
      (∃ y ∈ (P.map X₀).support, y < t) ↔ (∃ z ∈ (Q.map N₀).support, z < t) :=
    ⟨exists_mem_support_lt_of_prod_cdf_eq hX_supp₁ hX_supp₂ hdiag,
      exists_mem_support_lt_of_prod_cdf_eq hN_supp₁ hN_supp₂ (fun s ↦ (hdiag s).symm)⟩
  have hcdf_eq :
      ∀ t : ℝ, (∃ y ∈ (P.map X₀).support, y < t) →
        cdf (P.map X₀) t = cdf (Q.map N₀) t ∧
          cdf (P.map X₁) t = cdf (Q.map N₁) t ∧
          cdf (P.map X₂) t = cdf (Q.map N₂) t := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := ht
    obtain ⟨z, hz, hzt⟩ := (hlt_iff t).mp ⟨y, hy, hyt⟩
    have hQ₀_pos : 0 < cdf (Q.map N₀) t := (Q.map N₀).cdf_pos_of_mem_support_of_lt hz hzt
    have hQ₁_pos : 0 < cdf (Q.map N₁) t :=
      (Q.map N₁).cdf_pos_of_mem_support_of_lt (hN_supp₁ ▸ hz) hzt
    have hQ₂_pos : 0 < cdf (Q.map N₂) t :=
      (Q.map N₂).cdf_pos_of_mem_support_of_lt (hN_supp₂ ▸ hz) hzt
    have h2 : cdf (P.map X₂) t = cdf (Q.map N₂) t := by
      have h := hdiag t
      rw [h01 t] at h
      exact mul_left_cancel₀ (mul_pos hQ₀_pos hQ₁_pos).ne' h
    have h1 : cdf (P.map X₁) t = cdf (Q.map N₁) t := by
      have h := hdiag t
      have hswap :
          cdf (P.map X₀) t * cdf (P.map X₂) t * cdf (P.map X₁) t =
            cdf (Q.map N₀) t * cdf (Q.map N₂) t * cdf (Q.map N₁) t := by
        rw [mul_right_comm, h, mul_right_comm]
      rw [h02 t] at hswap
      exact mul_left_cancel₀ (mul_pos hQ₀_pos hQ₂_pos).ne' hswap
    have h0 : cdf (P.map X₀) t = cdf (Q.map N₀) t := by
      have h := h01 t
      rw [h1] at h
      exact mul_right_cancel₀ hQ₁_pos.ne' h
    exact ⟨h0, h1, h2⟩
  refine ⟨Measure.eq_of_cdf _ _ ?_, Measure.eq_of_cdf _ _ ?_, Measure.eq_of_cdf _ _ ?_⟩
  · exact cdf_eq_of_lt_support_iff_of_cdf_eq hlt_iff fun t ht ↦ (hcdf_eq t ht).1
  · exact cdf_eq_of_lt_support_iff_of_cdf_eq
      (fun t ↦ by simpa [hX_supp₁, hN_supp₁] using hlt_iff t)
      fun t ht ↦ (hcdf_eq t (by simpa [hX_supp₁] using ht)).2.1
  · exact cdf_eq_of_lt_support_iff_of_cdf_eq
      (fun t ↦ by simpa [hX_supp₂, hN_supp₂] using hlt_iff t)
      fun t ht ↦ (hcdf_eq t (by simpa [hX_supp₂] using ht)).2.2

/-- **Kotlarski's identifiability theorem by maxima** (`IdentDistrib` form): under the hypotheses
of `PaperLib.ProbabilityTheory.kotlarski_max_eq_map`, `Xᵢ` and `Nᵢ` are identically distributed for
`i = 0, 1, 2`. -/
theorem kotlarski_max_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X₀ X₁ X₂ : Ω → ℝ}
    (hX₀ : AEMeasurable X₀ P) (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hX_indep : iIndepFun ![X₀, X₁, X₂] P)
    (hX_supp₁ : (P.map X₀).support = (P.map X₁).support)
    (hX_supp₂ : (P.map X₀).support = (P.map X₂).support)
    {N₀ N₁ N₂ : Ω' → ℝ}
    (hN₀ : AEMeasurable N₀ Q) (hN₁ : AEMeasurable N₁ Q) (hN₂ : AEMeasurable N₂ Q)
    (hN_indep : iIndepFun ![N₀, N₁, N₂] Q)
    (hN_supp₁ : (Q.map N₀).support = (Q.map N₁).support)
    (hN_supp₂ : (Q.map N₀).support = (Q.map N₂).support)
    (hpair : IdentDistrib (fun ω ↦ (max (X₀ ω) (X₁ ω), max (X₀ ω) (X₂ ω)))
      (fun ω' ↦ (max (N₀ ω') (N₁ ω'), max (N₀ ω') (N₂ ω'))) P Q) :
    IdentDistrib X₀ N₀ P Q ∧ IdentDistrib X₁ N₁ P Q ∧ IdentDistrib X₂ N₂ P Q := by
  have heq := kotlarski_max_eq_map hX₀ hX₁ hX₂ hX_indep hX_supp₁ hX_supp₂
    hN₀ hN₁ hN₂ hN_indep hN_supp₁ hN_supp₂ hpair
  exact ⟨⟨hX₀, hN₀, heq.1⟩, ⟨hX₁, hN₁, heq.2.1⟩, ⟨hX₂, hN₂, heq.2.2⟩⟩

/-- Variant of `PaperLib.ProbabilityTheory.kotlarski_max_identDistrib` assuming explicitly that all
six marginal laws share the same topological support `(P.map X₀).support`. -/
theorem kotlarski_max_identDistrib_of_same_support {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X₀ X₁ X₂ : Ω → ℝ}
    (hX₀ : AEMeasurable X₀ P) (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P)
    (hX_indep : iIndepFun ![X₀, X₁, X₂] P)
    (hX_supp₁ : (P.map X₁).support = (P.map X₀).support)
    (hX_supp₂ : (P.map X₂).support = (P.map X₀).support)
    {N₀ N₁ N₂ : Ω' → ℝ}
    (hN₀ : AEMeasurable N₀ Q) (hN₁ : AEMeasurable N₁ Q) (hN₂ : AEMeasurable N₂ Q)
    (hN_indep : iIndepFun ![N₀, N₁, N₂] Q)
    (hN_supp₀ : (Q.map N₀).support = (P.map X₀).support)
    (hN_supp₁ : (Q.map N₁).support = (P.map X₀).support)
    (hN_supp₂ : (Q.map N₂).support = (P.map X₀).support)
    (hpair : IdentDistrib (fun ω ↦ (max (X₀ ω) (X₁ ω), max (X₀ ω) (X₂ ω)))
      (fun ω' ↦ (max (N₀ ω') (N₁ ω'), max (N₀ ω') (N₂ ω'))) P Q) :
    IdentDistrib X₀ N₀ P Q ∧ IdentDistrib X₁ N₁ P Q ∧ IdentDistrib X₂ N₂ P Q :=
  kotlarski_max_identDistrib hX₀ hX₁ hX₂ hX_indep hX_supp₁.symm hX_supp₂.symm
    hN₀ hN₁ hN₂ hN_indep (hN_supp₀.trans hN_supp₁.symm) (hN_supp₀.trans hN_supp₂.symm) hpair

/-- Sharpness counterexample showing that the common-support hypothesis in
`PaperLib.ProbabilityTheory.kotlarski_max_identDistrib` is essential: taking `X₀, X₁, X₂` i.i.d.
with law `(1/2) • dirac 0 + (1/2) • dirac 1` and `N₀` with law
`(1/2) • dirac (-1) + (1/2) • dirac 1` (while `N₁, N₂` still have law
`(1/2) • dirac 0 + (1/2) • dirac 1`) yields independent triples with identical joint distribution of
`(max X₀ X₁, max X₀ X₂)` and `(max N₀ N₁, max N₀ N₂)`, yet `¬ IdentDistrib X₀ N₀ P Q`. -/
theorem exists_not_identDistrib_kotlarski_max_of_diff_support :
    ∃ (P Q : Measure (Fin 3 → ℝ)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ∃ (X₀ X₁ X₂ N₀ N₁ N₂ : (Fin 3 → ℝ) → ℝ),
        AEMeasurable X₀ P ∧ AEMeasurable X₁ P ∧ AEMeasurable X₂ P ∧
        AEMeasurable N₀ Q ∧ AEMeasurable N₁ Q ∧ AEMeasurable N₂ Q ∧
        iIndepFun ![X₀, X₁, X₂] P ∧ iIndepFun ![N₀, N₁, N₂] Q ∧
        (P.map X₀).support = (P.map X₁).support ∧
        (P.map X₀).support = (P.map X₂).support ∧
        (Q.map N₁).support = (Q.map N₂).support ∧
        (Q.map N₁).support = (P.map X₀).support ∧
        IdentDistrib (fun ω ↦ (max (X₀ ω) (X₁ ω), max (X₀ ω) (X₂ ω)))
          (fun ω' ↦ (max (N₀ ω') (N₁ ω'), max (N₀ ω') (N₂ ω'))) P Q ∧
        IdentDistrib X₁ N₁ P Q ∧ IdentDistrib X₂ N₂ P Q ∧
        ¬ IdentDistrib X₀ N₀ P Q := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (Fin 3 → ℝ) := Measure.pi ![μ, μ, μ]
  let Q : Measure (Fin 3 → ℝ) := Measure.pi ![ν, μ, μ]
  have hP_inst : ∀ i : Fin 3, IsProbabilityMeasure (![μ, μ, μ] i) :=
    Fin.cases hμ_prob (Fin.cases hμ_prob (Fin.cases hμ_prob fun i ↦ i.elim0))
  have hQ_inst : ∀ i : Fin 3, IsProbabilityMeasure (![ν, μ, μ] i) :=
    Fin.cases hν_prob (Fin.cases hμ_prob (Fin.cases hμ_prob fun i ↦ i.elim0))
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let X₀ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 0
  let X₁ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 1
  let X₂ : (Fin 3 → ℝ) → ℝ := fun ω ↦ ω 2
  have hX₀ : AEMeasurable X₀ P := (measurable_pi_apply 0).aemeasurable
  have hX₁ : AEMeasurable X₁ P := (measurable_pi_apply 1).aemeasurable
  have hX₂ : AEMeasurable X₂ P := (measurable_pi_apply 2).aemeasurable
  have hN₀ : AEMeasurable X₀ Q := (measurable_pi_apply 0).aemeasurable
  have hN₁ : AEMeasurable X₁ Q := (measurable_pi_apply 1).aemeasurable
  have hN₂ : AEMeasurable X₂ Q := (measurable_pi_apply 2).aemeasurable
  have hcoord_P : iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hcoord_Q : iIndepFun (fun i (ω : Fin 3 → ℝ) ↦ ω i) Q :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hX_eq : (fun i (ω : Fin 3 → ℝ) ↦ ω i) = ![X₀, X₁, X₂] := by
    ext i ω
    fin_cases i <;> rfl
  have hP_indep : iIndepFun ![X₀, X₁, X₂] P := hX_eq ▸ hcoord_P
  have hQ_indep : iIndepFun ![X₀, X₁, X₂] Q := hX_eq ▸ hcoord_Q
  have hP_map0 : P.map X₀ = μ := (measurePreserving_eval ![μ, μ, μ] 0).map_eq
  have hP_map1 : P.map X₁ = μ := (measurePreserving_eval ![μ, μ, μ] 1).map_eq
  have hP_map2 : P.map X₂ = μ := (measurePreserving_eval ![μ, μ, μ] 2).map_eq
  have hQ_map0 : Q.map X₀ = ν := (measurePreserving_eval ![ν, μ, μ] 0).map_eq
  have hQ_map1 : Q.map X₁ = μ := (measurePreserving_eval ![ν, μ, μ] 1).map_eq
  have hQ_map2 : Q.map X₂ = μ := (measurePreserving_eval ![ν, μ, μ] 2).map_eq
  have hcdf_pair (a b t : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hρ : ρ = (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :
      cdf ρ t = (if a ≤ t then 1 / 2 else 0) + (if b ≤ t then 1 / 2 else 0) := by
    rw [cdf_eq_real, measureReal_def, hρ, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic]
    by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;>
      simp [ha, hb, ENNReal.toReal_add]
  have hpair : IdentDistrib (fun ω ↦ (max (X₀ ω) (X₁ ω), max (X₀ ω) (X₂ ω)))
      (fun ω' ↦ (max (X₀ ω') (X₁ ω'), max (X₀ ω') (X₂ ω'))) P Q := by
    refine ⟨(hX₀.sup hX₁).prodMk (hX₀.sup hX₂), (hN₀.sup hN₁).prodMk (hN₀.sup hN₂), ?_⟩
    refine eq_of_jointCdf_eq fun t₁ t₂ ↦ ?_
    rw [jointCdf_max_triple hX₀ hX₁ hX₂ hP_indep t₁ t₂,
      jointCdf_max_triple hN₀ hN₁ hN₂ hQ_indep t₁ t₂,
      hP_map0, hP_map1, hP_map2, hQ_map0, hQ_map1, hQ_map2]
    by_cases ht₁ : (0 : ℝ) ≤ t₁
    · by_cases ht₂ : (0 : ℝ) ≤ t₂
      · have hmin : (0 : ℝ) ≤ min t₁ t₂ := le_min ht₁ ht₂
        have hm1 : (-1 : ℝ) ≤ min t₁ t₂ := by linarith
        rw [hcdf_pair 0 1 (min t₁ t₂) μ rfl, hcdf_pair (-1) 1 (min t₁ t₂) ν rfl]
        simp [hmin, hm1]
      · have hμt₂ : cdf μ t₂ = 0 := by
          have h1 : t₂ < 1 := by linarith
          rw [hcdf_pair 0 1 t₂ μ rfl]
          simp [ht₂, h1]
        simp [hμt₂]
    · have hμt₁ : cdf μ t₁ = 0 := by
        have h1 : t₁ < 1 := by linarith
        rw [hcdf_pair 0 1 t₁ μ rfl]
        simp [ht₁, h1]
      simp [hμt₁]
  have hnot : ¬ IdentDistrib X₀ X₀ P Q := by
    intro hid
    have hmap_eq : μ = ν := by
      rw [← hP_map0, ← hQ_map0]
      exact hid.map_eq
    have hcdf_neg1 : cdf μ (-1) = cdf ν (-1) := congrArg (fun ρ ↦ cdf ρ (-1)) hmap_eq
    rw [hcdf_pair 0 1 (-1) μ rfl, hcdf_pair (-1) 1 (-1) ν rfl] at hcdf_neg1
    norm_num at hcdf_neg1
  refine ⟨P, Q, hP_prob, hQ_prob, X₀, X₁, X₂, X₀, X₁, X₂,
    hX₀, hX₁, hX₂, hN₀, hN₁, hN₂, hP_indep, hQ_indep, ?_, ?_, ?_, ?_, hpair,
    ⟨hX₁, hN₁, by rw [hP_map1, hQ_map1]⟩, ⟨hX₂, hN₂, by rw [hP_map2, hQ_map2]⟩, hnot⟩
  · rw [hP_map0, hP_map1]
  · rw [hP_map0, hP_map2]
  · rw [hQ_map1, hQ_map2]
  · rw [hQ_map1, hP_map0]

end PaperLib.ProbabilityTheory
