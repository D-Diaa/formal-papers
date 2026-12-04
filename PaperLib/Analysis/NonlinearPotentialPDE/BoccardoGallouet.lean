/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedBounds

import PaperLib.MeasureTheory.Function.VitaliConvergence
import TauCeti.Analysis.Sobolev.FiniteMeasure

/-!
# Mass Bounds, Slab Energy Bounds, and Unified Boccardo–Gallouët $L^r$ Estimates

Mass bounds, slab energy bounds, and unified Boccardo–Gallouët $L^r$ flux estimates for signed
renormalized $p$-Laplace solutions on bounded open domains $\Omega \subseteq \mathbb{R}^N$,
accompanying `PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedBounds`:

1. **Renormalized mass and slab energy estimates**: uniform upper bounds on the positive and
   negative renormalized measure masses and positive/negative slab energies
   $\int_{\{a < \pm u < b\}} \|\nabla u\|^p$, with negative-side estimates obtained by
   sign-reversal symmetry (`isSignedRenormalizedPLaplaceSol_neg`).
2. **Unified Sobolev superlevel decay and Boccardo–Gallouët $L^r$ gradient bound**: subcritical
   Sobolev embedding constants for `HasWeakDirichletGrad` without boundary regularity, superlevel
   measure decay from linear truncation energy growth $\int_\Omega \|\nabla T_k(u)\|^p \le k M$,
   and the uniform $L^r(\Omega)$ flux estimate for $J_p(\nabla u)$ valid for all $1 < p \le N$
   (including $p = N$) and $1 < r < N / (N - 1)$.

## Main declarations

* `TauCeti.PDE.renormLamPos_mass_le`: uniform upper bound on the positive
  renormalized measure mass `(renormLamPos hu k Ω).toReal`.
* `TauCeti.PDE.renormLamNeg_mass_le`: uniform upper bound on the negative
  renormalized measure mass `(renormLamNeg hu k Ω).toReal`.
* `TauCeti.PDE.integral_slab_pos_le`: positive slab energy estimate on
  `{x ∈ Ω | a < u x < b}` for `0 ≤ a < b`.
* `TauCeti.PDE.integral_slab_neg_le`: negative slab energy estimate on
  `{x ∈ Ω | -b < u x < -a}` for `0 ≤ a < b`.
* `TauCeti.PDE.exists_sobolev_const_of_hasWeakDirichletGrad`: subcritical Sobolev embedding
  constant for `HasWeakDirichletGrad` functions on bounded open domains.
* `TauCeti.PDE.measure_abs_ge_le_of_trunc_bound`: superlevel measure decay from linear truncation
  energy growth.
* `TauCeti.PDE.exists_pLaplaceVec_Lp_bound_of_trunc_bound`: unified Boccardo–Gallouët $L^r$ flux
  bound for `1 < p ≤ N` and `1 < r < N / (N - 1)`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

/-! ### 1. Renormalized Mass Bounds and Slab Energy Estimates -/

section MassAndSlabBounds

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
  {f : EuclideanSpace ℝ (Fin N) → ℝ}
  {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {u : EuclideanSpace ℝ (Fin N) → EReal}

private theorem renormLamPos_mass_le_aux
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Pos μ₀Neg μsPos : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ₀P : IsFiniteMeasure (μ₀Pos.restrict Ω))
    (hμ₀N : IsFiniteMeasure (μ₀Neg.restrict Ω))
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_m : Measurable u)
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos lamNeg : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (h_hw : ∀ k : ℝ, 0 < k →
      HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k))
    (h_strict : ∀ k : ℝ, 0 < k → gradTrunc k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal) then gradU x else 0)
    (h_concP : ∀ k : ℝ, 0 < k → lamPos k {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ = 0)
    (h_concN : ∀ k : ℝ, 0 < k → lamNeg k {x | x ∈ Ω ∧ u x = ((-k : ℝ) : EReal)}ᶜ = 0)
    (h_narrowP : TendstoNarrowOn Ω atTop lamPos μsPos)
    (h_renorm : ∀ k : ℝ, 0 < k → ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
          ⟪pLaplaceVec p (gradU x), gradPhi x⟫_ℝ ∂volume) -
        (∫ x in Ω, φ x ∂(lamPos k)) + (∫ x in Ω, φ x ∂(lamNeg k)) =
      (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Pos) -
        (∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, φ x ∂μ₀Neg))
    {C_TV : ℝ}
    (hTV : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)| ≤ B * C_TV)
    {k : ℝ} (hk : 0 < k) :
    (lamPos k Ω).toReal ≤ (μsPos Ω).toReal + C_TV := by
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (symmTruncEReal k (u x) - 0) 0
  let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ if 0 < symmTruncEReal k (u x) then gradTrunc k x else 0
  have hφ_hw : HasWeakDirichletGrad p Ω φ gφ :=
    (h_hw k hk).posPartAbove hp hΩ hΩb le_rfl
  have hφ_bdd : ∀ x, |φ x| ≤ k := fun x ↦ by
    have h1 := abs_symmTruncEReal_le hk.le (u x)
    rw [abs_le] at h1 ⊢
    simp only [φ, sub_zero]
    exact ⟨by linarith [le_max_right (symmTruncEReal k (u x)) 0], max_le h1.2 hk.le⟩
  have hM_le : ∀ M : ℝ, k < M → (lamPos k Ω).toReal ≤ (lamPos M Ω).toReal + C_TV :=
    fun M hM ↦ by
      have hMpos : 0 < M := hk.trans hM
      have hreq_k := h_renorm k hk φ gφ hφ_hw ⟨k, hφ_bdd⟩
      have hreq_M := h_renorm M hMpos φ gφ hφ_hw ⟨k, hφ_bdd⟩
      set Sk := {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}
      set SM := {y | y ∈ Ω ∧ ((-M : ℝ) : EReal) < u y ∧ u y < (M : EReal)}
      have hSk_m : MeasurableSet Sk :=
        hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu_m).inter
          (measurableSet_lt hu_m measurable_const))
      have hSM_m : MeasurableSet SM :=
        hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu_m).inter
          (measurableSet_lt hu_m measurable_const))
      have hSk_sub : Sk ⊆ SM := fun y ⟨hyΩ, h1, h2⟩ ↦
        ⟨hyΩ, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans h1,
          h2.trans (EReal.coe_lt_coe_iff.mpr hM)⟩
      have hgrad_eq : ∫ x in Sk, ⟪pLaplaceVec p (gradU x), gφ x⟫_ℝ ∂volume =
          ∫ x in SM, ⟪pLaplaceVec p (gradU x), gφ x⟫_ℝ ∂volume := by
        rw [← inter_eq_right.mpr (fun _ hx ↦ hx.1 : Sk ⊆ Ω), ← setIntegral_indicator hSk_m,
          ← inter_eq_right.mpr (fun _ hx ↦ hx.1 : SM ⊆ Ω), ← setIntegral_indicator hSM_m]
        refine integral_congr_ae ?_
        filter_upwards [h_strict k hk, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
        by_cases hxSk : x ∈ Sk
        · rw [indicator_of_mem hxSk, indicator_of_mem (hSk_sub hxSk)]
        · have hnot : ¬(((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)) :=
            fun h ↦ hxSk ⟨hxΩ, h⟩
          have hg0 : gφ x = 0 := by
            simp only [gφ, indicator_of_mem hxΩ, hgt, hnot, ↓reduceIte, ite_self]
          rw [indicator_of_notMem hxSk]
          by_cases hxSM : x ∈ SM
          · rw [indicator_of_mem hxSM, hg0, inner_zero_right]
          · rw [indicator_of_notMem hxSM]
      have hlamPk : ∫ x in Ω, φ x ∂(lamPos k) = k * (lamPos k Ω).toReal :=
        setIntegral_eq_const_mul_toReal_of_concentrated (h_concP k hk) fun x _ hx ↦ by
          dsimp only [φ]
          rw [hx, symmTruncEReal_coe, symmTrunc_def]
          simp only [max_def, min_def]; split_ifs <;> linarith
      have hlamNk : ∫ x in Ω, φ x ∂(lamNeg k) = 0 := by
        rw [setIntegral_eq_const_mul_toReal_of_concentrated (h_concN k hk) (c := 0) fun x _ hx ↦ by
          dsimp only [φ]
          rw [hx, symmTruncEReal_coe, symmTrunc_def]
          simp only [max_def, min_def]; split_ifs <;> linarith, zero_mul]
      have hlamPM : ∫ x in Ω, φ x ∂(lamPos M) = k * (lamPos M Ω).toReal :=
        setIntegral_eq_const_mul_toReal_of_concentrated (h_concP M hMpos) fun x _ hx ↦ by
          dsimp only [φ]
          rw [hx, symmTruncEReal_coe, symmTrunc_def]
          simp only [max_def, min_def]; split_ifs <;> linarith
      have hlamNM : ∫ x in Ω, φ x ∂(lamNeg M) = 0 := by
        rw [setIntegral_eq_const_mul_toReal_of_concentrated (h_concN M hMpos) (c := 0)
          fun x _ hx ↦ by
          dsimp only [φ]
          rw [hx, symmTruncEReal_coe, symmTrunc_def]
          simp only [max_def, min_def]; split_ifs <;> linarith, zero_mul]
      have hφ_meas : Measurable φ :=
        (((continuous_symmTruncEReal hk.le).sub continuous_const).max continuous_const).measurable
          |>.comp hu_m
      have hdiff_mu : ∀ (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure (μ.restrict Ω)],
          (∫ x in SM, φ x ∂μ) - (∫ x in Sk, φ x ∂μ) =
            ∫ x in Ω, (SM \ Sk).indicator φ x ∂μ := fun μ _ ↦ by
        have hφ_int : IntegrableOn φ Ω μ :=
          Integrable.of_bound hφ_meas.aestronglyMeasurable k
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bdd x)
        have hdisj : Disjoint Sk (SM \ Sk) := disjoint_sdiff_self_right
        have hunion : Sk ∪ (SM \ Sk) = SM := union_sdiff_cancel hSk_sub
        have hsp := setIntegral_union hdisj (hSM_m.diff hSk_m)
          (hφ_int.mono_set (fun _ hx ↦ hx.1)) (hφ_int.mono_set (fun _ hx ↦ hx.1.1))
        rw [hunion] at hsp
        have hres : ∫ x in SM \ Sk, φ x ∂μ = ∫ x in Ω, (SM \ Sk).indicator φ x ∂μ := by
          rw [setIntegral_indicator (hSM_m.diff hSk_m),
            inter_eq_right.mpr (show SM \ Sk ⊆ Ω from fun _ hx ↦ hx.1.1)]
        linarith
      have hdiff_eq : ((∫ x in SM, φ x ∂μ₀Pos) - (∫ x in SM, φ x ∂μ₀Neg)) -
          ((∫ x in Sk, φ x ∂μ₀Pos) - (∫ x in Sk, φ x ∂μ₀Neg)) =
          (∫ x in Ω, (SM \ Sk).indicator φ x ∂μ₀Pos) -
            (∫ x in Ω, (SM \ Sk).indicator φ x ∂μ₀Neg) := by
        linarith [hdiff_mu μ₀Pos, hdiff_mu μ₀Neg]
      have hψb : ∀ x, |(SM \ Sk).indicator φ x| ≤ k := fun x ↦ by
        by_cases hx : x ∈ SM \ Sk
        · rw [indicator_of_mem hx]; exact hφ_bdd x
        · rw [indicator_of_notMem hx, abs_zero]; exact hk.le
      have hRHS_le := (le_abs_self _).trans (hTV (hφ_meas.indicator (hSM_m.diff hSk_m)) hk.le hψb)
      rw [hgrad_eq, hlamPk, hlamNk] at hreq_k
      rw [hlamPM, hlamNM] at hreq_M
      have hk_mul : k * ((lamPos k Ω).toReal - (lamPos M Ω).toReal) ≤ k * C_TV := by linarith
      nlinarith
  exact ge_of_tendsto
    ((tendsto_measure_toReal_of_tendstoNarrowOn h_narrowP).add tendsto_const_nhds)
    (eventually_atTop.mpr ⟨k + 1, fun M hM ↦ hM_le M (by linarith)⟩)

/-- Uniform upper bound on the positive renormalized measure mass `(renormLamPos hu k Ω).toReal`. -/
theorem renormLamPos_mass_le
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {C_TV : ℝ}
    (hTV : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)| ≤ B * C_TV)
    {k : ℝ} (hk : 0 < k) :
    (renormLamPos hu k Ω).toReal ≤ (μsPos Ω).toReal + C_TV := by
  have hd := isSignedCapacityDecomp_iff.mp hu.2.1
  exact renormLamPos_mass_le_aux hp hΩ hΩb hd.1 hd.2.1 hu.1
    (fun k hk ↦ hasWeakDirichletGrad_renormGradTrunc hu hk)
    (fun k hk ↦ gradTrunc_ae_strict hu hp hΩ hΩb hk)
    (fun k hk ↦ concentrated_renormLamPos hu hk)
    (fun k hk ↦ concentrated_renormLamNeg hu hk)
    (tendstoNarrowOn_renormLamPos hu)
    (fun k hk φ gradPhi hφ hφb ↦ renorm_eq_of_isSignedRenormalizedPLaplaceSol hu hk hφ hφb)
    hTV hk

/-- Uniform upper bound on the negative renormalized measure mass `(renormLamNeg hu k Ω).toReal`. -/
theorem renormLamNeg_mass_le
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {C_TV : ℝ}
    (hTV : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)| ≤ B * C_TV)
    {k : ℝ} (hk : 0 < k) :
    (renormLamNeg hu k Ω).toReal ≤ (μsNeg Ω).toReal + C_TV := by
  have hd := isSignedCapacityDecomp_iff.mp hu.2.1
  refine renormLamPos_mass_le_aux hp hΩ hΩb hd.2.1 hd.1 (u := -u) hu.1.neg
    (gradU := -renormGradU hu)
    (gradTrunc := fun k ↦ Ω.indicator (-renormGradTrunc hu k))
    (lamPos := renormLamNeg hu) (lamNeg := renormLamPos hu)
    (fun k hk ↦ by
      have hfun : (fun x ↦ symmTruncEReal k ((-u) x)) = -(fun x ↦ symmTruncEReal k (u x)) :=
        funext fun x ↦ symmTruncEReal_neg hk.le (u x)
      rw [hfun]
      exact (hasWeakDirichletGrad_renormGradTrunc hu hk).neg hp hΩ)
    (fun k hk ↦ by
      filter_upwards [gradTrunc_ae_strict hu hp hΩ hΩb hk, ae_restrict_mem hΩ.measurableSet] with
        x hgt hxΩ
      rw [indicator_of_mem hxΩ, Pi.neg_apply, hgt]
      have hiff : (((-k : ℝ) : EReal) < (-u) x ∧ (-u) x < (k : EReal)) ↔
          (((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)) := by
        simp only [Pi.neg_apply, EReal.coe_neg]
        constructor <;> rintro ⟨a, b⟩
        · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr b,
            by simpa using EReal.neg_lt_neg_iff.mpr a⟩
        · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr b,
            by simpa using EReal.neg_lt_neg_iff.mpr a⟩
      by_cases h : ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
      · have h' := hiff.mpr h
        simp only [Pi.neg_apply] at h' ⊢
        simp only [h, h', and_self, ↓reduceIte]
      · have h' : ¬(((-k : ℝ) : EReal) < (-u) x ∧ (-u) x < (k : EReal)) := mt hiff.mp h
        simp only [Pi.neg_apply] at h' ⊢
        simp only [h, h', ↓reduceIte, neg_zero])
    (fun k hk ↦ by
      have heq : {x | x ∈ Ω ∧ (-u) x = (k : EReal)}ᶜ =
          {x | x ∈ Ω ∧ u x = ((-k : ℝ) : EReal)}ᶜ := by
        ext x; simp only [mem_compl_iff, mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg]
        exact not_congr (and_congr_right fun _ ↦
          ⟨fun h ↦ by simpa using congrArg Neg.neg h, fun h ↦ by simp [h]⟩)
      rw [heq]; exact concentrated_renormLamNeg hu hk)
    (fun k hk ↦ by
      have heq : {x | x ∈ Ω ∧ (-u) x = ((-k : ℝ) : EReal)}ᶜ =
          {x | x ∈ Ω ∧ u x = (k : EReal)}ᶜ := by
        ext x; simp only [mem_compl_iff, mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg]
        exact not_congr (and_congr_right fun _ ↦
          ⟨fun h ↦ by simpa using congrArg Neg.neg h, fun h ↦ by simp [h]⟩)
      rw [heq]; exact concentrated_renormLamPos hu hk)
    (tendstoNarrowOn_renormLamNeg hu)
    (fun k hk φ gradPhi hφ hφb ↦ by
      have hset : {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < (-u) y ∧ (-u) y < (k : EReal)} =
          {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)} := by
        ext y; simp only [mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg]
        refine and_congr_right fun _ ↦ ⟨fun ⟨a, b⟩ ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
        · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr b,
            by simpa using EReal.neg_lt_neg_iff.mpr a⟩
        · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr b,
            by simpa using EReal.neg_lt_neg_iff.mpr a⟩
      have hreq := renorm_eq_of_isSignedRenormalizedPLaplaceSol hu hk hφ hφb
      rw [hset]
      have hgrad : ∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
          ⟪pLaplaceVec p ((-renormGradU hu) x), gradPhi x⟫_ℝ ∂volume =
          -(∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)},
            ⟪pLaplaceVec p (renormGradU hu x), gradPhi x⟫_ℝ ∂volume) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp [Pi.neg_apply, pLaplaceVec_neg, inner_neg_left])
      linarith)
    (fun hψm hB hψb ↦ by rw [abs_sub_comm]; exact hTV hψm hB hψb) hk

/-- Positive slab energy bound for `0 ≤ a < b`:
`∫_{x ∈ Ω | a < u x < b} ‖∇u‖^p ≤ (b - a) * ((μsPos Ω).toReal + C_TV)`. -/
theorem integral_slab_pos_le
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {C_TV : ℝ}
    (hTV : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)| ≤ B * C_TV)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ x in {y | y ∈ Ω ∧ (a : EReal) < u y ∧ u y < (b : EReal)},
      ‖renormGradU hu x‖ ^ p ∂volume ≤ (b - a) * ((μsPos Ω).toReal + C_TV) := by
  have hb : 0 < b := ha.trans_lt hab
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (symmTruncEReal b (u x) - a) 0
  let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ if a < symmTruncEReal b (u x) then renormGradTrunc hu b x else 0
  have hφ_hw : HasWeakDirichletGrad p Ω φ gφ :=
    (hasWeakDirichletGrad_renormGradTrunc hu hb).posPartAbove hp hΩ hΩb ha
  have hφ_bdd : ∀ x, |φ x| ≤ b - a := fun x ↦ by
    have h1 := (abs_le.mp (abs_symmTruncEReal_le hb.le (u x))).2
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith)
  set Slab := {y | y ∈ Ω ∧ (a : EReal) < u y ∧ u y < (b : EReal)}
  have hSlab_m : MeasurableSet Slab :=
    hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu.1).inter
      (measurableSet_lt hu.1 measurable_const))
  have hbound_M : ∀ M : ℝ, b < M →
      ∫ x in Slab, ‖renormGradU hu x‖ ^ p ∂volume ≤
        (b - a) * ((renormLamPos hu M Ω).toReal + C_TV) := fun M hM ↦ by
    have hMpos : 0 < M := hb.trans hM
    have hreq := renorm_eq_of_isSignedRenormalizedPLaplaceSol hu hMpos hφ_hw ⟨b - a, hφ_bdd⟩
    set SM := {y | y ∈ Ω ∧ ((-M : ℝ) : EReal) < u y ∧ u y < (M : EReal)}
    have hSM_m : MeasurableSet SM :=
      hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu.1).inter
        (measurableSet_lt hu.1 measurable_const))
    have hgrad_eq : ∫ x in SM, ⟪pLaplaceVec p (renormGradU hu x), gφ x⟫_ℝ ∂volume =
        ∫ x in Slab, ‖renormGradU hu x‖ ^ p ∂volume := by
      rw [← inter_eq_right.mpr (fun _ hx ↦ hx.1 : SM ⊆ Ω), ← setIntegral_indicator hSM_m,
        ← inter_eq_right.mpr (fun _ hx ↦ hx.1 : Slab ⊆ Ω), ← setIntegral_indicator hSlab_m]
      refine integral_congr_ae ?_
      filter_upwards [gradTrunc_ae_strict hu hp hΩ hΩb hb, ae_restrict_mem hΩ.measurableSet] with
        x hgt hxΩ
      by_cases hxSlab : x ∈ Slab
      · have hxSM : x ∈ SM := ⟨hxΩ,
          (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hxSlab.2.1,
          hxSlab.2.2.trans (EReal.coe_lt_coe_iff.mpr hM)⟩
        have htb : ((-b : ℝ) : EReal) < u x ∧ u x < (b : EReal) :=
          ⟨(EReal.coe_lt_coe_iff.mpr (by linarith)).trans hxSlab.2.1, hxSlab.2.2⟩
        have htr_gt : a < symmTruncEReal b (u x) := by
          have h1 : (a : EReal) < u x := hxSlab.2.1
          have h2 : u x < (b : EReal) := hxSlab.2.2
          cases hu_eq : u x with
          | bot => rw [hu_eq] at h1; exact absurd h1 (not_lt_of_ge bot_le)
          | top => rw [hu_eq] at h2; exact absurd h2 (not_lt_of_ge le_top)
          | coe t =>
            rw [hu_eq] at h1 h2
            have hta : a < t := EReal.coe_lt_coe_iff.mp h1
            have htb' : t < b := EReal.coe_lt_coe_iff.mp h2
            rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right htb'.le,
              max_eq_right (by linarith)]
            exact hta
        rw [indicator_of_mem hxSM, indicator_of_mem hxSlab]
        simp only [gφ, indicator_of_mem hxΩ, htr_gt, hgt, htb, and_self, ↓reduceIte,
          inner_pLaplaceVec_self hp]
      · rw [indicator_of_notMem hxSlab]
        have hg0 : gφ x = 0 := by
          simp only [gφ, indicator_of_mem hxΩ, hgt]
          split_ifs with h1 h2
          · exfalso; refine hxSlab ⟨hxΩ, ?_, h2.2⟩
            cases hu_eq : u x with
            | bot => rw [hu_eq] at h2; exact absurd h2.1 (not_lt_of_ge bot_le)
            | top => rw [hu_eq] at h2; exact absurd h2.2 (not_lt_of_ge le_top)
            | coe t =>
              rw [hu_eq] at h1 h2
              have htb' : t < b := EReal.coe_lt_coe_iff.mp h2.2
              have hmb' : -b < t := EReal.coe_lt_coe_iff.mp h2.1
              rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right htb'.le,
                max_eq_right hmb'.le] at h1
              exact EReal.coe_lt_coe_iff.mpr h1
          · rfl
          · rfl
        by_cases hxSM : x ∈ SM
        · rw [indicator_of_mem hxSM, hg0, inner_zero_right]
        · rw [indicator_of_notMem hxSM]
    have hlamP : ∫ x in Ω, φ x ∂(renormLamPos hu M) =
        (b - a) * (renormLamPos hu M Ω).toReal :=
      setIntegral_eq_const_mul_toReal_of_concentrated (concentrated_renormLamPos hu hMpos)
        fun x _ hx ↦ by
          dsimp only [φ]
          rw [hx, symmTruncEReal_coe, symmTrunc_def]
          simp only [max_def, min_def]; split_ifs <;> linarith
    have hlamN : ∫ x in Ω, φ x ∂(renormLamNeg hu M) = 0 := by
      rw [setIntegral_eq_const_mul_toReal_of_concentrated (concentrated_renormLamNeg hu hMpos)
        (c := 0) fun x _ hx ↦ by
          dsimp only [φ]
          rw [hx, symmTruncEReal_coe, symmTrunc_def]
          simp only [max_def, min_def]; split_ifs <;> linarith, zero_mul]
    have hRHS_eq : (∫ x in SM, φ x ∂μ₀Pos) - (∫ x in SM, φ x ∂μ₀Neg) =
        (∫ x in Ω, SM.indicator φ x ∂μ₀Pos) - (∫ x in Ω, SM.indicator φ x ∂μ₀Neg) := by
      congr 1 <;> rw [setIntegral_indicator hSM_m,
        inter_eq_right.mpr (show SM ⊆ Ω from fun _ hx ↦ hx.1)]
    have hψm : Measurable (SM.indicator φ) :=
      ((((continuous_symmTruncEReal hb.le).sub continuous_const).max continuous_const).measurable
        |>.comp hu.1).indicator hSM_m
    have hψb : ∀ x, |SM.indicator φ x| ≤ b - a := fun x ↦ by
      by_cases hx : x ∈ SM
      · rw [indicator_of_mem hx]; exact hφ_bdd x
      · rw [indicator_of_notMem hx, abs_zero]; linarith
    have hRHS_le := (le_abs_self _).trans (hTV hψm (by linarith) hψb)
    rw [hgrad_eq, hlamP, hlamN, hRHS_eq] at hreq
    linarith
  exact ge_of_tendsto
    (tendsto_const_nhds.mul
      ((tendsto_measure_toReal_of_tendstoNarrowOn (tendstoNarrowOn_renormLamPos hu)).add
        tendsto_const_nhds))
    (eventually_atTop.mpr ⟨b + 1, fun M hM ↦ hbound_M M (by linarith)⟩)

/-- Negative slab energy bound for `0 ≤ a < b`:
`∫_{x ∈ Ω | -b < u x < -a} ‖∇u‖^p ≤ (b - a) * ((μsNeg Ω).toReal + C_TV)`. -/
theorem integral_slab_neg_le
    (hu : IsSignedRenormalizedPLaplaceSol p Ω μ₀Pos μ₀Neg μsPos μsNeg f g u)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {C_TV : ℝ}
    (hTV : ∀ {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂μ₀Pos) - (∫ x in Ω, ψ x ∂μ₀Neg)| ≤ B * C_TV)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ x in {y | y ∈ Ω ∧ ((-b : ℝ) : EReal) < u y ∧ u y < ((-a : ℝ) : EReal)},
      ‖renormGradU hu x‖ ^ p ∂volume ≤ (b - a) * ((μsNeg Ω).toReal + C_TV) := by
  have h := integral_slab_pos_le (isSignedRenormalizedPLaplaceSol_neg hp hΩ hu) hp hΩ hΩb
    (fun hψm hB hψb ↦ by rw [abs_sub_comm]; exact hTV hψm hB hψb) ha hab
  set Slab := {y | y ∈ Ω ∧ ((-b : ℝ) : EReal) < u y ∧ u y < ((-a : ℝ) : EReal)}
  have hset : {y | y ∈ Ω ∧ (a : EReal) < (-u) y ∧ (-u) y < (b : EReal)} = Slab := by
    ext y; simp only [Slab, mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr h2, by simpa using EReal.neg_lt_neg_iff.mpr h1⟩
    · exact ⟨by simpa using EReal.neg_lt_neg_iff.mpr h2, by simpa using EReal.neg_lt_neg_iff.mpr h1⟩
  have hnorm : ∫ x in Slab, ‖renormGradU (isSignedRenormalizedPLaplaceSol_neg hp hΩ hu) x‖ ^ p
      ∂volume = ∫ x in Slab, ‖renormGradU hu x‖ ^ p ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (fun _ hx ↦ hx.1 : Slab ⊆ Ω) le_rfl)
      (renormGradU_neg_ae hp hΩ hΩb hu)] with x hx
    rw [hx, Pi.neg_apply, norm_neg]
  rwa [hset, hnorm] at h

end MassAndSlabBounds

/-! ### 2. Unified Sobolev Superlevel Decay and Boccardo–Gallouët $L^r$ Bound -/

section BoccardoGallouet

variable {N : ℕ}

/-- Subcritical Sobolev embedding constant for `HasWeakDirichletGrad` functions on a bounded open
domain `Ω` (requiring no boundary regularity). -/
theorem exists_sobolev_const_of_hasWeakDirichletGrad [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ} (hpq : p ≤ q) (hδn : p⁻¹ - q⁻¹ < (N : ℝ)⁻¹) :
    ∃ C_sob : ℝ, 0 ≤ C_sob ∧
      ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
        {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        HasWeakDirichletGrad p Ω w gw →
        (eLpNorm w (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤
          C_sob * (eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, NeZero.pos N⟩) h
      simp at h0⟩⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 ≤ q := hp0.le.trans hpq
  let qNN : ℝ≥0 := ⟨q, hq0⟩
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  set δ := p⁻¹ - q⁻¹
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have hδn' : δ < (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ := by rwa [hfin]
  have hδ_eq : (ENNReal.ofReal p).toReal⁻¹ - (qNN : ℝ)⁻¹ = δ := by
    rw [ENNReal.toReal_ofReal hp0.le]; rfl
  have hpq' : ENNReal.ofReal p ≤ (qNN : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hpq
  set C_enn : ℝ≥0∞ :=
    ENNReal.ofReal ((finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ^
        (-(finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹) *
      ((1 - δ) / ((finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ - δ)) ^ (1 - δ)) *
      volume Ω ^ ((finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ - δ)
  have hC_ne : C_enn ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hδn'.le) hΩb.measure_lt_top.ne)
  refine ⟨C_enn.toReal, ENNReal.toReal_nonneg, fun {w gw} hw ↦ ?_⟩
  obtain ⟨u, huv, hug⟩ := toW1p0_of_hasWeakDirichletGrad hp1 hΩ hΩb hw
  have hsob := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
    (mu := volume) (Omega := U) (p := ENNReal.ofReal p)
    ENNReal.ofReal_ne_top hΩb.measure_lt_top.ne hpq' hδ_eq hδn' u.2
  have heq_v : eLpNorm w (ENNReal.ofReal q) (volume.restrict Ω) =
      eLpNorm (W1p.value (u : W1p volume U (ENNReal.ofReal p)) : EuclideanSpace ℝ (Fin N) → ℝ)
        qNN (volume.restrict Ω) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact eLpNorm_congr_ae huv.symm
  have heq_g : ‖W1p.gradient (u : W1p volume U (ENNReal.ofReal p))‖ₑ =
      eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω) := by
    rw [Lp.eNorm_def]; exact eLpNorm_congr_ae hug
  have hgw_ne : eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω) ≠ ⊤ :=
    (hasWeakDirichletGrad_iff.mp hw).2.2.1.eLpNorm_lt_top.ne
  rw [heq_v]
  calc (eLpNorm (W1p.value (u : W1p volume U (ENNReal.ofReal p)) : EuclideanSpace ℝ (Fin N) → ℝ)
          qNN (volume.restrict Ω)).toReal
      ≤ (C_enn * ‖W1p.gradient (u : W1p volume U (ENNReal.ofReal p))‖ₑ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC_ne (heq_g ▸ hgw_ne)) hsob
    _ = C_enn.toReal * (eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
        rw [heq_g, ENNReal.toReal_mul]

/-- Superlevel measure decay from linear truncation energy growth `∫_Ω ‖∇T_k(u)‖ ^ p ≤ k * M`. -/
theorem measure_abs_ge_le_of_trunc_bound {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ} (hpq : p ≤ q)
    {C_sob : ℝ} (hCsob_nn : 0 ≤ C_sob)
    (hsob : ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
      {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      HasWeakDirichletGrad p Ω w gw →
      (eLpNorm w (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤
        C_sob * (eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal)
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu_m : Measurable u)
    (htrunc : ∀ k : ℝ, 0 < k →
      HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k))
    {M : ℝ} (hM : 0 ≤ M)
    (hen : ∀ k : ℝ, 0 < k → ∫ x in Ω, ‖gradTrunc k x‖ ^ p ∂volume ≤ k * M)
    {k : ℝ} (hk : 0 < k) :
    (volume {x | x ∈ Ω ∧ ((k : EReal) ≤ u x ∨ u x ≤ ((-k : ℝ) : EReal))}).toReal ≤
      C_sob ^ q * M ^ (q / p) * k ^ (-(q * (p - 1) / p)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hp0.trans_le hpq
  have hgt_lp : MemLp (gradTrunc k) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp (htrunc k hk)).2.2.1
  have hnorm_g : (eLpNorm (gradTrunc k) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      (k * M) ^ (1 / p) := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hen k hk)
      (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← eLpNorm_toReal_rpow_eq_integral hp0 hgt_lp, ← Real.rpow_mul ENNReal.toReal_nonneg,
      mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hval_le : (eLpNorm (fun x ↦ symmTruncEReal k (u x)) (ENNReal.ofReal q)
      (volume.restrict Ω)).toReal ≤ C_sob * (k * M) ^ (1 / p) :=
    (hsob (htrunc k hk)).trans (mul_le_mul_of_nonneg_left hnorm_g hCsob_nn)
  set E := {x | x ∈ Ω ∧ ((k : EReal) ≤ u x ∨ u x ≤ ((-k : ℝ) : EReal))}
  have hEm : MeasurableSet E :=
    hΩ.measurableSet.inter ((measurableSet_le measurable_const hu_m).union
      (measurableSet_le hu_m measurable_const))
  have hval_lp : MemLp (fun x ↦ symmTruncEReal k (u x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    MemLp.of_bound
      ((continuous_symmTruncEReal hk.le).measurable.comp hu_m).aestronglyMeasurable
      k (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_symmTruncEReal_le hk.le _)
  have hint_q : ∫ x in Ω, |symmTruncEReal k (u x)| ^ q ∂volume ≤
      (C_sob * (k * M) ^ (1 / p)) ^ q := by
    have heq := eLpNorm_toReal_rpow_eq_integral hq0 hval_lp
    simp only [Real.norm_eq_abs] at heq
    rw [← heq]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hval_le hq0.le
  have hval_int : IntegrableOn (fun x ↦ |symmTruncEReal k (u x)| ^ q) Ω volume := by
    have hi := hval_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at hi
    rw [IntegrableOn]
    simpa only [Real.norm_eq_abs] using hi
  have hcheb : k ^ q * (volume E).toReal ≤ ∫ x in Ω, |symmTruncEReal k (u x)| ^ q ∂volume := by
    have h1 : k ^ q * (volume E).toReal = ∫ _ in E, k ^ q ∂volume := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    rw [h1]
    have hmono1 : ∫ _ in E, k ^ q ∂volume ≤ ∫ x in E, |symmTruncEReal k (u x)| ^ q ∂volume := by
      have : IsFiniteMeasure (volume.restrict E) :=
        ⟨by simpa using (measure_mono (fun _ hx ↦ hx.1 : E ⊆ Ω)).trans_lt hΩb.measure_lt_top⟩
      refine setIntegral_mono_on (integrable_const _) (hval_int.mono_set (fun _ hx ↦ hx.1))
        hEm fun x hx ↦ ?_
      have heq_k : |symmTruncEReal k (u x)| = k := by
        rcases hx.2 with hge | hle
        · cases hu : u x with
          | bot => rw [hu] at hge; exact absurd hge (not_le_of_gt (EReal.bot_lt_coe k))
          | top => simp [abs_of_pos hk]
          | coe t =>
            rw [hu] at hge
            have ht : k ≤ t := EReal.coe_le_coe_iff.mp hge
            rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left ht,
              max_eq_right (by linarith), abs_of_pos hk]
        · cases hu : u x with
          | bot => simp [abs_of_pos hk]
          | top => rw [hu] at hle; exact absurd hle (not_le_of_gt (EReal.coe_lt_top (-k)))
          | coe t =>
            rw [hu] at hle
            have ht : t ≤ -k := EReal.coe_le_coe_iff.mp hle
            rw [symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
              max_eq_left ht, abs_neg, abs_of_pos hk]
      rw [heq_k]
    exact hmono1.trans (setIntegral_mono_set hval_int (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hx ↦ hx.1))
  have hkq_pos : 0 < k ^ q := Real.rpow_pos_of_pos hk q
  have hrhs_eq : (C_sob * (k * M) ^ (1 / p)) ^ q / k ^ q =
      C_sob ^ q * M ^ (q / p) * k ^ (-(q * (p - 1) / p)) := by
    rw [Real.mul_rpow hCsob_nn (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_eq_div, Real.mul_rpow hk.le hM]
    have hpow : k ^ (q / p) / k ^ q = k ^ (-(q * (p - 1) / p)) := by
      rw [← Real.rpow_sub hk]; congr 1; field_simp; ring
    calc C_sob ^ q * (k ^ (q / p) * M ^ (q / p)) / k ^ q
        = C_sob ^ q * M ^ (q / p) * (k ^ (q / p) / k ^ q) := by ring
      _ = C_sob ^ q * M ^ (q / p) * k ^ (-(q * (p - 1) / p)) := by rw [hpow]
  rw [← hrhs_eq, le_div_iff₀ hkq_pos, mul_comm]
  exact hcheb.trans hint_q

/-- **Unified Boccardo–Gallouët $L^r$ gradient bound** valid for ALL $1 < p \le N$ (including
$p = N$) and ALL $1 < r < N / (N - 1)$: linear truncation energy growth
`∫_Ω ‖∇T_k(u)‖ ^ p ≤ k * M` implies `J_p(∇u) ∈ L^r(Ω)` with an explicit uniform bound depending
only on `N, p, Ω, r, M`. -/
theorem exists_pLaplaceVec_Lp_bound_of_trunc_bound [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {r : ℝ} (hr1 : 1 < r) (hrN : r < (N : ℝ) / ((N : ℝ) - 1))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_BG : ℝ, 0 ≤ C_BG ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → EReal}
        {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
        {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        Measurable u →
        (∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤) →
        AEStronglyMeasurable gradU (volume.restrict Ω) →
        (∀ k : ℝ, 0 < k →
          HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k) ∧
          gradTrunc k =ᵐ[volume.restrict Ω]
            fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then gradU x else 0) →
        (∀ k : ℝ, 0 < k → ∫ x in Ω, ‖gradTrunc k x‖ ^ p ∂volume ≤ k * M) →
        MemLp (fun x ↦ pLaplaceVec p (gradU x)) (ENNReal.ofReal r) (volume.restrict Ω) ∧
        ∫ x in Ω, ‖pLaplaceVec p (gradU x)‖ ^ r ∂volume ≤ C_BG := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hN1 : (1 : ℝ) < (N : ℝ) := hp1.trans_le hpN
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr hN1
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set s := r * (p - 1) / p
  have hs_pos : 0 < s := by positivity
  have hs_lt1 : s < 1 := by
    have hfrac : (p - 1) / p ≤ ((N : ℝ) - 1) / (N : ℝ) := by
      rw [div_le_div_iff₀ hp0 hN0]; nlinarith
    calc s = r * ((p - 1) / p) := by ring
      _ ≤ r * (((N : ℝ) - 1) / (N : ℝ)) := mul_le_mul_of_nonneg_left hfrac hr0.le
      _ < ((N : ℝ) / ((N : ℝ) - 1)) * (((N : ℝ) - 1) / (N : ℝ)) :=
          mul_lt_mul_of_pos_right hrN (by positivity)
      _ = 1 := by field_simp
  have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt1
  set inv_q0 := 1 / r - (p - 1) / p
  have hinv_q0_eq : inv_q0 = (1 - s) / r := by dsimp only [inv_q0, s]; field_simp
  have hinv_q0_pos : 0 < inv_q0 := by rw [hinv_q0_eq]; positivity
  have hgap_q0 : 1 / p - inv_q0 < 1 / (N : ℝ) := by
    have heq : 1 / p - inv_q0 = 1 - 1 / r := by dsimp only [inv_q0]; field_simp; ring
    rw [heq]
    have hinv_r : ((N : ℝ) - 1) / (N : ℝ) < 1 / r := by
      rw [div_lt_div_iff₀ hN0 hr0, one_mul]
      exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hNm1).mp hrN)
    have hsplit : ((N : ℝ) - 1) / (N : ℝ) = 1 - 1 / (N : ℝ) := by field_simp
    linarith
  set a := max (0 : ℝ) (1 / p - 1 / (N : ℝ))
  have ha_lt : a < inv_q0 := max_lt hinv_q0_pos (by linarith)
  set inv_q := (a + inv_q0) / 2
  have hinv_q_pos : 0 < inv_q := by
    have ha_nn : 0 ≤ a := le_max_left _ _
    dsimp only [inv_q]; linarith
  have hinv_q_lt : inv_q < inv_q0 := by dsimp only [inv_q]; linarith
  have hinv_q_gt_a : a < inv_q := by dsimp only [inv_q]; linarith
  set q := inv_q⁻¹
  have hpq : p ≤ q := by
    have hinv_lt_p : inv_q < 1 / p := by
      have : inv_q0 < 1 / p := by
        have h1 : 1 / p - inv_q0 = 1 - 1 / r := by dsimp only [inv_q0]; field_simp; ring
        have h2 : 1 / r < 1 := (div_lt_one hr0).mpr hr1
        linarith
      exact hinv_q_lt.trans this
    rw [one_div] at hinv_lt_p
    have hlt : p < q := by
      simpa only [q, inv_inv] using inv_strictAnti₀ hinv_q_pos hinv_lt_p
    exact hlt.le
  have hδn : p⁻¹ - q⁻¹ < (N : ℝ)⁻¹ := by
    rw [inv_inv]
    have h1 : 1 / p - 1 / (N : ℝ) ≤ a := le_max_right _ _
    rw [one_div, one_div] at h1
    linarith
  obtain ⟨C_sob, hCsob_nn, hsob⟩ :=
    exists_sobolev_const_of_hasWeakDirichletGrad hp1 hΩ hΩb hpq hδn
  set E := s - (1 - s) * (q * (p - 1) / p)
  have hE_neg : E < 0 := by
    have hq_gt : r / (1 - s) < q := by
      have h1 : r / (1 - s) = inv_q0⁻¹ := by rw [hinv_q0_eq, inv_div]
      rw [h1]
      exact inv_strictAnti₀ hinv_q_pos hinv_q_lt
    have hmul : r < (1 - s) * q := (div_lt_iff₀ h1ms).mp hq_gt |>.trans_eq (mul_comm _ _)
    have hfac : E = ((p - 1) / p) * (r - (1 - s) * q) := by dsimp only [E, s]; ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hmul)
  set ρ := (2 : ℝ) ^ E
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two E
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hE_neg
  set K₀ := M ^ s * (volume Ω).toReal ^ (1 - s)
  set K₁ := (2 : ℝ) ^ s * M ^ s * (C_sob ^ q * M ^ (q / p)) ^ (1 - s)
  set C_BG := K₀ + K₁ / (1 - ρ)
  have hC_nn : 0 ≤ C_BG := by
    have hK0 : 0 ≤ K₀ := by positivity
    have hK1 : 0 ≤ K₁ := by positivity
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
    positivity
  refine ⟨C_BG, hC_nn, fun {u gradU gradTrunc} hu_m hu_fin hgu_m htr hen ↦ ?_⟩
  have hasm_J : AEStronglyMeasurable (fun x ↦ pLaplaceVec p (gradU x)) (volume.restrict Ω) :=
    (continuous_pLaplaceVec hp1).comp_aestronglyMeasurable hgu_m
  set S₀ : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | x ∈ Ω ∧ ((-1 : ℝ) : EReal) < u x ∧ u x < (1 : EReal)}
  have hS₀_m : MeasurableSet S₀ :=
    hΩ.measurableSet.inter ((measurableSet_lt measurable_const hu_m).inter
      (measurableSet_lt hu_m measurable_const))
  let Am : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦
    {x | x ∈ Ω ∧ ((((2 : ℝ) ^ m : ℝ) : EReal) ≤ u x ∧ u x < (((2 : ℝ) ^ (m + 1) : ℝ) : EReal) ∨
      (((-(2 : ℝ) ^ (m + 1) : ℝ) : EReal) < u x ∧ u x ≤ (((-(2 : ℝ) ^ m : ℝ) : EReal))))}
  have hAm_m : ∀ m, MeasurableSet (Am m) := fun m ↦
    hΩ.measurableSet.inter (((measurableSet_le measurable_const hu_m).inter
      (measurableSet_lt hu_m measurable_const)).union
      ((measurableSet_lt measurable_const hu_m).inter (measurableSet_le hu_m measurable_const)))
  have hholder_shell : ∀ {S : Set (EuclideanSpace ℝ (Fin N))} {k : ℝ}, 0 < k →
      MeasurableSet S → S ⊆ Ω →
      (∀ x ∈ S, ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal)) →
      ∫⁻ x in S, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume ≤
        ENNReal.ofReal ((k * M) ^ s * (volume S).toReal ^ (1 - s)) := by
    intro S k hk hSm hSΩ hSbnd
    have hgt_lp : MemLp (gradTrunc k) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp (htr k hk).1).2.2.1
    have hae_S : ∀ᵐ x ∂(volume.restrict S), gradU x = gradTrunc k x := by
      filter_upwards [ae_mono (Measure.restrict_mono hSΩ le_rfl) (htr k hk).2,
        ae_restrict_mem hSm] with x hgt hxS
      simp only [hgt, hSbnd x hxS, and_self, ↓reduceIte]
    have hrew : ∫⁻ x in S, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume =
        ∫⁻ x in S, (‖gradTrunc k x‖ₑ ^ p) ^ s * (1 : ℝ≥0∞) ^ (1 - s) ∂volume := by
      refine lintegral_congr_ae (hae_S.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, ENNReal.one_rpow, mul_one, ← ofReal_norm, ← ofReal_norm, norm_pLaplaceVec hp1,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hr0.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs_pos.le,
        ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      congr 2; dsimp only [s]; field_simp
    rw [hrew]
    have hae_f : AEMeasurable (fun x ↦ ‖gradTrunc k x‖ₑ ^ p) (volume.restrict S) :=
      (hgt_lp.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hSΩ le_rfl)).eNorm.pow_const p
    have hae_g : AEMeasurable (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ≥0∞))
        (volume.restrict S) := aemeasurable_const
    have hholder : ∫⁻ x in S, (‖gradTrunc k x‖ₑ ^ p) ^ s * (1 : ℝ≥0∞) ^ (1 - s) ∂volume ≤
        (∫⁻ x in S, ‖gradTrunc k x‖ₑ ^ p ∂volume) ^ s *
          (∫⁻ _ in S, (1 : ℝ≥0∞) ∂volume) ^ (1 - s) :=
      ENNReal.lintegral_mul_norm_pow_le hae_f hae_g hs_pos.le h1ms.le (add_sub_cancel s 1)
    have hvol_fin : volume S ≠ ⊤ := ((measure_mono hSΩ).trans_lt hΩb.measure_lt_top).ne
    have h1 : ∫⁻ x in S, ‖gradTrunc k x‖ₑ ^ p ∂volume ≤ ENNReal.ofReal (k * M) := by
      calc ∫⁻ x in S, ‖gradTrunc k x‖ₑ ^ p ∂volume
          ≤ ∫⁻ x in Ω, ‖gradTrunc k x‖ₑ ^ p ∂volume := lintegral_mono_set hSΩ
        _ = ENNReal.ofReal (∫ x in Ω, ‖gradTrunc k x‖ ^ p ∂volume) :=
            lintegral_enorm_rpow_eq_ofReal_integral hp0 hgt_lp
        _ ≤ ENNReal.ofReal (k * M) := ENNReal.ofReal_le_ofReal (hen k hk)
    have h2 : ∫⁻ _ in S, (1 : ℝ≥0∞) ∂volume = ENNReal.ofReal (volume S).toReal := by
      simp [ENNReal.ofReal_toReal hvol_fin]
    calc ∫⁻ x in S, (‖gradTrunc k x‖ₑ ^ p) ^ s * (1 : ℝ≥0∞) ^ (1 - s) ∂volume
        ≤ (∫⁻ x in S, ‖gradTrunc k x‖ₑ ^ p ∂volume) ^ s *
            (∫⁻ _ in S, (1 : ℝ≥0∞) ∂volume) ^ (1 - s) := hholder
      _ ≤ ENNReal.ofReal (k * M) ^ s * ENNReal.ofReal (volume S).toReal ^ (1 - s) :=
          mul_le_mul' (ENNReal.rpow_le_rpow h1 hs_pos.le) (by rw [h2])
      _ = ENNReal.ofReal ((k * M) ^ s * (volume S).toReal ^ (1 - s)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs_pos.le,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1ms.le,
            ENNReal.ofReal_mul (by positivity)]
  have hS₀_le : ∫⁻ x in S₀, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume ≤ ENNReal.ofReal K₀ := by
    refine (hholder_shell one_pos hS₀_m (fun _ hx ↦ hx.1)
      fun x hx ↦ ⟨hx.2.1.le, hx.2.2.le⟩).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hΩb.measure_lt_top.ne (measure_mono (fun _ hx ↦ hx.1))) h1ms.le)
      (by positivity)
  have hAm_le : ∀ m : ℕ, ∫⁻ x in Am m, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume ≤
      ENNReal.ofReal (K₁ * ρ ^ m) := fun m ↦ by
    have hk_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hSbnd : ∀ x ∈ Am m, (((-((2 : ℝ) ^ (m + 1)) : ℝ) : EReal) ≤ u x ∧
        u x ≤ (((2 : ℝ) ^ (m + 1) : ℝ) : EReal)) := fun x hx ↦ by
      have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; linarith
      rcases hx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(EReal.coe_le_coe_iff.mpr (by linarith)).trans h1, h2.le⟩
      · exact ⟨h1.le, h2.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩
    refine (hholder_shell hk_pos (hAm_m m) (fun _ hx ↦ hx.1) hSbnd).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    let Em : Set (EuclideanSpace ℝ (Fin N)) := {x | x ∈ Ω ∧
      ((((2 : ℝ) ^ m : ℝ) : EReal) ≤ u x ∨ u x ≤ (((-((2 : ℝ) ^ m) : ℝ) : EReal)))}
    have hsub_sup : Am m ⊆ Em := fun x hx ↦ ⟨hx.1, hx.2.imp (fun h ↦ h.1) (fun h ↦ h.2)⟩
    have hEm_sub : Em ⊆ Ω := fun _ hx ↦ hx.1
    have hvol_m : (volume (Am m)).toReal ≤
        C_sob ^ q * M ^ (q / p) * ((2 : ℝ) ^ m) ^ (-(q * (p - 1) / p)) :=
      (ENNReal.toReal_mono ((measure_mono hEm_sub).trans_lt hΩb.measure_lt_top).ne
        (measure_mono hsub_sup)).trans
        (measure_abs_ge_le_of_trunc_bound hp1 hΩ hΩb hpq hCsob_nn hsob hu_m
          (fun k hk ↦ (htr k hk).1) hM hen h2m_pos)
    calc ((2 : ℝ) ^ (m + 1) * M) ^ s * (volume (Am m)).toReal ^ (1 - s)
        ≤ ((2 : ℝ) ^ (m + 1) * M) ^ s *
            (C_sob ^ q * M ^ (q / p) * ((2 : ℝ) ^ m) ^ (-(q * (p - 1) / p))) ^ (1 - s) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_m h1ms.le) (by positivity)
      _ = K₁ * (((2 : ℝ) ^ m) ^ s * ((2 : ℝ) ^ m) ^ (-(1 - s) * (q * (p - 1) / p))) := by
          rw [pow_succ', show 2 * (2 : ℝ) ^ m * M = 2 * M * (2 : ℝ) ^ m by ring,
            Real.mul_rpow (by positivity) h2m_pos.le, Real.mul_rpow zero_le_two hM,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h2m_pos.le]
          dsimp only [K₁]; ring_nf
      _ = K₁ * ρ ^ m := by
          congr 1
          rw [← Real.rpow_add h2m_pos,
            show s + -(1 - s) * (q * (p - 1) / p) = E by dsimp only [E]; ring,
            ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hcov : ∀ᵐ x ∂(volume.restrict Ω), x ∈ S₀ ∪ ⋃ m : ℕ, Am m := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hu_fin] with x hxΩ ⟨hbot, htop⟩
    cases hu : u x with
    | bot => exact absurd hu hbot
    | top => exact absurd hu htop
    | coe t =>
      by_cases ht1 : |t| < 1
      · left
        exact ⟨hxΩ, hu ▸ EReal.coe_lt_coe_iff.mpr (abs_lt.mp ht1).1,
          hu ▸ EReal.coe_lt_coe_iff.mpr (abs_lt.mp ht1).2⟩
      · right
        push Not at ht1
        have hex : ∃ n : ℕ, |t| < (2 : ℝ) ^ n := by
          obtain ⟨n, hn⟩ := exists_nat_gt |t|
          refine ⟨n, hn.trans ?_⟩
          exact_mod_cast Nat.lt_two_pow_self
        let k := Nat.find hex
        have hk_spec : |t| < (2 : ℝ) ^ k := Nat.find_spec hex
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
          rw [hk', pow_zero] at hk_spec
          linarith
        have hkm : (2 : ℝ) ^ (k - 1) ≤ |t| := by
          by_contra hlt
          push Not at hlt
          exact Nat.find_min hex (Nat.sub_lt hk_pos one_pos) hlt
        refine mem_iUnion.mpr ⟨k - 1, hxΩ, ?_⟩
        rw [Nat.sub_add_cancel hk_pos]
        rcases le_total 0 t with ht0 | ht0
        · left
          rw [abs_of_nonneg ht0] at hkm hk_spec
          exact ⟨hu ▸ EReal.coe_le_coe_iff.mpr hkm, hu ▸ EReal.coe_lt_coe_iff.mpr hk_spec⟩
        · right
          rw [abs_of_nonpos ht0] at hkm hk_spec
          exact ⟨hu ▸ EReal.coe_lt_coe_iff.mpr (by linarith),
            hu ▸ EReal.coe_le_coe_iff.mpr (by linarith)⟩
  have hlin : ∫⁻ x in Ω, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume ≤ ENNReal.ofReal C_BG := by
    have h1 : ∫⁻ x in Ω, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume ≤
        ∫⁻ x in S₀ ∪ ⋃ m : ℕ, Am m, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume := by
      have hm_u : MeasurableSet (S₀ ∪ ⋃ m : ℕ, Am m) := hS₀_m.union (MeasurableSet.iUnion hAm_m)
      calc ∫⁻ x in Ω, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume
          = ∫⁻ x in Ω, (S₀ ∪ ⋃ m : ℕ, Am m).indicator
              (fun x ↦ ‖pLaplaceVec p (gradU x)‖ₑ ^ r) x ∂volume :=
            lintegral_congr_ae (hcov.mono fun x hx ↦
              (indicator_of_mem hx (fun x ↦ ‖pLaplaceVec p (gradU x)‖ₑ ^ r)).symm)
        _ = ∫⁻ x in (S₀ ∪ ⋃ m : ℕ, Am m) ∩ Ω, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume := by
            rw [lintegral_indicator hm_u, Measure.restrict_restrict hm_u]
        _ ≤ ∫⁻ x in S₀ ∪ ⋃ m : ℕ, Am m, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume :=
            lintegral_mono_set inter_subset_left
    have hsum_real : ∑' m : ℕ, K₁ * ρ ^ m = K₁ / (1 - ρ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_pos.le hρ_lt1, div_eq_mul_inv]
    have hsum_enn : ∑' m : ℕ, ENNReal.ofReal (K₁ * ρ ^ m) = ENNReal.ofReal (K₁ / (1 - ρ)) := by
      rw [← hsum_real, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
        ((hasSum_geometric_of_lt_one hρ_pos.le hρ_lt1).mul_left K₁).summable]
    calc ∫⁻ x in Ω, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume
        ≤ ∫⁻ x in S₀ ∪ ⋃ m : ℕ, Am m, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume := h1
      _ ≤ (∫⁻ x in S₀, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume) +
            ∫⁻ x in ⋃ m : ℕ, Am m, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in S₀, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume) +
            ∑' m : ℕ, ∫⁻ x in Am m, ‖pLaplaceVec p (gradU x)‖ₑ ^ r ∂volume :=
          add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ ≤ ENNReal.ofReal K₀ + ∑' m : ℕ, ENNReal.ofReal (K₁ * ρ ^ m) :=
          add_le_add hS₀_le (tsum_le_tsum hAm_le)
      _ = ENNReal.ofReal C_BG := by
          rw [hsum_enn, ← ENNReal.ofReal_add (by positivity)
            (div_nonneg (by positivity) (sub_pos.mpr hρ_lt1).le)]
  have hmem : MemLp (fun x ↦ pLaplaceVec p (gradU x)) (ENNReal.ofReal r) (volume.restrict Ω) := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
        ENNReal.ofReal_ne_top hasm_J,
      ENNReal.toReal_ofReal hr0.le]
    exact (ENNReal.rpow_le_rpow hlin (by positivity)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  refine ⟨hmem, ?_⟩
  rw [lintegral_enorm_rpow_eq_ofReal_integral hr0 hmem] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hlin

end BoccardoGallouet

end TauCeti.PDE

end
