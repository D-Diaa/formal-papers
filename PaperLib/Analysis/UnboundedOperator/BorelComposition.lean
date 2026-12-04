/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.BorelCalculus
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Topology.Algebra.Module.LinearPMap.Restrict

import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Borel Functional Calculus Composition and Spectral Subspace Inclusion

This module establishes multiplicative composition laws and spectral-subspace inclusion theorems
for the unbounded measurable Borel functional calculus of a projection-valued measure and for
bounded normal operators on a complex Hilbert space.

## Main declarations

* `TauCeti.ProjValMeasure.pcomp_borelCalculus_domain`: exact domain identity
  `D(φ(P) ∘ ψ(P)) = D(ψ(P)) ⊓ D((φ * ψ)(P))`.
* `TauCeti.ProjValMeasure.pcomp_borelCalculus_le`,
  `TauCeti.ProjValMeasure.pcomp_borelCalculus_eq_iff`: operator inclusion `φ(P) ∘ ψ(P) ≤ (φ * ψ)(P)`
  and exact equality criterion.
* `TauCeti.ProjValMeasure.isClosed_range_proj`,
  `TauCeti.ProjValMeasure.isInvariant_borelCalculus_range_proj`,
  `TauCeti.ProjValMeasure.isClosed_restrict_borelCalculus_range_proj`,
  `TauCeti.ProjValMeasure.spectrum_restrict_borelCalculus_subset_closure_image`: closedness and
  invariance of `ran(P(B))` under `φ(P)` and spectral inclusion
  `σ(φ(P)|_{ran(P(B))}) ⊆ closure(φ  B)`.
* `ContinuousLinearMap.commute_spectralPVM_proj`,
  `ContinuousLinearMap.isReducing_range_spectralPVM_proj`,
  `ContinuousLinearMap.mapsTo_range_spectralPVM_proj`,
  `ContinuousLinearMap.spectrum_restrict_range_spectralPVM_proj_subset`: spectral-subspace
  reduction and `σ(a|_{ran(P_a(B))}) ⊆ closure B` for bounded normal operators `a`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal


namespace TauCeti.ProjValMeasure

section BorelCalculusComposition

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Domain of a product composition in the unbounded Borel functional calculus**
(Rudin, Theorem 13.24(d)): for measurable `φ ψ : X → ℂ`,
`D(φ(P) ∘ ψ(P)) = D(ψ(P)) ⊓ D((φ * ψ)(P))`. -/
theorem pcomp_borelCalculus_domain (P : ProjValMeasure X H) {φ ψ : X → ℂ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (PaperLib.LinearPMap.pcomp (P.borelCalculus φ hφ) (P.borelCalculus ψ hψ)).domain =
      P.borelCalculusDomain ψ ⊓ P.borelCalculusDomain (φ * ψ) := by
  have hφψ : Measurable (φ * ψ) := hφ.mul hψ
  ext h
  rw [PaperLib.LinearPMap.mem_pcomp_domain, Submodule.mem_inf]
  have hen (x : X) : ‖(φ * ψ) x‖ₑ ^ 2 = ‖ψ x‖ₑ ^ 2 * ‖φ x‖ₑ ^ 2 := by
    simp only [Pi.mul_apply, eNorm_mul]
    ring
  have hmem_dom (f : X → ℂ) (hf : Measurable f) (x : H) :
      x ∈ P.borelCalculusDomain f ↔ x ∈ (P.borelCalculus f hf).domain := by
    rw [mem_borelCalculus_domain_iff, mem_borelCalculusDomain_iff]
  constructor
  · rintro ⟨hh, hψh⟩
    refine ⟨(hmem_dom ψ hψ h).mpr hh, (hmem_dom (φ * ψ) hφψ h).mpr ?_⟩
    rw [mem_borelCalculus_domain_iff_lintegral_lt_top] at hψh ⊢
    rw [P.diag_borelCalculus_apply hψ ⟨h, hh⟩,
      lintegral_withDensity_eq_lintegral_mul _ (hψ.eNorm.pow_const 2) (hφ.eNorm.pow_const 2)] at hψh
    exact lt_of_eq_of_lt (lintegral_congr hen) hψh
  · rintro ⟨hh, hφψh⟩
    have hh' := (hmem_dom ψ hψ h).mp hh
    have hφψh' := (hmem_dom (φ * ψ) hφψ h).mp hφψh
    refine ⟨hh', ?_⟩
    rw [mem_borelCalculus_domain_iff_lintegral_lt_top] at hφψh' ⊢
    rw [P.diag_borelCalculus_apply hψ ⟨h, hh'⟩,
      lintegral_withDensity_eq_lintegral_mul _ (hψ.eNorm.pow_const 2) (hφ.eNorm.pow_const 2)]
    exact lt_of_eq_of_lt (lintegral_congr fun x ↦ (hen x).symm) hφψh'

private def prodCutSet (φ ψ : X → ℂ) (n : ℕ) : Set X :=
  {x : X | ‖φ x‖ ≤ (n : ℝ) ∧ ‖ψ x‖ ≤ (n : ℝ)}

private lemma measurableSet_prodCutSet {φ ψ : X → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (n : ℕ) : MeasurableSet (prodCutSet φ ψ n) :=
  (measurableSet_le hφ.norm measurable_const).inter (measurableSet_le hψ.norm measurable_const)

omit [MeasurableSpace X] in
private lemma mem_prodCutSet_eventually (φ ψ : X → ℂ) (x : X) :
    ∀ᶠ n : ℕ in atTop, x ∈ prodCutSet φ ψ n := by
  filter_upwards [eventually_ge_atTop (max (Nat.ceil ‖φ x‖) (Nat.ceil ‖ψ x‖))] with n hn
  refine ⟨(Nat.le_ceil ‖φ x‖).trans ?_, (Nat.le_ceil ‖ψ x‖).trans ?_⟩
  · exact_mod_cast (le_max_left _ _).trans hn
  · exact_mod_cast (le_max_right _ _).trans hn

private lemma proj_borelCalculus_eq_integral_of_bound (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) {E : Set X} (hE : MeasurableSet E) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ E, ‖φ x‖ ≤ M) (u : (P.borelCalculus φ hφ).domain) :
    P.proj E hE (P.borelCalculus φ hφ u) =
      P.integral (BoundedBorelFunction.ofFunction (E.indicator φ) (hφ.indicator hE)
        ⟨M, hM, fun x ↦ by
          by_cases hx : x ∈ E
          · rw [indicator_of_mem hx]; exact hbound x hx
          · rw [indicator_of_notMem hx, norm_zero]; exact hM⟩) (u : H) := by
  set fE : BoundedBorelFunction X :=
    BoundedBorelFunction.ofFunction (E.indicator φ) (hφ.indicator hE)
      ⟨M, hM, fun x ↦ by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]; exact hbound x hx
        · rw [indicator_of_notMem hx, norm_zero]; exact hM⟩
  have hinter : (P.borelCalculus φ hφ).Intertwines (P.borelCalculus φ hφ) (P.proj E hE) :=
    P.intertwines_borelCalculus_of_forall_commute_proj
      (fun s hs ↦ P.proj_mul_comm E s hE hs) hφ
  refine ext_inner_left ℂ fun g ↦ ?_
  have hmem := hinter.mem_domain u
  have happ := hinter.apply_eq u
  have hinner := P.inner_borelCalculus_eq_integral hφ g ⟨P.proj E hE (u : H), hmem⟩
  have hlhs : ⟪g, P.proj E hE (P.borelCalculus φ hφ u)⟫_ℂ =
      ∫ᵛ (x : X), φ x ∂[ContinuousLinearMap.mul ℝ ℂ;
        P.polarizedComplexMeasure g (P.proj E hE (u : H))] := by
    rw [happ]
    exact hinner
  rw [hlhs, ← P.integral_indicator hE, P.polarizedComplexMeasure_integral_right _ g (u : H),
    VectorMeasure.integral_withDensity_mul ((BoundedBorelFunction.indicator E hE 1).integrable _)]
  have hfun : (fun x ↦ φ x * BoundedBorelFunction.indicator E hE 1 x) = ⇑fE := by
    funext x
    simp only [fE, BoundedBorelFunction.ofFunction_apply, BoundedBorelFunction.indicator_apply]
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hfun, P.integral_polarizedComplexMeasure_eq_inner_integral]

private lemma mem_borelCalculus_domain_of_proj_bound (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) {E : Set X} (hE : MeasurableSet E) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ x ∈ E, ‖φ x‖ ≤ M) (u : H) :
    P.proj E hE u ∈ (P.borelCalculus φ hφ).domain := by
  rw [mem_borelCalculus_domain_iff]
  have hdiag : P.diag (P.proj E hE u) = (P.diag u).restrict E := by
    refine Measure.ext fun s hs ↦ ?_
    rw [← P.enorm_sq_proj_apply s hs, ← mul_apply_eq_comp, P.proj_inter s E hs hE,
      P.enorm_sq_proj_apply, Measure.restrict_apply hs]
  rw [hdiag]
  refine Integrable.mono' (integrable_const (M ^ 2))
    (hφ.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hE] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2

/-- **Product composition inclusion** (Rudin, Theorem 13.24(d)):
`φ(P) ∘ ψ(P) ≤ (φ * ψ)(P)` for all measurable `φ ψ : X → ℂ`. -/
theorem pcomp_borelCalculus_le (P : ProjValMeasure X H) {φ ψ : X → ℂ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    PaperLib.LinearPMap.pcomp (P.borelCalculus φ hφ) (P.borelCalculus ψ hψ) ≤
      P.borelCalculus (φ * ψ) (hφ.mul hψ) := by
  have hφψ : Measurable (φ * ψ) := hφ.mul hψ
  have hdom_le :
      (PaperLib.LinearPMap.pcomp (P.borelCalculus φ hφ) (P.borelCalculus ψ hψ)).domain ≤
        (P.borelCalculus (φ * ψ) hφψ).domain := by
    intro x hx
    rw [P.pcomp_borelCalculus_domain hφ hψ] at hx
    rw [mem_borelCalculus_domain_iff, ← mem_borelCalculusDomain_iff]
    exact hx.2
  refine ⟨hdom_le, fun u v huv ↦ ?_⟩
  have hu_psi : (u : H) ∈ (P.borelCalculus ψ hψ).domain :=
    (PaperLib.LinearPMap.mem_pcomp_domain.mp u.2).1
  have hu_phi : P.borelCalculus ψ hψ ⟨(u : H), hu_psi⟩ ∈ (P.borelCalculus φ hφ).domain :=
    (PaperLib.LinearPMap.mem_pcomp_domain.mp u.2).2
  rw [PaperLib.LinearPMap.pcomp_apply_mk hu_psi hu_phi]
  have hstrong (w : H) :
      Tendsto (fun n : ℕ ↦ P.proj (prodCutSet φ ψ n) (measurableSet_prodCutSet hφ hψ n) w)
        atTop (𝓝 w) := by
    have hlim := P.tendsto_integral_apply_filter_of_dominated_convergence
      (F := fun n ↦ BoundedBorelFunction.indicator (prodCutSet φ ψ n)
        (measurableSet_prodCutSet hφ hψ n) 1)
      (f := 1) (M := 1)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ prodCutSet φ ψ n <;> simp [hx])
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [mem_prodCutSet_eventually φ ψ x] with n hn
        simp [hn]) w
    simpa only [P.integral_indicator, map_one, one_apply_eq_self] using hlim
  have ht1 := hstrong (P.borelCalculus φ hφ ⟨P.borelCalculus ψ hψ ⟨(u : H), hu_psi⟩, hu_phi⟩)
  have ht2 := hstrong (P.borelCalculus (φ * ψ) hφψ v)
  have heq :
      (fun n : ℕ ↦ P.proj (prodCutSet φ ψ n) (measurableSet_prodCutSet hφ hψ n)
        (P.borelCalculus φ hφ ⟨P.borelCalculus ψ hψ ⟨(u : H), hu_psi⟩, hu_phi⟩)) =
      fun n : ℕ ↦ P.proj (prodCutSet φ ψ n) (measurableSet_prodCutSet hφ hψ n)
        (P.borelCalculus (φ * ψ) hφψ v) := by
    funext n
    set E := prodCutSet φ ψ n
    have hE : MeasurableSet E := measurableSet_prodCutSet hφ hψ n
    rw [P.proj_borelCalculus_eq_integral_of_bound hφ hE (Nat.cast_nonneg n) (fun _ hx ↦ hx.1),
      P.proj_borelCalculus_eq_integral_of_bound hφψ hE (sq_nonneg (n : ℝ)) (fun x hx ↦ by
        rw [Pi.mul_apply, norm_mul, sq]
        exact mul_le_mul hx.1 hx.2 (norm_nonneg _) (Nat.cast_nonneg n))]
    set fφ : BoundedBorelFunction X := BoundedBorelFunction.ofFunction (E.indicator φ)
      (hφ.indicator hE) ⟨n, Nat.cast_nonneg n, fun x ↦ by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]; exact hx.1
        · rw [indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg n⟩
    set fψ : BoundedBorelFunction X := BoundedBorelFunction.ofFunction (E.indicator ψ)
      (hψ.indicator hE) ⟨n, Nat.cast_nonneg n, fun x ↦ by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]; exact hx.2
        · rw [indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg n⟩
    set fφψ : BoundedBorelFunction X := BoundedBorelFunction.ofFunction (E.indicator (φ * ψ))
      (hφψ.indicator hE) ⟨(n : ℝ) ^ 2, sq_nonneg (n : ℝ), fun x ↦ by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, Pi.mul_apply, norm_mul, sq]
          exact mul_le_mul hx.1 hx.2 (norm_nonneg _) (Nat.cast_nonneg n)
        · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg (n : ℝ)⟩
    have hfφ_mul : fφ = fφ * BoundedBorelFunction.indicator E hE 1 := by
      ext x; by_cases hx : x ∈ E <;> simp [fφ, hx]
    rw [hfφ_mul, map_mul, mul_apply_eq_comp, P.integral_indicator hE,
      P.proj_borelCalculus_eq_integral_of_bound hψ hE (Nat.cast_nonneg n) (fun _ hx ↦ hx.2),
      ← mul_apply_eq_comp, ← map_mul]
    have hprod_sym : fφ * fψ = fφψ := by
      ext x; by_cases hx : x ∈ E <;> simp [fφ, fψ, fφψ, hx]
    rw [hprod_sym, huv]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- **Equality criterion for product composition** (Rudin, Theorem 13.24(d)):
`φ(P) ∘ ψ(P) = (φ * ψ)(P)` iff their domains agree. -/
theorem pcomp_borelCalculus_eq_iff (P : ProjValMeasure X H) {φ ψ : X → ℂ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    PaperLib.LinearPMap.pcomp (P.borelCalculus φ hφ) (P.borelCalculus ψ hψ) =
      P.borelCalculus (φ * ψ) (hφ.mul hψ) ↔
      (PaperLib.LinearPMap.pcomp (P.borelCalculus φ hφ) (P.borelCalculus ψ hψ)).domain =
        P.borelCalculusDomain (φ * ψ) := by
  have hdom_eq : (P.borelCalculus (φ * ψ) (hφ.mul hψ)).domain = P.borelCalculusDomain (φ * ψ) := by
    ext h
    rw [mem_borelCalculus_domain_iff, mem_borelCalculusDomain_iff]
  rw [← hdom_eq]
  exact ⟨fun h ↦ congrArg LinearPMap.domain h,
    fun hdom ↦ LinearPMap.eq_of_le_of_domain_eq (P.pcomp_borelCalculus_le hφ hψ) hdom⟩

private lemma borelCalculus_const_sub_eq (P : ProjValMeasure X H) (lam : ℂ) {φ : X → ℂ}
    (hφ : Measurable φ) :
    P.borelCalculus (fun x ↦ lam - φ x) (measurable_const.sub hφ) =
      (((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
        P.borelCalculus φ hφ := by
  have hψ : Measurable (fun x ↦ lam - φ x) := measurable_const.sub hφ
  have hdom : (P.borelCalculus (fun x ↦ lam - φ x) hψ).domain =
      ((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
        P.borelCalculus φ hφ).domain := by
    ext u
    rw [mem_borelCalculus_domain_iff]
    change Integrable (fun x ↦ ‖lam - φ x‖ ^ 2) (P.diag u) ↔
      u ∈ (⊤ : Submodule ℂ H) ∧ u ∈ (P.borelCalculus φ hφ).domain
    rw [mem_borelCalculus_domain_iff]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro hint
      refine Integrable.mono' ((integrable_const (2 * ‖lam‖ ^ 2)).add (hint.const_mul 2))
        (hφ.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖φ x‖ ≤ ‖lam‖ + ‖lam - φ x‖ := by
        simpa [sub_sub_cancel] using norm_sub_le lam (lam - φ x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖lam‖ - ‖lam - φ x‖)]
    · intro hint
      refine Integrable.mono' ((integrable_const (2 * ‖lam‖ ^ 2)).add (hint.const_mul 2))
        (hψ.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri := norm_sub_le lam (φ x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖lam‖ - ‖φ x‖)]
  refine LinearPMap.ext hdom fun u hu1 hu2 ↦ ?_
  have hstrong (w : H) :
      Tendsto (fun n : ℕ ↦ P.proj (prodCutSet φ (fun _ ↦ lam) n)
        (measurableSet_prodCutSet hφ measurable_const n) w) atTop (𝓝 w) := by
    have hlim := P.tendsto_integral_apply_filter_of_dominated_convergence
      (F := fun n ↦ BoundedBorelFunction.indicator (prodCutSet φ (fun _ ↦ lam) n)
        (measurableSet_prodCutSet hφ measurable_const n) 1)
      (f := 1) (M := 1)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ prodCutSet φ (fun _ ↦ lam) n <;> simp [hx])
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [mem_prodCutSet_eventually φ (fun _ ↦ lam) x] with n hn
        simp [hn]) w
    simpa only [P.integral_indicator, map_one, one_apply_eq_self] using hlim
  have ht1 := hstrong (P.borelCalculus (fun x ↦ lam - φ x) hψ ⟨u, hu1⟩)
  have ht2 := hstrong (((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
      P.borelCalculus φ hφ) ⟨u, hu2⟩)
  have heq :
      (fun n : ℕ ↦ P.proj (prodCutSet φ (fun _ ↦ lam) n)
        (measurableSet_prodCutSet hφ measurable_const n)
        (P.borelCalculus (fun x ↦ lam - φ x) hψ ⟨u, hu1⟩)) =
      fun n : ℕ ↦ P.proj (prodCutSet φ (fun _ ↦ lam) n)
        (measurableSet_prodCutSet hφ measurable_const n)
        (((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
          P.borelCalculus φ hφ) ⟨u, hu2⟩) := by
    funext n
    set E := prodCutSet φ (fun _ ↦ lam) n
    have hE : MeasurableSet E := measurableSet_prodCutSet hφ measurable_const n
    rw [P.proj_borelCalculus_eq_integral_of_bound hψ hE (by positivity : (0 : ℝ) ≤ 2 * n)
      (fun _ hx ↦ (norm_sub_le lam (φ _)).trans (by linarith [hx.1, hx.2]))]
    have hsub_val : ((((lam • ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) -
        P.borelCalculus φ hφ) ⟨u, hu2⟩ = lam • u - P.borelCalculus φ hφ ⟨u, hu2.2⟩ := rfl
    rw [hsub_val, map_sub, ContinuousLinearMap.map_smul,
      P.proj_borelCalculus_eq_integral_of_bound hφ hE (Nat.cast_nonneg n) (fun _ hx ↦ hx.1),
      ← P.integral_indicator hE, ← smul_apply, ← _root_.map_smul,
      ← sub_apply, ← _root_.map_sub]
    refine DFunLike.congr_fun (congrArg P.integral ?_) u
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

end BorelCalculusComposition

section SpectralSubspaceInclusion

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The range of any PVM spectral projection `P.proj B hB` is a closed subspace of `H`. -/
theorem isClosed_range_proj (P : ProjValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    IsClosed (LinearMap.range (P.proj B hB : H →ₗ[ℂ] H) : Set H) := by
  have hEq : LinearMap.range (P.proj B hB : H →ₗ[ℂ] H) =
      LinearMap.ker (((1 : H →L[ℂ] H) - P.proj B hB : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (P.proj_apply_proj B hB x).symm, fun hy ↦ ⟨y, hy.symm⟩⟩
  rw [hEq]
  exact ((1 : H →L[ℂ] H) - P.proj B hB).isClosed_ker

/-- `LinearMap.range (P.proj B hB)` is invariant under `P.borelCalculus φ hφ`. -/
theorem isInvariant_borelCalculus_range_proj (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (B : Set X) (hB : MeasurableSet B) :
    (P.borelCalculus φ hφ).IsInvariant (LinearMap.range (P.proj B hB : H →ₗ[ℂ] H)) := by
  have hinter := P.intertwines_borelCalculus_of_forall_commute_proj
    (fun s hs ↦ P.proj_mul_comm B s hB hs) hφ
  rw [LinearPMap.isInvariant_iff]
  rintro x ⟨u, hu⟩
  have hPx : P.proj B hB (x : H) = (x : H) := by
    rw [← hu]
    exact P.proj_apply_proj B hB u
  refine ⟨P.borelCalculus φ hφ x, ?_⟩
  change P.proj B hB (P.borelCalculus φ hφ x) = P.borelCalculus φ hφ x
  rw [hinter.apply_eq x]
  congr 1
  exact Subtype.ext hPx

/-- Restricting `P.borelCalculus φ hφ` to `LinearMap.range (P.proj B hB)` yields a closed
operator. -/
theorem isClosed_restrict_borelCalculus_range_proj (P : ProjValMeasure X H) {φ : X → ℂ}
    (hφ : Measurable φ) (B : Set X) (hB : MeasurableSet B) :
    ((P.borelCalculus φ hφ).restrict
      (P.isInvariant_borelCalculus_range_proj hφ B hB).apply_mem).IsClosed :=
  (P.isClosed_borelCalculus hφ).restrict _

/-- **Spectral subspace inclusion for the unbounded Borel functional calculus**
(Dunford–Schwartz, Corollary X.2.6): the spectrum of `P.borelCalculus φ hφ` restricted to
`M = LinearMap.range (P.proj B hB)` is contained in `closure (φ '' B)`. -/
theorem spectrum_restrict_borelCalculus_subset_closure_image (P : ProjValMeasure X H)
    {φ : X → ℂ} (hφ : Measurable φ) (B : Set X) (hB : MeasurableSet B) :
    ((P.borelCalculus φ hφ).restrict
      (P.isInvariant_borelCalculus_range_proj hφ B hB).apply_mem).spectrum ⊆
      closure (φ '' B) := by
  set M : Submodule ℂ H := LinearMap.range (P.proj B hB : H →ₗ[ℂ] H)
  set A_M := (P.borelCalculus φ hφ).restrict
    (P.isInvariant_borelCalculus_range_proj hφ B hB).apply_mem
  intro lam hlam
  by_contra hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_closure.isOpen_compl) lam hnot
  have hlow : ∀ x ∈ B, δ ≤ ‖lam - φ x‖ := fun x hx ↦ by
    by_contra hlt
    have hmem : φ x ∈ Metric.ball lam δ := by
      simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using lt_of_not_ge hlt
    exact (hball hmem) (subset_closure ⟨x, hx, rfl⟩)
  let rSym : BoundedBorelFunction X :=
    BoundedBorelFunction.ofFunction (B.indicator fun x ↦ (lam - φ x)⁻¹)
      (((measurable_const.sub hφ).inv).indicator hB)
      ⟨δ⁻¹, inv_nonneg.mpr hδ.le, fun x ↦ by
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx, norm_inv]
          exact inv_anti₀ hδ (hlow x hx)
        · rw [indicator_of_notMem hx, norm_zero]
          exact inv_nonneg.mpr hδ.le⟩
  let R : H →L[ℂ] H := P.integral rSym
  have hPR : P.proj B hB * R = R := by
    rw [← P.integral_indicator hB, ← map_mul]
    congr 1; ext x; by_cases hx : x ∈ B <;> simp [rSym, hx]
  have hmaps : ∀ u ∈ M, R u ∈ M := fun u _ ↦
    ⟨R u, by
      change P.proj B hB (R u) = R u
      have h := congrArg (fun T : H →L[ℂ] H ↦ T u) hPR
      simpa only [mul_apply_eq_comp] using h⟩
  let R_M : M →L[ℂ] M := R.restrict hmaps
  have hψ : Measurable (fun x ↦ lam - φ x) := measurable_const.sub hφ
  have hprod_eq : ((fun x ↦ lam - φ x) * ⇑rSym) = ⇑(BoundedBorelFunction.indicator B hB 1) := by
    funext x
    by_cases hx : x ∈ B
    · have hne : lam - φ x ≠ 0 := fun h0 ↦ by
        have := hlow x hx; rw [h0, norm_zero] at this; linarith
      simp only [Pi.mul_apply, rSym, BoundedBorelFunction.ofFunction_apply, indicator_of_mem hx,
        BoundedBorelFunction.indicator_apply, BoundedBorelFunction.one_apply]
      exact mul_inv_cancel₀ hne
    · simp [rSym, hx]
  have hprod_eq' : (⇑rSym * (fun x ↦ lam - φ x)) = ⇑(BoundedBorelFunction.indicator B hB 1) := by
    rw [mul_comm, hprod_eq]
  have hmem_dom (f : X → ℂ) (hf : Measurable f) (x : H) :
      x ∈ P.borelCalculusDomain f ↔ x ∈ (P.borelCalculus f hf).domain := by
    rw [mem_borelCalculus_domain_iff, mem_borelCalculusDomain_iff]
  -- Right inverse: `(lam - φ)(P) ∘ R = P(B)` on `⊤`.
  have hcomp_right :
      PaperLib.LinearPMap.pcomp (P.borelCalculus (fun x ↦ lam - φ x) hψ)
        (P.borelCalculus rSym rSym.measurable) =
      (P.proj B hB : H →ₗ[ℂ] H).toPMap ⊤ := by
    have hd1 : P.borelCalculusDomain rSym = ⊤ := by
      ext x
      rw [hmem_dom _ rSym.measurable,
        (LinearPMap.ext_iff.mp (P.borelCalculus_ofBoundedBorel rSym)).1]
      rfl
    have hd2 : P.borelCalculusDomain ((fun x ↦ lam - φ x) * ⇑rSym) = ⊤ := by
      rw [hprod_eq]
      ext x
      rw [hmem_dom _ (BoundedBorelFunction.indicator B hB 1).measurable,
        (LinearPMap.ext_iff.mp
          (P.borelCalculus_ofBoundedBorel (BoundedBorelFunction.indicator B hB 1))).1]
      rfl
    have hdom_top :
        (PaperLib.LinearPMap.pcomp (P.borelCalculus (fun x ↦ lam - φ x) hψ)
          (P.borelCalculus rSym rSym.measurable)).domain = ⊤ := by
      rw [P.pcomp_borelCalculus_domain hψ rSym.measurable, hd1, hd2, top_inf_eq]
    have heq := (P.pcomp_borelCalculus_eq_iff hψ rSym.measurable).mpr
      (hdom_top.trans hd2.symm)
    rw [heq]
    have hb := P.borelCalculus_ofBoundedBorel (BoundedBorelFunction.indicator B hB 1)
    rw [P.integral_indicator hB] at hb
    have hcongr : P.borelCalculus ((fun x ↦ lam - φ x) * ⇑rSym) (hψ.mul rSym.measurable) =
        P.borelCalculus (BoundedBorelFunction.indicator B hB 1)
          (BoundedBorelFunction.indicator B hB 1).measurable := by
      congr 1
    exact hcongr.trans hb
  -- Left inverse: `R ∘ (lam - φ)(P) ≤ P(B)`.
  have hcomp_left :
      PaperLib.LinearPMap.pcomp (P.borelCalculus rSym rSym.measurable)
        (P.borelCalculus (fun x ↦ lam - φ x) hψ) ≤
      (P.proj B hB : H →ₗ[ℂ] H).toPMap ⊤ := by
    refine (P.pcomp_borelCalculus_le rSym.measurable hψ).trans ?_
    have hb := P.borelCalculus_ofBoundedBorel (BoundedBorelFunction.indicator B hB 1)
    rw [P.integral_indicator hB] at hb
    have hcongr : P.borelCalculus (⇑rSym * fun x ↦ lam - φ x) (rSym.measurable.mul hψ) =
        P.borelCalculus (BoundedBorelFunction.indicator B hB 1)
          (BoundedBorelFunction.indicator B hB 1).measurable := by
      congr 1
    rw [hcongr, hb]
  have hR_toPMap : P.borelCalculus rSym rSym.measurable = (R : H →ₗ[ℂ] H).toPMap ⊤ :=
    P.borelCalculus_ofBoundedBorel rSym
  have hshift_eq := P.borelCalculus_const_sub_eq lam hφ
  have hres : A_M.IsResolventAt lam R_M := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [LinearPMap.mem_restrict_domain, ContinuousLinearMap.coe_restrict_apply]
      have hy_top : (y : H) ∈ (PaperLib.LinearPMap.pcomp (P.borelCalculus (fun x ↦ lam - φ x) hψ)
          (P.borelCalculus rSym rSym.measurable)).domain := by
        rw [hcomp_right]; trivial
      have hRy_dom := (PaperLib.LinearPMap.mem_pcomp_domain.mp hy_top).2
      have hRy_eq : P.borelCalculus rSym rSym.measurable
          ⟨(y : H), (PaperLib.LinearPMap.mem_pcomp_domain.mp hy_top).1⟩ = R (y : H) :=
        (LinearPMap.ext_iff.mp hR_toPMap).2 (x := (y : H))
          (hf := (PaperLib.LinearPMap.mem_pcomp_domain.mp hy_top).1) (hg := Submodule.mem_top)
      rw [hRy_eq, hshift_eq] at hRy_dom
      exact hRy_dom.2
    · apply Subtype.ext
      have hRM_eq : (R_M y : H) = R (y : H) := rfl
      have hy_top : (y : H) ∈ (PaperLib.LinearPMap.pcomp (P.borelCalculus (fun x ↦ lam - φ x) hψ)
          (P.borelCalculus rSym rSym.measurable)).domain := by
        rw [hcomp_right]; trivial
      have hy1 := (PaperLib.LinearPMap.mem_pcomp_domain.mp hy_top).1
      have hy2 := (PaperLib.LinearPMap.mem_pcomp_domain.mp hy_top).2
      have hRy_eq : P.borelCalculus rSym rSym.measurable ⟨(y : H), hy1⟩ = R (y : H) :=
        (LinearPMap.ext_iff.mp hR_toPMap).2 (x := (y : H)) (hf := hy1) (hg := Submodule.mem_top)
      have hRy_phi : R (y : H) ∈ (P.borelCalculus φ hφ).domain := by
        have h2 := hy2; rw [hRy_eq, hshift_eq] at h2; exact h2.2
      have hRM_phi : (R_M y : H) ∈ (P.borelCalculus φ hφ).domain := hRM_eq ▸ hRy_phi
      have hAM_eq : ((A_M ⟨R_M y, (LinearPMap.mem_restrict_domain _).mpr hRM_phi⟩ : M) : H) =
          P.borelCalculus φ hφ ⟨R (y : H), hRy_phi⟩ := by
        rw [LinearPMap.coe_restrict_apply]
        congr 2
      change lam • (R_M y : H) -
          ((A_M ⟨R_M y, (LinearPMap.mem_restrict_domain _).mpr hRM_phi⟩ : M) : H) = (y : H)
      rw [hAM_eq, hRM_eq]
      obtain ⟨v, hv⟩ := y.2
      have hPy : P.proj B hB (y : H) = (y : H) := by rw [← hv]; exact P.proj_apply_proj B hB v
      have hval := (LinearPMap.ext_iff.mp hcomp_right).2 (x := (y : H)) (hf := hy_top)
        (hg := Submodule.mem_top)
      rw [PaperLib.LinearPMap.pcomp_apply_mk hy1 hy2] at hval
      have hshift_val : P.borelCalculus (fun x ↦ lam - φ x) hψ
          ⟨P.borelCalculus rSym rSym.measurable ⟨(y : H), hy1⟩, hy2⟩ =
          lam • R (y : H) - P.borelCalculus φ hφ ⟨R (y : H), hRy_phi⟩ := by
        have hv2 := (LinearPMap.ext_iff.mp hshift_eq).2 (x := R (y : H))
          (hf := hRy_eq ▸ hy2) (hg := ⟨Submodule.mem_top, hRy_phi⟩)
        exact (congrArg (P.borelCalculus (fun x ↦ lam - φ x) hψ) (Subtype.ext hRy_eq)).trans hv2
      rw [hshift_val] at hval
      simpa [hPy] using hval
    · apply Subtype.ext
      rw [ContinuousLinearMap.coe_restrict_apply]
      change R (lam • ((x : M) : H) - (A_M x : H)) = ((x : M) : H)
      rw [LinearPMap.coe_restrict_apply]
      obtain ⟨v, hv⟩ := (x : M).2
      have hPx : P.proj B hB ((x : M) : H) = ((x : M) : H) := by
        rw [← hv]; exact P.proj_apply_proj B hB v
      have hx_phi : ((x : M) : H) ∈ (P.borelCalculus φ hφ).domain :=
        (LinearPMap.mem_restrict_domain _).mp x.2
      have hx_shift : ((x : M) : H) ∈ (P.borelCalculus (fun x ↦ lam - φ x) hψ).domain := by
        rw [hshift_eq]; exact ⟨Submodule.mem_top, hx_phi⟩
      have hx_r : P.borelCalculus (fun x ↦ lam - φ x) hψ ⟨((x : M) : H), hx_shift⟩ ∈
          (P.borelCalculus rSym rSym.measurable).domain := by
        rw [hR_toPMap]; trivial
      have hx_pcomp : ((x : M) : H) ∈ (PaperLib.LinearPMap.pcomp
          (P.borelCalculus rSym rSym.measurable)
          (P.borelCalculus (fun x ↦ lam - φ x) hψ)).domain :=
        PaperLib.LinearPMap.mem_pcomp_domain.mpr ⟨hx_shift, hx_r⟩
      have hle_val := hcomp_left.2 (x := ⟨((x : M) : H), hx_pcomp⟩)
        (y := ⟨((x : M) : H), Submodule.mem_top⟩) rfl
      rw [PaperLib.LinearPMap.pcomp_apply_mk hx_shift hx_r] at hle_val
      have hshift_x : P.borelCalculus (fun x ↦ lam - φ x) hψ ⟨((x : M) : H), hx_shift⟩ =
          lam • ((x : M) : H) - P.borelCalculus φ hφ ⟨((x : M) : H), hx_phi⟩ :=
        (LinearPMap.ext_iff.mp hshift_eq).2 (x := ((x : M) : H)) (hf := hx_shift)
          (hg := ⟨Submodule.mem_top, hx_phi⟩)
      have hr_val : P.borelCalculus rSym rSym.measurable
          ⟨P.borelCalculus (fun x ↦ lam - φ x) hψ ⟨((x : M) : H), hx_shift⟩, hx_r⟩ =
          R (lam • ((x : M) : H) - P.borelCalculus φ hφ ⟨((x : M) : H), hx_phi⟩) := by
        have hv1 := (LinearPMap.ext_iff.mp hR_toPMap).2
          (x := lam • ((x : M) : H) - P.borelCalculus φ hφ ⟨((x : M) : H), hx_phi⟩)
          (hf := hshift_x ▸ hx_r) (hg := Submodule.mem_top)
        exact (congrArg (P.borelCalculus rSym rSym.measurable) (Subtype.ext hshift_x)).trans hv1
      rw [hr_val] at hle_val
      simpa [hPx] using hle_val
  exact (A_M.mem_spectrum_iff lam).mp hlam hres.mem_resolventSet

end SpectralSubspaceInclusion

end TauCeti.ProjValMeasure

namespace ContinuousLinearMap

section BoundedNormalSubspaceInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded normal operator `a` commutes with every spectral projection
`a.spectralPVM.proj B hB`. -/
theorem commute_spectralPVM_proj (a : H →L[ℂ] H) [IsStarNormal a]
    (B : Set (spectrum ℂ a)) (hB : MeasurableSet B) :
    Commute a (a.spectralPVM.proj B hB) := by
  rw [← a.borelCalculus_indicator hB]
  exact a.commute_borelCalculus _

/-- For any Borel `B ⊆ spectrum ℂ a`, `LinearMap.range (a.spectralPVM.proj B hB)` reduces `a`. -/
theorem isReducing_range_spectralPVM_proj (a : H →L[ℂ] H) [IsStarNormal a]
    (B : Set (spectrum ℂ a)) (hB : MeasurableSet B) :
    (LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H)).IsReducing (a : Module.End ℂ H) := by
  set P := a.spectralPVM.proj B hB
  have hcl : IsClosed (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) :=
    a.spectralPVM.isClosed_range_proj B hB
  have : CompleteSpace (LinearMap.range (P : H →ₗ[ℂ] H)) := hcl.completeSpace_coe
  have hcomm : Commute a P := a.commute_spectralPVM_proj B hB
  have hcomm_adj : Commute a.adjoint P := by
    have h2 : star (a * P) = star (P * a) := congrArg star hcomm.eq
    rw [star_mul, star_mul, (a.spectralPVM.isSelfAdjoint_proj B hB).star_eq,
      ContinuousLinearMap.star_eq_adjoint] at h2
    exact h2.symm
  rw [isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr ?_, (Module.End.mem_invtSubmodule _).mpr ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨a u, by change (P * a) u = (a * P) u; rw [hcomm.eq]⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨a.adjoint u, by change (P * a.adjoint) u = (a.adjoint * P) u; rw [hcomm_adj.eq]⟩

/-- `a` maps `LinearMap.range (a.spectralPVM.proj B hB)` into itself. -/
theorem mapsTo_range_spectralPVM_proj (a : H →L[ℂ] H) [IsStarNormal a]
    (B : Set (spectrum ℂ a)) (hB : MeasurableSet B) :
    ∀ x ∈ LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H),
      a x ∈ LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H) := by
  have hcl : IsClosed (LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H) : Set H) :=
    a.spectralPVM.isClosed_range_proj B hB
  have : CompleteSpace (LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H)) :=
    hcl.completeSpace_coe
  exact fun _ hx ↦ (Module.End.mem_invtSubmodule _).mp
    ((isReducing_iff_mem_invtSubmodule_adjoint.mp
      (a.isReducing_range_spectralPVM_proj B hB)).1) hx

/-- **Spectral subspace inclusion for bounded normal operators** (Dunford–Schwartz, Cor. X.2.6):
for any Borel `B ⊆ spectrum ℂ a`, the restricted continuous linear operator `a_B` on the complete
reducing subspace `LinearMap.range (a.spectralPVM.proj B hB)` satisfies
`spectrum ℂ a_B ⊆ closure (Subtype.val '' B)`. -/
theorem spectrum_restrict_range_spectralPVM_proj_subset (a : H →L[ℂ] H) [IsStarNormal a]
    (B : Set (spectrum ℂ a)) (hB : MeasurableSet B) :
    have : CompleteSpace (LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H)) :=
      (a.spectralPVM.isClosed_range_proj B hB).completeSpace_coe
    spectrum ℂ (a.restrict (a.mapsTo_range_spectralPVM_proj B hB)) ⊆
      closure (Subtype.val '' B) := by
  have : CompleteSpace (LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H)) :=
    (a.spectralPVM.isClosed_range_proj B hB).completeSpace_coe
  set M := LinearMap.range (a.spectralPVM.proj B hB : H →ₗ[ℂ] H)
  set a_B : M →L[ℂ] M := a.restrict (a.mapsTo_range_spectralPVM_proj B hB)
  rw [← a_B.spectrum_toPMap_top]
  let fId : TauCeti.BoundedBorelFunction (spectrum ℂ a) :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ a))
  have hid : a.spectralPVM.borelCalculus (⇑fId) fId.measurable = (a : H →ₗ[ℂ] H).toPMap ⊤ := by
    have hb := a.spectralPVM.borelCalculus_ofBoundedBorel fId
    rw [a.integral_spectralPVM, a.borelCalculus_restrict_id] at hb
    exact hb
  have hval_eq : (⇑fId : spectrum ℂ a → ℂ) = Subtype.val := by
    ext x; simp [fId]
  have hid' : a.spectralPVM.borelCalculus (Subtype.val : spectrum ℂ a → ℂ)
      measurable_subtype_coe = (a : H →ₗ[ℂ] H).toPMap ⊤ := by
    have hcongr : a.spectralPVM.borelCalculus (Subtype.val : spectrum ℂ a → ℂ)
        measurable_subtype_coe = a.spectralPVM.borelCalculus (⇑fId) fId.measurable := by
      congr 1
      exact hval_eq.symm
    exact hcongr.trans hid
  have hpmap_eq :
      (a_B.toLinearMap.toPMap ⊤) =
        (a.spectralPVM.borelCalculus (Subtype.val : spectrum ℂ a → ℂ)
          measurable_subtype_coe).restrict
          (a.spectralPVM.isInvariant_borelCalculus_range_proj
            measurable_subtype_coe B hB).apply_mem := by
    have hdom : (⊤ : Submodule ℂ M) =
        ((a.spectralPVM.borelCalculus (Subtype.val : spectrum ℂ a → ℂ)
          measurable_subtype_coe).restrict
          (a.spectralPVM.isInvariant_borelCalculus_range_proj
            measurable_subtype_coe B hB).apply_mem).domain := by
      ext u
      simp [LinearPMap.mem_restrict_domain, hid']
    refine LinearPMap.ext hdom fun u _ hu2 ↦ Subtype.ext ?_
    rw [LinearPMap.coe_restrict_apply]
    change a (u : H) = _
    exact ((LinearPMap.ext_iff.mp hid').2 (x := (u : H))
      (hf := (LinearPMap.mem_restrict_domain _).mp hu2) (hg := Submodule.mem_top)).symm
  rw [hpmap_eq]
  exact a.spectralPVM.spectrum_restrict_borelCalculus_subset_closure_image
    measurable_subtype_coe B hB

end BoundedNormalSubspaceInclusion

end ContinuousLinearMap

