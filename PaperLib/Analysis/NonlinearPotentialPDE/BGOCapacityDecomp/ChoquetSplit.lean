/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DirichletAlgebra

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Choquet Diffuse-Singular Measure Split and Countable Divergence Closure

Measure-theoretic Choquet splitting of finite Borel measures into relative Sobolev $p$-capacity
diffuse and concentrated components on open sets in $\mathbb{R}^N$ ($1 < p$), uniqueness and
measure-difference closure of $p$-capacity diffuse measures, antitone measure-subtraction
exhaustion identities, and countable series closure of distributional divergence representations
$\mu_0 = f - \mathrm{div}\,g$.

## Main declarations

* `TauCeti.PDE.isPCapDiffuseOn_of_le`: monotonicity of `IsPCapDiffuseOn` under measure domination.
* `TauCeti.PDE.isPCapDiffuseOn_sub`: measure subtraction preserves `IsPCapDiffuseOn`.
* `TauCeti.PDE.isPCapDiffuse_concentrated_restrict_unique`: uniqueness of the diffuse and
  $p$-capacity concentrated parts of any measure split on $\Omega$ ($0 < p$).
* `TauCeti.PDE.exists_pcap_diffuse_concentrated_split`: Choquet diffuse-singular decomposition of
  any Borel measure $\mu$ with $\mu(\Omega) < \infty$ on an open set
  $\Omega \subseteq \mathbb{R}^N$ ($1 < p$).
* `TauCeti.PDE.antitone_of_sub_rec`, `TauCeti.PDE.sum_add_of_sub_rec`,
  `TauCeti.PDE.measure_sum_le_of_sub_rec`, `TauCeti.PDE.sub_measure_sum_add_of_sub_rec`,
  `TauCeti.PDE.sub_measure_sum_le_of_sub_rec`: focused standalone properties of recursive measure
  subtraction $r_{k+1} = r_k - \nu_k$ (antitonicity, partial-sum conservation, countable-sum
  bound, cancellation, and remainder domination).
* `TauCeti.PDE.measure_sub_rec_properties`: bundled conservation, summability, asymptotic
  vanishing, and remainder domination for recursive measure subtraction $r_{k+1} = r_k - \nu_k$.
* `TauCeti.PDE.measure_eq_sum_of_sub_rec`: greedy exhaustion identity
  $r_0 = \sum_{k=0}^\infty \nu_k$ when the limiting remainder $r_0 - \sum_k \nu_k$ vanishes.
* `TauCeti.PDE.hasDivergenceRepOn_sum`: countable series closure of `HasDivergenceRepOn` under
  summable $L^1(\Omega)$ and $L^{p/(p-1)}(\Omega; \mathbb{R}^N)$ norms on bounded measurable
  domains.
* `TauCeti.PDE.exists_pcap_diffuse_concentrated_split_volume_add_dirac_pos`: on the unit ball
  $B_1(0) \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$), the Choquet diffuse-singular split of
  $\mathrm{volume} + \delta_0$ has strictly positive diffuse mass.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Monotonicity, Subtraction, and Uniqueness of Diffuse-Concentrated Splits -/

section SplitUniqueness

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {μ ν σ μ₀ μs μ₀' μs' : Measure (EuclideanSpace ℝ (Fin N))}

/-- Any Borel measure dominated by a $p$-capacity diffuse measure on $\Omega$ is $p$-capacity
diffuse on $\Omega$. -/
theorem isPCapDiffuseOn_of_le (hle : ν ≤ σ) (hσ : IsPCapDiffuseOn p Ω σ) :
    IsPCapDiffuseOn p Ω ν := by
  rw [isPCapDiffuseOn_iff] at hσ ⊢
  exact fun E hEm hEΩ hcap ↦ nonpos_iff_eq_zero.mp ((hle E).trans_eq (hσ E hEm hEΩ hcap))

/-- Subtracting any Borel measure preserves $p$-capacity diffuseness on $\Omega$. -/
theorem isPCapDiffuseOn_sub (hσ : IsPCapDiffuseOn p Ω σ) :
    IsPCapDiffuseOn p Ω (σ - ν) :=
  isPCapDiffuseOn_of_le Measure.sub_le hσ

/-- Uniqueness of the diffuse and $p$-capacity concentrated restrictions in any additive measure
decomposition on $\Omega$ ($0 < p$). -/
theorem isPCapDiffuse_concentrated_restrict_unique (hp : 0 < p)
    (h₁ : μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω)
    (h₂ : μ.restrict Ω = μ₀'.restrict Ω + μs'.restrict Ω)
    (hd₁ : IsPCapDiffuseOn p Ω μ₀) (hd₂ : IsPCapDiffuseOn p Ω μ₀')
    (hc₁ : IsPCapConcentratedOn p Ω μs) (hc₂ : IsPCapConcentratedOn p Ω μs') :
    μ₀.restrict Ω = μ₀'.restrict Ω ∧ μs.restrict Ω = μs'.restrict Ω := by
  rw [isPCapDiffuseOn_iff] at hd₁ hd₂
  rw [isPCapConcentratedOn_iff] at hc₁ hc₂
  rcases hc₁ with ⟨E₁, hE₁m, hE₁Ω, hE₁c, hμs₁⟩
  rcases hc₂ with ⟨E₂, hE₂m, hE₂Ω, hE₂c, hμs₂⟩
  set E := E₁ ∪ E₂
  have hEm : MeasurableSet E := hE₁m.union hE₂m
  have hEc := MeasureTheory.relSobolevOuterCapacity_union_eq_zero volume hp hE₁c hE₂c
  have hμ0E : μ₀ E = 0 := hd₁ E hEm (union_subset hE₁Ω hE₂Ω) hEc
  have hμ0'E : μ₀' E = 0 := hd₂ E hEm (union_subset hE₁Ω hE₂Ω) hEc
  have hμsE : μs (Ω \ E) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right subset_union_left) hμs₁
  have hμs'E : μs' (Ω \ E) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_right subset_union_right) hμs₂
  refine ⟨Measure.ext fun A hAm ↦ ?_, Measure.ext fun A hAm ↦ ?_⟩
  · have hs : ∀ τ : Measure _, τ E = 0 → (τ.restrict Ω) A = τ ((A \ E) ∩ Ω) := fun τ hτE ↦ by
      rw [Measure.restrict_apply hAm, ← measure_inter_add_sdiff (A ∩ Ω) hEm,
        measure_mono_null inter_subset_right hτE, zero_add]
      congr 1; ext x; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [hs μ₀ hμ0E, hs μ₀' hμ0'E]
    have hμeq := congrArg (fun τ : Measure _ ↦ τ (A \ E)) (h₁.symm.trans h₂)
    simp only [add_apply, Measure.restrict_apply (hAm.diff hEm)] at hμeq
    have hsub : (A \ E) ∩ Ω ⊆ Ω \ E := fun _ hx ↦ ⟨hx.2, hx.1.2⟩
    rwa [measure_mono_null hsub hμsE, measure_mono_null hsub hμs'E, add_zero, add_zero] at hμeq
  · have hs : ∀ τ : Measure _, τ (Ω \ E) = 0 → (τ.restrict Ω) A = τ ((A ∩ E) ∩ Ω) := fun τ hτ ↦ by
      have hsub' : (A ∩ Ω) \ E ⊆ Ω \ E := fun _ hx ↦ ⟨hx.1.2, hx.2⟩
      rw [Measure.restrict_apply hAm, ← measure_inter_add_sdiff (A ∩ Ω) hEm,
        measure_mono_null hsub' hτ, add_zero]
      congr 1; ext x; simp only [mem_inter_iff]; tauto
    rw [hs μs hμsE, hs μs' hμs'E]
    have hμeq := congrArg (fun τ : Measure _ ↦ τ (A ∩ E)) (h₁.symm.trans h₂)
    simp only [add_apply, Measure.restrict_apply (hAm.inter hEm)] at hμeq
    have hsub : (A ∩ E) ∩ Ω ⊆ E := fun _ hx ↦ hx.1.2
    rwa [measure_mono_null hsub hμ0E, measure_mono_null hsub hμ0'E, zero_add, zero_add] at hμeq

/-! ### 2. Choquet Diffuse-Singular Decomposition -/

/-- Choquet diffuse-singular split of any Borel measure $\mu$ with $\mu(\Omega) < \infty$ on an open
set $\Omega \subseteq \mathbb{R}^N$ ($1 < p$) into a $p$-capacity diffuse measure $\mu_0$ and a
$p$-capacity concentrated measure $\mu_s$ supported on $\Omega$. -/
theorem exists_pcap_diffuse_concentrated_split (hp : 1 < p) (hΩ : IsOpen Ω) (hμ : μ Ω < ⊤) :
    ∃ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N)),
      μ.restrict Ω = μ₀.restrict Ω + μs.restrict Ω ∧
      IsFiniteMeasure (μ₀.restrict Ω) ∧
      IsFiniteMeasure (μs.restrict Ω) ∧
      IsPCapDiffuseOn p Ω μ₀ ∧
      IsPCapConcentratedOn p Ω μs ∧
      μ₀.restrict Ω = μ₀ ∧
      μs.restrict Ω = μs := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let 𝒩 : Set (Set (EuclideanSpace ℝ (Fin N))) :=
    {E | MeasurableSet E ∧ E ⊆ Ω ∧ MeasureTheory.relSobolevOuterCapacity volume p E ⟨Ω, hΩ⟩ = 0}
  have hempty : ∅ ∈ 𝒩 :=
    ⟨MeasurableSet.empty, empty_subset Ω, MeasureTheory.relSobolevOuterCapacity_empty volume hp0 _⟩
  let A : Set ℝ := (fun E ↦ (μ E).toReal) '' 𝒩
  have hA_ne : A.Nonempty := ⟨(μ ∅).toReal, ∅, hempty, rfl⟩
  have hA_bdd : BddAbove A :=
    ⟨(μ Ω).toReal, by rintro _ ⟨E, hE, rfl⟩; exact ENNReal.toReal_mono hμ.ne (measure_mono hE.2.1)⟩
  have hex_seq : ∀ n : ℕ, ∃ E ∈ 𝒩, sSup A - 1 / ((n : ℝ) + 1) < (μ E).toReal := fun n ↦ by
    have hlt : sSup A - 1 / ((n : ℝ) + 1) < sSup A := sub_lt_self _ (by positivity)
    obtain ⟨_, ⟨E, hE, rfl⟩, hElt⟩ := exists_lt_of_lt_csSup hA_ne hlt
    exact ⟨E, hE, hElt⟩
  choose ESeq hESeq_mem hESeq_lt using hex_seq
  set EStar : Set (EuclideanSpace ℝ (Fin N)) := ⋃ n, ESeq n
  have hEStar_mem : EStar ∈ 𝒩 :=
    ⟨MeasurableSet.iUnion fun n ↦ (hESeq_mem n).1,
      iUnion_subset fun n ↦ (hESeq_mem n).2.1,
      MeasureTheory.relSobolevOuterCapacity_iUnion_eq_zero volume hp0 fun n ↦ (hESeq_mem n).2.2⟩
  have hEStar_lt_top : μ EStar < ⊤ := (measure_mono hEStar_mem.2.1).trans_lt hμ
  have hEStar_sup : (μ EStar).toReal = sSup A := by
    refine le_antisymm (le_csSup hA_bdd ⟨EStar, hEStar_mem, rfl⟩)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hle_n : (μ (ESeq n)).toReal ≤ (μ EStar).toReal :=
      ENNReal.toReal_mono hEStar_lt_top.ne (measure_mono (subset_iUnion ESeq n))
    linarith [hESeq_lt n]
  have hmax : ∀ F ∈ 𝒩, μ F ≤ μ EStar := fun F hF ↦
    (ENNReal.toReal_le_toReal ((measure_mono hF.2.1).trans_lt hμ).ne hEStar_lt_top.ne).mp
      (hEStar_sup ▸ le_csSup hA_bdd ⟨F, hF, rfl⟩)
  set μ₀ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict (Ω \ EStar)
  set μs : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict EStar
  have hμ₀_rest : μ₀.restrict Ω = μ₀ := by
    dsimp only [μ₀]
    rw [Measure.restrict_restrict hΩ.measurableSet, inter_eq_right.mpr sdiff_subset]
  have hμs_rest : μs.restrict Ω = μs := by
    dsimp only [μs]
    rw [Measure.restrict_restrict hΩ.measurableSet, inter_eq_right.mpr hEStar_mem.2.1]
  have hμ₀_fin : IsFiniteMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono sdiff_subset).trans_lt hμ⟩
  have hμs_fin : IsFiniteMeasure μs := ⟨by rw [Measure.restrict_apply_univ]; exact hEStar_lt_top⟩
  have hsplit : μ.restrict Ω = μ₀ + μs := by
    rw [← sdiff_union_of_subset hEStar_mem.2.1,
      Measure.restrict_union disjoint_sdiff_self_left hEStar_mem.1]
  refine ⟨μ₀, μs, by rw [hμ₀_rest, hμs_rest, hsplit],
    hμ₀_rest.symm ▸ hμ₀_fin, hμs_rest.symm ▸ hμs_fin, ?_, ?_, hμ₀_rest, hμs_rest⟩
  · rw [isPCapDiffuseOn_iff]
    intro E hEm hEΩ hcap
    rw [opens_interior_eq_mk hΩ] at hcap
    have hunion_mem : EStar ∪ E ∈ 𝒩 :=
      ⟨hEStar_mem.1.union hEm, union_subset hEStar_mem.2.1 hEΩ,
        MeasureTheory.relSobolevOuterCapacity_union_eq_zero volume hp0 hEStar_mem.2.2 hcap⟩
    have hunion_eq : EStar ∪ (E \ EStar) = EStar ∪ E := by
      ext x; simp only [mem_union, Set.mem_sdiff]; tauto
    have hadd_le : μ EStar + μ (E \ EStar) ≤ μ EStar := by
      rw [← measure_union disjoint_sdiff_self_right (hEm.diff hEStar_mem.1), hunion_eq]
      exact hmax (EStar ∪ E) hunion_mem
    have hdiff_zero : μ (E \ EStar) = 0 :=
      nonpos_iff_eq_zero.mp
        ((ENNReal.add_le_add_iff_left hEStar_lt_top.ne).mp (by simpa using hadd_le))
    dsimp only [μ₀]
    rw [Measure.restrict_apply hEm]
    have hinter_eq : E ∩ (Ω \ EStar) = E \ EStar := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hEΩ hx.1, hx.2⟩⟩
    rw [hinter_eq, hdiff_zero]
  · rw [isPCapConcentratedOn_iff]
    refine ⟨EStar, hEStar_mem.1, hEStar_mem.2.1, opens_interior_eq_mk hΩ ▸ hEStar_mem.2.2, ?_⟩
    dsimp only [μs]
    rw [Measure.restrict_apply (hΩ.measurableSet.diff hEStar_mem.1),
      sdiff_inter_self, measure_empty]

end SplitUniqueness

/-! ### 3. Antitone Measure Subtraction and Countable Exhaustion -/

section MeasureSubRec

variable {α : Type*} [MeasurableSpace α]

/-- Conservation, summability, asymptotic vanishing, and remainder bounds for a recursive measure
subtraction sequence $r_{k+1} = r_k - \nu_k$ with $\nu_k \le r_k$ and finite initial mass. -/
theorem measure_sub_rec_properties {r ν : ℕ → Measure α} (hfin₀ : IsFiniteMeasure (r 0))
    (hle : ∀ k, ν k ≤ r k) (hrec : ∀ k, r (k + 1) = r k - ν k) :
    (∀ k, IsFiniteMeasure (r k)) ∧
    (∀ k, IsFiniteMeasure (ν k)) ∧
    Antitone r ∧
    (∀ n, (∑ k ∈ Finset.range n, ν k) + r n = r 0) ∧
    Measure.sum ν ≤ r 0 ∧
    Summable (fun k ↦ (ν k univ).toReal) ∧
    ∑' k, ν k univ ≤ r 0 univ ∧
    Tendsto (fun k ↦ (ν k univ).toReal) atTop (𝓝 0) ∧
    (r 0 - Measure.sum ν) + Measure.sum ν = r 0 ∧
    (∀ n, r 0 - Measure.sum ν ≤ r n) := by
  have hanti : Antitone r := antitone_nat_of_succ_le fun k ↦ (hrec k).symm ▸ Measure.sub_le
  have hr_fin : ∀ k, IsFiniteMeasure (r k) := fun k ↦
    isFiniteMeasure_of_le (r 0) (hanti (Nat.zero_le k))
  have hν_fin : ∀ k, IsFiniteMeasure (ν k) := fun k ↦
    let _ := hr_fin k; isFiniteMeasure_of_le (r k) (hle k)
  have hpart : ∀ n, (∑ k ∈ Finset.range n, ν k) + r n = r 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have : IsFiniteMeasure (ν n) := hν_fin n
      rw [Finset.sum_range_succ, add_assoc, hrec n, add_comm (ν n) (r n - ν n),
        Measure.sub_add_cancel_of_le (hle n), ih]
  have hsum_le : Measure.sum ν ≤ r 0 := Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.sum_apply _ hs, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n ↦ ?_
    have heq := congrArg (fun τ : Measure α ↦ τ s) (hpart n)
    simp only [add_apply, sum_apply] at heq
    exact le_self_add.trans_eq heq
  have htsum_univ : ∑' k, ν k univ ≤ r 0 univ :=
    Measure.sum_apply ν MeasurableSet.univ ▸ hsum_le univ
  have hsum_real : Summable (fun k ↦ (ν k univ).toReal) :=
    ENNReal.summable_toReal (htsum_univ.trans_lt hfin₀.measure_univ_lt_top).ne
  have hsum_fin : IsFiniteMeasure (Measure.sum ν) := isFiniteMeasure_of_le (r 0) hsum_le
  have hcancel : (r 0 - Measure.sum ν) + Measure.sum ν = r 0 := Measure.sub_add_cancel_of_le hsum_le
  have hrem_le : ∀ n, r 0 - Measure.sum ν ≤ r n := fun n ↦ by
    set S : Set ℕ := (Finset.range n : Set ℕ)
    have hsplit_sum : (∑ k ∈ Finset.range n, ν k) + Measure.sum (fun i : ↥Sᶜ ↦ ν i) =
        Measure.sum ν := by
      rw [← Measure.sum_coe_finset]; exact Measure.sum_add_sum_compl S ν
    have heq_r0 : (∑ k ∈ Finset.range n, ν k) +
        (Measure.sum (fun i : ↥Sᶜ ↦ ν i) + (r 0 - Measure.sum ν)) =
        (∑ k ∈ Finset.range n, ν k) + r n := by
      rw [← add_assoc, hsplit_sum, add_comm (Measure.sum ν), hcancel, hpart n]
    have hfin_pref : IsFiniteMeasure (∑ k ∈ Finset.range n, ν k) :=
      isFiniteMeasure_of_le (r 0) (by rw [← hpart n]; exact Measure.le_add_right le_rfl)
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    have hA := congrArg (fun τ : Measure α ↦ τ A) heq_r0
    simp only [add_apply] at hA
    have htail_eq : Measure.sum (fun i : ↥Sᶜ ↦ ν i) A + (r 0 - Measure.sum ν) A = r n A :=
      (ENNReal.add_right_inj (measure_ne_top (∑ k ∈ Finset.range n, ν k) A)).mp
        (by simpa only [add_comm] using hA)
    exact le_add_self.trans_eq htail_eq
  exact ⟨hr_fin, hν_fin, hanti, hpart, hsum_le, hsum_real, htsum_univ,
    hsum_real.tendsto_atTop_zero, hcancel, hrem_le⟩

/-- If $r_{k+1} = r_k - \nu_k$ with $\nu_k \le r_k$, finite initial mass, and vanishing remainder
$r_0 - \sum_k \nu_k = 0$, then $r_0 = \sum_{k=0}^\infty \nu_k$. -/
theorem measure_eq_sum_of_sub_rec {r ν : ℕ → Measure α} (hfin₀ : IsFiniteMeasure (r 0))
    (hle : ∀ k, ν k ≤ r k) (hrec : ∀ k, r (k + 1) = r k - ν k)
    (hrem : r 0 - Measure.sum ν = 0) :
    r 0 = Measure.sum ν := by
  have hcancel := (measure_sub_rec_properties hfin₀ hle hrec).2.2.2.2.2.2.2.2.1
  rwa [hrem, zero_add, eq_comm] at hcancel

end MeasureSubRec

/-! ### 4. Countable Series Closure of Distributional Divergence Representations -/

section DivergenceSeries

variable {N : ℕ}

private lemma summable_setIntegral_of_tsum_lintegral_ne_top
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {hSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_meas : ∀ k, AEStronglyMeasurable (hSeq k) (volume.restrict Ω))
    (hh_lint : ∑' k, ∫⁻ x in Ω, ‖hSeq k x‖ₑ ∂volume ≠ ⊤) :
    Summable (fun k ↦ ∫ x in Ω, hSeq k x ∂volume) := by
  refine Summable.of_norm_bounded (g := fun k ↦ (∫⁻ x in Ω, ‖hSeq k x‖ₑ ∂volume).toReal)
    (ENNReal.summable_toReal hh_lint) fun k ↦ ?_
  have hint_k : Integrable (hSeq k) (volume.restrict Ω) :=
    ⟨hh_meas k, lt_of_le_of_lt (le_tsum (fun i ↦ ∫⁻ x in Ω, ‖hSeq i x‖ₑ ∂volume) k) hh_lint.lt_top⟩
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint_k.norm.aestronglyMeasurable]
  congr 1; exact lintegral_congr fun x ↦ by rw [ofReal_norm]

/-- Countable series closure of `HasDivergenceRepOn` on a bounded measurable domain
$\Omega \subseteq \mathbb{R}^N$ ($1 < p$): if each $\nu_k$ admits a representation
$\nu_k = f_k - \mathrm{div}\,g_k$ with summable $L^1(\Omega)$ norms for $(f_k)$, summable
$L^{p/(p-1)}(\Omega; \mathbb{R}^N)$ norms for $(g_k)$, and finite total measure
$(\sum_k \nu_k)(\Omega) < \infty$, then $\sum_k \nu_k$ is represented by the pointwise series
$f(x) = \sum_k f_k(x) \in L^1(\Omega)$ and $g(x) = \sum_k g_k(x) \in L^{p/(p-1)}(\Omega)$. -/
theorem hasDivergenceRepOn_sum {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {νSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hp : 1 < p) (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (hrep : ∀ k, HasDivergenceRepOn p Ω (νSeq k) (fSeq k) (gSeq k))
    (hf_sum : ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume < ⊤)
    (hg_sum : ∑' k, eLpNorm (gSeq k) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) < ⊤)
    (hν_fin : (Measure.sum νSeq) Ω < ⊤) :
    IntegrableOn (fun x ↦ ∑' k, fSeq k x) Ω volume ∧
    MemLp (fun x ↦ ∑' k, gSeq k x) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) ∧
    HasDivergenceRepOn p Ω (Measure.sum νSeq) (fun x ↦ ∑' k, fSeq k x)
      (fun x ↦ ∑' k, gSeq k x) := by
  have hrep_iff := fun k ↦ hasDivergenceRepOn_iff.mp (hrep k)
  set μΩ := volume.restrict Ω
  have hμΩ_fin : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩb.measure_lt_top⟩
  set q : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  have hq_real_gt1 : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hq_ge1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hq_real_gt1.le
  let _ : Fact (1 ≤ q) := ⟨hq_ge1⟩
  have hf_eLp1 : ∑' k, eLpNorm (fSeq k) 1 μΩ ≠ ⊤ := by
    rw [tsum_congr fun k ↦ eLpNorm_one_eq_lintegral_eNorm (hrep_iff k).1.aestronglyMeasurable]
    exact hf_sum.ne
  let F : ℕ → Lp ℝ 1 μΩ := fun k ↦ (memLp_one_iff_integrable.mpr (hrep_iff k).1).toLp (fSeq k)
  have hF_sum : ∑' k, ‖F k‖ₑ ≠ ⊤ := by
    rw [tsum_congr fun k ↦ Lp.eNorm_toLp (memLp_one_iff_integrable.mpr (hrep_iff k).1)]
    exact hf_eLp1
  have hF_ae : ⇑(∑' k, F k) =ᵐ[μΩ] fun x ↦ ∑' k, fSeq k x := by
    filter_upwards [Lp.coeFn_tsum hF_sum,
      ae_all_iff.mpr fun k ↦ (memLp_one_iff_integrable.mpr (hrep_iff k).1).coeFn_toLp]
      with x hx1 hx2
    exact hx1.trans (tsum_congr fun k ↦ hx2 k)
  have hf_int : IntegrableOn (fun x ↦ ∑' k, fSeq k x) Ω volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp (∑' k, F k)).ae_eq hF_ae)
  let G : ℕ → Lp (EuclideanSpace ℝ (Fin N)) q μΩ := fun k ↦ (hrep_iff k).2.1.toLp (gSeq k)
  have hG_sum : ∑' k, ‖G k‖ₑ ≠ ⊤ := by
    rw [tsum_congr fun k ↦ Lp.eNorm_toLp (hrep_iff k).2.1]
    exact hg_sum.ne
  have hG_ae : ⇑(∑' k, G k) =ᵐ[μΩ] fun x ↦ ∑' k, gSeq k x := by
    filter_upwards [Lp.coeFn_tsum hG_sum, ae_all_iff.mpr fun k ↦ (hrep_iff k).2.1.coeFn_toLp]
      with x hx1 hx2
    exact hx1.trans (tsum_congr fun k ↦ hx2 k)
  have hg_lp : MemLp (fun x ↦ ∑' k, gSeq k x) q μΩ := (Lp.memLp (∑' k, G k)).ae_eq hG_ae
  refine ⟨hf_int, hg_lp, hasDivergenceRepOn_iff.mpr ⟨hf_int, hg_lp, ?_⟩⟩
  intro φ hφ_cd hφ_supp hφ_tsub
  obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuous hφ_cd.continuous
  obtain ⟨Mdφ, hMdφ⟩ :=
    (hφ_supp.fderiv ℝ).exists_bound_of_continuous (hφ_cd.continuous_fderiv one_ne_zero)
  have hsum_rest_fin : IsFiniteMeasure ((Measure.sum νSeq).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hν_fin⟩
  have hφ_int_sum : Integrable φ ((Measure.sum νSeq).restrict Ω) :=
    Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable Mφ (Eventually.of_forall hMφ)
  have hLHS : ∫ x in Ω, φ x ∂(Measure.sum νSeq) = ∑' k, ∫ x in Ω, φ x ∂(νSeq k) := by
    rw [Measure.restrict_sum νSeq hΩm] at hφ_int_sum ⊢
    exact integral_sum_measure hφ_int_sum
  have hfφ_meas : ∀ k, AEStronglyMeasurable (fun x ↦ fSeq k x * φ x) μΩ := fun k ↦
    (hrep_iff k).1.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable.restrict
  have hfφ_lint : ∑' k, ∫⁻ x, ‖fSeq k x * φ x‖ₑ ∂μΩ ≠ ⊤ := by
    have hbound : ∑' k, ∫⁻ x, ‖fSeq k x * φ x‖ₑ ∂μΩ ≤
        ENNReal.ofReal (max Mφ 0) * ∑' k, ∫⁻ x in Ω, ‖fSeq k x‖ₑ ∂volume := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      have hle_pt : ‖fSeq k x * φ x‖ ≤ max Mφ 0 * ‖fSeq k x‖ := by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hMφ x).trans (le_max_left Mφ 0)) (norm_nonneg _)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_right Mφ 0)]
      exact ENNReal.ofReal_le_ofReal hle_pt
    exact (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_sum)).ne
  have hf_summable_ae : ∀ᵐ x ∂μΩ, Summable (fun k ↦ fSeq k x) := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hf_eLp1] with x hx using hx.of_norm
  have hRHS1 : ∑' k, ∫ x in Ω, fSeq k x * φ x ∂volume =
      ∫ x in Ω, (∑' k, fSeq k x) * φ x ∂volume := by
    rw [← integral_tsum hfφ_meas hfφ_lint]
    exact integral_congr_ae (hf_summable_ae.mono fun x hx ↦ hx.tsum_mul_right (φ x))
  have hg_eLp1 : ∑' k, eLpNorm (gSeq k) 1 μΩ < ⊤ := by
    set Cvol : ℝ≥0∞ := μΩ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)
    have hCvol_lt : Cvol < ⊤ := by
      refine ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top μΩ univ)
      simp only [ENNReal.toReal_one, div_one, sub_nonneg, one_div]
      exact inv_le_one_of_one_le₀
        (by rw [ENNReal.toReal_ofReal (by positivity)]; exact hq_real_gt1.le)
    calc ∑' k, eLpNorm (gSeq k) 1 μΩ
        ≤ ∑' k, eLpNorm (gSeq k) q μΩ * Cvol :=
          tsum_le_tsum fun k ↦
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_ge1
              (hrep_iff k).2.1.aestronglyMeasurable
      _ = (∑' k, eLpNorm (gSeq k) q μΩ) * Cvol := ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top hg_sum hCvol_lt
  have hgrad_lp : MemLp (gradient φ) (ENNReal.ofReal p) μΩ :=
    ((hφ_cd.continuous_gradient one_ne_zero).memLp_of_hasCompactSupport
      ((hφ_supp.fderiv ℝ).comp_left (map_zero _))).restrict Ω
  have hgφ_meas : ∀ k, AEStronglyMeasurable (fun x ↦ (fderiv ℝ φ x) (gSeq k x)) μΩ := fun k ↦ by
    have heq : (fun x ↦ (fderiv ℝ φ x) (gSeq k x)) = fun x ↦ ⟪gradient φ x, gSeq k x⟫_ℝ :=
      funext fun x ↦ by rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [heq]
    exact (integrable_inner_of_memLp hp hgrad_lp (hrep_iff k).2.1).aestronglyMeasurable
  have hgφ_lint : ∑' k, ∫⁻ x, ‖(fderiv ℝ φ x) (gSeq k x)‖ₑ ∂μΩ ≠ ⊤ := by
    have hbound : ∑' k, ∫⁻ x, ‖(fderiv ℝ φ x) (gSeq k x)‖ₑ ∂μΩ ≤
        ENNReal.ofReal (max Mdφ 0) * ∑' k, eLpNorm (gSeq k) 1 μΩ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      rw [eLpNorm_one_eq_lintegral_eNorm (hrep_iff k).2.1.aestronglyMeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      have hle_op : ‖(fderiv ℝ φ x) (gSeq k x)‖ ≤ max Mdφ 0 * ‖gSeq k x‖ :=
        ((fderiv ℝ φ x).le_opNorm (gSeq k x)).trans
          (mul_le_mul_of_nonneg_right ((hMdφ x).trans (le_max_left Mdφ 0)) (norm_nonneg _))
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (le_max_right Mdφ 0)]
      exact ENNReal.ofReal_le_ofReal hle_op
    exact (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_eLp1)).ne
  have hg_summable_ae : ∀ᵐ x ∂μΩ, Summable (fun k ↦ gSeq k x) := by
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hq_ge1 hg_sum.ne] with x hx
    exact hx.of_norm
  have hRHS2 : ∑' k, ∫ x in Ω, (fderiv ℝ φ x) (gSeq k x) ∂volume =
      ∫ x in Ω, (fderiv ℝ φ x) (∑' k, gSeq k x) ∂volume := by
    rw [← integral_tsum hgφ_meas hgφ_lint]
    exact integral_congr_ae (hg_summable_ae.mono fun x hx ↦ ((fderiv ℝ φ x).map_tsum hx).symm)
  have hfφ_summable := summable_setIntegral_of_tsum_lintegral_ne_top hfφ_meas hfφ_lint
  have hgφ_summable := summable_setIntegral_of_tsum_lintegral_ne_top hgφ_meas hgφ_lint
  rw [hLHS, ← hRHS1, ← hRHS2, ← hfφ_summable.tsum_add hgφ_summable]
  exact tsum_congr fun k ↦ (hrep_iff k).2.2 φ hφ_cd hφ_supp hφ_tsub

end DivergenceSeries

/-! ### 5. Non-Vacuity Witness on the Unit Ball -/

section Witness

/-- Non-vacuity witness on the unit ball $B_1(0) \subseteq \mathbb{R}^N$ ($N \ge 1$, $1 < p$):
the Choquet diffuse-singular split of $\mathrm{volume} + \delta_0$ exists and has strictly positive
diffuse mass $\mu_0(B_1(0)) > 0$. -/
theorem exists_pcap_diffuse_concentrated_split_volume_add_dirac_pos {N : ℕ} [NeZero N] {p : ℝ}
    (hp : 1 < p) :
    ∃ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N)),
      let B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
      ((volume : Measure (EuclideanSpace ℝ (Fin N))) + Measure.dirac 0).restrict B₁ =
        μ₀.restrict B₁ + μs.restrict B₁ ∧
      IsFiniteMeasure (μ₀.restrict B₁) ∧
      IsFiniteMeasure (μs.restrict B₁) ∧
      IsPCapDiffuseOn p B₁ μ₀ ∧
      IsPCapConcentratedOn p B₁ μs ∧
      μ₀.restrict B₁ = μ₀ ∧
      μs.restrict B₁ = μs ∧
      0 < μ₀ B₁ := by
  set B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := volume + Measure.dirac 0
  have hfin : μ B₁ < ⊤ := by
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨Metric.isBounded_ball.measure_lt_top, measure_lt_top _ _⟩
  obtain ⟨μ₀, μs, hsplit, hfin₀, hfin_s, hdiff₀, hconc_s, hrest₀, hrest_s⟩ :=
    exists_pcap_diffuse_concentrated_split hp Metric.isOpen_ball hfin
  refine ⟨μ₀, μs, hsplit, hfin₀, hfin_s, hdiff₀, hconc_s, hrest₀, hrest_s, ?_⟩
  by_contra hnot_pos
  have hμ₀_zero_B : μ₀ B₁ = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnot_pos)
  rcases isPCapConcentratedOn_iff.mp hconc_s with ⟨E, hEm, hEB, hEcap, hμs_compl⟩
  have hvol_E : volume E = 0 :=
    (isPCapDiffuseOn_iff.mp (isPCapDiffuseOn_volume_of_isBounded hp.le Metric.isBounded_ball))
      E hEm hEB hEcap
  have heval := congrArg (fun τ : Measure _ ↦ τ (B₁ \ E)) hsplit
  rw [add_apply, hrest₀, hrest_s,
    Measure.restrict_apply (Metric.isOpen_ball.measurableSet.diff hEm),
    inter_eq_left.mpr sdiff_subset] at heval
  rw [measure_mono_null sdiff_subset hμ₀_zero_B, hμs_compl, add_zero] at heval
  dsimp only [μ] at heval
  rw [add_apply] at heval
  have hvol_diff : volume (B₁ \ E) = 0 := le_self_add.trans_eq heval |> nonpos_iff_eq_zero.mp
  have hvol_B : volume B₁ = 0 := by
    rw [← measure_inter_add_sdiff B₁ hEm, inter_eq_right.mpr hEB, hvol_E, hvol_diff, zero_add]
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) one_pos).ne' hvol_B

end Witness

end TauCeti.PDE
