/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import PaperLib.Geometry.Riemannian.SphereSobolev.Space
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

import PaperLib.Analysis.Sobolev.SharpStability.ReverseHolderAtomic
import PaperLib.Geometry.Riemannian.SphereSobolev.Compactness
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Lions's Concentration-Compactness Principle on the Round Sphere `Sⁿ`

This module establishes Lions's (1985) / Hang--Wang's (2022) critical Sobolev
concentration-compactness principle on the round unit sphere `Sⁿ = Metric.sphere (0 : E) 1`,
together with its two-point antipodal rigidity corollary under vanishing first moment:

1. **Weak-* sequential compactness on compact metric spaces**
   (`TauCeti.exists_subseq_weakStar_tendsto_of_bounded_measure`,
   `TauCeti.exists_subseq_weakStar_tendsto_of_bounded_density`,
   `TauCeti.integral_eq_tsum_of_eq_sum_dirac`):
   every total-mass-bounded sequence of finite Borel measures (or nonnegative integrable
   densities) on a compact metric space admits a subsequence converging weakly-* against all
   continuous test functions to a finite Borel measure.
2. **Density of smooth functions on `Sⁿ`**
   (`TauCeti.dense_setOf_contMDiff_sphere`,
   `TauCeti.exists_contMDiff_dist_lt_of_continuousMap`):
   for every regularity order `m : ℕ∞ω` (in particular `C^1` and `C^ω`), `ContMDiff (𝓡 n) 𝓘(ℝ) m`
   functions are uniformly dense in `C(sphere (0 : E) 1, ℝ)` via the Stone--Weierstrass theorem.
3. **Lions's concentration-compactness principle on `Sⁿ`**
   (`TauCeti.lions_concentration_compactness_sphere_of_sobolev`):
   given `1 < p < n`, `S > 0`, a bounded-family Sobolev inequality matching the stereographic
   deficit bound for both `1 < p ≤ 2` and `2 < p < n`, and a sequence `(u_k, g_k)` in
   `W^{1,p}(Sⁿ)` with `∫ |u_k|^p → 0` and bounded `∫ ‖g_k‖^p`, a subsequence satisfies weak-*
   convergence `‖g_{φ k}‖^p dσ ⇀ μ` and `|u_{φ k}|^{p*} dσ ⇀ ν` where `ν` is purely atomic
   `ν = Measure.sum (fun j ↦ (a j : ℝ≥0∞) • Measure.dirac (z j))` with distinct positive-weight
   atoms, `(a j)^((n - p) / n) ≤ S^p * (μ {z j}).toReal`, `∑' j, (a j : ℝ) = (ν univ).toReal`,
   and `∑' j, (a j : ℝ)^((n - p) / n) ≤ S^p * (μ univ).toReal`.
4. **Two-point antipodal concentration under zero first moment**
   (`TauCeti.two_point_antipodal_concentration_of_zero_first_moment`):
   if in addition `∫ |u_k|^{p*} dσ = 1`, `∫ |u_k|^{p*} • x dσ = 0`, and
   `S^p * ∫ ‖g_k‖^p dσ ≤ 2^(p / n)`, then along a subsequence `|u_{φ k}|^{p*} dσ ⇀
   (1 / 2) δ_{z₁} + (1 / 2) δ_{-z₁}` for some `z₁ ∈ Sⁿ` and
   `S^p * ∫ ‖g_{φ k}‖^p dσ → 2^(p / n)`.

## Main declarations

* `TauCeti.exists_subseq_weakStar_tendsto_of_bounded_measure`,
  `TauCeti.exists_subseq_weakStar_tendsto_of_bounded_density`,
  `TauCeti.integral_eq_tsum_of_eq_sum_dirac`.
* `TauCeti.dense_setOf_contMDiff_sphere`,
  `TauCeti.exists_contMDiff_dist_lt_of_continuousMap`.
* `TauCeti.lions_concentration_compactness_sphere_of_sobolev`.
* `TauCeti.two_point_antipodal_concentration_of_zero_first_moment`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Section 1: Weak-* Sequential Compactness on Compact Metric Spaces -/

section WeakStarCompactness

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Weak-* sequential compactness on a compact metric space**: every sequence of Borel measures
on a compact metric space with uniformly bounded total mass `≤ C` admits a strictly monotone
subsequence converging weakly-* against all `h : C(X, ℝ)` to a finite Borel measure of mass
at most `C`. -/
theorem exists_subseq_weakStar_tendsto_of_bounded_measure {μSeq : ℕ → Measure X} {C : ℝ}
    (hC : 0 ≤ C) (hmass : ∀ k, μSeq k univ ≤ ENNReal.ofReal C) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ),
      IsFiniteMeasure μ ∧ StrictMono φ ∧ μ univ ≤ ENNReal.ofReal C ∧
      ∀ h : C(X, ℝ), Tendsto (fun k ↦ ∫ x, h x ∂μSeq (φ k)) atTop (𝓝 (∫ x, h x ∂μ)) := by
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  have hCnn : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_coe_nnreal (p := Cnn)).symm
  have hTight : IsTightMeasureSet (Set.range μSeq) :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε _ ↦
      ⟨univ, isCompact_univ, fun μ _ ↦ by simp⟩
  obtain ⟨μ, φ, hμ_fin, hφ, hμ_mass, hweak⟩ :=
    finite_measure_subseq_limit μSeq Cnn (fun k ↦ hCnn ▸ hmass k) hTight
  refine ⟨μ, φ, hμ_fin, hφ, hCnn ▸ hμ_mass, fun h ↦ ?_⟩
  simpa using hweak (BoundedContinuousFunction.mkOfCompact h)

/-- **Weak-* sequential compactness for bounded nonnegative densities**: if `f k : X → ℝ` are
nonnegative `σ`-integrable densities on a compact metric space with `∫ f k ∂σ ≤ C`, then a
subsequence converges weakly-* to a finite Borel measure `μ` with `(μ univ).toReal ≤ C`. -/
theorem exists_subseq_weakStar_tendsto_of_bounded_density {σ : Measure X} {f : ℕ → X → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf_nn : ∀ k x, 0 ≤ f k x) (hf_int : ∀ k, Integrable (f k) σ)
    (hf_bd : ∀ k, ∫ x, f k x ∂σ ≤ C) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ),
      IsFiniteMeasure μ ∧ StrictMono φ ∧ (μ univ).toReal ≤ C ∧
      ∀ h : C(X, ℝ), Tendsto (fun k ↦ ∫ x, h x * f (φ k) x ∂σ) atTop (𝓝 (∫ x, h x ∂μ)) := by
  let g : ℕ → X → ℝ := fun k x ↦ max ((hf_int k).aestronglyMeasurable.mk (f k) x) 0
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    ((hf_int k).aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
  have hg_nn : ∀ k x, 0 ≤ g k x := fun _ _ ↦ le_max_right _ _
  have hg_ae : ∀ k, g k =ᵐ[σ] f k := fun k ↦
    ((hf_int k).aestronglyMeasurable.ae_eq_mk).symm.mono fun x hx ↦ by
      dsimp only [g]
      rw [hx, max_eq_left (hf_nn k x)]
  have hg_int : ∀ k, Integrable (g k) σ := fun k ↦ (hf_int k).congr (hg_ae k).symm
  let μSeq : ℕ → Measure X := fun k ↦ σ.withDensity (fun x ↦ ENNReal.ofReal (g k x))
  have hmass : ∀ k, μSeq k univ ≤ ENNReal.ofReal C := fun k ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int k) (Eventually.of_forall (hg_nn k)),
      integral_congr_ae (hg_ae k)]
    exact ENNReal.ofReal_le_ofReal (hf_bd k)
  obtain ⟨μ, φ, hμ_fin, hφ, hμ_mass, hweak⟩ :=
    exists_subseq_weakStar_tendsto_of_bounded_measure hC hmass
  refine ⟨μ, φ, hμ_fin, hφ,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_mass).trans_eq (ENNReal.toReal_ofReal hC),
    fun h ↦ (hweak h).congr fun k ↦ ?_⟩
  have hwd := integral_withDensity_eq_integral_toReal_smul (μ := σ)
    (show Measurable (fun x ↦ ENNReal.ofReal (g (φ k) x)) from
      ENNReal.measurable_ofReal.comp (hg_meas (φ k)))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g := fun x ↦ h x)
  dsimp only [μSeq]
  rw [hwd]
  refine integral_congr_ae ((hg_ae (φ k)).mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nn (φ k) x), smul_eq_mul, mul_comm, hx]

/-- Integration of a continuous function against a summable countable linear combination of Dirac
masses evaluates to the corresponding infinite series. -/
theorem integral_eq_tsum_of_eq_sum_dirac {ν : Measure X} {z : ℕ → X} {a : ℕ → ℝ≥0}
    (hν : ν = Measure.sum (fun j ↦ (a j : ℝ≥0∞) • Measure.dirac (z j)))
    (ha_sum : Summable (fun j ↦ (a j : ℝ))) (h : C(X, ℝ)) :
    ∫ x, h x ∂ν = ∑' j, (a j : ℝ) * h (z j) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  have hsumm : Summable (fun j : ℕ ↦ ((a j : ℝ≥0∞)).toReal * ‖h (z j)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      (ha_sum.mul_right (max M 0))
    simp only [ENNReal.coe_toReal]
    exact mul_le_mul_of_nonneg_left ((hM (z j) (mem_univ _)).trans (le_max_left _ _))
      (NNReal.coe_nonneg (a j))
  rw [hν, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.coe_ne_top) hsumm]
  simp only [ENNReal.coe_toReal, smul_eq_mul]

end WeakStarCompactness

/-! ### Section 2: Density of Smooth Functions on `Sⁿ` -/

section SmoothDensitySphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- **Stone--Weierstrass density of `C^m` functions on the round sphere**: for every regularity
order `m : ℕ∞ω` (in particular `C^1` and `C^ω`), the `C^m` functions form a dense subset of
`C(sphere (0 : E) 1, ℝ)`. -/
theorem dense_setOf_contMDiff_sphere (m : ℕ∞ω) :
    Dense {f : C(sphere (0 : E) 1, ℝ) | ContMDiff (𝓡 n) 𝓘(ℝ) m f} := by
  let A : Subalgebra ℝ C(sphere (0 : E) 1, ℝ) :=
    { carrier := {f : C(sphere (0 : E) 1, ℝ) | ContMDiff (𝓡 n) 𝓘(ℝ) m f}
      mul_mem' := fun hf hg ↦ hf.mul hg
      add_mem' := fun hf hg ↦ hf.add hg
      algebraMap_mem' := fun r ↦ contMDiff_const (c := r) }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let f : C(sphere (0 : E) 1, ℝ) :=
      ⟨fun z ↦ ⟪(x : E), (z : E)⟫, continuous_const.inner continuous_subtype_val⟩
    refine ⟨f, ⟨f, ?_, rfl⟩, ?_⟩
    · exact (innerSL ℝ (x : E)).contMDiff.comp contMDiff_coe_sphere
    · intro hEq
      have h1 : ⟪(x : E), (y : E)⟫ = 1 := by
        simpa [f, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x] using hEq.symm
      exact hxy (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere y)).mp h1))
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro f
  have hmem : f ∈ (A.topologicalClosure : Set C(sphere (0 : E) 1, ℝ)) := by
    rw [htop]; trivial
  exact hmem

/-- Every continuous function `h : C(sphere (0 : E) 1, ℝ)` can be uniformly approximated within
any `ε > 0` by a `C^m` function on `sphere (0 : E) 1`. -/
theorem exists_contMDiff_dist_lt_of_continuousMap (m : ℕ∞ω) (h : C(sphere (0 : E) 1, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) m ψ ∧ ∀ x, |ψ x - h x| < ε := by
  obtain ⟨f, hf_mem, hf_dist⟩ :=
    Metric.mem_closure_iff.mp (dense_setOf_contMDiff_sphere (E := E) (n := n) m h) ε hε
  refine ⟨f, hf_mem, fun x ↦ ?_⟩
  rw [dist_comm, dist_eq_norm] at hf_dist
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - h) x)
    hf_dist

end SmoothDensitySphere

/-! ### Section 3: Lions's Concentration-Compactness Principle on `Sⁿ` -/

section LionsConcentrationCompactness

private lemma add_rpow_le_weighted {p δ a b : ℝ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (1 - δ) ^ (1 - p) * a ^ p + δ ^ (1 - p) * b ^ p := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (div_nonneg ha h1δ.le))
    (mem_Ici.mpr (div_nonneg hb hδ0.le)) h1δ.le hδ0.le (sub_add_cancel 1 δ)
  simp only [smul_eq_mul] at hconv
  rw [mul_div_cancel₀ _ h1δ.ne', mul_div_cancel₀ _ hδ0.ne',
    Real.div_rpow ha h1δ.le, Real.div_rpow hb hδ0.le] at hconv
  have hpow1 : (1 - δ) * (a ^ p / (1 - δ) ^ p) = (1 - δ) ^ (1 - p) * a ^ p := by
    rw [Real.rpow_sub h1δ, Real.rpow_one]; ring
  have hpow2 : δ * (b ^ p / δ ^ p) = δ ^ (1 - p) * b ^ p := by
    rw [Real.rpow_sub hδ0, Real.rpow_one]; ring
  rwa [hpow1, hpow2] at hconv

private lemma exists_nonneg_upper_bound_of_tendsto_zero {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (htend : Tendsto a atTop (𝓝 0)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, a k ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨1 + ∑ j ∈ Finset.range N, a j, by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ ha j), fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha k)] at h1
    linarith [Finset.sum_nonneg (s := Finset.range N) fun j _ ↦ ha j]
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hk)
    linarith [Finset.single_le_sum (fun j _ ↦ ha j) hmem]

private lemma summable_rpow_le_of_atomic_reverseHolder {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ]
    {z : ℕ → X} {a : ℕ → ℝ≥0} {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C)
    (hdist : ∀ i j, a i ≠ 0 → a j ≠ 0 → z i = z j → i = j)
    (hpt : ∀ j, (a j : ℝ) ^ θ ≤ C * (μ {z j}).toReal) :
    Summable (fun j ↦ (a j : ℝ) ^ θ) ∧ ∑' j, (a j : ℝ) ^ θ ≤ C * (μ univ).toReal := by
  classical
  have hfin : ∀ F : Finset ℕ, ∑ j ∈ F, (a j : ℝ) ^ θ ≤ C * (μ univ).toReal := by
    intro F
    let Fpos : Finset ℕ := F.filter (fun j ↦ a j ≠ 0)
    have hsum_eq : ∑ j ∈ F, (a j : ℝ) ^ θ = ∑ j ∈ Fpos, (a j : ℝ) ^ θ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjF hjnot ↦ ?_
      rw [Finset.mem_filter] at hjnot
      have ha0 : a j = 0 := not_not.mp fun hne ↦ hjnot ⟨hjF, hne⟩
      simp [ha0, Real.zero_rpow hθ.ne']
    have hdisj : Set.Pairwise (Fpos : Set ℕ) (fun i j ↦ Disjoint ({z i} : Set X) {z j}) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_filter] at hi hj
      exact Set.disjoint_singleton.mpr fun heq ↦ hij (hdist i j hi.2 hj.2 heq)
    have hμ_sum : ∑ j ∈ Fpos, (μ {z j}).toReal ≤ (μ univ).toReal := by
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
        ← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
      exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
    calc ∑ j ∈ F, (a j : ℝ) ^ θ = ∑ j ∈ Fpos, (a j : ℝ) ^ θ := hsum_eq
      _ ≤ ∑ j ∈ Fpos, C * (μ {z j}).toReal := Finset.sum_le_sum fun j _ ↦ hpt j
      _ = C * ∑ j ∈ Fpos, (μ {z j}).toReal := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (μ univ).toReal := mul_le_mul_of_nonneg_left hμ_sum hC
  have hsumm : Summable (fun j ↦ (a j : ℝ) ^ θ) :=
    summable_of_sum_le (fun j ↦ Real.rpow_nonneg (a j).2 θ) hfin
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩

private lemma nonempty_sphere_of_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (finrank ℝ E = n + 1)] :
    Nonempty (sphere (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  exact ⟨⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩⟩

private lemma sub_div_pos_of_lt {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < ((n : ℝ) - p) / (n : ℝ) :=
  div_pos (sub_pos.mpr hpn) ((zero_lt_one.trans hp).trans hpn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private lemma integrable_val_and_grad_rpow_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    {u : sphere (0 : E) 1 → ℝ} {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p u g) :
    Integrable (fun x ↦ |u x| ^ p) (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ∧
      Integrable (fun x ↦ ‖g x‖ ^ p) (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨hu_lp, hg_lp, -⟩ := (Manifold.hasWeakMGradientLp_iff ..).mp hW
  refine ⟨?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hu_lp.integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
  · simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (norm_nonneg _)] using
      hg_lp.integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top

private lemma weighted_mul_grad_integral_le {p δ Cψ Cdψ : ℝ} (hp : 1 < p) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hCdψ_nn : 0 ≤ Cdψ) {u ψ : sphere (0 : E) 1 → ℝ}
    {g : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : Manifold.HasWeakMGradientLp (𝓡 n) p u g) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 ψ)
    (hCψ : ∀ x, |ψ x| ≤ Cψ) (hCdψ : ∀ x, ‖Manifold.mgradient (𝓡 n) ψ x‖ ≤ Cdψ) :
    ∫ x, ‖ψ x • g x + u x • Manifold.mgradient (𝓡 n) ψ x‖ ^ p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤
      (1 - δ) ^ (1 - p) * (∫ x, |ψ x| ^ p * ‖g x‖ ^ p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) +
      δ ^ (1 - p) * Cdψ ^ p * (∫ x, |u x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  set σ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hu_int, hg_int⟩ := integrable_val_and_grad_rpow_of_hasWeakMGradientLp hp hW
  have hgv_int := (integrable_val_and_grad_rpow_of_hasWeakMGradientLp hp (hW.mul_contMDiff hp hψ)).2
  have hψp_g_int : Integrable (fun x ↦ |ψ x| ^ p * ‖g x‖ ^ p) σ :=
    (hg_int.const_mul (Cψ ^ p)).mono'
      ((hψ.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hCψ x) hp0.le) (Real.rpow_nonneg (norm_nonneg _) _))
  have hpt : ∀ x, ‖ψ x • g x + u x • Manifold.mgradient (𝓡 n) ψ x‖ ^ p ≤
      (1 - δ) ^ (1 - p) * (|ψ x| ^ p * ‖g x‖ ^ p) + δ ^ (1 - p) * Cdψ ^ p * |u x| ^ p := by
    intro x
    have htri : ‖ψ x • g x + u x • Manifold.mgradient (𝓡 n) ψ x‖ ≤
        |ψ x| * ‖g x‖ + Cdψ * |u x| := by
      calc ‖ψ x • g x + u x • Manifold.mgradient (𝓡 n) ψ x‖
          ≤ ‖ψ x • g x‖ + ‖u x • Manifold.mgradient (𝓡 n) ψ x‖ := norm_add_le _ _
        _ = |ψ x| * ‖g x‖ + |u x| * ‖Manifold.mgradient (𝓡 n) ψ x‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |ψ x| * ‖g x‖ + Cdψ * |u x| := by
              rw [mul_comm Cdψ]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCdψ x) (abs_nonneg _))
    calc ‖ψ x • g x + u x • Manifold.mgradient (𝓡 n) ψ x‖ ^ p
        ≤ (|ψ x| * ‖g x‖ + Cdψ * |u x|) ^ p := Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      _ ≤ (1 - δ) ^ (1 - p) * (|ψ x| * ‖g x‖) ^ p + δ ^ (1 - p) * (Cdψ * |u x|) ^ p :=
            add_rpow_le_weighted hp.le hδ0 hδ1 (mul_nonneg (abs_nonneg _) (norm_nonneg _))
              (mul_nonneg hCdψ_nn (abs_nonneg _))
      _ = (1 - δ) ^ (1 - p) * (|ψ x| ^ p * ‖g x‖ ^ p) + δ ^ (1 - p) * Cdψ ^ p * |u x| ^ p := by
            rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
              Real.mul_rpow hCdψ_nn (abs_nonneg _), mul_assoc]
  calc ∫ x, ‖ψ x • g x + u x • Manifold.mgradient (𝓡 n) ψ x‖ ^ p ∂σ
      ≤ ∫ x, ((1 - δ) ^ (1 - p) * (|ψ x| ^ p * ‖g x‖ ^ p) +
          δ ^ (1 - p) * Cdψ ^ p * |u x| ^ p) ∂σ :=
        integral_mono hgv_int ((hψp_g_int.const_mul _).add (hu_int.const_mul _)) hpt
    _ = (1 - δ) ^ (1 - p) * (∫ x, |ψ x| ^ p * ‖g x‖ ^ p ∂σ) +
          δ ^ (1 - p) * Cdψ ^ p * (∫ x, |u x| ^ p ∂σ) := by
        rw [integral_add (hψp_g_int.const_mul _) (hu_int.const_mul _),
          integral_const_mul, integral_const_mul]

private lemma reverseHolder_contMDiff_of_weakStar_sobolev {p S : ℝ} (hp : 1 < p) (hpn : p < n)
    (hS : 0 < S) {u : ℕ → sphere (0 : E) 1 → ℝ}
    {g : ℕ → (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    {μ ν : Measure (sphere (0 : E) 1)}
    (hW : ∀ k, Manifold.HasWeakMGradientLp (𝓡 n) p (u k) (g k))
    (hu_p : Tendsto (fun k ↦ ∫ x, |u k x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
      atTop (𝓝 0))
    {B : ℝ} (hg_bd : ∀ k, ∫ x, ‖g k x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤ B)
    (hμ_weak : ∀ h : C(sphere (0 : E) 1, ℝ),
      Tendsto (fun k ↦ ∫ x, h x * ‖g k x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
        atTop (𝓝 (∫ x, h x ∂μ)))
    (hν_weak : ∀ h : C(sphere (0 : E) 1, ℝ),
      Tendsto (fun k ↦ ∫ x, h x * |u k x| ^ sobolevConjugate n p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) atTop (𝓝 (∫ x, h x ∂ν)))
    (hSob : ∀ M : ℝ, 0 ≤ M → ∃ C₀ : ℝ,
      ∀ (f : sphere (0 : E) 1 → ℝ) (gf : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x),
        Manifold.HasWeakMGradientLp (𝓡 n) p f gf →
        (∫ x, ‖gf x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) +
          (∫ x, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ≤ M →
        (∫ x, |f x| ^ sobolevConjugate n p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^
            (((n : ℝ) - p) / (n : ℝ)) ≤
          S ^ p * (∫ x, ‖gf x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) +
            C₀ * (∫ x, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (min p 2 / p))
    {ψ : sphere (0 : E) 1 → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ) 1 ψ) :
    (∫ x, |ψ x| ^ sobolevConjugate n p ∂ν) ^ (((n : ℝ) - p) / (n : ℝ)) ≤
      S ^ p * ∫ x, |ψ x| ^ p ∂μ := by
  set σ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hexp_pos : 0 < ((n : ℝ) - p) / (n : ℝ) := sub_div_pos_of_lt hp hpn
  have hpStar0 : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have hmin_pos : 0 < min p 2 / p := div_pos (lt_min hp0 two_pos) hp0
  obtain ⟨Bu, hBu_nn, hBu⟩ := exists_nonneg_upper_bound_of_tendsto_zero
    (fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hu_p
  set Bg : ℝ := max B 0
  have hBg_nn : 0 ≤ Bg := le_max_right B 0
  have hBg : ∀ k, ∫ x, ‖g k x‖ ^ p ∂σ ≤ Bg := fun k ↦ (hg_bd k).trans (le_max_left B 0)
  obtain ⟨Cψ₀, hCψ₀⟩ := hψ.continuous.bounded_above_of_compact_support
    (HasCompactSupport.of_compactSpace ψ)
  obtain ⟨Cdψ₀, hCdψ₀⟩ := (Manifold.continuous_norm_mgradient hψ).bounded_above_of_compact_support
    (HasCompactSupport.of_compactSpace _)
  set Cψ : ℝ := max Cψ₀ 0
  set Cdψ : ℝ := max Cdψ₀ 0
  have hCψ_nn : 0 ≤ Cψ := le_max_right _ _
  have hCdψ_nn : 0 ≤ Cdψ := le_max_right _ _
  have hCψ : ∀ x, |ψ x| ≤ Cψ := fun x ↦ by
    simpa only [Real.norm_eq_abs] using (hCψ₀ x).trans (le_max_left _ _)
  have hCdψ : ∀ x, ‖Manifold.mgradient (𝓡 n) ψ x‖ ≤ Cdψ := fun x ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hCdψ₀ x).trans (le_max_left _ _)
  let v : ℕ → sphere (0 : E) 1 → ℝ := fun k x ↦ ψ x * u k x
  let gv : ℕ → (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x :=
    fun k x ↦ ψ x • g k x + u k x • Manifold.mgradient (𝓡 n) ψ x
  have hvW : ∀ k, Manifold.HasWeakMGradientLp (𝓡 n) p (v k) (gv k) :=
    fun k ↦ (hW k).mul_contMDiff hp hψ
  have hv_le : ∀ k, ∫ x, |v k x| ^ p ∂σ ≤ Cψ ^ p * ∫ x, |u k x| ^ p ∂σ := fun k ↦ by
    obtain ⟨hu_int, _⟩ := integrable_val_and_grad_rpow_of_hasWeakMGradientLp hp (hW k)
    obtain ⟨hv_int, _⟩ := integrable_val_and_grad_rpow_of_hasWeakMGradientLp hp (hvW k)
    calc ∫ x, |v k x| ^ p ∂σ ≤ ∫ x, Cψ ^ p * |u k x| ^ p ∂σ :=
          integral_mono hv_int (hu_int.const_mul _) fun x ↦ by
            dsimp only [v]
            rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) (hCψ x) hp0.le) (Real.rpow_nonneg (abs_nonneg _) _)
      _ = Cψ ^ p * ∫ x, |u k x| ^ p ∂σ := integral_const_mul _ _
  have hψp_g_le : ∀ k, ∫ x, |ψ x| ^ p * ‖g k x‖ ^ p ∂σ ≤ Cψ ^ p * Bg := fun k ↦ by
    obtain ⟨_, hg_int⟩ := integrable_val_and_grad_rpow_of_hasWeakMGradientLp hp (hW k)
    have hψp_g_int : Integrable (fun x ↦ |ψ x| ^ p * ‖g k x‖ ^ p) σ :=
      (hg_int.const_mul (Cψ ^ p)).mono'
        ((hψ.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable.mul
          hg_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _))]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (abs_nonneg _) (hCψ x) hp0.le) (Real.rpow_nonneg (norm_nonneg _) _))
    calc ∫ x, |ψ x| ^ p * ‖g k x‖ ^ p ∂σ ≤ ∫ x, Cψ ^ p * ‖g k x‖ ^ p ∂σ :=
          integral_mono hψp_g_int (hg_int.const_mul _) fun x ↦
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) (hCψ x) hp0.le) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = Cψ ^ p * ∫ x, ‖g k x‖ ^ p ∂σ := integral_const_mul _ _
      _ ≤ Cψ ^ p * Bg := mul_le_mul_of_nonneg_left (hBg k) (Real.rpow_nonneg hCψ_nn p)
  set Mψ : ℝ := (1 / 2 : ℝ) ^ (1 - p) * (Cψ ^ p * Bg) +
    (1 / 2 : ℝ) ^ (1 - p) * Cdψ ^ p * Bu + Cψ ^ p * Bu
  obtain ⟨C₀, hC₀⟩ := hSob Mψ (by positivity)
  have hv_bd : ∀ k, (∫ x, ‖gv k x‖ ^ p ∂σ) + (∫ x, |v k x| ^ p ∂σ) ≤ Mψ := fun k ↦ by
    have h1 := weighted_mul_grad_integral_le hp (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hCdψ_nn (hW k) hψ hCψ hCdψ
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
    have h2 : (1 / 2 : ℝ) ^ (1 - p) * (∫ x, |ψ x| ^ p * ‖g k x‖ ^ p ∂σ) ≤
        (1 / 2 : ℝ) ^ (1 - p) * (Cψ ^ p * Bg) :=
      mul_le_mul_of_nonneg_left (hψp_g_le k) (by positivity)
    have h3 : (1 / 2 : ℝ) ^ (1 - p) * Cdψ ^ p * (∫ x, |u k x| ^ p ∂σ) ≤
        (1 / 2 : ℝ) ^ (1 - p) * Cdψ ^ p * Bu :=
      mul_le_mul_of_nonneg_left (hBu k) (by positivity)
    have h4 : ∫ x, |v k x| ^ p ∂σ ≤ Cψ ^ p * Bu :=
      (hv_le k).trans (mul_le_mul_of_nonneg_left (hBu k) (by positivity))
    dsimp only [Mψ, gv]; linarith
  have hv_p_zero : Tendsto (fun k ↦ ∫ x, |v k x| ^ p ∂σ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hv_le
      (by simpa only [mul_zero] using hu_p.const_mul (Cψ ^ p))
  let h_star : C(sphere (0 : E) 1, ℝ) :=
    ⟨fun x ↦ |ψ x| ^ sobolevConjugate n p, hψ.continuous.abs.rpow_const fun _ ↦ Or.inr hpStar0.le⟩
  let h_p : C(sphere (0 : E) 1, ℝ) :=
    ⟨fun x ↦ |ψ x| ^ p, hψ.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le⟩
  have hLHS_tend : Tendsto
      (fun k ↦ (∫ x, |v k x| ^ sobolevConjugate n p ∂σ) ^ (((n : ℝ) - p) / (n : ℝ)))
      atTop (𝓝 ((∫ x, |ψ x| ^ sobolevConjugate n p ∂ν) ^ (((n : ℝ) - p) / (n : ℝ)))) := by
    have h1 : Tendsto (fun k ↦ ∫ x, |v k x| ^ sobolevConjugate n p ∂σ)
        atTop (𝓝 (∫ x, |ψ x| ^ sobolevConjugate n p ∂ν)) :=
      (hν_weak h_star).congr fun k ↦ integral_congr_ae <| Eventually.of_forall fun x ↦ by
        simp only [v, h_star, ContinuousMap.coe_mk, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le).continuousAt.tendsto.comp h1
  have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∫ x, |ψ x| ^ sobolevConjugate n p ∂ν) ^ (((n : ℝ) - p) / (n : ℝ)) ≤
        S ^ p * (1 - δ) ^ (1 - p) * ∫ x, |ψ x| ^ p ∂μ := by
    intro δ hδ0 hδ1
    have hRHS_tend : Tendsto (fun k ↦
        S ^ p * ((1 - δ) ^ (1 - p) * (∫ x, |ψ x| ^ p * ‖g k x‖ ^ p ∂σ) +
          δ ^ (1 - p) * Cdψ ^ p * (∫ x, |u k x| ^ p ∂σ)) +
          C₀ * (∫ x, |v k x| ^ p ∂σ) ^ (min p 2 / p)) atTop
        (𝓝 (S ^ p * (1 - δ) ^ (1 - p) * ∫ x, |ψ x| ^ p ∂μ)) := by
      have hterm2 : Tendsto (fun k ↦ δ ^ (1 - p) * Cdψ ^ p * ∫ x, |u k x| ^ p ∂σ)
          atTop (𝓝 0) := by simpa only [mul_zero] using hu_p.const_mul (δ ^ (1 - p) * Cdψ ^ p)
      have hterm3 : Tendsto (fun k ↦ C₀ * (∫ x, |v k x| ^ p ∂σ) ^ (min p 2 / p))
          atTop (𝓝 0) := by
        have hr : Tendsto (fun k ↦ (∫ x, |v k x| ^ p ∂σ) ^ (min p 2 / p)) atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow hmin_pos.ne'] using
            (continuous_id.rpow_const fun _ ↦ Or.inr hmin_pos.le).continuousAt.tendsto.comp
              hv_p_zero
        simpa only [mul_zero] using hr.const_mul C₀
      simpa only [h_p, ContinuousMap.coe_mk, add_zero, mul_assoc] using
        (((((hμ_weak h_p).const_mul ((1 - δ) ^ (1 - p))).add hterm2).const_mul (S ^ p)).add hterm3)
    refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Eventually.of_forall fun k ↦ ?_)
    exact (hC₀ (v k) (gv k) (hvW k) (hv_bd k)).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (weighted_mul_grad_integral_le hp hδ0 hδ1 hCdψ_nn (hW k) hψ hCψ hCdψ)
        (by positivity : 0 ≤ S ^ p)) le_rfl)
  have hRHS_δ : Tendsto (fun δ : ℝ ↦ S ^ p * (1 - δ) ^ (1 - p) * ∫ x, |ψ x| ^ p ∂μ)
      (𝓝[>] 0) (𝓝 (S ^ p * ∫ x, |ψ x| ^ p ∂μ)) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ S ^ p * (1 - δ) ^ (1 - p) * ∫ x, |ψ x| ^ p ∂μ) 0 :=
      (continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))).mul
        continuousAt_const
    simpa only [sub_zero, Real.one_rpow, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_δ ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hδ0 hδ1
  exact hstep δ hδ0 hδ1

private lemma reverseHolder_continuousMap_of_contMDiff {p S : ℝ} (hp : 1 < p) (hpn : p < n)
    (hS : 0 < S) {μ ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hC1 : ∀ ψ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 1 ψ →
      (∫ x, |ψ x| ^ sobolevConjugate n p ∂ν) ^ (((n : ℝ) - p) / (n : ℝ)) ≤
        S ^ p * ∫ x, |ψ x| ^ p ∂μ)
    (h : C(sphere (0 : E) 1, ℝ)) :
    (∫ x, |h x| ^ sobolevConjugate n p ∂ν) ^ (1 / sobolevConjugate n p) ≤
      S * (∫ x, |h x| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hexp_pos : 0 < ((n : ℝ) - p) / (n : ℝ) := sub_div_pos_of_lt hp hpn
  have hpStar0 : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  choose ψ hψ_c1 hψ_dist using fun k : ℕ ↦
    exists_contMDiff_dist_lt_of_continuousMap (E := E) (n := n) 1 h
      (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hψ_tend : ∀ x, Tendsto (fun k ↦ ψ k x) atTop (𝓝 (h x)) := fun x ↦
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hψ_dist k x).trans_le (((one_div_le_one_div (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN.le)
  have hψ_bd : ∀ k x, |ψ k x| ≤ ‖h‖ + 1 := fun k x ↦ by
    have h1 : |ψ k x - h x| ≤ 1 :=
      (hψ_dist k x).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    have h2 : |h x| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h x
    linarith [abs_sub_abs_le_abs_sub (ψ k x) (h x)]
  have hdom_ν : Tendsto (fun k ↦ ∫ x, |ψ k x| ^ sobolevConjugate n p ∂ν)
      atTop (𝓝 (∫ x, |h x| ^ sobolevConjugate n p ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (‖h‖ + 1) ^ sobolevConjugate n p)
      (fun k ↦ ((hψ_c1 k).continuous.abs.rpow_const fun _ ↦ Or.inr hpStar0.le).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hψ_bd k x) hpStar0.le)
      (Eventually.of_forall fun x ↦
        (continuous_abs.rpow_const fun _ ↦ Or.inr hpStar0.le).continuousAt.tendsto.comp
          (hψ_tend x))
  have hdom_μ : Tendsto (fun k ↦ ∫ x, |ψ k x| ^ p ∂μ) atTop (𝓝 (∫ x, |h x| ^ p ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (‖h‖ + 1) ^ p)
      (fun k ↦ ((hψ_c1 k).continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hψ_bd k x) hp0.le)
      (Eventually.of_forall fun x ↦
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousAt.tendsto.comp (hψ_tend x))
  have hpow_le : (∫ x, |h x| ^ sobolevConjugate n p ∂ν) ^ (((n : ℝ) - p) / (n : ℝ)) ≤
      S ^ p * ∫ x, |h x| ^ p ∂μ :=
    le_of_tendsto_of_tendsto
      ((continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le).continuousAt.tendsto.comp hdom_ν)
      (hdom_μ.const_mul (S ^ p))
      (Eventually.of_forall fun k ↦ hC1 (ψ k) (hψ_c1 k))
  have h1 := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hpow_le
    (by positivity : (0 : ℝ) ≤ 1 / p)
  have hexp_mul : ((n : ℝ) - p) / (n : ℝ) * (1 / p) = 1 / sobolevConjugate n p := by
    have hn0 : (0 : ℝ) < n := hp0.trans hpn
    have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
    rw [sobolevConjugate_def]
    field_simp [hn0.ne', hp0.ne', hnp.ne']
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), hexp_mul,
    Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hS.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  exact h1

/-- **Lions's concentration-compactness principle on the round sphere `Sⁿ`**: given `1 < p < n`,
`S > 0`, a bounded-family Sobolev inequality on `W^{1,p}(Sⁿ)` matching the stereographic deficit
estimate for both `1 < p ≤ 2` and `2 < p < n`, and a sequence `(u_k, g_k)` with
`HasWeakMGradientLp (𝓡 n) p (u_k) (g_k)`, `∫ |u_k|^p → 0`, and uniformly bounded `∫ ‖g_k‖^p`,
there exist a strictly monotone subsequence `φ`, finite Borel measures `μ, ν` on `Sⁿ`, points
`z : ℕ → Sⁿ`, and nonnegative weights `a : ℕ → ℝ≥0` such that `‖g_{φ k}‖^p dσ ⇀ μ`,
`|u_{φ k}|^{p*} dσ ⇀ ν = Measure.sum (fun j ↦ (a j) • δ_{z j})` with distinct positive-weight
atoms, `(a j)^((n - p) / n) ≤ S^p * (μ {z j}).toReal`, `∑' j, (a j : ℝ) = (ν univ).toReal`, and
`∑' j, (a j : ℝ)^((n - p) / n) ≤ S^p * (μ univ).toReal`. -/
theorem lions_concentration_compactness_sphere_of_sobolev {p S : ℝ} (hp : 1 < p) (hpn : p < n)
    (hS : 0 < S) {u : ℕ → sphere (0 : E) 1 → ℝ}
    {g : ℕ → (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : ∀ k, Manifold.HasWeakMGradientLp (𝓡 n) p (u k) (g k))
    (hu_p : Tendsto (fun k ↦ ∫ x, |u k x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
      atTop (𝓝 0))
    {B : ℝ} (hg_bd : ∀ k, ∫ x, ‖g k x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤ B)
    (hSob : ∀ M : ℝ, 0 ≤ M → ∃ C₀ : ℝ,
      ∀ (f : sphere (0 : E) 1 → ℝ) (gf : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x),
        Manifold.HasWeakMGradientLp (𝓡 n) p f gf →
        (∫ x, ‖gf x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) +
          (∫ x, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ≤ M →
        (∫ x, |f x| ^ sobolevConjugate n p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^
            (((n : ℝ) - p) / (n : ℝ)) ≤
          S ^ p * (∫ x, ‖gf x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) +
            C₀ * (∫ x, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (min p 2 / p)) :
    ∃ (φ : ℕ → ℕ) (μ ν : Measure (sphere (0 : E) 1)) (z : ℕ → sphere (0 : E) 1) (a : ℕ → ℝ≥0),
      StrictMono φ ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      (∀ h : C(sphere (0 : E) 1, ℝ),
        Tendsto (fun k ↦ ∫ x, h x * ‖g (φ k) x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
          atTop (𝓝 (∫ x, h x ∂μ))) ∧
      (∀ h : C(sphere (0 : E) 1, ℝ),
        Tendsto (fun k ↦ ∫ x, h x * |u (φ k) x| ^ sobolevConjugate n p
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) atTop (𝓝 (∫ x, h x ∂ν))) ∧
      ν = Measure.sum (fun j ↦ (a j : ℝ≥0∞) • Measure.dirac (z j)) ∧
      (∀ i j, a i ≠ 0 → a j ≠ 0 → z i = z j → i = j) ∧
      (∀ j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) ≤ S ^ p * (μ {z j}).toReal) ∧
      Summable (fun j ↦ (a j : ℝ)) ∧
      (∑' j, (a j : ℝ)) = (ν univ).toReal ∧
      Summable (fun j ↦ (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ))) ∧
      (∑' j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ))) ≤ S ^ p * (μ univ).toReal := by
  set σ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  set pStar := sobolevConjugate n p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hexp_pos : 0 < ((n : ℝ) - p) / (n : ℝ) := sub_div_pos_of_lt hp hpn
  have hp_lt_star : p < pStar := lt_sobolevConjugate hp0 hpn
  obtain ⟨Bu, hBu_nn, hBu⟩ := exists_nonneg_upper_bound_of_tendsto_zero
    (fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hu_p
  set Bg : ℝ := max B 0
  have hBg_nn : 0 ≤ Bg := le_max_right B 0
  have hBg : ∀ k, ∫ x, ‖g k x‖ ^ p ∂σ ≤ Bg := fun k ↦ (hg_bd k).trans (le_max_left B 0)
  obtain ⟨C₀, hC₀⟩ := hSob (Bg + Bu) (add_nonneg hBg_nn hBu_nn)
  set K : ℝ := S ^ p * Bg + max C₀ 0 * Bu ^ (min p 2 / p)
  have hK_nn : 0 ≤ K := by positivity
  have hu_star_bd : ∀ k, ∫ x, |u k x| ^ pStar ∂σ ≤ K ^ ((n : ℝ) / ((n : ℝ) - p)) := fun k ↦ by
    have h1 := hC₀ (u k) (g k) (hW k) (add_le_add (hBg k) (hBu k))
    have h2 : (∫ x, |u k x| ^ pStar ∂σ) ^ (((n : ℝ) - p) / (n : ℝ)) ≤ K := by
      refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hBg k) (by positivity)) ?_)
      have hmin_nn : 0 ≤ min p 2 / p := div_nonneg (le_min hp0.le zero_le_two) hp0.le
      calc C₀ * (∫ x, |u k x| ^ p ∂σ) ^ (min p 2 / p)
          ≤ max C₀ 0 * (∫ x, |u k x| ^ p ∂σ) ^ (min p 2 / p) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        _ ≤ max C₀ 0 * Bu ^ (min p 2 / p) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                (hBu k) hmin_nn) (le_max_right _ _)
    have h3 := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) h2
      (div_nonneg hn0.le hnp.le)
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      show ((n : ℝ) - p) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) - p)) = 1 by
        field_simp [hn0.ne', hnp.ne'], Real.rpow_one] at h3
    exact h3
  have hg_int : ∀ k, Integrable (fun x ↦ ‖g k x‖ ^ p) σ :=
    fun k ↦ (integrable_val_and_grad_rpow_of_hasWeakMGradientLp hp (hW k)).2
  obtain ⟨_, _, hcrit⟩ := Manifold.exists_critical_sobolev_embedding_of_hasWeakMGradientLp
    (I := 𝓡 n) (M := sphere (0 : E) 1) hp (by simpa [finrank_euclideanSpace_fin] using hpn)
  have hu_star_int : ∀ k, Integrable (fun x ↦ |u k x| ^ pStar) σ := fun k ↦ by
    simpa only [finrank_euclideanSpace_fin, pStar, sobolevConjugate_def] using (hcrit (hW k)).1
  obtain ⟨μ, φ₁, hμ_fin, hφ₁, -, hμ_weak₁⟩ :=
    exists_subseq_weakStar_tendsto_of_bounded_density (σ := σ) hBg_nn
      (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hg_int hBg
  obtain ⟨ν, φ₂, hν_fin, hφ₂, -, hν_weak⟩ :=
    exists_subseq_weakStar_tendsto_of_bounded_density (σ := σ) (Real.rpow_nonneg hK_nn _)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) pStar)
      (fun k ↦ hu_star_int (φ₁ k)) (fun k ↦ hu_star_bd (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hμ_weak : ∀ h : C(sphere (0 : E) 1, ℝ),
      Tendsto (fun k ↦ ∫ x, h x * ‖g (φ k) x‖ ^ p ∂σ) atTop (𝓝 (∫ x, h x ∂μ)) :=
    fun h ↦ (hμ_weak₁ h).comp hφ₂.tendsto_atTop
  have hC1 : ∀ ψ : sphere (0 : E) 1 → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) 1 ψ →
      (∫ x, |ψ x| ^ pStar ∂ν) ^ (((n : ℝ) - p) / (n : ℝ)) ≤ S ^ p * ∫ x, |ψ x| ^ p ∂μ :=
    fun ψ hψ ↦ reverseHolder_contMDiff_of_weakStar_sobolev hp hpn hS
      (fun k ↦ hW (φ k)) (hu_p.comp hφ.tendsto_atTop) (fun k ↦ hg_bd (φ k))
      hμ_weak hν_weak hSob hψ
  have hRH : ∀ h : C(sphere (0 : E) 1, ℝ),
      (∫ x, |h x| ^ pStar ∂ν) ^ (1 / pStar) ≤ S * (∫ x, |h x| ^ p ∂μ) ^ (1 / p) :=
    reverseHolder_continuousMap_of_contMDiff hp hpn hS hC1
  have : Nonempty (sphere (0 : E) 1) := nonempty_sphere_of_finrank (E := E) n
  obtain ⟨z, aR, haR_nn, haR_sum, haR_dist, hν_eq, haR_tot, -, haR_pq, -⟩ :=
    lions_reverseHolder_atomic_decomp_of_continuousMap hp0 hp_lt_star hS.le hRH
  let a : ℕ → ℝ≥0 := fun j ↦ ⟨aR j, haR_nn j⟩
  have hratio : p / pStar = ((n : ℝ) - p) / (n : ℝ) := by
    rw [show pStar = (n : ℝ) * p / ((n : ℝ) - p) from sobolevConjugate_def n p]
    field_simp [hn0.ne', hp0.ne', hnp.ne']
  have hdist : ∀ i j, a i ≠ 0 → a j ≠ 0 → z i = z j → i = j := fun i j hai haj heq ↦ by
    by_contra hij
    exact haR_dist i j hij (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hai))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr haj)) heq
  have hpt : ∀ j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) ≤ S ^ p * (μ {z j}).toReal := fun j ↦ by
    change (aR j) ^ (((n : ℝ) - p) / (n : ℝ)) ≤ S ^ p * (μ {z j}).toReal
    simpa only [hratio] using haR_pq j
  obtain ⟨hsum_rpow, htsum_rpow_le⟩ :=
    summable_rpow_le_of_atomic_reverseHolder hexp_pos (by positivity : 0 ≤ S ^ p) hdist hpt
  have hν_sum : ν = Measure.sum (fun j ↦ (a j : ℝ≥0∞) • Measure.dirac (z j)) := by
    rw [hν_eq]
    congr 1; ext j
    rw [ENNReal.ofReal_eq_coe_nnreal (haR_nn j)]
    rfl
  exact ⟨φ, μ, ν, z, a, hφ, hμ_fin, hν_fin, hμ_weak, hν_weak, hν_sum, hdist, hpt,
    haR_sum, haR_tot, hsum_rpow, htsum_rpow_le⟩

end LionsConcentrationCompactness

/-! ### Section 4: Two-Point Antipodal Concentration Under Zero First Moment -/

section TwoPointAntipodal

private lemma two_rpow_mul_le_rpow_sub_div {n : ℕ} {p t : ℝ} (hp : 1 < p) (hpn : p < n)
    (ht0 : 0 ≤ t) (ht12 : t ≤ 1 / 2) :
    (2 : ℝ) ^ (p / (n : ℝ)) * t ≤ t ^ (((n : ℝ) - p) / (n : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [mul_zero, Real.zero_rpow (div_pos hnp hn0).ne']
  · have h1 : t ^ (p / (n : ℝ)) ≤ (1 / 2 : ℝ) ^ (p / (n : ℝ)) :=
      Real.rpow_le_rpow ht_pos.le ht12 (div_nonneg hp0.le hn0.le)
    have h2 : (1 / 2 : ℝ) ^ (p / (n : ℝ)) = ((2 : ℝ) ^ (p / (n : ℝ)))⁻¹ := by
      rw [one_div, Real.inv_rpow zero_le_two]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (p / (n : ℝ)) * t ^ (p / (n : ℝ)) ≤ 1 := by
      calc (2 : ℝ) ^ (p / (n : ℝ)) * t ^ (p / (n : ℝ))
          ≤ (2 : ℝ) ^ (p / (n : ℝ)) * ((2 : ℝ) ^ (p / (n : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h4 : t ^ (((n : ℝ) - p) / (n : ℝ)) = t * (t ^ (p / (n : ℝ)))⁻¹ := by
      rw [show ((n : ℝ) - p) / (n : ℝ) = 1 - p / (n : ℝ) by field_simp [hn0.ne'],
        Real.rpow_sub ht_pos, Real.rpow_one, div_eq_mul_inv]
    rw [h4, mul_comm t, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
    calc (2 : ℝ) ^ (p / (n : ℝ)) * t * t ^ (p / (n : ℝ))
        = (2 : ℝ) ^ (p / (n : ℝ)) * t ^ (p / (n : ℝ)) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right h3 ht_pos.le
      _ = t := one_mul t

private lemma eq_zero_or_half_of_two_rpow_mul_eq {n : ℕ} {p t : ℝ} (hp : 1 < p) (hpn : p < n)
    (ht0 : 0 ≤ t) (ht12 : t ≤ 1 / 2)
    (heq : (2 : ℝ) ^ (p / (n : ℝ)) * t = t ^ (((n : ℝ) - p) / (n : ℝ))) :
    t = 0 ∨ t = 1 / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  rcases ht0.eq_or_lt with rfl | ht_pos
  · exact Or.inl rfl
  · refine Or.inr (le_antisymm ht12 ?_)
    by_contra hlt
    push Not at hlt
    have h1 : t ^ (p / (n : ℝ)) < (1 / 2 : ℝ) ^ (p / (n : ℝ)) :=
      Real.rpow_lt_rpow ht_pos.le hlt (div_pos hp0 hn0)
    have h2 : (1 / 2 : ℝ) ^ (p / (n : ℝ)) = ((2 : ℝ) ^ (p / (n : ℝ)))⁻¹ := by
      rw [one_div, Real.inv_rpow zero_le_two]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (p / (n : ℝ)) * t ^ (p / (n : ℝ)) < 1 := by
      calc (2 : ℝ) ^ (p / (n : ℝ)) * t ^ (p / (n : ℝ))
          < (2 : ℝ) ^ (p / (n : ℝ)) * ((2 : ℝ) ^ (p / (n : ℝ)))⁻¹ :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h4 : (2 : ℝ) ^ (p / (n : ℝ)) * t * t ^ (p / (n : ℝ)) = t := by
      rw [heq, ← Real.rpow_add ht_pos,
        show ((n : ℝ) - p) / (n : ℝ) + p / (n : ℝ) = 1 by field_simp [hn0.ne']; ring,
        Real.rpow_one]
    have h5 : (2 : ℝ) ^ (p / (n : ℝ)) * t ^ (p / (n : ℝ)) * t < 1 * t :=
      mul_lt_mul_of_pos_right h3 ht_pos
    linarith

private lemma atomic_two_point_antipodal_of_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {z : ℕ → sphere (0 : E) 1} {a : ℕ → ℝ≥0}
    (ha_sum : Summable (fun j ↦ (a j : ℝ)))
    (ha_tot : ∑' j, (a j : ℝ) = 1)
    (hmom : ∀ w : E, ∑' j, (a j : ℝ) * ⟪(z j : E), w⟫ = 0)
    (hrpow_sum : Summable (fun j ↦ (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ))))
    (hrpow_le : ∑' j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) ≤ (2 : ℝ) ^ (p / (n : ℝ))) :
    (∑' j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) = (2 : ℝ) ^ (p / (n : ℝ))) ∧
      ∃ z₁ : sphere (0 : E) 1, ∀ h : C(sphere (0 : E) 1, ℝ),
        ∑' j, (a j : ℝ) * h (z j) = (1 / 2 : ℝ) * h z₁ + (1 / 2 : ℝ) * h (-z₁) := by
  have ha_le_half : ∀ j₀, (a j₀ : ℝ) ≤ 1 / 2 := fun j₀ ↦ by
    have hsumm_inner : Summable (fun j ↦ (a j : ℝ) * ⟪(z j : E), (z j₀ : E)⟫) := by
      refine Summable.of_norm_bounded (g := fun j ↦ (a j : ℝ)) ha_sum fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (a j))]
      have hcs : |⟪(z j : E), (z j₀ : E)⟫| ≤ 1 := by
        simpa only [norm_eq_of_mem_sphere (z j), norm_eq_of_mem_sphere (z j₀), mul_one] using
          abs_real_inner_le_norm (z j : E) (z j₀ : E)
      exact mul_le_of_le_one_right (NNReal.coe_nonneg (a j)) hcs
    have hnn : ∀ j, 0 ≤ (a j : ℝ) + (a j : ℝ) * ⟪(z j : E), (z j₀ : E)⟫ := fun j ↦ by
      have hcs : |⟪(z j : E), (z j₀ : E)⟫| ≤ 1 := by
        simpa only [norm_eq_of_mem_sphere (z j), norm_eq_of_mem_sphere (z j₀), mul_one] using
          abs_real_inner_le_norm (z j : E) (z j₀ : E)
      have hge : -1 ≤ ⟪(z j : E), (z j₀ : E)⟫ := (abs_le.mp hcs).1
      nlinarith [NNReal.coe_nonneg (a j)]
    have hle := (ha_sum.add hsumm_inner).le_tsum j₀ fun j _ ↦ hnn j
    rw [ha_sum.tsum_add hsumm_inner, ha_tot, hmom (z j₀ : E), add_zero,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (z j₀), one_pow, mul_one] at hle
    linarith
  have hpt_le : ∀ j, (2 : ℝ) ^ (p / (n : ℝ)) * (a j : ℝ) ≤
      (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) :=
    fun j ↦ two_rpow_mul_le_rpow_sub_div hp hpn (NNReal.coe_nonneg (a j)) (ha_le_half j)
  have htsum_ge : (2 : ℝ) ^ (p / (n : ℝ)) ≤
      ∑' j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) := by
    calc (2 : ℝ) ^ (p / (n : ℝ)) = (2 : ℝ) ^ (p / (n : ℝ)) * ∑' j, (a j : ℝ) := by
            rw [ha_tot, mul_one]
      _ = ∑' j, (2 : ℝ) ^ (p / (n : ℝ)) * (a j : ℝ) := tsum_mul_left.symm
      _ ≤ ∑' j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) :=
            (ha_sum.mul_left _).tsum_le_tsum hpt_le hrpow_sum
  have htsum_eq : ∑' j, (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) = (2 : ℝ) ^ (p / (n : ℝ)) :=
    le_antisymm hrpow_le htsum_ge
  have hdiff_zero :
      ∑' j, ((a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) - (2 : ℝ) ^ (p / (n : ℝ)) * (a j : ℝ)) = 0 := by
    rw [hrpow_sum.tsum_sub (ha_sum.mul_left _), htsum_eq, tsum_mul_left, ha_tot, mul_one, sub_self]
  have hpt_eq : ∀ j, (a j : ℝ) = 0 ∨ (a j : ℝ) = 1 / 2 := fun j ↦ by
    have hterm_le : (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) -
        (2 : ℝ) ^ (p / (n : ℝ)) * (a j : ℝ) ≤ 0 := by
      rw [← hdiff_zero]
      exact (hrpow_sum.sub (ha_sum.mul_left _)).le_tsum j fun i _ ↦ sub_nonneg.mpr (hpt_le i)
    have hterm_eq : (2 : ℝ) ^ (p / (n : ℝ)) * (a j : ℝ) =
        (a j : ℝ) ^ (((n : ℝ) - p) / (n : ℝ)) :=
      le_antisymm (hpt_le j) (by linarith)
    exact eq_zero_or_half_of_two_rpow_mul_eq hp hpn (NNReal.coe_nonneg (a j)) (ha_le_half j)
      hterm_eq
  have hex1 : ∃ j₁ : ℕ, (a j₁ : ℝ) = 1 / 2 := by
    by_contra hall
    push Not at hall
    have hz : ∀ j, (a j : ℝ) = 0 := fun j ↦ (hpt_eq j).resolve_right (hall j)
    have h0 : ∑' j, (a j : ℝ) = 0 := by simp [hz]
    linarith [ha_tot]
  obtain ⟨j₁, hj₁⟩ := hex1
  have hex2 : ∃ j₂ : ℕ, j₂ ≠ j₁ ∧ (a j₂ : ℝ) = 1 / 2 := by
    by_contra hall
    push Not at hall
    have hz : ∀ j, j ≠ j₁ → (a j : ℝ) = 0 := fun j hne ↦ (hpt_eq j).resolve_right (hall j hne)
    have h1 : ∑' j, (a j : ℝ) = (a j₁ : ℝ) := tsum_eq_single j₁ hz
    linarith [ha_tot, hj₁]
  obtain ⟨j₂, hj₂_ne, hj₂⟩ := hex2
  have hother_zero : ∀ j, j ≠ j₁ → j ≠ j₂ → (a j : ℝ) = 0 := fun j h1 h2 ↦ by
    rcases hpt_eq j with h0 | hhalf
    · exact h0
    · let s : Finset ℕ := {j₁, j₂, j}
      have hle : ∑ i ∈ s, (a i : ℝ) ≤ ∑' i, (a i : ℝ) :=
        ha_sum.sum_le_tsum s fun i _ ↦ NNReal.coe_nonneg (a i)
      have hcard : ∑ i ∈ s, (a i : ℝ) = 3 / 2 := by
        have hnotmem : j₁ ∉ ({j₂, j} : Finset ℕ) := by simp [hj₂_ne.symm, h1.symm]
        simp only [s, Finset.sum_insert hnotmem, Finset.sum_pair h2.symm, hj₁, hj₂, hhalf]
        norm_num
      linarith [ha_tot]
  have hz₂_eq : z j₂ = -z j₁ := by
    have hmom_pair : ∀ w : E,
        (1 / 2 : ℝ) * ⟪(z j₁ : E), w⟫ + (1 / 2 : ℝ) * ⟪(z j₂ : E), w⟫ = 0 := fun w ↦ by
      have hts : (∑' j, (a j : ℝ) * ⟪(z j : E), w⟫) =
          ∑ j ∈ ({j₁, j₂} : Finset ℕ), (a j : ℝ) * ⟪(z j : E), w⟫ :=
        tsum_eq_sum fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hother_zero j hj.1 hj.2, zero_mul]
      rw [Finset.sum_pair hj₂_ne.symm, hj₁, hj₂] at hts
      linarith [hmom w]
    have hsum0 : (z j₁ : E) + (z j₂ : E) = 0 := by
      have hinner0 : ⟪(z j₁ : E) + (z j₂ : E), (z j₁ : E) + (z j₂ : E)⟫ = 0 := by
        rw [inner_add_left]
        linarith [hmom_pair ((z j₁ : E) + (z j₂ : E))]
      exact inner_self_eq_zero.mp hinner0
    exact Subtype.ext (by rw [coe_neg_sphere]; exact eq_neg_of_add_eq_zero_right hsum0)
  refine ⟨htsum_eq, z j₁, fun h ↦ ?_⟩
  have hts : (∑' j, (a j : ℝ) * h (z j)) =
      ∑ j ∈ ({j₁, j₂} : Finset ℕ), (a j : ℝ) * h (z j) :=
    tsum_eq_sum fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hother_zero j hj.1 hj.2, zero_mul]
  rw [hts, Finset.sum_pair hj₂_ne.symm, hj₁, hj₂, hz₂_eq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- **Two-point antipodal concentration under vanishing first moment**: under the hypotheses of
`lions_concentration_compactness_sphere_of_sobolev`, if in addition each `u_k` has unit critical
mass `∫ |u_k|^{p*} dσ = 1`, vanishing first moment `∫ |u_k|^{p*} • x dσ = 0`, and gradient energy
`S^p * ∫ ‖g_k‖^p dσ ≤ 2^(p / n)`, then along a strictly monotone subsequence `φ` there exists
`z₁ ∈ Sⁿ` such that `|u_{φ k}|^{p*} dσ ⇀ (1 / 2) δ_{z₁} + (1 / 2) δ_{-z₁}` and
`S^p * ∫ ‖g_{φ k}‖^p dσ → 2^(p / n)`. -/
theorem two_point_antipodal_concentration_of_zero_first_moment {p S : ℝ} (hp : 1 < p)
    (hpn : p < n) (hS : 0 < S) {u : ℕ → sphere (0 : E) 1 → ℝ}
    {g : ℕ → (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
    (hW : ∀ k, Manifold.HasWeakMGradientLp (𝓡 n) p (u k) (g k))
    (hu_p : Tendsto (fun k ↦ ∫ x, |u k x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
      atTop (𝓝 0))
    (hSob : ∀ M : ℝ, 0 ≤ M → ∃ C₀ : ℝ,
      ∀ (f : sphere (0 : E) 1 → ℝ) (gf : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x),
        Manifold.HasWeakMGradientLp (𝓡 n) p f gf →
        (∫ x, ‖gf x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) +
          (∫ x, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ≤ M →
        (∫ x, |f x| ^ sobolevConjugate n p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^
            (((n : ℝ) - p) / (n : ℝ)) ≤
          S ^ p * (∫ x, ‖gf x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) +
            C₀ * (∫ x, |f x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (min p 2 / p))
    (hu_mass : ∀ k, ∫ x, |u k x| ^ sobolevConjugate n p
      ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 1)
    (hu_moment : ∀ k, ∫ x, |u k x| ^ sobolevConjugate n p • (x : E)
      ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 0)
    (hg_energy : ∀ k, S ^ p * ∫ x, ‖g k x‖ ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) ≤
      (2 : ℝ) ^ (p / (n : ℝ))) :
    ∃ (φ : ℕ → ℕ) (z₁ : sphere (0 : E) 1),
      StrictMono φ ∧
      (∀ h : C(sphere (0 : E) 1, ℝ),
        Tendsto (fun k ↦ ∫ x, h x * |u (φ k) x| ^ sobolevConjugate n p
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1))
          atTop (𝓝 ((1 / 2 : ℝ) * h z₁ + (1 / 2 : ℝ) * h (-z₁)))) ∧
      Tendsto (fun k ↦ S ^ p * ∫ x, ‖g (φ k) x‖ ^ p
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) atTop (𝓝 ((2 : ℝ) ^ (p / (n : ℝ)))) := by
  set σ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  set pStar := sobolevConjugate n p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hSp_pos : 0 < S ^ p := Real.rpow_pos_of_pos hS p
  have hg_bd : ∀ k, ∫ x, ‖g k x‖ ^ p ∂σ ≤ (2 : ℝ) ^ (p / (n : ℝ)) / S ^ p := fun k ↦
    (le_div_iff₀' hSp_pos).mpr (hg_energy k)
  obtain ⟨φ, μ, ν, z, a, hφ, hμ_fin, hν_fin, hμ_weak, hν_weak, hν_sum, -, -,
      ha_sum, ha_tot, hrpow_sum, hrpow_le⟩ :=
    lions_concentration_compactness_sphere_of_sobolev hp hpn hS hW hu_p hg_bd hSob
  have hν_univ : (ν univ).toReal = 1 := by
    have h1 : Tendsto (fun k ↦ ∫ x, (1 : ℝ) * |u (φ k) x| ^ pStar ∂σ)
        atTop (𝓝 (∫ _ : sphere (0 : E) 1, (1 : ℝ) ∂ν)) :=
      hν_weak (ContinuousMap.const (sphere (0 : E) 1) (1 : ℝ))
    simp only [one_mul, hu_mass, integral_const, smul_eq_mul, mul_one, Measure.real] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have ha_tot_one : ∑' j, (a j : ℝ) = 1 := ha_tot.trans hν_univ
  have hμ_tend : Tendsto (fun k ↦ S ^ p * ∫ x, ‖g (φ k) x‖ ^ p ∂σ)
      atTop (𝓝 (S ^ p * (μ univ).toReal)) := by
    have h1 := hμ_weak (ContinuousMap.const (sphere (0 : E) 1) (1 : ℝ))
    simp only [ContinuousMap.const_apply, one_mul, integral_const, smul_eq_mul, mul_one,
      Measure.real] at h1
    exact h1.const_mul (S ^ p)
  have hμ_le : S ^ p * (μ univ).toReal ≤ (2 : ℝ) ^ (p / (n : ℝ)) :=
    le_of_tendsto hμ_tend (Eventually.of_forall fun k ↦ hg_energy (φ k))
  obtain ⟨_, _, hcrit⟩ := Manifold.exists_critical_sobolev_embedding_of_hasWeakMGradientLp
    (I := 𝓡 n) (M := sphere (0 : E) 1) hp (by simpa [finrank_euclideanSpace_fin] using hpn)
  have hu_star_int : ∀ k, Integrable (fun x ↦ |u k x| ^ pStar) σ := fun k ↦ by
    simpa only [finrank_euclideanSpace_fin, pStar, sobolevConjugate_def] using (hcrit (hW k)).1
  have hmom : ∀ w : E, ∑' j, (a j : ℝ) * ⟪(z j : E), w⟫ = 0 := fun w ↦ by
    let hw : C(sphere (0 : E) 1, ℝ) :=
      ⟨fun x ↦ ⟪(x : E), w⟫, continuous_subtype_val.inner continuous_const⟩
    have h1 : Tendsto (fun k ↦ ∫ x, hw x * |u (φ k) x| ^ pStar ∂σ)
        atTop (𝓝 (∫ x, hw x ∂ν)) := hν_weak hw
    have hzero : ∀ k, ∫ x, hw x * |u (φ k) x| ^ pStar ∂σ = 0 := fun k ↦ by
      have hint_vec : Integrable (fun x : sphere (0 : E) 1 ↦ |u (φ k) x| ^ pStar • (x : E)) σ :=
        (hu_star_int (φ k)).mono'
          ((hu_star_int (φ k)).aestronglyMeasurable.smul
            continuous_subtype_val.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              norm_eq_of_mem_sphere x, mul_one])
      have hcomm := (innerSL ℝ w).integral_comp_comm hint_vec
      have hcomm' : ∫ x : sphere (0 : E) 1, ⟪(x : E), w⟫ * |u (φ k) x| ^ pStar ∂σ =
          ⟪w, ∫ x : sphere (0 : E) 1, |u (φ k) x| ^ pStar • (x : E) ∂σ⟫ := by
        simpa only [innerSL_apply_apply, real_inner_smul_right, mul_comm, real_inner_comm] using
          hcomm
      rw [show (fun x : sphere (0 : E) 1 ↦ hw x * |u (φ k) x| ^ pStar) =
            fun x : sphere (0 : E) 1 ↦ ⟪(x : E), w⟫ * |u (φ k) x| ^ pStar from rfl,
        hcomm', hu_moment (φ k), inner_zero_right]
    simp_rw [hzero] at h1
    have hν_hw : ∫ x, hw x ∂ν = 0 := tendsto_nhds_unique h1 tendsto_const_nhds
    rwa [integral_eq_tsum_of_eq_sum_dirac hν_sum ha_sum hw] at hν_hw
  obtain ⟨hrpow_eq, z₁, hz₁⟩ := atomic_two_point_antipodal_of_bounds hp hpn ha_sum ha_tot_one
    hmom hrpow_sum (hrpow_le.trans hμ_le)
  have hμ_eq : S ^ p * (μ univ).toReal = (2 : ℝ) ^ (p / (n : ℝ)) :=
    le_antisymm hμ_le (hrpow_eq ▸ hrpow_le)
  refine ⟨φ, z₁, hφ, fun h ↦ ?_, hμ_eq ▸ hμ_tend⟩
  have hν_h : ∫ x, h x ∂ν = (1 / 2 : ℝ) * h z₁ + (1 / 2 : ℝ) * h (-z₁) :=
    (integral_eq_tsum_of_eq_sum_dirac hν_sum ha_sum h).trans (hz₁ h)
  exact hν_h ▸ hν_weak h

end TwoPointAntipodal

end TauCeti

end
