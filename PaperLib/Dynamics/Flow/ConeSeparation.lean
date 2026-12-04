module

public import PaperLib.Dynamics.HighRankCone.Defs

import PaperLib.Dynamics.HighRankCone.ExponentialSeparation
import TauCeti.Dynamics.Flow.Variational

/-!
# Existence of $k$-Exponential Separations via Projective Cross-Ratio Contraction

This module proves Tereščák's $k$-exponential separation theorem on $\mathbb{R}^n$
unconditionally under standard Lean axioms for any $C^1$ flow
$\Phi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ satisfying linearized cone contraction
with respect to a $k$-solid cone $C \subseteq \mathbb{R}^n$ along a compact $\Phi$-invariant
subset $K \subseteq \mathbb{R}^n$.

The dominating $k$-bundle is constructed directly as the backward nested cone intersection
$E_x = \bigcap_{t \ge 0} D_{\Phi_{-t}(x)}\Phi_t(C)$, and the complementary $(n - k)$-bundle is
constructed as the forward non-entry locus $F_x = \{w \in \mathbb{R}^n \mid \forall t \ge 0,\;
D_x\Phi_t(w) \notin \mathrm{int}(C)\}$. Both exact $k$-dimensionality of $E_x$ and uniform
exponential domination on $F_x$ follow from a single elementary one-dimensional cross-ratio
contraction inequality along affine lines.

## Main results

- `PaperLib.Dynamics.HighRankCone.admitsKExpSeparation_of_hasLinearizedConeContraction`:
  Tereščák's $k$-exponential separation theorem on $\mathbb{R}^n$, proved under standard Lean
  axioms.

- `\label{thm:hrc-cone-sep-main}`:
  `PaperLib.Dynamics.HighRankCone.admitsKExpSeparation_of_hasLinearizedConeContraction`.

## References

- P. Poláčik and I. Tereščák, *Exponential separation and invariant bundles for maps in ordered
  Banach spaces with applications to parabolic equations*, *J. Dynam. Differential Equations* 5
  (1993), 279–303, DOI: `10.1007/BF01053163`.
- J. Mierczyński, *The principal spectrum for linear nonautonomous parabolic PDEs of second order:
  basic properties*, *J. Differential Equations* 168 (2000), 453–476,
  DOI: `10.1006/jdeq.2000.3893`.
- Z. Lian and Y. Wang, *$K$-dimensional invariant cones of random dynamical systems in
  $\mathbb{R}^n$ with applications*, *J. Differential Equations* 259 (2015), 2807–2832,
  DOI: `10.1016/j.jde.2015.04.003`.
- L. Feng, Y. Wang, and J. Wu, *Generic behavior of flows strongly monotone with respect to
  high-rank cones*, *J. Differential Equations* 275 (2021), 858–881,
  DOI: `10.1016/j.jde.2020.11.004`.
-/

public section

open Filter Function Set Topology
open TauCeti (finiteGrassmannian)
open scoped ContDiff

namespace PaperLib.Dynamics.HighRankCone

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma differentiable_flow_apply {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) : Differentiable ℝ (Φ t) :=
  (hΦ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable one_ne_zero

private lemma continuous_fderiv_flow_uncurry {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) :
    Continuous (fun p : ℝ × Euc n ↦ fderiv ℝ (Φ p.1) p.2) :=
  Continuous.fderiv_one (hΦ.comp (contDiff_fst.fst.prodMk contDiff_snd)) continuous_snd

private lemma fderiv_flow_add_apply {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t s : ℝ) (x v : Euc n) :
    fderiv ℝ (Φ (t + s)) x v = fderiv ℝ (Φ t) (Φ s x) (fderiv ℝ (Φ s) x v) := by
  rw [Flow.fderiv_add (differentiable_flow_apply hΦ t (Φ s x))
    (differentiable_flow_apply hΦ s x), ContinuousLinearMap.comp_apply]

private lemma fderiv_flow_neg_apply {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) (x v : Euc n) :
    fderiv ℝ (Φ (-t)) (Φ t x) (fderiv ℝ (Φ t) x v) = v := by
  have hc := Flow.fderiv_neg_comp (differentiable_flow_apply hΦ (-t) (Φ t x))
    (differentiable_flow_apply hΦ t x)
  exact congrArg (fun L : Euc n →L[ℝ] Euc n ↦ L v) hc

private lemma fderiv_flow_pos_neg_apply {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) (x v : Euc n) :
    fderiv ℝ (Φ t) (Φ (-t) x) (fderiv ℝ (Φ (-t)) x v) = v := by
  have h := fderiv_flow_neg_apply hΦ (-t) x v
  simpa using h

private lemma fderiv_flow_injective {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) (x : Euc n) :
    Injective (fderiv ℝ (Φ t) x) := fun u v huv ↦ by
  have h := congrArg (fderiv ℝ (Φ (-t)) (Φ t x)) huv
  simpa only [fderiv_flow_neg_apply hΦ t x] using h

private lemma fderiv_flow_ne_zero {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) (x : Euc n)
    {v : Euc n} (hv : v ≠ 0) : fderiv ℝ (Φ t) x v ≠ 0 := fun h0 ↦
  hv (fderiv_flow_injective hΦ t x (h0.trans (map_zero _).symm))

private lemma fderiv_flow_zero_apply {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (x v : Euc n) : fderiv ℝ (Φ 0) x v = v := by
  simp [Φ.map_zero]

private lemma finrank_map_fderiv_flow {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (t : ℝ) (x : Euc n)
    (W : Submodule ℝ (Euc n)) :
    Module.finrank ℝ (Submodule.map (fderiv ℝ (Φ t) x).toLinearMap W) = Module.finrank ℝ W := by
  let e : Euc n ≃ₗ[ℝ] Euc n :=
    LinearEquiv.ofLinearMap (fderiv ℝ (Φ t) x).toLinearMap
      (fderiv ℝ (Φ (-t)) (Φ t x)).toLinearMap
      (LinearMap.ext fun v ↦ by
        have h := fderiv_flow_pos_neg_apply hΦ t (Φ t x) v
        rwa [Φ.map_neg_apply_map] at h)
      (LinearMap.ext fun v ↦ fderiv_flow_neg_apply hΦ t x v)
  exact e.finrank_map_eq W

private lemma fderiv_flow_mem_cone_of_nonneg {n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    (h0 : (0 : Euc n) ∈ C)
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (x : Euc n)
    {t : ℝ} (ht : 0 ≤ t) {v : Euc n} (hv : v ∈ C) :
    fderiv ℝ (Φ t) x v ∈ C := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simpa [fderiv_flow_zero_apply] using hv
  · by_cases hv0 : v = 0
    · simpa [hv0] using h0
    · exact interior_subset (hlin.fderiv_mem_interior x htpos ⟨hv, hv0⟩)

private noncomputable def ofEuclideanSubmodule {r n : ℕ}
    (W : Submodule ℝ (Euc n)) (hW : Module.finrank ℝ W = r) :
    finiteGrassmannian ℝ r n :=
  ⟨W.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap, by
    rw [(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).finrank_map_eq, hW]⟩

private lemma toEuclidean_ofEuclideanSubmodule {r n : ℕ}
    (W : Submodule ℝ (Euc n)) (hW : Module.finrank ℝ W = r) :
    (ofEuclideanSubmodule W hW).toEuclidean = W := by
  ext x; simp [ofEuclideanSubmodule, finiteGrassmannian.mem_toEuclidean]

private lemma mem_toEuclidean_iff_starProjectionMap {r n : ℕ}
    (V : finiteGrassmannian ℝ r n) (v : Euc n) :
    v ∈ V.toEuclidean ↔ finiteGrassmannian.starProjectionMap V v = v := by
  rw [← finiteGrassmannian.range_starProjectionMap V, LinearMap.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨v, h⟩⟩
  change finiteGrassmannian.starProjectionMap V w = v at hw
  have hmul := congrArg (fun T : Euc n →L[ℝ] Euc n ↦ T w)
    (finiteGrassmannian.isIdempotentElem_starProjectionMap V)
  rw [← hw]
  simpa [ContinuousLinearMap.mul_def] using hmul

private lemma tendsto_of_tendsto_toWithGap {r n : ℕ}
    {f : ℕ → finiteGrassmannian ℝ r n}
    {Vgap : finiteGrassmannian.WithGap ℝ r n}
    (h : Tendsto (fun j ↦ finiteGrassmannian.toWithGap (f j)) atTop (𝓝 Vgap)) :
    Tendsto f atTop (𝓝 (finiteGrassmannian.ofWithGap Vgap)) := by
  have hcont := (finiteGrassmannian.withGapHomeomorph (𝕜 := ℝ) (r := r) (N := n)).continuous
  simpa [Function.comp_def, finiteGrassmannian.withGapHomeomorph_apply] using
    (hcont.tendsto Vgap).comp h

private lemma continuous_starProjectionMap {r n : ℕ} :
    Continuous (finiteGrassmannian.starProjectionMap (𝕜 := ℝ) (r := r) (N := n)) := by
  have heq : (finiteGrassmannian.starProjectionMap (𝕜 := ℝ) (r := r) (N := n)) =
      fun V ↦ V.toEuclidean.starProjection :=
    funext finiteGrassmannian.starProjectionMap_def
  rw [heq]
  exact finiteGrassmannian.continuous_starProjection_toEuclidean

private lemma tendsto_starProjectionMap_const {r n : ℕ}
    {f : ℕ → finiteGrassmannian ℝ r n} {V : finiteGrassmannian ℝ r n}
    (hV : Tendsto f atTop (𝓝 V)) {v : Euc n} (hv : v ∈ V.toEuclidean) :
    Tendsto (fun j ↦ finiteGrassmannian.starProjectionMap (f j) v) atTop (𝓝 v) := by
  have hp := (continuous_starProjectionMap.tendsto V).comp hV
  simpa [Function.comp_def, ContinuousLinearMap.apply_apply,
    (mem_toEuclidean_iff_starProjectionMap V v).mp hv] using
    ((ContinuousLinearMap.apply ℝ (Euc n) v).continuous.tendsto _).comp hp

private lemma affine_comb_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v u : E) {α β s₁ s₂ t : ℝ} (h1 : α + β = 1) (h2 : α * s₁ + β * s₂ = t) :
    α • (v + s₁ • u) + β • (v + s₂ • u) = v + t • u := by
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul,
    h1, one_smul, h2]

private lemma interval_length_le_mul_of_cross_ratio {a₀ a₁ b₀ b₁ δ : ℝ}
    (ha : a₁ < a₀) (hab : a₀ < b₀) (hb : b₀ < b₁) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcr : δ ^ 2 * ((b₁ - a₀) * (b₀ - a₁)) ≤ (a₀ - a₁) * (b₁ - b₀)) :
    b₀ - a₀ ≤ (1 - δ ^ 2) * (b₁ - a₁) := by
  have hid :
      (a₀ - a₁) * (b₁ - b₀) = (b₁ - a₀) * (b₀ - a₁) - (b₀ - a₀) * (b₁ - a₁) := by ring
  have h1 :
      (b₀ - a₀) * (b₁ - a₁) ≤ (1 - δ ^ 2) * ((b₁ - a₀) * (b₀ - a₁)) := by linarith
  have h2 : (b₁ - a₀) * (b₀ - a₁) ≤ (b₁ - a₁) * (b₁ - a₁) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h1mδ : 0 < 1 - δ ^ 2 := by nlinarith
  have h3 : (b₀ - a₀) * (b₁ - a₁) ≤ (1 - δ ^ 2) * (b₁ - a₁) * (b₁ - a₁) := by
    calc (b₀ - a₀) * (b₁ - a₁)
        ≤ (1 - δ ^ 2) * ((b₁ - a₀) * (b₀ - a₁)) := h1
      _ ≤ (1 - δ ^ 2) * ((b₁ - a₁) * (b₁ - a₁)) := mul_le_mul_of_nonneg_left h2 h1mδ.le
      _ = (1 - δ ^ 2) * (b₁ - a₁) * (b₁ - a₁) := by ring
  exact le_of_mul_le_mul_right h3 (by linarith)

private lemma cross_ratio_of_pair {a₁ a₀ b₀ b₁ d δ p q : ℝ}
    (ha : a₁ < a₀) (hab : a₀ < b₀) (hb : b₀ < b₁) (hd : 0 < d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : 0 < p) (hq : 0 < q)
    (h : δ * ((b₁ - a₀) / d * p) * (δ * ((b₀ - a₁) / d * q)) ≤
      ((a₀ - a₁) / d * q) * ((b₁ - b₀) / d * p)) :
    b₀ - a₀ ≤ (1 - δ ^ 2) * (b₁ - a₁) := by
  have hcr : δ ^ 2 * ((b₁ - a₀) * (b₀ - a₁)) ≤ (a₀ - a₁) * (b₁ - b₀) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < p * q / d ^ 2)
    have hL : δ ^ 2 * ((b₁ - a₀) * (b₀ - a₁)) * (p * q / d ^ 2) =
        δ * ((b₁ - a₀) / d * p) * (δ * ((b₀ - a₁) / d * q)) := by field_simp [hd.ne']
    have hR : (a₀ - a₁) * (b₁ - b₀) * (p * q / d ^ 2) =
        ((a₀ - a₁) / d * q) * ((b₁ - b₀) / d * p) := by field_simp [hd.ne']
    linarith
  exact interval_length_le_mul_of_cross_ratio ha hab hb hδ0 hδ1 hcr

private lemma le_pow_mul_of_step {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ m, f m ≤ c * f (m + 1)) (m : ℕ) : f 0 ≤ c ^ m * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc f 0 ≤ c ^ m * f m := ih
      _ ≤ c ^ m * (c * f (m + 1)) := mul_le_mul_of_nonneg_left (hstep m) (pow_nonneg hc m)
      _ = c ^ (m + 1) * f (m + 1) := by rw [pow_succ]; ring

private lemma exists_cone_contraction_margin {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)} {K : Set (Euc n)}
    (hC : Dynamics.IsKSolid k C) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (hK_compact : IsCompact K) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K, ∀ v ∈ C \ {0}, ∀ e : Euc n,
      fderiv ℝ (Φ 1) x v + e ∉ interior C → δ * ‖fderiv ℝ (Φ 1) x v‖ ≤ ‖e‖ := by
  have hC_cone : Dynamics.IsKCone k C := hC.isKCone
  have hS_cpt : IsCompact (C ∩ Metric.sphere (0 : Euc n) 1) :=
    (isCompact_sphere 0 1).inter_left hC_cone.isClosed
  let g : Euc n × Euc n → Euc n :=
    fun p ↦ ‖fderiv ℝ (Φ 1) p.1 p.2‖⁻¹ • fderiv ℝ (Φ 1) p.1 p.2
  have hg_cont : ContinuousOn g (K ×ˢ (C ∩ Metric.sphere 0 1)) := by
    have hL : Continuous fun p : Euc n × Euc n ↦
        fderiv ℝ (Φ 1) p.1 p.2 :=
      ((continuous_fderiv_flow_uncurry hΦ).comp
        (continuous_const.prodMk continuous_fst)).clm_apply continuous_snd
    have hinv : ContinuousOn
        (fun p : Euc n × Euc n ↦
          ‖fderiv ℝ (Φ 1) p.1 p.2‖⁻¹) (K ×ˢ (C ∩ Metric.sphere 0 1)) := by
      refine (hL.norm.continuousOn).inv₀ fun p hp ↦ ?_
      have hp2_ne : p.2 ≠ 0 := fun h0 ↦ by
        have hs := hp.2.2; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hs; exact zero_ne_one hs
      exact norm_ne_zero_iff.mpr (fderiv_flow_ne_zero hΦ 1 p.1 hp2_ne)
    exact hinv.smul hL.continuousOn
  have hJ_cpt : IsCompact (g '' (K ×ˢ (C ∩ Metric.sphere 0 1))) :=
    (hK_compact.prod hS_cpt).image_of_continuousOn hg_cont
  have hJ_sub : g '' (K ×ˢ (C ∩ Metric.sphere 0 1)) ⊆ interior C := by
    rintro _ ⟨⟨x, v⟩, ⟨_, hvC, hvS⟩, rfl⟩
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hvS; exact zero_ne_one hvS
    exact hC_cone.smul_mem_interior (hlin.fderiv_mem_interior x zero_lt_one ⟨hvC, hv_ne⟩)
      (inv_ne_zero (norm_ne_zero_iff.mpr (fderiv_flow_ne_zero hΦ 1 x hv_ne)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hJ_cpt.exists_thickening_subset_open isOpen_interior hJ_sub
  refine ⟨min δ₀ (1 / 2), ⟨lt_min hδ₀_pos (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro x hx v hv e hnot
  by_contra hlt
  push Not at hlt
  apply hnot
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  set z : Euc n := fderiv ℝ (Φ 1) x v
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fderiv_flow_ne_zero hΦ 1 x hv.2)
  set u : Euc n := ‖v‖⁻¹ • v
  have huS : u ∈ Metric.sphere (0 : Euc n) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
      inv_mul_cancel₀ hv_norm_pos.ne']
  have hgu : g (x, u) = ‖z‖⁻¹ • z := by
    change ‖fderiv ℝ (Φ 1) x (‖v‖⁻¹ • v)‖⁻¹ • fderiv ℝ (Φ 1) x (‖v‖⁻¹ • v) = ‖z‖⁻¹ • z
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le), mul_inv,
      inv_inv, smul_smul, show fderiv ℝ (Φ 1) x v = z from rfl]
    congr 1; field_simp [hv_norm_pos.ne', hz_pos.ne']
  have hmemJ : ‖z‖⁻¹ • z ∈ g '' (K ×ˢ (C ∩ Metric.sphere 0 1)) :=
    hgu ▸ ⟨(x, u), ⟨hx, hC_cone.smul_mem hv.1 ‖v‖⁻¹, huS⟩, rfl⟩
  have hdist : dist (‖z‖⁻¹ • (z + e)) (‖z‖⁻¹ • z) < δ₀ := by
    rw [dist_eq_norm, smul_add, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
    have hlt' : ‖e‖ < δ₀ * ‖z‖ :=
      hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hz_pos.le)
    calc ‖z‖⁻¹ * ‖e‖ < ‖z‖⁻¹ * (δ₀ * ‖z‖) :=
          mul_lt_mul_of_pos_left hlt' (inv_pos.mpr hz_pos)
      _ = δ₀ := by field_simp [hz_pos.ne']
  have hscal : ‖z‖ • (‖z‖⁻¹ • (z + e)) ∈ interior C :=
    hC_cone.smul_mem_interior
      (hδ₀_sub (Metric.mem_thickening_iff.mpr ⟨_, hmemJ, hdist⟩)) hz_pos.ne'
  rwa [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul] at hscal

private lemma exists_opNorm_fderiv_Icc_bound {n : ℕ} {Φ : Flow ℝ (Euc n)}
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) {K : Set (Euc n)}
    (hK_compact : IsCompact K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ K, ∀ s ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ (Φ s) y‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc.prod hK_compact).image
    (continuous_fderiv_flow_uncurry hΦ).norm).bddAbove
  exact ⟨max 1 B₀, le_max_left 1 B₀, fun y hy s hs ↦
    (hB₀ ⟨(s, y), ⟨hs, hy⟩, rfl⟩).trans (le_max_right 1 B₀)⟩

/-! ### 1. Nested Cones and the Dominating $k$-Bundle -/

private def nestedCone {n : ℕ} (Φ : Flow ℝ (Euc n))
    (C : Set (Euc n)) (x : Euc n) (t : ℝ) :
    Set (Euc n) :=
  {v | fderiv ℝ (Φ (-t)) x v ∈ C}

private def domSet {n : ℕ} (Φ : Flow ℝ (Euc n))
    (C : Set (Euc n)) (x : Euc n) :
    Set (Euc n) :=
  {v | ∀ t : ℝ, 0 ≤ t → fderiv ℝ (Φ (-t)) x v ∈ C}

private lemma nestedCone_anti {n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)} (h0 : (0 : Euc n) ∈ C)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hlin : Dynamics.HasLinearizedConeContraction C Φ)
    (x : Euc n) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    nestedCone Φ C x t₂ ⊆ nestedCone Φ C x t₁ := by
  intro v hv
  change fderiv ℝ (Φ (-t₁)) x v ∈ C
  have hsplit : -t₁ = (t₂ - t₁) + (-t₂) := by ring
  rw [hsplit, fderiv_flow_add_apply hΦ]
  exact fderiv_flow_mem_cone_of_nonneg h0 hlin _ (sub_nonneg.mpr hle) hv

private lemma domSet_subset_nestedCone {n : ℕ} {Φ : Flow ℝ (Euc n)}
    {C : Set (Euc n)} {x : Euc n} {t : ℝ} (ht : 0 ≤ t) :
    domSet Φ C x ⊆ nestedCone Φ C x t := fun _ hv ↦ hv t ht

private lemma domSet_subset_cone {n : ℕ} {Φ : Flow ℝ (Euc n)}
    {C : Set (Euc n)} {x : Euc n} :
    domSet Φ C x ⊆ C := fun v hv ↦ by
  simpa [fderiv_flow_zero_apply] using hv 0 le_rfl

private lemma domSet_subset_interior_union_zero {n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)} (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (x : Euc n) :
    domSet Φ C x ⊆ interior C ∪ {0} := by
  intro v hv
  by_cases hv0 : v = 0
  · exact Or.inr hv0
  · left
    have h1 : fderiv ℝ (Φ (-1)) x v ∈ C := hv 1 zero_le_one
    have h1_ne : fderiv ℝ (Φ (-1)) x v ≠ 0 := fderiv_flow_ne_zero hΦ (-1) x hv0
    have hint := hlin.fderiv_mem_interior (Φ (-1) x) zero_lt_one ⟨h1, h1_ne⟩
    rwa [fderiv_flow_pos_neg_apply hΦ 1 x v] at hint

private lemma fderiv_mem_domSet {n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)} (h0 : (0 : Euc n) ∈ C)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hlin : Dynamics.HasLinearizedConeContraction C Φ)
    (x : Euc n) (s : ℝ) {v : Euc n}
    (hv : v ∈ domSet Φ C x) : fderiv ℝ (Φ s) x v ∈ domSet Φ C (Φ s x) := by
  intro t ht
  rw [← fderiv_flow_add_apply hΦ (-t) s x v]
  rcases le_or_gt s t with hst | hts
  · have heq : -t + s = -(t - s) := by ring
    rw [heq]
    exact hv (t - s) (sub_nonneg.mpr hst)
  · have hpos : 0 ≤ -t + s := by linarith
    exact fderiv_flow_mem_cone_of_nonneg h0 hlin x hpos (domSet_subset_cone hv)

private lemma mem_domSet_iff_fderiv {n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)} (h0 : (0 : Euc n) ∈ C)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hlin : Dynamics.HasLinearizedConeContraction C Φ)
    (x : Euc n) (s : ℝ) (v : Euc n) :
    fderiv ℝ (Φ s) x v ∈ domSet Φ C (Φ s x) ↔ v ∈ domSet Φ C x := by
  refine ⟨fun h ↦ ?_, fderiv_mem_domSet h0 hΦ hlin x s⟩
  have hback := fderiv_mem_domSet h0 hΦ hlin (Φ s x) (-s) h
  rwa [Φ.map_neg_apply_map, fderiv_flow_neg_apply hΦ s x v] at hback

private lemma exists_kPlane_subset_domSet {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    (hC : Dynamics.IsKSolid k C) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (x : Euc n) :
    ∃ V : finiteGrassmannian ℝ k n, (V.toEuclidean : Set _) ⊆ domSet Φ C x := by
  obtain ⟨W₀, -, hW₀_fin, hW₀_int⟩ := hC.2
  have hW₀_sub : (W₀ : Set (Euc n)) ⊆ C := by
    intro v hv
    by_cases hv0 : v = 0
    · exact hv0 ▸ hC.isKCone.zero_mem
    · exact interior_subset (hW₀_int ⟨hv, hv0⟩)
  let Wseq : ℕ → finiteGrassmannian ℝ k n := fun m ↦
    ofEuclideanSubmodule
      (Submodule.map (fderiv ℝ (Φ (m : ℝ)) (Φ (-(m : ℝ)) x)).toLinearMap W₀)
      (by rw [finrank_map_fderiv_flow hΦ, hW₀_fin])
  obtain ⟨Vgap, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ (X := finiteGrassmannian.WithGap ℝ k n)).tendsto_subseq
      (fun m ↦ mem_univ (finiteGrassmannian.toWithGap (Wseq m)))
  let V : finiteGrassmannian ℝ k n := finiteGrassmannian.ofWithGap Vgap
  have hV_lim : Tendsto (fun j ↦ Wseq (φ j)) atTop (𝓝 V) := tendsto_of_tendsto_toWithGap hφ_lim
  refine ⟨V, fun v hv t ht ↦ ?_⟩
  have hmap_lim :=
    ((fderiv ℝ (Φ (-t)) x).continuous.tendsto v).comp (tendsto_starProjectionMap_const hV_lim hv)
  refine hC.isKCone.isClosed.mem_of_tendsto hmap_lim ?_
  have hφ_top : Tendsto (fun j ↦ (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  filter_upwards [hφ_top.eventually_ge_atTop t] with j hj
  have hmem_W : finiteGrassmannian.starProjectionMap (Wseq (φ j)) v ∈
      (Wseq (φ j)).toEuclidean :=
    (mem_toEuclidean_iff_starProjectionMap _ _).mpr (congrArg
      (fun T : Euc n →L[ℝ] Euc n ↦ T v)
      (finiteGrassmannian.isIdempotentElem_starProjectionMap (Wseq (φ j))))
  rw [toEuclidean_ofEuclideanSubmodule] at hmem_W
  obtain ⟨w, hwW₀, hw_eq⟩ := hmem_W
  have hsub_mem : fderiv ℝ (Φ (-(φ j : ℝ))) x
      (finiteGrassmannian.starProjectionMap (Wseq (φ j)) v) ∈ C := by
    rw [← hw_eq]
    have hback := fderiv_flow_neg_apply hΦ (φ j : ℝ) (Φ (-(φ j : ℝ)) x) w
    have hinv : Φ (φ j : ℝ) (Φ (-(φ j : ℝ)) x) = x := by
      rw [← Φ.map_add, add_neg_cancel, Φ.map_zero_apply]
    rw [hinv] at hback
    exact hback.symm ▸ hW₀_sub hwW₀
  exact nestedCone_anti hC.isKCone.zero_mem hΦ hlin x hj hsub_mem

private lemma domSet_eq_kPlane {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    {K : Set (Euc n)}
    (hC : Dynamics.IsKSolid k C) (hkn : k < n) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (hK_inv : IsInvariant Φ K)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hmargin : ∀ y ∈ K, ∀ v ∈ C \ {0}, ∀ e : Euc n,
      fderiv ℝ (Φ 1) y v + e ∉ interior C → δ * ‖fderiv ℝ (Φ 1) y v‖ ≤ ‖e‖)
    {x : Euc n} (hx : x ∈ K)
    {V : finiteGrassmannian ℝ k n} (hV : (V.toEuclidean : Set _) ⊆ domSet Φ C x) :
    domSet Φ C x = (V.toEuclidean : Set _) := by
  have hC_cone : Dynamics.IsKCone k C := hC.isKCone
  have h0_not_int : (0 : Euc n) ∉ interior C :=
    hC_cone.zero_notMem_interior_of_lt (by simpa [finrank_euclideanSpace_fin] using hkn)
  refine Subset.antisymm ?_ hV
  intro u hu
  by_contra hu_notV
  let Z : Submodule ℝ (Euc n) := V.toEuclidean ⊔ Submodule.span ℝ {u}
  have hZ_fin : Module.finrank ℝ Z = k + 1 := by
    have hdisj : Disjoint V.toEuclidean (Submodule.span ℝ {u}) := by
      rw [Submodule.disjoint_def]
      intro y hyV hyu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hyu
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        have h1 := V.toEuclidean.smul_mem a⁻¹ hyV
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
        exact hu_notV h1
    have hu_ne0 : u ≠ 0 := fun h0 ↦ hu_notV (by rw [h0]; exact V.toEuclidean.zero_mem)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V.toEuclidean (Submodule.span ℝ {u})
    rw [hdisj.eq_bot, finrank_bot, add_zero, finiteGrassmannian.finrank_toEuclidean,
      finrank_span_singleton hu_ne0] at hadd
    exact hadd
  have hZ_not_sub : ¬ (Z : Set (Euc n)) ⊆ C := fun hsub ↦ by
    have hle := hC_cone.2.2.2.2 Z inferInstance hsub
    omega
  rw [not_subset] at hZ_not_sub
  obtain ⟨y₀, hy₀Z, hy₀_notC⟩ := hZ_not_sub
  obtain ⟨v₀', hv₀'V, w₀, hw₀_span, rfl⟩ := Submodule.mem_sup.mp hy₀Z
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₀_span
  have hc_ne : c ≠ 0 := fun hc0 ↦
    hy₀_notC (by simpa [hc0] using domSet_subset_cone (hV hv₀'V))
  let v₀ : Euc n := c⁻¹ • v₀'
  have hv₀V : v₀ ∈ V.toEuclidean := V.toEuclidean.smul_mem c⁻¹ hv₀'V
  have hv₀_dom : v₀ ∈ domSet Φ C x := hV hv₀V
  have hvu_notC : v₀ + u ∉ C := fun hmem ↦ by
    have hscaled : c • (v₀ + u) ∈ C := hC_cone.smul_mem hmem c
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc_ne, one_smul] at hscaled
    exact hy₀_notC hscaled
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ hvu_notC (by simpa [hv0] using domSet_subset_cone hu)
  have hu_ne : u ≠ 0 := fun hu0 ↦ hu_notV (hu0 ▸ V.toEuclidean.zero_mem)
  let vm : ℕ → Euc n := fun m ↦ fderiv ℝ (Φ (-(m : ℝ))) x v₀
  let um : ℕ → Euc n := fun m ↦ fderiv ℝ (Φ (-(m : ℝ))) x u
  have hstep_v : ∀ m : ℕ, fderiv ℝ (Φ 1) (Φ (-((m + 1 : ℕ) : ℝ)) x) (vm (m + 1)) = vm m := by
    intro m; dsimp [vm]
    rw [← fderiv_flow_add_apply hΦ 1 (-((m + 1 : ℕ) : ℝ)) x v₀,
      show (1 : ℝ) + -((m + 1 : ℕ) : ℝ) = -(m : ℝ) by push_cast; ring]
  have hstep_u : ∀ m : ℕ, fderiv ℝ (Φ 1) (Φ (-((m + 1 : ℕ) : ℝ)) x) (um (m + 1)) = um m := by
    intro m; dsimp [um]
    rw [← fderiv_flow_add_apply hΦ 1 (-((m + 1 : ℕ) : ℝ)) x u,
      show (1 : ℝ) + -((m + 1 : ℕ) : ℝ) = -(m : ℝ) by push_cast; ring]
  have hvm_ne : ∀ m : ℕ, vm m ≠ 0 := fun m ↦ fderiv_flow_ne_zero hΦ _ x hv₀_ne
  have hum_ne : ∀ m : ℕ, um m ≠ 0 := fun m ↦ fderiv_flow_ne_zero hΦ _ x hu_ne
  have hvm_dom : ∀ m : ℕ, vm m ∈ domSet Φ C (Φ (-(m : ℝ)) x) :=
    fun m ↦ fderiv_mem_domSet hC_cone.zero_mem hΦ hlin x (-(m : ℝ)) hv₀_dom
  have hum_dom : ∀ m : ℕ, um m ∈ domSet Φ C (Φ (-(m : ℝ)) x) :=
    fun m ↦ fderiv_mem_domSet hC_cone.zero_mem hΦ hlin x (-(m : ℝ)) hu
  have hvm_int : ∀ m : ℕ, vm m ∈ interior C := fun m ↦
    (domSet_subset_interior_union_zero hΦ hlin _ (hvm_dom m)).resolve_right (hvm_ne m)
  have hum_int : ∀ m : ℕ, um m ∈ interior C := fun m ↦
    (domSet_subset_interior_union_zero hΦ hlin _ (hum_dom m)).resolve_right (hum_ne m)
  have hvm_um_notC : ∀ m : ℕ, vm m + um m ∉ C := fun m hmem ↦ by
    have hfwd := fderiv_flow_mem_cone_of_nonneg hC_cone.zero_mem hlin (Φ (-(m : ℝ)) x)
      (Nat.cast_nonneg m) hmem
    rw [map_add] at hfwd
    have h1 : fderiv ℝ (Φ (m : ℝ)) (Φ (-(m : ℝ)) x) (vm m) = v₀ :=
      fderiv_flow_pos_neg_apply hΦ (m : ℝ) x v₀
    have h2 : fderiv ℝ (Φ (m : ℝ)) (Φ (-(m : ℝ)) x) (um m) = u :=
      fderiv_flow_pos_neg_apply hΦ (m : ℝ) x u
    rw [h1, h2] at hfwd
    exact hvu_notC hfwd
  have hli : ∀ m : ℕ, ∀ s : ℝ, vm m + s • um m ≠ 0 := by
    intro m s h0
    have hfwd := congrArg (fderiv ℝ (Φ (m : ℝ)) (Φ (-(m : ℝ)) x)) h0
    rw [map_add, map_smul, map_zero, fderiv_flow_pos_neg_apply hΦ (m : ℝ) x v₀,
      fderiv_flow_pos_neg_apply hΦ (m : ℝ) x u] at hfwd
    have hs_ne : s ≠ 0 := fun hs0 ↦ hv₀_ne (by simpa [hs0] using hfwd)
    apply hu_notV
    have hu_eq : u = (-s⁻¹) • v₀ := by
      have : s • u = -v₀ := eq_neg_of_add_eq_zero_right hfwd
      calc u = s⁻¹ • (s • u) := by rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
        _ = s⁻¹ • (-v₀) := by rw [this]
        _ = (-s⁻¹) • v₀ := by rw [smul_neg, neg_smul]
    rw [hu_eq]
    exact V.toEuclidean.smul_mem _ hv₀V
  let am : ℕ → ℝ := fun m ↦ sSup {s : ℝ | s ≤ 1 ∧ vm m + s • um m ∈ C}
  let bm : ℕ → ℝ := fun m ↦ sInf {s : ℝ | 1 ≤ s ∧ vm m + s • um m ∈ C}
  have ham_prop : ∀ m : ℕ, 0 < am m ∧ am m < 1 ∧ vm m + am m • um m ∈ C ∧
      vm m + am m • um m ∉ interior C := fun m ↦ by
    let S : Set ℝ := {s : ℝ | s ≤ 1 ∧ vm m + s • um m ∈ C}
    have hcont : Continuous (fun s : ℝ ↦ vm m + s • um m) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1⟩
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (isOpen_interior.mem_nhds (by simpa using hvm_int m)))
    have hpos_mem : min (ε₁ / 2) (1 / 2) ∈ S := by
      refine ⟨(min_le_right _ _).trans (by norm_num), interior_subset (hε₁ ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (lt_min (half_pos hε₁_pos) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hε₁_pos)
    have hS_ne : S.Nonempty := ⟨_, hpos_mem⟩
    have ham_pos : 0 < am m :=
      (lt_min (half_pos hε₁_pos) (by norm_num)).trans_le (le_csSup hS_bdd hpos_mem)
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := (1 : ℝ))).preimage_mem_nhds
        (hC_cone.isClosed.isOpen_compl.mem_nhds (by simpa using hvm_um_notC m)))
    have ham_le : am m ≤ 1 - ε₂ := csSup_le hS_ne fun s hs ↦ by
      by_contra hgt; push Not at hgt
      exact hε₂ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hs.1]⟩) hs.2
    have ham_lt : am m < 1 := by linarith
    have ham_mem : am m ∈ S :=
      (isClosed_Iic.inter (hC_cone.isClosed.preimage hcont)).csSup_mem hS_ne hS_bdd
    refine ⟨ham_pos, ham_lt, ham_mem.2, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
    set s' : ℝ := min (am m + r / 2) 1
    have hs'_gt : am m < s' := lt_min (by linarith) ham_lt
    refine not_lt_of_ge (le_csSup hS_bdd ⟨min_le_right _ _, interior_subset (hr ?_)⟩) hs'_gt
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs'_gt)]
    linarith [min_le_left (am m + r / 2) 1]
  have hbm_prop : ∀ m : ℕ, 1 < bm m ∧ vm m + bm m • um m ∈ C ∧
      vm m + bm m • um m ∉ interior C := fun m ↦ by
    let T : Set ℝ := {s : ℝ | 1 ≤ s ∧ vm m + s • um m ∈ C}
    have hcont : Continuous (fun s : ℝ ↦ vm m + s • um m) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hT_bdd : BddBelow T := ⟨1, fun _ hs ↦ hs.1⟩
    have htend : Tendsto (fun s : ℝ ↦ s⁻¹ • vm m + um m) atTop (𝓝 (um m)) := by
      have h0 : Tendsto (fun s : ℝ ↦ s⁻¹ • vm m) atTop (𝓝 ((0 : ℝ) • vm m)) :=
        tendsto_inv_atTop_zero.smul_const (vm m)
      rw [zero_smul] at h0
      simpa using h0.add tendsto_const_nhds
    obtain ⟨s₀, hs₀_int, hs₀_ge⟩ :=
      ((htend.eventually (isOpen_interior.mem_nhds (hum_int m))).and
        (eventually_ge_atTop (1 : ℝ))).exists
    have hT_ne : T.Nonempty := ⟨s₀, hs₀_ge, by
      have hpos : 0 < s₀ := zero_lt_one.trans_le hs₀_ge
      have hsc := hC_cone.smul_mem_interior hs₀_int hpos.ne'
      rw [smul_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hsc
      exact interior_subset hsc⟩
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := (1 : ℝ))).preimage_mem_nhds
        (hC_cone.isClosed.isOpen_compl.mem_nhds (by simpa using hvm_um_notC m)))
    have hbm_ge : 1 + ε₂ ≤ bm m := le_csInf hT_ne fun s hs ↦ by
      by_contra hlt; push Not at hlt
      exact hε₂ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith⟩) hs.2
    have hbm_gt : 1 < bm m := by linarith
    have hbm_mem : bm m ∈ T :=
      (isClosed_Ici.inter (hC_cone.isClosed.preimage hcont)).csInf_mem hT_ne hT_bdd
    refine ⟨hbm_gt, hbm_mem.2, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
    set s' : ℝ := max (bm m - r / 2) 1
    have hs'_lt : s' < bm m := max_lt (by linarith) hbm_gt
    refine not_lt_of_ge (csInf_le hT_bdd ⟨le_max_right _ _, interior_subset (hr ?_)⟩) hs'_lt
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
    linarith [le_max_left (bm m - r / 2) 1]
  have hstep_order : ∀ m : ℕ, am (m + 1) < am m ∧ bm m < bm (m + 1) := by
    intro m
    have ha1 := ham_prop (m + 1)
    have ha0 := ham_prop m
    have hb1 := hbm_prop (m + 1)
    have hb0 := hbm_prop m
    have hp_int : vm m + am (m + 1) • um m ∈ interior C := by
      have := hlin.fderiv_mem_interior (Φ (-((m + 1 : ℕ) : ℝ)) x) zero_lt_one
        ⟨ha1.2.2.1, hli (m + 1) (am (m + 1))⟩
      rwa [map_add, map_smul, hstep_v m, hstep_u m] at this
    have hq_int : vm m + bm (m + 1) • um m ∈ interior C := by
      have := hlin.fderiv_mem_interior (Φ (-((m + 1 : ℕ) : ℝ)) x) zero_lt_one
        ⟨hb1.2.1, hli (m + 1) (bm (m + 1))⟩
      rwa [map_add, map_smul, hstep_v m, hstep_u m] at this
    have ham_lt : am (m + 1) < am m := by
      have hle : am (m + 1) ≤ am m :=
        le_csSup ⟨1, fun _ hs ↦ hs.1⟩ ⟨ha1.2.1.le, interior_subset hp_int⟩
      refine lt_of_le_of_ne hle fun heq ↦ ha0.2.2.2 (heq ▸ hp_int)
    have hbm_lt : bm m < bm (m + 1) := by
      have hle : bm m ≤ bm (m + 1) :=
        csInf_le ⟨1, fun _ hs ↦ hs.1⟩ ⟨hb1.1.le, interior_subset hq_int⟩
      refine lt_of_le_of_ne hle fun heq ↦ hb0.2.2 (heq.symm ▸ hq_int)
    exact ⟨ham_lt, hbm_lt⟩
  have hgrow : ∀ m : ℕ, bm m - am m ≤ (1 - δ ^ 2) * (bm (m + 1) - am (m + 1)) := by
    intro m
    have ha1 := ham_prop (m + 1)
    have ha0 := ham_prop m
    have hb1 := hbm_prop (m + 1)
    have hb0 := hbm_prop m
    have hord := hstep_order m
    set a₀ := am m; set a₁ := am (m + 1); set b₀ := bm m; set b₁ := bm (m + 1)
    set p := vm m + a₁ • um m; set q := vm m + b₁ • um m
    have hden_pos : 0 < b₁ - a₁ := by linarith
    have hp_eq : p = fderiv ℝ (Φ 1) (Φ (-((m + 1 : ℕ) : ℝ)) x) (vm (m + 1) + a₁ • um (m + 1)) := by
      rw [map_add, map_smul, hstep_v m, hstep_u m]
    have hq_eq : q = fderiv ℝ (Φ 1) (Φ (-((m + 1 : ℕ) : ℝ)) x) (vm (m + 1) + b₁ • um (m + 1)) := by
      rw [map_add, map_smul, hstep_v m, hstep_u m]
    have hα_pos : 0 < (b₁ - a₀) / (b₁ - a₁) := div_pos (by linarith) hden_pos
    have hβ_pos : 0 < (a₀ - a₁) / (b₁ - a₁) := div_pos (by linarith) hden_pos
    have hα'_pos : 0 < (b₁ - b₀) / (b₁ - a₁) := div_pos (by linarith) hden_pos
    have hβ'_pos : 0 < (b₀ - a₁) / (b₁ - a₁) := div_pos (by linarith) hden_pos
    have hrm_eq : ((b₁ - a₀) / (b₁ - a₁)) • p + ((a₀ - a₁) / (b₁ - a₁)) • q =
        vm m + a₀ • um m :=
      affine_comb_eq (vm m) (um m) (by field_simp [hden_pos.ne']; ring)
        (by field_simp [hden_pos.ne']; ring)
    have hrp_eq : ((b₀ - a₁) / (b₁ - a₁)) • q + ((b₁ - b₀) / (b₁ - a₁)) • p =
        vm m + b₀ • um m :=
      affine_comb_eq (vm m) (um m) (by field_simp [hden_pos.ne']; ring)
        (by field_simp [hden_pos.ne']; ring)
    have hm1 : δ * (((b₁ - a₀) / (b₁ - a₁)) * ‖p‖) ≤ ((a₀ - a₁) / (b₁ - a₁)) * ‖q‖ := by
      have hsrc : ((b₁ - a₀) / (b₁ - a₁)) • (vm (m + 1) + a₁ • um (m + 1)) ∈ C \ {0} :=
        ⟨hC_cone.smul_mem ha1.2.2.1 _, smul_ne_zero hα_pos.ne' (hli (m + 1) a₁)⟩
      have hmar := hmargin (Φ (-((m + 1 : ℕ) : ℝ)) x) (hK_inv _ hx) _ hsrc
        (((a₀ - a₁) / (b₁ - a₁)) • q) (by rw [map_smul, ← hp_eq, hrm_eq]; exact ha0.2.2.2)
      rwa [map_smul, ← hp_eq, norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le,
        Real.norm_of_nonneg hβ_pos.le] at hmar
    have hm2 : δ * (((b₀ - a₁) / (b₁ - a₁)) * ‖q‖) ≤ ((b₁ - b₀) / (b₁ - a₁)) * ‖p‖ := by
      have hsrc : ((b₀ - a₁) / (b₁ - a₁)) • (vm (m + 1) + b₁ • um (m + 1)) ∈ C \ {0} :=
        ⟨hC_cone.smul_mem hb1.2.1 _, smul_ne_zero hβ'_pos.ne' (hli (m + 1) b₁)⟩
      have hmar := hmargin (Φ (-((m + 1 : ℕ) : ℝ)) x) (hK_inv _ hx) _ hsrc
        (((b₁ - b₀) / (b₁ - a₁)) • p) (by rw [map_smul, ← hq_eq, hrp_eq]; exact hb0.2.2)
      rwa [map_smul, ← hq_eq, norm_smul, norm_smul, Real.norm_of_nonneg hβ'_pos.le,
        Real.norm_of_nonneg hα'_pos.le] at hmar
    have hδ0 : 0 < δ := hδ.1
    exact cross_ratio_of_pair hord.1 (ha0.2.1.trans hb0.1) hord.2 hden_pos hδ.1 hδ.2
      (norm_pos_iff.mpr (hli m a₁)) (norm_pos_iff.mpr (hli m b₁))
      (mul_le_mul hm1 hm2 (by positivity) (by positivity))
  have hub : ∀ m : ℕ, bm m - am m < 1 / δ ^ 2 := by
    intro m
    have ha0 := ham_prop m; have hb0 := hbm_prop m
    have h1 : δ * ‖vm m‖ ≤ am m * ‖um m‖ := by
      have hmar := hmargin (Φ (-((m + 1 : ℕ) : ℝ)) x) (hK_inv _ hx) (vm (m + 1))
        ⟨domSet_subset_cone (hvm_dom (m + 1)), hvm_ne (m + 1)⟩
        (am m • um m) (by rw [hstep_v m]; exact ha0.2.2.2)
      rwa [hstep_v m, norm_smul, Real.norm_of_nonneg ha0.1.le] at hmar
    have h2 : δ * (bm m * ‖um m‖) ≤ ‖vm m‖ := by
      have hmar := hmargin (Φ (-((m + 1 : ℕ) : ℝ)) x) (hK_inv _ hx) (bm m • um (m + 1))
        ⟨hC_cone.smul_mem (domSet_subset_cone (hum_dom (m + 1))) _,
          smul_ne_zero (by linarith [hb0.1]) (hum_ne (m + 1))⟩
        (vm m) (by rw [map_smul, hstep_u m, add_comm]; exact hb0.2.2)
      rwa [map_smul, hstep_u m, norm_smul, Real.norm_of_nonneg (by linarith [hb0.1])] at hmar
    have hδ_pos : 0 < δ := hδ.1; have ham_pos : 0 < am m := ha0.1
    have hbm_pos : 0 < bm m := zero_lt_one.trans hb0.1
    have hvm_pos : 0 < ‖vm m‖ := norm_pos_iff.mpr (hvm_ne m)
    have hum_pos : 0 < ‖um m‖ := norm_pos_iff.mpr (hum_ne m)
    have hmul : δ * ‖vm m‖ * (δ * (bm m * ‖um m‖)) ≤ (am m * ‖um m‖) * ‖vm m‖ :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hbm_le : δ ^ 2 * bm m ≤ am m :=
      le_of_mul_le_mul_right (by linarith) (mul_pos hvm_pos hum_pos)
    have hbm_lt : bm m < 1 / δ ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hδ.1)]; nlinarith [ha0.2.1]
    linarith [ha0.1]
  have hind : ∀ m : ℕ, bm 0 - am 0 ≤ (1 - δ ^ 2) ^ m * (bm m - am m) :=
    le_pow_mul_of_step (by nlinarith [hδ.1, hδ.2]) hgrow
  have h0_pos : 0 < bm 0 - am 0 := by linarith [(ham_prop 0).2.1, (hbm_prop 0).1]
  have htend0 : Tendsto (fun m : ℕ ↦ (1 - δ ^ 2) ^ m * (1 / δ ^ 2)) atTop (𝓝 0) := by
    have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by nlinarith [hδ.1, hδ.2] : 0 ≤ 1 - δ ^ 2)
      (by nlinarith [hδ.1, hδ.2] : 1 - δ ^ 2 < 1)
    simpa only [zero_mul] using hbase.mul_const (1 / δ ^ 2)
  obtain ⟨m, hm⟩ := (htend0.eventually (gt_mem_nhds h0_pos)).exists
  have hle := hind m
  have hlt_m : (1 - δ ^ 2) ^ m * (bm m - am m) ≤ (1 - δ ^ 2) ^ m * (1 / δ ^ 2) :=
    mul_le_mul_of_nonneg_left (hub m).le (pow_nonneg (by nlinarith [hδ.1, hδ.2]) m)
  linarith

/-! ### 2. Complementary $(n - k)$-Bundle and Uniform Exponential Domination -/

private def compSet {n : ℕ} (Φ : Flow ℝ (Euc n))
    (C : Set (Euc n)) (x : Euc n) :
    Set (Euc n) :=
  {w | ∀ t : ℝ, 0 ≤ t → fderiv ℝ (Φ t) x w ∉ interior C}

private lemma zero_mem_compSet {n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)}
    (h0_not_int : (0 : Euc n) ∉ interior C)
    (x : Euc n) : (0 : Euc n) ∈ compSet Φ C x := by
  intro t _
  simpa using h0_not_int

private lemma smul_mem_compSet {k n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)} (hC : Dynamics.IsKCone k C)
    (h0_not_int : (0 : Euc n) ∉ interior C)
    {x w : Euc n} (hw : w ∈ compSet Φ C x) (c : ℝ) :
    c • w ∈ compSet Φ C x := by
  intro t ht hint
  by_cases hc : c = 0
  · rw [hc, zero_smul, map_zero] at hint
    exact h0_not_int hint
  · rw [map_smul] at hint
    have hinv := hC.smul_mem_interior hint (inv_ne_zero hc)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
    exact hw t ht hinv

private lemma compSet_inter_cone_eq_zero {n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)} (h0C : (0 : Euc n) ∈ C)
    (h0_not_int : (0 : Euc n) ∉ interior C)
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (x : Euc n) :
    compSet Φ C x ∩ C = {0} := by
  ext w
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hwF, hwC⟩ ↦ ?_, fun hw0 ↦ hw0 ▸ ⟨zero_mem_compSet h0_not_int x, h0C⟩⟩
  by_contra hw_ne
  exact hwF 1 zero_le_one (hlin.fderiv_mem_interior x zero_lt_one ⟨hwC, hw_ne⟩)

private lemma fderiv_mem_compSet {n : ℕ} {C : Set (Euc n)}
    {Φ : Flow ℝ (Euc n)} (hΦ : ContDiff ℝ 1 (uncurry Φ))
    {x w : Euc n} (hw : w ∈ compSet Φ C x) {s : ℝ} (hs : 0 ≤ s) :
    fderiv ℝ (Φ s) x w ∈ compSet Φ C (Φ s x) := by
  intro t ht
  rw [← fderiv_flow_add_apply hΦ t s x w]
  exact hw (t + s) (add_nonneg ht hs)

private lemma exists_compSet_cone_margin {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    {K : Set (Euc n)}
    (hC : Dynamics.IsKCone k C) (hkn : k < n) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (hK_compact : IsCompact K) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, ∀ w ∈ compSet Φ C x, ∀ v : Euc n,
      w + v ∈ C → η * ‖w‖ ≤ ‖v‖ := by
  have h0_not_int : (0 : Euc n) ∉ interior C :=
    hC.zero_notMem_interior_of_lt (by simpa [finrank_euclideanSpace_fin] using hkn)
  by_contra hnone
  push Not at hnone
  have hseq : ∀ j : ℕ, ∃ x ∈ K, ∃ w ∈ compSet Φ C x, ∃ v : Euc n,
      w + v ∈ C ∧ ‖v‖ < (1 / ((j : ℝ) + 1)) * ‖w‖ := fun j ↦
    hnone (1 / ((j : ℝ) + 1)) (by positivity)
  choose xseq hxseq wseq hwseq vseq hvseq_mem hvseq_lt using hseq
  have hw_pos : ∀ j : ℕ, 0 < ‖wseq j‖ := fun j ↦ by
    have hlt := hvseq_lt j
    have hvn : 0 ≤ ‖vseq j‖ := norm_nonneg _
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    nlinarith
  let w' : ℕ → Euc n := fun j ↦ ‖wseq j‖⁻¹ • wseq j
  let v' : ℕ → Euc n := fun j ↦ ‖wseq j‖⁻¹ • vseq j
  have hw'_norm : ∀ j : ℕ, ‖w' j‖ = 1 := fun j ↦ by
    dsimp [w']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw_pos j).le),
      inv_mul_cancel₀ (hw_pos j).ne']
  have hw'_comp : ∀ j : ℕ, w' j ∈ compSet Φ C (xseq j) :=
    fun j ↦ smul_mem_compSet hC h0_not_int (hwseq j) _
  have hv'_norm_lt : ∀ j : ℕ, ‖v' j‖ < 1 / ((j : ℝ) + 1) := fun j ↦ by
    dsimp [v']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw_pos j).le)]
    calc ‖wseq j‖⁻¹ * ‖vseq j‖ < ‖wseq j‖⁻¹ * ((1 / ((j : ℝ) + 1)) * ‖wseq j‖) :=
          mul_lt_mul_of_pos_left (hvseq_lt j) (inv_pos.mpr (hw_pos j))
      _ = 1 / ((j : ℝ) + 1) := by field_simp [(hw_pos j).ne']
  have hsum_mem : ∀ j : ℕ, w' j + v' j ∈ C := fun j ↦ by
    dsimp [w', v']
    rw [← smul_add]
    exact hC.smul_mem (hvseq_mem j) _
  let pairSeq : ℕ → Euc n × Euc n :=
    fun j ↦ (xseq j, w' j)
  obtain ⟨⟨x₀, w₀⟩, ⟨hx₀, hw₀S⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hK_compact.prod (isCompact_sphere (0 : Euc n) 1)).tendsto_subseq
      (x := pairSeq) (fun j ↦ ⟨hxseq j, by rw [mem_sphere_zero_iff_norm]; exact hw'_norm j⟩)
  have hx_lim : Tendsto (fun j ↦ xseq (φ j)) atTop (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hw_lim : Tendsto (fun j ↦ w' (φ j)) atTop (𝓝 w₀) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hv'_lim : Tendsto (fun j ↦ v' (φ j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j ↦ (hv'_norm_lt (φ j)).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hw₀_memC : w₀ ∈ C := by
    have hsum_lim : Tendsto (fun j ↦ w' (φ j) + v' (φ j)) atTop (𝓝 w₀) := by
      simpa using hw_lim.add hv'_lim
    exact hC.isClosed.mem_of_tendsto hsum_lim (Eventually.of_forall fun j ↦ hsum_mem (φ j))
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hw₀S; exact zero_ne_one hw₀S
  have h1_int : fderiv ℝ (Φ 1) x₀ w₀ ∈ interior C :=
    hlin.fderiv_mem_interior x₀ zero_lt_one ⟨hw₀_memC, hw₀_ne⟩
  have hf_lim : Tendsto (fun j ↦ fderiv ℝ (Φ 1) (xseq (φ j)) (w' (φ j))) atTop
      (𝓝 (fderiv ℝ (Φ 1) x₀ w₀)) := by
    have hL : Continuous fun p : Euc n × Euc n ↦
        fderiv ℝ (Φ 1) p.1 p.2 :=
      ((continuous_fderiv_flow_uncurry hΦ).comp
        (continuous_const.prodMk continuous_fst)).clm_apply continuous_snd
    exact (hL.tendsto (x₀, w₀)).comp hφ_lim
  obtain ⟨j, hj⟩ := (hf_lim.eventually (isOpen_interior.mem_nhds h1_int)).exists
  exact hw'_comp (φ j) 1 zero_le_one hj

private lemma exp_domination_nat {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    {K : Set (Euc n)}
    (hC : Dynamics.IsKSolid k C) (hkn : k < n) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (hK_inv : IsInvariant Φ K)
    {δ η : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hη_pos : 0 < η)
    (hmargin : ∀ y ∈ K, ∀ v ∈ C \ {0}, ∀ e : Euc n,
      fderiv ℝ (Φ 1) y v + e ∉ interior C → δ * ‖fderiv ℝ (Φ 1) y v‖ ≤ ‖e‖)
    (hη_margin : ∀ y ∈ K, ∀ w ∈ compSet Φ C y, ∀ v : Euc n,
      w + v ∈ C → η * ‖w‖ ≤ ‖v‖)
    {x : Euc n} (hx : x ∈ K)
    {w : Euc n} (hw : w ∈ compSet Φ C x) (hwn : ‖w‖ = 1)
    {v : Euc n} (hv : v ∈ domSet Φ C x) (hvn : ‖v‖ = 1) (m : ℕ) :
    ‖fderiv ℝ (Φ (m : ℝ)) x w‖ ≤ (δ * η)⁻¹ * (1 - δ ^ 2) ^ m * ‖fderiv ℝ (Φ (m : ℝ)) x v‖ := by
  have hC_cone : Dynamics.IsKCone k C := hC.isKCone
  have h0_not_int : (0 : Euc n) ∉ interior C :=
    hC_cone.zero_notMem_interior_of_lt (by simpa [finrank_euclideanSpace_fin] using hkn)
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hwn; exact zero_ne_one hwn
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hvn; exact zero_ne_one hvn
  let vm : ℕ → Euc n := fun j ↦ fderiv ℝ (Φ (j : ℝ)) x v
  let wm : ℕ → Euc n := fun j ↦ fderiv ℝ (Φ (j : ℝ)) x w
  have hstep_v : ∀ j : ℕ, fderiv ℝ (Φ 1) (Φ (j : ℝ) x) (vm j) = vm (j + 1) := fun j ↦ by
    dsimp [vm]
    rw [← fderiv_flow_add_apply hΦ 1 (j : ℝ) x v,
      show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  have hstep_w : ∀ j : ℕ, fderiv ℝ (Φ 1) (Φ (j : ℝ) x) (wm j) = wm (j + 1) := fun j ↦ by
    dsimp [wm]
    rw [← fderiv_flow_add_apply hΦ 1 (j : ℝ) x w,
      show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  have hvm_ne : ∀ j : ℕ, vm j ≠ 0 := fun j ↦ fderiv_flow_ne_zero hΦ (j : ℝ) x hv_ne
  have hwm_ne : ∀ j : ℕ, wm j ≠ 0 := fun j ↦ fderiv_flow_ne_zero hΦ (j : ℝ) x hw_ne
  have hvm_dom : ∀ j : ℕ, vm j ∈ domSet Φ C (Φ (j : ℝ) x) :=
    fun j ↦ fderiv_mem_domSet hC_cone.zero_mem hΦ hlin x (j : ℝ) hv
  have hwm_comp : ∀ j : ℕ, wm j ∈ compSet Φ C (Φ (j : ℝ) x) :=
    fun j ↦ fderiv_mem_compSet hΦ hw (Nat.cast_nonneg j)
  have hvm_int : ∀ j : ℕ, vm j ∈ interior C := fun j ↦
    (domSet_subset_interior_union_zero hΦ hlin _ (hvm_dom j)).resolve_right (hvm_ne j)
  have hwm_notC : ∀ j : ℕ, wm j ∉ C := fun j hCmem ↦
    hwm_ne j (mem_singleton_iff.mp
      ((compSet_inter_cone_eq_zero hC_cone.zero_mem h0_not_int hlin _).subset ⟨hwm_comp j, hCmem⟩))
  have hli : ∀ j : ℕ, ∀ s : ℝ, vm j + s • wm j ≠ 0 := fun j s h0 ↦ by
    have hs_ne : s ≠ 0 := fun hs0 ↦ hvm_ne j (by simpa [hs0] using h0)
    have hweq : wm j = (-s⁻¹) • vm j := by
      have : s • wm j = -vm j := eq_neg_of_add_eq_zero_right h0
      calc wm j = s⁻¹ • (s • wm j) := by rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
        _ = s⁻¹ • (-vm j) := by rw [this]
        _ = (-s⁻¹) • vm j := by rw [smul_neg, neg_smul]
    exact hwm_notC j (hweq ▸ hC_cone.smul_mem (domSet_subset_cone (hvm_dom j)) _)
  have hexit : ∀ (j : ℕ) (z : Euc n), z ∉ C →
      let r := sInf {s : ℝ | 0 ≤ s ∧ vm j + s • z ∉ interior C}
      0 < r ∧ vm j + r • z ∈ C ∧ vm j + r • z ∉ interior C ∧
      ∀ s : ℝ, 0 ≤ s → s < r → vm j + s • z ∈ interior C := by
    intro j z hz_notC
    let T : Set ℝ := {s : ℝ | 0 ≤ s ∧ vm j + s • z ∉ interior C}
    let r : ℝ := sInf T
    have hcont : Continuous (fun s : ℝ ↦ vm j + s • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hT_bdd : BddBelow T := ⟨0, fun _ hs ↦ hs.1⟩
    have htend : Tendsto (fun s : ℝ ↦ s⁻¹ • vm j + z) atTop (𝓝 z) := by
      have h0 : Tendsto (fun s : ℝ ↦ s⁻¹ • vm j) atTop (𝓝 ((0 : ℝ) • vm j)) :=
        tendsto_inv_atTop_zero.smul_const (vm j)
      rw [zero_smul] at h0
      simpa using h0.add tendsto_const_nhds
    obtain ⟨s₀, hs₀_notC, hs₀_gt⟩ :=
      ((htend.eventually (hC_cone.isClosed.isOpen_compl.mem_nhds hz_notC)).and
        (eventually_gt_atTop (0 : ℝ))).exists
    have hT_ne : T.Nonempty := ⟨s₀, hs₀_gt.le, fun hint ↦ hs₀_notC (by
      have hsc := hC_cone.smul_mem_interior hint (inv_ne_zero hs₀_gt.ne')
      rw [smul_add, smul_smul, inv_mul_cancel₀ hs₀_gt.ne', one_smul] at hsc
      exact interior_subset hsc)⟩
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp
      ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (isOpen_interior.mem_nhds (by simpa using hvm_int j)))
    have hr_ge : ε ≤ r := le_csInf hT_ne fun s hs ↦ by
      by_contra hlt; push Not at hlt
      exact hs.2 (hε (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1], hlt⟩))
    have hr_pos : 0 < r := hε_pos.trans_le hr_ge
    have hr_mem : r ∈ T :=
      (isClosed_Ici.inter (isOpen_interior.isClosed_compl.preimage hcont)).csInf_mem hT_ne hT_bdd
    have hopen : ∀ s : ℝ, 0 ≤ s → s < r → vm j + s • z ∈ interior C := fun s hs0 hlt ↦ by
      by_contra hnot; exact not_lt_of_ge (csInf_le hT_bdd ⟨hs0, hnot⟩) hlt
    have hr_C : vm j + r • z ∈ C := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmin : Tendsto (fun k : ℕ ↦ min r ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [min_eq_right hr_pos.le] using (tendsto_const_nhds (x := r)).min h0
      have hstep : Tendsto (fun k : ℕ ↦ r - min r ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 r) := by
        simpa using tendsto_const_nhds.sub hmin
      refine hC_cone.isClosed.mem_of_tendsto ((hcont.tendsto r).comp hstep)
        (Eventually.of_forall fun k ↦ ?_)
      have hm_pos : 0 < min r ((1 : ℝ) / ((k : ℝ) + 1)) := lt_min hr_pos (by positivity)
      have hm_le : min r ((1 : ℝ) / ((k : ℝ) + 1)) ≤ r := min_le_left _ _
      exact interior_subset (hopen _ (by linarith) (by linarith))
    exact ⟨hr_pos, hr_C, hr_mem.2, hopen⟩
  let cm : ℕ → ℝ := fun j ↦ -sInf {s : ℝ | 0 ≤ s ∧ vm j + s • (-wm j) ∉ interior C}
  let dm : ℕ → ℝ := fun j ↦ sInf {s : ℝ | 0 ≤ s ∧ vm j + s • wm j ∉ interior C}
  have hcm_prop : ∀ j : ℕ, cm j < 0 ∧ vm j + cm j • wm j ∈ C ∧
      vm j + cm j • wm j ∉ interior C ∧
      ∀ s : ℝ, cm j < s → s ≤ 0 → vm j + s • wm j ∈ interior C := fun j ↦ by
    have hneg_notC : -wm j ∉ C := fun hmem ↦ hwm_notC j (by simpa using hC_cone.neg_mem hmem)
    obtain ⟨hr_pos, hr_C, hr_ni, hopen⟩ := hexit j (-wm j) hneg_notC
    have hsm : cm j • wm j =
        sInf {s : ℝ | 0 ≤ s ∧ vm j + s • (-wm j) ∉ interior C} • (-wm j) := by
      dsimp [cm]; rw [neg_smul, smul_neg]
    refine ⟨neg_lt_zero.mpr hr_pos, by rwa [hsm], by rwa [hsm], fun s hgt hs0 ↦ ?_⟩
    have h1 := hopen (-s) (neg_nonneg.mpr hs0) (by dsimp [cm] at hgt; linarith)
    simpa [smul_neg, neg_smul] using h1
  have hdm_prop : ∀ j : ℕ, 0 < dm j ∧ vm j + dm j • wm j ∈ C ∧
      vm j + dm j • wm j ∉ interior C ∧
      ∀ s : ℝ, 0 ≤ s → s < dm j → vm j + s • wm j ∈ interior C :=
    fun j ↦ hexit j (wm j) (hwm_notC j)
  have hstep_order : ∀ j : ℕ, cm (j + 1) < cm j ∧ dm j < dm (j + 1) := by
    intro j
    have hc0 := hcm_prop j; have hc1 := hcm_prop (j + 1)
    have hd0 := hdm_prop j; have hd1 := hdm_prop (j + 1)
    have hp_int : ∀ s : ℝ, cm j ≤ s → s ≤ 0 → vm (j + 1) + s • wm (j + 1) ∈ interior C := by
      intro s hcs hs0
      have hsC : vm j + s • wm j ∈ C := by
        rcases eq_or_lt_of_le hcs with rfl | hlt
        · exact hc0.2.1
        · exact interior_subset (hc0.2.2.2 s hlt hs0)
      have := hlin.fderiv_mem_interior (Φ (j : ℝ) x) zero_lt_one ⟨hsC, hli j s⟩
      rwa [map_add, map_smul, hstep_v j, hstep_w j] at this
    have hq_int : ∀ s : ℝ, 0 ≤ s → s ≤ dm j → vm (j + 1) + s • wm (j + 1) ∈ interior C := by
      intro s hs0 hsd
      have hsC : vm j + s • wm j ∈ C := by
        rcases eq_or_lt_of_le hsd with rfl | hlt
        · exact hd0.2.1
        · exact interior_subset (hd0.2.2.2 s hs0 hlt)
      have := hlin.fderiv_mem_interior (Φ (j : ℝ) x) zero_lt_one ⟨hsC, hli j s⟩
      rwa [map_add, map_smul, hstep_v j, hstep_w j] at this
    refine ⟨?_, ?_⟩
    · by_contra hge; push Not at hge; exact hc1.2.2.1 (hp_int (cm (j + 1)) hge hc1.1.le)
    · by_contra hle; push Not at hle; exact hd1.2.2.1 (hq_int (dm (j + 1)) hd1.1.le hle)
  have hgrow : ∀ j : ℕ, dm j - cm j ≤ (1 - δ ^ 2) * (dm (j + 1) - cm (j + 1)) := by
    intro j
    have hc0 := hcm_prop j; have hc1 := hcm_prop (j + 1)
    have hd0 := hdm_prop j; have hd1 := hdm_prop (j + 1)
    have hord := hstep_order j
    set c₀ := cm j; set c₁ := cm (j + 1); set d₀ := dm j; set d₁ := dm (j + 1)
    set p := vm (j + 1) + c₀ • wm (j + 1); set q := vm (j + 1) + d₀ • wm (j + 1)
    have hden_pos : 0 < d₀ - c₀ := by linarith [hc0.1, hd0.1]
    have hp_eq : p = fderiv ℝ (Φ 1) (Φ (j : ℝ) x) (vm j + c₀ • wm j) := by
      rw [map_add, map_smul, hstep_v j, hstep_w j]
    have hq_eq : q = fderiv ℝ (Φ 1) (Φ (j : ℝ) x) (vm j + d₀ • wm j) := by
      rw [map_add, map_smul, hstep_v j, hstep_w j]
    have hα_pos : 0 < (d₀ - c₁) / (d₀ - c₀) := div_pos (by linarith [hc0.1, hd0.1, hord.1]) hden_pos
    have hβ_pos : 0 < (c₀ - c₁) / (d₀ - c₀) := div_pos (by linarith [hord.1]) hden_pos
    have hα'_pos : 0 < (d₁ - d₀) / (d₀ - c₀) := div_pos (by linarith [hord.2]) hden_pos
    have hβ'_pos : 0 < (d₁ - c₀) / (d₀ - c₀) :=
      div_pos (by linarith [hc0.1, hd0.1, hord.2]) hden_pos
    have hrm_eq : ((d₀ - c₁) / (d₀ - c₀)) • p + (-((c₀ - c₁) / (d₀ - c₀))) • q =
        vm (j + 1) + c₁ • wm (j + 1) :=
      affine_comb_eq (vm (j + 1)) (wm (j + 1)) (by field_simp [hden_pos.ne']; ring)
        (by field_simp [hden_pos.ne']; ring)
    have hrp_eq : ((d₁ - c₀) / (d₀ - c₀)) • q + (-((d₁ - d₀) / (d₀ - c₀))) • p =
        vm (j + 1) + d₁ • wm (j + 1) :=
      affine_comb_eq (vm (j + 1)) (wm (j + 1)) (by field_simp [hden_pos.ne']; ring)
        (by field_simp [hden_pos.ne']; ring)
    have hm1 : δ * (((d₀ - c₁) / (d₀ - c₀)) * ‖p‖) ≤ ((c₀ - c₁) / (d₀ - c₀)) * ‖q‖ := by
      have hmar := hmargin (Φ (j : ℝ) x) (hK_inv _ hx)
        (((d₀ - c₁) / (d₀ - c₀)) • (vm j + c₀ • wm j))
        ⟨hC_cone.smul_mem hc0.2.1 _, smul_ne_zero hα_pos.ne' (hli j c₀)⟩
        ((-((c₀ - c₁) / (d₀ - c₀))) • q) (by rw [map_smul, ← hp_eq, hrm_eq]; exact hc1.2.2.1)
      rwa [map_smul, ← hp_eq, norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le, norm_neg,
        Real.norm_of_nonneg hβ_pos.le] at hmar
    have hm2 : δ * (((d₁ - c₀) / (d₀ - c₀)) * ‖q‖) ≤ ((d₁ - d₀) / (d₀ - c₀)) * ‖p‖ := by
      have hmar := hmargin (Φ (j : ℝ) x) (hK_inv _ hx)
        (((d₁ - c₀) / (d₀ - c₀)) • (vm j + d₀ • wm j))
        ⟨hC_cone.smul_mem hd0.2.1 _, smul_ne_zero hβ'_pos.ne' (hli j d₀)⟩
        ((-((d₁ - d₀) / (d₀ - c₀))) • p) (by rw [map_smul, ← hq_eq, hrp_eq]; exact hd1.2.2.1)
      rwa [map_smul, ← hq_eq, norm_smul, norm_smul, Real.norm_of_nonneg hβ'_pos.le, norm_neg,
        Real.norm_of_nonneg hα'_pos.le] at hmar
    have hδ0 : 0 < δ := hδ.1
    have hprod := mul_le_mul hm2 hm1 (by positivity) (by positivity)
    exact cross_ratio_of_pair hord.1 (hc0.1.trans hd0.1) hord.2 hden_pos hδ.1 hδ.2
      (norm_pos_iff.mpr (hli (j + 1) d₀)) (norm_pos_iff.mpr (hli (j + 1) c₀)) (by linarith)
  have hind : ∀ j : ℕ, dm 0 - cm 0 ≤ (1 - δ ^ 2) ^ j * (dm j - cm j) :=
    le_pow_mul_of_step (by nlinarith [hδ.1, hδ.2]) hgrow
  have hlb0 : 2 * δ ≤ dm 0 - cm 0 := by
    have hv_prev : fderiv ℝ (Φ (-1)) x v ∈ C \ {0} :=
      ⟨hv 1 zero_le_one, fderiv_flow_ne_zero hΦ (-1) x hv_ne⟩
    have hv0_v : vm 0 = v := by dsimp [vm]; rw [Nat.cast_zero, fderiv_flow_zero_apply]
    have hw0_w : wm 0 = w := by dsimp [wm]; rw [Nat.cast_zero, fderiv_flow_zero_apply]
    have hv0_eq : vm 0 = fderiv ℝ (Φ 1) (Φ (-1) x) (fderiv ℝ (Φ (-1)) x v) := by
      rw [hv0_v, fderiv_flow_pos_neg_apply hΦ 1 x v]
    have hd_lb : δ ≤ dm 0 := by
      have hmar := hmargin (Φ (-1) x) (hK_inv _ hx) _ hv_prev (dm 0 • wm 0) (by
        rw [← hv0_eq]; exact (hdm_prop 0).2.2.1)
      rwa [← hv0_eq, hv0_v, hw0_w, norm_smul, Real.norm_of_nonneg (hdm_prop 0).1.le,
        hvn, hwn, mul_one, mul_one] at hmar
    have hc_lb : δ ≤ -cm 0 := by
      have hmar := hmargin (Φ (-1) x) (hK_inv _ hx) _ hv_prev (cm 0 • wm 0) (by
        rw [← hv0_eq]; exact (hcm_prop 0).2.2.1)
      rwa [← hv0_eq, hv0_v, hw0_w, norm_smul, Real.norm_eq_abs, abs_of_neg (hcm_prop 0).1,
        hvn, hwn, mul_one, mul_one] at hmar
    linarith
  have hubm : η * (dm m - cm m) * ‖wm m‖ ≤ 2 * ‖vm m‖ := by
    have hd_ub : η * (dm m * ‖wm m‖) ≤ ‖vm m‖ := by
      have hmar := hη_margin (Φ (m : ℝ) x) (hK_inv _ hx) (dm m • wm m)
        (smul_mem_compSet hC_cone h0_not_int (hwm_comp m) _) (vm m) (by
          rw [add_comm]; exact (hdm_prop m).2.1)
      rwa [norm_smul, Real.norm_of_nonneg (hdm_prop m).1.le] at hmar
    have hc_ub : η * ((-cm m) * ‖wm m‖) ≤ ‖vm m‖ := by
      have hmar := hη_margin (Φ (m : ℝ) x) (hK_inv _ hx) ((-cm m) • wm m)
        (smul_mem_compSet hC_cone h0_not_int (hwm_comp m) _) (-vm m) (by
          have hneg : -(vm m + cm m • wm m) ∈ C := hC_cone.neg_mem (hcm_prop m).2.1
          simpa [neg_add, neg_smul, add_comm] using hneg)
      rwa [norm_smul, Real.norm_of_nonneg (neg_pos.mpr (hcm_prop m).1).le, norm_neg] at hmar
    linarith
  have h1mδ : 0 < 1 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
  have hcomb : 2 * δ * η * ‖wm m‖ ≤ 2 * (1 - δ ^ 2) ^ m * ‖vm m‖ := by
    calc 2 * δ * η * ‖wm m‖
        ≤ (dm 0 - cm 0) * η * ‖wm m‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlb0 hη_pos.le) (norm_nonneg _)
      _ ≤ (1 - δ ^ 2) ^ m * (dm m - cm m) * η * ‖wm m‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hind m) hη_pos.le) (norm_nonneg _)
      _ = (1 - δ ^ 2) ^ m * (η * (dm m - cm m) * ‖wm m‖) := by ring
      _ ≤ (1 - δ ^ 2) ^ m * (2 * ‖vm m‖) :=
          mul_le_mul_of_nonneg_left hubm (pow_nonneg h1mδ.le m)
      _ = 2 * (1 - δ ^ 2) ^ m * ‖vm m‖ := by ring
  have hδη_pos : 0 < δ * η := mul_pos hδ.1 hη_pos
  have hstep1 : δ * η * ‖wm m‖ ≤ (1 - δ ^ 2) ^ m * ‖vm m‖ := by linarith
  calc ‖wm m‖ = (δ * η)⁻¹ * (δ * η * ‖wm m‖) := (inv_mul_cancel_left₀ hδη_pos.ne' _).symm
    _ ≤ (δ * η)⁻¹ * ((1 - δ ^ 2) ^ m * ‖vm m‖) :=
        mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hδη_pos.le)
    _ = (δ * η)⁻¹ * (1 - δ ^ 2) ^ m * ‖vm m‖ := by ring

private lemma continuous_bundle_of_closed_limit {r n : ℕ}
    {K : Set (Euc n)}
    (B : K → finiteGrassmannian ℝ r n)
    (P : Euc n → Set (Euc n))
    (hB_eq : ∀ x : K, ∀ v, v ∈ (B x).toEuclidean ↔ v ∈ P x.1)
    (hlim_sub : ∀ (xseq : ℕ → K) (x₀ : K) (V : finiteGrassmannian ℝ r n),
      Tendsto xseq atTop (𝓝 x₀) → Tendsto (fun j ↦ B (xseq j)) atTop (𝓝 V) →
      (V.toEuclidean : Set _) ⊆ P x₀.1) :
    Continuous B := by
  rw [← (finiteGrassmannian.withGapHomeomorph (𝕜 := ℝ) (r := r)
    (N := n)).symm.comp_continuous_iff]
  refine continuous_iff_seqContinuous.mpr fun xseq x₀ hx_lim ↦ ?_
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨Vgap, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ (X := finiteGrassmannian.WithGap ℝ r n)).tendsto_subseq
      (fun j ↦ mem_univ (finiteGrassmannian.toWithGap (B (xseq (ns j)))))
  refine ⟨φ, ?_⟩
  let V : finiteGrassmannian ℝ r n := finiteGrassmannian.ofWithGap Vgap
  have hV_lim : Tendsto (fun j ↦ B (xseq (ns (φ j)))) atTop (𝓝 V) :=
    tendsto_of_tendsto_toWithGap hφ_lim
  have hV_sub := hlim_sub (fun j ↦ xseq (ns (φ j))) x₀ V
    ((hx_lim.comp hns).comp hφ_mono.tendsto_atTop) hV_lim
  have hV_eq : V = B x₀ := by
    apply finiteGrassmannian.toEuclidean_injective
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ (hB_eq x₀ v).mpr (hV_sub hv)) (by simp)
  have hVgap_eq : Vgap = finiteGrassmannian.toWithGap (B x₀) := by
    simpa [V] using congrArg finiteGrassmannian.toWithGap hV_eq
  simpa [hVgap_eq, Function.comp_def,
    finiteGrassmannian.withGapHomeomorph_symm_apply] using hφ_lim

private lemma starProjectionMap_mem_toEuclidean {r n : ℕ}
    (V : finiteGrassmannian ℝ r n) (v : Euc n) :
    finiteGrassmannian.starProjectionMap V v ∈ V.toEuclidean :=
  (mem_toEuclidean_iff_starProjectionMap V _).mpr (congrArg
    (fun T : Euc n →L[ℝ] Euc n ↦ T v)
    (finiteGrassmannian.isIdempotentElem_starProjectionMap V))

private lemma exists_uniform_nestedCone_proj_lt {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    {K : Set (Euc n)}
    (hC_cone : Dynamics.IsKCone k C) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (hK_compact : IsCompact K)
    (domB : K → finiteGrassmannian ℝ k n)
    (hdomB_eq : ∀ x : K, ∀ v, v ∈ (domB x).toEuclidean ↔ v ∈ domSet Φ C x.1)
    (hdomB_cont : Continuous domB) :
    ∃ N : ℕ, ∀ y : K, ∀ v ∈ nestedCone Φ C y.1 (N : ℝ), ‖v‖ = 1 →
      ‖v - finiteGrassmannian.starProjectionMap (domB y) v‖ < 1 / 2 := by
  by_contra hnone
  push Not at hnone
  choose yseq vseq hvseq_mem hvseq_norm hvseq_ge using hnone
  let pairSeq : ℕ → Euc n × Euc n :=
    fun m ↦ ((yseq m).1, vseq m)
  obtain ⟨⟨y₀, v₀⟩, ⟨hy₀, -⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hK_compact.prod (isCompact_sphere (0 : Euc n) 1)).tendsto_subseq
      (x := pairSeq) (fun m ↦ ⟨(yseq m).2, by rw [mem_sphere_zero_iff_norm]; exact hvseq_norm m⟩)
  let y₀K : K := ⟨y₀, hy₀⟩
  have hy_lim : Tendsto (fun j ↦ yseq (φ j)) atTop (𝓝 y₀K) :=
    tendsto_subtype_rng.mpr (continuous_fst.continuousAt.tendsto.comp hφ_lim)
  have hv_lim : Tendsto (fun j ↦ vseq (φ j)) atTop (𝓝 v₀) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hv₀_dom : v₀ ∈ domSet Φ C y₀ := by
    intro t ht
    have hL_cont : Continuous fun p : Euc n × Euc n ↦
        fderiv ℝ (Φ (-t)) p.1 p.2 :=
      ((continuous_fderiv_flow_uncurry hΦ).comp
        (continuous_const.prodMk continuous_fst)).clm_apply continuous_snd
    refine hC_cone.isClosed.mem_of_tendsto ((hL_cont.tendsto (y₀, v₀)).comp hφ_lim) ?_
    have hφ_top : Tendsto (fun j ↦ (φ j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    filter_upwards [hφ_top.eventually_ge_atTop t] with j hj
    exact nestedCone_anti hC_cone.zero_mem hΦ hlin (yseq (φ j)).1 hj (hvseq_mem (φ j))
  have hv₀_proj : finiteGrassmannian.starProjectionMap (domB y₀K) v₀ = v₀ :=
    (mem_toEuclidean_iff_starProjectionMap (domB y₀K) v₀).mp ((hdomB_eq y₀K v₀).mpr hv₀_dom)
  have hdiff_lim : Tendsto
      (fun j ↦ ‖vseq (φ j) - finiteGrassmannian.starProjectionMap (domB (yseq (φ j)))
        (vseq (φ j))‖) atTop (𝓝 0) := by
    have hp_lim : Tendsto
        (fun j ↦ finiteGrassmannian.starProjectionMap (domB (yseq (φ j))) (vseq (φ j)))
        atTop (𝓝 v₀) := by
      have hcont_ev : Continuous fun p :
          (Euc n →L[ℝ] Euc n) × Euc n ↦
          p.1 p.2 := continuous_fst.clm_apply continuous_snd
      have hop_lim := ((continuous_starProjectionMap.comp hdomB_cont).tendsto y₀K).comp hy_lim
      simpa [Function.comp_def, hv₀_proj] using
        (hcont_ev.tendsto (finiteGrassmannian.starProjectionMap (domB y₀K), v₀)).comp
          (hop_lim.prodMk_nhds hv_lim)
    simpa [sub_self, norm_zero] using (hv_lim.sub hp_lim).norm
  obtain ⟨j, hj⟩ := (hdiff_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  linarith [hvseq_ge (φ j)]

private lemma exists_compPlane_subset_compSet {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    {K : Set (Euc n)}
    (hC_cone : Dynamics.IsKCone k C) (h0_not_int : (0 : Euc n) ∉ interior C)
    (hΦ : ContDiff ℝ 1 (uncurry Φ)) (hlin : Dynamics.HasLinearizedConeContraction C Φ)
    (hK_inv : IsInvariant Φ K) (domB : K → finiteGrassmannian ℝ k n)
    {N : ℕ} (hN : ∀ y : K, ∀ v ∈ nestedCone Φ C y.1 (N : ℝ), ‖v‖ = 1 →
      ‖v - finiteGrassmannian.starProjectionMap (domB y) v‖ < 1 / 2)
    (x : K) :
    ∃ H : finiteGrassmannian ℝ (n - k) n,
      (H.toEuclidean : Set _) ⊆ compSet Φ C x.1 := by
  let Fseq : ℕ → finiteGrassmannian ℝ (n - k) n := fun m ↦
    ofEuclideanSubmodule
      (Submodule.map (fderiv ℝ (Φ (-(m : ℝ))) (Φ (m : ℝ) x.1)).toLinearMap
        (domB ⟨Φ (m : ℝ) x.1, hK_inv _ x.2⟩).toEuclideanᗮ)
      (by
        rw [finrank_map_fderiv_flow hΦ,
          finiteGrassmannian.finrank_orthogonal_toEuclidean])
  obtain ⟨Hgap, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ (X := finiteGrassmannian.WithGap ℝ (n - k) n)).tendsto_subseq
      (fun m ↦ mem_univ (finiteGrassmannian.toWithGap (Fseq m)))
  let H : finiteGrassmannian ℝ (n - k) n := finiteGrassmannian.ofWithGap Hgap
  have hH_lim : Tendsto (fun j ↦ Fseq (φ j)) atTop (𝓝 H) := tendsto_of_tendsto_toWithGap hφ_lim
  refine ⟨H, fun w hw t₀ ht₀ hint ↦ ?_⟩
  have ht₀_lim : Tendsto
      (fun j ↦ fderiv ℝ (Φ t₀) x.1 (finiteGrassmannian.starProjectionMap (Fseq (φ j)) w))
      atTop (𝓝 (fderiv ℝ (Φ t₀) x.1 w)) :=
    ((fderiv ℝ (Φ t₀) x.1).continuous.tendsto w).comp (tendsto_starProjectionMap_const hH_lim hw)
  have hφ_top : Tendsto (fun j ↦ (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  obtain ⟨j, hj_int, hj_ge⟩ :=
    ((ht₀_lim.eventually (isOpen_interior.mem_nhds hint)).and
      (hφ_top.eventually_ge_atTop (t₀ + (N : ℝ)))).exists
  set wj := finiteGrassmannian.starProjectionMap (Fseq (φ j)) w
  have hwj_mem : wj ∈ (Fseq (φ j)).toEuclidean := starProjectionMap_mem_toEuclidean (Fseq (φ j)) w
  rw [toEuclidean_ofEuclideanSubmodule] at hwj_mem
  obtain ⟨uj, huj_orth, huj_eq⟩ := hwj_mem
  have hwj_ne : wj ≠ 0 := fun h0 ↦ h0_not_int (by rwa [h0, map_zero] at hj_int)
  have huj_eq' : uj = fderiv ℝ (Φ (φ j : ℝ)) x.1 wj := by
    rw [← huj_eq]
    change uj = fderiv ℝ (Φ (φ j : ℝ)) x.1 (fderiv ℝ (Φ (-(φ j : ℝ))) (Φ (φ j : ℝ) x.1) uj)
    have hback := fderiv_flow_pos_neg_apply hΦ (φ j : ℝ) (Φ (φ j : ℝ) x.1) uj
    rw [Φ.map_neg_apply_map] at hback
    exact hback.symm
  have huj_ne : uj ≠ 0 := huj_eq'.symm ▸ fderiv_flow_ne_zero hΦ (φ j : ℝ) x.1 hwj_ne
  have huj_pos : 0 < ‖uj‖ := norm_pos_iff.mpr huj_ne
  set yj : K := ⟨Φ (φ j : ℝ) x.1, hK_inv _ x.2⟩
  have huj_nest : ‖uj‖⁻¹ • uj ∈ nestedCone Φ C yj.1 (N : ℝ) := by
    change fderiv ℝ (Φ (-(N : ℝ))) yj.1 (‖uj‖⁻¹ • uj) ∈ C
    rw [map_smul]
    refine hC_cone.smul_mem ?_ _
    rw [huj_eq', ← fderiv_flow_add_apply hΦ (-(N : ℝ)) (φ j : ℝ) x.1 wj]
    have hsplit : -(N : ℝ) + (φ j : ℝ) = ((φ j : ℝ) - (N : ℝ) - t₀) + t₀ := by ring
    rw [hsplit, fderiv_flow_add_apply hΦ]
    exact fderiv_flow_mem_cone_of_nonneg hC_cone.zero_mem hlin _ (by linarith)
      (interior_subset hj_int)
  have huj_unit : ‖‖uj‖⁻¹ • uj‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr huj_pos.le), inv_mul_cancel₀ huj_pos.ne']
  have huj_proj0 : finiteGrassmannian.starProjectionMap (domB yj) (‖uj‖⁻¹ • uj) = 0 := by
    have h0 : finiteGrassmannian.starProjectionMap (domB yj) uj = 0 :=
      LinearMap.mem_ker.mp (by rw [finiteGrassmannian.ker_starProjectionMap]; exact huj_orth)
    rw [map_smul, h0, smul_zero]
  have hlt := hN yj (‖uj‖⁻¹ • uj) huj_nest huj_unit
  rw [huj_proj0, sub_zero, huj_unit] at hlt
  linarith

private lemma compSet_eq_compPlane {k n : ℕ}
    {C : Set (Euc n)} {Φ : Flow ℝ (Euc n)}
    {K : Set (Euc n)}
    (hC : Dynamics.IsKSolid k C) (hkn : k < n) (hΦ : ContDiff ℝ 1 (uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ) (hK_inv : IsInvariant Φ K)
    {δ η : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hη_pos : 0 < η)
    (hmargin : ∀ y ∈ K, ∀ v ∈ C \ {0}, ∀ e : Euc n,
      fderiv ℝ (Φ 1) y v + e ∉ interior C → δ * ‖fderiv ℝ (Φ 1) y v‖ ≤ ‖e‖)
    (hη_margin : ∀ y ∈ K, ∀ w ∈ compSet Φ C y, ∀ v : Euc n,
      w + v ∈ C → η * ‖w‖ ≤ ‖v‖)
    {x : K} {V : finiteGrassmannian ℝ k n}
    (hV_eq : ∀ v, v ∈ V.toEuclidean ↔ v ∈ domSet Φ C x.1)
    {H : finiteGrassmannian ℝ (n - k) n}
    (hH_sub : (H.toEuclidean : Set _) ⊆ compSet Φ C x.1) :
    (H.toEuclidean : Set _) = compSet Φ C x.1 ∧ IsCompl V.toEuclidean H.toEuclidean := by
  have hC_cone : Dynamics.IsKCone k C := hC.isKCone
  have h0_not_int : (0 : Euc n) ∉ interior C :=
    hC_cone.zero_notMem_interior_of_lt (by simpa [finrank_euclideanSpace_fin] using hkn)
  have hcompl : IsCompl V.toEuclidean H.toEuclidean := by
    have hdisj : Disjoint V.toEuclidean H.toEuclidean := by
      rw [Submodule.disjoint_def]
      intro v hvE hvH
      exact mem_singleton_iff.mp
        ((compSet_inter_cone_eq_zero hC_cone.zero_mem h0_not_int hlin x.1).subset
          ⟨hH_sub hvH, domSet_subset_cone ((hV_eq v).mp hvE)⟩)
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq V.toEuclidean H.toEuclidean
    rw [hdisj.eq_bot, finrank_bot, add_zero, finiteGrassmannian.finrank_toEuclidean,
      finiteGrassmannian.finrank_toEuclidean] at hadd
    rw [finrank_euclideanSpace_fin]
    omega
  refine ⟨Subset.antisymm hH_sub ?_, hcompl⟩
  intro z hz
  obtain ⟨e, heE, h, hhH, rfl⟩ := Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ trivial :
    z ∈ V.toEuclidean ⊔ H.toEuclidean)
  by_cases he0 : e = 0
  · simpa [he0] using hhH
  · exfalso
    by_cases hh0 : h = 0
    · have hint : e ∈ interior C :=
        (domSet_subset_interior_union_zero hΦ hlin x.1 ((hV_eq e).mp heE)).resolve_right he0
      have hz0 := hz 0 le_rfl
      rw [hh0, add_zero, fderiv_flow_zero_apply] at hz0
      exact hz0 hint
    · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
      have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have he_unit_dom : ‖e‖⁻¹ • e ∈ domSet Φ C x.1 :=
        (hV_eq _).mp (V.toEuclidean.smul_mem _ heE)
      have hh_unit_comp : ‖h‖⁻¹ • h ∈ compSet Φ C x.1 :=
        smul_mem_compSet hC_cone h0_not_int (hH_sub hhH) _
      have he_unit : ‖‖e‖⁻¹ • e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le), inv_mul_cancel₀ he_pos.ne']
      have hh_unit : ‖‖h‖⁻¹ • h‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), inv_mul_cancel₀ hh_pos.ne']
      have hdom_all : ∀ m : ℕ, ‖fderiv ℝ (Φ (m : ℝ)) x.1 h‖ ≤
          ((δ * η)⁻¹ * (‖h‖ / ‖e‖)) * (1 - δ ^ 2) ^ m * ‖fderiv ℝ (Φ (m : ℝ)) x.1 e‖ := by
        intro m
        have hstep := exp_domination_nat hC hkn hΦ hlin hK_inv hδ hη_pos hmargin hη_margin x.2
          hh_unit_comp hh_unit he_unit_dom he_unit m
        rw [map_smul, map_smul, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le),
          Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le)] at hstep
        have hmul := mul_le_mul_of_nonneg_left hstep hh_pos.le
        have hL : ‖h‖ * (‖h‖⁻¹ * ‖fderiv ℝ (Φ (m : ℝ)) x.1 h‖) =
            ‖fderiv ℝ (Φ (m : ℝ)) x.1 h‖ := by field_simp [hh_pos.ne']
        have hR : ‖h‖ * ((δ * η)⁻¹ * (1 - δ ^ 2) ^ m *
            (‖e‖⁻¹ * ‖fderiv ℝ (Φ (m : ℝ)) x.1 e‖)) =
            ((δ * η)⁻¹ * (‖h‖ / ‖e‖)) * (1 - δ ^ 2) ^ m * ‖fderiv ℝ (Φ (m : ℝ)) x.1 e‖ := by
          field_simp [he_pos.ne']
        linarith
      have htend0 : Tendsto
          (fun m : ℕ ↦ ((δ * η)⁻¹ * (‖h‖ / ‖e‖)) * (1 - δ ^ 2) ^ m) atTop (𝓝 0) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
          (by nlinarith [hδ.1, hδ.2] : 0 ≤ 1 - δ ^ 2)
          (by nlinarith [hδ.1, hδ.2] : 1 - δ ^ 2 < 1)
        simpa using hpow.const_mul ((δ * η)⁻¹ * (‖h‖ / ‖e‖))
      obtain ⟨m, hm_lt, hm_ge⟩ :=
        ((htend0.eventually (gt_mem_nhds hδ.1)).and (eventually_ge_atTop 1)).exists
      have hm1_eq : (m : ℝ) = 1 + ((m - 1 : ℕ) : ℝ) := by
        have hm_eq : m = (m - 1 : ℕ) + 1 := (Nat.sub_add_cancel hm_ge).symm
        conv_lhs => rw [hm_eq]
        push_cast; ring
      have he_prev : fderiv ℝ (Φ ((m - 1 : ℕ) : ℝ)) x.1 e ∈ C \ {0} :=
        ⟨domSet_subset_cone (fderiv_mem_domSet hC_cone.zero_mem hΦ hlin x.1 _
          ((hV_eq e).mp heE)), fderiv_flow_ne_zero hΦ _ x.1 he0⟩
      have he_step : fderiv ℝ (Φ 1) (Φ ((m - 1 : ℕ) : ℝ) x.1)
          (fderiv ℝ (Φ ((m - 1 : ℕ) : ℝ)) x.1 e) = fderiv ℝ (Φ (m : ℝ)) x.1 e := by
        rw [← fderiv_flow_add_apply hΦ, ← hm1_eq]
      have hmar := hmargin (Φ ((m - 1 : ℕ) : ℝ) x.1) (hK_inv _ x.2) _ he_prev
        (fderiv ℝ (Φ (m : ℝ)) x.1 h) (by
          rw [he_step, ← map_add]; exact hz (m : ℝ) (Nat.cast_nonneg m))
      rw [he_step] at hmar
      have hem_pos : 0 < ‖fderiv ℝ (Φ (m : ℝ)) x.1 e‖ :=
        norm_pos_iff.mpr (fderiv_flow_ne_zero hΦ (m : ℝ) x.1 he0)
      have hlt_strict : ‖fderiv ℝ (Φ (m : ℝ)) x.1 h‖ < δ * ‖fderiv ℝ (Φ (m : ℝ)) x.1 e‖ :=
        (hdom_all m).trans_lt (mul_lt_mul_of_pos_right hm_lt hem_pos)
      linarith

end Helpers

/-! ### 3. Main Theorem: Tereščák's $k$-Exponential Separation Theorem -/

/-- **Tereščák's $k$-Exponential Separation Theorem** (proved unconditionally under standard Lean
axioms; Poláčik and Tereščák, *J. Dynam. Differential Equations* 5 (1993), 279–303,
DOI: `10.1007/BF01053163`; Mierczyński, *J. Differential Equations* 168 (2000), 453–476,
DOI: `10.1006/jdeq.2000.3893`; Lian and Wang, *J. Differential Equations* 259 (2015), 2807–2832,
DOI: `10.1016/j.jde.2015.04.003`; Feng, Wang, and Wu, *J. Differential Equations* 275 (2021),
858–881, Lemma 3.3, DOI: `10.1016/j.jde.2020.11.004`): if $C \subseteq \mathbb{R}^n$ is a
$k$-solid cone, $\Phi : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ is a $C^1$ flow
satisfying linearized cone contraction $D_x \Phi_t(C \setminus \{0\}) \subseteq \mathrm{int}(C)$
for all $x \in \mathbb{R}^n$ and $t > 0$, and $K \subseteq \mathbb{R}^n$ is a compact
$\Phi$-invariant subset, then the skew-product flow $(\Phi_t, D\Phi_t)$ admits a $k$-exponential
separation along $K$ associated with $C$. -/
theorem admitsKExpSeparation_of_hasLinearizedConeContraction {k n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {Φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Dynamics.IsKSolid k C) (hΦ : ContDiff ℝ 1 (Function.uncurry Φ))
    (hlin : Dynamics.HasLinearizedConeContraction C Φ)
    (hK_compact : IsCompact K) (hK_inv : IsInvariant Φ K) :
    Dynamics.AdmitsKExpSeparation k n Φ K C := by
  have hC_cone : Dynamics.IsKCone k C := hC.isKCone
  have hk1 : 1 ≤ k := hC_cone.1
  have hkn_le : k ≤ n := by
    have h := hC_cone.le_finrank
    rwa [finrank_euclideanSpace_fin] at h
  -- Case 1: K is empty
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨{ domBundle := fun x ↦ False.elim x.2
             compBundle := fun x ↦ False.elim x.2
             rank_pos := hk1
             rank_le := hkn_le
             continuous_domBundle := continuous_of_discreteTopology
             continuous_compBundle := continuous_of_discreteTopology
             isCompl := fun x ↦ False.elim x.2
             map_domBundle := fun x ↦ False.elim x.2
             map_compBundle_le := fun x ↦ False.elim x.2
             exists_exp_domination := ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
               fun x ↦ False.elim x.2⟩ }, fun x ↦ False.elim x.2⟩
  -- Case 2: k = n (full-space cone)
  rcases eq_or_lt_of_le hkn_le with rfl | hkn
  · have hC_univ : C = Set.univ := by
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
      exact ((Dynamics.isKCone_finrank_iff (E := EuclideanSpace ℝ (Fin k))
        (C := C)).mp (by rwa [hfin])).2
    rw [hC_univ]
    exact Dynamics.admitsKExpSeparation_univ hk1 hΦ K
  -- Case 3: K nonempty and 1 ≤ k < n
  have h0_not_int : (0 : EuclideanSpace ℝ (Fin n)) ∉ interior C :=
    hC_cone.zero_notMem_interior_of_lt (by simpa [finrank_euclideanSpace_fin] using hkn)
  obtain ⟨δ, hδ, hmargin⟩ := exists_cone_contraction_margin hC hΦ hlin hK_compact
  obtain ⟨η, hη_pos, hη_margin⟩ := exists_compSet_cone_margin hC_cone hkn hΦ hlin hK_compact
  obtain ⟨B, hB1, hB⟩ := exists_opNorm_fderiv_Icc_bound hΦ hK_compact
  -- Build domBundle
  have hex_dom : ∀ x : K, ∃ V : finiteGrassmannian ℝ k n,
      ∀ v, v ∈ V.toEuclidean ↔ v ∈ domSet Φ C x.1 := fun x ↦ by
    obtain ⟨V, hV⟩ := exists_kPlane_subset_domSet hC hΦ hlin x.1
    exact ⟨V, fun v ↦ Set.ext_iff.mp
      (domSet_eq_kPlane hC hkn hΦ hlin hK_inv hδ hmargin x.2 hV).symm v⟩
  let domB : K → finiteGrassmannian ℝ k n := fun x ↦ (hex_dom x).choose
  have hdomB_eq : ∀ x : K, ∀ v, v ∈ (domB x).toEuclidean ↔ v ∈ domSet Φ C x.1 :=
    fun x ↦ (hex_dom x).choose_spec
  have hdomB_cont : Continuous domB :=
    continuous_bundle_of_closed_limit domB (domSet Φ C) hdomB_eq fun xseq x₀ V hx_lim hV_lim ↦ by
      intro v hv t ht
      have hx_sub : Tendsto (fun j ↦ (xseq j).1) atTop (𝓝 x₀.1) :=
        (continuous_subtype_val.tendsto x₀).comp hx_lim
      have hL_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          fderiv ℝ (Φ (-t)) p.1 p.2 :=
        ((continuous_fderiv_flow_uncurry hΦ).comp
          (continuous_const.prodMk continuous_fst)).clm_apply continuous_snd
      refine hC_cone.isClosed.mem_of_tendsto
        ((hL_cont.tendsto (x₀.1, v)).comp
          (hx_sub.prodMk_nhds (tendsto_starProjectionMap_const hV_lim hv)))
        (Eventually.of_forall fun j ↦ ?_)
      exact ((hdomB_eq (xseq j) _).mp (starProjectionMap_mem_toEuclidean _ v)) t ht
  obtain ⟨N, hN⟩ :=
    exists_uniform_nestedCone_proj_lt hC_cone hΦ hlin hK_compact domB hdomB_eq hdomB_cont
  -- Build compBundle
  have hex_comp : ∀ x : K, ∃ H : finiteGrassmannian ℝ (n - k) n,
      (∀ w, w ∈ H.toEuclidean ↔ w ∈ compSet Φ C x.1) ∧
        IsCompl (domB x).toEuclidean H.toEuclidean := fun x ↦ by
    obtain ⟨H, hH_sub⟩ :=
      exists_compPlane_subset_compSet hC_cone h0_not_int hΦ hlin hK_inv domB hN x
    obtain ⟨hH_eq, hcompl⟩ := compSet_eq_compPlane hC hkn hΦ hlin hK_inv hδ hη_pos hmargin
      hη_margin (hdomB_eq x) hH_sub
    exact ⟨H, fun w ↦ Set.ext_iff.mp hH_eq w, hcompl⟩
  let compB : K → finiteGrassmannian ℝ (n - k) n := fun x ↦ (hex_comp x).choose
  have hcompB_eq : ∀ x : K, ∀ w, w ∈ (compB x).toEuclidean ↔ w ∈ compSet Φ C x.1 :=
    fun x ↦ (hex_comp x).choose_spec.1
  have hcompB_compl : ∀ x : K, IsCompl (domB x).toEuclidean (compB x).toEuclidean :=
    fun x ↦ (hex_comp x).choose_spec.2
  have hcompB_cont : Continuous compB :=
    continuous_bundle_of_closed_limit compB (compSet Φ C) hcompB_eq
      fun xseq x₀ H hx_lim hH_lim ↦ by
        intro w hw t ht
        have hx_sub : Tendsto (fun j ↦ (xseq j).1) atTop (𝓝 x₀.1) :=
          (continuous_subtype_val.tendsto x₀).comp hx_lim
        have hL_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            fderiv ℝ (Φ t) p.1 p.2 :=
          ((continuous_fderiv_flow_uncurry hΦ).comp
            (continuous_const.prodMk continuous_fst)).clm_apply continuous_snd
        refine isOpen_interior.isClosed_compl.mem_of_tendsto
          ((hL_cont.tendsto (x₀.1, w)).comp
            (hx_sub.prodMk_nhds (tendsto_starProjectionMap_const hH_lim hw)))
          (Eventually.of_forall fun j ↦ ?_)
        exact ((hcompB_eq (xseq j) _).mp (starProjectionMap_mem_toEuclidean _ w)) t ht
  -- Real-time exponential domination
  set γ : ℝ := 1 - δ ^ 2
  have hγ_mem : γ ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith [hδ.1, hδ.2], by nlinarith [hδ.1, hδ.2]⟩
  set M : ℝ := B ^ 2 * (δ * η)⁻¹ * γ⁻¹
  have hM_pos : 0 < M := by
    have hBpos : 0 < B := zero_lt_one.trans_le hB1
    have hδη : 0 < δ * η := mul_pos hδ.1 hη_pos
    have hγpos : 0 < γ := hγ_mem.1
    positivity
  let S : Dynamics.KExpSeparation k n Φ K :=
    { domBundle := domB
      compBundle := compB
      rank_pos := hk1
      rank_le := hkn.le
      continuous_domBundle := hdomB_cont
      continuous_compBundle := hcompB_cont
      isCompl := hcompB_compl
      map_domBundle := fun x t _ hx' ↦ by
        ext y
        simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
        refine ⟨?_, ?_⟩
        · rintro ⟨v, hv, rfl⟩
          exact (hdomB_eq ⟨Φ t x.1, hx'⟩ _).mpr
            (fderiv_mem_domSet hC_cone.zero_mem hΦ hlin x.1 t ((hdomB_eq x v).mp hv))
        · intro hy
          refine ⟨fderiv ℝ (Φ (-t)) (Φ t x.1) y, ?_, ?_⟩
          · have hback := fderiv_mem_domSet hC_cone.zero_mem hΦ hlin (Φ t x.1) (-t)
              ((hdomB_eq ⟨Φ t x.1, hx'⟩ y).mp hy)
            rw [Φ.map_neg_apply_map] at hback
            exact (hdomB_eq x _).mpr hback
          · have hback := fderiv_flow_pos_neg_apply hΦ t (Φ t x.1) y
            rwa [Φ.map_neg_apply_map] at hback
      map_compBundle_le := fun x t ht hx' ↦ by
        rintro _ ⟨w, hw, rfl⟩
        exact (hcompB_eq ⟨Φ t x.1, hx'⟩ _).mpr
          (fderiv_mem_compSet hΦ ((hcompB_eq x w).mp hw) ht.le)
      exists_exp_domination := ⟨M, hM_pos, γ, hγ_mem, fun x w hw hwn v hv hvn t ht ↦ by
        set m : ℕ := ⌊t⌋₊
        set r : ℝ := t - (m : ℝ)
        have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le ht)
        have hr1 : r ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)).le
        have htm : t = r + (m : ℝ) := by dsimp [r]; ring
        have hmt : (m : ℝ) = (-r) + t := by dsimp [r]; ring
        have hw_step : ‖fderiv ℝ (Φ t) x.1 w‖ ≤ B * ‖fderiv ℝ (Φ (m : ℝ)) x.1 w‖ := by
          rw [htm, fderiv_flow_add_apply hΦ]
          exact ((fderiv ℝ (Φ r) (Φ (m : ℝ) x.1)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB _ (hK_inv _ x.2) r ⟨by linarith, hr1⟩)
              (norm_nonneg _))
        have hv_step : ‖fderiv ℝ (Φ (m : ℝ)) x.1 v‖ ≤ B * ‖fderiv ℝ (Φ t) x.1 v‖ := by
          rw [hmt, fderiv_flow_add_apply hΦ]
          exact ((fderiv ℝ (Φ (-r)) (Φ t x.1)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB _ (hK_inv _ x.2) (-r) ⟨by linarith, by linarith⟩)
              (norm_nonneg _))
        have hnat := exp_domination_nat hC hkn hΦ hlin hK_inv hδ hη_pos hmargin hη_margin x.2
          ((hcompB_eq x w).mp hw) hwn ((hdomB_eq x v).mp hv) hvn m
        have hpow_le : γ ^ m ≤ γ⁻¹ * γ ^ t := by
          rw [← Real.rpow_natCast γ m, htm, Real.rpow_add hγ_mem.1]
          have hgr_ge : γ ≤ γ ^ r := by
            simpa using Real.rpow_le_rpow_of_exponent_ge hγ_mem.1 hγ_mem.2.le hr1
          have h1 : γ * γ ^ (m : ℝ) ≤ γ ^ r * γ ^ (m : ℝ) :=
            mul_le_mul_of_nonneg_right hgr_ge (Real.rpow_nonneg hγ_mem.1.le (m : ℝ))
          calc γ ^ (m : ℝ) = γ⁻¹ * (γ * γ ^ (m : ℝ)) := by field_simp [hγ_mem.1.ne']
            _ ≤ γ⁻¹ * (γ ^ r * γ ^ (m : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ_mem.1.le)
        have hBpos : 0 < B := zero_lt_one.trans_le hB1
        have hδη_pos : 0 < δ * η := mul_pos hδ.1 hη_pos
        have hγ0 : 0 ≤ γ := hγ_mem.1.le
        calc ‖fderiv ℝ (Φ t) x.1 w‖
            ≤ B * ‖fderiv ℝ (Φ (m : ℝ)) x.1 w‖ := hw_step
          _ ≤ B * ((δ * η)⁻¹ * γ ^ m * ‖fderiv ℝ (Φ (m : ℝ)) x.1 v‖) :=
              mul_le_mul_of_nonneg_left hnat hBpos.le
          _ ≤ B * ((δ * η)⁻¹ * (γ⁻¹ * γ ^ t) * (B * ‖fderiv ℝ (Φ t) x.1 v‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ hBpos.le
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hδη_pos.le))
                hv_step (norm_nonneg _) (by positivity)
          _ = M * γ ^ t * ‖fderiv ℝ (Φ t) x.1 v‖ := by dsimp [M]; ring⟩ }
  refine ⟨S, fun x ↦ ⟨?_, ?_⟩⟩
  · intro v hv
    exact domSet_subset_interior_union_zero hΦ hlin x.1 ((hdomB_eq x v).mp hv)
  · ext v
    have hcomp_eq : compSet Φ C x.1 ∩ C = {0} :=
      compSet_inter_cone_eq_zero hC_cone.zero_mem h0_not_int hlin x.1
    change v ∈ (compB x).toEuclidean ∧ v ∈ C ↔ v = 0
    rw [hcompB_eq x v]
    exact Set.ext_iff.mp hcomp_eq v

end PaperLib.Dynamics.HighRankCone
