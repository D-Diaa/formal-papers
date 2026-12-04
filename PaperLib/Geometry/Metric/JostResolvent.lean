module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Geometry.Metric.FirmlyNonexpansive
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Convex

import PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue

/-!
# Jost's Resolvent on Complete $\mathrm{CAT}(0)$ Metric Spaces

This module develops Jost's convex Moreau--Yosida resolvent
$J_{\gamma f}(x) = \mathrm{argmin}_{y \in X} \bigl(f(y) + \frac{1}{2\gamma} d(x, y)^2\bigr)$
for proper, geodesically convex, lower semicontinuous functionals
$f : X \to (-\infty, +\infty]$ on complete $\mathrm{CAT}(0)$ metric spaces (following Jost,
Ariza-Ruiz--Leu\c{s}tean--L\'opez-Acedo, and Leu\c{s}tean--Nicolae--Sipo\c{s}):

- **Definition and totalized-value guards** (`Metric.jostResolvent`, `Metric.jostResolvent_def`,
  `Metric.jostResolvent_of_nonpos`, `Metric.jostResolvent_of_empty`,
  `Metric.jostResolvent_mem_of_nonempty`, `Metric.jostResolvent_eq_of_eq_singleton`) on
  arbitrary pseudo-extended metric spaces.
- **Coercivity, existence, uniqueness, and discrete variational inequality** on complete
  $\mathrm{CAT}(0)$ metric spaces: sublevel geodesic convexity, boundedness below on closed balls
  via the nested intersection theorem, global Lipschitz affine minorization, finiteness of the
  Moreau--Yosida envelope, unique attainment of the resolvent, and the discrete variational
  inequality (`Metric.existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace`,
  `Metric.jostResolvent_variational_ineq`).
- **Fixed points, geodesic resolvent identity, and joint contractive geometry**: identification of
  fixed points (and common fixed points across positive step families) with global minimizers of
  $f$, the geodesic resolvent identity `Metric.jostResolvent_geodesic_eq`, joint $(P_2)$, joint
  $W$-hyperbolic firm nonexpansiveness, $1$-Lipschitzness, condition `(C1)`, and agreement with
  `TauCeti.proximalMap` on real Hilbert spaces.
- **Positive and sharpness witnesses**: the quadratic energy $y \mapsto \|y\|^2 / 2$ on any
  nontrivial real Hilbert space, together with sharp counterexamples on $\mathbb{R}$ showing that
  both lower semicontinuity (for existence) and geodesic convexity (for uniqueness) are essential.

## Main declarations

- `Metric.jostResolvent`, `Metric.jostResolvent_def`, `Metric.jostResolvent_of_nonpos`,
  `Metric.jostResolvent_of_empty`, `Metric.jostResolvent_mem_of_nonempty`,
  `Metric.jostResolvent_eq_of_eq_singleton`, `Metric.jostResolvent_apply_ne_bot`
- `Metric.convexAlongGeodesics_of_geodesicallyConvex`,
  `Metric.isGeodesicallyConvex_sublevel_of_geodesicallyConvex`,
  `Metric.exists_lower_bound_closedBall_of_isProper_geodesicallyConvex`,
  `Metric.exists_affine_lower_bound_of_isProper_geodesicallyConvex`,
  `Metric.moreauYosida_ne_bot_of_isCATZeroSpace`,
  `Metric.moreauYosida_ne_top_of_isCATZeroSpace`
- `Metric.existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace`,
  `Metric.jostResolvent_mem_moreauYosidaResolvent`,
  `Metric.moreauYosidaResolvent_eq_singleton_jostResolvent`,
  `Metric.eq_jostResolvent_iff_mem_moreauYosidaResolvent`,
  `Metric.jostResolvent_apply_ne_top`, `Metric.jostResolvent_variational_ineq`,
  `Metric.jostResolvent_eq_proximalMap`
- `Metric.isFixedPt_jostResolvent_iff_isMinOn`, `Metric.fixedPoints_jostResolvent`,
  `Metric.iInter_fixedPoints_jostResolvent`, `Metric.jostResolvent_geodesic_eq`,
  `Metric.isJointlyP2_jostResolvent`, `Metric.isP2_jostResolvent`,
  `Metric.lipschitzWith_one_jostResolvent`, `Metric.isJointlyFirmlyNonexpansive_jostResolvent`,
  `Metric.isFirmlyNonexpansive_jostResolvent`, `Metric.isConditionC1_jostResolvent`
- `Metric.geodesicallyConvex_half_norm_sq`, `Metric.jostResolvent_half_norm_sq`,
  `Metric.exists_jostResolvent_half_norm_sq_witness`,
  `Metric.exists_empty_moreauYosidaResolvent_of_not_lsc`,
  `Metric.exists_nonunique_moreauYosidaResolvent_of_not_convex`
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

/-! ### 1. Definition and Totalized-Value Guards -/

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- Jost's resolvent $J_{\gamma f}(x)$ of an extended-real functional $f : X \to (-\infty, +\infty]$
with real step parameter $\gamma$ on a pseudo-extended metric space, choosing an element of
`TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x` when $0 < \gamma$ and the resolvent set is
nonempty, and returning the fallback point `x` otherwise. -/
def jostResolvent (f : X → EReal) (γ : ℝ) (x : X) : X := by
  classical
  exact if h : 0 < γ ∧ (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty then
    h.2.some else x

/-- Definitional `dite` formula for `Metric.jostResolvent`. -/
theorem jostResolvent_def (f : X → EReal) (γ : ℝ) (x : X) :
    jostResolvent f γ x =
      @dite X (0 < γ ∧ (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty)
        (Classical.propDecidable _) (fun h ↦ h.2.some) (fun _ ↦ x) := by
  dsimp only [jostResolvent]; split_ifs <;> rfl

/-- Totalized-value guard: for any nonpositive step parameter `γ ≤ 0`, `jostResolvent f γ x`
returns the fallback point `x`. -/
@[simp, grind =]
theorem jostResolvent_of_nonpos (f : X → EReal) {γ : ℝ} (hγ : γ ≤ 0) (x : X) :
    jostResolvent f γ x = x := by
  rw [jostResolvent_def]; simp [not_lt.2 hγ]

/-- Totalized-value guard: whenever `TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = ∅`,
`jostResolvent f γ x` returns the fallback point `x`. -/
@[simp, grind =]
theorem jostResolvent_of_empty (f : X → EReal) (γ : ℝ) {x : X}
    (hempty : TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = ∅) :
    jostResolvent f γ x = x := by
  rw [jostResolvent_def]; simp [hempty]

/-- Whenever `0 < γ` and `TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x` is nonempty,
`jostResolvent f γ x` belongs to it. -/
theorem jostResolvent_mem_of_nonempty {f : X → EReal} {γ : ℝ} {x : X} (hγ : 0 < γ)
    (hne : (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty) :
    jostResolvent f γ x ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x := by
  rw [jostResolvent_def]
  have h : 0 < γ ∧ (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty := ⟨hγ, hne⟩
  rw [dite_eq_left h]
  exact hne.some_mem

/-- Whenever `0 < γ` and `TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = {p}`,
`jostResolvent f γ x` equals `p`. -/
theorem jostResolvent_eq_of_eq_singleton {f : X → EReal} {γ : ℝ} {x p : X} (hγ : 0 < γ)
    (h : TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = {p}) :
    jostResolvent f γ x = p := by
  have hmem := jostResolvent_mem_of_nonempty hγ (h.symm ▸ singleton_nonempty p)
  rwa [h, mem_singleton_iff] at hmem

/-- For any proper functional `f` on a pseudo-extended metric space, `f (jostResolvent f γ x)` is
never `⊥`. -/
theorem jostResolvent_apply_ne_bot {f : X → EReal} (hf : TauCeti.IsProper f) (γ : ℝ) (x : X) :
    f (jostResolvent f γ x) ≠ ⊥ :=
  hf.ne_bot _

end PseudoEMetric

/-! ### 2. Coercivity, Existence, Uniqueness, and Variational Inequality on Complete
$\mathrm{CAT}(0)$ Spaces -/

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- On any pseudometric space, for a proper functional `f` and positive step `0 < τ`, the
Moreau--Yosida approximation `TauCeti.moreauYosida f τ x` is never `⊤`. -/
theorem moreauYosida_ne_top_of_isCATZeroSpace {f : X → EReal} (hf : TauCeti.IsProper f)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : X) : TauCeti.moreauYosida f τ x ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  refine ne_top_of_le_ne_top ?_ (TauCeti.moreauYosida_le f τ (edist_ne_top x x₀))
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)

end PseudoMetric

section CATZeroMetric

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- On a $\mathrm{CAT}(0)$ metric space, geodesic segments between any two points are unique, so
`TauCeti.GeodesicallyConvex m f` implies `TauCeti.ConvexAlongGeodesics m f` for any `m : ℝ`. -/
theorem convexAlongGeodesics_of_geodesicallyConvex {m : ℝ} {f : X → EReal}
    (h : TauCeti.GeodesicallyConvex m f) : TauCeti.ConvexAlongGeodesics m f := by
  rw [TauCeti.convexAlongGeodesics_def]
  intro x y hx hy γ hγ
  obtain ⟨σ, hσ, hconv⟩ := TauCeti.geodesicallyConvex_def.1 h hx hy
  rw [TauCeti.convexAlong_def]
  intro t ht
  have heq : EqOn γ σ (Icc 0 1) := hγ.eqOn hσ
  rw [heq ht, heq (left_mem_Icc.2 zero_le_one), heq (right_mem_Icc.2 zero_le_one)]
  exact TauCeti.convexAlong_def.1 hconv t ht

private lemma coe_one_sub_mul_add_mul_sub_zero (t a b d : ℝ) :
    ((1 - t : ℝ) : EReal) * (a : EReal) + (t : EReal) * (b : EReal) -
      ((0 / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) = (((1 - t) * a + t * b : ℝ) : EReal) := by
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

/-- On a $\mathrm{CAT}(0)$ metric space, every sublevel set `{y : X | f y ≤ c}` of a
$0$-geodesically convex functional `f : X → EReal` is geodesically convex. -/
theorem isGeodesicallyConvex_sublevel_of_geodesicallyConvex {f : X → EReal}
    (hconv : TauCeti.GeodesicallyConvex 0 f) (c : EReal) :
    IsGeodesicallyConvex {y : X | f y ≤ c} := by
  induction c using EReal.rec with
  | top => simpa only [le_top, ofPred_true] using isGeodesicallyConvex_univ (X := X)
  | bot =>
    rw [isGeodesicallyConvex_iff]
    intro γ x y hγ hx hy t ht
    have hx_bot : f x = ⊥ := le_bot_iff.1 hx
    have hy_bot : f y = ⊥ := le_bot_iff.1 hy
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [hγ.source] using hx
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa [hγ.target] using hy
    have hγc := TauCeti.convexAlong_def.1
      (TauCeti.convexAlongGeodesics_def.1 (convexAlongGeodesics_of_geodesicallyConvex hconv)
        (hx_bot ▸ bot_ne_top) (hy_bot ▸ bot_ne_top) hγ) t ht
    rw [hγ.source, hγ.target, hx_bot, hy_bot,
      EReal.coe_mul_bot_of_pos (sub_pos.2 ht1), EReal.coe_mul_bot_of_pos ht0] at hγc
    rw [mem_ofPred_eq]
    simpa only [zero_div, zero_mul, EReal.coe_zero, sub_zero, EReal.bot_add] using hγc
  | coe r =>
    rw [isGeodesicallyConvex_iff]
    intro γ x y hγ hx hy t ht
    have hγc := TauCeti.convexAlong_def.1
      (TauCeti.convexAlongGeodesics_def.1 (convexAlongGeodesics_of_geodesicallyConvex hconv)
        (ne_top_of_le_ne_top (EReal.coe_ne_top r) hx)
        (ne_top_of_le_ne_top (EReal.coe_ne_top r) hy) hγ) t ht
    rw [hγ.source, hγ.target] at hγc
    have hbound :=
      hγc.trans (EReal.coe_mul_add_coe_mul_sub_le_of_le hx hy (sub_nonneg.2 ht.2) ht.1 _)
    exact hbound.trans_eq (by rw [coe_one_sub_mul_add_mul_sub_zero]; congr 1; ring)

private lemma dist_sq_le_four_mul_of_ne_top {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) {τ : ℝ≥0} (hτ : 0 < τ) {x : X}
    (hbot : TauCeti.moreauYosida f τ x ≠ ⊥) {y₁ y₂ : X} (hy₁ : f y₁ ≠ ⊤) (hy₂ : f y₂ ≠ ⊤) :
    dist y₁ y₂ ^ 2 ≤
      4 * (τ : ℝ) * (((f y₁).toReal + dist x y₁ ^ 2 / (2 * τ) -
          (TauCeti.moreauYosida f τ x).toReal) +
        ((f y₂).toReal + dist x y₂ ^ 2 / (2 * τ) - (TauCeti.moreauYosida f τ x).toReal)) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have htop := moreauYosida_ne_top_of_isCATZeroSpace hf hτ x
  set m : ℝ := (TauCeti.moreauYosida f τ x).toReal
  set mid : X := TauCeti.catZeroGeodesic y₁ y₂ (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hseg := TauCeti.isGeodesicSegment_catZeroGeodesic y₁ y₂
  have hmid_f : f mid ≤ ((((f y₁).toReal + (f y₂).toReal) / 2 : ℝ) : EReal) := by
    have hγc := TauCeti.convexAlong_def.1
      (TauCeti.convexAlongGeodesics_def.1 (convexAlongGeodesics_of_geodesicallyConvex hconv)
        hy₁ hy₂ hseg) (1 / 2) hhalf
    rw [hseg.source, hseg.target, ← EReal.coe_toReal hy₁ (hf.ne_bot y₁),
      ← EReal.coe_toReal hy₂ (hf.ne_bot y₂), coe_one_sub_mul_add_mul_sub_zero] at hγc
    exact hγc.trans_eq (by congr 1; ring)
  have hmid_d : dist x mid ^ 2 ≤ (dist x y₁ ^ 2 + dist x y₂ ^ 2) / 2 - dist y₁ y₂ ^ 2 / 4 := by
    linarith [hseg.dist_sq_le x hhalf]
  have hm_le := TauCeti.moreauYosida_le f τ (edist_ne_top x mid)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← EReal.coe_toReal htop hbot] at hm_le
  have hchain : m ≤ ((f y₁).toReal + (f y₂).toReal) / 2 + dist x mid ^ 2 / (2 * (τ : ℝ)) := by
    have hle : (m : EReal) ≤
        ((((f y₁).toReal + (f y₂).toReal) / 2 + dist x mid ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) :=
      hm_le.trans (by rw [EReal.coe_add]; exact add_le_add_left hmid_f _)
    exact EReal.coe_le_coe_iff.1 hle
  have hcomb : m ≤ ((f y₁).toReal + (f y₂).toReal) / 2 +
      ((dist x y₁ ^ 2 + dist x y₂ ^ 2) / 2 - dist y₁ y₂ ^ 2 / 4) / (2 * (τ : ℝ)) :=
    hchain.trans (add_le_add_right (div_le_div_of_nonneg_right hmid_d (by positivity)) _)
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 8 * τ)
  field_simp at hmul ⊢; linarith

end CATZeroMetric

section CompleteCATZero

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- On a complete $\mathrm{CAT}(0)$ metric space, a proper, $0$-geodesically convex, lower
semicontinuous functional `f : X → EReal` is bounded below on every closed ball `closedBall x₀ R`.
-/
theorem exists_lower_bound_closedBall_of_isProper_geodesicallyConvex {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) (x₀ : X) (R : ℝ) :
    ∃ m : ℝ, ∀ y ∈ closedBall x₀ R, (m : EReal) ≤ f y := by
  by_contra! hnot
  let C : ℕ → Set X := fun n ↦ closedBall x₀ R ∩ {y : X | f y ≤ ((-(n : ℝ) : ℝ) : EReal)}
  have hanti : Antitone C := fun n k hnk y hy ↦
    ⟨hy.1, hy.2.trans (EReal.coe_le_coe_iff.2 (neg_le_neg (Nat.cast_le.2 hnk)))⟩
  have hne : ∀ n : ℕ, (C n).Nonempty := fun n ↦ by
    obtain ⟨y, hyB, hyf⟩ := hnot (-(n : ℝ)); exact ⟨y, hyB, hyf.le⟩
  have hclosed : ∀ n : ℕ, IsClosed (C n) := fun n ↦
    isClosed_closedBall.inter (hlsc.isClosed_preimage ((-(n : ℝ) : ℝ) : EReal))
  have hconvC : ∀ n : ℕ, IsGeodesicallyConvex (C n) := fun n ↦
    (isGeodesicallyConvex_closedBall x₀ R).inter
      (isGeodesicallyConvex_sublevel_of_geodesicallyConvex hconv ((-(n : ℝ) : ℝ) : EReal))
  obtain ⟨z, hz⟩ := PaperLib.Metric.nonempty_iInter_of_antitone_isGeodesicallyConvex hanti hne
    hclosed (isBounded_closedBall.subset inter_subset_left) hconvC
  have hz_le : ∀ n : ℕ, f z ≤ ((-(n : ℝ) : ℝ) : EReal) := fun n ↦ (mem_iInter.1 hz n).2
  induction hfz : f z using EReal.rec with
  | bot => exact hf.ne_bot z hfz
  | top => have h0 := hz_le 0; simp [hfz] at h0
  | coe r =>
    obtain ⟨n, hn⟩ := exists_nat_gt (-r)
    have hle := hz_le n; rw [hfz, EReal.coe_le_coe_iff] at hle; linarith

/-- On a complete $\mathrm{CAT}(0)$ metric space, a proper, $0$-geodesically convex, lower
semicontinuous functional `f : X → EReal` admits a global Lipschitz affine minorant
`A - B * dist x₀ y ≤ f y` with `0 ≤ B` about any basepoint `x₀ : X`. -/
theorem exists_affine_lower_bound_of_isProper_geodesicallyConvex {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) (x₀ : X) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ y : X, ((A - B * dist x₀ y : ℝ) : EReal) ≤ f y := by
  obtain ⟨x₁, c, hx₁⟩ := hf.exists_eq_coe
  obtain ⟨m, hm⟩ := exists_lower_bound_closedBall_of_isProper_geodesicallyConvex hf hconv hlsc x₁ 1
  have hmc : m ≤ c := by
    have h1 := hm x₁ (mem_closedBall_self zero_le_one)
    rwa [hx₁, EReal.coe_le_coe_iff] at h1
  set B : ℝ := c - m
  have hB : 0 ≤ B := sub_nonneg.2 hmc
  have hbound₁ : ∀ y : X, ((m - B * dist x₁ y : ℝ) : EReal) ≤ f y := by
    intro y
    by_cases hdy : dist x₁ y ≤ 1
    · have hyB : y ∈ closedBall x₁ 1 := by rwa [mem_closedBall, dist_comm]
      have hle : m - B * dist x₁ y ≤ m := by nlinarith [dist_nonneg (x := x₁) (y := y)]
      exact (EReal.coe_le_coe_iff.2 hle).trans (hm y hyB)
    · push Not at hdy
      have hdy_pos : 0 < dist x₁ y := zero_lt_one.trans hdy
      induction hfy : f y using EReal.rec with
      | top => exact le_top
      | bot => exact absurd hfy (hf.ne_bot y)
      | coe r =>
        set t : ℝ := (dist x₁ y)⁻¹
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.2 hdy_pos).le, inv_le_one_of_one_le₀ hdy.le⟩
        have hseg := TauCeti.isGeodesicSegment_catZeroGeodesic x₁ y
        have hwB : TauCeti.catZeroGeodesic x₁ y t ∈ closedBall x₁ 1 := by
          rw [mem_closedBall, dist_comm, hseg.dist_source_apply ht_mem]
          simp [t, hdy_pos.ne']
        have hγc := TauCeti.convexAlong_def.1
          (TauCeti.convexAlongGeodesics_def.1 (convexAlongGeodesics_of_geodesicallyConvex hconv)
            (hx₁ ▸ EReal.coe_ne_top c) (hfy ▸ EReal.coe_ne_top r) hseg) t ht_mem
        rw [hseg.source, hseg.target, hx₁, hfy, coe_one_sub_mul_add_mul_sub_zero] at hγc
        have hreal : m ≤ (1 - t) * c + t * r := EReal.coe_le_coe_iff.1 ((hm _ hwB).trans hγc)
        rw [EReal.coe_le_coe_iff]
        have hmul := mul_le_mul_of_nonneg_left hreal hdy_pos.le
        have hcalc : dist x₁ y * ((1 - t) * c + t * r) = dist x₁ y * c - c + r := by
          linear_combination (r - c) * mul_inv_cancel₀ hdy_pos.ne'
        rw [hcalc] at hmul
        have hcr : c - B * dist x₁ y ≤ r := by dsimp only [B]; linarith
        linarith
  refine ⟨m - B * dist x₁ x₀, B, hB, fun y ↦ ?_⟩
  have htri : dist x₁ y ≤ dist x₁ x₀ + dist x₀ y := dist_triangle x₁ x₀ y
  exact (EReal.coe_le_coe_iff.2 (by nlinarith [hB, htri])).trans (hbound₁ y)

/-- On a complete $\mathrm{CAT}(0)$ metric space, for a proper, $0$-geodesically convex, lower
semicontinuous functional `f` and positive step `0 < τ`, the Moreau--Yosida approximation
`TauCeti.moreauYosida f τ x` is never `⊥`. -/
theorem moreauYosida_ne_bot_of_isCATZeroSpace {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : X) : TauCeti.moreauYosida f τ x ≠ ⊥ := by
  obtain ⟨A, B, -, haff⟩ := exists_affine_lower_bound_of_isProper_geodesicallyConvex hf hconv hlsc x
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  suffices ((A - B ^ 2 * (τ : ℝ) / 2 : ℝ) : EReal) ≤ TauCeti.moreauYosida f τ x from
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) this
  refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  refine le_trans ?_ (add_le_add_left (haff y) _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsq : A - B * dist x y + dist x y ^ 2 / (2 * (τ : ℝ)) =
      (dist x y - B * (τ : ℝ)) ^ 2 / (2 * (τ : ℝ)) + (A - B ^ 2 * (τ : ℝ) / 2) := by
    field_simp; ring
  rw [hsq]
  linarith [show (0 : ℝ) ≤ (dist x y - B * (τ : ℝ)) ^ 2 / (2 * (τ : ℝ)) by positivity]

/-- **Existence and uniqueness of Jost's resolvent on complete $\mathrm{CAT}(0)$ spaces.** If `X`
is a complete $\mathrm{CAT}(0)$ metric space and `f : X → EReal` is proper, $0$-geodesically
convex, and lower semicontinuous, then for every positive step `0 < τ` and every `x : X`, there
exists a unique minimizer `p ∈ TauCeti.moreauYosidaResolvent f τ x`. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) {τ : ℝ≥0} (hτ : 0 < τ) (x : X) :
    ∃! p : X, p ∈ TauCeti.moreauYosidaResolvent f τ x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hbot := moreauYosida_ne_bot_of_isCATZeroSpace hf hconv hlsc hτ x
  have htop := moreauYosida_ne_top_of_isCATZeroSpace hf hτ x
  set m : ℝ := (TauCeti.moreauYosida f τ x).toReal
  have hm_coe : (m : EReal) = TauCeti.moreauYosida f τ x := EReal.coe_toReal htop hbot
  have hseq : ∀ n : ℕ, ∃ z : X,
      f z + (edist x z ^ 2 / (2 * τ) : ℝ≥0∞) < ((m + 1 / (n + 1 : ℝ) : ℝ) : EReal) := fun n ↦ by
    have hlt : TauCeti.moreauYosida f τ x < ((m + 1 / (n + 1 : ℝ) : ℝ) : EReal) := by
      rw [← hm_coe, EReal.coe_lt_coe_iff]
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
    simpa only [TauCeti.moreauYosida_eq_iInf, iInf_lt_iff] using hlt
  choose z hz using hseq
  have hz_top (n : ℕ) : f (z n) ≠ ⊤ := fun hft ↦ by
    have hn := hz n
    rw [hft, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at hn
    exact not_top_lt hn
  have hz_real (n : ℕ) :
      (f (z n)).toReal + dist x (z n) ^ 2 / (2 * (τ : ℝ)) - m ≤ 1 / (n + 1 : ℝ) := by
    have hn := (hz n).le
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      ← EReal.coe_toReal (hz_top n) (hf.ne_bot (z n)), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hn
    linarith
  have hcauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (τ : ℝ) / ε ^ 2)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hle_inv (n : ℕ) (hn : N ≤ n) : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hsq := dist_sq_le_four_mul_of_ne_top hf hconv hτ hbot (hz_top j) (hz_top k)
    have hbound : dist (z j) (z k) ^ 2 ≤ 8 * (τ : ℝ) / (N + 1 : ℝ) := by
      have hsum : ((f (z j)).toReal + dist x (z j) ^ 2 / (2 * (τ : ℝ)) - m) +
          ((f (z k)).toReal + dist x (z k) ^ 2 / (2 * (τ : ℝ)) - m) ≤ 2 / (N + 1 : ℝ) := by
        linarith [hz_real j, hz_real k, hle_inv j hj, hle_inv k hk,
          show (1 : ℝ) / (N + 1 : ℝ) + 1 / (N + 1 : ℝ) = 2 / (N + 1 : ℝ) by ring]
      linarith [hsq.trans (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * τ)),
        show 4 * (τ : ℝ) * (2 / (N + 1 : ℝ)) = 8 * (τ : ℝ) / (N + 1 : ℝ) by ring]
    have hlt_sq : 8 * (τ : ℝ) / (N + 1 : ℝ) < ε ^ 2 := by
      have hN' : 8 * (τ : ℝ) < N * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).1 hN
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)]; nlinarith [sq_pos_of_pos hε]
    nlinarith [dist_nonneg (x := z j) (y := z k)]
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent f τ x := by
    refine TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.2
      ⟨edist_ne_top x p, le_antisymm ?_ (TauCeti.moreauYosida_le f τ (edist_ne_top x p))⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← hm_coe]
    by_contra! hgt
    obtain ⟨r, hmr, hrp⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    set q : ℝ := r - dist x p ^ 2 / (2 * (τ : ℝ))
    have hqp : (q : EReal) < f p := by
      rcases eq_or_ne (f p) ⊤ with hpt | hpt
      · exact hpt ▸ EReal.coe_lt_top q
      · rw [← EReal.coe_toReal hpt (hf.ne_bot p), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hrp
        rw [← EReal.coe_toReal hpt (hf.ne_bot p), EReal.coe_lt_coe_iff]; dsimp only [q]; linarith
    have hev_f : ∀ᶠ n in atTop, (q : EReal) < f (z n) :=
      hp_lim.eventually ((hlsc.isOpen_preimage (q : EReal)).mem_nhds hqp)
    have hpen_lim : Tendsto (fun n ↦ q + dist x (z n) ^ 2 / (2 * (τ : ℝ))) atTop (𝓝 r) := by
      rw [show r = q + dist x p ^ 2 / (2 * (τ : ℝ)) by dsimp only [q]; ring]
      exact tendsto_const_nhds.add
        ((((continuous_const.dist continuous_id).pow 2).div_const _).continuousAt.tendsto.comp
          hp_lim)
    have hm_lim : Tendsto (fun n : ℕ ↦ m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev_le : ∀ᶠ n in atTop,
        q + dist x (z n) ^ 2 / (2 * (τ : ℝ)) ≤ m + 1 / ((n : ℝ) + 1) :=
      hev_f.mono fun n hn ↦ by
        rw [← EReal.coe_toReal (hz_top n) (hf.ne_bot (z n)), EReal.coe_lt_coe_iff] at hn
        linarith [hz_real n]
    exact not_le_of_gt (EReal.coe_lt_coe_iff.1 hmr)
      (le_of_tendsto_of_tendsto hpen_lim hm_lim hev_le)
  exact ⟨p, hp_mem, fun q hq ↦
    hconv.penalizedConvex.subsingleton_moreauYosidaResolvent hτ (by norm_num)
      hf.ne_bot hf.exists_ne_top x hq hp_mem⟩

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ x` belongs to
`TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x` for `0 < γ`. -/
theorem jostResolvent_mem_moreauYosidaResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    jostResolvent f γ x ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x :=
  jostResolvent_mem_of_nonempty hγ
    (existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace hf hconv hlsc
      (Real.toNNReal_pos.2 hγ) x).exists

/-- Characterization of `jostResolvent f γ x` as the unique element of
`TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x`. -/
theorem eq_jostResolvent_iff_mem_moreauYosidaResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) {x p : X} :
    p = jostResolvent f γ x ↔ p ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x := by
  have hmem := jostResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x
  have hsub := hconv.penalizedConvex.subsingleton_moreauYosidaResolvent (Real.toNNReal_pos.2 hγ)
    (by norm_num) hf.ne_bot hf.exists_ne_top x
  exact ⟨fun h ↦ h ▸ hmem, fun hp ↦ hsub hp hmem⟩

/-- On a complete $\mathrm{CAT}(0)$ metric space, the resolvent set
`TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x` is `{jostResolvent f γ x}` for `0 < γ`. -/
theorem moreauYosidaResolvent_eq_singleton_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = {jostResolvent f γ x} := by
  ext p; rw [mem_singleton_iff, eq_jostResolvent_iff_mem_moreauYosidaResolvent hf hconv hlsc hγ]

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ x` lands in the effective
domain of `f` (`f (jostResolvent f γ x) ≠ ⊤`) whenever `0 < γ`. -/
theorem jostResolvent_apply_ne_top {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) : f (jostResolvent f γ x) ≠ ⊤ :=
  TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent
    (jostResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x)
    (moreauYosida_ne_top_of_isCATZeroSpace hf (Real.toNNReal_pos.2 hγ) x)

/-- **Discrete variational inequality for Jost's resolvent.** On a complete $\mathrm{CAT}(0)$ metric
space, for proper, $0$-geodesically convex, lower semicontinuous `f`, `0 < γ`, and all `x v : X`,
`f (J_{γ f} x) + d(x, J_{γ f} x)² / (2γ) + d(J_{γ f} x, v)² / (2γ) ≤ f v + d(x, v)² / (2γ)`. -/
theorem jostResolvent_variational_ineq {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x v : X) :
    f (jostResolvent f γ x) +
        ((dist x (jostResolvent f γ x) ^ 2 / (2 * γ) +
          dist (jostResolvent f γ x) v ^ 2 / (2 * γ) : ℝ) : EReal) ≤
      f v + ((dist x v ^ 2 / (2 * γ) : ℝ) : EReal) := by
  rcases eq_or_ne (f v) ⊤ with hv | hv
  · rw [hv, EReal.top_add_coe]; exact le_top
  have hvi := hconv.penalizedConvex.apply_add_le_of_mem_moreauYosidaResolvent
    (Real.toNNReal_pos.2 hγ) (jostResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x) hv
  simpa only [Real.coe_toNNReal γ hγ.le, zero_div, zero_mul, add_zero] using hvi

/-! ### 3. Fixed Points, Geodesic Resolvent Identity, Joint $(P_2)$, and Joint Firm
Nonexpansiveness -/

/-- **Fixed points equal global minimizers.** On a complete $\mathrm{CAT}(0)$ metric space, for
proper, $0$-geodesically convex, lower semicontinuous `f` and `0 < γ`, a point `x : X` is a fixed
point of `jostResolvent f γ` if and only if it is a global minimizer of `f`. -/
theorem isFixedPt_jostResolvent_iff_isMinOn {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    Function.IsFixedPt (jostResolvent f γ) x ↔ IsMinOn f univ x := by
  have hτ : 0 < Real.toNNReal γ := Real.toNNReal_pos.2 hγ
  rw [Function.IsFixedPt, eq_comm, eq_jostResolvent_iff_mem_moreauYosidaResolvent hf hconv hlsc hγ]
  constructor
  · intro hx_mem
    have hx_top := TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent hx_mem
      (moreauYosida_ne_top_of_isCATZeroSpace hf hτ x)
    have hslope : TauCeti.descendingSlope f x = 0 :=
      le_antisymm (by simpa using TauCeti.descendingSlope_le_of_mem_moreauYosidaResolvent hτ hx_mem)
        bot_le
    rw [isMinOn_univ_iff]; intro z
    rcases eq_or_ne z x with rfl | hzx
    · exact le_rfl
    rcases eq_or_ne (f z) ⊤ with hzt | hzt
    · exact hzt ▸ le_top
    have hterm := hconv.le_descendingSlope hx_top z
    rw [hslope, zero_div, zero_mul, EReal.coe_zero, add_zero, nonpos_iff_eq_zero,
      ENNReal.div_eq_zero_iff] at hterm
    have hzero : (f x - f z).toENNReal = 0 := hterm.resolve_right (edist_ne_top x z)
    rw [← EReal.coe_toReal hx_top (hf.ne_bot x), ← EReal.coe_toReal hzt (hf.ne_bot z)] at hzero ⊢
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_eq_zero] at hzero
    exact EReal.coe_le_coe_iff.2 (sub_nonpos.1 hzero)
  · intro hmin
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    rw [edist_self, zero_pow two_ne_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero]
    exact (isMinOn_univ_iff.1 hmin z).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- The fixed-point set of `jostResolvent f γ` (for `0 < γ`) coincides with the set of global
minimizers `{x : X | IsMinOn f univ x}`. -/
theorem fixedPoints_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (jostResolvent f γ) = {x : X | IsMinOn f univ x} := by
  ext x; exact isFixedPt_jostResolvent_iff_isMinOn hf hconv hlsc hγ x

/-- For any nonempty family of positive parameters `γ : ι → ℝ`, the common fixed-point set of the
Jost resolvent family `fun i ↦ jostResolvent f (γ i)` equals the set of global minimizers of `f`.
-/
theorem iInter_fixedPoints_jostResolvent {ι : Type*} [Nonempty ι] {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    ⋂ i, Function.fixedPoints (jostResolvent f (γ i)) = {x : X | IsMinOn f univ x} := by
  simp only [fixedPoints_jostResolvent hf hconv hlsc (hγ _), iInter_const]

/-- **Geodesic resolvent identity.** On a complete $\mathrm{CAT}(0)$ metric space, for `0 < γ` and
`α ∈ [0, 1)`, evaluating `jostResolvent f ((1 - α) * γ)` at the point
`(WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f γ x) α` along the geodesic from `x` to
`jostResolvent f γ x` recovers `jostResolvent f γ x`. -/
theorem jostResolvent_geodesic_eq {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Ico (0 : ℝ) 1) (x : X) :
    jostResolvent f ((1 - α) * γ)
        ((WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f γ x) α) =
      jostResolvent f γ x := by
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  have hγ' : 0 < (1 - α) * γ := mul_pos h1α hγ
  have hα_Icc : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
  set u : X := jostResolvent f γ x
  set p : X := (WHyperbolicSpace.ofCATZeroSpace X) x u α
  have hxp : dist x p = α * dist x u :=
    (WHyperbolicSpace.ofCATZeroSpace X).dist_source_apply x u hα_Icc
  have hpu : dist p u = (1 - α) * dist x u :=
    (WHyperbolicSpace.ofCATZeroSpace X).dist_apply_target x u hα_Icc
  symm
  rw [eq_jostResolvent_iff_mem_moreauYosidaResolvent hf hconv hlsc hγ',
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 hγ'),
    Real.coe_toNNReal _ hγ'.le]
  rcases eq_or_ne (f z) ⊤ with hz | hz
  · rw [hz, EReal.top_add_coe]; exact le_top
  have hu_min : f u + ((dist x u ^ 2 / (2 * γ) : ℝ) : EReal) ≤
      f z + ((dist x z ^ 2 / (2 * γ) : ℝ) : EReal) := by
    simpa only [Real.coe_toNNReal γ hγ.le] using
      TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent (Real.toNNReal_pos.2 hγ)
        (jostResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x) z
  have hfu : f u = ((f u).toReal : EReal) :=
    (EReal.coe_toReal (jostResolvent_apply_ne_top hf hconv hlsc hγ x) (hf.ne_bot u)).symm
  have hfz : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hz (hf.ne_bot z)).symm
  rw [hfu, hfz, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu_min ⊢
  have htri_sq : dist x z ^ 2 ≤ (α * dist x u + dist p z) ^ 2 := by
    have htri : dist x z ≤ α * dist x u + dist p z := by linarith [dist_triangle x p z, hxp]
    nlinarith [dist_nonneg (x := x) (y := z)]
  have hxz_sq : dist x z ^ 2 ≤ α * dist x u ^ 2 + dist p z ^ 2 / (1 - α) := by
    have hdiff : α * dist x u ^ 2 + dist p z ^ 2 / (1 - α) - (α * dist x u + dist p z) ^ 2 =
        (α / (1 - α)) * ((1 - α) * dist x u - dist p z) ^ 2 := by
      field_simp [h1α.ne']; ring
    linarith [mul_nonneg (div_nonneg hα.1 h1α.le) (sq_nonneg ((1 - α) * dist x u - dist p z))]
  rw [hpu]
  field_simp [h1α.ne', hγ.ne'] at hu_min hxz_sq ⊢
  nlinarith [h1α]

/-- **Jointly $(P_2)$ property of Jost's resolvent family.** On a complete $\mathrm{CAT}(0)$ metric
space, for any family of positive parameters `γ : ι → ℝ`, the family
`fun i ↦ jostResolvent f (γ i)` is jointly $(P_2)$ with respect to `γ`. -/
theorem isJointlyP2_jostResolvent {ι : Type*} {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    IsJointlyP2 (fun i ↦ jostResolvent f (γ i)) γ := by
  refine ⟨hγ, fun {n m x y} ↦ ?_⟩
  set u : X := jostResolvent f (γ n) x
  set v : X := jostResolvent f (γ m) y
  have hgn : 0 < γ n := hγ n
  have hgm : 0 < γ m := hγ m
  have h1 : f u + ((dist x u ^ 2 / (2 * γ n) + dist u v ^ 2 / (2 * γ n) : ℝ) : EReal) ≤
      f v + ((dist x v ^ 2 / (2 * γ n) : ℝ) : EReal) :=
    jostResolvent_variational_ineq hf hconv hlsc hgn x v
  have h2 : f v + ((dist y v ^ 2 / (2 * γ m) + dist v u ^ 2 / (2 * γ m) : ℝ) : EReal) ≤
      f u + ((dist y u ^ 2 / (2 * γ m) : ℝ) : EReal) :=
    jostResolvent_variational_ineq hf hconv hlsc hgm y u
  have hfu : f u = ((f u).toReal : EReal) :=
    (EReal.coe_toReal (jostResolvent_apply_ne_top hf hconv hlsc hgn x) (hf.ne_bot u)).symm
  have hfv : f v = ((f v).toReal : EReal) :=
    (EReal.coe_toReal (jostResolvent_apply_ne_top hf hconv hlsc hgm y) (hf.ne_bot v)).symm
  rw [hfu, hfv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [dist_comm v u] at h2
  field_simp [hgn.ne', hgm.ne'] at h1 h2
  change (γ n + γ m) * dist u v ^ 2 ≤
    γ m * (dist x v ^ 2 - dist x u ^ 2) + γ n * (dist y u ^ 2 - dist y v ^ 2)
  linarith [mul_le_mul_of_nonneg_left h1 hgm.le, mul_le_mul_of_nonneg_left h2 hgn.le]

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ` satisfies property $(P_2)$
for every `0 < γ`. -/
theorem isP2_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) : IsP2 (jostResolvent f γ) :=
  (isJointlyP2_jostResolvent hf hconv hlsc (γ := fun _ : Unit ↦ γ) fun _ ↦ hγ).isP2 ()

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ` is $1$-Lipschitz
(nonexpansive) for every `0 < γ`. -/
theorem lipschitzWith_one_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) : LipschitzWith 1 (jostResolvent f γ) :=
  (isP2_jostResolvent hf hconv hlsc hγ).lipschitzWith_one

/-- **Joint firm nonexpansiveness of Jost's resolvent family.** On a complete $\mathrm{CAT}(0)$
metric space, for any family of positive step parameters `γ : ι → ℝ`, the family
`fun i ↦ jostResolvent f (γ i)` is jointly firmly nonexpansive with respect to the canonical
$W$-hyperbolic structure `WHyperbolicSpace.ofCATZeroSpace X`. -/
theorem isJointlyFirmlyNonexpansive_jostResolvent {ι : Type*} {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    (WHyperbolicSpace.ofCATZeroSpace X).IsJointlyFirmlyNonexpansive
      (fun i ↦ jostResolvent f (γ i)) γ := by
  refine ⟨hγ, fun {n m x y α β} hα hβ heq ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have hβ1 : β = 1 :=
      (sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : (1 - β) * γ m = 0)).resolve_right
        (hγ m).ne')).symm
    simp only [hβ1, WHyperbolicSpace.apply_one, le_rfl]
  · have hμ : 0 < (1 - α) * γ n := mul_pos (sub_pos.2 hα1) (hγ n)
    have hβ1 : β < 1 := sub_pos.1 (pos_of_mul_pos_left (heq ▸ hμ) (hγ m).le)
    have hleft := jostResolvent_geodesic_eq hf hconv hlsc (hγ n) ⟨hα.1, hα1⟩ x
    have hright := jostResolvent_geodesic_eq hf hconv hlsc (hγ m) ⟨hβ.1, hβ1⟩ y
    rw [← heq] at hright
    calc dist (jostResolvent f (γ n) x) (jostResolvent f (γ m) y)
        = dist (jostResolvent f ((1 - α) * γ n)
              ((WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f (γ n) x) α))
            (jostResolvent f ((1 - α) * γ n)
              ((WHyperbolicSpace.ofCATZeroSpace X) y (jostResolvent f (γ m) y) β)) := by
          rw [hleft, hright]
      _ ≤ dist ((WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f (γ n) x) α)
            ((WHyperbolicSpace.ofCATZeroSpace X) y (jostResolvent f (γ m) y) β) := by
          simpa only [NNReal.coe_one, one_mul] using
            (lipschitzWith_one_jostResolvent hf hconv hlsc hμ).dist_le_mul _ _

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ` is firmly nonexpansive with
respect to `WHyperbolicSpace.ofCATZeroSpace X` for every `0 < γ`. -/
theorem isFirmlyNonexpansive_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) :
    (WHyperbolicSpace.ofCATZeroSpace X).IsFirmlyNonexpansive (jostResolvent f γ) :=
  (isJointlyFirmlyNonexpansive_jostResolvent hf hconv hlsc
    (γ := fun _ : Unit ↦ γ) fun _ ↦ hγ).isFirmlyNonexpansive ()

/-- On a complete $\mathrm{CAT}(0)$ metric space, for any family of positive parameters
`γ : ι → ℝ`, the Jost resolvent family `fun i ↦ jostResolvent f (γ i)` satisfies condition
`(C1)`. -/
theorem isConditionC1_jostResolvent {ι : Type*} {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    IsConditionC1 (fun i ↦ jostResolvent f (γ i)) γ :=
  (isJointlyP2_jostResolvent hf hconv hlsc hγ).isConditionC1

end CompleteCATZero

section HilbertAgreement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space `H`, for any proper, $0$-geodesically convex, lower semicontinuous
functional `f : H → EReal` and `0 < γ`, Jost's resolvent `jostResolvent f γ x` coincides with
the Hilbert proximal operator `TauCeti.proximalMap f (Real.toNNReal γ) x`. -/
theorem jostResolvent_eq_proximalMap {f : H → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    jostResolvent f γ x = TauCeti.proximalMap f (Real.toNNReal γ) x := by
  have hne : (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty :=
    ⟨jostResolvent f γ x, jostResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x⟩
  exact ((eq_jostResolvent_iff_mem_moreauYosidaResolvent hf hconv hlsc hγ).2
    (TauCeti.proximalMap_mem_of_nonempty hne)).symm

end HilbertAgreement

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

/-- On any real inner product space `E`, the quadratic energy `y ↦ ‖y‖ ^ 2 / 2` is $0$-geodesically
convex. -/
theorem geodesicallyConvex_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    TauCeti.GeodesicallyConvex 0 (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by
  have h1 := ((TauCeti.convexAlongGeodesics_dist_sq (0 : E)).const_mul
    (c := (1 / 2 : ℝ)) (by norm_num)).mono (by norm_num : (0 : ℝ) ≤ 1 / 2 * 2)
  have hfun : (fun y : E ↦ ((1 / 2 : ℝ) : EReal) * ((dist y 0 ^ 2 : ℝ) : EReal)) =
      (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by
    funext y; rw [← EReal.coe_mul, dist_zero_right]; congr 1; ring
  rw [hfun] at h1
  exact h1.geodesicallyConvex

/-- On any real inner product space `E`, for `0 < γ`, Jost's resolvent of the quadratic energy
`y ↦ ‖y‖ ^ 2 / 2` is the scalar contraction `x ↦ (1 + γ)⁻¹ • x`. -/
@[simp, grind =]
theorem jostResolvent_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 0 < γ) (x : E) :
    jostResolvent (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) γ x = (1 + γ)⁻¹ • x := by
  have h := jostResolvent_eq_of_eq_singleton hγ
    (TauCeti.moreauYosidaResolvent_half_norm_sq (Real.toNNReal γ) x)
  rwa [Real.coe_toNNReal γ hγ.le] at h

/-- Positive witness on any nontrivial real Hilbert space `E`: the quadratic energy
`f y = ‖y‖ ^ 2 / 2` is proper, $0$-geodesically convex, and lower semicontinuous, with explicit
resolvent `(1 + γ)⁻¹ • x`, unique fixed point and global minimizer `0`, a nontrivial displaced
point `v ≠ 0` with `jostResolvent f 1 v ≠ v`, and a jointly firmly nonexpansive resolvent family
for `γ n = (n + 2) / (n + 1)`. -/
theorem exists_jostResolvent_half_norm_sq_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    let f : E → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    TauCeti.IsProper f ∧
      TauCeti.GeodesicallyConvex 0 f ∧
      LowerSemicontinuous f ∧
      (∀ (t : ℝ), 0 < t → ∀ x : E, jostResolvent f t x = (1 + t)⁻¹ • x) ∧
      (∀ (t : ℝ), 0 < t → Function.fixedPoints (jostResolvent f t) = {(0 : E)} ∧
        {x : E | IsMinOn f univ x} = {(0 : E)}) ∧
      (∃ v : E, v ≠ 0 ∧ jostResolvent f 1 v ≠ v) ∧
      (WHyperbolicSpace.ofCATZeroSpace E).IsJointlyFirmlyNonexpansive
        (fun n ↦ jostResolvent f (γ n)) γ := by
  intro f γ
  have hf : TauCeti.IsProper f := TauCeti.isProper_half_norm_sq
  have hconv : TauCeti.GeodesicallyConvex 0 f := geodesicallyConvex_half_norm_sq
  have hlsc : LowerSemicontinuous f := TauCeti.lowerSemicontinuous_half_norm_sq
  have hmin : {x : E | IsMinOn f univ x} = {(0 : E)} := by
    ext x; simp only [mem_ofPred_eq, isMinOn_univ_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx z ↦ ?_⟩
    · have h0 := hx 0
      simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_le_coe_iff] at h0
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])
    · subst hx; simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_le_coe_iff]
      positivity
  have hdisp : ∃ v : E, v ≠ 0 ∧ jostResolvent f 1 v ≠ v := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨v, hv, fun heq ↦ hv ?_⟩
    rw [jostResolvent_half_norm_sq zero_lt_one] at heq
    have hsub : (((1 + 1 : ℝ)⁻¹ - 1 : ℝ) • v) = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact (smul_eq_zero.1 hsub).resolve_left (by norm_num)
  exact ⟨hf, hconv, hlsc, fun t ht x ↦ jostResolvent_half_norm_sq ht x,
    fun t ht ↦ ⟨(fixedPoints_jostResolvent hf hconv hlsc ht).trans hmin, hmin⟩, hdisp,
    isJointlyFirmlyNonexpansive_jostResolvent hf hconv hlsc (fun n ↦ by dsimp only [γ]; positivity)⟩

/-- Sharpness witness (lower semicontinuity is essential for existence): on `ℝ`, the open-ray
indicator `f x = if 0 < x then 0 else ⊤` is proper and $0$-geodesically convex, yet fails lower
semicontinuity and has empty resolvent set `TauCeti.moreauYosidaResolvent f 1 0 = ∅`. -/
theorem exists_empty_moreauYosidaResolvent_of_not_lsc :
    let f : ℝ → EReal := fun x ↦ if 0 < x then (0 : EReal) else ⊤
    TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧
      ¬ LowerSemicontinuous f ∧ TauCeti.moreauYosidaResolvent f 1 0 = ∅ := by
  intro f
  have hf : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ by dsimp only [f]; split_ifs <;> simp, 1, by simp [f]⟩
  have hconv : TauCeti.GeodesicallyConvex 0 f := by
    rw [TauCeti.geodesicallyConvex_def]
    intro x y hx hy
    have hx_pos : 0 < x := by by_contra hle; exact hx (by simp [f, hle])
    have hy_pos : 0 < y := by by_contra hle; exact hy (by simp [f, hle])
    refine ⟨AffineMap.lineMap x y, TauCeti.isGeodesicSegment_lineMap x y,
      TauCeti.convexAlong_def.2 fun t ht ↦ ?_⟩
    have hline_pos : 0 < AffineMap.lineMap x y t := by
      rw [AffineMap.lineMap_apply_ring']
      nlinarith [lt_min hx_pos hy_pos, min_le_left x y, min_le_right x y, ht.1, ht.2]
    have h0 : AffineMap.lineMap x y (0 : ℝ) = x := AffineMap.lineMap_apply_zero x y
    have h1 : AffineMap.lineMap x y (1 : ℝ) = y := AffineMap.lineMap_apply_one x y
    simp only [f, hline_pos, h0, h1, hx_pos, hy_pos, ite_true, mul_zero, add_zero, zero_div,
      zero_mul, EReal.coe_zero, sub_zero, le_rfl]
  have hempty : TauCeti.moreauYosidaResolvent f 1 0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have h1 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent zero_lt_one hy 1
    have hy_top : f y ≠ ⊤ := fun hft ↦ by
      rw [hft, EReal.top_add_coe] at h1
      have hlt : f 1 + ((dist (0 : ℝ) 1 ^ 2 / (2 * (1 : ℝ≥0)) : ℝ) : EReal) < ⊤ := by
        simp only [f, zero_lt_one, ite_true, zero_add]; exact EReal.coe_lt_top _
      exact not_lt_of_ge h1 hlt
    have hy_pos : 0 < y := by by_contra hle; exact hy_top (by simp [f, hle])
    have hhalf := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent zero_lt_one hy (y / 2)
    have hhy : 0 < y / 2 := half_pos hy_pos
    simp only [f, hy_pos, hhy, ite_true, zero_add, NNReal.coe_one, mul_one, Real.dist_eq, zero_sub,
      abs_neg, sq_abs, EReal.coe_le_coe_iff] at hhalf
    nlinarith
  have hnot_lsc : ¬ LowerSemicontinuous f := fun hlsc ↦ by
    obtain ⟨_, hp, -⟩ := existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace hf hconv hlsc
      zero_lt_one 0
    rw [hempty] at hp; exact hp
  exact ⟨hf, hconv, hnot_lsc, hempty⟩

/-- Sharpness witness (geodesic convexity is essential for uniqueness): on `ℝ`, the two-point
indicator `f x = if x = -1 ∨ x = 1 then 0 else ⊤` is proper and lower semicontinuous, yet fails
$0$-geodesic convexity and admits two distinct resolvent points `-1` and `1` in
`TauCeti.moreauYosidaResolvent f 1 0`. -/
theorem exists_nonunique_moreauYosidaResolvent_of_not_convex :
    let f : ℝ → EReal := fun x ↦ if x = -1 ∨ x = 1 then (0 : EReal) else ⊤
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ ¬ TauCeti.GeodesicallyConvex 0 f ∧
      (-1 : ℝ) ∈ TauCeti.moreauYosidaResolvent f 1 0 ∧
      (1 : ℝ) ∈ TauCeti.moreauYosidaResolvent f 1 0 := by
  intro f
  have hf : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ by dsimp only [f]; split_ifs <;> simp, 1, by simp [f]⟩
  have hlsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc_top : c = ⊤
    · subst hc_top; simpa only [Iic_top, preimage_univ] using isClosed_univ
    by_cases hc0 : (0 : EReal) ≤ c
    · have hpre : f ⁻¹' Iic c = ({(-1 : ℝ), (1 : ℝ)} : Set ℝ) := by
        ext x; simp only [mem_preimage, mem_Iic, mem_insert_iff, mem_singleton_iff, f]
        split_ifs with hx
        · exact ⟨fun _ ↦ hx, fun _ ↦ hc0⟩
        · exact ⟨fun h ↦ absurd (top_le_iff.1 h) hc_top, fun h ↦ absurd h hx⟩
      rw [hpre]; exact (toFinite ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)).isClosed
    · have hpre : f ⁻¹' Iic c = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, f]
        split_ifs
        · exact hc0
        · exact fun h ↦ hc_top (top_le_iff.1 h)
      rw [hpre]; exact isClosed_empty
  have hmem : ∀ y : ℝ, y = -1 ∨ y = 1 → y ∈ TauCeti.moreauYosidaResolvent f 1 0 := by
    intro y hy
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one]
    by_cases hz : z = -1 ∨ z = 1
    · simp only [f, hy, hz, ite_true, zero_add, NNReal.coe_one, mul_one, Real.dist_eq, zero_sub,
        abs_neg, sq_abs, EReal.coe_le_coe_iff]
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num
    · simp only [f, hz, ite_false, EReal.top_add_coe, le_top]
  have hneg1 := hmem (-1) (Or.inl rfl)
  have hpos1 := hmem 1 (Or.inr rfl)
  have hnot_conv : ¬ TauCeti.GeodesicallyConvex 0 f := fun hconv ↦ by
    obtain ⟨_, -, huniq⟩ := existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace hf hconv hlsc
      zero_lt_one 0
    have heq : (-1 : ℝ) = 1 := (huniq (-1) hneg1).trans (huniq 1 hpos1).symm
    norm_num at heq
  exact ⟨hf, hlsc, hnot_conv, hneg1, hpos1⟩

end Witnesses

end Metric
