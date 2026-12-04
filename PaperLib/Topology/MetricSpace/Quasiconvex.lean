module

public import PaperLib.Topology.Path.Variation
public import TauCeti.Topology.MetricSpace.GeodesicPath
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic

import Mathlib.Topology.MetricSpace.Completion

/-!
# Quasigeodesics, Quasiconvex Metric Spaces, and Local-to-Global Gluing

This module develops the multiplicative Lipschitz quasiconvexity theory for pseudometric and
metric spaces:

- **Path length splitting and piecewise gluing** (`Path.eVariationOn_Icc_add_Icc`,
  `Path.lipschitzWith_of_partition`, `Path.lipschitzWith_trans`, building on
  `Path.eVariationOn_reparam` and `Path.eVariationOn_subpath` from `TauCeti`): arc length is
  additive across interior points, and finite partition subintervals with a uniform Lipschitz
  bound assemble globally.
- **Quasigeodesics and quasiconvexity** (`Metric.IsQuasigeodesicPath`,
  `Metric.IsQuasiconvexSpaceWith`, `Metric.quasiconvexConst`): a $\lambda$-quasigeodesic path
  ($\lambda \ge 1$) is a $\lambda\,d(\gamma(0), \gamma(1))$-Lipschitz path on `[0, 1]`
  (equivalently bounded by arc length on every subinterval), specializing at $\lambda = 1$ to
  `TauCeti.geodesicPaths` and `TauCeti.IsGeodesicSpace`; constant-speed arclength reparametrization
  identifies $\lambda$-quasiconvexity with joining paths of length $\le \lambda\,d(x, y)$.
- **Local-to-global gluing** (`Metric.IsLocallyLipschitzWith`,
  `Metric.IsLocallyLipschitzWith.lipschitzWith_of_isQuasigeodesicPath`,
  `Metric.IsLocallyLipschitzWith.lipschitzWith_of_isQuasiconvexSpaceWith`): any locally
  $c$-Lipschitz map on a $\lambda$-quasiconvex space is globally $(\lambda c)$-Lipschitz.
- **Diagonal subsequence extraction and compact extensions** (`Metric.IsSeqPrecompact`,
  `Metric.exists_strictMono_forall_cauchySeq_of_countable`,
  `Metric.exists_strictMono_forall_tendsto_of_countable`,
  `Metric.exists_lipschitzWith_extend_of_isCompact_of_dense`): Cantor-style diagonal extraction over
  countable domains into totally bounded or sequentially compact sets, and extension of Lipschitz
  maps from dense subsets into compact targets.
- **Intrinsic metric upgrade** (`Metric.IsMinLengthPath`, `Metric.IsRectifiablyConnected`,
  `Metric.IsMinimallyConnected`): on rectifiably (resp. minimally) connected metric spaces, the
  intrinsic path-length distance turns $(X, d_0)$ into a length (resp. geodesic) metric space.
- **Positive and negative witnesses** on $\mathbb{R}$, $\{0, 1\}$, and $(0, 1) \cup (2, 3)$.

## Main declarations

- `Path.eVariationOn_Icc_add_Icc`, `Path.eVariationOn_constantSpeed_uIcc`,
  `Path.lipschitzWith_of_partition`, `Path.lipschitzWith_trans`.
- `Metric.IsQuasigeodesicPath`, `Metric.isQuasigeodesicPath_iff_eVariationOn_le`,
  `Metric.isQuasigeodesicPath_one_iff_mem_geodesicPaths`,
  `Metric.IsQuasigeodesicPath.constantSpeed_of_eVariationOn_le`,
  `Metric.IsQuasigeodesicPath.of_partition`, `Metric.IsQuasiconvexSpaceWith`,
  `Metric.isQuasiconvexSpaceWith_one_iff_isGeodesicSpace`,
  `Metric.isQuasiconvexSpaceWith_iff_exists_eVariationOn_le`, `Metric.quasiconvexConst`,
  `Metric.quasiconvexConst_eq_one_of_isGeodesicSpace`.
- `Metric.IsLocallyLipschitzWith`, `Metric.isLocallyLipschitzWith_of_lipschitzWith`,
  `Metric.IsLocallyLipschitzWith.lipschitzWith_of_isQuasigeodesicPath`,
  `Metric.IsLocallyLipschitzWith.lipschitzWith_of_isQuasiconvexSpaceWith`.
- `Metric.IsSeqPrecompact`, `Metric.isSeqPrecompact_of_totallyBounded`,
  `Metric.isSeqPrecompact_of_isSeqCompact`,
  `Metric.exists_strictMono_forall_cauchySeq_of_countable`,
  `Metric.exists_strictMono_forall_tendsto_of_countable`,
  `Metric.exists_lipschitzWith_extend_of_isCompact_of_dense`.
- `Metric.IsMinLengthPath`, `Metric.IsRectifiablyConnected`, `Metric.IsMinimallyConnected`,
  `Metric.isMinimallyConnected_of_isGeodesicSpace`,
  `Metric.IsRectifiablyConnected.intrinsicEDist_ne_top`,
  `Metric.IsRectifiablyConnected.toIntrinsicMetricSpace`,
  `Metric.IsRectifiablyConnected.continuous_intrinsic_and_eVariationOn_eq`,
  `Metric.IsRectifiablyConnected.isLengthSpace_intrinsic`,
  `Metric.IsMinimallyConnected.isGeodesicSpace_intrinsic`.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

/-! ### Path Length Splitting and Piecewise Lipschitz Gluing -/

namespace Path

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {x y z : X}

/-- Path length is additive at any interior parameter `c : I`. -/
theorem eVariationOn_Icc_add_Icc (γ : Path x y) (c : I) :
    eVariationOn γ (Icc (0 : I) c) + eVariationOn γ (Icc c 1) = eVariationOn γ univ := by
  have h0c : (0 : I) ≤ c := Subtype.coe_le_coe.mp c.2.1
  have hc1 : c ≤ 1 := Subtype.coe_le_coe.mp c.2.2
  have h := eVariationOn.Icc_add_Icc γ (s := (univ : Set I)) h0c hc1 (mem_univ c)
  simpa only [univ_inter, ← unitInterval.univ_eq_Icc] using h

private lemma lipschitzWith_of_partition_aux {k : ℕ} (γ : Path x y) (t : Fin (k + 1) → I)
    (ht_mono : Monotone t) (L : ℝ≥0)
    (hstep : ∀ i : Fin k, ∀ u ∈ Icc (t i.castSucc) (t i.succ),
      ∀ v ∈ Icc (t i.castSucc) (t i.succ), dist (γ u) (γ v) ≤ (L : ℝ) * dist u v)
    {u v : I} (hu0 : t 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ t (Fin.last k)) :
    dist (γ u) (γ v) ≤ (L : ℝ) * dist u v := by
  induction k generalizing u v with
  | zero =>
    have htu : t 0 = t (Fin.last 0) := rfl
    rw [← htu] at hv1
    have hueq : u = v := le_antisymm huv (hv1.trans hu0)
    simp [hueq]
  | succ n ih =>
    let t' : Fin (n + 1) → I := fun j ↦ t j.castSucc
    have ht'_mono : Monotone t' := fun a b hab ↦ ht_mono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hstep' : ∀ i : Fin n, ∀ u' ∈ Icc (t' i.castSucc) (t' i.succ),
        ∀ v' ∈ Icc (t' i.castSucc) (t' i.succ),
          dist (γ u') (γ v') ≤ (L : ℝ) * dist u' v' :=
      fun i ↦ hstep i.castSucc
    let mid : I := t (Fin.last n).castSucc
    have hmid_eq : mid = t' (Fin.last n) := rfl
    rcases le_total v mid with hvm | hmv
    · exact ih t' ht'_mono hstep' hu0 huv (hmid_eq ▸ hvm)
    · rcases le_total mid u with hmu | hum
      · have hv1' : v ≤ t (Fin.last n).succ := by simpa only [Fin.succ_last] using hv1
        exact hstep (Fin.last n) u ⟨hmu, huv.trans hv1'⟩ v ⟨hmu.trans huv, hv1'⟩
      · have h1 := ih t' ht'_mono hstep' hu0 hum (hmid_eq ▸ le_rfl)
        have hv1' : v ≤ t (Fin.last n).succ := by simpa only [Fin.succ_last] using hv1
        have h2 := hstep (Fin.last n) mid ⟨le_rfl, ht_mono (Fin.castSucc_le_succ _)⟩
          v ⟨hmv, hv1'⟩
        have hdu : dist u mid = (mid : ℝ) - u := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hum))]
        have hdv : dist mid v = (v : ℝ) - mid := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hmv))]
        have huv_d : dist u v = (v : ℝ) - u := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr huv))]
        calc
          dist (γ u) (γ v) ≤ dist (γ u) (γ mid) + dist (γ mid) (γ v) := dist_triangle _ _ _
          _ ≤ (L : ℝ) * dist u mid + (L : ℝ) * dist mid v := add_le_add h1 h2
          _ = (L : ℝ) * dist u v := by rw [hdu, hdv, huv_d]; ring

/-- Piecewise Lipschitz gluing along a monotone partition of `I`: if `γ` is `L`-Lipschitz on
every partition subinterval `[t i, t (i + 1)]`, then `γ` is globally `L`-Lipschitz on `I`. -/
theorem lipschitzWith_of_partition {k : ℕ} (γ : Path x y) (t : Fin (k + 1) → I)
    (ht0 : t 0 = 0) (htk : t (Fin.last k) = 1) (ht_mono : Monotone t) (L : ℝ≥0)
    (hstep : ∀ i : Fin k, ∀ u ∈ Icc (t i.castSucc) (t i.succ),
      ∀ v ∈ Icc (t i.castSucc) (t i.succ), dist (γ u) (γ v) ≤ (L : ℝ) * dist u v) :
    LipschitzWith L γ := by
  refine LipschitzWith.of_dist_le_mul (f := ⇑γ) fun u v ↦ ?_
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, dist_comm u v]
    exact this v u (le_of_not_ge huv)
  exact lipschitzWith_of_partition_aux γ t ht_mono L hstep
    (ht0 ▸ Subtype.coe_le_coe.mp u.2.1) huv (htk ▸ Subtype.coe_le_coe.mp v.2.2)

/-- Concatenating a `K₁`-Lipschitz path and a `K₂`-Lipschitz path yields a
`2 * max K₁ K₂`-Lipschitz path. -/
theorem lipschitzWith_trans {γ₁ : Path x z} {γ₂ : Path z y} {K₁ K₂ : ℝ≥0}
    (h₁ : LipschitzWith K₁ γ₁) (h₂ : LipschitzWith K₂ γ₂) :
    LipschitzWith (2 * max K₁ K₂) (γ₁.trans γ₂) := by
  let t : Fin 3 → I := ![0, ⟨1 / 2, by norm_num, by norm_num⟩, 1]
  have ht0 : t 0 = 0 := rfl
  have ht2 : t (Fin.last 2) = 1 := rfl
  have ht01 : t 0 ≤ t 1 := by rw [← Subtype.coe_le_coe]; simp [t]
  have ht12 : t 1 ≤ t 2 := by rw [← Subtype.coe_le_coe]; simp [t]; norm_num
  have ht_mono : Monotone t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact absurd hij (by decide) | exact ht01 | exact ht12 |
        exact ht01.trans ht12
  refine lipschitzWith_of_partition (γ₁.trans γ₂) t ht0 ht2 ht_mono (2 * max K₁ K₂)
    fun i u hu v hv ↦ ?_
  fin_cases i
  · have hu' : (u : ℝ) ≤ 1 / 2 := hu.2
    have hv' : (v : ℝ) ≤ 1 / 2 := hv.2
    let u' : I := ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩
    let v' : I := ⟨2 * (v : ℝ), by linarith [v.2.1], by linarith⟩
    rw [← (γ₁.trans γ₂).extend_extends' u, ← (γ₁.trans γ₂).extend_extends' v,
      γ₁.extend_trans_of_le_half γ₂ hu', γ₁.extend_trans_of_le_half γ₂ hv',
      γ₁.extend_extends' u', γ₁.extend_extends' v']
    have hbound := h₁.dist_le_mul u' v'
    have hduv : dist u' v' = 2 * dist u v := by
      simp [u', v', Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    rw [hduv] at hbound
    have hK : (K₁ : ℝ) ≤ max (K₁ : ℝ) K₂ := le_max_left _ _
    have hd : 0 ≤ dist u v := dist_nonneg
    push_cast
    nlinarith
  · have hu' : 1 / 2 ≤ (u : ℝ) := hu.1
    have hv' : 1 / 2 ≤ (v : ℝ) := hv.1
    let u' : I := ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩
    let v' : I := ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.2.2]⟩
    rw [← (γ₁.trans γ₂).extend_extends' u, ← (γ₁.trans γ₂).extend_extends' v,
      γ₁.extend_trans_of_half_le γ₂ hu', γ₁.extend_trans_of_half_le γ₂ hv',
      γ₂.extend_extends' u', γ₂.extend_extends' v']
    have hbound := h₂.dist_le_mul u' v'
    have hduv : dist u' v' = 2 * dist u v := by
      rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
      rw [show (u' : ℝ) - v' = 2 * ((u : ℝ) - v) by simp [u', v']; ring, abs_mul,
        abs_of_pos two_pos]
    rw [hduv] at hbound
    have hK : (K₂ : ℝ) ≤ max (K₁ : ℝ) K₂ := le_max_right _ _
    have hd : 0 ≤ dist u v := dist_nonneg
    push_cast
    nlinarith

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {x y : X}

/-- For a rectifiable path `γ`, the constant-speed arclength reparametrization satisfies
`ℓ((γ.constantSpeed hγ)|_{[s, t]}) = ℓ(γ.constantSpeed hγ) * |s - t|` on every subinterval. -/
theorem eVariationOn_constantSpeed_uIcc (γ : Path x y) (hγ : BoundedVariationOn γ univ)
    (s t : I) :
    (eVariationOn (γ.constantSpeed hγ) (uIcc s t)).toReal =
      (eVariationOn (γ.constantSpeed hγ) univ).toReal * |(s : ℝ) - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [uIcc_comm, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  rw [uIcc_of_le hst, γ.eVariationOn_constantSpeed_Icc hγ hst, γ.eVariationOn_constantSpeed hγ,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))
      ENNReal.toReal_nonneg),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst))]
  ring

end Metric

end Path

/-! ### Quasigeodesic Paths and Quasiconvex Metric Spaces -/

namespace Metric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- A continuous path `γ : C(I, X)` is a `λ`-quasigeodesic path (with `1 ≤ λ`) if it is
`λ * dist (γ 0) (γ 1)`-Lipschitz on `[0, 1]`. -/
def IsQuasigeodesicPath (lam : ℝ) (γ : C(I, X)) : Prop :=
  1 ≤ lam ∧ ∀ s t : I, dist (γ s) (γ t) ≤ lam * dist (γ 0) (γ 1) * |(s : ℝ) - t|

/-- Definitional unfolding of `Metric.IsQuasigeodesicPath`. -/
theorem isQuasigeodesicPath_def (lam : ℝ) (γ : C(I, X)) :
    IsQuasigeodesicPath lam γ =
      (1 ≤ lam ∧ ∀ s t : I, dist (γ s) (γ t) ≤ lam * dist (γ 0) (γ 1) * |(s : ℝ) - t|) := rfl

@[simp, grind =] theorem isQuasigeodesicPath_iff {lam : ℝ} {γ : C(I, X)} :
    IsQuasigeodesicPath lam γ ↔
      1 ≤ lam ∧ ∀ s t : I, dist (γ s) (γ t) ≤ lam * dist (γ 0) (γ 1) * |(s : ℝ) - t| := Iff.rfl

/-- Lower bound `1 ≤ lam` for any `λ`-quasigeodesic path. -/
theorem IsQuasigeodesicPath.one_le {lam : ℝ} {γ : C(I, X)} (h : IsQuasigeodesicPath lam γ) :
    1 ≤ lam := h.1

/-- Strict positivity `0 < lam` for any `λ`-quasigeodesic path. -/
theorem IsQuasigeodesicPath.pos {lam : ℝ} {γ : C(I, X)} (h : IsQuasigeodesicPath lam γ) :
    0 < lam := zero_lt_one.trans_le h.1

/-- Pointwise Lipschitz distance bound of a `λ`-quasigeodesic path. -/
theorem IsQuasigeodesicPath.dist_le {lam : ℝ} {γ : C(I, X)} (h : IsQuasigeodesicPath lam γ)
    (s t : I) : dist (γ s) (γ t) ≤ lam * dist (γ 0) (γ 1) * |(s : ℝ) - t| :=
  h.2 s t

/-- A `λ`-quasigeodesic path is `LipschitzWith (Real.toNNReal (lam * dist (γ 0) (γ 1)))`. -/
theorem IsQuasigeodesicPath.lipschitzWith {lam : ℝ} {γ : C(I, X)}
    (h : IsQuasigeodesicPath lam γ) :
    LipschitzWith (Real.toNNReal (lam * dist (γ 0) (γ 1))) γ := by
  refine LipschitzWith.of_dist_le' fun s t ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  exact h.dist_le s t

/-- Monotonicity of `Metric.IsQuasigeodesicPath` in `lam`. -/
theorem IsQuasigeodesicPath.mono {lam lam' : ℝ} {γ : C(I, X)} (h : IsQuasigeodesicPath lam γ)
    (hle : lam ≤ lam') : IsQuasigeodesicPath lam' γ :=
  ⟨h.one_le.trans hle, fun s t ↦ (h.dist_le s t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle dist_nonneg) (abs_nonneg _))⟩

/-- Arc-length bound over an arbitrary subinterval `Set.uIcc s t` along a `λ`-quasigeodesic. -/
theorem IsQuasigeodesicPath.eVariationOn_le {lam : ℝ} {γ : C(I, X)}
    (h : IsQuasigeodesicPath lam γ) (s t : I) :
    eVariationOn γ (uIcc s t) ≤ ENNReal.ofReal (lam * dist (γ 0) (γ 1) * |(s : ℝ) - t|) := by
  let p : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  have hsub : LipschitzWith (Real.toNNReal (lam * dist (γ 0) (γ 1) * |(s : ℝ) - t|))
      (p.subpath s t) := by
    refine LipschitzWith.of_dist_le' fun u v ↦ ?_
    have hc : |(Icc.convexComb s t u : ℝ) - Icc.convexComb s t v| =
        |(s : ℝ) - t| * dist u v := by
      have hdiff : (Icc.convexComb s t u : ℝ) - Icc.convexComb s t v =
          ((t : ℝ) - s) * ((u : ℝ) - v) := by
        simp only [Icc.coe_convexComb]
        ring
      rw [hdiff, abs_mul, abs_sub_comm (t : ℝ) s, Subtype.dist_eq, Real.dist_eq]
    have hd := h.dist_le (Icc.convexComb s t u) (Icc.convexComb s t v)
    rw [hc] at hd
    calc
      dist (p.subpath s t u) (p.subpath s t v)
        ≤ lam * dist (γ 0) (γ 1) * (|(s : ℝ) - t| * dist u v) := hd
      _ = lam * dist (γ 0) (γ 1) * |(s : ℝ) - t| * dist u v := by ring
  have hle := hsub.eVariationOn_path_le
  rw [Path.eVariationOn_subpath] at hle
  exact hle

/-- A continuous path on `I` is a `λ`-quasigeodesic (for `1 ≤ lam`) iff its arc length on every
subinterval `Set.uIcc s t` is at most `λ * dist (γ 0) (γ 1) * |s - t|`. -/
theorem isQuasigeodesicPath_iff_eVariationOn_le {lam : ℝ} (hlam : 1 ≤ lam) {γ : C(I, X)} :
    IsQuasigeodesicPath lam γ ↔
      ∀ s t : I, eVariationOn γ (uIcc s t) ≤
        ENNReal.ofReal (lam * dist (γ 0) (γ 1) * |(s : ℝ) - t|) := by
  refine ⟨fun h ↦ h.eVariationOn_le, fun h ↦ ⟨hlam, fun s t ↦ ?_⟩⟩
  have hed : edist (γ s) (γ t) ≤ eVariationOn γ (uIcc s t) :=
    eVariationOn.edist_le γ left_mem_uIcc right_mem_uIcc
  have hle := hed.trans (h s t)
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff] at hle
  · exact hle
  · exact mul_nonneg (mul_nonneg (zero_le_one.trans hlam) dist_nonneg) (abs_nonneg _)

/-- Reversing parameter orientation preserves `Metric.IsQuasigeodesicPath`. -/
theorem IsQuasigeodesicPath.symm {lam : ℝ} {γ : C(I, X)} (h : IsQuasigeodesicPath lam γ) :
    IsQuasigeodesicPath lam (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  refine ⟨h.1, fun s t ↦ ?_⟩
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitInterval.symm_zero,
    unitInterval.symm_one]
  rw [dist_comm (γ 1) (γ 0)]
  simpa only [unitInterval.coe_symm_eq, sub_sub_sub_cancel_left, abs_sub_comm] using
    h.dist_le (unitInterval.symm s) (unitInterval.symm t)

/-- Post-composing a `λ`-quasigeodesic path with an isometry yields a `λ`-quasigeodesic path. -/
theorem IsQuasigeodesicPath.comp_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) {lam : ℝ} {γ : C(I, X)} (h : IsQuasigeodesicPath lam γ) :
    IsQuasigeodesicPath lam ((⟨f, hf.continuous⟩ : C(X, Y)).comp γ) :=
  ⟨h.1, fun s t ↦ by
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hf.dist_eq] using h.dist_le s t⟩

/-- Equivalence between `1`-quasigeodesic paths and `TauCeti.geodesicPaths`. -/
theorem isQuasigeodesicPath_one_iff_mem_geodesicPaths {γ : C(I, X)} :
    IsQuasigeodesicPath 1 γ ↔ γ ∈ TauCeti.geodesicPaths X := by
  constructor
  · intro h
    rw [TauCeti.mem_geodesicPaths_iff_isGeodesicSegment]
    refine TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp) fun s hs t ht hst ↦ ?_
    simpa only [IccExtend_of_mem zero_le_one γ hs, IccExtend_of_mem zero_le_one γ ht, one_mul,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, mul_comm (dist (γ 0) (γ 1))] using
      h.dist_le ⟨s, hs⟩ ⟨t, ht⟩
  · intro h
    rw [TauCeti.mem_geodesicPaths_iff] at h
    refine ⟨le_rfl, fun s t ↦ ?_⟩
    rw [one_mul, h s t, mul_comm]

private lemma fin_telescope_dist_le {k : ℕ} (f : Fin (k + 1) → X) :
    dist (f 0) (f (Fin.last k)) ≤ ∑ i : Fin k, dist (f i.castSucc) (f i.succ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have htri := dist_triangle (f 0) (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))
    have hih := ih (fun j : Fin (n + 1) ↦ f j.castSucc)
    change dist (f 0) (f (Fin.last n).castSucc) ≤
      ∑ i : Fin n, dist (f i.castSucc.castSucc) (f i.succ.castSucc) at hih
    have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcast]
    exact htri.trans (add_le_add hih (by simp [Fin.succ_last]))

private lemma fin_sum_coe_sub {k : ℕ} (t : Fin (k + 1) → I) :
    ∑ i : Fin k, ((t i.succ : ℝ) - t i.castSucc) = (t (Fin.last k) : ℝ) - t 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j : Fin (n + 1) ↦ t j.castSucc)
    have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcast] at hih ⊢
    rw [hih]
    simp [Fin.succ_last]

/-- Piecewise quasigeodesic gluing along a strictly monotone partition of `I` (division-free). -/
theorem IsQuasigeodesicPath.of_partition {k : ℕ} {t : Fin (k + 1) → I} (ht0 : t 0 = 0)
    (htk : t (Fin.last k) = 1) (ht_strict : StrictMono t) {lam : Fin k → ℝ}
    {M : ℝ} (hM1 : 1 ≤ M) {γ : C(I, X)}
    (hsub : ∀ i : Fin k, IsQuasigeodesicPath (lam i)
      ⟨γ ∘ Icc.convexComb (t i.castSucc) (t i.succ),
        γ.continuous.comp (Icc.continuous_convexComb _ _)⟩)
    (hbound : ∀ i : Fin k, lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) ≤
      M * dist (γ 0) (γ 1) * ((t i.succ : ℝ) - t i.castSucc)) :
    IsQuasigeodesicPath M γ := by
  refine ⟨hM1, fun s t' ↦ ?_⟩
  let p : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  let L : ℝ≥0 := Real.toNNReal (M * dist (γ 0) (γ 1))
  have hLcoe : (L : ℝ) = M * dist (γ 0) (γ 1) :=
    Real.coe_toNNReal _ (mul_nonneg (zero_le_one.trans hM1) dist_nonneg)
  have hlip : LipschitzWith L p := by
    refine Path.lipschitzWith_of_partition p t ht0 htk ht_strict.monotone L fun i u hu v hv ↦ ?_
    have hlt : (t i.castSucc : ℝ) < t i.succ := ht_strict (Fin.castSucc_lt_succ)
    have hpos : 0 < (t i.succ : ℝ) - t i.castSucc := sub_pos.mpr hlt
    have hu_mem : u ∈ Icc (t i.castSucc) (t i.succ) := hu
    have hv_mem : v ∈ Icc (t i.castSucc) (t i.succ) := hv
    let su : I := ⟨((u : ℝ) - (t i.castSucc : ℝ)) / ((t i.succ : ℝ) - (t i.castSucc : ℝ)),
      div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu_mem.1)) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr hu_mem.2) _)⟩
    let sv : I := ⟨((v : ℝ) - (t i.castSucc : ℝ)) / ((t i.succ : ℝ) - (t i.castSucc : ℝ)),
      div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv_mem.1)) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr hv_mem.2) _)⟩
    have hueq : u = Icc.convexComb (t i.castSucc) (t i.succ) su :=
      Icc.eq_convexComb hu_mem.1 hu_mem.2
    have hveq : v = Icc.convexComb (t i.castSucc) (t i.succ) sv :=
      Icc.eq_convexComb hv_mem.1 hv_mem.2
    have hsub_dist : |(su : ℝ) - sv| = dist u v / ((t i.succ : ℝ) - t i.castSucc) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hdiff : (su : ℝ) - sv = ((u : ℝ) - v) / ((t i.succ : ℝ) - t i.castSucc) := by
        simp only [su, sv]
        ring
      rw [hdiff, abs_div, abs_of_pos hpos]
    have hseg := (hsub i).dist_le su sv
    simp only [ContinuousMap.coe_mk, Function.comp_apply, Icc.convexComb_zero,
      Icc.convexComb_one, ← hueq, ← hveq] at hseg
    rw [hsub_dist] at hseg
    have hbi := div_le_div_of_nonneg_right (hbound i) hpos.le
    rw [mul_div_cancel_right₀ _ hpos.ne'] at hbi
    calc
      dist (p u) (p v)
        ≤ lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) *
            (dist u v / ((t i.succ : ℝ) - t i.castSucc)) := hseg
      _ = (lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) / ((t i.succ : ℝ) - t i.castSucc)) *
            dist u v := by ring
      _ ≤ (L : ℝ) * dist u v := by
        rw [hLcoe]
        exact mul_le_mul_of_nonneg_right hbi dist_nonneg
  have hst' := hlip.dist_le_mul s t'
  rw [hLcoe, Subtype.dist_eq, Real.dist_eq] at hst'
  exact hst'

/-- Piecewise quasigeodesic gluing along a strictly monotone partition with positive endpoint
distance, taking the supremum over subinterval stretch ratios. -/
theorem IsQuasigeodesicPath.of_partition_div {k : ℕ} (hk : 0 < k) {t : Fin (k + 1) → I}
    (ht0 : t 0 = 0) (htk : t (Fin.last k) = 1) (ht_strict : StrictMono t) {lam : Fin k → ℝ}
    {γ : C(I, X)} (hdist : 0 < dist (γ 0) (γ 1))
    (hsub : ∀ i : Fin k, IsQuasigeodesicPath (lam i)
      ⟨γ ∘ Icc.convexComb (t i.castSucc) (t i.succ),
        γ.continuous.comp (Icc.continuous_convexComb _ _)⟩) :
    IsQuasigeodesicPath
      ((Finset.univ : Finset (Fin k)).sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun i ↦ lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) /
          (((t i.succ : ℝ) - t i.castSucc) * dist (γ 0) (γ 1))) γ := by
  let f : Fin k → ℝ := fun i ↦ lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) /
    (((t i.succ : ℝ) - t i.castSucc) * dist (γ 0) (γ 1))
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f
  have hle_M : ∀ i : Fin k, f i ≤ M := fun i ↦ Finset.le_sup' f (Finset.mem_univ i)
  have hbound : ∀ i : Fin k, lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) ≤
      M * dist (γ 0) (γ 1) * ((t i.succ : ℝ) - t i.castSucc) := by
    intro i
    have hpos : 0 < ((t i.succ : ℝ) - t i.castSucc) * dist (γ 0) (γ 1) :=
      mul_pos (sub_pos.mpr (ht_strict (Fin.castSucc_lt_succ))) hdist
    have hmul := (div_le_iff₀ hpos).mp (hle_M i)
    linarith
  have hM1 : 1 ≤ M := by
    have htel := fin_telescope_dist_le (fun j : Fin (k + 1) ↦ γ (t j))
    rw [ht0, htk] at htel
    have hsum1 : dist (γ 0) (γ 1) ≤
        ∑ i : Fin k, lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) := by
      refine htel.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact le_mul_of_one_le_left dist_nonneg (hsub i).one_le
    have hsum2 : ∑ i : Fin k, lam i * dist (γ (t i.castSucc)) (γ (t i.succ)) ≤
        ∑ i : Fin k, M * dist (γ 0) (γ 1) * ((t i.succ : ℝ) - t i.castSucc) :=
      Finset.sum_le_sum fun i _ ↦ hbound i
    have hsum3 : ∑ i : Fin k, M * dist (γ 0) (γ 1) * ((t i.succ : ℝ) - t i.castSucc) =
        M * dist (γ 0) (γ 1) := by
      rw [← Finset.mul_sum, fin_sum_coe_sub, ht0, htk, Icc.coe_one, Icc.coe_zero, sub_zero,
        mul_one]
    have htot : 1 * dist (γ 0) (γ 1) ≤ M * dist (γ 0) (γ 1) := by
      simpa only [one_mul] using hsum1.trans (hsum2.trans_eq hsum3)
    exact le_of_mul_le_mul_right htot hdist
  exact IsQuasigeodesicPath.of_partition ht0 htk ht_strict hM1 hsub hbound

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {x y : X}

/-- On a metric space, if `γ : Path x y` has finite length `≤ λ * dist x y` (`1 ≤ λ`), then its
constant-speed arclength reparametrization is a `λ`-quasigeodesic path from `x` to `y`. -/
theorem IsQuasigeodesicPath.constantSpeed_of_eVariationOn_le {lam : ℝ} (hlam : 1 ≤ lam)
    (γ : Path x y) (hγ : eVariationOn γ univ ≤ ENNReal.ofReal (lam * dist x y)) :
    IsQuasigeodesicPath lam
      ((γ.constantSpeed (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ :
        BoundedVariationOn γ univ) : Path x y) : C(I, X)) := by
  have hBV : BoundedVariationOn γ univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ
  have hlen : (eVariationOn γ univ).toReal ≤ lam * dist x y := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hlam) dist_nonneg)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hγ
  refine ⟨hlam, fun s t ↦ ?_⟩
  change dist (γ.constantSpeed hBV s) (γ.constantSpeed hBV t) ≤
    lam * dist (γ.constantSpeed hBV 0) (γ.constantSpeed hBV 1) * |(s : ℝ) - t|
  rw [(γ.constantSpeed hBV).source, (γ.constantSpeed hBV).target]
  exact (γ.dist_constantSpeed_le hBV s t).trans
    (mul_le_mul_of_nonneg_right hlen (abs_nonneg _))

/-- A constant-speed rectifiable path `γ` on `I` is a `λ`-quasigeodesic iff its total variation
is at most `λ * dist (γ 0) (γ 1)`. -/
theorem isQuasigeodesicPath_iff_eVariationOn_univ_le_of_constantSpeed {lam : ℝ} (hlam : 1 ≤ lam)
    {γ : C(I, X)} (hBV : eVariationOn γ univ ≠ ⊤)
    (hcs : ∀ s t : I, (eVariationOn γ (uIcc s t)).toReal =
      (eVariationOn γ univ).toReal * |(s : ℝ) - t|) :
    IsQuasigeodesicPath lam γ ↔ eVariationOn γ univ ≤ ENNReal.ofReal (lam * dist (γ 0) (γ 1)) := by
  constructor
  · intro h
    simpa only [uIcc_of_le (zero_le_one : (0 : I) ≤ 1), ← unitInterval.univ_eq_Icc,
      Icc.coe_zero, Icc.coe_one, zero_sub, abs_neg, abs_one, mul_one] using
      h.eVariationOn_le 0 1
  · intro hlen
    rw [isQuasigeodesicPath_iff_eVariationOn_le hlam]
    intro s t
    have hfin : eVariationOn γ (uIcc s t) ≠ ⊤ :=
      ne_top_of_le_ne_top hBV (eVariationOn.mono γ (subset_univ _))
    rw [← ENNReal.ofReal_toReal hfin, hcs s t]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hlam) dist_nonneg)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen

/-- A constant-speed rectifiable path `γ` on `I` belongs to `TauCeti.geodesicPaths X` iff its total
variation equals `edist (γ 0) (γ 1)`. -/
theorem mem_geodesicPaths_iff_eVariationOn_univ_eq_of_constantSpeed {γ : C(I, X)}
    (hBV : eVariationOn γ univ ≠ ⊤)
    (hcs : ∀ s t : I, (eVariationOn γ (uIcc s t)).toReal =
      (eVariationOn γ univ).toReal * |(s : ℝ) - t|) :
    γ ∈ TauCeti.geodesicPaths X ↔ eVariationOn γ univ = edist (γ 0) (γ 1) := by
  rw [← isQuasigeodesicPath_one_iff_mem_geodesicPaths,
    isQuasigeodesicPath_iff_eVariationOn_univ_le_of_constantSpeed le_rfl hBV hcs,
    one_mul, ← edist_dist]
  exact ⟨fun h ↦ le_antisymm h (eVariationOn.edist_le γ (mem_univ 0) (mem_univ 1)), le_of_eq⟩

end Metric

section QuasiconvexSpace

/-- A pseudometric space `(X, d)` is `λ`-quasiconvex (with `1 ≤ λ`) if every pair of points is
joined by a `λ`-quasigeodesic path on `I`. -/
class IsQuasiconvexSpaceWith (lam : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Lower bound `1 ≤ lam`. -/
  one_le : 1 ≤ lam
  /-- Existence of a `λ`-quasigeodesic path between any two points. -/
  exists_isQuasigeodesicPath : ∀ x y : X, ∃ γ : C(I, X),
    γ 0 = x ∧ γ 1 = y ∧ IsQuasigeodesicPath lam γ

/-- Unfolding characterization of `Metric.IsQuasiconvexSpaceWith`. -/
theorem isQuasiconvexSpaceWith_iff {lam : ℝ} {X : Type*} [PseudoMetricSpace X] :
    IsQuasiconvexSpaceWith lam X ↔
      1 ≤ lam ∧ ∀ x y : X, ∃ γ : C(I, X), γ 0 = x ∧ γ 1 = y ∧ IsQuasigeodesicPath lam γ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Monotonicity of `Metric.IsQuasiconvexSpaceWith` in `lam`. -/
theorem IsQuasiconvexSpaceWith.mono {lam lam' : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsQuasiconvexSpaceWith lam X) (hle : lam ≤ lam') : IsQuasiconvexSpaceWith lam' X where
  one_le := h.one_le.trans hle
  exists_isQuasigeodesicPath x y := by
    obtain ⟨γ, h0, h1, hγ⟩ := h.exists_isQuasigeodesicPath x y
    exact ⟨γ, h0, h1, hγ.mono hle⟩

/-- Isometric equivalence preserves `Metric.IsQuasiconvexSpaceWith`. -/
theorem IsQuasiconvexSpaceWith.of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {lam : ℝ} (h : IsQuasiconvexSpaceWith lam X) (e : X ≃ᵢ Y) :
    IsQuasiconvexSpaceWith lam Y where
  one_le := h.one_le
  exists_isQuasigeodesicPath y₁ y₂ := by
    obtain ⟨γ, h0, h1, hγ⟩ := h.exists_isQuasigeodesicPath (e.symm y₁) (e.symm y₂)
    exact ⟨(⟨e, e.continuous⟩ : C(X, Y)).comp γ, by simpa using congrArg e h0,
      by simpa using congrArg e h1, hγ.comp_isometry e.isometry⟩

/-- `1`-quasiconvexity is equivalent to `TauCeti.IsGeodesicSpace`. -/
@[simp, grind =] theorem isQuasiconvexSpaceWith_one_iff_isGeodesicSpace {X : Type*}
    [PseudoMetricSpace X] :
    IsQuasiconvexSpaceWith 1 X ↔ TauCeti.IsGeodesicSpace X := by
  rw [TauCeti.isGeodesicSpace_iff_exists_mem_geodesicPaths]
  constructor
  · intro h x y
    obtain ⟨γ, h0, h1, hγ⟩ := h.exists_isQuasigeodesicPath x y
    exact ⟨γ, isQuasigeodesicPath_one_iff_mem_geodesicPaths.mp hγ, h0, h1⟩
  · intro h
    refine ⟨le_rfl, fun x y ↦ ?_⟩
    obtain ⟨γ, hγ, h0, h1⟩ := h x y
    exact ⟨γ, h0, h1, isQuasigeodesicPath_one_iff_mem_geodesicPaths.mpr hγ⟩

/-- On a metric space, for `1 ≤ λ`, `λ`-quasiconvexity is equivalent to every pair `x, y` being
joined by a path of total variation at most `λ * dist x y`. -/
theorem isQuasiconvexSpaceWith_iff_exists_eVariationOn_le {lam : ℝ} {X : Type*} [MetricSpace X]
    (hlam : 1 ≤ lam) :
    IsQuasiconvexSpaceWith lam X ↔
      ∀ x y : X, ∃ γ : Path x y, eVariationOn γ univ ≤ ENNReal.ofReal (lam * dist x y) := by
  constructor
  · intro h x y
    obtain ⟨γ, h0, h1, hγ⟩ := h.exists_isQuasigeodesicPath x y
    refine ⟨⟨γ, h0, h1⟩, ?_⟩
    have hvar := hγ.eVariationOn_le 0 1
    rw [h0, h1, uIcc_of_le (zero_le_one : (0 : I) ≤ 1), ← unitInterval.univ_eq_Icc,
      Icc.coe_zero, Icc.coe_one, zero_sub, abs_neg, abs_one, mul_one] at hvar
    exact hvar
  · intro h
    refine ⟨hlam, fun x y ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := h x y
    have hBV : BoundedVariationOn γ univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hγ
    let c := γ.constantSpeed hBV
    exact ⟨c, c.source, c.target, IsQuasigeodesicPath.constantSpeed_of_eVariationOn_le hlam γ hγ⟩

/-- The extended-real quasiconvexity constant `α(X) ∈ [1, ∞]` of a pseudometric space `X`. -/
noncomputable def quasiconvexConst (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (lam : ℝ) (_ : IsQuasiconvexSpaceWith lam X), ENNReal.ofReal lam

/-- Definitional unfolding of `Metric.quasiconvexConst`. -/
theorem quasiconvexConst_def (X : Type*) [PseudoMetricSpace X] :
    quasiconvexConst X = ⨅ (lam : ℝ) (_ : IsQuasiconvexSpaceWith lam X), ENNReal.ofReal lam :=
  rfl

/-- Every pseudometric space has quasiconvexity constant at least `1`. -/
theorem one_le_quasiconvexConst (X : Type*) [PseudoMetricSpace X] : 1 ≤ quasiconvexConst X := by
  refine le_iInf₂ fun lam h ↦ ?_
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h.one_le

/-- If `X` is `λ`-quasiconvex, then `quasiconvexConst X ≤ ENNReal.ofReal lam`. -/
theorem quasiconvexConst_le_of_isQuasiconvexSpaceWith (X : Type*) [PseudoMetricSpace X]
    {lam : ℝ} (h : IsQuasiconvexSpaceWith lam X) :
    quasiconvexConst X ≤ ENNReal.ofReal lam :=
  iInf₂_le lam h

/-- Every geodesic space has quasiconvexity constant `1`. -/
theorem quasiconvexConst_eq_one_of_isGeodesicSpace (X : Type*) [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] : quasiconvexConst X = 1 :=
  le_antisymm
    (by
      have h1 : IsQuasiconvexSpaceWith 1 X :=
        isQuasiconvexSpaceWith_one_iff_isGeodesicSpace.mpr inferInstance
      simpa only [ENNReal.ofReal_one] using
        quasiconvexConst_le_of_isQuasiconvexSpaceWith X (h := h1))
    (one_le_quasiconvexConst X)

/-- Lower-bound characterization of `Metric.quasiconvexConst`. -/
theorem le_quasiconvexConst_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ≥0∞} :
    r ≤ quasiconvexConst X ↔ ∀ lam : ℝ, IsQuasiconvexSpaceWith lam X → r ≤ ENNReal.ofReal lam :=
  le_iInf₂_iff

/-- `quasiconvexConst X = ⊤` iff `X` fails to be `λ`-quasiconvex for every `lam : ℝ`. -/
theorem quasiconvexConst_eq_top_iff {X : Type*} [PseudoMetricSpace X] :
    quasiconvexConst X = ⊤ ↔ ∀ lam : ℝ, ¬ IsQuasiconvexSpaceWith lam X := by
  constructor
  · intro htop lam h
    have hle := (quasiconvexConst_le_of_isQuasiconvexSpaceWith X (h := h)).trans_lt
      ENNReal.ofReal_lt_top
    rw [htop] at hle
    exact lt_irrefl _ hle
  · intro hno
    exact le_antisymm le_top (le_quasiconvexConst_iff.mpr fun lam h ↦ False.elim (hno lam h))

/-- Isometric equivalence preserves `Metric.quasiconvexConst`. -/
theorem IsometryEquiv.quasiconvexConst_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    quasiconvexConst X = quasiconvexConst Y := by
  refine le_antisymm (le_iInf₂ fun lam hY ↦ ?_) (le_iInf₂ fun lam hX ↦ ?_)
  · exact iInf₂_le lam (hY.of_isometryEquiv e.symm)
  · exact iInf₂_le lam (hX.of_isometryEquiv e)

end QuasiconvexSpace

/-! ### Locally Lipschitz Maps and the Gluing Lemma -/

section LocallyLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` between pseudometric spaces is locally `c`-Lipschitz (`0 ≤ c`) if every
point `x : X` admits an open ball `Metric.ball x r` (`r > 0`) on which
`dist (f x) (f z) ≤ c * dist x z`. -/
def IsLocallyLipschitzWith (c : ℝ) (f : X → Y) : Prop :=
  0 ≤ c ∧ ∀ x : X, ∃ r > 0, ∀ z ∈ Metric.ball x r, dist (f x) (f z) ≤ c * dist x z

/-- Definitional unfolding of `Metric.IsLocallyLipschitzWith`. -/
theorem isLocallyLipschitzWith_def (c : ℝ) (f : X → Y) :
    IsLocallyLipschitzWith c f =
      (0 ≤ c ∧ ∀ x : X, ∃ r > 0, ∀ z ∈ Metric.ball x r, dist (f x) (f z) ≤ c * dist x z) :=
  rfl

@[simp, grind =] theorem isLocallyLipschitzWith_iff {c : ℝ} {f : X → Y} :
    IsLocallyLipschitzWith c f ↔
      0 ≤ c ∧ ∀ x : X, ∃ r > 0, ∀ z ∈ Metric.ball x r, dist (f x) (f z) ≤ c * dist x z :=
  Iff.rfl

/-- Every globally `c`-Lipschitz map (`c : ℝ≥0`) is locally `(c : ℝ)`-Lipschitz. -/
theorem isLocallyLipschitzWith_of_lipschitzWith {c : ℝ≥0} {f : X → Y} (hf : LipschitzWith c f) :
    IsLocallyLipschitzWith (c : ℝ) f :=
  ⟨c.coe_nonneg, fun x ↦ ⟨1, zero_lt_one, fun z _ ↦ hf.dist_le_mul x z⟩⟩

/-- Every locally `c`-Lipschitz map is continuous. -/
theorem IsLocallyLipschitzWith.continuous {c : ℝ} {f : X → Y} (hf : IsLocallyLipschitzWith c f) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨r, hr, hlip⟩ := hf.2 x
  refine ⟨min r (ε / (c + 1)), lt_min hr (div_pos hε (by linarith [hf.1])), fun z hz ↦ ?_⟩
  have hzr : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    exact hz.trans_le (min_le_left _ _)
  have hzeps : dist x z < ε / (c + 1) := by
    rw [dist_comm]
    exact hz.trans_le (min_le_right _ _)
  rw [dist_comm (f z) (f x)]
  calc
    dist (f x) (f z) ≤ c * dist x z := hlip z hzr
    _ ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hzeps.le hf.1
    _ < (c + 1) * (ε / (c + 1)) := mul_lt_mul_of_pos_right (lt_add_one c)
        (div_pos hε (by linarith [hf.1]))
    _ = ε := mul_div_cancel₀ ε (by linarith [hf.1])

/-- Along any `λ`-quasigeodesic path `γ`, composing with a locally `c`-Lipschitz map `f` yields a
globally `(λ * c * dist (γ 0) (γ 1))`-Lipschitz map `f ∘ γ : I → Y`. -/
theorem IsLocallyLipschitzWith.lipschitzWith_of_isQuasigeodesicPath {c lam : ℝ} {f : X → Y}
    (hf : IsLocallyLipschitzWith c f) {γ : C(I, X)} (hγ : IsQuasigeodesicPath lam γ) :
    LipschitzWith (Real.toNNReal (lam * c * dist (γ 0) (γ 1))) (f ∘ γ) := by
  let L : ℝ := lam * c * dist (γ 0) (γ 1)
  refine LipschitzWith.of_dist_le' fun u₀ v₀ ↦ ?_
  wlog huv : u₀ ≤ v₀ generalizing u₀ v₀
  · rw [dist_comm, dist_comm u₀ v₀]
    exact this v₀ u₀ (le_of_not_ge huv)
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr huv))]
  let π : ℝ → I := projIcc (0 : ℝ) 1 zero_le_one
  let S : Set ℝ :=
    Icc (u₀ : ℝ) v₀ ∩ {r : ℝ | dist (f (γ u₀)) (f (γ (π r))) ≤ L * (r - u₀)}
  have hmem : (u₀ : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, huv⟩, ?_⟩
    have hπu : π u₀ = u₀ := projIcc_val zero_le_one u₀
    simp [hπu]
  have hSbdd : BddAbove S := ⟨v₀, fun _ hr ↦ hr.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont : Continuous fun r : ℝ ↦ dist (f (γ u₀)) (f (γ (π r))) :=
      continuous_const.dist ((hf.continuous.comp γ.continuous).comp continuous_projIcc)
    exact isClosed_Icc.inter
      (isClosed_le hcont (continuous_const.mul (continuous_id.sub continuous_const)))
  let rStar : ℝ := sSup S
  have hrStar_mem : rStar ∈ S := hS_closed.csSup_mem ⟨u₀, hmem⟩ hSbdd
  have hrStar_eq : rStar = v₀ := by
    by_contra hne
    have hlt : rStar < v₀ := lt_of_le_of_ne hrStar_mem.1.2 hne
    have hrStar_I : rStar ∈ Icc (0 : ℝ) 1 :=
      ⟨u₀.2.1.trans hrStar_mem.1.1, hrStar_mem.1.2.trans v₀.2.2⟩
    let tStar : I := ⟨rStar, hrStar_I⟩
    have htStar_eq : π rStar = tStar := projIcc_of_mem zero_le_one hrStar_I
    obtain ⟨ρ, hρ_pos, hρ_lip⟩ := hf.2 (γ tStar)
    let M : ℝ := lam * dist (γ 0) (γ 1)
    have hMnn : 0 ≤ M := mul_nonneg hγ.pos.le dist_nonneg
    let δ : ℝ := min ((v₀ : ℝ) - rStar) (ρ / (2 * (M + 1)))
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt) (div_pos hρ_pos (by positivity))
    let r₁ : ℝ := rStar + δ
    have hr₁_le_v₀ : r₁ ≤ v₀ := calc
      r₁ = rStar + δ := rfl
      _ ≤ rStar + ((v₀ : ℝ) - rStar) := add_le_add le_rfl (min_le_left _ _)
      _ = v₀ := by ring
    have hr₁_I : r₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨hrStar_I.1.trans (le_add_of_nonneg_right hδ_pos.le), hr₁_le_v₀.trans v₀.2.2⟩
    let t₁ : I := ⟨r₁, hr₁_I⟩
    have ht₁_eq : π r₁ = t₁ := projIcc_of_mem zero_le_one hr₁_I
    have hdist_γ : dist (γ tStar) (γ t₁) ≤ M * ((t₁ : ℝ) - tStar) := by
      have hg := hγ.dist_le tStar t₁
      have hsub : (t₁ : ℝ) - tStar = δ := by simp [t₁, tStar, r₁]
      rwa [abs_sub_comm (tStar : ℝ) t₁, abs_of_nonneg (hsub ▸ hδ_pos.le)] at hg
    have ht₁_ball : γ t₁ ∈ Metric.ball (γ tStar) ρ := by
      rw [Metric.mem_ball, dist_comm]
      have hsub : (t₁ : ℝ) - tStar = δ := by simp [t₁, tStar, r₁]
      calc
        dist (γ tStar) (γ t₁) ≤ M * δ := hsub ▸ hdist_γ
        _ ≤ M * (ρ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hMnn
        _ < (M + 1) * (ρ / (2 * (M + 1))) := mul_lt_mul_of_pos_right (lt_add_one M)
            (div_pos hρ_pos (by positivity))
        _ = ρ / 2 := by
          have hne_den : 2 * (M + 1) ≠ 0 := by positivity
          field_simp [hne_den]
        _ < ρ := half_lt_self hρ_pos
    have hstep_f : dist (f (γ tStar)) (f (γ t₁)) ≤ L * (r₁ - rStar) := by
      have hsub : (t₁ : ℝ) - tStar = r₁ - rStar := by simp [t₁, tStar, r₁]
      calc
        dist (f (γ tStar)) (f (γ t₁)) ≤ c * dist (γ tStar) (γ t₁) := hρ_lip _ ht₁_ball
        _ ≤ c * (M * ((t₁ : ℝ) - tStar)) := mul_le_mul_of_nonneg_left hdist_γ hf.1
        _ = L * (r₁ - rStar) := by rw [hsub]; simp only [L, M]; ring
    have hr₁_S : r₁ ∈ S := by
      refine ⟨⟨hrStar_mem.1.1.trans (le_add_of_nonneg_right hδ_pos.le), hr₁_le_v₀⟩, ?_⟩
      change dist (f (γ u₀)) (f (γ (π r₁))) ≤ L * (r₁ - u₀)
      rw [ht₁_eq]
      have hrStar_dist : dist (f (γ u₀)) (f (γ tStar)) ≤ L * (rStar - u₀) := by
        have hmem := hrStar_mem.2
        change dist (f (γ u₀)) (f (γ (π rStar))) ≤ L * (rStar - u₀) at hmem
        simpa only [htStar_eq] using hmem
      calc
        dist (f (γ u₀)) (f (γ t₁))
          ≤ dist (f (γ u₀)) (f (γ tStar)) + dist (f (γ tStar)) (f (γ t₁)) := dist_triangle _ _ _
        _ ≤ L * (rStar - u₀) + L * (r₁ - rStar) := add_le_add hrStar_dist hstep_f
        _ = L * (r₁ - u₀) := by ring
    exact absurd (le_csSup hSbdd hr₁_S) (by linarith [hδ_pos])
  have hv₀_eq : π v₀ = v₀ := projIcc_val zero_le_one v₀
  have hmemv := hrStar_mem.2
  rw [hrStar_eq] at hmemv
  change dist (f (γ u₀)) (f (γ (π v₀))) ≤ lam * c * dist (γ 0) (γ 1) * ((v₀ : ℝ) - u₀) at hmemv
  simpa only [hv₀_eq, Function.comp_apply] using hmemv

/-- Endpoint distance bound from
`Metric.IsLocallyLipschitzWith.lipschitzWith_of_isQuasigeodesicPath`. -/
theorem IsLocallyLipschitzWith.dist_le_of_isQuasigeodesicPath {c lam : ℝ} {f : X → Y}
    (hf : IsLocallyLipschitzWith c f) {γ : C(I, X)} (hγ : IsQuasigeodesicPath lam γ) :
    dist (f (γ 0)) (f (γ 1)) ≤ lam * c * dist (γ 0) (γ 1) := by
  have hLnn : 0 ≤ lam * c * dist (γ 0) (γ 1) := mul_nonneg (mul_nonneg hγ.pos.le hf.1) dist_nonneg
  have h := (hf.lipschitzWith_of_isQuasigeodesicPath hγ).dist_le_mul 0 1
  simpa only [Function.comp_apply, Real.coe_toNNReal _ hLnn, Subtype.dist_eq, Real.dist_eq,
    Icc.coe_zero, Icc.coe_one, zero_sub, abs_neg, abs_one, mul_one] using h

/-- Gluing lemma: any locally `c`-Lipschitz map on a `λ`-quasiconvex pseudometric space is
globally `(λ * c)`-Lipschitz. -/
theorem IsLocallyLipschitzWith.lipschitzWith_of_isQuasiconvexSpaceWith {c lam : ℝ}
    (hX : IsQuasiconvexSpaceWith lam X) {f : X → Y} (hf : IsLocallyLipschitzWith c f) :
    LipschitzWith (Real.toNNReal (lam * c)) f := by
  refine LipschitzWith.of_dist_le' fun x y ↦ ?_
  obtain ⟨γ, h0, h1, hγ⟩ := hX.exists_isQuasigeodesicPath x y
  have hle := hf.dist_le_of_isQuasigeodesicPath hγ
  rwa [h0, h1] at hle

end LocallyLipschitz

/-! ### Diagonal Subsequence Extraction and Compact Dense Extensions -/

section PrecompactDiagonal

/-- A subset `K` of a pseudometric space is sequentially precompact if every sequence in `K` admits
a Cauchy subsequence. -/
def IsSeqPrecompact {X : Type*} [PseudoMetricSpace X] (K : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n, u n ∈ K) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)

/-- Every totally bounded subset of a pseudometric space is sequentially precompact. -/
theorem isSeqPrecompact_of_totallyBounded {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : TotallyBounded K) : IsSeqPrecompact K := by
  intro u hu
  let ι : X → UniformSpace.Completion X := (↑)
  let C : Set (UniformSpace.Completion X) := closure (ι '' K)
  have hC_tb : TotallyBounded C :=
    (hK.image (UniformSpace.Completion.uniformContinuous_coe X)).closure
  have hC_comp : IsCompact C :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hC_tb, isClosed_closure.isComplete⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := hC_comp.isSeqCompact fun n ↦
    subset_closure (mem_image_of_mem ι (hu n))
  have hcauchy_map : Cauchy (map ι (map (u ∘ φ) atTop)) := by
    rw [Filter.map_map]
    exact ha.cauchySeq
  exact ⟨φ, hφ, (UniformSpace.Completion.isUniformInducing_coe X).cauchy_map_iff.mp hcauchy_map⟩

/-- Every sequentially compact subset of a pseudometric space is sequentially precompact. -/
theorem isSeqPrecompact_of_isSeqCompact {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsSeqCompact K) : IsSeqPrecompact K := by
  intro u hu
  obtain ⟨_, -, φ, hφ, hlim⟩ := hK hu
  exact ⟨φ, hφ, hlim.cauchySeq⟩

private lemma exists_strictMono_diagonal {α β : Type*} {K : Set β}
    (P : (ℕ → β) → Prop)
    (hP_extract : ∀ y : ℕ → β, (∀ n, y n ∈ K) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P (y ∘ ψ))
    (hP_tail : ∀ (y : ℕ → β) (ψ : ℕ → ℕ), StrictMono ψ → P y → P (y ∘ ψ))
    (hP_shift : ∀ (y : ℕ → β) (m : ℕ), P (fun k ↦ y (m + k)) → P y)
    [Countable α] (f : ℕ → α → β) (hf : ∀ n x, f n x ∈ K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ x : α, P (fun n ↦ f (s n) x) := by
  rcases isEmpty_or_nonempty α with hE | hNE
  · exact ⟨id, strictMono_id, fun x ↦ False.elim (hE.false x)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  have hnext : ∀ (idx : ℕ) (sub : ℕ → ℕ), ∃ g : ℕ → ℕ,
      StrictMono g ∧ P (fun n ↦ f (sub (g n)) (e idx)) :=
    fun idx sub ↦ hP_extract (fun n ↦ f (sub n) (e idx)) fun n ↦ hf (sub n) (e idx)
  let step : (idx : ℕ) → (sub : ℕ → ℕ) → ℕ → ℕ := fun idx sub ↦ (hnext idx sub).choose
  let chain : ℕ → {sub : ℕ → ℕ // StrictMono sub} := Nat.rec
    ⟨(hnext 0 id).choose, (hnext 0 id).choose_spec.1⟩
    fun idx prev ↦ ⟨prev.1 ∘ step (idx + 1) prev.1,
      prev.2.comp (hnext (idx + 1) prev.1).choose_spec.1⟩
  have hchain_P : ∀ k : ℕ, P (fun n ↦ f ((chain k).1 n) (e k)) := by
    intro k
    cases k with
    | zero => exact (hnext 0 id).choose_spec.2
    | succ m => exact (hnext (m + 1) (chain m).1).choose_spec.2
  let liftSeq : (m d : ℕ) → ℕ → ℕ := fun m ↦ Nat.rec id fun d ih ↦
    ih ∘ step (m + d + 1) (chain (m + d)).1
  have hlift_mono : ∀ m d : ℕ, StrictMono (liftSeq m d) := by
    intro m d
    induction d with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hnext (m + k + 1) (chain (m + k)).1).choose_spec.1
  have hlift_eq : ∀ m d n : ℕ, (chain (m + d)).1 n = (chain m).1 (liftSeq m d n) := by
    intro m d
    induction d with
    | zero => intro n; rfl
    | succ k ih =>
      intro n
      exact ih (step (m + k + 1) (chain (m + k)).1 n)
  let s : ℕ → ℕ := fun k ↦ (chain k).1 k
  have hs_tail : ∀ m : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k : ℕ, s (m + k) = (chain m).1 (ψ k) := by
    intro m
    let ψ : ℕ → ℕ := fun k ↦ liftSeq m k (m + k)
    refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ hlift_eq m k (m + k)⟩
    have hstep_mono : StrictMono (step (m + k + 1) (chain (m + k)).1) :=
      (hnext (m + k + 1) (chain (m + k)).1).choose_spec.1
    have hle : m + k + 1 ≤ step (m + k + 1) (chain (m + k)).1 (m + k + 1) :=
      hstep_mono.id_le _
    exact hlift_mono m k (lt_of_lt_of_le (Nat.lt_succ_self _) hle)
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun m ↦ by
    obtain ⟨ψ, hψ, hfact⟩ := hs_tail m
    have h0 : s m = (chain m).1 (ψ 0) := by simpa only [add_zero] using hfact 0
    have h1 : s (m + 1) = (chain m).1 (ψ 1) := hfact 1
    rw [h0, h1]
    exact (chain m).2 (hψ Nat.zero_lt_one)
  refine ⟨s, hs_mono, fun x ↦ ?_⟩
  obtain ⟨m, rfl⟩ := he x
  obtain ⟨ψ, hψ, hfact⟩ := hs_tail m
  have htail := hP_tail _ ψ hψ (hchain_P m)
  have hshift : (fun k ↦ f (s (m + k)) (e m)) = fun k ↦ f ((chain m).1 (ψ k)) (e m) := by
    funext k
    rw [hfact k]
  exact hP_shift _ m (hshift ▸ htail)

/-- Pointwise Cauchy diagonal subsequence lemma over a countable domain into a sequentially
precompact subset of a pseudometric space. -/
theorem exists_strictMono_forall_cauchySeq_of_countable {α X : Type*} [PseudoMetricSpace X]
    [Countable α] {K : Set X} (hK : IsSeqPrecompact K) (f : ℕ → α → X) (hf : ∀ n a, f n a ∈ K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a : α, CauchySeq (fun n ↦ f (s n) a) := by
  refine exists_strictMono_diagonal CauchySeq (fun y hy ↦ hK y hy)
    (fun y ψ hψ hy ↦ hy.comp_tendsto hψ.tendsto_atTop) (fun y m hy ↦ ?_) f hf
  rw [Metric.cauchySeq_iff] at hy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hy ε hε
  refine ⟨N + m, fun a ha b hb ↦ ?_⟩
  have ha' : a - m + m = a := Nat.sub_add_cancel (Nat.le_of_add_left_le ha)
  have hb' : b - m + m = b := Nat.sub_add_cancel (Nat.le_of_add_left_le hb)
  have hdist := hN (a - m) (by omega) (b - m) (by omega)
  rwa [add_comm m (a - m), add_comm m (b - m), ha', hb'] at hdist

/-- Pointwise convergent diagonal subsequence lemma over a countable domain into a sequentially
compact subset of a topological space. -/
theorem exists_strictMono_forall_tendsto_of_countable {α X : Type*} [TopologicalSpace X]
    [Countable α] {K : Set X} (hK : IsSeqCompact K) (f : ℕ → α → X) (hf : ∀ n a, f n a ∈ K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ g : α → X, (∀ a, g a ∈ K) ∧
      ∀ a : α, Tendsto (fun n ↦ f (s n) a) atTop (𝓝 (g a)) := by
  let P : (ℕ → X) → Prop := fun y ↦ ∃ l ∈ K, Tendsto y atTop (𝓝 l)
  have hP_ex : ∀ y : ℕ → X, (∀ n, y n ∈ K) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P (y ∘ ψ) := by
    intro y hy
    obtain ⟨l, hlK, ψ, hψ, hlim⟩ := hK hy
    exact ⟨ψ, hψ, l, hlK, hlim⟩
  have hP_tail : ∀ (y : ℕ → X) (ψ : ℕ → ℕ), StrictMono ψ → P y → P (y ∘ ψ) := by
    rintro y ψ hψ ⟨l, hlK, hlim⟩
    exact ⟨l, hlK, hlim.comp hψ.tendsto_atTop⟩
  have hP_shift : ∀ (y : ℕ → X) (m : ℕ), P (fun k ↦ y (m + k)) → P y := by
    rintro y m ⟨l, hlK, hlim⟩
    exact ⟨l, hlK, (tendsto_add_atTop_iff_nat m).mp (by simpa only [add_comm] using hlim)⟩
  obtain ⟨s, hs, hall⟩ := exists_strictMono_diagonal P hP_ex hP_tail hP_shift f hf
  choose g hgK hglim using hall
  exact ⟨s, hs, g, hgK, hglim⟩

/-- An `L`-Lipschitz map from a dense subset `D ⊆ Z` taking values in a compact set `K ⊆ X` of a
metric space extends to a globally `L`-Lipschitz map `g : Z → X` with `g(Z) ⊆ K`. -/
theorem exists_lipschitzWith_extend_of_isCompact_of_dense {Z X : Type*}
    [PseudoMetricSpace Z] [MetricSpace X] {D : Set Z} (hD : Dense D) {K : Set X}
    (hK : IsCompact K) {f : D → X} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hfK : ∀ d : D, f d ∈ K) :
    ∃ g : Z → X, LipschitzWith L g ∧ (∀ z : Z, g z ∈ K) ∧ ∀ d : D, g d = f d := by
  let fK : D → K := fun d ↦ ⟨f d, hfK d⟩
  have hfK_lip : LipschitzWith L fK := hf
  have hcomp : CompleteSpace K := hK.isComplete.completeSpace_coe
  let gK : Z → K := hD.extend fK
  have hgK_lip : LipschitzWith L gK :=
    @Dense.lipschitzWith_extend Z K _ _ hcomp D hD fK L hfK_lip
  refine ⟨fun z ↦ (gK z : X), hgK_lip, fun z ↦ (gK z).2, fun d ↦ ?_⟩
  exact congrArg Subtype.val (hD.extend_eq hfK_lip.continuous d)

end PrecompactDiagonal

/-! ### Rectifiably Connected and Minimally Connected Metric Spaces -/

section RectifiableAndMinimal

open TauCeti

/-- A path `γ : Path x y` has minimum length if its total variation attains the intrinsic
extended distance `TauCeti.intrinsicEDist x y`. -/
def IsMinLengthPath {X : Type*} [PseudoEMetricSpace X] {x y : X} (γ : Path x y) : Prop :=
  eVariationOn γ univ = intrinsicEDist x y

/-- Definitional unfolding of `Metric.IsMinLengthPath`. -/
theorem isMinLengthPath_def {X : Type*} [PseudoEMetricSpace X] {x y : X} (γ : Path x y) :
    IsMinLengthPath γ = (eVariationOn γ univ = intrinsicEDist x y) := rfl

@[simp, grind =] theorem isMinLengthPath_iff {X : Type*} [PseudoEMetricSpace X] {x y : X}
    (γ : Path x y) : IsMinLengthPath γ ↔ eVariationOn γ univ = intrinsicEDist x y := Iff.rfl

/-- Every path of minimum length has total variation at most that of any path joining the same
endpoints. -/
theorem IsMinLengthPath.le_eVariationOn {X : Type*} [PseudoEMetricSpace X] {x y : X}
    {γ : Path x y} (hγ : IsMinLengthPath γ) (η : Path x y) :
    eVariationOn γ univ ≤ eVariationOn η univ :=
  hγ ▸ η.intrinsicEDist_le_eVariationOn

/-- A pseudometric space is rectifiably connected if every pair of points is joined by a
rectifiable path. -/
class IsRectifiablyConnected (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a finite-length path between any two points. -/
  exists_boundedVariationOn : ∀ x y : X, ∃ γ : Path x y, BoundedVariationOn γ univ

/-- Unfolding characterization of `Metric.IsRectifiablyConnected`. -/
theorem isRectifiablyConnected_iff {X : Type*} [PseudoMetricSpace X] :
    IsRectifiablyConnected X ↔ ∀ x y : X, ∃ γ : Path x y, BoundedVariationOn γ univ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every `λ`-quasiconvex pseudometric space is rectifiably connected. -/
theorem IsQuasiconvexSpaceWith.toIsRectifiablyConnected {lam : ℝ} {X : Type*}
    [PseudoMetricSpace X] (h : IsQuasiconvexSpaceWith lam X) :
    IsRectifiablyConnected X where
  exists_boundedVariationOn x y := by
    obtain ⟨γ, h0, h1, hγ⟩ := h.exists_isQuasigeodesicPath x y
    refine ⟨⟨γ, h0, h1⟩, ?_⟩
    have hvar := hγ.eVariationOn_le 0 1
    rw [uIcc_of_le (zero_le_one : (0 : I) ≤ 1), ← unitInterval.univ_eq_Icc] at hvar
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar

/-- A pseudometric space is minimally connected if every pair of points is joined by a rectifiable
path of minimum length. -/
class IsMinimallyConnected (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Existence of a rectifiable minimum-length path between any two points. -/
  exists_isMinLengthPath : ∀ x y : X,
    ∃ γ : Path x y, BoundedVariationOn γ univ ∧ IsMinLengthPath γ

/-- Every minimally connected pseudometric space is rectifiably connected. -/
instance IsMinimallyConnected.toIsRectifiablyConnected {X : Type*} [PseudoMetricSpace X]
    [h : IsMinimallyConnected X] : IsRectifiablyConnected X where
  exists_boundedVariationOn x y :=
    let ⟨γ, hBV, _⟩ := h.exists_isMinLengthPath x y
    ⟨γ, hBV⟩

/-- Every geodesic space is minimally connected. -/
instance isMinimallyConnected_of_isGeodesicSpace {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] : IsMinimallyConnected X where
  exists_isMinLengthPath x y := by
    obtain ⟨γ, hγ, hlen⟩ := IsGeodesicSpace.exists_eVariationOn_eq x y
    let p : Path x y :=
      { toFun := (Icc (0 : ℝ) 1).domRestrict γ
        continuous_toFun := hγ.continuousOn.domRestrict
        source' := hγ.source
        target' := hγ.target }
    have hp_len : eVariationOn p univ = edist x y := by
      have heq : eVariationOn p.extend (Icc 0 1) = eVariationOn γ (Icc 0 1) :=
        eVariationOn.eq_of_eqOn fun t ht ↦ p.extend_apply ht
      rw [← p.eVariationOn_extend, heq, hlen]
    refine ⟨p, (hp_len ▸ (edist_lt_top x y)).ne, ?_⟩
    rw [isMinLengthPath_iff]
    exact le_antisymm (hp_len ▸ edist_le_intrinsicEDist x y) p.intrinsicEDist_le_eVariationOn

/-- In a rectifiably connected pseudometric space, `TauCeti.intrinsicEDist x y` is finite. -/
theorem IsRectifiablyConnected.intrinsicEDist_ne_top {X : Type*} [PseudoMetricSpace X]
    [h : IsRectifiablyConnected X] (x y : X) : intrinsicEDist x y ≠ ⊤ := by
  obtain ⟨γ, hBV⟩ := h.exists_boundedVariationOn x y
  exact ne_top_of_le_ne_top hBV γ.intrinsicEDist_le_eVariationOn

/-- The finite intrinsic metric `d₀(x, y) = intrinsicEDist(x, y).toReal` on a rectifiably
connected metric space. -/
@[instance_reducible]
noncomputable def IsRectifiablyConnected.toIntrinsicMetricSpace {X : Type*} [MetricSpace X]
    [IsRectifiablyConnected X] : MetricSpace X :=
  @EMetricSpace.toMetricSpace X intrinsicEMetricSpace fun x y ↦ by
    simpa only [intrinsicEMetricSpace_edist] using
      IsRectifiablyConnected.intrinsicEDist_ne_top x y

private lemma intrinsicEDist_constantSpeed_le {X : Type*} [MetricSpace X] {x y : X}
    (γ : Path x y) (hγ : BoundedVariationOn γ univ) (s t : I) :
    intrinsicEDist (γ.constantSpeed hγ s) (γ.constantSpeed hγ t) ≤
      ENNReal.ofReal ((eVariationOn γ univ).toReal * |(s : ℝ) - t|) := by
  let c : Path x y := γ.constantSpeed hγ
  have hed : intrinsicEDist (c s) (c t) ≤ eVariationOn (c.subpath s t) univ :=
    (c.subpath s t).intrinsicEDist_le_eVariationOn
  rw [Path.eVariationOn_subpath] at hed
  have hcBV : eVariationOn c (uIcc s t) ≠ ⊤ := ne_top_of_le_ne_top
    (γ.boundedVariationOn_constantSpeed hγ) (eVariationOn.mono c (subset_univ _))
  have hsub : eVariationOn c (uIcc s t) =
      ENNReal.ofReal ((eVariationOn γ univ).toReal * |(s : ℝ) - t|) := by
    rw [← ENNReal.ofReal_toReal hcBV, Path.eVariationOn_constantSpeed_uIcc γ hγ s t,
      Path.eVariationOn_constantSpeed]
  exact hed.trans_eq hsub

private lemma toIntrinsicMetricSpace_edist {X : Type*} [MetricSpace X] [IsRectifiablyConnected X]
    (x y : X) :
    @edist X (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toEDist x y =
      intrinsicEDist x y :=
  intrinsicEMetricSpace_edist x y

/-- Any `d`-rectifiable path `γ : Path x y` in a rectifiably connected metric space remains
continuous with respect to the intrinsic metric `d₀` and has identical total variation. -/
theorem IsRectifiablyConnected.continuous_intrinsic_and_eVariationOn_eq {X : Type*} [MetricSpace X]
    [IsRectifiablyConnected X] {x y : X} (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    Continuous[inferInstance,
        IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace] γ ∧
      @eVariationOn I _ X
        IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
        (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)
          |>.toPseudoEMetricSpace.toWeakPseudoEMetricSpace)
        γ univ = eVariationOn γ univ := by
  have hc_lip : @LipschitzWith I X _
      (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toPseudoEMetricSpace
      (Real.toNNReal (eVariationOn γ univ).toReal) (γ.constantSpeed hγ) := by
    intro s t
    have hed := intrinsicEDist_constantSpeed_le γ hγ s t
    rw [toIntrinsicMetricSpace_edist (γ.constantSpeed hγ s) (γ.constantSpeed hγ t)]
    refine hed.trans_eq ?_
    change ENNReal.ofReal ((eVariationOn γ univ).toReal * |(s : ℝ) - t|) =
      ENNReal.ofReal (eVariationOn γ univ).toReal * edist s t
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hcont_c : Continuous[inferInstance,
      IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace]
      (γ.constantSpeed hγ) :=
    @LipschitzWith.continuous I X _
      (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toPseudoEMetricSpace _ _ hc_lip
  have hcont_γ : Continuous[inferInstance,
      IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace] γ := by
    have hfun : (⇑γ : I → X) = (γ.constantSpeed hγ) ∘ (γ.normalizedArclength hγ) := by
      simpa only [Path.coe_reparam] using
        (congrArg (⇑) (γ.constantSpeed_reparam_normalizedArclength hγ)).symm
    rw [hfun]
    exact @Continuous.comp I I X _ _
      IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
      _ _ hcont_c (γ.continuous_normalizedArclength hγ)
  refine ⟨hcont_γ, le_antisymm ?_ ?_⟩
  · refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    calc
      ∑ i ∈ Finset.range n,
          @edist X (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toEDist
            (γ (u (i + 1))) (γ (u i))
        = ∑ i ∈ Finset.range n, intrinsicEDist (γ (u (i + 1))) (γ (u i)) := by
            simp_rw [toIntrinsicMetricSpace_edist]
      _ ≤ ∑ i ∈ Finset.range n, eVariationOn γ (Icc (u i) (u (i + 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [intrinsicEDist_comm, ← uIcc_of_le (hu (Nat.le_succ i)), ← γ.eVariationOn_subpath]
          exact (γ.subpath (u i) (u (i + 1))).intrinsicEDist_le_eVariationOn
      _ = eVariationOn γ (Icc (u 0) (u n)) := eVariationOn.sum' (γ : I → X) hu
      _ ≤ eVariationOn γ univ := eVariationOn.mono γ (subset_univ _)
  · refine iSup_le fun ⟨n, u, hu, hu_mem⟩ ↦ ?_
    calc
      ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
        ≤ ∑ i ∈ Finset.range n, intrinsicEDist (γ (u (i + 1))) (γ (u i)) :=
          Finset.sum_le_sum fun i _ ↦ edist_le_intrinsicEDist _ _
      _ = ∑ i ∈ Finset.range n,
            @edist X (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toEDist
              (γ (u (i + 1))) (γ (u i)) := by
          simp_rw [toIntrinsicMetricSpace_edist]
      _ ≤ @eVariationOn I _ X
            IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
            (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)
              |>.toPseudoEMetricSpace.toWeakPseudoEMetricSpace)
            γ univ :=
          @eVariationOn.sum_le I _ X
            IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
            (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)
              |>.toPseudoEMetricSpace.toWeakPseudoEMetricSpace)
            γ univ n u hu hu_mem

/-- On a rectifiably connected metric space `(X, d)`, the intrinsic metric space `(X, d₀)` is a
length space. -/
theorem IsRectifiablyConnected.isLengthSpace_intrinsic {X : Type*} [MetricSpace X]
    [hRC : IsRectifiablyConnected X] :
    @IsLengthSpace X IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoEMetricSpace := by
  refine @IsLengthSpace.of_exists_eVariationOn_lt X
      IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoEMetricSpace fun x y c hc ↦ ?_
  have hc_int : intrinsicEDist x y < c := by rwa [toIntrinsicMetricSpace_edist x y] at hc
  let c' : ℝ≥0∞ := min c (intrinsicEDist x y + 1)
  have hne : intrinsicEDist x y ≠ ⊤ := hRC.intrinsicEDist_ne_top x y
  have hlt' : intrinsicEDist x y < c' := lt_min hc_int (ENNReal.lt_add_right hne one_ne_zero)
  obtain ⟨γ, hγlen⟩ := intrinsicEDist_lt_iff.mp hlt'
  have hc'_lt_top : c' < ⊤ :=
    (min_le_right _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hne.lt_top, ENNReal.one_lt_top⟩)
  have hγBV : BoundedVariationOn γ univ := (lt_trans hγlen hc'_lt_top).ne
  obtain ⟨hcont0, heq0⟩ := IsRectifiablyConnected.continuous_intrinsic_and_eVariationOn_eq γ hγBV
  let γ0 :
      @Path X IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace x y :=
    @Path.mk X IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace x y
      (@ContinuousMap.mk I X _
        IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
        (⇑γ) hcont0)
      γ.source γ.target
  have hjoin :
      @IsCurveJoining X
        IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
        (@Path.extend X
          IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
          x y γ0) x y :=
    @isCurveJoining_extend X
      IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace x y γ0
  have hlen_ext :
      @eVariationOn ℝ _ X
        IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
        (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)
          |>.toPseudoEMetricSpace.toWeakPseudoEMetricSpace)
        (@Path.extend X
          IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
          x y γ0) (Icc 0 1) < c := by
    have hext :
        @eVariationOn ℝ _ X
          IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
          (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)
            |>.toPseudoEMetricSpace.toWeakPseudoEMetricSpace)
          (@Path.extend X
            IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
            x y γ0) (Icc 0 1) =
        @eVariationOn I _ X
          IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
          (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)
            |>.toPseudoEMetricSpace.toWeakPseudoEMetricSpace)
          γ0 univ :=
      @Path.eVariationOn_extend X
        IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace x y
        (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)
          |>.toPseudoEMetricSpace.toWeakPseudoEMetricSpace)
        γ0
    have hcoe : (⇑γ0 : I → X) = ⇑γ := rfl
    rw [hext, hcoe, heq0]
    exact lt_of_lt_of_le hγlen (min_le_left _ _)
  exact ⟨@Path.extend X
    IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace x y γ0,
    hjoin, hlen_ext⟩

/-- On a minimally connected metric space `(X, d)`, the intrinsic metric space `(X, d₀)` is a
geodesic space. -/
theorem IsMinimallyConnected.isGeodesicSpace_intrinsic {X : Type*} [MetricSpace X]
    [h : IsMinimallyConnected X] :
    @IsGeodesicSpace X IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoMetricSpace := by
  refine (@isGeodesicSpace_iff_exists_mem_geodesicPaths X
    IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoMetricSpace).mpr fun x y ↦ ?_
  obtain ⟨γ, hBV, hmin⟩ := h.exists_isMinLengthPath x y
  let cs : Path x y := γ.constantSpeed hBV
  have hcs_BV : BoundedVariationOn cs univ := γ.boundedVariationOn_constantSpeed hBV
  obtain ⟨hcont_cs, -⟩ :=
    IsRectifiablyConnected.continuous_intrinsic_and_eVariationOn_eq cs hcs_BV
  let cs0 :
      @ContinuousMap I X _
        IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace :=
    @ContinuousMap.mk I X _
      IsRectifiablyConnected.toIntrinsicMetricSpace.toUniformSpace.toTopologicalSpace
      (⇑cs) hcont_cs
  have hcs0_apply : ∀ u : I, cs0 u = cs u := fun _ ↦ rfl
  have hcs0 : cs0 0 = x := by rw [hcs0_apply]; exact cs.source
  have hcs1 : cs0 1 = y := by rw [hcs0_apply]; exact cs.target
  have hq :
      @Metric.IsQuasigeodesicPath X
        IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoMetricSpace 1 cs0 := by
    refine ⟨le_rfl, fun s t ↦ ?_⟩
    rw [hcs0, hcs1, one_mul, hcs0_apply, hcs0_apply]
    have hed := intrinsicEDist_constantSpeed_le γ hBV s t
    rw [← toIntrinsicMetricSpace_edist (cs s) (cs t),
      @edist_dist X (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toPseudoMetricSpace]
      at hed
    have hlen_eq :
        (eVariationOn γ univ).toReal =
          @dist X (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toDist x y := by
      rw [hmin, ← toIntrinsicMetricSpace_edist x y,
        @edist_dist X (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toPseudoMetricSpace,
        ENNReal.toReal_ofReal
          (@dist_nonneg X
            (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toPseudoMetricSpace _ _)]
    rw [hlen_eq] at hed
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg
        (@dist_nonneg X
          (IsRectifiablyConnected.toIntrinsicMetricSpace (X := X)).toPseudoMetricSpace _ _)
        (abs_nonneg _))).mp hed
  have hmem :
      cs0 ∈ @geodesicPaths X IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoMetricSpace :=
    (@Metric.isQuasigeodesicPath_one_iff_mem_geodesicPaths X
      IsRectifiablyConnected.toIntrinsicMetricSpace.toPseudoMetricSpace).mp hq
  exact ⟨cs0, hmem, hcs0, hcs1⟩

end RectifiableAndMinimal

/-! ### Positive and Separating Witnesses -/

section Witnesses

/-- `ℝ` is `1`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_one_real : IsQuasiconvexSpaceWith 1 ℝ :=
  isQuasiconvexSpaceWith_one_iff_isGeodesicSpace.mpr inferInstance

/-- The quasiconvexity constant of `ℝ` is `1`. -/
theorem quasiconvexConst_real : quasiconvexConst ℝ = 1 :=
  quasiconvexConst_eq_one_of_isGeodesicSpace ℝ

/-- `ℝ` is minimally connected. -/
theorem isMinimallyConnected_real : IsMinimallyConnected ℝ :=
  inferInstance

/-- `ℝ` is rectifiably connected. -/
theorem isRectifiablyConnected_real : IsRectifiablyConnected ℝ :=
  inferInstance

/-- The discrete two-point subspace `{0, 1} ⊆ ℝ` is not rectifiably connected. -/
theorem not_isRectifiablyConnected_twoPoint :
    ¬ IsRectifiablyConnected ({(0 : ℝ), 1} : Set ℝ) := by
  intro h
  let p0 : ({(0 : ℝ), 1} : Set ℝ) := ⟨0, Or.inl rfl⟩
  let p1 : ({(0 : ℝ), 1} : Set ℝ) := ⟨1, Or.inr rfl⟩
  obtain ⟨γ, -⟩ := h.exists_boundedVariationOn p0 p1
  let f : I → ℝ := fun t ↦ (γ t : ℝ)
  have hf_cont : Continuous f := continuous_subtype_val.comp γ.continuous
  have hf0 : f 0 = 0 := congrArg Subtype.val γ.source
  have hf1 : f 1 = 1 := congrArg Subtype.val γ.target
  have himg : (1 / 2 : ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [hf0, hf1]; norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) hf_cont.continuousOn himg
  rcases (γ t).2 with h0 | h1
  · linarith [show f t = 0 from h0]
  · linarith [show f t = 1 from h1]

/-- The discrete two-point subspace `{0, 1} ⊆ ℝ` is not `λ`-quasiconvex for any `λ : ℝ`. -/
theorem not_isQuasiconvexSpaceWith_twoPoint (lam : ℝ) :
    ¬ IsQuasiconvexSpaceWith lam ({(0 : ℝ), 1} : Set ℝ) :=
  fun h ↦ not_isRectifiablyConnected_twoPoint h.toIsRectifiablyConnected

/-- The quasiconvexity constant of `{0, 1} ⊆ ℝ` is `⊤`. -/
theorem quasiconvexConst_twoPoint : quasiconvexConst ({(0 : ℝ), 1} : Set ℝ) = ⊤ :=
  quasiconvexConst_eq_top_iff.mpr not_isQuasiconvexSpaceWith_twoPoint

/-- On the disconnected union `(0, 1) ∪ (2, 3) ⊆ ℝ`, the indicator of `(2, 3)` is locally
`0`-Lipschitz yet fails to be globally `0`-Lipschitz. -/
theorem exists_isLocallyLipschitzWith_zero_not_lipschitzWith :
    let U : Set ℝ := Set.Ioo 0 1 ∪ Set.Ioo 2 3
    ∃ f : U → ℝ, IsLocallyLipschitzWith 0 f ∧ ¬ LipschitzWith 0 f := by
  intro U
  let f : U → ℝ := fun u ↦ if (u : ℝ) < 3 / 2 then 0 else 1
  refine ⟨f, ⟨le_rfl, fun u ↦ ?_⟩, fun hlip ↦ ?_⟩
  · rcases u.2 with hu | hu
    · refine ⟨1 - (u : ℝ), sub_pos.mpr hu.2, fun v hv ↦ ?_⟩
      rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, Real.dist_eq, abs_lt] at hv
      have hfu : f u = 0 := by simp [f, show (u : ℝ) < 3 / 2 by linarith [hu.2]]
      have hfv : f v = 0 := by simp [f, show (v : ℝ) < 3 / 2 by linarith]
      simp [hfu, hfv]
    · refine ⟨(u : ℝ) - 2, sub_pos.mpr hu.1, fun v hv ↦ ?_⟩
      rw [Metric.mem_ball, dist_comm, Subtype.dist_eq, Real.dist_eq, abs_lt] at hv
      have hfu : f u = 1 := by simp [f, not_lt.mpr (by linarith [hu.1] : (3 / 2 : ℝ) ≤ u)]
      have hfv : f v = 1 := by simp [f, not_lt.mpr (by linarith : (3 / 2 : ℝ) ≤ v)]
      simp [hfu, hfv]
  · let a : U := ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩
    let b : U := ⟨5 / 2, Or.inr ⟨by norm_num, by norm_num⟩⟩
    have hdist := hlip.dist_le_mul a b
    have hfa : f a = 0 := by simp [f, a]; norm_num
    have hfb : f b = 1 := by simp [f, b]; norm_num
    rw [hfa, hfb] at hdist
    norm_num at hdist

end Witnesses

end Metric
