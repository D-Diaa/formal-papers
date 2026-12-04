module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Meromorphic.Order

import PaperLib.Analysis.Complex.CasoratiWeierstrass
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Isolated Singularities, Identity Principle, and Pole-Order Calculus

This module develops one-variable complex analysis around the sequential identity principle,
isolated singularity classification, meromorphic pole-order calculus, and concrete witnesses on `ℂ`:

1. **Sequential identity theorem**: `Complex.eqOn_zero_of_tendsto_zeros` and
   `Complex.eqOn_of_tendsto_eq` deduce global vanishing or equality on an open preconnected set
   `D ⊆ ℂ` from agreement along a sequence `u : ℕ → ℂ` converging to `p ∈ D` with `u n ≠ p`.
2. **Isolated singularity predicates**: `Complex.HasIsolatedSingularityAt`,
   `Complex.IsRemovableSingularityAt`, `Complex.IsPoleAt`, `Complex.IsPoleOfOrderAt`, and
   `Complex.IsEssentialSingularityAt`, with `_def`, `@[simp, grind =] _iff`, punctured-germ
   congruence (`_congr`), and implication bridges.
3. **Limit characterizations and trichotomy**: `Complex.isRemovableSingularityAt_iff_tendsto`,
   `Complex.isPoleAt_iff_tendsto_norm_atTop`, `Complex.isPoleAt_iff_exists_isPoleOfOrderAt`,
   `Complex.isEssentialSingularityAt_iff_not_tendsto`,
   `Complex.isEssentialSingularityAt_iff_not_tendsto_norm`, and
   `Complex.isolatedSingularity_trichotomy`.
4. **Pole-order calculus and coefficient elimination**:
   `Complex.isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero`, `Complex.isPoleOfOrderAt_deriv`,
   `Complex.isPoleOfOrderAt_iteratedDeriv`, `Complex.isPoleOfOrderAt_comp_affine_iff`,
   `Complex.isPoleOfOrderAt_comp_affine`,
   `Complex.eval_eq_zero_of_isRemovableSingularityAt_mul_pole_add`, and
   `Complex.eval_eq_zero_of_isRemovableSingularityAt_mul_pole_add_analytic`.
5. **Concrete separation witnesses on `ℂ`**: `Complex.isRemovableSingularityAt_const_one_zero`,
   `Complex.isPoleOfOrderAt_sub_zpow_neg`, `Complex.isEssentialSingularityAt_exp_inv_zero`,
   `Complex.not_hasIsolatedSingularityAt_ofReal_re`, and
   `Complex.isolatedSingularity_separation_witnesses`.

## Main declarations

* `Complex.eqOn_zero_of_tendsto_zeros`, `Complex.eqOn_of_tendsto_eq`
* `Complex.HasIsolatedSingularityAt`, `Complex.IsRemovableSingularityAt`, `Complex.IsPoleAt`,
  `Complex.IsPoleOfOrderAt`, `Complex.IsEssentialSingularityAt`
* `Complex.hasIsolatedSingularityAt_iff_eventually_differentiableAt`,
  `Complex.hasIsolatedSingularityAt_iff_exists_ball`,
  `Complex.hasIsolatedSingularityAt_of_meromorphicAt`,
  `Complex.isRemovableSingularityAt_of_analyticAt`,
  `Complex.isRemovableSingularityAt_iff_meromorphicOrderAt_nonneg`,
  `Complex.IsEssentialSingularityAt.dense_image_puncturedBall`
* `Complex.isRemovableSingularityAt_iff_tendsto`, `Complex.isPoleAt_iff_tendsto_norm_atTop`,
  `Complex.isPoleAt_iff_exists_isPoleOfOrderAt`,
  `Complex.isEssentialSingularityAt_iff_not_tendsto`,
  `Complex.isEssentialSingularityAt_iff_not_tendsto_norm`,
  `Complex.isolatedSingularity_trichotomy`
* `Complex.isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero`, `Complex.isPoleOfOrderAt_deriv`,
  `Complex.isPoleOfOrderAt_iteratedDeriv`, `Complex.isPoleOfOrderAt_comp_affine_iff`,
  `Complex.isPoleOfOrderAt_comp_affine`,
  `Complex.eval_eq_zero_of_isRemovableSingularityAt_mul_pole_add`,
  `Complex.eval_eq_zero_of_isRemovableSingularityAt_mul_pole_add_analytic`
* `Complex.isRemovableSingularityAt_const`, `Complex.isRemovableSingularityAt_const_one_zero`,
  `Complex.isPoleOfOrderAt_sub_zpow_neg`, `Complex.not_isPoleOfOrderAt_zero`,
  `Complex.isEssentialSingularityAt_exp_inv_zero`,
  `Complex.not_hasIsolatedSingularityAt_ofReal_re`,
  `Complex.isolatedSingularity_separation_witnesses`
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Complex

section IdentityTheorem

/-- **Sequential identity theorem (zero version)**: if `f : ℂ → ℂ` is complex differentiable on an
open preconnected set `D ⊆ ℂ` and vanishes along a sequence `u : ℕ → ℂ` converging to `p ∈ D` with
`u n ≠ p` for all `n`, then `f` vanishes identically on `D`. -/
theorem eqOn_zero_of_tendsto_zeros {D : Set ℂ} {f : ℂ → ℂ} {p : ℂ} {u : ℕ → ℂ}
    (hD_open : IsOpen D) (hD_pre : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hp : p ∈ D) (hu_ne : ∀ n, u n ≠ p) (hu_lim : Tendsto u atTop (𝓝 p))
    (hfu : ∀ n, f (u n) = 0) :
    EqOn f 0 D := by
  have hfan : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD_open
  have hu_nhdsNE : Tendsto u atTop (𝓝[≠] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_ne⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] p, f z = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨n, hn⟩ := (hu_nhdsNE.eventually hs).exists
    exact ⟨u n, hn, hfu n⟩
  exact hfan.eqOn_zero_of_preconnected_of_frequently_eq_zero hD_pre hp hfreq

/-- **Sequential identity theorem (two-function version)**: if `f, g : ℂ → ℂ` are complex
differentiable on an open preconnected set `D ⊆ ℂ` and agree along a sequence `u : ℕ → ℂ`
converging to `p ∈ D` with `u n ≠ p` for all `n`, then `f` and `g` agree on `D`. -/
theorem eqOn_of_tendsto_eq {D : Set ℂ} {f g : ℂ → ℂ} {p : ℂ} {u : ℕ → ℂ}
    (hD_open : IsOpen D) (hD_pre : IsPreconnected D)
    (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    (hp : p ∈ D) (hu_ne : ∀ n, u n ≠ p) (hu_lim : Tendsto u atTop (𝓝 p))
    (hfg : ∀ n, f (u n) = g (u n)) :
    EqOn f g D := fun _ hz ↦
  sub_eq_zero.mp <| eqOn_zero_of_tendsto_zeros hD_open hD_pre (hf.sub hg) hp hu_ne hu_lim
    (fun n ↦ sub_eq_zero.mpr (hfg n)) hz

end IdentityTheorem

section ClassificationDefs

/-- `f : ℂ → ℂ` has an *isolated singularity* at `p : ℂ` if `f` is complex differentiable on a
punctured neighborhood `U \ {p}` for some `U ∈ 𝓝 p`. -/
def HasIsolatedSingularityAt (f : ℂ → ℂ) (p : ℂ) : Prop :=
  ∃ U ∈ 𝓝 p, DifferentiableOn ℂ f (U \ {p})

/-- Definitional equivalence for `Complex.HasIsolatedSingularityAt`. -/
theorem hasIsolatedSingularityAt_def (f : ℂ → ℂ) (p : ℂ) :
    HasIsolatedSingularityAt f p ↔ ∃ U ∈ 𝓝 p, DifferentiableOn ℂ f (U \ {p}) :=
  Iff.rfl

/-- Simp characterization of `Complex.HasIsolatedSingularityAt`. -/
@[simp, grind =]
theorem hasIsolatedSingularityAt_iff {f : ℂ → ℂ} {p : ℂ} :
    HasIsolatedSingularityAt f p ↔ ∃ U ∈ 𝓝 p, DifferentiableOn ℂ f (U \ {p}) :=
  Iff.rfl

/-- `f : ℂ → ℂ` has a *removable singularity* at `p : ℂ` if it agrees on a punctured neighborhood
of `p` with a function `g : ℂ → ℂ` analytic at `p`. -/
def IsRemovableSingularityAt (f : ℂ → ℂ) (p : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ f =ᶠ[𝓝[≠] p] g

/-- Definitional equivalence for `Complex.IsRemovableSingularityAt`. -/
theorem isRemovableSingularityAt_def (f : ℂ → ℂ) (p : ℂ) :
    IsRemovableSingularityAt f p ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ f =ᶠ[𝓝[≠] p] g :=
  Iff.rfl

/-- Simp characterization of `Complex.IsRemovableSingularityAt`. -/
@[simp, grind =]
theorem isRemovableSingularityAt_iff {f : ℂ → ℂ} {p : ℂ} :
    IsRemovableSingularityAt f p ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ f =ᶠ[𝓝[≠] p] g :=
  Iff.rfl

/-- `f : ℂ → ℂ` has a *pole* at `p : ℂ` if it is meromorphic at `p` with strictly negative
meromorphic order. -/
def IsPoleAt (f : ℂ → ℂ) (p : ℂ) : Prop :=
  MeromorphicAt f p ∧ meromorphicOrderAt f p < 0

/-- Definitional equivalence for `Complex.IsPoleAt`. -/
theorem isPoleAt_def (f : ℂ → ℂ) (p : ℂ) :
    IsPoleAt f p ↔ MeromorphicAt f p ∧ meromorphicOrderAt f p < 0 :=
  Iff.rfl

/-- Simp characterization of `Complex.IsPoleAt`. -/
@[simp, grind =]
theorem isPoleAt_iff {f : ℂ → ℂ} {p : ℂ} :
    IsPoleAt f p ↔ MeromorphicAt f p ∧ meromorphicOrderAt f p < 0 :=
  Iff.rfl

/-- `f : ℂ → ℂ` has a *pole of order `k`* at `p : ℂ` if `0 < k`, `f` is meromorphic at `p`, and
`meromorphicOrderAt f p = -(k : ℤ)`. -/
def IsPoleOfOrderAt (f : ℂ → ℂ) (p : ℂ) (k : ℕ) : Prop :=
  0 < k ∧ MeromorphicAt f p ∧ meromorphicOrderAt f p = -(k : ℤ)

/-- Definitional equivalence for `Complex.IsPoleOfOrderAt`. -/
theorem isPoleOfOrderAt_def (f : ℂ → ℂ) (p : ℂ) (k : ℕ) :
    IsPoleOfOrderAt f p k ↔
      0 < k ∧ MeromorphicAt f p ∧ meromorphicOrderAt f p = -(k : ℤ) :=
  Iff.rfl

/-- Simp characterization of `Complex.IsPoleOfOrderAt`. -/
@[simp, grind =]
theorem isPoleOfOrderAt_iff {f : ℂ → ℂ} {p : ℂ} {k : ℕ} :
    IsPoleOfOrderAt f p k ↔
      0 < k ∧ MeromorphicAt f p ∧ meromorphicOrderAt f p = -(k : ℤ) :=
  Iff.rfl

/-- `f : ℂ → ℂ` has an *essential singularity* at `p : ℂ` if `f` has an isolated singularity at
`p` and is not meromorphic at `p`. -/
def IsEssentialSingularityAt (f : ℂ → ℂ) (p : ℂ) : Prop :=
  HasIsolatedSingularityAt f p ∧ ¬ MeromorphicAt f p

/-- Definitional equivalence for `Complex.IsEssentialSingularityAt`. -/
theorem isEssentialSingularityAt_def (f : ℂ → ℂ) (p : ℂ) :
    IsEssentialSingularityAt f p ↔ HasIsolatedSingularityAt f p ∧ ¬ MeromorphicAt f p :=
  Iff.rfl

/-- Simp characterization of `Complex.IsEssentialSingularityAt`. -/
@[simp, grind =]
theorem isEssentialSingularityAt_iff {f : ℂ → ℂ} {p : ℂ} :
    IsEssentialSingularityAt f p ↔ HasIsolatedSingularityAt f p ∧ ¬ MeromorphicAt f p :=
  Iff.rfl

end ClassificationDefs

section BasicAPI

/-- `f` has an isolated singularity at `p` if and only if `f` is complex differentiable at all
points in some punctured neighborhood of `p`. -/
theorem hasIsolatedSingularityAt_iff_eventually_differentiableAt {f : ℂ → ℂ} {p : ℂ} :
    HasIsolatedSingularityAt f p ↔ ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z := by
  constructor
  · rintro ⟨U, hU, hf⟩
    have hV_open : IsOpen (interior U \ {p}) := isOpen_interior.sdiff isClosed_singleton
    filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hU), self_mem_nhdsWithin]
      with z hz hzne
    exact (hf.mono (sdiff_subset_sdiff_left interior_subset)).differentiableAt
      (hV_open.mem_nhds ⟨hz, hzne⟩)
  · intro h
    rw [eventually_nhdsWithin_iff] at h
    exact ⟨{z | z ≠ p → DifferentiableAt ℂ f z}, h, fun _ hz ↦ (hz.1 hz.2).differentiableWithinAt⟩

/-- `f` has an isolated singularity at `p` if and only if there exists `r > 0` such that `f` is
complex differentiable on the punctured open ball `Metric.ball p r \ {p}`. -/
theorem hasIsolatedSingularityAt_iff_exists_ball {f : ℂ → ℂ} {p : ℂ} :
    HasIsolatedSingularityAt f p ↔ ∃ r > 0, DifferentiableOn ℂ f (ball p r \ {p}) := by
  constructor
  · rintro ⟨U, hU, hf⟩
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    exact ⟨r, hr, hf.mono (sdiff_subset_sdiff_left hball)⟩
  · rintro ⟨r, hr, hf⟩
    exact ⟨ball p r, ball_mem_nhds p hr, hf⟩

/-- Having an isolated singularity at `p` depends only on the punctured germ of `f` at `p`. -/
theorem hasIsolatedSingularityAt_congr {f g : ℂ → ℂ} {p : ℂ} (hfg : f =ᶠ[𝓝[≠] p] g) :
    HasIsolatedSingularityAt f p ↔ HasIsolatedSingularityAt g p := by
  simp_rw [hasIsolatedSingularityAt_iff_eventually_differentiableAt]
  have heq : ∀ᶠ z in 𝓝[≠] p, f =ᶠ[𝓝 z] g := by
    obtain ⟨U, hU_sub, hU_open, hpU⟩ :=
      _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hfg)
    have hU_punct_open : IsOpen (U \ {p}) := hU_open.sdiff isClosed_singleton
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hpU), self_mem_nhdsWithin]
      with z hz hzne
    filter_upwards [hU_punct_open.mem_nhds ⟨hz, hzne⟩] with w hw
    exact hU_sub hw.1 hw.2
  constructor <;> intro h
  · filter_upwards [h, heq] with z hfz hzw using hfz.congr_of_eventuallyEq hzw.symm
  · filter_upwards [h, heq] with z hgz hzw using hgz.congr_of_eventuallyEq hzw

/-- Every function meromorphic at `p : ℂ` has an isolated singularity at `p`. -/
theorem hasIsolatedSingularityAt_of_meromorphicAt {f : ℂ → ℂ} {p : ℂ} (hf : MeromorphicAt f p) :
    HasIsolatedSingularityAt f p := by
  rw [hasIsolatedSingularityAt_iff_eventually_differentiableAt]
  filter_upwards [hf.eventually_analyticAt] with z hz using hz.differentiableAt

/-- Having a removable singularity at `p` depends only on the punctured germ of `f` at `p`. -/
theorem isRemovableSingularityAt_congr {f g : ℂ → ℂ} {p : ℂ} (hfg : f =ᶠ[𝓝[≠] p] g) :
    IsRemovableSingularityAt f p ↔ IsRemovableSingularityAt g p :=
  ⟨fun ⟨h, hh, hfh⟩ ↦ ⟨h, hh, hfg.symm.trans hfh⟩,
    fun ⟨h, hh, hgh⟩ ↦ ⟨h, hh, hfg.trans hgh⟩⟩

/-- Every function analytic at `p : ℂ` has a removable singularity at `p`. -/
theorem isRemovableSingularityAt_of_analyticAt {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    IsRemovableSingularityAt f p :=
  ⟨f, hf, EventuallyEq.rfl⟩

/-- A function with a removable singularity at `p` is meromorphic at `p`. -/
theorem IsRemovableSingularityAt.meromorphicAt {f : ℂ → ℂ} {p : ℂ}
    (hf : IsRemovableSingularityAt f p) : MeromorphicAt f p := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact hg.meromorphicAt.congr hfg.symm

/-- A function with a removable singularity at `p` has nonnegative meromorphic order at `p`. -/
theorem IsRemovableSingularityAt.meromorphicOrderAt_nonneg {f : ℂ → ℂ} {p : ℂ}
    (hf : IsRemovableSingularityAt f p) : 0 ≤ meromorphicOrderAt f p := by
  obtain ⟨g, hg, hfg⟩ := hf
  rw [meromorphicOrderAt_congr hfg]
  exact hg.meromorphicOrderAt_nonneg

/-- A function with a removable singularity at `p` has an isolated singularity at `p`. -/
theorem IsRemovableSingularityAt.hasIsolatedSingularityAt {f : ℂ → ℂ} {p : ℂ}
    (hf : IsRemovableSingularityAt f p) : HasIsolatedSingularityAt f p :=
  hasIsolatedSingularityAt_of_meromorphicAt hf.meromorphicAt

/-- A function meromorphic at `p` has a removable singularity at `p` if and only if its meromorphic
order at `p` is nonnegative. -/
theorem isRemovableSingularityAt_iff_meromorphicOrderAt_nonneg {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) :
    IsRemovableSingularityAt f p ↔ 0 ≤ meromorphicOrderAt f p :=
  hf.meromorphicOrderAt_nonneg_iff.symm

/-- Having a pole at `p` depends only on the punctured germ of `f` at `p`. -/
theorem isPoleAt_congr {f g : ℂ → ℂ} {p : ℂ} (hfg : f =ᶠ[𝓝[≠] p] g) :
    IsPoleAt f p ↔ IsPoleAt g p := by
  simp only [isPoleAt_iff, meromorphicOrderAt_congr hfg]
  exact and_congr_left' ⟨fun h ↦ h.congr hfg, fun h ↦ h.congr hfg.symm⟩

/-- A function with a pole at `p` is meromorphic at `p`. -/
theorem IsPoleAt.meromorphicAt {f : ℂ → ℂ} {p : ℂ} (hf : IsPoleAt f p) : MeromorphicAt f p :=
  hf.1

/-- A function with a pole at `p` has strictly negative meromorphic order at `p`. -/
theorem IsPoleAt.meromorphicOrderAt_neg {f : ℂ → ℂ} {p : ℂ} (hf : IsPoleAt f p) :
    meromorphicOrderAt f p < 0 :=
  hf.2

/-- A function with a pole at `p` has an isolated singularity at `p`. -/
theorem IsPoleAt.hasIsolatedSingularityAt {f : ℂ → ℂ} {p : ℂ} (hf : IsPoleAt f p) :
    HasIsolatedSingularityAt f p :=
  hasIsolatedSingularityAt_of_meromorphicAt hf.meromorphicAt

/-- A pole at `p` cannot be a removable singularity at `p`. -/
theorem IsPoleAt.not_isRemovableSingularityAt {f : ℂ → ℂ} {p : ℂ} (hf : IsPoleAt f p) :
    ¬ IsRemovableSingularityAt f p := fun hrem ↦
  not_lt_of_ge hrem.meromorphicOrderAt_nonneg hf.meromorphicOrderAt_neg

/-- Having a pole of order `k` at `p` depends only on the punctured germ of `f` at `p`. -/
theorem isPoleOfOrderAt_congr {f g : ℂ → ℂ} {p : ℂ} {k : ℕ} (hfg : f =ᶠ[𝓝[≠] p] g) :
    IsPoleOfOrderAt f p k ↔ IsPoleOfOrderAt g p k := by
  simp only [isPoleOfOrderAt_iff, meromorphicOrderAt_congr hfg]
  exact and_congr_right fun _ ↦ and_congr_left' ⟨fun h ↦ h.congr hfg, fun h ↦ h.congr hfg.symm⟩

/-- The order `k` of a pole is strictly positive. -/
theorem IsPoleOfOrderAt.pos {f : ℂ → ℂ} {p : ℂ} {k : ℕ} (hf : IsPoleOfOrderAt f p k) : 0 < k :=
  hf.1

/-- A function with a pole of order `k` at `p` is meromorphic at `p`. -/
theorem IsPoleOfOrderAt.meromorphicAt {f : ℂ → ℂ} {p : ℂ} {k : ℕ} (hf : IsPoleOfOrderAt f p k) :
    MeromorphicAt f p :=
  hf.2.1

/-- The meromorphic order at a pole of order `k` equals `-(k : ℤ)`. -/
theorem IsPoleOfOrderAt.meromorphicOrderAt_eq {f : ℂ → ℂ} {p : ℂ} {k : ℕ}
    (hf : IsPoleOfOrderAt f p k) :
    meromorphicOrderAt f p = -(k : ℤ) :=
  hf.2.2

/-- A pole of order `k` is in particular a pole. -/
theorem IsPoleOfOrderAt.isPoleAt {f : ℂ → ℂ} {p : ℂ} {k : ℕ} (hf : IsPoleOfOrderAt f p k) :
    IsPoleAt f p := by
  refine ⟨hf.meromorphicAt, ?_⟩
  rw [hf.meromorphicOrderAt_eq]
  exact WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr (Int.natCast_pos.mpr hf.pos))

/-- The order of a pole at `p` is uniquely determined. -/
theorem IsPoleOfOrderAt.unique {f : ℂ → ℂ} {p : ℂ} {k₁ k₂ : ℕ}
    (h₁ : IsPoleOfOrderAt f p k₁) (h₂ : IsPoleOfOrderAt f p k₂) : k₁ = k₂ := by
  have heq : (-(k₁ : ℤ) : WithTop ℤ) = (-(k₂ : ℤ) : WithTop ℤ) :=
    h₁.meromorphicOrderAt_eq.symm.trans h₂.meromorphicOrderAt_eq
  exact Int.ofNat_inj.mp (neg_inj.mp (WithTop.coe_inj.mp heq))

/-- Having an essential singularity at `p` depends only on the punctured germ of `f` at `p`. -/
theorem isEssentialSingularityAt_congr {f g : ℂ → ℂ} {p : ℂ} (hfg : f =ᶠ[𝓝[≠] p] g) :
    IsEssentialSingularityAt f p ↔ IsEssentialSingularityAt g p := by
  simp only [isEssentialSingularityAt_iff, hasIsolatedSingularityAt_congr hfg]
  exact and_congr_right fun _ ↦ not_congr ⟨fun h ↦ h.congr hfg, fun h ↦ h.congr hfg.symm⟩

/-- A function with an essential singularity at `p` has an isolated singularity at `p`. -/
theorem IsEssentialSingularityAt.hasIsolatedSingularityAt {f : ℂ → ℂ} {p : ℂ}
    (hf : IsEssentialSingularityAt f p) : HasIsolatedSingularityAt f p :=
  hf.1

/-- A function with an essential singularity at `p` is not meromorphic at `p`. -/
theorem IsEssentialSingularityAt.not_meromorphicAt {f : ℂ → ℂ} {p : ℂ}
    (hf : IsEssentialSingularityAt f p) : ¬ MeromorphicAt f p :=
  hf.2

/-- An essential singularity at `p` is not removable. -/
theorem IsEssentialSingularityAt.not_isRemovableSingularityAt {f : ℂ → ℂ} {p : ℂ}
    (hf : IsEssentialSingularityAt f p) : ¬ IsRemovableSingularityAt f p := fun hrem ↦
  hf.not_meromorphicAt hrem.meromorphicAt

/-- An essential singularity at `p` is not a pole. -/
theorem IsEssentialSingularityAt.not_isPoleAt {f : ℂ → ℂ} {p : ℂ}
    (hf : IsEssentialSingularityAt f p) : ¬ IsPoleAt f p := fun hpole ↦
  hf.not_meromorphicAt hpole.meromorphicAt

/-- **Casorati--Weierstrass density at an essential singularity**: if `f` has an essential
singularity at `p` and is complex differentiable on `Metric.ball p r \ {p}` (`0 < r`), then
`f '' (Metric.ball p r \ {p})` is dense in `ℂ`. -/
theorem IsEssentialSingularityAt.dense_image_puncturedBall {f : ℂ → ℂ} {p : ℂ} {r : ℝ}
    (hf : IsEssentialSingularityAt f p) (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ f (ball p r \ {p})) :
    Dense (f '' (ball p r \ {p})) :=
  (dense_image_puncturedBall_or_meromorphicAt hr hdiff).resolve_right fun h ↦
    hf.not_meromorphicAt h.2

end BasicAPI

section ClassificationTheorems

/-- **Riemann's limit characterization of removable singularities**: assuming `f` has an isolated
singularity at `p`, `f` has a removable singularity at `p` if and only if `f` approaches a finite
complex limit along `𝓝[≠] p`. -/
theorem isRemovableSingularityAt_iff_tendsto {f : ℂ → ℂ} {p : ℂ}
    (hf : HasIsolatedSingularityAt f p) :
    IsRemovableSingularityAt f p ↔ ∃ L : ℂ, Tendsto f (𝓝[≠] p) (𝓝 L) := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    exact ⟨g p, hg.continuousAt.continuousWithinAt.tendsto.congr' hfg.symm⟩
  · rintro ⟨L, hL⟩
    let g : ℂ → ℂ := update f p L
    have hfg : f =ᶠ[𝓝[≠] p] g := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (update_of_ne hz L f).symm
    have hg_diff : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ g z := by
      have hf_diff := hasIsolatedSingularityAt_iff_eventually_differentiableAt.mp hf
      filter_upwards [hf_diff, self_mem_nhdsWithin] with z hfz hzne
      refine hfz.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hzne] with w hw using update_of_ne hw L f
    exact ⟨g, analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hg_diff
      (continuousAt_update_same.mpr hL), hfg⟩

/-- **Limit characterization of poles**: assuming `f` has an isolated singularity at `p`, `f` has
a pole at `p` if and only if `‖f z‖ → +∞` as `z → p` along `𝓝[≠] p`. -/
theorem isPoleAt_iff_tendsto_norm_atTop {f : ℂ → ℂ} {p : ℂ}
    (hf : HasIsolatedSingularityAt f p) :
    IsPoleAt f p ↔ Tendsto (fun z ↦ ‖f z‖) (𝓝[≠] p) atTop := by
  constructor
  · intro hpole
    exact tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg hpole.meromorphicOrderAt_neg)
  · intro htop
    obtain ⟨r₀, hr₀, hdiff₀⟩ := hasIsolatedSingularityAt_iff_exists_ball.mp hf
    obtain ⟨r₁, hr₁, hball₁⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
      (htop.eventually (eventually_ge_atTop (1 : ℝ)))
    let r : ℝ := min r₀ r₁
    have hdiff : DifferentiableOn ℂ f (ball p r \ {p}) :=
      hdiff₀.mono (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _)))
    have hmiss : ∀ z ∈ ball p r \ {p}, (1 : ℝ) ≤ ‖f z - 0‖ := fun z hz ↦ by
      rw [sub_zero]
      exact hball₁ ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
    have hmer : MeromorphicAt f p :=
      (casoratiWeierstrass_at_point (lt_min hr₀ hr₁) one_pos hdiff hmiss).2
    exact ⟨hmer, (tendsto_cobounded_iff_meromorphicOrderAt_neg hmer).mp
      (tendsto_norm_atTop_iff_cobounded.mp htop)⟩

/-- `f` has a pole at `p` if and only if `f` has a pole of some positive natural order `k` at
`p`. -/
theorem isPoleAt_iff_exists_isPoleOfOrderAt {f : ℂ → ℂ} {p : ℂ} :
    IsPoleAt f p ↔ ∃ k : ℕ, IsPoleOfOrderAt f p k := by
  constructor
  · rintro ⟨hmer, hneg⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hneg.ne_top
    have hm_neg : m < 0 := WithTop.coe_lt_coe.mp (hm ▸ hneg)
    refine ⟨(-m).toNat, by omega, hmer, ?_⟩
    have hcast : -(((-m).toNat : ℕ) : ℤ) = m := by omega
    rw [← hm, ← WithTop.LinearOrderedAddCommGroup.coe_neg, hcast]
  · rintro ⟨_, hk⟩
    exact hk.isPoleAt

/-- **Complex-limit characterization of essential singularities**: assuming `f` has an isolated
singularity at `p`, `f` has an essential singularity at `p` if and only if `f` approaches neither
a finite complex limit nor infinity in norm along `𝓝[≠] p`. -/
theorem isEssentialSingularityAt_iff_not_tendsto {f : ℂ → ℂ} {p : ℂ}
    (hf : HasIsolatedSingularityAt f p) :
    IsEssentialSingularityAt f p ↔
      (¬ ∃ L : ℂ, Tendsto f (𝓝[≠] p) (𝓝 L)) ∧ ¬ Tendsto (fun z ↦ ‖f z‖) (𝓝[≠] p) atTop := by
  rw [← isRemovableSingularityAt_iff_tendsto hf, ← isPoleAt_iff_tendsto_norm_atTop hf]
  refine ⟨fun hess ↦ ⟨hess.not_isRemovableSingularityAt, hess.not_isPoleAt⟩,
    fun ⟨hnrem, hnpole⟩ ↦ ⟨hf, fun hmer ↦ ?_⟩⟩
  rcases lt_or_ge (meromorphicOrderAt f p) 0 with hlt | hge
  · exact hnpole ⟨hmer, hlt⟩
  · exact hnrem ((isRemovableSingularityAt_iff_meromorphicOrderAt_nonneg hmer).mpr hge)

/-- **Modulus-limit characterization of essential singularities**: assuming `f` has an isolated
singularity at `p`, `f` has an essential singularity at `p` if and only if `‖f z‖` approaches
neither a finite real limit nor `+∞` along `𝓝[≠] p`. -/
theorem isEssentialSingularityAt_iff_not_tendsto_norm {f : ℂ → ℂ} {p : ℂ}
    (hf : HasIsolatedSingularityAt f p) :
    IsEssentialSingularityAt f p ↔
      (¬ ∃ L : ℝ, Tendsto (fun z ↦ ‖f z‖) (𝓝[≠] p) (𝓝 L)) ∧
        ¬ Tendsto (fun z ↦ ‖f z‖) (𝓝[≠] p) atTop := by
  rw [isEssentialSingularityAt_iff_not_tendsto hf]
  refine and_congr_left fun _ ↦ ⟨fun hC ⟨L, hL⟩ ↦ ?_, fun hR ⟨L, hL⟩ ↦ hR ⟨‖L‖, hL.norm⟩⟩
  obtain ⟨r₀, hr₀, hdiff₀⟩ := hasIsolatedSingularityAt_iff_exists_ball.mp hf
  obtain ⟨r₁, hr₁, hball₁⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp
    (hL.eventually (Iio_mem_nhds (lt_add_one L)))
  let r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hdiff : DifferentiableOn ℂ f (ball p r \ {p}) :=
    hdiff₀.mono (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _)))
  have hbdd : BddAbove (norm ∘ f '' (ball p r \ {p})) := by
    refine ⟨L + 1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hball₁ ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩).le
  have hupd := differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds p hr) hdiff hbdd
  have hrem : IsRemovableSingularityAt f p := by
    refine ⟨update f p (limUnder (𝓝[≠] p) f), hupd.analyticAt (ball_mem_nhds p hr), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using (update_of_ne hz _ f).symm
  exact hC ((isRemovableSingularityAt_iff_tendsto hf).mp hrem)

/-- **Classification trichotomy for isolated singularities**: every isolated singularity of
`f : ℂ → ℂ` at `p : ℂ` is exclusively removable, a pole, or essential. -/
theorem isolatedSingularity_trichotomy {f : ℂ → ℂ} {p : ℂ}
    (hf : HasIsolatedSingularityAt f p) :
    (IsRemovableSingularityAt f p ∧ ¬ IsPoleAt f p ∧ ¬ IsEssentialSingularityAt f p) ∨
    (¬ IsRemovableSingularityAt f p ∧ IsPoleAt f p ∧ ¬ IsEssentialSingularityAt f p) ∨
    (¬ IsRemovableSingularityAt f p ∧ ¬ IsPoleAt f p ∧ IsEssentialSingularityAt f p) := by
  by_cases hmer : MeromorphicAt f p
  · rcases lt_or_ge (meromorphicOrderAt f p) 0 with hlt | hge
    · right; left
      have hpole : IsPoleAt f p := ⟨hmer, hlt⟩
      exact ⟨hpole.not_isRemovableSingularityAt, hpole, fun hess ↦ hess.not_meromorphicAt hmer⟩
    · left
      have hrem : IsRemovableSingularityAt f p :=
        (isRemovableSingularityAt_iff_meromorphicOrderAt_nonneg hmer).mpr hge
      exact ⟨hrem, fun hpole ↦ hpole.not_isRemovableSingularityAt hrem,
        fun hess ↦ hess.not_meromorphicAt hmer⟩
  · right; right
    have hess : IsEssentialSingularityAt f p := ⟨hf, hmer⟩
    exact ⟨hess.not_isRemovableSingularityAt, hess.not_isPoleAt, hess⟩

end ClassificationTheorems

section PoleOrderCalculus

/-- A function `f : ℂ → ℂ` has a pole of order `k` at `p` if and only if `0 < k`, `f` is
meromorphic at `p`, and `(z - p) ^ k * f z` converges to a nonzero complex limit as `z → p` along
`𝓝[≠] p`. -/
theorem isPoleOfOrderAt_iff_tendsto_mul_pow_ne_zero {f : ℂ → ℂ} {p : ℂ} {k : ℕ} :
    IsPoleOfOrderAt f p k ↔
      0 < k ∧ MeromorphicAt f p ∧
        ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z ↦ (z - p) ^ k * f z) (𝓝[≠] p) (𝓝 c) := by
  rw [isPoleOfOrderAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hmer ↦ ?_
  have hpow : MeromorphicAt ((· - p) ^ k) p := by fun_prop
  have hfn : ((fun x : ℂ ↦ x - p) ^ k * f) = fun z ↦ (z - p) ^ k * f z := by ext z; simp
  have hmul_iff :
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z ↦ (z - p) ^ k * f z) (𝓝[≠] p) (𝓝 c)) ↔
        meromorphicOrderAt (((· - p) ^ k) * f) p = 0 := by
    simpa [hfn, exists_prop] using tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hpow.mul hmer)
  rw [hmul_iff, meromorphicOrderAt_mul hpow hmer, meromorphicOrderAt_pow_id_sub_const]
  cases ho : meromorphicOrderAt f p with
  | top => exact ⟨fun h ↦ absurd h WithTop.top_ne_coe, fun h ↦ by simp at h⟩
  | coe m =>
    rw [← WithTop.coe_zero, ← WithTop.coe_natCast, ← WithTop.coe_add,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_inj, WithTop.coe_inj]
    constructor <;> intro h <;> omega

/-- Differentiating a function with a pole of order `k` at `p` increases the pole order to
`k + 1`. -/
theorem isPoleOfOrderAt_deriv {f : ℂ → ℂ} {p : ℂ} {k : ℕ} (hf : IsPoleOfOrderAt f p k) :
    IsPoleOfOrderAt (deriv f) p (k + 1) := by
  refine ⟨Nat.succ_pos k, hf.meromorphicAt.deriv, ?_⟩
  have hne : ((-(k : ℤ) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hf.pos.ne'))
  rw [meromorphicOrderAt_deriv_eq_sub_one hne hf.meromorphicOrderAt_eq]
  congr 1
  push_cast
  ring

/-- Taking the `n`-th derivative of a function with a pole of order `k` at `p` produces a pole of
order `k + n`. -/
theorem isPoleOfOrderAt_iteratedDeriv {f : ℂ → ℂ} {p : ℂ} {k : ℕ}
    (hf : IsPoleOfOrderAt f p k) (n : ℕ) :
    IsPoleOfOrderAt (iteratedDeriv n f) p (k + n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ, ← Nat.add_assoc]
    exact isPoleOfOrderAt_deriv ih

/-- Composition with a non-degenerate complex affine map `u ↦ m * u + b` (`m ≠ 0`) preserves poles
of exact order `k`. -/
theorem isPoleOfOrderAt_comp_affine_iff {f : ℂ → ℂ} {p m b : ℂ} {k : ℕ} (hm : m ≠ 0) :
    IsPoleOfOrderAt (fun u ↦ f (m * u + b)) p k ↔ IsPoleOfOrderAt f (m * p + b) k := by
  let φ : ℂ → ℂ := fun u ↦ m * u + b
  have hφ : AnalyticAt ℂ φ p := by fun_prop
  have hφ' : deriv φ p ≠ 0 := by
    have h1 : HasDerivAt (fun u : ℂ ↦ m * u + b) (m * 1) p :=
      ((hasDerivAt_id p).const_mul m).add_const b
    rwa [(by simpa only [mul_one] using h1 : HasDerivAt φ m p).deriv]
  change IsPoleOfOrderAt (f ∘ φ) p k ↔ IsPoleOfOrderAt f (φ p) k
  rw [isPoleOfOrderAt_iff, isPoleOfOrderAt_iff,
    meromorphicAt_comp_iff_of_deriv_ne_zero hφ hφ',
    meromorphicOrderAt_comp_of_deriv_ne_zero hφ hφ']

/-- If `f` has a pole of order `k` at `m * p + b` with `m ≠ 0`, then `u ↦ f (m * u + b)` has a
pole of order `k` at `p`. -/
theorem isPoleOfOrderAt_comp_affine {f : ℂ → ℂ} {p m b : ℂ} {k : ℕ} (hm : m ≠ 0)
    (hf : IsPoleOfOrderAt f (m * p + b) k) :
    IsPoleOfOrderAt (fun u ↦ f (m * u + b)) p k :=
  (isPoleOfOrderAt_comp_affine_iff hm).mpr hf

/-- **Pole-coefficient elimination**: if `g` is analytic at `p`, `f` has a pole of order `k` at `p`,
`h` is meromorphic at `p` of strictly greater meromorphic order `(-(k : ℤ) : WithTop ℤ) <
meromorphicOrderAt h p`, and `z ↦ g z * f z + h z` has a removable singularity at `p`, then
`g p = 0`. -/
theorem eval_eq_zero_of_isRemovableSingularityAt_mul_pole_add {g f h : ℂ → ℂ} {p : ℂ} {k : ℕ}
    (hg : AnalyticAt ℂ g p) (hf : IsPoleOfOrderAt f p k) (hh : MeromorphicAt h p)
    (hord : (-(k : ℤ) : WithTop ℤ) < meromorphicOrderAt h p)
    (hrem : IsRemovableSingularityAt (fun z ↦ g z * f z + h z) p) :
    g p = 0 := by
  by_contra hg_ne
  have hgf_ord : meromorphicOrderAt (fun z ↦ g z * f z) p = -(k : ℤ) := by
    change meromorphicOrderAt (g * f) p = _
    rw [meromorphicOrderAt_mul_of_ne_zero hg hg_ne, hf.meromorphicOrderAt_eq]
  have hlt : meromorphicOrderAt (fun z ↦ g z * f z) p < meromorphicOrderAt h p := by
    rwa [hgf_ord]
  have hsum_ord : meromorphicOrderAt (fun z ↦ g z * f z + h z) p = -(k : ℤ) :=
    (meromorphicOrderAt_add_eq_left_of_lt (f₁ := fun z ↦ g z * f z) hh hlt).trans hgf_ord
  have hneg : meromorphicOrderAt (fun z ↦ g z * f z + h z) p < 0 := by
    rw [hsum_ord]
    exact WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr (Int.natCast_pos.mpr hf.pos))
  exact not_lt_of_ge hrem.meromorphicOrderAt_nonneg hneg

/-- **Pole-coefficient elimination with analytic remainder**: if `g` and `h` are analytic at `p`,
`f` has a pole of order `k` at `p`, and `z ↦ g z * f z + h z` has a removable singularity at `p`,
then `g p = 0`. -/
theorem eval_eq_zero_of_isRemovableSingularityAt_mul_pole_add_analytic {g f h : ℂ → ℂ} {p : ℂ}
    {k : ℕ} (hg : AnalyticAt ℂ g p) (hf : IsPoleOfOrderAt f p k) (hh : AnalyticAt ℂ h p)
    (hrem : IsRemovableSingularityAt (fun z ↦ g z * f z + h z) p) :
    g p = 0 := by
  have hneg : (-(k : ℤ) : WithTop ℤ) < 0 :=
    WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr (Int.natCast_pos.mpr hf.pos))
  exact eval_eq_zero_of_isRemovableSingularityAt_mul_pole_add hg hf hh.meromorphicAt
    (lt_of_lt_of_le hneg hh.meromorphicOrderAt_nonneg) hrem

end PoleOrderCalculus

section Witnesses

/-- Every constant function has a removable singularity at every point `p : ℂ`. -/
theorem isRemovableSingularityAt_const (c p : ℂ) :
    IsRemovableSingularityAt (fun _ : ℂ ↦ c) p :=
  isRemovableSingularityAt_of_analyticAt analyticAt_const

/-- Concrete removable-singularity witness: `fun _ : ℂ ↦ (1 : ℂ)` at `0`. -/
theorem isRemovableSingularityAt_const_one_zero :
    IsRemovableSingularityAt (fun _ : ℂ ↦ (1 : ℂ)) 0 :=
  isRemovableSingularityAt_const 1 0

/-- Concrete order-`k` pole witness: `z ↦ (z - p) ^ (-(k : ℤ))` has a pole of order `k` at `p`
for every `k > 0`. -/
theorem isPoleOfOrderAt_sub_zpow_neg (p : ℂ) {k : ℕ} (hk : 0 < k) :
    IsPoleOfOrderAt (fun z : ℂ ↦ (z - p) ^ (-(k : ℤ))) p k :=
  ⟨hk, by fun_prop, meromorphicOrderAt_zpow_id_sub_const (x := p) (n := -(k : ℤ))⟩

/-- No function has a pole of order `0`. -/
theorem not_isPoleOfOrderAt_zero (f : ℂ → ℂ) (p : ℂ) : ¬ IsPoleOfOrderAt f p 0 := fun h ↦
  Nat.lt_irrefl 0 h.pos

/-- Concrete essential-singularity witness: `z ↦ Complex.exp z⁻¹` has an essential singularity at
`0`. -/
theorem isEssentialSingularityAt_exp_inv_zero :
    IsEssentialSingularityAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0 := by
  have hiso : HasIsolatedSingularityAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0 :=
    ⟨univ, univ_mem, fun z hz ↦
      (Complex.differentiableAt_exp.comp z (differentiableAt_inv hz.2)).differentiableWithinAt⟩
  rw [isEssentialSingularityAt_iff_not_tendsto hiso]
  have hnat_pos : ∀ n : ℕ, (0 : ℝ) < (n + 1 : ℕ) := fun n ↦ Nat.cast_pos.mpr (Nat.succ_pos n)
  have hu_real : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  constructor
  · rintro ⟨L, hL⟩
    let u : ℕ → ℂ := fun n ↦ Complex.ofReal ((n + 1 : ℕ) : ℝ)⁻¹
    have hu_lim : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.tendsto 0).comp hu_real,
          Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (inv_ne_zero (hnat_pos n).ne')⟩
    have hlim_norm : Tendsto (fun n ↦ Real.exp ((n + 1 : ℕ) : ℝ)) atTop (𝓝 ‖L‖) :=
      (hL.comp hu_lim).norm.congr fun n ↦ by
        simp only [Function.comp_apply, u, ← Complex.ofReal_inv, inv_inv, Complex.norm_exp_ofReal]
    have htop_norm : Tendsto (fun n ↦ Real.exp ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact not_tendsto_atTop_of_tendsto_nhds hlim_norm htop_norm
  · intro htop
    let v : ℕ → ℂ := fun n ↦ Complex.ofReal (-((n + 1 : ℕ) : ℝ)⁻¹)
    have hv_real : Tendsto (fun n : ℕ ↦ -((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa using hu_real.neg
    have hv_lim : Tendsto v atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(Complex.continuous_ofReal.tendsto 0).comp hv_real,
          Eventually.of_forall fun n ↦
            Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero (hnat_pos n).ne'))⟩
    have htop_v : Tendsto (fun n ↦ Real.exp (-((n + 1 : ℕ) : ℝ))) atTop atTop :=
      (htop.comp hv_lim).congr fun n ↦ by
        simp only [Function.comp_apply, v, ← Complex.ofReal_inv, inv_neg, inv_inv,
          Complex.norm_exp_ofReal]
    obtain ⟨n, hn⟩ := (htop_v.eventually (eventually_ge_atTop (2 : ℝ))).exists
    have hle : Real.exp (-((n + 1 : ℕ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnat_pos n).le)
    linarith

/-- Non-holomorphic real-part map `z ↦ (z.re : ℂ)` fails to have an isolated singularity at any
point `p : ℂ` (negative witness for `Complex.HasIsolatedSingularityAt`). -/
theorem not_hasIsolatedSingularityAt_ofReal_re (p : ℂ) :
    ¬ HasIsolatedSingularityAt (fun z : ℂ ↦ (z.re : ℂ)) p := by
  rw [hasIsolatedSingularityAt_iff_eventually_differentiableAt]
  intro h
  obtain ⟨z, hdiff⟩ := h.exists
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hEq : (fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) z).restrictScalars ℝ = L :=
    (hdiff.hasFDerivAt.restrictScalars ℝ).unique L.hasFDerivAt
  have h1 : fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) z 1 = 1 := by
    simpa [L] using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T 1) hEq
  have hI : fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) z Complex.I = 0 := by
    simpa [L] using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T Complex.I) hEq
  have hlin : fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) z Complex.I = Complex.I := by
    calc
      fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) z Complex.I
          = fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) z (Complex.I • (1 : ℂ)) := by simp
      _ = Complex.I • fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) z 1 := map_smul _ _ _
      _ = Complex.I := by rw [h1, smul_eq_mul, mul_one]
  exact Complex.I_ne_zero (hlin.symm.trans hI)

/-- Combined positive/negative separation witnesses showing that all three isolated-singularity
classes (`IsRemovableSingularityAt`, `IsPoleAt`, `IsEssentialSingularityAt`) and
`¬ HasIsolatedSingularityAt` are inhabited and pairwise separated at `0 : ℂ`. -/
theorem isolatedSingularity_separation_witnesses :
    (IsRemovableSingularityAt (fun _ : ℂ ↦ (1 : ℂ)) 0 ∧
      ¬ IsPoleAt (fun _ : ℂ ↦ (1 : ℂ)) 0 ∧
      ¬ IsEssentialSingularityAt (fun _ : ℂ ↦ (1 : ℂ)) 0) ∧
    (IsPoleOfOrderAt (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ)) 0 1 ∧
      IsPoleAt (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ)) 0 ∧
      ¬ IsRemovableSingularityAt (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ)) 0 ∧
      ¬ IsEssentialSingularityAt (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ)) 0) ∧
    (IsEssentialSingularityAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0 ∧
      ¬ IsRemovableSingularityAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0 ∧
      ¬ IsPoleAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0) ∧
    ¬ HasIsolatedSingularityAt (fun z : ℂ ↦ (z.re : ℂ)) 0 := by
  have hrem := isRemovableSingularityAt_const_one_zero
  have hpole1 : IsPoleOfOrderAt (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ)) 0 1 :=
    isPoleOfOrderAt_sub_zpow_neg 0 one_pos
  have hpole : IsPoleAt (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ)) 0 := hpole1.isPoleAt
  have hess := isEssentialSingularityAt_exp_inv_zero
  refine ⟨⟨hrem, fun hp ↦ hp.not_isRemovableSingularityAt hrem,
      fun he ↦ he.not_isRemovableSingularityAt hrem⟩,
    ⟨hpole1, hpole, hpole.not_isRemovableSingularityAt,
      fun he ↦ he.not_isPoleAt hpole⟩,
    ⟨hess, hess.not_isRemovableSingularityAt, hess.not_isPoleAt⟩,
    not_hasIsolatedSingularityAt_ofReal_re 0⟩

end Witnesses

end Complex
