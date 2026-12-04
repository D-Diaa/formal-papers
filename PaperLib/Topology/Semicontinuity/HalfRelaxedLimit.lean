module

public import PaperLib.Topology.Semicontinuity.Envelope

import Mathlib.Topology.UniformSpace.Compact

/-!
# Barles–Perthame Half-Relaxed Semilimits and Locally Uniform Convergence

This module develops the Barles–Perthame upper and lower half-relaxed semilimits
(`upperHalfRelaxedLimit` and `lowerHalfRelaxedLimit`) of a family of real-valued functions
`v : ι → X → ℝ` along a filter `l : Filter ι` (in particular, `l = 𝓝[>] (0 : ℝ)` for singular
perturbation families $V^\varepsilon$ as $\varepsilon \to 0^+$), together with the fundamental
equivalence between coincidence of the half-relaxed semilimits and locally uniform convergence
on compact subsets (Bardi–Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
Hamilton–Jacobi–Bellman Equations*, Lemma V.1.9).

## Main declarations

* `IsLocallyBoundedAlong`, `isLocallyBoundedAlong_def`, `isLocallyBoundedAlong_iff`:
  filter-localized boundedness of a family `v : ι → X → ℝ` near every point of a set `s : Set X`.
* `upperHalfRelaxedLimit`, `upperHalfRelaxedLimit_def`, `upperHalfRelaxedLimit_apply`:
  upper half-relaxed semilimit
  `v^*(x) = ⨅ (U ∈ 𝓝 x) (A ∈ l), sSup {v i y | i ∈ A ∧ y ∈ U}`.
* `lowerHalfRelaxedLimit`, `lowerHalfRelaxedLimit_def`, `lowerHalfRelaxedLimit_apply`:
  lower half-relaxed semilimit
  `v_*(x) = ⨆ (U ∈ 𝓝 x) (A ∈ l), sInf {v i y | i ∈ A ∧ y ∈ U}`.
* `upperHalfRelaxedLimit_neg`, `lowerHalfRelaxedLimit_neg`: negation duality.
* `lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit`: ordering `v_* ≤ v^*` under local boundedness
  and `[l.NeBot]`.
* `upperHalfRelaxedLimit_le_of_eventually_le`, `le_lowerHalfRelaxedLimit_of_eventually_le`,
  `upperHalfRelaxedLimit_mono`, `lowerHalfRelaxedLimit_mono`, `upperHalfRelaxedLimit_const`,
  `lowerHalfRelaxedLimit_const`: monotonicity, comparison against continuous envelopes, and
  evaluation on constant families.
* `upperSemicontinuousOn_upperHalfRelaxedLimit`,
  `lowerSemicontinuousOn_lowerHalfRelaxedLimit`: semicontinuity of the half-relaxed semilimits.
* `exists_tendsto_of_upperHalfRelaxedLimit`, `exists_tendsto_of_lowerHalfRelaxedLimit`:
  sequential attainment of `v^*(x)` and `v_*(x)` on first-countable spaces along countably
  generated filters.
* `tendstoUniformlyOn_of_lowerHalfRelaxedLimit_eq_upperHalfRelaxedLimit`,
  `lowerHalfRelaxedLimit_eq_of_tendstoUniformlyOn`,
  `upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn`,
  `tendstoUniformlyOn_compact_iff_halfRelaxedLimit_eq`:
  Bardi–Capuzzo-Dolcetta Lemma V.1.9 — on an open set `Ω`, if `v` is locally bounded along a
  nontrivial filter `l`, then `v_* = v^* = w` on `Ω` holds if and only if `w` is continuous on `Ω`
  and `v` converges uniformly to `w` on every compact subset `K ⊆ Ω`.
* `exists_halfRelaxedLimit_ne_and_continuous_witness`: nontrivial sharpness witness separating
  pointwise convergence from locally uniform convergence (where `v_* < v^*` at `0`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

section HalfRelaxedDefs

variable {ι X : Type*} [TopologicalSpace X]

/-- A family `v : ι → X → ℝ` is locally uniformly bounded on `s : Set X` along a filter
`l : Filter ι` if every `x ∈ s` admits a neighborhood `U ∈ 𝓝 x`, a filter set `A ∈ l`, and a
constant `C : ℝ` such that `|v i y| ≤ C` for all `i ∈ A` and `y ∈ U`. -/
def IsLocallyBoundedAlong (l : Filter ι) (s : Set X) (v : ι → X → ℝ) : Prop :=
  ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ A ∈ l, ∃ C : ℝ, ∀ i ∈ A, ∀ y ∈ U, |v i y| ≤ C

/-- Definitional unfolding of `IsLocallyBoundedAlong`. -/
theorem isLocallyBoundedAlong_def (l : Filter ι) (s : Set X) (v : ι → X → ℝ) :
    IsLocallyBoundedAlong l s v =
      (∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ A ∈ l, ∃ C : ℝ, ∀ i ∈ A, ∀ y ∈ U, |v i y| ≤ C) :=
  rfl

/-- Characterization of `IsLocallyBoundedAlong`. -/
@[grind =]
theorem isLocallyBoundedAlong_iff {l : Filter ι} {s : Set X} {v : ι → X → ℝ} :
    IsLocallyBoundedAlong l s v ↔
      ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ A ∈ l, ∃ C : ℝ, ∀ i ∈ A, ∀ y ∈ U, |v i y| ≤ C :=
  Iff.rfl

/-- Negating a locally bounded family preserves `IsLocallyBoundedAlong`. -/
theorem IsLocallyBoundedAlong.neg {l : Filter ι} {s : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) :
    IsLocallyBoundedAlong l s (fun i y ↦ -v i y) := by
  intro x hx
  obtain ⟨U, hU, A, hA, C, hC⟩ := hv x hx
  exact ⟨U, hU, A, hA, C, fun i hi y hy ↦ by simpa [abs_neg] using hC i hi y hy⟩

/-- Restricting the domain preserves `IsLocallyBoundedAlong`. -/
theorem IsLocallyBoundedAlong.mono {l : Filter ι} {s t : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) (hts : t ⊆ s) :
    IsLocallyBoundedAlong l t v :=
  fun x hx ↦ hv x (hts hx)

/-- The Barles–Perthame upper half-relaxed semilimit of `v : ι → X → ℝ` along `l : Filter ι`:
`v^*(x) = limsup_{(i, y) → (l, 𝓝 x)} v i y`. -/
def upperHalfRelaxedLimit (l : Filter ι) (v : ι → X → ℝ) (x : X) : ℝ :=
  Filter.limsup (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x)

/-- Definitional unfolding of `upperHalfRelaxedLimit`. -/
theorem upperHalfRelaxedLimit_def (l : Filter ι) (v : ι → X → ℝ) :
    upperHalfRelaxedLimit l v =
      fun x ↦ Filter.limsup (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) :=
  rfl

/-- Pointwise evaluation of `upperHalfRelaxedLimit`. -/
@[simp, grind =]
theorem upperHalfRelaxedLimit_apply (l : Filter ι) (v : ι → X → ℝ) (x : X) :
    upperHalfRelaxedLimit l v x =
      Filter.limsup (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) :=
  rfl

/-- The Barles–Perthame lower half-relaxed semilimit of `v : ι → X → ℝ` along `l : Filter ι`:
`v_*(x) = liminf_{(i, y) → (l, 𝓝 x)} v i y`. -/
def lowerHalfRelaxedLimit (l : Filter ι) (v : ι → X → ℝ) (x : X) : ℝ :=
  Filter.liminf (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x)

/-- Definitional unfolding of `lowerHalfRelaxedLimit`. -/
theorem lowerHalfRelaxedLimit_def (l : Filter ι) (v : ι → X → ℝ) :
    lowerHalfRelaxedLimit l v =
      fun x ↦ Filter.liminf (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) :=
  rfl

/-- Pointwise evaluation of `lowerHalfRelaxedLimit`. -/
@[simp, grind =]
theorem lowerHalfRelaxedLimit_apply (l : Filter ι) (v : ι → X → ℝ) (x : X) :
    lowerHalfRelaxedLimit l v x =
      Filter.liminf (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) :=
  rfl

end HalfRelaxedDefs

section BasicProperties

variable {ι X : Type*} [TopologicalSpace X]

/-- Local boundedness at `x` yields `IsBoundedUnder (· ≤ ·)` for the product filter `l ×ˢ 𝓝 x`. -/
theorem IsLocallyBoundedAlong.isBoundedUnder_le {l : Filter ι} {s : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) :
    Filter.IsBoundedUnder (· ≤ ·) (l ×ˢ 𝓝 x) (fun p : ι × X ↦ v p.1 p.2) := by
  obtain ⟨U, hU, A, hA, C, hC⟩ := hv x hx
  refine ⟨C, eventually_map.mpr ?_⟩
  filter_upwards [Filter.prod_mem_prod hA hU] with p hp
  exact (le_abs_self _).trans (hC p.1 hp.1 p.2 hp.2)

/-- Local boundedness at `x` yields `IsBoundedUnder (· ≥ ·)` for the product filter `l ×ˢ 𝓝 x`. -/
theorem IsLocallyBoundedAlong.isBoundedUnder_ge {l : Filter ι} {s : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) :
    Filter.IsBoundedUnder (· ≥ ·) (l ×ˢ 𝓝 x) (fun p : ι × X ↦ v p.1 p.2) := by
  obtain ⟨U, hU, A, hA, C, hC⟩ := hv x hx
  refine ⟨-C, eventually_map.mpr ?_⟩
  filter_upwards [Filter.prod_mem_prod hA hU] with p hp
  linarith [(neg_le_abs _).trans (hC p.1 hp.1 p.2 hp.2)]

/-- Local boundedness at `x` yields `IsCoboundedUnder (· ≤ ·)` when `l.NeBot`. -/
theorem IsLocallyBoundedAlong.isCoboundedUnder_le {l : Filter ι} [l.NeBot] {s : Set X}
    {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) :
    Filter.IsCoboundedUnder (· ≤ ·) (l ×ˢ 𝓝 x) (fun p : ι × X ↦ v p.1 p.2) :=
  (hv.isBoundedUnder_ge hx).isCoboundedUnder_le

/-- Local boundedness at `x` yields `IsCoboundedUnder (· ≥ ·)` when `l.NeBot`. -/
theorem IsLocallyBoundedAlong.isCoboundedUnder_ge {l : Filter ι} [l.NeBot] {s : Set X}
    {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) :
    Filter.IsCoboundedUnder (· ≥ ·) (l ×ˢ 𝓝 x) (fun p : ι × X ↦ v p.1 p.2) :=
  (hv.isBoundedUnder_le hx).isCoboundedUnder_ge

/-- Negation duality: `(-v)^* = -v_*`. -/
theorem upperHalfRelaxedLimit_neg {l : Filter ι} [l.NeBot] {s : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) :
    upperHalfRelaxedLimit l (fun i y ↦ -v i y) x = -lowerHalfRelaxedLimit l v x := by
  rw [upperHalfRelaxedLimit_apply, lowerHalfRelaxedLimit_apply]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x,
        Filter.liminf (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) - ε < v p.1 p.2 :=
      Filter.eventually_lt_of_lt_liminf (by linarith) (hv.isBoundedUnder_ge hx)
    have hneg : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x,
        -v p.1 p.2 ≤ -Filter.liminf (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) + ε := by
      filter_upwards [hev] with p hp; linarith
    exact Filter.limsup_le_of_le (hv.neg.isCoboundedUnder_le hx) hneg
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x,
        -v p.1 p.2 < Filter.limsup (fun p : ι × X ↦ -v p.1 p.2) (l ×ˢ 𝓝 x) + ε :=
      Filter.eventually_lt_of_limsup_lt (by linarith) (hv.neg.isBoundedUnder_le hx)
    have hpos : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x,
        -(Filter.limsup (fun p : ι × X ↦ -v p.1 p.2) (l ×ˢ 𝓝 x) + ε) ≤ v p.1 p.2 := by
      filter_upwards [hev] with p hp; linarith
    have hle := Filter.le_liminf_of_le (hv.isCoboundedUnder_ge hx) hpos
    linarith

/-- Negation duality: `(-v)_* = -v^*`. -/
theorem lowerHalfRelaxedLimit_neg {l : Filter ι} [l.NeBot] {s : Set X} {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) :
    lowerHalfRelaxedLimit l (fun i y ↦ -v i y) x = -upperHalfRelaxedLimit l v x := by
  have h := upperHalfRelaxedLimit_neg hv.neg hx
  simp only [neg_neg] at h
  linarith

/-- Ordering of half-relaxed semilimits: `v_*(x) ≤ v^*(x)` under local boundedness and `l.NeBot`. -/
theorem lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit {l : Filter ι} [l.NeBot] {s : Set X}
    {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) :
    lowerHalfRelaxedLimit l v x ≤ upperHalfRelaxedLimit l v x :=
  Filter.liminf_le_limsup (hv.isBoundedUnder_le hx) (hv.isBoundedUnder_ge hx)

/-- Upper bound for `upperHalfRelaxedLimit` from an eventual local bound. -/
theorem upperHalfRelaxedLimit_le_of_eventually_le {l : Filter ι} [l.NeBot] {s : Set X}
    {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) {c : ℝ}
    (h : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, v p.1 p.2 ≤ c) :
    upperHalfRelaxedLimit l v x ≤ c :=
  Filter.limsup_le_of_le (hv.isCoboundedUnder_le hx) h

/-- Lower bound for `lowerHalfRelaxedLimit` from an eventual local bound. -/
theorem le_lowerHalfRelaxedLimit_of_eventually_le {l : Filter ι} [l.NeBot] {s : Set X}
    {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) {c : ℝ}
    (h : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, c ≤ v p.1 p.2) :
    c ≤ lowerHalfRelaxedLimit l v x :=
  Filter.le_liminf_of_le (hv.isCoboundedUnder_ge hx) h

/-- Strict upper bound characterization: `v^*(x) < b` yields an eventual local bound `v i y < b`. -/
theorem eventually_lt_of_upperHalfRelaxedLimit_lt {l : Filter ι} {s : Set X}
    {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) {b : ℝ}
    (hb : upperHalfRelaxedLimit l v x < b) :
    ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, v p.1 p.2 < b :=
  Filter.eventually_lt_of_limsup_lt hb (hv.isBoundedUnder_le hx)

/-- Strict lower bound characterization: `a < v_*(x)` yields an eventual local bound `a < v i y`. -/
theorem eventually_gt_of_lt_lowerHalfRelaxedLimit {l : Filter ι} {s : Set X}
    {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v) {x : X} (hx : x ∈ s) {a : ℝ}
    (ha : a < lowerHalfRelaxedLimit l v x) :
    ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, a < v p.1 p.2 :=
  Filter.eventually_lt_of_lt_liminf ha (hv.isBoundedUnder_ge hx)

/-- Pointwise monotonicity of `upperHalfRelaxedLimit`. -/
theorem upperHalfRelaxedLimit_mono {l : Filter ι} [l.NeBot] {s : Set X} {u v : ι → X → ℝ}
    (hu : IsLocallyBoundedAlong l s u) (hv : IsLocallyBoundedAlong l s v)
    {x : X} (hx : x ∈ s) (h : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, u p.1 p.2 ≤ v p.1 p.2) :
    upperHalfRelaxedLimit l u x ≤ upperHalfRelaxedLimit l v x :=
  Filter.limsup_le_limsup h (hu.isCoboundedUnder_le hx) (hv.isBoundedUnder_le hx)

/-- Pointwise monotonicity of `lowerHalfRelaxedLimit`. -/
theorem lowerHalfRelaxedLimit_mono {l : Filter ι} [l.NeBot] {s : Set X} {u v : ι → X → ℝ}
    (hu : IsLocallyBoundedAlong l s u) (hv : IsLocallyBoundedAlong l s v)
    {x : X} (hx : x ∈ s) (h : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, u p.1 p.2 ≤ v p.1 p.2) :
    lowerHalfRelaxedLimit l u x ≤ lowerHalfRelaxedLimit l v x :=
  Filter.liminf_le_liminf h (hu.isBoundedUnder_ge hx) (hv.isCoboundedUnder_ge hx)

/-- Constant-in-index families of a continuous function reproduce that function as `v^*`. -/
theorem upperHalfRelaxedLimit_const {l : Filter ι} [l.NeBot] {w : X → ℝ} {x : X}
    (hw : ContinuousAt w x) :
    upperHalfRelaxedLimit l (fun _ ↦ w) x = w x := by
  have ht : Tendsto (fun p : ι × X ↦ w p.2) (l ×ˢ 𝓝 x) (𝓝 (w x)) :=
    hw.tendsto.comp tendsto_snd
  exact ht.limsup_eq

/-- Constant-in-index families of a continuous function reproduce that function as `v_*`. -/
theorem lowerHalfRelaxedLimit_const {l : Filter ι} [l.NeBot] {w : X → ℝ} {x : X}
    (hw : ContinuousAt w x) :
    lowerHalfRelaxedLimit l (fun _ ↦ w) x = w x := by
  have ht : Tendsto (fun p : ι × X ↦ w p.2) (l ×ˢ 𝓝 x) (𝓝 (w x)) :=
    hw.tendsto.comp tendsto_snd
  exact ht.liminf_eq

/-- On an open set `Ω` where `v` is locally bounded along `l`, the upper half-relaxed semilimit
`upperHalfRelaxedLimit l v` is upper semicontinuous on `Ω`. -/
theorem upperSemicontinuousOn_upperHalfRelaxedLimit {l : Filter ι} [l.NeBot]
    {Ω : Set X} (hΩ : IsOpen Ω) {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l Ω v) :
    UpperSemicontinuousOn (upperHalfRelaxedLimit l v) Ω := by
  intro x hx b hb
  have hev := eventually_lt_of_upperHalfRelaxedLimit_lt hv hx
    (show upperHalfRelaxedLimit l v x < (upperHalfRelaxedLimit l v x + b) / 2 by linarith)
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨p, hp, q, hq, hpq⟩ := hev
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hq
  filter_upwards [nhdsWithin_le_nhds ((hΩ.inter hU_open).mem_nhds ⟨hx, hxU⟩)] with y ⟨hyΩ, hyU⟩
  have hle : upperHalfRelaxedLimit l v y ≤ (upperHalfRelaxedLimit l v x + b) / 2 := by
    refine upperHalfRelaxedLimit_le_of_eventually_le hv hyΩ ?_
    filter_upwards [Filter.prod_mem_prod hp (hU_open.mem_nhds hyU)] with z hz
    exact le_of_lt (hpq hz.1 (hU_sub hz.2))
  linarith

/-- On an open set `Ω` where `v` is locally bounded along `l`, the lower half-relaxed semilimit
`lowerHalfRelaxedLimit l v` is lower semicontinuous on `Ω`. -/
theorem lowerSemicontinuousOn_lowerHalfRelaxedLimit {l : Filter ι} [l.NeBot]
    {Ω : Set X} (hΩ : IsOpen Ω) {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l Ω v) :
    LowerSemicontinuousOn (lowerHalfRelaxedLimit l v) Ω := by
  intro x hx a ha
  have hev := eventually_gt_of_lt_lowerHalfRelaxedLimit hv hx
    (show (a + lowerHalfRelaxedLimit l v x) / 2 < lowerHalfRelaxedLimit l v x by linarith)
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨p, hp, q, hq, hpq⟩ := hev
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hq
  filter_upwards [nhdsWithin_le_nhds ((hΩ.inter hU_open).mem_nhds ⟨hx, hxU⟩)] with y ⟨hyΩ, hyU⟩
  have hge : (a + lowerHalfRelaxedLimit l v x) / 2 ≤ lowerHalfRelaxedLimit l v y := by
    refine le_lowerHalfRelaxedLimit_of_eventually_le hv hyΩ ?_
    filter_upwards [Filter.prod_mem_prod hp (hU_open.mem_nhds hyU)] with z hz
    exact le_of_lt (hpq hz.1 (hU_sub hz.2))
  linarith

/-- Sequential attainment of the upper half-relaxed semilimit when `l` and `𝓝 x` are countably
generated: there exist sequences `i_k → l` and `y_k → x` with `v (i_k) (y_k) → v^*(x)`. -/
theorem exists_tendsto_of_upperHalfRelaxedLimit {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] [FirstCountableTopology X]
    {s : Set X} {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v)
    {x : X} (hx : x ∈ s) :
    ∃ (iSeq : ℕ → ι) (ySeq : ℕ → X),
      Tendsto iSeq atTop l ∧ Tendsto ySeq atTop (𝓝 x) ∧
        Tendsto (fun k ↦ v (iSeq k) (ySeq k)) atTop (𝓝 (upperHalfRelaxedLimit l v x)) := by
  obtain ⟨u, hu_basis⟩ := Filter.exists_antitone_basis (l ×ˢ 𝓝 x)
  have hu_anti : Antitone u := hu_basis.antitone
  have hstep : ∀ k : ℕ, ∃ p : ι × X, p ∈ u k ∧
      |v p.1 p.2 - upperHalfRelaxedLimit l v x| < 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x,
        v p.1 p.2 < upperHalfRelaxedLimit l v x + 1 / ((k : ℝ) + 1) :=
      eventually_lt_of_upperHalfRelaxedLimit_lt hv hx (by linarith)
    have hfreq : ∃ᶠ p : ι × X in l ×ˢ 𝓝 x,
        upperHalfRelaxedLimit l v x - 1 / ((k : ℝ) + 1) < v p.1 p.2 :=
      Filter.frequently_lt_of_lt_limsup (hv.isCoboundedUnder_le hx)
        (by rw [← upperHalfRelaxedLimit_apply]; linarith)
    have hmem : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x, p ∈ u k := hu_basis.mem k
    have hcomb := hfreq.and_eventually (hmem.and hlt)
    obtain ⟨p, hgt, hp_u, hp_lt⟩ := hcomb.exists
    refine ⟨p, hp_u, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose pSeq hp_mem hp_dist using hstep
  have hprod : Tendsto pSeq atTop (l ×ˢ 𝓝 x) :=
    hu_basis.toHasBasis.tendsto_right_iff.mpr fun k _ ↦ eventually_atTop.mpr
      ⟨k, fun m hm ↦ hu_anti hm (hp_mem m)⟩
  refine ⟨fun k ↦ (pSeq k).1, fun k ↦ (pSeq k).2,
    tendsto_fst.comp hprod, tendsto_snd.comp hprod, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hp_dist k).trans ?_
  have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  exact (one_div_le_one_div_of_le (by positivity) hk').trans_lt hN

/-- Sequential attainment of the lower half-relaxed semilimit when `l` and `𝓝 x` are countably
generated: there exist sequences `i_k → l` and `y_k → x` with `v (i_k) (y_k) → v_*(x)`. -/
theorem exists_tendsto_of_lowerHalfRelaxedLimit {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] [FirstCountableTopology X]
    {s : Set X} {v : ι → X → ℝ} (hv : IsLocallyBoundedAlong l s v)
    {x : X} (hx : x ∈ s) :
    ∃ (iSeq : ℕ → ι) (ySeq : ℕ → X),
      Tendsto iSeq atTop l ∧ Tendsto ySeq atTop (𝓝 x) ∧
        Tendsto (fun k ↦ v (iSeq k) (ySeq k)) atTop (𝓝 (lowerHalfRelaxedLimit l v x)) := by
  obtain ⟨iSeq, ySeq, hi, hy, ht⟩ := exists_tendsto_of_upperHalfRelaxedLimit hv.neg hx
  refine ⟨iSeq, ySeq, hi, hy, ?_⟩
  rw [upperHalfRelaxedLimit_neg hv hx] at ht
  simpa using ht.neg

end BasicProperties

section LocallyUniformEquivalence

variable {ι X : Type*} [TopologicalSpace X]

/-- **Bardi–Capuzzo-Dolcetta Lemma V.1.9 (forward direction)**:
On an open set `Ω` where `v` is locally bounded along a nontrivial filter `l`, if
`lowerHalfRelaxedLimit l v` and `upperHalfRelaxedLimit l v` coincide with a function `w` on `Ω`,
then `w` is continuous on `Ω` and `v` converges uniformly to `w` on every compact subset `K ⊆ Ω`. -/
theorem tendstoUniformlyOn_of_lowerHalfRelaxedLimit_eq_upperHalfRelaxedLimit
    {l : Filter ι} [l.NeBot] {Ω : Set X} (hΩ : IsOpen Ω) {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l Ω v) {w : X → ℝ}
    (hlo : EqOn (lowerHalfRelaxedLimit l v) w Ω)
    (hhi : EqOn (upperHalfRelaxedLimit l v) w Ω) :
    ContinuousOn w Ω ∧ ∀ ⦃K : Set X⦄, IsCompact K → K ⊆ Ω → TendstoUniformlyOn v w l K := by
  have hw_usc : UpperSemicontinuousOn w Ω := by
    intro x hx b hb
    have hb' : upperHalfRelaxedLimit l v x < b := by rw [hhi hx]; exact hb
    have h1 := upperSemicontinuousOn_upperHalfRelaxedLimit hΩ hv x hx b hb'
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyΩ
    rw [← hhi hyΩ]
    exact hy
  have hw_lsc : LowerSemicontinuousOn w Ω := by
    intro x hx a ha
    have ha' : a < lowerHalfRelaxedLimit l v x := by rw [hlo hx]; exact ha
    have h1 := lowerSemicontinuousOn_lowerHalfRelaxedLimit hΩ hv x hx a ha'
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyΩ
    rw [← hlo hyΩ]
    exact hy
  have hw_cont : ContinuousOn w Ω :=
    continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨hw_lsc, hw_usc⟩
  refine ⟨hw_cont, fun K hK hKΩ ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpoint : ∀ x : K, ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      ∃ A ∈ l, ∀ i ∈ A, ∀ y ∈ U, |w y - v i y| < ε := by
    intro ⟨x, hxK⟩
    have hxΩ : x ∈ Ω := hKΩ hxK
    have hhi_lt : upperHalfRelaxedLimit l v x < w x + ε / 2 := by rw [hhi hxΩ]; linarith
    have hlo_gt : w x - ε / 2 < lowerHalfRelaxedLimit l v x := by rw [hlo hxΩ]; linarith
    have hev_hi := eventually_lt_of_upperHalfRelaxedLimit_lt hv hxΩ hhi_lt
    have hev_lo := eventually_gt_of_lt_lowerHalfRelaxedLimit hv hxΩ hlo_gt
    rw [Filter.eventually_prod_iff] at hev_hi hev_lo
    obtain ⟨p₁, hp₁, q₁, hq₁, hpq₁⟩ := hev_hi
    obtain ⟨p₂, hp₂, q₂, hq₂, hpq₂⟩ := hev_lo
    have hw_nhds : {y : X | |w y - w x| < ε / 2} ∈ 𝓝 x := by
      have hcont_at : ContinuousAt w x := hw_cont.continuousAt (hΩ.mem_nhds hxΩ)
      exact Metric.tendsto_nhds.mp hcont_at.tendsto (ε / 2) (half_pos hε)
    have hq_mem : {y : X | q₁ y} ∩ {y : X | q₂ y} ∩ {y : X | |w y - w x| < ε / 2} ∈ 𝓝 x :=
      Filter.inter_mem (Filter.inter_mem hq₁ hq₂) hw_nhds
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hq_mem
    refine ⟨U, hU_open, hxU, {i | p₁ i ∧ p₂ i}, Filter.inter_mem hp₁ hp₂, fun i hi y hyU ↦ ?_⟩
    obtain ⟨⟨hy₁, hy₂⟩, hyw⟩ := hU_sub hyU
    have h1 : v i y < w x + ε / 2 := hpq₁ hi.1 hy₁
    have h2 : w x - ε / 2 < v i y := hpq₂ hi.2 hy₂
    have h3 : |w y - w x| < ε / 2 := hyw
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith
  choose U hU_open hxU A hA hAU using hpoint
  have hcover : K ⊆ ⋃ x : K, U x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover U hU_open hcover
  have hA_inter : (⋂ x ∈ t, A x) ∈ l :=
    (Filter.biInter_finset_mem t).mpr fun x _ ↦ hA x
  filter_upwards [hA_inter] with i hi y hyK
  obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht_cover hyK)
  have hi_mem : i ∈ A x := mem_iInter₂.mp hi x hxt
  simpa [Real.dist_eq] using hAU x i hi_mem y hyU

/-- If `w` is continuous on an open set `Ω` and `v` converges uniformly to `w` on every compact
subset of `Ω`, then on a locally compact space `upperHalfRelaxedLimit l v = w` on `Ω`. -/
theorem upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn [LocallyCompactSpace X]
    {l : Filter ι} [l.NeBot] {Ω : Set X} (hΩ : IsOpen Ω) {v : ι → X → ℝ} {w : X → ℝ}
    (hw : ContinuousOn w Ω)
    (hunif : ∀ ⦃K : Set X⦄, IsCompact K → K ⊆ Ω → TendstoUniformlyOn v w l K) :
    EqOn (upperHalfRelaxedLimit l v) w Ω := by
  intro x hxΩ
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset hΩ hxΩ
  have hK_nhds : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hK_int
  have ht : Tendsto (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (w x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunifK := Metric.tendstoUniformlyOn_iff.mp (hunif hK_comp hK_sub) (ε / 2) (half_pos hε)
    have hcont_at : ContinuousAt w x := hw.continuousAt (hΩ.mem_nhds hxΩ)
    have hw_ev : ∀ᶠ y in 𝓝 x, |w y - w x| < ε / 2 :=
      Metric.tendsto_nhds.mp hcont_at.tendsto (ε / 2) (half_pos hε)
    filter_upwards [Filter.prod_mem_prod hunifK (Filter.inter_mem hK_nhds hw_ev)] with p hp
    have h1 : |w p.2 - v p.1 p.2| < ε / 2 := by
      simpa [Real.dist_eq] using hp.1 p.2 hp.2.1
    have h2 : |w p.2 - w x| < ε / 2 := hp.2.2
    rw [Real.dist_eq]
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  exact ht.limsup_eq

/-- If `w` is continuous on an open set `Ω` and `v` converges uniformly to `w` on every compact
subset of `Ω`, then on a locally compact space `lowerHalfRelaxedLimit l v = w` on `Ω`. -/
theorem lowerHalfRelaxedLimit_eq_of_tendstoUniformlyOn [LocallyCompactSpace X]
    {l : Filter ι} [l.NeBot] {Ω : Set X} (hΩ : IsOpen Ω) {v : ι → X → ℝ} {w : X → ℝ}
    (hw : ContinuousOn w Ω)
    (hunif : ∀ ⦃K : Set X⦄, IsCompact K → K ⊆ Ω → TendstoUniformlyOn v w l K) :
    EqOn (lowerHalfRelaxedLimit l v) w Ω := by
  intro x hxΩ
  obtain ⟨K, hK_comp, hK_int, hK_sub⟩ := exists_compact_subset hΩ hxΩ
  have hK_nhds : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hK_int
  have ht : Tendsto (fun p : ι × X ↦ v p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (w x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunifK := Metric.tendstoUniformlyOn_iff.mp (hunif hK_comp hK_sub) (ε / 2) (half_pos hε)
    have hcont_at : ContinuousAt w x := hw.continuousAt (hΩ.mem_nhds hxΩ)
    have hw_ev : ∀ᶠ y in 𝓝 x, |w y - w x| < ε / 2 :=
      Metric.tendsto_nhds.mp hcont_at.tendsto (ε / 2) (half_pos hε)
    filter_upwards [Filter.prod_mem_prod hunifK (Filter.inter_mem hK_nhds hw_ev)] with p hp
    have h1 : |w p.2 - v p.1 p.2| < ε / 2 := by
      simpa [Real.dist_eq] using hp.1 p.2 hp.2.1
    have h2 : |w p.2 - w x| < ε / 2 := hp.2.2
    rw [Real.dist_eq]
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  exact ht.liminf_eq

/-- **Bardi–Capuzzo-Dolcetta Lemma V.1.9 (full equivalence)**:
On a locally compact space `X`, for an open set `Ω ⊆ X`, a nontrivial filter `l`, and a family
`v : ι → X → ℝ` locally bounded on `Ω` along `l`, the half-relaxed semilimits both equal `w` on
`Ω` if and only if `w` is continuous on `Ω` and `v` converges uniformly to `w` on every compact
subset `K ⊆ Ω`. -/
theorem tendstoUniformlyOn_compact_iff_halfRelaxedLimit_eq [LocallyCompactSpace X]
    {l : Filter ι} [l.NeBot] {Ω : Set X} (hΩ : IsOpen Ω) {v : ι → X → ℝ}
    (hv : IsLocallyBoundedAlong l Ω v) {w : X → ℝ} :
    (EqOn (lowerHalfRelaxedLimit l v) w Ω ∧ EqOn (upperHalfRelaxedLimit l v) w Ω) ↔
      (ContinuousOn w Ω ∧ ∀ ⦃K : Set X⦄, IsCompact K → K ⊆ Ω → TendstoUniformlyOn v w l K) :=
  ⟨fun ⟨hlo, hhi⟩ ↦ tendstoUniformlyOn_of_lowerHalfRelaxedLimit_eq_upperHalfRelaxedLimit
      hΩ hv hlo hhi,
    fun ⟨hw, hunif⟩ ↦ ⟨lowerHalfRelaxedLimit_eq_of_tendstoUniformlyOn hΩ hw hunif,
      upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn hΩ hw hunif⟩⟩

end LocallyUniformEquivalence

section Witnesses

private lemma tendsto_inv_add_one_nat :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  exact (one_div_le_one_div_of_le (by positivity) hk').trans_lt hN

/-- Nontrivial sharpness witness on `ℝ` (`atTop` filter):
the bump family `v_n(x) = 2 * n * x / (1 + (n * x) ^ 2)` is globally bounded by `1`, converges
pointwise to `0` everywhere on `ℝ`, yet has `v_*(0) = -1 < 1 = v^*(0)` (so uniform convergence
fails near `0`), while the constant family `0` has `v_* = v^* = 0` everywhere. -/
theorem exists_halfRelaxedLimit_ne_and_continuous_witness :
    ∃ (v w : ℕ → ℝ → ℝ),
      IsLocallyBoundedAlong atTop univ v ∧
      (∀ x : ℝ, Tendsto (fun n ↦ v n x) atTop (𝓝 0)) ∧
      lowerHalfRelaxedLimit atTop v 0 < upperHalfRelaxedLimit atTop v 0 ∧
      IsLocallyBoundedAlong atTop univ w ∧
      EqOn (lowerHalfRelaxedLimit atTop w) (fun _ ↦ 0) univ ∧
      EqOn (upperHalfRelaxedLimit atTop w) (fun _ ↦ 0) univ := by
  let v : ℕ → ℝ → ℝ := fun n x ↦ 2 * (n : ℝ) * x / (1 + ((n : ℝ) * x) ^ 2)
  have hv_bd : ∀ n x, |v n x| ≤ 1 := fun n x ↦ by
    have hden : 0 < 1 + ((n : ℝ) * x) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hsq : 0 ≤ (|(n : ℝ) * x| - 1) ^ 2 := sq_nonneg _
    have hmul : |2 * (n : ℝ) * x| = 2 * |(n : ℝ) * x| := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hmul, ← sq_abs ((n : ℝ) * x)]
    nlinarith
  have hv_loc : IsLocallyBoundedAlong atTop univ v :=
    fun x _ ↦ ⟨univ, univ_mem, univ, univ_mem, 1, fun n _ y _ ↦ hv_bd n y⟩
  have hv_pt : ∀ x : ℝ, Tendsto (fun n ↦ v n x) atTop (𝓝 0) := by
    intro x
    by_cases hx : x = 0
    · simp [v, hx]
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε * |x|))
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
      have hxpos : 0 < |x| := abs_pos.mpr hx
      have hden : 0 < 1 + ((n : ℝ) * x) ^ 2 := by positivity
      have hnx : 0 < (n : ℝ) * |x| := by positivity
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden]
      have h1 : |2 * (n : ℝ) * x| = 2 * ((n : ℝ) * |x|) := by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
          abs_of_pos (by linarith)]
      have h2 : ((n : ℝ) * |x|) ^ 2 ≤ 1 + ((n : ℝ) * x) ^ 2 := by
        rw [mul_pow, sq_abs, mul_pow]; linarith
      calc |2 * (n : ℝ) * x| / (1 + ((n : ℝ) * x) ^ 2)
          ≤ (2 * ((n : ℝ) * |x|)) / ((n : ℝ) * |x|) ^ 2 := by
            rw [h1]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
        _ = 2 / ((n : ℝ) * |x|) := by field_simp
        _ < ε := by
            rw [div_lt_iff₀ hnx]
            have hN' : 2 / (ε * |x|) < (n : ℝ) := hN.trans_le hnN
            rw [div_lt_iff₀ (by positivity)] at hN'
            nlinarith
  have hsucc : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ Nat.le_succ_of_le hk⟩
  have hhi_ge : 1 ≤ upperHalfRelaxedLimit atTop v 0 := by
    by_contra hlt
    have hlt' : upperHalfRelaxedLimit atTop v 0 < 1 := not_le.mp hlt
    have hev := eventually_lt_of_upperHalfRelaxedLimit_lt hv_loc (mem_univ 0) hlt'
    have hseq : Tendsto (fun k : ℕ ↦ (k + 1, (1 : ℝ) / ((k : ℝ) + 1)))
        atTop (atTop ×ˢ 𝓝 (0 : ℝ)) :=
      hsucc.prodMk tendsto_inv_add_one_nat
    obtain ⟨k, hk⟩ := (hseq.eventually hev).exists
    have hval : v (k + 1) (1 / ((k : ℝ) + 1)) = 1 := by
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [v]
      push_cast
      field_simp [hk0]
      ring
    linarith
  have hlo_le : lowerHalfRelaxedLimit atTop v 0 ≤ -1 := by
    by_contra hgt
    have hgt' : -1 < lowerHalfRelaxedLimit atTop v 0 := not_le.mp hgt
    have hev := eventually_gt_of_lt_lowerHalfRelaxedLimit hv_loc (mem_univ 0) hgt'
    have hneg_lim : Tendsto (fun k : ℕ ↦ -(1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa [neg_div] using tendsto_inv_add_one_nat.neg
    have hseq : Tendsto (fun k : ℕ ↦ (k + 1, -(1 : ℝ) / ((k : ℝ) + 1)))
        atTop (atTop ×ˢ 𝓝 (0 : ℝ)) :=
      hsucc.prodMk hneg_lim
    obtain ⟨k, hk⟩ := (hseq.eventually hev).exists
    have hval : v (k + 1) (-(1 : ℝ) / ((k : ℝ) + 1)) = -1 := by
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [v]
      push_cast
      field_simp [hk0]
      ring
    linarith
  refine ⟨v, fun _ _ ↦ 0, hv_loc, hv_pt, by linarith,
    fun x _ ↦ ⟨univ, univ_mem, univ, univ_mem, 0, fun _ _ _ _ ↦ by simp⟩,
    fun x _ ↦ lowerHalfRelaxedLimit_const continuousAt_const,
    fun x _ ↦ upperHalfRelaxedLimit_const continuousAt_const⟩

end Witnesses

end
