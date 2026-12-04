/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Topology.UniformSpace.AsymptoticEquicontinuity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sublevel-Derivative Truncated-Lipschitz Regularity and Extended-Real Compactness

This module develops global Lipschitz bounds for upper truncations from sublevel Fréchet derivative
estimates, continuous frontier-matched and capped extensions, and truncated-Lipschitz Arzelà–Ascoli
compactness on closed convex subsets of proper normed spaces.

## Main definitions

* `frontierMatchedExtension`: piecewise real extension matching `v` on `U` and `b` outside `U`.
* `erealCappedExtension`: upper-capped continuous extension of `v` from `U` at height `a`.
* `HasEventuallyTruncatedLipschitzOn`: predicate asserting uniform eventual Lipschitz bounds for
  positive upper truncations `EReal.truncateTop M ∘ u k` on every compact convex subset of `S`.

## Main results

* `abs_min_sub_min_le_of_hasDerivWithinAt_lt`, `abs_min_sub_min_le_of_hasFDerivWithinAt_lt`,
  `abs_min_sub_min_le_of_dense_hasFDerivAt_lt`: global Lipschitz estimates for $z \mapsto
  \min(v(z), M)$ from one-dimensional, within-set, and dense-interior sublevel derivative bounds.
* `frontierMatchedExtension_eq_piecewise`, `continuousOn_frontierMatchedExtension`,
  `continuousOn_erealCappedExtension`, `abs_min_erealCappedExtension_sub_le`: identification with
  `Set.piecewise`, boundary-glued continuity, and global segment-Lipschitz truncation bounds.
* `HasEventuallyTruncatedLipschitzOn.mono`, `HasEventuallyTruncatedLipschitzOn.comp_strictMono`,
  `HasEventuallyTruncatedLipschitzOn.isAsymptoticallyEquicontinuousOn`: restriction, subsequence
  stability, and upgrade to asymptotic equicontinuity of `erealCompression ∘ u k` under a uniform
  lower bound.
* `exists_subseq_erealCompression_of_hasEventuallyTruncatedLipschitzOn`,
  `exists_subseq_erealCompression_of_nonneg_hasEventuallyTruncatedLipschitzOn`: `EReal`
  Arzelà–Ascoli subsequential compactness on closed convex subsets of proper real normed spaces.

## Implementation notes

This module uses a plain `public section` with targeted `@[expose]` on public definitions
(`frontierMatchedExtension`, `erealCappedExtension`, and `HasEventuallyTruncatedLipschitzOn`) while
leaving theorem proof bodies private to the module system.

## References

* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition,
  CRC Press, 2015, `doi:10.1201/b18333`.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  `doi:10.1007/978-1-4613-0131-8`.
* N. Bourbaki, *Elements of Mathematics. General Topology. Part 2*, Hermann / Addison-Wesley,
  1966.

## Tags

Lipschitz regularity, truncation, Fréchet derivative, capped extension, Arzelà–Ascoli, EReal
-/

public section

open Set Filter Topology

/-! ### 1. Sublevel derivative truncation estimates -/

section SublevelDerivativeBounds

private lemma min_sub_min_le_of_hasDerivWithinAt_lt_of_le {h : ℝ → ℝ} {M L : ℝ}
    (hcont : ContinuousOn h (Icc 0 1)) (hL : 0 ≤ L)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, h s < M →
      ∃ h' : ℝ, HasDerivWithinAt h h' (Icc 0 1) s ∧ |h'| ≤ L)
    (hle : min (h 0) M ≤ min (h 1) M) :
    min (h 1) M - min (h 0) M ≤ L := by
  -- Step 1: Handle equality and deduce `h 0 < M`.
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq, sub_self]
    exact hL
  set c : ℝ := min (h 1) M
  have hcM : c ≤ M := min_le_right _ _
  have hh0_lt_M : h 0 < M := by
    by_contra hge
    push Not at hge
    linarith [min_eq_right hge, min_le_right (h 1) M]
  -- Step 2: Locate the first entrance `sStar ∈ [0, 1]` where `c ≤ h s`.
  let Esub : Set (Icc (0 : ℝ) 1) := {x : Icc (0 : ℝ) 1 | c ≤ h x.1}
  have hE_comp : IsCompact (Subtype.val '' Esub) :=
    (isClosed_le continuous_const
      (continuousOn_iff_continuous_domRestrict.mp hcont)).isCompact.image
      continuous_subtype_val
  set sStar : ℝ := sInf (Subtype.val '' Esub)
  have hsStar_mem : sStar ∈ Subtype.val '' Esub :=
    hE_comp.sInf_mem ⟨1, ⟨1, zero_le_one, le_rfl⟩, min_le_left (h 1) M, rfl⟩
  obtain ⟨⟨_, hs0, hs1⟩, hc_le_hs, hs_eq⟩ := hsStar_mem
  have hsStar0 : 0 ≤ sStar := hs_eq ▸ hs0
  have hsStar1 : sStar ≤ 1 := hs_eq ▸ hs1
  have hc_le : c ≤ h sStar := hs_eq ▸ hc_le_hs
  have hlt_on_Ico : ∀ s ∈ Ico 0 sStar, h s < M := by
    intro s hs
    have hb : BddBelow (Subtype.val '' Esub) :=
      ⟨0, by rintro _ ⟨⟨t, ht0, _⟩, _, rfl⟩; exact ht0⟩
    have hnot : s ∉ Subtype.val '' Esub := notMem_of_lt_csInf hs.2 hb
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hsStar1⟩
    have hlt_c : h s < c := by
      by_contra hge
      push Not at hge
      exact hnot ⟨⟨s, hs_Icc⟩, hge, rfl⟩
    exact hlt_c.trans_le hcM
  -- Step 3: Apply the right-derivative mean value inequality on `[0, sStar]`.
  have hchoice : ∀ s : ℝ, ∃ d : ℝ,
      (s ∈ Ico 0 sStar → HasDerivWithinAt h d (Ici s) s ∧ |d| ≤ L) := by
    intro s
    by_cases hs : s ∈ Ico 0 sStar
    · obtain ⟨d, hd, hdb⟩ := hderiv s ⟨hs.1, hs.2.le.trans hsStar1⟩ (hlt_on_Ico s hs)
      exact ⟨d, fun _ ↦ ⟨hd.mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le hsStar1⟩), hdb⟩⟩
    · exact ⟨0, fun hcontra ↦ (hs hcontra).elim⟩
  choose d hd using hchoice
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := h) (f' := d) (C := L) (a := 0) (b := sStar)
    (hcont.mono (Icc_subset_Icc_right hsStar1))
    (fun s hs ↦ (hd s hs).1)
    (fun s hs ↦ (Real.norm_eq_abs (d s)).symm ▸ (hd s hs).2)
    sStar ⟨hsStar0, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero] at hmvt
  calc
    min (h 1) M - min (h 0) M = c - h 0 := by rw [min_eq_left hh0_lt_M.le]
    _ ≤ h sStar - h 0 := sub_le_sub_right hc_le _
    _ ≤ |h sStar - h 0| := le_abs_self _
    _ ≤ L * sStar := hmvt
    _ ≤ L := mul_le_of_le_one_right hL hsStar1

/-- One-dimensional sublevel derivative truncation estimate: if $g : \mathbb{R} \to \mathbb{R}$ is
continuous on $[0, 1]$, $L \ge 0$, and at every $s \in [0, 1]$ with $g(s) < M$ the map $g$ admits a
derivative $g'$ within $[0, 1]$ satisfying $\lvert g' \rvert \le L$, then
$\lvert \min(g(1), M) - \min(g(0), M) \rvert \le L$. -/
theorem abs_min_sub_min_le_of_hasDerivWithinAt_lt {g : ℝ → ℝ} {M L : ℝ}
    (hcont : ContinuousOn g (Icc 0 1)) (hL : 0 ≤ L)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, g s < M →
      ∃ g' : ℝ, HasDerivWithinAt g g' (Icc 0 1) s ∧ |g'| ≤ L) :
    |min (g 1) M - min (g 0) M| ≤ L := by
  by_cases hle : min (g 0) M ≤ min (g 1) M
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact min_sub_min_le_of_hasDerivWithinAt_lt_of_le hcont hL hderiv hle
  · push Not at hle
    rw [abs_of_neg (sub_neg.mpr hle), neg_sub]
    let rev : ℝ → ℝ := fun s ↦ 1 - s
    let grev : ℝ → ℝ := g ∘ rev
    have hmaps : MapsTo rev (Icc 0 1) (Icc 0 1) :=
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
    have hcont_rev : ContinuousOn grev (Icc 0 1) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn hmaps
    have hderiv_rev : ∀ s ∈ Icc (0 : ℝ) 1, grev s < M →
        ∃ h' : ℝ, HasDerivWithinAt grev h' (Icc 0 1) s ∧ |h'| ≤ L := fun s hs hlt ↦ by
      obtain ⟨g', hg', hbound⟩ := hderiv (rev s) (hmaps hs) hlt
      have hcomp := hg'.comp s ((hasDerivAt_id s).const_sub (1 : ℝ)).hasDerivWithinAt hmaps
      rw [mul_neg, mul_one] at hcomp
      exact ⟨-g', hcomp, abs_neg g' ▸ hbound⟩
    have h0 : grev 0 = g 1 := by simp [grev, rev]
    have h1 : grev 1 = g 0 := by simp [grev, rev]
    have hres := min_sub_min_le_of_hasDerivWithinAt_lt_of_le hcont_rev hL hderiv_rev
      (by rw [h0, h1]; exact hle.le)
    rwa [h0, h1] at hres

/-- **Sublevel `HasFDerivWithinAt` Truncation Lipschitz Estimate**: if $K \subseteq S \subseteq E$
is convex in a real normed space $E$, $v : E \to \mathbb{R}$ is continuous on $K$, $L \ge 0$,
and at every $z \in K$ with $v(z) < M$ the map $v$ admits a Fréchet derivative $f'$ within $S$
satisfying $\lVert f' \rVert \le L$, then
$\lvert \min(v(w), M) - \min(v(z), M) \rvert \le L \lVert w - z \rVert$ for all $z, w \in K$. -/
theorem abs_min_sub_min_le_of_hasFDerivWithinAt_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S K : Set E} (hKS : K ⊆ S) (hK_conv : Convex ℝ K) {v : E → ℝ}
    (hcont : ContinuousOn v K) {M L : ℝ} (hL : 0 ≤ L)
    (hderiv : ∀ z ∈ K, v z < M → ∃ f' : E →L[ℝ] ℝ, HasFDerivWithinAt v f' S z ∧ ‖f'‖ ≤ L)
    {z w : E} (hz : z ∈ K) (hw : w ∈ K) :
    |min (v w) M - min (v z) M| ≤ L * ‖w - z‖ := by
  let γ : ℝ → E := fun s ↦ (1 - s) • z + s • w
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) K :=
    fun s hs ↦ hK_conv hz hw (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg_cont : ContinuousOn (v ∘ γ) (Icc 0 1) := hcont.comp hγ_cont.continuousOn hγ_maps
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) 1, (v ∘ γ) s < M →
      ∃ g' : ℝ, HasDerivWithinAt (v ∘ γ) g' (Icc 0 1) s ∧ |g'| ≤ L * ‖w - z‖ := by
    intro s hs hlt
    obtain ⟨f', hf', hnorm⟩ := hderiv (γ s) (hγ_maps hs) hlt
    have hγ_d : HasDerivWithinAt γ (w - z) (Icc 0 1) s := by
      have hd := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const z).add
        ((hasDerivAt_id s).smul_const w)
      have heq : (0 - (1 : ℝ)) • z + (1 : ℝ) • w = w - z := by module
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    refine ⟨f' (w - z), (hf'.mono hKS).comp_hasDerivWithinAt s hγ_d hγ_maps, ?_⟩
    calc
      |f' (w - z)| = ‖f' (w - z)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f'‖ * ‖w - z‖ := f'.le_opNorm (w - z)
      _ ≤ L * ‖w - z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  have hres := abs_min_sub_min_le_of_hasDerivWithinAt_lt hg_cont
    (mul_nonneg hL (norm_nonneg _)) hg_deriv
  simpa [γ] using hres

/-- **Dense Convex Interior `HasFDerivAt` Truncation Lipschitz Estimate**: if $U_0 \subseteq K
\subseteq \overline{U_0}$ in a real normed space $E$ with $U_0$ convex, $v : E \to \mathbb{R}$
is continuous on $K$, $L \ge 0$, and at every $z \in U_0$ with $v(z) < M$ the map $v$ admits a
Fréchet derivative $f'$ satisfying $\lVert f' \rVert \le L$, then
$\lvert \min(v(w), M) - \min(v(z), M) \rvert \le L \lVert w - z \rVert$ for all $z, w \in K$. -/
theorem abs_min_sub_min_le_of_dense_hasFDerivAt_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U₀ K : Set E} (hUK : U₀ ⊆ K) (hdense : K ⊆ closure U₀)
    (hU_conv : Convex ℝ U₀) {v : E → ℝ} (hcont : ContinuousOn v K) {M L : ℝ} (hL : 0 ≤ L)
    (hderiv : ∀ z ∈ U₀, v z < M → ∃ f' : E →L[ℝ] ℝ, HasFDerivAt v f' z ∧ ‖f'‖ ≤ L)
    {z w : E} (hz : z ∈ K) (hw : w ∈ K) :
    |min (v w) M - min (v z) M| ≤ L * ‖w - z‖ := by
  have hU₀ : ∀ x ∈ U₀, ∀ y ∈ U₀, |min (v y) M - min (v x) M| ≤ L * ‖y - x‖ := fun x hx y hy ↦
    abs_min_sub_min_le_of_hasFDerivWithinAt_lt (subset_univ U₀) hU_conv (hcont.mono hUK) hL
      (fun p hp hlt ↦ let ⟨f', hf', hn⟩ := hderiv p hp hlt; ⟨f', hf'.hasFDerivWithinAt, hn⟩) hx hy
  obtain ⟨zn, hzn_mem, hzn_lim⟩ := mem_closure_iff_seq_limit.mp (hdense hz)
  obtain ⟨wn, hwn_mem, hwn_lim⟩ := mem_closure_iff_seq_limit.mp (hdense hw)
  have hcont_min : ContinuousOn (fun p ↦ min (v p) M) K := hcont.inf continuousOn_const
  have hz_min : Tendsto (fun n ↦ min (v (zn n)) M) atTop (𝓝 (min (v z) M)) :=
    (hcont_min z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hzn_lim (Eventually.of_forall fun n ↦ hUK (hzn_mem n)))
  have hw_min : Tendsto (fun n ↦ min (v (wn n)) M) atTop (𝓝 (min (v w) M)) :=
    (hcont_min w hw).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hwn_lim (Eventually.of_forall fun n ↦ hUK (hwn_mem n)))
  exact le_of_tendsto_of_tendsto (hw_min.sub hz_min).abs
    (tendsto_const_nhds.mul (hwn_lim.sub hzn_lim).norm)
    (Eventually.of_forall fun n ↦ hU₀ (zn n) (hzn_mem n) (wn n) (hwn_mem n))

end SublevelDerivativeBounds

/-! ### 2. Frontier-matched and capped extensions -/

section CappedExtensions

/-- Piecewise extension matching $v$ on $U$ and $b$ outside $U$. -/
@[expose] noncomputable def frontierMatchedExtension {Z : Type*} (U : Set Z) (v b : Z → ℝ)
    (z : Z) : ℝ := by
  classical exact if z ∈ U then v z else b z

/-- Definitional unfolding of `frontierMatchedExtension`. -/
lemma frontierMatchedExtension_def {Z : Type*} (U : Set Z) (v b : Z → ℝ) (z : Z) :
    frontierMatchedExtension U v b z =
      by classical exact if z ∈ U then v z else b z := rfl

/-- On $U$, `frontierMatchedExtension` agrees with $v$. -/
@[simp, grind =] lemma frontierMatchedExtension_of_mem {Z : Type*} {U : Set Z} {v b : Z → ℝ}
    {z : Z} (hz : z ∈ U) : frontierMatchedExtension U v b z = v z := by
  simp [frontierMatchedExtension, hz]

/-- Outside $U$, `frontierMatchedExtension` agrees with $b$. -/
@[simp, grind =] lemma frontierMatchedExtension_of_notMem {Z : Type*} {U : Set Z} {v b : Z → ℝ}
    {z : Z} (hz : z ∉ U) : frontierMatchedExtension U v b z = b z := by
  simp [frontierMatchedExtension, hz]

/-- Expression of `frontierMatchedExtension` via `if ... then ... else` for a decidable membership
predicate on $U$. -/
lemma frontierMatchedExtension_eq_ite {Z : Type*} (U : Set Z) [DecidablePred (· ∈ U)]
    (v b : Z → ℝ) (z : Z) :
    frontierMatchedExtension U v b z = if z ∈ U then v z else b z := by
  by_cases hz : z ∈ U <;> simp [hz]

/-- Bridge identifying `frontierMatchedExtension` with `Set.piecewise` whenever membership in $U$
is decidable. -/
theorem frontierMatchedExtension_eq_piecewise {Z : Type*} (U : Set Z) [DecidablePred (· ∈ U)]
    (v b : Z → ℝ) :
    frontierMatchedExtension U v b = U.piecewise v b := by
  ext z; by_cases hz : z ∈ U <;> simp [hz]

/-- If $v$ is continuous on $\overline{U} \cap S$, $b$ is continuous on $S$, and $v = b$ on
$(\partial U) \cap S$, then `frontierMatchedExtension` is continuous on $S$. -/
theorem continuousOn_frontierMatchedExtension {Z : Type*} [TopologicalSpace Z]
    {U S : Set Z} {v b : Z → ℝ}
    (hv : ContinuousOn v (closure U ∩ S)) (hb : ContinuousOn b S)
    (hbdry : ∀ z ∈ frontier U ∩ S, v z = b z) :
    ContinuousOn (frontierMatchedExtension U v b) S := by
  classical
  refine (ContinuousOn.if (p := (· ∈ U)) (fun z hz ↦ hbdry z ⟨hz.2, hz.1⟩)
    (hv.mono fun _ h ↦ ⟨h.2, h.1⟩) (hb.mono inter_subset_left)).congr fun z _ ↦ ?_
  rw [frontierMatchedExtension_eq_ite]

/-- Continuous capped extension of $v : Z \to \mathbb{R}$ from $U$ at cap height $a \in \mathbb{R}$,
equal to $\min(v(z), a)$ for $z \in U$ and $a$ for $z \notin U$. -/
@[expose] noncomputable def erealCappedExtension {Z : Type*} (U : Set Z) (v : Z → ℝ) (a : ℝ)
    (z : Z) : ℝ :=
  frontierMatchedExtension U (fun y ↦ min (v y) a) (fun _ ↦ a) z

/-- Definitional unfolding of `erealCappedExtension`. -/
lemma erealCappedExtension_def {Z : Type*} (U : Set Z) (v : Z → ℝ) (a : ℝ) (z : Z) :
    erealCappedExtension U v a z =
      frontierMatchedExtension U (fun y ↦ min (v y) a) (fun _ ↦ a) z := rfl

/-- On $U$, `erealCappedExtension` evaluates to $\min(v(z), a)$. -/
@[simp, grind =] lemma erealCappedExtension_of_mem {Z : Type*} {U : Set Z} {v : Z → ℝ} {a : ℝ}
    {z : Z} (hz : z ∈ U) : erealCappedExtension U v a z = min (v z) a :=
  frontierMatchedExtension_of_mem hz

/-- Outside $U$, `erealCappedExtension` evaluates to the cap height $a$. -/
@[simp, grind =] lemma erealCappedExtension_of_notMem {Z : Type*} {U : Set Z} {v : Z → ℝ}
    {a : ℝ} {z : Z} (hz : z ∉ U) : erealCappedExtension U v a z = a :=
  frontierMatchedExtension_of_notMem hz

/-- If $v$ is continuous on $\overline{U} \cap S$ and $v \ge a$ on $(\partial U) \cap S$, then
`erealCappedExtension` is continuous on all of $S$. -/
theorem continuousOn_erealCappedExtension {Z : Type*} [TopologicalSpace Z]
    {U S : Set Z} {v : Z → ℝ} {a : ℝ}
    (hv : ContinuousOn v (closure U ∩ S)) (hbdry : ∀ z ∈ frontier U ∩ S, a ≤ v z) :
    ContinuousOn (erealCappedExtension U v a) S :=
  continuousOn_frontierMatchedExtension (hv.inf continuousOn_const) continuousOn_const
    fun z hz ↦ min_eq_right (hbdry z hz)

/-- **Global Segment-Lipschitz Bound for Truncated `erealCappedExtension`**: if $U \subseteq E$ is
open, $K \subseteq S \subseteq E$ with $K$ convex, $M \le a$, $L \ge 0$, $v$ is continuous on
$\overline{U} \cap S$ with $v \ge a$ on $(\partial U) \cap S$, and at every $z \in K \cap U$ with
$v(z) < M$ the map $v$ has a Fréchet derivative within $U \cap S$ of norm at most $L$, then
$z \mapsto \min(\mathrm{erealCappedExtension}(U, v, a, z), M)$ is $L$-Lipschitz on $K$. -/
theorem abs_min_erealCappedExtension_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U S K : Set E} (hU : IsOpen U) (hKS : K ⊆ S) (hK_conv : Convex ℝ K)
    {v : E → ℝ} {a M L : ℝ} (hMa : M ≤ a) (hL : 0 ≤ L)
    (hv : ContinuousOn v (closure U ∩ S)) (hbdry : ∀ z ∈ frontier U ∩ S, a ≤ v z)
    (hderiv : ∀ z ∈ K ∩ U, v z < M →
      ∃ f' : E →L[ℝ] ℝ, HasFDerivWithinAt v f' (U ∩ S) z ∧ ‖f'‖ ≤ L)
    {z w : E} (hz : z ∈ K) (hw : w ∈ K) :
    |min (erealCappedExtension U v a w) M - min (erealCappedExtension U v a z) M| ≤
      L * ‖w - z‖ := by
  refine abs_min_sub_min_le_of_hasFDerivWithinAt_lt hKS hK_conv
    ((continuousOn_erealCappedExtension hv hbdry).mono hKS) hL (fun p hpK hp_lt ↦ ?_) hz hw
  have hp_lt_a : erealCappedExtension U v a p < a := hp_lt.trans_le hMa
  have hpU : p ∈ U := by
    by_contra hp_nU
    rw [erealCappedExtension_of_notMem hp_nU] at hp_lt_a
    exact lt_irrefl a hp_lt_a
  rw [erealCappedExtension_of_mem hpU] at hp_lt
  have hvp_lt_M : v p < M := (min_lt_iff.mp hp_lt).resolve_right (not_lt_of_ge hMa)
  have hvp_lt_a : v p < a := hvp_lt_M.trans_le hMa
  obtain ⟨f', hf', hnorm⟩ := hderiv p ⟨hpK, hpU⟩ hvp_lt_M
  have hf'S : HasFDerivWithinAt v f' S p := hf'.mono_of_mem_nhdsWithin
    (inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hpU)) self_mem_nhdsWithin)
  have heq_ev : erealCappedExtension U v a =ᶠ[𝓝[S] p] v := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hpU),
      hf'S.continuousWithinAt.eventually (gt_mem_nhds hvp_lt_a)] with y hyU hy_lt
    rw [erealCappedExtension_of_mem hyU, min_eq_left hy_lt.le]
  exact ⟨f', hf'S.congr_of_eventuallyEq heq_ev
    (by rw [erealCappedExtension_of_mem hpU, min_eq_left hvp_lt_a.le]), hnorm⟩

end CappedExtensions

/-! ### 3. Eventual truncated-Lipschitz regularity and compactness -/

section TruncatedLipschitzCompactness

/-- Predicate asserting that on every compact convex subset $K \subseteq S$ and at every positive
truncation height $M > 0$, the upper truncations $\mathrm{truncateTop}_M(u_k(\cdot))$ satisfy a
uniform Lipschitz bound on $K$ for all sufficiently large $k$. -/
@[expose] def HasEventuallyTruncatedLipschitzOn {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] (u : ℕ → E → EReal) (S : Set E) : Prop :=
  ∀ K : Set E, K ⊆ S → IsCompact K → Convex ℝ K → ∀ M : ℝ, 0 < M →
    ∃ (N : ℕ) (L : ℝ), 0 ≤ L ∧ ∀ k ≥ N, ∀ z ∈ K, ∀ w ∈ K,
      |EReal.truncateTop M (u k w) - EReal.truncateTop M (u k z)| ≤ L * ‖w - z‖

/-- Unfolding characterization of `HasEventuallyTruncatedLipschitzOn`. -/
lemma hasEventuallyTruncatedLipschitzOn_iff {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {u : ℕ → E → EReal} {S : Set E} :
    HasEventuallyTruncatedLipschitzOn u S ↔
      ∀ K : Set E, K ⊆ S → IsCompact K → Convex ℝ K → ∀ M : ℝ, 0 < M →
        ∃ (N : ℕ) (L : ℝ), 0 ≤ L ∧ ∀ k ≥ N, ∀ z ∈ K, ∀ w ∈ K,
          |EReal.truncateTop M (u k w) - EReal.truncateTop M (u k z)| ≤ L * ‖w - z‖ :=
  Iff.rfl

/-- Eventual truncated-Lipschitz regularity on $S$ restricts to any subset $T \subseteq S$. -/
theorem HasEventuallyTruncatedLipschitzOn.mono {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {u : ℕ → E → EReal} {S T : Set E} (h : HasEventuallyTruncatedLipschitzOn u S) (hTS : T ⊆ S) :
    HasEventuallyTruncatedLipschitzOn u T :=
  fun K hKT hKc hKconv M hM ↦ h K (hKT.trans hTS) hKc hKconv M hM

/-- Passing to a strictly increasing subsequence preserves `HasEventuallyTruncatedLipschitzOn`. -/
theorem HasEventuallyTruncatedLipschitzOn.comp_strictMono {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] {u : ℕ → E → EReal} {S : Set E} (h : HasEventuallyTruncatedLipschitzOn u S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : HasEventuallyTruncatedLipschitzOn (u ∘ φ) S := by
  intro K hKS hKc hKconv M hM
  obtain ⟨N, L, hL, hlip⟩ := h K hKS hKc hKconv M hM
  exact ⟨N, L, hL, fun k hk z hz w hw ↦ hlip (φ k) (hk.trans (hφ.id_le k)) z hz w hw⟩

/-- Eventual truncated-Lipschitz bounds on a compact convex set $K \subseteq S$ together with a
uniform real lower bound $u_k \ge m_0$ imply asymptotic equicontinuity of
$\mathrm{erealCompression} \circ u_k$ on $K$. -/
theorem HasEventuallyTruncatedLipschitzOn.isAsymptoticallyEquicontinuousOn
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] {u : ℕ → E → EReal} {S K : Set E}
    (htrunc : HasEventuallyTruncatedLipschitzOn u S) (hKS : K ⊆ S) (hKc : IsCompact K)
    (hKconv : Convex ℝ K) {m₀ : ℝ} (hlow : ∀ k, ∀ z ∈ K, (m₀ : EReal) ≤ u k z) :
    IsAsymptoticallyEquicontinuousOn (fun k z ↦ erealCompression (u k z)) K := by
  rw [Metric.isAsymptoticallyEquicontinuousOn_iff]
  intro z hzK ε hε
  set M : ℝ := max 1 (max (-m₀) (2 / ε))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm₀_M : -M ≤ m₀ := by
    have : -m₀ ≤ M := (le_max_left (-m₀) (2 / ε)).trans (le_max_right 1 _)
    linarith
  have htail_lt : 1 / (1 + M) < ε / 2 := by
    have h2ε : 2 / ε ≤ M := (le_max_right (-m₀) (2 / ε)).trans (le_max_right 1 _)
    have hlt : 2 / ε < 1 + M := by linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith [(div_lt_iff₀ hε).mp hlt]
  obtain ⟨N, L, hL, hlip⟩ := htrunc K hKS hKc hKconv M hM_pos
  set δ : ℝ := (ε / 2) / (L + 1)
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨N, Metric.mem_nhdsWithin_iff.mpr ⟨δ, div_pos (half_pos hε) hL1,
    fun w ⟨hw_ball, hwK⟩ k hkN ↦ ?_⟩⟩
  have hwz_lt : ‖w - z‖ < δ := dist_eq_norm w z ▸ Metric.mem_ball.mp hw_ball
  have hcomp_le := abs_erealCompression_sub_le_truncateTop hM_pos.le
    ((EReal.coe_le_coe hm₀_M).trans (hlow k w hwK))
    ((EReal.coe_le_coe hm₀_M).trans (hlow k z hzK))
  have htr_le := hlip k hkN z hzK w hwK
  have hL_lt : L * ‖w - z‖ ≤ (L + 1) * δ :=
    (by nlinarith [norm_nonneg (w - z)] : L * ‖w - z‖ ≤ (L + 1) * ‖w - z‖).trans
      (mul_le_mul_of_nonneg_left hwz_lt.le hL1.le)
  have hLδ_eq : (L + 1) * δ = ε / 2 := mul_div_cancel₀ (ε / 2) hL1.ne'
  rw [Real.dist_eq]
  linarith

/-- **Truncated-Lipschitz Extended-Real Arzelà–Ascoli Compactness on Closed Convex Subsets**:
let $E$ be a proper real normed space, let $S \subseteq E$ be closed and convex, and let
$u : \mathbb{N} \to E \to \mathrm{EReal}$ be termwise continuous on $S$, bounded below by a real
constant $m_0 \in \mathbb{R}$ on $S$, and satisfy `HasEventuallyTruncatedLipschitzOn`. Then
there exist a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$ and a map
$u_{\mathrm{lim}} : E \to \mathrm{EReal}$ continuous on $S$ such that
$\mathrm{erealCompression} \circ u_{\varphi(l)}$ converges uniformly on every compact
$K \subseteq S$ to $\mathrm{erealCompression} \circ u_{\mathrm{lim}}$ and
$u_{\varphi(l)}(z) \to u_{\mathrm{lim}}(z)$ for all $z \in S$. -/
theorem exists_subseq_erealCompression_of_hasEventuallyTruncatedLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {u : ℕ → E → EReal} (hu_cont : ∀ k, ContinuousOn (u k) S)
    {m₀ : ℝ} (hlow : ∀ k, ∀ z ∈ S, (m₀ : EReal) ≤ u k z)
    (htrunc : HasEventuallyTruncatedLipschitzOn u S) :
    ∃ (φ : ℕ → ℕ) (uLim : E → EReal),
      StrictMono φ ∧ ContinuousOn uLim S ∧
      (∀ K : Set E, K ⊆ S → IsCompact K →
        TendstoUniformlyOn (fun l z ↦ erealCompression (u (φ l) z))
          (fun z ↦ erealCompression (uLim z)) atTop K) ∧
      (∀ z ∈ S, Tendsto (fun l ↦ u (φ l) z) atTop (𝓝 (uLim z))) := by
  refine exists_subseq_erealCompression_tendstoUniformlyOn_of_isClosed hS_closed hu_cont ?_
  intro K hKS hKc
  obtain ⟨R, hRK⟩ := hKc.isBounded.subset_closedBall 0
  exact (htrunc.isAsymptoticallyEquicontinuousOn inter_subset_right
    ((isCompact_closedBall 0 R).inter_right hS_closed) ((convex_closedBall 0 R).inter hS_conv)
    fun k z hz ↦ hlow k z hz.2).mono (subset_inter hRK hKS)

/-- Let $E$ be a proper real normed space, let $S \subseteq E$ be closed and convex, and let
$u : \mathbb{N} \to E \to \mathrm{EReal}$ be termwise continuous on $S$, satisfy $0 \le u_k(z)$
on $S$, and satisfy `HasEventuallyTruncatedLipschitzOn`. Then some subsequence converges uniformly
in `erealCompression` on every compact $K \subseteq S$ and pointwise in `EReal` on $S$ to a map
$u_{\mathrm{lim}} : E \to \mathrm{EReal}$ continuous on $S$. -/
theorem exists_subseq_erealCompression_of_nonneg_hasEventuallyTruncatedLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {u : ℕ → E → EReal} (hu_cont : ∀ k, ContinuousOn (u k) S)
    (hnonneg : ∀ k, ∀ z ∈ S, (0 : EReal) ≤ u k z)
    (htrunc : HasEventuallyTruncatedLipschitzOn u S) :
    ∃ (φ : ℕ → ℕ) (uLim : E → EReal),
      StrictMono φ ∧ ContinuousOn uLim S ∧
      (∀ K : Set E, K ⊆ S → IsCompact K →
        TendstoUniformlyOn (fun l z ↦ erealCompression (u (φ l) z))
          (fun z ↦ erealCompression (uLim z)) atTop K) ∧
      (∀ z ∈ S, Tendsto (fun l ↦ u (φ l) z) atTop (𝓝 (uLim z))) :=
  exists_subseq_erealCompression_of_hasEventuallyTruncatedLipschitzOn hS_closed hS_conv hu_cont
    (m₀ := 0) (fun k z hz ↦ EReal.coe_zero ▸ hnonneg k z hz) htrunc

end TruncatedLipschitzCompactness

end
