module

public import Mathlib.Analysis.Convex.Gauge

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Minkowski-Gauge Retraction and Leray--Schauder Fixed-Point Theorem

This module develops the centered Minkowski retraction `TauCeti.minkowskiRetraction` onto a closed
convex neighborhood $K$ of an interior anchor point $x_0 \in \mathrm{int}(K)$ in a real topological
vector space, and derives the Minkowski-gauge Leray--Schauder fixed-point theorem on closed convex
neighborhoods in real normed spaces via `TauCeti.schauderFixedPoint_closedConvex_continuousOn`.

## Main declarations

- `TauCeti.minkowskiRetraction`, `TauCeti.minkowskiRetraction_def`,
  `TauCeti.minkowskiRetraction_apply`, `TauCeti.minkowskiRetraction_self`,
  `TauCeti.minkowskiRetraction_eq_self`: the centered Minkowski retraction
  $y \mapsto x_0 + \max(1, \mu_{K - x_0}(y - x_0))^{-1}(y - x_0)$ and its identity property on $K$.
- `TauCeti.continuous_minkowskiRetraction`, `TauCeti.minkowskiRetraction_mem`,
  `TauCeti.mapsTo_minkowskiRetraction`, `TauCeti.minkowskiRetraction_idempotent`,
  `TauCeti.minkowskiRetraction_mem_frontier_of_notMem`: continuity, $K$-invariance, idempotence,
  and boundary ray projection onto $\partial K$ for points outside $K$.
- `TauCeti.leraySchauderFixedPoint_convex_nhds`: the Minkowski-gauge Leray--Schauder fixed-point
  theorem on an arbitrary closed convex neighborhood $K$ of $x_0 \in \mathrm{int}(K)$ in a real
  normed space (neither boundedness of $K$ nor completeness of the ambient space is needed).
- `TauCeti.leraySchauderFixedPoint_of_mem_interior`: homotopy / a priori interior inclusion
  corollary.
- `TauCeti.leraySchauderFixedPoint_compactConvex`: specialization to compact convex neighborhoods.
- `TauCeti.leraySchauderFixedPoint_Icc`, `TauCeti.exists_witness_leraySchauder_convex_nhds`,
  `TauCeti.exists_counterexample_leraySchauder_without_boundary`: positive one-dimensional
  realization on $[a, b]$ with $a < x_0 < b$ and sharpness counterexample showing that the
  boundary non-escape hypothesis cannot be dropped.
-/

@[expose] public section

open Set Topology

namespace TauCeti

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The centered Minkowski retraction of a real vector space $E$ onto a set $K \subseteq E$
anchored at $x_0 \in E$, defined by
$$R_{K, x_0}(y) = x_0 + \max(1, \mu_{K - x_0}(y - x_0))^{-1} (y - x_0),$$
where $\mu_{K - x_0}$ is the Minkowski gauge of $\{z \in E \mid x_0 + z \in K\}$. When $K$ is a
closed convex neighborhood of $x_0$ in a real topological vector space, this is a continuous
retraction of $E$ onto $K$ that projects every $y \notin K$ onto $\partial K$ along the open
segment between $x_0$ and $y$. -/
noncomputable def minkowskiRetraction (K : Set E) (x₀ y : E) : E :=
  x₀ + (max 1 (gauge {z : E | x₀ + z ∈ K} (y - x₀)))⁻¹ • (y - x₀)

/-- Function-level definitional equality for `minkowskiRetraction`. -/
lemma minkowskiRetraction_def (K : Set E) (x₀ : E) :
    minkowskiRetraction K x₀ =
      fun y ↦ x₀ + (max 1 (gauge {z : E | x₀ + z ∈ K} (y - x₀)))⁻¹ • (y - x₀) :=
  rfl

/-- Evaluation formula for `minkowskiRetraction`. -/
lemma minkowskiRetraction_apply (K : Set E) (x₀ y : E) :
    minkowskiRetraction K x₀ y =
      x₀ + (max 1 (gauge {z : E | x₀ + z ∈ K} (y - x₀)))⁻¹ • (y - x₀) :=
  rfl

/-- The centered Minkowski retraction always fixes its anchor point $x_0$. -/
@[simp]
lemma minkowskiRetraction_self (K : Set E) (x₀ : E) :
    minkowskiRetraction K x₀ x₀ = x₀ := by
  rw [minkowskiRetraction_apply, sub_self, smul_zero, add_zero]

/-- On a real vector space $E$, `minkowskiRetraction K x₀` fixes every point $y \in K$. -/
@[simp]
theorem minkowskiRetraction_eq_self {K : Set E} {x₀ y : E} (hy : y ∈ K) :
    minkowskiRetraction K x₀ y = y := by
  have hmem : y - x₀ ∈ {z : E | x₀ + z ∈ K} := by
    change x₀ + (y - x₀) ∈ K
    rwa [add_sub_cancel]
  have hle : gauge {z : E | x₀ + z ∈ K} (y - x₀) ≤ 1 := gauge_le_one_of_mem hmem
  rw [minkowskiRetraction_apply, max_eq_left hle, inv_one, one_smul, add_sub_cancel]

private lemma convex_translate_preimage {K : Set E} (hK_conv : Convex ℝ K) (x₀ : E) :
    Convex ℝ {z : E | x₀ + z ∈ K} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change x₀ + (a • z₁ + b • z₂) ∈ K
  have hcomb : x₀ + (a • z₁ + b • z₂) = a • (x₀ + z₁) + b • (x₀ + z₂) := by
    calc x₀ + (a • z₁ + b • z₂) = (1 : ℝ) • x₀ + (a • z₁ + b • z₂) := by rw [one_smul]
      _ = (a + b) • x₀ + (a • z₁ + b • z₂) := by rw [hab]
      _ = a • (x₀ + z₁) + b • (x₀ + z₂) := by rw [add_smul, smul_add, smul_add]; abel
  rw [hcomb]
  exact hK_conv hz₁ hz₂ ha hb hab

end Algebraic

private lemma translate_preimage_mem_nhds_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {K : Set E} {x₀ : E} (hx₀ : x₀ ∈ interior K) :
    {z : E | x₀ + z ∈ K} ∈ 𝓝 (0 : E) := by
  have hcont : ContinuousAt (fun z : E ↦ x₀ + z) 0 := continuousAt_const.add continuousAt_id
  exact hcont.preimage_mem_nhds (by simpa only [add_zero] using mem_interior_iff_mem_nhds.1 hx₀)

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {K : Set E} {x₀ : E}

/-- For a convex neighborhood $K$ of an interior point $x_0$ in a real topological vector space,
`minkowskiRetraction K x₀` is continuous. -/
theorem continuous_minkowskiRetraction (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K) :
    Continuous (minkowskiRetraction K x₀) := by
  rw [minkowskiRetraction_def]
  have hS_conv : Convex ℝ {z : E | x₀ + z ∈ K} := convex_translate_preimage hK_conv x₀
  have hS_nhds : {z : E | x₀ + z ∈ K} ∈ 𝓝 (0 : E) := translate_preimage_mem_nhds_zero hx₀
  have hgauge : Continuous fun y : E ↦ gauge {z : E | x₀ + z ∈ K} (y - x₀) :=
    (continuous_gauge hS_conv hS_nhds).comp (continuous_id.sub continuous_const)
  have hdenom : Continuous fun y : E ↦ max (1 : ℝ) (gauge {z : E | x₀ + z ∈ K} (y - x₀)) :=
    continuous_const.max hgauge
  have hne : ∀ y : E, max (1 : ℝ) (gauge {z : E | x₀ + z ∈ K} (y - x₀)) ≠ 0 :=
    fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  exact continuous_const.add ((hdenom.inv₀ hne).smul (continuous_id.sub continuous_const))

/-- For a closed convex neighborhood $K$ of an interior point $x_0$ in a real topological vector
space, `minkowskiRetraction K x₀` takes values in $K$. -/
theorem minkowskiRetraction_mem (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hx₀ : x₀ ∈ interior K) (y : E) :
    minkowskiRetraction K x₀ y ∈ K := by
  set S : Set E := {z : E | x₀ + z ∈ K}
  have hS_conv : Convex ℝ S := convex_translate_preimage hK_conv x₀
  have hS_nhds : S ∈ 𝓝 (0 : E) := translate_preimage_mem_nhds_zero hx₀
  have hS_closed : IsClosed S := hK_closed.preimage (continuous_const.add continuous_id)
  set m : ℝ := max 1 (gauge S (y - x₀))
  have hm_pos : 0 < m := zero_lt_one.trans_le (le_max_left 1 _)
  have hgauge_le : gauge S (m⁻¹ • (y - x₀)) ≤ 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hm_pos.le), smul_eq_mul, inv_mul_le_iff₀ hm_pos,
      mul_one]
    exact le_max_right 1 _
  have hmem : m⁻¹ • (y - x₀) ∈ S := by
    rw [← hS_closed.closure_eq]
    exact (gauge_le_one_iff_mem_closure hS_conv hS_nhds).1 hgauge_le
  rw [minkowskiRetraction_apply]
  exact hmem

/-- For a closed convex neighborhood $K$ of an interior point $x_0$ in a real topological vector
space, `minkowskiRetraction K x₀` maps the whole space into $K$. -/
theorem mapsTo_minkowskiRetraction (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hx₀ : x₀ ∈ interior K) :
    MapsTo (minkowskiRetraction K x₀) univ K :=
  fun y _ ↦ minkowskiRetraction_mem hK_closed hK_conv hx₀ y

/-- For a closed convex neighborhood $K$ of an interior point $x_0$ in a real topological vector
space, `minkowskiRetraction K x₀` is idempotent. -/
theorem minkowskiRetraction_idempotent (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hx₀ : x₀ ∈ interior K) (y : E) :
    minkowskiRetraction K x₀ (minkowskiRetraction K x₀ y) = minkowskiRetraction K x₀ y :=
  minkowskiRetraction_eq_self (minkowskiRetraction_mem hK_closed hK_conv hx₀ y)

/-- For a closed convex neighborhood $K$ of an interior point $x_0$ in a real topological vector
space, if $y \notin K$, then `minkowskiRetraction K x₀ y` lies on the frontier $\partial K$ and
equals $(1 - t) x_0 + t y$ for some $t \in (0, 1)$. -/
theorem minkowskiRetraction_mem_frontier_of_notMem (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K) {y : E} (hy : y ∉ K) :
    minkowskiRetraction K x₀ y ∈ frontier K ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, minkowskiRetraction K x₀ y = (1 - t) • x₀ + t • y := by
  set S : Set E := {z : E | x₀ + z ∈ K}
  have hS_conv : Convex ℝ S := convex_translate_preimage hK_conv x₀
  have hS_nhds : S ∈ 𝓝 (0 : E) := translate_preimage_mem_nhds_zero hx₀
  have hS_closed : IsClosed S := hK_closed.preimage (continuous_const.add continuous_id)
  have hnot_mem : y - x₀ ∉ closure S := by
    rw [hS_closed.closure_eq]
    intro h
    have h' : x₀ + (y - x₀) ∈ K := h
    rw [add_sub_cancel] at h'
    exact hy h'
  have hg_gt : 1 < gauge S (y - x₀) :=
    lt_of_not_ge fun hle ↦ hnot_mem ((gauge_le_one_iff_mem_closure hS_conv hS_nhds).1 hle)
  have hg_pos : 0 < gauge S (y - x₀) := zero_lt_one.trans hg_gt
  have hret : minkowskiRetraction K x₀ y = x₀ + (gauge S (y - x₀))⁻¹ • (y - x₀) := by
    rw [minkowskiRetraction_apply, max_eq_right hg_gt.le]
  have hgauge_eq : gauge S ((gauge S (y - x₀))⁻¹ • (y - x₀)) = 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hg_pos.le), smul_eq_mul, inv_mul_cancel₀ hg_pos.ne']
  have hfr_S : (gauge S (y - x₀))⁻¹ • (y - x₀) ∈ frontier S :=
    (gauge_eq_one_iff_mem_frontier hS_conv hS_nhds).1 hgauge_eq
  have hfr_K : minkowskiRetraction K x₀ y ∈ frontier K := by
    rw [hret]
    have hpre : frontier S = Homeomorph.addLeft x₀ ⁻¹' frontier K :=
      ((Homeomorph.addLeft x₀).preimage_frontier K).symm
    rw [hpre] at hfr_S
    exact hfr_S
  refine ⟨hfr_K, (gauge S (y - x₀))⁻¹, ⟨inv_pos.2 hg_pos, inv_lt_one_of_one_lt₀ hg_gt⟩, ?_⟩
  rw [hret, sub_smul, one_smul, smul_sub]
  abel

end TopologicalVectorSpace

section LeraySchauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Minkowski-gauge Leray--Schauder fixed-point theorem** on a closed convex neighborhood of an
interior anchor point: let $K \subseteq E$ be a closed convex subset of a real normed space with
$x_0 \in \mathrm{int}(K)$, and let $T : E \to E$ be continuous on $K$ with compact
$\overline{T(K)}$. If no boundary point $x \in \partial K$ solves $x = (1 - t) x_0 + t T(x)$ for
$t \in (0, 1)$, then $T$ has a fixed point in $K$. Neither boundedness of $K$ nor completeness of
$E$ is required. -/
theorem leraySchauderFixedPoint_convex_nhds {K : Set E} {x₀ : E} {T : E → E}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K)
    (hT_cont : ContinuousOn T K) (hT_comp : IsCompact (closure (T '' K)))
    (hbd : ∀ x ∈ frontier K, ∀ t ∈ Ioo (0 : ℝ) 1, x ≠ (1 - t) • x₀ + t • T x) :
    ∃ x ∈ K, Function.IsFixedPt T x := by
  have hr : Continuous (minkowskiRetraction K x₀) := continuous_minkowskiRetraction hK_conv hx₀
  have hK_ne : K.Nonempty := ⟨x₀, interior_subset hx₀⟩
  have hcomp : IsCompact (closure ((minkowskiRetraction K x₀ ∘ T) '' K)) := by
    refine (hT_comp.image hr).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (hT_comp.image hr).isClosed)
    rw [image_comp]
    exact image_mono subset_closure
  obtain ⟨x, hxK, hfix⟩ := schauderFixedPoint_closedConvex_continuousOn hK_closed hK_conv hK_ne
    (hr.comp_continuousOn hT_cont)
    (fun y _ ↦ minkowskiRetraction_mem hK_closed hK_conv hx₀ (T y)) hcomp
  have hRx : minkowskiRetraction K x₀ (T x) = x := hfix.eq
  refine ⟨x, hxK, ?_⟩
  by_cases hTx : T x ∈ K
  · rwa [minkowskiRetraction_eq_self hTx] at hRx
  · obtain ⟨hfr, t, ht, hcomb⟩ :=
      minkowskiRetraction_mem_frontier_of_notMem hK_closed hK_conv hx₀ hTx
    rw [hRx] at hfr hcomb
    exact absurd hcomb (hbd x hfr t ht)

/-- **Homotopy / a priori interior inclusion form of the Minkowski-gauge Leray--Schauder
fixed-point theorem**: if $K \subseteq E$ is a closed convex subset of a real normed space with
$x_0 \in \mathrm{int}(K)$, $T : E \to E$ is continuous on $K$ with compact $\overline{T(K)}$, and
every $x \in K$ solving $x = (1 - t) x_0 + t T(x)$ for $t \in (0, 1)$ lies in $\mathrm{int}(K)$,
then $T$ has a fixed point in $K$. -/
theorem leraySchauderFixedPoint_of_mem_interior {K : Set E} {x₀ : E} {T : E → E}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K)
    (hT_cont : ContinuousOn T K) (hT_comp : IsCompact (closure (T '' K)))
    (hint : ∀ x ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, x = (1 - t) • x₀ + t • T x → x ∈ interior K) :
    ∃ x ∈ K, Function.IsFixedPt T x :=
  leraySchauderFixedPoint_convex_nhds hK_closed hK_conv hx₀ hT_cont hT_comp
    fun x hx_fr t ht hxeq ↦ hx_fr.2 (hint x (hK_closed.closure_eq ▸ hx_fr.1) t ht hxeq)

/-- **Minkowski-gauge Leray--Schauder fixed-point theorem on a compact convex neighborhood**: if
$K \subseteq E$ is compact and convex with $x_0 \in \mathrm{int}(K)$, and $T : E \to E$ is
continuous on $K$ with no boundary solution $x = (1 - t) x_0 + t T(x)$ for $x \in \partial K$ and
$t \in (0, 1)$, then $T$ has a fixed point in $K$. -/
theorem leraySchauderFixedPoint_compactConvex {K : Set E} {x₀ : E} {T : E → E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K)
    (hT_cont : ContinuousOn T K)
    (hbd : ∀ x ∈ frontier K, ∀ t ∈ Ioo (0 : ℝ) 1, x ≠ (1 - t) • x₀ + t • T x) :
    ∃ x ∈ K, Function.IsFixedPt T x := by
  have himg : IsCompact (T '' K) := hK_comp.image_of_continuousOn hT_cont
  exact leraySchauderFixedPoint_convex_nhds hK_comp.isClosed hK_conv hx₀ hT_cont
    (by rwa [himg.isClosed.closure_eq]) hbd

end LeraySchauder

section Witnesses

private lemma boundary_nonEscape_Icc {a b x₀ : ℝ} (ha : a < x₀) (hb : x₀ < b)
    {T : ℝ → ℝ} (hTa : a ≤ T a) (hTb : T b ≤ b) :
    ∀ x ∈ frontier (Icc a b), ∀ t ∈ Ioo (0 : ℝ) 1, x ≠ (1 - t) • x₀ + t • T x := by
  intro x hx_fr t ht hxeq
  rw [frontier_Icc (ha.trans hb).le] at hx_fr
  simp only [smul_eq_mul, mem_insert_iff, mem_singleton_iff] at hx_fr hxeq
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  rcases hx_fr with rfl | rfl
  · nlinarith [ht.1]
  · nlinarith [ht.1]

/-- Positive realization of `leraySchauderFixedPoint_convex_nhds` on a nondegenerate closed real
interval $[a, b]$ with interior anchor $a < x_0 < b$: any map $T : \mathbb{R} \to \mathbb{R}$
continuous on $[a, b]$ satisfying the inward boundary inequalities $a \le T(a)$ and $T(b) \le b$
admits a fixed point in $[a, b]$. -/
theorem leraySchauderFixedPoint_Icc {a b x₀ : ℝ} (ha : a < x₀) (hb : x₀ < b)
    {T : ℝ → ℝ} (hT_cont : ContinuousOn T (Icc a b))
    (hTa : a ≤ T a) (hTb : T b ≤ b) :
    ∃ x ∈ Icc a b, Function.IsFixedPt T x := by
  have hx₀ : x₀ ∈ interior (Icc a b) := by
    rw [interior_Icc]
    exact ⟨ha, hb⟩
  exact leraySchauderFixedPoint_compactConvex isCompact_Icc (convex_Icc a b) hx₀ hT_cont
    (boundary_nonEscape_Icc ha hb hTa hTb)

/-- Non-vacuity witness on $\mathbb{R}$: for every nondegenerate interval $[a, b]$ and interior
anchor $a < x_0 < b$, the non-constant reflection map $T(x) = a + b - x$ satisfies every
hypothesis of `leraySchauderFixedPoint_convex_nhds` (including boundedness of $[a, b]$) and admits
a fixed point in $[a, b]$. -/
theorem exists_witness_leraySchauder_convex_nhds {a b x₀ : ℝ} (ha : a < x₀) (hb : x₀ < b) :
    ∃ T : ℝ → ℝ, T a ≠ T b ∧ ContinuousOn T (Icc a b) ∧
      IsCompact (closure (T '' Icc a b)) ∧
      (∀ x ∈ frontier (Icc a b), ∀ t ∈ Ioo (0 : ℝ) 1, x ≠ (1 - t) • x₀ + t • T x) ∧
      ∃ x ∈ Icc a b, Function.IsFixedPt T x := by
  let T : ℝ → ℝ := fun x ↦ a + b - x
  have hcont : Continuous T := continuous_const.sub continuous_id
  have hTa : a ≤ T a := by dsimp only [T]; linarith
  have hTb : T b ≤ b := by dsimp only [T]; linarith
  have himg : IsCompact (T '' Icc a b) := isCompact_Icc.image hcont
  refine ⟨T, ?_, hcont.continuousOn, by rwa [himg.isClosed.closure_eq],
    boundary_nonEscape_Icc ha hb hTa hTb,
    leraySchauderFixedPoint_Icc ha hb hcont.continuousOn hTa hTb⟩
  dsimp only [T]
  linarith

/-- Sharpness counterexample showing that the boundary non-escape hypothesis in
`leraySchauderFixedPoint_convex_nhds` cannot be dropped: on the compact convex interval
$[0, 1] \subseteq \mathbb{R}$ with interior anchor $1 / 2$, the constant map $T(x) = 2$ satisfies
every other hypothesis (including boundedness and compactness of $[0, 1]$) yet has no fixed point
in $[0, 1]$. -/
theorem exists_counterexample_leraySchauder_without_boundary :
    ∃ (K : Set ℝ) (x₀ : ℝ) (T : ℝ → ℝ),
      IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded K ∧ x₀ ∈ interior K ∧
        ContinuousOn T K ∧ IsCompact (closure (T '' K)) ∧
        ¬ ∃ x ∈ K, Function.IsFixedPt T x := by
  refine ⟨Icc 0 1, 1 / 2, fun _ ↦ 2, isClosed_Icc, convex_Icc 0 1, isCompact_Icc.isBounded,
    ?_, continuousOn_const, ?_, ?_⟩
  · rw [interior_Icc]
    norm_num
  · exact (isCompact_singleton (x := (2 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨_, _, hy⟩ ↦ hy.symm) isClosed_singleton)
  · rintro ⟨x, hx, hfix⟩
    have h2 : (2 : ℝ) = x := hfix
    linarith [hx.2]

end Witnesses

end TauCeti
