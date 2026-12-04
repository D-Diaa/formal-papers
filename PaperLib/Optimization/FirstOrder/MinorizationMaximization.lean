/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.Nonconvex.DirectionalStationarity

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Minorization-Maximization Convergence and Finite Inf/Sup Directional Derivatives

General topological and normed-space foundations for minorization-maximization (MM) algorithms
maximizing an objective `f : E → ℝ` over a constraint set `S : Set E` via tangent minorizers
`g : E → E → ℝ`:

1. **Minorizers, MM sequences, and directional stationarity**: `Optimization.IsMinorizerOn`,
   `Optimization.IsMMSequence`, and `Optimization.IsDirectionalStationaryOn`.
2. **Monotonicity and compact cluster-point optimality**: monotone ascent along MM iterates
   (`Optimization.monotone_comp_isMMSequence`), objective convergence on compact domains
   (`Optimization.tendsto_comp_isMMSequence_of_isCompact`), existence of cluster points
   (`Optimization.exists_mapClusterPt_of_isCompact`), and surrogate maximization at every cluster
   point (`Optimization.isMaxOn_surrogate_of_mapClusterPt`, valid in any topological space).
3. **Directional-derivative and stationarity transfer**: identification of `HasRightDirDerivAt`
   with `PaperLib.Optimization.rightDirectionalDeriv`
   (`Optimization.HasRightDirDerivAt.rightDirectionalDeriv_eq`) and with `TauCeti.rightDirDeriv`
   for convex functions (`Optimization.HasRightDirDerivAt.rightDirDeriv_eq_of_convexOn`), transfer
   of surrogate maximality on convex constraint sets to directional stationarity of `f`
   (`Optimization.isDirectionalStationaryOn_of_isMaxOn_of_hasRightDirDerivAt`), and equality of
   Fréchet derivatives at a point of tangent dominance
   (`Optimization.fderiv_eq_of_eventually_le_of_eq`).
4. **Finite infimum/supremum directional-derivative calculus**: active-index formulas for
   `HasRightDirDerivAt` of `s.inf'` and `s.sup'` of Fréchet differentiable families
   (`Optimization.hasRightDirDerivAt_finset_inf'_of_hasFDerivAt`,
   `Optimization.hasRightDirDerivAt_finset_sup'_of_hasFDerivAt`) and invariance under shared
   pointwise values and derivatives (`Optimization.hasRightDirDerivAt_finset_inf'_eq_of_fderiv_eq`,
   `Optimization.hasRightDirDerivAt_finset_sup'_eq_of_fderiv_eq`).
5. **Non-convergence without uniqueness**: an oscillating 1D MM sequence between two symmetric
   optima showing that full-sequence convergence can fail without uniqueness
   (`Optimization.exists_isMMSequence_nonconvergent_witness`).

## Main declarations

- `Optimization.IsMinorizerOn`, `Optimization.isMinorizerOn_def`, `Optimization.isMinorizerOn_iff`,
  `Optimization.IsMMSequence`, `Optimization.isMMSequence_def`, `Optimization.isMMSequence_iff`,
  `Optimization.IsDirectionalStationaryOn`, `Optimization.isDirectionalStationaryOn_def`,
  `Optimization.isDirectionalStationaryOn_iff`.
- `Optimization.monotone_comp_isMMSequence`,
  `Optimization.tendsto_comp_isMMSequence_of_isCompact`,
  `Optimization.exists_mapClusterPt_of_isCompact`,
  `Optimization.isMaxOn_surrogate_of_mapClusterPt`.
- `Optimization.HasRightDirDerivAt.rightDirectionalDeriv_eq`,
  `Optimization.HasRightDirDerivAt.rightDirDeriv_eq_of_convexOn`,
  `Optimization.isDirectionalStationaryOn_iff_of_hasRightDirDerivAt`,
  `Optimization.isDirectionalStationaryOn_of_isMaxOn_of_hasRightDirDerivAt`,
  `Optimization.fderiv_eq_of_eventually_le_of_eq`.
- `Optimization.hasRightDirDerivAt_finset_inf'_of_hasFDerivAt`,
  `Optimization.hasRightDirDerivAt_finset_inf'_eq_of_fderiv_eq`,
  `Optimization.hasRightDirDerivAt_finset_sup'_of_hasFDerivAt`,
  `Optimization.hasRightDirDerivAt_finset_sup'_eq_of_fderiv_eq`.
- `Optimization.exists_isMMSequence_nonconvergent_witness`.
-/

public section

open Filter Set Topology

namespace Optimization

/-! ### 1. Minorizer, MM Sequence, and Directional Stationarity Definitions -/

section Definitions

variable {E : Type*}

/-- `g : E → E → ℝ` is a minorizer of `f : E → ℝ` on `S : Set E` if `g x y ≤ f x` for all
`x, y ∈ S` and `g y y = f y` for all `y ∈ S`. -/
def IsMinorizerOn (f : E → ℝ) (g : E → E → ℝ) (S : Set E) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, g x y ≤ f x) ∧ (∀ y ∈ S, g y y = f y)

/-- Definitional unfolding of `IsMinorizerOn`. -/
theorem isMinorizerOn_def (f : E → ℝ) (g : E → E → ℝ) (S : Set E) :
    IsMinorizerOn f g S =
      ((∀ x ∈ S, ∀ y ∈ S, g x y ≤ f x) ∧ (∀ y ∈ S, g y y = f y)) := by
  rw [IsMinorizerOn]

/-- Characterization of `IsMinorizerOn`. -/
theorem isMinorizerOn_iff {f : E → ℝ} {g : E → E → ℝ} {S : Set E} :
    IsMinorizerOn f g S ↔
      (∀ x ∈ S, ∀ y ∈ S, g x y ≤ f x) ∧ (∀ y ∈ S, g y y = f y) := by
  rw [IsMinorizerOn]

/-- `seq : ℕ → E` is a minorization-maximization (MM) sequence for surrogate `g` on `S` if every
iterate lies in `S` and `seq (i + 1)` maximizes `x ↦ g x (seq i)` over `S`. -/
def IsMMSequence (g : E → E → ℝ) (S : Set E) (seq : ℕ → E) : Prop :=
  (∀ i, seq i ∈ S) ∧ (∀ i, IsMaxOn (fun x ↦ g x (seq i)) S (seq (i + 1)))

/-- Definitional unfolding of `IsMMSequence`. -/
theorem isMMSequence_def (g : E → E → ℝ) (S : Set E) (seq : ℕ → E) :
    IsMMSequence g S seq =
      ((∀ i, seq i ∈ S) ∧ (∀ i, IsMaxOn (fun x ↦ g x (seq i)) S (seq (i + 1)))) := by
  rw [IsMMSequence]

/-- Characterization of `IsMMSequence`. -/
theorem isMMSequence_iff {g : E → E → ℝ} {S : Set E} {seq : ℕ → E} :
    IsMMSequence g S seq ↔
      (∀ i, seq i ∈ S) ∧ (∀ i, IsMaxOn (fun x ↦ g x (seq i)) S (seq (i + 1))) := by
  rw [IsMMSequence]

/-- A point `x : E` is directionally stationary for maximizing `f : E → ℝ` over `S : Set E` if
`x ∈ S` and `PaperLib.Optimization.rightDirectionalDeriv f x (y - x) ≤ 0` for every `y ∈ S`.
Because `rightDirectionalDeriv` is defined via `Filter.limUnder`, this predicate is intended for
functions whose right directional derivatives exist in `ℝ` along feasible directions (see
`isDirectionalStationaryOn_iff_of_hasRightDirDerivAt`). -/
def IsDirectionalStationaryOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, PaperLib.Optimization.rightDirectionalDeriv f x (y - x) ≤ 0

/-- Definitional unfolding of `IsDirectionalStationaryOn`. -/
theorem isDirectionalStationaryOn_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (S : Set E) (x : E) :
    IsDirectionalStationaryOn f S x =
      (x ∈ S ∧ ∀ y ∈ S, PaperLib.Optimization.rightDirectionalDeriv f x (y - x) ≤ 0) := by
  rw [IsDirectionalStationaryOn]

/-- Characterization of `IsDirectionalStationaryOn`. -/
theorem isDirectionalStationaryOn_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {S : Set E} {x : E} :
    IsDirectionalStationaryOn f S x ↔
      x ∈ S ∧ ∀ y ∈ S, PaperLib.Optimization.rightDirectionalDeriv f x (y - x) ≤ 0 := by
  rw [IsDirectionalStationaryOn]

end Definitions

/-! ### 2. Monotonicity and Compact Cluster-Point Optimality -/

section ClusterPointOptimality

private lemma neBot_inf_comap_of_clusterPt {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {f : ι → α} {a : α} (h : ClusterPt a (Filter.map f l)) :
    (l ⊓ Filter.comap f (𝓝 a)).NeBot := by
  have : (𝓝 a ⊓ Filter.map f l).NeBot := h
  refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : U ⊆ f ⁻¹' Wᶜ := fun x hx hfx ↦ by
    have hmem : x ∈ U ∩ V := ⟨hx, hWV hfx⟩
    rwa [hemp] at hmem
  have hWc : Wᶜ ∈ Filter.map f l := Filter.mem_map.2 (Filter.mem_of_superset hU hdisj)
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map f l)
    (by simpa [Set.inter_compl_self] using Filter.inter_mem_inf hW hWc)

/-- Every MM sequence for a minorizer `g` of `f` on `S` produces a nondecreasing sequence of
objective values `f (seq i)`. -/
theorem monotone_comp_isMMSequence {E : Type*} {f : E → ℝ} {g : E → E → ℝ} {S : Set E}
    {seq : ℕ → E} (hmin : IsMinorizerOn f g S) (hmm : IsMMSequence g S seq) :
    Monotone (f ∘ seq) := by
  obtain ⟨hle, heq⟩ := isMinorizerOn_iff.1 hmin
  obtain ⟨hmem, hmax⟩ := isMMSequence_iff.1 hmm
  refine monotone_nat_of_le_succ fun i ↦ ?_
  calc (f ∘ seq) i = g (seq i) (seq i) := (heq (seq i) (hmem i)).symm
    _ ≤ g (seq (i + 1)) (seq i) := hmax i (hmem i)
    _ ≤ f (seq (i + 1)) := hle (seq (i + 1)) (hmem (i + 1)) (seq i) (hmem i)

/-- If `S` is compact and `f` is continuous on `S`, then the objective values along any MM
sequence converge to a finite limit. -/
theorem tendsto_comp_isMMSequence_of_isCompact {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {g : E → E → ℝ} {S : Set E} {seq : ℕ → E}
    (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmin : IsMinorizerOn f g S) (hmm : IsMMSequence g S seq) :
    ∃ L : ℝ, Tendsto (f ∘ seq) atTop (𝓝 L) := by
  have hmono : Monotone (f ∘ seq) := monotone_comp_isMMSequence hmin hmm
  obtain ⟨M, hM⟩ := (hS.image_of_continuousOn hf).bddAbove
  have hbdd : BddAbove (Set.range (f ∘ seq)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hM ⟨seq i, (isMMSequence_iff.1 hmm).1 i, rfl⟩
  exact ⟨⨆ i, (f ∘ seq) i, tendsto_atTop_ciSup hmono hbdd⟩

/-- Every sequence contained in a compact set `S` admits a cluster point `zStar ∈ S`. -/
theorem exists_mapClusterPt_of_isCompact {E : Type*} [TopologicalSpace E]
    {S : Set E} {seq : ℕ → E} (hS : IsCompact S) (hmem : ∀ i, seq i ∈ S) :
    ∃ zStar ∈ S, MapClusterPt zStar atTop seq := by
  have hle : Filter.map seq atTop ≤ 𝓟 S := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall hmem
  exact hS.exists_clusterPt hle

/-- At any cluster point `zStar ∈ S` of an MM sequence `seq` in a compact set `S`, if `f` is
continuous on `S` and `y ↦ g x y` is continuous within `S` at `zStar` for each `x ∈ S`, then
`zStar` maximizes the frozen surrogate `x ↦ g x zStar` over `S`. -/
theorem isMaxOn_surrogate_of_mapClusterPt {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {g : E → E → ℝ} {S : Set E} {seq : ℕ → E} {zStar : E}
    (hS : IsCompact S) (hf : ContinuousOn f S)
    (hmin : IsMinorizerOn f g S) (hmm : IsMMSequence g S seq)
    (hzStar : zStar ∈ S) (hclust : MapClusterPt zStar atTop seq)
    (hg : ∀ x ∈ S, ContinuousWithinAt (fun y ↦ g x y) S zStar) :
    IsMaxOn (fun x ↦ g x zStar) S zStar := by
  obtain ⟨hle, heq⟩ := isMinorizerOn_iff.1 hmin
  obtain ⟨hmem, hmax⟩ := isMMSequence_iff.1 hmm
  have hne : (atTop ⊓ Filter.comap seq (𝓝 zStar)).NeBot :=
    neBot_inf_comap_of_clusterPt hclust
  let F : Filter ℕ := atTop ⊓ Filter.comap seq (𝓝 zStar)
  have hseq_within : Tendsto seq F (𝓝[S] zStar) :=
    tendsto_nhdsWithin_iff.2
      ⟨tendsto_comap.mono_left inf_le_right, Filter.Eventually.of_forall hmem⟩
  obtain ⟨L, hL⟩ := tendsto_comp_isMMSequence_of_isCompact hS hf hmin hmm
  have hL_eq : L = f zStar :=
    tendsto_nhds_unique (hL.mono_left inf_le_left) ((hf zStar hzStar).tendsto.comp hseq_within)
  have hf_shift : Tendsto (fun i ↦ f (seq (i + 1))) F (𝓝 (f zStar)) :=
    hL_eq ▸ (hL.comp (tendsto_add_atTop_nat 1)).mono_left inf_le_left
  refine isMaxOn_iff.2 fun x hx ↦ ?_
  have hg_F : Tendsto (fun i ↦ g x (seq i)) F (𝓝 (g x zStar)) :=
    (hg x hx).tendsto.comp hseq_within
  have hstep : ∀ i, g x (seq i) ≤ f (seq (i + 1)) := fun i ↦
    (hmax i hx).trans (hle (seq (i + 1)) (hmem (i + 1)) (seq i) (hmem i))
  have hle_z : g x zStar ≤ f zStar :=
    le_of_tendsto_of_tendsto hg_F hf_shift (Filter.Eventually.of_forall hstep)
  rwa [heq zStar hzStar]

end ClusterPointOptimality

/-! ### 3. Directional Derivative and Stationarity Transfer -/

section StationarityTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `f : E → ℝ` has right directional derivative `D` at `x` in the sense of
`HasRightDirDerivAt`, `PaperLib.Optimization.rightDirectionalDeriv f x v` equals `D v` for every
direction `v`. -/
theorem HasRightDirDerivAt.rightDirectionalDeriv_eq {f : E → ℝ} {D : E → ℝ} {x : E}
    (h : HasRightDirDerivAt f D x) (v : E) :
    PaperLib.Optimization.rightDirectionalDeriv f x v = D v := by
  refine PaperLib.Optimization.rightDirectionalDeriv_eq_of_tendsto ?_
  refine (h v).congr fun t ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]

/-- For a globally convex function `f : E → ℝ` satisfying `HasRightDirDerivAt f D x`, the
convex secant infimum `TauCeti.rightDirDeriv f x v` coincides with `D v`. -/
theorem HasRightDirDerivAt.rightDirDeriv_eq_of_convexOn {f : E → ℝ} {D : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (h : HasRightDirDerivAt f D x) (v : E) :
    TauCeti.rightDirDeriv f x v = D v := by
  rw [← PaperLib.Optimization.rightDirectionalDeriv_of_convexOn hf x v]
  exact h.rightDirectionalDeriv_eq v

/-- Characterization of `IsDirectionalStationaryOn` in terms of an explicit right directional
derivative `D`. -/
theorem isDirectionalStationaryOn_iff_of_hasRightDirDerivAt {f D : E → ℝ} {S : Set E} {x : E}
    (h : HasRightDirDerivAt f D x) :
    IsDirectionalStationaryOn f S x ↔ x ∈ S ∧ ∀ y ∈ S, D (y - x) ≤ 0 := by
  simp only [isDirectionalStationaryOn_iff, h.rightDirectionalDeriv_eq]

/-- If `zStar ∈ S` maximizes `x ↦ g x zStar` over a convex set `S`, and `f` and `x ↦ g x zStar`
share the same right directional derivative at `zStar`, then `zStar` is directionally stationary
for `f` on `S`. -/
theorem isDirectionalStationaryOn_of_isMaxOn_of_hasRightDirDerivAt {f : E → ℝ} {g : E → E → ℝ}
    {S : Set E} {zStar : E} {Df Dg : E → ℝ}
    (hS : Convex ℝ S) (hzStar : zStar ∈ S) (hmax : IsMaxOn (fun x ↦ g x zStar) S zStar)
    (hf : HasRightDirDerivAt f Df zStar) (hg : HasRightDirDerivAt (fun x ↦ g x zStar) Dg zStar)
    (heq : ∀ v, Df v = Dg v) :
    IsDirectionalStationaryOn f S zStar := by
  refine (isDirectionalStationaryOn_iff_of_hasRightDirDerivAt hf).2 ⟨hzStar, fun y hy ↦ ?_⟩
  rw [heq (y - zStar)]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (g (zStar + t • (y - zStar)) zStar - g zStar zStar) ≤ 0 := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hcomb : (1 - t) • zStar + t • y = zStar + t • (y - zStar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hmem : zStar + t • (y - zStar) ∈ S :=
      hcomb ▸ hS hzStar hy (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel 1 t)
    have hle : g (zStar + t • (y - zStar)) zStar - g zStar zStar ≤ 0 := sub_nonpos.2 (hmax hmem)
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) hle
  exact le_of_tendsto (hg (y - zStar)) hev

/-- If `g ≤ f` on a neighborhood of `x₀` and `g x₀ = f x₀`, and both functions are Fréchet
differentiable at `x₀`, then their Fréchet derivatives at `x₀` coincide. -/
theorem fderiv_eq_of_eventually_le_of_eq {f g : E → ℝ} {x₀ : E} {Lg Lf : E →L[ℝ] ℝ}
    (hle : ∀ᶠ x in 𝓝 x₀, g x ≤ f x) (heq : g x₀ = f x₀)
    (hg : HasFDerivAt g Lg x₀) (hf : HasFDerivAt f Lf x₀) :
    Lg = Lf := by
  have hmin : IsLocalMin (fun x ↦ f x - g x) x₀ :=
    hle.mono fun x hx ↦ by dsimp only; linarith
  have h0 : Lf - Lg = 0 := hmin.hasFDerivAt_eq_zero (hf.sub hg)
  exact (sub_eq_zero.1 h0).symm

end StationarityTransfer

/-! ### 4. Finite Infimum and Supremum Directional Derivative Calculus -/

section FiniteInfSup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma finset_inf'_sub_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (c : ℝ) :
    s.inf' hs a - c = s.inf' hs (fun i ↦ a i - c) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hs _ fun i hi ↦ sub_le_sub_right (Finset.inf'_le _ hi) c
  · rw [le_sub_iff_add_le]
    exact Finset.le_inf' hs _ fun i hi ↦ by linarith [Finset.inf'_le (fun j ↦ a j - c) hi]

private lemma mul_finset_inf'_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * s.inf' hs a = s.inf' hs (fun i ↦ c * a i) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · refine le_antisymm ?_ ?_
    · exact Finset.le_inf' hs _ fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) hcpos.le
    · rw [← div_le_iff₀' hcpos]
      exact Finset.le_inf' hs _ fun i hi ↦
        (div_le_iff₀' hcpos).2 (Finset.inf'_le (fun j ↦ c * a j) hi)

private lemma finset_inf'_congr {ι : Type*} {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s = t) {a b : ι → ℝ} (hab : ∀ i ∈ s, a i = b i) :
    s.inf' hs a = t.inf' ht b := by
  subst hst
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hs _ fun i hi ↦ (hab i hi) ▸ Finset.inf'_le _ hi
  · exact Finset.le_inf' hs _ fun i hi ↦ (hab i hi).symm ▸ Finset.inf'_le _ hi

private lemma finset_sup'_congr {ι : Type*} {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : s = t) {a b : ι → ℝ} (hab : ∀ i ∈ s, a i = b i) :
    s.sup' hs a = t.sup' ht b := by
  subst hst
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hs _ fun i hi ↦ (hab i hi) ▸ Finset.le_sup' _ hi
  · exact Finset.sup'_le hs _ fun i hi ↦ (hab i hi).symm ▸ Finset.le_sup' _ hi

private lemma tendsto_finset_inf' {ι α : Type*} {F : Filter α} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → α → ℝ) (l : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (l i))) :
    Tendsto (fun x ↦ s.inf' hs (fun i ↦ f i x)) F (𝓝 (s.inf' hs l)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : ∀ i ∈ s, a < l i := fun i hi ↦ ha.trans_le (Finset.inf'_le l hi)
    have hfin : ∀ i ∈ s, ∀ᶠ x in F, a < f i x :=
      fun i hi ↦ (hf i hi).eventually (Ioi_mem_nhds (hlt i hi))
    filter_upwards [(Filter.eventually_all_finset s).2 hfin] with x hx
    exact (Finset.lt_inf'_iff hs).2 hx
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hs l
    have hlt : l i₀ < b := hi₀_eq ▸ hb
    filter_upwards [(hf i₀ hi₀).eventually (Iio_mem_nhds hlt)] with x hx
    exact (Finset.inf'_le (fun i ↦ f i x) hi₀).trans_lt hx

private lemma neg_finset_inf'_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) :
    -s.inf' hs (fun i ↦ -a i) = s.sup' hs a := by
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    exact Finset.le_inf' hs _ fun i hi ↦ neg_le_neg (Finset.le_sup' a hi)
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    rw [le_neg]
    exact Finset.inf'_le (fun j ↦ -a j) hi

/-- **Finite infimum directional derivative**: for a nonempty finite family of functions `φ i`
Fréchet differentiable at `x₀` with derivatives `L i`, the pointwise infimum `x ↦ s.inf' hs (φ · x)`
is right directionally differentiable at `x₀`, with directional derivative equal to the infimum
of `L i v` over the active index set `act = {i ∈ s | φ i x₀ = s.inf' hs (φ · x₀)}`. -/
theorem hasRightDirDerivAt_finset_inf'_of_hasFDerivAt {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → E → ℝ} {L : ι → E →L[ℝ] ℝ} {x₀ : E}
    (h : ∀ i ∈ s, HasFDerivAt (φ i) (L i) x₀) :
    let m := s.inf' hs (fun i ↦ φ i x₀)
    let act := s.filter (fun i ↦ φ i x₀ = m)
    ∃ hact : act.Nonempty,
      HasRightDirDerivAt (fun x ↦ s.inf' hs (fun i ↦ φ i x))
        (fun v ↦ act.inf' hact (fun i ↦ L i v)) x₀ := by
  classical
  intro m act
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ φ i x₀)
  have hi₀_act : i₀ ∈ act := Finset.mem_filter.2 ⟨hi₀_mem, hi₀_eq.symm⟩
  have hact : act.Nonempty := ⟨i₀, hi₀_act⟩
  refine ⟨hact, fun v ↦ ?_⟩
  have hcont_ray (i : ι) (hi : i ∈ s) :
      Tendsto (fun t : ℝ ↦ φ i (x₀ + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (φ i x₀)) := by
    have hline : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
      have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := x₀)).add (h0.smul_const v)
    exact ((h i hi).continuousAt.tendsto).comp hline
  have hinact (j : ι) (hj : j ∈ s) (hj_not : j ∉ act) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ i₀ (x₀ + t • v) < φ j (x₀ + t • v) := by
    have hlt : φ i₀ x₀ < φ j x₀ := by
      have hle : m ≤ φ j x₀ := Finset.inf'_le (fun i ↦ φ i x₀) hj
      have hne : φ j x₀ ≠ m := fun heq ↦ hj_not (Finset.mem_filter.2 ⟨hj, heq⟩)
      rw [← hi₀_eq]
      exact lt_of_le_of_ne hle hne.symm
    have h1 := (hcont_ray i₀ hi₀_mem).eventually
      (Iio_mem_nhds (by linarith : φ i₀ x₀ < (φ i₀ x₀ + φ j x₀) / 2))
    have h2 := (hcont_ray j hj).eventually
      (Ioi_mem_nhds (by linarith : (φ i₀ x₀ + φ j x₀) / 2 < φ j x₀))
    filter_upwards [h1, h2] with t ht1 ht2
    exact ht1.trans ht2
  have hev_inact :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j ∈ s, j ∉ act → φ i₀ (x₀ + t • v) < φ j (x₀ + t • v) := by
    have hfin : ∀ j ∈ s \ act,
        ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ i₀ (x₀ + t • v) < φ j (x₀ + t • v) :=
      fun j hj ↦ hinact j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2
    filter_upwards [(Filter.eventually_all_finset (s \ act)).2 hfin] with t ht j hj hj_not
    exact ht j (Finset.mem_sdiff.2 ⟨hj, hj_not⟩)
  have hact_lim :
      Tendsto (fun t : ℝ ↦ act.inf' hact (fun i ↦ t⁻¹ * (φ i (x₀ + t • v) - φ i x₀)))
        (𝓝[>] (0 : ℝ)) (𝓝 (act.inf' hact (fun i ↦ L i v))) := by
    refine tendsto_finset_inf' act hact _ _ fun i hi ↦ ?_
    have his : i ∈ s := (Finset.mem_filter.1 hi).1
    simpa [smul_eq_mul] using (h i his).hasRightDirDerivAt v
  refine hact_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_inact] with t (ht0 : 0 < t) ht_inact
  have hinf_eq :
      s.inf' hs (fun i ↦ φ i (x₀ + t • v)) = act.inf' hact (fun i ↦ φ i (x₀ + t • v)) := by
    refine le_antisymm ?_ ?_
    · exact Finset.le_inf' hact _ fun i hi ↦
        Finset.inf'_le (fun j ↦ φ j (x₀ + t • v)) (Finset.mem_filter.1 hi).1
    · refine Finset.le_inf' hs _ fun i hi ↦ ?_
      by_cases hi_act : i ∈ act
      · exact Finset.inf'_le (fun j ↦ φ j (x₀ + t • v)) hi_act
      · exact (Finset.inf'_le (fun j ↦ φ j (x₀ + t • v)) hi₀_act).trans (ht_inact i hi hi_act).le
  rw [smul_eq_mul, hinf_eq, finset_inf'_sub_const act hact _ m,
    mul_finset_inf'_of_nonneg act hact _ (inv_nonneg.2 ht0.le)]
  exact finset_inf'_congr hact hact rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]

/-- If two finite families `φ₁` and `φ₂` agree in pointwise values and Fréchet derivatives at `x₀`
for every index `i ∈ s`, then `s.inf' hs (φ₁ · x)` and `s.inf' hs (φ₂ · x)` share a common right
directional derivative at `x₀`. -/
theorem hasRightDirDerivAt_finset_inf'_eq_of_fderiv_eq {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {φ₁ φ₂ : ι → E → ℝ} {L₁ L₂ : ι → E →L[ℝ] ℝ} {x₀ : E}
    (h₁ : ∀ i ∈ s, HasFDerivAt (φ₁ i) (L₁ i) x₀)
    (h₂ : ∀ i ∈ s, HasFDerivAt (φ₂ i) (L₂ i) x₀)
    (hval : ∀ i ∈ s, φ₁ i x₀ = φ₂ i x₀)
    (hder : ∀ i ∈ s, L₁ i = L₂ i) :
    ∃ D : E → ℝ,
      HasRightDirDerivAt (fun x ↦ s.inf' hs (fun i ↦ φ₁ i x)) D x₀ ∧
      HasRightDirDerivAt (fun x ↦ s.inf' hs (fun i ↦ φ₂ i x)) D x₀ := by
  obtain ⟨hact₁, hd₁⟩ := hasRightDirDerivAt_finset_inf'_of_hasFDerivAt hs h₁
  obtain ⟨hact₂, hd₂⟩ := hasRightDirDerivAt_finset_inf'_of_hasFDerivAt hs h₂
  have hm : s.inf' hs (fun i ↦ φ₁ i x₀) = s.inf' hs (fun i ↦ φ₂ i x₀) :=
    finset_inf'_congr hs hs rfl hval
  have hact_eq : s.filter (fun i ↦ φ₁ i x₀ = s.inf' hs (fun j ↦ φ₁ j x₀)) =
      s.filter (fun i ↦ φ₂ i x₀ = s.inf' hs (fun j ↦ φ₂ j x₀)) :=
    Finset.filter_congr fun i hi ↦ by rw [hval i hi, hm]
  have hD_eq : (fun v ↦ (s.filter (fun i ↦ φ₁ i x₀ = s.inf' hs (fun j ↦ φ₁ j x₀))).inf'
        hact₁ (fun i ↦ L₁ i v)) =
      (fun v ↦ (s.filter (fun i ↦ φ₂ i x₀ = s.inf' hs (fun j ↦ φ₂ j x₀))).inf'
        hact₂ (fun i ↦ L₂ i v)) := by
    ext v
    exact finset_inf'_congr hact₁ hact₂ hact_eq fun i hi ↦
      congrArg (fun M : E →L[ℝ] ℝ ↦ M v) (hder i (Finset.mem_filter.1 hi).1)
  exact ⟨_, hd₁, hD_eq ▸ hd₂⟩

/-- **Finite supremum directional derivative**: for a nonempty finite family of functions `φ i`
Fréchet differentiable at `x₀` with derivatives `L i`, the pointwise supremum
`x ↦ s.sup' hs (φ · x)` is right directionally differentiable at `x₀`, with directional
derivative equal to the supremum of `L i v` over the active index set
`act = {i ∈ s | φ i x₀ = s.sup' hs (φ · x₀)}`. -/
theorem hasRightDirDerivAt_finset_sup'_of_hasFDerivAt {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → E → ℝ} {L : ι → E →L[ℝ] ℝ} {x₀ : E}
    (h : ∀ i ∈ s, HasFDerivAt (φ i) (L i) x₀) :
    let M := s.sup' hs (fun i ↦ φ i x₀)
    let act := s.filter (fun i ↦ φ i x₀ = M)
    ∃ hact : act.Nonempty,
      HasRightDirDerivAt (fun x ↦ s.sup' hs (fun i ↦ φ i x))
        (fun v ↦ act.sup' hact (fun i ↦ L i v)) x₀ := by
  intro M act
  have hneg : ∀ i ∈ s, HasFDerivAt (fun x ↦ -φ i x) (-L i) x₀ := fun i hi ↦ (h i hi).neg
  obtain ⟨hact_neg, hd_neg⟩ := hasRightDirDerivAt_finset_inf'_of_hasFDerivAt hs hneg
  have hm_eq : s.inf' hs (fun i ↦ -φ i x₀) = -M := by
    rw [← neg_neg (s.inf' hs (fun i ↦ -φ i x₀)), neg_finset_inf'_neg]
  have hact_eq : s.filter (fun i ↦ -φ i x₀ = s.inf' hs (fun j ↦ -φ j x₀)) = act :=
    Finset.filter_congr fun i _ ↦ by rw [hm_eq, neg_inj]
  have hact : act.Nonempty := hact_eq ▸ hact_neg
  refine ⟨hact, fun v ↦ ?_⟩
  have hneg_lim := (hd_neg v).neg
  have hD : -(s.filter (fun i ↦ -φ i x₀ = s.inf' hs (fun j ↦ -φ j x₀))).inf'
      hact_neg (fun i ↦ (-L i) v) = act.sup' hact (fun i ↦ L i v) := by
    have hinf_eq : (s.filter (fun i ↦ -φ i x₀ = s.inf' hs (fun j ↦ -φ j x₀))).inf'
          hact_neg (fun i ↦ (-L i) v) =
        act.inf' hact (fun i ↦ -L i v) :=
      finset_inf'_congr hact_neg hact hact_eq fun i _ ↦ rfl
    rw [hinf_eq, neg_finset_inf'_neg]
  rw [hD] at hneg_lim
  refine hneg_lim.congr fun t ↦ ?_
  dsimp only
  rw [← neg_finset_inf'_neg s hs (fun i ↦ φ i (x₀ + t • v)),
    ← neg_finset_inf'_neg s hs (fun i ↦ φ i x₀)]
  simp only [smul_eq_mul]
  ring

/-- If two finite families `φ₁` and `φ₂` agree in pointwise values and Fréchet derivatives at `x₀`
for every index `i ∈ s`, then `s.sup' hs (φ₁ · x)` and `s.sup' hs (φ₂ · x)` share a common right
directional derivative at `x₀`. -/
theorem hasRightDirDerivAt_finset_sup'_eq_of_fderiv_eq {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {φ₁ φ₂ : ι → E → ℝ} {L₁ L₂ : ι → E →L[ℝ] ℝ} {x₀ : E}
    (h₁ : ∀ i ∈ s, HasFDerivAt (φ₁ i) (L₁ i) x₀)
    (h₂ : ∀ i ∈ s, HasFDerivAt (φ₂ i) (L₂ i) x₀)
    (hval : ∀ i ∈ s, φ₁ i x₀ = φ₂ i x₀)
    (hder : ∀ i ∈ s, L₁ i = L₂ i) :
    ∃ D : E → ℝ,
      HasRightDirDerivAt (fun x ↦ s.sup' hs (fun i ↦ φ₁ i x)) D x₀ ∧
      HasRightDirDerivAt (fun x ↦ s.sup' hs (fun i ↦ φ₂ i x)) D x₀ := by
  obtain ⟨hact₁, hd₁⟩ := hasRightDirDerivAt_finset_sup'_of_hasFDerivAt hs h₁
  obtain ⟨hact₂, hd₂⟩ := hasRightDirDerivAt_finset_sup'_of_hasFDerivAt hs h₂
  have hM : s.sup' hs (fun i ↦ φ₁ i x₀) = s.sup' hs (fun i ↦ φ₂ i x₀) :=
    finset_sup'_congr hs hs rfl hval
  have hact_eq : s.filter (fun i ↦ φ₁ i x₀ = s.sup' hs (fun j ↦ φ₁ j x₀)) =
      s.filter (fun i ↦ φ₂ i x₀ = s.sup' hs (fun j ↦ φ₂ j x₀)) :=
    Finset.filter_congr fun i hi ↦ by rw [hval i hi, hM]
  have hD_eq : (fun v ↦ (s.filter (fun i ↦ φ₁ i x₀ = s.sup' hs (fun j ↦ φ₁ j x₀))).sup'
        hact₁ (fun i ↦ L₁ i v)) =
      (fun v ↦ (s.filter (fun i ↦ φ₂ i x₀ = s.sup' hs (fun j ↦ φ₂ j x₀))).sup'
        hact₂ (fun i ↦ L₂ i v)) := by
    ext v
    exact finset_sup'_congr hact₁ hact₂ hact_eq fun i hi ↦
      congrArg (fun M : E →L[ℝ] ℝ ↦ M v) (hder i (Finset.mem_filter.1 hi).1)
  exact ⟨_, hd₁, hD_eq ▸ hd₂⟩

end FiniteInfSup

/-! ### 5. Non-Convergence Without Uniqueness -/

section Counterexamples

/-- On `S = [-1, 1] ⊆ ℝ`, `g x y = x^2 - (x^2 - y^2)^2` minorizes `f x = x^2`, and the
oscillating sequence `seq i = (-1)^i` is a valid MM sequence whose cluster points `1` and `-1`
are both directionally stationary for `f` on `S`, yet the full sequence `seq` fails to converge. -/
theorem exists_isMMSequence_nonconvergent_witness :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (S : Set ℝ) (seq : ℕ → ℝ),
      IsCompact S ∧
      Convex ℝ S ∧
      ContinuousOn f S ∧
      (∀ z ∈ S, ∀ x ∈ S, ContinuousWithinAt (fun y ↦ g x y) S z) ∧
      IsMinorizerOn f g S ∧
      IsMMSequence g S seq ∧
      MapClusterPt 1 atTop seq ∧
      MapClusterPt (-1) atTop seq ∧
      IsDirectionalStationaryOn f S 1 ∧
      IsDirectionalStationaryOn f S (-1) ∧
      ¬ ∃ z : ℝ, Tendsto seq atTop (𝓝 z) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let g : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 - (x ^ 2 - y ^ 2) ^ 2
  let S : Set ℝ := Set.Icc (-1 : ℝ) 1
  let seq : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i
  have hS_comp : IsCompact S := isCompact_Icc
  have hS_conv : Convex ℝ S := convex_Icc (-1) 1
  have hf_cont : ContinuousOn f S := by fun_prop
  have hg_cont : ∀ z ∈ S, ∀ x ∈ S, ContinuousWithinAt (fun y ↦ g x y) S z := fun z _ x _ ↦
    (by fun_prop : Continuous fun y : ℝ ↦ g x y).continuousWithinAt
  have hmin : IsMinorizerOn f g S := by
    refine isMinorizerOn_iff.2 ⟨fun x _ y _ ↦ ?_, fun y _ ↦ ?_⟩
    · exact sub_le_self _ (sq_nonneg _)
    · simp [f, g]
  have hmm : IsMMSequence g S seq := by
    refine isMMSequence_iff.2 ⟨fun i ↦ ?_, fun i ↦ isMaxOn_iff.2 fun x hx ↦ ?_⟩
    · rcases neg_one_pow_eq_or ℝ i with h1 | h1 <;> simp [seq, S, h1]
    · have hseq_sq (k : ℕ) : seq k ^ 2 = 1 := by
        dsimp [seq]
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hx_sq : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 ⟨hx.1, hx.2⟩)
      have hg_next : g (seq (i + 1)) (seq i) = 1 := by
        dsimp [g]
        rw [hseq_sq (i + 1), hseq_sq i]
        norm_num
      rw [hg_next]
      exact (sub_le_self _ (sq_nonneg _)).trans hx_sq
  have hclust_one : MapClusterPt 1 atTop seq := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    refine Filter.frequently_atTop.2 fun N ↦ ⟨2 * N, Nat.le_mul_of_pos_left N (by decide), ?_⟩
    have hval : seq (2 * N) = 1 := by simp [seq, pow_mul]
    simpa [hval] using mem_of_mem_nhds hU
  have hclust_neg : MapClusterPt (-1) atTop seq := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    refine Filter.frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, ?_⟩
    have hval : seq (2 * N + 1) = -1 := by simp [seq, pow_succ, pow_mul]
    simpa [hval] using mem_of_mem_nhds hU
  have hstat_one : IsDirectionalStationaryOn f S 1 := by
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 1 := hasDerivAt_id' (1 : ℝ)
    have hd : HasDerivAt f (2 : ℝ) 1 := by
      simpa [f, sq] using (hid.fun_mul hid).congr_deriv (by norm_num : (1 : ℝ) * 1 + 1 * 1 = 2)
    refine (isDirectionalStationaryOn_iff_of_hasRightDirDerivAt
      hd.hasFDerivAt.hasRightDirDerivAt).2 ⟨⟨by norm_num, le_rfl⟩, fun y hy ↦ ?_⟩
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    linarith [hy.2]
  have hstat_neg : IsDirectionalStationaryOn f S (-1) := by
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 (-1) := hasDerivAt_id' (-1 : ℝ)
    have hd : HasDerivAt f (-2 : ℝ) (-1) := by
      simpa [f, sq] using
        (hid.fun_mul hid).congr_deriv (by norm_num : (1 : ℝ) * (-1) + (-1) * 1 = -2)
    refine (isDirectionalStationaryOn_iff_of_hasRightDirDerivAt
      hd.hasFDerivAt.hasRightDirDerivAt).2 ⟨⟨le_rfl, by norm_num⟩, fun y hy ↦ ?_⟩
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    linarith [hy.1]
  have hdiv : ¬ ∃ z : ℝ, Tendsto seq atTop (𝓝 z) := by
    rintro ⟨z, hz⟩
    have heven : Tendsto (fun k : ℕ ↦ seq (2 * k)) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have hodd : Tendsto (fun k : ℕ ↦ seq (2 * k + 1)) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
    have he1 : (fun k : ℕ ↦ seq (2 * k)) = fun _ ↦ (1 : ℝ) := by
      ext k; simp [seq, pow_mul]
    have ho1 : (fun k : ℕ ↦ seq (2 * k + 1)) = fun _ ↦ (-1 : ℝ) := by
      ext k; simp [seq, pow_succ, pow_mul]
    rw [he1] at heven
    rw [ho1] at hodd
    have hz1 : z = 1 := tendsto_nhds_unique heven tendsto_const_nhds
    have hzm1 : z = -1 := tendsto_nhds_unique hodd tendsto_const_nhds
    linarith
  exact ⟨f, g, S, seq, hS_comp, hS_conv, hf_cont, hg_cont, hmin, hmm, hclust_one, hclust_neg,
    hstat_one, hstat_neg, hdiv⟩

end Counterexamples

end Optimization
