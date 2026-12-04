module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Basic

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Meromorphic Graphs and Stoll Weakly Meromorphic Maps

This module develops foundational (under standard Lean axioms) theory for one-dimensional
meromorphic
boundary limits
in the Riemann sphere $\mathrm{OnePoint}\,\mathbb{C} \cong \mathbb{P}^1(\mathbb{C})$, Stoll's
weakly meromorphic maps on complex manifolds, the Osgood-space criterion of Greb--Miebach, and
equivariant meromorphic graphs under topological group actions.

## Main declarations

* **Punctured limits of 1D meromorphic functions**:
  * `MeromorphicAt.tendsto_onePoint_infty_of_meromorphicOrderAt_neg`,
    `MeromorphicAt.tendsto_onePoint_of_meromorphicOrderAt_nonneg`,
    `MeromorphicAt.tendsto_onePoint_infty_iff`: characterization of poles as punctured convergence
    to `OnePoint.infty` in proper normed spaces.
  * `MeromorphicAt.existsUnique_tendsto_onePoint`, `MeromorphicAt.existsUnique_tendsto_osgood`,
    `MeromorphicAt.subsingleton_seq_mapClusterPt_onePoint`: every meromorphic germ into a proper
    normed space (or arbitrary product thereof in Osgood space `ι → OnePoint E`) has a unique
    punctured limit in `OnePoint E`.
* **1D complex analytic submanifolds and local parametrizations**:
  * `Complex.IsComplexCurveSubmanifold`: coordinate-independent predicate for $1$-dimensional
    complex analytic submanifolds of a complex manifold (built on `TauCeti.IsMAnalyticSubmanifold`).
  * `Complex.IsComplexCurveSubmanifold.exists_local_param`,
    `Complex.IsComplexCurveSubmanifold.exists_subset_closure_subset`: local biholomorphic
    parametrizations $\gamma : \Delta \to W \cap C$ and relatively compact sub-curve shrinking.
* **Stoll weakly meromorphic maps**:
  * `Complex.curveAccumPoints`: sequential accumulation points along $C \setminus A$ at $p_0$.
  * `Complex.IsWeaklyMeromorphicOn`: Stoll's weak meromorphicity across a subset $A \subseteq X$,
    with closure-condition equivalence (`Complex.isWeaklyMeromorphicOn_iff_without_closure`).
  * `Complex.IsWeaklyMeromorphicOn.of_comp_continuous_injective`,
    `Complex.IsWeaklyMeromorphicOn.of_isEmbedding`,
    `Complex.IsWeaklyMeromorphicOn.codRestrict`: Stoll's range-restriction theorem.
  * `Complex.isWeaklyMeromorphicOn_of_subsingleton_graph_fiber`,
    `Complex.isWeaklyMeromorphicOn_osgood_of_meromorphicAt_comp`,
    `Complex.isWeaklyMeromorphicOn_of_meromorphic_coords`: curve-graph criterion and Osgood-space
    coordinate criterion for weakly meromorphic maps into subspaces of $\mathbb{C}^N$.
* **Meromorphic graphs and group equivariance**:
  * `Complex.MeromorphicGraph`: bundled closed nowhere-dense pole locus $P_f$ and continuous
    function on $X \setminus P_f$, with closed graph `MeromorphicGraph.graph` in
    $X \times \mathrm{OnePoint}\,\mathbb{C}$, exact fiber characterization over the domain of
    definition, intrinsic minimal pole set `MeromorphicGraph.minimalPoleSet`, `MulAction`
    equivariance (`MeromorphicGraph.graph_smul`,
    `MeromorphicGraph.minimalPoleSet_smul_eq_of_graph_invariant`,
    `MeromorphicGraph.graph_invariant_iff_of_poleSet_invariant`,
    `MeromorphicGraph.graph_invariant_of_dense_invariant`),
    `MeromorphicGraph.isNowhereDense_preimage_of_isOpenMap`, and quotient descent
    (`MeromorphicGraph.descend`).
* **Nontrivial positive and negative witnesses on $\mathbb{C}$**:
  * `Complex.inv_isWeaklyMeromorphicOn_onePoint`, `Complex.inv_isWeaklyMeromorphicOn`,
    `Complex.invSqMeromorphicGraph`, `Complex.invSqMeromorphicGraph_graph_invariant`: positive
    witnesses ($z \mapsto z^{-1}$ and $\{\pm 1\}$-invariant $z \mapsto z^{-2}$).
  * `Complex.not_isWeaklyMeromorphicOn_exp_inv`,
    `Complex.not_isWeaklyMeromorphicOn_onePoint_exp_inv`,
    `Complex.not_meromorphicAt_exp_inv_zero`: holomorphic essential-singularity counterexample
    $z \mapsto \exp(z^{-1})$ on $\mathbb{C} \setminus \{0\}$.

## References

* W. Stoll, *Über meromorphe Modifikationen I, II*, Math. Z. 61 (1954/55), 206--234 and 467--488.
* R. Remmert, *Holomorphe und meromorphe Abbildungen komplexer Räume*, Math. Ann. 133 (1957),
  328--370.
* D. Greb and C. Miebach, *Invariant meromorphic functions on Stein spaces*, Ann. Inst. Fourier
  (Grenoble) 62 (2012), 1983--2011.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold Pointwise

/-! ### 1. Punctured-limit behavior of 1D meromorphic functions in `OnePoint` -/

namespace MeromorphicAt

section OnePointLimits

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {x : 𝕜}

/-- If a meromorphic function `f : 𝕜 → E` into a proper normed space has negative order at `x`,
then `OnePoint.some ∘ f` converges to `OnePoint.infty` along `𝓝[≠] x`. -/
theorem tendsto_onePoint_infty_of_meromorphicOrderAt_neg [ProperSpace E]
    (ho : meromorphicOrderAt f x < 0) :
    Tendsto (fun z ↦ (f z : OnePoint E)) (𝓝[≠] x) (𝓝 OnePoint.infty) := by
  have hcob : Tendsto f (𝓝[≠] x) (Bornology.cobounded E) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg ho
  rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact] at hcob
  exact OnePoint.tendsto_coe_infty.comp hcob

/-- If `f : 𝕜 → E` is meromorphic at `x` with nonnegative order, then `OnePoint.some ∘ f`
converges to a finite point `↑c : OnePoint E` along `𝓝[≠] x`. -/
theorem tendsto_onePoint_of_meromorphicOrderAt_nonneg (hf : MeromorphicAt f x)
    (ho : 0 ≤ meromorphicOrderAt f x) :
    ∃ c : E, Tendsto (fun z ↦ (f z : OnePoint E)) (𝓝[≠] x) (𝓝 (c : OnePoint E)) := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf ho
  exact ⟨c, (OnePoint.continuous_coe.continuousAt (x := c)).tendsto.comp hc⟩

/-- A meromorphic function into a proper normed space tends to `OnePoint.infty` along `𝓝[≠] x` if
and only if its meromorphic order at `x` is strictly negative. -/
theorem tendsto_onePoint_infty_iff [ProperSpace E] (hf : MeromorphicAt f x) :
    Tendsto (fun z ↦ (f z : OnePoint E)) (𝓝[≠] x) (𝓝 OnePoint.infty) ↔
      meromorphicOrderAt f x < 0 := by
  refine ⟨fun h ↦ ?_, tendsto_onePoint_infty_of_meromorphicOrderAt_neg⟩
  by_contra hnot
  obtain ⟨c, hc⟩ := hf.tendsto_onePoint_of_meromorphicOrderAt_nonneg (le_of_not_gt hnot)
  exact OnePoint.coe_ne_infty c (tendsto_nhds_unique hc h)

/-- **1D Meromorphic Punctured-Limit Theorem.** If `f : 𝕜 → E` is meromorphic at `x` and `E` is a
proper normed space (for instance `E = ℂ`), then `OnePoint.some ∘ f` has a unique limit in
`OnePoint E` along `𝓝[≠] x`. -/
theorem existsUnique_tendsto_onePoint [ProperSpace E] (hf : MeromorphicAt f x) :
    ∃! w : OnePoint E, Tendsto (fun z ↦ (f z : OnePoint E)) (𝓝[≠] x) (𝓝 w) := by
  rcases lt_or_ge (meromorphicOrderAt f x) 0 with ho | ho
  · have h := tendsto_onePoint_infty_of_meromorphicOrderAt_neg ho
    exact ⟨OnePoint.infty, h, fun w hw ↦ tendsto_nhds_unique hw h⟩
  · obtain ⟨c, hc⟩ := hf.tendsto_onePoint_of_meromorphicOrderAt_nonneg ho
    exact ⟨(c : OnePoint E), hc, fun w hw ↦ tendsto_nhds_unique hw hc⟩

/-- **Osgood-space punctured-limit theorem.** If every coordinate `z ↦ f z j` (`j : ι`) of a map
`f : 𝕜 → ι → E` into a product of proper normed spaces is meromorphic at `x`, then the induced map
into the product compactification `ι → OnePoint E` has a unique limit along `𝓝[≠] x`. -/
theorem existsUnique_tendsto_osgood [ProperSpace E] {ι : Type*} {f : 𝕜 → ι → E}
    (hf : ∀ j : ι, MeromorphicAt (fun z ↦ f z j) x) :
    ∃! w : ι → OnePoint E,
      Tendsto (fun z j ↦ (f z j : OnePoint E)) (𝓝[≠] x) (𝓝 w) := by
  choose w hw _ using fun j ↦ (hf j).existsUnique_tendsto_onePoint
  have ht : Tendsto (fun z j ↦ (f z j : OnePoint E)) (𝓝[≠] x) (𝓝 w) :=
    tendsto_pi_nhds.mpr hw
  exact ⟨w, ht, fun w' hw' ↦ tendsto_nhds_unique hw' ht⟩

/-- Along all punctured sequences converging to `x`, a meromorphic function into a proper normed
space admits at most one sequential accumulation point in `OnePoint E`. -/
theorem subsingleton_seq_mapClusterPt_onePoint [ProperSpace E] (hf : MeromorphicAt f x) :
    {w : OnePoint E | ∃ t : ℕ → 𝕜, (∀ n, t n ≠ x) ∧ Tendsto t atTop (𝓝 x) ∧
      MapClusterPt w atTop (fun n ↦ (f (t n) : OnePoint E))}.Subsingleton := by
  obtain ⟨w₀, hw₀, -⟩ := hf.existsUnique_tendsto_onePoint
  have hEq : ∀ {w : OnePoint E},
      (∃ t : ℕ → 𝕜, (∀ n, t n ≠ x) ∧ Tendsto t atTop (𝓝 x) ∧
        MapClusterPt w atTop (fun n ↦ (f (t n) : OnePoint E))) → w = w₀ := by
    rintro w ⟨t, hne, ht, hcl⟩
    have ht' : Tendsto t atTop (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hne⟩
    exact eq_of_nhds_neBot (ClusterPt.mono hcl (hw₀.comp ht'))
  intro w₁ hw₁ w₂ hw₂
  exact (hEq hw₁).trans (hEq hw₂).symm

end OnePointLimits

end MeromorphicAt

/-! ### 2. One-dimensional complex submanifolds and local holomorphic parametrizations -/

namespace Complex

section CurveSubmanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A subset `C ⊆ X` of a complex charted space modelled on `I : ModelWithCorners ℂ E H` is a
**one-dimensional complex analytic submanifold** if it is a `1`-dimensional complex analytic
submanifold in the sense of `TauCeti.IsMAnalyticSubmanifold` relative to some (equivalently, every)
continuous `ℂ`-linear coordinate equivalence `e : E ≃L[ℂ] Fin n → ℂ`. -/
@[expose] def IsComplexCurveSubmanifold (I : ModelWithCorners ℂ E H) (C : Set X) : Prop :=
  ∃ (n : ℕ) (e : E ≃L[ℂ] Fin n → ℂ), TauCeti.IsMAnalyticSubmanifold I e 1 C

theorem isComplexCurveSubmanifold_def (I : ModelWithCorners ℂ E H) (C : Set X) :
    IsComplexCurveSubmanifold I C =
      (∃ (n : ℕ) (e : E ≃L[ℂ] Fin n → ℂ), TauCeti.IsMAnalyticSubmanifold I e 1 C) := rfl

/-- Coordinate-equivalence characterization of `IsComplexCurveSubmanifold`. -/
theorem isComplexCurveSubmanifold_iff_isMAnalyticSubmanifold {n : ℕ} (e : E ≃L[ℂ] Fin n → ℂ)
    {C : Set X} :
    IsComplexCurveSubmanifold I C ↔ TauCeti.IsMAnalyticSubmanifold I e 1 C :=
  ⟨fun ⟨_, _, h⟩ ↦ h.of_continuousLinearEquiv e, fun h ↦ ⟨n, e, h⟩⟩

/-- Every one-dimensional complex analytic submanifold is nonempty. -/
theorem IsComplexCurveSubmanifold.nonempty {C : Set X} (hC : IsComplexCurveSubmanifold I C) :
    C.Nonempty := by
  obtain ⟨_, _, hM⟩ := hC
  exact hM.nonempty

/-- Intersecting a `1`-dimensional complex analytic submanifold with an open subset that meets it
yields a `1`-dimensional complex analytic submanifold. -/
theorem IsComplexCurveSubmanifold.inter_isOpen [I.Boundaryless] {C U : Set X}
    (hC : IsComplexCurveSubmanifold I C) (hU : IsOpen U) (hne : (C ∩ U).Nonempty) :
    IsComplexCurveSubmanifold I (C ∩ U) := by
  obtain ⟨n, e, hM⟩ := hC
  exact ⟨n, e, hM.inter hU hne⟩

/-- Every nonempty open subset of `ℂ` is a `1`-dimensional complex analytic submanifold of `ℂ`. -/
theorem isComplexCurveSubmanifold_of_isOpen_complex {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) :
    IsComplexCurveSubmanifold 𝓘(ℂ, ℂ) U := by
  let e : ℂ ≃L[ℂ] Fin 1 → ℂ := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  rw [isComplexCurveSubmanifold_iff_isMAnalyticSubmanifold e,
    TauCeti.isMAnalyticSubmanifold_model_iff]
  exact (e.toHomeomorph.isOpenMap U hU).isAnalyticSubmanifold (hne.image e)

/-- The complex plane `Set.univ : Set ℂ` is a `1`-dimensional complex analytic submanifold of `ℂ`.
-/
theorem isComplexCurveSubmanifold_univ_complex :
    IsComplexCurveSubmanifold 𝓘(ℂ, ℂ) (Set.univ : Set ℂ) :=
  isComplexCurveSubmanifold_of_isOpen_complex isOpen_univ ⟨0, mem_univ 0⟩

/-- **Local biholomorphic parametrization of a 1D complex submanifold.**
Around every point `p₀ ∈ C` of a `1`-dimensional complex analytic submanifold `C ⊆ X` of a
boundaryless complex manifold `X`, there exist an open neighborhood `Δ ⊆ ℂ` of `t₀`, an open
neighborhood `W ⊆ X` of `p₀`, a complex-analytic parametrization `γ : ℂ → X` on `Δ`, and a
continuous chart coordinate `π : X → ℂ` on `W` that are mutually inverse between `Δ` and `W ∩ C`.
-/
theorem IsComplexCurveSubmanifold.exists_local_param [I.Boundaryless] [IsManifold I ω X]
    {C : Set X} (hC : IsComplexCurveSubmanifold I C) {p₀ : X} (hp₀ : p₀ ∈ C) :
    ∃ (t₀ : ℂ) (Δ : Set ℂ) (W : Set X) (γ : ℂ → X) (π : X → ℂ),
      IsOpen Δ ∧ t₀ ∈ Δ ∧ IsOpen W ∧ p₀ ∈ W ∧
      γ t₀ = p₀ ∧ π p₀ = t₀ ∧
      ContMDiffOn 𝓘(ℂ, ℂ) I ω γ Δ ∧ ContinuousOn π W ∧
      MapsTo γ Δ (W ∩ C) ∧ MapsTo π (W ∩ C) Δ ∧
      (∀ t ∈ Δ, π (γ t) = t) ∧ (∀ x ∈ W ∩ C, γ (π x) = x) := by
  obtain ⟨n, e, hM⟩ := hC
  set S : Set (Fin n → ℂ) := (e ∘ extChartAt I p₀) '' (C ∩ (extChartAt I p₀).source)
  have hS : TauCeti.IsAnalyticSubmanifold 1 S := hM.image_extChartAt hp₀
  have h1le : 1 ≤ n := hS.le
  set x₀ : Fin n → ℂ := e (extChartAt I p₀ p₀)
  have hx₀S : x₀ ∈ S := ⟨p₀, ⟨hp₀, mem_extChartAt_source p₀⟩, rfl⟩
  obtain ⟨ψ, hx₀ψ, hψ⟩ := hS.exists_isAnalyticChart x₀ hx₀S
  let ι₁ : ℂ →L[ℂ] Fin n → ℂ :=
    (TauCeti.firstCoords ℂ 1 n).comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ)
  let p₁ : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ⟨0, h1le⟩
  have hp₁_ι₁ : ∀ t : ℂ, p₁ (ι₁ t) = t := fun t ↦ by simp [ι₁, p₁]
  have hι₁_p₁ : ∀ y : Fin n → ℂ, (∀ i : Fin n, 1 ≤ i.val → y i = 0) → ι₁ (p₁ y) = y := by
    intro y hy
    ext i
    by_cases hi : i.val < 1
    · have hi0 : i = ⟨0, h1le⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
      subst hi0; simp [ι₁, p₁]
    · simp only [ι₁, ContinuousLinearMap.comp_apply, TauCeti.firstCoords_apply, hi, ↓reduceDIte]
      exact (hy i (not_lt.mp hi)).symm
  have hι₁_tail : ∀ (t : ℂ) (i : Fin n), 1 ≤ i.val → ι₁ t i = 0 := fun t i hi ↦ by
    simp [ι₁, hi.not_gt]
  let U₀ : Set (Fin n → ℂ) := ψ.source ∩ e.symm ⁻¹' (extChartAt I p₀).target
  have hU₀ : IsOpen U₀ :=
    ψ.open_source.inter ((isOpen_extChartAt_target p₀).preimage e.symm.continuous)
  have hx₀U₀ : x₀ ∈ U₀ := ⟨hx₀ψ, by simp [x₀]⟩
  let V₀ : Set (Fin n → ℂ) := ψ.target ∩ ψ.symm ⁻¹' U₀
  have hV₀ : IsOpen V₀ := ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target hU₀
  set t₀ : ℂ := p₁ (ψ x₀)
  have hι₁_t₀ : ι₁ t₀ = ψ x₀ := hι₁_p₁ (ψ x₀) ((hψ.mem_iff hx₀ψ).mp hx₀S)
  let Δ : Set ℂ := ι₁ ⁻¹' V₀
  have hΔ : IsOpen Δ := hV₀.preimage ι₁.continuous
  have ht₀Δ : t₀ ∈ Δ :=
    ⟨hι₁_t₀ ▸ ψ.map_source hx₀ψ, by rw [mem_preimage, hι₁_t₀, ψ.left_inv hx₀ψ]; exact hx₀U₀⟩
  let γ : ℂ → X := fun t ↦ (extChartAt I p₀).symm (e.symm (ψ.symm (ι₁ t)))
  let π : X → ℂ := fun x ↦ p₁ (ψ (e (extChartAt I p₀ x)))
  let W : Set X :=
    (extChartAt I p₀).source ∩ (e ∘ extChartAt I p₀) ⁻¹' (U₀ ∩ ψ ⁻¹' (p₁ ⁻¹' Δ))
  have hcont_ext : ContinuousOn (e ∘ extChartAt I p₀) (extChartAt I p₀).source :=
    e.continuous.comp_continuousOn (continuousOn_extChartAt p₀)
  have hU₁_open : IsOpen (U₀ ∩ ψ ⁻¹' (p₁ ⁻¹' Δ)) :=
    (ψ.continuousOn.mono inter_subset_left).isOpen_inter_preimage hU₀ (hΔ.preimage p₁.continuous)
  have hW : IsOpen W := hcont_ext.isOpen_inter_preimage (isOpen_extChartAt_source p₀) hU₁_open
  have hp₀W : p₀ ∈ W := ⟨mem_extChartAt_source p₀, hx₀U₀, ht₀Δ⟩
  have hγ_t₀ : γ t₀ = p₀ := by
    simp only [γ, hι₁_t₀, ψ.left_inv hx₀ψ, x₀, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I p₀).left_inv (mem_extChartAt_source p₀)]
  have hγ_maps : MapsTo γ Δ (W ∩ C) := by
    intro t ht
    have hψ_src : ψ.symm (ι₁ t) ∈ U₀ := ht.2
    have htar : e.symm (ψ.symm (ι₁ t)) ∈ (extChartAt I p₀).target := hψ_src.2
    have hγ_src : γ t ∈ (extChartAt I p₀).source := (extChartAt I p₀).map_target htar
    have hcoord : e (extChartAt I p₀ (γ t)) = ψ.symm (ι₁ t) := by
      dsimp only [γ]
      rw [(extChartAt I p₀).right_inv htar, ContinuousLinearEquiv.apply_symm_apply]
    have hmemS : ψ.symm (ι₁ t) ∈ S := by
      rw [hψ.mem_iff hψ_src.1, ψ.right_inv ht.1]; exact hι₁_tail t
    obtain ⟨y, ⟨hyC, hysrc⟩, hycoord⟩ := hmemS
    have hγC : γ t ∈ C := by
      have hy_eq : y = γ t :=
        (extChartAt I p₀).injOn hysrc hγ_src (e.injective (hycoord.trans hcoord.symm))
      exact hy_eq ▸ hyC
    refine ⟨⟨hγ_src, ?_, ?_⟩, hγC⟩
    · change e (extChartAt I p₀ (γ t)) ∈ U₀
      rwa [hcoord]
    · change p₁ (ψ (e (extChartAt I p₀ (γ t)))) ∈ Δ
      rw [hcoord, ψ.right_inv ht.1, hp₁_ι₁]
      exact ht
  have hπ_γ : ∀ t ∈ Δ, π (γ t) = t := fun t ht ↦ by
    simp only [π, γ, (extChartAt I p₀).right_inv ht.2.2, ContinuousLinearEquiv.apply_symm_apply,
      ψ.right_inv ht.1, hp₁_ι₁]
  have hγ_π : ∀ x ∈ W ∩ C, γ (π x) = x := by
    intro x ⟨⟨hxsrc, hxU₀, _⟩, hxC⟩
    have hxS : e (extChartAt I p₀ x) ∈ S := ⟨x, ⟨hxC, hxsrc⟩, rfl⟩
    have hι : ι₁ (π x) = ψ (e (extChartAt I p₀ x)) := hι₁_p₁ _ ((hψ.mem_iff hxU₀.1).mp hxS)
    dsimp only [γ]
    have hψ_src : e (extChartAt I p₀ x) ∈ ψ.source := hxU₀.1
    rw [hι, ψ.left_inv hψ_src, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I p₀).left_inv hxsrc]
  have hπ_cont : ContinuousOn π W :=
    p₁.continuous.comp_continuousOn
      (ψ.continuousOn.comp (hcont_ext.mono inter_subset_left) fun x hx ↦ hx.2.1.1)
  have hγ_contMDiff : ContMDiffOn 𝓘(ℂ, ℂ) I ω γ Δ := by
    have hγ_src : MapsTo γ Δ (extChartAt I p₀).source := fun t ht ↦ (hγ_maps ht).1.1
    have hrep_an : AnalyticOnNhd ℂ (fun t ↦ e.symm (ψ.symm (ι₁ t))) Δ := fun t ht ↦
      (e.symm.analyticAt _).comp ((hψ.analyticOnNhd_symm _ ht.1).comp (ι₁.analyticAt t))
    have hrep_cd : ContDiffOn ℂ ω (extChartAt I p₀ ∘ γ) Δ :=
      (hrep_an.contDiffOn hΔ.uniqueDiffOn).congr fun t ht ↦ by
        simp only [Function.comp_apply, γ]; exact (extChartAt I p₀).right_inv ht.2.2
    have hγ_cont : ContinuousOn γ Δ :=
      (continuousOn_extChartAt_symm p₀).comp hrep_an.continuousOn fun t ht ↦ ht.2.2
    refine (contMDiffOn_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) t₀)
      (IsManifold.chart_mem_maximalAtlas (I := I) p₀)
      (subset_univ Δ) (by simpa [extChartAt_source] using hγ_src)).mpr ⟨hγ_cont, ?_⟩
    simpa [extChartAt] using hrep_cd
  exact ⟨t₀, Δ, W, γ, π, hΔ, ht₀Δ, hW, hp₀W, hγ_t₀, rfl, hγ_contMDiff, hπ_cont,
    hγ_maps, fun _ hx ↦ hx.1.2.2, hπ_γ, hγ_π⟩

/-- **Relatively compact sub-curve shrinking.** Around any point `p₀ ∈ C` of a `1`-dimensional
complex analytic submanifold `C` in a Hausdorff complex manifold `X`, there exists an open
neighborhood `W' ∋ p₀` such that `W' ∩ C` is a `1`-dimensional complex analytic submanifold whose
closure in `X` is contained in `C`. -/
theorem IsComplexCurveSubmanifold.exists_subset_closure_subset [I.Boundaryless] [IsManifold I ω X]
    [T2Space X] {C : Set X} (hC : IsComplexCurveSubmanifold I C) {p₀ : X} (hp₀ : p₀ ∈ C) :
    ∃ W' : Set X, IsOpen W' ∧ p₀ ∈ W' ∧
      IsComplexCurveSubmanifold I (W' ∩ C) ∧ closure (W' ∩ C) ⊆ C := by
  obtain ⟨t₀, Δ, W, γ, π, hΔ, ht₀Δ, hW, hp₀W, _, hπ_p₀, hγ_md, hπ_cont,
    hγ_maps, _, _, hγ_π⟩ := hC.exists_local_param hp₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΔ t₀ ht₀Δ
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hcb_sub : Metric.closedBall t₀ (r / 2) ⊆ Δ :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let W' : Set X := W ∩ π ⁻¹' Metric.ball t₀ (r / 2)
  have hW' : IsOpen W' := hπ_cont.isOpen_inter_preimage hW Metric.isOpen_ball
  have hp₀W' : p₀ ∈ W' := ⟨hp₀W, by simp [hπ_p₀, hr2_pos]⟩
  have hsub : IsComplexCurveSubmanifold I (W' ∩ C) := by
    rw [inter_comm]; exact hC.inter_isOpen hW' ⟨p₀, hp₀, hp₀W'⟩
  have hK_compact : IsCompact (γ '' Metric.closedBall t₀ (r / 2)) :=
    (isCompact_closedBall t₀ (r / 2)).image_of_continuousOn (hγ_md.continuousOn.mono hcb_sub)
  have hW'C_sub : W' ∩ C ⊆ γ '' Metric.closedBall t₀ (r / 2) :=
    fun x ⟨⟨hxW, hxball⟩, hxC⟩ ↦ ⟨π x, Metric.ball_subset_closedBall hxball, hγ_π x ⟨hxW, hxC⟩⟩
  have hK_sub_C : γ '' Metric.closedBall t₀ (r / 2) ⊆ C :=
    fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (hγ_maps (hcb_sub ht)).2
  exact ⟨W', hW', hp₀W', hsub, (closure_minimal hW'C_sub hK_compact.isClosed).trans hK_sub_C⟩

end CurveSubmanifold

/-! ### 3. Sequential accumulation points and Stoll's weakly meromorphic maps -/

section WeaklyMeromorphic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The set of sequential accumulation points of `ϕ : X → Y` along `C \ A` at `p₀`: those
`q₀ : Y` that are cluster points (`MapClusterPt`) of `(ϕ (p n))` for some sequence `(p n)` in
`C \ A` converging to `p₀`. -/
@[expose] def curveAccumPoints (ϕ : X → Y) (C A : Set X) (p₀ : X) : Set Y :=
  {q₀ : Y | ∃ p : ℕ → X, (∀ n, p n ∈ C \ A) ∧
    Tendsto p atTop (𝓝 p₀) ∧ MapClusterPt q₀ atTop (ϕ ∘ p)}

theorem curveAccumPoints_def (ϕ : X → Y) (C A : Set X) (p₀ : X) :
    curveAccumPoints ϕ C A p₀ =
      {q₀ : Y | ∃ p : ℕ → X, (∀ n, p n ∈ C \ A) ∧
        Tendsto p atTop (𝓝 p₀) ∧ MapClusterPt q₀ atTop (ϕ ∘ p)} := rfl

@[simp, grind =]
theorem mem_curveAccumPoints_iff {ϕ : X → Y} {C A : Set X} {p₀ : X} {q₀ : Y} :
    q₀ ∈ curveAccumPoints ϕ C A p₀ ↔
      ∃ p : ℕ → X, (∀ n, p n ∈ C \ A) ∧
        Tendsto p atTop (𝓝 p₀) ∧ MapClusterPt q₀ atTop (ϕ ∘ p) := Iff.rfl

/-- `curveAccumPoints ϕ C A p₀` depends only on the values of `ϕ` on `C \ A`. -/
theorem curveAccumPoints_congr {ϕ₁ ϕ₂ : X → Y} {C A : Set X} {p₀ : X}
    (h : EqOn ϕ₁ ϕ₂ (C \ A)) :
    curveAccumPoints ϕ₁ C A p₀ = curveAccumPoints ϕ₂ C A p₀ := by
  ext q₀
  simp only [mem_curveAccumPoints_iff]
  constructor <;> rintro ⟨p, hp, hlim, hcl⟩ <;> refine ⟨p, hp, hlim, ?_⟩
  · have hfun : ϕ₁ ∘ p = ϕ₂ ∘ p := funext fun n ↦ h (hp n)
    rwa [← hfun]
  · have hfun : ϕ₁ ∘ p = ϕ₂ ∘ p := funext fun n ↦ h (hp n)
    rwa [hfun]

/-- Shrinking `C` to `W ∩ C` for an open neighborhood `W` of `p₀` does not change
`curveAccumPoints ϕ C A p₀`. -/
theorem curveAccumPoints_inter_open (ϕ : X → Y) {C W A : Set X} {p₀ : X}
    (hW : IsOpen W) (hp₀ : p₀ ∈ W) :
    curveAccumPoints ϕ (W ∩ C) A p₀ = curveAccumPoints ϕ C A p₀ := by
  ext q₀
  simp only [mem_curveAccumPoints_iff]
  constructor
  · rintro ⟨p, hp, hlim, hcl⟩
    exact ⟨p, fun n ↦ ⟨(hp n).1.2, (hp n).2⟩, hlim, hcl⟩
  · rintro ⟨p, hp, hlim, hcl⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (hW.mem_nhds hp₀))
    refine ⟨fun n ↦ p (n + N), fun n ↦ ⟨⟨hN (n + N) (Nat.le_add_left N n), (hp _).1⟩, (hp _).2⟩,
      hlim.comp (tendsto_add_atTop_nat N), ?_⟩
    rw [MapClusterPt] at hcl ⊢
    have hmap : map (ϕ ∘ fun n ↦ p (n + N)) atTop = map (ϕ ∘ p) atTop := by
      change map ((ϕ ∘ p) ∘ (· + N)) atTop = map (ϕ ∘ p) atTop
      rw [← Filter.map_map, Filter.map_add_atTop_eq_nat]
    rwa [hmap]

/-- Every sequential accumulation point along `C \ A` at `p₀` is a filter cluster point along
`𝓝[C \ A] p₀`. -/
theorem curveAccumPoints_subset_mapClusterPt (ϕ : X → Y) (C A : Set X) (p₀ : X) :
    curveAccumPoints ϕ C A p₀ ⊆ {q₀ : Y | MapClusterPt q₀ (𝓝[C \ A] p₀) ϕ} := by
  rintro q₀ ⟨p, hp, hlim, hcl⟩
  have hp' : Tendsto p atTop (𝓝[C \ A] p₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hp⟩
  exact ClusterPt.mono hcl (by simpa [Filter.map_map] using Filter.map_mono hp')

/-- In a first-countable target space, sequential accumulation points along `C \ A` are precisely
sequential limits along sequences in `C \ A` converging to `p₀`. -/
theorem mem_curveAccumPoints_iff_exists_tendsto [FirstCountableTopology Y]
    {ϕ : X → Y} {C A : Set X} {p₀ : X} {q₀ : Y} :
    q₀ ∈ curveAccumPoints ϕ C A p₀ ↔
      ∃ p : ℕ → X, (∀ n, p n ∈ C \ A) ∧
        Tendsto p atTop (𝓝 p₀) ∧ Tendsto (ϕ ∘ p) atTop (𝓝 q₀) := by
  constructor
  · rintro ⟨p, hp, hlim, hcl⟩
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcl.tendsto_subseq
    exact ⟨p ∘ φ, fun n ↦ hp (φ n), hlim.comp hφ_mono.tendsto_atTop, hφ_lim⟩
  · rintro ⟨p, hp, hlim, hq⟩
    exact ⟨p, hp, hlim, hq.mapClusterPt⟩

/-- On first-countable spaces, `curveAccumPoints ϕ C A p₀` coincides with the filter cluster-point
set `{q₀ | MapClusterPt q₀ (𝓝[C \ A] p₀) ϕ}`. -/
theorem curveAccumPoints_eq_setOf_mapClusterPt [FirstCountableTopology X]
    [FirstCountableTopology Y] (ϕ : X → Y) (C A : Set X) (p₀ : X) :
    curveAccumPoints ϕ C A p₀ = {q₀ : Y | MapClusterPt q₀ (𝓝[C \ A] p₀) ϕ} := by
  refine Subset.antisymm (curveAccumPoints_subset_mapClusterPt ϕ C A p₀) ?_
  intro q₀ hcl
  obtain ⟨p, hp_val, hp_lim⟩ := hcl.exists_seq_tendsto
  obtain ⟨hp_nhds, hp_ev⟩ := tendsto_nhdsWithin_iff.mp hp_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp_ev
  exact ⟨fun n ↦ p (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
    hp_nhds.comp (tendsto_add_atTop_nat N),
    (hp_val.comp (tendsto_add_atTop_nat N)).mapClusterPt⟩

/-- If `ϕ` tends to a limit `q` along `𝓝[C \ A] p₀` in a Hausdorff space `Y`, then
`curveAccumPoints ϕ C A p₀ ⊆ {q}`. -/
theorem curveAccumPoints_subset_singleton_of_tendsto [T2Space Y]
    {ϕ : X → Y} {C A : Set X} {p₀ : X} {q : Y}
    (ht : Tendsto ϕ (𝓝[C \ A] p₀) (𝓝 q)) :
    curveAccumPoints ϕ C A p₀ ⊆ {q} := fun _ hq₀ ↦
  mem_singleton_iff.mpr (eq_of_nhds_neBot (ClusterPt.mono
    (curveAccumPoints_subset_mapClusterPt ϕ C A p₀ hq₀) ht))

/-- Continuous post-composition maps sequential accumulation points into sequential accumulation
points. -/
theorem image_curveAccumPoints_subset {ϕ : X → Y} {g : Y → Z} (hg : Continuous g)
    (C A : Set X) (p₀ : X) :
    g '' curveAccumPoints ϕ C A p₀ ⊆ curveAccumPoints (g ∘ ϕ) C A p₀ := by
  rintro _ ⟨q₀, ⟨p, hp, hlim, hcl⟩, rfl⟩
  exact ⟨p, hp, hlim, hcl.map hg.continuousAt tendsto_id⟩

/-- If `g : Y → Z` is continuous and injective and `curveAccumPoints (g ∘ ϕ) C A p₀` is a
subsingleton, then `curveAccumPoints ϕ C A p₀` is a subsingleton. -/
theorem curveAccumPoints_subsingleton_of_comp {ϕ : X → Y} {g : Y → Z}
    (hg : Continuous g) (hinj : Function.Injective g) {C A : Set X} {p₀ : X}
    (hsub : (curveAccumPoints (g ∘ ϕ) C A p₀).Subsingleton) :
    (curveAccumPoints ϕ C A p₀).Subsingleton := fun q₁ hq₁ q₂ hq₂ ↦
  hinj (hsub (image_curveAccumPoints_subset hg C A p₀ ⟨q₁, hq₁, rfl⟩)
    (image_curveAccumPoints_subset hg C A p₀ ⟨q₂, hq₂, rfl⟩))

/-- Every point `(p₀, q₀)` with `q₀ ∈ curveAccumPoints ϕ C A p₀` lies in the closure of the graph
of `ϕ` over `C \ A`. -/
theorem pair_mem_closure_graph_of_mem_curveAccumPoints {ϕ : X → Y} {C A : Set X}
    {p₀ : X} {q₀ : Y} (hq₀ : q₀ ∈ curveAccumPoints ϕ C A p₀) :
    (p₀, q₀) ∈ closure ((fun x ↦ (x, ϕ x)) '' (C \ A)) := by
  rcases hq₀ with ⟨p, hp, hlim, hcl⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp (nhds_prod_eq (x := p₀) (y := q₀) ▸ hU)
  have h1 : ∀ᶠ n in atTop, p n ∈ s := hlim.eventually hs
  have h2 : ∃ᶠ n in atTop, ϕ (p n) ∈ t := by
    rw [MapClusterPt, ClusterPt] at hcl
    rw [Filter.frequently_iff]
    intro B hB
    have hmem : t ∩ (ϕ ∘ p) '' B ∈ 𝓝 q₀ ⊓ map (ϕ ∘ p) atTop :=
      Filter.inter_mem (Filter.mem_inf_of_left ht)
        (Filter.mem_inf_of_right (Filter.image_mem_map hB))
    obtain ⟨_, hyt, n, hnB, rfl⟩ := hcl.nonempty_of_mem hmem
    exact ⟨n, hnB, hyt⟩
  obtain ⟨n, hnt, hns⟩ := (h2.and_eventually h1).exists
  exact ⟨(p n, ϕ (p n)), hst ⟨hns, hnt⟩, ⟨p n, hp n, rfl⟩⟩

section StollDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  [ChartedSpace H X]

/-- **Stoll's Weakly Meromorphic Map.** A map `ϕ : X → Y` is *weakly meromorphic* across a subset
`A ⊆ X` (relative to the complex manifold model `I`) if for every point `p₀ ∈ A` and every
one-dimensional complex analytic submanifold `C ⊆ X` satisfying `C ∩ A = {p₀}` and
`closure C ∩ A = {p₀}`, there is at most one point `q₀ ∈ Y` that is a sequential accumulation
point of `(ϕ (p n))` for a sequence `(p n) ⊆ C \ A` converging to `p₀`. -/
@[expose] def IsWeaklyMeromorphicOn (I : ModelWithCorners ℂ E H) (A : Set X) (ϕ : X → Y) : Prop :=
  ∀ p₀ ∈ A, ∀ C : Set X,
    IsComplexCurveSubmanifold I C →
    C ∩ A = {p₀} → closure C ∩ A = {p₀} →
    (curveAccumPoints ϕ C A p₀).Subsingleton

theorem isWeaklyMeromorphicOn_def (I : ModelWithCorners ℂ E H) (A : Set X) (ϕ : X → Y) :
    IsWeaklyMeromorphicOn I A ϕ =
      (∀ p₀ ∈ A, ∀ C : Set X,
        IsComplexCurveSubmanifold I C →
        C ∩ A = {p₀} → closure C ∩ A = {p₀} →
        (curveAccumPoints ϕ C A p₀).Subsingleton) := rfl

@[simp, grind =]
theorem isWeaklyMeromorphicOn_iff (I : ModelWithCorners ℂ E H) (A : Set X) (ϕ : X → Y) :
    IsWeaklyMeromorphicOn I A ϕ ↔
      ∀ p₀ ∈ A, ∀ C : Set X,
        IsComplexCurveSubmanifold I C →
        C ∩ A = {p₀} → closure C ∩ A = {p₀} →
        (curveAccumPoints ϕ C A p₀).Subsingleton := Iff.rfl

/-- Weak meromorphicity across `A` depends only on the values of `ϕ` on `Aᶜ`. -/
theorem IsWeaklyMeromorphicOn.congr {A : Set X} {ϕ₁ ϕ₂ : X → Y}
    (h : IsWeaklyMeromorphicOn I A ϕ₁) (heq : EqOn ϕ₁ ϕ₂ Aᶜ) :
    IsWeaklyMeromorphicOn I A ϕ₂ := by
  intro p₀ hp₀ C hC hCA hclA
  rw [← curveAccumPoints_congr (heq.mono (sdiff_subset_compl C A))]
  exact h p₀ hp₀ C hC hCA hclA

/-- On a boundaryless Hausdorff complex manifold, Stoll's closure condition `closure C ∩ A = {p₀}`
is equivalent to testing all `1`-dimensional complex analytic submanifolds `C` with `C ∩ A = {p₀}`.
-/
theorem isWeaklyMeromorphicOn_iff_without_closure [I.Boundaryless] [IsManifold I ω X] [T2Space X]
    {A : Set X} {ϕ : X → Y} :
    IsWeaklyMeromorphicOn I A ϕ ↔
      ∀ p₀ ∈ A, ∀ C : Set X,
        IsComplexCurveSubmanifold I C →
        C ∩ A = {p₀} →
        (curveAccumPoints ϕ C A p₀).Subsingleton := by
  constructor
  · intro h p₀ hp₀ C hC hCA
    have hp₀C : p₀ ∈ C := (hCA ▸ mem_singleton p₀).1
    obtain ⟨W', hW', hp₀W', hW'C, hcl_sub⟩ := hC.exists_subset_closure_subset hp₀C
    have hW'CA : (W' ∩ C) ∩ A = {p₀} := by
      ext x
      exact ⟨fun hx ↦ hCA ▸ ⟨hx.1.2, hx.2⟩, fun hx ↦ hx ▸ ⟨⟨hp₀W', hp₀C⟩, hp₀⟩⟩
    have hclW'A : closure (W' ∩ C) ∩ A = {p₀} :=
      Subset.antisymm (fun _ hx ↦ hCA ▸ ⟨hcl_sub hx.1, hx.2⟩)
        (fun _ hx ↦ hx ▸ ⟨subset_closure ⟨hp₀W', hp₀C⟩, hp₀⟩)
    rw [← curveAccumPoints_inter_open ϕ hW' hp₀W']
    exact h p₀ hp₀ (W' ∩ C) hW'C hW'CA hclW'A
  · intro h p₀ hp₀ C hC hCA _
    exact h p₀ hp₀ C hC hCA

/-- **Stoll's Range Restriction Theorem (general form).** If `g : Y → Z` is continuous and
injective and `g ∘ ϕ` is weakly meromorphic across `A`, then `ϕ` is weakly meromorphic across `A`.
-/
theorem IsWeaklyMeromorphicOn.of_comp_continuous_injective {A : Set X} {ϕ : X → Y} {g : Y → Z}
    (h : IsWeaklyMeromorphicOn I A (g ∘ ϕ)) (hg : Continuous g) (hinj : Function.Injective g) :
    IsWeaklyMeromorphicOn I A ϕ :=
  fun p₀ hp₀ C hC hCA hclA ↦
    curveAccumPoints_subsingleton_of_comp hg hinj (h p₀ hp₀ C hC hCA hclA)

/-- **Stoll's Range Restriction Theorem (topological embedding form).** -/
theorem IsWeaklyMeromorphicOn.of_isEmbedding {A : Set X} {ϕ : X → Y} {g : Y → Z}
    (h : IsWeaklyMeromorphicOn I A (g ∘ ϕ)) (hg : Topology.IsEmbedding g) :
    IsWeaklyMeromorphicOn I A ϕ :=
  h.of_comp_continuous_injective hg.continuous hg.injective

/-- **Stoll's Range Restriction Theorem (subspace corestriction).** -/
theorem IsWeaklyMeromorphicOn.codRestrict {A : Set X} {ϕ : X → Y} {S : Set Y}
    (h : IsWeaklyMeromorphicOn I A ϕ) (hmem : ∀ x, ϕ x ∈ S) :
    IsWeaklyMeromorphicOn I A (S.codRestrict ϕ hmem) :=
  (show IsWeaklyMeromorphicOn I A (Subtype.val ∘ S.codRestrict ϕ hmem) from h).of_isEmbedding
    Topology.IsEmbedding.subtypeVal

/-- **Stoll's Range Restriction Theorem (partial agreement on `Aᶜ`).** -/
theorem IsWeaklyMeromorphicOn.of_eqOn_subtypeVal {A : Set X} {ϕ : X → Y} {S : Set Y} {ψ : X → S}
    (h : IsWeaklyMeromorphicOn I A ϕ) (heq : ∀ x ∉ A, (ψ x : Y) = ϕ x) :
    IsWeaklyMeromorphicOn I A ψ :=
  (h.congr (fun x hx ↦ (heq x hx).symm)).of_isEmbedding Topology.IsEmbedding.subtypeVal

/-- A map into a Hausdorff space that is continuous at every point of `A` is weakly meromorphic
across `A`. -/
theorem isWeaklyMeromorphicOn_of_continuousAt [T2Space Y] {A : Set X} {ϕ : X → Y}
    (hcont : ∀ p₀ ∈ A, ContinuousAt ϕ p₀) :
    IsWeaklyMeromorphicOn I A ϕ := fun p₀ hp₀ _ _ _ _ ↦
  subsingleton_singleton.anti
    (curveAccumPoints_subset_singleton_of_tendsto (hcont p₀ hp₀).continuousWithinAt.tendsto)

/-- **Curve-graph criterion (Remmert meromorphic maps are weakly meromorphic).** If for every
`p₀ ∈ A` and every `1`-dimensional complex analytic submanifold `C ⊆ X` with
`C ∩ A = closure C ∩ A = {p₀}`, the fiber over `p₀` of the closure of the graph of `ϕ` over
`C \ A` has at most one point, then `ϕ` is weakly meromorphic across `A`. -/
theorem isWeaklyMeromorphicOn_of_subsingleton_graph_fiber {A : Set X} {ϕ : X → Y}
    (h : ∀ p₀ ∈ A, ∀ C : Set X,
      IsComplexCurveSubmanifold I C →
      C ∩ A = {p₀} → closure C ∩ A = {p₀} →
      {q : Y | (p₀, q) ∈ closure ((fun x ↦ (x, ϕ x)) '' (C \ A))}.Subsingleton) :
    IsWeaklyMeromorphicOn I A ϕ := fun p₀ hp₀ C hC hCA hclA _ hq₁ _ hq₂ ↦
  h p₀ hp₀ C hC hCA hclA
    (pair_mem_closure_graph_of_mem_curveAccumPoints hq₁)
    (pair_mem_closure_graph_of_mem_curveAccumPoints hq₂)

/-- **Local holomorphic curve limit criterion.** If along every local holomorphic parametrization
`γ : ℂ → X` of a `1`-dimensional curve meeting `A` only at `γ t₀ = p₀ ∈ A`, the pullback `ϕ ∘ γ`
admits a limit in a Hausdorff space `Y` along `𝓝[≠] t₀`, then `ϕ` is weakly meromorphic across `A`.
-/
theorem isWeaklyMeromorphicOn_of_param_tendsto [I.Boundaryless] [IsManifold I ω X] [T2Space Y]
    {A : Set X} {ϕ : X → Y}
    (hlim : ∀ p₀ ∈ A, ∀ (t₀ : ℂ) (Δ : Set ℂ) (γ : ℂ → X),
      IsOpen Δ → t₀ ∈ Δ → ContMDiffOn 𝓘(ℂ, ℂ) I ω γ Δ →
      γ t₀ = p₀ → (∀ t ∈ Δ, γ t ∈ A ↔ t = t₀) →
      ∃ q : Y, Tendsto (ϕ ∘ γ) (𝓝[≠] t₀) (𝓝 q)) :
    IsWeaklyMeromorphicOn I A ϕ := by
  intro p₀ hp₀ C hC hCA _
  have hp₀C : p₀ ∈ C := (hCA ▸ mem_singleton p₀).1
  obtain ⟨t₀, Δ, W, γ, π, hΔ, ht₀Δ, hW, hp₀W, hγ_t₀, hπ_p₀, hγ_md, hπ_cont,
    hγ_maps, _, hπ_γ, hγ_π⟩ := hC.exists_local_param hp₀C
  have hγA : ∀ t ∈ Δ, γ t ∈ A ↔ t = t₀ := fun t ht ↦
    ⟨fun htA ↦ by
      have ht_mem : γ t ∈ ({p₀} : Set X) := hCA ▸ ⟨(hγ_maps ht).2, htA⟩
      have ht_eq : γ t = p₀ := mem_singleton_iff.mp ht_mem
      rw [← hπ_γ t ht, ht_eq, hπ_p₀],
    fun hEq ↦ hEq ▸ hγ_t₀.symm ▸ hp₀⟩
  obtain ⟨q, hq⟩ := hlim p₀ hp₀ t₀ Δ γ hΔ ht₀Δ hγ_md hγ_t₀ hγA
  have hπ_tendsto : Tendsto π (𝓝[C \ A] p₀) (𝓝[≠] t₀) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨hπ_p₀ ▸ (hπ_cont.continuousAt (hW.mem_nhds hp₀W)).continuousWithinAt.tendsto, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hp₀W), self_mem_nhdsWithin] with x hxW hxCA
    intro hπx
    have hxp₀ : x = p₀ := by rw [← hγ_π x ⟨hxW, hxCA.1⟩, hπx, hγ_t₀]
    exact hxCA.2 (hxp₀ ▸ hp₀)
  have hϕ_tendsto : Tendsto ϕ (𝓝[C \ A] p₀) (𝓝 q) := by
    refine (hq.comp hπ_tendsto).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hp₀W), self_mem_nhdsWithin] with x hxW hxCA
    simp only [Function.comp_apply, hγ_π x ⟨hxW, hxCA.1⟩]
  exact subsingleton_singleton.anti (curveAccumPoints_subset_singleton_of_tendsto hϕ_tendsto)

/-- **1D Meromorphic functions are weakly meromorphic into `OnePoint ℂ`.**
If `ϕ : X → ℂ` pulls back along every local holomorphic curve `γ : Δ → X` meeting `A` only at
`γ t₀ = p₀ ∈ A` to a function meromorphic at `t₀`, then `OnePoint.some ∘ ϕ : X → OnePoint ℂ` is
weakly meromorphic across `A`. -/
theorem isWeaklyMeromorphicOn_onePoint_of_meromorphicAt_comp [I.Boundaryless] [IsManifold I ω X]
    {A : Set X} {ϕ : X → ℂ}
    (hmero : ∀ p₀ ∈ A, ∀ (t₀ : ℂ) (Δ : Set ℂ) (γ : ℂ → X),
      IsOpen Δ → t₀ ∈ Δ → ContMDiffOn 𝓘(ℂ, ℂ) I ω γ Δ →
      γ t₀ = p₀ → (∀ t ∈ Δ, γ t ∈ A ↔ t = t₀) →
      MeromorphicAt (ϕ ∘ γ) t₀) :
    IsWeaklyMeromorphicOn I A (fun x ↦ (ϕ x : OnePoint ℂ)) :=
  isWeaklyMeromorphicOn_of_param_tendsto fun p₀ hp₀ t₀ Δ γ hΔ ht₀ hγ hγ0 hγA ↦
    let ⟨w, hw, _⟩ := (hmero p₀ hp₀ t₀ Δ γ hΔ ht₀ hγ hγ0 hγA).existsUnique_tendsto_onePoint
    ⟨w, hw⟩

/-- **Osgood-space criterion for weakly meromorphic maps.**
If every coordinate `x ↦ ϕ x j` (`j : ι`) of `ϕ : X → ι → ℂ` pulls back along every local
holomorphic curve `γ : Δ → X` meeting `A` only at `γ t₀ = p₀ ∈ A` to a function meromorphic at
`t₀`, then the induced map into Osgood space `ι → OnePoint ℂ` is weakly meromorphic across `A`. -/
theorem isWeaklyMeromorphicOn_osgood_of_meromorphicAt_comp [I.Boundaryless] [IsManifold I ω X]
    {ι : Type*} {A : Set X} {ϕ : X → ι → ℂ}
    (hmero : ∀ j : ι, ∀ p₀ ∈ A, ∀ (t₀ : ℂ) (Δ : Set ℂ) (γ : ℂ → X),
      IsOpen Δ → t₀ ∈ Δ → ContMDiffOn 𝓘(ℂ, ℂ) I ω γ Δ →
      γ t₀ = p₀ → (∀ t ∈ Δ, γ t ∈ A ↔ t = t₀) →
      MeromorphicAt (fun t ↦ ϕ (γ t) j) t₀) :
    IsWeaklyMeromorphicOn I A (fun x j ↦ (ϕ x j : OnePoint ℂ)) :=
  isWeaklyMeromorphicOn_of_param_tendsto fun p₀ hp₀ t₀ Δ γ hΔ ht₀ hγ hγ0 hγA ↦
    let ⟨w, hw, _⟩ :=
      MeromorphicAt.existsUnique_tendsto_osgood
        (fun j ↦ hmero j p₀ hp₀ t₀ Δ γ hΔ ht₀ hγ hγ0 hγA)
    ⟨w, hw⟩

/-- **Greb--Miebach coordinate criterion for weakly meromorphic maps into subspaces of `ℂ^ι`.**
Let `S ⊆ (ι → ℂ)` be any subspace (for example, an analytic subset of a Zariski-open subset of
`ℂ^N`), and let `ψ : X → S` agree on `Aᶜ` with a map `ϕ : X → (ι → ℂ)` whose coordinate functions
pull back to meromorphic germs along every local holomorphic curve through `A`. Then `ψ` is Stoll
weakly meromorphic across `A`. -/
theorem isWeaklyMeromorphicOn_of_meromorphic_coords [I.Boundaryless] [IsManifold I ω X]
    {ι : Type*} {A : Set X} {S : Set (ι → ℂ)} {ϕ : X → ι → ℂ} {ψ : X → S}
    (heq : ∀ x ∉ A, (ψ x : ι → ℂ) = ϕ x)
    (hmero : ∀ j : ι, ∀ p₀ ∈ A, ∀ (t₀ : ℂ) (Δ : Set ℂ) (γ : ℂ → X),
      IsOpen Δ → t₀ ∈ Δ → ContMDiffOn 𝓘(ℂ, ℂ) I ω γ Δ →
      γ t₀ = p₀ → (∀ t ∈ Δ, γ t ∈ A ↔ t = t₀) →
      MeromorphicAt (fun t ↦ ϕ (γ t) j) t₀) :
    IsWeaklyMeromorphicOn I A ψ := by
  have hosgood := isWeaklyMeromorphicOn_osgood_of_meromorphicAt_comp hmero
  let embed : (ι → ℂ) → (ι → OnePoint ℂ) := fun v j ↦ (v j : OnePoint ℂ)
  have hembed_cont : Continuous embed :=
    continuous_pi fun j ↦ OnePoint.continuous_coe.comp (continuous_apply j)
  have hembed_inj : Function.Injective embed := fun _ _ huv ↦
    funext fun j ↦ OnePoint.coe_injective (congrFun huv j)
  exact (hosgood.of_comp_continuous_injective hembed_cont hembed_inj).of_eqOn_subtypeVal heq

/-- On `X = ℂ`, any function `ϕ : ℂ → ℂ` meromorphic at every point of `A ⊆ ℂ` induces a weakly
meromorphic map `OnePoint.some ∘ ϕ : ℂ → OnePoint ℂ` across `A`. -/
theorem isWeaklyMeromorphicOn_onePoint_of_meromorphicAt_complex {A : Set ℂ} {ϕ : ℂ → ℂ}
    (hmero : ∀ p₀ ∈ A, MeromorphicAt ϕ p₀) :
    IsWeaklyMeromorphicOn 𝓘(ℂ, ℂ) A (fun z ↦ (ϕ z : OnePoint ℂ)) := by
  refine isWeaklyMeromorphicOn_onePoint_of_meromorphicAt_comp
    fun p₀ hp₀ t₀ Δ γ hΔ ht₀ hγ hγ0 hγA ↦ ?_
  have hγ_an : AnalyticAt ℂ γ t₀ :=
    ((contMDiffOn_iff_contDiffOn.mp hγ).differentiableOn (by simp)).analyticAt (hΔ.mem_nhds ht₀)
  have hne : ∀ᶠ t in 𝓝[≠] t₀, γ t ≠ p₀ := by
    filter_upwards [nhdsWithin_le_nhds (hΔ.mem_nhds ht₀), self_mem_nhdsWithin] with t htΔ htne
    exact fun hEq ↦ htne ((hγA t htΔ).mp (hEq ▸ hp₀))
  obtain ⟨m, hm⟩ : MeromorphicAt ϕ (γ t₀) := hγ0 ▸ hmero p₀ hp₀
  have hcomp_an : AnalyticAt ℂ (fun t ↦ (γ t - γ t₀) ^ m * ϕ (γ t)) t₀ := by
    change AnalyticAt ℂ ((fun z ↦ (z - γ t₀) ^ m • ϕ z) ∘ γ) t₀
    exact hm.comp hγ_an
  have hpow_mero : MeromorphicAt (fun t ↦ (γ t - γ t₀) ^ m) t₀ :=
    ((hγ_an.sub analyticAt_const).pow m).meromorphicAt
  refine (hcomp_an.meromorphicAt.div hpow_mero).congr ?_
  filter_upwards [hne] with t ht
  exact mul_div_cancel_left₀ (ϕ (γ t)) (pow_ne_zero m (sub_ne_zero.mpr (hγ0.symm ▸ ht)))

/-- On `X = ℂ`, any function `ϕ : ℂ → ℂ` meromorphic at every point of `A ⊆ ℂ` is weakly
meromorphic across `A` as a map `ℂ → ℂ`. -/
theorem isWeaklyMeromorphicOn_of_meromorphicAt_complex {A : Set ℂ} {ϕ : ℂ → ℂ}
    (hmero : ∀ p₀ ∈ A, MeromorphicAt ϕ p₀) :
    IsWeaklyMeromorphicOn 𝓘(ℂ, ℂ) A ϕ :=
  (isWeaklyMeromorphicOn_onePoint_of_meromorphicAt_complex hmero).of_isEmbedding
    OnePoint.isOpenEmbedding_coe.isEmbedding

end StollDefinition

end WeaklyMeromorphic

/-! ### 4. Meromorphic graphs and group equivariance -/

section MeromorphicGraphs

/-- A **meromorphic graph** on a topological space `X` consists of a closed nowhere-dense pole
locus `poleSet ⊆ X` together with a continuous `ℂ`-valued function `toFun` on its dense open
complement `poleSetᶜ`. Its closed graph in `X × OnePoint ℂ` models the graph $\Gamma_f \subset
X \times \mathbb{P}^1(\mathbb{C})$ of a meromorphic function. -/
structure MeromorphicGraph (X : Type*) [TopologicalSpace X] where
  /-- The closed nowhere-dense pole/indeterminacy locus $P_f \subseteq X$. -/
  poleSet : Set X
  /-- The pole locus is closed in $X$. -/
  isClosed_poleSet : IsClosed poleSet
  /-- The pole locus is nowhere dense in $X$. -/
  isNowhereDense_poleSet : IsNowhereDense poleSet
  /-- The finite-valued function on $X \setminus P_f$. -/
  toFun : X → ℂ
  /-- Continuity of `toFun` on the open domain $X \setminus P_f$. -/
  continuousOn_toFun : ContinuousOn toFun poleSetᶜ

namespace MeromorphicGraph

variable {X : Type*} [TopologicalSpace X]

/-- The preimage of a closed nowhere-dense set under a continuous open map is nowhere dense. -/
theorem isNowhereDense_preimage_of_isOpenMap {Y : Type*} [TopologicalSpace Y]
    {p : X → Y} (hp_cont : Continuous p) (hp_open : IsOpenMap p)
    {s : Set Y} (hs_cl : IsClosed s) (hs_nwd : IsNowhereDense s) :
    IsNowhereDense (p ⁻¹' s) := by
  rw [IsNowhereDense, (hs_cl.preimage hp_cont).closure_eq]
  refine Set.eq_empty_of_subset_empty fun x hx ↦ ?_
  have hsub : p '' interior (p ⁻¹' s) ⊆ s :=
    fun _ ⟨_, hy, h⟩ ↦ h ▸ interior_subset (s := p ⁻¹' s) hy
  have hpx : p x ∈ interior s := interior_maximal hsub (hp_open _ isOpen_interior) ⟨x, hx, rfl⟩
  have hemp : interior s = ∅ := by simpa [IsNowhereDense, hs_cl.closure_eq] using hs_nwd
  exact Set.notMem_empty (p x) (hemp ▸ hpx)

/-- The open domain of definition $\mathrm{dom}(f) = X \setminus P_f$ of a meromorphic graph. -/
@[expose] def dom (f : MeromorphicGraph X) : Set X := f.poleSetᶜ

theorem dom_def (f : MeromorphicGraph X) : f.dom = f.poleSetᶜ := rfl

@[simp, grind =]
theorem mem_dom_iff (f : MeromorphicGraph X) {x : X} : x ∈ f.dom ↔ x ∉ f.poleSet := Iff.rfl

/-- The domain of definition `f.dom` is open in `X`. -/
theorem isOpen_dom (f : MeromorphicGraph X) : IsOpen f.dom :=
  f.isClosed_poleSet.isOpen_compl

/-- The domain of definition `f.dom` is dense in `X`. -/
theorem dense_dom (f : MeromorphicGraph X) : Dense f.dom := by
  rw [dense_iff_closure_eq, closure_eq_compl_interior_compl, dom_def, compl_compl,
    ← f.isClosed_poleSet.closure_eq, f.isNowhereDense_poleSet, compl_empty]

/-- The closed graph $\Gamma_f = \overline{\{(x, \uparrow f(x)) \mid x \in \mathrm{dom}(f)\}}$
inside $X \times \mathrm{OnePoint}\,\mathbb{C}$. -/
@[expose] noncomputable def graph (f : MeromorphicGraph X) : Set (X × OnePoint ℂ) :=
  closure ((fun x ↦ (x, (f.toFun x : OnePoint ℂ))) '' f.dom)

theorem graph_def (f : MeromorphicGraph X) :
    f.graph = closure ((fun x ↦ (x, (f.toFun x : OnePoint ℂ))) '' f.dom) := rfl

/-- The graph `f.graph` is closed in `X × OnePoint ℂ`. -/
theorem isClosed_graph (f : MeromorphicGraph X) : IsClosed f.graph := isClosed_closure

/-- Every point `x ∈ f.dom` satisfies `(x, ↑(f.toFun x)) ∈ f.graph`. -/
theorem pair_mem_graph_of_mem_dom (f : MeromorphicGraph X) {x : X} (hx : x ∈ f.dom) :
    (x, (f.toFun x : OnePoint ℂ)) ∈ f.graph :=
  subset_closure ⟨x, hx, rfl⟩

/-- **Exact fiber over the domain of definition.** For every `x ∈ f.dom` and `w : OnePoint ℂ`,
`(x, w) ∈ f.graph` if and only if `w = ↑(f.toFun x)`. -/
theorem mem_graph_iff_of_mem_dom (f : MeromorphicGraph X) {x : X} (hx : x ∈ f.dom)
    {w : OnePoint ℂ} :
    (x, w) ∈ f.graph ↔ w = (f.toFun x : OnePoint ℂ) := by
  refine ⟨fun hmem ↦ ?_, fun hEq ↦ hEq ▸ f.pair_mem_graph_of_mem_dom hx⟩
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hwV₁, hfV₂, hdisj⟩ := t2_separation hne
  have hcont : ContinuousAt (fun y ↦ (f.toFun y : OnePoint ℂ)) x :=
    (OnePoint.continuous_coe.comp_continuousOn f.continuousOn_toFun).continuousAt
      (f.isOpen_dom.mem_nhds hx)
  obtain ⟨U, hU_sub, hU_open, hxU⟩ :=
    mem_nhds_iff.mp (hcont.preimage_mem_nhds (hV₂.mem_nhds hfV₂))
  have hprod_mem : U ×ˢ V₁ ∈ 𝓝 (x, w) :=
    prod_mem_nhds (hU_open.mem_nhds hxU) (hV₁.mem_nhds hwV₁)
  obtain ⟨_, ⟨hyU, hyV₁⟩, y, _, hy_eq⟩ := (mem_closure_iff_nhds.mp hmem) (U ×ˢ V₁) hprod_mem
  cases hy_eq
  exact Set.disjoint_left.mp hdisj hyV₁ (hU_sub hyU)

/-- Two meromorphic graphs with the same closed graph agree pointwise on the intersection of their
domains of definition. -/
theorem eqOn_of_graph_eq {f₁ f₂ : MeromorphicGraph X} (h : f₁.graph = f₂.graph) :
    EqOn f₁.toFun f₂.toFun (f₁.dom ∩ f₂.dom) := fun _ ⟨hx₁, hx₂⟩ ↦
  OnePoint.coe_injective ((f₂.mem_graph_iff_of_mem_dom hx₂).mp
    (h ▸ f₁.pair_mem_graph_of_mem_dom hx₁))

/-- The closed graph of `f` is already determined by the values of `f` on any dense subset
`D ⊆ f.dom`. -/
theorem graph_eq_closure_of_dense (f : MeromorphicGraph X) {D : Set X}
    (hD_sub : D ⊆ f.dom) (hD_dense : Dense D) :
    f.graph = closure ((fun x ↦ (x, (f.toFun x : OnePoint ℂ))) '' D) := by
  refine Subset.antisymm ?_ (closure_mono (image_mono hD_sub))
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closure_iff_nhds]
  intro W hW
  have hcont : ContinuousAt (fun y ↦ (y, (f.toFun y : OnePoint ℂ))) x :=
    continuousAt_id.prodMk
      ((OnePoint.continuous_coe.comp_continuousOn f.continuousOn_toFun).continuousAt
        (f.isOpen_dom.mem_nhds hx))
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (hcont.preimage_mem_nhds hW)
  obtain ⟨y, hyU, hyD⟩ := hD_dense.inter_open_nonempty U hU_open ⟨x, hxU⟩
  exact ⟨(y, (f.toFun y : OnePoint ℂ)), hU_sub hyU, ⟨y, hyD, rfl⟩⟩

/-- The intrinsic **regular locus** of a meromorphic graph `f`: the set of points `x ∈ X` admitting
an open neighborhood `U` on which `f.graph` is the graph of a continuous `ℂ`-valued function. -/
@[expose] def regularSet (f : MeromorphicGraph X) : Set X :=
  {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ h : X → ℂ, ContinuousOn h U ∧
    ∀ y ∈ U, ∀ w : OnePoint ℂ, (y, w) ∈ f.graph ↔ w = (h y : OnePoint ℂ)}

theorem regularSet_def (f : MeromorphicGraph X) :
    f.regularSet =
      {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ h : X → ℂ, ContinuousOn h U ∧
        ∀ y ∈ U, ∀ w : OnePoint ℂ, (y, w) ∈ f.graph ↔ w = (h y : OnePoint ℂ)} := rfl

/-- The intrinsic **minimal pole set** of a meromorphic graph `f`, defined as the complement of its
regular locus `f.regularSet`. -/
@[expose] def minimalPoleSet (f : MeromorphicGraph X) : Set X := f.regularSetᶜ

theorem minimalPoleSet_def (f : MeromorphicGraph X) : f.minimalPoleSet = f.regularSetᶜ := rfl

/-- The domain of definition `f.dom` is contained in the intrinsic regular locus `f.regularSet`. -/
theorem dom_subset_regularSet (f : MeromorphicGraph X) : f.dom ⊆ f.regularSet :=
  fun _ hx ↦ ⟨f.dom, f.isOpen_dom, hx, f.toFun, f.continuousOn_toFun,
    fun _ hy _ ↦ f.mem_graph_iff_of_mem_dom hy⟩

/-- The minimal pole set is contained in `f.poleSet`. -/
theorem minimalPoleSet_subset_poleSet (f : MeromorphicGraph X) : f.minimalPoleSet ⊆ f.poleSet :=
  compl_subset_comm.mp f.dom_subset_regularSet

/-- The intrinsic regular locus is open in `X`. -/
theorem isOpen_regularSet (f : MeromorphicGraph X) : IsOpen f.regularSet := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, hU, hxU, h, hcont, hgraph⟩
  exact ⟨U, fun y hyU ↦ ⟨U, hU, hyU, h, hcont, hgraph⟩, hU, hxU⟩

/-- The intrinsic minimal pole set is closed in `X`. -/
theorem isClosed_minimalPoleSet (f : MeromorphicGraph X) : IsClosed f.minimalPoleSet :=
  f.isOpen_regularSet.isClosed_compl

/-- The intrinsic minimal pole set is nowhere dense in `X`. -/
theorem isNowhereDense_minimalPoleSet (f : MeromorphicGraph X) :
    IsNowhereDense f.minimalPoleSet :=
  subset_empty_iff.mp
    ((interior_mono (closure_mono f.minimalPoleSet_subset_poleSet)).trans
      f.isNowhereDense_poleSet.le)

section GroupAction

variable {L : Type*} [Group L] [MulAction L X] [ContinuousConstSMul L X]

/-- Left translation of a meromorphic graph by an element `g : L` acting continuously on `X`. -/
@[expose] def smulGraph (g : L) (f : MeromorphicGraph X) : MeromorphicGraph X where
  poleSet := g • f.poleSet
  isClosed_poleSet := (Homeomorph.smul g).isClosedMap _ f.isClosed_poleSet
  isNowhereDense_poleSet := by
    have hcl : closure (g • f.poleSet) = g • closure f.poleSet :=
      ((Homeomorph.smul g).image_closure f.poleSet).symm
    rw [IsNowhereDense, hcl, interior_smul, f.isNowhereDense_poleSet, smul_set_empty]
  toFun := fun x ↦ f.toFun (g⁻¹ • x)
  continuousOn_toFun :=
    f.continuousOn_toFun.comp (continuous_const_smul g⁻¹).continuousOn
      fun x hx hmem ↦ hx ⟨g⁻¹ • x, hmem, smul_inv_smul g x⟩

instance : SMul L (MeromorphicGraph X) := ⟨smulGraph⟩

@[simp, grind =]
theorem poleSet_smul (g : L) (f : MeromorphicGraph X) : (g • f).poleSet = g • f.poleSet := rfl

@[simp, grind =]
theorem toFun_smul (g : L) (f : MeromorphicGraph X) (x : X) :
    (g • f).toFun x = f.toFun (g⁻¹ • x) := rfl

@[simp, grind =]
theorem dom_smul (g : L) (f : MeromorphicGraph X) : (g • f).dom = g • f.dom := by
  ext x
  simp only [mem_dom_iff, poleSet_smul, Set.mem_smul_set_iff_inv_smul_mem]

/-- Extensionality for `MeromorphicGraph`: two meromorphic graphs with the same pole locus and
underlying function are equal. -/
@[ext]
theorem ext {f₁ f₂ : MeromorphicGraph X}
    (hp : f₁.poleSet = f₂.poleSet) (hf : f₁.toFun = f₂.toFun) : f₁ = f₂ := by
  cases f₁; cases f₂; simp_all

instance : MulAction L (MeromorphicGraph X) where
  one_smul f := ext (one_smul L f.poleSet) (funext fun x ↦ by simp [toFun_smul])
  mul_smul g₁ g₂ f :=
    ext (mul_smul g₁ g₂ f.poleSet)
      (funext fun x ↦ by simp [toFun_smul, mul_inv_rev, mul_smul])

/-- **Graph equivariance.** The closed graph of `g • f` is the image of `f.graph` under the
first-factor action `Prod.map (g • ·) id` on `X × OnePoint ℂ`. -/
theorem graph_smul (g : L) (f : MeromorphicGraph X) :
    (g • f).graph = Prod.map (g • ·) id '' f.graph := by
  let e : X × OnePoint ℂ ≃ₜ X × OnePoint ℂ :=
    Homeomorph.prodCongr (Homeomorph.smul g) (Homeomorph.refl (OnePoint ℂ))
  have he_coe : (e : X × OnePoint ℂ → X × OnePoint ℂ) = Prod.map (g • ·) id := rfl
  rw [graph_def, graph_def, ← he_coe, e.image_closure]
  congr 1
  ext ⟨x, w⟩
  constructor
  · rintro ⟨y, hy, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    refine ⟨(g⁻¹ • y, (f.toFun (g⁻¹ • y) : OnePoint ℂ)), ⟨g⁻¹ • y, ?_, rfl⟩, by simp [e]⟩
    simpa [dom_smul, Set.mem_smul_set_iff_inv_smul_mem] using hy
  · rintro ⟨_, ⟨y, hy, rfl⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨g • y, by rw [dom_smul]; exact Set.smul_mem_smul_set hy, by simp⟩

private theorem regularSet_smul_subset (g : L) (f : MeromorphicGraph X) :
    g • f.regularSet ⊆ (g • f).regularSet := by
  rintro x ⟨y, ⟨U, hU, hyU, h, hcont, hgraph⟩, rfl⟩
  refine ⟨g • U, (Homeomorph.smul g).isOpenMap U hU, Set.smul_mem_smul_set hyU,
    fun z ↦ h (g⁻¹ • z),
    hcont.comp (continuous_const_smul g⁻¹).continuousOn (fun z ⟨u, hu, hzu⟩ ↦ by
      simpa [← hzu] using hu),
    fun z hz w ↦ ?_⟩
  have hgiz : g⁻¹ • z ∈ U := by
    obtain ⟨u, hu, rfl⟩ := hz
    simpa using hu
  rw [graph_smul, ← hgraph (g⁻¹ • z) hgiz w]
  constructor
  · rintro ⟨⟨z', w'⟩, hmem, hEq⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
    have hzz' : z' = g⁻¹ • z := by
      calc z' = g⁻¹ • (g • z') := (inv_smul_smul g z').symm
        _ = g⁻¹ • z := congrArg (g⁻¹ • ·) hEq.1
    rwa [hzz', hEq.2] at hmem
  · exact fun hmem ↦ ⟨(g⁻¹ • z, w), hmem, by simp⟩

/-- Translating a meromorphic graph translates its intrinsic regular locus. -/
theorem regularSet_smul (g : L) (f : MeromorphicGraph X) :
    (g • f).regularSet = g • f.regularSet := by
  refine Subset.antisymm ?_ (regularSet_smul_subset g f)
  intro x hx
  have h1 : g⁻¹ • x ∈ (g⁻¹ • (g • f)).regularSet :=
    regularSet_smul_subset g⁻¹ (g • f) (Set.smul_mem_smul_set hx)
  rw [inv_smul_smul] at h1
  exact ⟨g⁻¹ • x, h1, smul_inv_smul g x⟩

/-- Translating a meromorphic graph translates its intrinsic minimal pole set. -/
theorem minimalPoleSet_smul (g : L) (f : MeromorphicGraph X) :
    (g • f).minimalPoleSet = g • f.minimalPoleSet := by
  ext x
  simp only [minimalPoleSet_def, mem_compl_iff, regularSet_smul,
    Set.mem_smul_set_iff_inv_smul_mem]

/-- If the closed graph `f.graph` is `L`-invariant, then its intrinsic minimal pole set is
`L`-invariant. -/
theorem minimalPoleSet_smul_eq_of_graph_invariant (f : MeromorphicGraph X)
    (hinv : ∀ g : L, Prod.map (g • ·) id '' f.graph = f.graph) (g : L) :
    g • f.minimalPoleSet = f.minimalPoleSet := by
  have hreg : (g • f).regularSet = f.regularSet := by
    ext x
    simp only [regularSet_def, Set.mem_ofPred_eq, graph_smul, hinv g]
  rw [← minimalPoleSet_smul, minimalPoleSet_def, minimalPoleSet_def, hreg]

/-- If `f.poleSet` is `L`-invariant, then `f.graph` is `L`-invariant if and only if `f.toFun` is
`L`-invariant on `f.dom`. -/
theorem graph_invariant_iff_of_poleSet_invariant (f : MeromorphicGraph X)
    (hpole : ∀ g : L, g • f.poleSet = f.poleSet) :
    (∀ g : L, Prod.map (g • ·) id '' f.graph = f.graph) ↔
      ∀ (g : L) (x : X), x ∈ f.dom → f.toFun (g • x) = f.toFun x := by
  have hdom : ∀ g : L, g • f.dom = f.dom := fun g ↦ by
    ext x
    have h : (x ∈ g • f.poleSet) ↔ (x ∈ f.poleSet) := by rw [hpole g]
    rw [Set.mem_smul_set_iff_inv_smul_mem] at h
    simpa only [mem_dom_iff, Set.mem_smul_set_iff_inv_smul_mem] using h.not
  constructor
  · intro hinv g x hx
    have hgx : g • x ∈ f.dom := hdom g ▸ Set.smul_mem_smul_set hx
    have hmem : (g • x, (f.toFun x : OnePoint ℂ)) ∈ f.graph := by
      rw [← hinv g]
      exact ⟨(x, (f.toFun x : OnePoint ℂ)), f.pair_mem_graph_of_mem_dom hx, rfl⟩
    exact (OnePoint.coe_injective ((f.mem_graph_iff_of_mem_dom hgx).mp hmem)).symm
  · intro hfun g
    rw [← graph_smul]
    have hdom_eq : (g • f).dom = f.dom := by rw [dom_smul, hdom g]
    have hfun_eq : ∀ x ∈ f.dom, (g • f).toFun x = f.toFun x := fun x hx ↦ by
      have hgix : g⁻¹ • x ∈ f.dom := by
        have h : (x ∈ g • f.dom) ↔ (x ∈ f.dom) := by rw [hdom g]
        rw [Set.mem_smul_set_iff_inv_smul_mem] at h
        exact h.mpr hx
      simpa [toFun_smul] using (hfun g (g⁻¹ • x) hgix).symm
    rw [graph_def, graph_def, hdom_eq]
    congr 1
    exact image_congr fun x hx ↦ by simp [hfun_eq x hx]

/-- If `f.toFun` is `L`-invariant on a dense `L`-invariant subset `D ⊆ f.dom`, then `f.graph` is
`L`-invariant (and hence `f.minimalPoleSet` is `L`-invariant). -/
theorem graph_invariant_of_dense_invariant (f : MeromorphicGraph X) {D : Set X}
    (hD_sub : D ⊆ f.dom) (hD_dense : Dense D)
    (hD_inv : ∀ g : L, g • D = D)
    (hfun : ∀ (g : L) (x : X), x ∈ D → f.toFun (g • x) = f.toFun x) (g : L) :
    Prod.map (g • ·) id '' f.graph = f.graph := by
  let e : X × OnePoint ℂ ≃ₜ X × OnePoint ℂ :=
    Homeomorph.prodCongr (Homeomorph.smul g) (Homeomorph.refl (OnePoint ℂ))
  have he_coe : (e : X × OnePoint ℂ → X × OnePoint ℂ) = Prod.map (g • ·) id := rfl
  rw [f.graph_eq_closure_of_dense hD_sub hD_dense, ← he_coe, e.image_closure]
  congr 1
  ext ⟨x, w⟩
  constructor
  · rintro ⟨_, ⟨y, hyD, rfl⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨g • y, hD_inv g ▸ Set.smul_mem_smul_set hyD, by simp [hfun g y hyD]⟩
  · rintro ⟨y, hyD, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hgiy : g⁻¹ • y ∈ D := by
      have h : (y ∈ g • D) ↔ (y ∈ D) := by rw [hD_inv g]
      rw [Set.mem_smul_set_iff_inv_smul_mem] at h
      exact h.mpr hyD
    refine ⟨(g⁻¹ • y, (f.toFun (g⁻¹ • y) : OnePoint ℂ)), ⟨g⁻¹ • y, hgiy, rfl⟩, ?_⟩
    have hf_eq : f.toFun (g⁻¹ • y) = f.toFun y := by
      simpa using (hfun g (g⁻¹ • y) hgiy).symm
    simp [e, hf_eq]

end GroupAction

section Descent

variable {L : Type*} [Group L] [MulAction L X]

/-- **Quotient descent of an `L`-invariant meromorphic graph.**
Given a continuous open surjective quotient map `p : X → Q` whose fibers are the `L`-orbits, any
`L`-invariant meromorphic graph `f` on `X` (with `L`-invariant `poleSet`) descends to a meromorphic
graph on `Q` with pole locus `p '' f.poleSet` and function values satisfying
`(f.descend ...).toFun (p x) = f.toFun x` for all `x ∈ f.dom`. -/
@[expose] noncomputable def descend {Q : Type*} [TopologicalSpace Q]
    (f : MeromorphicGraph X) (p : X → Q)
    (hp_cont : Continuous p) (hp_open : IsOpenMap p) (hp_surj : Function.Surjective p)
    (hfib : ∀ x₁ x₂ : X, p x₁ = p x₂ ↔ ∃ g : L, g • x₁ = x₂)
    (hpole : ∀ g : L, g • f.poleSet = f.poleSet)
    (hfun : ∀ (g : L) (x : X), x ∈ f.dom → f.toFun (g • x) = f.toFun x) :
    MeromorphicGraph Q where
  poleSet := p '' f.poleSet
  isClosed_poleSet := by
    rw [← isOpen_compl_iff]
    have hdom_eq : (p '' f.poleSet)ᶜ = p '' f.dom := by
      ext q
      obtain ⟨x, rfl⟩ := hp_surj q
      refine ⟨fun hq ↦ ⟨x, fun hx ↦ hq ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
      obtain ⟨g, rfl⟩ := (hfib z y).mp (hzx.trans hyx.symm)
      exact hy (hpole g ▸ Set.smul_mem_smul_set hz)
    rw [hdom_eq]
    exact hp_open _ f.isOpen_dom
  isNowhereDense_poleSet := by
    have hpre_pole : p ⁻¹' (p '' f.poleSet) = f.poleSet := by
      refine Subset.antisymm ?_ (subset_preimage_image p f.poleSet)
      rintro x ⟨y, hy, hyx⟩
      obtain ⟨g, rfl⟩ := (hfib y x).mp hyx
      exact hpole g ▸ Set.smul_mem_smul_set hy
    have hclosed : IsClosed (p '' f.poleSet) := by
      rw [← isOpen_compl_iff]
      have hdom_eq : (p '' f.poleSet)ᶜ = p '' f.dom := by
        ext q
        obtain ⟨x, rfl⟩ := hp_surj q
        refine ⟨fun hq ↦ ⟨x, fun hx ↦ hq ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
        rintro ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
        obtain ⟨g, rfl⟩ := (hfib z y).mp (hzx.trans hyx.symm)
        exact hy (hpole g ▸ Set.smul_mem_smul_set hz)
      rw [hdom_eq]
      exact hp_open _ f.isOpen_dom
    rw [IsNowhereDense, hclosed.closure_eq]
    refine eq_empty_of_subset_empty fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := hp_surj q
    have hsub : p ⁻¹' interior (p '' f.poleSet) ⊆ f.poleSet :=
      (preimage_mono interior_subset).trans hpre_pole.subset
    have hx_int : x ∈ interior f.poleSet :=
      interior_maximal hsub (isOpen_interior.preimage hp_cont) hq
    have hemp : interior f.poleSet = ∅ :=
      f.isClosed_poleSet.closure_eq ▸ f.isNowhereDense_poleSet
    exact False.elim (by rwa [hemp] at hx_int)
  toFun := fun q ↦ f.toFun (hp_surj q).choose
  continuousOn_toFun := by
    have hgbar_eq : ∀ x ∈ f.dom, f.toFun (hp_surj (p x)).choose = f.toFun x := fun x hx ↦ by
      obtain ⟨g, hg⟩ := (hfib x (hp_surj (p x)).choose).mp (hp_surj (p x)).choose_spec.symm
      rw [← hg]
      exact hfun g x hx
    rw [continuousOn_iff]
    intro q hq V hV hqV
    obtain ⟨x, rfl⟩ := hp_surj q
    have hx : x ∈ f.dom := fun hxp ↦ hq ⟨x, hxp, rfl⟩
    have hfxV : f.toFun x ∈ V := by rwa [hgbar_eq x hx] at hqV
    obtain ⟨U, hU_open, hxU, hU_sub⟩ :=
      continuousOn_iff.mp f.continuousOn_toFun x hx V hV hfxV
    refine ⟨p '' (U ∩ f.dom), hp_open _ (hU_open.inter f.isOpen_dom), ⟨x, ⟨hxU, hx⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨y, ⟨hyU, hydom⟩, rfl⟩, _⟩
    change f.toFun (hp_surj (p y)).choose ∈ V
    rw [hgbar_eq y hydom]
    exact hU_sub ⟨hyU, hydom⟩

@[simp]
theorem descend_poleSet {Q : Type*} [TopologicalSpace Q]
    (f : MeromorphicGraph X) (p : X → Q)
    (hp_cont : Continuous p) (hp_open : IsOpenMap p) (hp_surj : Function.Surjective p)
    (hfib : ∀ x₁ x₂ : X, p x₁ = p x₂ ↔ ∃ g : L, g • x₁ = x₂)
    (hpole : ∀ g : L, g • f.poleSet = f.poleSet)
    (hfun : ∀ (g : L) (x : X), x ∈ f.dom → f.toFun (g • x) = f.toFun x) :
    (f.descend p hp_cont hp_open hp_surj hfib hpole hfun).poleSet = p '' f.poleSet := rfl

theorem descend_toFun_apply {Q : Type*} [TopologicalSpace Q]
    (f : MeromorphicGraph X) (p : X → Q)
    (hp_cont : Continuous p) (hp_open : IsOpenMap p) (hp_surj : Function.Surjective p)
    (hfib : ∀ x₁ x₂ : X, p x₁ = p x₂ ↔ ∃ g : L, g • x₁ = x₂)
    (hpole : ∀ g : L, g • f.poleSet = f.poleSet)
    (hfun : ∀ (g : L) (x : X), x ∈ f.dom → f.toFun (g • x) = f.toFun x)
    {x : X} (hx : x ∈ f.dom) :
    (f.descend p hp_cont hp_open hp_surj hfib hpole hfun).toFun (p x) = f.toFun x := by
  change f.toFun (hp_surj (p x)).choose = f.toFun x
  obtain ⟨g, hg⟩ := (hfib x (hp_surj (p x)).choose).mp (hp_surj (p x)).choose_spec.symm
  rw [← hg]
  exact hfun g x hx

/-- The image of `f.graph` under `Prod.map p id` is contained in the graph of the descended
meromorphic graph. -/
theorem image_graph_subset_descend_graph {Q : Type*} [TopologicalSpace Q]
    (f : MeromorphicGraph X) (p : X → Q)
    (hp_cont : Continuous p) (hp_open : IsOpenMap p) (hp_surj : Function.Surjective p)
    (hfib : ∀ x₁ x₂ : X, p x₁ = p x₂ ↔ ∃ g : L, g • x₁ = x₂)
    (hpole : ∀ g : L, g • f.poleSet = f.poleSet)
    (hfun : ∀ (g : L) (x : X), x ∈ f.dom → f.toFun (g • x) = f.toFun x) :
    Prod.map p id '' f.graph ⊆
      (f.descend p hp_cont hp_open hp_surj hfib hpole hfun).graph := by
  set fbar := f.descend p hp_cont hp_open hp_surj hfib hpole hfun
  have hcont : Continuous (Prod.map p (id : OnePoint ℂ → OnePoint ℂ)) :=
    hp_cont.prodMap continuous_id
  refine (image_closure_subset_closure_image hcont).trans (closure_mono ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hpx_dom : p x ∈ fbar.dom := by
    intro hmem
    rw [descend_poleSet] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    obtain ⟨g, rfl⟩ := (hfib y x).mp hyx
    exact hx (hpole g ▸ Set.smul_mem_smul_set hy)
  refine ⟨p x, hpx_dom, ?_⟩
  simp [fbar, descend_toFun_apply f p hp_cont hp_open hp_surj hfib hpole hfun hx]

/-- If `Prod.map p id '' f.graph` is closed in `Q × OnePoint ℂ`, it coincides with the graph of
the descended meromorphic graph `f.descend`. -/
theorem image_graph_eq_descend_graph_of_isClosed {Q : Type*} [TopologicalSpace Q]
    (f : MeromorphicGraph X) (p : X → Q)
    (hp_cont : Continuous p) (hp_open : IsOpenMap p) (hp_surj : Function.Surjective p)
    (hfib : ∀ x₁ x₂ : X, p x₁ = p x₂ ↔ ∃ g : L, g • x₁ = x₂)
    (hpole : ∀ g : L, g • f.poleSet = f.poleSet)
    (hfun : ∀ (g : L) (x : X), x ∈ f.dom → f.toFun (g • x) = f.toFun x)
    (hcl : IsClosed (Prod.map p id '' f.graph)) :
    Prod.map p id '' f.graph =
      (f.descend p hp_cont hp_open hp_surj hfib hpole hfun).graph := by
  refine Subset.antisymm
    (image_graph_subset_descend_graph f p hp_cont hp_open hp_surj hfib hpole hfun)
    (closure_minimal ?_ hcl)
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, rfl⟩ := hp_surj q
  have hx : x ∈ f.dom := fun hxp ↦ hq ⟨x, hxp, rfl⟩
  refine ⟨(x, (f.toFun x : OnePoint ℂ)), f.pair_mem_graph_of_mem_dom hx, ?_⟩
  simp [descend_toFun_apply f p hp_cont hp_open hp_surj hfib hpole hfun hx]

end Descent

end MeromorphicGraph

end MeromorphicGraphs

/-! ### 5. Nontrivial positive and negative witnesses on `ℂ` -/

section Witnesses

/-- Positive witness: `z ↦ z⁻¹` is Stoll weakly meromorphic across `{0}` into `OnePoint ℂ`. -/
theorem inv_isWeaklyMeromorphicOn_onePoint :
    IsWeaklyMeromorphicOn 𝓘(ℂ, ℂ) ({0} : Set ℂ) (fun z : ℂ ↦ ((z⁻¹ : ℂ) : OnePoint ℂ)) :=
  isWeaklyMeromorphicOn_onePoint_of_meromorphicAt_complex (ϕ := fun z : ℂ ↦ z⁻¹) fun p₀ hp₀ ↦ by
    rw [mem_singleton_iff.mp hp₀]
    exact (MeromorphicAt.id (0 : ℂ)).inv

/-- Positive witness: `z ↦ z⁻¹` is Stoll weakly meromorphic across `{0}` into `ℂ`. -/
theorem inv_isWeaklyMeromorphicOn :
    IsWeaklyMeromorphicOn 𝓘(ℂ, ℂ) ({0} : Set ℂ) (fun z : ℂ ↦ z⁻¹) :=
  inv_isWeaklyMeromorphicOn_onePoint.of_isEmbedding
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding

/-- Positive witness: the meromorphic graph of `z ↦ (z ^ 2)⁻¹` on `ℂ` with pole locus `{0}`. -/
@[expose] noncomputable def invSqMeromorphicGraph : MeromorphicGraph ℂ where
  poleSet := {0}
  isClosed_poleSet := isClosed_singleton
  isNowhereDense_poleSet := by
    rw [IsNowhereDense, isClosed_singleton.closure_eq]
    exact interior_eq_empty_iff_dense_compl.mpr (dense_compl_singleton (0 : ℂ))
  toFun := fun z ↦ (z ^ 2)⁻¹
  continuousOn_toFun :=
    (continuousOn_pow 2).inv₀ fun z hz ↦ pow_ne_zero 2 (mem_compl_singleton_iff.mp hz)

/-- The meromorphic graph of `z ↦ (z ^ 2)⁻¹` is invariant under the `ℤˣ = {±1}` sign action on `ℂ`.
-/
theorem invSqMeromorphicGraph_graph_invariant (u : ℤˣ) :
    Prod.map (u • ·) id '' invSqMeromorphicGraph.graph = invSqMeromorphicGraph.graph := by
  refine (invSqMeromorphicGraph.graph_invariant_iff_of_poleSet_invariant (L := ℤˣ) ?_).mpr ?_ u
  · intro v
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [invSqMeromorphicGraph, mem_singleton_iff]
    exact ⟨fun h ↦ by
        rcases Int.units_eq_one_or v with rfl | rfl <;> simpa [Units.smul_def] using h,
      fun h ↦ by simp [h, smul_zero]⟩
  · intro v z _
    rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [invSqMeromorphicGraph, Units.smul_def]

/-- Negative witness: the holomorphic essential singularity `z ↦ Complex.exp z⁻¹` on `ℂ \ {0}` is
not Stoll weakly meromorphic across `{0}` into `ℂ`, since it has distinct accumulation points `0`
and `1` along `ℂ \ {0}` at `0`. -/
theorem not_isWeaklyMeromorphicOn_exp_inv :
    ¬ IsWeaklyMeromorphicOn 𝓘(ℂ, ℂ) ({0} : Set ℂ) (fun z : ℂ ↦ Complex.exp z⁻¹) := by
  intro hwm
  have hsub := hwm 0 (mem_singleton 0) Set.univ isComplexCurveSubmanifold_univ_complex
    (by simp) (by simp)
  let p₁ : ℕ → ℂ := fun n ↦ -(((n : ℝ) + 1)⁻¹ : ℂ)
  have hp₁_mem : ∀ n, p₁ n ∈ (Set.univ : Set ℂ) \ {0} := fun n ↦ by
    refine ⟨mem_univ _, ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : ((n : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simpa [p₁] using inv_ne_zero hne
  have hp₁_lim : Tendsto p₁ atTop (𝓝 (0 : ℂ)) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hreal : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.comp hnat).neg
    have hcomp : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact hcomp.congr fun n ↦ by simp [p₁]
  have h0_mem : (0 : ℂ) ∈ curveAccumPoints (fun z : ℂ ↦ Complex.exp z⁻¹) Set.univ {0} 0 := by
    refine ⟨p₁, hp₁_mem, hp₁_lim, Tendsto.mapClusterPt ?_⟩
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hreal : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hnat)
    have hcomp :
        Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (𝓝 (0 : ℂ)) := by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact hcomp.congr fun n ↦ by simp [p₁, Complex.ofReal_exp]
  let p₂ : ℕ → ℂ := fun n ↦ (((2 * Real.pi * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)⁻¹
  have hp₂_mem : ∀ n, p₂ n ∈ (Set.univ : Set ℂ) \ {0} := fun n ↦ by
    refine ⟨mem_univ _, ?_⟩
    have hpos : (0 : ℝ) < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    have hne : (((2 * Real.pi * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') Complex.I_ne_zero
    simpa [p₂] using inv_ne_zero hne
  have hp₂_lim : Tendsto p₂ atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hreal : Tendsto (fun n : ℕ ↦ (2 * Real.pi * ((n : ℝ) + 1))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi) hnat)
    refine hreal.congr fun n ↦ ?_
    have hpos : (0 : ℝ) ≤ 2 * Real.pi * ((n : ℝ) + 1) := by positivity
    simp only [p₂, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
      Complex.norm_I, mul_one]
  have h1_mem : (1 : ℂ) ∈ curveAccumPoints (fun z : ℂ ↦ Complex.exp z⁻¹) Set.univ {0} 0 := by
    refine ⟨p₂, hp₂_mem, hp₂_lim, Tendsto.mapClusterPt ?_⟩
    refine tendsto_const_nhds.congr fun n ↦ ?_
    simp only [Function.comp_apply, p₂, inv_inv]
    have hexp : Complex.exp (((2 * Real.pi * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  exact zero_ne_one (hsub h0_mem h1_mem)

/-- Negative witness: `z ↦ (Complex.exp z⁻¹ : OnePoint ℂ)` is not Stoll weakly meromorphic across
`{0}` into `OnePoint ℂ`. -/
theorem not_isWeaklyMeromorphicOn_onePoint_exp_inv :
    ¬ IsWeaklyMeromorphicOn 𝓘(ℂ, ℂ) ({0} : Set ℂ)
      (fun z : ℂ ↦ (Complex.exp z⁻¹ : OnePoint ℂ)) :=
  fun h ↦ not_isWeaklyMeromorphicOn_exp_inv
    (h.of_isEmbedding (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding)

/-- Sharpness corollary: `z ↦ Complex.exp z⁻¹` is not meromorphic at `0`. -/
theorem not_meromorphicAt_exp_inv_zero :
    ¬ MeromorphicAt (fun z : ℂ ↦ Complex.exp z⁻¹) 0 := fun hm ↦
  not_isWeaklyMeromorphicOn_exp_inv
    (isWeaklyMeromorphicOn_of_meromorphicAt_complex fun _ hp₀ ↦ mem_singleton_iff.mp hp₀ ▸ hm)

end Witnesses

end Complex
