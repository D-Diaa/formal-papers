module

public import PaperLib.Optimization.Nonconvex.BlockMinorization.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# BMM Cluster-Point Surrogate Optimality, Stationarity, and Cycling Counterexample

Limit-point surrogate optimality, first-order variational inequalities, Bouligand tangent-cone
stationarity, and a smooth three-block cycling counterexample for cyclic Block
Minorization-Maximization (BMM) built on
`PaperLib.Optimization.Nonconvex.BlockMinorization.Basic`.

## Main results

- `PaperLib.Optimization.isMaxOn_surrogate_of_mapClusterPt_of_tendsto`: master subsequence
  criterion showing `IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)` under closed constraint blocks.
- `PaperLib.Optimization.isMaxOn_surrogate_of_prefix_unique_of_tendsto`,
  `PaperLib.Optimization.isMaxOn_surrogate_of_prefix_unique`,
  `PaperLib.Optimization.isMaxOn_surrogate_of_closed_bounded`,
  `PaperLib.Optimization.isMaxOn_surrogate_of_twoBlock_of_tendsto`,
  `PaperLib.Optimization.isMaxOn_surrogate_of_twoBlock`,
  `PaperLib.Optimization.isMaxOn_surrogate_of_unique_maximizer_of_tendsto`, and
  `PaperLib.Optimization.isMaxOn_surrogate_of_unique_maximizer`: general `m`-block, two-block,
  compact, and finite-dimensional boundedness convergence criteria under non-final uniqueness.
- `PaperLib.Optimization.dist_bmmPartialCycle_le` and
  `PaperLib.Optimization.isMaxOn_surrogate_of_tendsto_succ`: metric-space convergence without
  uniqueness when outer steps vanish along the subsequence.
- `PaperLib.Optimization.posTangentCone_deriv_nonpos_of_isMaxOn_surrogate`,
  `PaperLib.Optimization.variationalIneq_of_isMaxOn_surrogate`,
  `PaperLib.Optimization.inner_grad_nonpos_of_isMaxOn_surrogate`,
  `PaperLib.Optimization.variationalIneq_of_isRegularBlockMinorizer`,
  `PaperLib.Optimization.product_variationalIneq_of_isRegularBlockMinorizer`,
  `PaperLib.Optimization.product_posTangentCone_deriv_nonpos`,
  `PaperLib.Optimization.tangentConeAt_univ_pi_subset`,
  `PaperLib.Optimization.univ_pi_posTangentCone_deriv_nonpos`,
  `PaperLib.Optimization.posTangentCone_deriv_nonpos_of_hasFDerivWithinAt_eq`,
  `PaperLib.Optimization.posTangentCone_deriv_nonpos_of_isRegularBlockMinorizer_interior`, and
  `PaperLib.Optimization.product_variationalIneq_of_isMaxOn_surrogate`: first-order variational
  inequalities on convex blocks and Bouligand positive tangent-cone stationarity on nonconvex sets.
- `PaperLib.Optimization.bmm_twoBlock_quadratic_witness`: coupled strictly concave two-block
  quadratic program `f(x₁, x₂) = -(1/2)(x₁² + x₂² - x₁ x₂)` on `[-1, 1]^2` with proximal
  minorizers whose cyclic BMM iterates converge geometrically to the stationary point `0`.
- `PaperLib.Optimization.bmm_threeBlock_nonunique_counterexample`: smooth three-block
  bilinear-quartic program on `[-2, 2]^3` cycling between `(-1, 1, -1)` and `(1, -1, 1)` at
  constant objective `-1` in `(-2, 2)^3` with nonvanishing gradients `(0, ∓2, 0)`.

## References

- M. Razaviyayn, M. Hong, and Z.-Q. Luo, *A Unified Convergence Analysis of Block Successive
  Minimization Methods for Nonsmooth Optimization*, SIAM Journal on Optimization **23** (2013),
  no. 2, 1126–1153, DOI `10.1137/120891009`.
- P. Tseng, *Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*,
  Journal of Optimization Theory and Applications (2001), DOI `10.1023/a:1017501703105`.
- M. J. D. Powell, *On search directions for minimization algorithms*, Mathematical Programming
  (1973), DOI `10.1007/bf01584660`.
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace PaperLib.Optimization

section LimitPointOptimality

/-! ### Limit-point block surrogate optimality -/

private theorem mapClusterPt_of_tendsto_comp {α : Type*} [TopologicalSpace α]
    {u : ℕ → α} {φ : ℕ → ℕ} {x : α}
    (hφ : Tendsto φ atTop atTop) (hlim : Tendsto (fun r ↦ u (φ r)) atTop (𝓝 x)) :
    MapClusterPt x atTop u := by
  have hlim' : Tendsto (u ∘ φ) atTop (𝓝 x) := hlim
  exact ClusterPt.mono hlim'.mapClusterPt (Filter.map_mono hφ)

private theorem mapClusterPt_prod_of_tendsto {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {F : Filter γ}
    {a : α} {b : β} {u : γ → α} {v : γ → β}
    (hu : MapClusterPt a F u) (hv : Tendsto v F (𝓝 b)) :
    MapClusterPt (a, b) F (fun r ↦ (u r, v r)) := by
  rw [mapClusterPt_iff_frequently]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  exact ((mapClusterPt_iff_frequently.mp hu U hU).and_eventually (hv hV)).mono
    fun r ⟨hrU, hrV⟩ ↦ hUV ⟨hrU, hrV⟩

private theorem mapClusterPt_comp_continuousOn_local {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {F : α → β} {S : Set α}
    (hcont : ContinuousOn F S) {x : α} (hx : x ∈ S) {u : ℕ → α}
    (hu : ∀ n, u n ∈ S) (hcl : MapClusterPt x atTop u) :
    MapClusterPt (F x) atTop (F ∘ u) := by
  have hle : map u atTop ≤ 𝓟 S :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall fun n ↦ hu n))
  have h1 : 𝓝[S] x ⊓ map u atTop = 𝓝 x ⊓ map u atTop := by
    rw [nhdsWithin, inf_assoc, inf_of_le_right hle]
  have hne : (𝓝[S] x ⊓ map u atTop).NeBot := h1 ▸ hcl.neBot
  have hle' : map F (𝓝[S] x ⊓ map u atTop) ≤ 𝓝 (F x) ⊓ map (F ∘ u) atTop :=
    le_inf ((hcont x hx).tendsto.comp inf_le_left)
      (by rw [← Filter.map_map]; exact map_mono inf_le_right)
  exact neBot_of_le hle'

private theorem isMaxOn_of_tendsto_of_mapClusterPt {m : ℕ} {E : Fin m → Type*}
    [∀ j, TopologicalSpace (E j)] {X : ∀ j, Set (E j)}
    {g : ∀ j, E j → (∀ l, E l) → ℝ} (i : Fin m)
    (hcont : ContinuousOn (fun p : E i × (∀ j, E j) ↦ g i p.1 p.2)
      (X i ×ˢ Set.univ.pi X))
    {z : ℕ → ∀ j, E j} (hz_mem : ∀ r, z r ∈ Set.univ.pi X)
    {xInf : ∀ j, E j} (hxInf_mem : xInf ∈ Set.univ.pi X)
    (hz_lim : Tendsto z atTop (𝓝 xInf))
    {y : ℕ → E i} (hy_mem : ∀ r, y r ∈ X i)
    (hy_max : ∀ r, IsMaxOn (fun y' ↦ g i y' (z r)) (X i) (y r))
    {yStar : E i} (hyStar_mem : yStar ∈ X i) (hyStar_cl : MapClusterPt yStar atTop y) :
    IsMaxOn (fun y' ↦ g i y' xInf) (X i) yStar := by
  intro y' hy'
  let F : (E i × (∀ j, E j)) × (∀ j, E j) → ℝ :=
    fun q ↦ g i q.1.1 q.1.2 - g i y' q.2
  have hF_cont : ContinuousOn F ((X i ×ˢ Set.univ.pi X) ×ˢ Set.univ.pi X) :=
    (hcont.comp continuous_fst.continuousOn
      (fun _ (hq : _ ∈ (X i ×ˢ Set.univ.pi X) ×ˢ Set.univ.pi X) ↦ hq.1)).sub
      (hcont.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun _ (hq : _ ∈ (X i ×ˢ Set.univ.pi X) ×ˢ Set.univ.pi X) ↦ ⟨hy', hq.2⟩))
  have hcl : MapClusterPt ((yStar, xInf), xInf) atTop (fun r ↦ ((y r, z r), z r)) :=
    mapClusterPt_prod_of_tendsto (mapClusterPt_prod_of_tendsto hyStar_cl hz_lim) hz_lim
  have hF_cl : MapClusterPt (F ((yStar, xInf), xInf)) atTop
      (fun r ↦ F ((y r, z r), z r)) :=
    mapClusterPt_comp_continuousOn_local hF_cont ⟨⟨hyStar_mem, hxInf_mem⟩, hxInf_mem⟩
      (fun r ↦ ⟨⟨hy_mem r, hz_mem r⟩, hz_mem r⟩) hcl
  have hnonneg : 0 ≤ F ((yStar, xInf), xInf) :=
    isClosed_Ici.mem_of_mapClusterPt hF_cl
      (Eventually.of_forall fun r ↦ sub_nonneg.mpr (hy_max r hy'))
  exact sub_nonneg.mp hnonneg

/-- Master limit-point surrogate optimality theorem for BMM: if `φ r → ∞` and both
`bmmIter update x₀ (φ r)` and `bmmPartialCycle update i.1 (bmmIter update x₀ (φ r))`
converge to `xInf`, then `xInf i` maximizes the surrogate `y ↦ g i y xInf` over `X i`,
without requiring compactness of `X i`. -/
theorem isMaxOn_surrogate_of_mapClusterPt_of_tendsto
    {m : ℕ} {E : Fin m → Type*} [∀ j, TopologicalSpace (E j)]
    {X : ∀ j, Set (E j)} (hclosed : ∀ j, IsClosed (X j))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xInf : ∀ j, E j} (i : Fin m)
    (hlim : Tendsto (fun r ↦ bmmIter update x₀ (φ r)) atTop (𝓝 xInf))
    (hpart : Tendsto (fun r ↦ bmmPartialCycle update i.1 (bmmIter update x₀ (φ r)))
      atTop (𝓝 xInf)) :
    IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) := by
  have hupd_mem : ∀ j, ∀ z ∈ Set.univ.pi X, update j z ∈ X j :=
    fun j z hz ↦ (hupd j z hz).1
  have hxInf_cl : MapClusterPt xInf atTop (bmmIter update x₀) :=
    mapClusterPt_of_tendsto_comp hφ hlim
  have hxInf_mem : xInf ∈ Set.univ.pi X :=
    (isClosed_set_pi fun j _ ↦ hclosed j).mem_of_mapClusterPt hxInf_cl
      (Eventually.of_forall (bmmIter_mem hupd_mem hx₀))
  have hobj_part : Tendsto
      (fun r ↦ f (bmmPartialCycle update (i.1 + 1) (bmmIter update x₀ (φ r))))
      atTop (𝓝 (f xInf)) :=
    (tendsto_obj_bmmPartialCycle_of_mapClusterPt hbm hupd hx₀ hxInf_mem hxInf_cl (i.1 + 1)).comp
      hφ
  let z : ℕ → ∀ j, E j := fun r ↦ bmmPartialCycle update i.1 (bmmIter update x₀ (φ r))
  have hz_mem : ∀ r, z r ∈ Set.univ.pi X := fun r ↦
    bmmPartialCycle_mem hupd_mem (bmmIter_mem hupd_mem hx₀ (φ r)) i.1
  intro y' hy'
  have hg_cont : Tendsto (fun r ↦ g i y' (z r)) atTop (𝓝 (g i y' xInf)) := by
    have hcon : ContinuousOn (fun q : ∀ j, E j ↦ g i y' q) (Set.univ.pi X) :=
      (hbm.continuousOn i).comp (continuous_const.prodMk continuous_id).continuousOn
        fun q hq ↦ ⟨hy', hq⟩
    exact (hcon.continuousWithinAt hxInf_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hpart
        (Eventually.of_forall hz_mem))
  have hineq : ∀ r, g i y' (z r) ≤
      f (bmmPartialCycle update (i.1 + 1) (bmmIter update x₀ (φ r))) := by
    intro r
    have h1 : g i y' (z r) ≤ g i (update i (z r)) (z r) :=
      (hupd i (z r) (hz_mem r)).2 hy'
    have h2 : g i (update i (z r)) (z r) ≤ f (Function.update (z r) i (update i (z r))) :=
      hbm.minorize i (z r) (hz_mem r) (update i (z r)) (hupd_mem i (z r) (hz_mem r))
    have h3 : Function.update (z r) i (update i (z r)) =
        bmmPartialCycle update (i.1 + 1) (bmmIter update x₀ (φ r)) := by
      simpa [z] using (bmmPartialCycle_succ_of_lt update i.isLt (bmmIter update x₀ (φ r))).symm
    exact h1.trans (h3 ▸ h2)
  calc
    g i y' xInf ≤ f xInf := le_of_tendsto_of_tendsto hg_cont hobj_part (Eventually.of_forall hineq)
    _ = g i (xInf i) xInf := (hbm.touch i xInf hxInf_mem).symm

private theorem tendsto_bmmPartialCycle_succ_of_unique_cluster
    {m : ℕ} {E : Fin m → Type*} [∀ j, TopologicalSpace (E j)]
    {X : ∀ j, Set (E j)} (hclosed : ∀ j, IsClosed (X j))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xInf : ∀ j, E j}
    (hlim : Tendsto (fun r ↦ bmmIter update x₀ (φ r)) atTop (𝓝 xInf))
    {k : ℕ} (hk : k < m)
    (hpart : Tendsto (fun r ↦ bmmPartialCycle update k (bmmIter update x₀ (φ r)))
      atTop (𝓝 xInf))
    (hcl_ex : ∃ K : Set (E ⟨k, hk⟩), IsCompact K ∧ K ⊆ X ⟨k, hk⟩ ∧
      ∀ r, update ⟨k, hk⟩ (bmmPartialCycle update k (bmmIter update x₀ (φ r))) ∈ K)
    (huniq : ∀ y₁ ∈ X ⟨k, hk⟩, ∀ y₂ ∈ X ⟨k, hk⟩,
      IsMaxOn (fun y ↦ g ⟨k, hk⟩ y xInf) (X ⟨k, hk⟩) y₁ →
      IsMaxOn (fun y ↦ g ⟨k, hk⟩ y xInf) (X ⟨k, hk⟩) y₂ → y₁ = y₂) :
    Tendsto (fun r ↦ bmmPartialCycle update (k + 1) (bmmIter update x₀ (φ r)))
      atTop (𝓝 xInf) := by
  let i : Fin m := ⟨k, hk⟩
  have hupd_mem : ∀ j, ∀ z ∈ Set.univ.pi X, update j z ∈ X j :=
    fun j z hz ↦ (hupd j z hz).1
  have hxInf_cl : MapClusterPt xInf atTop (bmmIter update x₀) :=
    mapClusterPt_of_tendsto_comp hφ hlim
  have hxInf_mem : xInf ∈ Set.univ.pi X :=
    (isClosed_set_pi fun j _ ↦ hclosed j).mem_of_mapClusterPt hxInf_cl
      (Eventually.of_forall (bmmIter_mem hupd_mem hx₀))
  have hxInf_max : IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) :=
    isMaxOn_surrogate_of_mapClusterPt_of_tendsto hclosed hbm hupd hx₀ hφ i hlim hpart
  let z : ℕ → ∀ j, E j := fun r ↦ bmmPartialCycle update k (bmmIter update x₀ (φ r))
  let y : ℕ → E i := fun r ↦ update i (z r)
  have hz_mem : ∀ r, z r ∈ Set.univ.pi X := fun r ↦
    bmmPartialCycle_mem hupd_mem (bmmIter_mem hupd_mem hx₀ (φ r)) k
  have hy_mem : ∀ r, y r ∈ X i := fun r ↦ hupd_mem i (z r) (hz_mem r)
  obtain ⟨K, hK_comp, hK_sub, hy_K⟩ := hcl_ex
  have hy_lim : Tendsto y atTop (𝓝 (xInf i)) := by
    refine hK_comp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hy_K) ?_
    intro yStar hyStar_K hyStar_cl
    have hyStar_mem : yStar ∈ X i := hK_sub hyStar_K
    have hyStar_max : IsMaxOn (fun y' ↦ g i y' xInf) (X i) yStar :=
      isMaxOn_of_tendsto_of_mapClusterPt i (hbm.continuousOn i) hz_mem hxInf_mem hpart
        hy_mem (fun r ↦ (hupd i (z r) (hz_mem r)).2) hyStar_mem hyStar_cl
    exact huniq yStar hyStar_mem (xInf i) (hxInf_mem i trivial) hyStar_max hxInf_max
  simp_rw [bmmPartialCycle_succ_of_lt update hk]
  rw [tendsto_pi_nhds]
  intro j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    simpa [y, z] using hy_lim
  · simp only [Function.update_of_ne hj]
    exact (continuous_apply j).tendsto xInf |>.comp hpart

/-- Prefix-uniqueness subsequence theorem for `m`-block BMM: if `bmmIter update x₀ (φ r) → xInf`,
all blocks `X j` are closed, and every non-final block `i` (`i.1 + 1 < m`) is compact with a
unique surrogate maximizer at `xInf`, then **all** `m` blocks (including the final block `m - 1`)
satisfy `IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)`. -/
theorem isMaxOn_surrogate_of_prefix_unique_of_tendsto
    {m : ℕ} {E : Fin m → Type*} [∀ j, TopologicalSpace (E j)]
    {X : ∀ j, Set (E j)} (hclosed : ∀ j, IsClosed (X j))
    (hcomp : ∀ i : Fin m, i.1 + 1 < m → IsCompact (X i))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xInf : ∀ j, E j}
    (hlim : Tendsto (fun r ↦ bmmIter update x₀ (φ r)) atTop (𝓝 xInf))
    (huniq : ∀ i : Fin m, i.1 + 1 < m → ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₁ →
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₂ → y₁ = y₂) :
    ∀ i : Fin m, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) := by
  have hupd_mem : ∀ j, ∀ z ∈ Set.univ.pi X, update j z ∈ X j :=
    fun j z hz ↦ (hupd j z hz).1
  have hpart : ∀ k < m,
      Tendsto (fun r ↦ bmmPartialCycle update k (bmmIter update x₀ (φ r))) atTop (𝓝 xInf) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hlim
    | succ r ih =>
      intro hr1
      have hr : r < m := Nat.lt_of_succ_lt hr1
      refine tendsto_bmmPartialCycle_succ_of_unique_cluster hclosed hbm hupd hx₀ hφ hlim
        hr (ih hr) ⟨X ⟨r, hr⟩, hcomp ⟨r, hr⟩ hr1, Subset.rfl, fun s ↦ ?_⟩ (huniq ⟨r, hr⟩ hr1)
      exact hupd_mem ⟨r, hr⟩ _ (bmmPartialCycle_mem hupd_mem (bmmIter_mem hupd_mem hx₀ (φ s)) r)
  intro i
  exact isMaxOn_surrogate_of_mapClusterPt_of_tendsto hclosed hbm hupd hx₀ hφ i hlim
    (hpart i.1 i.isLt)

/-- Prefix-uniqueness cluster-point theorem for `m`-block BMM: if `xInf` is a cluster point of
`bmmIter update x₀`, all blocks `X j` are closed, and every non-final block `i` (`i.1 + 1 < m`)
is compact with a unique surrogate maximizer at `xInf`, then **all** `m` blocks satisfy
`IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)`. -/
theorem isMaxOn_surrogate_of_prefix_unique
    {m : ℕ} {E : Fin m → Type*} [∀ j, TopologicalSpace (E j)]
    [∀ j, FirstCountableTopology (E j)]
    {X : ∀ j, Set (E j)} (hclosed : ∀ j, IsClosed (X j))
    (hcomp : ∀ i : Fin m, i.1 + 1 < m → IsCompact (X i))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {xInf : ∀ j, E j} (hxInf : MapClusterPt xInf atTop (bmmIter update x₀))
    (huniq : ∀ i : Fin m, i.1 + 1 < m → ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₁ →
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₂ → y₁ = y₂) :
    ∀ i : Fin m, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) := by
  obtain ⟨φ, hφ, hlim⟩ := hxInf.tendsto_subseq
  exact isMaxOn_surrogate_of_prefix_unique_of_tendsto hclosed hcomp hbm hupd hx₀
    hφ.tendsto_atTop hlim huniq

/-- Finite-dimensional closed-and-bounded cluster-point surrogate optimality theorem: if each
`E j` is a finite-dimensional real normed space, each `X j` is closed, `bmmIter update x₀ (φ r) →
xInf`, and for every non-final block `i` (`i.1 + 1 < m`) the inner subsequence
`r ↦ bmmPartialCycle update (i.1 + 1) (bmmIter update x₀ (φ r)) i` is bounded with a unique
surrogate maximizer at `xInf`, then `IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)` holds for
every block `i : Fin m`. -/
theorem isMaxOn_surrogate_of_closed_bounded
    {m : ℕ} {E : Fin m → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)]
    {X : ∀ j, Set (E j)} (hclosed : ∀ j, IsClosed (X j))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xInf : ∀ j, E j}
    (hlim : Tendsto (fun r ↦ bmmIter update x₀ (φ r)) atTop (𝓝 xInf))
    (hbdd : ∀ i : Fin m, i.1 + 1 < m →
      Bornology.IsBounded
        (range fun r ↦ bmmPartialCycle update (i.1 + 1) (bmmIter update x₀ (φ r)) i))
    (huniq : ∀ i : Fin m, i.1 + 1 < m → ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₁ →
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₂ → y₁ = y₂) :
    ∀ i : Fin m, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) := by
  have hupd_mem : ∀ j, ∀ z ∈ Set.univ.pi X, update j z ∈ X j :=
    fun j z hz ↦ (hupd j z hz).1
  have hpart : ∀ k < m,
      Tendsto (fun r ↦ bmmPartialCycle update k (bmmIter update x₀ (φ r))) atTop (𝓝 xInf) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hlim
    | succ r ih =>
      intro hr1
      have hr : r < m := Nat.lt_of_succ_lt hr1
      let i : Fin m := ⟨r, hr⟩
      let y : ℕ → E i := fun s ↦ update i (bmmPartialCycle update r (bmmIter update x₀ (φ s)))
      have hy_eq : y = fun s ↦ bmmPartialCycle update (r + 1) (bmmIter update x₀ (φ s)) i := by
        ext s
        rw [bmmPartialCycle_succ_of_lt update hr, Function.update_self]
      have hy_mem : ∀ s, y s ∈ X i := fun s ↦
        hupd_mem i _ (bmmPartialCycle_mem hupd_mem (bmmIter_mem hupd_mem hx₀ (φ s)) r)
      have hy_bdd : Bornology.IsBounded (range y) := hy_eq ▸ hbdd i hr1
      have hK_comp : IsCompact (closure (range y)) := hy_bdd.isCompact_closure
      have hK_sub : closure (range y) ⊆ X i :=
        (hclosed i).closure_subset_iff.mpr (range_subset_iff.mpr hy_mem)
      refine tendsto_bmmPartialCycle_succ_of_unique_cluster hclosed hbm hupd hx₀ hφ hlim
        hr (ih hr) ⟨closure (range y), hK_comp, hK_sub, fun s ↦ subset_closure ⟨s, rfl⟩⟩
        (huniq i hr1)
  intro i
  exact isMaxOn_surrogate_of_mapClusterPt_of_tendsto hclosed hbm hupd hx₀ hφ i hlim
    (hpart i.1 i.isLt)

/-- Subsequence version of two-block surrogate optimality without requiring first-countability.
For `m = 2`, if `bmmIter update x₀ (φ r) → xInf`, `X 0` is compact, `X 1` is closed, and block `0`
has at most one maximizer of `y ↦ g 0 y xInf` on `X 0`, then both blocks `0` and `1` satisfy
`IsMaxOn` at `xInf`. -/
theorem isMaxOn_surrogate_of_twoBlock_of_tendsto
    {E : Fin 2 → Type*} [∀ j, TopologicalSpace (E j)] [T2Space (E 0)]
    {X : ∀ j, Set (E j)} (hcomp0 : IsCompact (X 0)) (hclosed1 : IsClosed (X 1))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin 2, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xInf : ∀ j, E j}
    (hlim : Tendsto (fun r ↦ bmmIter update x₀ (φ r)) atTop (𝓝 xInf))
    (huniq : ∀ y₁ ∈ X 0, ∀ y₂ ∈ X 0,
      IsMaxOn (fun y ↦ g 0 y xInf) (X 0) y₁ →
      IsMaxOn (fun y ↦ g 0 y xInf) (X 0) y₂ → y₁ = y₂) :
    ∀ i : Fin 2, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) := by
  have hclosed : ∀ j : Fin 2, IsClosed (X j) := fun j ↦ by
    fin_cases j
    · exact hcomp0.isClosed
    · exact hclosed1
  have hcomp : ∀ i : Fin 2, i.1 + 1 < 2 → IsCompact (X i) := fun i hi ↦ by
    fin_cases i
    · exact hcomp0
    · exact absurd hi (by decide)
  refine isMaxOn_surrogate_of_prefix_unique_of_tendsto hclosed hcomp hbm hupd hx₀ hφ hlim ?_
  intro i hi
  fin_cases i
  · exact huniq
  · exact absurd hi (by decide)

/-- Two-block BMM surrogate optimality theorem: for `m = 2`, if block `0` is compact with a
unique maximizer of `y ↦ g 0 y xInf` on `X 0` at cluster point `xInf` and block `1` is closed,
then both blocks `0` and `1` satisfy `IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)`
unconditionally on block `1`. -/
theorem isMaxOn_surrogate_of_twoBlock
    {E : Fin 2 → Type*} [∀ j, TopologicalSpace (E j)] [T2Space (E 0)]
    [∀ j, FirstCountableTopology (E j)]
    {X : ∀ j, Set (E j)} (hcomp0 : IsCompact (X 0)) (hclosed1 : IsClosed (X 1))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin 2, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {xInf : ∀ j, E j} (hxInf : MapClusterPt xInf atTop (bmmIter update x₀))
    (huniq : ∀ y₁ ∈ X 0, ∀ y₂ ∈ X 0,
      IsMaxOn (fun y ↦ g 0 y xInf) (X 0) y₁ →
      IsMaxOn (fun y ↦ g 0 y xInf) (X 0) y₂ → y₁ = y₂) :
    ∀ i : Fin 2, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) := by
  obtain ⟨φ, hφ, hlim⟩ := hxInf.tendsto_subseq
  exact isMaxOn_surrogate_of_twoBlock_of_tendsto hcomp0 hclosed1 hbm hupd hx₀
    hφ.tendsto_atTop hlim huniq

/-- Subsequence version of general `m`-block surrogate optimality under unique block maximizers.
-/
theorem isMaxOn_surrogate_of_unique_maximizer_of_tendsto
    {m : ℕ} {E : Fin m → Type*} [∀ j, TopologicalSpace (E j)] [∀ j, T2Space (E j)]
    {X : ∀ j, Set (E j)} {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g) (hcomp : ∀ j, IsCompact (X j))
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xInf : ∀ j, E j}
    (hlim : Tendsto (fun r ↦ bmmIter update x₀ (φ r)) atTop (𝓝 xInf))
    (huniq : ∀ i : Fin m, ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₁ →
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₂ → y₁ = y₂) :
    ∀ i : Fin m, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) :=
  isMaxOn_surrogate_of_prefix_unique_of_tendsto (fun j ↦ (hcomp j).isClosed)
    (fun i _ ↦ hcomp i) hbm hupd hx₀ hφ hlim (fun i _ ↦ huniq i)

/-- General `m`-block BMM surrogate optimality theorem: if every block `i` has a unique
maximizer of `y ↦ g i y xInf` on `X i` at cluster point `xInf`, then every block satisfies
`IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)`. -/
theorem isMaxOn_surrogate_of_unique_maximizer
    {m : ℕ} {E : Fin m → Type*} [∀ j, TopologicalSpace (E j)] [∀ j, T2Space (E j)]
    [∀ j, FirstCountableTopology (E j)]
    {X : ∀ j, Set (E j)} {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g) (hcomp : ∀ j, IsCompact (X j))
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {xInf : ∀ j, E j} (hxInf : MapClusterPt xInf atTop (bmmIter update x₀))
    (huniq : ∀ i : Fin m, ∀ y₁ ∈ X i, ∀ y₂ ∈ X i,
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₁ →
      IsMaxOn (fun y ↦ g i y xInf) (X i) y₂ → y₁ = y₂) :
    ∀ i : Fin m, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) :=
  isMaxOn_surrogate_of_prefix_unique (fun j ↦ (hcomp j).isClosed)
    (fun i _ ↦ hcomp i) hbm hupd hx₀ hxInf (fun i _ ↦ huniq i)

/-- In metric spaces, every partial BMM sweep `bmmPartialCycle update k x` lies within distance
`dist (bmmCycle update x) x` of `x`. -/
theorem dist_bmmPartialCycle_le {m : ℕ} {E : Fin m → Type*} [∀ j, MetricSpace (E j)]
    (update : ∀ j : Fin m, (∀ l, E l) → E j) (k : ℕ) (x : ∀ j, E j) :
    dist (bmmPartialCycle update k x) x ≤ dist (bmmCycle update x) x := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  rcases bmmPartialCycle_apply_eq_or update x k j with h | h
  · simp [h]
  · rw [h]
    exact dist_le_pi_dist _ _ j

/-- Metric-space BMM surrogate optimality without uniqueness: if each `X j` is closed,
`bmmIter update x₀ (φ r) → xInf`, and successive outer step lengths
`dist (bmmIter update x₀ (φ r + 1)) (bmmIter update x₀ (φ r))` vanish as `r → ∞`, then
`IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)` holds for every block `i : Fin m`. -/
theorem isMaxOn_surrogate_of_tendsto_succ
    {m : ℕ} {E : Fin m → Type*} [∀ j, MetricSpace (E j)]
    {X : ∀ j, Set (E j)} (hclosed : ∀ j, IsClosed (X j))
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → (∀ l, E l) → ℝ}
    (hbm : IsBlockMinorizer X f g)
    {update : ∀ j : Fin m, (∀ l, E l) → E j}
    (hupd : ∀ j, ∀ x ∈ Set.univ.pi X,
      update j x ∈ X j ∧ IsMaxOn (fun y ↦ g j y x) (X j) (update j x))
    {x₀ : ∀ j, E j} (hx₀ : x₀ ∈ Set.univ.pi X)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xInf : ∀ j, E j}
    (hlim : Tendsto (fun r ↦ bmmIter update x₀ (φ r)) atTop (𝓝 xInf))
    (hsucc : Tendsto
      (fun r ↦ dist (bmmIter update x₀ (φ r + 1)) (bmmIter update x₀ (φ r)))
      atTop (𝓝 0)) :
    ∀ i : Fin m, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i) := by
  intro i
  refine isMaxOn_surrogate_of_mapClusterPt_of_tendsto hclosed hbm hupd hx₀ hφ i hlim ?_
  rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun r ↦ ?_) (by simpa using hsucc.add hlim)
  calc
    dist (bmmPartialCycle update i.1 (bmmIter update x₀ (φ r))) xInf
      ≤ dist (bmmPartialCycle update i.1 (bmmIter update x₀ (φ r))) (bmmIter update x₀ (φ r)) +
          dist (bmmIter update x₀ (φ r)) xInf := dist_triangle _ _ _
    _ ≤ dist (bmmCycle update (bmmIter update x₀ (φ r))) (bmmIter update x₀ (φ r)) +
          dist (bmmIter update x₀ (φ r)) xInf :=
        add_le_add (dist_bmmPartialCycle_le update i.1 (bmmIter update x₀ (φ r))) le_rfl
    _ = dist (bmmIter update x₀ (φ r + 1)) (bmmIter update x₀ (φ r)) +
          dist (bmmIter update x₀ (φ r)) xInf := by rw [bmmIter_succ]

end LimitPointOptimality

section FirstOrderStationarity

/-! ### First-order variational inequality and Bouligand tangent cone stationarity -/

/-- Bouligand positive tangent cone stationarity for a surrogate maximizer: if `x₀` maximizes
`h` over `S` and `h` has Fréchet derivative `f'` within `S` at `x₀`, then `f' d ≤ 0` for all
directions `d` in the positive tangent cone `tangentConeAt ℝ≥0 S x₀`. -/
theorem posTangentCone_deriv_nonpos_of_isMaxOn_surrogate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {h : E → ℝ} {x₀ : E} {f' : E →L[ℝ] ℝ}
    (hmax : IsMaxOn h S x₀) (hf' : HasFDerivWithinAt h f' S x₀) :
    ∀ d ∈ tangentConeAt ℝ≥0 S x₀, f' d ≤ 0 := by
  intro d hd
  obtain ⟨α, l, hl, c, v, hv₀, hvs, hcv⟩ := exists_fun_of_mem_tangentConeAt hd
  have hxv : Tendsto (fun n ↦ x₀ + v n) l (𝓝[S] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hv₀, hvs⟩
  have heps : ∀ ε : ℝ, 0 < ε → f' d ≤ ε * ‖d‖ := by
    intro ε hε
    have hbound : ∀ᶠ n in l, ‖h (x₀ + v n) - h x₀ - f' (v n)‖ ≤ ε * ‖v n‖ := by
      filter_upwards [hxv.eventually (hf'.isLittleO.bound hε)] with n hn
      simpa [add_sub_cancel_left] using hn
    have hineq : ∀ᶠ n in l, f' ((c n : ℝ) • v n) ≤ ε * ‖(c n : ℝ) • v n‖ := by
      filter_upwards [hbound, hvs] with n hn hmem
      have hdiff : h (x₀ + v n) - h x₀ ≤ 0 := sub_nonpos.mpr (hmax hmem)
      have habs : -(h (x₀ + v n) - h x₀ - f' (v n)) ≤ ε * ‖v n‖ :=
        (neg_le_abs _).trans (Real.norm_eq_abs _ ▸ hn)
      have hv_le : f' (v n) ≤ ε * ‖v n‖ := by linarith
      have hc0 : (0 : ℝ) ≤ c n := NNReal.coe_nonneg (c n)
      rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc0]
      nlinarith
    exact le_of_tendsto_of_tendsto ((f'.continuous.tendsto d).comp hcv)
      ((continuous_const.mul continuous_norm).tendsto d |>.comp hcv) hineq
  by_contra! hpos
  have hε : 0 < f' d / (2 * (‖d‖ + 1)) := by positivity
  have hle := heps _ hε
  have hmul : f' d / (2 * (‖d‖ + 1)) * ‖d‖ ≤ f' d / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg d]
  linarith

/-- First-order variational inequality for a surrogate maximizer on a convex set `S`: if `S` is
convex, `x₀ ∈ S` maximizes `h` over `S`, and `h` has Fréchet derivative `f'` within `S` at `x₀`,
then `f' (y - x₀) ≤ 0` for all `y ∈ S`. -/
theorem variationalIneq_of_isMaxOn_surrogate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {h : E → ℝ} {x₀ : E} {f' : E →L[ℝ] ℝ}
    (hx₀ : x₀ ∈ S) (hmax : IsMaxOn h S x₀) (hf' : HasFDerivWithinAt h f' S x₀)
    {y : E} (hy : y ∈ S) :
    f' (y - x₀) ≤ 0 :=
  posTangentCone_deriv_nonpos_of_isMaxOn_surrogate hmax hf' (y - x₀)
    (sub_mem_posTangentConeAt_of_openSegment_subset (hS.openSegment_subset hx₀ hy))

/-- Inner-product gradient variational inequality: on a real inner-product space `E`, if `f'` is
represented by gradient vector `grad : E` via `InnerProductSpace.toDual ℝ E grad`, then
`f' (y - x₀) ≤ 0` reads `⟪grad, y - x₀⟫_ℝ ≤ 0`. -/
theorem inner_grad_nonpos_of_isMaxOn_surrogate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {S : Set E} (hS : Convex ℝ S) {h : E → ℝ} {x₀ grad : E}
    (hx₀ : x₀ ∈ S) (hmax : IsMaxOn h S x₀)
    (hf' : HasFDerivWithinAt h (InnerProductSpace.toDual ℝ E grad) S x₀)
    {y : E} (hy : y ∈ S) :
    ⟪grad, y - x₀⟫_ℝ ≤ 0 := by
  simpa using variationalIneq_of_isMaxOn_surrogate hS hx₀ hmax hf' hy

/-- First-order block variational inequality directly from `IsRegularBlockMinorizer`: if each
`X i` is convex, `g` is a regular block minorizer for `f`, `xInf ∈ Set.univ.pi X` is blockwise
surrogate optimal, and `f` has Fréchet derivative `f'` within `Set.univ.pi X` at `xInf`, then
`f' (Pi.single i (y_i - xInf i)) ≤ 0` for all `y_i ∈ X i`, without assuming differentiability of
the surrogates `g i`. -/
theorem variationalIneq_of_isRegularBlockMinorizer
    {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    {f : (∀ i, E i) → ℝ} {g : ∀ i, E i → (∀ j, E j) → ℝ}
    (hreg : IsRegularBlockMinorizer X f g)
    {xInf : ∀ i, E i} (hxInf : xInf ∈ Set.univ.pi X)
    (hmax : ∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i))
    {f' : (∀ i, E i) →L[ℝ] ℝ} (hf' : HasFDerivWithinAt f f' (Set.univ.pi X) xInf)
    (i : Fin m) {yi : E i} (hyi : yi ∈ X i) :
    f' (Pi.single i (yi - xInf i)) ≤ 0 := by
  let d : E i := yi - xInf i
  have hray : ∀ᶠ t : ℝ in 𝓝[>] 0, xInf i + t • d ∈ X i := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hcomb : (1 - t) • xInf i + t • yi ∈ X i :=
      (hX i) (hxInf i trivial) hyi (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    convert hcomb using 1
    simp only [d, smul_sub, sub_smul, one_smul]; abel
  obtain ⟨L, hLg, hLf⟩ := hreg.directionalDeriv_eq i xInf hxInf d hray
  have hsingle : HasFDerivWithinAt (fun y : E i ↦ f (Function.update xInf i y))
      (f'.comp (ContinuousLinearMap.single ℝ E i)) (X i) (xInf i) := by
    have hupd : HasFDerivWithinAt (fun y : E i ↦ Function.update xInf i y)
        (ContinuousLinearMap.single ℝ E i) (X i) (xInf i) := by
      rw [hasFDerivWithinAt_iff_isLittleO]
      have hzero : ∀ y : E i,
          Function.update xInf i y - Function.update xInf i (xInf i) -
            ContinuousLinearMap.single ℝ E i (y - xInf i) = 0 := by
        intro y
        ext j
        by_cases hji : j = i
        · subst hji; simp [ContinuousLinearMap.single_apply]
        · simp [ContinuousLinearMap.single_apply, hji]
      simp_rw [hzero]
      exact Asymptotics.isLittleO_zero _ _
    have hmaps : MapsTo (fun y : E i ↦ Function.update xInf i y) (X i) (Set.univ.pi X) := by
      intro y hy j _
      dsimp only
      by_cases hji : j = i
      · subst hji; simpa using hy
      · rw [Function.update_of_ne hji]; exact hxInf j trivial
    have hf'_at : HasFDerivWithinAt f f' (Set.univ.pi X) (Function.update xInf i (xInf i)) := by
      rwa [Function.update_eq_self]
    exact hf'_at.comp (xInf i) hupd hmaps
  have hf_dir : Tendsto
      (fun t : ℝ ↦ (f (Function.update xInf i (xInf i + t • d)) - f xInf) / t)
      (𝓝[>] 0) (𝓝 (f' (Pi.single i d))) := by
    have h0 : Tendsto (fun t : ℝ ↦ t • d) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_smul] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := d)))
    have hxv : Tendsto (fun t : ℝ ↦ xInf i + t • d) (𝓝[>] 0) (𝓝[X i] (xInf i)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add h0, hray⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hd0 : d = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp [hd0, hε]
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hε' : 0 < ε / (2 * ‖d‖) := by positivity
      filter_upwards [self_mem_nhdsWithin, hxv.eventually (hsingle.isLittleO.bound hε')]
        with t ht hbound
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [Real.dist_eq]
      have hsub : (f (Function.update xInf i (xInf i + t • d)) - f xInf) / t -
          f' (Pi.single i d) =
          (f (Function.update xInf i (xInf i + t • d)) - f (Function.update xInf i (xInf i)) -
            (f'.comp (ContinuousLinearMap.single ℝ E i)) (t • d)) / t := by
        rw [Function.update_eq_self, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.single_apply, Pi.single_smul, map_smul, smul_eq_mul]
        field_simp [ht_pos.ne']
      rw [hsub, abs_div, abs_of_pos ht_pos]
      have hb : |f (Function.update xInf i (xInf i + t • d)) -
          f (Function.update xInf i (xInf i)) -
          (f'.comp (ContinuousLinearMap.single ℝ E i)) (t • d)| ≤
          ε / (2 * ‖d‖) * (t * ‖d‖) := by
        simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] using hbound
      have hdiv : ε / (2 * ‖d‖) * (t * ‖d‖) / t = ε / 2 := by
        field_simp [ht_pos.ne', hd_pos.ne']
      exact (div_le_div_of_nonneg_right hb ht_pos.le).trans_lt (by linarith)
  have hL_eq : L = f' (Pi.single i d) := tendsto_nhds_unique hLf hf_dir
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0, (g i (xInf i + t • d) xInf - g i (xInf i) xInf) / t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, hray] with t ht hmem
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax i hmem)) (mem_Ioi.mp ht).le
  rw [← hL_eq]
  exact le_of_tendsto hLg hnonpos

/-- Product-space first-order variational inequality directly from `IsRegularBlockMinorizer`:
under convexity of each `X i` and within-set Fréchet differentiability of `f`, any blockwise
surrogate maximizer `xInf ∈ Set.univ.pi X` satisfies `f' (y - xInf) ≤ 0` for all
`y ∈ Set.univ.pi X`. -/
theorem product_variationalIneq_of_isRegularBlockMinorizer
    {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    {f : (∀ i, E i) → ℝ} {g : ∀ i, E i → (∀ j, E j) → ℝ}
    (hreg : IsRegularBlockMinorizer X f g)
    {xInf : ∀ i, E i} (hxInf : xInf ∈ Set.univ.pi X)
    (hmax : ∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i))
    {f' : (∀ i, E i) →L[ℝ] ℝ} (hf' : HasFDerivWithinAt f f' (Set.univ.pi X) xInf)
    {y : ∀ i, E i} (hy : y ∈ Set.univ.pi X) :
    f' (y - xInf) ≤ 0 := by
  calc
    f' (y - xInf) = f' (∑ i : Fin m, Pi.single i (y i - xInf i)) := by
      rw [← Finset.univ_sum_single (y - xInf)]; rfl
    _ = ∑ i : Fin m, f' (Pi.single i (y i - xInf i)) := map_sum f' _ _
    _ ≤ 0 := Finset.sum_nonpos fun i _ ↦
      variationalIneq_of_isRegularBlockMinorizer hX hreg hxInf hmax hf' i (hy i trivial)

/-- Product-space Bouligand positive tangent cone stationarity: if `xInf` is blockwise surrogate
optimal (`∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i)`) and each block surrogate
`y ↦ g i y xInf` has Fréchet derivative `f'.comp (ContinuousLinearMap.single ℝ E i)` within
`X i` at `xInf i`, then `f' d ≤ 0` for every product direction `d` satisfying
`∀ i, d i ∈ tangentConeAt ℝ≥0 (X i) (xInf i)`. -/
theorem product_posTangentCone_deriv_nonpos
    {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {g : ∀ i, E i → (∀ j, E j) → ℝ}
    {xInf : ∀ i, E i} {f' : (∀ i, E i) →L[ℝ] ℝ}
    (hmax : ∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i))
    (hg' : ∀ i, HasFDerivWithinAt (fun y ↦ g i y xInf)
      (f'.comp (ContinuousLinearMap.single ℝ E i)) (X i) (xInf i))
    {d : ∀ i, E i} (hd : ∀ i, d i ∈ tangentConeAt ℝ≥0 (X i) (xInf i)) :
    f' d ≤ 0 := by
  have hcoord : ∀ i, f' (Pi.single i (d i)) ≤ 0 := fun i ↦ by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] using
      posTangentCone_deriv_nonpos_of_isMaxOn_surrogate (hmax i) (hg' i) (d i) (hd i)
  calc
    f' d = f' (∑ i : Fin m, Pi.single i (d i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i : Fin m, f' (Pi.single i (d i)) := map_sum f' _ _
    _ ≤ 0 := Finset.sum_nonpos fun i _ ↦ hcoord i

/-- Every coordinate projection of a tangent vector in `tangentConeAt R (Set.univ.pi X) x` lies in
`tangentConeAt R (X i) (x i)`. -/
theorem tangentConeAt_univ_pi_subset {R : Type*} {m : ℕ} {E : Fin m → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, SMul R (E i)] [∀ i, TopologicalSpace (E i)]
    {X : ∀ i, Set (E i)} {x : ∀ i, E i} {d : ∀ i, E i}
    (hd : d ∈ tangentConeAt R (Set.univ.pi X) x) (i : Fin m) :
    d i ∈ tangentConeAt R (X i) (x i) := by
  obtain ⟨α, l, hl, c, v, hv₀, hvs, hcv⟩ := exists_fun_of_mem_tangentConeAt hd
  exact mem_tangentConeAt_of_seq l c (fun n ↦ v n i)
    (by simpa [Function.comp_def] using (continuous_apply i).tendsto _ |>.comp hv₀)
    (hvs.mono fun _ hn ↦ hn i trivial)
    (by simpa [Function.comp_def] using (continuous_apply i).tendsto _ |>.comp hcv)

/-- Bouligand positive tangent cone stationarity on the full product set `Set.univ.pi X`: if `xInf`
is blockwise surrogate optimal and each block surrogate has Fréchet derivative
`f'.comp (ContinuousLinearMap.single ℝ E i)` within `X i` at `xInf i`, then `f' d ≤ 0` for all
directions `d ∈ tangentConeAt ℝ≥0 (Set.univ.pi X) xInf`. -/
theorem univ_pi_posTangentCone_deriv_nonpos
    {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {g : ∀ i, E i → (∀ j, E j) → ℝ}
    {xInf : ∀ i, E i} {f' : (∀ i, E i) →L[ℝ] ℝ}
    (hmax : ∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i))
    (hg' : ∀ i, HasFDerivWithinAt (fun y ↦ g i y xInf)
      (f'.comp (ContinuousLinearMap.single ℝ E i)) (X i) (xInf i))
    {d : ∀ i, E i} (hd : d ∈ tangentConeAt ℝ≥0 (Set.univ.pi X) xInf) :
    f' d ≤ 0 :=
  product_posTangentCone_deriv_nonpos hmax hg' (tangentConeAt_univ_pi_subset hd)

/-- Bouligand positive tangent cone stationarity for `f` when `f` has Fréchet derivative `f'`
within `Set.univ.pi X` at `xInf` and each block surrogate `y ↦ g i y xInf` has matching partial
Fréchet derivative `gi' = f'.comp (ContinuousLinearMap.single ℝ E i)` within `X i` at `xInf i`. -/
theorem posTangentCone_deriv_nonpos_of_hasFDerivWithinAt_eq
    {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ} {xInf : ∀ i, E i}
    {f' : (∀ i, E i) →L[ℝ] ℝ} (_hf' : HasFDerivWithinAt f f' (Set.univ.pi X) xInf)
    (hmax : ∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i))
    {gi' : ∀ i, E i →L[ℝ] ℝ}
    (hgi' : ∀ i, HasFDerivWithinAt (fun y ↦ g i y xInf) (gi' i) (X i) (xInf i))
    (heq : ∀ i, gi' i = f'.comp (ContinuousLinearMap.single ℝ E i))
    {d : ∀ i, E i} (hd : d ∈ tangentConeAt ℝ≥0 (Set.univ.pi X) xInf) :
    f' d ≤ 0 :=
  univ_pi_posTangentCone_deriv_nonpos hmax (fun i ↦ heq i ▸ hgi' i) hd

/-- Bouligand positive tangent cone stationarity deduced directly from `IsRegularBlockMinorizer`
at an interior point `∀ i, xInf i ∈ interior (X i)`: regularity automatically forces
`D_{y_i} g_i(xInf i, xInf) = D_{x_i} f(xInf)`, yielding `f' d ≤ 0` for all `d`. -/
theorem posTangentCone_deriv_nonpos_of_isRegularBlockMinorizer_interior
    {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}
    {g : ∀ i, E i → (∀ j, E j) → ℝ}
    (hreg : IsRegularBlockMinorizer X f g)
    {xInf : ∀ i, E i} (hxInf : xInf ∈ Set.univ.pi X)
    (hint : ∀ i, xInf i ∈ interior (X i))
    (hmax : ∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i))
    {f' : (∀ i, E i) →L[ℝ] ℝ} (hf' : HasFDerivAt f f' xInf)
    {gi' : ∀ i, E i →L[ℝ] ℝ}
    (hgi' : ∀ i, HasFDerivAt (fun y ↦ g i y xInf) (gi' i) (xInf i))
    {d : ∀ i, E i} (hd : d ∈ tangentConeAt ℝ≥0 (Set.univ.pi X) xInf) :
    f' d ≤ 0 :=
  posTangentCone_deriv_nonpos_of_hasFDerivWithinAt_eq hf'.hasFDerivWithinAt hmax
    (fun i ↦ (hgi' i).hasFDerivWithinAt)
    (fun i ↦ hreg.hasFDerivAt_eq_of_mem_interior hxInf i (hint i) hf' (hgi' i)) hd

/-- Product-space first-order variational inequality on convex feasible blocks: if each `X i` is
convex, `xInf ∈ Set.univ.pi X` is blockwise surrogate optimal, and each block surrogate
`y ↦ g i y xInf` has Fréchet derivative `f'.comp (ContinuousLinearMap.single ℝ E i)` within
`X i` at `xInf i`, then `f' (y - xInf) ≤ 0` for all `y ∈ Set.univ.pi X`. -/
theorem product_variationalIneq_of_isMaxOn_surrogate
    {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    {g : ∀ i, E i → (∀ j, E j) → ℝ}
    {xInf : ∀ i, E i} {f' : (∀ i, E i) →L[ℝ] ℝ}
    (hxInf : xInf ∈ Set.univ.pi X)
    (hmax : ∀ i, IsMaxOn (fun y ↦ g i y xInf) (X i) (xInf i))
    (hg' : ∀ i, HasFDerivWithinAt (fun y ↦ g i y xInf)
      (f'.comp (ContinuousLinearMap.single ℝ E i)) (X i) (xInf i))
    {y : ∀ i, E i} (hy : y ∈ Set.univ.pi X) :
    f' (y - xInf) ≤ 0 :=
  product_posTangentCone_deriv_nonpos hmax hg' fun i ↦
    sub_mem_posTangentConeAt_of_openSegment_subset
      ((hX i).openSegment_subset (hxInf i trivial) (hy i trivial))

end FirstOrderStationarity

section WitnessesAndCounterexamples

/-! ### Concrete two-block witness and three-block cycling counterexample -/

/-- Concrete convergence example for regular cyclic BMM on the coupled strictly concave two-block
quadratic program `f(x₁, x₂) = -(1/2)(x₁² + x₂² - x₁ x₂)` over `[-1, 1]^2` with proximal
minorizers `g_i(y_i, x) = f(y_i, x_{-i}) - (1/4)(y_i - x_i)^2`:
- `IsRegularBlockMinorizer X f g` holds,
- every block subproblem admits a unique maximizer on `[-1, 1]`,
- starting from `x₀ = (1, 1)`, the trajectory satisfies the explicit recurrences
  `x₁^{(t+1)} = (x₁^{(t)} + x₂^{(t)}) / 3` and `x₂^{(t+1)} = (x₁^{(t)} + 4 x₂^{(t)}) / 9`,
- `0 < x_i^{(t)} ≤ (2 / 3) ^ t` (so `max (x₁^{(t)}) (x₂^{(t)}) ≤ (2 / 3) ^ t`),
  `bmmIter update x₀ t → 0`, and `f (bmmIter update x₀ t) → f 0 = 0`,
- both blocks satisfy `IsMaxOn (fun y ↦ g i y 0) (X i) 0` and `HasFDerivAt f 0 0`. -/
theorem bmm_twoBlock_quadratic_witness :
    ∃ (X : ∀ _ : Fin 2, Set ℝ) (f : (Fin 2 → ℝ) → ℝ)
      (g : ∀ _ : Fin 2, ℝ → (Fin 2 → ℝ) → ℝ)
      (update : ∀ _ : Fin 2, (Fin 2 → ℝ) → ℝ) (x₀ : Fin 2 → ℝ),
      IsRegularBlockMinorizer X f g ∧
      (∀ i, IsCompact (X i)) ∧
      x₀ ∈ Set.univ.pi X ∧
      (∀ i, ∀ x ∈ Set.univ.pi X,
        update i x ∈ X i ∧ IsMaxOn (fun y ↦ g i y x) (X i) (update i x) ∧
        ∀ y ∈ X i, IsMaxOn (fun z ↦ g i z x) (X i) y → y = update i x) ∧
      f x₀ < f (bmmCycle update x₀) ∧
      (∀ t : ℕ,
        bmmIter update x₀ (t + 1) 0 = (bmmIter update x₀ t 0 + bmmIter update x₀ t 1) / 3 ∧
        bmmIter update x₀ (t + 1) 1 = (bmmIter update x₀ t 0 + 4 * bmmIter update x₀ t 1) / 9) ∧
      (∀ t : ℕ, (∀ i : Fin 2, 0 < bmmIter update x₀ t i) ∧
        max (bmmIter update x₀ t 0) (bmmIter update x₀ t 1) ≤ (2 / 3 : ℝ) ^ t) ∧
      Tendsto (bmmIter update x₀) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ f (bmmIter update x₀ t)) atTop (𝓝 (f 0)) ∧
      f 0 = 0 ∧
      (∀ i, IsMaxOn (fun y ↦ g i y 0) (X i) 0) ∧
      HasFDerivAt f (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (0 : Fin 2 → ℝ) := by
  let X : ∀ _ : Fin 2, Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 - x 0 * x 1)
  let g : ∀ _ : Fin 2, ℝ → (Fin 2 → ℝ) → ℝ := fun i y x ↦
    if i = 0 then f (Function.update x 0 y) - (1 / 4 : ℝ) * (y - x 0) ^ 2
    else f (Function.update x 1 y) - (1 / 4 : ℝ) * (y - x 1) ^ 2
  let update : ∀ _ : Fin 2, (Fin 2 → ℝ) → ℝ := fun i x ↦
    if i = 0 then (x 0 + x 1) / 3 else (x 0 + x 1) / 3
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hf_fderiv : ∀ x : Fin 2 → ℝ, HasFDerivAt f
      ((-(x 0 - (1 / 2 : ℝ) * x 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (-(x 1 - (1 / 2 : ℝ) * x 0)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
    intro x
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := x)
    have hp1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := x)
    have hcomp :=
      ((((hp0.pow 2).add (hp1.pow 2)).sub (hp0.mul hp1)).const_mul (-(1 / 2 : ℝ))).congr_fderiv
        (show _ = (-(x 0 - (1 / 2 : ℝ) * x 1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (-(x 1 - (1 / 2 : ℝ) * x 0)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 from by
          ext v
          simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          ring)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [f])
  have hbm : IsBlockMinorizer X f g := by
    refine ⟨fun i ↦ ?_, fun i x _ ↦ ?_, fun i x _ y _ ↦ ?_⟩
    · fin_cases i <;> dsimp
      · have h0 : (fun p : ℝ × (Fin 2 → ℝ) ↦ g 0 p.1 p.2) =
            fun p ↦ -(1 / 2 : ℝ) * (p.1 ^ 2 + p.2 1 ^ 2 - p.1 * p.2 1) -
              (1 / 4 : ℝ) * (p.1 - p.2 0) ^ 2 := by
          ext p; simp [g, f]
        rw [h0]; fun_prop
      · have h1 : (fun p : ℝ × (Fin 2 → ℝ) ↦ g 1 p.1 p.2) =
            fun p ↦ -(1 / 2 : ℝ) * (p.2 0 ^ 2 + p.1 ^ 2 - p.2 0 * p.1) -
              (1 / 4 : ℝ) * (p.1 - p.2 1) ^ 2 := by
          ext p; simp [g, f]
        rw [h1]; fun_prop
    · fin_cases i <;> simp [f, g]
    · fin_cases i <;> dsimp
      · have hg0 : g 0 y x = f (Function.update x 0 y) - (1 / 4 : ℝ) * (y - x 0) ^ 2 := rfl
        rw [hg0]
        nlinarith [sq_nonneg (y - x 0)]
      · have hg1 : g 1 y x = f (Function.update x 1 y) - (1 / 4 : ℝ) * (y - x 1) ^ 2 := rfl
        rw [hg1]
        nlinarith [sq_nonneg (y - x 1)]
  have hreg : IsRegularBlockMinorizer X f g := by
    refine IsRegularBlockMinorizer.of_hasFDerivWithinAt hbm fun x _ ↦ ?_
    refine ⟨_, (hf_fderiv x).hasFDerivWithinAt, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · have hid : HasFDerivAt (fun t : ℝ ↦ t) (ContinuousLinearMap.id ℝ ℝ) (x 0) :=
        hasFDerivAt_id (x 0)
      have hc0 : HasFDerivAt (fun _ : ℝ ↦ x 0) (0 : ℝ →L[ℝ] ℝ) (x 0) :=
        hasFDerivAt_const (x 0) (x 0)
      have hc1 : HasFDerivAt (fun _ : ℝ ↦ x 1) (0 : ℝ →L[ℝ] ℝ) (x 0) :=
        hasFDerivAt_const (x 1) (x 0)
      have hg0 : (fun y : ℝ ↦ g 0 y x) =
          fun y ↦ -(1 / 2 : ℝ) * (y ^ 2 + x 1 ^ 2 - y * x 1) -
            (1 / 4 : ℝ) * (y - x 0) ^ 2 := by
        ext y; simp [g, f]
      rw [hg0]
      have hd := ((((hid.pow 2).add (hc1.pow 2)).sub (hid.mul hc1)).const_mul (-(1 / 2 : ℝ))).sub
        (((hid.sub hc0).pow 2).const_mul (1 / 4 : ℝ))
      refine hd.hasFDerivWithinAt.congr_fderiv ?_
      ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
        add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      simp; ring
    · have hid : HasFDerivAt (fun t : ℝ ↦ t) (ContinuousLinearMap.id ℝ ℝ) (x 1) :=
        hasFDerivAt_id (x 1)
      have hc0 : HasFDerivAt (fun _ : ℝ ↦ x 0) (0 : ℝ →L[ℝ] ℝ) (x 1) :=
        hasFDerivAt_const (x 0) (x 1)
      have hc1 : HasFDerivAt (fun _ : ℝ ↦ x 1) (0 : ℝ →L[ℝ] ℝ) (x 1) :=
        hasFDerivAt_const (x 1) (x 1)
      have hg1 : (fun y : ℝ ↦ g 1 y x) =
          fun y ↦ -(1 / 2 : ℝ) * (x 0 ^ 2 + y ^ 2 - x 0 * y) -
            (1 / 4 : ℝ) * (y - x 1) ^ 2 := by
        ext y; simp [g, f]
      rw [hg1]
      have hd := ((((hc0.pow 2).add (hid.pow 2)).sub (hc0.mul hid)).const_mul (-(1 / 2 : ℝ))).sub
        (((hid.sub hc1).pow 2).const_mul (1 / 4 : ℝ))
      refine hd.hasFDerivWithinAt.congr_fderiv ?_
      ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
        add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      simp; ring
  have hcomp : ∀ i, IsCompact (X i) := fun _ ↦ isCompact_Icc
  have hx₀ : x₀ ∈ Set.univ.pi X := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hupd : ∀ i, ∀ x ∈ Set.univ.pi X,
      update i x ∈ X i ∧ IsMaxOn (fun y ↦ g i y x) (X i) (update i x) ∧
      ∀ y ∈ X i, IsMaxOn (fun z ↦ g i z x) (X i) y → y = update i x := by
    intro i x hx
    have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := hx 0 trivial
    have hx1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := hx 1 trivial
    fin_cases i <;> dsimp
    · have hu0 : update 0 x = (x 0 + x 1) / 3 := rfl
      have hg0 : ∀ t, g 0 t x = -(3 / 4 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * (x 0 + x 1) * t -
          (1 / 4 : ℝ) * x 0 ^ 2 - (1 / 2 : ℝ) * x 1 ^ 2 := fun t ↦ by
        simp only [g, f, ite_true, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
      refine ⟨by rw [hu0]; exact ⟨by linarith, by linarith⟩, fun y _ ↦ ?_, fun y hy hmax ↦ ?_⟩
      · change g 0 y x ≤ g 0 (update 0 x) x
        rw [hg0 y, hg0 (update 0 x), hu0]; nlinarith [sq_nonneg (y - (x 0 + x 1) / 3)]
      · have hle : g 0 (update 0 x) x ≤ g 0 y x :=
          hmax ⟨by rw [hu0]; linarith, by rw [hu0]; linarith⟩
        rw [hg0 y, hg0 (update 0 x), hu0] at hle
        rw [hu0]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
    · have hu1 : update 1 x = (x 0 + x 1) / 3 := rfl
      have hg1 : ∀ t, g 1 t x = -(3 / 4 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * (x 0 + x 1) * t -
          (1 / 2 : ℝ) * x 0 ^ 2 - (1 / 4 : ℝ) * x 1 ^ 2 := fun t ↦ by
        simp only [g, f, (by decide : (1 : Fin 2) ≠ 0), ite_false, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
      refine ⟨by rw [hu1]; exact ⟨by linarith, by linarith⟩, fun y _ ↦ ?_, fun y hy hmax ↦ ?_⟩
      · change g 1 y x ≤ g 1 (update 1 x) x
        rw [hg1 y, hg1 (update 1 x), hu1]; nlinarith [sq_nonneg (y - (x 0 + x 1) / 3)]
      · have hle : g 1 (update 1 x) x ≤ g 1 y x :=
          hmax ⟨by rw [hu1]; linarith, by rw [hu1]; linarith⟩
        rw [hg1 y, hg1 (update 1 x), hu1] at hle
        rw [hu1]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  have hcyc : ∀ x : Fin 2 → ℝ,
      bmmCycle update x 0 = (x 0 + x 1) / 3 ∧
      bmmCycle update x 1 = (x 0 + 4 * x 1) / 9 := by
    intro x
    have h0 : (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨1, (by decide : 1 < 2)⟩ : Fin 2) = 1 := rfl
    have hstep : bmmCycle update x =
        Function.update
          (Function.update x 0 (update 0 x)) 1
          (update 1 (Function.update x 0 (update 0 x))) := by
      rw [bmmCycle_def, bmmPartialCycle_succ_of_lt update (by decide : 1 < 2),
        bmmPartialCycle_succ_of_lt update (by decide : 0 < 2), bmmPartialCycle_zero, h0, h1]
    rw [hstep]
    constructor
    · rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
      rfl
    · rw [Function.update_self]
      dsimp only [update]
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simp only [ite_self]
      ring
  have himprove : f x₀ < f (bmmCycle update x₀) := by
    have h0 := (hcyc x₀).1
    have h1 := (hcyc x₀).2
    have hf1 : f (bmmCycle update x₀) =
        -(1 / 2 : ℝ) * (((x₀ 0 + x₀ 1) / 3) ^ 2 + ((x₀ 0 + 4 * x₀ 1) / 9) ^ 2 -
          ((x₀ 0 + x₀ 1) / 3) * ((x₀ 0 + 4 * x₀ 1) / 9)) := by
      dsimp only [f]
      rw [h0, h1]
    rw [hf1]
    norm_num [f, x₀]
  have hrec : ∀ t : ℕ,
      bmmIter update x₀ (t + 1) 0 = (bmmIter update x₀ t 0 + bmmIter update x₀ t 1) / 3 ∧
      bmmIter update x₀ (t + 1) 1 = (bmmIter update x₀ t 0 + 4 * bmmIter update x₀ t 1) / 9 := by
    intro t
    rw [bmmIter_succ]
    exact hcyc (bmmIter update x₀ t)
  have hdecay : ∀ t : ℕ, (∀ i : Fin 2, 0 < bmmIter update x₀ t i) ∧
      max (bmmIter update x₀ t 0) (bmmIter update x₀ t 1) ≤ (2 / 3 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => exact ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], by norm_num [x₀]⟩
    | succ r ih =>
      obtain ⟨hpos_r, hmax_r⟩ := ih
      have hp0 : 0 < bmmIter update x₀ r 0 := hpos_r 0
      have hp1 : 0 < bmmIter update x₀ r 1 := hpos_r 1
      have hle0 : bmmIter update x₀ r 0 ≤ (2 / 3 : ℝ) ^ r := (le_max_left _ _).trans hmax_r
      have hle1 : bmmIter update x₀ r 1 ≤ (2 / 3 : ℝ) ^ r := (le_max_right _ _).trans hmax_r
      obtain ⟨hr0, hr1⟩ := hrec r
      refine ⟨fun i ↦ ?_, max_le ?_ ?_⟩
      · fin_cases i
        · change 0 < bmmIter update x₀ (r + 1) 0; rw [hr0]; positivity
        · change 0 < bmmIter update x₀ (r + 1) 1; rw [hr1]; positivity
      · rw [hr0, pow_succ]; linarith
      · rw [hr1, pow_succ]; linarith
  have hlim : Tendsto (bmmIter update x₀) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    change Tendsto (fun t ↦ bmmIter update x₀ t j) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1))
    rw [Real.norm_of_nonneg ((hdecay t).1 j).le]
    fin_cases j
    · exact (le_max_left _ _).trans (hdecay t).2
    · exact (le_max_right _ _).trans (hdecay t).2
  have hobj_lim : Tendsto (fun t ↦ f (bmmIter update x₀ t)) atTop (𝓝 (f 0)) :=
    tendsto_obj_bmmIter_of_mapClusterPt hbm (fun i z hz ↦ ⟨(hupd i z hz).1, (hupd i z hz).2.1⟩)
      hx₀ (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) hlim.mapClusterPt
  have hf0 : f 0 = 0 := by simp [f]
  have hmax0 : ∀ i, IsMaxOn (fun y ↦ g i y 0) (X i) 0 := by
    refine isMaxOn_surrogate_of_twoBlock (hcomp 0) isClosed_Icc hbm
      (fun i z hz ↦ ⟨(hupd i z hz).1, (hupd i z hz).2.1⟩) hx₀ hlim.mapClusterPt ?_
    intro y₁ hy₁ y₂ hy₂ hm₁ hm₂
    have hu := (hupd 0 0 (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)).2.2
    have h0eq : update 0 0 = 0 := by norm_num [update]
    exact (hu y₁ hy₁ hm₁).trans (hu y₂ hy₂ hm₂).symm
  have hf' : HasFDerivAt f (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (0 : Fin 2 → ℝ) :=
    (hf_fderiv 0).congr_fderiv (by ext v; simp)
  exact ⟨X, f, g, update, x₀, hreg, hcomp, hx₀, hupd, himprove, hrec, hdecay, hlim, hobj_lim,
    hf0, hmax0, hf'⟩

private lemma phi_hasFDerivAt_zero (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2) (0 : ℝ →L[ℝ] ℝ) s := by
  have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    simp [max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))]
  exact (hasFDerivAt_const (0 : ℝ) s).congr_of_eventuallyEq heq

private lemma phi_hasFDerivAt_one :
    HasFDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2) (0 : ℝ →L[ℝ] ℝ) 1 := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2),
    Metric.ball_mem_nhds (1 : ℝ) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with t ht hball
  rw [Metric.mem_ball, Real.dist_eq] at hball
  simp only [zero_apply, sub_zero, Real.norm_eq_abs, abs_of_pos ht.1]
  have h10 : (1 / 2 : ℝ) * (max 0 (|(1 : ℝ)| - 1)) ^ 2 = 0 := by norm_num
  rw [h10, sub_zero]
  rcases le_total t 1 with ht1 | ht1
  · simp [max_eq_left (sub_nonpos.mpr ht1), mul_nonneg hc.le (abs_nonneg _)]
  · rw [max_eq_right (sub_nonneg.mpr ht1),
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _)),
      abs_of_nonneg (sub_nonneg.mpr ht1)]
    have hlt : t - 1 ≤ 2 * c := (le_abs_self _).trans hball.le
    nlinarith [sub_nonneg.mpr ht1]

private lemma phi_hasFDerivAt_neg_one :
    HasFDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2) (0 : ℝ →L[ℝ] ℝ) (-1) := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0),
    Metric.ball_mem_nhds (-1 : ℝ) (mul_pos (by norm_num : (0 : ℝ) < 2) hc)] with t ht hball
  rw [Metric.mem_ball, Real.dist_eq] at hball
  simp only [zero_apply, sub_zero, Real.norm_eq_abs, abs_of_neg ht.2]
  have h10 : (1 / 2 : ℝ) * (max 0 (|(-1 : ℝ)| - 1)) ^ 2 = 0 := by norm_num
  rw [h10, sub_zero]
  rcases le_total (-t) 1 with ht1 | ht1
  · simp [max_eq_left (sub_nonpos.mpr ht1), mul_nonneg hc.le (abs_nonneg _)]
  · rw [max_eq_right (sub_nonneg.mpr ht1),
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _))]
    have h1 : |t - -1| = -t - 1 := by
      rw [show t - -1 = -(-t - 1) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht1)]
    rw [h1]
    have hlt : -t - 1 ≤ 2 * c := h1 ▸ hball.le
    nlinarith [sub_nonneg.mpr ht1]

private lemma phi_hasFDerivAt_gt_one {s : ℝ} (hs : 1 < s) :
    HasFDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2)
      ((s - 1) • ContinuousLinearMap.id ℝ ℝ) s := by
  have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2) =ᶠ[𝓝 s]
      fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [abs_of_pos (zero_lt_one.trans ht), max_eq_right (sub_nonneg.mpr (le_of_lt ht))]
  have hd : HasFDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2)
      ((s - 1) • ContinuousLinearMap.id ℝ ℝ) s := by
    have hid : HasFDerivAt (fun t : ℝ ↦ t) (ContinuousLinearMap.id ℝ ℝ) s := hasFDerivAt_id s
    have h1 := ((hid.sub (hasFDerivAt_const (1 : ℝ) s)).pow 2).const_mul (1 / 2 : ℝ)
    exact h1.congr_fderiv (by ext; simp)
  exact hd.congr_of_eventuallyEq heq

private lemma phi_hasFDerivAt_lt_neg_one {s : ℝ} (hs : s < -1) :
    HasFDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2)
      ((s + 1) • ContinuousLinearMap.id ℝ ℝ) s := by
  have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2) =ᶠ[𝓝 s]
      fun t : ℝ ↦ (1 / 2 : ℝ) * (-t - 1) ^ 2 := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    have ht1 : t < -1 := ht
    rw [abs_of_neg (ht1.trans (by norm_num)), max_eq_right (by linarith)]
  have hd : HasFDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (-t - 1) ^ 2)
      ((s + 1) • ContinuousLinearMap.id ℝ ℝ) s := by
    have hid : HasFDerivAt (fun t : ℝ ↦ t) (ContinuousLinearMap.id ℝ ℝ) s := hasFDerivAt_id s
    have h1 := ((hid.neg.sub (hasFDerivAt_const (1 : ℝ) s)).pow 2).const_mul (1 / 2 : ℝ)
    exact h1.congr_fderiv (by ext; simp; ring)
  exact hd.congr_of_eventuallyEq heq

private lemma phi_differentiableAt (s : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|t| - 1)) ^ 2) s := by
  rcases lt_trichotomy s (-1) with hlt | rfl | hgt
  · exact (phi_hasFDerivAt_lt_neg_one hlt).differentiableAt
  · exact phi_hasFDerivAt_neg_one.differentiableAt
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · exact (phi_hasFDerivAt_zero s ⟨hgt, hlt1⟩).differentiableAt
    · exact phi_hasFDerivAt_one.differentiableAt
    · exact (phi_hasFDerivAt_gt_one hgt1).differentiableAt

/-- Powell-type smooth three-block counterexample demonstrating failure of limit-point optimality
when block surrogates have non-unique maximizers: on `X i = [-2, 2]` (`i : Fin 3`) with
`φ(s) = (1/2) max(0, |s| - 1)^2` and `f(x) = x₀ x₁ + x₁ x₂ + x₂ x₀ - ∑ φ(x_i)` and exact block
minorizers `g_i(y_i, x) = f(y_i, x_{-i})`, valid block-maximizer updates starting from
`x₀ = (-1, 1, -1)` oscillate in a two-cycle `x^{(2k)} = (-1, 1, -1)` and `x^{(2k+1)} = (1, -1, 1)`
with constant objective `-1`. Both cluster points lie in the interior `(-2, 2)^3`, fail block `1`
optimality, and have nonvanishing gradients `(0, -2, 0)` and `(0, 2, 0)` violating Bouligand
stationarity. -/
theorem bmm_threeBlock_nonunique_counterexample :
    ∃ (X : ∀ _ : Fin 3, Set ℝ) (f : (Fin 3 → ℝ) → ℝ)
      (g : ∀ _ : Fin 3, ℝ → (Fin 3 → ℝ) → ℝ)
      (update : ∀ _ : Fin 3, (Fin 3 → ℝ) → ℝ)
      (x₀ x₁ : Fin 3 → ℝ) (f₀' f₁' : (Fin 3 → ℝ) →L[ℝ] ℝ),
      IsRegularBlockMinorizer X f g ∧
      (∀ i, IsCompact (X i)) ∧
      x₀ ∈ Set.univ.pi X ∧
      x₀ ≠ x₁ ∧
      x₀ ∈ Set.univ.pi (fun _ ↦ Set.Ioo (-2 : ℝ) 2) ∧
      x₁ ∈ Set.univ.pi (fun _ ↦ Set.Ioo (-2 : ℝ) 2) ∧
      (∀ i, ∀ x ∈ Set.univ.pi X,
        update i x ∈ X i ∧ IsMaxOn (fun y ↦ g i y x) (X i) (update i x)) ∧
      (∀ k : ℕ, bmmIter update x₀ (2 * k) = x₀) ∧
      (∀ k : ℕ, bmmIter update x₀ (2 * k + 1) = x₁) ∧
      (∀ t : ℕ, f (bmmIter update x₀ t) = -1) ∧
      MapClusterPt x₀ atTop (bmmIter update x₀) ∧
      MapClusterPt x₁ atTop (bmmIter update x₀) ∧
      ¬ IsMaxOn (fun y ↦ g 1 y x₀) (X 1) (x₀ 1) ∧
      ¬ IsMaxOn (fun y ↦ g 1 y x₁) (X 1) (x₁ 1) ∧
      HasFDerivAt f f₀' x₀ ∧
      HasFDerivAt f f₁' x₁ ∧
      (∀ i : Fin 3, f₀' (Pi.single i 1) = (![0, -2, 0] : Fin 3 → ℝ) i) ∧
      (∀ i : Fin 3, f₁' (Pi.single i 1) = (![0, 2, 0] : Fin 3 → ℝ) i) ∧
      ∃ d : Fin 3 → ℝ, (∀ i, d i ∈ tangentConeAt ℝ≥0 (X i) (x₀ i)) ∧ 0 < f₀' d := by
  let X : ∀ _ : Fin 3, Set ℝ := fun _ ↦ Set.Icc (-2 : ℝ) 2
  let phi : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (max 0 (|s| - 1)) ^ 2
  let f : (Fin 3 → ℝ) → ℝ := fun x ↦
    x 0 * x 1 + x 1 * x 2 + x 2 * x 0 - (phi (x 0) + phi (x 1) + phi (x 2))
  let g : ∀ _ : Fin 3, ℝ → (Fin 3 → ℝ) → ℝ := fun i y x ↦ f (Function.update x i y)
  let clampOpt : ℝ → ℝ → ℝ := fun s xi ↦
    if s = 0 then (if xi ≤ 0 then 1 else -1)
    else if 0 < s then min 2 (s + 1) else max (-2) (s - 1)
  let update : ∀ _ : Fin 3, (Fin 3 → ℝ) → ℝ := fun i x ↦
    let s := if i = 0 then x 1 + x 2 else if i = 1 then x 0 + x 2 else x 0 + x 1
    clampOpt s (x i)
  let x₀ : Fin 3 → ℝ := ![-1, 1, -1]
  let x₁ : Fin 3 → ℝ := ![1, -1, 1]
  let f₀' : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let f₁' : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  have hphi_cont : Continuous phi := by
    change Continuous fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 (|s| - 1)) ^ 2; fun_prop
  have hphi_nonneg : ∀ y : ℝ, 0 ≤ phi y := fun y ↦ by
    change 0 ≤ (1 / 2 : ℝ) * (max 0 (|y| - 1)) ^ 2; positivity
  have hclamp_mem : ∀ s xi : ℝ, clampOpt s xi ∈ Set.Icc (-2 : ℝ) 2 := by
    intro s xi; simp only [clampOpt]; split_ifs with h0 hpos
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by linarith [le_min (by norm_num : (-2 : ℝ) ≤ 2) (by linarith : (-2 : ℝ) ≤ s + 1)],
        min_le_left _ _⟩
    · exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  have hclamp_max : ∀ s xi : ℝ, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      s * y - phi y ≤ s * clampOpt s xi - phi (clampOpt s xi) := by
    intro s xi y hy; simp only [clampOpt]; split_ifs with h0 hpos
    · subst h0; simp only [zero_mul, zero_sub, neg_le_neg_iff]
      rw [show phi 1 = 0 by simp [phi]]; exact hphi_nonneg y
    · subst h0; simp only [zero_mul, zero_sub, neg_le_neg_iff]
      rw [show phi (-1) = 0 by simp [phi]]; exact hphi_nonneg y
    · rcases le_total s 1 with hs1 | hs1
      · rw [min_eq_right (by linarith)]
        have hphic : phi (s + 1) = (1 / 2 : ℝ) * s ^ 2 := by
          simp only [phi, abs_of_pos (by linarith : 0 < s + 1),
            max_eq_right (by linarith : 0 ≤ s + 1 - 1)]; ring
        rw [hphic]
        rcases le_total y 1 with hy1 | hy1
        · have hpy := hphi_nonneg y; nlinarith [sq_nonneg s]
        · have hphiy : phi y = (1 / 2 : ℝ) * (y - 1) ^ 2 := by
            simp only [phi, abs_of_pos (by linarith : 0 < y), max_eq_right (sub_nonneg.mpr hy1)]
          rw [hphiy]; nlinarith [sq_nonneg (y - (s + 1))]
      · rw [min_eq_left (by linarith)]
        have hphic : phi 2 = 1 / 2 := by
          simp only [phi, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1)]; ring
        rw [hphic]
        rcases le_total y 1 with hy1 | hy1
        · have hpy := hphi_nonneg y; nlinarith
        · have hphiy : phi y = (1 / 2 : ℝ) * (y - 1) ^ 2 := by
            simp only [phi, abs_of_pos (by linarith : 0 < y), max_eq_right (sub_nonneg.mpr hy1)]
          rw [hphiy]; have hy2 : y ≤ 2 := hy.2; nlinarith
    · rcases le_total (-1) s with hs1 | hs1
      · rw [max_eq_right (by linarith)]
        have hphic : phi (s - 1) = (1 / 2 : ℝ) * s ^ 2 := by
          have habs : |s - 1| = 1 - s := by rw [abs_of_neg (by linarith)]; ring
          simp only [phi, habs, max_eq_right (by linarith : 0 ≤ 1 - s - 1)]; ring
        rw [hphic]
        rcases le_total (-1) y with hy1 | hy1
        · have hpy := hphi_nonneg y; nlinarith [sq_nonneg s]
        · have hphiy : phi y = (1 / 2 : ℝ) * (-y - 1) ^ 2 := by
            have habs : |y| = -y := abs_of_neg (by linarith)
            simp only [phi, habs, max_eq_right (by linarith : 0 ≤ -y - 1)]
          rw [hphiy]; nlinarith [sq_nonneg (y - (s - 1))]
      · rw [max_eq_left (by linarith)]
        have hphic : phi (-2) = 1 / 2 := by
          simp only [phi, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
            max_eq_right (by norm_num : (0 : ℝ) ≤ -(-2) - 1)]; ring
        rw [hphic]
        rcases le_total (-1) y with hy1 | hy1
        · have hpy := hphi_nonneg y; nlinarith
        · have hphiy : phi y = (1 / 2 : ℝ) * (-y - 1) ^ 2 := by
            have habs : |y| = -y := abs_of_neg (by linarith)
            simp only [phi, habs, max_eq_right (by linarith : 0 ≤ -y - 1)]
          rw [hphiy]; have hy2 : -2 ≤ y := hy.1; nlinarith
  have hf_cont : Continuous f := by
    have hp0 : Continuous fun x : Fin 3 → ℝ ↦ x 0 := continuous_apply 0
    have hp1 : Continuous fun x : Fin 3 → ℝ ↦ x 1 := continuous_apply 1
    have hp2 : Continuous fun x : Fin 3 → ℝ ↦ x 2 := continuous_apply 2
    exact ((hp0.mul hp1).add (hp1.mul hp2)).add (hp2.mul hp0) |>.sub
      (((hphi_cont.comp hp0).add (hphi_cont.comp hp1)).add (hphi_cont.comp hp2))
  have hf_diff : ∀ x : Fin 3 → ℝ, DifferentiableAt ℝ f x := by
    intro x
    have hp0 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0) x :=
      differentiableAt_pi.mp differentiableAt_id 0
    have hp1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) x :=
      differentiableAt_pi.mp differentiableAt_id 1
    have hp2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) x :=
      differentiableAt_pi.mp differentiableAt_id 2
    exact (((hp0.mul hp1).add (hp1.mul hp2)).add (hp2.mul hp0)).sub
      ((((phi_differentiableAt (x 0)).comp x hp0).add
        ((phi_differentiableAt (x 1)).comp x hp1)).add
        ((phi_differentiableAt (x 2)).comp x hp2))
  have hbm : IsBlockMinorizer X f g := by
    refine ⟨fun i ↦ ?_, fun i x _ ↦ ?_, fun i x _ y _ ↦ ?_⟩
    · have hupd_cont : Continuous (fun p : ℝ × (Fin 3 → ℝ) ↦ Function.update p.2 i p.1) := by
        rw [continuous_pi_iff]; intro j; by_cases hji : j = i
        · subst hji; simpa using continuous_fst
        · have heq : (fun p : ℝ × (Fin 3 → ℝ) ↦ Function.update p.2 i p.1 j) =
              (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 j) := by
            ext p; exact Function.update_of_ne hji _ _
          rw [heq]; exact (continuous_apply j).comp continuous_snd
      exact (hf_cont.comp hupd_cont).continuousOn
    · simp [g, Function.update_eq_self]
    · simp [g]
  have hreg : IsRegularBlockMinorizer X f g := by
    refine IsRegularBlockMinorizer.of_hasFDerivWithinAt hbm fun x _ ↦ ?_
    obtain ⟨f', hf'⟩ := hf_diff x
    refine ⟨f', hf'.hasFDerivWithinAt, fun i ↦ ?_⟩
    have hupd : HasFDerivWithinAt (fun y : ℝ ↦ Function.update x i y)
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) i) (X i) (x i) := by
      rw [hasFDerivWithinAt_iff_isLittleO]
      have hzero : ∀ y : ℝ,
          Function.update x i y - Function.update x i (x i) -
            ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) i (y - x i) = 0 := by
        intro y; ext j; by_cases hji : j = i
        · subst hji; simp [ContinuousLinearMap.single_apply]
        · simp [ContinuousLinearMap.single_apply, hji]
      simp_rw [hzero]; exact Asymptotics.isLittleO_zero _ _
    have hf'_at : HasFDerivAt f f' (Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using hf'
    exact hf'_at.comp_hasFDerivWithinAt (x i) hupd
  have hcomp : ∀ i, IsCompact (X i) := fun _ ↦ isCompact_Icc
  have hx₀ : x₀ ∈ Set.univ.pi X := fun i _ ↦ by
    change x₀ i ∈ Set.Icc (-2 : ℝ) 2; fin_cases i <;> norm_num [x₀]
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by have h0 := congrFun h 0; norm_num [x₀, x₁] at h0
  have hx₀_int : x₀ ∈ Set.univ.pi (fun _ ↦ Set.Ioo (-2 : ℝ) 2) := fun i _ ↦ by
    change x₀ i ∈ Set.Ioo (-2 : ℝ) 2; fin_cases i <;> norm_num [x₀]
  have hx₁_int : x₁ ∈ Set.univ.pi (fun _ ↦ Set.Ioo (-2 : ℝ) 2) := fun i _ ↦ by
    change x₁ i ∈ Set.Ioo (-2 : ℝ) 2; fin_cases i <;> norm_num [x₁]
  have hupd : ∀ i, ∀ x ∈ Set.univ.pi X,
      update i x ∈ X i ∧ IsMaxOn (fun y ↦ g i y x) (X i) (update i x) := by
    intro i x _; fin_cases i <;> dsimp
    · refine ⟨hclamp_mem _ _, fun y hy ↦ ?_⟩
      change f (Function.update x 0 y) ≤ f (Function.update x 0 (clampOpt (x 1 + x 2) (x 0)))
      have hid : ∀ t : ℝ, f (Function.update x 0 t) =
          (x 1 + x 2) * t - phi t + (x 1 * x 2 - phi (x 1) - phi (x 2)) := fun t ↦ by
        simp only [f, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; ring
      rw [hid y, hid _]; linarith [hclamp_max (x 1 + x 2) (x 0) y hy]
    · refine ⟨hclamp_mem _ _, fun y hy ↦ ?_⟩
      change f (Function.update x 1 y) ≤ f (Function.update x 1 (clampOpt (x 0 + x 2) (x 1)))
      have hid : ∀ t : ℝ, f (Function.update x 1 t) =
          (x 0 + x 2) * t - phi t + (x 2 * x 0 - phi (x 0) - phi (x 2)) := fun t ↦ by
        simp only [f, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring
      rw [hid y, hid _]; linarith [hclamp_max (x 0 + x 2) (x 1) y hy]
    · refine ⟨hclamp_mem _ _, fun y hy ↦ ?_⟩
      change f (Function.update x 2 y) ≤ f (Function.update x 2 (clampOpt (x 0 + x 1) (x 2)))
      have hid : ∀ t : ℝ, f (Function.update x 2 t) =
          (x 0 + x 1) * t - phi t + (x 0 * x 1 - phi (x 0) - phi (x 1)) := fun t ↦ by
        simp only [f, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring
      rw [hid y, hid _]; linarith [hclamp_max (x 0 + x 1) (x 2) y hy]
  have hcyc0 : bmmCycle update x₀ = x₁ := by
    rw [bmmCycle_def, bmmPartialCycle_succ_of_lt update (by decide : 2 < 3),
      bmmPartialCycle_succ_of_lt update (by decide : 1 < 3),
      bmmPartialCycle_succ_of_lt update (by decide : 0 < 3), bmmPartialCycle_zero]
    ext i; fin_cases i <;>
      dsimp only [Function.update, update, clampOpt, x₀, x₁] <;> norm_num
  have hcyc1 : bmmCycle update x₁ = x₀ := by
    rw [bmmCycle_def, bmmPartialCycle_succ_of_lt update (by decide : 2 < 3),
      bmmPartialCycle_succ_of_lt update (by decide : 1 < 3),
      bmmPartialCycle_succ_of_lt update (by decide : 0 < 3), bmmPartialCycle_zero]
    ext i; fin_cases i <;>
      dsimp only [Function.update, update, clampOpt, x₀, x₁] <;> norm_num
  have heven : ∀ k : ℕ, bmmIter update x₀ (2 * k) = x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ s ih => rw [Nat.mul_succ, bmmIter_succ, bmmIter_succ, ih, hcyc0, hcyc1]
  have hodd : ∀ k : ℕ, bmmIter update x₀ (2 * k + 1) = x₁ := fun k ↦ by
    rw [bmmIter_succ, heven k, hcyc0]
  have hval : ∀ t : ℕ, f (bmmIter update x₀ t) = -1 := fun t ↦ by
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show t = 2 * k by omega, heven k]; norm_num [f, phi, x₀]
    · rw [hk, hodd k]; norm_num [f, phi, x₁]
  have hcl0 : MapClusterPt x₀ atTop (bmmIter update x₀) :=
    mapClusterPt_of_tendsto_comp (φ := fun k : ℕ ↦ 2 * k)
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩)
      (tendsto_const_nhds.congr fun k ↦ (heven k).symm)
  have hcl1 : MapClusterPt x₁ atTop (bmmIter update x₀) :=
    mapClusterPt_of_tendsto_comp (φ := fun k : ℕ ↦ 2 * k + 1)
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩)
      (tendsto_const_nhds.congr fun k ↦ (hodd k).symm)
  have hnotmax0 : ¬ IsMaxOn (fun y ↦ g 1 y x₀) (X 1) (x₀ 1) := fun hmax ↦ by
    have hle := hmax (show (-1 : ℝ) ∈ X 1 from ⟨by norm_num, by norm_num⟩)
    norm_num [g, f, phi, x₀] at hle
  have hnotmax1 : ¬ IsMaxOn (fun y ↦ g 1 y x₁) (X 1) (x₁ 1) := fun hmax ↦ by
    have hle := hmax (show (1 : ℝ) ∈ X 1 from ⟨by norm_num, by norm_num⟩)
    norm_num [g, f, phi, x₁] at hle
  have hf₀' : HasFDerivAt f f₀' x₀ := by
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt (x := x₀)
    have hp1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt (x := x₀)
    have hp2 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt (x := x₀)
    have hphi0 := phi_hasFDerivAt_neg_one.comp x₀ hp0
    have hphi1 := phi_hasFDerivAt_one.comp x₀ hp1
    have hphi2 := phi_hasFDerivAt_neg_one.comp x₀ hp2
    have hraw := (((hp0.mul hp1).add (hp1.mul hp2)).add (hp2.mul hp0)).sub
      ((hphi0.add hphi1).add hphi2)
    have hcomp := hraw.congr_fderiv (show _ = f₀' from by
      ext v
      simp only [f₀', add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply, zero_apply, smul_eq_mul]
      norm_num [x₀]; ring)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [f, phi])
  have hf₁' : HasFDerivAt f f₁' x₁ := by
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt (x := x₁)
    have hp1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt (x := x₁)
    have hp2 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt (x := x₁)
    have hphi0 := phi_hasFDerivAt_one.comp x₁ hp0
    have hphi1 := phi_hasFDerivAt_neg_one.comp x₁ hp1
    have hphi2 := phi_hasFDerivAt_one.comp x₁ hp2
    have hraw := (((hp0.mul hp1).add (hp1.mul hp2)).add (hp2.mul hp0)).sub
      ((hphi0.add hphi1).add hphi2)
    have hcomp := hraw.congr_fderiv (show _ = f₁' from by
      ext v
      simp only [f₁', add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.comp_apply, zero_apply, smul_eq_mul]
      norm_num [x₁]; ring)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [f, phi])
  refine ⟨X, f, g, update, x₀, x₁, f₀', f₁', hreg, hcomp, hx₀, hx_ne, hx₀_int, hx₁_int,
    hupd, heven, hodd, hval, hcl0, hcl1, hnotmax0, hnotmax1, hf₀', hf₁',
    (fun i ↦ by fin_cases i <;> simp [f₀']), (fun i ↦ by fin_cases i <;> simp [f₁']),
    (fun i : Fin 3 ↦ if i = 1 then (-1 : ℝ) else 0), fun i ↦ ?_, by norm_num [f₀']⟩
  fin_cases i
  · simpa using zero_mem_tangentConeAt (𝕜 := ℝ≥0)
      (subset_closure (show x₀ 0 ∈ X 0 from ⟨by norm_num [x₀], by norm_num [x₀]⟩))
  · have hseg : openSegment ℝ (1 : ℝ) 0 ⊆ X 1 :=
      (convex_Icc (-2 : ℝ) 2).openSegment_subset
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    simpa [x₀] using sub_mem_posTangentConeAt_of_openSegment_subset hseg
  · simpa using zero_mem_tangentConeAt (𝕜 := ℝ≥0)
      (subset_closure (show x₀ 2 ∈ X 2 from ⟨by norm_num [x₀], by norm_num [x₀]⟩))

end WitnessesAndCounterexamples

end PaperLib.Optimization
