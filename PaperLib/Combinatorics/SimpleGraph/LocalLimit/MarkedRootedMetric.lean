module

public import PaperLib.Combinatorics.SimpleGraph.LocalLimit.MarkedRootedGraph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Benjamini–Schramm–Lacker Local Metric and Metrization of Marked Rooted Graphs

Equips `SimpleGraph.LocalLimit.MarkedRootedGraphClass X` and
`SimpleGraph.CountableRootedGraphClass` with the
Benjamini–Schramm–Lacker local convergence metric
$$d_*\big((G, x), (G', x')\big) = \sum_{k=1}^\infty 2^{-k}
  \Big(1 \wedge \inf_{\varphi \in I(B_k(G), B_k(G'))}
    \max_{v \in B_k(G)} d(x_v, x'_{\varphi(v)})\Big),$$
proves that `d_*` metrizes local convergence `TendstoLocally` in both marked and unmarked settings,
establishes the unmarked indicator-series and ultrametric infimum identities, equips
`MarkedRootedGraphClass X` with its canonical Borel $\sigma$-algebra, and proves continuity of mark
pushforwards, mark-forgetting, root-mark evaluation, and finite-radius ball truncations under
standard Lean axioms.

## Main declarations

* `SimpleGraph.LocalLimit.MarkedRootedGraphClass.ApproxBallIso`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.TendstoLocally`,
  `SimpleGraph.CountableRootedGraphClass.TendstoLocally`.
* `SimpleGraph.LocalLimit.MarkedRootedGraphClass.ballDiscrepancy`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.localDist`,
  `SimpleGraph.LocalLimit.instPseudoMetricSpaceMarkedRootedGraphClass`,
  `SimpleGraph.LocalLimit.instMetricSpaceMarkedRootedGraphClass`,
  `SimpleGraph.LocalLimit.instMeasurableSpaceMarkedRootedGraphClass`,
  `SimpleGraph.LocalLimit.instBorelSpaceMarkedRootedGraphClass`.
* `SimpleGraph.CountableRootedGraphClass.dist_eq_tsum`,
  `SimpleGraph.CountableRootedGraphClass.dist_eq_iInf`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.dist_mk_le_min_one`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.dist_mk_le_of_forall_dist_le`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.dist_le_of_ballDiscrepancy_le`.
* `SimpleGraph.LocalLimit.MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally`,
  `SimpleGraph.CountableRootedGraphClass.tendsto_nhds_iff_tendstoLocally`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.continuous_mapMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.continuous_forgetMarks`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.continuous_rootMark`,
  `SimpleGraph.LocalLimit.MarkedRootedGraphClass.continuous_ball`,
  `SimpleGraph.dist_bot_unit_intLineGraph_eq_one`.
-/

public section

universe u v v₁ v₂ w

namespace SimpleGraph

open LocalLimit

section MetricAndLocalConvergence

private lemma approxBallIso_transfer {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₁' : Type w} {V₂ : Type v₂} {V₂' : Type v}
    {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'} {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'}
    {o₁ : V₁} {o₁' : V₁'} {o₂ : V₂} {o₂' : V₂'}
    {x₁ : V₁ → X} {x₁' : V₁' → X} {x₂ : V₂ → X} {x₂' : V₂' → X}
    (e₁ : G₁ ≃g G₁') (hr₁ : e₁ o₁ = o₁') (hm₁ : ∀ v, x₁' (e₁ v) = x₁ v)
    (e₂ : G₂ ≃g G₂') (hr₂ : e₂ o₂ = o₂') (hm₂ : ∀ v, x₂' (e₂ v) = x₂ v) {k : ℕ} {ε : ℝ}
    (h : ∃ φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k),
      φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ ∧
      ∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ v).1) < ε) :
    ∃ φ' : G₁'.induce (G₁'.metricBall o₁' k) ≃g G₂'.induce (G₂'.metricBall o₂' k),
      φ' ⟨o₁', G₁'.self_mem_metricBall o₁' k⟩ = ⟨o₂', G₂'.self_mem_metricBall o₂' k⟩ ∧
      ∀ v : G₁'.metricBall o₁' k, Dist.dist (x₁' v.1) (x₂' (φ' v).1) < ε := by
  obtain ⟨φ, hφr, hφd⟩ := h
  let b₁ := isoInduceMetricBall e₁ hr₁ k
  let b₂ := isoInduceMetricBall e₂ hr₂ k
  refine ⟨(b₁.symm.trans φ).trans b₂, ?_, fun u ↦ ?_⟩
  · change b₂ (φ (b₁.symm _)) = _
    rw [(RelIso.symm_apply_eq b₁).mpr (isoInduceMetricBall_root e₁ hr₁ k).symm, hφr,
      isoInduceMetricBall_root]
  · have h1 := hm₁ (b₁.symm u).1
    have hcoe : e₁ (b₁.symm u).1 = u.1 := by
      rw [← isoInduceMetricBall_coe e₁ hr₁ k (b₁.symm u)]
      exact congrArg Subtype.val (RelIso.apply_symm_apply b₁ u)
    rw [hcoe] at h1
    change Dist.dist (x₁' u.1) (x₂' (b₂ (φ (b₁.symm u))).1) < ε
    rw [isoInduceMetricBall_coe, hm₂, h1]; exact hφd (b₁.symm u)

private lemma approxBallIso_congr {X : Type u} [PseudoMetricSpace X]
    {V₁ V₁' V₂ V₂' : Type}
    {G₁ : SimpleGraph V₁} {o₁ : V₁} {x₁ : V₁ → X}
    {G₁' : SimpleGraph V₁'} {o₁' : V₁'} {x₁' : V₁' → X}
    {G₂ : SimpleGraph V₂} {o₂ : V₂} {x₂ : V₂ → X}
    {G₂' : SimpleGraph V₂'} {o₂' : V₂'} {x₂' : V₂' → X}
    (h₁ : ∃ φ₁ : G₁ ≃g G₁', φ₁ o₁ = o₁' ∧ ∀ v, x₁' (φ₁ v) = x₁ v)
    (h₂ : ∃ φ₂ : G₂ ≃g G₂', φ₂ o₂ = o₂' ∧ ∀ v, x₂' (φ₂ v) = x₂ v) (k : ℕ) (ε : ℝ) :
    (∃ φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k),
      φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ ∧
      ∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ v).1) < ε) =
    (∃ φ : G₁'.induce (G₁'.metricBall o₁' k) ≃g G₂'.induce (G₂'.metricBall o₂' k),
      φ ⟨o₁', G₁'.self_mem_metricBall o₁' k⟩ = ⟨o₂', G₂'.self_mem_metricBall o₂' k⟩ ∧
      ∀ v : G₁'.metricBall o₁' k, Dist.dist (x₁' v.1) (x₂' (φ v).1) < ε) := by
  obtain ⟨e₁, r₁, m₁⟩ := h₁
  obtain ⟨e₂, r₂, m₂⟩ := h₂
  exact propext
    ⟨approxBallIso_transfer e₁ r₁ m₁ e₂ r₂ m₂,
     approxBallIso_transfer e₁.symm ((RelIso.symm_apply_eq e₁).mpr r₁.symm)
       (fun u ↦ by have h := m₁ (e₁.symm u); rw [RelIso.apply_symm_apply] at h; exact h.symm)
       e₂.symm ((RelIso.symm_apply_eq e₂).mpr r₂.symm)
       (fun u ↦ by have h := m₂ (e₂.symm u); rw [RelIso.apply_symm_apply] at h; exact h.symm)⟩

/-- Predicate asserting that `q₁` and `q₂` admit a rooted `k`-ball isomorphism whose pointwise
vertex-mark discrepancy is strictly less than `ε`. -/
def LocalLimit.MarkedRootedGraphClass.ApproxBallIso {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) (k : ℕ) (ε : ℝ) : Prop :=
  MarkedRootedGraphClass.lift₂
    (fun G₁ _ _ o₁ x₁ G₂ _ _ o₂ x₂ ↦
      ∃ φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k),
        φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ ∧
        ∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ v).1) < ε)
    (fun h₁ h₂ ↦ approxBallIso_congr h₁ h₂ k ε) q₁ q₂

private lemma approxBallIso_mk_small {X : Type u} [PseudoMetricSpace X]
    {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ : V₁)
    (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ : V₂)
    (x₂ : V₂ → X) (k : ℕ) (ε : ℝ) :
    (MarkedRootedGraphClass.mk G₁ h₁ o₁ x₁).ApproxBallIso
        (MarkedRootedGraphClass.mk G₂ h₂ o₂ x₂) k ε =
      (∃ φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k),
        φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ ∧
        ∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ v).1) < ε) :=
  MarkedRootedGraphClass.lift₂_mk _ (fun h₁ h₂ ↦ approxBallIso_congr h₁ h₂ k ε)
    G₁ h₁ o₁ x₁ G₂ h₂ o₂ x₂

/-- Characterization of `ApproxBallIso` on representatives `MarkedRootedGraphClass.mk`. -/
@[simp]
theorem LocalLimit.MarkedRootedGraphClass.approxBallIso_mk_iff {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {h₁ : G₁.Connected} {o₁ : V₁} {x₁ : V₁ → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {h₂ : G₂.Connected} {o₂ : V₂} {x₂ : V₂ → X}
    {k : ℕ} {ε : ℝ} :
    (MarkedRootedGraphClass.mk G₁ h₁ o₁ x₁).ApproxBallIso
        (MarkedRootedGraphClass.mk G₂ h₂ o₂ x₂) k ε ↔
      ∃ φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k),
        φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ ∧
        ∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ v).1) < ε := by
  obtain ⟨S₁, H₁, hLF₁, hc₁, r₁, y₁, heq₁⟩ :=
    (MarkedRootedGraphClass.mk G₁ h₁ o₁ x₁).exists_nat_rep
  obtain ⟨S₂, H₂, hLF₂, hc₂, r₂, y₂, heq₂⟩ :=
    (MarkedRootedGraphClass.mk G₂ h₂ o₂ x₂).exists_nat_rep
  let _ : H₁.LocallyFinite := hLF₁
  let _ : H₂.LocallyFinite := hLF₂
  rw [← heq₁, ← heq₂]
  obtain ⟨e₁, hr₁, hm₁⟩ := MarkedRootedGraphClass.mk_eq_iff.mp heq₁
  obtain ⟨e₂, hr₂, hm₂⟩ := MarkedRootedGraphClass.mk_eq_iff.mp heq₂
  rw [approxBallIso_mk_small H₁ hc₁ r₁ y₁ H₂ hc₂ r₂ y₂ k ε]
  exact ⟨approxBallIso_transfer e₁ hr₁ hm₁ e₂ hr₂ hm₂,
    approxBallIso_transfer e₁.symm ((RelIso.symm_apply_eq e₁).mpr hr₁.symm)
      (fun u ↦ by have h := hm₁ (e₁.symm u); rw [RelIso.apply_symm_apply] at h; exact h.symm)
      e₂.symm ((RelIso.symm_apply_eq e₂).mpr hr₂.symm)
      (fun u ↦ by have h := hm₂ (e₂.symm u); rw [RelIso.apply_symm_apply] at h; exact h.symm)⟩

/-- Local convergence of marked rooted graphs along a filter `l`: for every radius `k` and tolerance
`ε > 0`, eventually `qs i` and `q` admit a rooted `k`-ball isomorphism with pointwise mark distance
strictly less than `ε`. -/
def LocalLimit.MarkedRootedGraphClass.TendstoLocally {ι : Type*} {X : Type u} [PseudoMetricSpace X]
    (qs : ι → MarkedRootedGraphClass X) (l : Filter ι) (q : MarkedRootedGraphClass X) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (qs i).ApproxBallIso q k ε

/-- Definitional unfolding of `MarkedRootedGraphClass.TendstoLocally`. -/
theorem LocalLimit.MarkedRootedGraphClass.tendstoLocally_def {ι : Type*} {X : Type u}
    [PseudoMetricSpace X]
    (qs : ι → MarkedRootedGraphClass X) (l : Filter ι) (q : MarkedRootedGraphClass X) :
    MarkedRootedGraphClass.TendstoLocally qs l q =
      (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (qs i).ApproxBallIso q k ε) := by rfl

/-- Local convergence of unmarked rooted graphs along a filter `l`: for every radius `k`,
eventually `(qs i).ball k = q.ball k`. -/
def CountableRootedGraphClass.TendstoLocally {ι : Type*}
    (qs : ι → CountableRootedGraphClass) (l : Filter ι) (q : CountableRootedGraphClass) : Prop :=
  ∀ k : ℕ, ∀ᶠ i in l, (qs i).ball k = q.ball k

/-- Definitional unfolding of `CountableRootedGraphClass.TendstoLocally`. -/
theorem CountableRootedGraphClass.tendstoLocally_def {ι : Type*}
    (qs : ι → CountableRootedGraphClass) (l : Filter ι) (q : CountableRootedGraphClass) :
    CountableRootedGraphClass.TendstoLocally qs l q =
      (∀ k : ℕ, ∀ᶠ i in l, (qs i).ball k = q.ball k) := by rfl

private abbrev RootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) (o₁ : V₁) (G₂ : SimpleGraph V₂) (o₂ : V₂) (k : ℕ) :=
  { φ : G₁.induce (G₁.metricBall o₁ k) ≃g G₂.induce (G₂.metricBall o₂ k) //
    φ ⟨o₁, G₁.self_mem_metricBall o₁ k⟩ = ⟨o₂, G₂.self_mem_metricBall o₂ k⟩ }

private def RootedBallIso.symm {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ : V₂} {k : ℕ}
    (φ : RootedBallIso G₁ o₁ G₂ o₂ k) : RootedBallIso G₂ o₂ G₁ o₁ k :=
  ⟨φ.1.symm, (RelIso.symm_apply_eq φ.1).mpr φ.2.symm⟩

private def RootedBallIso.trans {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type w}
    {G₁ : SimpleGraph V₁} {o₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ : V₂}
    {G₃ : SimpleGraph V₃} {o₃ : V₃} {k : ℕ}
    (φ₁ : RootedBallIso G₁ o₁ G₂ o₂ k) (φ₂ : RootedBallIso G₂ o₂ G₃ o₃ k) :
    RootedBallIso G₁ o₁ G₃ o₃ k :=
  ⟨φ₁.1.trans φ₂.1, by change φ₂.1 (φ₁.1 _) = _; rw [φ₁.2, φ₂.2]⟩

private lemma finite_rootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ : V₁)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ : V₂) (k : ℕ) :
    Finite (RootedBallIso G₁ o₁ G₂ o₂ k) := by
  have := (G₁.finite_metricBall o₁ k).to_subtype
  have := (G₂.finite_metricBall o₂ k).to_subtype
  exact Finite.of_injective (fun φ : RootedBallIso G₁ o₁ G₂ o₂ k ↦ (φ.1 : _ → _))
    fun _ _ h ↦ Subtype.ext (RelIso.ext fun v ↦ congrFun h v)

private noncomputable def isoBallCost {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} {o₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ : V₂}
    (x₁ : V₁ → X) (x₂ : V₂ → X) {k : ℕ} (φ : RootedBallIso G₁ o₁ G₂ o₂ k) : ℝ :=
  min 1 (⨆ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ.1 v).1))

private lemma isoBallCost_nonneg {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁}
    {G₂ : SimpleGraph V₂} {o₂ : V₂} (x₁ : V₁ → X) (x₂ : V₂ → X) {k : ℕ}
    (φ : RootedBallIso G₁ o₁ G₂ o₂ k) : 0 ≤ isoBallCost x₁ x₂ φ := by
  have := (G₁.finite_metricBall o₁ k).to_subtype
  exact le_min zero_le_one (le_ciSup_of_le (Set.finite_range _).bddAbove
    ⟨o₁, G₁.self_mem_metricBall _ _⟩ dist_nonneg)

private lemma isoBallCost_le_iff {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁}
    {G₂ : SimpleGraph V₂} {o₂ : V₂} (x₁ : V₁ → X) (x₂ : V₂ → X) {k : ℕ}
    (φ : RootedBallIso G₁ o₁ G₂ o₂ k) {c : ℝ} (hc1 : c < 1) :
    isoBallCost x₁ x₂ φ ≤ c ↔
      ∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ.1 v).1) ≤ c := by
  have := (G₁.finite_metricBall o₁ k).to_subtype
  have : Nonempty (G₁.metricBall o₁ k) := ⟨⟨o₁, G₁.self_mem_metricBall _ _⟩⟩
  simp only [isoBallCost, min_le_iff, not_le.mpr hc1, false_or]
  exact ciSup_le_iff (Set.finite_range _).bddAbove

private lemma isoBallCost_lt_iff {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁}
    {G₂ : SimpleGraph V₂} {o₂ : V₂} (x₁ : V₁ → X) (x₂ : V₂ → X) {k : ℕ}
    (φ : RootedBallIso G₁ o₁ G₂ o₂ k) {c : ℝ} (hc1 : c ≤ 1) :
    isoBallCost x₁ x₂ φ < c ↔
      ∀ v : G₁.metricBall o₁ k, Dist.dist (x₁ v.1) (x₂ (φ.1 v).1) < c := by
  have := (G₁.finite_metricBall o₁ k).to_subtype
  have : Nonempty (G₁.metricBall o₁ k) := ⟨⟨o₁, G₁.self_mem_metricBall _ _⟩⟩
  simp only [isoBallCost, min_lt_iff, not_lt.mpr hc1, false_or]
  let f : G₁.metricBall o₁ k → ℝ := fun v ↦ Dist.dist (x₁ v.1) (x₂ (φ.1 v).1)
  refine ⟨fun h v ↦ lt_of_le_of_lt (le_ciSup (f := f) (Set.finite_range f).bddAbove v) h,
    fun h ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_max f; exact lt_of_le_of_lt (ciSup_le hv₀) (h v₀)

private noncomputable def rawBallDiscrepancy {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} (G₁ : SimpleGraph V₁) (o₁ : V₁) (x₁ : V₁ → X)
    (G₂ : SimpleGraph V₂) (o₂ : V₂) (x₂ : V₂ → X) (k : ℕ) : ℝ := by
  classical
  exact if Nonempty (RootedBallIso G₁ o₁ G₂ o₂ k) then
    ⨅ φ : RootedBallIso G₁ o₁ G₂ o₂ k, isoBallCost x₁ x₂ φ else 1

private lemma rawBallDiscrepancy_nonneg {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ : V₁) (x₁ : V₁ → X)
    (G₂ : SimpleGraph V₂) (o₂ : V₂) (x₂ : V₂ → X) (k : ℕ) :
    0 ≤ rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k := by
  classical unfold rawBallDiscrepancy
  split_ifs
  · exact le_ciInf fun φ ↦ isoBallCost_nonneg x₁ x₂ φ
  · exact zero_le_one

private lemma rawBallDiscrepancy_le_one {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ : V₁) (x₁ : V₁ → X)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ : V₂) (x₂ : V₂ → X) (k : ℕ) :
    rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k ≤ 1 := by
  classical unfold rawBallDiscrepancy
  split_ifs with h
  · obtain ⟨φ⟩ := h; have := finite_rootedBallIso G₁ o₁ G₂ o₂ k
    exact (ciInf_le (Set.finite_range _).bddBelow φ).trans (min_le_left _ _)
  · exact le_rfl

private lemma rawBallDiscrepancy_le_of_iso {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁} (x₁ : V₁ → X)
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ : V₂} (x₂ : V₂ → X) {k : ℕ}
    (φ : RootedBallIso G₁ o₁ G₂ o₂ k) :
    rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k ≤ isoBallCost x₁ x₂ φ := by
  classical unfold rawBallDiscrepancy
  split_ifs with h
  · have := finite_rootedBallIso G₁ o₁ G₂ o₂ k
    exact ciInf_le (Set.finite_range _).bddBelow φ
  · exact (h ⟨φ⟩).elim

private lemma exists_iso_eq_rawBallDiscrepancy {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁} (x₁ : V₁ → X)
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ : V₂} (x₂ : V₂ → X) {k : ℕ}
    (h : Nonempty (RootedBallIso G₁ o₁ G₂ o₂ k)) :
    ∃ φ : RootedBallIso G₁ o₁ G₂ o₂ k,
      isoBallCost x₁ x₂ φ = rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k := by
  classical
  have : Nonempty (RootedBallIso G₁ o₁ G₂ o₂ k) := h
  have := finite_rootedBallIso G₁ o₁ G₂ o₂ k
  obtain ⟨φ₀, hφ₀⟩ := Finite.exists_min
    (fun φ : RootedBallIso G₁ o₁ G₂ o₂ k ↦ isoBallCost x₁ x₂ φ)
  refine ⟨φ₀, le_antisymm ?_ (rawBallDiscrepancy_le_of_iso x₁ x₂ φ₀)⟩
  unfold rawBallDiscrepancy; split_ifs; exact le_ciInf hφ₀

private lemma rawBallDiscrepancy_of_isEmpty {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {G₁ : SimpleGraph V₁} {o₁ : V₁} (x₁ : V₁ → X)
    {G₂ : SimpleGraph V₂} {o₂ : V₂} (x₂ : V₂ → X) {k : ℕ}
    (h : ¬ Nonempty (RootedBallIso G₁ o₁ G₂ o₂ k)) :
    rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k = 1 := by
  classical unfold rawBallDiscrepancy; split_ifs; rfl

private lemma rawBallDiscrepancy_self {X : Type u} [PseudoMetricSpace X]
    {V : Type v} (G : SimpleGraph V) [G.LocallyFinite] (o : V) (x : V → X) (k : ℕ) :
    rawBallDiscrepancy G o x G o x k = 0 := by
  let idIso : RootedBallIso G o G o k := ⟨Iso.refl, rfl⟩
  exact le_antisymm ((rawBallDiscrepancy_le_of_iso x x idIso).trans
    ((isoBallCost_le_iff x x idIso zero_lt_one).mpr fun _ ↦ by simp [idIso]))
    (rawBallDiscrepancy_nonneg G o x G o x k)

private lemma rawBallDiscrepancy_symm_le {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} (H₁ : SimpleGraph V₁) [H₁.LocallyFinite] (r₁ : V₁)
    (y₁ : V₁ → X) (H₂ : SimpleGraph V₂) [H₂.LocallyFinite] (r₂ : V₂) (y₂ : V₂ → X) (k : ℕ) :
    rawBallDiscrepancy H₁ r₁ y₁ H₂ r₂ y₂ k ≤ rawBallDiscrepancy H₂ r₂ y₂ H₁ r₁ y₁ k := by
  by_cases h : Nonempty (RootedBallIso H₂ r₂ H₁ r₁ k)
  · obtain ⟨φ, hφ⟩ := exists_iso_eq_rawBallDiscrepancy y₂ y₁ h
    refine (rawBallDiscrepancy_le_of_iso y₁ y₂ φ.symm).trans (hφ ▸ ?_)
    have := (H₁.finite_metricBall r₁ k).to_subtype
    have := (H₂.finite_metricBall r₂ k).to_subtype
    have : Nonempty (H₁.metricBall r₁ k) := ⟨⟨r₁, H₁.self_mem_metricBall _ _⟩⟩
    let f : H₂.metricBall r₂ k → ℝ := fun w ↦ Dist.dist (y₂ w.1) (y₁ (φ.1 w).1)
    refine min_le_min_left 1 (ciSup_le fun v ↦ ?_)
    have hinv : (φ.1 (φ.symm.1 v)).1 = v.1 := congrArg Subtype.val (RelIso.apply_symm_apply φ.1 v)
    have hcomm : Dist.dist (y₁ v.1) (y₂ (φ.symm.1 v).1) = f (φ.symm.1 v) := by
      rw [_root_.dist_comm, ← hinv]
    rw [hcomm]; exact le_ciSup (f := f) (Set.finite_range f).bddAbove (φ.symm.1 v)
  · rw [rawBallDiscrepancy_of_isEmpty y₂ y₁ h]
    exact rawBallDiscrepancy_le_one H₁ r₁ y₁ H₂ r₂ y₂ k

private lemma rawBallDiscrepancy_symm {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ : V₁) (x₁ : V₁ → X)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ : V₂) (x₂ : V₂ → X) (k : ℕ) :
    rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k = rawBallDiscrepancy G₂ o₂ x₂ G₁ o₁ x₁ k :=
  le_antisymm (rawBallDiscrepancy_symm_le G₁ o₁ x₁ G₂ o₂ x₂ k)
    (rawBallDiscrepancy_symm_le G₂ o₂ x₂ G₁ o₁ x₁ k)

private lemma rawBallDiscrepancy_triangle {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} {V₃ : Type w}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ : V₁) (x₁ : V₁ → X)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ : V₂) (x₂ : V₂ → X)
    (G₃ : SimpleGraph V₃) [G₃.LocallyFinite] (o₃ : V₃) (x₃ : V₃ → X) (k : ℕ) :
    rawBallDiscrepancy G₁ o₁ x₁ G₃ o₃ x₃ k ≤
      rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k + rawBallDiscrepancy G₂ o₂ x₂ G₃ o₃ x₃ k := by
  by_cases h₁₂ : Nonempty (RootedBallIso G₁ o₁ G₂ o₂ k)
  · by_cases h₂₃ : Nonempty (RootedBallIso G₂ o₂ G₃ o₃ k)
    · obtain ⟨φ₁, hφ₁⟩ := exists_iso_eq_rawBallDiscrepancy x₁ x₂ h₁₂
      obtain ⟨φ₂, hφ₂⟩ := exists_iso_eq_rawBallDiscrepancy x₂ x₃ h₂₃
      refine (rawBallDiscrepancy_le_of_iso x₁ x₃ (φ₁.trans φ₂)).trans ?_
      rw [← hφ₁, ← hφ₂]
      by_cases hc : 1 ≤ isoBallCost x₁ x₂ φ₁ + isoBallCost x₂ x₃ φ₂
      · exact (min_le_left _ _).trans hc
      · push Not at hc
        have h1 := (isoBallCost_le_iff x₁ x₂ φ₁ (by linarith [isoBallCost_nonneg x₂ x₃ φ₂])).mp
          le_rfl
        have h2 := (isoBallCost_le_iff x₂ x₃ φ₂ (by linarith [isoBallCost_nonneg x₁ x₂ φ₁])).mp
          le_rfl
        exact (isoBallCost_le_iff x₁ x₃ (φ₁.trans φ₂) hc).mpr fun v ↦
          (_root_.dist_triangle _ (x₂ (φ₁.1 v).1) _).trans (add_le_add (h1 v) (h2 (φ₁.1 v)))
    · rw [rawBallDiscrepancy_of_isEmpty x₂ x₃ h₂₃]
      linarith [rawBallDiscrepancy_le_one G₁ o₁ x₁ G₃ o₃ x₃ k,
        rawBallDiscrepancy_nonneg G₁ o₁ x₁ G₂ o₂ x₂ k]
  · rw [rawBallDiscrepancy_of_isEmpty x₁ x₂ h₁₂]
    linarith [rawBallDiscrepancy_le_one G₁ o₁ x₁ G₃ o₃ x₃ k,
      rawBallDiscrepancy_nonneg G₂ o₂ x₂ G₃ o₃ x₃ k]

private lemma rawBallDiscrepancy_congr {X : Type u} [PseudoMetricSpace X]
    {V₁ V₁' V₂ V₂' : Type}
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {o₁ : V₁} {x₁ : V₁ → X}
    {G₁' : SimpleGraph V₁'} [G₁'.LocallyFinite] {o₁' : V₁'} {x₁' : V₁' → X}
    {G₂ : SimpleGraph V₂} [G₂.LocallyFinite] {o₂ : V₂} {x₂ : V₂ → X}
    {G₂' : SimpleGraph V₂'} [G₂'.LocallyFinite] {o₂' : V₂'} {x₂' : V₂' → X}
    (h₁ : ∃ φ₁ : G₁ ≃g G₁', φ₁ o₁ = o₁' ∧ ∀ v, x₁' (φ₁ v) = x₁ v)
    (h₂ : ∃ φ₂ : G₂ ≃g G₂', φ₂ o₂ = o₂' ∧ ∀ v, x₂' (φ₂ v) = x₂ v) (k : ℕ) :
    rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k = rawBallDiscrepancy G₁' o₁' x₁' G₂' o₂' x₂' k := by
  have hz : ∀ {W₁ W₂ : Type} {H₁ : SimpleGraph W₁} [H₁.LocallyFinite] {r₁ : W₁} {y₁ : W₁ → X}
      {H₂ : SimpleGraph W₂} [H₂.LocallyFinite] {r₂ : W₂} {y₂ : W₂ → X},
      (∃ φ : H₁ ≃g H₂, φ r₁ = r₂ ∧ ∀ v, y₂ (φ v) = y₁ v) →
      rawBallDiscrepancy H₁ r₁ y₁ H₂ r₂ y₂ k = 0 :=
    fun {W₁ W₂ H₁ _ r₁ y₁ H₂ _ r₂ y₂} ⟨φ, hr, hm⟩ ↦ by
      let bIso : RootedBallIso H₁ r₁ H₂ r₂ k :=
        ⟨isoInduceMetricBall φ hr k, isoInduceMetricBall_root φ hr k⟩
      refine le_antisymm ((rawBallDiscrepancy_le_of_iso y₁ y₂ bIso).trans
        ((isoBallCost_le_iff y₁ y₂ bIso zero_lt_one).mpr fun v ↦ ?_))
        (rawBallDiscrepancy_nonneg H₁ r₁ y₁ H₂ r₂ y₂ k)
      dsimp only [bIso]
      rw [isoInduceMetricBall_coe, hm v.1, _root_.dist_self]
  have e1 := hz h₁; have e2 := hz h₂
  have e1' : rawBallDiscrepancy G₁' o₁' x₁' G₁ o₁ x₁ k = 0 := by
    rw [rawBallDiscrepancy_symm, e1]
  have e2' : rawBallDiscrepancy G₂' o₂' x₂' G₂ o₂ x₂ k = 0 := by
    rw [rawBallDiscrepancy_symm, e2]
  linarith [rawBallDiscrepancy_triangle G₁ o₁ x₁ G₁' o₁' x₁' G₂ o₂ x₂ k,
    rawBallDiscrepancy_triangle G₁' o₁' x₁' G₂' o₂' x₂' G₂ o₂ x₂ k,
    rawBallDiscrepancy_triangle G₁' o₁' x₁' G₁ o₁ x₁ G₂' o₂' x₂' k,
    rawBallDiscrepancy_triangle G₁ o₁ x₁ G₂ o₂ x₂ G₂' o₂' x₂' k]

private def restrictRootedBallIso {V₁ : Type v₁} {V₂ : Type v₂}
    {G₁ : SimpleGraph V₁} {o₁ : V₁} {G₂ : SimpleGraph V₂} {o₂ : V₂} {k n : ℕ}
    (hkn : k ≤ n) (φ : RootedBallIso G₁ o₁ G₂ o₂ n) : RootedBallIso G₁ o₁ G₂ o₂ k :=
  let lift₁ (u : G₁.metricBall o₁ k) : G₁.metricBall o₁ n := ⟨u.1, G₁.metricBall_mono hkn u.2⟩
  let lift₂ (w : G₂.metricBall o₂ k) : G₂.metricBall o₂ n := ⟨w.1, G₂.metricBall_mono hkn w.2⟩
  let map₁ (u : G₁.metricBall o₁ k) : G₂.metricBall o₂ k :=
    ⟨(φ.1 (lift₁ u)).1, by
      have h := φ.1.edist_eq ⟨o₁, G₁.self_mem_metricBall o₁ n⟩ (lift₁ u)
      rw [φ.2, edist_induce_metricBall_eq, edist_induce_metricBall_eq] at h
      exact mem_metricBall_iff.mpr (h ▸ mem_metricBall_iff.mp u.2)⟩
  let map₂ (w : G₂.metricBall o₂ k) : G₁.metricBall o₁ k :=
    ⟨(φ.1.symm (lift₂ w)).1, by
      have h := φ.1.symm.edist_eq ⟨o₂, G₂.self_mem_metricBall o₂ n⟩ (lift₂ w)
      rw [(RelIso.symm_apply_eq φ.1).mpr φ.2.symm, edist_induce_metricBall_eq,
        edist_induce_metricBall_eq] at h
      exact mem_metricBall_iff.mpr (h ▸ mem_metricBall_iff.mp w.2)⟩
  ⟨{ toFun := map₁, invFun := map₂,
     left_inv := fun u ↦ by
       apply Subtype.ext; change (φ.1.symm (lift₂ (map₁ u))).1 = u.1
       have hEq : lift₂ (map₁ u) = φ.1 (lift₁ u) := Subtype.ext rfl
       rw [hEq, RelIso.symm_apply_apply],
     right_inv := fun w ↦ by
       apply Subtype.ext; change (φ.1 (lift₁ (map₂ w))).1 = w.1
       have hEq : lift₁ (map₂ w) = φ.1.symm (lift₂ w) := Subtype.ext rfl
       rw [hEq, RelIso.apply_symm_apply],
     map_rel_iff' := @fun u v ↦ φ.1.map_rel_iff' (a := lift₁ u) (b := lift₁ v) },
   by apply Subtype.ext; change (φ.1 ⟨o₁, _⟩).1 = o₂; exact congrArg Subtype.val φ.2⟩

private lemma rawBallDiscrepancy_mono {X : Type u} [PseudoMetricSpace X]
    {V₁ : Type v₁} {V₂ : Type v₂} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (o₁ : V₁) (x₁ : V₁ → X)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (o₂ : V₂) (x₂ : V₂ → X) {k n : ℕ} (hkn : k ≤ n) :
    rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k ≤ rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ n := by
  by_cases h : Nonempty (RootedBallIso G₁ o₁ G₂ o₂ n)
  · obtain ⟨φ, hφ⟩ := exists_iso_eq_rawBallDiscrepancy x₁ x₂ h
    refine (rawBallDiscrepancy_le_of_iso x₁ x₂ (restrictRootedBallIso hkn φ)).trans (hφ ▸ ?_)
    have := (G₁.finite_metricBall o₁ k).to_subtype
    have := (G₁.finite_metricBall o₁ n).to_subtype
    have : Nonempty (G₁.metricBall o₁ k) := ⟨⟨o₁, G₁.self_mem_metricBall _ _⟩⟩
    let f : G₁.metricBall o₁ n → ℝ := fun v ↦ Dist.dist (x₁ v.1) (x₂ (φ.1 v).1)
    exact min_le_min_left 1 (ciSup_le fun v ↦
      le_ciSup (f := f) (Set.finite_range f).bddAbove ⟨v.1, G₁.metricBall_mono hkn v.2⟩)
  · rw [rawBallDiscrepancy_of_isEmpty x₁ x₂ h]; exact rawBallDiscrepancy_le_one G₁ o₁ x₁ G₂ o₂ x₂ k

/-- Truncated radius-`k` discrepancy between two marked rooted graph classes: equals `1` if their
unmarked `k`-balls are non-isomorphic, and otherwise
`min 1 (inf_φ max_{v ∈ B_k} dist (x₁ v) (x₂ (φ v)))`. -/
noncomputable def LocalLimit.MarkedRootedGraphClass.ballDiscrepancy {X : Type u}
    [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) (k : ℕ) : ℝ :=
  MarkedRootedGraphClass.lift₂
    (fun G₁ _ _ o₁ x₁ G₂ _ _ o₂ x₂ ↦ rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k)
    (fun h₁ h₂ ↦ rawBallDiscrepancy_congr h₁ h₂ k) q₁ q₂

private lemma ballDiscrepancy_mk_small {X : Type u} [PseudoMetricSpace X]
    {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ : V₁)
    (x₁ : V₁ → X) (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ : V₂)
    (x₂ : V₂ → X) (k : ℕ) :
    (MarkedRootedGraphClass.mk G₁ h₁ o₁ x₁).ballDiscrepancy
      (MarkedRootedGraphClass.mk G₂ h₂ o₂ x₂) k = rawBallDiscrepancy G₁ o₁ x₁ G₂ o₂ x₂ k :=
  MarkedRootedGraphClass.lift₂_mk _ _ G₁ h₁ o₁ x₁ G₂ h₂ o₂ x₂

/-- Radius-`k` discrepancy is nonnegative. -/
theorem LocalLimit.MarkedRootedGraphClass.ballDiscrepancy_nonneg {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) (k : ℕ) : 0 ≤ q₁.ballDiscrepancy q₂ k := by
  induction q₁ using MarkedRootedGraphClass.ind with
  | _ V₁ G₁ h₁ o₁ x₁ =>
    induction q₂ using MarkedRootedGraphClass.ind with
    | _ V₂ G₂ h₂ o₂ x₂ =>
      rw [ballDiscrepancy_mk_small]; exact rawBallDiscrepancy_nonneg G₁ o₁ x₁ G₂ o₂ x₂ k

/-- Radius-`k` discrepancy is bounded above by `1`. -/
theorem LocalLimit.MarkedRootedGraphClass.ballDiscrepancy_le_one {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) (k : ℕ) : q₁.ballDiscrepancy q₂ k ≤ 1 := by
  induction q₁ using MarkedRootedGraphClass.ind with
  | _ V₁ G₁ h₁ o₁ x₁ =>
    induction q₂ using MarkedRootedGraphClass.ind with
    | _ V₂ G₂ h₂ o₂ x₂ =>
      rw [ballDiscrepancy_mk_small]; exact rawBallDiscrepancy_le_one G₁ o₁ x₁ G₂ o₂ x₂ k

/-- Radius-`k` discrepancy is monotone in the radius `k`. -/
theorem LocalLimit.MarkedRootedGraphClass.ballDiscrepancy_mono {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) {k n : ℕ} (hkn : k ≤ n) :
    q₁.ballDiscrepancy q₂ k ≤ q₁.ballDiscrepancy q₂ n := by
  induction q₁ using MarkedRootedGraphClass.ind with
  | _ V₁ G₁ h₁ o₁ x₁ =>
    induction q₂ using MarkedRootedGraphClass.ind with
    | _ V₂ G₂ h₂ o₂ x₂ =>
      rw [ballDiscrepancy_mk_small, ballDiscrepancy_mk_small]
      exact rawBallDiscrepancy_mono G₁ o₁ x₁ G₂ o₂ x₂ hkn

/-- `ballDiscrepancy q₁ q₂ k < ε` (for `0 < ε ≤ 1`) is equivalent to `ApproxBallIso q₁ q₂ k ε`. -/
theorem LocalLimit.MarkedRootedGraphClass.ballDiscrepancy_lt_iff {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) (k : ℕ) {ε : ℝ} (hε1 : ε ≤ 1) :
    q₁.ballDiscrepancy q₂ k < ε ↔ q₁.ApproxBallIso q₂ k ε := by
  induction q₁ using MarkedRootedGraphClass.ind with
  | _ V₁ G₁ h₁ o₁ x₁ =>
    induction q₂ using MarkedRootedGraphClass.ind with
    | _ V₂ G₂ h₂ o₂ x₂ =>
      rw [ballDiscrepancy_mk_small, MarkedRootedGraphClass.approxBallIso_mk_iff]
      refine ⟨fun hlt ↦ ?_, fun ⟨φ, hφr, hφd⟩ ↦
        (rawBallDiscrepancy_le_of_iso x₁ x₂ ⟨φ, hφr⟩).trans_lt
          ((isoBallCost_lt_iff x₁ x₂ _ hε1).mpr hφd)⟩
      have hne : Nonempty (RootedBallIso G₁ o₁ G₂ o₂ k) := by
        by_contra h; rw [rawBallDiscrepancy_of_isEmpty x₁ x₂ h] at hlt; linarith
      obtain ⟨φ, hφ⟩ := exists_iso_eq_rawBallDiscrepancy x₁ x₂ hne
      rw [← hφ, isoBallCost_lt_iff x₁ x₂ φ hε1] at hlt; exact ⟨φ.1, φ.2, hlt⟩

private lemma summable_inv_two_pow_shift (m : ℕ) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m + 1) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
    fun _ _ h ↦ by omega

private lemma tsum_inv_two_pow_shift (m : ℕ) :
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + m + 1) = (2 : ℝ)⁻¹ ^ m := by
  have h : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m + 1)) =
      fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * (2 : ℝ)⁻¹ ^ k := funext fun k ↦ by
    rw [← pow_add]; congr 1; omega
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ]; ring

private lemma summable_ballDiscrepancy {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (q₁.ballDiscrepancy_nonneg q₂ (k + 1)))
    (fun k ↦ mul_le_of_le_one_right (by positivity) (q₁.ballDiscrepancy_le_one q₂ (k + 1)))
    (summable_inv_two_pow_shift 0)

/-- Benjamini–Schramm–Lacker distance on `MarkedRootedGraphClass X`:
`d_*(q₁, q₂) = ∑' k : ℕ, 2⁻¹ ^ (k + 1) * ballDiscrepancy q₁ q₂ (k + 1)`. -/
noncomputable def LocalLimit.MarkedRootedGraphClass.localDist {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1)

/-- Definitional unfolding of `MarkedRootedGraphClass.localDist`. -/
theorem LocalLimit.MarkedRootedGraphClass.localDist_def {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) :
    q₁.localDist q₂ = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1) := by rfl

/-- Pseudometric space structure on `MarkedRootedGraphClass X` induced by the
Benjamini–Schramm–Lacker local distance. -/
noncomputable instance LocalLimit.instPseudoMetricSpaceMarkedRootedGraphClass
    {X : Type u} [PseudoMetricSpace X] : PseudoMetricSpace (MarkedRootedGraphClass X) where
  dist := MarkedRootedGraphClass.localDist
  dist_self q := by
    have h0 : ∀ k : ℕ, q.ballDiscrepancy q (k + 1) = 0 := fun k ↦ by
      induction q using MarkedRootedGraphClass.ind with
      | _ V G hc o x => rw [ballDiscrepancy_mk_small]; exact rawBallDiscrepancy_self G o x (k + 1)
    simp [MarkedRootedGraphClass.localDist_def, h0]
  dist_comm q₁ q₂ := by
    have hs : ∀ k : ℕ, q₁.ballDiscrepancy q₂ (k + 1) = q₂.ballDiscrepancy q₁ (k + 1) := fun k ↦ by
      induction q₁ using MarkedRootedGraphClass.ind with
      | _ V₁ G₁ h₁ o₁ x₁ =>
        induction q₂ using MarkedRootedGraphClass.ind with
        | _ V₂ G₂ h₂ o₂ x₂ =>
          rw [ballDiscrepancy_mk_small, ballDiscrepancy_mk_small]
          exact rawBallDiscrepancy_symm G₁ o₁ x₁ G₂ o₂ x₂ (k + 1)
    simp [MarkedRootedGraphClass.localDist_def, hs]
  dist_triangle q₁ q₂ q₃ := by
    simp only [MarkedRootedGraphClass.localDist_def]
    rw [← (summable_ballDiscrepancy q₁ q₂).tsum_add (summable_ballDiscrepancy q₂ q₃)]
    refine (summable_ballDiscrepancy q₁ q₃).tsum_le_tsum (fun k ↦ ?_)
      ((summable_ballDiscrepancy q₁ q₂).add (summable_ballDiscrepancy q₂ q₃))
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    induction q₁ using MarkedRootedGraphClass.ind with
    | _ V₁ G₁ h₁ o₁ x₁ =>
      induction q₂ using MarkedRootedGraphClass.ind with
      | _ V₂ G₂ h₂ o₂ x₂ =>
        induction q₃ using MarkedRootedGraphClass.ind with
        | _ V₃ G₃ h₃ o₃ x₃ =>
          simp only [ballDiscrepancy_mk_small]
          exact rawBallDiscrepancy_triangle G₁ o₁ x₁ G₂ o₂ x₂ G₃ o₃ x₃ (k + 1)

/-- Canonical Borel measurable space structure on `MarkedRootedGraphClass X`. -/
noncomputable instance LocalLimit.instMeasurableSpaceMarkedRootedGraphClass
    {X : Type u} [PseudoMetricSpace X] : MeasurableSpace (MarkedRootedGraphClass X) :=
  borel (MarkedRootedGraphClass X)

/-- `MarkedRootedGraphClass X` is equipped with its Borel σ-algebra. -/
instance LocalLimit.instBorelSpaceMarkedRootedGraphClass {X : Type u} [PseudoMetricSpace X] :
    BorelSpace (MarkedRootedGraphClass X) :=
  ⟨rfl⟩

/-- Explicit series formula for `dist` on `MarkedRootedGraphClass X`. -/
theorem LocalLimit.MarkedRootedGraphClass.dist_eq_tsum {X : Type u} [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) :
    Dist.dist q₁ q₂ = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1) := by rfl

/-- Single-term lower bound on `dist q₁ q₂` from the `(k + 1)`-st ball discrepancy. -/
theorem LocalLimit.MarkedRootedGraphClass.mul_ballDiscrepancy_le_dist {X : Type u}
    [PseudoMetricSpace X]
    (q₁ q₂ : MarkedRootedGraphClass X) (k : ℕ) :
    (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1) ≤ Dist.dist q₁ q₂ :=
  (summable_ballDiscrepancy q₁ q₂).le_tsum k fun n _ ↦
    mul_nonneg (by positivity) (q₁.ballDiscrepancy_nonneg q₂ (n + 1))

/-- Metric space structure on `MarkedRootedGraphClass X` when `X` is a metric space. -/
noncomputable instance LocalLimit.instMetricSpaceMarkedRootedGraphClass {X : Type u} [MetricSpace X]
    :
    MetricSpace (MarkedRootedGraphClass X) where
  eq_of_dist_eq_zero {q₁ q₂} h := by
    refine (MarkedRootedGraphClass.eq_iff_forall_ball_eq q₁ q₂).mpr fun k ↦ ?_
    have hnonneg : ∀ n : ℕ, 0 ≤ (2 : ℝ)⁻¹ ^ (n + 1) * q₁.ballDiscrepancy q₂ (n + 1) :=
      fun n ↦ mul_nonneg (by positivity) (q₁.ballDiscrepancy_nonneg q₂ (n + 1))
    have hterm : (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1) = 0 :=
      le_antisymm (((summable_ballDiscrepancy q₁ q₂).le_tsum k
        fun n _ ↦ hnonneg n).trans_eq h) (hnonneg k)
    have hzero : q₁.ballDiscrepancy q₂ (k + 1) = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (by positivity)
    induction q₁ using MarkedRootedGraphClass.ind with
    | _ V₁ G₁ h₁ o₁ x₁ =>
      induction q₂ using MarkedRootedGraphClass.ind with
      | _ V₂ G₂ h₂ o₂ x₂ =>
        rw [ballDiscrepancy_mk_small] at hzero
        have hne : Nonempty (RootedBallIso G₁ o₁ G₂ o₂ (k + 1)) := by
          by_contra hempty; rw [rawBallDiscrepancy_of_isEmpty x₁ x₂ hempty] at hzero
          norm_num at hzero
        obtain ⟨φ, hφ⟩ := exists_iso_eq_rawBallDiscrepancy x₁ x₂ hne
        have hdist := (isoBallCost_le_iff x₁ x₂ φ zero_lt_one).mp (hφ.trans hzero).le
        rw [MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.ball_mk,
          MarkedRootedGraphClass.mk_eq_iff]
        exact ⟨φ.1, φ.2, fun v ↦ (_root_.dist_eq_zero.mp (le_antisymm (hdist v) dist_nonneg)).symm⟩

private lemma unmarked_ball_eq_iff_nonempty {V₁ V₂ : Type}
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (h₁ : G₁.Connected) (o₁ : V₁)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (h₂ : G₂.Connected) (o₂ : V₂) (k : ℕ) :
    (CountableRootedGraphClass.mk G₁ h₁ o₁).ball k =
      (CountableRootedGraphClass.mk G₂ h₂ o₂).ball k ↔ Nonempty (RootedBallIso G₁ o₁ G₂ o₂ k) := by
  rw [CountableRootedGraphClass.ball_mk, CountableRootedGraphClass.ball_mk,
    CountableRootedGraphClass.mk_eq_iff]
  exact ⟨fun ⟨φ, hr⟩ ↦ ⟨⟨φ, hr⟩⟩, fun ⟨⟨φ, hr⟩⟩ ↦ ⟨φ, hr⟩⟩

/-- On unmarked graphs `CountableRootedGraphClass`, the radius-`k` discrepancy vanishes if and only
if the `k`-balls coincide. -/
@[simp]
theorem CountableRootedGraphClass.ballDiscrepancy_eq_zero_iff
    (q₁ q₂ : CountableRootedGraphClass) (k : ℕ) :
    q₁.ballDiscrepancy q₂ k = 0 ↔ q₁.ball k = q₂.ball k := by
  induction q₁ using CountableRootedGraphClass.ind with
  | _ V₁ G₁ h₁ o₁ =>
    induction q₂ using CountableRootedGraphClass.ind with
    | _ V₂ G₂ h₂ o₂ =>
      rw [unmarked_ball_eq_iff_nonempty, CountableRootedGraphClass.mk_def,
        CountableRootedGraphClass.mk_def, ballDiscrepancy_mk_small]
      refine ⟨fun h0 ↦ by
          by_contra h; rw [rawBallDiscrepancy_of_isEmpty _ _ h] at h0; norm_num at h0,
        fun ⟨φ⟩ ↦ le_antisymm ((rawBallDiscrepancy_le_of_iso _ _ φ).trans
          ((isoBallCost_le_iff _ _ φ zero_lt_one).mpr fun _ ↦ by simp))
          (rawBallDiscrepancy_nonneg G₁ o₁ _ G₂ o₂ _ k)⟩

/-- On unmarked graphs `CountableRootedGraphClass`, the radius-`k` discrepancy equals `1` if and
only if the `k`-balls are distinct. -/
@[simp]
theorem CountableRootedGraphClass.ballDiscrepancy_eq_one_iff
    (q₁ q₂ : CountableRootedGraphClass) (k : ℕ) :
    q₁.ballDiscrepancy q₂ k = 1 ↔ q₁.ball k ≠ q₂.ball k := by
  induction q₁ using CountableRootedGraphClass.ind with
  | _ V₁ G₁ h₁ o₁ =>
    induction q₂ using CountableRootedGraphClass.ind with
    | _ V₂ G₂ h₂ o₂ =>
      rw [ne_eq, unmarked_ball_eq_iff_nonempty, CountableRootedGraphClass.mk_def,
        CountableRootedGraphClass.mk_def, ballDiscrepancy_mk_small]
      refine ⟨fun h1 ⟨φ⟩ ↦ ?_, rawBallDiscrepancy_of_isEmpty _ _⟩
      have h0 : rawBallDiscrepancy G₁ o₁ (fun _ ↦ ()) G₂ o₂ (fun _ ↦ ()) k = 0 :=
        le_antisymm ((rawBallDiscrepancy_le_of_iso _ _ φ).trans
          ((isoBallCost_le_iff _ _ φ zero_lt_one).mpr fun _ ↦ by simp))
          (rawBallDiscrepancy_nonneg G₁ o₁ _ G₂ o₂ _ k)
      linarith

/-- Exact indicator-series identity for the metric on unmarked rooted graphs
`CountableRootedGraphClass`. -/
theorem CountableRootedGraphClass.dist_eq_tsum (q₁ q₂ : CountableRootedGraphClass) :
    Dist.dist q₁ q₂ =
      ∑' k : ℕ, {n : ℕ | q₁.ball (n + 1) ≠ q₂.ball (n + 1)}.indicator
        (fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)) k := by
  rw [MarkedRootedGraphClass.dist_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  by_cases heq : q₁.ball (k + 1) = q₂.ball (k + 1)
  · rw [(CountableRootedGraphClass.ballDiscrepancy_eq_zero_iff q₁ q₂ (k + 1)).mpr heq, mul_zero,
      Set.indicator_of_notMem (by simp [heq])]
  · rw [(CountableRootedGraphClass.ballDiscrepancy_eq_one_iff q₁ q₂ (k + 1)).mpr heq, mul_one,
      Set.indicator_of_mem (by simp [heq])]

/-- Ultrametric infimum formula for the metric on unmarked rooted graphs
`CountableRootedGraphClass`. -/
theorem CountableRootedGraphClass.dist_eq_iInf (q₁ q₂ : CountableRootedGraphClass) :
    Dist.dist q₁ q₂ = ⨅ k : {k : ℕ // q₁.ball k = q₂.ball k}, (2 : ℝ)⁻¹ ^ (k.1 : ℕ) := by
  classical
  have : Nonempty {k : ℕ // q₁.ball k = q₂.ball k} := ⟨⟨0, ball_zero_eq q₁ q₂⟩⟩
  have hbdd : BddBelow (Set.range fun k : {k : ℕ // q₁.ball k = q₂.ball k} ↦
      (2 : ℝ)⁻¹ ^ (k.1 : ℕ)) := ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
  by_cases heq : q₁ = q₂
  · subst heq; rw [_root_.dist_self]
    refine le_antisymm (le_ciInf fun _ ↦ by positivity) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    rw [zero_add]; exact (ciInf_le hbdd ⟨N, rfl⟩).trans hN.le
  · have hnot : ∃ n : ℕ, q₁.ball n ≠ q₂.ball n := by
      by_contra hall; push Not at hall
      exact heq ((CountableRootedGraphClass.eq_iff_forall_ball_eq q₁ q₂).mpr hall)
    let n₀ := Nat.find hnot
    have hn₀ : q₁.ball n₀ ≠ q₂.ball n₀ := Nat.find_spec hnot
    have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hn₀ (h0 ▸ ball_zero_eq q₁ q₂)
    let m := n₀ - 1
    have hlt_eq : ∀ k ≤ m, q₁.ball k = q₂.ball k := fun k hk ↦ by
      by_contra hne; exact Nat.find_min hnot (by omega : k < n₀) hne
    have hge_ne : ∀ k ≥ n₀, q₁.ball k ≠ q₂.ball k := fun k hk hkeq ↦ by
      have := congrArg (MarkedRootedGraphClass.ball n₀) hkeq
      rw [MarkedRootedGraphClass.ball_ball_of_le hk,
        MarkedRootedGraphClass.ball_ball_of_le hk] at this
      exact hn₀ this
    have hdist_eq : Dist.dist q₁ q₂ = (2 : ℝ)⁻¹ ^ m := by
      rw [CountableRootedGraphClass.dist_eq_tsum]
      let S : Set ℕ := {n : ℕ | q₁.ball (n + 1) ≠ q₂.ball (n + 1)}
      have hterm : ∀ k : ℕ,
          S.indicator (fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)) k =
          if k < m then 0 else (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
        split_ifs with hkm
        · exact Set.indicator_of_notMem (fun h : k ∈ S ↦ h (hlt_eq (k + 1) (by omega))) _
        · exact Set.indicator_of_mem (hge_ne (k + 1) (by omega) : k ∈ S) _
      rw [tsum_congr hterm]
      have hsum : Summable (fun k : ℕ ↦ if k < m then (0 : ℝ) else (2 : ℝ)⁻¹ ^ (k + 1)) :=
        (summable_inv_two_pow_shift 0).of_nonneg_of_le
          (fun k ↦ by split_ifs <;> positivity)
          (fun k ↦ by split_ifs; exacts [by positivity, le_rfl])
      rw [← hsum.sum_add_tsum_nat_add m]
      have hleft : ∑ k ∈ Finset.range m, (if k < m then (0 : ℝ) else (2 : ℝ)⁻¹ ^ (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hk)).elim
      have hright : (∑' k : ℕ, if k + m < m then (0 : ℝ) else (2 : ℝ)⁻¹ ^ (k + m + 1)) =
          (2 : ℝ)⁻¹ ^ m := by
        simpa only [show ∀ k : ℕ, ¬ k + m < m from fun k ↦ by omega, ↓reduceIte] using
          tsum_inv_two_pow_shift m
      rw [hleft, zero_add, hright]
    rw [hdist_eq]
    refine le_antisymm (le_ciInf fun ⟨k, hk⟩ ↦ ?_) (ciInf_le hbdd ⟨m, hlt_eq m le_rfl⟩)
    have hkm : k ≤ m := by by_contra hgt; exact hge_ne k (by omega) hk
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hkm

/-- Same-graph Lipschitz bound: if two mark assignments `x, y : V → X` on the same rooted graph
satisfy `dist (x v) (y v) ≤ C` for every vertex `v`, then their local distance is at most
`min 1 C`. -/
theorem LocalLimit.MarkedRootedGraphClass.dist_mk_le_min_one {X : Type u} [PseudoMetricSpace X]
    {V : Type v}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V) (x y : V → X)
    {C : ℝ} (hxy : ∀ v : V, Dist.dist (x v) (y v) ≤ C) :
    Dist.dist (MarkedRootedGraphClass.mk G hconn o x) (MarkedRootedGraphClass.mk G hconn o y) ≤
      min 1 C := by
  obtain ⟨S, H, hLF, hc, r, x', heq⟩ := (MarkedRootedGraphClass.mk G hconn o x).exists_nat_rep
  let _ : H.LocallyFinite := hLF
  obtain ⟨φ, hr, hm⟩ := MarkedRootedGraphClass.mk_eq_iff.mp heq
  have heqy : MarkedRootedGraphClass.mk H hc r (y ∘ φ) =
      MarkedRootedGraphClass.mk G hconn o y :=
    MarkedRootedGraphClass.mk_eq_iff.mpr ⟨φ, hr, fun _ ↦ rfl⟩
  rw [← heq, ← heqy]
  have hdisc : ∀ k : ℕ,
      (MarkedRootedGraphClass.mk H hc r x').ballDiscrepancy
        (MarkedRootedGraphClass.mk H hc r (y ∘ φ)) (k + 1) ≤ min 1 C := fun k ↦ by
    rw [ballDiscrepancy_mk_small]
    refine (rawBallDiscrepancy_le_of_iso x' (y ∘ φ)
      (⟨Iso.refl, rfl⟩ : RootedBallIso H r H r (k + 1))).trans ?_
    have := (H.finite_metricBall r (k + 1)).to_subtype
    have : Nonempty (H.metricBall r (k + 1)) := ⟨⟨r, H.self_mem_metricBall _ _⟩⟩
    exact min_le_min_left 1 (ciSup_le fun v ↦ by
      change Dist.dist (x' v.1) (y (φ v.1)) ≤ C; rw [← hm v.1]; exact hxy (φ v.1))
  rw [MarkedRootedGraphClass.dist_eq_tsum]
  calc ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * _
      ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 C :=
        (summable_ballDiscrepancy _ _).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_left (hdisc k) (by positivity))
          ((summable_inv_two_pow_shift 0).mul_right _)
    _ = (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) * min 1 C := tsum_mul_right
    _ = min 1 C := by simpa using congrArg (· * min 1 C) (tsum_inv_two_pow_shift 0)

/-- Same-graph Lipschitz bound: if `∀ v, dist (x v) (y v) ≤ C`, then
`dist (mk G hconn o x) (mk G hconn o y) ≤ C`. -/
theorem LocalLimit.MarkedRootedGraphClass.dist_mk_le_of_forall_dist_le {X : Type u}
    [PseudoMetricSpace X]
    {V : Type v} (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (o : V)
    (x y : V → X) {C : ℝ} (hxy : ∀ v : V, Dist.dist (x v) (y v) ≤ C) :
    Dist.dist (MarkedRootedGraphClass.mk G hconn o x) (MarkedRootedGraphClass.mk G hconn o y) ≤ C :=
  (dist_mk_le_min_one G hconn o x y hxy).trans (min_le_right 1 C)

/-- Upper bound on `dist q₁ q₂` from a radius-`N` discrepancy bound. -/
theorem LocalLimit.MarkedRootedGraphClass.dist_le_of_ballDiscrepancy_le {X : Type u}
    [PseudoMetricSpace X]
    {q₁ q₂ : MarkedRootedGraphClass X} {N : ℕ} {ε : ℝ}
    (hN : q₁.ballDiscrepancy q₂ (N + 1) ≤ ε) :
    Dist.dist q₁ q₂ ≤ ε + (2 : ℝ)⁻¹ ^ (N + 1) := by
  have hmono : ∀ k ≤ N, q₁.ballDiscrepancy q₂ (k + 1) ≤ ε := fun k hk ↦
    (q₁.ballDiscrepancy_mono q₂ (Nat.add_le_add_right hk 1)).trans hN
  have hε0 : 0 ≤ ε := (q₁.ballDiscrepancy_nonneg q₂ (N + 1)).trans hN
  rw [MarkedRootedGraphClass.dist_eq_tsum,
    ← (summable_ballDiscrepancy q₁ q₂).sum_add_tsum_nat_add (N + 1)]
  have hhead : ∑ k ∈ Finset.range (N + 1),
      (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1) ≤ ε :=
    calc ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (k + 1) * q₁.ballDiscrepancy q₂ (k + 1)
        ≤ ∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (k + 1) * ε :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (hmono k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (by positivity)
      _ = (∑ k ∈ Finset.range (N + 1), (2 : ℝ)⁻¹ ^ (k + 1)) * ε := (Finset.sum_mul ..).symm
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          (((summable_inv_two_pow_shift 0).sum_le_tsum (Finset.range (N + 1))
            (fun _ _ ↦ by positivity)).trans_eq (by simpa using tsum_inv_two_pow_shift 0)) hε0
      _ = ε := one_mul ε
  have htail : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (N + 1) + 1) *
      q₁.ballDiscrepancy q₂ (k + (N + 1) + 1) ≤ (2 : ℝ)⁻¹ ^ (N + 1) :=
    calc ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (N + 1) + 1) * q₁.ballDiscrepancy q₂ (k + (N + 1) + 1)
        ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (N + 1) + 1) :=
          ((summable_ballDiscrepancy q₁ q₂).comp_injective (fun _ _ h ↦ by omega)).tsum_le_tsum
            (fun k ↦ mul_le_of_le_one_right (by positivity) (q₁.ballDiscrepancy_le_one q₂ _))
            (summable_inv_two_pow_shift (N + 1))
      _ = (2 : ℝ)⁻¹ ^ (N + 1) := tsum_inv_two_pow_shift (N + 1)
  exact add_le_add hhead htail

private lemma approxBallIso_mono_eps {X : Type u} [PseudoMetricSpace X]
    {q₁ q₂ : MarkedRootedGraphClass X} {k : ℕ} {δ ε : ℝ} (hδε : δ ≤ ε)
    (h : q₁.ApproxBallIso q₂ k δ) : q₁.ApproxBallIso q₂ k ε := by
  revert h
  induction q₁ using MarkedRootedGraphClass.ind with
  | _ V₁ G₁ h₁ o₁ x₁ =>
    induction q₂ using MarkedRootedGraphClass.ind with
    | _ V₂ G₂ h₂ o₂ x₂ =>
      simp only [MarkedRootedGraphClass.approxBallIso_mk_iff]
      rintro ⟨φ, hr, hd⟩
      exact ⟨φ, hr, fun v ↦ (hd v).trans_le hδε⟩

/-- Metrization theorem: convergence in the metric space `MarkedRootedGraphClass X` is equivalent
to Benjamini–Schramm–Lacker local convergence `TendstoLocally`. -/
theorem LocalLimit.MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally {ι : Type*} {X : Type u}
    [PseudoMetricSpace X] {qs : ι → MarkedRootedGraphClass X} {l : Filter ι}
    {q : MarkedRootedGraphClass X} :
    Filter.Tendsto qs l (nhds q) ↔ MarkedRootedGraphClass.TendstoLocally qs l q := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h k ε hε
    let δ : ℝ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    filter_upwards [h _ (mul_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1)) hδ)] with i hi
    have hlt_k1 : (qs i).ballDiscrepancy q (k + 1) < δ :=
      (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1))).mp
        (((qs i).mul_ballDiscrepancy_le_dist q k).trans_lt hi)
    exact approxBallIso_mono_eps (min_le_left ε 1)
      (((qs i).ballDiscrepancy_lt_iff q k (min_le_right _ _)).mp
        (((qs i).ballDiscrepancy_mono q (Nat.le_succ k)).trans_lt hlt_k1))
  · intro hloc ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let δ : ℝ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
    filter_upwards [hloc (N + 1) δ hδ] with i hi
    have hdisc := ((qs i).ballDiscrepancy_lt_iff q (N + 1) (min_le_right _ _)).mpr hi
    have hpow : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
    linarith [dist_le_of_ballDiscrepancy_le hdisc.le, min_le_left (ε / 2) 1]

/-- Metrization theorem for unmarked rooted graphs `CountableRootedGraphClass`: metric convergence
is equivalent to eventual equality of every finite radius-`k` ball. -/
theorem CountableRootedGraphClass.tendsto_nhds_iff_tendstoLocally {ι : Type*}
    {qs : ι → CountableRootedGraphClass} {l : Filter ι} {q : CountableRootedGraphClass} :
    Filter.Tendsto qs l (nhds q) ↔ CountableRootedGraphClass.TendstoLocally qs l q := by
  rw [MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally]
  constructor
  · intro h k
    filter_upwards [h k 1 zero_lt_one] with i hi
    have hlt := ((qs i).ballDiscrepancy_lt_iff q k le_rfl).mpr hi
    by_contra hne
    rw [(CountableRootedGraphClass.ballDiscrepancy_eq_one_iff (qs i) q k).mpr hne] at hlt
    exact lt_irrefl _ hlt
  · intro h k ε hε
    filter_upwards [h k] with i hi
    have h0 : (qs i).ballDiscrepancy q k = 0 :=
      (CountableRootedGraphClass.ballDiscrepancy_eq_zero_iff (qs i) q k).mpr hi
    let δ : ℝ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    exact approxBallIso_mono_eps (min_le_left ε 1)
      (((qs i).ballDiscrepancy_lt_iff q k (min_le_right _ _)).mp (h0 ▸ hδ))

/-- Continuous maps `f : X → Y` induce continuous mark pushforwards `mapMarks f`. -/
theorem LocalLimit.MarkedRootedGraphClass.continuous_mapMarks {X : Type u} {Y : Type w}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f) :
    Continuous (MarkedRootedGraphClass.mapMarks f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro q
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    rw [ContinuousAt, MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally]
    intro k ε hε
    have hδ_ex : ∀ v : G.metricBall o k,
        ∃ δ > 0, ∀ a : X, Dist.dist a (x v.1) < δ → Dist.dist (f a) (f (x v.1)) < ε :=
      fun _ ↦ Metric.continuousAt_iff.mp hf.continuousAt ε hε
    let _ : Fintype (G.metricBall o k) := (G.finite_metricBall o k).fintype
    have : Nonempty (G.metricBall o k) := ⟨⟨o, G.self_mem_metricBall o k⟩⟩
    let δ_of : G.metricBall o k → ℝ := fun v ↦ (hδ_ex v).choose
    let S : Finset ℝ := Finset.univ.image δ_of
    have hS : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let δ : ℝ := S.min' hS
    have hδ_pos : 0 < δ := by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      change 0 < S.min' hS; rw [← hv]; exact (hδ_ex v).choose_spec.1
    have hnhds : ∀ᶠ q' in nhds (MarkedRootedGraphClass.mk G hconn o x),
        q'.ApproxBallIso (MarkedRootedGraphClass.mk G hconn o x) k δ :=
      (MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp Filter.tendsto_id) k δ hδ_pos
    filter_upwards [hnhds] with q' hq'
    induction q' using MarkedRootedGraphClass.ind with
    | _ V' G' hconn' o' x' =>
      rw [MarkedRootedGraphClass.mapMarks_mk, MarkedRootedGraphClass.mapMarks_mk,
        MarkedRootedGraphClass.approxBallIso_mk_iff]
      rw [MarkedRootedGraphClass.approxBallIso_mk_iff] at hq'
      obtain ⟨φ, hr, hd⟩ := hq'
      exact ⟨φ, hr, fun v ↦ (hδ_ex (φ v)).choose_spec.2 (x' v.1) ((hd v).trans_le
        (Finset.min'_le S _ (Finset.mem_image_of_mem δ_of (Finset.mem_univ (φ v)))))⟩

/-- Forgetting vertex marks is continuous on `MarkedRootedGraphClass X`. -/
theorem LocalLimit.MarkedRootedGraphClass.continuous_forgetMarks {X : Type u} [PseudoMetricSpace X]
    :
    Continuous (MarkedRootedGraphClass.forgetMarks (X := X)) := by
  have hfun : (MarkedRootedGraphClass.forgetMarks (X := X)) =
      MarkedRootedGraphClass.mapMarks (fun _ : X ↦ ()) :=
    funext MarkedRootedGraphClass.forgetMarks_def
  rw [hfun]; exact MarkedRootedGraphClass.continuous_mapMarks continuous_const

/-- Extracting the root mark `rootMark : MarkedRootedGraphClass X → X` is continuous. -/
theorem LocalLimit.MarkedRootedGraphClass.continuous_rootMark {X : Type u} [PseudoMetricSpace X] :
    Continuous (MarkedRootedGraphClass.rootMark (X := X)) := by
  rw [continuous_iff_continuousAt]
  intro q; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp Filter.tendsto_id)
    0 ε hε] with q' hq'
  dsimp only [id] at hq'
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    induction q' using MarkedRootedGraphClass.ind with
    | _ V' G' hconn' o' x' =>
      rw [MarkedRootedGraphClass.rootMark_mk, MarkedRootedGraphClass.rootMark_mk]
      rw [MarkedRootedGraphClass.approxBallIso_mk_iff] at hq'
      obtain ⟨φ, hr, hd⟩ := hq'
      have h0 := hd ⟨o', G'.self_mem_metricBall o' 0⟩; rwa [hr] at h0

/-- Truncating to the closed `r`-ball `ball r : MarkedRootedGraphClass X → MarkedRootedGraphClass X`
is continuous for every `r : ℕ`. -/
theorem LocalLimit.MarkedRootedGraphClass.continuous_ball {X : Type u} [PseudoMetricSpace X] (r : ℕ)
    :
    Continuous (MarkedRootedGraphClass.ball (X := X) r) := by
  rw [continuous_iff_continuousAt]
  intro q; rw [ContinuousAt, MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally]
  intro k ε hε
  filter_upwards [(MarkedRootedGraphClass.tendsto_nhds_iff_tendstoLocally.mp Filter.tendsto_id)
    (max r k) ε hε] with q' hq'
  dsimp only [id] at hq'
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    induction q' using MarkedRootedGraphClass.ind with
    | _ V' G' hconn' o' x' =>
      rw [MarkedRootedGraphClass.approxBallIso_mk_iff] at hq'
      obtain ⟨φ, hr, hd⟩ := hq'
      let ψ : RootedBallIso G' o' G o r :=
        restrictRootedBallIso (le_max_left r k) ⟨φ, hr⟩
      rw [MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.ball_mk,
        MarkedRootedGraphClass.approxBallIso_mk_iff]
      refine ⟨isoInduceMetricBall ψ.1 ψ.2 k, isoInduceMetricBall_root ψ.1 ψ.2 k, fun v ↦ ?_⟩
      have hv_max : v.1.1 ∈ G'.metricBall o' (max r k) :=
        G'.metricBall_mono (le_max_left r k) v.1.2
      rw [isoInduceMetricBall_coe]
      exact hd ⟨v.1.1, hv_max⟩

private lemma rootDegree_ball_succ {X : Type u} (k : ℕ) (q : MarkedRootedGraphClass X) :
    (q.ball (k + 1)).rootDegree = q.rootDegree := by
  induction q using MarkedRootedGraphClass.ind with
  | _ V G hconn o x =>
    rw [MarkedRootedGraphClass.ball_mk, MarkedRootedGraphClass.rootDegree_mk,
      MarkedRootedGraphClass.rootDegree_mk, ← SimpleGraph.card_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun w ↦ ⟨⟨w.1, mem_metricBall_iff_exists_walk.mpr
          ⟨Walk.cons ((G.mem_neighborSet o w.1).mp w.2) Walk.nil,
            by simp only [Walk.length_cons, Walk.length_nil]; omega⟩⟩, w.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }

/-- Exact distance separation witness: the unmarked local distance between the single-vertex graph
and the rooted integer line graph `SimpleGraph.intLineGraph` equals `1`. -/
theorem dist_bot_unit_intLineGraph_eq_one :
    Dist.dist (CountableRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit ())
      (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0) = 1 := by
  rw [CountableRootedGraphClass.dist_eq_iInf]
  have h0 : ∀ k : {k : ℕ //
      (CountableRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit ()).ball k =
      (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0).ball k}, k.1 = 0 := by
    rintro ⟨k, hk⟩
    by_contra hk0
    have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hb1 := congrArg (MarkedRootedGraphClass.ball 1) hk
    rw [MarkedRootedGraphClass.ball_ball_of_le h1,
      MarkedRootedGraphClass.ball_ball_of_le h1] at hb1
    have hdeg := congrArg MarkedRootedGraphClass.rootDegree hb1
    rw [rootDegree_ball_succ 0, rootDegree_ball_succ 0, CountableRootedGraphClass.rootDegree_mk,
      CountableRootedGraphClass.rootDegree_mk, degree_intLineGraph] at hdeg
    have hbot : (⊥ : SimpleGraph Unit).degree () = 0 := by
      rw [← SimpleGraph.card_neighborSet_eq_degree]; simp
    omega
  have : Nonempty {k : ℕ //
      (CountableRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit ()).ball k =
      (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0).ball k} :=
    ⟨⟨0, CountableRootedGraphClass.ball_zero_eq _ _⟩⟩
  have hconst : (fun k : {k : ℕ //
      (CountableRootedGraphClass.mk (⊥ : SimpleGraph Unit) connected_bot_unit ()).ball k =
      (CountableRootedGraphClass.mk intLineGraph connected_intLineGraph 0).ball k} ↦
      (2 : ℝ)⁻¹ ^ (k.1 : ℕ)) = fun _ ↦ 1 := funext fun k ↦ by rw [h0 k, pow_zero]
  rw [hconst, ciInf_const]

end MetricAndLocalConvergence

end SimpleGraph

end
