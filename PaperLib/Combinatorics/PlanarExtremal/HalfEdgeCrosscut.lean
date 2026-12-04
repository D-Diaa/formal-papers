module

public import PaperLib.Combinatorics.PlanarExtremal.FaceBoundarySides
public import PaperLib.Combinatorics.PlanarExtremal.HalfEdgePartition
public import PaperLib.Combinatorics.PlanarExtremal.KPlaneDrawing
public import PaperLib.Combinatorics.PlanarExtremal.PachTothCombinatorial
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Bornology.Basic

import PaperLib.Combinatorics.PlanarExtremal.FaceCircleBoundary
import PaperLib.Topology.JordanCurve.ArcCrossing
import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Continuum
import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.Path.Extend.Ioo

/-!
# Half-Edge Crosscut Lifting and Exchange Lemmas for Planar Subgraphs

This module provides the topological crosscut lifting and combinatorial-topological exchange
machinery connecting half-edges of `G \ H` inside a bounded face `f` of a connected maximum planar
drawing subgraph `H ≤ G` to cyclic-interleaving data on the conformal boundary circle of `f`.

All results are proved under standard Lean axioms.

## Main declarations

- `SimpleGraph.firstCrossingParam_mem_edgeInterior`: the first crossing of an edge of `G \ H`
  with a maximum planar drawing subgraph `H` lies in the open interior of some edge of `H`.
- `SimpleGraph.disjoint_openHalfEdgeArc_symm`: the two opposite open half-edge arcs of any edge
  in `G \ H` are disjoint.
- `SimpleGraph.IsKPlaneDrawing.card_crossing_edges_le`: any finite set of edges crossing a given
  edge in a $k$-plane drawing has cardinality at most `k`.
- `SimpleGraph.IsMaxPlanarDrawingSubgraph.exists_other_H_crossing_of_two_incident`: if two
  incident edges of `G \ H` share a vertex `u`, at least one of them crosses some edge of `H`
  other than a prescribed edge `eH ∈ H.edgeSet`.
- `SimpleGraph.exists_halfEdgeCrosscuts_of_faceCircleBoundary`: lifts all half-edges in a bounded
  face `f` to conformal disc crosscuts, producing corner and side assignments on `Fin s` satisfying
  non-incidence, corner vertex correspondence, side hitting, and cyclic-interleaving intersection.
-/

public section

namespace SimpleGraph

open Complex Function Set Topology
open scoped unitInterval

section HalfEdgeCrosscut

variable {V : Type*}

private lemma isConnected_subset_finite_subsingleton {X : Type*} [TopologicalSpace X] [T1Space X]
    {K F : Set X} (hK : IsConnected K) (hF : F.Finite) (hKF : K ⊆ F) : K.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hcov : K ⊆ (F \ {x})ᶜ ∪ ({x} : Set X)ᶜ := fun z _ ↦ by
    by_cases hzx : z = x
    · exact Or.inl fun h ↦ h.2 hzx
    · exact Or.inr hzx
  obtain ⟨z, hzK, hz1, hz2⟩ := hK.isPreconnected (F \ {x})ᶜ ({x} : Set X)ᶜ
    hF.sdiff.isClosed.isOpen_compl isClosed_singleton.isOpen_compl hcov
    ⟨x, hx, fun h ↦ h.2 rfl⟩ ⟨y, hy, Ne.symm hne⟩
  exact hz1 ⟨hKF hzK, hz2⟩

private lemma exists_tendsto_invFunOn_nhdsGT {g : ℂ → ℂ} {Ω : Set ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) Ω)
    {a b : ℝ} (hab : a < b) {α : ℝ → ℂ}
    (hα_cont : ContinuousOn α (Ioo a b)) (hα_maps : MapsTo α (Ioo a b) Ω)
    {w₀ : ℂ} (hw₀_not : w₀ ∉ Ω) (hlim : Filter.Tendsto α (𝓝[>] a) (𝓝 w₀))
    (hfin : {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = w₀}.Finite) :
    ∃ ζ ∈ Metric.sphere (0 : ℂ) 1, g ζ = w₀ ∧
      Filter.Tendsto (Function.invFunOn g (Metric.ball (0 : ℂ) 1) ∘ α) (𝓝[>] a) (𝓝 ζ) := by
  let gInv : ℂ → ℂ := Function.invFunOn g (Metric.ball (0 : ℂ) 1)
  have hgInv_cont : ContinuousOn gInv Ω := by
    have hdiff := DifferentiableOn.invFunOn hgd Metric.isOpen_ball hgbij.injOn
    rw [hgbij.image_eq] at hdiff
    exact hdiff.continuousOn
  have hgInv_mem : ∀ z ∈ Ω, gInv z ∈ Metric.ball (0 : ℂ) 1 ∧ g (gInv z) = z := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := hgbij.surjOn hz
    have h1 : gInv (g w) = w := hgbij.invOn_invFunOn.1 hw
    exact ⟨h1.symm ▸ hw, congrArg g h1⟩
  let ψ : ℝ → ℂ := gInv ∘ α
  have hψ_cont : ContinuousOn ψ (Ioo a b) := hgInv_cont.comp hα_cont hα_maps
  have hψ_maps : MapsTo ψ (Ioo a b) (Metric.ball (0 : ℂ) 1) :=
    fun t ht ↦ (hgInv_mem (α t) (hα_maps ht)).1
  let δn : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 2)
  have hδn_pos : ∀ n : ℕ, 0 < δn n := fun n ↦ div_pos (sub_pos.mpr hab) (by positivity)
  have hδn_lt : ∀ n : ℕ, a + δn n < b := fun n ↦ by
    dsimp only [δn]
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) h1
    linarith
  have hδn_anti : Antitone δn := fun m n hmn ↦
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)
  let C : ℕ → Set ℂ := fun n ↦ closure (ψ '' Ioo a (a + δn n))
  have hC_sub_cl : ∀ n : ℕ, C n ⊆ Metric.closedBall (0 : ℂ) 1 := fun n ↦
    Metric.isClosed_closedBall.closure_subset_iff.mpr <| by
      rintro _ ⟨t, ht, rfl⟩
      exact Metric.ball_subset_closedBall (hψ_maps ⟨ht.1, ht.2.trans (hδn_lt n)⟩)
  have hC_comp : ∀ n : ℕ, IsCompact (C n) := fun n ↦
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (hC_sub_cl n)
  have hC_conn : ∀ n : ℕ, IsConnected (C n) := fun n ↦ by
    have hI : IsConnected (Ioo a (a + δn n)) := isConnected_Ioo (by linarith [hδn_pos n])
    have hsub : Ioo a (a + δn n) ⊆ Ioo a b := fun t ht ↦ ⟨ht.1, ht.2.trans (hδn_lt n)⟩
    exact (hI.image ψ (hψ_cont.mono hsub)).closure
  have hC_dir : Directed (· ⊇ ·) C := fun m n ↦
    ⟨max m n,
      closure_mono (image_mono (Ioo_subset_Ioo_right (by linarith [hδn_anti (le_max_left m n)]))),
      closure_mono (image_mono (Ioo_subset_Ioo_right (by linarith [hδn_anti (le_max_right m n)])))⟩
  let K : Set ℂ := ⋂ n : ℕ, C n
  have hK_conn : IsConnected K :=
    TauCeti.isConnected_iInter_of_directed hC_dir (fun n ↦ (hC_conn n).nonempty) hC_comp
      (fun n ↦ (hC_conn n).isPreconnected)
  have hK_sub : K ⊆ {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = w₀} := by
    intro ζ hζ
    have hζ_cl : ζ ∈ Metric.closedBall (0 : ℂ) 1 := hC_sub_cl 0 (mem_iInter.mp hζ 0)
    have hgζ : g ζ = w₀ := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have hev : ∀ᶠ t in 𝓝[>] a, α t ∈ Metric.closedBall w₀ ε :=
        hlim (Metric.closedBall_mem_nhds w₀ hε)
      obtain ⟨b', hb', hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
      have hr0 : 0 < b' - a := sub_pos.mpr hb'
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (b' - a))
      have hδr : δn n < b' - a := by
        dsimp only [δn]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have h1 := (div_lt_iff₀ hr0).mp hn
        nlinarith [hr0]
      have hg_img : g '' (ψ '' Ioo a (a + δn n)) ⊆ Metric.closedBall w₀ ε := by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have hmem : α t ∈ Ω := hα_maps ⟨ht.1, ht.2.trans (hδn_lt n)⟩
        dsimp only [ψ, Function.comp_apply]
        rw [(hgInv_mem (α t) hmem).2]
        exact hr ⟨ht.1, ht.2.trans (by linarith)⟩
      have hcl_img : g '' C n ⊆ Metric.closedBall w₀ ε := by
        have h1 : g '' C n ⊆ closure (g '' (ψ '' Ioo a (a + δn n))) := by
          have hsubB : ψ '' Ioo a (a + δn n) ⊆ Metric.closedBall (0 : ℂ) 1 := by
            rintro _ ⟨t, ht, rfl⟩
            exact Metric.ball_subset_closedBall (hψ_maps ⟨ht.1, ht.2.trans (hδn_lt n)⟩)
          rintro _ ⟨w, hw, rfl⟩
          rw [Metric.mem_closure_iff]
          intro ρ hρ
          obtain ⟨η, hη0, hη⟩ := Metric.continuousWithinAt_iff.mp (hgc w (hC_sub_cl n hw)) ρ hρ
          obtain ⟨u, hu, hwu⟩ := Metric.mem_closure_iff.mp hw η hη0
          exact ⟨g u, ⟨u, hu, rfl⟩, by
            rw [_root_.dist_comm]; exact hη (hsubB hu) (by rwa [_root_.dist_comm])⟩
        exact h1.trans (Metric.isClosed_closedBall.closure_subset_iff.mpr hg_img)
      exact Metric.mem_closedBall.mp (hcl_img ⟨ζ, mem_iInter.mp hζ n, rfl⟩)
    refine ⟨?_, hgζ⟩
    rw [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hζ_cl) ?_
    by_contra hlt
    push Not at hlt
    have hζB : ζ ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlt
    exact hw₀_not (hgζ ▸ hgbij.mapsTo hζB)
  have hK_subsing : K.Subsingleton := isConnected_subset_finite_subsingleton hK_conn hfin hK_sub
  obtain ⟨ζ₀, hζ₀K⟩ := hK_conn.nonempty
  have hζ₀F := hK_sub hζ₀K
  refine ⟨ζ₀, hζ₀F.1, hζ₀F.2, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hbad : ∀ n : ℕ, ∃ t ∈ Ioo a (a + δn n), ε ≤ Dist.dist (ψ t) ζ₀ := fun n ↦ by
    by_contra hall
    push Not at hall
    apply hnot
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨a + δn n, show a < a + δn n by linarith [hδn_pos n],
      fun t ht ↦ hall t ht⟩
  choose seq hseq_mem hseq_dist using hbad
  have hseq_cl : ∀ n : ℕ, ψ (seq n) ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦
    Metric.ball_subset_closedBall
      (hψ_maps ⟨(hseq_mem n).1, (hseq_mem n).2.trans (hδn_lt n)⟩)
  obtain ⟨ζ₁, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hseq_cl
  have hζ₁K : ζ₁ ∈ K := by
    refine mem_iInter.mpr fun m ↦ ?_
    refine mem_closure_of_tendsto hφ_lim ?_
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    have hmk : m ≤ φ k := hk.trans (hφ_mono.id_le k)
    exact ⟨seq (φ k), ⟨(hseq_mem (φ k)).1,
      (hseq_mem (φ k)).2.trans_le (by linarith [hδn_anti hmk])⟩, rfl⟩
  have hEq : ζ₁ = ζ₀ := hK_subsing hζ₁K hζ₀K
  subst hEq
  have hlt_ev : ∀ᶠ k in Filter.atTop, Dist.dist (ψ (seq (φ k))) ζ₁ < ε :=
    (Metric.tendsto_nhds.mp hφ_lim) ε hε
  obtain ⟨k, hk⟩ := hlt_ev.exists
  linarith [hseq_dist (φ k)]

private lemma exists_tendsto_invFunOn_nhdsLT {g : ℂ → ℂ} {Ω : Set ℂ}
    (hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hgd : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgbij : Set.BijOn g (Metric.ball (0 : ℂ) 1) Ω)
    {a b : ℝ} (hab : a < b) {α : ℝ → ℂ}
    (hα_cont : ContinuousOn α (Ioo a b)) (hα_maps : MapsTo α (Ioo a b) Ω)
    {w₀ : ℂ} (hw₀_not : w₀ ∉ Ω) (hlim : Filter.Tendsto α (𝓝[<] b) (𝓝 w₀))
    (hfin : {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = w₀}.Finite) :
    ∃ ζ ∈ Metric.sphere (0 : ℂ) 1, g ζ = w₀ ∧
      Filter.Tendsto (Function.invFunOn g (Metric.ball (0 : ℂ) 1) ∘ α) (𝓝[<] b) (𝓝 ζ) := by
  have hneg_maps : MapsTo (fun t : ℝ ↦ -t) (Ioo (-b) (-a)) (Ioo a b) :=
    fun t ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have hneg_tend : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (-b)) (𝓝[<] b) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝 (-b)) (𝓝 b) := by
      simpa using (continuous_neg.tendsto (-b))
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h1.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : -b < t)
    change -t < b; linarith
  obtain ⟨ζ, hζS, hζg, hζlim⟩ := exists_tendsto_invFunOn_nhdsGT hgc hgd hgbij
    (show -b < -a by linarith) (hα_cont.comp continuous_neg.continuousOn hneg_maps)
    (hα_maps.comp hneg_maps) hw₀_not (hlim.comp hneg_tend) hfin
  have hneg_tend' : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[<] b) (𝓝[>] (-b)) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝 b) (𝓝 (-b)) := continuous_neg.tendsto b
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h1.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < b)
    change -b < -t; linarith
  refine ⟨ζ, hζS, hζg, ?_⟩
  have hcomp := hζlim.comp hneg_tend'
  simpa [Function.comp_def, neg_neg] using hcomp

private lemma curveSeparates_sphere_of_Ico_order {u₁ v₁ u₂ v₂ t₀ : ℝ}
    (hu₁ : u₁ ∈ Ico t₀ (t₀ + 2 * Real.pi)) (hv₁ : v₁ ∈ Ico t₀ (t₀ + 2 * Real.pi))
    (hu₂ : u₂ ∈ Ico t₀ (t₀ + 2 * Real.pi)) (hv₂ : v₂ ∈ Ico t₀ (t₀ + 2 * Real.pi))
    (hord : (min u₁ v₁ < min u₂ v₂ ∧ min u₂ v₂ < max u₁ v₁ ∧ max u₁ v₁ < max u₂ v₂) ∨
            (min u₂ v₂ < min u₁ v₁ ∧ min u₁ v₁ < max u₂ v₂ ∧ max u₂ v₂ < max u₁ v₁)) :
    TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1)
      (Circle.exp u₁ : ℂ) (Circle.exp v₁ : ℂ) (Circle.exp u₂ : ℂ) (Circle.exp v₂ : ℂ) := by
  have hstep : ∀ {α β γ δ : ℝ}, α ∈ Ico t₀ (t₀ + 2 * Real.pi) → β ∈ Ico t₀ (t₀ + 2 * Real.pi) →
      γ ∈ Ico t₀ (t₀ + 2 * Real.pi) → δ ∈ Ico t₀ (t₀ + 2 * Real.pi) →
      ((α < γ ∧ γ < β ∧ β < δ) ∨ (γ < α ∧ α < δ ∧ δ < β)) →
      TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1)
        (Circle.exp α : ℂ) (Circle.exp β : ℂ) (Circle.exp γ : ℂ) (Circle.exp δ : ℂ) := by
    intro α β γ δ hα hβ hγ hδ hcase
    have hαβ : α < β := by rcases hcase with h | h <;> linarith
    have hβ2 : β < α + 2 * Real.pi := by linarith [hα.1, hβ.2]
    let e : ℝ → ℂ := fun t ↦ (Circle.exp t : ℂ)
    have he_cont : Continuous e := continuous_subtype_val.comp Circle.exp.continuous
    have he_inj : InjOn e (Ico α (α + 2 * Real.pi)) := fun x hx y hy hEq ↦
      Circle.exp_injOn_Ico (by linarith) hx hy (Subtype.ext hEq)
    have he_mem : ∀ t : ℝ, e t ∈ Metric.sphere (0 : ℂ) 1 := fun t ↦ by simp [e]
    let A : Set ℂ := e '' Icc α β
    let B : Set ℂ := e '' Icc β (α + 2 * Real.pi)
    have hA_cl : IsClosed A := (isCompact_Icc.image he_cont).isClosed
    have hB_cl : IsClosed B := (isCompact_Icc.image he_cont).isClosed
    have hAB : A ∪ B = Metric.sphere (0 : ℂ) 1 := by
      ext z; constructor
      · rintro (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) <;> exact he_mem t
      · intro hz
        let ζ : Circle := Circle.homeomorphSphere.symm ⟨z, hz⟩
        have hζ : (ζ : ℂ) = z := Circle.coe_homeomorphSphere_symm_apply ⟨z, hz⟩
        obtain ⟨t₀', ht₀'⟩ := Circle.exp_surjective ζ
        let k : ℤ := Int.floor ((α - t₀') / (2 * Real.pi))
        let m : ℤ := if (k : ℝ) * (2 * Real.pi) < α - t₀' then k + 1 else k
        have hpi : 0 < 2 * Real.pi := by positivity
        have hfl1 := (le_div_iff₀ hpi).mp (Int.floor_le ((α - t₀') / (2 * Real.pi)))
        have hfl2 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((α - t₀') / (2 * Real.pi)))
        let t := t₀' + (m : ℝ) * (2 * Real.pi)
        have ht1 : α ≤ t := by dsimp only [t, m]; split_ifs <;> (push_cast; linarith)
        have ht2 : t < α + 2 * Real.pi := by dsimp only [t, m]; split_ifs <;> (push_cast; linarith)
        have het : e t = z := by
          dsimp only [e, t]
          rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ht₀', hζ]
        rcases le_total t β with hle | hge
        · exact Or.inl ⟨t, ⟨ht1, hle⟩, het⟩
        · exact Or.inr ⟨t, ⟨hge, ht2.le⟩, het⟩
    have hinter : A ∩ B ⊆ {e α, e β} := by
      rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hEq⟩⟩
      by_cases ht2 : t = α + 2 * Real.pi
      · left; rw [← hEq, ht2]; dsimp only [e]; rw [Circle.exp_add_two_pi]
      · have hsI : s ∈ Ico α (α + 2 * Real.pi) := ⟨hs.1, hs.2.trans_lt hβ2⟩
        have htI : t ∈ Ico α (α + 2 * Real.pi) :=
          ⟨hαβ.le.trans ht.1, lt_of_le_of_ne ht.2 ht2⟩
        have hst : s = t := he_inj hsI htI hEq.symm
        right; rw [show s = β by linarith [hs.2, ht.1, hst]]; exact mem_singleton _
    have he_ne : e α ≠ e β := fun hEq ↦ hαβ.ne (he_inj ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hαβ.le, hβ2⟩ hEq)
    have hnot_pair : ∀ x ∈ Ioo α β, e x ∉ ({e α, e β} : Set ℂ) := fun x hx hm ↦ by
      have hxI : x ∈ Ico α (α + 2 * Real.pi) := ⟨hx.1.le, hx.2.trans hβ2⟩
      rcases hm with h1 | h2
      · exact hx.1.ne' (he_inj hxI ⟨le_rfl, by linarith [Real.pi_pos]⟩ h1)
      · exact hx.2.ne (he_inj hxI ⟨hαβ.le, hβ2⟩ h2)
    have hnot_pair' : ∀ x ∈ Ioo β (α + 2 * Real.pi), e x ∉ ({e α, e β} : Set ℂ) := fun x hx hm ↦ by
      have hxI : x ∈ Ico α (α + 2 * Real.pi) := ⟨(hαβ.trans hx.1).le, hx.2⟩
      rcases hm with h1 | h2
      · exact (hαβ.trans hx.1).ne' (he_inj hxI ⟨le_rfl, by linarith [Real.pi_pos]⟩ h1)
      · exact hx.1.ne' (he_inj hxI ⟨hαβ.le, hβ2⟩ h2)
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact TauCeti.curveSeparates_of_isClosed_cover hA_cl hB_cl hAB hinter (he_mem α) (he_mem β)
        he_ne ⟨γ, ⟨h1.le, h2.le⟩, rfl⟩ (hnot_pair γ ⟨h1, h2⟩)
        ⟨δ, ⟨h3.le, by linarith [hα.1, hδ.2]⟩, rfl⟩
        (hnot_pair' δ ⟨h3, by linarith [hα.1, hδ.2]⟩)
    · have hγ2 : γ + 2 * Real.pi ∈ Ioo β (α + 2 * Real.pi) :=
        ⟨by linarith [hγ.1, hβ.2], by linarith⟩
      have hsep := TauCeti.curveSeparates_of_isClosed_cover hA_cl hB_cl hAB hinter (he_mem α)
        (he_mem β) he_ne ⟨δ, ⟨h2.le, h3.le⟩, rfl⟩ (hnot_pair δ ⟨h2, h3⟩)
        ⟨γ + 2 * Real.pi, ⟨hγ2.1.le, hγ2.2.le⟩, rfl⟩ (hnot_pair' (γ + 2 * Real.pi) hγ2)
      have heγ : e (γ + 2 * Real.pi) = e γ := by dsimp only [e]; rw [Circle.exp_add_two_pi]
      rw [heγ] at hsep
      exact (TauCeti.curveSeparates_swap_right _ _ _ _ _).mp hsep
  rcases le_total u₁ v₁ with h1 | h1 <;> rcases le_total u₂ v₂ with h2 | h2
  · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at hord
    exact hstep hu₁ hv₁ hu₂ hv₂ hord
  · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at hord
    exact (TauCeti.curveSeparates_swap_right _ _ _ _ _).mp (hstep hu₁ hv₁ hv₂ hu₂ hord)
  · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at hord
    exact (TauCeti.curveSeparates_swap_left _ _ _ _ _).mp (hstep hv₁ hu₁ hu₂ hv₂ hord)
  · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at hord
    exact (TauCeti.curveSeparates_swap_left _ _ _ _ _).mp
      ((TauCeti.curveSeparates_swap_right _ _ _ _ _).mp (hstep hv₁ hu₁ hv₂ hu₂ hord))

private lemma curveSeparates_sphere_of_cyclicInterleaves {s : ℕ} (hs : 3 ≤ s)
    {θ : Fin s → ℝ} (hθ_mono : StrictMono θ)
    (hθ_Ico : ∀ i : Fin s, θ i ∈ Ico (0 : ℝ) (2 * Real.pi))
    {i₁ j₁ i₂ j₂ : Fin s} {φ₁ φ₂ : ℝ}
    (hφ₁ : φ₁ ∈ Ioo (θ j₁)
      (if h : j₁.1 + 1 < s then θ ⟨j₁.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi))
    (hφ₂ : φ₂ ∈ Ioo (θ j₂)
      (if h : j₂.1 + 1 < s then θ ⟨j₂.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi))
    (hint : CyclicInterleaves s i₁ j₁ i₂ j₂) :
    TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1)
      (Circle.exp (θ i₁) : ℂ) (Circle.exp φ₁ : ℂ)
      (Circle.exp (θ i₂) : ℂ) (Circle.exp φ₂ : ℂ) := by
  let t₀ := θ ⟨0, by omega⟩
  have hθ_mem : ∀ i : Fin s, θ i ∈ Ico t₀ (t₀ + 2 * Real.pi) := fun i ↦
    ⟨hθ_mono.monotone (show (⟨0, by omega⟩ : Fin s) ≤ i from Nat.zero_le i.1),
     by linarith [(hθ_Ico ⟨0, by omega⟩).1, (hθ_Ico i).2]⟩
  have hφ_mem : ∀ (j : Fin s) (φ : ℝ),
      φ ∈ Ioo (θ j)
        (if h : j.1 + 1 < s then θ ⟨j.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi) →
      φ ∈ Ico t₀ (t₀ + 2 * Real.pi) := fun j φ hφ ↦ by
    refine ⟨(hθ_mem j).1.trans hφ.1.le, ?_⟩
    split_ifs at hφ with h
    · exact hφ.2.trans (hθ_mem ⟨j.1 + 1, h⟩).2
    · exact hφ.2
  have hcmp_corner_side : ∀ (i j : Fin s) (φ : ℝ),
      φ ∈ Ioo (θ j)
        (if h : j.1 + 1 < s then θ ⟨j.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi) →
      (i.1 ≤ j.1 → θ i < φ) ∧ (j.1 < i.1 → φ < θ i) := fun i j φ hφ ↦ by
    refine ⟨fun hle ↦ (hθ_mono.monotone (Fin.le_def.mpr hle)).trans_lt hφ.1, fun hlt ↦ ?_⟩
    have hj1 : j.1 + 1 < s := by omega
    rw [dite_eq_left hj1] at hφ
    exact hφ.2.trans_le (hθ_mono.monotone (show (⟨j.1 + 1, hj1⟩ : Fin s) ≤ i by
      simp [Fin.le_def]; omega))
  have hcmp_side_side : ∀ (a b : Fin s) (φa φb : ℝ),
      φa ∈ Ioo (θ a)
        (if h : a.1 + 1 < s then θ ⟨a.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi) →
      φb ∈ Ioo (θ b)
        (if h : b.1 + 1 < s then θ ⟨b.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi) →
      a.1 < b.1 → φa < φb := fun a b φa φb hφa hφb hab ↦ by
    have ha1 : a.1 + 1 < s := by omega
    rw [dite_eq_left ha1] at hφa
    exact hφa.2.trans ((hθ_mono.monotone (show (⟨a.1 + 1, ha1⟩ : Fin s) ≤ b by
      simp [Fin.le_def]; omega)).trans_lt hφb.1)
  have hmono : ∀ (i₁' j₁' i₂' j₂' : Fin s) (φ₁' φ₂' : ℝ),
      φ₁' ∈ Ioo (θ j₁')
        (if h : j₁'.1 + 1 < s then θ ⟨j₁'.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi) →
      φ₂' ∈ Ioo (θ j₂')
        (if h : j₂'.1 + 1 < s then θ ⟨j₂'.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi) →
      min (2 * i₁'.1) (2 * j₁'.1 + 1) < min (2 * i₂'.1) (2 * j₂'.1 + 1) →
      min (2 * i₂'.1) (2 * j₂'.1 + 1) < max (2 * i₁'.1) (2 * j₁'.1 + 1) →
      max (2 * i₁'.1) (2 * j₁'.1 + 1) < max (2 * i₂'.1) (2 * j₂'.1 + 1) →
      min (θ i₁') φ₁' < min (θ i₂') φ₂' ∧ min (θ i₂') φ₂' < max (θ i₁') φ₁' ∧
        max (θ i₁') φ₁' < max (θ i₂') φ₂' := by
    intro a₁ b₁ a₂ b₂ ψ₁ ψ₂ hψ₁ hψ₂ h1 h2 h3
    rcases le_or_gt a₁.1 b₁.1 with h1ab | h1ba <;> rcases le_or_gt a₂.1 b₂.1 with h2ab | h2ba
    · have hlt1 := (hcmp_corner_side a₁ b₁ ψ₁ hψ₁).1 h1ab
      have hlt2 := (hcmp_corner_side a₂ b₂ ψ₂ hψ₂).1 h2ab
      rw [min_eq_left hlt1.le, max_eq_right hlt1.le, min_eq_left hlt2.le, max_eq_right hlt2.le]
      exact ⟨hθ_mono (Fin.lt_def.mpr (by omega)), (hcmp_corner_side a₂ b₁ ψ₁ hψ₁).1 (by omega),
        hcmp_side_side b₁ b₂ ψ₁ ψ₂ hψ₁ hψ₂ (by omega)⟩
    · have hlt1 := (hcmp_corner_side a₁ b₁ ψ₁ hψ₁).1 h1ab
      have hlt2 := (hcmp_corner_side a₂ b₂ ψ₂ hψ₂).2 h2ba
      rw [min_eq_left hlt1.le, max_eq_right hlt1.le, min_eq_right hlt2.le, max_eq_left hlt2.le]
      exact ⟨(hcmp_corner_side a₁ b₂ ψ₂ hψ₂).1 (by omega),
        hcmp_side_side b₂ b₁ ψ₂ ψ₁ hψ₂ hψ₁ (by omega),
        (hcmp_corner_side a₂ b₁ ψ₁ hψ₁).2 (by omega)⟩
    · have hlt1 := (hcmp_corner_side a₁ b₁ ψ₁ hψ₁).2 h1ba
      have hlt2 := (hcmp_corner_side a₂ b₂ ψ₂ hψ₂).1 h2ab
      rw [min_eq_right hlt1.le, max_eq_left hlt1.le, min_eq_left hlt2.le, max_eq_right hlt2.le]
      exact ⟨(hcmp_corner_side a₂ b₁ ψ₁ hψ₁).2 (by omega),
        hθ_mono (Fin.lt_def.mpr (by omega)),
        (hcmp_corner_side a₁ b₂ ψ₂ hψ₂).1 (by omega)⟩
    · have hlt1 := (hcmp_corner_side a₁ b₁ ψ₁ hψ₁).2 h1ba
      have hlt2 := (hcmp_corner_side a₂ b₂ ψ₂ hψ₂).2 h2ba
      rw [min_eq_right hlt1.le, max_eq_left hlt1.le, min_eq_right hlt2.le, max_eq_left hlt2.le]
      exact ⟨hcmp_side_side b₁ b₂ ψ₁ ψ₂ hψ₁ hψ₂ (by omega),
        (hcmp_corner_side a₁ b₂ ψ₂ hψ₂).2 (by omega),
        hθ_mono (Fin.lt_def.mpr (by omega))⟩
  refine curveSeparates_sphere_of_Ico_order (hθ_mem i₁) (hφ_mem j₁ φ₁ hφ₁)
    (hθ_mem i₂) (hφ_mem j₂ φ₂ hφ₂) ?_
  rcases hint.exists_strict_order with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (hmono i₁ j₁ i₂ j₂ φ₁ φ₂ hφ₁ hφ₂ h1 h2 h3)
  · exact Or.inr (hmono i₂ j₂ i₁ j₁ φ₂ φ₁ hφ₂ hφ₁ h1 h2 h3)

/-- When `H` is a maximum planar drawing subgraph of a finite simple drawing `(G, ν, γ)`, the
first crossing point of any edge `γ huv` of `G \ H` lies in `(0, 1)` and hits the open interior
of some edge of `H`. -/
theorem firstCrossingParam_mem_edgeInterior [Finite V] {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    {u v : V} (huv : G.Adj u v) (huv_notH : ¬ H.Adj u v) :
    let t := firstCrossingParam H hMax.le γ huv
    ∃ (ht : t ∈ Ioo (0 : ℝ) 1) (e : Sym2 V), e ∈ H.edgeSet ∧
      γ huv ⟨t, ht.1.le, ht.2.le⟩ ∈ edgeInterior (fun _ _ h ↦ γ (hMax.le h)) e := by
  classical
  have ht_ioo := firstCrossingParam_mem_Ioo_of_isMaxPlanarDrawingSubgraph hD hMax huv huv_notH
  let S : Set ℝ := {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) 1,
    γ huv ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ ∈
      ⋃ (a : V) (b : V) (hab : H.Adj a b), γ (hMax.le hab) '' Ioo (0 : I) 1}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    have h1 : firstCrossingParam H hMax.le γ huv = 1 := by
      rw [firstCrossingParam_def]; exact ite_eq_right_iff.mpr fun h ↦ (hemp h).elim
    linarith [ht_ioo.2]
  have hS_fin : S.Finite := by
    let Z : Set ℂ := ⋃ (a : V) (b : V) (hab : H.Adj a b),
      (γ huv '' Ioo (0 : I) 1) ∩ (γ (hMax.le hab) '' Ioo (0 : I) 1)
    have hZ_fin : Z.Finite :=
      Set.finite_iUnion fun a ↦ Set.finite_iUnion fun b ↦ Set.finite_iUnion fun hab ↦ by
        have hne : s(u, v) ≠ s(a, b) := fun hEq ↦ by
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv_notH hab
          · exact huv_notH hab.symm
        exact (isSimpleDrawing_iff.mp hD).2.1 huv (hMax.le hab) hne
    let f : ℝ → ℂ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ huv ⟨t, ht⟩ else ν u
    refine Set.Finite.of_finite_image (f := f) (hZ_fin.subset ?_) ?_
    · rintro _ ⟨t, ⟨ht, hmem⟩, rfl⟩
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      simp only [f, htIcc, ↓reduceDIte, Z, mem_iUnion] at hmem ⊢
      obtain ⟨a, b, hab, hz⟩ := hmem
      exact ⟨a, b, hab, ⟨⟨t, htIcc⟩, ⟨ht.1, ht.2⟩, rfl⟩, hz⟩
    · rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, _⟩ hEq
      have h1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.le, ht₁.2.le⟩
      have h2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.le, ht₂.2.le⟩
      dsimp only [f] at hEq; simp only [h1, h2, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hD.isGoodDrawing.injective_arc huv hEq)
  have hmem : firstCrossingParam H hMax.le γ huv ∈ S := by
    rw [firstCrossingParam_def]
    change (if S.Nonempty then sInf S else 1) ∈ S
    rw [ite_eq_left_iff.mpr fun h ↦ (h hS_ne).elim]
    exact hS_fin.isClosed.csInf_mem hS_ne ⟨0, fun _ h ↦ h.1.1.le⟩
  obtain ⟨ht, hU⟩ := hmem
  simp only [mem_iUnion] at hU
  obtain ⟨a, b, hab, hz⟩ := hU
  exact ⟨ht_ioo, s(a, b), hab, (hMax.isPlanarDrawing.edgeInterior_mk hab).symm ▸ hz⟩

/-- For any edge `s(u, v) ∈ G \ H` relative to a maximum planar drawing subgraph `H`, the two
opposite open half-edge arcs `openHalfEdgeArc ... huv` and `openHalfEdgeArc ... huv.symm` are
disjoint. -/
theorem disjoint_openHalfEdgeArc_symm [Finite V] {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    {u v : V} (huv : G.Adj u v) (huv_notH : ¬ H.Adj u v) :
    Disjoint (openHalfEdgeArc H hMax.le γ huv) (openHalfEdgeArc H hMax.le γ huv.symm) := by
  let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h ↦ γ (hMax.le h)
  obtain ⟨ht, e, he, hze⟩ := firstCrossingParam_mem_edgeInterior hD hMax huv huv_notH
  let tI : I := ⟨firstCrossingParam H hMax.le γ huv, ht.1.le, ht.2.le⟩
  have htI_ioo : tI ∈ Ioo (0 : I) 1 := ⟨ht.1, ht.2⟩
  have hinj := hD.isGoodDrawing.injective_arc huv
  have hsub_left : openHalfEdgeArc H hMax.le γ huv ⊆ γ huv '' Iio tI := by
    rw [openHalfEdgeArc_def]
    rintro _ ⟨r, ⟨hr0, hrt⟩, rfl⟩
    have hrIcc : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, (hrt.trans ht.2).le⟩
    simp only [hrIcc, ↓reduceDIte]
    exact ⟨⟨r, hrIcc⟩, hrt, rfl⟩
  have hzt_D : γ huv tI ∈ planarDrawingSet H ν γH := by
    induction e using Sym2.ind with | _ a b =>
    exact mem_planarDrawingSet_iff.mpr
      (Or.inr ⟨a, b, he, image_subset_range _ _ ((hMax.isPlanarDrawing.edgeInterior_mk he) ▸ hze)⟩)
  have hsymm_notH : ¬ H.Adj v u := fun h ↦ huv_notH h.symm
  have hsymm_sub : openHalfEdgeArc H hMax.le γ huv.symm ⊆ range (γ huv) \ {γ huv tI} := by
    intro z hz
    refine ⟨?_, fun hEq ↦ openHalfEdgeArc_subset_compl_planarDrawingSet hMax.le hD huv.symm hz
      (hEq ▸ hzt_D)⟩
    rw [← hD.isGoodDrawing.range_symm huv]
    exact openHalfEdgeArc_subset_range H hMax.le γ huv.symm hz
  have hsub_right : openHalfEdgeArc H hMax.le γ huv.symm ⊆ γ huv '' Ioi tI := by
    have hcomp_eq := _root_.Path.connectedComponentIn_target_eq_image_Ioi_of_mem_Ioo hinj htI_ioo
    have hconn := isConnected_openHalfEdgeArc hMax.le hD huv.symm hsymm_notH
    have hIic_cl : IsClosed (γ huv '' Iic tI) :=
      (isClosed_Iic.isCompact.image (γ huv).continuous).isClosed
    have hνv_not : ν v ∉ γ huv '' Iic tI := by
      rintro ⟨s, hs, hsEq⟩
      have h1 : γ huv 1 = γ huv s := (γ huv).target.trans hsEq.symm
      have hs1 : (1 : I) = s := hinj h1
      have hle : (1 : ℝ) ≤ firstCrossingParam H hMax.le γ huv := by
        rw [← hs1] at hs; exact hs
      linarith [ht.2]
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp
      (hIic_cl.isOpen_compl.preimage (γ huv.symm).continuous) (0 : I)
      (by rw [mem_preimage, (γ huv.symm).source]; exact hνv_not)
    have ht2_pos : 0 < firstCrossingParam H hMax.le γ huv.symm :=
      (firstCrossingParam_mem_Ioc hMax.le hD huv.symm hsymm_notH).1
    let r := min (δ / 2) (firstCrossingParam H hMax.le γ huv.symm / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ0) (half_pos ht2_pos)
    have hr_lt2 : r < firstCrossingParam H hMax.le γ huv.symm :=
      (min_le_right _ _).trans_lt (half_lt_self ht2_pos)
    have hr_lt1 : r < 1 := hr_lt2.trans_le (firstCrossingParam_le_one H hMax.le γ huv.symm)
    have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr_pos.le, hr_lt1.le⟩
    let rI : I := ⟨r, hr_Icc⟩
    have hz_mem : γ huv.symm rI ∈ openHalfEdgeArc H hMax.le γ huv.symm := by
      rw [openHalfEdgeArc_def]
      exact ⟨r, ⟨hr_pos, hr_lt2⟩, by simp [hr_Icc, rI]⟩
    have hz_not_Iic : γ huv.symm rI ∉ γ huv '' Iic tI := hδ <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl,
        sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
    have hz_Ioi : γ huv.symm rI ∈ γ huv '' Ioi tI := by
      have hmem := hsymm_sub hz_mem
      rw [_root_.Path.range_sdiff_singleton_eq_union hinj tI] at hmem
      exact hmem.resolve_left fun hio ↦ hz_not_Iic (image_mono Iio_subset_Iic_self hio)
    rw [← hcomp_eq]
    have hcomp_eq' : connectedComponentIn (range (γ huv) \ {γ huv tI}) (γ huv.symm rI) =
        connectedComponentIn (range (γ huv) \ {γ huv tI}) (ν v) :=
      (connectedComponentIn_eq (show γ huv.symm rI ∈
        connectedComponentIn (range (γ huv) \ {γ huv tI}) (ν v) by rwa [hcomp_eq])).symm
    rw [← hcomp_eq']
    exact hconn.isPreconnected.subset_connectedComponentIn hz_mem hsymm_sub
  exact (_root_.Path.disjoint_image_Iio_image_Ioi hinj tI).mono hsub_left hsub_right

/-- In a $k$-plane drawing of a finite simple graph, any finset `E` of edges distinct from
`s(u, v)` whose open interiors each meet `γ h '' Ioo 0 1` has cardinality at most `k`. -/
theorem IsKPlaneDrawing.card_crossing_edges_le [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hD : G.IsKPlaneDrawing ν γ k) {u v : V} (h : G.Adj u v) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ≠ s(u, v) ∧ ∃ (a b : V) (hab : G.Adj a b), e = s(a, b) ∧
      ((γ h '' Ioo (0 : I) 1) ∩ (γ hab '' Ioo (0 : I) 1)).Nonempty) :
    E.card ≤ k := by
  classical
  let Q : Set (Sym2 V × ℂ) := {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
    q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}
  have hQ_fin : Q.Finite := by
    let S : Set (Sym2 V × ℂ) :=
      ⋃ (u' : V) (v' : V) (h' : G.Adj u' v') (_ : s(u, v) ≠ s(u', v')),
        ({s(u', v')} : Set (Sym2 V)) ×ˢ ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1))
    have hS_fin : S.Finite := Set.finite_iUnion fun u' : V ↦ Set.finite_iUnion fun v' : V ↦
      Set.finite_iUnion fun h' : G.Adj u' v' ↦ Set.finite_iUnion fun hne : s(u, v) ≠ s(u', v') ↦
        (Set.finite_singleton _).prod ((isSimpleDrawing_iff.mp hD.isSimpleDrawing).2.1 h h' hne)
    refine hS_fin.subset ?_
    rintro ⟨e, z⟩ ⟨u', v', h', rfl, hne, hz⟩
    exact mem_iUnion.mpr ⟨u', mem_iUnion.mpr ⟨v', mem_iUnion.mpr ⟨h', mem_iUnion.mpr
      ⟨hne, mem_singleton _, hz⟩⟩⟩⟩
  let φ : Sym2 V → Sym2 V × ℂ := fun e ↦
    (e, if he : e ∈ E then (hE e he).2.choose_spec.choose_spec.choose_spec.2.choose else 0)
  have hmaps : MapsTo φ (E : Set (Sym2 V)) Q := fun e he ↦ by
    have he' : e ∈ E := he
    obtain ⟨hne, hex⟩ := hE e he'
    refine ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose, ?_,
      ?_, ?_⟩
    · exact hex.choose_spec.choose_spec.choose_spec.1
    · rw [← hex.choose_spec.choose_spec.choose_spec.1]; exact hne.symm
    · dsimp only [φ]; rw [dite_eq_left he']
      exact hex.choose_spec.choose_spec.choose_spec.2.choose_spec
  have hinj : InjOn φ (E : Set (Sym2 V)) := fun _ _ _ _ hEq ↦ congrArg Prod.fst hEq
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard_of_injOn φ hmaps hinj hQ_fin).trans ((isKPlaneDrawing_iff.mp hD).2.2 h)

/-- **Maximality 2-for-1 Exchange**: if two distinct edges `s(u, v₁)` and `s(u, v₂)` of `G \ H`
share an endpoint `u`, then for any edge `eH ∈ H.edgeSet`, at least one of the two edges crosses
some edge `e' ∈ H.edgeSet` distinct from `eH` (otherwise deleting `eH` and adding both edges
produces a planar drawing subgraph with one more edge than `H`). -/
theorem IsMaxPlanarDrawingSubgraph.exists_other_H_crossing_of_two_incident [Finite V]
    {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    {u v₁ v₂ : V} (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂)
    (h₁_notH : ¬ H.Adj u v₁) (h₂_notH : ¬ H.Adj u v₂) (hvne : v₁ ≠ v₂)
    {eH : Sym2 V} (heH : eH ∈ H.edgeSet) :
    (∃ e' ∈ H.edgeSet, e' ≠ eH ∧ ∃ (a b : V) (hab : H.Adj a b), e' = s(a, b) ∧
      ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ (hMax.le hab) '' Ioo (0 : I) 1)).Nonempty) ∨
    (∃ e' ∈ H.edgeSet, e' ≠ eH ∧ ∃ (a b : V) (hab : H.Adj a b), e' = s(a, b) ∧
      ((γ h₂ '' Ioo (0 : I) 1) ∩ (γ (hMax.le hab) '' Ioo (0 : I) 1)).Nonempty) := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hno₁, hno₂⟩ := hno
  let H' : SimpleGraph V := H.deleteEdges {eH} ⊔ SimpleGraph.fromEdgeSet {s(u, v₁), s(u, v₂)}
  have hH'G : H' ≤ G := by
    intro a b hab
    rcases hab with hab_del | ⟨hab_mem, _⟩
    · exact hMax.le (deleteEdges_le _ hab_del)
    · rcases hab_mem with hEq | hEq
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h₁, h₁.symm]
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h₂, h₂.symm]
  have hne12 : s(u, v₁) ≠ s(u, v₂) := fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨_, hv⟩ | ⟨huv2, _⟩
    · exact hvne hv
    · exact h₂.ne huv2
  have hH'_plan : H'.IsPlanarDrawing ν (fun _ _ h ↦ γ (hH'G h)) := by
    have hG := hD.isGoodDrawing
    rw [isPlanarDrawing_iff]
    refine ⟨hG.injective_vertex, fun _ _ h ↦ hG.injective_arc (hH'G h),
      fun _ _ h ↦ hG.range_symm (hH'G h), fun _ _ h w ↦ hG.vertex_notMem_image_Ioo (hH'G h) w,
      fun a b c d hab hcd hne ↦ ?_⟩
    have hdisj_of_H : ∀ {x y : V} (hxy : H.Adj x y), s(x, y) ≠ eH →
        Disjoint (γ h₁ '' Ioo (0 : I) 1) (γ (hMax.le hxy) '' Ioo (0 : I) 1) ∧
        Disjoint (γ h₂ '' Ioo (0 : I) 1) (γ (hMax.le hxy) '' Ioo (0 : I) 1) :=
      fun {x y} hxy hneH ↦
        ⟨Set.disjoint_iff_inter_eq_empty.mpr (hno₁ s(x, y) hxy hneH x y hxy rfl),
         Set.disjoint_iff_inter_eq_empty.mpr (hno₂ s(x, y) hxy hneH x y hxy rfl)⟩
    have hdisj_12 : Disjoint (γ h₁ '' Ioo (0 : I) 1) (γ h₂ '' Ioo (0 : I) 1) :=
      hG.disjoint_image_Ioo_of_incident h₁ h₂ hne12
        ⟨u, Sym2.mem_mk_left u v₁, Sym2.mem_mk_left u v₂⟩
    have hab' := hab; have hcd' := hcd
    rcases hab' with hab_del | ⟨hab_mem, _⟩ <;> rcases hcd' with hcd_del | ⟨hcd_mem, _⟩
    · exact hMax.isPlanarDrawing.disjoint_image_Ioo
        (deleteEdges_le _ hab_del) (deleteEdges_le _ hcd_del) hne
    · obtain ⟨habH, hab_neH⟩ := deleteEdges_adj.mp hab_del
      have hdisj := hdisj_of_H habH hab_neH
      rcases hcd_mem with hEq | hEq
      · rw [hG.image_Ioo_eq_of_mk_eq (hH'G hcd) h₁ hEq]; exact hdisj.1.symm
      · rw [hG.image_Ioo_eq_of_mk_eq (hH'G hcd) h₂ hEq]; exact hdisj.2.symm
    · obtain ⟨hcdH, hcd_neH⟩ := deleteEdges_adj.mp hcd_del
      have hdisj := hdisj_of_H hcdH hcd_neH
      rcases hab_mem with hEq | hEq
      · rw [hG.image_Ioo_eq_of_mk_eq (hH'G hab) h₁ hEq]; exact hdisj.1
      · rw [hG.image_Ioo_eq_of_mk_eq (hH'G hab) h₂ hEq]; exact hdisj.2
    · rcases hab_mem with hEq1 | hEq1 <;> rcases hcd_mem with hEq2 | hEq2
      · exact (hne (hEq1.trans hEq2.symm)).elim
      · rw [hG.image_Ioo_eq_of_mk_eq (hH'G hab) h₁ hEq1,
          hG.image_Ioo_eq_of_mk_eq (hH'G hcd) h₂ hEq2]
        exact hdisj_12
      · rw [hG.image_Ioo_eq_of_mk_eq (hH'G hab) h₂ hEq1,
          hG.image_Ioo_eq_of_mk_eq (hH'G hcd) h₁ hEq2]
        exact hdisj_12.symm
      · exact (hne (hEq1.trans hEq2.symm)).elim
  have hE_eq : H'.edgeSet = (H.edgeSet \ {eH}) ∪ {s(u, v₁), s(u, v₂)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    change H'.Adj a b ↔ s(a, b) ∈ (H.edgeSet \ {eH}) ∪ {s(u, v₁), s(u, v₂)}
    simp only [H', sup_adj, deleteEdges_adj, fromEdgeSet_adj, mem_union, mem_sdiff,
      mem_singleton_iff, mem_insert_iff, mem_edgeSet]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | (h | h))
      · exact Or.inl h
      · refine Or.inr ⟨Or.inl h, fun hab ↦ ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h₁.ne hab, h₁.ne hab.symm]
      · refine Or.inr ⟨Or.inr h, fun hab ↦ ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h₂.ne hab, h₂.ne hab.symm]
  have h1_not_del : s(u, v₁) ∉ H.edgeSet \ {eH} := fun h ↦ h₁_notH h.1
  have h2_not_del : s(u, v₂) ∉ H.edgeSet \ {eH} := fun h ↦ h₂_notH h.1
  have hcard_H' : H'.edgeSet.ncard = H.edgeSet.ncard + 1 := by
    rw [hE_eq, Set.ncard_union_eq (by
      rw [Set.disjoint_right]; rintro e (rfl | rfl) <;> assumption)
      (Set.toFinite _) (Set.toFinite _),
      Set.ncard_pair hne12,
      Set.ncard_sdiff_singleton_of_mem heH]
    have hpos : 1 ≤ H.edgeSet.ncard :=
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem heH (Set.toFinite _))
    omega
  have hle := (isMaxPlanarDrawingSubgraph_iff.mp hMax).2.2 H' hH'G hH'_plan
  omega

/-- **Half-Edge Conformal Crosscut Lifting**: for any bounded face `f` of a connected maximum
planar drawing subgraph `H ≤ G` of a finite simple drawing `(G, ν, γ)`, lifting every half-edge
in `f` through the Carathéodory conformal map produces corner and side assignments
`corner, side : V × V → Fin s` (where `s = faceBoundarySides H ν γH f`) and boundary edges
`sideEdge : Fin s → Sym2 V` such that:
1. every `sideEdge j` lies in `H.edgeSet`;
2. every half-edge `p` in `f` has non-incident `(corner p, side p)` on the `s`-gon;
3. half-edges in `f` sharing the same corner start at the same vertex (`p₁.1 = p₂.1`);
4. each half-edge `p` in `f` first crosses `H` in `edgeInterior γH (sideEdge (side p))`;
5. any two half-edges in `f` whose `(corner, side)` pairs cyclically interleave have intersecting
   open half-edge arcs. -/
theorem exists_halfEdgeCrosscuts_of_faceCircleBoundary [Finite V] {G H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsSimpleDrawing ν γ) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    (hConn : H.Connected)
    (f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h)))ᶜ)
    (hbdd : Bornology.IsBounded
      (faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h))) f)) :
    let γH : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (hMax.le h)
    let s := faceBoundarySides H ν γH f
    ∃ (sideEdge : Fin s → Sym2 V) (corner side : V × V → Fin s),
      (∀ j : Fin s, sideEdge j ∈ H.edgeSet) ∧
      (∀ p ∈ halfEdgeSetInFace G H hMax.le γ f,
        side p ≠ corner p ∧ ((side p).1 + 1) % s ≠ (corner p).1) ∧
      (∀ p₁ ∈ halfEdgeSetInFace G H hMax.le γ f, ∀ p₂ ∈ halfEdgeSetInFace G H hMax.le γ f,
        corner p₁ = corner p₂ → p₁.1 = p₂.1) ∧
      (∀ p ∈ halfEdgeSetInFace G H hMax.le γ f,
        ∃ (huv : G.Adj p.1 p.2) (_ : ¬ H.Adj p.1 p.2)
          (ht : firstCrossingParam H hMax.le γ huv ∈ Ioo (0 : ℝ) 1),
          γ huv ⟨firstCrossingParam H hMax.le γ huv, ht.1.le, ht.2.le⟩ ∈
            edgeInterior γH (sideEdge (side p))) ∧
      (∀ p₁ ∈ halfEdgeSetInFace G H hMax.le γ f, ∀ p₂ ∈ halfEdgeSetInFace G H hMax.le γ f,
        CyclicInterleaves s (corner p₁) (side p₁) (corner p₂) (side p₂) →
        ∀ (h₁ : G.Adj p₁.1 p₁.2) (h₂ : G.Adj p₂.1 p₂.2),
          (openHalfEdgeArc H hMax.le γ h₁ ∩ openHalfEdgeArc H hMax.le γ h₂).Nonempty) := by
  classical
  intro γH s
  let D := planarDrawingSet H ν γH
  let Ω := faceSet D f
  have hHplan : H.IsPlanarDrawing ν γH := hMax.isPlanarDrawing
  have hs3 : 3 ≤ s := three_le_faceBoundarySides_of_isBounded hHplan hbdd
  obtain ⟨g, θ, sideEdge, hgc, hgd, hgbij, _, hθ_mono, hθ_Ico, hθ_ν, hside_edge, hν_iff,
    hbij_side⟩ := hHplan.exists_faceCircleBoundary hConn f hbdd
  let nextθ : Fin s → ℝ := fun j ↦
    if h : j.1 + 1 < s then θ ⟨j.1 + 1, h⟩ else θ ⟨0, by omega⟩ + 2 * Real.pi
  let gInv : ℂ → ℂ := Function.invFunOn g (Metric.ball (0 : ℂ) 1)
  have hgInv_cont : ContinuousOn gInv Ω := by
    have hdiff := DifferentiableOn.invFunOn hgd Metric.isOpen_ball hgbij.injOn
    rw [hgbij.image_eq] at hdiff
    exact hdiff.continuousOn
  have hlift : ∀ p ∈ halfEdgeSetInFace G H hMax.le γ f,
      ∃ (huv : G.Adj p.1 p.2) (_ : ¬ H.Adj p.1 p.2) (i j : Fin s) (φ : ℝ)
        (δ : _root_.Path (Circle.exp (θ i) : ℂ) (Circle.exp φ : ℂ)),
        g (Circle.exp (θ i) : ℂ) = ν p.1 ∧
        φ ∈ Ioo (θ j) (nextθ j) ∧
        (let t := firstCrossingParam H hMax.le γ huv
         ∃ ht : t ∈ Ioo (0 : ℝ) 1,
           g (Circle.exp φ : ℂ) = γ huv ⟨t, ht.1.le, ht.2.le⟩ ∧
           γ huv ⟨t, ht.1.le, ht.2.le⟩ ∈ edgeInterior γH (sideEdge j)) ∧
        δ '' Ioo (0 : I) 1 ⊆ Metric.ball (0 : ℂ) 1 ∧
        g '' (δ '' Ioo (0 : I) 1) ⊆ openHalfEdgeArc H hMax.le γ huv := by
    intro p hp
    obtain ⟨huv, huv_notH, harc_sub⟩ := mem_halfEdgeSetInFace_iff.mp hp
    obtain ⟨ht_ioo, e_hit, he_hit, hhit_mem⟩ :=
      firstCrossingParam_mem_edgeInterior hD hMax huv huv_notH
    let tstar := firstCrossingParam H hMax.le γ huv
    let α : ℝ → ℂ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then γ huv ⟨t, ht⟩ else ν p.1
    have hα_maps : MapsTo α (Ioo 0 tstar) Ω := fun t ht ↦
      harc_sub (by rw [openHalfEdgeArc_def]; exact ⟨t, ht, rfl⟩)
    have hα_cont_Icc : ContinuousOn α (Icc 0 tstar) := by
      have hcont' : ContinuousOn (fun t : ℝ ↦ γ huv (Set.projIcc (0 : ℝ) 1 zero_le_one t))
          (Icc 0 tstar) :=
        ((γ huv).continuous.comp continuous_projIcc).continuousOn
      refine hcont'.congr fun t ht ↦ ?_
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht_ioo.2.le⟩
      dsimp only [α]; rw [dite_eq_left htIcc]
      congr 1; exact (Set.projIcc_of_mem zero_le_one htIcc).symm
    have hα_lim0 : Filter.Tendsto α (𝓝[>] 0) (𝓝 (ν p.1)) := by
      have h0 : α 0 = ν p.1 := by
        dsimp only [α]; rw [dite_eq_left (left_mem_Icc.mpr zero_le_one)]; exact (γ huv).source
      rw [← h0]
      exact (hα_cont_Icc 0 (left_mem_Icc.mpr ht_ioo.1.le)).mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_ioo.1)
          Ioo_subset_Icc_self))
    have hα_lim1 : Filter.Tendsto α (𝓝[<] tstar)
        (𝓝 (γ huv ⟨tstar, ht_ioo.1.le, ht_ioo.2.le⟩)) := by
      have htstar_eq : α tstar = γ huv ⟨tstar, ht_ioo.1.le, ht_ioo.2.le⟩ := by
        dsimp only [α]; rw [dite_eq_left ⟨ht_ioo.1.le, ht_ioo.2.le⟩]
      rw [← htstar_eq]
      exact (hα_cont_Icc tstar (right_mem_Icc.mpr ht_ioo.1.le)).mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_ioo.1)
          Ioo_subset_Icc_self))
    have h_not_Ω : ∀ z ∈ D, z ∉ Ω := fun z hzD hzΩ ↦
      (faceSet_subset_compl f hzΩ) hzD
    have hν_not_Ω : ν p.1 ∉ Ω := h_not_Ω (ν p.1) (mem_planarDrawingSet_iff.mpr (Or.inl ⟨p.1, rfl⟩))
    have hhit_not_Ω : γ huv ⟨tstar, ht_ioo.1.le, ht_ioo.2.le⟩ ∉ Ω := by
      apply h_not_Ω
      induction e_hit using Sym2.ind with | _ a b =>
      exact mem_planarDrawingSet_iff.mpr
        (Or.inr ⟨a, b, he_hit, image_subset_range _ _ ((hHplan.edgeInterior_mk he_hit) ▸ hhit_mem)⟩)
    have hfin0 : {ζ ∈ Metric.sphere (0 : ℂ) 1 | g ζ = ν p.1}.Finite := by
      refine (Set.finite_range fun i : Fin s ↦ (Circle.exp (θ i) : ℂ)).subset fun ζ hζ ↦ ?_
      obtain ⟨i, hi⟩ := (hν_iff ζ hζ.1).mp (hζ.2 ▸ mem_range_self p.1)
      exact ⟨i, hi.symm⟩
    have hfin1 : {ζ ∈ Metric.sphere (0 : ℂ) 1 |
        g ζ = γ huv ⟨tstar, ht_ioo.1.le, ht_ioo.2.le⟩}.Finite := by
      have hfr_hit : γ huv ⟨tstar, ht_ioo.1.le, ht_ioo.2.le⟩ ∈ frontier Ω := by
        have hcl : γ huv ⟨tstar, ht_ioo.1.le, ht_ioo.2.le⟩ ∈ closure Ω :=
          mem_closure_of_tendsto hα_lim1
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht_ioo.1) fun t ht ↦ hα_maps ht)
        exact ⟨hcl, fun hint ↦ hhit_not_Ω (interior_subset hint)⟩
      have hcard := hHplan.ncard_sphere_fiber_of_mem_edgeInterior f hgc hgd hgbij he_hit
        ⟨hhit_mem, hfr_hit⟩
      refine Set.finite_of_ncard_ne_zero ?_
      rw [hcard, edgeFaceMultiplicity_def,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨_, hhit_mem, hfr_hit⟩).elim]
      split_ifs <;> omega
    obtain ⟨ζ₀, hζ₀S, hζ₀g, hlim0⟩ := exists_tendsto_invFunOn_nhdsGT hgc hgd hgbij ht_ioo.1
      (hα_cont_Icc.mono Ioo_subset_Icc_self) hα_maps hν_not_Ω hα_lim0 hfin0
    obtain ⟨ζ₁, hζ₁S, hζ₁g, hlim1⟩ := exists_tendsto_invFunOn_nhdsLT hgc hgd hgbij ht_ioo.1
      (hα_cont_Icc.mono Ioo_subset_Icc_self) hα_maps hhit_not_Ω hα_lim1 hfin1
    obtain ⟨i, hi⟩ := (hν_iff ζ₀ hζ₀S).mp (hζ₀g ▸ mem_range_self p.1)
    have hζ₁_not_ν : g ζ₁ ∉ range ν := by
      rw [hζ₁g]
      induction e_hit using Sym2.ind with | _ a b =>
      rintro ⟨w, hw⟩
      exact hHplan.vertex_notMem_image_Ioo he_hit w
        ((hHplan.edgeInterior_mk he_hit) ▸ (hw ▸ hhit_mem))
    have hex_side : ∃ (j : Fin s) (φ : ℝ), φ ∈ Ioo (θ j) (nextθ j) ∧ ζ₁ = (Circle.exp φ : ℂ) := by
      let ξ : Circle := Circle.homeomorphSphere.symm ⟨ζ₁, hζ₁S⟩
      have hξ_coe : (ξ : ℂ) = ζ₁ := Circle.coe_homeomorphSphere_symm_apply ⟨ζ₁, hζ₁S⟩
      obtain ⟨t₀', ht₀'⟩ := Circle.exp_surjective ξ
      let a₀ := θ ⟨0, by omega⟩
      let m : ℤ := if (Int.floor ((a₀ - t₀') / (2 * Real.pi)) : ℝ) * (2 * Real.pi) < a₀ - t₀'
        then Int.floor ((a₀ - t₀') / (2 * Real.pi)) + 1
        else Int.floor ((a₀ - t₀') / (2 * Real.pi))
      have hpi : 0 < 2 * Real.pi := by positivity
      have hfl1 := (le_div_iff₀ hpi).mp (Int.floor_le ((a₀ - t₀') / (2 * Real.pi)))
      have hfl2 := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((a₀ - t₀') / (2 * Real.pi)))
      let φ := t₀' + (m : ℝ) * (2 * Real.pi)
      have hφ1 : a₀ ≤ φ := by dsimp only [φ, m]; split_ifs <;> (push_cast; linarith)
      have hφ2 : φ < a₀ + 2 * Real.pi := by dsimp only [φ, m]; split_ifs <;> (push_cast; linarith)
      have hφ_eq : (Circle.exp φ : ℂ) = ζ₁ := by
        dsimp only [φ]
        rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ht₀', hξ_coe]
      have hφ_gt : a₀ < φ := lt_of_le_of_ne hφ1 fun hEq ↦
        hζ₁_not_ν (hφ_eq ▸ hEq ▸ hθ_ν ⟨0, by omega⟩)
      let Slt : Finset (Fin s) := Finset.univ.filter fun r ↦ θ r < φ
      have hSlt_ne : Slt.Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_gt⟩⟩
      let j : Fin s := Slt.max' hSlt_ne
      refine ⟨j, φ, ⟨(Finset.mem_filter.mp (Finset.max'_mem Slt hSlt_ne)).2, ?_⟩, hφ_eq.symm⟩
      dsimp only [nextθ]; split_ifs with h
      · have hnot : ⟨j.1 + 1, h⟩ ∉ Slt := fun hm ↦ by
          have := Finset.le_max' Slt ⟨j.1 + 1, h⟩ hm; simp [Fin.le_def] at this; omega
        have hle : φ ≤ θ ⟨j.1 + 1, h⟩ := not_lt.mp fun hlt ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact lt_of_le_of_ne hle fun hEq ↦ hζ₁_not_ν (hφ_eq ▸ hEq ▸ hθ_ν ⟨j.1 + 1, h⟩)
      · exact hφ2
    obtain ⟨j, φ, hφ_ioo, hζ₁_eq⟩ := hex_side
    have hψ_cont : ContinuousOn (gInv ∘ α) (Ioo 0 tstar) :=
      hgInv_cont.comp (hα_cont_Icc.mono Ioo_subset_Icc_self) hα_maps
    let δ : _root_.Path (Circle.exp (θ i) : ℂ) (Circle.exp φ : ℂ) :=
      _root_.Path.ofContinuousOnIoo ht_ioo.1 hψ_cont (hi ▸ hlim0) (hζ₁_eq ▸ hlim1)
    refine ⟨huv, huv_notH, i, j, φ, δ, hi ▸ hζ₀g, hφ_ioo, ⟨ht_ioo, hζ₁_eq ▸ hζ₁g, ?_⟩, ?_, ?_⟩
    · have hmem := (hbij_side j).mapsTo hφ_ioo
      rwa [hζ₁_eq.symm, hζ₁g] at hmem
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [_root_.Path.ofContinuousOnIoo_apply_of_mem_Ioo ht_ioo.1 hψ_cont _ _ hτ]
      have hline : AffineMap.lineMap (0 : ℝ) tstar (τ : ℝ) ∈ Ioo 0 tstar := by
        rw [AffineMap.lineMap_apply_module, smul_zero, zero_add, smul_eq_mul]
        exact ⟨mul_pos hτ.1 ht_ioo.1, mul_lt_of_lt_one_left ht_ioo.1 hτ.2⟩
      obtain ⟨w, hw, hgw⟩ := hgbij.surjOn (hα_maps hline)
      have hinv : gInv (α (AffineMap.lineMap (0 : ℝ) tstar (τ : ℝ))) = w := by
        rw [← hgw]; exact hgbij.invOn_invFunOn.1 hw
      change gInv (α (AffineMap.lineMap (0 : ℝ) tstar (τ : ℝ))) ∈ Metric.ball (0 : ℂ) 1
      rwa [hinv]
    · rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      rw [_root_.Path.ofContinuousOnIoo_apply_of_mem_Ioo ht_ioo.1 hψ_cont _ _ hτ]
      have hline : AffineMap.lineMap (0 : ℝ) tstar (τ : ℝ) ∈ Ioo 0 tstar := by
        rw [AffineMap.lineMap_apply_module, smul_zero, zero_add, smul_eq_mul]
        exact ⟨mul_pos hτ.1 ht_ioo.1, mul_lt_of_lt_one_left ht_ioo.1 hτ.2⟩
      obtain ⟨w, hw, hgw⟩ := hgbij.surjOn (hα_maps hline)
      have hinv : gInv (α (AffineMap.lineMap (0 : ℝ) tstar (τ : ℝ))) = w := by
        rw [← hgw]; exact hgbij.invOn_invFunOn.1 hw
      rw [Function.comp_apply, hinv, hgw, openHalfEdgeArc_def]
      exact ⟨AffineMap.lineMap (0 : ℝ) tstar (τ : ℝ), hline, rfl⟩
  let corner : V × V → Fin s := fun p ↦
    if hp : p ∈ halfEdgeSetInFace G H hMax.le γ f then
      (hlift p hp).choose_spec.choose_spec.choose
    else ⟨0, by omega⟩
  let side : V × V → Fin s := fun p ↦
    if hp : p ∈ halfEdgeSetInFace G H hMax.le γ f then
      (hlift p hp).choose_spec.choose_spec.choose_spec.choose
    else ⟨0, by omega⟩
  have hdata : ∀ (p : V × V) (hp : p ∈ halfEdgeSetInFace G H hMax.le γ f),
      ∃ (huv : G.Adj p.1 p.2) (_ : ¬ H.Adj p.1 p.2) (φ : ℝ)
        (δ : _root_.Path (Circle.exp (θ (corner p)) : ℂ) (Circle.exp φ : ℂ)),
        g (Circle.exp (θ (corner p)) : ℂ) = ν p.1 ∧
        φ ∈ Ioo (θ (side p)) (nextθ (side p)) ∧
        (let t := firstCrossingParam H hMax.le γ huv
         ∃ ht : t ∈ Ioo (0 : ℝ) 1,
           g (Circle.exp φ : ℂ) = γ huv ⟨t, ht.1.le, ht.2.le⟩ ∧
           γ huv ⟨t, ht.1.le, ht.2.le⟩ ∈ edgeInterior γH (sideEdge (side p))) ∧
        δ '' Ioo (0 : I) 1 ⊆ Metric.ball (0 : ℂ) 1 ∧
        g '' (δ '' Ioo (0 : I) 1) ⊆ openHalfEdgeArc H hMax.le γ huv := by
    intro p hp
    have hspec :=
      (hlift p hp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hc : corner p = (hlift p hp).choose_spec.choose_spec.choose := dite_eq_left hp
    have hs : side p = (hlift p hp).choose_spec.choose_spec.choose_spec.choose := dite_eq_left hp
    refine ⟨(hlift p hp).choose, (hlift p hp).choose_spec.choose,
      (hlift p hp).choose_spec.choose_spec.choose_spec.choose_spec.choose,
      ((hlift p hp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose).cast
        (by rw [hc]) rfl,
      hc.symm ▸ hspec.1, hs.symm ▸ hspec.2.1, ?_, hspec.2.2.2.1, hspec.2.2.2.2⟩
    obtain ⟨ht, h1, h2⟩ := hspec.2.2.1
    exact ⟨ht, h1, hs.symm ▸ h2⟩
  refine ⟨sideEdge, corner, side, hside_edge, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨huv, huv_notH, φ, _, hg_corner, hφ, ⟨ht, _, hhit⟩, _, _⟩ := hdata p hp
    have hside_end : ∀ r : Fin s, r = side p ∨ r.1 = ((side p).1 + 1) % s →
        g (Circle.exp (θ r) : ℂ) ∈ (let e := sideEdge (side p); {z | ∃ w ∈ e, z = ν w}) := by
      intro r hr
      have heH := hside_edge (side p)
      generalize hse : sideEdge (side p) = e at heH hhit ⊢
      induction e using Sym2.ind with | _ a b =>
      have hadj : H.Adj a b := heH
      have hcl_sub : closure ((fun t : ℝ ↦ g (Circle.exp t : ℂ)) ''
          Ioo (θ (side p)) (nextθ (side p))) ⊆ range (γH hadj) :=
        (isCompact_range (γH hadj).continuous).isClosed.closure_subset_iff.mpr <| by
          rintro _ ⟨t, ht', rfl⟩
          exact image_subset_range _ _ ((hHplan.edgeInterior_mk hadj) ▸
            (hse ▸ (hbij_side (side p)).mapsTo ht'))
      have hcont_exp : Continuous (fun t : ℝ ↦ g (Circle.exp t : ℂ)) :=
        hgc.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous) fun _ ↦ by simp
      have hlt_next : θ (side p) < nextθ (side p) := hφ.1.trans hφ.2
      have hmem_range : g (Circle.exp (θ r) : ℂ) ∈ range (γH hadj) := by
        rcases hr with rfl | hr1
        · exact hcl_sub (image_closure_subset_closure_image hcont_exp
            ⟨θ (side p), (closure_Ioo hlt_next.ne).symm ▸ left_mem_Icc.mpr hlt_next.le, rfl⟩)
        · have hexp_eq : (Circle.exp (θ r) : ℂ) = (Circle.exp (nextθ (side p)) : ℂ) := by
            dsimp only [nextθ]; split_ifs with hlt
            · have hr_eq : r = ⟨(side p).1 + 1, hlt⟩ := Fin.ext (by rw [hr1, Nat.mod_eq_of_lt hlt])
              rw [hr_eq]
            · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext (by
                rw [hr1, show (side p).1 + 1 = s by omega, Nat.mod_self])
              rw [hr_eq, Circle.exp_add_two_pi]
          rw [hexp_eq]
          exact hcl_sub (image_closure_subset_closure_image hcont_exp
            ⟨nextθ (side p), (closure_Ioo hlt_next.ne).symm ▸ right_mem_Icc.mpr hlt_next.le, rfl⟩)
      by_contra hnot
      have hioo : g (Circle.exp (θ r) : ℂ) ∈ γH hadj '' Ioo (0 : I) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hHplan.injective_arc hadj)]
        refine ⟨hmem_range, fun hmem ↦ hnot ?_⟩
        rcases hmem with h1 | h2
        · exact ⟨a, Sym2.mem_mk_left a b, h1⟩
        · exact ⟨b, Sym2.mem_mk_right a b, h2⟩
      obtain ⟨w, hw⟩ := hθ_ν r
      exact hHplan.vertex_notMem_image_Ioo hadj w (hw ▸ hioo)
    have hnot_inc : ∀ r : Fin s, r = side p ∨ r.1 = ((side p).1 + 1) % s → corner p ≠ r := by
      intro r hr hEq
      obtain ⟨w, hw_mem, hw_eq⟩ := hside_end r hr
      rw [← hEq, hg_corner] at hw_eq
      have hwu : p.1 = w := hD.isGoodDrawing.injective_vertex hw_eq
      have heH := hside_edge (side p)
      generalize hse : sideEdge (side p) = e at heH hhit hw_mem
      induction e using Sym2.ind with | _ a b =>
      have hadj : H.Adj a b := heH
      have hne_e : s(p.1, p.2) ≠ s(a, b) := fun hEq' ↦ by
        rcases Sym2.eq_iff.mp hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_notH hadj
        · exact huv_notH hadj.symm
      have hdisj := hD.isGoodDrawing.disjoint_image_Ioo_of_incident huv (hMax.le hadj) hne_e
        ⟨p.1, Sym2.mem_mk_left p.1 p.2, hwu ▸ hw_mem⟩
      exact Set.disjoint_left.mp hdisj
        ⟨⟨firstCrossingParam H hMax.le γ huv, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl⟩
        ((hHplan.edgeInterior_mk hadj) ▸ hhit)
    exact ⟨fun hEq ↦ hnot_inc (side p) (Or.inl rfl) hEq.symm,
      fun hEq ↦ hnot_inc (corner p) (Or.inr hEq.symm) rfl⟩
  · intro p₁ hp₁ p₂ hp₂ hc
    obtain ⟨_, _, _, _, hg₁, _, _, _, _⟩ := hdata p₁ hp₁
    obtain ⟨_, _, _, _, hg₂, _, _, _, _⟩ := hdata p₂ hp₂
    exact hD.isGoodDrawing.injective_vertex (hg₁.symm.trans (hc ▸ hg₂))
  · intro p hp
    obtain ⟨huv, huv_notH, _, _, _, _, ⟨ht, _, hhit⟩, _, _⟩ := hdata p hp
    exact ⟨huv, huv_notH, ht, hhit⟩
  · intro p₁ hp₁ p₂ hp₂ hint h₁ h₂
    obtain ⟨_, _, φ₁, δ₁, _, hφ₁, _, hδ₁_ball, hδ₁_arc⟩ := hdata p₁ hp₁
    obtain ⟨_, _, φ₂, δ₂, _, hφ₂, _, hδ₂_ball, hδ₂_arc⟩ := hdata p₂ hp₂
    have hsep := curveSeparates_sphere_of_cyclicInterleaves hs3 hθ_mono hθ_Ico hφ₁ hφ₂ hint
    have hball_eq : TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) \ Metric.sphere (0 : ℂ) 1 =
        Metric.ball (0 : ℂ) 1 := by
      rw [TauCeti.filledHull_sphere (0 : ℂ) zero_le_one, Metric.closedBall_sdiff_sphere]
    have hJ := TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one
    obtain ⟨w, hw1, hw2⟩ := hJ.image_Ioo_inter_nonempty_of_curveSeparates_inside
      hsep (hball_eq.symm ▸ hδ₁_ball) (hball_eq.symm ▸ hδ₂_ball)
    exact ⟨g w, hδ₁_arc ⟨w, hw1, rfl⟩, hδ₂_arc ⟨w, hw2, rfl⟩⟩

end HalfEdgeCrosscut

end SimpleGraph
