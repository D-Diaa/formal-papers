module

public import PaperLib.Dynamics.Monotone.LimitSet

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Colimiting, Absorption, and the Topological Limit Set Dichotomy

Develops the purely topological asymptotic structure of strongly `(K, V)`-monotone continuous-time
semiflows on compact forward-invariant subsets `D` (`D - D ⊆ V`) of real normed vector spaces,
without finite-dimensionality or smoothness assumptions:

- compactness, nonemptiness, connectedness, and backward invariance (surjectivity of time-`t` maps)
  of individual $\omega$-limit sets `omegaLimit atTop S {x}`;
- the **Colimiting Principle** (`Dynamics.isStationaryPoint_of_common_tendsto`), showing that any
  common sequential limit of distinct cone-ordered trajectories is a stationary point of `S`;
- the **Order Propagation Lemma** (`Dynamics.omegaLimit_order_propagation`), propagating strict
  inequalities `a <_K b` between simultaneous sequential limit points along the forward orbit of
  `a`;
- the **Hirsch–Smith Absorption Principle** (`Dynamics.omegaLimit_absorption_left` and
  `Dynamics.omegaLimit_absorption_right`) and **Limit Set Separation Principle**
  (`Dynamics.omegaLimit_separation_of_tendsto_lt`);
- the **Topological Limit Set Dichotomy** (`Dynamics.omegaLimit_dichotomy`), proving that for
  `x <_K y` in `D`, either `omegaLimit atTop S {x} ≪_{K, V} omegaLimit atTop S {y}` elementwise or
  `omegaLimit atTop S {x} = omegaLimit atTop S {y}` consists entirely of stationary points of `S`.

## Main declarations

- `Dynamics.omegaLimit_singleton_subset`, `Dynamics.omegaLimit_singleton_nonempty`,
  `Dynamics.isCompact_omegaLimit_singleton`, `Dynamics.isConnected_omegaLimit_singleton`,
  `Dynamics.exists_preimage_omegaLimit_singleton`:
  compactness, connectedness, and surjectivity of semiflow maps on `omegaLimit atTop S {x}`.
- `Dynamics.isStationaryPoint_of_common_tendsto`: Colimiting Principle.
- `Dynamics.omegaLimit_order_propagation`: Order Propagation Lemma.
- `Dynamics.omegaLimit_absorption_left`, `Dynamics.omegaLimit_absorption_right`:
  Hirsch–Smith Absorption Principle.
- `Dynamics.omegaLimit_separation_of_tendsto_lt`: Limit Set Separation Principle.
- `Dynamics.omegaLimit_dichotomy`: Hirsch and Smith–Thieme Topological Limit Set Dichotomy.
-/

public section

open Filter Set Topology Metric
open scoped Pointwise
open Dynamics.Semigroup

namespace Dynamics

section CompactOmegaLimit

variable {X : Type*} [PseudoMetricSpace X]

private lemma isPreconnected_iInter_of_antitone_isCompact {C : ℕ → Set X}
    (hanti : Antitone C) (hcomp : ∀ n, IsCompact (C n)) (hclosed : ∀ n, IsClosed (C n))
    (hconn : ∀ n, IsPreconnected (C n)) :
    IsPreconnected (⋂ n, C n) := by
  set A : Set X := ⋂ n, C n
  have hA_comp : IsCompact A := (hcomp 0).of_isClosed_subset (isClosed_iInter hclosed)
    (iInter_subset C 0)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hsub hdisj
  let A₁ : Set X := A \ V
  let A₂ : Set X := A \ U
  have hA₁_cl : IsClosed A₁ := (isClosed_iInter hclosed).sdiff hV
  have hA₂_cl : IsClosed A₂ := (isClosed_iInter hclosed).sdiff hU
  by_cases hA₁_emp : A₁ = ∅
  · right
    intro x hx
    by_contra hxV
    have hxA₁ : x ∈ A₁ := ⟨hx, hxV⟩
    rw [hA₁_emp] at hxA₁
    exact hxA₁
  · by_cases hA₂_emp : A₂ = ∅
    · left
      intro x hx
      by_contra hxU
      have hxA₂ : x ∈ A₂ := ⟨hx, hxU⟩
      rw [hA₂_emp] at hxA₂
      exact hxA₂
    · obtain ⟨a₁, ha₁⟩ := nonempty_iff_ne_empty.mpr hA₁_emp
      obtain ⟨a₂, ha₂⟩ := nonempty_iff_ne_empty.mpr hA₂_emp
      let W₁ : Set X := {z | infDist z A₁ < infDist z A₂}
      let W₂ : Set X := {z | infDist z A₂ < infDist z A₁}
      have hW₁_open : IsOpen W₁ :=
        isOpen_lt (continuous_infDist_pt (s := A₁)) (continuous_infDist_pt (s := A₂))
      have hW₂_open : IsOpen W₂ :=
        isOpen_lt (continuous_infDist_pt (s := A₂)) (continuous_infDist_pt (s := A₁))
      have hW_disj : Disjoint W₁ W₂ :=
        Set.disjoint_left.mpr fun z (hz₁ : infDist z A₁ < infDist z A₂)
          (hz₂ : infDist z A₂ < infDist z A₁) ↦ lt_asymm hz₁ hz₂
      have hA_sub_W : A ⊆ W₁ ∪ W₂ := by
        intro z hzA
        rcases hsub hzA with hzU | hzV
        · left
          have hz_not_A₂ : z ∉ A₂ := fun h ↦ h.2 hzU
          have hpos : 0 < infDist z A₂ :=
            (hA₂_cl.notMem_iff_infDist_pos ⟨a₂, ha₂⟩).mp hz_not_A₂
          have hz_in_A₁ : z ∈ A₁ := ⟨hzA, fun hzV ↦ Set.notMem_empty z (hdisj ▸ ⟨hzA, hzU, hzV⟩)⟩
          change infDist z A₁ < infDist z A₂
          rwa [infDist_zero_of_mem hz_in_A₁]
        · right
          have hz_not_A₁ : z ∉ A₁ := fun h ↦ h.2 hzV
          have hpos : 0 < infDist z A₁ :=
            (hA₁_cl.notMem_iff_infDist_pos ⟨a₁, ha₁⟩).mp hz_not_A₁
          have hz_in_A₂ : z ∈ A₂ := ⟨hzA, fun hzU ↦ Set.notMem_empty z (hdisj ▸ ⟨hzA, hzU, hzV⟩)⟩
          change infDist z A₂ < infDist z A₁
          rwa [infDist_zero_of_mem hz_in_A₂]
      let Kseq : ℕ → Set X := fun n ↦ C n \ (W₁ ∪ W₂)
      have hK_comp : ∀ n, IsCompact (Kseq n) :=
        fun n ↦ (hcomp n).of_isClosed_subset ((hclosed n).sdiff (hW₁_open.union hW₂_open))
          Set.sdiff_subset
      have hK_cl : ∀ n, IsClosed (Kseq n) := fun n ↦ (hclosed n).sdiff (hW₁_open.union hW₂_open)
      have hK_anti : Antitone Kseq := fun m n hmn z hz ↦ ⟨hanti hmn hz.1, hz.2⟩
      have hK_inter : (⋂ n, Kseq n) = ∅ := by
        ext z
        simp only [mem_iInter, Kseq, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
        by_cases hzA : z ∈ A
        · exact ⟨0, fun h ↦ h.2 (hA_sub_W hzA)⟩
        · simp only [A, mem_iInter, not_forall] at hzA
          rcases hzA with ⟨n, hn⟩
          exact ⟨n, fun h ↦ hn h.1⟩
      have hfin : ∃ s : Finset ℕ, (⋂ n ∈ s, Kseq n) = ∅ := by
        by_contra! hne_all
        obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          Kseq (Antitone.directed_ge hK_anti)
          (fun n ↦ hne_all {n} |>.mono (by simp)) hK_comp hK_cl
        exact Set.notMem_empty z (hK_inter ▸ hz)
      rcases hfin with ⟨s, hs⟩
      let N : ℕ := s.sup id
      have hKN_emp : Kseq N = ∅ := by
        rw [← subset_empty_iff, ← hs]
        intro z hz
        refine mem_iInter₂.mpr fun n hn ↦ hK_anti ?_ hz
        exact Finset.le_sup (f := id) hn
      have hCN_sub : C N ⊆ W₁ ∪ W₂ := by
        intro z hz
        by_contra hnot
        have hzK : z ∈ Kseq N := ⟨hz, hnot⟩
        rw [hKN_emp] at hzK
        exact hzK
      have hCN_disj : (C N ∩ (W₁ ∩ W₂)) = ∅ := by
        rw [hW_disj.eq_bot]
        exact inter_empty _
      rcases isPreconnected_iff_subset_of_disjoint.mp (hconn N) W₁ W₂ hW₁_open hW₂_open
        hCN_sub hCN_disj with h1 | h2
      · exfalso
        have ha₂W₁ : a₂ ∈ W₁ := h1 (iInter_subset C N ha₂.1)
        have ha₂W₂ : a₂ ∈ W₂ := by
          have hpos : 0 < infDist a₂ A₁ :=
            (hA₁_cl.notMem_iff_infDist_pos ⟨a₁, ha₁⟩).mp fun h ↦
              Set.notMem_empty a₂ (hdisj ▸ ⟨ha₂.1, by
                rcases hsub ha₂.1 with hU' | hV'
                · exact False.elim (ha₂.2 hU')
                · exfalso
                  exact h.2 hV'⟩)
          change infDist a₂ A₂ < infDist a₂ A₁
          rwa [infDist_zero_of_mem ha₂]
        exact Set.disjoint_left.mp hW_disj ha₂W₁ ha₂W₂
      · exfalso
        have ha₁W₂ : a₁ ∈ W₂ := h2 (iInter_subset C N ha₁.1)
        have ha₁W₁ : a₁ ∈ W₁ := by
          have hpos : 0 < infDist a₁ A₂ :=
            (hA₂_cl.notMem_iff_infDist_pos ⟨a₂, ha₂⟩).mp fun h ↦
              Set.notMem_empty a₁ (hdisj ▸ ⟨ha₁.1, by
                rcases hsub ha₁.1 with hU' | hV'
                · exfalso
                  exact h.2 hU'
                · exact False.elim (ha₁.2 hV')⟩)
          change infDist a₁ A₁ < infDist a₁ A₂
          rwa [infDist_zero_of_mem ha₁]
        exact Set.disjoint_left.mp hW_disj ha₁W₁ ha₁W₂

end CompactOmegaLimit

section SemiflowOmegaProperties

variable {X : Type*} [MetricSpace X]

/-- Every $\omega$-limit point of an initial state `x ∈ D` in a closed forward-invariant domain `D`
belongs to `D`. -/
theorem omegaLimit_singleton_subset {S : ℝ → X → X} {D : Set X}
    (hD_cl : IsClosed D) (hinv : IsForwardInvariant S D) {x : X} (hxD : x ∈ D) :
    omegaLimit atTop S {x} ⊆ D := by
  intro p hp
  have hsub : tailOrbit S {x} 0 ⊆ D := by
    intro w hw
    rcases mem_tailOrbit_iff.mp hw with ⟨τ, hτ, z, hz, rfl⟩
    rw [mem_singleton_iff.mp hz]
    exact hinv hτ hxD
  exact (closure_minimal hsub hD_cl) (omegaLimit_subset_closure_tailOrbit S {x} le_rfl hp)

/-- On a compact forward-invariant set `D`, every forward orbit starting at `x ∈ D` has a nonempty
$\omega$-limit set. -/
theorem omegaLimit_singleton_nonempty {S : ℝ → X → X} {D : Set X}
    (hD_comp : IsCompact D) (hinv : IsForwardInvariant S D) {x : X} (hxD : x ∈ D) :
    (omegaLimit atTop S {x}).Nonempty := by
  have hseq : ∀ n : ℕ, S (n : ℝ) x ∈ D := fun n ↦ hinv (Nat.cast_nonneg n) hxD
  obtain ⟨p, -, φ, hφ, hp_tend⟩ := hD_comp.tendsto_subseq hseq
  refine ⟨p, mem_omegaLimit_of_tendsto (t := fun k ↦ (φ k : ℝ)) (x := fun _ ↦ x) ?_ ?_ hp_tend⟩
  · exact tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  · exact Eventually.of_forall fun _ ↦ mem_singleton x

/-- On a compact forward-invariant set `D`, `omegaLimit atTop S {x}` is compact for every
`x ∈ D`. -/
theorem isCompact_omegaLimit_singleton {S : ℝ → X → X} {D : Set X}
    (hD_comp : IsCompact D) (hinv : IsForwardInvariant S D) {x : X} (hxD : x ∈ D) :
    IsCompact (omegaLimit atTop S {x}) :=
  hD_comp.of_isClosed_subset (isClosed_omegaLimit (f := atTop) (ϕ := S) (s := {x}))
    (omegaLimit_singleton_subset hD_comp.isClosed hinv hxD)

/-- On a compact forward-invariant set `D`, if `t ↦ S t x` is continuous on `[0, +∞)`, then
`omegaLimit atTop S {x}` is connected. -/
theorem isConnected_omegaLimit_singleton {S : ℝ → X → X} {D : Set X}
    (hD_comp : IsCompact D) (hinv : IsForwardInvariant S D)
    {x : X} (hxD : x ∈ D) (htime : ContinuousOn (fun t ↦ S t x) (Ici 0)) :
    IsConnected (omegaLimit atTop S {x}) := by
  refine ⟨omegaLimit_singleton_nonempty hD_comp hinv hxD, ?_⟩
  let C : ℕ → Set X := fun n ↦ closure (tailOrbit S {x} (n : ℝ))
  have hEq : omegaLimit atTop S {x} = ⋂ n : ℕ, C n := by
    rw [omegaLimit_atTop_eq_biInter_tailOrbit]
    ext z
    simp only [mem_iInter, C]
    refine ⟨fun h n ↦ h n (Nat.cast_nonneg n), fun h t _ ↦ ?_⟩
    let n : ℕ := ⌈t⌉₊
    have htn : t ≤ (n : ℝ) := Nat.le_ceil t
    exact closure_mono (tailOrbit_anti S {x} htn) (h n)
  rw [hEq]
  refine isPreconnected_iInter_of_antitone_isCompact ?_ ?_ (fun _ ↦ isClosed_closure) ?_
  · intro m n hmn
    exact closure_mono (tailOrbit_anti S {x} (Nat.cast_le.mpr hmn))
  · intro n
    have hsub : C n ⊆ D := by
      refine closure_minimal ?_ hD_comp.isClosed
      intro w hw
      rcases mem_tailOrbit_iff.mp hw with ⟨τ, hτ, y, hy, rfl⟩
      rw [mem_singleton_iff.mp hy]
      exact hinv ((Nat.cast_nonneg n).trans hτ) hxD
    exact hD_comp.of_isClosed_subset isClosed_closure hsub
  · intro n
    have htail_eq : tailOrbit S {x} (n : ℝ) = (fun τ : ℝ ↦ S τ x) '' Ici (n : ℝ) := by
      ext z
      simp only [mem_tailOrbit_iff, mem_singleton_iff, exists_eq_left, mem_image, mem_Ici]
    change IsPreconnected (closure (tailOrbit S {x} (n : ℝ)))
    rw [htail_eq]
    have hcont_n : ContinuousOn (fun τ : ℝ ↦ S τ x) (Ici (n : ℝ)) :=
      htime.mono (Ici_subset_Ici.mpr (Nat.cast_nonneg n))
    exact (isPreconnected_Ici.image _ hcont_n).closure

/-- Backward invariance (surjectivity of `S t`) on `omegaLimit atTop S {x}` inside a compact
forward-invariant set `D`. -/
theorem exists_preimage_omegaLimit_singleton {S : ℝ → X → X} {D : Set X}
    (hD_comp : IsCompact D) (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    {x p : X} (hxD : x ∈ D) (hp : p ∈ omegaLimit atTop S {x}) {t : ℝ} (ht : 0 ≤ t) :
    ∃ q ∈ omegaLimit atTop S {x}, q ∈ D ∧ S t q = p := by
  obtain ⟨τ, _, hτ_top, hτ_tend⟩ := exists_seq_tendsto_of_mem_omegaLimit_singleton hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ_top.eventually (eventually_ge_atTop t))
  let u : ℕ → X := fun k ↦ S (τ (k + N) - t) x
  have huD : ∀ k : ℕ, u k ∈ D := fun k ↦
    hinv (sub_nonneg.mpr (hN (k + N) (Nat.le_add_left N k))) hxD
  obtain ⟨q, hqD, ψ, hψ, hq_tend⟩ := hD_comp.tendsto_subseq huD
  have hsh_top : Tendsto (fun k ↦ τ (ψ k + N) - t) atTop atTop := by
    have hsub_top : Tendsto (fun k ↦ τ (ψ k + N)) atTop atTop :=
      hτ_top.comp ((hψ.add_const N).tendsto_atTop)
    exact tendsto_atTop_add_const_right atTop (-t) hsub_top
  have hq_om : q ∈ omegaLimit atTop S {x} :=
    mem_omegaLimit_of_tendsto hsh_top (Eventually.of_forall fun _ ↦ mem_singleton x) hq_tend
  refine ⟨q, hq_om, hqD, ?_⟩
  have hq_within : Tendsto (fun k ↦ u (ψ k)) atTop (nhdsWithin q D) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_tend, Eventually.of_forall fun k ↦ huD (ψ k)⟩
  have hSt_tend : Tendsto (fun k ↦ S t (u (ψ k))) atTop (nhds (S t q)) :=
    ((hsem.2.2 ht) q hqD).tendsto.comp hq_within
  have hEq : ∀ k, S t (u (ψ k)) = S (τ (ψ k + N)) x := fun k ↦ by
    dsimp [u]
    rw [← hsem.2.1 ht (sub_nonneg.mpr (hN (ψ k + N) (Nat.le_add_left N (ψ k)))) x hxD,
      add_sub_cancel]
  have hp_sub : Tendsto (fun k ↦ S (τ (ψ k + N)) x) atTop (nhds p) :=
    hτ_tend.comp ((hψ.add_const N).tendsto_atTop)
  exact tendsto_nhds_unique hSt_tend (hp_sub.congr fun k ↦ (hEq k).symm)

private lemma omegaLimit_subset_of_mem_omegaLimit {S : ℝ → X → X} {D : Set X}
    (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    {x a : X} (hxD : x ∈ D) (haD : a ∈ D) (ha : a ∈ omegaLimit atTop S {x}) :
    omegaLimit atTop S {a} ⊆ omegaLimit atTop S {x} := by
  intro c hc
  have htail : tailOrbit S {a} 0 ⊆ omegaLimit atTop S {x} := by
    intro w hw
    rcases mem_tailOrbit_iff.mp hw with ⟨τ, hτ, z, hz, rfl⟩
    rw [mem_singleton_iff.mp hz]
    exact (mem_omegaLimit_singleton_apply hsem hinv hxD haD ha hτ).1
  exact (closure_minimal htail (isClosed_omegaLimit (f := atTop) (ϕ := S) (s := {x})))
    (omegaLimit_subset_closure_tailOrbit S {a} le_rfl hc)

end SemiflowOmegaProperties

section LimitSetDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Colimiting Principle**: if `x, y ∈ D` satisfy `y - x ∈ K` and `x ≠ y`, and along some
unbounded time sequence `t k → +∞` both `S (t k) x → p` and `S (t k) y → p` under a strongly
`(K, V)`-monotone semiflow `S` on a closed forward-invariant domain `D` (`D - D ⊆ V`), then `p` is
a stationary point of `S`. -/
theorem isStationaryPoint_of_common_tendsto {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} {D : Set E} (hD_cl : IsClosed D) (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun q : ℝ × E ↦ S q.1 q.2) (Ici 0 ×ˢ D))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    {x y p : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K) (hne : x ≠ y)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (hx_tend : Tendsto (fun k ↦ S (t k) x) atTop (nhds p))
    (hy_tend : Tendsto (fun k ↦ S (t k) y) atTop (nhds p)) :
    IsStationaryPoint S p := by
  have hpD : p ∈ D := hD_cl.mem_of_tendsto hx_tend
    ((ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hinv hk hxD)
  have hrel : S 1 y - S 1 x ∈ relConeInterior K V := hstrong.2 zero_lt_one hxD hyD hxy hne
  rcases mem_relConeInterior_iff.mp hrel with ⟨-, U, hU, hmemU, hUV⟩
  have hcont_x : ContinuousOn (fun h : ℝ ↦ S 1 y - S (1 + h) x) (Ici 0) :=
    continuousOn_const.sub <| hjoint.comp
      (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).prodMk continuousOn_const)
      fun h (hh : 0 ≤ h) ↦ ⟨mem_Ici.mpr (add_nonneg zero_le_one hh), hxD⟩
  have hcont_y : ContinuousOn (fun h : ℝ ↦ S (1 + h) y - S 1 x) (Ici 0) :=
    (hjoint.comp (s := Ici (0 : ℝ))
      (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).prodMk continuousOn_const)
      fun h (hh : 0 ≤ h) ↦ ⟨mem_Ici.mpr (add_nonneg zero_le_one hh), hyD⟩).sub continuousOn_const
  have hev_x : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ici 0), S 1 y - S (1 + h) x ∈ U :=
    (hcont_x 0 le_rfl).eventually (hU.mem_nhds (by simpa using hmemU))
  have hev_y : ∀ᶠ h in nhdsWithin (0 : ℝ) (Ici 0), S (1 + h) y - S 1 x ∈ U :=
    (hcont_y 0 le_rfl).eventually (hU.mem_nhds (by simpa using hmemU))
  rcases Metric.mem_nhdsWithin_iff.mp (hev_x.and hev_y) with ⟨r, hr, hball⟩
  set h₀ : ℝ := r / 2
  have hh₀_pos : 0 < h₀ := half_pos hr
  have hfix_small : ∀ h ∈ Icc 0 h₀, S h p = p := by
    intro h ⟨hh0, hhh₀⟩
    have hmem_b : h ∈ Metric.ball (0 : ℝ) r ∩ Ici 0 := by
      refine ⟨Metric.mem_ball.mpr ?_, hh0⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hh0]
      exact hhh₀.trans_lt (half_lt_self hr)
    obtain ⟨hxU, hyU⟩ := hball hmem_b
    have h1xK : S 1 y - S (1 + h) x ∈ K :=
      hUV ⟨hxU, hDV _ (hinv (by linarith) hxD) _ (hinv zero_le_one hyD)⟩
    have h1yK : S (1 + h) y - S 1 x ∈ K :=
      hUV ⟨hyU, hDV _ (hinv zero_le_one hxD) _ (hinv (by linarith) hyD)⟩
    have hev_le : ∀ᶠ k in atTop, S (t k) y - S h (S (t k) x) ∈ (K : Set E) := by
      filter_upwards [ht_top.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
      have hsub0 : 0 ≤ t k - 1 := sub_nonneg.mpr hk
      have hy_eq : S (t k - 1) (S 1 y) = S (t k) y := by
        rw [← hsem.2.1 hsub0 zero_le_one y hyD, sub_add_cancel]
      have hx_eq : S (t k - 1) (S (1 + h) x) = S h (S (t k) x) := by
        rw [← hsem.2.1 hsub0 (by linarith) x hxD, ← hsem.2.1 hh0 (by linarith) x hxD]
        congr 1
        ring
      rw [← hy_eq, ← hx_eq]
      exact hstrong.1 hsub0 (hinv (by linarith) hxD) (hinv zero_le_one hyD) h1xK
    have hev_ge : ∀ᶠ k in atTop, S h (S (t k) y) - S (t k) x ∈ (K : Set E) := by
      filter_upwards [ht_top.eventually (eventually_ge_atTop (1 : ℝ))] with k hk
      have hsub0 : 0 ≤ t k - 1 := sub_nonneg.mpr hk
      have hy_eq : S (t k - 1) (S (1 + h) y) = S h (S (t k) y) := by
        rw [← hsem.2.1 hsub0 (by linarith) y hyD, ← hsem.2.1 hh0 (by linarith) y hyD]
        congr 1
        ring
      have hx_eq : S (t k - 1) (S 1 x) = S (t k) x := by
        rw [← hsem.2.1 hsub0 zero_le_one x hxD, sub_add_cancel]
      rw [← hy_eq, ← hx_eq]
      exact hstrong.1 hsub0 (hinv zero_le_one hxD) (hinv (by linarith) hyD) h1yK
    have hx_within : Tendsto (fun k ↦ S (t k) x) atTop (nhdsWithin p D) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx_tend,
        (ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hinv hk hxD⟩
    have hy_within : Tendsto (fun k ↦ S (t k) y) atTop (nhdsWithin p D) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy_tend,
        (ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hinv hk hyD⟩
    have hShx : Tendsto (fun k ↦ S h (S (t k) x)) atTop (nhds (S h p)) :=
      ((hsem.2.2 hh0) p hpD).tendsto.comp hx_within
    have hShy : Tendsto (fun k ↦ S h (S (t k) y)) atTop (nhds (S h p)) :=
      ((hsem.2.2 hh0) p hpD).tendsto.comp hy_within
    have hp_ge : p - S h p ∈ K := hK_closed.mem_of_tendsto (hy_tend.sub hShx) hev_le
    have hp_le : S h p - p ∈ K := hK_closed.mem_of_tendsto (hShy.sub hx_tend) hev_ge
    exact eq_of_sub_mem_of_inf_neg_eq_bot hK_proper hp_ge hp_le
  intro τ hτ
  let m : ℕ := ⌊τ / h₀⌋₊ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let step : ℝ := τ / (m : ℝ)
  have hstep0 : 0 ≤ step := div_nonneg hτ hm_pos.le
  have hstep_le : step ≤ h₀ := by
    rw [div_le_iff₀ hm_pos, mul_comm]
    have hlt : τ / h₀ < (m : ℝ) := by
      simpa [m] using Nat.lt_floor_add_one (τ / h₀)
    exact ((div_lt_iff₀ hh₀_pos).mp hlt).le
  have hiter : ∀ j : ℕ, S ((j : ℝ) * step) p = p := by
    intro j
    induction j with
    | zero => simpa using hsem.1 p hpD
    | succ j ih =>
      have hj0 : 0 ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg j) hstep0
      rw [Nat.cast_succ, add_one_mul, hsem.2.1 hj0 hstep0 p hpD,
        hfix_small step ⟨hstep0, hstep_le⟩, ih]
  have hmul : (m : ℝ) * step = τ := mul_div_cancel₀ τ hm_pos.ne'
  simpa [hmul] using hiter m

/-- **Order Propagation Lemma**: if `x, y ∈ D` satisfy `y - x ∈ K`, and along `t k → +∞` we have
`S (t k) x → a` and `S (t k) y → b` with `a ≠ b`, then `b - S τ a ∈ K` and `S τ a ≠ b` for every
`τ ≥ 0`. -/
theorem omegaLimit_order_propagation {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} {D : Set E} (hD_cl : IsClosed D) (hDV : ∀ u ∈ D, ∀ v ∈ D, v - u ∈ V)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun q : ℝ × E ↦ S q.1 q.2) (Ici 0 ×ˢ D))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    {x y a b : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ha_tend : Tendsto (fun k ↦ S (t k) x) atTop (nhds a))
    (hb_tend : Tendsto (fun k ↦ S (t k) y) atTop (nhds b))
    (hab_ne : a ≠ b) :
    ∀ τ : ℝ, 0 ≤ τ → b - S τ a ∈ K ∧ S τ a ≠ b := by
  have haD : a ∈ D := hD_cl.mem_of_tendsto ha_tend
    ((ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hinv hk hxD)
  have hbD : b ∈ D := hD_cl.mem_of_tendsto hb_tend
    ((ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hinv hk hyD)
  have ha_om : a ∈ omegaLimit atTop S {x} :=
    mem_omegaLimit_of_tendsto ht_top (Eventually.of_forall fun _ ↦ mem_singleton x) ha_tend
  have habK : b - a ∈ K := hK_closed.mem_of_tendsto (hb_tend.sub ha_tend)
    ((ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hstrong.1 hk hxD hyD hxy)
  have htime : ∀ z ∈ D, ContinuousOn (fun s ↦ S s z) (Ici 0) := fun z hzD ↦
    hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hzD⟩
  have hne_all : ∀ τ : ℝ, 0 ≤ τ → S τ a ≠ b := by
    intro τ hτ heq
    have hb_om : b ∈ omegaLimit atTop S {x} :=
      heq ▸ (mem_omegaLimit_singleton_apply hsem hinv hxD haD ha_om hτ).1
    exact hab_ne (eq_of_mem_omegaLimit_of_sub_mem_cone hK_closed hK_proper hDV hsem hinv htime
      hstrong hxD haD hbD ha_om hb_om habK)
  let Wsub : Set ↥(Ici (0 : ℝ)) := {τ | b - S τ.1 a ∈ (K : Set E)}
  have h0_mem : (⟨0, le_rfl⟩ : ↥(Ici (0 : ℝ))) ∈ Wsub := by
    change b - S 0 a ∈ (K : Set E)
    simpa [hsem.1 a haD] using habK
  have hW_cl : IsClosed Wsub :=
    hK_closed.preimage <| continuous_const.sub <|
      (htime a haD).comp_continuous continuous_subtype_val Subtype.prop
  have hW_open : IsOpen Wsub := by
    rw [isOpen_iff_forall_mem_open]
    intro τ₀ hτ₀K
    have hSa_D : S τ₀.1 a ∈ D := hinv τ₀.2 haD
    have hrel : S 1 b - S (1 + τ₀.1) a ∈ relConeInterior K V := by
      rw [hsem.2.1 zero_le_one τ₀.2 a haD]
      exact hstrong.2 zero_lt_one hSa_D hbD hτ₀K (hne_all τ₀.1 τ₀.2)
    rcases mem_relConeInterior_iff.mp hrel with ⟨-, U, hU, hmemU, hUV⟩
    rcases isOpen_prod_iff.mp (hU.preimage (continuous_snd.sub continuous_fst))
        (S (1 + τ₀.1) a) (S 1 b) hmemU with ⟨Ua, Ub, hUa, hUb, haUa, hbUb, hprodU⟩
    have hcont_1a : Continuous (fun σ : ↥(Ici (0 : ℝ)) ↦ S (1 + σ.1) a) :=
      (htime a haD).comp_continuous (continuous_const.add continuous_subtype_val)
        fun σ ↦ add_nonneg zero_le_one σ.2
    refine ⟨(fun σ : ↥(Ici (0 : ℝ)) ↦ S (1 + σ.1) a) ⁻¹' Ua, ?_, hUa.preimage hcont_1a, haUa⟩
    intro σ hσUa
    have h1σ_nonneg : 0 ≤ 1 + σ.1 := add_nonneg zero_le_one σ.2
    have hx_within : Tendsto (fun k ↦ S (t k) x) atTop (nhdsWithin a D) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_tend,
        (ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hinv hk hxD⟩
    have hy_within : Tendsto (fun k ↦ S (t k) y) atTop (nhdsWithin b D) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb_tend,
        (ht_top.eventually (eventually_ge_atTop 0)).mono fun k hk ↦ hinv hk hyD⟩
    have hSx_tend : Tendsto (fun k ↦ S (1 + σ.1) (S (t k) x)) atTop (nhds (S (1 + σ.1) a)) :=
      ((hsem.2.2 h1σ_nonneg) a haD).tendsto.comp hx_within
    have hSy_tend : Tendsto (fun k ↦ S 1 (S (t k) y)) atTop (nhds (S 1 b)) :=
      ((hsem.2.2 zero_le_one) b hbD).tendsto.comp hy_within
    obtain ⟨k₀, hk₀_0, hk₀_x, hk₀_y⟩ :=
      ((ht_top.eventually (eventually_ge_atTop 0)).and
        ((hSx_tend.eventually (hUa.mem_nhds hσUa)).and
          (hSy_tend.eventually (hUb.mem_nhds hbUb)))).exists
    have hx1_eq : S (1 + σ.1) (S (t k₀) x) = S (t k₀ + 1 + σ.1) x := by
      rw [← hsem.2.1 h1σ_nonneg hk₀_0 x hxD]
      congr 1
      ring
    have hy1_eq : S 1 (S (t k₀) y) = S (t k₀ + 1) y := by
      rw [← hsem.2.1 zero_le_one hk₀_0 y hyD]
      congr 1
      ring
    rw [hx1_eq] at hk₀_x
    rw [hy1_eq] at hk₀_y
    have hstepK : S (t k₀ + 1) y - S (t k₀ + 1 + σ.1) x ∈ K := by
      refine hUV ⟨mem_preimage.mp (hprodU (mk_mem_prod hk₀_x hk₀_y)), ?_⟩
      exact hDV _ (hinv (by linarith [σ.2]) hxD) _ (hinv (by linarith) hyD)
    have hev_m : ∀ᶠ m in atTop, S (t m) y - S σ.1 (S (t m) x) ∈ (K : Set E) := by
      filter_upwards [ht_top.eventually (eventually_ge_atTop (t k₀ + 1))] with m hm
      have hsub_m : 0 ≤ t m - (t k₀ + 1) := sub_nonneg.mpr hm
      have hym_eq : S (t m - (t k₀ + 1)) (S (t k₀ + 1) y) = S (t m) y := by
        rw [← hsem.2.1 hsub_m (by linarith) y hyD, sub_add_cancel]
      have hxm_eq : S (t m - (t k₀ + 1)) (S (t k₀ + 1 + σ.1) x) = S σ.1 (S (t m) x) := by
        have htm0 : 0 ≤ t m := by linarith
        rw [← hsem.2.1 hsub_m (by linarith [σ.2]) x hxD, ← hsem.2.1 σ.2 htm0 x hxD]
        congr 1
        ring
      rw [← hym_eq, ← hxm_eq]
      exact hstrong.1 hsub_m (hinv (by linarith [σ.2]) hxD) (hinv (by linarith) hyD) hstepK
    have hSσx : Tendsto (fun m ↦ S σ.1 (S (t m) x)) atTop (nhds (S σ.1 a)) :=
      ((hsem.2.2 σ.2) a haD).tendsto.comp hx_within
    exact hK_closed.mem_of_tendsto (hb_tend.sub hSσx) hev_m
  have : ConnectedSpace ↥(Ici (0 : ℝ)) := Subtype.connectedSpace isConnected_Ici
  have hW_univ : Wsub = Set.univ := IsClopen.eq_univ ⟨hW_cl, hW_open⟩ ⟨⟨0, le_rfl⟩, h0_mem⟩
  intro τ hτ
  have hmem : (⟨τ, hτ⟩ : ↥(Ici (0 : ℝ))) ∈ Wsub := hW_univ ▸ mem_univ _
  exact ⟨hmem, hne_all τ hτ⟩

/-- **Hirsch–Smith Absorption Principle (left version)**: if `u, v ∈ D` and some point
`p ∈ omegaLimit atTop S {u}` lies strictly below `omegaLimit atTop S {v}` (`q - p ∈ K` and `p ≠ q`
for all `q ∈ omegaLimit atTop S {v}`), then `q - a ∈ relConeInterior K V` for every
`a ∈ omegaLimit atTop S {u}` and every `q ∈ omegaLimit atTop S {v}`. -/
theorem omegaLimit_absorption_left {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} {D : Set E} (hD_comp : IsCompact D) (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun q : ℝ × E ↦ S q.1 q.2) (Ici 0 ×ˢ D))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    {u v p : E} (huD : u ∈ D) (hvD : v ∈ D)
    (hp_om : p ∈ omegaLimit atTop S {u})
    (hp_lt : ∀ q ∈ omegaLimit atTop S {v}, q - p ∈ K ∧ p ≠ q) :
    ∀ a ∈ omegaLimit atTop S {u}, ∀ b ∈ omegaLimit atTop S {v},
      b - a ∈ relConeInterior K V := by
  have hpD : p ∈ D := omegaLimit_singleton_subset hD_comp.isClosed hinv huD hp_om
  obtain ⟨hp1_om, hp1_D⟩ := mem_omegaLimit_singleton_apply hsem hinv huD hpD hp_om zero_le_one
  set p' : E := S 1 p
  have hp'_int : ∀ q ∈ omegaLimit atTop S {v}, q - p' ∈ relConeInterior K V := by
    intro q hq
    obtain ⟨q₀, hq₀_om, hq₀_D, hq₀_eq⟩ :=
      exists_preimage_omegaLimit_singleton hD_comp hsem hinv hvD hq zero_le_one
    obtain ⟨hq₀p_K, hq₀p_ne⟩ := hp_lt q₀ hq₀_om
    rw [← hq₀_eq]
    exact hstrong.2 zero_lt_one hpD hq₀_D hq₀p_K hq₀p_ne
  have hOmv_comp : IsCompact (omegaLimit atTop S {v}) :=
    isCompact_omegaLimit_singleton hD_comp hinv hvD
  obtain ⟨q_wit, hq_wit⟩ := omegaLimit_singleton_nonempty hD_comp hinv hvD
  have hsep : ∃ δ > 0, ∃ Vopen : Set E, IsOpen Vopen ∧ omegaLimit atTop S {v} ⊆ Vopen ∧
      ∀ w ∈ Metric.ball p' δ ∩ D, ∀ z ∈ Vopen ∩ D, z - w ∈ K := by
    let Ωv := omegaLimit atTop S {v}
    have hlocal : ∀ q : ↥Ωv, ∃ r > 0,
        ∀ w ∈ Metric.ball p' r ∩ D, ∀ z ∈ Metric.ball q.1 r ∩ D, z - w ∈ K := by
      intro q
      rcases mem_relConeInterior_iff.mp (hp'_int q.1 q.2) with ⟨-, Wq, hWq, hmemWq, hWqV⟩
      rcases Metric.isOpen_iff.mp hWq (q.1 - p') hmemWq with ⟨ε, hε, hballWq⟩
      refine ⟨ε / 2, half_pos hε, fun w ⟨hwB, hwD⟩ z ⟨hzB, hzD⟩ ↦
        hWqV ⟨hballWq ?_, hDV w hwD z hzD⟩⟩
      rw [Metric.mem_ball, dist_eq_norm] at hwB hzB ⊢
      have hrew : (z - w) - (q.1 - p') = (z - q.1) - (w - p') := by abel
      rw [hrew]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    choose rad hrad_pos hrad_K using hlocal
    obtain ⟨s, hs_cov⟩ := hOmv_comp.elim_finite_subcover (fun q : ↥Ωv ↦ Metric.ball q.1 (rad q))
      (fun _ ↦ Metric.isOpen_ball)
      (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrad_pos ⟨q, hq⟩)⟩)
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov hq_wit) with ⟨q, hqs, -⟩
      exact ⟨q, hqs⟩
    let δ : ℝ := s.inf' hs_ne rad
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun q _ ↦ hrad_pos q
    let Vopen : Set E := ⋃ q ∈ s, Metric.ball q.1 (rad q)
    have hVopen : IsOpen Vopen := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    refine ⟨δ, hδ_pos, Vopen, hVopen, hs_cov, fun w ⟨hwB, hwD⟩ z ⟨hzV, hzD⟩ ↦ ?_⟩
    rcases mem_iUnion₂.mp hzV with ⟨q, hqs, hzq⟩
    have hw_rad : w ∈ Metric.ball p' (rad q) :=
      Metric.ball_subset_ball (Finset.inf'_le rad hqs) hwB
    exact hrad_K q w ⟨hw_rad, hwD⟩ z ⟨hzq, hzD⟩
  rcases hsep with ⟨δ, hδ_pos, Vopen, hVopen, hOmv_sub, hVK⟩
  have hTv_ex : ∃ Tv : ℝ, 0 ≤ Tv ∧ ∀ r ≥ Tv, S r v ∈ Vopen := by
    by_contra! hnot
    let rseq : ℕ → ℝ := fun n ↦ Classical.choose (hnot n (Nat.cast_nonneg n))
    have hr_ge : ∀ n : ℕ, (n : ℝ) ≤ rseq n :=
      fun n ↦ (Classical.choose_spec (hnot n (Nat.cast_nonneg n))).1
    have hr_not : ∀ n : ℕ, S (rseq n) v ∉ Vopen :=
      fun n ↦ (Classical.choose_spec (hnot n (Nat.cast_nonneg n))).2
    have hr_top : Tendsto rseq atTop atTop :=
      tendsto_atTop_mono hr_ge tendsto_natCast_atTop_atTop
    have hv_mem : ∀ n : ℕ, S (rseq n) v ∈ D \ Vopen :=
      fun n ↦ ⟨hinv ((Nat.cast_nonneg n).trans (hr_ge n)) hvD, hr_not n⟩
    have hdiff_comp : IsCompact (D \ Vopen) :=
      hD_comp.of_isClosed_subset (hD_comp.isClosed.sdiff hVopen) Set.sdiff_subset
    obtain ⟨q, ⟨-, hq_notV⟩, φ, hφ, hq_tend⟩ := hdiff_comp.tendsto_subseq hv_mem
    have hq_om : q ∈ omegaLimit atTop S {v} :=
      mem_omegaLimit_of_tendsto (hr_top.comp hφ.tendsto_atTop)
        (Eventually.of_forall fun _ ↦ mem_singleton v) hq_tend
    exact hq_notV (hOmv_sub hq_om)
  rcases hTv_ex with ⟨Tv, hTv0, hTv_mem⟩
  obtain ⟨_, ⟨ht₀B, ht₀_tail⟩⟩ := mem_closure_iff.mp
    (omegaLimit_subset_closure_tailOrbit S {u} le_rfl hp1_om)
    (Metric.ball p' δ) Metric.isOpen_ball (Metric.mem_ball_self hδ_pos)
  rcases mem_iUnion₂.mp ht₀_tail with ⟨t₀, ht₀0, z₀, hz₀, hSt₀_eq⟩
  rw [mem_singleton_iff.mp hz₀] at hSt₀_eq
  have hSt₀B : S t₀ u ∈ Metric.ball p' δ ∩ D := ⟨hSt₀_eq.symm ▸ ht₀B, hinv ht₀0 huD⟩
  have hbase_le : ∀ r ≥ Tv, S r v - S t₀ u ∈ K :=
    fun r hr ↦ hVK (S t₀ u) hSt₀B (S r v) ⟨hTv_mem r hr, hinv (hTv0.trans hr) hvD⟩
  have hshift_le : ∀ τ ≥ 0, ∀ r ≥ Tv, S (r + τ) v - S (t₀ + τ) u ∈ K := by
    intro τ hτ r hr
    have hr0 : 0 ≤ r := hTv0.trans hr
    rw [add_comm r τ, add_comm t₀ τ, hsem.2.1 hτ hr0 v hvD, hsem.2.1 hτ ht₀0 u huD]
    exact hstrong.1 hτ (hinv ht₀0 huD) (hinv hr0 hvD) (hbase_le r hr)
  have htime : ∀ z ∈ D, ContinuousOn (fun s ↦ S s z) (Ici 0) := fun z hzD ↦
    hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hzD⟩
  intro a ha_om b hb_om
  obtain ⟨a₀, ha₀_om, ha₀_D, ha₀_eq⟩ :=
    exists_preimage_omegaLimit_singleton hD_comp hsem hinv huD ha_om zero_le_one
  obtain ⟨b₀, hb₀_om, hb₀_D, hb₀_eq⟩ :=
    exists_preimage_omegaLimit_singleton hD_comp hsem hinv hvD hb_om zero_le_one
  obtain ⟨sseq, _, hs_top, ha₀_tend⟩ := exists_seq_tendsto_of_mem_omegaLimit_singleton ha₀_om
  let Tbound : ℕ → ℝ := fun n ↦ max 0 (sseq n + Tv)
  have hTb0 : ∀ n, 0 ≤ Tbound n := fun _ ↦ le_max_left 0 _
  have hTb_top : Tendsto Tbound atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_trans (by linarith [hTv0]) (le_max_right 0 (sseq n + Tv))) hs_top
  obtain ⟨σseq, vseq, hσ_ge, hvseq_mem, _, hb₀_tend⟩ :=
    exists_seq_tendsto_of_mem_omegaLimit hb₀_om hTb0 hTb_top
  have hb₀_tend' : Tendsto (fun n ↦ S (σseq n) v) atTop (nhds b₀) :=
    hb₀_tend.congr fun n ↦ by rw [mem_singleton_iff.mp (hvseq_mem n)]
  have hev_ba : ∀ᶠ n in atTop, S (σseq n) v - S (sseq n) u ∈ (K : Set E) := by
    filter_upwards [hs_top.eventually (eventually_ge_atTop t₀)] with n hsn
    have hτn0 : 0 ≤ sseq n - t₀ := sub_nonneg.mpr hsn
    have hrn_ge : Tv ≤ σseq n - (sseq n - t₀) := by
      have h1 : sseq n + Tv ≤ Tbound n := le_max_right 0 _
      have h2 : Tbound n ≤ σseq n := hσ_ge n
      linarith
    have hstep := hshift_le (sseq n - t₀) hτn0 (σseq n - (sseq n - t₀)) hrn_ge
    have hrew1 : (σseq n - (sseq n - t₀)) + (sseq n - t₀) = σseq n := sub_add_cancel _ _
    have hrew2 : t₀ + (sseq n - t₀) = sseq n := add_sub_cancel _ _
    rwa [hrew1, hrew2] at hstep
  have hb₀a₀_K : b₀ - a₀ ∈ K := hK_closed.mem_of_tendsto (hb₀_tend'.sub ha₀_tend) hev_ba
  have hb₀a₀_ne : a₀ ≠ b₀ := by
    intro heq
    subst heq
    obtain ⟨ha₀p_K, hp_ne_a₀⟩ := hp_lt a₀ hb₀_om
    exact hp_ne_a₀ (eq_of_mem_omegaLimit_of_sub_mem_cone hK_closed hK_proper hDV hsem hinv htime
      hstrong huD hpD ha₀_D hp_om ha₀_om ha₀p_K)
  rw [← ha₀_eq, ← hb₀_eq]
  exact hstrong.2 zero_lt_one ha₀_D hb₀_D hb₀a₀_K hb₀a₀_ne

private lemma neg_mem_relConeInterior_iff {K : PointedCone ℝ E} {V : Submodule ℝ E} {w : E} :
    w ∈ relConeInterior (-K) V ↔ -w ∈ relConeInterior K V := by
  constructor
  · rintro ⟨hwV, U, hU, hwU, hUV⟩
    refine ⟨V.neg_mem hwV, (fun z : E ↦ -z) ⁻¹' U, hU.preimage continuous_neg, ?_, ?_⟩
    · simpa using hwU
    · rintro z ⟨hzU, hzV⟩
      have hmem : -z ∈ (-K : PointedCone ℝ E) := hUV ⟨hzU, V.neg_mem hzV⟩
      simpa using Submodule.mem_neg.mp hmem
  · rintro ⟨hnwV, U, hU, hnwU, hUV⟩
    refine ⟨ by simpa using V.neg_mem hnwV, (fun z : E ↦ -z) ⁻¹' U, hU.preimage continuous_neg,
      hnwU, ?_⟩
    rintro z ⟨hzU, hzV⟩
    exact Submodule.mem_neg.mpr (hUV ⟨hzU, V.neg_mem hzV⟩)

private lemma isStronglyConeMonotoneOn_neg {K : PointedCone ℝ E} {V : Submodule ℝ E}
    {S : ℝ → E → E} {D : Set E} (h : IsStronglyConeMonotoneOn K V S D) :
    IsStronglyConeMonotoneOn (-K) V S D := by
  refine ⟨fun t ht x y hx hy hxy ↦ ?_, fun t ht x y hx hy hxy hne ↦ ?_⟩
  · rw [Submodule.mem_neg, neg_sub] at hxy ⊢
    exact h.1 ht hy hx hxy
  · rw [Submodule.mem_neg, neg_sub] at hxy
    rw [neg_mem_relConeInterior_iff, neg_sub]
    exact h.2 ht hy hx hxy hne.symm

/-- **Hirsch–Smith Absorption Principle (right / dual version)**: if `u, v ∈ D` and some point
`q ∈ omegaLimit atTop S {v}` lies strictly above `omegaLimit atTop S {u}` (`q - p ∈ K` and `p ≠ q`
for all `p ∈ omegaLimit atTop S {u}`), then `b - a ∈ relConeInterior K V` for every
`a ∈ omegaLimit atTop S {u}` and every `b ∈ omegaLimit atTop S {v}`. -/
theorem omegaLimit_absorption_right {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} {D : Set E} (hD_comp : IsCompact D) (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun q : ℝ × E ↦ S q.1 q.2) (Ici 0 ×ˢ D))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    {u v q : E} (huD : u ∈ D) (hvD : v ∈ D)
    (hq_om : q ∈ omegaLimit atTop S {v})
    (hq_gt : ∀ p ∈ omegaLimit atTop S {u}, q - p ∈ K ∧ p ≠ q) :
    ∀ a ∈ omegaLimit atTop S {u}, ∀ b ∈ omegaLimit atTop S {v},
      b - a ∈ relConeInterior K V := by
  have hneg_cl : IsClosed ((-K : PointedCone ℝ E) : Set E) := by
    have : ((-K : PointedCone ℝ E) : Set E) = (fun z : E ↦ -z) ⁻¹' (K : Set E) := by
      ext z; simp
    exact this ▸ hK_closed.preimage continuous_neg
  have hneg_proper : (-K) ⊓ -(-K) = ⊥ := by
    rw [neg_neg, inf_comm]
    exact hK_proper
  have hres := omegaLimit_absorption_left hneg_cl hneg_proper hD_comp hDV hsem hinv hjoint
    (isStronglyConeMonotoneOn_neg hstrong) hvD huD hq_om fun p hp ↦ by
      obtain ⟨hqp, hne⟩ := hq_gt p hp
      exact ⟨Submodule.mem_neg.mpr (by simpa using hqp), hne.symm⟩
  intro a ha b hb
  have hmem := hres b hb a ha
  rw [neg_mem_relConeInterior_iff, neg_sub] at hmem
  exact hmem

/-- **Limit Set Separation Principle**: if `x, y ∈ D` satisfy `y - x ∈ K` and `x ≠ y`, and along
some unbounded sequence `t k → +∞` we have `S (t k) x → a` and `S (t k) y → b` with `a ≠ b`, then
`q - p ∈ relConeInterior K V` for every `p ∈ omegaLimit atTop S {x}` and every
`q ∈ omegaLimit atTop S {y}`. -/
theorem omegaLimit_separation_of_tendsto_lt {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} {D : Set E} (hD_comp : IsCompact D) (hDV : ∀ u ∈ D, ∀ v ∈ D, v - u ∈ V)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun q : ℝ × E ↦ S q.1 q.2) (Ici 0 ×ˢ D))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    {x y a b : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K) (hne : x ≠ y)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (ha_tend : Tendsto (fun k ↦ S (t k) x) atTop (nhds a))
    (hb_tend : Tendsto (fun k ↦ S (t k) y) atTop (nhds b))
    (hab_ne : a ≠ b) :
    ∀ p ∈ omegaLimit atTop S {x}, ∀ q ∈ omegaLimit atTop S {y},
      q - p ∈ relConeInterior K V := by
  have hprop := omegaLimit_order_propagation hK_closed hK_proper hD_comp.isClosed hDV hsem hinv
    hjoint hstrong hxD hyD hxy ht_top ha_tend hb_tend hab_ne
  have ha_om : a ∈ omegaLimit atTop S {x} :=
    mem_omegaLimit_of_tendsto ht_top (Eventually.of_forall fun _ ↦ mem_singleton x) ha_tend
  have hb_om : b ∈ omegaLimit atTop S {y} :=
    mem_omegaLimit_of_tendsto ht_top (Eventually.of_forall fun _ ↦ mem_singleton y) hb_tend
  have haD : a ∈ D := omegaLimit_singleton_subset hD_comp.isClosed hinv hxD ha_om
  have habK : b - a ∈ K := by simpa [hsem.1 a haD] using (hprop 0 le_rfl).1
  have htime : ∀ z ∈ D, ContinuousOn (fun s ↦ S s z) (Ici 0) := fun z hzD ↦
    hjoint.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hzD⟩
  have hOma_sub : omegaLimit atTop S {a} ⊆ omegaLimit atTop S {x} :=
    omegaLimit_subset_of_mem_omegaLimit hsem hinv hxD haD ha_om
  have hOma_lt_b : ∀ c ∈ omegaLimit atTop S {a}, b - c ∈ K ∧ c ≠ b := by
    intro c hc
    have hcl_set : IsClosed {z : E | b - z ∈ (K : Set E)} :=
      hK_closed.preimage (continuous_const.sub continuous_id)
    have htail_sub : tailOrbit S {a} 0 ⊆ {z : E | b - z ∈ (K : Set E)} := by
      intro w hw
      rcases mem_tailOrbit_iff.mp hw with ⟨τ, hτ, z, hz, rfl⟩
      rw [mem_singleton_iff.mp hz]
      exact (hprop τ hτ).1
    have hbcK : b - c ∈ K :=
      (closure_minimal htail_sub hcl_set) (omegaLimit_subset_closure_tailOrbit S {a} le_rfl hc)
    refine ⟨hbcK, fun hcb ↦ hab_ne ?_⟩
    have hb_omx : b ∈ omegaLimit atTop S {x} := hcb ▸ hOma_sub hc
    exact eq_of_mem_omegaLimit_of_sub_mem_cone hK_closed hK_proper hDV hsem hinv htime hstrong
      hxD haD (omegaLimit_singleton_subset hD_comp.isClosed hinv hyD hb_om) ha_om hb_omx habK
  have ha_lt_y := omegaLimit_absorption_right hK_closed hK_proper hD_comp hDV hsem hinv hjoint
    hstrong haD hyD hb_om hOma_lt_b
  obtain ⟨c₀, hc₀_om⟩ := omegaLimit_singleton_nonempty hD_comp hinv haD
  have hc₀_omx : c₀ ∈ omegaLimit atTop S {x} := hOma_sub hc₀_om
  have hV_ne : ∃ w ∈ V, w ≠ 0 := ⟨y - x, hDV x hxD y hyD, sub_ne_zero.mpr hne.symm⟩
  refine omegaLimit_absorption_left hK_closed hK_proper hD_comp hDV hsem hinv hjoint hstrong
    hxD hyD hc₀_omx (fun q hq ↦ ?_)
  have hrel := ha_lt_y c₀ hc₀_om q hq
  exact ⟨relConeInterior_subset_cone K V hrel,
    fun hcq ↦ ne_zero_of_mem_relConeInterior hK_proper hV_ne hrel (by simp [hcq])⟩

/-- **Topological Limit Set Dichotomy** (Hirsch 1988; Smith & Thieme 1991, Theorem 2.1; Smith 1995,
Chapter 1, Theorem 4.3): for any distinct ordered initial states `x, y ∈ D` (`y - x ∈ K`, `x ≠ y`)
under a strongly `(K, V)`-monotone jointly continuous semiflow `S` on a compact forward-invariant
domain `D` (`D - D ⊆ V`), either
1. `q - p ∈ relConeInterior K V` for all `p ∈ omegaLimit atTop S {x}` and all
   `q ∈ omegaLimit atTop S {y}`, or
2. `omegaLimit atTop S {x} = omegaLimit atTop S {y}` and every point of `omegaLimit atTop S {x}`
   is a stationary point of `S`. -/
theorem omegaLimit_dichotomy {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} {D : Set E} (hD_comp : IsCompact D) (hDV : ∀ u ∈ D, ∀ v ∈ D, v - u ∈ V)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hjoint : ContinuousOn (fun q : ℝ × E ↦ S q.1 q.2) (Ici 0 ×ˢ D))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    {x y : E} (hxD : x ∈ D) (hyD : y ∈ D) (hxy : y - x ∈ K) (hne : x ≠ y) :
    (∀ p ∈ omegaLimit atTop S {x}, ∀ q ∈ omegaLimit atTop S {y},
        q - p ∈ relConeInterior K V) ∨
      (omegaLimit atTop S {x} = omegaLimit atTop S {y} ∧
        ∀ e ∈ omegaLimit atTop S {x}, IsStationaryPoint S e) := by
  by_cases hsep : ∃ (a b : E) (t : ℕ → ℝ), Tendsto t atTop atTop ∧
      Tendsto (fun k ↦ S (t k) x) atTop (nhds a) ∧
      Tendsto (fun k ↦ S (t k) y) atTop (nhds b) ∧ a ≠ b
  · rcases hsep with ⟨a, b, t, ht_top, ha_tend, hb_tend, hab_ne⟩
    exact Or.inl (omegaLimit_separation_of_tendsto_lt hK_closed hK_proper hD_comp hDV hsem hinv
      hjoint hstrong hxD hyD hxy hne ht_top ha_tend hb_tend hab_ne)
  · push Not at hsep
    refine Or.inr ⟨Subset.antisymm ?_ ?_, ?_⟩
    · intro p hp
      obtain ⟨τ, hτ0, hτ_top, hp_tend⟩ := exists_seq_tendsto_of_mem_omegaLimit_singleton hp
      obtain ⟨q, -, φ, hφ, hq_tend⟩ := hD_comp.tendsto_subseq fun k ↦ hinv (hτ0 k) hyD
      have ht_sub : Tendsto (τ ∘ φ) atTop atTop := hτ_top.comp hφ.tendsto_atTop
      have hp_sub : Tendsto (fun k ↦ S (τ (φ k)) x) atTop (nhds p) :=
        hp_tend.comp hφ.tendsto_atTop
      have hpq : p = q := hsep p q (τ ∘ φ) ht_sub hp_sub hq_tend
      exact hpq ▸ mem_omegaLimit_of_tendsto ht_sub
        (Eventually.of_forall fun _ ↦ mem_singleton y) hq_tend
    · intro q hq
      obtain ⟨τ, hτ0, hτ_top, hq_tend⟩ := exists_seq_tendsto_of_mem_omegaLimit_singleton hq
      obtain ⟨p, -, φ, hφ, hp_tend⟩ := hD_comp.tendsto_subseq fun k ↦ hinv (hτ0 k) hxD
      have ht_sub : Tendsto (τ ∘ φ) atTop atTop := hτ_top.comp hφ.tendsto_atTop
      have hq_sub : Tendsto (fun k ↦ S (τ (φ k)) y) atTop (nhds q) :=
        hq_tend.comp hφ.tendsto_atTop
      have hpq : p = q := hsep p q (τ ∘ φ) ht_sub hp_tend hq_sub
      exact hpq.symm ▸ mem_omegaLimit_of_tendsto ht_sub
        (Eventually.of_forall fun _ ↦ mem_singleton x) hp_tend
    · intro e he
      obtain ⟨τ, hτ0, hτ_top, he_tend⟩ := exists_seq_tendsto_of_mem_omegaLimit_singleton he
      obtain ⟨q, -, φ, hφ, hq_tend⟩ := hD_comp.tendsto_subseq fun k ↦ hinv (hτ0 k) hyD
      have ht_sub : Tendsto (τ ∘ φ) atTop atTop := hτ_top.comp hφ.tendsto_atTop
      have he_sub : Tendsto (fun k ↦ S (τ (φ k)) x) atTop (nhds e) :=
        he_tend.comp hφ.tendsto_atTop
      have heq : e = q := hsep e q (τ ∘ φ) ht_sub he_sub hq_tend
      exact isStationaryPoint_of_common_tendsto hK_closed hK_proper hD_comp.isClosed hDV hsem hinv
        hjoint hstrong hxD hyD hxy hne ht_sub he_sub (heq ▸ hq_tend)

end LimitSetDichotomy

end Dynamics
