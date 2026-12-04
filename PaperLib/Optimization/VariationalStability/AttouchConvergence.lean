/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoscoConvergence
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
public import PaperLib.Topology.Hyperspace.CompactLimits

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Set Convergence, Epigraphical Limits, and Attouch's Theorem

Painlevé–Kuratowski set convergence (`VariationalAnalysis.TendstoSet`), graphical convergence
(`VariationalAnalysis.TendstoGraph`), first-countable equivalence between $\Gamma$-convergence
(`TauCeti.TendstoGamma`) and epigraph set convergence, uniform affine minorization, Attouch's
graphical convergence theorem for convex subdifferentials in finite-dimensional real Hilbert
spaces, closed-convex and nonconvex normal-cone graphical limits, and non-vacuity/sharpness
witnesses.

## Main declarations

- `VariationalAnalysis.TendstoSet`, `VariationalAnalysis.setGraph`,
  `VariationalAnalysis.TendstoGraph`, `VariationalAnalysis.realEpigraph`.
- `VariationalAnalysis.TendstoSet.isClosed`, `VariationalAnalysis.TendstoSet.mem_of_tendsto_subseq`,
  `VariationalAnalysis.TendstoSet.exists_tendsto_eventually_mem`,
  `VariationalAnalysis.tendstoGamma_iff_tendstoSet_realEpigraph`,
  `VariationalAnalysis.TendstoSet.tendstoGamma_charIndicator`.
- `VariationalAnalysis.exists_uniform_affine_minorant_of_tendstoGamma`,
  `VariationalAnalysis.tendstoGraph_subdifferential_of_tendstoGamma`,
  `VariationalAnalysis.TendstoSet.tendstoGraph_innerLimitingNormalCone`,
  `VariationalAnalysis.isClosed_setGraph_innerLimitingNormalCone`,
  `VariationalAnalysis.tendstoGraph_const_innerLimitingNormalCone`.
- `VariationalAnalysis.exists_nontrivial_attouch_witness`,
  `VariationalAnalysis.exists_nonconvex_not_tendstoGraph_subdiff_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Set Convergence, Graphical Convergence, and Real Epigraphs -/

section SetGraphEpiDefs

/-- Painlevé–Kuratowski set convergence $C_\nu \to^s C$:
`seqSetLimsup CSeq ⊆ C ∧ C ⊆ seqSetLiminf CSeq`. -/
def TendstoSet {X : Type*} [TopologicalSpace X] (CSeq : ℕ → Set X) (C : Set X) : Prop :=
  TopologicalSpace.seqSetLimsup CSeq ⊆ C ∧ C ⊆ TopologicalSpace.seqSetLiminf CSeq

/-- Definitional unfolding of `VariationalAnalysis.TendstoSet`. -/
theorem tendstoSet_def {X : Type*} [TopologicalSpace X] (CSeq : ℕ → Set X) (C : Set X) :
    TendstoSet CSeq C =
      (TopologicalSpace.seqSetLimsup CSeq ⊆ C ∧ C ⊆ TopologicalSpace.seqSetLiminf CSeq) := rfl

/-- Logical characterization of `VariationalAnalysis.TendstoSet`. -/
@[simp, grind =] theorem tendstoSet_iff {X : Type*} [TopologicalSpace X]
    {CSeq : ℕ → Set X} {C : Set X} :
    TendstoSet CSeq C ↔
      TopologicalSpace.seqSetLimsup CSeq ⊆ C ∧ C ⊆ TopologicalSpace.seqSetLiminf CSeq := Iff.rfl

/-- Graph `{(x, y) | y ∈ T x}` of a set-valued map `T : X → Set Y`. -/
def setGraph {X Y : Type*} (T : X → Set Y) : Set (X × Y) := {p | p.2 ∈ T p.1}

/-- Definitional unfolding of `VariationalAnalysis.setGraph`. -/
theorem setGraph_def {X Y : Type*} (T : X → Set Y) :
    setGraph T = {p | p.2 ∈ T p.1} := rfl

/-- Membership characterization of `VariationalAnalysis.setGraph`. -/
@[simp, grind =] theorem mem_setGraph_iff {X Y : Type*} {T : X → Set Y} {p : X × Y} :
    p ∈ setGraph T ↔ p.2 ∈ T p.1 := Iff.rfl

/-- Graphical convergence $T_\nu \to^g T$: Painlevé–Kuratowski set convergence of graphs. -/
def TendstoGraph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (TSeq : ℕ → X → Set Y) (T : X → Set Y) : Prop :=
  TendstoSet (fun n ↦ setGraph (TSeq n)) (setGraph T)

/-- Definitional unfolding of `VariationalAnalysis.TendstoGraph`. -/
theorem tendstoGraph_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (TSeq : ℕ → X → Set Y) (T : X → Set Y) :
    TendstoGraph TSeq T = TendstoSet (fun n ↦ setGraph (TSeq n)) (setGraph T) := rfl

/-- Logical characterization of `VariationalAnalysis.TendstoGraph`. -/
@[simp, grind =] theorem tendstoGraph_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {TSeq : ℕ → X → Set Y} {T : X → Set Y} :
    TendstoGraph TSeq T ↔ TendstoSet (fun n ↦ setGraph (TSeq n)) (setGraph T) := Iff.rfl

/-- Real epigraph `{(x, r) : X × ℝ | f x ≤ r}` of `f : X → EReal`. -/
def realEpigraph {X : Type*} (f : X → EReal) : Set (X × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.realEpigraph`. -/
theorem realEpigraph_def {X : Type*} (f : X → EReal) :
    realEpigraph f = {p | f p.1 ≤ (p.2 : EReal)} := rfl

/-- Membership characterization of `VariationalAnalysis.realEpigraph`. -/
@[simp, grind =] theorem mem_realEpigraph_iff {X : Type*} {f : X → EReal} {p : X × ℝ} :
    p ∈ realEpigraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

end SetGraphEpiDefs

/-! ### Basic Properties of Set Convergence and Epigraph Equivalence -/

section SetConvProps

variable {X : Type*} [TopologicalSpace X]

/-- In `TendstoSet CSeq C`, `seqSetLimsup CSeq` equals `C`. -/
theorem TendstoSet.seqSetLimsup_eq {CSeq : ℕ → Set X} {C : Set X} (h : TendstoSet CSeq C) :
    TopologicalSpace.seqSetLimsup CSeq = C :=
  Subset.antisymm h.1 (h.2.trans (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup CSeq))

/-- In `TendstoSet CSeq C`, `seqSetLiminf CSeq` equals `C`. -/
theorem TendstoSet.seqSetLiminf_eq {CSeq : ℕ → Set X} {C : Set X} (h : TendstoSet CSeq C) :
    TopologicalSpace.seqSetLiminf CSeq = C :=
  Subset.antisymm ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup CSeq).trans h.1) h.2

/-- Any set limit `C` under `TendstoSet` is closed. -/
theorem TendstoSet.isClosed {CSeq : ℕ → Set X} {C : Set X} (h : TendstoSet CSeq C) : IsClosed C :=
  h.seqSetLimsup_eq ▸ TopologicalSpace.isClosed_seqSetLimsup CSeq

/-- A constant sequence `fun _ ↦ C` set-converges to `C` if and only if `C` is closed. -/
theorem tendstoSet_const_iff_isClosed {C : Set X} :
    TendstoSet (fun _ : ℕ ↦ C) C ↔ IsClosed C := by
  rw [tendstoSet_iff, TopologicalSpace.seqSetLimsup_const, TopologicalSpace.seqSetLiminf_const]
  exact ⟨fun ⟨h1, _⟩ ↦ closure_subset_iff_isClosed.1 h1,
    fun hc ↦ ⟨hc.closure_eq.subset, subset_closure⟩⟩

/-- Every cluster point of a subsequential selection `x k ∈ CSeq (φ k)` lies in `C`. -/
theorem TendstoSet.mem_of_tendsto_subseq [FirstCountableTopology X] {CSeq : ℕ → Set X} {C : Set X}
    (h : TendstoSet CSeq C) {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (𝓝 x)) (hmem : ∀ k, u k ∈ CSeq (φ k)) : x ∈ C :=
  h.1 (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2 ⟨φ, u, hφ, hu, hmem⟩)

/-- Every point `x ∈ C` admits a sequence converging to `x` that lies eventually in
`CSeq n`. -/
theorem TendstoSet.exists_tendsto_eventually_mem [FirstCountableTopology X]
    {CSeq : ℕ → Set X} {C : Set X} (h : TendstoSet CSeq C) {x : X} (hx : x ∈ C) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ CSeq n :=
  TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 (h.2 hx)

/-- When each `CSeq n` is nonempty, every `x ∈ C` is the limit of `u n ∈ CSeq n` for all `n`. -/
theorem TendstoSet.exists_tendsto_mem [FirstCountableTopology X] {CSeq : ℕ → Set X} {C : Set X}
    (h : TendstoSet CSeq C) (hne : ∀ n, (CSeq n).Nonempty) {x : X} (hx : x ∈ C) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ n, u n ∈ CSeq n := by
  classical
  obtain ⟨u, hu, hev⟩ := h.exists_tendsto_eventually_mem hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let v : ℕ → X := fun n ↦ if n < N then (hne n).some else u n
  refine ⟨v, hu.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩), fun n ↦ ?_⟩
  · simp [v, not_lt.2 hn]
  · dsimp only [v]; split_ifs with hlt
    · exact (hne n).some_mem
    · exact hN n (not_lt.1 hlt)

/-- Set convergence passes to products when both factors set-converge in first-countable spaces. -/
theorem TendstoSet.prod {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology X]
    [FirstCountableTopology Y] {A : ℕ → Set X} {A₀ : Set X} {B : ℕ → Set Y} {B₀ : Set Y}
    (hA : TendstoSet A A₀) (hB : TendstoSet B B₀) :
    TendstoSet (fun n ↦ A n ×ˢ B n) (A₀ ×ˢ B₀) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨φ, u, hφ, hu, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hp
    exact ⟨hA.mem_of_tendsto_subseq hφ ((continuous_fst.tendsto p).comp hu) (fun k ↦ (hmem k).1),
      hB.mem_of_tendsto_subseq hφ ((continuous_snd.tendsto p).comp hu) (fun k ↦ (hmem k).2)⟩
  · obtain ⟨u, hu, hevA⟩ := hA.exists_tendsto_eventually_mem hp.1
    obtain ⟨v, hv, hevB⟩ := hB.exists_tendsto_eventually_mem hp.2
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
      ⟨fun n ↦ (u n, v n), hu.prodMk_nhds hv, hevA.and hevB⟩

/-- On a first-countable space, `TendstoSet XSeq X₀` implies `TendstoGamma` of indicators. -/
theorem TendstoSet.tendstoGamma_charIndicator [FirstCountableTopology X]
    {XSeq : ℕ → Set X} {X₀ : Set X} (hX : TendstoSet XSeq X₀) :
    TauCeti.TendstoGamma (fun n ↦ charIndicator (XSeq n)) (charIndicator X₀) := by
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ X₀
    · rw [charIndicator_of_mem hx]
      exact (liminf_const (0 : EReal)).symm.trans_le
        (liminf_le_liminf (Eventually.of_forall fun n ↦ charIndicator_nonneg _ _))
    · rw [charIndicator_of_notMem hx]
      refine le_top.trans_eq (top_le_iff.1 ?_).symm
      by_contra! hlt
      obtain ⟨φ, hφ, hφ_lt⟩ :=
        extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt)
      have hmem : ∀ k, u (φ k) ∈ XSeq (φ k) := fun k ↦ by
        by_contra hnot
        have htop : charIndicator (XSeq (φ k)) (u (φ k)) = ⊤ := charIndicator_of_notMem hnot
        exact absurd (htop ▸ hφ_lt k) not_top_lt
      exact hx (hX.mem_of_tendsto_subseq hφ (hu.comp hφ.tendsto_atTop) hmem)
  · by_cases hx : x ∈ X₀
    · obtain ⟨u, hu, hev⟩ := hX.exists_tendsto_eventually_mem hx
      refine ⟨u, hu, ?_⟩
      rw [charIndicator_of_mem hx]
      exact (limsup_le_limsup (hev.mono fun n hn ↦ by rw [charIndicator_of_mem hn])).trans_eq
        (limsup_const 0)
    · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
      rw [charIndicator_of_notMem hx]; exact le_top

end SetConvProps

/-! ### Equivalence of `TauCeti.TendstoGamma` and Epigraph Set Convergence -/

section EpiEquiv

private lemma tendstoGamma_le_liminf_of_seqSetLimsup_realEpigraph
    {X : Type*} [TopologicalSpace X] {F : ℕ → X → EReal} {f : X → EReal}
    (hsup : TopologicalSpace.seqSetLimsup (fun n ↦ realEpigraph (F n)) ⊆ realEpigraph f)
    {x : X} {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    f x ≤ liminf (fun n ↦ F n (u n)) atTop := by
  by_contra! hlt
  rcases eq_or_ne (liminf (fun n ↦ F n (u n)) atTop) ⊥ with hbot | hbot
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < f x := by
      cases hfx : f x with
      | bot => rw [hfx] at hlt; exact False.elim (not_lt_bot hlt)
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
      | coe a => exact ⟨a - 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hlt_r : liminf (fun n ↦ F n (u n)) atTop < (r : EReal) := by
      rw [hbot]; exact EReal.bot_lt_coe r
    obtain ⟨φ, hφ, hφ_le⟩ :=
      extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_r)
    have hmem : (x, r) ∈ TopologicalSpace.seqSetLimsup (fun n ↦ realEpigraph (F n)) :=
      TopologicalSpace.mem_seqSetLimsup_iff_isOpen.2 fun U hU hxU ↦ by
        obtain ⟨W, V, hW, hV, hxW, hrV, hWV⟩ := isOpen_prod_iff.1 hU x r hxU
        have hev := (hu.comp hφ.tendsto_atTop).eventually (hW.mem_nhds hxW)
        rw [frequently_atTop]
        intro N
        obtain ⟨k, hkW, hkN⟩ := (hev.and (eventually_ge_atTop N)).exists
        exact ⟨φ k, hkN.trans (hφ.id_le k), (u (φ k), r), hWV ⟨hkW, hrV⟩, (hφ_le k).le⟩
    exact hr.not_ge (hsup hmem)
  · obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨φ, hφ, hφ_lt⟩ :=
      extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hr1)
    have hmem : (x, r) ∈ TopologicalSpace.seqSetLimsup (fun n ↦ realEpigraph (F n)) :=
      TopologicalSpace.mem_seqSetLimsup_iff_isOpen.2 fun U hU hxU ↦ by
        obtain ⟨W, V, hW, hV, hxW, hrV, hWV⟩ := isOpen_prod_iff.1 hU x r hxU
        have hev := (hu.comp hφ.tendsto_atTop).eventually (hW.mem_nhds hxW)
        rw [frequently_atTop]
        intro N
        obtain ⟨k, hkW, hkN⟩ := (hev.and (eventually_ge_atTop N)).exists
        exact ⟨φ k, hkN.trans (hφ.id_le k), (u (φ k), r), hWV ⟨hkW, hrV⟩, (hφ_lt k).le⟩
    exact hr2.not_ge (hsup hmem)

private lemma exists_recovery_of_subset_seqSetLiminf_realEpigraph
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {F : ℕ → X → EReal} {f : X → EReal}
    (hinf : realEpigraph f ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ realEpigraph (F n)))
    (x : X) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ limsup (fun n ↦ F n (u n)) atTop ≤ f x := by
  cases hfx : f x with
  | top => exact ⟨fun _ ↦ x, tendsto_const_nhds, le_top⟩
  | coe r =>
    have hx_mem : (x, r) ∈ realEpigraph f := by simp [hfx]
    obtain ⟨p, hp, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 (hinf hx_mem)
    refine ⟨fun n ↦ (p n).1, (continuous_fst.tendsto (x, r)).comp hp, ?_⟩
    have hp2 : Tendsto (fun n ↦ ((p n).2 : EReal)) atTop (𝓝 (r : EReal)) :=
      (continuous_coe_real_ereal.tendsto r).comp ((continuous_snd.tendsto (x, r)).comp hp)
    exact (limsup_le_limsup (hev.mono fun n hn ↦ hn)).trans_eq hp2.limsup_eq
  | bot =>
    obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
    have hseq : ∀ m : ℕ, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧
        ∀ᶠ n in atTop, F n (u n) ≤ ((-(m : ℝ) : ℝ) : EReal) := fun m ↦ by
      have hm : (x, -((m : ℝ) + 1)) ∈ realEpigraph f := by simp [hfx]
      obtain ⟨p, hp, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 (hinf hm)
      refine ⟨fun n ↦ (p n).1, (continuous_fst.tendsto (x, -((m : ℝ) + 1))).comp hp, ?_⟩
      have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 (-((m : ℝ) + 1))) :=
        (continuous_snd.tendsto (x, -((m : ℝ) + 1))).comp hp
      filter_upwards [hev,
        hp2.eventually (Iio_mem_nhds (show -((m : ℝ) + 1) < -(m : ℝ) by linarith))]
        with n hn1 hn2
      exact hn1.trans (EReal.coe_le_coe_iff.2 hn2.le)
    choose u_m hu_m hev_m using hseq
    have hev_both : ∀ m : ℕ, ∀ᶠ n in atTop, u_m m n ∈ V m ∧ F n (u_m m n) ≤ (-(m : ℝ) : EReal) :=
      fun m ↦ ((hu_m m).eventually (hV.mem m)).and (hev_m m)
    choose N hN using fun m ↦ eventually_atTop.1 (hev_both m)
    let M : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
    have hM_step (m : ℕ) : M m < M (m + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (M m)) (le_max_left _ _)
    have hM_mono : StrictMono M := strictMono_nat_of_lt_succ hM_step
    have hN_le_M (m : ℕ) : N m ≤ M m := by cases m <;> [exact le_rfl; exact le_max_right _ _]
    have hex (n : ℕ) : ∃ m, n < M (m + 1) := ⟨n, lt_of_le_of_lt (hM_mono.id_le n) (hM_step n)⟩
    let idx : ℕ → ℕ := fun n ↦ Nat.find (hex n)
    have hidx_le {n : ℕ} (hn : M 0 ≤ n) : M (idx n) ≤ n := by
      cases hk : idx n with
      | zero => exact hn
      | succ j =>
        exact Nat.le_of_not_lt (Nat.find_min (hex n) (by change j < idx n; rw [hk]; omega))
    have hidx_tendsto : Tendsto idx atTop atTop := tendsto_atTop_atTop.2 fun j ↦
      ⟨M j, fun n hn ↦ by
        by_contra hlt
        exact not_lt_of_ge hn (lt_of_lt_of_le (Nat.find_spec (hex n))
          (hM_mono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))))⟩
    let u : ℕ → X := fun n ↦ u_m (idx n) n
    refine ⟨u, hV.toHasBasis.tendsto_right_iff.2 fun j _ ↦ ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (M 0), hidx_tendsto.eventually_ge_atTop j] with n hn0 hj
      exact hV.antitone hj (hN (idx n) n ((hN_le_M (idx n)).trans (hidx_le hn0))).1
    · rw [le_bot_iff, eq_bot_iff]
      refine le_of_forall_gt fun b hb ↦ ?_
      cases b using EReal.rec with
      | bot => exact False.elim (not_lt_bot hb)
      | top =>
        have hev_u : ∀ᶠ n in atTop, F n (u n) ≤ (0 : EReal) := by
          filter_upwards [eventually_ge_atTop (M 0)] with n hn0
          have h1 := (hN (idx n) n ((hN_le_M (idx n)).trans (hidx_le hn0))).2
          exact h1.trans (EReal.coe_le_coe_iff.2 (by simp))
        exact (limsup_le_limsup hev_u).trans_lt
          ((limsup_const (0 : EReal)).trans_lt (EReal.coe_lt_top 0))
      | coe b₀ =>
        obtain ⟨m, hm⟩ := exists_nat_gt (-b₀)
        have hm_lt : ((-(m : ℝ) : ℝ) : EReal) < (b₀ : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
        have hev_u : ∀ᶠ n in atTop, F n (u n) ≤ ((-(m : ℝ) : ℝ) : EReal) := by
          filter_upwards [eventually_ge_atTop (M 0), hidx_tendsto.eventually_ge_atTop m]
            with n hn0 hidx_m
          have h1 := (hN (idx n) n ((hN_le_M (idx n)).trans (hidx_le hn0))).2
          exact h1.trans (EReal.coe_le_coe_iff.2 (neg_le_neg (Nat.cast_le.2 hidx_m)))
        exact (limsup_le_limsup hev_u).trans_lt ((limsup_const _).trans_lt hm_lt)

/-- On any first-countable space, `TauCeti.TendstoGamma F f` is equivalent to Painlevé–Kuratowski
set convergence of the real epigraphs `realEpigraph (F n) →^s realEpigraph f`. -/
theorem tendstoGamma_iff_tendstoSet_realEpigraph {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {F : ℕ → X → EReal} {f : X → EReal} :
    TauCeti.TendstoGamma F f ↔ TendstoSet (fun n ↦ realEpigraph (F n)) (realEpigraph f) := by
  classical
  constructor
  · intro hG
    refine ⟨fun ⟨x, α⟩ hp ↦ ?_, fun ⟨x, α⟩ hp ↦ ?_⟩
    · obtain ⟨φ, p, hφ, hp_lim, hp_mem⟩ :=
        TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hp
      have hx_lim : Tendsto (fun k ↦ (p k).1) atTop (𝓝 x) :=
        (continuous_fst.tendsto (x, α)).comp hp_lim
      have hα_lim : Tendsto (fun k ↦ ((p k).2 : EReal)) atTop (𝓝 (α : EReal)) :=
        (continuous_coe_real_ereal.tendsto α).comp ((continuous_snd.tendsto (x, α)).comp hp_lim)
      have hle := (hG.comp hφ.tendsto_atTop).le_liminf hx_lim
      have hle2 : liminf (fun k ↦ F (φ k) (p k).1) atTop ≤ (α : EReal) :=
        (liminf_le_liminf (Eventually.of_forall fun k ↦ hp_mem k)).trans_eq hα_lim.liminf_eq
      exact hle.trans hle2
    · obtain ⟨u, hu, hsup⟩ := hG.exists_tendsto_limsup_le x
      have hsup_α : limsup (fun n ↦ F n (u n)) atTop ≤ (α : EReal) := hsup.trans hp
      let αSeq : ℕ → ℝ := fun n ↦ if F n (u n) = ⊥ then α else max α (F n (u n)).toReal
      have hαSeq_ge (n : ℕ) : α ≤ αSeq n := by
        dsimp only [αSeq]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
      have hαSeq_lim : Tendsto αSeq atTop (𝓝 α) := by
        rw [tendsto_order]
        refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hαSeq_ge n), fun b hb ↦ ?_⟩
        have hlt_b : ∀ᶠ n in atTop, F n (u n) < (b : EReal) :=
          eventually_lt_of_limsup_lt (hsup_α.trans_lt (EReal.coe_lt_coe_iff.2 hb))
        refine hlt_b.mono fun n hn ↦ ?_
        dsimp only [αSeq]; split_ifs with hbot
        · exact hb
        · have hntop : F n (u n) ≠ ⊤ := fun ht ↦ not_top_lt (ht ▸ hn)
          have hreal : (F n (u n)).toReal < b := by
            rwa [← EReal.coe_toReal hntop hbot, EReal.coe_lt_coe_iff] at hn
          exact max_lt hb hreal
      have hev_epi : ∀ᶠ n in atTop, (u n, αSeq n) ∈ realEpigraph (F n) := by
        have hlt1 : ∀ᶠ n in atTop, F n (u n) < ((α + 1 : ℝ) : EReal) :=
          eventually_lt_of_limsup_lt (hsup_α.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one α)))
        refine hlt1.mono fun n hn ↦ ?_
        rw [mem_realEpigraph_iff]
        dsimp only [αSeq]; split_ifs with hbot
        · rw [hbot]; exact bot_le
        · have hntop : F n (u n) ≠ ⊤ := fun ht ↦ not_top_lt (ht ▸ hn)
          rw [← EReal.coe_toReal hntop hbot, EReal.coe_le_coe_iff]
          exact le_max_right α _
      exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
        ⟨fun n ↦ (u n, αSeq n), hu.prodMk_nhds hαSeq_lim, hev_epi⟩
  · intro hS
    exact ⟨fun _ _ hu ↦ tendstoGamma_le_liminf_of_seqSetLimsup_realEpigraph hS.1 hu,
      fun x ↦ exists_recovery_of_subset_seqSetLiminf_realEpigraph hS.2 x⟩

end EpiEquiv

/-! ### Uniform Affine Minorization and Attouch's Theorem -/

section AttouchTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma exists_affine_minorant_of_proper_convex_lsc {h : H → EReal}
    (hprop : TauCeti.IsProper h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) :
    ∃ c₀ c₁ : ℝ, ∀ y : H, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ h y := by
  obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
  have ht : (((h x₀).toReal - 1 : ℝ) : EReal) < h x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hprop.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hprop.ne_bot ht
  refine ⟨-c, ‖ℓ‖, fun y ↦ le_trans ?_ (hle y)⟩
  rw [EReal.coe_le_coe_iff]
  linarith [(abs_le.1 (ℓ.le_opNorm y)).1]

omit [FiniteDimensional ℝ H] in
private lemma liminf_eq_bot_of_forall_eventually_le {α : Type*} {f : α → EReal} {l : Filter α}
    [l.NeBot] (h : ∀ b : ℝ, ∀ᶠ x in l, f x ≤ (b : EReal)) :
    liminf f l = ⊥ := by
  rw [eq_bot_iff]
  refine le_of_forall_gt fun b hb ↦ ?_
  cases b using EReal.rec with
  | bot => exact False.elim (not_lt_bot hb)
  | top =>
    exact (liminf_le_liminf (h 0)).trans_lt
      ((liminf_const (0 : EReal)).trans_lt (EReal.coe_lt_top 0))
  | coe b₀ =>
    exact (liminf_le_liminf (h (b₀ - 1))).trans_lt
      ((liminf_const ((b₀ - 1 : ℝ) : EReal)).trans_lt (EReal.coe_lt_coe_iff.2 (sub_one_lt b₀)))

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma tendsto_sub_of_add {x y : H} {xSeq : ℕ → H} (hx : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ (x + y) - xSeq n) atTop (𝓝 y) := by
  have hsub := (tendsto_const_nhds (x := x + y)).sub hx
  simpa [add_sub_cancel_left] using hsub

/-- **Uniform affine radial minorization** under $\Gamma$-convergence in finite dimensions: if
proper convex lower semicontinuous functionals `hSeq n` $\Gamma$-converge to a proper functional
`h` on a finite-dimensional real inner product space `H`, there exist constants `c₀, c₁ : ℝ` with
`-c₀ - c₁ * ‖y‖ ≤ hSeq n y` for all `n` and `y`. -/
theorem exists_uniform_affine_minorant_of_tendstoGamma
    {hSeq : ℕ → H → EReal} {h : H → EReal}
    (hprop : ∀ n, TauCeti.IsProper (hSeq n)) (hf_prop : TauCeti.IsProper h)
    (hconv : ∀ n, Convex ℝ {p : H × ℝ | hSeq n p.1 ≤ p.2})
    (hlsc : ∀ n, LowerSemicontinuous (hSeq n))
    (hG : TauCeti.TendstoGamma hSeq h) :
    ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ hSeq n y := by
  by_contra! hno
  have hstep : ∀ k : ℕ, ∃ n u, k ≤ n ∧ hSeq n u < ((-(k : ℝ) * (1 + ‖u‖) : ℝ) : EReal) :=
    fun k ↦ by
      have hpref : ∃ a₀ a₁ : ℝ, ∀ m < k, ∀ y : H,
          ((-a₀ - a₁ * ‖y‖ : ℝ) : EReal) ≤ hSeq m y := by
        induction k with
        | zero => exact ⟨0, 0, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
        | succ k ih =>
          obtain ⟨a₀, a₁, ha⟩ := ih
          obtain ⟨b₀, b₁, hb⟩ := exists_affine_minorant_of_proper_convex_lsc
            (hprop k) (hconv k) (hlsc k)
          refine ⟨max a₀ b₀, max a₁ b₁, fun m hm y ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
          · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (ha m hlt y)
            linarith [le_max_left a₀ b₀,
              mul_le_mul_of_nonneg_right (le_max_left a₁ b₁) (norm_nonneg y)]
          · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hb y)
            linarith [le_max_right a₀ b₀,
              mul_le_mul_of_nonneg_right (le_max_right a₁ b₁) (norm_nonneg y)]
      obtain ⟨a₀, a₁, ha⟩ := hpref
      obtain ⟨n, u, hu⟩ := hno (max a₀ (k : ℝ)) (max a₁ (k : ℝ))
      refine ⟨n, u, ?_, ?_⟩
      · by_contra hlt
        have h1 := ha n (lt_of_not_ge hlt) u
        have h2 : ((-max a₀ (k : ℝ) - max a₁ (k : ℝ) * ‖u‖ : ℝ) : EReal) ≤ hSeq n u := by
          refine le_trans (EReal.coe_le_coe_iff.2 ?_) h1
          linarith [le_max_left a₀ (k : ℝ),
            mul_le_mul_of_nonneg_right (le_max_left a₁ (k : ℝ)) (norm_nonneg u)]
        exact hu.not_ge h2
      · refine hu.trans_le (EReal.coe_le_coe_iff.2 ?_)
        have h1 : (k : ℝ) ≤ max a₀ (k : ℝ) := le_max_right _ _
        have h2 : (k : ℝ) ≤ max a₁ (k : ℝ) := le_max_right _ _
        nlinarith [norm_nonneg u]
  choose nSeq uSeq hn_ge hu_lt using hstep
  obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
  have hz₀_bot : h z₀ ≠ ⊥ := hf_prop.ne_bot z₀
  obtain ⟨wSeq, hw_lim, hw_sup⟩ := hG.exists_tendsto_limsup_le z₀
  have hlt_w : ∀ᶠ n in atTop, hSeq n (wSeq n) < (((h z₀).toReal + 1 : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (hw_sup.trans_lt (by
      rw [← EReal.coe_toReal hz₀ hz₀_bot, EReal.coe_lt_coe_iff]; exact lt_add_one _))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlt_w
  let w : ℕ → H := fun k ↦ wSeq (nSeq (k + N₀))
  have hw_k_lim : Tendsto w atTop (𝓝 z₀) :=
    hw_lim.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ (hn_ge _).trans' (by omega)⟩)
  have hw_k_bd : ∀ k : ℕ, hSeq (nSeq (k + N₀)) (w k) ≤ (((h z₀).toReal + 1 : ℝ) : EReal) :=
    fun k ↦ (hN₀ _ ((hn_ge _).trans' (by omega))).le
  let nK : ℕ → ℕ := fun k ↦ nSeq (k + N₀)
  have hnk_tendsto : Tendsto nK atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ (hn_ge _).trans' (by omega)⟩
  obtain ⟨ψ, hψ, hnk_mono⟩ := strictMono_subseq_of_tendsto_atTop hnk_tendsto
  have hw_sub_lim : Tendsto (fun j ↦ w (ψ j)) atTop (𝓝 z₀) := hw_k_lim.comp hψ.tendsto_atTop
  have hG_sub := hG.comp hnk_mono.tendsto_atTop
  by_cases hbdd : ∃ R : ℝ, ∀ᶠ j in atTop, ‖uSeq (ψ j + N₀)‖ ≤ R
  · obtain ⟨R, hR⟩ := hbdd
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hR
    have hcomp : IsCompact (Metric.closedBall (0 : H) R) := isCompact_closedBall 0 R
    obtain ⟨uStar, _, σ, hσ, hu_lim⟩ := hcomp.tendsto_subseq (x := fun j ↦ uSeq (ψ (j + J) + N₀))
      fun j ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hJ _ (Nat.le_add_left J j))
    let τ : ℕ → ℕ := fun j ↦ j + J
    have hτ : StrictMono τ := fun a b hab ↦ Nat.add_lt_add_right hab J
    have hG_τ := (hG_sub.comp hτ.tendsto_atTop).comp hσ.tendsto_atTop
    have hliminf := hG_τ.le_liminf hu_lim
    have hbot_lim :
        liminf (fun j ↦ hSeq ((nK ∘ ψ) (τ (σ j))) (((fun j ↦ uSeq (ψ (j + J) + N₀)) ∘ σ) j))
          atTop = ⊥ :=
      liminf_eq_bot_of_forall_eventually_le fun b₀ ↦ by
        obtain ⟨m, hm⟩ := exists_nat_gt (-b₀)
        filter_upwards [eventually_ge_atTop m] with j hj
        have h1 := (hu_lt (ψ (σ j + J) + N₀)).le
        have heq : (nK ∘ ψ) (τ (σ j)) = nSeq (ψ (σ j + J) + N₀) := rfl
        have hueq : ((fun j ↦ uSeq (ψ (j + J) + N₀)) ∘ σ) j = uSeq (ψ (σ j + J) + N₀) := rfl
        rw [heq, hueq]
        refine h1.trans (EReal.coe_le_coe_iff.2 ?_)
        have hm1 : (m : ℝ) ≤ ((ψ (σ j + J) + N₀ : ℕ) : ℝ) := by
          exact_mod_cast (hj.trans (hσ.id_le j)).trans
            ((Nat.le_add_right (σ j) J).trans ((hψ.id_le _).trans (Nat.le_add_right _ _)))
        have hm2 : 0 ≤ ((ψ (σ j + J) + N₀ : ℕ) : ℝ) * ‖uSeq (ψ (σ j + J) + N₀)‖ := by positivity
        nlinarith [norm_nonneg (uSeq (ψ (σ j + J) + N₀))]
    rw [hbot_lim] at hliminf
    exact hf_prop.ne_bot uStar (le_bot_iff.1 hliminf)
  · push Not at hbdd
    let Rw : ℝ := ‖z₀‖ + 1
    have hRw_ev : ∀ᶠ j in atTop, ‖w (ψ j)‖ ≤ Rw := by
      filter_upwards [hw_sub_lim.eventually (Metric.ball_mem_nhds z₀ zero_lt_one)] with j hj
      calc ‖w (ψ j)‖ = ‖(w (ψ j) - z₀) + z₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖w (ψ j) - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := add_le_add (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hj).le) le_rfl
        _ = Rw := add_comm _ _
    have hfreq : ∀ m : ℕ, ∃ᶠ j in atTop,
        ‖w (ψ j)‖ ≤ Rw ∧ Rw + 1 + (m : ℝ) < ‖uSeq (ψ j + N₀)‖ := fun m ↦
      ((hbdd (Rw + 1 + (m : ℝ))).and_eventually hRw_ev).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    obtain ⟨σ, hσ, hσ_prop⟩ := extraction_forall_of_frequently hfreq
    let um : ℕ → H := fun m ↦ uSeq (ψ (σ m) + N₀)
    let wm : ℕ → H := fun m ↦ w (ψ (σ m))
    let km : ℕ → ℕ := fun m ↦ ψ (σ m) + N₀
    let nm : ℕ → ℕ := fun m ↦ nK (ψ (σ m))
    have hdiff_gt (m : ℕ) : 1 + (m : ℝ) < ‖um m - wm m‖ := by
      have h1 := (hσ_prop m).2
      have h2 := (hσ_prop m).1
      have htri : ‖um m‖ ≤ ‖um m - wm m‖ + ‖wm m‖ := by
        simpa [sub_add_cancel] using norm_add_le (um m - wm m) (wm m)
      linarith
    have hdiff_pos (m : ℕ) : 0 < ‖um m - wm m‖ := lt_trans (by positivity) (hdiff_gt m)
    let tm : ℕ → ℝ := fun m ↦ ‖um m - wm m‖⁻¹
    let vm : ℕ → H := fun m ↦ (1 - tm m) • wm m + tm m • um m
    have htm_pos (m : ℕ) : 0 < tm m := inv_pos.2 (hdiff_pos m)
    have htm_le_one (m : ℕ) : tm m ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [hdiff_gt m, Nat.cast_nonneg (α := ℝ) m])
    have hvm_norm (m : ℕ) : ‖vm m‖ ≤ Rw + 1 := by
      have hdiff : vm m - wm m = tm m • (um m - wm m) := by
        dsimp only [vm]; rw [sub_smul, one_smul, smul_sub]; abel
      have h1 : ‖vm m - wm m‖ = 1 := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (htm_pos m).le]
        exact inv_mul_cancel₀ (hdiff_pos m).ne'
      calc ‖vm m‖ = ‖(vm m - wm m) + wm m‖ := by rw [sub_add_cancel]
        _ ≤ ‖vm m - wm m‖ + ‖wm m‖ := norm_add_le _ _
        _ ≤ 1 + Rw := add_le_add h1.le (hσ_prop m).1
        _ = Rw + 1 := add_comm _ _
    have hcomp : IsCompact (Metric.closedBall (0 : H) (Rw + 1)) :=
      isCompact_closedBall 0 (Rw + 1)
    obtain ⟨vStar, _, ρ, hρ, hv_lim⟩ := hcomp.tendsto_subseq (x := vm)
      fun m ↦ Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hvm_norm m)
    have hnk_ρ : StrictMono (fun r ↦ nm (ρ r)) :=
      fun a b hab ↦ hnk_mono (hσ (hρ hab))
    have hG_ρ := hG.comp hnk_ρ.tendsto_atTop
    have hliminf := hG_ρ.le_liminf hv_lim
    have hvm_bound (m : ℕ) : hSeq (nm m) (vm m) ≤
        (((max ((h z₀).toReal + 1) 0) - (km m : ℝ) / 2 : ℝ) : EReal) := by
      have hwm_top : hSeq (nm m) (wm m) ≠ ⊤ := fun ht ↦ by
        have h1 := hw_k_bd (ψ (σ m))
        change hSeq (nm m) (wm m) ≤ _ at h1
        rw [ht] at h1
        exact not_top_lt (h1.trans_lt (EReal.coe_lt_top _))
      have hum_top : hSeq (nm m) (um m) ≠ ⊤ := fun ht ↦ by
        have h1 := hu_lt (km m)
        change hSeq (nm m) (um m) < _ at h1
        rw [ht] at h1
        exact not_top_lt h1
      have hconv_m := TauCeti.le_coe_of_convex_epigraph (hconv (nm m)) hwm_top hum_top
        (sub_nonneg.2 (htm_le_one m)) (htm_pos m).le (by ring)
      refine hconv_m.trans (EReal.coe_le_coe_iff.2 ?_)
      have hwm_r : (hSeq (nm m) (wm m)).toReal ≤ (h z₀).toReal + 1 := by
        have h1 := hw_k_bd (ψ (σ m))
        change hSeq (nm m) (wm m) ≤ _ at h1
        rwa [← EReal.coe_toReal hwm_top ((hprop (nm m)).ne_bot _), EReal.coe_le_coe_iff] at h1
      have hum_r : (hSeq (nm m) (um m)).toReal ≤ -(km m : ℝ) * (1 + ‖um m‖) := by
        have h1 := (hu_lt (km m)).le
        change hSeq (nm m) (um m) ≤ _ at h1
        rwa [← EReal.coe_toReal hum_top ((hprop (nm m)).ne_bot _), EReal.coe_le_coe_iff] at h1
      have hterm1 : (1 - tm m) * (hSeq (nm m) (wm m)).toReal ≤ max ((h z₀).toReal + 1) 0 := by
        have hm1 := mul_le_mul_of_nonneg_left (hwm_r.trans (le_max_left _ 0))
          (sub_nonneg.2 (htm_le_one m))
        have hm2 : (1 - tm m) * max ((h z₀).toReal + 1) 0 ≤ 1 * max ((h z₀).toReal + 1) 0 :=
          mul_le_mul_of_nonneg_right (by linarith [htm_pos m]) (le_max_right _ 0)
        linarith
      have hratio : (1 : ℝ) / 2 ≤ tm m * (1 + ‖um m‖) := by
        have hden : ‖um m - wm m‖ ≤ ‖um m‖ + Rw :=
          (norm_sub_le (um m) (wm m)).trans (add_le_add le_rfl (hσ_prop m).1)
        have hum_rw : Rw < ‖um m‖ := by linarith [(hσ_prop m).2, Nat.cast_nonneg (α := ℝ) m]
        have hden2 : ‖um m - wm m‖ ≤ 2 * (1 + ‖um m‖) := by linarith
        have hmul : 1 ≤ 2 * (1 + ‖um m‖) * tm m := by
          have h1 : ‖um m - wm m‖ * tm m = 1 := mul_inv_cancel₀ (hdiff_pos m).ne'
          nlinarith [htm_pos m]
        linarith
      have hterm2 : tm m * (hSeq (nm m) (um m)).toReal ≤ -(km m : ℝ) / 2 := by
        have hm1 := mul_le_mul_of_nonneg_left hum_r (htm_pos m).le
        have hm2 : tm m * (-(km m : ℝ) * (1 + ‖um m‖)) = -(km m : ℝ) * (tm m * (1 + ‖um m‖)) :=
          by ring
        have hm3 : (km m : ℝ) * (1 / 2) ≤ (km m : ℝ) * (tm m * (1 + ‖um m‖)) :=
          mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        linarith
      linarith
    have hbot_lim : liminf (fun r ↦ hSeq (nm (ρ r)) ((vm ∘ ρ) r)) atTop = ⊥ :=
      liminf_eq_bot_of_forall_eventually_le fun b₀ ↦ by
        obtain ⟨M, hM⟩ := exists_nat_gt (2 * (max ((h z₀).toReal + 1) 0 - b₀))
        filter_upwards [eventually_ge_atTop M] with r hr
        refine (hvm_bound (ρ r)).trans (EReal.coe_le_coe_iff.2 ?_)
        have hkr : (M : ℝ) ≤ (km (ρ r) : ℝ) := by
          exact_mod_cast (hr.trans (hρ.id_le r)).trans
            ((hσ.id_le (ρ r)).trans ((hψ.id_le _).trans (Nat.le_add_right _ _)))
        linarith
    rw [hbot_lim] at hliminf
    exact hf_prop.ne_bot vStar (le_bot_iff.1 hliminf)

/-- **Attouch's theorem** on finite-dimensional real Hilbert spaces: if proper lower semicontinuous
convex functionals `hSeq n` $\Gamma$-converge (equivalently, epi-converge) to proper lower
semicontinuous convex `h`, then their convex subdifferentials converge graphically
(`TendstoGraph`). -/
theorem tendstoGraph_subdifferential_of_tendstoGamma
    {hSeq : ℕ → H → EReal} {h : H → EReal}
    (hSeq_prop : ∀ n, TauCeti.IsProper (hSeq n)) (h_prop : TauCeti.IsProper h)
    (hSeq_conv : ∀ n, Convex ℝ {p : H × ℝ | hSeq n p.1 ≤ p.2})
    (h_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hSeq_lsc : ∀ n, LowerSemicontinuous (hSeq n)) (h_lsc : LowerSemicontinuous h)
    (hG : TauCeti.TendstoGamma hSeq h) :
    TendstoGraph (fun n ↦ TauCeti.subdifferential (innerₗ H) (hSeq n))
      (TauCeti.subdifferential (innerₗ H) h) := by
  refine ⟨fun ⟨x, y⟩ hp ↦ ?_, fun ⟨x, y⟩ hp ↦ ?_⟩
  · obtain ⟨φ, p, hφ, hp_lim, hp_mem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hp
    have hx_lim : Tendsto (fun k ↦ (p k).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto (x, y)).comp hp_lim
    have hy_lim : Tendsto (fun k ↦ (p k).2) atTop (𝓝 y) :=
      (continuous_snd.tendsto (x, y)).comp hp_lim
    have hG_sub := hG.comp hφ.tendsto_atTop
    have hx_bot : h x ≠ ⊥ := h_prop.ne_bot x
    have hlim_sub : ∀ z : H, h z ≠ ⊤ →
        h x + ((⟪y, z - x⟫_ℝ : ℝ) : EReal) ≤ h z := fun z hz ↦ by
      obtain ⟨w, hw_lim, hw_sup⟩ := hG.exists_tendsto_limsup_le z
      have hsub_ineq (k : ℕ) : hSeq (φ k) (p k).1 +
          ((⟪(p k).2, w (φ k) - (p k).1⟫_ℝ : ℝ) : EReal) ≤ hSeq (φ k) (w (φ k)) := by
        have hmem := TauCeti.add_le_of_mem_subdifferential (innerₗ H) (hp_mem k) (w (φ k))
        simpa only [innerₗ_apply_apply, real_inner_comm] using hmem
      have hinner_lim : Tendsto (fun k ↦ ((⟪(p k).2, w (φ k) - (p k).1⟫_ℝ : ℝ) : EReal)) atTop
          (𝓝 ((⟪y, z - x⟫_ℝ : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp
          (hy_lim.inner ((hw_lim.comp hφ.tendsto_atTop).sub hx_lim))
      have h_le_liminf : h x + ((⟪y, z - x⟫_ℝ : ℝ) : EReal) ≤
          liminf (fun k ↦ hSeq (φ k) (w (φ k))) atTop := by
        calc h x + ((⟪y, z - x⟫_ℝ : ℝ) : EReal)
            ≤ liminf (fun k ↦ hSeq (φ k) (p k).1) atTop +
              liminf (fun k ↦ ((⟪(p k).2, w (φ k) - (p k).1⟫_ℝ : ℝ) : EReal)) atTop :=
              add_le_add (hG_sub.le_liminf hx_lim) (by rw [hinner_lim.liminf_eq])
          _ ≤ liminf (fun k ↦ hSeq (φ k) (p k).1 +
              ((⟪(p k).2, w (φ k) - (p k).1⟫_ℝ : ℝ) : EReal)) atTop := EReal.le_liminf_add
          _ ≤ liminf (fun k ↦ hSeq (φ k) (w (φ k))) atTop :=
              liminf_le_liminf (Eventually.of_forall hsub_ineq)
      have hw_sub_sup : limsup (fun k ↦ hSeq (φ k) (w (φ k))) atTop ≤ h z :=
        (hφ.tendsto_atTop.limsup_comp_le_limsup (u := fun n ↦ hSeq n (w n))).trans hw_sup
      exact h_le_liminf.trans (le_trans liminf_le_limsup hw_sub_sup)
    obtain ⟨z₀, hz₀⟩ := h_prop.exists_ne_top
    have hx_top : h x ≠ ⊤ := fun hxt ↦ by
      have h1 := hlim_sub z₀ hz₀
      rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h1
      exact hz₀ (top_le_iff.1 h1)
    rw [mem_setGraph_iff, TauCeti.mem_subdifferential_iff]
    refine ⟨hx_bot, hx_top, fun z ↦ ?_⟩
    rcases eq_or_ne (h z) ⊤ with hz | hz
    · rw [hz]; exact le_top
    · simpa only [innerₗ_apply_apply, real_inner_comm] using hlim_sub z hz
  · have hM : TauCeti.TendstoMosco hSeq h := TauCeti.tendstoMosco_iff_tendstoGamma.2 hG
    obtain ⟨c₀, c₁, hminor⟩ :=
      exists_uniform_affine_minorant_of_tendstoGamma hSeq_prop h_prop hSeq_conv hSeq_lsc hG
    have hx_eq : x = TauCeti.proximalMap h 1 (x + y) := by
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent h_prop h_conv h_lsc one_pos,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential h_prop h_conv one_pos]
      simpa using hp
    let xSeq : ℕ → H := fun n ↦ TauCeti.proximalMap (hSeq n) 1 (x + y)
    let ySeq : ℕ → H := fun n ↦ (x + y) - xSeq n
    have hx_lim : Tendsto xSeq atTop (𝓝 x) := by
      simpa [← hx_eq] using
        hM.tendsto_proximalMap hSeq_prop h_prop hSeq_conv h_conv hSeq_lsc h_lsc
          ⟨c₀, c₁, hminor⟩ one_pos (x + y)
    have hy_lim : Tendsto ySeq atTop (𝓝 y) := tendsto_sub_of_add hx_lim
    have hmem : ∀ n, (xSeq n, ySeq n) ∈ setGraph (TauCeti.subdifferential (innerₗ H) (hSeq n)) :=
      fun n ↦ by
        rw [mem_setGraph_iff]
        have hp_res := TauCeti.proximalMap_mem_moreauYosidaResolvent (hSeq_prop n) (hSeq_conv n)
          (hSeq_lsc n) one_pos (x + y)
        rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (hSeq_prop n) (hSeq_conv n)
          one_pos] at hp_res
        simpa [ySeq] using hp_res
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
      ⟨fun n ↦ (xSeq n, ySeq n), hx_lim.prodMk_nhds hy_lim, Eventually.of_forall hmem⟩

/-- If nonempty closed convex sets `XSeq n` set-converge to a nonempty closed convex set `X₀` in a
finite-dimensional real Hilbert space, then `innerLimitingNormalCone (XSeq n)` converges
graphically to `innerLimitingNormalCone X₀`. -/
theorem TendstoSet.tendstoGraph_innerLimitingNormalCone
    {XSeq : ℕ → Set H} {X₀ : Set H}
    (hX_ne : ∀ n, (XSeq n).Nonempty) (hX₀_ne : X₀.Nonempty)
    (hX_cl : ∀ n, IsClosed (XSeq n)) (hX₀_cl : IsClosed X₀)
    (hX_conv : ∀ n, Convex ℝ (XSeq n)) (hX₀_conv : Convex ℝ X₀)
    (hX : TendstoSet XSeq X₀) :
    TendstoGraph (fun n ↦ innerLimitingNormalCone (XSeq n)) (innerLimitingNormalCone X₀) := by
  have hsub_eq : ∀ {S : Set H}, IsClosed S → Convex ℝ S →
      TauCeti.subdifferential (innerₗ H) (charIndicator S) = innerLimitingNormalCone S :=
    fun {S} hS_cl hS ↦ by
      ext x v
      by_cases hx : x ∈ S
      · have hnorm : IsNormallyRegularAt S x := hS.isNormallyRegularAt hx
        rw [mem_innerLimitingNormalCone_iff, hnorm.2,
          mem_subdifferential_charIndicator_iff, mem_frechetNormalCone_iff_of_convex hS hx]
        simp only [hx, true_and, innerₗ_apply_apply, innerSL_apply_apply, real_inner_comm v]
      · rw [subdifferential_charIndicator_of_notMem (innerₗ H) hx, mem_empty_iff_false, false_iff,
          mem_innerLimitingNormalCone_iff]
        intro hv
        exact hx (mem_of_isClosed_of_nonempty_limitingNormalCone hS_cl ⟨_, hv⟩)
  have hprop_char : ∀ {S : Set H}, S.Nonempty → TauCeti.IsProper (charIndicator S) :=
    fun {S} hS ↦ TauCeti.isProper_iff.2 ⟨charIndicator_ne_bot S,
      let ⟨x₀, hx₀⟩ := hS; ⟨x₀, by simp [hx₀]⟩⟩
  rw [show (fun n ↦ innerLimitingNormalCone (XSeq n)) =
      fun n ↦ TauCeti.subdifferential (innerₗ H) (charIndicator (XSeq n)) from
      funext fun n ↦ (hsub_eq (hX_cl n) (hX_conv n)).symm,
    show innerLimitingNormalCone X₀ = TauCeti.subdifferential (innerₗ H) (charIndicator X₀) from
      (hsub_eq hX₀_cl hX₀_conv).symm]
  exact tendstoGraph_subdifferential_of_tendstoGamma
    (fun n ↦ hprop_char (hX_ne n)) (hprop_char hX₀_ne)
    (fun n ↦ convex_epigraph_charIndicator_iff.2 (hX_conv n))
    (convex_epigraph_charIndicator_iff.2 hX₀_conv)
    (fun n ↦ isClosed_lowerSemicontinuous_charIndicator (hX_cl n))
    (isClosed_lowerSemicontinuous_charIndicator hX₀_cl)
    hX.tendstoGamma_charIndicator

omit [FiniteDimensional ℝ H] in
/-- For any closed (not necessarily convex) subset `X₀` of a real Hilbert space,
the graph of `innerLimitingNormalCone X₀` is closed in `H × H`. -/
theorem isClosed_setGraph_innerLimitingNormalCone [CompleteSpace H] {X₀ : Set H}
    (_hX₀ : IsClosed X₀) :
    IsClosed (setGraph (innerLimitingNormalCone X₀)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro p ⟨x, v⟩ hp hlim
  have hstep : ∀ n : ℕ, ∃ u w : H, u ∈ X₀ ∧ dist u (p n).1 < (1 : ℝ) / (n + 1) ∧
      w ∈ innerFrechetNormalCone X₀ u ∧ dist w (p n).2 < (1 : ℝ) / (n + 1) := fun n ↦ by
    obtain ⟨u, w, huX, hu, hw, hmem⟩ := mem_innerLimitingNormalCone_iff_exists_seq.1 (hp n)
    have hδ : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    obtain ⟨k, hk1, hk2⟩ := ((hu.eventually (Metric.ball_mem_nhds _ hδ)).and
      (hw.eventually (Metric.ball_mem_nhds _ hδ))).exists
    exact ⟨u k, w k, huX k, Metric.mem_ball.1 hk1, hmem k, Metric.mem_ball.1 hk2⟩
  choose u w huX hu_d hw_mem hw_d using hstep
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_triangle (u n) (p n).1 x).trans (add_le_add (hu_d n).le le_rfl)) ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_iff_dist_tendsto_zero.1 ((continuous_fst.tendsto (x, v)).comp hlim))
  have hw_lim : Tendsto w atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_triangle (w n) (p n).2 v).trans (add_le_add (hw_d n).le le_rfl)) ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_iff_dist_tendsto_zero.1 ((continuous_snd.tendsto (x, v)).comp hlim))
  exact mem_innerLimitingNormalCone_iff_exists_seq.2 ⟨u, w, huX, hu_lim, hw_lim, hw_mem⟩

omit [FiniteDimensional ℝ H] in
/-- Constant-sequence graphical convergence `N_X →^g N_X` holds for any closed (not necessarily
convex) subset `X₀` of a real Hilbert space. -/
theorem tendstoGraph_const_innerLimitingNormalCone [CompleteSpace H] {X₀ : Set H}
    (hX₀ : IsClosed X₀) :
    TendstoGraph (fun _ : ℕ ↦ innerLimitingNormalCone X₀) (innerLimitingNormalCone X₀) :=
  tendstoSet_const_iff_isClosed.2 (isClosed_setGraph_innerLimitingNormalCone hX₀)

end AttouchTheorem

/-! ### Non-Vacuity and Convexity-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Attouch's theorem on any nontrivial finite-dimensional real inner
product space `H`. -/
theorem exists_nontrivial_attouch_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [Nontrivial H] :
    ∃ (hSeq : ℕ → H → EReal) (h : H → EReal),
      (∀ n, hSeq n ≠ h) ∧
      (∀ n, TauCeti.IsProper (hSeq n)) ∧ TauCeti.IsProper h ∧
      TauCeti.TendstoGamma hSeq h ∧
      TendstoGraph (fun n ↦ TauCeti.subdifferential (innerₗ H) (hSeq n))
        (TauCeti.subdifferential (innerₗ H) h) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let h : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  let ℓ : ℕ → StrongDual ℝ H := fun n ↦ InnerProductSpace.toDual ℝ H (((n : ℝ) + 1)⁻¹ • v₀)
  let hSeq : ℕ → H → EReal := fun n y ↦ h y + (ℓ n y : EReal)
  have hh_prop : TauCeti.IsProper h := TauCeti.isProper_half_norm_sq
  have hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2} := TauCeti.convex_epigraph_half_norm_sq
  have hh_lsc : LowerSemicontinuous h := TauCeti.lowerSemicontinuous_half_norm_sq
  have hℓ_lim : Tendsto ℓ atTop (𝓝 0) := by
    have hv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • v₀) atTop (𝓝 0) := by
      simpa only [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v₀
    simpa only [Function.comp_def, ℓ, map_zero] using
      ((InnerProductSpace.toDual ℝ H).continuous.tendsto 0).comp hv
  have hM : TauCeti.TendstoMosco hSeq h := by
    have hconst : TauCeti.TendstoMosco (fun _ : ℕ ↦ h) h :=
      TauCeti.tendstoMosco_const_iff.2
        (hh_lsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hh_conv)
    simpa [hSeq] using hconst.add_strongDual hℓ_lim
  have hSeq_prop (n : ℕ) : TauCeti.IsProper (hSeq n) :=
    TauCeti.isProper_iff.2 ⟨fun y ↦ by
      dsimp only [hSeq, h]; rw [← EReal.coe_add]; exact EReal.coe_ne_bot _,
      0, by simp [hSeq, h]⟩
  have hSeq_lsc (n : ℕ) : LowerSemicontinuous (hSeq n) := by
    have heq : hSeq n = fun y ↦ ((‖y‖ ^ 2 / 2 + ℓ n y : ℝ) : EReal) := by
      ext y; simp [hSeq, h, EReal.coe_add]
    rw [heq]
    exact (continuous_coe_real_ereal.comp
      (((continuous_norm.pow 2).div_const 2).add (ℓ n).continuous)).lowerSemicontinuous
  have hSeq_conv (n : ℕ) : Convex ℝ {p : H × ℝ | hSeq n p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [hSeq, h, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, map_add, map_smul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have hq := hh_conv (x := (p₁.1, p₁.2 - ℓ n p₁.1)) (y := (p₂.1, p₂.2 - ℓ n p₂.1))
      (by simp [h, EReal.coe_le_coe_iff]; linarith)
      (by simp [h, EReal.coe_le_coe_iff]; linarith) ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h,
      EReal.coe_le_coe_iff] at hq
    linarith
  have hne (n : ℕ) : hSeq n ≠ h := fun hEq ↦ by
    have hv := congrFun hEq v₀
    simp only [hSeq, h, ← EReal.coe_add, EReal.coe_eq_coe_iff, add_eq_left] at hv
    dsimp only [ℓ] at hv
    rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hv
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ * ‖v₀‖ ^ 2 :=
      mul_pos (inv_pos.2 (by positivity)) (sq_pos_of_pos (norm_pos_iff.2 hv₀))
    linarith
  exact ⟨hSeq, h, hne, hSeq_prop, hh_prop, hM.tendstoGamma,
    tendstoGraph_subdifferential_of_tendstoGamma hSeq_prop hh_prop hSeq_conv hh_conv hSeq_lsc hh_lsc
      hM.tendstoGamma⟩

/-- Sharpness witness on `ℝ`: the nonconvex smooth functions
`g n x = ((n + 1 : ℝ)⁻¹) * Real.sin ((n + 1 : ℝ) * x)` $\Gamma$-converge to `0`, yet `(0, 1)`
lies in `setGraph (fun x ↦ innerLimitingSubdiff (g n) x)` for all `n` while
`(0, 1) ∉ setGraph (fun x ↦ innerLimitingSubdiff 0 x)`. -/
theorem exists_nonconvex_not_tendstoGraph_subdiff_witness :
    ∃ (gSeq : ℕ → ℝ → EReal) (g : ℝ → EReal),
      TauCeti.TendstoGamma gSeq g ∧
      (∀ n : ℕ, ((0 : ℝ), (1 : ℝ)) ∈ setGraph (fun x ↦ innerLimitingSubdiff (gSeq n) x)) ∧
      ((0 : ℝ), (1 : ℝ)) ∉ setGraph (fun x ↦ innerLimitingSubdiff g x) := by
  let fSeq : ℕ → ℝ → ℝ := fun n x ↦ ((n : ℝ) + 1)⁻¹ * Real.sin (((n : ℝ) + 1) * x)
  let gSeq : ℕ → ℝ → EReal := fun n x ↦ (fSeq n x : EReal)
  let g : ℝ → EReal := fun _ ↦ (0 : EReal)
  have hf_bound (n : ℕ) (x : ℝ) : |fSeq n x| ≤ ((n : ℝ) + 1)⁻¹ := by
    dsimp only [fSeq]
    rw [abs_mul, abs_of_pos (inv_pos.2 (by positivity))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hG : TauCeti.TendstoGamma gSeq g := by
    refine ⟨fun x u _ ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
    · have h0 :
          Tendsto (fun n : ℕ ↦ (((-((n : ℝ) + 1)⁻¹ : ℝ) : EReal))) atTop (𝓝 (0 : EReal)) := by
        have ht : Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        exact (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp ht
      have hle : ∀ n : ℕ, ((-(((n : ℝ) + 1)⁻¹) : ℝ) : EReal) ≤ gSeq n (u n) := fun n ↦ by
        rw [EReal.coe_le_coe_iff]
        linarith [(abs_le.1 (hf_bound n (u n))).1]
      exact (show g x = 0 from rfl) ▸ h0.liminf_eq.symm.trans_le
        (liminf_le_liminf (Eventually.of_forall hle))
    · have ht : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : EReal)) atTop (𝓝 (0 : EReal)) :=
        (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hle : ∀ n : ℕ, gSeq n x ≤ (((n : ℝ) + 1)⁻¹ : EReal) := fun n ↦
        EReal.coe_le_coe_iff.2 (abs_le.1 (hf_bound n x)).2
      exact (limsup_le_limsup (Eventually.of_forall hle)).trans_eq ht.limsup_eq
  refine ⟨gSeq, g, hG, fun n ↦ ?_, ?_⟩
  · have hderiv : HasDerivAt (fSeq n) 1 0 := by
      have hs := (Real.hasDerivAt_sin (((n : ℝ) + 1) * 0)).comp 0
        (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + 1)))
      have hm := hs.const_mul (((n : ℝ) + 1)⁻¹)
      refine hm.congr_deriv ?_
      simp [inv_mul_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0)]
    have hfd : HasFDerivAt (fSeq n) (innerSL ℝ (1 : ℝ)) 0 := by
      convert hderiv.hasFDerivAt using 1
      ext; simp [innerSL_apply_apply]
    rw [mem_setGraph_iff, mem_innerLimitingSubdiff_iff]
    exact frechetSubdiff_subset_limitingSubdiff _ _ hfd.mem_frechetSubdiff
  · rw [mem_setGraph_iff, mem_innerLimitingSubdiff_iff]
    intro h0
    have hcont : ContDiffAt ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) 0 := contDiffAt_const
    rw [show g = fun z : ℝ ↦ ((0 : ℝ) : EReal) from rfl,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt hcont, mem_singleton_iff] at h0
    have h1 := DFunLike.congr_fun h0 (1 : ℝ)
    simp [innerSL_apply_apply] at h1

end Witnesses

end VariationalAnalysis
