/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalStability.EpiTightness

import Mathlib.Analysis.Real.Sqrt

/-!
# Constrained Epiconvergence, Hypoconvergence, and Sequential Minimax Stability

This module develops constrained sequential variational convergence for extended-real functionals
restricted to subsets `X : Set E` of a topological space `E`, bridging restricted epiconvergence
and hypoconvergence to `TauCeti.TendstoGamma` via the extended-real indicator extension
`Optimization.Bilevel.indicatorExtend`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Optimization.Bilevel.indicatorExtend`: extended-real indicator extension of `φ : E → EReal` to
  `X : Set E`, equal to `φ x` on `X` and `⊤` outside `X`.
- `Optimization.Bilevel.TendstoHypoOn`: restricted sequential hypoconvergence on `X`, defined as
  `TauCeti.TendstoGamma` of the negated indicator extensions.

## Main results

- **Indicator extension API**: `Optimization.Bilevel.iInf_indicatorExtend_eq`,
  `Optimization.Bilevel.indicatorExtend_le_indicatorExtend`,
  `Optimization.Bilevel.isMinOn_indicatorExtend_univ_iff`.
- **Constrained epiconvergence bridge**:
  `Optimization.Bilevel.tendstoGamma_indicatorExtend_of_on_set`,
  `Optimization.Bilevel.tendstoGamma_indicatorExtend_of_pointwise_limsup`,
  `Optimization.Bilevel.tendstoGamma_indicatorExtend_iff`,
  `Optimization.Bilevel.limsup_iInf_le_of_tendstoGamma_indicatorExtend`,
  `Optimization.Bilevel.isMinOn_of_subseq_tendsto_of_tendstoGamma_indicatorExtend`,
  `Optimization.Bilevel.tendsto_iInf_of_subseq_tendsto_of_tendstoGamma_indicatorExtend`,
  `Optimization.Bilevel.exists_subseq_tendsto_isMinOn_of_isCompact_of_tendstoGamma_indicatorExtend`.
- **Restricted hypoconvergence and minimax convergence**:
  `Optimization.Bilevel.tendstoHypoOn_iff_on_set`, `Optimization.Bilevel.tendstoHypoOn_of_on_set`,
  `Optimization.Bilevel.TendstoHypoOn.comp`, `Optimization.Bilevel.TendstoHypoOn.limsup_apply_le`,
  `Optimization.Bilevel.limsup_iInf_le_of_tendstoHypoOn`,
  `Optimization.Bilevel.isMinOn_of_subseq_tendsto_of_tendstoHypoOn`,
  `Optimization.Bilevel.tendsto_iInf_of_subseq_tendsto_of_tendstoHypoOn`,
  `Optimization.Bilevel.isMinOn_of_subseq_tendsto_of_tendstoHypoOn_of_lsc`,
  `Optimization.Bilevel.tendsto_iInf_of_subseq_tendsto_of_tendstoHypoOn_of_lsc`.
- **Concrete witnesses on `ℝ`**:
  `Optimization.Bilevel.exists_tendstoGamma_indicatorExtend_Icc_real_witness`,
  `Optimization.Bilevel.exists_tendstoHypoOn_not_isMinOn_real_witness`,
  `Optimization.Bilevel.exists_tendstoHypoOn_reciprocal_minimizer_real_witness`.

## References

- R. T. Rockafellar and R. J.-B. Wets (1998), *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften 317, Springer-Verlag, Berlin, Chapter 7, ISBN 3-540-62772-3,
  DOI 10.1007/978-3-642-02431-3.
-/

public section

noncomputable section

open Filter Set Topology

namespace Optimization.Bilevel

section IndicatorExtend

/-- Extended-real indicator extension of `φ : E → EReal` to `X : Set E`, taking value `φ x` on
`X` and `⊤` outside `X`. -/
@[expose] def indicatorExtend {E : Type*} (φ : E → EReal) (X : Set E) (x : E) : EReal := by
  classical exact if x ∈ X then φ x else ⊤

/-- Definitional unfolding of `indicatorExtend`. -/
theorem indicatorExtend_def {E : Type*} (φ : E → EReal) (X : Set E) (x : E) :
    indicatorExtend φ X x = by classical exact if x ∈ X then φ x else ⊤ :=
  rfl

/-- Evaluation of `indicatorExtend` at a point inside `X`. -/
@[simp, grind =]
theorem indicatorExtend_of_mem {E : Type*} {φ : E → EReal} {X : Set E} {x : E}
    (hx : x ∈ X) : indicatorExtend φ X x = φ x := by
  classical simp [indicatorExtend, hx]

/-- Evaluation of `indicatorExtend` at a point outside `X`. -/
@[simp, grind =]
theorem indicatorExtend_of_notMem {E : Type*} {φ : E → EReal} {X : Set E} {x : E}
    (hx : x ∉ X) : indicatorExtend φ X x = ⊤ := by
  classical simp [indicatorExtend, hx]

/-- The unconstrained infimum of `indicatorExtend φ X` equals the constrained infimum of `φ` on
`X`. -/
theorem iInf_indicatorExtend_eq {E : Type*} (φ : E → EReal) (X : Set E) :
    (⨅ x : E, indicatorExtend φ X x) = ⨅ x ∈ X, φ x := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun x hx ↦ ?_
    simpa [hx] using iInf_le (indicatorExtend φ X) x
  · refine le_iInf fun x ↦ ?_
    by_cases hx : x ∈ X
    · simpa [hx] using iInf₂_le x hx
    · simp [hx]

/-- Monotonicity of `indicatorExtend` under shrinking the domain and pointwise domination on the
smaller domain. -/
theorem indicatorExtend_le_indicatorExtend {E : Type*} {φ φ' : E → EReal} {X X' : Set E}
    (hX : X' ⊆ X) (hφ : ∀ x ∈ X', φ x ≤ φ' x) :
    indicatorExtend φ X ≤ indicatorExtend φ' X' := by
  intro x
  by_cases hx : x ∈ X'
  · simpa [hx, hX hx] using hφ x hx
  · simp [hx]

/-- For `x ∈ X`, global minimization of `indicatorExtend φ X` is equivalent to constrained
minimization of `φ` on `X`. -/
theorem isMinOn_indicatorExtend_univ_iff {E : Type*} {φ : E → EReal} {X : Set E} {x : E}
    (hx : x ∈ X) :
    IsMinOn (indicatorExtend φ X) univ x ↔ IsMinOn φ X x := by
  refine ⟨fun h y hy ↦ ?_, fun h y _ ↦ ?_⟩
  · simpa [hx, hy] using h (mem_univ y)
  · by_cases hy : y ∈ X
    · simpa [hx, hy] using h hy
    · simp [hy]

end IndicatorExtend

section ConstrainedEpiconvergence

variable {E : Type*} [TopologicalSpace E]

/-- Constrained sequential epiconvergence on a closed set `X` implies `TauCeti.TendstoGamma` of
the indicator extensions `indicatorExtend (φ_k k) X` to `indicatorExtend φ X`. -/
theorem tendstoGamma_indicatorExtend_of_on_set
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (hliminf : ∀ x ∈ X, ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ X) →
      φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop)
    (hlimsup : ∀ x ∈ X, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∈ X) ∧
      limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x) :
    TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X) where
  le_liminf x u hu := by
    classical
    by_cases hx : x ∈ X
    · rw [indicatorExtend_of_mem hx]
      let v : ℕ → E := fun k ↦ if u k ∈ X then u k else x
      have hv_mem : ∀ k, v k ∈ X := fun k ↦ by
        dsimp only [v]
        split_ifs with hkx
        · exact hkx
        · exact hx
      have hv_lim : Tendsto v atTop (𝓝 x) := by
        rw [tendsto_nhds] at hu ⊢
        intro U hU hxU
        filter_upwards [hu U hU hxU] with k hk
        change (if u k ∈ X then u k else x) ∈ U
        split_ifs
        · exact hk
        · exact hxU
      have hle : ∀ k, φ_k k (v k) ≤ indicatorExtend (φ_k k) X (u k) := fun k ↦ by
        dsimp only [v]
        split_ifs with hkx
        · rw [indicatorExtend_of_mem hkx]
        · rw [indicatorExtend_of_notMem hkx]
          exact le_top
      exact (hliminf x hx v hv_lim hv_mem).trans (liminf_le_liminf (Eventually.of_forall hle))
    · rw [indicatorExtend_of_notMem hx]
      have hev : ∀ᶠ k in atTop, indicatorExtend (φ_k k) X (u k) = ⊤ :=
        (hu.eventually (hX.isOpen_compl.mem_nhds hx)).mono fun _ hk ↦
          indicatorExtend_of_notMem hk
      rw [liminf_congr hev, liminf_const]
  exists_tendsto_limsup_le x := by
    by_cases hx : x ∈ X
    · obtain ⟨u, hu, huX, hle⟩ := hlimsup x hx
      exact ⟨u, hu, by simpa [huX, hx] using hle⟩
    · exact ⟨fun _ ↦ x, tendsto_const_nhds, by simp [hx]⟩

/-- Corollary of `tendstoGamma_indicatorExtend_of_on_set` using constant recovery sequences on
`X`. -/
theorem tendstoGamma_indicatorExtend_of_pointwise_limsup
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (hliminf : ∀ x ∈ X, ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ X) →
      φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop)
    (hlimsup : ∀ x ∈ X, limsup (fun k ↦ φ_k k x) atTop ≤ φ x) :
    TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X) :=
  tendstoGamma_indicatorExtend_of_on_set hX hliminf
    fun x hx ↦ ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ hx, hlimsup x hx⟩

/-- Full characterization of `TauCeti.TendstoGamma` for indicator extensions on a closed set
`X`. -/
theorem tendstoGamma_indicatorExtend_iff
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X) :
    TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X) ↔
      (∀ x ∈ X, ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ X) →
        φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop) ∧
      (∀ x ∈ X, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∈ X) ∧
        limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x) := by
  refine ⟨fun h ↦ ⟨fun x hx u hu huX ↦ ?_, fun x hx ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ tendstoGamma_indicatorExtend_of_on_set hX h1 h2⟩
  · simpa [hx, huX] using h.le_liminf hu
  · rcases eq_or_ne (φ x) ⊤ with htop | hntop
    · exact ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ hx, by simp [htop]⟩
    · obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
      rw [indicatorExtend_of_mem hx] at hle
      have hlt : limsup (fun k ↦ indicatorExtend (φ_k k) X (u k)) atTop < ⊤ :=
        hle.trans_lt (lt_top_iff_ne_top.2 hntop)
      have hev : ∀ᶠ k in atTop, u k ∈ X := by
        filter_upwards [eventually_lt_of_limsup_lt hlt] with k hk
        by_contra hkn
        rw [indicatorExtend_of_notMem hkn] at hk
        exact lt_irrefl ⊤ hk
      obtain ⟨K, hK⟩ := eventually_atTop.1 hev
      let v : ℕ → E := fun k ↦ if k < K then x else u k
      refine ⟨v, hu.congr' (eventually_atTop.2 ⟨K, fun k hk ↦ by simp [v, not_lt.2 hk]⟩),
        fun k ↦ ?_, ?_⟩
      · by_cases hk : k < K
        · simp [v, hk, hx]
        · simp [v, hk, hK k (not_lt.1 hk)]
      · have hcongr : ∀ᶠ k in atTop, φ_k k (v k) = indicatorExtend (φ_k k) X (u k) :=
          eventually_atTop.2 ⟨K, fun k hk ↦ by
            have hvk : v k = u k := by simp [v, not_lt.2 hk]
            rw [hvk, indicatorExtend_of_mem (hK k hk)]⟩
        rwa [limsup_congr hcongr]

/-- Upper semicontinuity of constrained optimal values under `TauCeti.TendstoGamma` of indicator
extensions. -/
theorem limsup_iInf_le_of_tendstoGamma_indicatorExtend
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (h : TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X)) :
    limsup (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop ≤ ⨅ x ∈ X, φ x := by
  simpa only [iInf_indicatorExtend_eq] using h.limsup_iInf_le

private lemma isMinOn_and_tendsto_iInf_of_mem_of_tendstoGamma
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (h : TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xStar : E}
    (hxStar : xStar ∈ X) (hmin : ∀ l, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xStar)) :
    IsMinOn φ X xStar ∧
      Tendsto (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) := by
  have hsub := h.comp hψ
  have hmin_univ : ∀ l, IsMinOn (indicatorExtend (φ_k (ψ l)) X) univ (x_seq l) :=
    fun l ↦ (isMinOn_indicatorExtend_univ_iff (hmin l).1).2 (hmin l).2
  have hminStar : IsMinOn φ X xStar :=
    (isMinOn_indicatorExtend_univ_iff hxStar).1
      (hsub.isMinOn_of_tendsto hmin_univ tendsto_id hx)
  refine ⟨hminStar, ?_⟩
  let ε : ℕ → ℝ := fun _ ↦ 0
  have hle : ∀ᶠ l in atTop, indicatorExtend (φ_k (ψ l)) X (x_seq l) ≤
      (⨅ x, indicatorExtend (φ_k (ψ l)) X x) + (ε l : EReal) :=
    Eventually.of_forall fun l ↦ by
      simpa [ε] using le_iInf fun y ↦ hmin_univ l (mem_univ y)
  have ht := hsub.tendsto_iInf_of_tendsto_of_tendsto_zero tendsto_id hx hle
    (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [iInf_indicatorExtend_eq, Function.comp_apply, id_eq] using ht

/-- Along a reindexing `ψ k → ∞`, any limit point `xStar` of constrained minimizers of
`φ_k (ψ l)` on a closed set `X` lies in `X` and minimizes `φ` on `X`. -/
theorem isMinOn_of_subseq_tendsto_of_tendstoGamma_indicatorExtend
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (h : TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xStar : E}
    (hmin : ∀ l, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xStar)) :
    xStar ∈ X ∧ IsMinOn φ X xStar := by
  have hxStar : xStar ∈ X := hX.mem_of_tendsto hx (Eventually.of_forall fun l ↦ (hmin l).1)
  exact ⟨hxStar,
    (isMinOn_and_tendsto_iInf_of_mem_of_tendstoGamma h hψ hxStar hmin hx).1⟩

/-- Along a reindexing `ψ k → ∞` admitting a convergent sequence of constrained minimizers on
a closed set `X`, the constrained infima converge to `⨅ x ∈ X, φ x`. -/
theorem tendsto_iInf_of_subseq_tendsto_of_tendstoGamma_indicatorExtend
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (h : TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {x_seq : ℕ → E} {xStar : E}
    (hmin : ∀ l, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xStar)) :
    Tendsto (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) := by
  have hxStar : xStar ∈ X := hX.mem_of_tendsto hx (Eventually.of_forall fun l ↦ (hmin l).1)
  exact (isMinOn_and_tendsto_iInf_of_mem_of_tendstoGamma h hψ hxStar hmin hx).2

/-- On a first-countable space, if `X` is compact and every `φ_k k` attains its minimum on `X`
(which in particular forces `X` to be nonempty), then a strictly increasing subsequence `ψ`
extracts a constrained minimizer `xStar ∈ X` of `φ` and achieves constrained infimum
convergence along `ψ`. -/
theorem exists_subseq_tendsto_isMinOn_of_isCompact_of_tendstoGamma_indicatorExtend
    [FirstCountableTopology E] {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (hX_comp : IsCompact X)
    (h : TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X))
    (hmin : ∀ k, ∃ x ∈ X, IsMinOn (φ_k k) X x) :
    ∃ (ψ : ℕ → ℕ) (xStar : E), StrictMono ψ ∧ xStar ∈ X ∧ IsMinOn φ X xStar ∧
      Tendsto (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) := by
  classical
  choose x_seq hx_mem hx_min using hmin
  obtain ⟨xStar, hxStar, ψ, hψ, hx_lim⟩ := hX_comp.tendsto_subseq hx_mem
  have hsub := isMinOn_and_tendsto_iInf_of_mem_of_tendstoGamma h hψ.tendsto_atTop hxStar
    (fun l ↦ ⟨hx_mem (ψ l), hx_min (ψ l)⟩) hx_lim
  exact ⟨ψ, xStar, hψ, hxStar, hsub.1, hsub.2⟩

end ConstrainedEpiconvergence

section ConstrainedHypoconvergence

variable {E : Type*} [TopologicalSpace E]

/-- Restricted sequential hypoconvergence of `φ_k` to `φ` on `X`, defined as `TauCeti.TendstoGamma`
of the negated indicator extensions `-φ_k` to `-φ` on `X`. -/
@[expose] def TendstoHypoOn (φ_k : ℕ → E → EReal) (φ : E → EReal) (X : Set E) : Prop :=
  TauCeti.TendstoGamma (fun k ↦ indicatorExtend (fun x ↦ -φ_k k x) X)
    (indicatorExtend (fun x ↦ -φ x) X)

/-- Definitional unfolding of `TendstoHypoOn`. -/
theorem tendstoHypoOn_def (φ_k : ℕ → E → EReal) (φ : E → EReal) (X : Set E) :
    TendstoHypoOn φ_k φ X =
      TauCeti.TendstoGamma (fun k ↦ indicatorExtend (fun x ↦ -φ_k k x) X)
        (indicatorExtend (fun x ↦ -φ x) X) :=
  rfl

/-- Logical characterization of `TendstoHypoOn`. -/
@[simp, grind =]
theorem tendstoHypoOn_iff (φ_k : ℕ → E → EReal) (φ : E → EReal) (X : Set E) :
    TendstoHypoOn φ_k φ X ↔
      TauCeti.TendstoGamma (fun k ↦ indicatorExtend (fun x ↦ -φ_k k x) X)
        (indicatorExtend (fun x ↦ -φ x) X) :=
  Iff.rfl

/-- Characterization of `TendstoHypoOn` on a closed set `X` in terms of `limsup` along
sequences in `X` and recovery sequences in `X` for `liminf`. -/
theorem tendstoHypoOn_iff_on_set {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (hX : IsClosed X) :
    TendstoHypoOn φ_k φ X ↔
      (∀ x ∈ X, ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ X) →
        limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x) ∧
      (∀ x ∈ X, ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ k, u k ∈ X) ∧
        φ x ≤ liminf (fun k ↦ φ_k k (u k)) atTop) := by
  rw [tendstoHypoOn_iff, tendstoGamma_indicatorExtend_iff hX]
  simp_rw [← Pi.neg_def, EReal.liminf_neg, EReal.limsup_neg, EReal.neg_le_neg_iff]

/-- Sufficient condition for `TendstoHypoOn` on a closed set `X` using constant sequences for
the `liminf` lower bound. -/
theorem tendstoHypoOn_of_on_set {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (hX : IsClosed X)
    (hlimsup : ∀ x ∈ X, ∀ u : ℕ → E, Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ X) →
      limsup (fun k ↦ φ_k k (u k)) atTop ≤ φ x)
    (hliminf : ∀ x ∈ X, φ x ≤ liminf (fun k ↦ φ_k k x) atTop) :
    TendstoHypoOn φ_k φ X :=
  (tendstoHypoOn_iff_on_set hX).2
    ⟨hlimsup, fun x hx ↦ ⟨fun _ ↦ x, tendsto_const_nhds, fun _ ↦ hx, hliminf x hx⟩⟩

/-- Restricted hypoconvergence passes to reindexings tending to infinity. -/
theorem TendstoHypoOn.comp {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (h : TendstoHypoOn φ_k φ X) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    TendstoHypoOn (fun l ↦ φ_k (ψ l)) φ X :=
  TauCeti.TendstoGamma.comp h hψ

/-- At any `x ∈ X`, restricted hypoconvergence implies `limsup (fun k ↦ φ_k k x) atTop ≤ φ x`. -/
theorem TendstoHypoOn.limsup_apply_le {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (h : TendstoHypoOn φ_k φ X) {x : E} (hx : x ∈ X) :
    limsup (fun k ↦ φ_k k x) atTop ≤ φ x := by
  have h1 := h.le_liminf (tendsto_const_nhds (x := x))
  simp_rw [indicatorExtend_of_mem hx, ← Pi.neg_def, EReal.liminf_neg] at h1
  exact EReal.neg_le_neg_iff.1 h1

/-- Unconditional upper semicontinuity of constrained infima under `TendstoHypoOn`, without any
lower semicontinuity assumption. -/
theorem limsup_iInf_le_of_tendstoHypoOn {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E}
    (h : TendstoHypoOn φ_k φ X) :
    limsup (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop ≤ ⨅ x ∈ X, φ x :=
  le_iInf₂ fun x hx ↦
    (limsup_le_limsup (Eventually.of_forall fun k ↦ iInf₂_le x hx)).trans
      (h.limsup_apply_le hx)

/-- Under restricted hypoconvergence on a closed set `X`, a limit point `xStar` of constrained
minimizers along `ψ` is a constrained minimizer of `φ` on `X` whenever `φ xStar` is bounded
above by `liminf (fun l ↦ φ_k (ψ l) (x_seq l)) atTop`. -/
theorem isMinOn_of_subseq_tendsto_of_tendstoHypoOn
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (h : TendstoHypoOn φ_k φ X) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x_seq : ℕ → E} {xStar : E}
    (hmin : ∀ l, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xStar))
    (hliminf : φ xStar ≤ liminf (fun l ↦ φ_k (ψ l) (x_seq l)) atTop) :
    xStar ∈ X ∧ IsMinOn φ X xStar := by
  refine ⟨hX.mem_of_tendsto hx (Eventually.of_forall fun l ↦ (hmin l).1), fun y hy ↦ ?_⟩
  calc
    φ xStar ≤ liminf (fun l ↦ φ_k (ψ l) (x_seq l)) atTop := hliminf
    _ ≤ liminf (fun l ↦ φ_k (ψ l) y) atTop :=
        liminf_le_liminf (Eventually.of_forall fun l ↦ (hmin l).2 hy)
    _ ≤ limsup (fun l ↦ φ_k (ψ l) y) atTop := liminf_le_limsup
    _ ≤ limsup (fun k ↦ φ_k k y) atTop :=
        hψ.limsup_comp_le_limsup (u := fun k ↦ φ_k k y)
    _ ≤ φ y := h.limsup_apply_le hy

/-- Under the hypotheses of `isMinOn_of_subseq_tendsto_of_tendstoHypoOn`, the constrained
infima converge along `ψ` to `⨅ x ∈ X, φ x`. -/
theorem tendsto_iInf_of_subseq_tendsto_of_tendstoHypoOn
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (h : TendstoHypoOn φ_k φ X) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x_seq : ℕ → E} {xStar : E}
    (hmin : ∀ l, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xStar))
    (hliminf : φ xStar ≤ liminf (fun l ↦ φ_k (ψ l) (x_seq l)) atTop) :
    Tendsto (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) := by
  obtain ⟨hxStar, _⟩ := isMinOn_of_subseq_tendsto_of_tendstoHypoOn hX h hψ hmin hx hliminf
  refine tendsto_of_le_liminf_of_limsup_le ?_ (limsup_iInf_le_of_tendstoHypoOn (h.comp hψ))
  have hle : ∀ l, φ_k (ψ l) (x_seq l) ≤ ⨅ x ∈ X, φ_k (ψ l) x :=
    fun l ↦ le_iInf₂ fun y hy ↦ (hmin l).2 hy
  calc
    ⨅ x ∈ X, φ x ≤ φ xStar := iInf₂_le xStar hxStar
    _ ≤ liminf (fun l ↦ φ_k (ψ l) (x_seq l)) atTop := hliminf
    _ ≤ liminf (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop :=
        liminf_le_liminf (Eventually.of_forall hle)

private lemma le_liminf_of_lscWithin_of_add_le
    {φ : E → EReal} {X : Set E} {x_seq : ℕ → E} {xStar : E}
    (hlsc : LowerSemicontinuousWithinAt φ X xStar)
    (hx_mem : ∀ l, x_seq l ∈ X) (hx : Tendsto x_seq atTop (𝓝 xStar))
    {g : ℕ → EReal} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ l, φ (x_seq l) ≤ g l + (ε l : EReal)) :
    φ xStar ≤ liminf g atTop := by
  have hx_within : Tendsto x_seq atTop (𝓝[X] xStar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x_seq hx (Eventually.of_forall hx_mem)
  have hε_lim : Tendsto (fun l ↦ (ε l : EReal)) atTop (𝓝 (0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp hε
  have hε_sup : limsup (fun l ↦ (ε l : EReal)) atTop = 0 := hε_lim.limsup_eq
  calc
    φ xStar ≤ liminf φ (𝓝[X] xStar) := hlsc.le_liminf
    _ ≤ liminf (fun l ↦ φ (x_seq l)) atTop := hx_within.liminf_le_liminf_comp
    _ ≤ liminf (fun l ↦ (ε l : EReal) + g l) atTop :=
        liminf_le_liminf (Eventually.of_forall fun l ↦ by simpa [add_comm] using hle l)
    _ ≤ limsup (fun l ↦ (ε l : EReal)) atTop + liminf g atTop :=
        EReal.liminf_add_le (.inl (by rw [hε_sup]; exact EReal.zero_ne_bot))
          (.inl (by rw [hε_sup]; exact EReal.zero_ne_top))
    _ = liminf g atTop := by rw [hε_sup, zero_add]

/-- Minimax / pessimistic minimizer convergence under restricted hypoconvergence, within-set
lower semicontinuity of `φ` at `xStar`, and asymptotically vanishing error `ε l → 0`. -/
theorem isMinOn_of_subseq_tendsto_of_tendstoHypoOn_of_lsc
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (h : TendstoHypoOn φ_k φ X) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x_seq : ℕ → E} {xStar : E}
    (hmin : ∀ l, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xStar))
    (hlsc : LowerSemicontinuousWithinAt φ X xStar)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ l, φ (x_seq l) ≤ φ_k (ψ l) (x_seq l) + (ε l : EReal)) :
    xStar ∈ X ∧ IsMinOn φ X xStar :=
  isMinOn_of_subseq_tendsto_of_tendstoHypoOn hX h hψ hmin hx
    (le_liminf_of_lscWithin_of_add_le hlsc (fun l ↦ (hmin l).1) hx hε hle)

/-- Minimax / pessimistic optimal-value convergence under restricted hypoconvergence, within-set
lower semicontinuity of `φ` at `xStar`, and asymptotically vanishing error `ε l → 0`. -/
theorem tendsto_iInf_of_subseq_tendsto_of_tendstoHypoOn_of_lsc
    {φ_k : ℕ → E → EReal} {φ : E → EReal} {X : Set E} (hX : IsClosed X)
    (h : TendstoHypoOn φ_k φ X) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
    {x_seq : ℕ → E} {xStar : E}
    (hmin : ∀ l, x_seq l ∈ X ∧ IsMinOn (φ_k (ψ l)) X (x_seq l))
    (hx : Tendsto x_seq atTop (𝓝 xStar))
    (hlsc : LowerSemicontinuousWithinAt φ X xStar)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hle : ∀ l, φ (x_seq l) ≤ φ_k (ψ l) (x_seq l) + (ε l : EReal)) :
    Tendsto (fun l ↦ ⨅ x ∈ X, φ_k (ψ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) :=
  tendsto_iInf_of_subseq_tendsto_of_tendstoHypoOn hX h hψ hmin hx
    (le_liminf_of_lscWithin_of_add_le hlsc (fun l ↦ (hmin l).1) hx hε hle)

end ConstrainedHypoconvergence

section Witnesses

/-- Positive constrained epiconvergence witness on `ℝ`: `φ_k k x = (x - 1 / (k + 1)) ^ 2` on
`[0, 1]` converges in the indicator-extended Γ-sense to `φ x = x ^ 2` on `[0, 1]`, with
minimizers `1 / (k + 1) → 0` and constrained infima converging to `0`. -/
theorem exists_tendstoGamma_indicatorExtend_Icc_real_witness :
    ∃ (φ_k : ℕ → ℝ → EReal) (φ : ℝ → EReal) (X : Set ℝ) (x_seq : ℕ → ℝ),
      IsClosed X ∧
      TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X) ∧
      (∀ k, x_seq k ∈ X ∧ IsMinOn (φ_k k) X (x_seq k)) ∧
      Tendsto x_seq atTop (𝓝 0) ∧
      0 ∈ X ∧ IsMinOn φ X 0 ∧
      Tendsto (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop (𝓝 (⨅ x ∈ X, φ x)) ∧
      ⨅ x ∈ X, φ x = 0 := by
  let X : Set ℝ := Set.Icc 0 1
  let φ_k : ℕ → ℝ → EReal := fun k x ↦ (((x - 1 / ((k : ℝ) + 1)) ^ 2 : ℝ) : EReal)
  let φ : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  let x_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hconv : ∀ (x : ℝ) (u : ℕ → ℝ), Tendsto u atTop (𝓝 x) →
      Tendsto (fun k ↦ φ_k k (u k)) atTop (𝓝 (φ x)) := by
    intro x u hu
    have hsub : Tendsto (fun k ↦ (u k - 1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 ((x - 0) ^ 2)) :=
      (hu.sub tendsto_one_div_add_atTop_nhds_zero_nat).pow 2
    rw [sub_zero] at hsub
    exact (continuous_coe_real_ereal.tendsto (x ^ 2)).comp hsub
  have hGamma : TauCeti.TendstoGamma (fun k ↦ indicatorExtend (φ_k k) X) (indicatorExtend φ X) :=
    tendstoGamma_indicatorExtend_of_pointwise_limsup isClosed_Icc
      (fun x _ u hu _ ↦ (hconv x u hu).liminf_eq.ge)
      (fun x _ ↦ (hconv x (fun _ ↦ x) tendsto_const_nhds).limsup_eq.le)
  have hmin : ∀ k, x_seq k ∈ X ∧ IsMinOn (φ_k k) X (x_seq k) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨⟨by positivity, (div_le_one hk_pos).2 (by linarith)⟩, fun y _ ↦ ?_⟩
    simp only [φ_k, x_seq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      EReal.coe_zero]
    exact EReal.coe_nonneg.2 (sq_nonneg _)
  have hx : Tendsto x_seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmin0 := isMinOn_of_subseq_tendsto_of_tendstoGamma_indicatorExtend
    isClosed_Icc hGamma tendsto_id hmin hx
  have hinf := tendsto_iInf_of_subseq_tendsto_of_tendstoGamma_indicatorExtend
    isClosed_Icc hGamma tendsto_id hmin hx
  have hinf0 : ⨅ x ∈ X, φ x = 0 := by
    refine le_antisymm ?_ (le_iInf₂ fun y _ ↦ ?_)
    · have hle0 : ⨅ x ∈ X, φ x ≤ φ 0 := iInf₂_le (0 : ℝ) hmin0.1
      simpa [φ] using hle0
    · change (0 : EReal) ≤ ((y ^ 2 : ℝ) : EReal)
      exact EReal.coe_nonneg.2 (sq_nonneg y)
  exact ⟨φ_k, φ, X, x_seq, isClosed_Icc, hGamma, hmin, hx, hmin0.1, hmin0.2, hinf, hinf0⟩

private lemma not_isMinOn_jump_sq_zero :
    ¬ IsMinOn (fun x : ℝ ↦ if x ≤ 0 then (1 : EReal) else ((x ^ 2 : ℝ) : EReal))
      (Set.Icc (-1 : ℝ) 1) 0 := by
  rw [isMinOn_iff]
  intro hmin
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hle := hmin (1 / 2) h12
  simp only [le_refl, ↓reduceIte, show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num] at hle
  rw [← EReal.coe_one, EReal.coe_le_coe_iff] at hle
  norm_num at hle

private lemma iInf_jump_sq_eq_zero :
    (⨅ x ∈ Set.Icc (-1 : ℝ) 1,
      if x ≤ 0 then (1 : EReal) else ((x ^ 2 : ℝ) : EReal)) = 0 := by
  refine le_antisymm ?_ (le_iInf₂ fun x _ ↦ ?_)
  · refine le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨t, ht0, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    rw [EReal.coe_pos] at ht0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmem : 1 / ((n : ℝ) + 1) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity],
        (div_le_one hn_pos).2 (by linarith)⟩
    have hnot : ¬ (1 / ((n : ℝ) + 1) ≤ 0) := not_le.2 (by positivity)
    have hsq_lt : (1 / ((n : ℝ) + 1)) ^ 2 < t := by
      have hle1 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
        nlinarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity,
          show 1 / ((n : ℝ) + 1) ≤ 1 from (div_le_one hn_pos).2 (by linarith)]
      exact hle1.trans_lt hn
    refine (iInf₂_le (1 / ((n : ℝ) + 1)) hmem).trans_lt ?_
    simp only [hnot, ↓reduceIte]
    exact (EReal.coe_lt_coe_iff.2 hsq_lt).trans htc
  · by_cases hx : x ≤ 0
    · simp [hx]
    · simp only [hx, ↓reduceIte, EReal.coe_nonneg]
      exact sq_nonneg x

private lemma eventually_pos_and_one_lt_add_one_mul {x : ℝ} (hx : 0 < x) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ k in atTop, 0 < u k ∧ 1 < ((k : ℝ) + 1) * u k := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hu.eventually (Ioi_mem_nhds (half_lt_self hx)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / x)
  refine eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have huk_gt : x / 2 < u k := hN₁ k ((le_max_left N₁ N₂).trans hk)
  have huk_pos : 0 < u k := (half_pos hx).trans huk_gt
  have hk_gt : 2 / x < (k : ℝ) :=
    hN₂.trans_le (Nat.cast_le.2 ((le_max_right N₁ N₂).trans hk))
  have hkx : 2 < (k : ℝ) * x := (div_lt_iff₀ hx).1 hk_gt
  have h1 : 1 < (k : ℝ) * (x / 2) := by linarith
  have h2 : (k : ℝ) * (x / 2) ≤ ((k : ℝ) + 1) * (x / 2) := by nlinarith [half_pos hx]
  have h3 : ((k : ℝ) + 1) * (x / 2) < ((k : ℝ) + 1) * u k := by nlinarith
  exact ⟨huk_pos, by linarith⟩

private lemma tendstoHypoOn_jump_sq_of_tail
    {φ_k : ℕ → ℝ → EReal}
    (h_le_one : ∀ k, ∀ x ∈ Set.Icc (-1 : ℝ) 1, φ_k k x ≤ 1)
    (h_eq_zero : ∀ k, ∀ x ≤ 0, φ_k k x = 1)
    (h_tail : ∀ x > 0, ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 x) →
      Tendsto (fun k ↦ φ_k k (u k)) atTop (𝓝 ((x ^ 2 : ℝ) : EReal))) :
    TendstoHypoOn φ_k (fun x : ℝ ↦ if x ≤ 0 then (1 : EReal) else ((x ^ 2 : ℝ) : EReal))
      (Set.Icc (-1 : ℝ) 1) := by
  refine tendstoHypoOn_of_on_set isClosed_Icc (fun x _ u hu huX ↦ ?_) (fun x _ ↦ ?_)
  · by_cases hx0 : x ≤ 0
    · simp only [hx0, ↓reduceIte]
      exact (limsup_le_limsup (Eventually.of_forall fun k ↦ h_le_one k (u k) (huX k))).trans_eq
        (limsup_const 1)
    · simp only [hx0, ↓reduceIte]
      exact (h_tail x (not_le.1 hx0) u hu).limsup_eq.le
  · by_cases hx0 : x ≤ 0
    · have h1 : (fun k ↦ φ_k k x) = fun _ ↦ 1 := funext fun k ↦ h_eq_zero k x hx0
      simp only [hx0, ↓reduceIte]
      rw [h1, liminf_const]
    · simp only [hx0, ↓reduceIte]
      exact (h_tail x (not_le.1 hx0) (fun _ ↦ x) tendsto_const_nhds).liminf_eq.ge

/-- Sharpness witness for `TendstoHypoOn` without lower semicontinuity on `ℝ`:
`φ_k k x = if x ≤ 0 then 1 else max (1 - (k + 1) * x) (x ^ 2)` on `[-1, 1]` hypoconverges
to `φ x = if x ≤ 0 then 1 else x ^ 2` with `limsup inf ≤ inf` (`0 ≤ 0`) and constrained
minimizers `x_k = (-(k + 1) + sqrt ((k + 1)^2 + 4)) / 2 → 0`, yet `0` does not minimize `φ` on
`[-1, 1]`. -/
theorem exists_tendstoHypoOn_not_isMinOn_real_witness :
    ∃ (φ_k : ℕ → ℝ → EReal) (φ : ℝ → EReal) (X : Set ℝ) (x_seq : ℕ → ℝ),
      IsClosed X ∧ TendstoHypoOn φ_k φ X ∧
      limsup (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop ≤ ⨅ x ∈ X, φ x ∧
      Tendsto (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop (𝓝 0) ∧ ⨅ x ∈ X, φ x = 0 ∧
      (∀ k, x_seq k ∈ X ∧ IsMinOn (φ_k k) X (x_seq k)) ∧
      Tendsto x_seq atTop (𝓝 0) ∧ ¬ IsMinOn φ X 0 := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let φ_k : ℕ → ℝ → EReal := fun k x ↦
    if x ≤ 0 then 1 else ((max (1 - ((k : ℝ) + 1) * x) (x ^ 2) : ℝ) : EReal)
  let φ : ℝ → EReal := fun x ↦ if x ≤ 0 then 1 else ((x ^ 2 : ℝ) : EReal)
  let x_seq : ℕ → ℝ := fun k ↦ (-((k : ℝ) + 1) + Real.sqrt (((k : ℝ) + 1) ^ 2 + 4)) / 2
  -- Step 1: establish restricted hypoconvergence `TendstoHypoOn φ_k φ X`.
  have hHypo : TendstoHypoOn φ_k φ X := by
    refine tendstoHypoOn_jump_sq_of_tail (fun k x hx ↦ ?_) (fun k x hx ↦ ?_)
      (fun x hx u hu ↦ ?_)
    · by_cases hx0 : x ≤ 0
      · simp [φ_k, hx0]
      · simp only [φ_k, hx0, ↓reduceIte, ← EReal.coe_one, EReal.coe_le_coe_iff, max_le_iff]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        have hx_pos : 0 < x := not_le.1 hx0
        exact ⟨by nlinarith, by nlinarith [hx.1, hx.2]⟩
    · simp [φ_k, hx]
    · have hev : ∀ᶠ k in atTop, φ_k k (u k) = (((u k) ^ 2 : ℝ) : EReal) := by
        filter_upwards [eventually_pos_and_one_lt_add_one_mul hx hu] with k ⟨huk_pos, hmul⟩
        simp only [φ_k, not_le.2 huk_pos, ↓reduceIte, EReal.coe_eq_coe_iff, max_eq_right_iff]
        linarith [sq_nonneg (u k)]
      exact ((continuous_coe_real_ereal.tendsto (x ^ 2)).comp (hu.pow 2)).congr'
        (EventuallyEq.symm hev)
  -- Step 2: characterize the exact crossing minimizer `x_seq k ∈ (0, 1 / (k + 1)]`.
  have hx_props : ∀ k, 0 < x_seq k ∧ x_seq k ≤ 1 / ((k : ℝ) + 1) ∧
      1 - ((k : ℝ) + 1) * x_seq k = (x_seq k) ^ 2 := by
    intro k
    set b : ℝ := (k : ℝ) + 1
    have hb_ge : 1 ≤ b := by simp [b]
    have hsq_lt : b ^ 2 < b ^ 2 + 4 := by linarith
    have hb_lt_sqrt : b < Real.sqrt (b ^ 2 + 4) :=
      calc
        b = Real.sqrt (b ^ 2) := (Real.sqrt_sq (by positivity : 0 ≤ b)).symm
        _ < Real.sqrt (b ^ 2 + 4) := Real.sqrt_lt_sqrt (sq_nonneg b) hsq_lt
    have hr_pos : 0 < x_seq k := by simp only [x_seq]; linarith
    have hsqrt_sq : Real.sqrt (b ^ 2 + 4) ^ 2 = b ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hprod : x_seq k * (b + Real.sqrt (b ^ 2 + 4)) = 2 := by
      simp only [x_seq]
      calc
        ((-b + Real.sqrt (b ^ 2 + 4)) / 2) * (b + Real.sqrt (b ^ 2 + 4))
            = (Real.sqrt (b ^ 2 + 4) ^ 2 - b ^ 2) / 2 := by ring
        _ = ((b ^ 2 + 4) - b ^ 2) / 2 := by rw [hsqrt_sq]
        _ = 2 := by ring
    have hsum_ge : 2 * b ≤ b + Real.sqrt (b ^ 2 + 4) := by linarith
    have hr_le : x_seq k ≤ 1 / b := by
      rw [le_div_iff₀ (by positivity : 0 < b)]
      nlinarith
    have heq : 1 - b * x_seq k = (x_seq k) ^ 2 := by
      simp only [x_seq]
      calc
        1 - b * ((-b + Real.sqrt (b ^ 2 + 4)) / 2)
            = (b ^ 2 - 2 * b * Real.sqrt (b ^ 2 + 4) + (b ^ 2 + 4)) / 4 := by ring
        _ = (b ^ 2 - 2 * b * Real.sqrt (b ^ 2 + 4) + Real.sqrt (b ^ 2 + 4) ^ 2) / 4 := by
            rw [hsqrt_sq]
        _ = ((-b + Real.sqrt (b ^ 2 + 4)) / 2) ^ 2 := by ring
    exact ⟨hr_pos, hr_le, heq⟩
  have hval : ∀ k, φ_k k (x_seq k) = (((x_seq k) ^ 2 : ℝ) : EReal) := fun k ↦ by
    obtain ⟨hr_pos, _, heq⟩ := hx_props k
    simp only [φ_k, not_le.2 hr_pos, ↓reduceIte, heq, max_self]
  have hmin : ∀ k, x_seq k ∈ X ∧ IsMinOn (φ_k k) X (x_seq k) := by
    intro k
    obtain ⟨hr_pos, hr_le, _⟩ := hx_props k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hr_le_one : x_seq k ≤ 1 := hr_le.trans ((div_le_one hk_pos).2 (by linarith))
    refine ⟨⟨by linarith, hr_le_one⟩, ?_⟩
    rw [isMinOn_iff]
    intro y _
    rw [hval k]
    by_cases hy0 : y ≤ 0
    · simp only [φ_k, hy0, ↓reduceIte, ← EReal.coe_one, EReal.coe_le_coe_iff]
      nlinarith
    · simp only [φ_k, hy0, ↓reduceIte, EReal.coe_le_coe_iff, le_max_iff]
      rcases le_total y (x_seq k) with hyr | hry
      · left; nlinarith
      · right; nlinarith
  -- Step 3: conclude minimizer convergence to `0`, infimum convergence to `0`, and non-minimality.
  have hx_lim : Tendsto x_seq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (hx_props k).1.le) (fun k ↦ (hx_props k).2.1)
  have hinf_seq : Tendsto (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop (𝓝 0) := by
    have h_eq : (fun k ↦ ⨅ x ∈ X, φ_k k x) = fun k ↦ (((x_seq k) ^ 2 : ℝ) : EReal) := by
      ext k
      rw [← hval k]
      exact le_antisymm (iInf₂_le (x_seq k) (hmin k).1) (le_iInf₂ fun y hy ↦ (hmin k).2 hy)
    rw [h_eq]
    have hsq : Tendsto (fun k ↦ (x_seq k) ^ 2) atTop (𝓝 (0 ^ 2)) := hx_lim.pow 2
    rw [zero_pow two_ne_zero] at hsq
    exact (continuous_coe_real_ereal.tendsto 0).comp hsq
  exact ⟨φ_k, φ, X, x_seq, isClosed_Icc, hHypo, limsup_iInf_le_of_tendstoHypoOn hHypo,
    hinf_seq, iInf_jump_sq_eq_zero, hmin, hx_lim, not_isMinOn_jump_sq_zero⟩

/-- Companion sharpness witness on `ℝ` where `x_seq k = 1 / (k + 1) → 0` is the exact
constrained minimizer of
`φ_k k x = if x ≤ 0 then 1 else max (1 - (k + 1) * x) ((x - 1 / (k + 1)) ^ 2)` on `[-1, 1]`,
hypoconverging to `φ x = if x ≤ 0 then 1 else x ^ 2` with `limsup inf ≤ inf` (`0 ≤ 0`), yet `0`
does not minimize `φ` on `[-1, 1]`. -/
theorem exists_tendstoHypoOn_reciprocal_minimizer_real_witness :
    ∃ (φ_k : ℕ → ℝ → EReal) (φ : ℝ → EReal) (X : Set ℝ) (x_seq : ℕ → ℝ),
      IsClosed X ∧ TendstoHypoOn φ_k φ X ∧
      limsup (fun k ↦ ⨅ x ∈ X, φ_k k x) atTop ≤ ⨅ x ∈ X, φ x ∧
      (∀ k, x_seq k ∈ X ∧ IsMinOn (φ_k k) X (x_seq k)) ∧
      Tendsto x_seq atTop (𝓝 0) ∧ ¬ IsMinOn φ X 0 := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let φ_k : ℕ → ℝ → EReal := fun k x ↦
    if x ≤ 0 then 1
    else ((max (1 - ((k : ℝ) + 1) * x) ((x - 1 / ((k : ℝ) + 1)) ^ 2) : ℝ) : EReal)
  let φ : ℝ → EReal := fun x ↦ if x ≤ 0 then 1 else ((x ^ 2 : ℝ) : EReal)
  let x_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  -- Step 1: establish restricted hypoconvergence `TendstoHypoOn φ_k φ X`.
  have hHypo : TendstoHypoOn φ_k φ X := by
    refine tendstoHypoOn_jump_sq_of_tail (fun k x hx ↦ ?_) (fun k x hx ↦ ?_)
      (fun x hx u hu ↦ ?_)
    · by_cases hx0 : x ≤ 0
      · simp [φ_k, hx0]
      · simp only [φ_k, hx0, ↓reduceIte, ← EReal.coe_one, EReal.coe_le_coe_iff, max_le_iff]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hx_pos : 0 < x := not_le.1 hx0
        have h1 : 1 - ((k : ℝ) + 1) * x ≤ 1 := by nlinarith
        have hr_nn : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
        have hr1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one hk_pos).2 (by linarith)
        have hdiff1 : x - 1 / ((k : ℝ) + 1) ≤ 1 := by linarith [hx.2]
        have hdiff2 : -1 ≤ x - 1 / ((k : ℝ) + 1) := by linarith
        exact ⟨h1, by nlinarith⟩
    · simp [φ_k, hx]
    · have hev : ∀ᶠ k in atTop, φ_k k (u k) = (((u k - 1 / ((k : ℝ) + 1)) ^ 2 : ℝ) : EReal) := by
        filter_upwards [eventually_pos_and_one_lt_add_one_mul hx hu] with k ⟨huk_pos, hmul⟩
        simp only [φ_k, not_le.2 huk_pos, ↓reduceIte, EReal.coe_eq_coe_iff, max_eq_right_iff]
        linarith [sq_nonneg (u k - 1 / ((k : ℝ) + 1))]
      have hsub := (hu.sub tendsto_one_div_add_atTop_nhds_zero_nat).pow 2
      rw [sub_zero] at hsub
      exact ((continuous_coe_real_ereal.tendsto (x ^ 2)).comp hsub).congr'
        (EventuallyEq.symm hev)
  -- Step 2: verify that `x_seq k = 1 / (k + 1)` attains the constrained minimum `0`.
  have hmin : ∀ k, x_seq k ∈ X ∧ IsMinOn (φ_k k) X (x_seq k) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx_pos : 0 < x_seq k := by simp [x_seq, hk_pos]
    have hx_le : x_seq k ≤ 1 := (div_le_one hk_pos).2 (by linarith)
    have hmul : ((k : ℝ) + 1) * x_seq k = 1 :=
      mul_one_div_cancel hk_pos.ne'
    have hval : φ_k k (x_seq k) = 0 := by
      simp only [φ_k, not_le.2 hx_pos, ↓reduceIte, hmul, sub_self]
      simp [x_seq]
    refine ⟨⟨by linarith, hx_le⟩, ?_⟩
    rw [isMinOn_iff]
    intro y _
    rw [hval]
    by_cases hy0 : y ≤ 0
    · simp [φ_k, hy0]
    · simp only [φ_k, hy0, ↓reduceIte, EReal.coe_nonneg, le_max_iff]
      right
      exact sq_nonneg _
  exact ⟨φ_k, φ, X, x_seq, isClosed_Icc, hHypo, limsup_iInf_le_of_tendstoHypoOn hHypo,
    hmin, tendsto_one_div_add_atTop_nhds_zero_nat, not_isMinOn_jump_sq_zero⟩

end Witnesses

end Optimization.Bilevel
