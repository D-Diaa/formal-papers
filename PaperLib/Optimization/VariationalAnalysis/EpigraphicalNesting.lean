/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Epigraphical Nesting, Sequential Painlevé–Kuratowski Set Limits, and Epi-Convergence

Develops sequential Painlevé–Kuratowski inner and outer set limits, extended-real epi-convergence,
and epigraphical nesting on general topological spaces, together with finite-cardinality
compactness extraction in finite-dimensional normed spaces and approximate-minimizer stability:

- **Sequential Painlevé–Kuratowski set limits**: `seqInnerLimit`, `seqOuterLimit`, monotonicity,
  closed-constant fixed points, subsequence inclusions, and finite-cardinality bounded extraction
  (`exists_strictMono_seqOuterLimit_finset_of_card_le`, `tendsto_finset_inf'_of_seqOuterLimit`).
- **Epi-convergence and epigraphical nesting**: `EpiConverges`, `IsEpigraphicallyNested`,
  sequential `liminf` / recovery `limsup` characterizations (`seqOuterLimit_epigraph_subset_iff`,
  `isEpigraphicallyNested_iff_exists_recovery`), equivalence with `TauCeti.TendstoGamma`
  (`epiConverges_iff_tendstoGamma`), constrained indicator specializations
  (`seqOuterLimit_epigraph_add_erealIndicator_subset_iff`,
  `isEpigraphicallyNested_add_erealIndicator_iff`), and continuous real perturbations
  (`IsEpigraphicallyNested.add_tendsto_real`, `IsEpigraphicallyNested.add_continuous_real`).
- **Approximate minimizers and variational stability**: `IsEpsMinimizer`, indicator
  characterization (`isEpsMinimizer_add_erealIndicator_iff`), optimality of limit points under
  epigraphical nesting (`isMin_of_isEpigraphicallyNested_of_le_liminf`,
  `isMin_of_isEpigraphicallyNested`, `isMinOn_of_isEpigraphicallyNested_add_erealIndicator`), and
  optimality under epi-convergence (`isMin_of_epiConverges`).
- **Non-vacuity and separation witnesses**: continuous real functions separating epigraphical
  nesting (and pointwise convergence) from epi-convergence
  (`exists_isEpigraphicallyNested_not_epiConverges`) and a non-constant continuous
  epi-convergence witness (`exists_continuous_epiConverges`).

## Source correspondence

- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, vol. 317, Springer, 2009, §§4.B, 7.A–7.B (Proposition 7.2, Theorem 7.31).
- J. O. Royset and R. J.-B. Wets, *An Optimization Primer*, Springer, 2022, §6.C
  (Proposition 6.14).
- J. L. Higle and S. Sen, *On the convergence of algorithms with implications for stochastic
  and nondifferentiable optimization*, Mathematics of Operations Research 17(1) (1992), 112–131.
-/

public section

open Filter Set
open scoped Topology

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma exists_fin_image_eq_of_card_le {α : Type*} [DecidableEq α] {S : Finset α} {m : ℕ}
    (hne : S.Nonempty) (hcard : S.card ≤ m) :
    ∃ f : Fin m → α, Finset.univ.image f = S := by
  let f : Fin m → α := fun j ↦
    if hj : j.1 < S.card then (S.equivFin.symm ⟨j.1, hj⟩).1 else hne.choose
  refine ⟨f, Finset.ext fun a ↦ ⟨?_, ?_⟩⟩
  · intro ha
    rcases Finset.mem_image.1 ha with ⟨j, -, rfl⟩
    dsimp only [f]
    split_ifs with hj
    · exact (S.equivFin.symm ⟨j.1, hj⟩).2
    · exact hne.choose_spec
  · intro ha
    let i := S.equivFin ⟨a, ha⟩
    refine Finset.mem_image.2 ⟨⟨i.1, lt_of_lt_of_le i.2 hcard⟩, Finset.mem_univ _, ?_⟩
    have hi : i.1 < S.card := i.2
    simp [f, hi, i]

private lemma extend_along_strictMono_tendsto {X : Type*} [TopologicalSpace X] {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {y : ℕ → X} {x : X} (hy : Tendsto y atTop (nhds x)) :
    ∃ u : ℕ → X, (∀ i, u (φ i) = y i) ∧ (∀ k, u k = x ∨ ∃ i, u k = y i) ∧
      Tendsto u atTop (nhds x) := by
  classical
  let u : ℕ → X := fun k ↦ if h : ∃ i, φ i = k then y h.choose else x
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    have hex : ∃ j, φ j = φ i := ⟨i, rfl⟩
    have hchoose : hex.choose = i := hφ.injective hex.choose_spec
    simp [u, hex, hchoose]
  · intro k
    by_cases h : ∃ i, φ i = k
    · exact Or.inr ⟨h.choose, by simp [u, h]⟩
    · exact Or.inl (by simp [u, h])
  · rw [tendsto_nhds]
    intro U hUopen hxU
    have hyU : ∀ᶠ i in atTop, y i ∈ U := hy (hUopen.mem_nhds hxU)
    rcases eventually_atTop.1 hyU with ⟨I, hI⟩
    refine eventually_atTop.2 ⟨φ I, fun k hk ↦ ?_⟩
    dsimp only [u]
    split_ifs with h
    · exact hI h.choose (hφ.le_iff_le.1 (h.choose_spec.symm ▸ hk))
    · exact hxU

private lemma ereal_le_of_forall_lt_coe {a b : EReal}
    (h : ∀ α : ℝ, b < (α : EReal) → a ≤ (α : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | top => exact le_top
  | coe r =>
    induction a using EReal.rec with
    | bot => exact bot_le
    | top =>
      have hcontra := h (r + 1) (EReal.coe_lt_coe_iff.2 (by linarith))
      exact absurd (top_le_iff.1 hcontra) (EReal.coe_ne_top _)
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra! hlt
      have hmid : (r : EReal) < (((s + r) / 2 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (by linarith)
      have hle := EReal.coe_le_coe_iff.1 (h ((s + r) / 2) hmid)
      linarith
  | bot =>
    induction a using EReal.rec with
    | bot => exact le_rfl
    | coe s =>
      have hle := EReal.coe_le_coe_iff.1 (h (s - 1) (EReal.bot_lt_coe _))
      linarith
    | top =>
      have hcontra := h 0 (EReal.bot_lt_coe 0)
      exact absurd (top_le_iff.1 hcontra) (EReal.coe_ne_top 0)

private lemma ereal_add_coe_le_coe_iff {a : EReal} {r α : ℝ} :
    a + (r : EReal) ≤ (α : EReal) ↔ a ≤ ((α - r : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | top =>
    exact iff_of_false
      (not_le_of_gt (by rw [EReal.top_add_coe]; exact EReal.coe_lt_top α))
      (not_le_of_gt (EReal.coe_lt_top _))
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Sequential Painlevé–Kuratowski Set Limits -/

section SetLimits

variable {X : Type*} [TopologicalSpace X]

/-- Sequential Painlevé–Kuratowski inner limit of a sequence of subsets `D : ℕ → Set X`,
consisting of all limits `x` of sequences `y : ℕ → X` with `y k ∈ D k` eventually. -/
def seqInnerLimit (D : ℕ → Set X) : Set X :=
  {x : X | ∃ y : ℕ → X, (∀ᶠ k in atTop, y k ∈ D k) ∧ Tendsto y atTop (nhds x)}

theorem seqInnerLimit_def (D : ℕ → Set X) :
    seqInnerLimit D =
      {x : X | ∃ y : ℕ → X, (∀ᶠ k in atTop, y k ∈ D k) ∧ Tendsto y atTop (nhds x)} := by
  rfl

@[simp, grind =]
theorem mem_seqInnerLimit_iff {D : ℕ → Set X} {x : X} :
    x ∈ seqInnerLimit D ↔
      ∃ y : ℕ → X, (∀ᶠ k in atTop, y k ∈ D k) ∧ Tendsto y atTop (nhds x) := by
  rfl

/-- When every set `D k` is nonempty, membership in `seqInnerLimit D` is characterized by
sequences satisfying `y k ∈ D k` for all `k : ℕ`. -/
theorem mem_seqInnerLimit_iff_forall {D : ℕ → Set X} (hD : ∀ k, (D k).Nonempty) {x : X} :
    x ∈ seqInnerLimit D ↔
      ∃ y : ℕ → X, (∀ k, y k ∈ D k) ∧ Tendsto y atTop (nhds x) := by
  classical
  constructor
  · rintro ⟨y, hy, hlim⟩
    let y' : ℕ → X := fun k ↦ if y k ∈ D k then y k else (hD k).some
    refine ⟨y', fun k ↦ ?_, hlim.congr' ?_⟩
    · dsimp only [y']
      split_ifs with hk
      · exact hk
      · exact (hD k).some_mem
    · filter_upwards [hy] with k hk
      simp [y', hk]
  · rintro ⟨y, hy, hlim⟩
    exact ⟨y, Eventually.of_forall hy, hlim⟩

/-- Sequential Painlevé–Kuratowski outer limit of a sequence of subsets `D : ℕ → Set X`,
consisting of all limits `x` of subsequential selections `y i ∈ D (φ i)` along strictly
monotone index maps `φ : ℕ → ℕ`. -/
def seqOuterLimit (D : ℕ → Set X) : Set X :=
  {x : X | ∃ (φ : ℕ → ℕ) (y : ℕ → X),
    StrictMono φ ∧ (∀ i, y i ∈ D (φ i)) ∧ Tendsto y atTop (nhds x)}

theorem seqOuterLimit_def (D : ℕ → Set X) :
    seqOuterLimit D =
      {x : X | ∃ (φ : ℕ → ℕ) (y : ℕ → X),
        StrictMono φ ∧ (∀ i, y i ∈ D (φ i)) ∧ Tendsto y atTop (nhds x)} := by
  rfl

@[simp, grind =]
theorem mem_seqOuterLimit_iff {D : ℕ → Set X} {x : X} :
    x ∈ seqOuterLimit D ↔
      ∃ (φ : ℕ → ℕ) (y : ℕ → X),
        StrictMono φ ∧ (∀ i, y i ∈ D (φ i)) ∧ Tendsto y atTop (nhds x) := by
  rfl

/-- Every sequential inner limit point is a sequential outer limit point. -/
theorem seqInnerLimit_subset_seqOuterLimit (D : ℕ → Set X) :
    seqInnerLimit D ⊆ seqOuterLimit D := by
  rintro x ⟨y, hy, hlim⟩
  rcases eventually_atTop.1 hy with ⟨N, hN⟩
  refine ⟨fun i ↦ i + N, fun i ↦ y (i + N), fun i j hij ↦ Nat.add_lt_add_right hij N,
    fun i ↦ hN (i + N) (Nat.le_add_left N i), hlim.comp (tendsto_add_atTop_nat N)⟩

/-- Eventual inclusion of set sequences preserves sequential inner limits. -/
theorem seqInnerLimit_mono_eventually {D₁ D₂ : ℕ → Set X}
    (h : ∀ᶠ k in atTop, D₁ k ⊆ D₂ k) :
    seqInnerLimit D₁ ⊆ seqInnerLimit D₂ := by
  rintro x ⟨y, hy, hlim⟩
  exact ⟨y, hy.mp (h.mono fun k hk hyk ↦ hk hyk), hlim⟩

/-- Pointwise inclusion of set sequences preserves sequential inner limits. -/
theorem seqInnerLimit_mono {D₁ D₂ : ℕ → Set X} (h : ∀ k, D₁ k ⊆ D₂ k) :
    seqInnerLimit D₁ ⊆ seqInnerLimit D₂ :=
  seqInnerLimit_mono_eventually (Eventually.of_forall h)

/-- Eventual inclusion of set sequences preserves sequential outer limits. -/
theorem seqOuterLimit_mono_eventually {D₁ D₂ : ℕ → Set X}
    (h : ∀ᶠ k in atTop, D₁ k ⊆ D₂ k) :
    seqOuterLimit D₁ ⊆ seqOuterLimit D₂ := by
  rintro x ⟨φ, y, hφ, hy, hlim⟩
  rcases eventually_atTop.1 (hφ.tendsto_atTop.eventually h) with ⟨N, hN⟩
  refine ⟨fun i ↦ φ (i + N), fun i ↦ y (i + N),
    hφ.comp (fun i j hij ↦ Nat.add_lt_add_right hij N),
    fun i ↦ hN (i + N) (Nat.le_add_left N i) (hy (i + N)),
    hlim.comp (tendsto_add_atTop_nat N)⟩

/-- Pointwise inclusion of set sequences preserves sequential outer limits. -/
theorem seqOuterLimit_mono {D₁ D₂ : ℕ → Set X} (h : ∀ k, D₁ k ⊆ D₂ k) :
    seqOuterLimit D₁ ⊆ seqOuterLimit D₂ :=
  seqOuterLimit_mono_eventually (Eventually.of_forall h)

/-- The sequential outer limit of a constant closed set `S` equals `S`. -/
theorem seqOuterLimit_const {S : Set X} (hS : IsClosed S) :
    seqOuterLimit (fun _ ↦ S) = S := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨φ, y, -, hy, hlim⟩
    exact hS.mem_of_tendsto hlim (Eventually.of_forall hy)
  · intro x hx
    exact seqInnerLimit_subset_seqOuterLimit _ ⟨fun _ ↦ x, Eventually.of_forall fun _ ↦ hx,
      tendsto_const_nhds⟩

/-- The sequential inner limit of a constant closed set `S` equals `S`. -/
theorem seqInnerLimit_const {S : Set X} (hS : IsClosed S) :
    seqInnerLimit (fun _ ↦ S) = S := by
  refine Subset.antisymm ?_ ?_
  · exact (seqInnerLimit_subset_seqOuterLimit _).trans (seqOuterLimit_const hS).subset
  · intro x hx
    exact ⟨fun _ ↦ x, Eventually.of_forall fun _ ↦ hx, tendsto_const_nhds⟩

/-- Passing to a strictly monotone subsequence enlarges the sequential inner limit. -/
theorem seqInnerLimit_comp_strictMono (D : ℕ → Set X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    seqInnerLimit D ⊆ seqInnerLimit (D ∘ φ) := by
  rintro x ⟨y, hy, hlim⟩
  exact ⟨y ∘ φ, hφ.tendsto_atTop.eventually hy, hlim.comp hφ.tendsto_atTop⟩

/-- Passing to a strictly monotone subsequence shrinks the sequential outer limit. -/
theorem seqOuterLimit_comp_strictMono (D : ℕ → Set X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    seqOuterLimit (D ∘ φ) ⊆ seqOuterLimit D := by
  rintro x ⟨ψ, y, hψ, hy, hlim⟩
  exact ⟨φ ∘ ψ, y, hφ.comp hψ, hy, hlim⟩

end SetLimits

/-! ### Bounded Finite-Cardinality Painlevé–Kuratowski Extraction -/

section FinsetExtraction

universe u v

/-- Continuity of finite infima under Painlevé–Kuratowski convergence of uniformly bounded
nonempty finite subsets in a finite-dimensional real normed space. -/
theorem tendsto_finset_inf'_of_seqOuterLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type*} [TopologicalSpace Y]
    {D : ℕ → Finset E} {L : Finset E} {R : ℝ}
    (hne : ∀ i, (D i).Nonempty) (hL : L.Nonempty)
    (hbdd : ∀ i, ∀ a ∈ D i, ‖a‖ ≤ R)
    (hinner : (L : Set E) ⊆ seqInnerLimit (fun i ↦ (D i : Set E)))
    (houter : seqOuterLimit (fun i ↦ (D i : Set E)) ⊆ (L : Set E))
    (g : Y → E → ℝ) (hg : Continuous (Function.uncurry g))
    {y : Y} {ySeq : ℕ → Y} (hy : Tendsto ySeq atTop (nhds y)) :
    Tendsto (fun i ↦ (D i).inf' (hne i) (fun a ↦ g (ySeq i) a)) atTop
      (nhds (L.inf' hL (fun a ↦ g y a))) := by
  let v := L.inf' hL (fun a ↦ g y a)
  let vSeq : ℕ → ℝ := fun i ↦ (D i).inf' (hne i) (fun a ↦ g (ySeq i) a)
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · by_contra hnot
    have hfreq : ∃ᶠ i in atTop, vSeq i ≤ c :=
      (Filter.not_eventually.1 hnot).mono fun _ hi ↦ not_lt.1 hi
    rcases Filter.extraction_of_frequently_atTop hfreq with ⟨ψ, hψ, hψle⟩
    have hex_min : ∀ r, ∃ a ∈ D (ψ r), vSeq (ψ r) = g (ySeq (ψ r)) a := fun r ↦ by
      simpa [vSeq, eq_comm] using
        (D (ψ r)).exists_mem_eq_inf' (hne (ψ r)) (fun a ↦ g (ySeq (ψ r)) a)
    choose aSeq haMem haEq using hex_min
    have haBall : ∀ r, aSeq r ∈ Metric.closedBall (0 : E) R := fun r ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbdd (ψ r) (aSeq r) (haMem r)
    rcases (isCompact_closedBall (0 : E) R).tendsto_subseq haBall with ⟨b, -, χ, hχ, hbTend⟩
    have hbOuter : b ∈ seqOuterLimit (fun i ↦ (D i : Set E)) :=
      ⟨ψ ∘ χ, aSeq ∘ χ, hψ.comp hχ, fun s ↦ haMem (χ s), hbTend⟩
    have hbL : b ∈ L := houter hbOuter
    have hvb : v ≤ g y b := Finset.inf'_le (fun a ↦ g y a) hbL
    have hgTend : Tendsto (fun s ↦ g (ySeq (ψ (χ s))) (aSeq (χ s))) atTop (nhds (g y b)) :=
      (hg.tendsto (y, b)).comp ((hy.comp (hψ.comp hχ).tendsto_atTop).prodMk_nhds hbTend)
    have hle_lim : g y b ≤ c :=
      le_of_tendsto hgTend (Eventually.of_forall fun s ↦ (haEq (χ s)) ▸ hψle (χ s))
    linarith
  · rcases L.exists_mem_eq_inf' hL (fun a ↦ g y a) with ⟨b₀, hb₀L, hb₀Eq⟩
    rcases hinner hb₀L with ⟨aSeq, haMem, haTend⟩
    have hgTend : Tendsto (fun i ↦ g (ySeq i) (aSeq i)) atTop (nhds (g y b₀)) :=
      (hg.tendsto (y, b₀)).comp (hy.prodMk_nhds haTend)
    have hlt : ∀ᶠ i in atTop, g (ySeq i) (aSeq i) < c :=
      hgTend.eventually (gt_mem_nhds (hb₀Eq ▸ hc))
    filter_upwards [haMem, hlt] with i hiMem hiLt
    exact lt_of_le_of_lt (Finset.inf'_le (fun a ↦ g (ySeq i) a) hiMem) hiLt

/-- Every uniformly bounded sequence of nonempty finite subsets of cardinality at most `m` in a
finite-dimensional real normed space admits a strictly monotone subsequence Painlevé–Kuratowski
converging to a nonempty finite set `L` of cardinality at most `m`, along which finite infima
of jointly continuous functions converge. -/
theorem exists_strictMono_seqOuterLimit_finset_of_card_le
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : ℕ → Finset E} {m : ℕ} {R : ℝ}
    (hne : ∀ k, (D k).Nonempty)
    (hcard : ∀ k, (D k).card ≤ m)
    (hbdd : ∀ k, ∀ a ∈ D k, ‖a‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (L : Finset E) (hL : L.Nonempty),
      StrictMono φ ∧ L.card ≤ m ∧
      (L : Set E) = seqInnerLimit (fun i ↦ (D (φ i) : Set E)) ∧
      (L : Set E) = seqOuterLimit (fun i ↦ (D (φ i) : Set E)) ∧
      ∀ {Y : Type v} [TopologicalSpace Y] (g : Y → E → ℝ),
        Continuous (Function.uncurry g) →
        ∀ {y : Y} {ySeq : ℕ → Y}, Tendsto ySeq atTop (nhds y) →
        Tendsto (fun i ↦ (D (φ i)).inf' (hne (φ i)) (fun a ↦ g (ySeq i) a)) atTop
          (nhds (L.inf' hL (fun a ↦ g y a))) := by
  classical
  have hm_pos : 0 < m := lt_of_lt_of_le ((D 0).card_pos.2 (hne 0)) (hcard 0)
  have hUniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, hm_pos⟩⟩
  have hex_e : ∀ k, ∃ f : Fin m → E, Finset.univ.image f = D k := fun k ↦
    exists_fin_image_eq_of_card_le (hne k) (hcard k)
  choose e he using hex_e
  let K : Set (Fin m → E) := Set.univ.pi fun _ ↦ Metric.closedBall (0 : E) R
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : E) R
  have heK : ∀ k, e k ∈ K := by
    rintro k j -
    have hmem : e k j ∈ D k := he k ▸ Finset.mem_image_of_mem (e k) (Finset.mem_univ j)
    simpa [Metric.mem_closedBall, dist_zero_right] using hbdd k (e k j) hmem
  rcases hK.tendsto_subseq heK with ⟨eBar, -, φ, hφ, heTend⟩
  have heCoord : ∀ j : Fin m, Tendsto (fun i ↦ e (φ i) j) atTop (nhds (eBar j)) :=
    tendsto_pi_nhds.1 heTend
  let L : Finset E := Finset.univ.image eBar
  have hL : L.Nonempty := hUniv.image eBar
  have hcardL : L.card ≤ m := Finset.card_image_le.trans (by simp)
  have hInner : (L : Set E) ⊆ seqInnerLimit (fun i ↦ (D (φ i) : Set E)) := by
    intro b hb
    rcases Finset.mem_image.1 hb with ⟨j, -, rfl⟩
    refine ⟨fun i ↦ e (φ i) j, Eventually.of_forall fun i ↦ ?_, heCoord j⟩
    exact Finset.mem_coe.2 (he (φ i) ▸ Finset.mem_image_of_mem (e (φ i)) (Finset.mem_univ j))
  have hOuter : seqOuterLimit (fun i ↦ (D (φ i) : Set E)) ⊆ (L : Set E) := by
    rintro x ⟨ψ, z, hψ, hz, hzTend⟩
    have hidx : ∀ r, ∃ j : Fin m, e (φ (ψ r)) j = z r := fun r ↦ by
      have hzr : z r ∈ Finset.univ.image (e (φ (ψ r))) := by simpa [he (φ (ψ r))] using hz r
      rcases Finset.mem_image.1 hzr with ⟨j, -, hj⟩
      exact ⟨j, hj⟩
    choose idx hidx_eq using hidx
    have hex_freq : ∃ j : Fin m, ∃ᶠ r in atTop, idx r = j := by
      by_contra! hno
      have hall : ∀ᶠ r in atTop, ∀ j : Fin m, idx r ≠ j := eventually_all.2 hno
      rcases hall.exists with ⟨r, hr⟩
      exact hr (idx r) rfl
    rcases hex_freq with ⟨j, hfreq⟩
    have hjTend : Tendsto (fun r ↦ e (φ (ψ r)) j) atTop (nhds (eBar j)) :=
      (heCoord j).comp hψ.tendsto_atTop
    have heq : eBar j = x := by
      by_contra hne_x
      rcases t2_separation hne_x with ⟨U, V, hUo, hVo, heU, hxV, hdisj⟩
      have hUev : ∀ᶠ r in atTop, e (φ (ψ r)) j ∈ U := hjTend.eventually (hUo.mem_nhds heU)
      have hVev : ∀ᶠ r in atTop, z r ∈ V := hzTend.eventually (hVo.mem_nhds hxV)
      rcases (hfreq.and_eventually (hUev.and hVev)).exists with ⟨r, rfl, hrU, hrV⟩
      rw [hidx_eq r] at hrU
      exact Set.disjoint_left.1 hdisj hrU hrV
    exact heq ▸ Finset.mem_coe.2 (Finset.mem_image_of_mem eBar (Finset.mem_univ j))
  have hInnerEq : (L : Set E) = seqInnerLimit (fun i ↦ (D (φ i) : Set E)) :=
    Subset.antisymm hInner
      ((seqInnerLimit_subset_seqOuterLimit _).trans hOuter)
  have hOuterEq : (L : Set E) = seqOuterLimit (fun i ↦ (D (φ i) : Set E)) :=
    Subset.antisymm (hInner.trans (seqInnerLimit_subset_seqOuterLimit _)) hOuter
  refine ⟨φ, L, hL, hφ, hcardL, hInnerEq, hOuterEq, ?_⟩
  intro Y instY g hg y ySeq hy
  exact tendsto_finset_inf'_of_seqOuterLimit (fun i ↦ hne (φ i)) hL
    (fun i ↦ hbdd (φ i)) hInner hOuter g hg hy

end FinsetExtraction

/-! ### Approximate Minimizers (Algebraic Characterizations) -/

section EpsMinimizerDefs

variable {X : Type*}

/-- `x` is an `ε`-approximate minimizer of `f : X → EReal` if `0 ≤ ε` and
`f x ≤ f y + (ε : EReal)` for all `y : X`. -/
def IsEpsMinimizer (f : X → EReal) (ε : ℝ) (x : X) : Prop :=
  0 ≤ ε ∧ ∀ y : X, f x ≤ f y + (ε : EReal)

theorem isEpsMinimizer_def (f : X → EReal) (ε : ℝ) (x : X) :
    IsEpsMinimizer f ε x ↔ 0 ≤ ε ∧ ∀ y : X, f x ≤ f y + (ε : EReal) := by
  rfl

@[simp, grind =]
theorem isEpsMinimizer_iff {f : X → EReal} {ε : ℝ} {x : X} :
    IsEpsMinimizer f ε x ↔ 0 ≤ ε ∧ ∀ y : X, f x ≤ f y + (ε : EReal) := by
  rfl

/-- Zero-tolerance approximate minimizers coincide with global minimizers on `Set.univ`. -/
theorem isEpsMinimizer_zero_iff {f : X → EReal} {x : X} :
    IsEpsMinimizer f 0 x ↔ IsMinOn f Set.univ x := by
  simp [IsMinOn, IsMinFilter]

/-- Characterization of `ε`-approximate minimizers for a real-valued objective plus the
extended-real indicator of a constraint set `S` at a feasible point `x ∈ S`. -/
theorem isEpsMinimizer_add_erealIndicator_iff {S : Set X} {g : X → ℝ} {ε : ℝ} {x : X}
    (hx : x ∈ S) :
    IsEpsMinimizer (fun y ↦ (g y : EReal) + Optimization.erealIndicator S y) ε x ↔
      0 ≤ ε ∧ ∀ y ∈ S, g x ≤ g y + ε := by
  rw [isEpsMinimizer_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
  · have hle := h y
    rw [Optimization.erealIndicator_of_mem hx, Optimization.erealIndicator_of_mem hy,
      add_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact hle
  · by_cases hy : y ∈ S
    · rw [Optimization.erealIndicator_of_mem hx, Optimization.erealIndicator_of_mem hy,
        add_zero, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact h y hy
    · rw [Optimization.erealIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

end EpsMinimizerDefs

/-! ### Epi-Convergence, Epigraphical Nesting, and Variational Stability -/

section EpiConvergence

variable {X : Type*} [TopologicalSpace X]

/-- Sequential epi-convergence of extended-real functionals `F : ℕ → X → EReal` to
`f : X → EReal`, defined by inclusion of the sequential outer epigraph limit in `epigraph f`
and inclusion of `epigraph f` in the sequential inner epigraph limit. -/
def EpiConverges (F : ℕ → X → EReal) (f : X → EReal) : Prop :=
  seqOuterLimit (fun k ↦ epigraph (F k)) ⊆ epigraph f ∧
    epigraph f ⊆ seqInnerLimit (fun k ↦ epigraph (F k))

theorem epiConverges_def (F : ℕ → X → EReal) (f : X → EReal) :
    EpiConverges F f ↔
      seqOuterLimit (fun k ↦ epigraph (F k)) ⊆ epigraph f ∧
        epigraph f ⊆ seqInnerLimit (fun k ↦ epigraph (F k)) := by
  rfl

@[simp, grind =]
theorem epiConverges_iff {F : ℕ → X → EReal} {f : X → EReal} :
    EpiConverges F f ↔
      seqOuterLimit (fun k ↦ epigraph (F k)) ⊆ epigraph f ∧
        epigraph f ⊆ seqInnerLimit (fun k ↦ epigraph (F k)) := by
  rfl

/-- Epi-convergence is equivalent to simultaneous equality of both the sequential outer and
sequential inner epigraph limits with `epigraph f`. -/
theorem epiConverges_iff_eq {F : ℕ → X → EReal} {f : X → EReal} :
    EpiConverges F f ↔
      seqOuterLimit (fun k ↦ epigraph (F k)) = epigraph f ∧
        seqInnerLimit (fun k ↦ epigraph (F k)) = epigraph f := by
  have hsub := seqInnerLimit_subset_seqOuterLimit (fun k ↦ epigraph (F k))
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨Subset.antisymm h₁ (h₂.trans hsub), Subset.antisymm (hsub.trans h₁) h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.subset, h₂.symm.subset⟩⟩

/-- Epigraphical nesting of `F : ℕ → X → EReal` toward `f : X → EReal`, requiring that every
point of `epigraph f` lies in the sequential inner limit of `epigraph (F k)`. -/
def IsEpigraphicallyNested (F : ℕ → X → EReal) (f : X → EReal) : Prop :=
  epigraph f ⊆ seqInnerLimit (fun k ↦ epigraph (F k))

theorem isEpigraphicallyNested_def (F : ℕ → X → EReal) (f : X → EReal) :
    IsEpigraphicallyNested F f ↔ epigraph f ⊆ seqInnerLimit (fun k ↦ epigraph (F k)) := by
  rfl

@[simp, grind =]
theorem isEpigraphicallyNested_iff {F : ℕ → X → EReal} {f : X → EReal} :
    IsEpigraphicallyNested F f ↔ epigraph f ⊆ seqInnerLimit (fun k ↦ epigraph (F k)) := by
  rfl

/-- Every epi-convergent sequence is epigraphically nested. -/
theorem EpiConverges.isEpigraphicallyNested {F : ℕ → X → EReal} {f : X → EReal}
    (h : EpiConverges F f) : IsEpigraphicallyNested F f :=
  h.2

/-- Epi-convergence is preserved along strictly monotone subsequences. -/
theorem EpiConverges.comp_strictMono {F : ℕ → X → EReal} {f : X → EReal}
    (h : EpiConverges F f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    EpiConverges (fun i ↦ F (φ i)) f :=
  ⟨(seqOuterLimit_comp_strictMono (fun k ↦ epigraph (F k)) hφ).trans h.1,
    h.2.trans (seqInnerLimit_comp_strictMono (fun k ↦ epigraph (F k)) hφ)⟩

/-- Epigraphical nesting is preserved along strictly monotone subsequences. -/
theorem IsEpigraphicallyNested.comp_strictMono {F : ℕ → X → EReal} {f : X → EReal}
    (h : IsEpigraphicallyNested F f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsEpigraphicallyNested (fun i ↦ F (φ i)) f :=
  h.trans (seqInnerLimit_comp_strictMono (fun k ↦ epigraph (F k)) hφ)

/-! ### Sequential Liminf/Limsup Characterizations and `TendstoGamma` Bridge -/

/-- Inclusion of the sequential outer epigraph limit in `epigraph f` is equivalent to the
asymptotic lower-semicontinuity inequality `f x ≤ liminf (F k (u k))` along all sequences
`u → x`. -/
theorem seqOuterLimit_epigraph_subset_iff {F : ℕ → X → EReal} {f : X → EReal} :
    seqOuterLimit (fun k ↦ epigraph (F k)) ⊆ epigraph f ↔
      ∀ (x : X) (u : ℕ → X), Tendsto u atTop (nhds x) →
        f x ≤ liminf (fun k ↦ F k (u k)) atTop := by
  constructor
  · intro hsub x u hu
    refine ereal_le_of_forall_lt_coe fun α hα ↦ ?_
    have hfreq : ∃ᶠ k in atTop, F k (u k) ≤ (α : EReal) := by
      by_contra hnot
      have hev : ∀ᶠ k in atTop, (α : EReal) < F k (u k) := by
        simpa [not_le] using Filter.not_frequently.1 hnot
      have hconst : Tendsto (fun _ : ℕ ↦ (α : EReal)) atTop (nhds (α : EReal)) :=
        tendsto_const_nhds
      have hle : (α : EReal) ≤ liminf (fun k ↦ F k (u k)) atTop :=
        hconst.liminf_eq.symm.trans_le (liminf_le_liminf (hev.mono fun _ hk ↦ hk.le))
      exact not_le_of_gt hα hle
    rcases Filter.extraction_of_frequently_atTop hfreq with ⟨φ, hφ, hφle⟩
    have hmem : (x, α) ∈ seqOuterLimit (fun k ↦ epigraph (F k)) :=
      ⟨φ, fun i ↦ (u (φ i), α), hφ, fun i ↦ mem_epigraph_iff.2 (hφle i),
        (hu.comp hφ.tendsto_atTop).prodMk_nhds tendsto_const_nhds⟩
    exact mem_epigraph_iff.1 (hsub hmem)
  · intro hliminf ⟨x, α⟩ ⟨φ, p, hφ, hp, hpTend⟩
    rw [mem_epigraph_iff]
    have hp1 : Tendsto (fun i ↦ (p i).1) atTop (nhds x) := hpTend.fst_nhds
    have hp2 : Tendsto (fun i ↦ (p i).2) atTop (nhds α) := hpTend.snd_nhds
    rcases extend_along_strictMono_tendsto hφ hp1 with ⟨u, huφ, -, huTend⟩
    have h1 : f x ≤ liminf (fun k ↦ F k (u k)) atTop := hliminf x u huTend
    have h2 : liminf (fun k ↦ F k (u k)) atTop ≤ liminf (fun i ↦ F (φ i) (u (φ i))) atTop :=
      liminf_le_liminf_of_le hφ.tendsto_atTop
    have h3 : liminf (fun i ↦ F (φ i) (u (φ i))) atTop ≤
        liminf (fun i ↦ ((p i).2 : EReal)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
      rw [huφ i]
      exact mem_epigraph_iff.1 (hp i)
    have hcoeTend : Tendsto (fun i ↦ ((p i).2 : EReal)) atTop (nhds (α : EReal)) :=
      (continuous_coe_real_ereal.tendsto α).comp hp2
    exact h1.trans (h2.trans (h3.trans hcoeTend.liminf_eq.le))

/-- For functionals `f : X → EReal` never taking the value `⊥`, epigraphical nesting is
equivalent to the existence at every `x : X` of a recovery sequence `u → x` with
`limsup (F k (u k)) ≤ f x`. -/
theorem isEpigraphicallyNested_iff_exists_recovery {F : ℕ → X → EReal} {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    IsEpigraphicallyNested F f ↔
      ∀ x : X, ∃ u : ℕ → X, Tendsto u atTop (nhds x) ∧
        limsup (fun k ↦ F k (u k)) atTop ≤ f x := by
  constructor
  · intro hnest x
    have hx := hbot x
    induction hfx : f x using EReal.rec with
    | bot => exact absurd hfx hx
    | top => exact ⟨fun _ ↦ x, tendsto_const_nhds, le_top⟩
    | coe r =>
      have hmem : (x, r) ∈ epigraph f := mem_epigraph_iff.2 (by simp [hfx])
      rcases hnest hmem with ⟨p, hp, hpTend⟩
      have hp1 : Tendsto (fun k ↦ (p k).1) atTop (nhds x) := hpTend.fst_nhds
      have hp2 : Tendsto (fun k ↦ ((p k).2 : EReal)) atTop (nhds (r : EReal)) :=
        (continuous_coe_real_ereal.tendsto r).comp hpTend.snd_nhds
      refine ⟨fun k ↦ (p k).1, hp1, ?_⟩
      exact (limsup_le_limsup (hp.mono fun k hk ↦ mem_epigraph_iff.1 hk)).trans hp2.limsup_eq.le
  · intro hrec ⟨x, α⟩ hxα
    classical
    rw [mem_epigraph_iff] at hxα
    rcases hrec x with ⟨u, huTend, hsup⟩
    have hsupα : limsup (fun k ↦ F k (u k)) atTop ≤ (α : EReal) := hsup.trans hxα
    let β : ℕ → ℝ := fun k ↦ if F k (u k) = ⊥ then α else max (F k (u k)).toReal α
    refine ⟨fun k ↦ (u k, β k), ?_, huTend.prodMk_nhds ?_⟩
    · have hlt : ∀ᶠ k in atTop, F k (u k) < (((α + 1 : ℝ) : EReal)) :=
        eventually_lt_of_limsup_lt (lt_of_le_of_lt hsupα (EReal.coe_lt_coe_iff.2 (by linarith)))
      filter_upwards [hlt] with k hk
      rw [mem_epigraph_iff]
      dsimp only [β]
      split_ifs with hbotk
      · simp [hbotk]
      · have htopk : F k (u k) ≠ ⊤ := ne_top_of_lt hk
        calc F k (u k) = ((F k (u k)).toReal : EReal) := (EReal.coe_toReal htopk hbotk).symm
          _ ≤ ((max (F k (u k)).toReal α : ℝ) : EReal) :=
              EReal.coe_le_coe_iff.2 (le_max_left _ _)
    · rw [tendsto_order]
      refine ⟨fun c hc ↦ Eventually.of_forall fun k ↦ ?_, fun c hc ↦ ?_⟩
      · have hle : α ≤ β k := by
          dsimp only [β]
          split_ifs
          · exact le_rfl
          · exact le_max_right _ _
        exact lt_of_lt_of_le hc hle
      · have hlt : ∀ᶠ k in atTop, F k (u k) < (c : EReal) :=
          eventually_lt_of_limsup_lt (lt_of_le_of_lt hsupα (EReal.coe_lt_coe_iff.2 hc))
        filter_upwards [hlt] with k hk
        dsimp only [β]
        split_ifs with hbotk
        · exact hc
        · have htopk : F k (u k) ≠ ⊤ := ne_top_of_lt hk
          have htoReal_lt : (F k (u k)).toReal < c := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htopk hbotk]
            exact hk
          exact max_lt htoReal_lt hc

/-- Sequential epi-convergence agrees with Γ-convergence (`TauCeti.TendstoGamma`) whenever the
limit functional never takes the value `⊥`. -/
theorem epiConverges_iff_tendstoGamma {F : ℕ → X → EReal} {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥) :
    EpiConverges F f ↔ TauCeti.TendstoGamma F f := by
  rw [epiConverges_iff, ← isEpigraphicallyNested_iff, seqOuterLimit_epigraph_subset_iff,
    isEpigraphicallyNested_iff_exists_recovery hbot]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x u hu ↦ h₁ x u hu, h₂⟩,
    fun h ↦ ⟨fun x u hu ↦ h.le_liminf hu, h.exists_tendsto_limsup_le⟩⟩

/-- Pointwise convergence of extended-real functionals implies epigraphical nesting whenever the
limit functional never takes the value `⊥`. -/
theorem isEpigraphicallyNested_of_tendsto_pointwise {F : ℕ → X → EReal} {f : X → EReal}
    (hbot : ∀ x, f x ≠ ⊥)
    (hpt : ∀ x : X, Tendsto (fun k ↦ F k x) atTop (nhds (f x))) :
    IsEpigraphicallyNested F f :=
  (isEpigraphicallyNested_iff_exists_recovery hbot).2 fun x ↦
    ⟨fun _ ↦ x, tendsto_const_nhds, (hpt x).limsup_eq.le⟩

/-- Epigraphical nesting is preserved under adding real-valued functionals that converge
continuously along convergent sequences. -/
theorem IsEpigraphicallyNested.add_tendsto_real {F : ℕ → X → EReal} {f : X → EReal}
    (h : IsEpigraphicallyNested F f) {gSeq : ℕ → X → ℝ} {g : X → ℝ}
    (hg : ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (nhds x) →
      Tendsto (fun k ↦ gSeq k (u k)) atTop (nhds (g x))) :
    IsEpigraphicallyNested (fun k x ↦ F k x + (gSeq k x : EReal))
      (fun x ↦ f x + (g x : EReal)) := by
  rintro ⟨x, α⟩ hxα
  rw [mem_epigraph_iff] at hxα
  dsimp only at hxα
  rw [ereal_add_coe_le_coe_iff] at hxα
  have hmem : (x, α - g x) ∈ epigraph f := mem_epigraph_iff.2 hxα
  rcases h hmem with ⟨p, hp, hpTend⟩
  have hp1 : Tendsto (fun k ↦ (p k).1) atTop (nhds x) := hpTend.fst_nhds
  have hp2 : Tendsto (fun k ↦ (p k).2) atTop (nhds (α - g x)) := hpTend.snd_nhds
  refine ⟨fun k ↦ ((p k).1, (p k).2 + gSeq k (p k).1), ?_, hp1.prodMk_nhds ?_⟩
  · filter_upwards [hp] with k hk
    rw [mem_epigraph_iff] at hk ⊢
    dsimp only
    rw [EReal.coe_add]
    exact add_le_add hk le_rfl
  · simpa [sub_add_cancel] using hp2.add (hg hp1)

/-- Epigraphical nesting is preserved under adding a continuous real-valued functional. -/
theorem IsEpigraphicallyNested.add_continuous_real {F : ℕ → X → EReal} {f : X → EReal}
    (h : IsEpigraphicallyNested F f) {g : X → ℝ} (hg : Continuous g) :
    IsEpigraphicallyNested (fun k x ↦ F k x + (g x : EReal))
      (fun x ↦ f x + (g x : EReal)) :=
  h.add_tendsto_real fun {_ _} hu ↦ (hg.tendsto _).comp hu

/-- Sequential characterization of the outer epigraph inclusion for real-valued functionals
constrained to a closed set `S` via `Optimization.erealIndicator S`. -/
theorem seqOuterLimit_epigraph_add_erealIndicator_subset_iff {S : Set X} (hS : IsClosed S)
    {fSeq : ℕ → X → ℝ} {f : X → ℝ} :
    seqOuterLimit
        (fun k ↦ epigraph (fun x ↦ (fSeq k x : EReal) + Optimization.erealIndicator S x)) ⊆
      epigraph (fun x ↦ (f x : EReal) + Optimization.erealIndicator S x) ↔
    ∀ x ∈ S, ∀ xSeq : ℕ → X, (∀ k, xSeq k ∈ S) → Tendsto xSeq atTop (nhds x) →
      (f x : EReal) ≤ liminf (fun k ↦ (fSeq k (xSeq k) : EReal)) atTop := by
  constructor
  · intro hsub x hx xSeq hxSeq hxTend
    have hle := (seqOuterLimit_epigraph_subset_iff.1 hsub) x xSeq hxTend
    simpa [Optimization.erealIndicator_of_mem hx,
      fun k ↦ Optimization.erealIndicator_of_mem (hxSeq k)] using hle
  · intro hcond ⟨x, α⟩ ⟨φ, p, hφ, hp, hpTend⟩
    have hp1 : Tendsto (fun i ↦ (p i).1) atTop (nhds x) := hpTend.fst_nhds
    have hp2 : Tendsto (fun i ↦ (p i).2) atTop (nhds α) := hpTend.snd_nhds
    have hpMem : ∀ i, (p i).1 ∈ S := by
      intro i
      by_contra hnot
      have hle := mem_epigraph_iff.1 (hp i)
      rw [Optimization.erealIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hle
      exact EReal.coe_ne_top _ (top_le_iff.1 hle)
    have hxS : x ∈ S := hS.mem_of_tendsto hp1 (Eventually.of_forall hpMem)
    rcases extend_along_strictMono_tendsto hφ hp1 with ⟨xSeq, hxφ, hxCases, hxTend⟩
    have hxSeqS : ∀ k, xSeq k ∈ S := by
      intro k
      rcases hxCases k with hxk | ⟨i, hxk⟩
      · exact hxk ▸ hxS
      · exact hxk ▸ hpMem i
    have h1 := hcond x hxS xSeq hxSeqS hxTend
    have h2 : liminf (fun k ↦ (fSeq k (xSeq k) : EReal)) atTop ≤
        liminf (fun i ↦ (fSeq (φ i) (xSeq (φ i)) : EReal)) atTop :=
      liminf_le_liminf_of_le hφ.tendsto_atTop
    have h3 : liminf (fun i ↦ (fSeq (φ i) (xSeq (φ i)) : EReal)) atTop ≤
        liminf (fun i ↦ ((p i).2 : EReal)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
      have hle := mem_epigraph_iff.1 (hp i)
      simpa [hxφ i, Optimization.erealIndicator_of_mem (hpMem i)] using hle
    have hcoeTend : Tendsto (fun i ↦ ((p i).2 : EReal)) atTop (nhds (α : EReal)) :=
      (continuous_coe_real_ereal.tendsto α).comp hp2
    rw [mem_epigraph_iff, Optimization.erealIndicator_of_mem hxS, add_zero]
    exact h1.trans (h2.trans (h3.trans hcoeTend.liminf_eq.le))

/-- Sequential recovery characterization of epigraphical nesting for real-valued functionals
constrained to an arbitrary subset `S` via `Optimization.erealIndicator S`. -/
theorem isEpigraphicallyNested_add_erealIndicator_iff {S : Set X}
    {fSeq : ℕ → X → ℝ} {f : X → ℝ} :
    IsEpigraphicallyNested
        (fun k x ↦ (fSeq k x : EReal) + Optimization.erealIndicator S x)
        (fun x ↦ (f x : EReal) + Optimization.erealIndicator S x) ↔
      ∀ x ∈ S, ∃ ySeq : ℕ → X, (∀ k, ySeq k ∈ S) ∧ Tendsto ySeq atTop (nhds x) ∧
        limsup (fun k ↦ (fSeq k (ySeq k) : EReal)) atTop ≤ (f x : EReal) := by
  have hbot : ∀ x, (f x : EReal) + Optimization.erealIndicator S x ≠ ⊥ := by
    intro x
    by_cases hx : x ∈ S
    · simp [Optimization.erealIndicator_of_mem hx]
    · simp [Optimization.erealIndicator_of_notMem hx,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  constructor
  · intro hnest x hxS
    have hmem : (x, f x) ∈ epigraph (fun z ↦ (f z : EReal) + Optimization.erealIndicator S z) := by
      simp [mem_epigraph_iff, Optimization.erealIndicator_of_mem hxS]
    rcases hnest hmem with ⟨p, hp, hpTend⟩
    classical
    have hp1 : Tendsto (fun k ↦ (p k).1) atTop (nhds x) := hpTend.fst_nhds
    have hp2 : Tendsto (fun k ↦ ((p k).2 : EReal)) atTop (nhds (f x : EReal)) :=
      (continuous_coe_real_ereal.tendsto (f x)).comp hpTend.snd_nhds
    have hpMem : ∀ᶠ k in atTop, (p k).1 ∈ S ∧ (fSeq k (p k).1 : EReal) ≤ ((p k).2 : EReal) := by
      filter_upwards [hp] with k hk
      rw [mem_epigraph_iff] at hk
      by_cases hkS : (p k).1 ∈ S
      · rw [Optimization.erealIndicator_of_mem hkS, add_zero] at hk
        exact ⟨hkS, hk⟩
      · rw [Optimization.erealIndicator_of_notMem hkS,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hk
        exact absurd (top_le_iff.1 hk) (EReal.coe_ne_top _)
    let ySeq : ℕ → X := fun k ↦ if (p k).1 ∈ S then (p k).1 else x
    refine ⟨ySeq, fun k ↦ ?_, hp1.congr' ?_, ?_⟩
    · dsimp only [ySeq]
      split_ifs with hkS
      · exact hkS
      · exact hxS
    · filter_upwards [hpMem] with k hk
      simp [ySeq, hk.1]
    · have hle : ∀ᶠ k in atTop, (fSeq k (ySeq k) : EReal) ≤ ((p k).2 : EReal) := by
        filter_upwards [hpMem] with k hk
        simpa [ySeq, hk.1] using hk.2
      exact (limsup_le_limsup hle).trans hp2.limsup_eq.le
  · intro hrec
    rw [isEpigraphicallyNested_iff_exists_recovery hbot]
    intro x
    by_cases hxS : x ∈ S
    · rcases hrec x hxS with ⟨ySeq, hyS, hyTend, hySup⟩
      refine ⟨ySeq, hyTend, ?_⟩
      simpa [Optimization.erealIndicator_of_mem hxS,
        fun k ↦ Optimization.erealIndicator_of_mem (hyS k)] using hySup
    · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
      rw [Optimization.erealIndicator_of_notMem hxS,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-! ### Variational Stability of Approximate Minimizers -/

/-- Under epigraphical nesting, if `xSeq (φ i)` are `ε (φ i)`-minimizers of `F (φ i)` with
`ε (φ i) → 0` and `f xBar ≤ liminf (F (φ i) (xSeq (φ i)))`, then `xBar` globally minimizes `f`
and `F (φ i) (xSeq (φ i)) → f xBar`. -/
theorem isMin_of_isEpigraphicallyNested_of_le_liminf {F : ℕ → X → EReal} {f : X → EReal}
    (hnest : IsEpigraphicallyNested F f) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ε : ℕ → ℝ} (hε : Tendsto (fun i ↦ ε (φ i)) atTop (nhds 0))
    {xSeq : ℕ → X} {xBar : X}
    (hmin : ∀ i, IsEpsMinimizer (F (φ i)) (ε (φ i)) (xSeq (φ i)))
    (hliminf : f xBar ≤ liminf (fun i ↦ F (φ i) (xSeq (φ i))) atTop) :
    (∀ y : X, f xBar ≤ f y) ∧
      Tendsto (fun i ↦ F (φ i) (xSeq (φ i))) atTop (nhds (f xBar)) := by
  have hsup_le : ∀ y : X, limsup (fun i ↦ F (φ i) (xSeq (φ i))) atTop ≤ f y := by
    intro y
    refine ereal_le_of_forall_lt_coe fun α hα ↦ ?_
    have hmem : (y, α) ∈ epigraph f := mem_epigraph_iff.2 hα.le
    rcases hnest hmem with ⟨p, hp, hpTend⟩
    have hpφ : ∀ᶠ i in atTop, F (φ i) (p (φ i)).1 ≤ ((p (φ i)).2 : EReal) :=
      (hφ.tendsto_atTop.eventually hp).mono fun _ hk ↦ mem_epigraph_iff.1 hk
    have hbound : ∀ᶠ i in atTop,
        F (φ i) (xSeq (φ i)) ≤ (((p (φ i)).2 + ε (φ i) : ℝ) : EReal) := by
      filter_upwards [hpφ] with i hi
      rw [EReal.coe_add]
      exact ((hmin i).2 (p (φ i)).1).trans (add_le_add hi le_rfl)
    have hrhs : Tendsto (fun i ↦ (((p (φ i)).2 + ε (φ i) : ℝ) : EReal)) atTop
        (nhds (α : EReal)) := by
      have hreal : Tendsto (fun i ↦ (p (φ i)).2 + ε (φ i)) atTop (nhds α) := by
        simpa using ((hpTend.snd_nhds.comp hφ.tendsto_atTop).add hε)
      exact (continuous_coe_real_ereal.tendsto α).comp hreal
    exact (limsup_le_limsup hbound).trans hrhs.limsup_eq.le
  have hle_sup : f xBar ≤ limsup (fun i ↦ F (φ i) (xSeq (φ i))) atTop :=
    hliminf.trans liminf_le_limsup
  refine ⟨fun y ↦ hle_sup.trans (hsup_le y), ?_⟩
  exact tendsto_of_le_liminf_of_limsup_le hliminf (hsup_le xBar)

/-- Optimality of limit values under epigraphical nesting: if `xSeq (φ i)` are
`ε (φ i)`-minimizers of `F (φ i)` with `ε (φ i) → 0` and `F (φ i) (xSeq (φ i)) → f xBar`, then
`f xBar ≤ f y` for all `y : X`. -/
theorem isMin_of_isEpigraphicallyNested {F : ℕ → X → EReal} {f : X → EReal}
    (hnest : IsEpigraphicallyNested F f) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ε : ℕ → ℝ} (hε : Tendsto (fun i ↦ ε (φ i)) atTop (nhds 0))
    {xSeq : ℕ → X} {xBar : X}
    (hmin : ∀ i, IsEpsMinimizer (F (φ i)) (ε (φ i)) (xSeq (φ i)))
    (hval : Tendsto (fun i ↦ F (φ i) (xSeq (φ i))) atTop (nhds (f xBar)))
    (y : X) : f xBar ≤ f y :=
  (isMin_of_isEpigraphicallyNested_of_le_liminf hnest hφ hε hmin hval.liminf_eq.ge).1 y

/-- Under full epi-convergence, every cluster point `xBar` of `ε`-minimizers with `ε (φ i) → 0`
globally minimizes `f` and satisfies `F (φ i) (xSeq (φ i)) → f xBar`. -/
theorem isMin_of_epiConverges {F : ℕ → X → EReal} {f : X → EReal}
    (hepi : EpiConverges F f) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ε : ℕ → ℝ} (hε : Tendsto (fun i ↦ ε (φ i)) atTop (nhds 0))
    {xSeq : ℕ → X} {xBar : X}
    (hx : Tendsto (fun i ↦ xSeq (φ i)) atTop (nhds xBar))
    (hmin : ∀ i, IsEpsMinimizer (F (φ i)) (ε (φ i)) (xSeq (φ i))) :
    (∀ y : X, f xBar ≤ f y) ∧
      Tendsto (fun i ↦ F (φ i) (xSeq (φ i))) atTop (nhds (f xBar)) := by
  have hepiφ := hepi.comp_strictMono hφ
  have hliminf : f xBar ≤ liminf (fun i ↦ F (φ i) (xSeq (φ i))) atTop :=
    (seqOuterLimit_epigraph_subset_iff.1 hepiφ.1) xBar (fun i ↦ xSeq (φ i)) hx
  exact isMin_of_isEpigraphicallyNested_of_le_liminf hepi.isEpigraphicallyNested hφ hε hmin hliminf

/-- Constrained real-valued optimality under epigraphical nesting: if feasible approximate
minimizers `ySeq i ∈ S` with tolerances `ε i → 0` have objective values converging to `f xBar`
at `xBar ∈ S`, then `xBar` minimizes `f` on `S`. -/
theorem isMinOn_of_isEpigraphicallyNested_add_erealIndicator {S : Set X}
    {fSeq : ℕ → X → ℝ} {f : X → ℝ}
    (hnest : IsEpigraphicallyNested
      (fun i x ↦ (fSeq i x : EReal) + Optimization.erealIndicator S x)
      (fun x ↦ (f x : EReal) + Optimization.erealIndicator S x))
    {xBar : X} (hxBar : xBar ∈ S)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0))
    {ySeq : ℕ → X} (hyMem : ∀ i, ySeq i ∈ S)
    (hmin : ∀ i, IsEpsMinimizer
      (fun x ↦ (fSeq i x : EReal) + Optimization.erealIndicator S x) (ε i) (ySeq i))
    (hval : Tendsto (fun i ↦ fSeq i (ySeq i)) atTop (nhds (f xBar))) :
    IsMinOn f S xBar := by
  intro y hyS
  have hvalE : Tendsto
      (fun i ↦ (fSeq i (ySeq i) : EReal) + Optimization.erealIndicator S (ySeq i)) atTop
      (nhds ((f xBar : EReal) + Optimization.erealIndicator S xBar)) := by
    have hcoe : Tendsto (fun i ↦ (fSeq i (ySeq i) : EReal)) atTop (nhds (f xBar : EReal)) :=
      (continuous_coe_real_ereal.tendsto (f xBar)).comp hval
    simpa [Optimization.erealIndicator_of_mem hxBar,
      fun i ↦ Optimization.erealIndicator_of_mem (hyMem i)] using hcoe
  have hle := isMin_of_isEpigraphicallyNested hnest strictMono_id hε hmin hvalE y
  simpa [Optimization.erealIndicator_of_mem hxBar, Optimization.erealIndicator_of_mem hyS]
    using hle

/-- On a closed constraint set `S`, if feasible `ε i`-minimizers `ySeq i ∈ S` with `ε i → 0`
converge to `xBar` and `fSeq i (ySeq i) → f xBar`, then `xBar ∈ S` and `xBar` minimizes `f`
on `S`. -/
theorem isMinOn_of_isEpigraphicallyNested_add_erealIndicator_of_isClosed {S : Set X}
    (hS : IsClosed S) {fSeq : ℕ → X → ℝ} {f : X → ℝ}
    (hnest : IsEpigraphicallyNested
      (fun i x ↦ (fSeq i x : EReal) + Optimization.erealIndicator S x)
      (fun x ↦ (f x : EReal) + Optimization.erealIndicator S x))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0))
    {ySeq : ℕ → X} {xBar : X} (hyMem : ∀ i, ySeq i ∈ S)
    (hyTend : Tendsto ySeq atTop (nhds xBar))
    (hmin : ∀ i, IsEpsMinimizer
      (fun x ↦ (fSeq i x : EReal) + Optimization.erealIndicator S x) (ε i) (ySeq i))
    (hval : Tendsto (fun i ↦ fSeq i (ySeq i)) atTop (nhds (f xBar))) :
    xBar ∈ S ∧ IsMinOn f S xBar := by
  have hxBar : xBar ∈ S := hS.mem_of_tendsto hyTend (Eventually.of_forall hyMem)
  exact ⟨hxBar,
    isMinOn_of_isEpigraphicallyNested_add_erealIndicator hnest hxBar hε hyMem hmin hval⟩

end EpiConvergence

/-! ### Separation and Non-Vacuity Witnesses -/

section Witnesses

/-- There exist continuous real functions `fSeq : ℕ → ℝ → ℝ` and a non-constant continuous
limit `f : ℝ → ℝ` such that `fSeq k x → f x` pointwise everywhere on `ℝ` and `fSeq` is
epigraphically nested toward `f`, yet `fSeq` does not epi-converge to `f`. -/
theorem exists_isEpigraphicallyNested_not_epiConverges :
    ∃ (fSeq : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ k, Continuous (fSeq k)) ∧ Continuous f ∧ f 0 ≠ f 1 ∧
      (∀ x : ℝ, Tendsto (fun k ↦ fSeq k x) atTop (nhds (f x))) ∧
      IsEpigraphicallyNested (fun k x ↦ (fSeq k x : EReal)) (fun x ↦ (f x : EReal)) ∧
      ¬ EpiConverges (fun k x ↦ (fSeq k x : EReal)) (fun x ↦ (f x : EReal)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let fSeq : ℕ → ℝ → ℝ := fun k x ↦
    x ^ 2 - max 0 (1 - 2 * ((k : ℝ) + 1) * |x - 1 / ((k : ℝ) + 1)|)
  have hfCont : Continuous f := by fun_prop
  have hfSeqCont : ∀ k, Continuous (fSeq k) := fun k ↦
    (continuous_pow 2).sub (continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs)))
  have hpt : ∀ x : ℝ, Tendsto (fun k ↦ fSeq k x) atTop (nhds (f x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ≤ 0
    · refine Eventually.of_forall fun k ↦ ?_
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have habs : 1 / ((k : ℝ) + 1) ≤ |x - 1 / ((k : ℝ) + 1)| := by
        rw [abs_of_neg (by linarith)]
        linarith
      have hmul : (2 : ℝ) ≤ 2 * ((k : ℝ) + 1) * |x - 1 / ((k : ℝ) + 1)| := by
        calc (2 : ℝ) = 2 * ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp
          _ ≤ 2 * ((k : ℝ) + 1) * |x - 1 / ((k : ℝ) + 1)| := by gcongr
      have hmax : max (0 : ℝ) (1 - 2 * ((k : ℝ) + 1) * |x - 1 / ((k : ℝ) + 1)|) = 0 :=
        max_eq_left (by linarith)
      dsimp only [fSeq, f]
      rw [hmax, sub_zero]
    · push Not at hx
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hev1 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ x / 2 :=
        (hinv.eventually (gt_mem_nhds (half_pos hx))).mono fun _ hk ↦ hk.le
      have hev2 : ∀ᶠ k : ℕ in atTop, 1 / x ≤ (k : ℝ) + 1 :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop (1 / x)
      filter_upwards [hev1, hev2] with k hk1 hk2
      have habs : x / 2 ≤ |x - 1 / ((k : ℝ) + 1)| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hmul : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) * |x - 1 / ((k : ℝ) + 1)| := by
        calc (1 : ℝ) = (1 / x) * x := by field_simp
          _ ≤ ((k : ℝ) + 1) * x := by gcongr
          _ = 2 * ((k : ℝ) + 1) * (x / 2) := by ring
          _ ≤ 2 * ((k : ℝ) + 1) * |x - 1 / ((k : ℝ) + 1)| := by gcongr
      have hmax : max (0 : ℝ) (1 - 2 * ((k : ℝ) + 1) * |x - 1 / ((k : ℝ) + 1)|) = 0 :=
        max_eq_left (by linarith)
      dsimp only [fSeq, f]
      rw [hmax, sub_zero]
  have hnest : IsEpigraphicallyNested (fun k x ↦ (fSeq k x : EReal)) (fun x ↦ (f x : EReal)) :=
    isEpigraphicallyNested_of_tendsto_pointwise (fun _ ↦ EReal.coe_ne_bot _)
      fun x ↦ (continuous_coe_real_ereal.tendsto (f x)).comp (hpt x)
  have hnot_epi : ¬ EpiConverges (fun k x ↦ (fSeq k x : EReal)) (fun x ↦ (f x : EReal)) := by
    intro hepi
    let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hu : Tendsto u atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hliminf := (seqOuterLimit_epigraph_subset_iff.1 hepi.1) 0 u hu
    have hval : ∀ k, fSeq k (u k) = (u k) ^ 2 - 1 := by
      intro k
      simp [fSeq, u]
    have hvalTend : Tendsto (fun k ↦ (fSeq k (u k) : EReal)) atTop (nhds ((-1 : ℝ) : EReal)) := by
      have hreal : Tendsto (fun k ↦ fSeq k (u k)) atTop (nhds (-1 : ℝ)) := by
        simp only [hval]
        simpa using (hu.pow 2).sub tendsto_const_nhds
      exact (continuous_coe_real_ereal.tendsto (-1)).comp hreal
    rw [hvalTend.liminf_eq] at hliminf
    have hf0 : f 0 = 0 := by norm_num [f]
    rw [hf0, EReal.coe_le_coe_iff] at hliminf
    linarith
  exact ⟨fSeq, f, hfSeqCont, hfCont, by norm_num [f], hpt, hnest, hnot_epi⟩

/-- Non-vacuity witness for full epi-convergence: the moving quadratics
`fSeq k x = (x - 1 / (k + 1)) ^ 2` epi-converge on `ℝ` to the non-constant quadratic
`f x = x ^ 2`. -/
theorem exists_continuous_epiConverges :
    ∃ (fSeq : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ k, Continuous (fSeq k)) ∧ Continuous f ∧ f 0 ≠ f 1 ∧
      EpiConverges (fun k x ↦ (fSeq k x : EReal)) (fun x ↦ (f x : EReal)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let fSeq : ℕ → ℝ → ℝ := fun k x ↦ (x - 1 / ((k : ℝ) + 1)) ^ 2
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hjoint : ∀ {x : ℝ} {u : ℕ → ℝ}, Tendsto u atTop (nhds x) →
      Tendsto (fun k ↦ (fSeq k (u k) : EReal)) atTop (nhds (f x : EReal)) := by
    intro x u hu
    have hreal : Tendsto (fun k ↦ fSeq k (u k)) atTop (nhds (f x)) := by
      simpa [fSeq, f] using (hu.sub hinv).pow 2
    exact (continuous_coe_real_ereal.tendsto (f x)).comp hreal
  refine ⟨fSeq, f, fun k ↦ ((continuous_id.sub continuous_const).pow 2), by fun_prop,
    by norm_num [f], (epiConverges_iff_tendstoGamma fun _ ↦ EReal.coe_ne_bot _).2 ?_⟩
  exact ⟨fun x u hu ↦ (hjoint hu).liminf_eq.ge,
    fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, (hjoint tendsto_const_nhds).limsup_eq.le⟩⟩

end Witnesses

end VariationalAnalysis
