/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Analysis.Variational.MoscoConvergence
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Order.Filter.AtTopBot

/-!
# Kuratowski–Painlevé Epigraphical Convergence and Prox-Regular Bridges

This module establishes four foundational bridges of Rockafellar–Wets variational analysis and
Clarke–Mordukhovich nonsmooth calculus across `PaperLib` and `TauCeti`:

1. **Kuratowski–Painlevé convergence and epigraphical equivalence**:
   `VariationalAnalysis.IsKuratowskiPainleveConvergent`, its closedness/subsequence/constant-set
   API, sequential/subsequential epigraph limit lemmas (`mem_seqSetLiminf_epigraphSet_iff`,
   `mem_seqSetLimsup_epigraphSet_iff`), and the Rockafellar–Wets Theorem 7.2 equivalence
   `tendstoGamma_iff_kuratowski_epigraph` handling finite, `+∞`, and `-∞` values.
2. **Eventual level-boundedness, minimizer convergence, and Moreau epi-convergence**:
   `VariationalAnalysis.IsEventuallyLevelBounded`, Rockafellar–Wets Theorem 7.33
   (`tendsto_iInf_of_tendstoGamma_isEventuallyLevelBounded`,
   `exists_isMinOn_of_tendstoGamma_isEventuallyLevelBounded`,
   `clusterPoint_epsMinimizer_isMinimizer`), monotone/antitone lower semicontinuous
   epi-convergence (`tendstoGamma_of_monotone_lsc`, `tendstoGamma_of_antitone_lsc`), and
   vanishing-parameter epi-convergence of high-order and quadratic Moreau–Yosida envelopes
   (`tendstoGamma_highOrderMoreauEnv`, `tendstoGamma_moreauYosida`).
3. **Clarke bridges and prox-regular subdifferential coincidences**:
   exact agreement of `VariationalAnalysis.clarkeDirDeriv`/`clarkeSubdiff` with
   `TauCeti.clarkeDirDeriv`/`clarkeSubdiff`, Fermat optimality and quadratic lower-support
   characterizations of `IsProxRegularAt`/`IsProxRegularAtFor` (`isProxRegularAt_fermat`,
   `isProxRegularAtFor_iff_frechet`, `isProxRegularAtFor_iff_isMinOn_quadratic`), and
   three-way / four-way coincidence of Fréchet, Mordukhovich, extended-real Clarke, and Clarke
   subdifferentials (`clarke_limiting_proxRegular_eq`, `isProxRegularAt_subdiff_eq`).
4. **Nontrivial and sharpness witnesses**:
   epigraphical Kuratowski–Painlevé convergence for `n * x^2 → χ_{0}` (which is eventually
   level-bounded without equicoercivity), four-way subdifferential coincidence for `‖·‖` on `ℝ²`,
   failure of `⨅ F n → ⨅ f` without eventual level-boundedness, and strict separation
   `∅ ⊂ {-1, 1} ⊂ [-1, 1]` for `-|x|` at `0`.

## Main declarations

- `VariationalAnalysis.IsKuratowskiPainleveConvergent`,
  `VariationalAnalysis.mem_seqSetLiminf_epigraphSet_iff`,
  `VariationalAnalysis.mem_seqSetLimsup_epigraphSet_iff`,
  `VariationalAnalysis.tendstoGamma_iff_kuratowski_epigraph`.
- `VariationalAnalysis.IsEventuallyLevelBounded`,
  `VariationalAnalysis.tendsto_iInf_of_tendstoGamma_isEventuallyLevelBounded`,
  `VariationalAnalysis.exists_isMinOn_of_tendstoGamma_isEventuallyLevelBounded`,
  `VariationalAnalysis.clusterPoint_epsMinimizer_isMinimizer`,
  `VariationalAnalysis.tendstoGamma_of_monotone_lsc`,
  `VariationalAnalysis.tendstoGamma_highOrderMoreauEnv`,
  `VariationalAnalysis.tendstoGamma_moreauYosida`.
- `VariationalAnalysis.variationalClarkeDirDeriv_eq_tauCeti`,
  `VariationalAnalysis.variationalClarkeSubdiff_eq_tauCeti`,
  `VariationalAnalysis.isProxRegularAt_fermat`,
  `VariationalAnalysis.isProxRegularAtFor_iff_frechet`,
  `VariationalAnalysis.clarke_limiting_proxRegular_eq`,
  `VariationalAnalysis.isProxRegularAt_subdiff_eq`.
- `VariationalAnalysis.witness_epi_kuratowski_real`,
  `VariationalAnalysis.witness_proxRegular_subdiff_coincidence`,
  `VariationalAnalysis.sharpness_epi_without_levelBounded`,
  `VariationalAnalysis.sharpness_nonProxRegular_subdiff_strict`.
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace Pointwise

namespace VariationalAnalysis

/-! ### Section 1: Kuratowski–Painlevé Convergence and Epigraphical Equivalence -/

section KuratowskiPainleve

variable {X : Type*} [TopologicalSpace X]

/-- A sequence of sets `S : ℕ → Set X` converges in the Kuratowski–Painlevé sense to `S₀ : Set X`
if `TopologicalSpace.seqSetLimsup S ⊆ S₀` and `S₀ ⊆ TopologicalSpace.seqSetLiminf S`. -/
def IsKuratowskiPainleveConvergent (S : ℕ → Set X) (S₀ : Set X) : Prop :=
  TopologicalSpace.seqSetLimsup S ⊆ S₀ ∧ S₀ ⊆ TopologicalSpace.seqSetLiminf S

/-- Definitional unfolding of `VariationalAnalysis.IsKuratowskiPainleveConvergent`. -/
theorem isKuratowskiPainleveConvergent_def (S : ℕ → Set X) (S₀ : Set X) :
    IsKuratowskiPainleveConvergent S S₀ =
      (TopologicalSpace.seqSetLimsup S ⊆ S₀ ∧ S₀ ⊆ TopologicalSpace.seqSetLiminf S) := (rfl)

/-- Logical characterization of `VariationalAnalysis.IsKuratowskiPainleveConvergent`. -/
@[simp, grind =]
theorem isKuratowskiPainleveConvergent_iff {S : ℕ → Set X} {S₀ : Set X} :
    IsKuratowskiPainleveConvergent S S₀ ↔
      TopologicalSpace.seqSetLimsup S ⊆ S₀ ∧ S₀ ⊆ TopologicalSpace.seqSetLiminf S := Iff.rfl

/-- Kuratowski–Painlevé convergence holds if and only if both `seqSetLiminf` and `seqSetLimsup`
equal `S₀`. -/
theorem isKuratowskiPainleveConvergent_iff_eq {S : ℕ → Set X} {S₀ : Set X} :
    IsKuratowskiPainleveConvergent S S₀ ↔
      TopologicalSpace.seqSetLiminf S = S₀ ∧ TopologicalSpace.seqSetLimsup S = S₀ := by
  rw [isKuratowskiPainleveConvergent_iff]
  refine ⟨fun ⟨hsup, hinf⟩ ↦ ?_, fun ⟨hinf, hsup⟩ ↦ ⟨hsup.subset, hinf.symm.subset⟩⟩
  have hsub := TopologicalSpace.seqSetLiminf_subset_seqSetLimsup S
  exact ⟨Subset.antisymm (hsub.trans hsup) hinf, Subset.antisymm hsup (hinf.trans hsub)⟩

/-- If `S` converges in the Kuratowski–Painlevé sense to `S₀`, then `seqSetLiminf S = S₀`. -/
theorem IsKuratowskiPainleveConvergent.seqSetLiminf_eq {S : ℕ → Set X} {S₀ : Set X}
    (h : IsKuratowskiPainleveConvergent S S₀) : TopologicalSpace.seqSetLiminf S = S₀ :=
  (isKuratowskiPainleveConvergent_iff_eq.1 h).1

/-- If `S` converges in the Kuratowski–Painlevé sense to `S₀`, then `seqSetLimsup S = S₀`. -/
theorem IsKuratowskiPainleveConvergent.seqSetLimsup_eq {S : ℕ → Set X} {S₀ : Set X}
    (h : IsKuratowskiPainleveConvergent S S₀) : TopologicalSpace.seqSetLimsup S = S₀ :=
  (isKuratowskiPainleveConvergent_iff_eq.1 h).2

/-- Any Kuratowski–Painlevé limit set `S₀` is closed. -/
theorem isClosed_of_isKuratowskiPainleveConvergent {S : ℕ → Set X} {S₀ : Set X}
    (h : IsKuratowskiPainleveConvergent S S₀) : IsClosed S₀ := by
  rw [← h.seqSetLiminf_eq]
  exact TopologicalSpace.isClosed_seqSetLiminf S

/-- Kuratowski–Painlevé convergence passes to arbitrary reindexings tending to infinity. -/
theorem IsKuratowskiPainleveConvergent.comp {S : ℕ → Set X} {S₀ : Set X}
    (h : IsKuratowskiPainleveConvergent S S₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsKuratowskiPainleveConvergent (fun k ↦ S (φ k)) S₀ := by
  rw [isKuratowskiPainleveConvergent_iff] at h ⊢
  refine ⟨fun x hx ↦ h.1 ?_, fun x hx ↦ ?_⟩
  · rw [TopologicalSpace.mem_seqSetLimsup_iff] at hx ⊢
    intro U hU
    rw [frequently_atTop]
    intro N
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hφ.eventually_ge_atTop N)
    obtain ⟨k, hk, hne⟩ := frequently_atTop.1 (hx U hU) K
    exact ⟨φ k, hK k hk, hne⟩
  · rw [TopologicalSpace.mem_seqSetLiminf_iff]
    intro U hU
    exact hφ.eventually (TopologicalSpace.mem_seqSetLiminf_iff.1 (h.2 hx) U hU)

/-- A constant sequence `fun _ ↦ A` converges in the Kuratowski–Painlevé sense to `A` if and only
if `A` is closed. -/
theorem isKuratowskiPainleveConvergent_const_iff (A : Set X) :
    IsKuratowskiPainleveConvergent (fun _ : ℕ ↦ A) A ↔ IsClosed A := by
  rw [isKuratowskiPainleveConvergent_iff, TopologicalSpace.seqSetLiminf_const,
    TopologicalSpace.seqSetLimsup_const]
  exact ⟨fun h ↦ closure_eq_iff_isClosed.1 (Subset.antisymm h.1 h.2),
    fun h ↦ ⟨h.closure_eq.subset, subset_closure⟩⟩

end KuratowskiPainleve

section EpigraphicalEquivalence

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

private noncomputable def epiHeightClamp (z : EReal) (r : ℝ) : ℝ :=
  by classical exact if z = ⊥ ∨ z = ⊤ then r else max r z.toReal

private lemma le_epiHeightClamp (z : EReal) (r : ℝ) : r ≤ epiHeightClamp z r := by
  classical
  dsimp only [epiHeightClamp]
  split_ifs
  · exact le_rfl
  · exact le_max_left r z.toReal

private lemma epiHeightClamp_lt_of_lt {z : EReal} {r b : ℝ} (hrb : r < b)
    (hz : z < (b : EReal)) : epiHeightClamp z r < b := by
  classical
  dsimp only [epiHeightClamp]
  split_ifs with h
  · exact hrb
  · push Not at h
    have hz_real : z.toReal < b := by
      rwa [← EReal.coe_toReal h.2 h.1, EReal.coe_lt_coe_iff] at hz
    exact max_lt hrb hz_real

private lemma le_coe_epiHeightClamp_of_ne_top {z : EReal} {r : ℝ} (hz : z ≠ ⊤) :
    z ≤ (epiHeightClamp z r : EReal) := by
  classical
  dsimp only [epiHeightClamp]
  split_ifs with h
  · rcases h with rfl | htop
    · exact bot_le
    · exact absurd htop hz
  · push Not at h
    conv_lhs => rw [← EReal.coe_toReal h.2 h.1]
    exact EReal.coe_le_coe_iff.2 (le_max_right r z.toReal)

private lemma tendsto_epiHeightClamp_of_limsup_le {g : ℕ → EReal} {r : ℝ}
    (hlim : Filter.limsup g atTop ≤ (r : EReal)) :
    Tendsto (fun n ↦ epiHeightClamp (g n) r) atTop (𝓝 r) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : Filter.limsup g atTop < ((r + ε : ℝ) : EReal) :=
    hlim.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlo : r ≤ epiHeightClamp (g n) r := le_epiHeightClamp (g n) r
  have hhi : epiHeightClamp (g n) r < r + ε :=
    epiHeightClamp_lt_of_lt (by linarith) (hN n hn)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Sequential epigraph characterization of `TopologicalSpace.seqSetLiminf` in a first-countable
space (Rockafellar–Wets Theorem 7.2). -/
theorem mem_seqSetLiminf_epigraphSet_iff {F : ℕ → X → EReal} {x : X} {r : ℝ} :
    (x, r) ∈ TopologicalSpace.seqSetLiminf (fun n ↦ epigraphSet (F n)) ↔
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧
        Filter.limsup (fun n ↦ F n (u n)) atTop ≤ (r : EReal) := by
  constructor
  · intro hx
    obtain ⟨p, hp_lim, hp_mem⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 hx
    refine ⟨fun n ↦ (p n).1, (continuous_fst.tendsto (x, r)).comp hp_lim, ?_⟩
    have hs_lim : Tendsto (fun n ↦ ((p n).2 : EReal)) atTop (𝓝 (r : EReal)) :=
      (continuous_coe_real_ereal.tendsto r).comp ((continuous_snd.tendsto (x, r)).comp hp_lim)
    calc Filter.limsup (fun n ↦ F n (p n).1) atTop
        ≤ Filter.limsup (fun n ↦ ((p n).2 : EReal)) atTop :=
          limsup_le_limsup (hp_mem.mono fun n hn ↦ mem_epigraphSet_iff.1 hn)
      _ = (r : EReal) := hs_lim.limsup_eq
  · rintro ⟨u, hu, hlim⟩
    let s : ℕ → ℝ := fun n ↦ epiHeightClamp (F n (u n)) r
    have hs_lim : Tendsto s atTop (𝓝 r) := tendsto_epiHeightClamp_of_limsup_le hlim
    have hev_top : ∀ᶠ n in atTop, F n (u n) < ((r + 1 : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt (hlim.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
    refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
      ⟨fun n ↦ (u n, s n), hu.prodMk_nhds hs_lim, ?_⟩
    filter_upwards [hev_top] with n hn
    rw [mem_epigraphSet_iff]
    exact le_coe_epiHeightClamp_of_ne_top hn.ne_top

/-- Subsequential epigraph characterization of `TopologicalSpace.seqSetLimsup` in a
first-countable space (Rockafellar–Wets Theorem 7.2). -/
theorem mem_seqSetLimsup_epigraphSet_iff {F : ℕ → X → EReal} {x : X} {r : ℝ} :
    (x, r) ∈ TopologicalSpace.seqSetLimsup (fun n ↦ epigraphSet (F n)) ↔
      ∃ (φ : ℕ → ℕ) (u : ℕ → X),
        StrictMono φ ∧ Tendsto u atTop (𝓝 x) ∧
          Filter.liminf (fun k ↦ F (φ k) (u k)) atTop ≤ (r : EReal) := by
  constructor
  · intro hx
    obtain ⟨φ, p, hφ, hp_lim, hp_mem⟩ :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hx
    refine ⟨φ, fun k ↦ (p k).1, hφ, (continuous_fst.tendsto (x, r)).comp hp_lim, ?_⟩
    have hs_lim : Tendsto (fun k ↦ ((p k).2 : EReal)) atTop (𝓝 (r : EReal)) :=
      (continuous_coe_real_ereal.tendsto r).comp ((continuous_snd.tendsto (x, r)).comp hp_lim)
    calc Filter.liminf (fun k ↦ F (φ k) (p k).1) atTop
        ≤ Filter.liminf (fun k ↦ ((p k).2 : EReal)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦ mem_epigraphSet_iff.1 (hp_mem k))
      _ = (r : EReal) := hs_lim.liminf_eq
  · rintro ⟨φ, u, hφ, hu, hlim⟩
    have hfreq : ∀ m : ℕ, ∃ᶠ k in atTop,
        F (φ k) (u k) < ((r + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := fun m ↦
      frequently_lt_of_liminf_lt (by isBoundedDefault)
        (hlim.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r (by positivity))))
    obtain ⟨ψ, hψ, hψ_lt⟩ := Filter.extraction_forall_of_frequently hfreq
    let s : ℕ → ℝ := fun m ↦ epiHeightClamp (F (φ (ψ m)) (u (ψ m))) r
    have hs_lim : Tendsto s atTop (𝓝 r) := by
      have hhi : Tendsto (fun m : ℕ ↦ r + 1 / ((m : ℝ) + 1)) atTop (𝓝 r) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun m ↦ le_epiHeightClamp _ r)
        (fun m ↦ (epiHeightClamp_lt_of_lt (lt_add_of_pos_right r (by positivity))
          (hψ_lt m)).le)
    refine TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
      ⟨φ ∘ ψ, fun m ↦ (u (ψ m), s m), hφ.comp hψ,
        (hu.comp hψ.tendsto_atTop).prodMk_nhds hs_lim, fun m ↦ ?_⟩
    rw [mem_epigraphSet_iff]
    exact le_coe_epiHeightClamp_of_ne_top (hψ_lt m).ne_top

/-- **Rockafellar–Wets Theorem 7.2**: on a first-countable topological space, Γ-convergence of
`F : ℕ → X → EReal` to `f : X → EReal` is equivalent to Kuratowski–Painlevé convergence of the
epigraphs `epigraphSet (F n)` to `epigraphSet f` in `X × ℝ`. -/
theorem tendstoGamma_iff_kuratowski_epigraph {F : ℕ → X → EReal} {f : X → EReal} :
    TauCeti.TendstoGamma F f ↔
      IsKuratowskiPainleveConvergent (fun n ↦ epigraphSet (F n)) (epigraphSet f) := by
  constructor
  · intro hG
    rw [isKuratowskiPainleveConvergent_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, r⟩ hmem
      obtain ⟨φ, u, hφ, hu, hlim⟩ := mem_seqSetLimsup_epigraphSet_iff.1 hmem
      rw [mem_epigraphSet_iff]
      exact ((hG.comp hφ.tendsto_atTop).le_liminf hu).trans hlim
    · rintro ⟨x, r⟩ hmem
      rw [mem_epigraphSet_iff] at hmem
      obtain ⟨u, hu, hlim⟩ := hG.exists_tendsto_limsup_le x
      exact mem_seqSetLiminf_epigraphSet_iff.2 ⟨u, hu, hlim.trans hmem⟩
  · intro hKP
    rw [isKuratowskiPainleveConvergent_iff] at hKP
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
    · by_contra! hlt
      obtain ⟨r, hlim_r, hr_f⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have hmem : (x, r) ∈ TopologicalSpace.seqSetLimsup (fun n ↦ epigraphSet (F n)) :=
        mem_seqSetLimsup_epigraphSet_iff.2 ⟨id, u, strictMono_id, hu, hlim_r.le⟩
      have hepi : (x, r) ∈ epigraphSet f := hKP.1 hmem
      rw [mem_epigraphSet_iff] at hepi
      exact hr_f.not_ge hepi
    · induction hfx : f x with
      | top => exact ⟨fun _ ↦ x, tendsto_const_nhds, le_top⟩
      | coe r =>
        have hepi : (x, r) ∈ epigraphSet f := by rw [mem_epigraphSet_iff, hfx]
        exact mem_seqSetLiminf_epigraphSet_iff.1 (hKP.2 hepi)
      | bot =>
        have hex : ∀ k : ℕ, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧
            Filter.limsup (fun n ↦ F n (u n)) atTop ≤ ((-(k : ℝ) : ℝ) : EReal) := fun k ↦
          mem_seqSetLiminf_epigraphSet_iff.1
            (hKP.2 (by rw [mem_epigraphSet_iff, hfx]; exact bot_le))
        choose u hu_lim hu_sup using hex
        obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
        have hev : ∀ k : ℕ, ∀ᶠ n in atTop,
            u k n ∈ V k ∧ F n (u k n) < ((-(k : ℝ) + 1 : ℝ) : EReal) := fun k ↦
          ((hu_lim k).eventually (hV.mem k)).and
            (eventually_lt_of_limsup_lt
              ((hu_sup k).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))))
        obtain ⟨κ, hκ_lim, hκ_ev⟩ := TauCeti.exists_tendsto_atTop_of_forall_eventually hev
        refine ⟨fun n ↦ u (κ n) n, hV.1.tendsto_right_iff.2 fun j _ ↦ ?_, ?_⟩
        · filter_upwards [hκ_ev, hκ_lim.eventually_ge_atTop j] with n hn hnj
          exact hV.antitone hnj hn.1
        · by_contra! hbot
          obtain ⟨r, _, hr_lim⟩ := EReal.lt_iff_exists_real_btwn.1 hbot
          obtain ⟨K, hK⟩ :=
            eventually_atTop.1 (hκ_lim.eventually_ge_atTop (Nat.ceil (1 - r) + 1))
          have hle_ev : ∀ᶠ n in atTop, F n (u (κ n) n) ≤ (r : EReal) := by
            filter_upwards [hκ_ev, eventually_ge_atTop K] with n hn hnK
            have hceil : 1 - r ≤ ((κ n : ℕ) : ℝ) :=
              (Nat.le_ceil (1 - r)).trans
                (by exact_mod_cast (Nat.le_succ _).trans (hK n hnK))
            exact hn.2.le.trans (EReal.coe_le_coe_iff.2 (by linarith))
          exact hr_lim.not_ge (limsup_le_of_le (by isBoundedDefault) hle_ev)

end EpigraphicalEquivalence

/-! ### Section 2: Eventual Level-Boundedness, Minimizer Convergence & Moreau Epi-Convergence -/

section LevelBoundedness

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A sequence of functionals `F : ℕ → E → EReal` is *eventually level-bounded* (Rockafellar–Wets
Definition 7.31) if every real sublevel set `{x | F n x ≤ α}` is bounded uniformly for all
sufficiently large `n`. -/
def IsEventuallyLevelBounded (F : ℕ → E → EReal) : Prop :=
  ∀ α : ℝ, ∃ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E, F n x ≤ (α : EReal) → ‖x‖ ≤ R

/-- Definitional unfolding of `VariationalAnalysis.IsEventuallyLevelBounded`. -/
theorem isEventuallyLevelBounded_def (F : ℕ → E → EReal) :
    IsEventuallyLevelBounded F =
      (∀ α : ℝ, ∃ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E, F n x ≤ (α : EReal) → ‖x‖ ≤ R) := (rfl)

/-- Logical characterization of `VariationalAnalysis.IsEventuallyLevelBounded`. -/
@[simp, grind =]
theorem isEventuallyLevelBounded_iff {F : ℕ → E → EReal} :
    IsEventuallyLevelBounded F ↔
      ∀ α : ℝ, ∃ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E, F n x ≤ (α : EReal) → ‖x‖ ≤ R := Iff.rfl

/-- Every equicoercive sequence in a seminormed space is eventually level-bounded. -/
theorem isEventuallyLevelBounded_of_equicoercive {F : ℕ → E → EReal}
    (hF : TauCeti.Equicoercive F) : IsEventuallyLevelBounded F := by
  intro α
  obtain ⟨K, hK_comp, hK_sub⟩ := TauCeti.equicoercive_def.1 hF α
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
  refine ⟨R, 0, fun n _ x hx ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hR (hK_sub n x hx)

/-- Every uniformly norm-coercive sequence is eventually level-bounded. -/
theorem isEventuallyLevelBounded_of_isUniformNormCoercive {F : ℕ → E → EReal}
    (hF : TauCeti.IsUniformNormCoercive F) : IsEventuallyLevelBounded F := by
  intro α
  obtain ⟨R, hR⟩ := TauCeti.isUniformNormCoercive_iff.1 hF α
  exact ⟨R, 0, fun n _ x hx ↦ hR n x hx⟩

/-- Pointwise dominance preserves eventual level-boundedness. -/
theorem IsEventuallyLevelBounded.mono {F G : ℕ → E → EReal}
    (hF : IsEventuallyLevelBounded F) (hle : ∀ n x, F n x ≤ G n x) :
    IsEventuallyLevelBounded G := fun α ↦
  let ⟨R, N, hRN⟩ := hF α
  ⟨R, N, fun n hn x hx ↦ hRN n hn x ((hle n x).trans hx)⟩

/-- Eventual level-boundedness passes to arbitrary reindexings tending to infinity. -/
theorem IsEventuallyLevelBounded.comp {F : ℕ → E → EReal}
    (hF : IsEventuallyLevelBounded F) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsEventuallyLevelBounded (fun k ↦ F (φ k)) := by
  intro α
  obtain ⟨R, N, hRN⟩ := hF α
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hφ.eventually_ge_atTop N)
  exact ⟨R, K, fun k hk x hx ↦ hRN (φ k) (hK k hk) x hx⟩

end LevelBoundedness

section MinimizerConvergence

private lemma isLevelBounded_limit_of_tendstoGamma_isEventuallyLevelBounded
    {E : Type*} [SeminormedAddCommGroup E] {F : ℕ → E → EReal} {f : E → EReal}
    (hG : TauCeti.TendstoGamma F f) (hF : IsEventuallyLevelBounded F) (α : ℝ) :
    ∃ R : ℝ, ∀ x : E, f x ≤ (α : EReal) → ‖x‖ ≤ R := by
  obtain ⟨R, N, hRN⟩ := hF (α + 1)
  refine ⟨R, fun x hx ↦ ?_⟩
  obtain ⟨u, hu_lim, hu_sup⟩ := hG.exists_tendsto_limsup_le x
  have hev_lt : ∀ᶠ n in atTop, F n (u n) < ((α + 1 : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt
      (hu_sup.trans_lt (hx.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))))
  have hev_norm : ∀ᶠ n in atTop, ‖u n‖ ≤ R := by
    filter_upwards [hev_lt, eventually_ge_atTop N] with n hn hN
    exact hRN n hN (u n) hn.le
  exact le_of_tendsto (hu_lim.norm) hev_norm

/-- **Rockafellar–Wets Theorem 7.33 (Convergence of Infima)**: on a proper seminormed space
(in particular any finite-dimensional real normed space), if `F` Γ-converges to `f` and `F` is
eventually level-bounded, then `⨅ x, F n x → ⨅ x, f x`. -/
theorem tendsto_iInf_of_tendstoGamma_isEventuallyLevelBounded
    {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {F : ℕ → E → EReal} {f : E → EReal}
    (hG : TauCeti.TendstoGamma F f) (hF : IsEventuallyLevelBounded F) :
    Tendsto (fun n ↦ ⨅ x, F n x) atTop (𝓝 (⨅ x, f x)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ hG.limsup_iInf_le
  by_contra! hlt
  obtain ⟨t, hlim_t, ht_inf⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨R, N, hRN⟩ := hF t
  have hfreq : ∃ᶠ n in atTop, N ≤ n ∧ ∃ y : E, F n y < (t : EReal) :=
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_t).and_eventually
      (eventually_ge_atTop N)).mono fun _ ⟨hlt_inf, hN⟩ ↦ ⟨hN, iInf_lt_iff.1 hlt_inf⟩
  obtain ⟨φ, hφ, hφ_prop⟩ := extraction_of_frequently_atTop hfreq
  choose y hy using fun k ↦ (hφ_prop k).2
  have hy_ball : ∀ k : ℕ, y k ∈ Metric.closedBall (0 : E) R := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hRN (φ k) (hφ_prop k).1 (y k) (hy k).le
  obtain ⟨x₀, _, ψ, hψ, hx₀⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq hy_ball
  have hx₀_le : f x₀ ≤ (t : EReal) :=
    ((hG.comp (hφ.comp hψ).tendsto_atTop).le_liminf hx₀).trans
      ((liminf_le_liminf (Eventually.of_forall fun j ↦ (hy (ψ j)).le)).trans_eq
        (liminf_const (t : EReal)))
  exact ht_inf.not_ge ((iInf_le f x₀).trans hx₀_le)

/-- **Rockafellar–Wets Theorem 7.33 (Existence of Minimizers)**: on a proper seminormed space,
the Γ-limit `f` of an eventually level-bounded sequence `F` attains its global infimum. -/
theorem exists_isMinOn_of_tendstoGamma_isEventuallyLevelBounded
    {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {F : ℕ → E → EReal} {f : E → EReal}
    (hG : TauCeti.TendstoGamma F f) (hF : IsEventuallyLevelBounded F) :
    ∃ x₀ : E, IsMinOn f Set.univ x₀ := by
  by_cases hbot : ∃ x₀ : E, f x₀ = ⊥
  · obtain ⟨x₀, hx₀⟩ := hbot
    exact ⟨x₀, fun y _ ↦ by simp [hx₀]⟩
  push Not at hbot
  by_cases htop : (⨅ x : E, f x) = ⊤
  · refine ⟨0, fun y _ ↦ ?_⟩
    have hfy : f y = ⊤ := eq_top_iff.2 (htop ▸ iInf_le f y)
    simp [hfy]
  have hlt_top : (⨅ x : E, f x) < ⊤ := lt_top_iff_ne_top.2 htop
  obtain ⟨α, hα⟩ : ∃ α : ℝ, (⨅ x : E, f x) < (α : EReal) := by
    induction hinf : (⨅ x : E, f x) with
    | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
    | top => exact False.elim (htop hinf)
    | coe m => exact ⟨m + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  obtain ⟨x₁, hx₁⟩ := iInf_lt_iff.1 hα
  obtain ⟨R, hR⟩ := isLevelBounded_limit_of_tendstoGamma_isEventuallyLevelBounded hG hF α
  let S : Set E := f ⁻¹' Set.Iic (α : EReal)
  have hS_sub : S ⊆ Metric.closedBall (0 : E) R := fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR y hy
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset
      (hG.lowerSemicontinuous.isClosed_preimage (α : EReal)) hS_sub
  obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
    (hG.lowerSemicontinuous.lowerSemicontinuousOn S).exists_isMinOn ⟨x₁, hx₁.le⟩ hS_comp
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ S
  · exact hx₀_min hy
  · change ¬ f y ≤ (α : EReal) at hy
    exact (hx₀_min (hx₁.le : x₁ ∈ S)).trans (hx₁.le.trans (not_le.1 hy).le)

/-- **Rockafellar–Wets Theorem 7.33 (Cluster Points of ε-Minimizers)**: on any topological space
`X`, if `F` Γ-converges to `f`, `ε n → 0`, `x n` is an `ε n`-minimizer of `F n`, and `x (φ k) → x₀`
along a reindexing `φ k → ∞`, then `x₀` globally minimizes `f` and `F (φ k) (x (φ k)) → f x₀`. -/
theorem clusterPoint_epsMinimizer_isMinimizer {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → EReal} {f : X → EReal} (hG : TauCeti.TendstoGamma F f)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {x : ℕ → X} (hx : ∀ n, F n (x n) ≤ (⨅ y, F n y) + (ε n : EReal))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {x₀ : X}
    (hx₀ : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 x₀)) :
    IsMinOn f Set.univ x₀ ∧ Tendsto (fun k ↦ F (φ k) (x (φ k))) atTop (𝓝 (f x₀)) := by
  have hG_sub := hG.comp hφ
  have hε_ereal : Tendsto (fun k ↦ (ε (φ k) : EReal)) atTop (𝓝 (0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp (hε.comp hφ)
  have hlimsup_le_inf : Filter.limsup (fun k ↦ F (φ k) (x (φ k))) atTop ≤ ⨅ y, f y := by
    calc Filter.limsup (fun k ↦ F (φ k) (x (φ k))) atTop
        ≤ Filter.limsup (fun k ↦ (⨅ y, F (φ k) y) + (ε (φ k) : EReal)) atTop :=
          limsup_le_limsup (Eventually.of_forall fun k ↦ hx (φ k))
      _ ≤ Filter.limsup (fun k ↦ ⨅ y, F (φ k) y) atTop +
            Filter.limsup (fun k ↦ (ε (φ k) : EReal)) atTop :=
          EReal.limsup_add_le
            (.inr (by rw [hε_ereal.limsup_eq]; exact EReal.coe_ne_top 0))
            (.inr (by rw [hε_ereal.limsup_eq]; exact EReal.coe_ne_bot 0))
      _ = Filter.limsup (fun k ↦ ⨅ y, F (φ k) y) atTop := by
          rw [hε_ereal.limsup_eq, add_zero]
      _ ≤ ⨅ y, f y := hG_sub.limsup_iInf_le
  have hliminf_ge : f x₀ ≤ Filter.liminf (fun k ↦ F (φ k) (x (φ k))) atTop :=
    hG_sub.le_liminf hx₀
  have hlim_le : Filter.liminf (fun k ↦ F (φ k) (x (φ k))) atTop ≤
      Filter.limsup (fun k ↦ F (φ k) (x (φ k))) atTop :=
    liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
  refine ⟨fun y _ ↦ ?_, ?_⟩
  · exact hliminf_ge.trans (hlim_le.trans (hlimsup_le_inf.trans (iInf_le f y)))
  · exact tendsto_of_le_liminf_of_limsup_le hliminf_ge (hlimsup_le_inf.trans (iInf_le f x₀))

end MinimizerConvergence

section MonotoneAndMoreauEpi

/-- **Rockafellar–Wets Proposition 7.4(c)**: a pointwise nondecreasing sequence of lower
semicontinuous extended-real functions Γ-converges to its pointwise supremum. -/
theorem tendstoGamma_of_monotone_lsc {X : Type*} [TopologicalSpace X] {F : ℕ → X → EReal}
    (hmono : ∀ n x, F n x ≤ F (n + 1) x) (hlsc : ∀ n, LowerSemicontinuous (F n)) :
    TauCeti.TendstoGamma F (fun x ↦ ⨆ n, F n x) := by
  have hmono_all : ∀ x : X, Monotone (fun n ↦ F n x) := fun x ↦
    monotone_nat_of_le_succ fun n ↦ hmono n x
  refine ⟨fun x u hu ↦ iSup_le fun m ↦ ?_, fun x ↦
    ⟨fun _ ↦ x, tendsto_const_nhds,
      limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ le_iSup (fun n ↦ F n x) n)⟩⟩
  have hm_lim : F m x ≤ Filter.liminf (fun n ↦ F m (u n)) atTop :=
    ((hlsc m).le_liminf x).trans (hu.liminf_le_liminf_comp (u := F m))
  exact hm_lim.trans (liminf_le_liminf
    (eventually_atTop.2 ⟨m, fun n hmn ↦ hmono_all (u n) hmn⟩))

/-- A pointwise nonincreasing sequence of extended-real functions whose pointwise infimum is
lower semicontinuous Γ-converges to that pointwise infimum. -/
theorem tendstoGamma_of_antitone_lsc {X : Type*} [TopologicalSpace X] {F : ℕ → X → EReal}
    (hanti : ∀ n x, F (n + 1) x ≤ F n x)
    (hlsc : LowerSemicontinuous (fun x ↦ ⨅ n, F n x)) :
    TauCeti.TendstoGamma F (fun x ↦ ⨅ n, F n x) := by
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
  · have hf_lim : (⨅ n, F n x) ≤ Filter.liminf (fun k ↦ ⨅ n, F n (u k)) atTop :=
      (hlsc.le_liminf x).trans (hu.liminf_le_liminf_comp (u := fun y ↦ ⨅ n, F n y))
    exact hf_lim.trans (liminf_le_liminf
      (Eventually.of_forall fun k ↦ iInf_le (fun n ↦ F n (u k)) k))
  · have hanti_x : Antitone (fun n ↦ F n x) := antitone_nat_of_succ_le fun n ↦ hanti n x
    exact (tendsto_atTop_iInf hanti_x).limsup_eq.le

private lemma add_norm_rpow_le_two_rpow_mul {E : Type*} [SeminormedAddCommGroup E]
    (u y : E) {p : ℝ} (hp : 1 < p) :
    ‖y‖ ^ p ≤ 2 ^ (p - 1) * (‖u‖ ^ p + ‖u - y‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htri : ‖y‖ ≤ ‖u‖ + ‖u - y‖ := by
    simpa [sub_sub_cancel] using norm_sub_le u (u - y)
  have h1 := Real.rpow_le_rpow (norm_nonneg y) htri hp0.le
  have hconv := (convexOn_rpow hp.le).2 (mem_Ici.2 (norm_nonneg u))
    (mem_Ici.2 (norm_nonneg (u - y))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [← show (‖u‖ + ‖u - y‖) / 2 = 1 / 2 * ‖u‖ + 1 / 2 * ‖u - y‖ by ring,
    Real.div_rpow (add_nonneg (norm_nonneg u) (norm_nonneg (u - y))) (by norm_num : (0 : ℝ) ≤ 2)]
    at hconv
  have h2p : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_le_mul_of_nonneg_left hconv h2p.le
  have hlhs : 2 ^ p * ((‖u‖ + ‖u - y‖) ^ p / 2 ^ p) = (‖u‖ + ‖u - y‖) ^ p := by
    field_simp [h2p.ne']
  have hrhs : 2 ^ p * (1 / 2 * ‖u‖ ^ p + 1 / 2 * ‖u - y‖ ^ p) =
      2 ^ (p - 1) * (‖u‖ ^ p + ‖u - y‖ ^ p) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
  linarith

/-- **High-order Moreau–Yosida epi-convergence**: for any lower semicontinuous, high-order
prox-bounded functional `φ` of order `p > 1` on a seminormed space, the high-order Moreau envelopes
`highOrderMoreauEnv φ p (γ n)` Γ-converge to `φ` whenever `0 < γ n → 0`. -/
theorem tendstoGamma_highOrderMoreauEnv {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → EReal} (hlsc : LowerSemicontinuous φ) {p : ℝ} (hp : 1 < p)
    (hpb : IsHighOrderProxBounded φ p) {γ : ℕ → ℝ} (hγ_pos : ∀ n, 0 < γ n)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun n ↦ highOrderMoreauEnv φ p (γ n)) φ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds,
    limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ highOrderMoreauEnv_le_self φ hp0 x)⟩⟩
  by_contra! hlt
  obtain ⟨α, hlim_α, hα_φ⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨c, hc, b, hminor⟩ := (isHighOrderProxBounded_iff_exists_rpow_lower_bound hp).1 hpb
  let C : ℝ := c * 2 ^ (p - 1) + 1
  have hC_pos : 0 < C := by positivity
  let M : ℝ := ‖x‖ + 1
  have hM_pos : 0 < M := by positivity
  let D : ℝ := max (α - b + c * 2 ^ (p - 1) * M ^ p) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ := M + D ^ (1 / p)
  have hR_nonneg : 0 ≤ R := by positivity
  let A : ℝ := max (α - b + c * R ^ p) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev_u : ∀ᶠ n in atTop, ‖u n‖ ≤ M :=
    (hu.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))).mono fun _ h ↦ h.le
  have hev_γ : ∀ᶠ n in atTop, p * γ n ≤ 1 / C :=
    ((hγ_lim.const_mul p).eventually
      (gt_mem_nhds (by simpa [mul_zero] using one_div_pos.2 hC_pos))).mono fun _ h ↦ h.le
  have hev_all : ∀ k : ℕ, ∃ n ≥ k, ‖u n‖ ≤ M ∧ p * γ n ≤ 1 / C ∧
      p * γ n * A < (1 / ((k : ℝ) + 1)) ^ p ∧
      ∃ y : E, highOrderProxObj φ p (γ n) (u n) y < (α : EReal) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (1 / ((k : ℝ) + 1)) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have hev_k : ∀ᶠ n in atTop, k ≤ n ∧ ‖u n‖ ≤ M ∧ p * γ n ≤ 1 / C ∧
        p * γ n * A < (1 / ((k : ℝ) + 1)) ^ p :=
      (eventually_ge_atTop k).and <| hev_u.and <| hev_γ.and <|
        ((hγ_lim.const_mul p).mul_const A).eventually
          (gt_mem_nhds (by simpa [mul_zero, zero_mul] using hk_pos))
    obtain ⟨n, hne, hnk⟩ :=
      (((frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_α).and_eventually hev_k)).exists
    rw [highOrderMoreauEnv_eq_iInf] at hne
    obtain ⟨y, hy⟩ := iInf_lt_iff.1 hne
    exact ⟨n, hnk.1, hnk.2.1, hnk.2.2.1, hnk.2.2.2, y, hy⟩
  choose n hnk hnu hnγ hnA y hy using hev_all
  have hy_close : ∀ k : ℕ, ‖u (n k) - y k‖ < 1 / ((k : ℝ) + 1) ∧ φ (y k) < (α : EReal) := by
    intro k
    have hyk := hy k
    rw [highOrderProxObj_apply] at hyk
    have hpen_nonneg : 0 ≤ ‖u (n k) - y k‖ ^ p / (p * γ (n k)) :=
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (mul_pos hp0 (hγ_pos (n k))).le
    have hφ_lt : φ (y k) < (α : EReal) :=
      (le_add_of_nonneg_right (EReal.coe_nonneg.2 hpen_nonneg)).trans_lt hyk
    have hlow := (add_le_add (hminor (y k)) (le_rfl :
      ((‖u (n k) - y k‖ ^ p / (p * γ (n k)) : ℝ) : EReal) ≤ _)).trans_lt hyk
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hlow
    have htri_p : ‖y k‖ ^ p ≤ 2 ^ (p - 1) * (M ^ p + ‖u (n k) - y k‖ ^ p) :=
      (add_norm_rpow_le_two_rpow_mul (u (n k)) (y k) hp).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add (Real.rpow_le_rpow (norm_nonneg _) (hnu k) hp0.le) le_rfl)
          (Real.rpow_nonneg two_pos.le _))
    have hinv : C ≤ 1 / (p * γ (n k)) := by
      rw [le_div_iff₀ (mul_pos hp0 (hγ_pos (n k)))]
      calc C * (p * γ (n k)) ≤ C * (1 / C) := mul_le_mul_of_nonneg_left (hnγ k) hC_pos.le
        _ = 1 := mul_one_div_cancel hC_pos.ne'
    have hcoeff : ‖u (n k) - y k‖ ^ p ≤ D := by
      have h1 : C * ‖u (n k) - y k‖ ^ p ≤ ‖u (n k) - y k‖ ^ p / (p * γ (n k)) := by
        rw [div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (norm_nonneg (u (n k) - y k)) p)
      have h2 : c * ‖y k‖ ^ p ≤
          c * 2 ^ (p - 1) * M ^ p + c * 2 ^ (p - 1) * ‖u (n k) - y k‖ ^ p := by
        nlinarith [mul_le_mul_of_nonneg_left htri_p hc]
      have hlt_D : ‖u (n k) - y k‖ ^ p < α - b + c * 2 ^ (p - 1) * M ^ p := by
        dsimp only [C] at h1
        linarith
      exact hlt_D.le.trans (le_max_left _ _)
    have hy_norm : ‖y k‖ ≤ R := by
      have hdiff_le : ‖u (n k) - y k‖ ≤ D ^ (1 / p) := by
        calc ‖u (n k) - y k‖ = (‖u (n k) - y k‖ ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
          _ ≤ D ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hcoeff
                (one_div_pos.2 hp0).le
      calc ‖y k‖ ≤ ‖u (n k)‖ + ‖u (n k) - y k‖ := by
            simpa [sub_sub_cancel] using norm_sub_le (u (n k)) (u (n k) - y k)
        _ ≤ M + D ^ (1 / p) := add_le_add (hnu k) hdiff_le
    have hc_R : c * ‖y k‖ ^ p ≤ c * R ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy_norm hp0.le) hc
    have hpen_lt : ‖u (n k) - y k‖ ^ p / (p * γ (n k)) < A := by
      linarith [le_max_left (α - b + c * R ^ p) 1]
    have hpow_lt : ‖u (n k) - y k‖ ^ p < (1 / ((k : ℝ) + 1)) ^ p :=
      ((div_lt_iff₀ (mul_pos hp0 (hγ_pos (n k)))).1 hpen_lt).trans_le
        (by rw [mul_comm A]; exact (hnA k).le)
    refine ⟨?_, hφ_lt⟩
    by_contra! hge
    exact hpow_lt.not_ge (Real.rpow_le_rpow (by positivity) hge hp0.le)
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    have hun : Tendsto (fun k ↦ u (n k)) atTop (𝓝 x) :=
      hu.comp (tendsto_atTop_mono hnk tendsto_id)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hun ⊢
    have hdiff0 : Tendsto (fun k ↦ ‖u (n k) - y k‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hy_close k).1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hdiff0.add hun)
    calc ‖y k - x‖ = ‖(u (n k) - x) - (u (n k) - y k)‖ := by abel_nf
      _ ≤ ‖u (n k) - y k‖ + ‖u (n k) - x‖ := by
            rw [add_comm]; exact norm_sub_le _ _
  have hev_gt : ∀ᶠ k in atTop, (α : EReal) < φ (y k) :=
    hy_lim.eventually (hlsc x (α : EReal) hα_φ)
  obtain ⟨k, hk⟩ := hev_gt.exists
  exact hk.not_ge (hy_close k).2.le

/-- On any seminormed additive group, for `0 < τ`, the quadratic Moreau–Yosida approximation
`TauCeti.moreauYosida φ τ` agrees with `highOrderMoreauEnv φ 2 (τ : ℝ)`. -/
theorem moreauYosida_eq_highOrderMoreauEnv {E : Type*} [SeminormedAddCommGroup E]
    (φ : E → EReal) {τ : ℝ≥0} (hτ : 0 < τ) :
    TauCeti.moreauYosida φ τ = highOrderMoreauEnv φ 2 (τ : ℝ) := by
  ext x
  rw [TauCeti.moreauYosida_eq_iInf, highOrderMoreauEnv_eq_iInf]
  refine iInf_congr fun y ↦ ?_
  rw [highOrderProxObj_apply, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_eq_norm,
    Real.rpow_two]

/-- **Quadratic Moreau–Yosida epi-convergence**: on any real Hilbert space `H`, for proper, convex,
lower semicontinuous `φ : H → EReal` and `0 < τ n → 0`, `TauCeti.moreauYosida φ (τ n)`
Γ-converges to `φ`. -/
theorem tendstoGamma_moreauYosida {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℕ → ℝ≥0} (hτ_pos : ∀ n, 0 < τ n)
    (hτ_lim : Tendsto (fun n ↦ (τ n : ℝ)) atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun n ↦ TauCeti.moreauYosida φ (τ n)) φ := by
  have hne : TauCeti.moreauYosida φ 1 0 ≠ ⊥ :=
    TauCeti.moreauYosida_ne_bot_of_isProper hφ hconv hlsc one_pos 0
  have hpb : IsHighOrderProxBounded φ 2 := by
    rw [isHighOrderProxBounded_iff]
    refine ⟨1, one_pos, 0, ?_⟩
    rw [← NNReal.coe_one, ← moreauYosida_eq_highOrderMoreauEnv φ one_pos]
    exact bot_lt_iff_ne_bot.2 hne
  have hG := tendstoGamma_highOrderMoreauEnv hlsc one_lt_two hpb
    (fun n ↦ NNReal.coe_pos.2 (hτ_pos n)) hτ_lim
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · simpa only [moreauYosida_eq_highOrderMoreauEnv φ (hτ_pos _)] using hG.le_liminf hu
  · simpa only [moreauYosida_eq_highOrderMoreauEnv φ (hτ_pos _)] using
      hG.exists_tendsto_limsup_le x

end MonotoneAndMoreauEpi

/-! ### Section 3: Prox-Regularity, Fermat Rules, Clarke–Mordukhovich Bridges -/

section ClarkeBridges

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma locallyLipschitzOn_ball_of_isLocallyLipschitzAt
    {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    ∃ r > (0 : ℝ), LocallyLipschitzOn (Metric.ball x r) f := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.1 hf
  let Knn : ℝ≥0 := ⟨K, hK.nonneg⟩
  have hKnn : IsLocallyLipschitzWithAt (Knn : ℝ) f x := hK
  obtain ⟨U, hU, hLip⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hKnn
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr_pos, fun y hy ↦ ⟨Knn, Metric.ball x r, ?_, hLip.mono hr_sub⟩⟩
  exact mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy)

/-- **Clarke directional derivative bridge**: whenever `f : E → ℝ` is locally Lipschitz at `x`,
`VariationalAnalysis.clarkeDirDeriv f x v` agrees with `(TauCeti.clarkeDirDeriv f x v : EReal)`. -/
theorem variationalClarkeDirDeriv_eq_tauCeti {f : E → ℝ} {x v : E}
    (hf : IsLocallyLipschitzAt f x) :
    clarkeDirDeriv f x v = (TauCeti.clarkeDirDeriv f x v : EReal) := by
  obtain ⟨r, hr_pos, hloc⟩ := locallyLipschitzOn_ball_of_isLocallyLipschitzAt hf
  have hle_bd := TauCeti.isBoundedUnder_le_clarkeDirDeriv Metric.isOpen_ball hloc
    (Metric.mem_ball_self hr_pos) v
  have hge_bd := TauCeti.isBoundedUnder_ge_clarkeDirDeriv Metric.isOpen_ball hloc
    (Metric.mem_ball_self hr_pos) v
  rw [clarkeDirDeriv_def, TauCeti.clarkeDirDeriv_def]
  refine le_antisymm ?_ ?_
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro b hb
    have hlt : Filter.limsup (fun p : E × ℝ ↦ (f (p.1 + p.2 • v) - f p.1) / p.2)
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) < b := EReal.coe_lt_coe_iff.1 hb
    have hev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) ≤ (b : EReal) :=
      (Filter.eventually_lt_of_limsup_lt hlt hle_bd).mono fun _ hp ↦
        EReal.coe_le_coe_iff.2 hp.le
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev
  · by_contra! hlt
    obtain ⟨b, hlim_b, hb_coe⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (f (p.1 + p.2 • v) - f p.1) / p.2 ≤ b :=
      (Filter.eventually_lt_of_limsup_lt hlim_b (by isBoundedDefault)).mono fun _ hp ↦
        (EReal.coe_lt_coe_iff.1 hp).le
    have hle_b := Filter.limsup_le_of_le hge_bd.isCoboundedUnder_le hev
    exact hb_coe.not_ge (EReal.coe_le_coe_iff.2 hle_b)

/-- **Clarke subdifferential bridge**: whenever `f : E → ℝ` is locally Lipschitz at `x`,
`VariationalAnalysis.clarkeSubdiff f x` equals `TauCeti.clarkeSubdiff f x`. -/
theorem variationalClarkeSubdiff_eq_tauCeti {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) :
    clarkeSubdiff f x = TauCeti.clarkeSubdiff f x := by
  ext ξ
  simp only [mem_clarkeSubdiff_iff, TauCeti.mem_clarkeSubdiff_iff,
    variationalClarkeDirDeriv_eq_tauCeti hf, EReal.coe_le_coe_iff]

end ClarkeBridges

section MordukhovichClarkeBridges

/-- The limiting subdifferential is always contained in the extended-real Clarke subdifferential. -/
theorem limitingSubdiff_subset_erealClarkeSubdiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (x : E) :
    limitingSubdiff f x ⊆ erealClarkeSubdiff f x := by
  intro ξ hξ
  obtain ⟨hbot, htop, _⟩ := mem_limitingSubdiff_iff.1 hξ
  rw [mem_erealClarkeSubdiff_iff]
  refine ⟨hbot, htop, subset_closure (subset_convexHull ℝ _ ?_)⟩
  exact (mem_limitingSubdiff_iff_epigraphLinear_mem_limitingNormalCone
    (EReal.coe_toReal htop hbot).symm).1 hξ

/-- The Hilbert limiting subdifferential is always contained in `innerErealClarkeSubdiff`. -/
theorem innerLimitingSubdiff_subset_innerErealClarkeSubdiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → EReal) (x : H) :
    innerLimitingSubdiff f x ⊆ innerErealClarkeSubdiff f x := fun _ hg ↦
  mem_innerErealClarkeSubdiff_iff.2
    (limitingSubdiff_subset_erealClarkeSubdiff f x (mem_innerLimitingSubdiff_iff.1 hg))

/-- Fermat's necessary condition: at any local minimum where `f x` is finite, `0` lies in the
Fréchet, Mordukhovich limiting, and extended-real Clarke inner subdifferentials. -/
theorem zero_mem_innerSubdiffs_of_isLocalMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {x : H}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hmin : IsLocalMin f x) :
    (0 : H) ∈ innerFrechetSubdiff f x ∧ (0 : H) ∈ innerLimitingSubdiff f x ∧
      (0 : H) ∈ innerErealClarkeSubdiff f x := by
  have h0F : (0 : H) ∈ innerFrechetSubdiff f x := by
    rw [mem_innerFrechetSubdiff_iff, map_zero]
    exact zero_mem_frechetSubdiff_of_isLocalMin hbot htop hmin
  have h0L : (0 : H) ∈ innerLimitingSubdiff f x :=
    innerFrechetSubdiff_subset_innerLimitingSubdiff f x h0F
  exact ⟨h0F, h0L, innerLimitingSubdiff_subset_innerErealClarkeSubdiff f x h0L⟩

end MordukhovichClarkeBridges

section ProxRegularFermatAndCoincidence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ereal_sub_coe_le_iff_add {a c : ℝ} {z : EReal} :
    ((a - c : ℝ) : EReal) ≤ z ↔ (a : EReal) ≤ z + (c : EReal) := by
  induction z with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_add_coe, le_top]
  | coe y =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add

/-- Any prox-regular subgradient pair `(xBar, vBar)` gives a local hypomonotone quadratic
lower-support bound centered at `xBar`. -/
theorem IsProxRegularAtFor.exists_quadratic_lower_bound {f : H → EReal} {xBar vBar : H}
    (h : IsProxRegularAtFor f xBar vBar) :
    ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x' ∈ Metric.closedBall xBar ε,
      (((f xBar).toReal + ⟪vBar, x' - xBar⟫_ℝ - (r / 2) * ‖x' - xBar‖ ^ 2 : ℝ) : EReal) ≤
        f x' := by
  rcases h with ⟨hlsc, hvBar, ε, hε, r, hr, hquad⟩
  refine ⟨ε, hε, r, hr, fun x' hx' ↦ ?_⟩
  have hxBar_le : f xBar ≤ (((f xBar).toReal + ε : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hlsc.ne_top hlsc.ne_bot]
    exact EReal.coe_le_coe_iff.2 (by linarith)
  exact hquad xBar (Metric.mem_closedBall_self hε.le) x' hx' hxBar_le vBar
    ⟨hvBar, Metric.mem_closedBall_self hε.le⟩

/-- **Tilted local minimization characterization of prox-regularity** (Rockafellar–Wets
Definition 13.27): `IsProxRegularAtFor f xBar vBar` holds if and only if near `(xBar, vBar)`
each `x` with `v ∈ innerLimitingSubdiff f x` locally minimizes the quadratically tilted
functional `x' ↦ f x' + (r / 2) ‖x' - x‖^2 - ⟪v, x' - x⟫` on `Metric.closedBall xBar ε`. -/
theorem isProxRegularAtFor_iff_isMinOn_quadratic {f : H → EReal} {xBar vBar : H} :
    IsProxRegularAtFor f xBar vBar ↔
      IsLocallyLowerSemicontinuousAt f xBar ∧
        vBar ∈ innerLimitingSubdiff f xBar ∧
        ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ),
          ∀ x ∈ Metric.closedBall xBar ε,
            f x ≤ (((f xBar).toReal + ε : ℝ) : EReal) →
              ∀ v ∈ innerLimitingSubdiff f x ∩ Metric.closedBall vBar ε,
                IsMinOn
                  (fun x' ↦ f x' + (((r / 2) * ‖x' - x‖ ^ 2 - ⟪v, x' - x⟫_ℝ : ℝ) : EReal))
                  (Metric.closedBall xBar ε) x := by
  rw [isProxRegularAtFor_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun ε ↦ and_congr_right fun _ ↦
      exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hquad x hx hfx v hv x' hx'
    rw [Set.mem_ofPred_eq]
    have hbot : f x ≠ ⊥ := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
    have htop : f x ≠ ⊤ := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, inner_zero_right, EReal.coe_zero, add_zero]
    rw [← EReal.coe_toReal htop hbot, ← ereal_sub_coe_le_iff_add]
    have hline : ((f x).toReal - ((r / 2) * ‖x' - x‖ ^ 2 - ⟪v, x' - x⟫_ℝ) : ℝ) =
        (f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 := by ring
    rw [hline]
    exact hquad x hx x' hx' hfx v hv
  · intro hmin x hx x' hx' hfx v hv
    have hbot : f x ≠ ⊥ := ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
    have htop : f x ≠ ⊤ := ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
    have hle := hmin x hx hfx v hv hx'
    rw [Set.mem_ofPred_eq] at hle
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, inner_zero_right, EReal.coe_zero, add_zero] at hle
    rw [← EReal.coe_toReal htop hbot, ← ereal_sub_coe_le_iff_add] at hle
    have hline : ((f x).toReal - ((r / 2) * ‖x' - x‖ ^ 2 - ⟪v, x' - x⟫_ℝ) : ℝ) =
        (f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 := by ring
    rwa [← hline]

/-- **Fréchet-only characterization of prox-regularity**: in a complete real inner product space,
`IsProxRegularAtFor f xBar vBar` is equivalent to local lower semicontinuity,
`vBar ∈ innerFrechetSubdiff f xBar`, and the uniform quadratic lower bound over all
`v ∈ innerFrechetSubdiff f x ∩ Metric.closedBall vBar ε`. -/
theorem isProxRegularAtFor_iff_frechet [CompleteSpace H] {f : H → EReal} {xBar vBar : H} :
    IsProxRegularAtFor f xBar vBar ↔
      IsLocallyLowerSemicontinuousAt f xBar ∧
        vBar ∈ innerFrechetSubdiff f xBar ∧
        ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ),
          ∀ x ∈ Metric.closedBall xBar ε, ∀ x' ∈ Metric.closedBall xBar ε,
            f x ≤ (((f xBar).toReal + ε : ℝ) : EReal) →
              ∀ v ∈ innerFrechetSubdiff f x ∩ Metric.closedBall vBar ε,
                (((f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤
                  f x' := by
  constructor
  · intro h
    refine ⟨h.isLocallyLowerSemicontinuousAt, h.mem_innerFrechetSubdiff, ?_⟩
    obtain ⟨_, _, ε, hε, r, hr, hquad⟩ := isProxRegularAtFor_iff.1 h
    exact ⟨ε, hε, r, hr, fun x hx x' hx' hfx v hv ↦
      hquad x hx x' hx' hfx v ⟨innerFrechetSubdiff_subset_innerLimitingSubdiff f x hv.1, hv.2⟩⟩
  · rintro ⟨hlsc, hvBar, ε, hε, r, hr, hquad⟩
    rw [isProxRegularAtFor_iff]
    refine ⟨hlsc, innerFrechetSubdiff_subset_innerLimitingSubdiff f xBar hvBar,
      ε / 2, half_pos hε, r, hr, ?_⟩
    intro x hx x' hx' hfx v hv
    have hx_dist : dist x xBar ≤ ε / 2 := Metric.mem_closedBall.1 hx
    have hx'_ball : x' ∈ Metric.closedBall xBar ε :=
      Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hx').trans (by linarith))
    have hv_dist : dist v vBar ≤ ε / 2 := Metric.mem_closedBall.1 hv.2
    obtain ⟨hbot, htop, u, d, hd_mem, hu, hval, hd⟩ :=
      mem_innerLimitingSubdiff_iff_exists_seq.1 hv.1
    have hfx_real : (f x).toReal ≤ (f xBar).toReal + ε / 2 := by
      conv_lhs at hfx => rw [← EReal.coe_toReal htop hbot]
      exact EReal.coe_le_coe_iff.1 hfx
    have hev_u : ∀ᶠ n in atTop, u n ∈ Metric.closedBall xBar ε :=
      (hu.eventually (Metric.ball_mem_nhds x (half_pos hε))).mono fun n hn ↦
        Metric.mem_closedBall.2 ((dist_triangle (u n) x xBar).trans (by linarith [hn.le]))
    have hev_d : ∀ᶠ n in atTop, d n ∈ Metric.closedBall vBar ε :=
      (hd.eventually (Metric.ball_mem_nhds v (half_pos hε))).mono fun n hn ↦
        Metric.mem_closedBall.2 ((dist_triangle (d n) v vBar).trans (by linarith [hn.le]))
    have hev_f : ∀ᶠ n in atTop, f (u n) ≤ (((f xBar).toReal + ε : ℝ) : EReal) := by
      filter_upwards [hval.eventually (gt_mem_nhds (by linarith : (f x).toReal <
        (f xBar).toReal + ε))] with n hn
      obtain ⟨hnb, hnt, _⟩ := mem_innerFrechetSubdiff_iff_exists_pos.1 (hd_mem n)
      conv_lhs => rw [← EReal.coe_toReal hnt hnb]
      exact EReal.coe_le_coe_iff.2 hn.le
    have hev_le : ∀ᶠ n in atTop,
        (((f (u n)).toReal + ⟪d n, x' - u n⟫_ℝ - (r / 2) * ‖x' - u n‖ ^ 2 : ℝ) : EReal) ≤
          f x' := by
      filter_upwards [hev_u, hev_d, hev_f] with n hnu hnd hnf
      exact hquad (u n) hnu x' hx'_ball hnf (d n) ⟨hd_mem n, hnd⟩
    have hlim : Tendsto
        (fun n ↦ (((f (u n)).toReal + ⟪d n, x' - u n⟫_ℝ -
          (r / 2) * ‖x' - u n‖ ^ 2 : ℝ) : EReal))
        atTop
        (𝓝 (((f x).toReal + ⟪v, x' - x⟫_ℝ - (r / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal)) := by
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      exact (hval.add (hd.inner (tendsto_const_nhds.sub hu))).sub
        (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hu).norm).pow 2))
    exact le_of_tendsto hlim hev_le

/-- **Fermat rule for prox-regular functions**: if `f` is prox-regular at `xBar`, then a local
minimum implies `0 ∈ innerFrechetSubdiff f xBar = innerLimitingSubdiff f xBar ⊆
innerErealClarkeSubdiff f xBar`, and `0 ∈ innerFrechetSubdiff f xBar` holds if and only if
`f + (r / 2) ‖· - xBar‖^2` attains a local minimum at `xBar` on some closed ball. -/
theorem isProxRegularAt_fermat {f : H → EReal} {xBar : H} (hf : IsProxRegularAt f xBar) :
    (IsLocalMin f xBar →
      (0 : H) ∈ innerFrechetSubdiff f xBar ∧
        (0 : H) ∈ innerLimitingSubdiff f xBar ∧
        (0 : H) ∈ innerErealClarkeSubdiff f xBar) ∧
    ((0 : H) ∈ innerFrechetSubdiff f xBar ↔ (0 : H) ∈ innerLimitingSubdiff f xBar) ∧
    ((0 : H) ∈ innerFrechetSubdiff f xBar ↔
      ∃ ε > (0 : ℝ), ∃ r ≥ (0 : ℝ),
        IsMinOn (fun x ↦ f x + (((r / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal))
          (Metric.closedBall xBar ε) xBar) := by
  have hlsc := hf.isLocallyLowerSemicontinuousAt
  refine ⟨fun hmin ↦ zero_mem_innerSubdiffs_of_isLocalMin hlsc.ne_bot hlsc.ne_top hmin, ?_, ?_⟩
  · rw [hf.innerLimitingSubdiff_eq_innerFrechetSubdiff]
  · constructor
    · intro h0F
      have h0L : (0 : H) ∈ innerLimitingSubdiff f xBar :=
        innerFrechetSubdiff_subset_innerLimitingSubdiff f xBar h0F
      obtain ⟨ε, hε, r, hr, hquad⟩ := (hf.for_mem h0L).exists_quadratic_lower_bound
      refine ⟨ε, hε, r, hr, fun x hx ↦ ?_⟩
      rw [Set.mem_ofPred_eq]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, EReal.coe_zero, add_zero]
      rw [← EReal.coe_toReal hlsc.ne_top hlsc.ne_bot, ← ereal_sub_coe_le_iff_add]
      simpa using hquad x hx
    · rintro ⟨ε, hε, r, hr, hmin⟩
      rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨hlsc.ne_bot, hlsc.ne_top, fun η hη ↦ ⟨min ε (2 * η / (r + 1)),
        lt_min hε (div_pos (by positivity) (by linarith)), fun y hy ↦ ?_⟩⟩
      have hy_ball : y ∈ Metric.closedBall xBar ε :=
        Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hy.le.trans (min_le_left _ _))
      have hmin_y := hmin hy_ball
      rw [Set.mem_ofPred_eq] at hmin_y
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, EReal.coe_zero, add_zero] at hmin_y
      rw [← EReal.coe_toReal hlsc.ne_top hlsc.ne_bot, ← ereal_sub_coe_le_iff_add] at hmin_y
      refine le_trans ?_ hmin_y
      rw [EReal.coe_le_coe_iff, inner_zero_left, add_zero]
      have hr_le : r / 2 ≤ (r + 1) / 2 := by linarith
      have hnorm_le : ‖y - xBar‖ ≤ 2 * η / (r + 1) := hy.le.trans (min_le_right _ _)
      have hmul : (r / 2) * ‖y - xBar‖ ≤ η :=
        calc (r / 2) * ‖y - xBar‖
            ≤ ((r + 1) / 2) * (2 * η / (r + 1)) :=
              mul_le_mul hr_le hnorm_le (norm_nonneg _) (by positivity)
          _ = η := by field_simp [show r + 1 ≠ 0 by linarith]
      have hsq : (r / 2) * ‖y - xBar‖ ^ 2 ≤ η * ‖y - xBar‖ := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      linarith

/-- **Three-way subdifferential coincidence for prox-regular epigraphical functions**: on a
finite-dimensional real inner product space, if `f` is prox-regular at `xBar` and
`innerHorizonSubdiff f xBar ⊆ {0}`, then the Fréchet, Mordukhovich limiting, and extended-real
Clarke subdifferentials coincide at `xBar`. -/
theorem clarke_limiting_proxRegular_eq [FiniteDimensional ℝ H] {f : H → EReal} {xBar : H}
    (hf : IsProxRegularAt f xBar) (hhor : innerHorizonSubdiff f xBar ⊆ {0}) :
    innerFrechetSubdiff f xBar = innerLimitingSubdiff f xBar ∧
      innerLimitingSubdiff f xBar = innerErealClarkeSubdiff f xBar := by
  refine ⟨hf.innerLimitingSubdiff_eq_innerFrechetSubdiff.symm, ?_⟩
  rw [innerErealClarkeSubdiff_eq_closure_convexHull_add hf.isLocallyLowerSemicontinuousAt]
  by_cases hne : (innerLimitingSubdiff f xBar).Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    have hneL : (limitingSubdiff f xBar).Nonempty :=
      ⟨innerSL ℝ g₀, mem_innerLimitingSubdiff_iff.1 hg₀⟩
    have h0_hor : (0 : H) ∈ innerHorizonSubdiff f xBar := by
      rw [mem_innerHorizonSubdiff_iff, map_zero]
      exact zero_mem_horizonSubdiff_of_nonempty_limitingSubdiff hneL
    have hhor_eq : innerHorizonSubdiff f xBar = {0} :=
      Subset.antisymm hhor (singleton_subset_iff.2 h0_hor)
    rw [hf.convex_innerLimitingSubdiff.convexHull_eq, hhor_eq, convexHull_singleton]
    have hadd : innerLimitingSubdiff f xBar + ({0} : Set H) = innerLimitingSubdiff f xBar := by
      ext g; simp
    rw [hadd, (isClosed_innerLimitingSubdiff f xBar).closure_eq]
  · rw [not_nonempty_iff_eq_empty.1 hne, convexHull_empty, empty_add, closure_empty]

/-- **Four-way subdifferential coincidence for locally Lipschitz prox-regular functions**: on a
finite-dimensional real inner product space, if `f : H → ℝ` is locally Lipschitz at `xBar` and
prox-regular at `xBar`, then the Fréchet, Mordukhovich limiting, extended-real Clarke, and
Lipschitz Clarke gradient subdifferentials all agree at `xBar`. -/
theorem isProxRegularAt_subdiff_eq [FiniteDimensional ℝ H] {f : H → ℝ} {xBar : H}
    (hf_lip : IsLocallyLipschitzAt f xBar)
    (hf_prox : IsProxRegularAt (fun z ↦ (f z : EReal)) xBar) :
    innerFrechetSubdiff (fun z ↦ (f z : EReal)) xBar =
        innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar ∧
      innerLimitingSubdiff (fun z ↦ (f z : EReal)) xBar =
        innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xBar ∧
      innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xBar = clarkeGradSubdiff f xBar := by
  have h1 := hf_prox.innerLimitingSubdiff_eq_innerFrechetSubdiff.symm
  have h2 := hf_prox.innerLimitingSubdiff_eq_clarkeGradSubdiff hf_lip
  have h3 := innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hf_lip
  exact ⟨h1, h2.trans h3.symm, h3⟩

end ProxRegularFermatAndCoincidence

/-! ### Section 4: Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Concrete epigraphical Kuratowski–Painlevé convergence witness: `F n x = n * x^2`
Γ-converges to `charIndicator {0}` on `ℝ`, its epigraphs converge in the Kuratowski–Painlevé
sense, and `F` is eventually level-bounded without being `TauCeti.Equicoercive`. -/
theorem witness_epi_kuratowski_real :
    TauCeti.TendstoGamma (fun n (x : ℝ) ↦ (((n : ℝ) * x ^ 2 : ℝ) : EReal))
        (charIndicator {(0 : ℝ)}) ∧
      IsKuratowskiPainleveConvergent
        (fun n ↦ epigraphSet (fun x : ℝ ↦ (((n : ℝ) * x ^ 2 : ℝ) : EReal)))
        (epigraphSet (charIndicator {(0 : ℝ)})) ∧
      IsEventuallyLevelBounded (fun n (x : ℝ) ↦ (((n : ℝ) * x ^ 2 : ℝ) : EReal)) ∧
      ¬ TauCeti.Equicoercive (fun n (x : ℝ) ↦ (((n : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  let F : ℕ → ℝ → EReal := fun n x ↦ (((n : ℝ) * x ^ 2 : ℝ) : EReal)
  have hG : TauCeti.TendstoGamma F (charIndicator {(0 : ℝ)}) := by
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x = 0
      · subst hx
        rw [charIndicator_of_mem (mem_singleton 0)]
        exact le_liminf_of_le (by isBoundedDefault)
          (Eventually.of_forall fun n ↦ EReal.coe_nonneg.2 (by positivity))
      · rw [charIndicator_of_notMem (by simpa using hx)]
        refine le_of_forall_lt fun b hb ↦ ?_
        induction b with
        | bot =>
          exact (EReal.bot_lt_coe 0).trans_le (le_liminf_of_le (by isBoundedDefault)
            (Eventually.of_forall fun n ↦ EReal.coe_nonneg.2 (by positivity)))
        | top => exact False.elim (lt_irrefl ⊤ hb)
        | coe r =>
          have hsq : Tendsto (fun n ↦ (u n) ^ 2) atTop (𝓝 (x ^ 2)) := hu.pow 2
          have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
          have hev_sq : ∀ᶠ n in atTop, x ^ 2 / 2 ≤ (u n) ^ 2 :=
            (hsq.eventually (lt_mem_nhds (by linarith : x ^ 2 / 2 < x ^ 2))).mono
              fun _ h ↦ h.le
          obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_sq.and
            ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
              (max 0 ((r + 1) / (x ^ 2 / 2)))))
          have hev_le : ∀ᶠ n in atTop, ((r + 1 : ℝ) : EReal) ≤ F n (u n) := by
            filter_upwards [eventually_ge_atTop N] with n hn
            have hn' := hN n hn
            have hmul : (n : ℝ) * (u n) ^ 2 ≥ ((r + 1) / (x ^ 2 / 2)) * (x ^ 2 / 2) :=
              mul_le_mul ((le_max_right _ _).trans hn'.2) hn'.1 (by positivity)
                (Nat.cast_nonneg n)
            rw [div_mul_cancel₀ _ (by positivity)] at hmul
            exact EReal.coe_le_coe_iff.2 hmul
          exact (EReal.coe_lt_coe_iff.2 (by linarith : r < r + 1)).trans_le
            (le_liminf_of_le (by isBoundedDefault) hev_le)
    · by_cases hx : x = 0
      · subst hx
        refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
        rw [charIndicator_of_mem (mem_singleton 0)]
        exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ by simp [F])
      · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
        rw [charIndicator_of_notMem (by simpa using hx)]
        exact le_top
  have hKP : IsKuratowskiPainleveConvergent (fun n ↦ epigraphSet (F n))
      (epigraphSet (charIndicator {(0 : ℝ)})) :=
    tendstoGamma_iff_kuratowski_epigraph.1 hG
  have hLB : IsEventuallyLevelBounded F := by
    intro α
    refine ⟨Real.sqrt (max α 0), 1, fun n hn x hx ↦ ?_⟩
    have hx_real : (n : ℝ) * x ^ 2 ≤ α := EReal.coe_le_coe_iff.1 hx
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : x ^ 2 ≤ max α 0 := by
      have h1 : x ^ 2 ≤ (n : ℝ) * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) hn1
      exact h1.trans (hx_real.trans (le_max_left α 0))
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hnotEq : ¬ TauCeti.Equicoercive F := by
    intro hEq
    obtain ⟨K, hK_comp, hK_sub⟩ := TauCeti.equicoercive_def.1 hEq 0
    have hK_univ : K = Set.univ := Set.eq_univ_iff_forall.2 fun x ↦
      hK_sub 0 x (by simp [F])
    rw [hK_univ] at hK_comp
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
    have hmem := hR (mem_univ (R + 1))
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_abs_self (R + 1)]
  exact ⟨hG, hKP, hLB, hnotEq⟩

/-- Concrete four-way subdifferential coincidence witness: for `‖·‖` on `EuclideanSpace ℝ (Fin 2)`
at `0`, the function is prox-regular and the Fréchet, Mordukhovich limiting, extended-real Clarke,
and Lipschitz Clarke subdifferentials all agree with `Metric.closedBall 0 1`. -/
theorem witness_proxRegular_subdiff_coincidence :
    IsProxRegularAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ : EReal)) 0 ∧
      innerFrechetSubdiff (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ : EReal)) 0 =
        Metric.closedBall 0 1 ∧
      innerLimitingSubdiff (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ : EReal)) 0 =
        Metric.closedBall 0 1 ∧
      innerErealClarkeSubdiff (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ : EReal)) 0 =
        Metric.closedBall 0 1 ∧
      clarkeGradSubdiff (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0 = Metric.closedBall 0 1 := by
  have hf_prox : IsProxRegularAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ : EReal)) 0 :=
    isProxRegularAt_of_convexOn_continuousOn convexOn_univ_norm continuous_norm.continuousOn
  have hf_lip : IsLocallyLipschitzAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0 :=
    (isLocallyLipschitzWithAt_norm 0).isLocallyLipschitzAt
  obtain ⟨h1, h2, h3⟩ := isProxRegularAt_subdiff_eq hf_lip hf_prox
  have hC : clarkeGradSubdiff (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) 0 =
      Metric.closedBall 0 1 := by
    ext g
    rw [mem_clarkeGradSubdiff_iff_forall_inner_le, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hg
      by_cases hg0 : g = 0
      · simp [hg0]
      · have hnorm_le := hg g
        rw [clarkeDirDeriv_norm_zero, EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq] at hnorm_le
        have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg0
        exact le_of_mul_le_mul_right (by simpa [sq, one_mul] using hnorm_le) hgpos
    · intro hg v
      rw [clarkeDirDeriv_norm_zero, EReal.coe_le_coe_iff]
      calc ⟪g, v⟫_ℝ ≤ ‖g‖ * ‖v‖ := real_inner_le_norm g v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg v)
        _ = ‖v‖ := one_mul ‖v‖
  refine ⟨hf_prox, h1.trans (h2.trans (h3.trans hC)), h2.trans (h3.trans hC), h3.trans hC, hC⟩

/-- **Sharpness witness for Rockafellar–Wets Theorem 7.33**: a continuous tent sequence
`F n x = -max 0 (1 - |x - n|)` Γ-converges to `0` on `ℝ` with `⨅ x, F n x = -1` for all `n`,
whereas `⨅ x, 0 = 0`, showing that `IsEventuallyLevelBounded` cannot be dropped. -/
theorem sharpness_epi_without_levelBounded :
    ∃ F : ℕ → ℝ → EReal,
      (∀ n, LowerSemicontinuous (F n)) ∧
      TauCeti.TendstoGamma F (fun _ : ℝ ↦ (0 : EReal)) ∧
      (∀ n, (⨅ x : ℝ, F n x) = (-1 : EReal)) ∧
      (⨅ _ : ℝ, (0 : EReal)) = 0 ∧
      ¬ Tendsto (fun n ↦ ⨅ x : ℝ, F n x) atTop (𝓝 (⨅ _ : ℝ, (0 : EReal))) ∧
      ¬ IsEventuallyLevelBounded F := by
  let F : ℕ → ℝ → EReal := fun n x ↦ ((-max (0 : ℝ) (1 - |x - (n : ℝ)|) : ℝ) : EReal)
  have hF_lsc : ∀ n, LowerSemicontinuous (F n) := fun n ↦
    (continuous_coe_real_ereal.comp
      ((continuous_const.max
        (continuous_const.sub (continuous_id.sub continuous_const).abs)).neg)).lowerSemicontinuous
  have hF_ev0 : ∀ {x : ℝ} {u : ℕ → ℝ}, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, F n (u n) = 0 := by
    intro x u hu
    have hev_u : ∀ᶠ n in atTop, |u n - x| < 1 := hu.eventually (Metric.ball_mem_nhds x one_pos)
    have hev_n : ∀ᶠ n : ℕ in atTop, |x| + 2 < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (|x| + 2)
    filter_upwards [hev_u, hev_n] with n hnu hnn
    have htri : (n : ℝ) - |u n| ≤ |u n - (n : ℝ)| := by
      calc (n : ℝ) - |u n| ≤ |(n : ℝ)| - |u n| := sub_le_sub_right (le_abs_self _) _
        _ ≤ |((n : ℝ) - u n)| := abs_sub_abs_le_abs_sub _ _
        _ = |u n - (n : ℝ)| := abs_sub_comm _ _
    have hu_bound : |u n| < |x| + 1 := by
      have htri_u : |u n| ≤ |u n - x| + |x| := by
        simpa [sub_add_cancel] using abs_add_le (u n - x) x
      linarith
    have hgt1 : 1 < |u n - (n : ℝ)| := by linarith
    have hmax0 : max (0 : ℝ) (1 - |u n - (n : ℝ)|) = 0 := max_eq_left (by linarith)
    simp [F, hmax0]
  have hG : TauCeti.TendstoGamma F (fun _ : ℝ ↦ (0 : EReal)) := by
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
    · have hlim : Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (0 : EReal)) :=
        tendsto_const_nhds.congr' ((hF_ev0 hu).mono fun _ h ↦ h.symm)
      exact hlim.liminf_eq.ge
    · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
      have hlim : Tendsto (fun n ↦ F n x) atTop (𝓝 (0 : EReal)) :=
        tendsto_const_nhds.congr' ((hF_ev0 tendsto_const_nhds).mono fun _ h ↦ h.symm)
      exact hlim.limsup_eq.le
  have hinf_eq : ∀ n : ℕ, (⨅ x : ℝ, F n x) = (-1 : EReal) := by
    intro n
    refine le_antisymm ?_ ?_
    · calc (⨅ x : ℝ, F n x) ≤ F n (n : ℝ) := iInf_le (fun x ↦ F n x) (n : ℝ)
        _ = (-1 : EReal) := by simp [F]
    · refine le_iInf fun x ↦ EReal.coe_le_coe_iff.2 ?_
      have hle1 : max (0 : ℝ) (1 - |x - (n : ℝ)|) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
      linarith
  have hinf0 : (⨅ _ : ℝ, (0 : EReal)) = 0 := by simp
  have hnot_tend : ¬ Tendsto (fun n ↦ ⨅ x : ℝ, F n x) atTop (𝓝 (⨅ _ : ℝ, (0 : EReal))) := by
    intro h
    simp [hinf_eq, hinf0] at h
  have hnot_LB : ¬ IsEventuallyLevelBounded F := by
    intro hLB
    obtain ⟨R, N, hRN⟩ := hLB (-1)
    let m : ℕ := max N (Nat.ceil (max R 0) + 1)
    have hmN : N ≤ m := le_max_left _ _
    have hmF : F m (m : ℝ) ≤ (-1 : EReal) := by simp [F]
    have hnorm := hRN m hmN (m : ℝ) hmF
    have hceil_nat : Nat.ceil (max R 0) + 1 ≤ m := le_max_right _ _
    have hceil_real : (Nat.ceil (max R 0) : ℝ) + 1 ≤ (m : ℝ) := by
      have : ((Nat.ceil (max R 0) + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hceil_nat
      simpa [Nat.cast_add, Nat.cast_one] using this
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)] at hnorm
    linarith [Nat.le_ceil (max R 0), le_max_left R 0]
  exact ⟨F, hF_lsc, hG, hinf_eq, hinf0, hnot_tend, hnot_LB⟩

/-- **Sharpness witness for subdifferential coincidence and prox-regularity**: for `g x = -|x|`
at `0`, the Fréchet, Mordukhovich limiting, and Clarke subdifferentials strictly separate as
`∅ ⊂ {-1, 1} ⊂ [-1, 1]`, and `g` fails `IsProxRegularAt` at `0`. -/
theorem sharpness_nonProxRegular_subdiff_strict :
    innerFrechetSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 = ∅ ∧
      innerLimitingSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 = ({-1, 1} : Set ℝ) ∧
      innerErealClarkeSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 = Set.Icc (-1 : ℝ) 1 ∧
      clarkeGradSubdiff (fun z : ℝ ↦ -|z|) 0 = Set.Icc (-1 : ℝ) 1 ∧
      innerFrechetSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 ⊂
        innerLimitingSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 ∧
      innerLimitingSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 ⊂
        innerErealClarkeSubdiff (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 ∧
      ¬ IsProxRegularAt (fun z : ℝ ↦ ((-|z| : ℝ) : EReal)) 0 := by
  let g : ℝ → ℝ := fun z ↦ -|z|
  let G : ℝ → EReal := fun z ↦ ((g z : ℝ) : EReal)
  have hF0 : innerFrechetSubdiff G 0 = ∅ := by
    change innerFrechetSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 = ∅
    ext d
    rw [mem_innerFrechetSubdiff_iff, frechetSubdiff_neg_abs_zero]
    simp
  have hF_pos : ∀ {u : ℝ}, 0 < u → (-1 : ℝ) ∈ innerFrechetSubdiff G u := by
    intro u hu
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε _ ↦ ⟨u, hu, fun y hy ↦ ?_⟩⟩
    have hy0 : 0 < y := by
      rw [Real.norm_eq_abs, abs_lt] at hy
      linarith
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    simp only [g, abs_of_pos hu, abs_of_pos hy0, RCLike.inner_apply, conj_trivial]
    have hnonneg : 0 ≤ ε * ‖y - u‖ := mul_nonneg (by positivity) (norm_nonneg _)
    linarith
  have hF_neg : ∀ {u : ℝ}, u < 0 → (1 : ℝ) ∈ innerFrechetSubdiff G u := by
    intro u hu
    rw [mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε _ ↦ ⟨-u, neg_pos.2 hu, fun y hy ↦ ?_⟩⟩
    have hy0 : y < 0 := by
      rw [Real.norm_eq_abs, abs_lt] at hy
      linarith
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
    simp only [g, abs_of_neg hu, abs_of_neg hy0, neg_neg, RCLike.inner_apply, conj_trivial]
    have hnonneg : 0 ≤ ε * ‖y - u‖ := mul_nonneg (by positivity) (norm_nonneg _)
    linarith
  have hF_only : ∀ {u d : ℝ}, d ∈ innerFrechetSubdiff G u → d = -1 ∨ d = 1 := by
    intro u d hd
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · right
      have hd_iff := mem_innerFrechetSubdiff_iff_exists_pos.1 hd
      refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hd_iff.2.2 ε hε
      let t : ℝ := min (-u / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (half_pos hδ)
      have h1 : ‖(u + t) - u‖ < δ := by
        rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos ht_pos]
        linarith [min_le_right (-u / 2) (δ / 2)]
      have h2 : ‖(u - t) - u‖ < δ := by
        rw [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
        linarith [min_le_right (-u / 2) (δ / 2)]
      have hsub1 := EReal.coe_le_coe_iff.1 (hball (u + t) h1)
      have hsub2 := EReal.coe_le_coe_iff.1 (hball (u - t) h2)
      have hu_add : u + t < 0 := by linarith [min_le_left (-u / 2) (δ / 2)]
      have hu_sub : u - t < 0 := by linarith
      simp only [G, g, EReal.toReal_coe, abs_of_neg hu_neg, abs_of_neg hu_add, abs_of_neg hu_sub,
        neg_neg, add_sub_cancel_left, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg,
        abs_of_pos ht_pos, RCLike.inner_apply, conj_trivial] at hsub1 hsub2
      rw [abs_le]
      constructor <;> nlinarith
    · rw [hF0] at hd
      exact False.elim ((mem_empty_iff_false d).1 hd)
    · left
      have hd_iff := mem_innerFrechetSubdiff_iff_exists_pos.1 hd
      refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hd_iff.2.2 ε hε
      let t : ℝ := min (u / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (half_pos hu_pos) (half_pos hδ)
      have h1 : ‖(u + t) - u‖ < δ := by
        rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos ht_pos]
        linarith [min_le_right (u / 2) (δ / 2)]
      have h2 : ‖(u - t) - u‖ < δ := by
        rw [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
        linarith [min_le_right (u / 2) (δ / 2)]
      have hsub1 := EReal.coe_le_coe_iff.1 (hball (u + t) h1)
      have hsub2 := EReal.coe_le_coe_iff.1 (hball (u - t) h2)
      have hu_add : 0 < u + t := by linarith
      have hu_sub : 0 < u - t := by linarith [min_le_left (u / 2) (δ / 2)]
      simp only [G, g, EReal.toReal_coe, abs_of_pos hu_pos, abs_of_pos hu_add, abs_of_pos hu_sub,
        add_sub_cancel_left, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg,
        abs_of_pos ht_pos, RCLike.inner_apply, conj_trivial] at hsub1 hsub2
      rw [abs_le]
      constructor <;> nlinarith
  have hL : innerLimitingSubdiff G 0 = ({-1, 1} : Set ℝ) := by
    refine Subset.antisymm ?_ ?_
    · intro d hd
      obtain ⟨_, _, u, η, hη, _, _, hη_lim⟩ := mem_innerLimitingSubdiff_iff_exists_seq.1 hd
      have hmem : ∀ n, η n ∈ ({-1, 1} : Set ℝ) := fun n ↦ by
        rcases hF_only (hη n) with h | h <;> simp [h]
      have hclosed : IsClosed ({-1, 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
      exact hclosed.mem_of_tendsto hη_lim (Eventually.of_forall hmem)
    · have hG0 : (G 0).toReal = 0 := by simp [G, g]
      have hpos_seq : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦
        div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
      rintro d (rfl | rfl)
      · rw [mem_innerLimitingSubdiff_iff_exists_seq]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
          fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ (-1 : ℝ),
          fun n ↦ hF_pos (hpos_seq n),
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), ?_, tendsto_const_nhds⟩
        have hzero : (fun n : ℕ ↦ (G (1 / ((n : ℝ) + 1))).toReal) =
            fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)) := by
          funext n
          dsimp only [G, g]
          rw [EReal.toReal_coe, abs_of_pos (hpos_seq n)]
        rw [hzero, hG0]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      · rw [mem_innerLimitingSubdiff_iff_exists_seq]
        refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
          fun n ↦ -(1 / ((n : ℝ) + 1)), fun _ ↦ (1 : ℝ),
          fun n ↦ hF_neg (neg_lt_zero.2 (hpos_seq n)),
          by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
          ?_, tendsto_const_nhds⟩
        have hzero : (fun n : ℕ ↦ (G (-(1 / ((n : ℝ) + 1)))).toReal) =
            fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)) := by
          funext n
          dsimp only [G, g]
          rw [EReal.toReal_coe, abs_of_neg (neg_lt_zero.2 (hpos_seq n)), neg_neg]
        rw [hzero, hG0]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hC : clarkeGradSubdiff g 0 = Set.Icc (-1 : ℝ) 1 := by
    ext d
    rw [mem_clarkeGradSubdiff_iff, clarkeSubdiff_neg_abs_zero]
    simp [innerSL]
  have hEC : innerErealClarkeSubdiff G 0 = Set.Icc (-1 : ℝ) 1 := by
    have hLip : IsLocallyLipschitzAt g 0 :=
      (isLocallyLipschitzWithAt_norm (0 : ℝ)).neg.isLocallyLipschitzAt
    exact (innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hLip).trans hC
  have hsub1 : innerFrechetSubdiff G 0 ⊂ innerLimitingSubdiff G 0 := by
    rw [hF0, hL]
    exact ⟨empty_subset _, fun h ↦ by simpa using h (mem_insert (-1) {1})⟩
  have hsub2 : innerLimitingSubdiff G 0 ⊂ innerErealClarkeSubdiff G 0 := by
    rw [hL, hEC]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro d (rfl | rfl) <;> simp
    · have h0 := h (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
      simp at h0
  have hnotProx : ¬ IsProxRegularAt G 0 := by
    intro hprox
    have heq := hprox.innerLimitingSubdiff_eq_innerFrechetSubdiff
    rw [hL, hF0] at heq
    have hmem : (-1 : ℝ) ∈ (∅ : Set ℝ) := heq ▸ mem_insert (-1) {1}
    exact hmem
  exact ⟨hF0, hL, hEC, hC, hsub1, hsub2, hnotProx⟩

end Witnesses

end VariationalAnalysis
