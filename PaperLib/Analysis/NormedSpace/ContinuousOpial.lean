module

public import PaperLib.Analysis.NormedSpace.Opial
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Continuous-Time Opial Weak Convergence

This module establishes continuous-time and general countably-generated-filter versions of
Opial's weak convergence principle over `WeakSpace 𝕜 E` / `toWeakSpace 𝕜 E` for normed spaces
satisfying `NormedSpace.HasOpialShifted 𝕜 E` and surjectivity of the canonical bidual map
`NormedSpace.inclusionInDoubleDual 𝕜 E` (with specializations to uniformly convex Banach spaces
and Hilbert spaces).

## Main declarations

* `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_filter`: Opial weak convergence along any
  nontrivial countably generated filter `l : Filter ι` under `HasOpialShifted 𝕜 E` and
  surjectivity of `inclusionInDoubleDual 𝕜 E`.
* `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_continuous`: specialization to real-time
  trajectories `z : ℝ → E` along `atTop`.
* `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_Ici`: domain-restricted real-time
  specialization on `[t₀, ∞)` requiring weak cluster membership only along sequences in `[t₀, ∞)`.
* `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_continuous_of_uniformConvexSpace`,
  `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_Ici_of_uniformConvexSpace`: specializations
  to uniformly convex Banach spaces via the Milman--Pettis theorem.
* `InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_continuous`,
  `InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_Ici`: Hilbert-space specializations
  over `ℝ` or `ℂ`.
* `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_antitoneOn_norm`: convenience theorem
  when `t ↦ ‖z t - zStar‖` is antitone on `Set.Ici t₀` for every `zStar ∈ S`.
* `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_exp_neg_real`,
  `NormedSpace.tendsto_toWeakSpace_exp_neg_real`: active positive witness `z t = Real.exp (-t)`
  with `S = {0}` on `ℝ`.
* `NormedSpace.continuousOpial_sharp_cluster_mem`, `NormedSpace.continuousOpial_sharp_norm_limit`:
  sharpness witnesses for the cluster-point membership (`z t = 1`, `S = {0}`) and norm-limit
  (`z t = Real.sin t`, `S = Set.Icc (-1) 1`) hypotheses.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace NormedSpace

/-! ### General filter and continuous-time Opial convergence -/

/-- **Filter Opial weak convergence theorem**: in a normed space `E` over `𝕜` (`RCLike 𝕜`) with
the shifted Opial property `HasOpialShifted 𝕜 E` and surjective bidual inclusion
`inclusionInDoubleDual 𝕜 E`, if `l : Filter ι` is nontrivial and countably generated, `S : Set E`
is nonempty, `‖z i - zStar‖` converges along `l` for every `zStar ∈ S`, and every weak cluster
limit of `z` along a sequence `ns : ℕ → ι` tending to `l` lies in `S`, then `toWeakSpace 𝕜 E ∘ z`
converges along `l` to `toWeakSpace 𝕜 E x` for a unique `x ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_filter
    {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasOpialShifted 𝕜 E]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    (hrefl : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    {S : Set E} (hS : S.Nonempty) {z : ι → E}
    (hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun i ↦ ‖z i - zStar‖) l (𝓝 L))
    (hcluster : ∀ x : E, ∀ ns : ℕ → ι, Tendsto ns atTop l →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun i ↦ toWeakSpace 𝕜 E (z i)) l (𝓝 (toWeakSpace 𝕜 E x)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨L₀, hL₀⟩ := hlim z₀ hz₀
  set R : ℝ := L₀ + 1 + ‖z₀‖
  have hev_norm : ∀ᶠ i in l, ‖z i‖ ≤ R := by
    filter_upwards [hL₀.eventually (Iic_mem_nhds (lt_add_one L₀))] with i hi
    calc
      ‖z i‖ = ‖(z i - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z i - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ R := add_le_add hi le_rfl
  have hcomp : IsCompact (closure (toWeakSpace 𝕜 E '' closedBall (0 : E) R)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl isBounded_closedBall
  have hex_cluster : ∀ ns : ℕ → ι, Tendsto ns atTop l →
      ∃ y : E, y ∈ S ∧ ∃ ms : ℕ → ℕ, StrictMono ms ∧
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns (ms n)))) atTop (𝓝 (toWeakSpace 𝕜 E y)) := by
    intro ns hns
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hev_norm)
    obtain ⟨y, φ, hφ, hlim_y⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun n ↦ z (ns (n + N))) fun n ↦
        mem_closedBall_zero_iff.2 (hN (n + N) (Nat.le_add_left N n))
    let ms : ℕ → ℕ := fun n ↦ φ n + N
    have hms : StrictMono ms := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N
    have hns_ms : Tendsto (fun n ↦ ns (ms n)) atTop l := hns.comp hms.tendsto_atTop
    exact ⟨y, hcluster y (fun n ↦ ns (ms n)) hns_ms hlim_y, ms, hms, hlim_y⟩
  have huniq_cluster : ∀ {ns₁ ns₂ : ℕ → ι} {x₁ x₂ : E},
      Tendsto ns₁ atTop l → Tendsto ns₂ atTop l → x₁ ∈ S → x₂ ∈ S →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns₁ n))) atTop (𝓝 (toWeakSpace 𝕜 E x₁)) →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns₂ n))) atTop (𝓝 (toWeakSpace 𝕜 E x₂)) →
      x₁ = x₂ := by
    intro ns₁ ns₂ x₁ x₂ hns₁ hns₂ hx₁ hx₂ hw₁ hw₂
    by_contra hne
    obtain ⟨L₁, hL₁⟩ := hlim x₁ hx₁
    obtain ⟨L₂, hL₂⟩ := hlim x₂ hx₂
    have h11 : liminf (fun n ↦ ‖z (ns₁ n) - x₁‖) atTop = L₁ := (hL₁.comp hns₁).liminf_eq
    have h12 : liminf (fun n ↦ ‖z (ns₁ n) - x₂‖) atTop = L₂ := (hL₂.comp hns₁).liminf_eq
    have hlt₁ : L₁ < L₂ := by
      simpa only [h11, h12] using HasOpialShifted.liminf_sub_lt_liminf_sub hw₁ (Ne.symm hne)
    have h21 : liminf (fun n ↦ ‖z (ns₂ n) - x₁‖) atTop = L₁ := (hL₁.comp hns₂).liminf_eq
    have h22 : liminf (fun n ↦ ‖z (ns₂ n) - x₂‖) atTop = L₂ := (hL₂.comp hns₂).liminf_eq
    have hlt₂ : L₂ < L₁ := by
      simpa only [h21, h22] using HasOpialShifted.liminf_sub_lt_liminf_sub hw₂ hne
    exact lt_asymm hlt₁ hlt₂
  obtain ⟨ns₀, hns₀⟩ := l.exists_seq_tendsto
  obtain ⟨x, hxS, ms₀, hms₀, hwx⟩ := hex_cluster ns₀ hns₀
  have hns₀' : Tendsto (fun n ↦ ns₀ (ms₀ n)) atTop l := hns₀.comp hms₀.tendsto_atTop
  have hfull : Tendsto (fun i ↦ toWeakSpace 𝕜 E (z i)) l (𝓝 (toWeakSpace 𝕜 E x)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨y, hyS, ms, hms, hwy⟩ := hex_cluster ns hns
    have hyx : y = x := huniq_cluster (hns.comp hms.tendsto_atTop) hns₀' hyS hxS hwy hwx
    exact ⟨ms, hyx ▸ TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hwy f⟩
  refine ⟨x, ⟨hxS, hfull⟩, ?_⟩
  rintro y ⟨_, hy⟩
  exact (toWeakSpace 𝕜 E).injective (tendsto_nhds_unique hy hfull)

/-- **Continuous-time Opial weak convergence theorem**: specialization of
`existsUnique_mem_and_tendsto_toWeakSpace_filter` to `z : ℝ → E` along `atTop`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_continuous
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasOpialShifted 𝕜 E]
    (hrefl : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    {S : Set E} (hS : S.Nonempty) {z : ℝ → E}
    (hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z t - zStar‖) atTop (𝓝 L))
    (hcluster : ∀ x : E, ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun t ↦ toWeakSpace 𝕜 E (z t)) atTop (𝓝 (toWeakSpace 𝕜 E x)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_filter hrefl hS hlim hcluster

/-- **Domain-restricted continuous-time Opial weak convergence theorem on `[t₀, ∞)`**: requires
sequential weak cluster membership in `S` only for sequences `ns : ℕ → ℝ` staying inside
`Set.Ici t₀`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_Ici
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasOpialShifted 𝕜 E]
    (hrefl : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    {S : Set E} (hS : S.Nonempty) (t₀ : ℝ) {z : ℝ → E}
    (hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z t - zStar‖) atTop (𝓝 L))
    (hcluster : ∀ x : E, ∀ ns : ℕ → ℝ, (∀ n, t₀ ≤ ns n) → Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun t ↦ toWeakSpace 𝕜 E (z t)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
  let z' : ℝ → E := fun t ↦ z (max t t₀)
  have hev : ∀ᶠ t in atTop, z' t = z t :=
    (eventually_ge_atTop t₀).mono fun t ht ↦ by simp only [z', max_eq_left ht]
  have hlim' : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z' t - zStar‖) atTop (𝓝 L) := by
    intro zStar hzStar
    obtain ⟨L, hL⟩ := hlim zStar hzStar
    exact ⟨L, hL.congr' (hev.mono fun t ht ↦ by simp only [ht])⟩
  have hcluster' : ∀ x : E, ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z' (ns n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ S := by
    intro x ns hns hweak
    exact hcluster x (fun n ↦ max (ns n) t₀) (fun n ↦ le_max_right _ _)
      (tendsto_atTop_mono (fun n ↦ le_max_left _ _) hns) hweak
  obtain ⟨x, ⟨hxS, hx_lim⟩, hx_uniq⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_continuous hrefl hS hlim' hcluster'
  refine ⟨x, ⟨hxS, hx_lim.congr' (hev.mono fun t ht ↦ by simp only [ht])⟩, ?_⟩
  rintro y ⟨hyS, hy_lim⟩
  exact hx_uniq y ⟨hyS, hy_lim.congr' (hev.mono fun t ht ↦ by simp only [ht.symm])⟩

/-- **Continuous-time Opial weak convergence in uniformly convex Banach spaces**: removes the
explicit reflexivity hypothesis `hrefl` via the Milman--Pettis theorem. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_continuous_of_uniformConvexSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [UniformConvexSpace E] [HasOpialShifted 𝕜 E]
    {S : Set E} (hS : S.Nonempty) {z : ℝ → E}
    (hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z t - zStar‖) atTop (𝓝 L))
    (hcluster : ∀ x : E, ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun t ↦ toWeakSpace 𝕜 E (z t)) atTop (𝓝 (toWeakSpace 𝕜 E x)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_continuous
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hS hlim hcluster

/-- **Domain-restricted continuous-time Opial weak convergence on `[t₀, ∞)` in uniformly convex
Banach spaces**: removes `hrefl` via the Milman--Pettis theorem. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_Ici_of_uniformConvexSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [UniformConvexSpace E] [HasOpialShifted 𝕜 E]
    {S : Set E} (hS : S.Nonempty) (t₀ : ℝ) {z : ℝ → E}
    (hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z t - zStar‖) atTop (𝓝 L))
    (hcluster : ∀ x : E, ∀ ns : ℕ → ℝ, (∀ n, t₀ ≤ ns n) → Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun t ↦ toWeakSpace 𝕜 E (z t)) atTop (𝓝 (toWeakSpace 𝕜 E x)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_Ici
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hS t₀ hlim hcluster

/-- **Antitone-distance continuous-time Opial weak convergence**: if `t ↦ ‖z t - zStar‖` is
antitone on `Set.Ici t₀` for every `zStar ∈ S` (in particular, along nonexpansive or gradient
flows centered at equilibria in `S`), and sequential weak cluster limits along `[t₀, ∞)` lie in
`S`, then `toWeakSpace 𝕜 E ∘ z` converges as `t → ∞` to a unique point in `S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_antitoneOn_norm
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasOpialShifted 𝕜 E]
    (hrefl : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    {S : Set E} (hS : S.Nonempty) (t₀ : ℝ) {z : ℝ → E}
    (hanti : ∀ zStar ∈ S, AntitoneOn (fun t ↦ ‖z t - zStar‖) (Set.Ici t₀))
    (hcluster : ∀ x : E, ∀ ns : ℕ → ℝ, (∀ n, t₀ ≤ ns n) → Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 E x)) → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun t ↦ toWeakSpace 𝕜 E (z t)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
  have hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z t - zStar‖) atTop (𝓝 L) := by
    intro zStar hzStar
    let g : ℝ → ℝ := fun t ↦ ‖z (max t t₀) - zStar‖
    have hg_anti : Antitone g := fun a b hab ↦
      hanti zStar hzStar (le_max_right a t₀) (le_max_right b t₀) (max_le_max_right t₀ hab)
    have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
    have hg_tend : Tendsto g atTop (𝓝 (⨅ t, g t)) := tendsto_atTop_ciInf hg_anti hg_bdd
    have hev : ∀ᶠ t in atTop, g t = ‖z t - zStar‖ :=
      (eventually_ge_atTop t₀).mono fun t ht ↦ by simp only [g, max_eq_left ht]
    exact ⟨⨅ t, g t, hg_tend.congr' hev⟩
  exact existsUnique_mem_and_tendsto_toWeakSpace_Ici hrefl hS t₀ hlim hcluster

end NormedSpace

namespace InnerProductSpace

/-! ### Hilbert-space continuous-time Opial convergence -/

/-- **Continuous-time Opial weak convergence in Hilbert spaces**: in any complete inner product
space `H` over `ℝ` or `ℂ`, if `S` is nonempty, `‖z t - zStar‖` has a limit as `t → ∞` for every
`zStar ∈ S`, and every sequential weak cluster point of `z` as `t → ∞` lies in `S`, then
`toWeakSpace 𝕜 H ∘ z` converges to a unique `x ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_continuous
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {z : ℝ → H}
    (hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z t - zStar‖) atTop (𝓝 L))
    (hcluster : ∀ x : H, ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 H (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 H x)) → x ∈ S) :
    ∃! x : H, x ∈ S ∧ Tendsto (fun t ↦ toWeakSpace 𝕜 H (z t)) atTop (𝓝 (toWeakSpace 𝕜 H x)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_continuous_of_uniformConvexSpace
    hS hlim hcluster

/-- **Domain-restricted continuous-time Opial weak convergence in Hilbert spaces** on `[t₀, ∞)`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_Ici
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) (t₀ : ℝ) {z : ℝ → H}
    (hlim : ∀ zStar ∈ S, ∃ L : ℝ, Tendsto (fun t ↦ ‖z t - zStar‖) atTop (𝓝 L))
    (hcluster : ∀ x : H, ∀ ns : ℕ → ℝ, (∀ n, t₀ ≤ ns n) → Tendsto ns atTop atTop →
      Tendsto (fun n ↦ toWeakSpace 𝕜 H (z (ns n))) atTop (𝓝 (toWeakSpace 𝕜 H x)) → x ∈ S) :
    ∃! x : H, x ∈ S ∧ Tendsto (fun t ↦ toWeakSpace 𝕜 H (z t)) atTop (𝓝 (toWeakSpace 𝕜 H x)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_Ici_of_uniformConvexSpace
    hS t₀ hlim hcluster

end InnerProductSpace

namespace NormedSpace

/-! ### Positive and sharpness witnesses -/

/-- Active positive non-vacuity witness on `ℝ`: for `z t = Real.exp (-t)` and `S = {0}`, every
hypothesis of `existsUnique_mem_and_tendsto_toWeakSpace_of_antitoneOn_norm` holds on `Set.Ici 0`,
yielding a unique weak limit in `{0}`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_exp_neg_real :
    ∃! x : ℝ, x ∈ ({0} : Set ℝ) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ ℝ (Real.exp (-t))) atTop (𝓝 (toWeakSpace ℝ ℝ x)) := by
  have hrefl : Function.Surjective (inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  refine existsUnique_mem_and_tendsto_toWeakSpace_of_antitoneOn_norm hrefl
    (Set.singleton_nonempty 0) 0 ?_ ?_
  · intro zStar hzStar s _ t _ hst
    rcases Set.mem_singleton_iff.mp hzStar with rfl
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_neg hst)
  · intro x ns _ hns hweak
    have hns_exp : Tendsto (fun n ↦ Real.exp (-ns n)) atTop (𝓝 x) := by
      simpa only [ContinuousLinearMap.id_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
          (ContinuousLinearMap.id ℝ ℝ)
    have hns_zero : Tendsto (fun n ↦ Real.exp (-ns n)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hns
    exact Set.mem_singleton_iff.mpr (tendsto_nhds_unique hns_exp hns_zero)

/-- Positive witness on `ℝ`: `t ↦ toWeakSpace ℝ ℝ (Real.exp (-t))` converges weakly to `0` as
`t → ∞` via continuous-time Opial convergence with `S = {0}`. -/
theorem tendsto_toWeakSpace_exp_neg_real :
    Tendsto (fun t ↦ toWeakSpace ℝ ℝ (Real.exp (-t))) atTop (𝓝 (toWeakSpace ℝ ℝ 0)) := by
  obtain ⟨x, ⟨hx, hlim⟩, -⟩ := existsUnique_mem_and_tendsto_toWeakSpace_exp_neg_real
  simpa only [Set.mem_singleton_iff.mp hx] using hlim

/-- **Sharpness of sequential weak cluster membership**: for `z t = 1` and `S = {0}` in `ℝ`,
`S` is nonempty and `t ↦ ‖z t - zStar‖` is antitone on `Set.Ici 0` (and convergent as `t → ∞`)
for every `zStar ∈ S`, yet the weak-limit-in-`S` conclusion fails. -/
theorem continuousOpial_sharp_cluster_mem :
    ({0} : Set ℝ).Nonempty ∧
      (∀ zStar ∈ ({0} : Set ℝ), AntitoneOn (fun _ : ℝ ↦ ‖(1 : ℝ) - zStar‖) (Set.Ici 0)) ∧
      (∀ zStar ∈ ({0} : Set ℝ),
        ∃ L : ℝ, Tendsto (fun _ : ℝ ↦ ‖(1 : ℝ) - zStar‖) atTop (𝓝 L)) ∧
      ¬ ∃! x : ℝ, x ∈ ({0} : Set ℝ) ∧
        Tendsto (fun _ : ℝ ↦ toWeakSpace ℝ ℝ (1 : ℝ)) atTop (𝓝 (toWeakSpace ℝ ℝ x)) := by
  refine ⟨Set.singleton_nonempty 0, fun _ _ ↦ antitoneOn_const,
    fun zStar _ ↦ ⟨‖(1 : ℝ) - zStar‖, tendsto_const_nhds⟩, ?_⟩
  rintro ⟨x, ⟨hxS, hx_lim⟩, -⟩
  rw [Set.mem_singleton_iff.mp hxS] at hx_lim
  have h10 : toWeakSpace ℝ ℝ (1 : ℝ) = toWeakSpace ℝ ℝ (0 : ℝ) :=
    tendsto_nhds_unique tendsto_const_nhds hx_lim
  exact one_ne_zero ((toWeakSpace ℝ ℝ).injective h10)

/-- **Sharpness of the norm-limit hypothesis**: for `z t = Real.sin t` and `S = Set.Icc (-1) 1` in
`ℝ`, `S` is nonempty and every sequential weak cluster point of `z` as `t → ∞` lies in `S`, yet
the norm-limit hypothesis fails at `0 ∈ S` and `t ↦ toWeakSpace ℝ ℝ (Real.sin t)` fails to
converge weakly in `ℝ` as `t → ∞`. -/
theorem continuousOpial_sharp_norm_limit :
    (Set.Icc (-1 : ℝ) 1).Nonempty ∧
      (∀ x : ℝ, ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop →
        Tendsto (fun n ↦ toWeakSpace ℝ ℝ (Real.sin (ns n))) atTop
          (𝓝 (toWeakSpace ℝ ℝ x)) → x ∈ Set.Icc (-1 : ℝ) 1) ∧
      (¬ ∀ zStar ∈ Set.Icc (-1 : ℝ) 1,
        ∃ L : ℝ, Tendsto (fun t ↦ ‖Real.sin t - zStar‖) atTop (𝓝 L)) ∧
      ¬ ∃! x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 ∧
        Tendsto (fun t ↦ toWeakSpace ℝ ℝ (Real.sin t)) atTop (𝓝 (toWeakSpace ℝ ℝ x)) := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) * (2 * Real.pi)
  let b : ℕ → ℝ := fun n ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
  have ha_top : Tendsto a atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hb_top : Tendsto b atTop atTop :=
    tendsto_const_nhds.add_atTop ha_top
  have hsin_a (n : ℕ) : Real.sin (a n) = 0 := by
    simpa only [a, zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 n
  have hsin_b (n : ℕ) : Real.sin (b n) = 1 := by
    simpa only [b, Real.sin_pi_div_two] using Real.sin_add_nat_mul_two_pi (Real.pi / 2) n
  refine ⟨⟨0, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · intro x ns _ hweak
    have hsin : Tendsto (fun n ↦ Real.sin (ns n)) atTop (𝓝 x) := by
      simpa only [ContinuousLinearMap.id_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
          (ContinuousLinearMap.id ℝ ℝ)
    exact isClosed_Icc.mem_of_tendsto hsin
      (Eventually.of_forall fun n ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  · intro hlim
    obtain ⟨L, hL⟩ := hlim 0 ⟨by norm_num, by norm_num⟩
    have hLa : Tendsto (fun n : ℕ ↦ ‖Real.sin (a n) - 0‖) atTop (𝓝 L) := hL.comp ha_top
    have hLb : Tendsto (fun n : ℕ ↦ ‖Real.sin (b n) - 0‖) atTop (𝓝 L) := hL.comp hb_top
    simp only [hsin_a, hsin_b, sub_zero, norm_zero, norm_one] at hLa hLb
    have hL0 : L = 0 := tendsto_nhds_unique hLa tendsto_const_nhds
    have hL1 : L = 1 := tendsto_nhds_unique hLb tendsto_const_nhds
    exact zero_ne_one (hL0.symm.trans hL1)
  · rintro ⟨x, ⟨_, hweak⟩, -⟩
    have hsin : Tendsto Real.sin atTop (𝓝 x) := by
      simpa only [ContinuousLinearMap.id_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
          (ContinuousLinearMap.id ℝ ℝ)
    have hxa : Tendsto (fun n ↦ Real.sin (a n)) atTop (𝓝 x) := hsin.comp ha_top
    have hxb : Tendsto (fun n ↦ Real.sin (b n)) atTop (𝓝 x) := hsin.comp hb_top
    simp only [hsin_a, hsin_b] at hxa hxb
    have hx0 : x = 0 := tendsto_nhds_unique hxa tendsto_const_nhds
    have hx1 : x = 1 := tendsto_nhds_unique hxb tendsto_const_nhds
    exact zero_ne_one (hx0.symm.trans hx1)

end NormedSpace
