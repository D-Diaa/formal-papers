/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth Periodic Compactness on Space-Time Slabs

Arzelà–Ascoli and Cantor diagonal compactness for sequences of smooth, spatially `p`-periodic
functions `fₙ : ℕ → ℝ × ℝ → E` into a finite-dimensional real normed space `E` over an arbitrary
compact time slab `Icc a b ×ˢ univ` (`a < b`) with uniform bounds on iterated Fréchet derivatives
of all orders, under standard Lean axioms.

## Main results

* `PaperLib.Analysis.Calculus.exists_subseq_tendstoUniformlyOn_iteratedFDeriv_level`: for any
  fixed derivative order `N : ℕ`, extracts a strictly increasing subsequence along which
  `iteratedFDeriv ℝ N (fₙ (φ r))` converges uniformly on `Icc a b ×ˢ univ`.
* `PaperLib.Analysis.Calculus.exists_subseq_tendstoUniformlyOn_all_levels`: Cantor diagonal
  extraction of a common strictly increasing subsequence along which `iteratedFDeriv ℝ k`
  converges uniformly on `Icc a b ×ˢ univ` for every order `k : ℕ`.
* `PaperLib.Analysis.Calculus.exists_subseq_tendsto_smooth_periodic`: main smooth periodic
  compactness theorem producing a `ContDiffOn ℝ ∞` limit `f` on `Ioo a b ×ˢ univ` that is
  `p`-periodic in space on `Icc a b`, with `fₙ (φ r) → f` uniformly on `Icc a b ×ˢ univ` and
  `iteratedFDeriv ℝ k (fₙ (φ r)) → iteratedFDeriv ℝ k f` uniformly on `Ioo a b ×ˢ univ` for
  every `k : ℕ`.
* `PaperLib.Analysis.Calculus.exists_subseq_tendsto_smooth_periodic_prod`: simultaneous
  product-codomain corollary for pairs of sequences `(fₙ, gₙ)` valued in `E₁` and `E₂`, derived
  from `exists_subseq_tendsto_smooth_periodic` with `E = E₁ × E₂`.
* `PaperLib.Analysis.Calculus.tendstoUniformlyOn_partialDeriv_of_iteratedFDeriv` and
  `PaperLib.Analysis.Calculus.tendsto_partialDeriv_of_iteratedFDeriv`: uniform and pointwise
  convergence of first partial derivatives `∂_t` and `∂_x` on an open set `U ⊆ ℝ × ℝ` from
  uniform convergence of `iteratedFDeriv ℝ 1`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  doi:10.1090/gsm/019.
* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Springer,
  2011, doi:10.1007/978-1-4419-7049-7.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, doi:10.1017/cbo9780511613203.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace PaperLib.Analysis.Calculus

private abbrev JetSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ ℝ × ℝ) E

private lemma finiteDimensional_jetSpace
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (N : ℕ) :
    FiniteDimensional ℝ (JetSpace E N) := by
  induction N with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) E).symm.toLinearEquiv.finiteDimensional
  | succ N ih =>
    have := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (N + 1) ↦ ℝ × ℝ) E
    exact e.symm.toLinearEquiv.finiteDimensional

private lemma nat_cast_lt_infty (N : ℕ) : (N : WithTop ℕ∞) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top N)

private lemma periodic_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ} (hper : ∀ t : ℝ, Periodic (fun x ↦ f (t, x)) p)
    (N : ℕ) (t : ℝ) :
    Periodic (fun x ↦ iteratedFDeriv ℝ N f (t, x)) p := by
  intro x
  have hshift : (fun z : ℝ × ℝ ↦ f (z + (0, p))) = f := by
    funext ⟨τ, y⟩
    simpa [Prod.mk_add_mk] using hper τ y
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) N (0, p) (t, x)
  rw [hshift] at h
  simpa [Prod.mk_add_mk] using h.symm

private lemma periodic_eq_period_fract {α : Type*} {g : ℝ × ℝ → α} {p : ℝ} (hp : 0 < p)
    (hper : ∀ t : ℝ, Periodic (fun x ↦ g (t, x)) p) (t x : ℝ) :
    g (t, x) = g (t, p * Int.fract (x / p)) := by
  have h1 : x = p * Int.fract (x / p) + (⌊x / p⌋ : ℝ) * p := by
    rw [Int.fract]
    have hp0 : p ≠ 0 := hp.ne'
    field_simp [hp0]
    ring
  conv_lhs => rw [h1]
  exact ((hper t).int_mul ⌊x / p⌋) (p * Int.fract (x / p))

/-- At any fixed derivative order `N : ℕ`, extracts a strictly increasing subsequence along which
`iteratedFDeriv ℝ N (fₙ (φ r))` converges uniformly on `Icc a b ×ˢ univ`. -/
theorem exists_subseq_tendstoUniformlyOn_iteratedFDeriv_level
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b p : ℝ} (hab : a < b) (hp : 0 < p)
    {fₙ : ℕ → ℝ × ℝ → E}
    (hsmooth : ∀ n, ContDiff ℝ ∞ (fₙ n))
    (hper : ∀ n (t : ℝ), Periodic (fun x ↦ fₙ n (t, x)) p)
    (hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (fₙ n) (t, x)‖ ≤ C)
    (N : ℕ) :
    ∃ (φ : ℕ → ℕ)
      (L : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ ℝ × ℝ) E),
      StrictMono φ ∧
      TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ N (fₙ (φ r))) L
        Filter.atTop (Icc a b ×ˢ univ) := by
  have : FiniteDimensional ℝ (JetSpace E N) := finiteDimensional_jetSpace E N
  have : ProperSpace (JetSpace E N) := FiniteDimensional.proper ℝ (JetSpace E N)
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) p
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have hK_convex : Convex ℝ K := (convex_Icc a b).prod (convex_Icc 0 p)
  obtain ⟨C₀, hC₀⟩ := hbd N
  obtain ⟨C₁, hC₁⟩ := hbd (N + 1)
  have hC₁_nonneg : 0 ≤ C₁ :=
    (norm_nonneg _).trans (hC₁ 0 a (left_mem_Icc.mpr hab.le) 0)
  have hF_cont : ∀ n, Continuous (iteratedFDeriv ℝ N (fₙ n)) := fun n ↦
    (hsmooth n).continuous_iteratedFDeriv (by simp)
  let gₙ : ℕ → BoundedContinuousFunction K (JetSpace E N) := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun q ↦ iteratedFDeriv ℝ N (fₙ n) q.1, (hF_cont n).comp continuous_subtype_val⟩
  have hmem_ball : ∀ (f : BoundedContinuousFunction K (JetSpace E N)) (q : K),
      f ∈ range gₙ → f q ∈ Metric.closedBall (0 : JetSpace E N) C₀ := by
    rintro _ q ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC₀ n q.1.1 q.2.1 q.1.2
  have hlip : ∀ n (q₁ q₂ : K), dist (gₙ n q₁) (gₙ n q₂) ≤ C₁ * dist q₁ q₂ := by
    intro n q₁ q₂
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have hdiff : ∀ z ∈ K, DifferentiableAt ℝ (iteratedFDeriv ℝ N (fₙ n)) z := fun z _ ↦
      ((hsmooth n).differentiable_iteratedFDeriv (nat_cast_lt_infty N)).differentiableAt
    have hfderiv_bd : ∀ z ∈ K, ‖fderiv ℝ (iteratedFDeriv ℝ N (fₙ n)) z‖ ≤ C₁ := by
      intro z hz
      have heq :=
        congr_fun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := fₙ n) (n := N)) z
      have hnorm : ‖fderiv ℝ (iteratedFDeriv ℝ N (fₙ n)) z‖ =
          ‖iteratedFDeriv ℝ (N + 1) (fₙ n) z‖ := by
        rw [heq, Function.comp_apply, LinearIsometryEquiv.norm_map]
      rw [hnorm]
      exact hC₁ n z.1 hz.1 z.2
    have hmv := hK_convex.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_bd q₂.2 q₁.2
    simpa [gₙ] using hmv
  have hequi : Equicontinuous
      (fun (f : range gₙ) (q : K) ↦ (f : BoundedContinuousFunction K (JetSpace E N)) q) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε / (C₁ + 1), div_pos hε (by linarith), fun q₁ q₂ hq f ↦ ?_⟩
    rcases f with ⟨_, n, rfl⟩
    calc
      dist (gₙ n q₁) (gₙ n q₂) ≤ C₁ * dist q₁ q₂ := hlip n q₁ q₂
      _ ≤ C₁ * (ε / (C₁ + 1)) := by gcongr
      _ < (C₁ + 1) * (ε / (C₁ + 1)) := by
        have hpos : 0 < ε / (C₁ + 1) := div_pos hε (by linarith)
        nlinarith
      _ = ε := by field_simp
  have hcompact_cl : IsCompact (closure (range gₙ)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C₀)
      (isCompact_closedBall 0 C₀) (range gₙ) hmem_ball hequi
  obtain ⟨g, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hcompact_cl.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
  classical
  let L : ℝ × ℝ → JetSpace E N := fun q ↦
    if h : q.1 ∈ Icc a b then
      g ⟨(q.1, p * Int.fract (q.2 / p)),
        ⟨h, mul_nonneg hp.le (Int.fract_nonneg _),
          mul_le_of_le_one_right hp.le (Int.fract_lt_one _).le⟩⟩
    else 0
  refine ⟨φ, L, hφ_mono, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at hφ_tendsto
  obtain ⟨R, hR⟩ := hφ_tendsto ε hε
  refine Filter.eventually_atTop.mpr ⟨R, fun r hr q hq ↦ ?_⟩
  rcases q with ⟨t, x⟩
  have ht : t ∈ Icc a b := hq.1
  let q₀ : K :=
    ⟨(t, p * Int.fract (x / p)),
      ⟨ht, mul_nonneg hp.le (Int.fract_nonneg _),
        mul_le_of_le_one_right hp.le (Int.fract_lt_one _).le⟩⟩
  have hper_eq : iteratedFDeriv ℝ N (fₙ (φ r)) (t, x) =
      iteratedFDeriv ℝ N (fₙ (φ r)) (t, p * Int.fract (x / p)) :=
    periodic_eq_period_fract hp (periodic_iteratedFDeriv (hper (φ r)) N) t x
  have hL_eq : L (t, x) = g q₀ := by
    dsimp only [L]
    split_ifs
    rfl
  rw [hL_eq, hper_eq, dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist q₀).trans_lt (hR r hr)

/-- Cantor diagonal extraction: given smooth spatially `p`-periodic functions `fₙ : ℕ → ℝ × ℝ → E`
with uniform bounds on all `iteratedFDeriv ℝ k` on `Icc a b ×ˢ univ`, extracts a single strictly
increasing subsequence along which every derivative order `k : ℕ` converges uniformly on
`Icc a b ×ˢ univ`. -/
theorem exists_subseq_tendstoUniformlyOn_all_levels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b p : ℝ} (hab : a < b) (hp : 0 < p)
    {fₙ : ℕ → ℝ × ℝ → E}
    (hsmooth : ∀ n, ContDiff ℝ ∞ (fₙ n))
    (hper : ∀ n (t : ℝ), Periodic (fun x ↦ fₙ n (t, x)) p)
    (hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (fₙ n) (t, x)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ)
      (L : ∀ k : ℕ, ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) E),
      StrictMono φ ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (φ r))) (L k)
        Filter.atTop (Icc a b ×ˢ univ) := by
  have hstep : ∀ (k : ℕ) (α : ℕ → ℕ),
      ∃ (β : ℕ → ℕ) (Lk : ℝ × ℝ → JetSpace E k),
        StrictMono β ∧
        TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (α (β r)))) Lk
          Filter.atTop (Icc a b ×ˢ univ) := by
    intro k α
    exact exists_subseq_tendstoUniformlyOn_iteratedFDeriv_level hab hp
      (fun n ↦ hsmooth (α n))
      (fun n ↦ hper (α n))
      (fun m ↦ by
        obtain ⟨C, hC⟩ := hbd m
        exact ⟨C, fun n t ht x ↦ hC (α n) t ht x⟩)
      k
  let βstep : ∀ (k : ℕ) (α : ℕ → ℕ), ℕ → ℕ := fun k α ↦ (hstep k α).choose
  have hβstep_mono : ∀ k α, StrictMono (βstep k α) :=
    fun k α ↦ (hstep k α).choose_spec.choose_spec.1
  let Lstep : ∀ (k : ℕ) (α : ℕ → ℕ), ℝ × ℝ → JetSpace E k :=
    fun k α ↦ (hstep k α).choose_spec.choose
  have hLstep_unif : ∀ k α,
      TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (α (βstep k α r)))) (Lstep k α)
        Filter.atTop (Icc a b ×ˢ univ) :=
    fun k α ↦ (hstep k α).choose_spec.choose_spec.2
  let ψ : ℕ → ℕ → ℕ := Nat.rec (βstep 0 id) (fun k prev ↦ prev ∘ βstep (k + 1) prev)
  have hψ_mono : ∀ k, StrictMono (ψ k) := by
    intro k
    induction k with
    | zero => exact hβstep_mono 0 id
    | succ k ih => exact ih.comp (hβstep_mono (k + 1) (ψ k))
  let L : ∀ k : ℕ, ℝ × ℝ → JetSpace E k := fun k ↦
    match k with
    | 0 => Lstep 0 id
    | k + 1 => Lstep (k + 1) (ψ k)
  have hψ_unif : ∀ k,
      TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (ψ k r))) (L k)
        Filter.atTop (Icc a b ×ˢ univ) := by
    intro k
    cases k with
    | zero => exact hLstep_unif 0 id
    | succ k => exact hLstep_unif (k + 1) (ψ k)
  have hψ_factor : ∀ k m, k ≤ m → ∃ η : ℕ → ℕ, StrictMono η ∧ ψ m = ψ k ∘ η := by
    intro k m hkm
    induction hkm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨η, hη_mono, hη_eq⟩ := ih
      refine ⟨η ∘ βstep (m + 1) (ψ m), hη_mono.comp (hβstep_mono (m + 1) (ψ m)), ?_⟩
      change ψ m ∘ βstep (m + 1) (ψ m) = ψ k ∘ (η ∘ βstep (m + 1) (ψ m))
      rw [hη_eq]
      rfl
  let φ : ℕ → ℕ := fun r ↦ ψ r r
  have hφ_mono : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro r
    change ψ r r < ψ r (βstep (r + 1) (ψ r) (r + 1))
    apply hψ_mono r
    have hle : r + 1 ≤ βstep (r + 1) (ψ r) (r + 1) := (hβstep_mono (r + 1) (ψ r)).id_le (r + 1)
    omega
  refine ⟨φ, L, hφ_mono, fun k ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hk := (Metric.tendstoUniformlyOn_iff.mp (hψ_unif k)) ε hε
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hk
  refine Filter.eventually_atTop.mpr ⟨max R k, fun r hr q hq ↦ ?_⟩
  have hk_le : k ≤ r := (le_max_right R k).trans hr
  have hR_le : R ≤ r := (le_max_left R k).trans hr
  obtain ⟨η, hη_mono, hη_eq⟩ := hψ_factor k r hk_le
  have hφ_eq : φ r = ψ k (η r) := congr_fun hη_eq r
  have hη_ge : R ≤ η r := hR_le.trans (hη_mono.id_le r)
  rw [hφ_eq]
  exact hR (η r) hη_ge q hq

/-- **Smooth Periodic Compactness on Space-Time Slabs.**

Given a sequence of smooth, spatially `p`-periodic functions `fₙ : ℕ → ℝ × ℝ → E` into a
finite-dimensional real normed space `E` whose iterated Fréchet derivatives of every order are
uniformly bounded on `Icc a b ×ˢ univ` (`a < b`, `p > 0`), there exist a strictly increasing
subsequence `(φ r)` and a limit `f : ℝ × ℝ → E` such that:
1. `f` is `C^∞` on the open slab `Ioo a b ×ˢ univ`;
2. for every `t ∈ Icc a b`, `x ↦ f (t, x)` is `p`-periodic;
3. `fₙ (φ r) → f` uniformly on `Icc a b ×ˢ univ`;
4. for every `k : ℕ`, `iteratedFDeriv ℝ k (fₙ (φ r)) → iteratedFDeriv ℝ k f` uniformly on
   `Ioo a b ×ˢ univ`. -/
theorem exists_subseq_tendsto_smooth_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b p : ℝ} (hab : a < b) (hp : 0 < p)
    {fₙ : ℕ → ℝ × ℝ → E}
    (hsmooth : ∀ n, ContDiff ℝ ∞ (fₙ n))
    (hper : ∀ n (t : ℝ), Periodic (fun x ↦ fₙ n (t, x)) p)
    (hbd : ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (fₙ n) (t, x)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : ℝ × ℝ → E),
      StrictMono φ ∧
      ContDiffOn ℝ ∞ f (Ioo a b ×ˢ univ) ∧
      (∀ t ∈ Icc a b, Periodic (fun x ↦ f (t, x)) p) ∧
      TendstoUniformlyOn (fun r ↦ fₙ (φ r)) f Filter.atTop (Icc a b ×ˢ univ) ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (φ r)))
        (iteratedFDeriv ℝ k f) Filter.atTop (Ioo a b ×ˢ univ)) := by
  obtain ⟨φ, L, hφ_mono, hL_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_all_levels hab hp hsmooth hper hbd
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ univ
  let U : Set (ℝ × ℝ) := Ioo a b ×ˢ univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hU_sub_S : U ⊆ S := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  let e₀ := continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) E
  let e₀CLM := e₀.toLinearIsometry.toContinuousLinearMap
  let f : ℝ × ℝ → E := fun q ↦ e₀ (L 0 q)
  have hf_unif : TendstoUniformlyOn (fun r ↦ fₙ (φ r)) f Filter.atTop S := by
    have he₀_unif : TendstoUniformlyOn (fun r q ↦ e₀ (iteratedFDeriv ℝ 0 (fₙ (φ r)) q))
        (fun q ↦ e₀ (L 0 q)) Filter.atTop S :=
      e₀CLM.uniformContinuous.comp_tendstoUniformlyOn (hL_unif 0)
    exact he₀_unif.congr (Filter.Eventually.of_forall fun r q _ ↦ by
      simp [e₀, continuousMultilinearCurryFin0_apply])
  have hL_cont : ∀ k, ContinuousOn (L k) U := fun k ↦
    ((hL_unif k).mono hU_sub_S).continuousOn
      (Filter.Eventually.of_forall fun r ↦
        ((hsmooth (φ r)).continuous_iteratedFDeriv (by simp)).continuousOn).frequently
  have hL_hasFDeriv : ∀ k, ∀ q ∈ U,
      HasFDerivAt (L k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ ℝ × ℝ) E (L (k + 1) q))
        q := by
    intro k q hq
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ ℝ × ℝ) E
    have hunif' : TendstoUniformlyOn
        (fun r z ↦ curry (iteratedFDeriv ℝ (k + 1) (fₙ (φ r)) z))
        (fun z ↦ curry (L (k + 1) z)) Filter.atTop U :=
      curry.toLinearIsometry.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn
        ((hL_unif (k + 1)).mono hU_sub_S)
    have hderiv_seq : ∀ r, ∀ z ∈ U,
        HasFDerivAt (iteratedFDeriv ℝ k (fₙ (φ r)))
          (curry (iteratedFDeriv ℝ (k + 1) (fₙ (φ r)) z)) z := by
      intro r z _
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fₙ (φ r))) z :=
        ((hsmooth (φ r)).differentiable_iteratedFDeriv (nat_cast_lt_infty k)).differentiableAt
      have heq :=
        congr_fun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := fₙ (φ r)) (n := k)) z
      have hcurry : curry (iteratedFDeriv ℝ (k + 1) (fₙ (φ r)) z) =
          fderiv ℝ (iteratedFDeriv ℝ k (fₙ (φ r))) z := by
        rw [heq, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      rw [hcurry]
      exact hdiff.hasFDerivAt
    have hpt : ∀ z ∈ U,
        Filter.Tendsto (fun r ↦ iteratedFDeriv ℝ k (fₙ (φ r)) z) Filter.atTop (𝓝 (L k z)) :=
      fun z hz ↦ ((hL_unif k).mono hU_sub_S).tendsto_at hz
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn hU_open hunif'.tendstoLocallyUniformlyOn
      hderiv_seq hpt hq
  have hL_contDiff : ∀ (m k : ℕ), ContDiffOn ℝ m (L k) U := by
    intro m
    induction m with
    | zero =>
      intro k
      exact contDiffOn_zero.mpr (hL_cont k)
    | succ m ih =>
      intro k
      push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
      refine ⟨fun q hq ↦ (hL_hasFDeriv k q hq).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · intro h
        exact absurd h (by simp)
      · let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ ℝ × ℝ) E
        have heq : EqOn (fderiv ℝ (L k)) (fun q ↦ curry (L (k + 1) q)) U :=
          fun q hq ↦ (hL_hasFDeriv k q hq).fderiv
        exact (curry.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
          (ih (k + 1))).congr heq
  have hf_smooth : ContDiffOn ℝ ∞ f U := by
    rw [contDiffOn_infty]
    intro m
    exact e₀CLM.contDiff.comp_contDiffOn (hL_contDiff m 0)
  have hf_per : ∀ t ∈ Icc a b, Periodic (fun x ↦ f (t, x)) p := by
    intro t ht x
    have h1 : Filter.Tendsto (fun r ↦ fₙ (φ r) (t, x + p)) Filter.atTop (𝓝 (f (t, x + p))) :=
      hf_unif.tendsto_at ⟨ht, mem_univ _⟩
    have h2 : Filter.Tendsto (fun r ↦ fₙ (φ r) (t, x)) Filter.atTop (𝓝 (f (t, x))) :=
      hf_unif.tendsto_at ⟨ht, mem_univ _⟩
    have heq : (fun r ↦ fₙ (φ r) (t, x + p)) = (fun r ↦ fₙ (φ r) (t, x)) := by
      funext r
      exact hper (φ r) t x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hf_iter_eq : ∀ k : ℕ, ∀ q ∈ U, iteratedFDeriv ℝ k f q = L k q := by
    intro k
    induction k with
    | zero =>
      intro q _
      ext y
      rw [iteratedFDeriv_zero_apply]
      have hy : y = ![] := Subsingleton.elim y ![]
      rw [hy]
      simp [f, e₀, continuousMultilinearCurryFin0_apply]
    | succ k ih =>
      intro q hq
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ ℝ × ℝ) E
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      have hev : iteratedFDeriv ℝ k f =ᶠ[𝓝 q] L k :=
        Filter.eventually_of_mem (hU_open.mem_nhds hq) ih
      rw [hev.fderiv_eq, (hL_hasFDeriv k q hq).fderiv]
      exact curry.symm_apply_apply _
  have hf_iter_unif : ∀ k : ℕ,
      TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (φ r)))
        (iteratedFDeriv ℝ k f) Filter.atTop U := fun k ↦
    ((hL_unif k).mono hU_sub_S).congr_right fun q hq ↦ (hf_iter_eq k q hq).symm
  exact ⟨φ, f, hφ_mono, hf_smooth, hf_per, hf_unif, hf_iter_unif⟩

/-- Simultaneous smooth periodic compactness for a pair of sequences `(fₙ, gₙ)` valued in
finite-dimensional real normed spaces `E₁` and `E₂`, derived from
`exists_subseq_tendsto_smooth_periodic` with `E = E₁ × E₂`. -/
theorem exists_subseq_tendsto_smooth_periodic_prod
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {a b p : ℝ} (hab : a < b) (hp : 0 < p)
    {fₙ : ℕ → ℝ × ℝ → E₁} {gₙ : ℕ → ℝ × ℝ → E₂}
    (hf_smooth : ∀ n, ContDiff ℝ ∞ (fₙ n))
    (hg_smooth : ∀ n, ContDiff ℝ ∞ (gₙ n))
    (hper : ∀ n (t : ℝ), Periodic (fun x ↦ fₙ n (t, x)) p ∧ Periodic (fun x ↦ gₙ n (t, x)) p)
    (hbd₁ : ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (fₙ n) (t, x)‖ ≤ C)
    (hbd₂ : ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (gₙ n) (t, x)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : ℝ × ℝ → E₁) (g : ℝ × ℝ → E₂),
      StrictMono φ ∧
      (ContDiffOn ℝ ∞ f (Ioo a b ×ˢ univ) ∧ ContDiffOn ℝ ∞ g (Ioo a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, Periodic (fun x ↦ f (t, x)) p ∧ Periodic (fun x ↦ g (t, x)) p) ∧
      (TendstoUniformlyOn (fun r ↦ fₙ (φ r)) f Filter.atTop (Icc a b ×ˢ univ) ∧
        TendstoUniformlyOn (fun r ↦ gₙ (φ r)) g Filter.atTop (Icc a b ×ˢ univ)) ∧
      (∀ k : ℕ,
        TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (φ r)))
          (iteratedFDeriv ℝ k f) Filter.atTop (Ioo a b ×ˢ univ) ∧
        TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (gₙ (φ r)))
          (iteratedFDeriv ℝ k g) Filter.atTop (Ioo a b ×ˢ univ)) := by
  let hₙ : ℕ → ℝ × ℝ → E₁ × E₂ := fun n z ↦ (fₙ n z, gₙ n z)
  have hh_smooth : ∀ n, ContDiff ℝ ∞ (hₙ n) := fun n ↦ (hf_smooth n).prodMk (hg_smooth n)
  have hh_per : ∀ n (t : ℝ), Periodic (fun x ↦ hₙ n (t, x)) p := fun n t x ↦
    Prod.ext ((hper n t).1 x) ((hper n t).2 x)
  have hh_bd : ∀ k : ℕ, ∃ C : ℝ, ∀ n, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (hₙ n) (t, x)‖ ≤ C := by
    intro k
    obtain ⟨C₁, hC₁⟩ := hbd₁ k
    obtain ⟨C₂, hC₂⟩ := hbd₂ k
    refine ⟨max C₁ C₂, fun n t ht x ↦ ?_⟩
    have hprod : iteratedFDeriv ℝ k (hₙ n) (t, x) =
        (iteratedFDeriv ℝ k (fₙ n) (t, x)).prod (iteratedFDeriv ℝ k (gₙ n) (t, x)) :=
      iteratedFDeriv_prodMk ((hf_smooth n).contDiffAt.of_le (by simp))
        ((hg_smooth n).contDiffAt.of_le (by simp)) le_rfl
    rw [hprod]
    refine ContinuousMultilinearMap.opNorm_le_bound
      (le_max_of_le_left ((norm_nonneg _).trans (hC₁ n t ht x))) fun m ↦ ?_
    rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
    exact max_le
      ((iteratedFDeriv ℝ k (fₙ n) (t, x)).le_opNorm m |>.trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_left (hC₁ n t ht x))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
      ((iteratedFDeriv ℝ k (gₙ n) (t, x)).le_opNorm m |>.trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (hC₂ n t ht x))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
  obtain ⟨φ, h, hφ_mono, hh_sm, hh_per_lim, hh_unif, hh_iter⟩ :=
    exists_subseq_tendsto_smooth_periodic hab hp hh_smooth hh_per hh_bd
  let f : ℝ × ℝ → E₁ := fun z ↦ (h z).1
  let g : ℝ × ℝ → E₂ := fun z ↦ (h z).2
  have hf_sm : ContDiffOn ℝ ∞ f (Ioo a b ×ˢ univ) :=
    (ContinuousLinearMap.fst ℝ E₁ E₂).contDiff.comp_contDiffOn hh_sm
  have hg_sm : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ univ) :=
    (ContinuousLinearMap.snd ℝ E₁ E₂).contDiff.comp_contDiffOn hh_sm
  have hf_unif : TendstoUniformlyOn (fun r ↦ fₙ (φ r)) f Filter.atTop (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.fst ℝ E₁ E₂).uniformContinuous.comp_tendstoUniformlyOn hh_unif
  have hg_unif : TendstoUniformlyOn (fun r ↦ gₙ (φ r)) g Filter.atTop (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.snd ℝ E₁ E₂).uniformContinuous.comp_tendstoUniformlyOn hh_unif
  have hU_open : IsOpen (Ioo a b ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hf_iter : ∀ k : ℕ,
      TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (fₙ (φ r)))
        (iteratedFDeriv ℝ k f) Filter.atTop (Ioo a b ×ˢ univ) := by
    intro k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hk := (Metric.tendstoUniformlyOn_iff.mp (hh_iter k)) ε hε
    refine hk.mono fun r hr z hz ↦ ?_
    have h_eq : h = fun w ↦ (f w, g w) := funext fun _ ↦ rfl
    have h1_at : ContDiffAt ℝ k (fₙ (φ r)) z := (hf_smooth (φ r)).contDiffAt.of_le (by simp)
    have h2_at : ContDiffAt ℝ k (gₙ (φ r)) z := (hg_smooth (φ r)).contDiffAt.of_le (by simp)
    have hf_at : ContDiffAt ℝ k f z := (hf_sm.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)
    have hg_at : ContDiffAt ℝ k g z := (hg_sm.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)
    have hprod_r : iteratedFDeriv ℝ k (hₙ (φ r)) z =
        (iteratedFDeriv ℝ k (fₙ (φ r)) z).prod (iteratedFDeriv ℝ k (gₙ (φ r)) z) :=
      iteratedFDeriv_prodMk h1_at h2_at le_rfl
    have hprod_lim : iteratedFDeriv ℝ k h z =
        (iteratedFDeriv ℝ k f z).prod (iteratedFDeriv ℝ k g z) := by
      simpa only [← h_eq] using iteratedFDeriv_prodMk hf_at hg_at le_rfl
    have hnorm : ‖iteratedFDeriv ℝ k f z - iteratedFDeriv ℝ k (fₙ (φ r)) z‖ ≤
        ‖iteratedFDeriv ℝ k h z - iteratedFDeriv ℝ k (hₙ (φ r)) z‖ := by
      rw [hprod_r, hprod_lim]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
      have hfst :
          ‖(iteratedFDeriv ℝ k f z - iteratedFDeriv ℝ k (fₙ (φ r)) z) m‖ ≤
            ‖((iteratedFDeriv ℝ k f z).prod (iteratedFDeriv ℝ k g z) -
              (iteratedFDeriv ℝ k (fₙ (φ r)) z).prod (iteratedFDeriv ℝ k (gₙ (φ r)) z)) m‖ := by
        rw [sub_apply, sub_apply,
          ContinuousMultilinearMap.prod_apply, ContinuousMultilinearMap.prod_apply,
          Prod.norm_def]
        exact le_max_left _ _
      exact hfst.trans (ContinuousMultilinearMap.le_opNorm _ m)
    have hrz := hr z hz
    rw [dist_eq_norm] at hrz ⊢
    exact hnorm.trans_lt hrz
  have hg_iter : ∀ k : ℕ,
      TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ k (gₙ (φ r)))
        (iteratedFDeriv ℝ k g) Filter.atTop (Ioo a b ×ˢ univ) := by
    intro k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hk := (Metric.tendstoUniformlyOn_iff.mp (hh_iter k)) ε hε
    refine hk.mono fun r hr z hz ↦ ?_
    have h_eq : h = fun w ↦ (f w, g w) := funext fun _ ↦ rfl
    have h1_at : ContDiffAt ℝ k (fₙ (φ r)) z := (hf_smooth (φ r)).contDiffAt.of_le (by simp)
    have h2_at : ContDiffAt ℝ k (gₙ (φ r)) z := (hg_smooth (φ r)).contDiffAt.of_le (by simp)
    have hf_at : ContDiffAt ℝ k f z := (hf_sm.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)
    have hg_at : ContDiffAt ℝ k g z := (hg_sm.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)
    have hprod_r : iteratedFDeriv ℝ k (hₙ (φ r)) z =
        (iteratedFDeriv ℝ k (fₙ (φ r)) z).prod (iteratedFDeriv ℝ k (gₙ (φ r)) z) :=
      iteratedFDeriv_prodMk h1_at h2_at le_rfl
    have hprod_lim : iteratedFDeriv ℝ k h z =
        (iteratedFDeriv ℝ k f z).prod (iteratedFDeriv ℝ k g z) := by
      simpa only [← h_eq] using iteratedFDeriv_prodMk hf_at hg_at le_rfl
    have hnorm : ‖iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k (gₙ (φ r)) z‖ ≤
        ‖iteratedFDeriv ℝ k h z - iteratedFDeriv ℝ k (hₙ (φ r)) z‖ := by
      rw [hprod_r, hprod_lim]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
      have hsnd :
          ‖(iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k (gₙ (φ r)) z) m‖ ≤
            ‖((iteratedFDeriv ℝ k f z).prod (iteratedFDeriv ℝ k g z) -
              (iteratedFDeriv ℝ k (fₙ (φ r)) z).prod (iteratedFDeriv ℝ k (gₙ (φ r)) z)) m‖ := by
        rw [sub_apply, sub_apply,
          ContinuousMultilinearMap.prod_apply, ContinuousMultilinearMap.prod_apply,
          Prod.norm_def]
        exact le_max_right _ _
      exact hsnd.trans (ContinuousMultilinearMap.le_opNorm _ m)
    have hrz := hr z hz
    rw [dist_eq_norm] at hrz ⊢
    exact hnorm.trans_lt hrz
  refine ⟨φ, f, g, hφ_mono, ⟨hf_sm, hg_sm⟩, fun t ht ↦ ?_, ⟨hf_unif, hg_unif⟩,
    fun k ↦ ⟨hf_iter k, hg_iter k⟩⟩
  exact ⟨fun x ↦ congr_arg Prod.fst (hh_per_lim t ht x),
    fun x ↦ congr_arg Prod.snd (hh_per_lim t ht x)⟩

/-- Uniform convergence of first partial derivatives `∂_t` and `∂_x` on an open set
`U ⊆ ℝ × ℝ` follows from uniform convergence of `iteratedFDeriv ℝ 1`. -/
theorem tendstoUniformlyOn_partialDeriv_of_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {fₙ : ℕ → ℝ × ℝ → E} {f : ℝ × ℝ → E}
    (hfₙ : ∀ r, DifferentiableOn ℝ (fₙ r) U)
    (hf : DifferentiableOn ℝ f U)
    (h1 : TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ 1 (fₙ r))
      (iteratedFDeriv ℝ 1 f) Filter.atTop U) :
    TendstoUniformlyOn (fun r (q : ℝ × ℝ) ↦ deriv (fun τ ↦ fₙ r (τ, q.2)) q.1)
      (fun (q : ℝ × ℝ) ↦ deriv (fun τ ↦ f (τ, q.2)) q.1) Filter.atTop U ∧
    TendstoUniformlyOn (fun r (q : ℝ × ℝ) ↦ deriv (fun y ↦ fₙ r (q.1, y)) q.2)
      (fun (q : ℝ × ℝ) ↦ deriv (fun y ↦ f (q.1, y)) q.2) Filter.atTop U := by
  let evT : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) E →L[ℝ] E :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) E (fun _ ↦ (1, 0))
  let evX : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) E →L[ℝ] E :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) E (fun _ ↦ (0, 1))
  have ht_eq : ∀ (g : ℝ × ℝ → E), DifferentiableOn ℝ g U → ∀ q ∈ U,
      deriv (fun τ ↦ g (τ, q.2)) q.1 = evT (iteratedFDeriv ℝ 1 g q) := by
    intro g hg q hq
    have hdiff := (hg.differentiableAt (hU.mem_nhds hq)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ (τ, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hcmp : HasDerivAt (fun τ ↦ g (τ, q.2)) (fderiv ℝ g q (1, 0)) q.1 :=
      hdiff.comp_hasDerivAt q.1 hline
    rw [hcmp.deriv]
    simp [evT, iteratedFDeriv_one_apply]
  have hx_eq : ∀ (g : ℝ × ℝ → E), DifferentiableOn ℝ g U → ∀ q ∈ U,
      deriv (fun y ↦ g (q.1, y)) q.2 = evX (iteratedFDeriv ℝ 1 g q) := by
    intro g hg q hq
    have hdiff := (hg.differentiableAt (hU.mem_nhds hq)).hasFDerivAt
    have hline : HasDerivAt (fun y : ℝ ↦ (q.1, y)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hcmp : HasDerivAt (fun y ↦ g (q.1, y)) (fderiv ℝ g q (0, 1)) q.2 :=
      hdiff.comp_hasDerivAt q.2 hline
    rw [hcmp.deriv]
    simp [evX, iteratedFDeriv_one_apply]
  constructor
  · have h_ev := evT.uniformContinuous.comp_tendstoUniformlyOn h1
    exact (h_ev.congr_right fun q hq ↦ (ht_eq f hf q hq).symm).congr
      (Filter.Eventually.of_forall fun r q hq ↦ (ht_eq (fₙ r) (hfₙ r) q hq).symm)
  · have h_ev := evX.uniformContinuous.comp_tendstoUniformlyOn h1
    exact (h_ev.congr_right fun q hq ↦ (hx_eq f hf q hq).symm).congr
      (Filter.Eventually.of_forall fun r q hq ↦ (hx_eq (fₙ r) (hfₙ r) q hq).symm)

/-- Pointwise convergence of first partial derivatives `∂_t` and `∂_x` at any point `(t, x) ∈ U`
of an open set `U ⊆ ℝ × ℝ` from uniform convergence of `iteratedFDeriv ℝ 1`. -/
theorem tendsto_partialDeriv_of_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {fₙ : ℕ → ℝ × ℝ → E} {f : ℝ × ℝ → E}
    (hfₙ : ∀ r, DifferentiableOn ℝ (fₙ r) U)
    (hf : DifferentiableOn ℝ f U)
    (h1 : TendstoUniformlyOn (fun r ↦ iteratedFDeriv ℝ 1 (fₙ r))
      (iteratedFDeriv ℝ 1 f) Filter.atTop U)
    {t x : ℝ} (htx : (t, x) ∈ U) :
    Filter.Tendsto (fun r ↦ deriv (fun τ ↦ fₙ r (τ, x)) t) Filter.atTop
      (𝓝 (deriv (fun τ ↦ f (τ, x)) t)) ∧
    Filter.Tendsto (fun r ↦ deriv (fun y ↦ fₙ r (t, y)) x) Filter.atTop
      (𝓝 (deriv (fun y ↦ f (t, y)) x)) := by
  obtain ⟨ht, hx⟩ := tendstoUniformlyOn_partialDeriv_of_iteratedFDeriv hU hfₙ hf h1
  exact ⟨ht.tendsto_at htx, hx.tendsto_at htx⟩

end PaperLib.Analysis.Calculus
