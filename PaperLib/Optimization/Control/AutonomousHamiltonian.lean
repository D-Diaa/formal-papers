module

public import PaperLib.Optimization.Control.SingularControl
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Autonomous Hamiltonian Conservation Under Pointwise Minimization

This module proves pointwise derivative vanishing, automatic continuity, and piecewise
conservation of the Pontryagin Hamiltonian along optimal controls of autonomous continuous-time
control problems without assuming differentiability of the control `u`:

1. **Frozen-control derivative vanishing** (`Dynamics.hasDerivAt_frozen_hamiltonian_zero`): along a
   state–costate pair solving the state and adjoint equations at `t₀` for a frozen control `v₀`,
   `t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) v₀` has derivative `0`
   at `t₀`.
2. **Fermat-envelope stationarity** (`Dynamics.hasDerivAt_hamiltonian_autonomous_zero_of_le`,
   `Dynamics.hasDerivAt_hamiltonian_autonomous_zero_of_isMinOn`): whenever `u` minimizes the
   Hamiltonian pointwise and `t ↦ H(x t, lam t, u t)` is differentiable at `t₀`, its derivative
   vanishes via `ψ(t) - H(x t, lam t, u t) ≥ 0` even when `u` is discontinuous.
3. **Automatic continuity and global conservation**
   (`Dynamics.continuousOn_hamiltonian_of_isCompact_minOn`,
   `Dynamics.hamiltonian_const_of_isCompact_minOn`): on a compact control set `Ω`, the minimized
   Hamiltonian is automatically continuous on `[a, b]` and therefore constant across finitely many
   switching breakpoints `F`.

## Main declarations

- `Dynamics.hasDerivAt_frozen_hamiltonian_zero`,
  `Dynamics.hasDerivAt_hamiltonian_autonomous_zero_of_le`,
  `Dynamics.hasDerivAt_hamiltonian_autonomous_zero_of_isMinOn`,
  `Dynamics.continuousOn_hamiltonian_of_isCompact_minOn`,
  `Dynamics.hamiltonian_const_of_isCompact_minOn`.
-/

public section

open Filter Function Set
open scoped Topology

namespace Dynamics

section AutonomousHamiltonianIsMin

/-- Derivative vanishing along an autonomous trajectory for a frozen constant control `v₀`:
if `x` solves `x'(t₀) = f (x t₀) v₀` and `lam` solves the backward adjoint equation for `v₀`, then
`t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) v₀` has derivative `0` at
`t₀`. -/
theorem hasDerivAt_frozen_hamiltonian_zero {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U → H} {L : H → U → ℝ} {x lam : ℝ → H} {t₀ : ℝ} {v₀ : U}
    (hx : HasDerivAt x (f (x t₀) v₀) t₀)
    (hlam : HasDerivAt lam
      (-(gradient (fun y ↦ L y v₀) (x t₀)) -
        (fderiv ℝ (fun y ↦ f y v₀) (x t₀)).adjoint (lam t₀)) t₀)
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y v₀) (x t₀))
    (hL_diff : DifferentiableAt ℝ (fun y ↦ L y v₀) (x t₀)) :
    HasDerivAt
      (fun t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) v₀) 0 t₀ := by
  have hL_grad : HasDerivAt (fun t ↦ L (x t) v₀)
      (inner ℝ (gradient (fun y ↦ L y v₀) (x t₀)) (f (x t₀) v₀)) t₀ := by
    have hg := hL_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t₀ hx
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hg
  have hfx : HasDerivAt (fun t ↦ f (x t) v₀)
      (fderiv ℝ (fun y ↦ f y v₀) (x t₀) (f (x t₀) v₀)) t₀ :=
    hf_diff.hasFDerivAt.comp_hasDerivAt t₀ hx
  have h_in := hlam.inner ℝ hfx
  have hsum := hL_grad.add h_in
  refine hsum.congr_deriv ?_
  rw [inner_sub_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- **Pointwise stationarity of the autonomous Hamiltonian without differentiating `u`.**
If `x` and `lam` satisfy the state and backward adjoint equations at `t₀ ∈ (a, b)`,
`H(x t, lam t, u t) ≤ H(x t, lam t, u t₀)` on `(a, b)`, and `h(t) := H(x t, lam t, u t)` has
derivative `h'` at `t₀`, then `h' = 0` by Fermat's theorem applied to `ψ(t) - h(t) ≥ 0`. -/
theorem hasDerivAt_hamiltonian_autonomous_zero_of_le {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U → H} {L : H → U → ℝ} {x lam : ℝ → H} {u : ℝ → U} {a b t₀ h' : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hx : HasDerivAt x (f (x t₀) (u t₀)) t₀)
    (hlam : HasDerivAt lam
      (-(gradient (fun y ↦ L y (u t₀)) (x t₀)) -
        (fderiv ℝ (fun y ↦ f y (u t₀)) (x t₀)).adjoint (lam t₀)) t₀)
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y (u t₀)) (x t₀))
    (hL_diff : DifferentiableAt ℝ (fun y ↦ L y (u t₀)) (x t₀))
    (hle : ∀ t ∈ Ioo a b,
      pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) (u t) ≤
        pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) (u t₀))
    (hh : HasDerivAt
      (fun t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) (u t)) h' t₀) :
    h' = 0 := by
  let ψ : ℝ → ℝ :=
    fun t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) (u t₀)
  let h : ℝ → ℝ :=
    fun t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) (u t)
  have hψ : HasDerivAt ψ 0 t₀ := hasDerivAt_frozen_hamiltonian_zero hx hlam hf_diff hL_diff
  have hmin : IsLocalMin (fun t ↦ ψ t - h t) t₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    change ψ t₀ - h t₀ ≤ ψ t - h t
    have h0 : ψ t₀ - h t₀ = 0 := sub_self _
    rw [h0]
    exact sub_nonneg.mpr (hle t ht)
  have hfermat : 0 - h' = 0 := IsLocalMin.hasDerivAt_eq_zero hmin (hψ.sub hh)
  linarith

/-- **Pointwise stationarity of the minimized autonomous Hamiltonian (`IsMinOn` version).**
Whenever `u t₀ ∈ Ω`, `u t` minimizes `v ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀
(x t) (lam t) v` over `Ω` for all `t ∈ (a, b)`, and `t ↦ H(x t, lam t, u t)` has derivative `h'`
at `t₀`, we have `h' = 0` without assuming differentiability of `u`. -/
theorem hasDerivAt_hamiltonian_autonomous_zero_of_isMinOn {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → U → H} {L : H → U → ℝ} {Ω : Set U} {x lam : ℝ → H} {u : ℝ → U}
    {a b t₀ h' : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hx : HasDerivAt x (f (x t₀) (u t₀)) t₀)
    (hlam : HasDerivAt lam
      (-(gradient (fun y ↦ L y (u t₀)) (x t₀)) -
        (fderiv ℝ (fun y ↦ f y (u t₀)) (x t₀)).adjoint (lam t₀)) t₀)
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y (u t₀)) (x t₀))
    (hL_diff : DifferentiableAt ℝ (fun y ↦ L y (u t₀)) (x t₀))
    (hu₀ : u t₀ ∈ Ω)
    (hmin : ∀ t ∈ Ioo a b,
      IsMinOn (fun v ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) v)
        Ω (u t))
    (hh : HasDerivAt
      (fun t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) t₀ (x t) (lam t) (u t)) h' t₀) :
    h' = 0 :=
  hasDerivAt_hamiltonian_autonomous_zero_of_le ht₀ hx hlam hf_diff hL_diff
    (fun t ht ↦ hmin t ht hu₀) hh

/-- **Automatic continuity of the minimized autonomous Hamiltonian over a compact control set.**
If `Ω : Set U` is compact, `f` and `L` are jointly continuous on `H × Ω`, `x` and `lam` are
continuous on `[a, b]`, and `u t ∈ Ω` minimizes `v ↦ H(x t, lam t, v)` over `Ω` on `[a, b]`, then
`t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x t) (lam t) (u t)` is continuous on
`[a, b]`. -/
theorem continuousOn_hamiltonian_of_isCompact_minOn {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace U]
    {f : H → U → H} {L : H → U → ℝ} {Ω : Set U} (hΩ : IsCompact Ω)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Ω))
    (hL_cont : ContinuousOn (Function.uncurry L) (univ ×ˢ Ω))
    {x lam : ℝ → H} {u : ℝ → U} {a b : ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hlam_cont : ContinuousOn lam (Icc a b))
    (hu_mem : ∀ t ∈ Icc a b, u t ∈ Ω)
    (hmin : ∀ t ∈ Icc a b,
      IsMinOn (fun v ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x t) (lam t) v)
        Ω (u t)) :
    ContinuousOn
      (fun t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x t) (lam t) (u t))
      (Icc a b) := by
  let Hfun : (H × H) × U → ℝ := fun q ↦ L q.1.1 q.2 + inner ℝ q.1.2 (f q.1.1 q.2)
  have hH_cont : ContinuousOn Hfun ((univ ×ˢ univ) ×ˢ Ω) := by
    have hf' : ContinuousOn (fun q : (H × H) × U ↦ f q.1.1 q.2) ((univ ×ˢ univ) ×ˢ Ω) :=
      hf_cont.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨trivial, hq.2⟩
    have hL' : ContinuousOn (fun q : (H × H) × U ↦ L q.1.1 q.2) ((univ ×ˢ univ) ×ˢ Ω) :=
      hL_cont.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨trivial, hq.2⟩
    exact hL'.add (continuous_fst.snd.continuousOn.inner hf')
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hex : ∀ v : Ω, ∃ Uv : Set (H × H), Uv ∈ 𝓝 (x t₀, lam t₀) ∧
      ∃ Wv : Set U, IsOpen Wv ∧ v.1 ∈ Wv ∧
      ∀ q ∈ Uv, ∀ w ∈ Wv ∩ Ω, |Hfun (q, w) - Hfun ((x t₀, lam t₀), v.1)| < ε / 2 := by
    intro v
    have hct := hH_cont ((x t₀, lam t₀), v.1) ⟨⟨trivial, trivial⟩, v.2⟩
    rw [ContinuousWithinAt, show ((univ ×ˢ univ : Set (H × H)) ×ˢ Ω) = univ ×ˢ Ω by
        rw [univ_prod_univ],
      nhdsWithin_prod_eq, nhdsWithin_univ, tendsto_iff_dist_tendsto_zero] at hct
    obtain ⟨U₀, hU₀, W₀, hW₀, hbound⟩ := Filter.mem_prod_iff.mp (hct (gt_mem_nhds (half_pos hε)))
    obtain ⟨Wv, hWv_open, hv_mem, hW₁_sub⟩ := mem_nhdsWithin.mp hW₀
    refine ⟨U₀, hU₀, Wv, hWv_open, hv_mem, fun q hq w hw ↦ ?_⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Real.dist_eq] using
      hbound (mk_mem_prod hq (hW₁_sub hw))
  choose Uv hUv Wv hWv_open hv_mem hbound using hex
  have hcov : Ω ⊆ ⋃ v : Ω, Wv v := fun v hv ↦ mem_iUnion.mpr ⟨⟨v, hv⟩, hv_mem ⟨v, hv⟩⟩
  obtain ⟨s, hs⟩ := hΩ.elim_finite_subcover Wv hWv_open hcov
  let U_all : Set (H × H) := ⋂ v ∈ s, Uv v
  have hU_nhds : U_all ∈ 𝓝 (x t₀, lam t₀) :=
    (Filter.biInter_finset_mem s).mpr fun v _ ↦ hUv v
  have hcont_pair : ContinuousWithinAt (fun t ↦ (x t, lam t)) (Icc a b) t₀ :=
    (hx_cont t₀ ht₀).prodMk (hlam_cont t₀ ht₀)
  filter_upwards [hcont_pair.eventually hU_nhds, self_mem_nhdsWithin] with t htU ht_Icc
  have hdiff_unif : ∀ w ∈ Ω, |Hfun ((x t, lam t), w) - Hfun ((x t₀, lam t₀), w)| < ε := by
    intro w hw
    obtain ⟨v, hvs, hwv⟩ := mem_iUnion₂.mp (hs hw)
    have hq : (x t, lam t) ∈ Uv v := mem_iInter₂.mp htU v hvs
    have h1 := hbound v (x t, lam t) hq w ⟨hwv, hw⟩
    have h2 := hbound v (x t₀, lam t₀) (mem_of_mem_nhds (hUv v)) w ⟨hwv, hw⟩
    calc |Hfun ((x t, lam t), w) - Hfun ((x t₀, lam t₀), w)|
      _ = |(Hfun ((x t, lam t), w) - Hfun ((x t₀, lam t₀), v.1)) -
            (Hfun ((x t₀, lam t₀), w) - Hfun ((x t₀, lam t₀), v.1))| := by ring_nf
      _ ≤ |Hfun ((x t, lam t), w) - Hfun ((x t₀, lam t₀), v.1)| +
            |Hfun ((x t₀, lam t₀), w) - Hfun ((x t₀, lam t₀), v.1)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hupper : Hfun ((x t, lam t), u t) - Hfun ((x t₀, lam t₀), u t₀) < ε := by
    have hm : Hfun ((x t, lam t), u t) ≤ Hfun ((x t, lam t), u t₀) :=
      hmin t ht_Icc (hu_mem t₀ ht₀)
    have hu0 := hdiff_unif (u t₀) (hu_mem t₀ ht₀)
    linarith [(abs_lt.mp hu0).2]
  have hlower : -(ε) < Hfun ((x t, lam t), u t) - Hfun ((x t₀, lam t₀), u t₀) := by
    have hm : Hfun ((x t₀, lam t₀), u t₀) ≤ Hfun ((x t₀, lam t₀), u t) :=
      hmin t₀ ht₀ (hu_mem t ht_Icc)
    have hut := hdiff_unif (u t) (hu_mem t ht_Icc)
    linarith [(abs_lt.mp hut).1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨hlower, hupper⟩

/-- **Autonomous Hamiltonian conservation along piecewise-smooth minimizers over compact `Ω`.**
Suppose `Ω : Set U` is compact, `f` and `L` are jointly continuous on `H × Ω`, `x` and `lam` are
continuous on `[a, b]`, `u` pointwise minimizes `v ↦ H(x t, lam t, v)` over `Ω` on `[a, b]`, and
off a finite breakpoint set `F` in `(a, b)`, `x` and `lam` solve the state and adjoint equations
while `t ↦ H(x t, lam t, u t)` is differentiable. Then `t ↦ H(x t, lam t, u t)` is constant on
`[a, b]`. -/
theorem hamiltonian_const_of_isCompact_minOn {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace U]
    {f : H → U → H} {L : H → U → ℝ} {Ω : Set U} (hΩ : IsCompact Ω)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Ω))
    (hL_cont : ContinuousOn (Function.uncurry L) (univ ×ˢ Ω))
    {x lam : ℝ → H} {u : ℝ → U} {a b : ℝ} {F : Finset ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) (hlam_cont : ContinuousOn lam (Icc a b))
    (hu_mem : ∀ t ∈ Icc a b, u t ∈ Ω)
    (hmin : ∀ t ∈ Icc a b,
      IsMinOn (fun v ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x t) (lam t) v)
        Ω (u t))
    (hx_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (f (x t) (u t)) t)
    (hlam_deriv : ∀ t ∈ Ioo a b \ (F : Set ℝ),
      HasDerivAt lam
        (-(gradient (fun y ↦ L y (u t)) (x t)) -
          (fderiv ℝ (fun y ↦ f y (u t)) (x t)).adjoint (lam t)) t)
    (hf_diff : ∀ t ∈ Ioo a b \ (F : Set ℝ), DifferentiableAt ℝ (fun y ↦ f y (u t)) (x t))
    (hL_diff : ∀ t ∈ Ioo a b \ (F : Set ℝ), DifferentiableAt ℝ (fun y ↦ L y (u t)) (x t))
    (hh_diff : ∀ t ∈ Ioo a b \ (F : Set ℝ),
      DifferentiableAt ℝ
        (fun s ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x s) (lam s) (u s)) t) :
    ∀ t ∈ Icc a b,
      pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x t) (lam t) (u t) =
        pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x a) (lam a) (u a) := by
  let h : ℝ → ℝ := fun t ↦ pontryaginHamiltonian (fun _ ↦ f) (fun _ ↦ L) 0 (x t) (lam t) (u t)
  have hcont := continuousOn_hamiltonian_of_isCompact_minOn hΩ hf_cont hL_cont hx_cont hlam_cont
    hu_mem hmin
  refine eqOn_const_of_hasDerivAt_zero_off_finset (F := F) hcont fun t ht ↦ ?_
  have hd := (hh_diff t ht).hasDerivAt
  have h0 : deriv h t = 0 :=
    hasDerivAt_hamiltonian_autonomous_zero_of_isMinOn ht.1 (hx_deriv t ht) (hlam_deriv t ht)
      (hf_diff t ht) (hL_diff t ht) (hu_mem t (Ioo_subset_Icc_self ht.1))
      (fun s hs ↦ hmin s (Ioo_subset_Icc_self hs)) hd
  rwa [h0] at hd

end AutonomousHamiltonianIsMin

end Dynamics
