module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Autonomous Pontryagin Beltrami Identity and Examples

Autonomous Pontryagin Beltrami constancy identity under measurable bounded controls without
compactness, boundedness, or convexity assumptions on the control restraint set `Ω ⊆ V`. Along any
autonomous Pontryagin extremal `(x, p, u)` on `[a, b]` (`a < b`) in finite-dimensional real inner
product and normed spaces, restricting the Hamiltonian supremum envelope to the bounded control
image `S = u '' D` of the dense full-measure maximization locus `D ⊆ [a, b]` yields a Lipschitz
(hence absolutely continuous) envelope whose derivative vanishes almost everywhere by Fermat's
interior extremum theorem and adjoint cancellation. Sequential compactness in finite-dimensional `V`
then upgrades the resulting constant `c` to the pointwise least upper bound of
`v ↦ ⟪p t, f (x t, v)⟫_ℝ` over all of `Ω` at every `t ∈ [a, b]`.

## Main declarations

* `PaperLib.Dynamics.exists_const_hamiltonian_of_pontryagin_extremal`: autonomous Pontryagin
  Beltrami identity on `[a, b]` (`a < b`) for arbitrary `Ω : Set V`, yielding almost-everywhere
  constancy, global pointwise upper bound on `[a, b] × Ω`, and pointwise `IsLUB` over `Ω`.
* `PaperLib.Dynamics.exists_const_hamiltonian_of_pontryagin_extremal_of_le`: weak-inequality
  (`a ≤ b`) almost-everywhere constancy corollary.
* `PaperLib.Dynamics.beltramiOscillatorField`, `PaperLib.Dynamics.beltramiOscillatorControl`,
  `PaperLib.Dynamics.beltramiOscillatorAdjoint`, `PaperLib.Dynamics.beltramiOscillatorState`,
  `PaperLib.Dynamics.beltramiOscillator_pontryagin_const_hamiltonian`: planar forced harmonic
  oscillator on `EuclideanSpace ℝ (Fin 2)` over `[0, 4]` with discontinuous bang-bang control
  switching at `π` and velocity-corner state trajectory, attaining constant Hamiltonian `1`.
* `PaperLib.Dynamics.not_exists_ae_const_hamiltonian_time_dependent`: sharpness counterexample
  showing that explicitly time-dependent dynamics `f_t(x, v) = t * v` on `[0, 1]` satisfy the
  non-autonomous Pontryagin equations while violating almost-everywhere Hamiltonian constancy.

## References

* Frank H. Clarke, *Optimization and Nonsmooth Analysis*, Classics in Applied Mathematics 5,
  SIAM (1990), DOI `10.1137/1.9781611971309`.
* Piermarco Cannarsa and Carlo Sinestrari, *Semiconcave Functions, Hamilton-Jacobi Equations,
  and Optimal Control*, Birkhäuser (2004), DOI `10.1007/b138356`.
* Hubert Halkin, *Necessary Conditions for Optimal Control Problems with Infinite Horizons*,
  Econometrica (1974), DOI `10.2307/1911976`.
* Lucien W. Neustadt, *Synthesizing time optimal control systems*, Journal of Mathematical
  Analysis and Applications (1960), DOI `10.1016/0022-247x(60)90015-9`.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace PaperLib.Dynamics

/-! ### Density, Lipschitz velocity, and restricted supremum helpers -/

section Helpers

/-- Any predicate `P` holding restricted-a.e. on `Icc a b` (`a < b`) holds at some point of
`Icc a b` within `δ` of any prescribed `t ∈ Icc a b`. -/
private lemma exists_mem_abs_sub_lt_of_ae_restrict_Icc {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP_ae : ∀ᵐ s ∂volume.restrict (Icc a b), P s) {t : ℝ} (ht : t ∈ Icc a b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ Icc a b, P s ∧ |s - t| < δ := by
  by_contra! h_empty
  let l : ℝ := max a (t - δ)
  let r : ℝ := min b (t + δ)
  have hlr : l < r := max_lt_iff.mpr ⟨lt_min hab (by linarith [ht.1]),
    lt_min (by linarith [ht.2]) (by linarith)⟩
  have hsub_Icc : Ioo l r ⊆ Icc a b := fun s hs ↦
    ⟨(le_max_left _ _).trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  have hae_not : ∀ᵐ s : ℝ, s ∉ Ioo l r := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hP_ae] with s hs hs_mem
    have hs_Icc : s ∈ Icc a b := hsub_Icc hs_mem
    have hP_s : P s := hs hs_Icc
    have hl_lt : t - δ < s := (le_max_right a (t - δ)).trans_lt hs_mem.1
    have hr_lt : s < t + δ := hs_mem.2.trans_le (min_le_right b (t + δ))
    have habs : |s - t| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    exact (h_empty s hs_Icc hP_s).not_gt habs
  have hvol_zero : volume (Ioo l r) = 0 := measure_eq_zero_iff_ae_notMem.mpr hae_not
  rw [Real.volume_Ioo] at hvol_zero
  have hpos : (0 : ENNReal) < ENNReal.ofReal (r - l) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hlr)
  exact hpos.ne' hvol_zero

/-- Sequence approximation inside a full-measure subset `D ⊆ Icc a b` (`a < b`). -/
private lemma exists_seq_tendsto_of_ae_restrict_Icc {a b : ℝ} (hab : a < b) {D : Set ℝ}
    (hD_ae : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ D) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ D) ∧ Tendsto seq atTop (𝓝 t) := by
  have h_ex : ∀ n : ℕ, ∃ s ∈ D, |s - t| < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨s, -, hsD, hdist⟩ := exists_mem_abs_sub_lt_of_ae_restrict_Icc hab hD_ae ht
      (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨s, hsD, hdist⟩
  choose seq hseq_D hseq_dist using h_ex
  refine ⟨seq, hseq_D, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hseq_dist n).trans (lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN)

/-- An absolutely continuous curve in a finite-dimensional real normed space whose almost-everywhere
derivative is bounded by `C` on `Icc a b` is `C`-Lipschitz on `Icc a b`. -/
private lemma lipschitzOnWith_of_ac_ae_hasDerivAt_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {γ w : ℝ → F} {a b : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (w t) t)
    (C : ℝ≥0) (hbound : ∀ t ∈ Icc a b, ‖w t‖ ≤ C) :
    LipschitzOnWith C γ (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hsub : uIcc t₁ t₂ ⊆ uIcc a b := uIcc_subset_uIcc (huIcc ▸ ht₁) (huIcc ▸ ht₂)
  have hγ_sub : AbsolutelyContinuousOnInterval γ t₁ t₂ := hγ.mono hsub
  have hw_sub : ∀ᵐ s : ℝ, s ∈ uIoc t₁ t₂ → HasDerivAt γ (w s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hs_mem
    exact hs (huIcc ▸ hsub (uIoc_subset_uIcc hs_mem))
  have hftc : ∫ s in t₁..t₂, w s = γ t₂ - γ t₁ :=
    hγ_sub.integral_eq_sub_of_ae_hasDerivAt hw_sub
  rw [dist_eq_norm, norm_sub_rev, ← hftc, Real.dist_eq, abs_sub_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
    hbound s (huIcc ▸ hsub (uIoc_subset_uIcc hs))

/-- Pointwise supremum over a nonempty parameter set `S` of uniformly bounded, uniformly
`K`-Lipschitz functions on `Icc a b` is `K`-Lipschitz on `Icc a b`. -/
private lemma lipschitzOnWith_sSup_image {α : Type*} {S : Set α} (hS : S.Nonempty)
    {Φ : α → ℝ → ℝ} {a b B : ℝ} {K : ℝ≥0}
    (hbdd : ∀ v ∈ S, ∀ t ∈ Icc a b, Φ v t ≤ B)
    (hlip : ∀ v ∈ S, ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, |Φ v t₁ - Φ v t₂| ≤ K * dist t₁ t₂) :
    LipschitzOnWith K (fun t ↦ sSup ((fun v ↦ Φ v t) '' S)) (Icc a b) := by
  have hbddAbove : ∀ t ∈ Icc a b, BddAbove ((fun v ↦ Φ v t) '' S) := by
    intro t ht
    refine ⟨B, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hbdd v hv t ht
  have h_one_side : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      sSup ((fun v ↦ Φ v t₁) '' S) - sSup ((fun v ↦ Φ v t₂) '' S) ≤ K * dist t₁ t₂ := by
    intro t₁ ht₁ t₂ ht₂
    rw [sub_le_iff_le_add']
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_le : Φ v t₂ ≤ sSup ((fun w ↦ Φ w t₂) '' S) :=
      le_csSup (hbddAbove t₂ ht₂) ⟨v, hv, rfl⟩
    have hv_lip : Φ v t₁ - Φ v t₂ ≤ K * dist t₁ t₂ :=
      (le_abs_self _).trans (hlip v hv t₁ ht₁ t₂ ht₂)
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, h_one_side t₁ ht₁ t₂ ht₂⟩
  have hsym := h_one_side t₂ ht₂ t₁ ht₁
  rw [dist_comm] at hsym
  linarith

end Helpers

/-! ### Autonomous Pontryagin Beltrami constancy -/

section BeltramiIdentity

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Autonomous Pontryagin Beltrami Identity** (without compactness or convexity of `Ω`).
For an autonomous controlled vector field `f : E × V → E` that is jointly continuous, `C¹` in the
state variable with jointly continuous state Jacobian, and an arbitrary control restraint set
`Ω : Set V`, let `(x, p, u)` be an extremal triple on `[a, b]` (`a < b`) with `x, p` absolutely
continuous, `u` taking values in `Ω` and bounded in norm on `[a, b]`, satisfying the state ODE,
backward adjoint ODE, and pointwise Hamiltonian maximization almost everywhere on `[a, b]`. Then
there exists a constant `c : ℝ` such that:
1. `⟪p t, f (x t, u t)⟫_ℝ = c` for almost every `t ∈ [a, b]`;
2. `⟪p t, f (x t, v)⟫_ℝ ≤ c` for every `t ∈ [a, b]` and every `v ∈ Ω`;
3. `c` is the least upper bound of `{⟪p t, f (x t, v)⟫_ℝ | v ∈ Ω}` at every `t ∈ [a, b]`. -/
theorem exists_const_hamiltonian_of_pontryagin_extremal
    {f : E × V → E} (hf_cont : Continuous f)
    (hf_c1 : ∀ v, ContDiff ℝ 1 (fun x ↦ f (x, v)))
    (hf_fderiv_cont : Continuous (fun q : E × V ↦ fderiv ℝ (fun x ↦ f (x, q.2)) q.1))
    {Ω : Set V} {a b : ℝ} (hab : a < b)
    {x p : ℝ → E} (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hp_ac : AbsolutelyContinuousOnInterval p a b)
    {u : ℝ → V} (hu_mem : ∀ t ∈ Icc a b, u t ∈ Ω)
    (hu_bdd : ∃ B : ℝ, ∀ t ∈ Icc a b, ‖u t‖ ≤ B)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f (x t, u t)) t)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt p (-((fderiv ℝ (fun y ↦ f (y, u t)) (x t)).adjoint (p t))) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ v ∈ Ω, inner ℝ (p t) (f (x t, v)) ≤ inner ℝ (p t) (f (x t, u t))) :
    ∃ c : ℝ,
      (∀ᵐ t ∂volume.restrict (Icc a b), inner ℝ (p t) (f (x t, u t)) = c) ∧
      (∀ t ∈ Icc a b, ∀ v ∈ Ω, inner ℝ (p t) (f (x t, v)) ≤ c) ∧
      (∀ t ∈ Icc a b, IsLUB ((fun v ↦ inner ℝ (p t) (f (x t, v))) '' Ω) c) := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  -- Step 1: Dense full-measure maximization locus `D` and bounded control image `S = u '' D`.
  let D : Set ℝ :=
    {t ∈ Icc a b | ∀ v ∈ Ω, inner ℝ (p t) (f (x t, v)) ≤ inner ℝ (p t) (f (x t, u t))}
  have hD_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ D := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmax] with t ht hmax_t
    exact ⟨ht, hmax_t⟩
  have hD_nonempty : D.Nonempty := by
    obtain ⟨s, -, hs, -⟩ := exists_mem_abs_sub_lt_of_ae_restrict_Icc hab hD_ae
      (left_mem_Icc.mpr hab.le) zero_lt_one
    exact ⟨s, hs⟩
  obtain ⟨B, hB⟩ := hu_bdd
  let Bu : ℝ := max B 0
  have hu_ball : ∀ t ∈ Icc a b, u t ∈ Metric.closedBall (0 : V) Bu := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hB t ht).trans (le_max_left B 0)
  let S : Set V := u '' D
  have hS_nonempty : S.Nonempty := hD_nonempty.image u
  have hS_sub_Ω : S ⊆ Ω := by
    rintro _ ⟨t, htD, rfl⟩
    exact hu_mem t htD.1
  have hS_ball : S ⊆ Metric.closedBall (0 : V) Bu := by
    rintro _ ⟨t, htD, rfl⟩
    exact hu_ball t htD.1
  -- Step 2: Uniform bounds on compact balls and Lipschitz regularity of `x` and `p`.
  obtain ⟨Rx₀, hRx₀⟩ := hx_ac.exists_bound
  obtain ⟨Rp₀, hRp₀⟩ := hp_ac.exists_bound
  let Rx : ℝ := max Rx₀ 0
  let Rp : ℝ := max Rp₀ 0
  have hRp_nonneg : 0 ≤ Rp := le_max_right Rp₀ 0
  have hx_norm : ∀ t ∈ Icc a b, ‖x t‖ ≤ Rx := fun t ht ↦
    (hRx₀ t (huIcc ▸ ht)).trans (le_max_left Rx₀ 0)
  have hp_norm : ∀ t ∈ Icc a b, ‖p t‖ ≤ Rp := fun t ht ↦
    (hRp₀ t (huIcc ▸ ht)).trans (le_max_left Rp₀ 0)
  let K_XV : Set (E × V) := Metric.closedBall (0 : E) Rx ×ˢ Metric.closedBall (0 : V) Bu
  have hK_compact : IsCompact K_XV :=
    (isCompact_closedBall (0 : E) Rx).prod (isCompact_closedBall (0 : V) Bu)
  obtain ⟨Kf₀, hKf₀⟩ := hK_compact.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨KJ₀, hKJ₀⟩ := hK_compact.exists_bound_of_continuousOn hf_fderiv_cont.continuousOn
  let Kf : ℝ := max Kf₀ 0
  let KJ : ℝ := max KJ₀ 0
  have hKf_nonneg : 0 ≤ Kf := le_max_right Kf₀ 0
  have hKJ_nonneg : 0 ≤ KJ := le_max_right KJ₀ 0
  have hf_bound : ∀ y ∈ Metric.closedBall (0 : E) Rx, ∀ v ∈ Metric.closedBall (0 : V) Bu,
      ‖f (y, v)‖ ≤ Kf := fun y hy v hv ↦
    (hKf₀ (y, v) ⟨hy, hv⟩).trans (le_max_left Kf₀ 0)
  have hJ_bound : ∀ y ∈ Metric.closedBall (0 : E) Rx, ∀ v ∈ Metric.closedBall (0 : V) Bu,
      ‖fderiv ℝ (fun z ↦ f (z, v)) y‖ ≤ KJ := fun y hy v hv ↦
    (hKJ₀ (y, v) ⟨hy, hv⟩).trans (le_max_left KJ₀ 0)
  have hx_ball : ∀ t ∈ Icc a b, x t ∈ Metric.closedBall (0 : E) Rx := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx_norm t ht
  have hx_lip : LipschitzOnWith ⟨Kf, hKf_nonneg⟩ x (Icc a b) :=
    lipschitzOnWith_of_ac_ae_hasDerivAt_bound hab.le hx_ac hx_deriv ⟨Kf, hKf_nonneg⟩
      fun t ht ↦ hf_bound (x t) (hx_ball t ht) (u t) (hu_ball t ht)
  have hp_lip : LipschitzOnWith ⟨KJ * Rp, mul_nonneg hKJ_nonneg hRp_nonneg⟩ p (Icc a b) := by
    refine lipschitzOnWith_of_ac_ae_hasDerivAt_bound hab.le hp_ac hp_deriv
      ⟨KJ * Rp, mul_nonneg hKJ_nonneg hRp_nonneg⟩ fun t ht ↦ ?_
    rw [norm_neg]
    calc ‖(fderiv ℝ (fun y ↦ f (y, u t)) (x t)).adjoint (p t)‖
      _ ≤ ‖(fderiv ℝ (fun y ↦ f (y, u t)) (x t)).adjoint‖ * ‖p t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun y ↦ f (y, u t)) (x t)‖ * ‖p t‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ KJ * Rp := mul_le_mul (hJ_bound (x t) (hx_ball t ht) (u t) (hu_ball t ht))
          (hp_norm t ht) (norm_nonneg _) hKJ_nonneg
  -- Step 3: Restricted Hamiltonian envelope `M_S` is Lipschitz and hence absolutely continuous.
  let g : V → ℝ → ℝ := fun v t ↦ inner ℝ (p t) (f (x t, v))
  have hg_bdd : ∀ v ∈ S, ∀ t ∈ Icc a b, g v t ≤ Rp * Kf := fun v hv t ht ↦ by
    calc inner ℝ (p t) (f (x t, v))
      _ ≤ |inner ℝ (p t) (f (x t, v))| := le_abs_self _
      _ ≤ ‖p t‖ * ‖f (x t, v)‖ := abs_real_inner_le_norm _ _
      _ ≤ Rp * Kf := mul_le_mul (hp_norm t ht)
          (hf_bound (x t) (hx_ball t ht) v (hS_ball hv)) (norm_nonneg _) hRp_nonneg
  let Kg : ℝ≥0 := ⟨2 * KJ * Rp * Kf, by positivity⟩
  have hg_lip : ∀ v ∈ S, ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      |g v t₁ - g v t₂| ≤ Kg * dist t₁ t₂ := by
    intro v hv t₁ ht₁ t₂ ht₂
    have hsplit : g v t₁ - g v t₂ =
        inner ℝ (p t₁ - p t₂) (f (x t₁, v)) + inner ℝ (p t₂) (f (x t₁, v) - f (x t₂, v)) := by
      simp only [g, inner_sub_left, inner_sub_right]; ring
    have hf_sub : ‖f (x t₁, v) - f (x t₂, v)‖ ≤ KJ * ‖x t₁ - x t₂‖ :=
      (convex_closedBall (0 : E) Rx).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ (hf_c1 v).differentiable one_ne_zero y)
        (fun y hy ↦ hJ_bound y hy v (hS_ball hv)) (hx_ball t₂ ht₂) (hx_ball t₁ ht₁)
    have hx_dist : ‖x t₁ - x t₂‖ ≤ Kf * dist t₁ t₂ := by
      rw [← dist_eq_norm]; exact hx_lip.dist_le_mul t₁ ht₁ t₂ ht₂
    have hp_dist : ‖p t₁ - p t₂‖ ≤ (KJ * Rp) * dist t₁ t₂ := by
      rw [← dist_eq_norm]; exact hp_lip.dist_le_mul t₁ ht₁ t₂ ht₂
    rw [hsplit]
    calc |inner ℝ (p t₁ - p t₂) (f (x t₁, v)) + inner ℝ (p t₂) (f (x t₁, v) - f (x t₂, v))|
      _ ≤ |inner ℝ (p t₁ - p t₂) (f (x t₁, v))| +
            |inner ℝ (p t₂) (f (x t₁, v) - f (x t₂, v))| := abs_add_le _ _
      _ ≤ ‖p t₁ - p t₂‖ * ‖f (x t₁, v)‖ + ‖p t₂‖ * ‖f (x t₁, v) - f (x t₂, v)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ ((KJ * Rp) * dist t₁ t₂) * Kf + Rp * (KJ * (Kf * dist t₁ t₂)) := by
          refine add_le_add
            (mul_le_mul hp_dist (hf_bound (x t₁) (hx_ball t₁ ht₁) v (hS_ball hv))
              (norm_nonneg _) (by positivity))
            (mul_le_mul (hp_norm t₂ ht₂)
              (hf_sub.trans (mul_le_mul_of_nonneg_left hx_dist hKJ_nonneg))
              (norm_nonneg _) hRp_nonneg)
      _ = Kg * dist t₁ t₂ := by
          have hKg : (Kg : ℝ) = 2 * KJ * Rp * Kf := rfl
          rw [hKg]; ring
  let M_S : ℝ → ℝ := fun t ↦ sSup ((fun v ↦ g v t) '' S)
  have hMS_bddAbove : ∀ t ∈ Icc a b, BddAbove ((fun v ↦ g v t) '' S) := by
    intro t ht; refine ⟨Rp * Kf, ?_⟩; rintro _ ⟨v, hv, rfl⟩; exact hg_bdd v hv t ht
  have hMS_eq_on_D : ∀ t ∈ D, M_S t = inner ℝ (p t) (f (x t, u t)) := by
    intro t htD
    apply le_antisymm
    · refine csSup_le (hS_nonempty.image _) ?_
      rintro _ ⟨v, hvS, rfl⟩
      exact htD.2 v (hS_sub_Ω hvS)
    · exact le_csSup (hMS_bddAbove t htD.1) ⟨u t, ⟨t, htD, rfl⟩, rfl⟩
  have hMS_lip : LipschitzOnWith Kg M_S (uIcc a b) := by
    rw [huIcc]
    exact lipschitzOnWith_sSup_image hS_nonempty hg_bdd hg_lip
  have hMS_ac : AbsolutelyContinuousOnInterval M_S a b := hMS_lip.absolutelyContinuousOnInterval
  -- Step 4: `M_S` has zero derivative a.e. on `Icc a b`, hence is constant `c`.
  have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  have hMS_deriv_zero : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt M_S 0 t := by
    filter_upwards [hne_a, hne_b, (ae_restrict_iff' measurableSet_Icc).mp hD_ae,
      hMS_ac.ae_differentiableAt,
      (ae_restrict_iff' measurableSet_Icc).mp hx_deriv,
      (ae_restrict_iff' measurableSet_Icc).mp hp_deriv] with
      t hta htb htD hMS_diff hxt hpt ht_uIcc
    have ht_Icc : t ∈ Icc a b := huIcc ▸ ht_uIcc
    have ht_Ioo : t ∈ Ioo a b := ⟨ht_Icc.1.lt_of_ne' hta, ht_Icc.2.lt_of_ne htb⟩
    let v₀ : V := u t
    have hv₀_S : v₀ ∈ S := ⟨t, htD ht_Icc, rfl⟩
    let A : E →L[ℝ] E := fderiv ℝ (fun y ↦ f (y, v₀)) (x t)
    have hfx_deriv : HasDerivAt (fun s ↦ f (x s, v₀)) (A (f (x t, v₀))) t :=
      HasFDerivAt.comp_hasDerivAt t (((hf_c1 v₀).differentiable one_ne_zero (x t)).hasFDerivAt)
        (hxt ht_Icc)
    have hg_deriv : HasDerivAt (g v₀) 0 t := by
      refine ((hpt ht_Icc).inner ℝ hfx_deriv).congr_deriv ?_
      rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      ring
    have h_loc_min : IsLocalMin (fun s ↦ M_S s - g v₀ s) t := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self hs
      have hle : g v₀ s ≤ M_S s := le_csSup (hMS_bddAbove s hs_Icc) ⟨v₀, hv₀_S, rfl⟩
      have heq : M_S t = g v₀ t := hMS_eq_on_D t (htD ht_Icc)
      linarith
    have hMS_hd : HasDerivAt M_S (deriv M_S t) t := (hMS_diff ht_uIcc).hasDerivAt
    have hsub_zero : deriv M_S t - 0 = 0 := h_loc_min.hasDerivAt_eq_zero (hMS_hd.sub hg_deriv)
    exact hMS_hd.congr_deriv (by linarith)
  obtain ⟨c, hc⟩ := hMS_ac.const_of_ae_hasDerivAt_zero hMS_deriv_zero
  have hMS_const : ∀ t ∈ Icc a b, M_S t = c := fun t ht ↦ hc t (huIcc ▸ ht)
  -- Step 5: Verify a.e. constancy, global pointwise upper bound, and pointwise `IsLUB`.
  have hae_const : ∀ᵐ t ∂volume.restrict (Icc a b), inner ℝ (p t) (f (x t, u t)) = c := by
    filter_upwards [hD_ae] with t htD
    rw [← hMS_eq_on_D t htD, hMS_const t htD.1]
  have hx_cont : ContinuousOn x (Icc a b) := huIcc ▸ hx_ac.continuousOn
  have hp_cont : ContinuousOn p (Icc a b) := huIcc ▸ hp_ac.continuousOn
  have h_upper : ∀ t ∈ Icc a b, ∀ v ∈ Ω, inner ℝ (p t) (f (x t, v)) ≤ c := by
    intro t ht v hv
    obtain ⟨seq, hseq_D, hseq_tend⟩ := exists_seq_tendsto_of_ae_restrict_Icc hab hD_ae ht
    have hseq_nhdsW : Tendsto seq atTop (𝓝[Icc a b] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
        (Eventually.of_forall fun n ↦ (hseq_D n).1)
    have hφ_cont : ContinuousOn (fun s ↦ inner ℝ (p s) (f (x s, v))) (Icc a b) :=
      hp_cont.inner (hf_cont.comp_continuousOn (hx_cont.prodMk continuousOn_const))
    have hφ_tend : Tendsto (fun n ↦ inner ℝ (p (seq n)) (f (x (seq n), v))) atTop
        (𝓝 (inner ℝ (p t) (f (x t, v)))) :=
      (hφ_cont t ht).tendsto.comp hseq_nhdsW
    refine le_of_tendsto' hφ_tend fun n ↦ ?_
    calc inner ℝ (p (seq n)) (f (x (seq n), v))
      _ ≤ inner ℝ (p (seq n)) (f (x (seq n), u (seq n))) := (hseq_D n).2 v hv
      _ = M_S (seq n) := (hMS_eq_on_D (seq n) (hseq_D n)).symm
      _ = c := hMS_const (seq n) (hseq_D n).1
  refine ⟨c, hae_const, h_upper, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact h_upper t ht v hv
  · intro c' hc'
    obtain ⟨seq, hseq_D, hseq_tend⟩ := exists_seq_tendsto_of_ae_restrict_Icc hab hD_ae ht
    obtain ⟨v_lim, -, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_closedBall (0 : V) Bu).tendsto_subseq fun n ↦ hu_ball (seq n) (hseq_D n).1
    have hsub_tend : Tendsto (seq ∘ φ) atTop (𝓝 t) := hseq_tend.comp hφ_mono.tendsto_atTop
    have hsub_nhdsW : Tendsto (seq ∘ φ) atTop (𝓝[Icc a b] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_tend
        (Eventually.of_forall fun n ↦ (hseq_D (φ n)).1)
    have hx_sub : Tendsto (fun n ↦ x (seq (φ n))) atTop (𝓝 (x t)) :=
      (hx_cont t ht).tendsto.comp hsub_nhdsW
    have hp_sub : Tendsto (fun n ↦ p (seq (φ n))) atTop (𝓝 (p t)) :=
      (hp_cont t ht).tendsto.comp hsub_nhdsW
    have h_joint_tend :
        Tendsto (fun n ↦ inner ℝ (p (seq (φ n))) (f (x (seq (φ n)), u (seq (φ n))))) atTop
          (𝓝 (inner ℝ (p t) (f (x t, v_lim)))) :=
      hp_sub.inner (hf_cont.tendsto _ |>.comp (hx_sub.prodMk_nhds hu_tend))
    have h_const_seq :
        (fun n ↦ inner ℝ (p (seq (φ n))) (f (x (seq (φ n)), u (seq (φ n))))) = fun _ ↦ c := by
      ext n
      rw [← hMS_eq_on_D (seq (φ n)) (hseq_D (φ n)), hMS_const (seq (φ n)) (hseq_D (φ n)).1]
    have hc_eq : inner ℝ (p t) (f (x t, v_lim)) = c :=
      tendsto_nhds_unique h_joint_tend (h_const_seq ▸ tendsto_const_nhds)
    have h_fixed_tend :
        Tendsto (fun n ↦ inner ℝ (p t) (f (x t, u (seq (φ n))))) atTop
          (𝓝 (inner ℝ (p t) (f (x t, v_lim)))) :=
      tendsto_const_nhds.inner (hf_cont.tendsto _ |>.comp (tendsto_const_nhds.prodMk_nhds hu_tend))
    have h_le_c' : inner ℝ (p t) (f (x t, v_lim)) ≤ c' :=
      le_of_tendsto' h_fixed_tend fun n ↦
        hc' ⟨u (seq (φ n)), hu_mem (seq (φ n)) (hseq_D (φ n)).1, rfl⟩
    linarith

/-- **Autonomous Pontryagin Beltrami Identity (`a ≤ b` form).**
Under the same hypotheses as
`PaperLib.Dynamics.exists_const_hamiltonian_of_pontryagin_extremal` with `hab : a ≤ b`, the
Hamiltonian `t ↦ ⟪p t, f (x t, u t)⟫_ℝ` equals a constant `c : ℝ` almost everywhere on `[a, b]`. -/
theorem exists_const_hamiltonian_of_pontryagin_extremal_of_le
    {f : E × V → E} (hf_cont : Continuous f)
    (hf_c1 : ∀ v, ContDiff ℝ 1 (fun x ↦ f (x, v)))
    (hf_fderiv_cont : Continuous (fun q : E × V ↦ fderiv ℝ (fun x ↦ f (x, q.2)) q.1))
    {Ω : Set V} {a b : ℝ} (hab : a ≤ b)
    {x p : ℝ → E} (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hp_ac : AbsolutelyContinuousOnInterval p a b)
    {u : ℝ → V} (hu_mem : ∀ t ∈ Icc a b, u t ∈ Ω)
    (hu_bdd : ∃ B : ℝ, ∀ t ∈ Icc a b, ‖u t‖ ≤ B)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f (x t, u t)) t)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt p (-((fderiv ℝ (fun y ↦ f (y, u t)) (x t)).adjoint (p t))) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ v ∈ Ω, inner ℝ (p t) (f (x t, v)) ≤ inner ℝ (p t) (f (x t, u t))) :
    ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), inner ℝ (p t) (f (x t, u t)) = c := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨inner ℝ (p a) (f (x a, u a)), by simp⟩
  · obtain ⟨c, hc, -, -⟩ := exists_const_hamiltonian_of_pontryagin_extremal hf_cont hf_c1
      hf_fderiv_cont hlt hx_ac hp_ac hu_mem hu_bdd hx_deriv hp_deriv hmax
    exact ⟨c, hc⟩

end BeltramiIdentity

/-! ### Discontinuous bang-bang harmonic oscillator and non-autonomous counterexample -/

section Examples

/-- Planar forced harmonic oscillator vector field `f((x₀, x₁), v) = (x₁, -x₀ + v)` on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def beltramiOscillatorField (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![q.1 1, -q.1 0 + q.2]

theorem beltramiOscillatorField_def (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    beltramiOscillatorField q = WithLp.toLp 2 ![q.1 1, -q.1 0 + q.2] := by rfl

@[simp, grind =]
theorem beltramiOscillatorField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    beltramiOscillatorField (x, v) 0 = x 1 := by rfl

@[simp, grind =]
theorem beltramiOscillatorField_apply_one (x : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    beltramiOscillatorField (x, v) 1 = -x 0 + v := by rfl

/-- Discontinuous bang-bang control `u(t) = if 0 ≤ sin t then 1 else -1` switching at `t = π`. -/
noncomputable def beltramiOscillatorControl (t : ℝ) : ℝ :=
  if 0 ≤ Real.sin t then 1 else -1

theorem beltramiOscillatorControl_def (t : ℝ) :
    beltramiOscillatorControl t = if 0 ≤ Real.sin t then 1 else -1 := by rfl

theorem beltramiOscillatorControl_apply (t : ℝ) :
    beltramiOscillatorControl t = if 0 ≤ Real.sin t then 1 else -1 := by rfl

/-- Smooth adjoint curve `p(t) = (-cos t, sin t)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def beltramiOscillatorAdjoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.cos t, Real.sin t]

theorem beltramiOscillatorAdjoint_def (t : ℝ) :
    beltramiOscillatorAdjoint t = WithLp.toLp 2 ![-Real.cos t, Real.sin t] := by rfl

@[simp, grind =]
theorem beltramiOscillatorAdjoint_apply_zero (t : ℝ) :
    beltramiOscillatorAdjoint t 0 = -Real.cos t := by rfl

@[simp, grind =]
theorem beltramiOscillatorAdjoint_apply_one (t : ℝ) :
    beltramiOscillatorAdjoint t 1 = Real.sin t := by rfl

/-- Continuous piecewise-smooth state curve `x : ℝ → EuclideanSpace ℝ (Fin 2)` with a genuine
velocity corner at `t = π`, solving `x'(t) = beltramiOscillatorField (x t, u t)` on `[0, 4]`. -/
noncomputable def beltramiOscillatorState (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ Real.pi then
    WithLp.toLp 2 ![1 - Real.cos t - Real.sin t, Real.sin t - Real.cos t]
  else
    WithLp.toLp 2 ![-1 - 3 * Real.cos t - Real.sin t, 3 * Real.sin t - Real.cos t]

theorem beltramiOscillatorState_def (t : ℝ) :
    beltramiOscillatorState t =
      if t ≤ Real.pi then
        WithLp.toLp 2 ![1 - Real.cos t - Real.sin t, Real.sin t - Real.cos t]
      else
        WithLp.toLp 2 ![-1 - 3 * Real.cos t - Real.sin t, 3 * Real.sin t - Real.cos t] := by rfl

@[simp, grind =]
theorem beltramiOscillatorState_of_le_pi {t : ℝ} (ht : t ≤ Real.pi) :
    beltramiOscillatorState t =
      WithLp.toLp 2 ![1 - Real.cos t - Real.sin t, Real.sin t - Real.cos t] := by
  simp [beltramiOscillatorState, ht]

@[simp, grind =]
theorem beltramiOscillatorState_of_pi_lt {t : ℝ} (ht : Real.pi < t) :
    beltramiOscillatorState t =
      WithLp.toLp 2 ![-1 - 3 * Real.cos t - Real.sin t, 3 * Real.sin t - Real.cos t] := by
  simp [beltramiOscillatorState, ht.not_ge]

private lemma sin_neg_of_pi_lt_of_lt_two_pi {t : ℝ} (h₁ : Real.pi < t) (h₂ : t < 2 * Real.pi) :
    Real.sin t < 0 := by
  have hpos : 0 < Real.sin (t - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at hpos
  linarith

private lemma toLp_fin2_eq_smul_single (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_euclideanFin2 {g₀ g₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt g₀ d₀ t) (h₁ : HasDerivAt g₁ d₁ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![g₀ s, g₁ s]) (WithLp.toLp 2 ![d₀, d₁]) t := by
  have hfun : (fun s ↦ (WithLp.toLp 2 ![g₀ s, g₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ g₀ s • EuclideanSpace.single 0 1 + g₁ s • EuclideanSpace.single 1 1 :=
    funext fun s ↦ toLp_fin2_eq_smul_single (g₀ s) (g₁ s)
  rw [hfun, toLp_fin2_eq_smul_single]
  exact (h₀.smul_const _).add (h₁.smul_const _)

private lemma continuous_euclideanFin2 {g₀ g₁ : ℝ → ℝ}
    (h₀ : Continuous g₀) (h₁ : Continuous g₁) :
    Continuous (fun s ↦ (WithLp.toLp 2 ![g₀ s, g₁ s] : EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun s ↦ (WithLp.toLp 2 ![g₀ s, g₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ g₀ s • EuclideanSpace.single 0 1 + g₁ s • EuclideanSpace.single 1 1 :=
    funext fun s ↦ toLp_fin2_eq_smul_single (g₀ s) (g₁ s)
  rw [hfun]
  exact (h₀.smul continuous_const).add (h₁.smul continuous_const)

private lemma beltramiOscillator_linear_eq :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x v, beltramiOscillatorField (x, v) = A x + v • WithLp.toLp 2 ![0, 1]) ∧
      (∀ x v, fderiv ℝ (fun y ↦ beltramiOscillatorField (y, v)) x = A) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), -(A.adjoint p) = WithLp.toLp 2 ![p 1, -p 0]) := by
  let A_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, -x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := A_lin.toContinuousLinearMap
  have h_eq : ∀ x v, beltramiOscillatorField (x, v) = A x + v • WithLp.toLp 2 ![0, 1] := by
    intro x v; ext i; fin_cases i <;> simp [beltramiOscillatorField, A, A_lin]
  have h_fd : ∀ x v, fderiv ℝ (fun y ↦ beltramiOscillatorField (y, v)) x = A := by
    intro x v
    have hfun : (fun y ↦ beltramiOscillatorField (y, v)) =
        fun y ↦ A y + v • WithLp.toLp 2 ![0, 1] :=
      funext fun y ↦ h_eq y v
    rw [hfun]
    exact (A.hasFDerivAt.add_const _).fderiv
  refine ⟨A, h_eq, h_fd, fun p ↦ ?_⟩
  apply ext_inner_right ℝ
  intro y
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  simp [EuclideanSpace.inner_eq_star_dotProduct, A, A_lin, Matrix.vecHead, Matrix.vecTail]

/-- **Bang-bang harmonic oscillator example for the autonomous Beltrami identity.**
On `EuclideanSpace ℝ (Fin 2)` over `[0, 4]` with control restraint set `[-1, 1]`, the forced
harmonic oscillator with discontinuous bang-bang control switching at `t = π ∈ (0, 4)` satisfies
every hypothesis of `PaperLib.Dynamics.exists_const_hamiltonian_of_pontryagin_extremal`, switches
control values between `t = 0` (`1`) and `t = 4` (`-1`), and maintains constant Hamiltonian `c = 1`
almost everywhere on `[0, 4]` with pointwise least upper bound `1` everywhere on `[0, 4]`. -/
theorem beltramiOscillator_pontryagin_const_hamiltonian :
    beltramiOscillatorControl 0 = 1 ∧
    beltramiOscillatorControl 4 = -1 ∧
    Continuous beltramiOscillatorField ∧
    (∀ v, ContDiff ℝ 1 (fun x ↦ beltramiOscillatorField (x, v))) ∧
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      fderiv ℝ (fun x ↦ beltramiOscillatorField (x, q.2)) q.1) ∧
    AbsolutelyContinuousOnInterval beltramiOscillatorState 0 4 ∧
    AbsolutelyContinuousOnInterval beltramiOscillatorAdjoint 0 4 ∧
    (∀ t ∈ Icc (0 : ℝ) 4, beltramiOscillatorControl t ∈ Icc (-1 : ℝ) 1) ∧
    (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 4, ‖beltramiOscillatorControl t‖ ≤ B) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4),
      HasDerivAt beltramiOscillatorState
        (beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t)) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4),
      HasDerivAt beltramiOscillatorAdjoint
        (-((fderiv ℝ (fun y ↦ beltramiOscillatorField (y, beltramiOscillatorControl t))
          (beltramiOscillatorState t)).adjoint (beltramiOscillatorAdjoint t))) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4), ∀ v ∈ Icc (-1 : ℝ) 1,
      inner ℝ (beltramiOscillatorAdjoint t)
        (beltramiOscillatorField (beltramiOscillatorState t, v)) ≤
      inner ℝ (beltramiOscillatorAdjoint t)
        (beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t))) ∧
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4),
      inner ℝ (beltramiOscillatorAdjoint t)
        (beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t)) = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 4,
      IsLUB ((fun v ↦ inner ℝ (beltramiOscillatorAdjoint t)
        (beltramiOscillatorField (beltramiOscillatorState t, v))) '' Icc (-1 : ℝ) 1) 1) := by
  obtain ⟨A, hA_eq, hA_fd, hA_adj⟩ := beltramiOscillator_linear_eq
  have hu0 : beltramiOscillatorControl 0 = 1 := by simp [beltramiOscillatorControl]
  have hsin4_neg : Real.sin 4 < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi Real.pi_lt_four (by linarith [Real.pi_gt_three])
  have hu4 : beltramiOscillatorControl 4 = -1 := by
    simp [beltramiOscillatorControl, hsin4_neg.not_ge]
  have hf_cont : Continuous beltramiOscillatorField := by
    have hfun : beltramiOscillatorField =
        fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ A q.1 + q.2 • WithLp.toLp 2 ![0, 1] :=
      funext fun q ↦ hA_eq q.1 q.2
    rw [hfun]
    exact (A.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hf_c1 : ∀ v, ContDiff ℝ 1 (fun x ↦ beltramiOscillatorField (x, v)) := fun v ↦ by
    have hfun : (fun x ↦ beltramiOscillatorField (x, v)) =
        fun x ↦ A x + v • WithLp.toLp 2 ![0, 1] := funext fun x ↦ hA_eq x v
    rw [hfun]
    exact A.contDiff.add contDiff_const
  have hf_fd_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      fderiv ℝ (fun x ↦ beltramiOscillatorField (x, q.2)) q.1) := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        fderiv ℝ (fun x ↦ beltramiOscillatorField (x, q.2)) q.1) = fun _ ↦ A :=
      funext fun q ↦ hA_fd q.1 q.2
    rw [hfun]; exact continuous_const
  -- Continuity and off-`{π}` derivative of `beltramiOscillatorState`
  have hx_cont_all : Continuous beltramiOscillatorState := by
    refine Continuous.if_le
      (continuous_euclideanFin2 (by fun_prop) (by fun_prop))
      (continuous_euclideanFin2 (by fun_prop) (by fun_prop))
      continuous_id continuous_const (fun t ht ↦ ?_)
    subst ht; ext i; fin_cases i <;> simp; norm_num
  have hx_deriv_off : ∀ t ∈ Ioo (0 : ℝ) 4 \ {Real.pi},
      HasDerivAt beltramiOscillatorState
        (beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t)) t := by
    rintro t ⟨ht_Ioo, ht_ne⟩
    rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp ht_ne) with ht_lt | ht_gt
    · have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_Ioo.1 ht_lt
      have hu_t : beltramiOscillatorControl t = 1 := by
        simp [beltramiOscillatorControl, hsin_pos.le]
      have h_br : HasDerivAt
          (fun s ↦ WithLp.toLp 2 ![1 - Real.cos s - Real.sin s, Real.sin s - Real.cos s])
          (WithLp.toLp 2 ![Real.sin t - Real.cos t, Real.cos t + Real.sin t]) t :=
        hasDerivAt_euclideanFin2
          ((((hasDerivAt_const t 1).sub (Real.hasDerivAt_cos t)).sub
            (Real.hasDerivAt_sin t)).congr_deriv (by ring))
          (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      have h_eq_nhds : beltramiOscillatorState =ᶠ[𝓝 t]
          fun s ↦ WithLp.toLp 2 ![1 - Real.cos s - Real.sin s, Real.sin s - Real.cos s] := by
        filter_upwards [Iio_mem_nhds ht_lt] with s hs
        exact beltramiOscillatorState_of_le_pi hs.le
      refine (h_br.congr_of_eventuallyEq h_eq_nhds).congr_deriv ?_
      rw [beltramiOscillatorState_of_le_pi ht_lt.le, hu_t]
      ext i; fin_cases i <;> simp [beltramiOscillatorField]; ring
    · have hsin_neg : Real.sin t < 0 :=
        sin_neg_of_pi_lt_of_lt_two_pi ht_gt (ht_Ioo.2.trans (by linarith [Real.pi_gt_three]))
      have hu_t : beltramiOscillatorControl t = -1 := by
        simp [beltramiOscillatorControl, hsin_neg.not_ge]
      have h_br : HasDerivAt
          (fun s ↦ WithLp.toLp 2 ![-1 - 3 * Real.cos s - Real.sin s,
            3 * Real.sin s - Real.cos s])
          (WithLp.toLp 2 ![3 * Real.sin t - Real.cos t, 3 * Real.cos t + Real.sin t]) t :=
        hasDerivAt_euclideanFin2
          ((((hasDerivAt_const t (-1)).sub ((Real.hasDerivAt_cos t).const_mul 3)).sub
            (Real.hasDerivAt_sin t)).congr_deriv (by ring))
          ((((Real.hasDerivAt_sin t).const_mul 3).sub
            (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      have h_eq_nhds : beltramiOscillatorState =ᶠ[𝓝 t]
          fun s ↦ WithLp.toLp 2 ![-1 - 3 * Real.cos s - Real.sin s,
            3 * Real.sin s - Real.cos s] := by
        filter_upwards [Ioi_mem_nhds ht_gt] with s hs
        exact beltramiOscillatorState_of_pi_lt hs
      refine (h_br.congr_of_eventuallyEq h_eq_nhds).congr_deriv ?_
      rw [beltramiOscillatorState_of_pi_lt ht_gt, hu_t]
      ext i; fin_cases i <;> simp [beltramiOscillatorField]; ring
  have hu_meas : Measurable beltramiOscillatorControl :=
    Measurable.ite (measurableSet_Ici.preimage Real.continuous_sin.measurable)
      measurable_const measurable_const
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 4, beltramiOscillatorControl t ∈ Icc (-1 : ℝ) 1 := by
    intro t _; simp only [beltramiOscillatorControl]; split_ifs <;> constructor <;> norm_num
  have hu_norm : ∀ t, ‖beltramiOscillatorControl t‖ ≤ 1 := by
    intro t; simp only [beltramiOscillatorControl]; split_ifs <;> norm_num
  have hu_int : IntervalIntegrable beltramiOscillatorControl volume 0 4 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hu_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun t ↦ hu_norm t
  have hf_int : IntervalIntegrable
      (fun t ↦ beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t))
      volume 0 4 := by
    have hfun : (fun t ↦ beltramiOscillatorField
        (beltramiOscillatorState t, beltramiOscillatorControl t)) =
        fun t ↦ A (beltramiOscillatorState t) +
          beltramiOscillatorControl t • WithLp.toLp 2 ![0, 1] :=
      funext fun t ↦ hA_eq (beltramiOscillatorState t) (beltramiOscillatorControl t)
    rw [hfun]
    exact ((A.continuous.comp hx_cont_all).intervalIntegrable 0 4).add
      ⟨hu_int.1.smul_const _, hu_int.2.smul_const _⟩
  have hx_ac : AbsolutelyContinuousOnInterval beltramiOscillatorState 0 4 :=
    hx_cont_all.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (countable_singleton Real.pi)
      (fun t ht ↦ hx_deriv_off t (by simpa [min_eq_left, max_eq_right] using ht)) hf_int
  -- Adjoint AC and derivative
  have hp_deriv_all : ∀ t : ℝ, HasDerivAt beltramiOscillatorAdjoint
      (-((fderiv ℝ (fun y ↦ beltramiOscillatorField (y, beltramiOscillatorControl t))
        (beltramiOscillatorState t)).adjoint (beltramiOscillatorAdjoint t))) t := by
    intro t
    rw [hA_fd, hA_adj]
    refine (hasDerivAt_euclideanFin2 (Real.hasDerivAt_cos t).neg
      (Real.hasDerivAt_sin t)).congr_deriv ?_
    ext i; fin_cases i <;> simp [beltramiOscillatorAdjoint]
  have hp_c1 : ContDiff ℝ 1 beltramiOscillatorAdjoint := by
    have hfun : beltramiOscillatorAdjoint = fun t ↦
        (-Real.cos t) • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1 :=
      funext fun t ↦ toLp_fin2_eq_smul_single (-Real.cos t) (Real.sin t)
    rw [hfun]
    exact ((Real.contDiff_cos.neg.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const))
  have hp_ac : AbsolutelyContinuousOnInterval beltramiOscillatorAdjoint 0 4 :=
    hp_c1.contDiffOn.absolutelyContinuousOnInterval
  -- Almost-everywhere state derivative on `[0, 4]`
  have hx_deriv_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4),
      HasDerivAt beltramiOscillatorState
        (beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne4 : ∀ᵐ t : ℝ, t ≠ 4 := by simp [ae_iff, measure_singleton]
    have hnepi : ∀ᵐ t : ℝ, t ≠ Real.pi := by simp [ae_iff, measure_singleton]
    filter_upwards [hne0, hne4, hnepi] with t ht0 ht4 htpi ht
    exact hx_deriv_off t ⟨⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht4⟩, htpi⟩
  have hp_deriv_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4),
      HasDerivAt beltramiOscillatorAdjoint
        (-((fderiv ℝ (fun y ↦ beltramiOscillatorField (y, beltramiOscillatorControl t))
          (beltramiOscillatorState t)).adjoint (beltramiOscillatorAdjoint t))) t :=
    Eventually.of_forall hp_deriv_all
  -- Pointwise Hamiltonian value = 1 and maximization on `[0, 4]`
  have hH_val_and_max : ∀ t ∈ Icc (0 : ℝ) 4,
      inner ℝ (beltramiOscillatorAdjoint t)
        (beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t)) = 1 ∧
      ∀ v ∈ Icc (-1 : ℝ) 1,
        inner ℝ (beltramiOscillatorAdjoint t)
          (beltramiOscillatorField (beltramiOscillatorState t, v)) ≤ 1 := by
    intro t ht
    by_cases hle : t ≤ Real.pi
    · have hsin_nonneg : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 hle
      have hu_t : beltramiOscillatorControl t = 1 := by
        simp [beltramiOscillatorControl, hsin_nonneg]
      have h_inner : ∀ v : ℝ, inner ℝ (beltramiOscillatorAdjoint t)
          (beltramiOscillatorField (beltramiOscillatorState t, v)) =
          1 + (v - 1) * Real.sin t := by
        intro v
        rw [beltramiOscillatorState_of_le_pi hle]
        simp [EuclideanSpace.inner_eq_star_dotProduct,
          beltramiOscillatorAdjoint, beltramiOscillatorField, Matrix.vecHead, Matrix.vecTail]
        linarith [Real.sin_sq_add_cos_sq t]
      refine ⟨by rw [hu_t, h_inner 1]; ring, fun v hv ↦ ?_⟩
      rw [h_inner v]
      nlinarith [hv.2, hsin_nonneg]
    · push Not at hle
      have hsin_neg : Real.sin t < 0 :=
        sin_neg_of_pi_lt_of_lt_two_pi hle (ht.2.trans_lt (by linarith [Real.pi_gt_three]))
      have hu_t : beltramiOscillatorControl t = -1 := by
        simp [beltramiOscillatorControl, hsin_neg.not_ge]
      have h_inner : ∀ v : ℝ, inner ℝ (beltramiOscillatorAdjoint t)
          (beltramiOscillatorField (beltramiOscillatorState t, v)) =
          1 + (v + 1) * Real.sin t := by
        intro v
        rw [beltramiOscillatorState_of_pi_lt hle]
        simp [EuclideanSpace.inner_eq_star_dotProduct,
          beltramiOscillatorAdjoint, beltramiOscillatorField, Matrix.vecHead, Matrix.vecTail]
        linarith [Real.sin_sq_add_cos_sq t]
      refine ⟨by rw [hu_t, h_inner (-1)]; ring, fun v hv ↦ ?_⟩
      rw [h_inner v]
      nlinarith [hv.1, hsin_neg]
  have hmax_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4), ∀ v ∈ Icc (-1 : ℝ) 1,
      inner ℝ (beltramiOscillatorAdjoint t)
        (beltramiOscillatorField (beltramiOscillatorState t, v)) ≤
      inner ℝ (beltramiOscillatorAdjoint t)
        (beltramiOscillatorField (beltramiOscillatorState t, beltramiOscillatorControl t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht v hv
    rw [(hH_val_and_max t ht).1]
    exact (hH_val_and_max t ht).2 v hv
  obtain ⟨c, hc_ae, -, hc_lub⟩ := exists_const_hamiltonian_of_pontryagin_extremal
    hf_cont hf_c1 hf_fd_cont (by norm_num : (0 : ℝ) < 4) hx_ac hp_ac hu_mem
    ⟨1, fun t _ ↦ hu_norm t⟩ hx_deriv_ae hp_deriv_ae hmax_ae
  have hc_one : c = 1 := by
    have h_eq1 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 4),
        inner ℝ (beltramiOscillatorAdjoint t)
          (beltramiOscillatorField (beltramiOscillatorState t,
            beltramiOscillatorControl t)) = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hH_val_and_max t ht).1
    obtain ⟨s, -, hs, -⟩ := exists_mem_abs_sub_lt_of_ae_restrict_Icc (by norm_num : (0 : ℝ) < 4)
      (hc_ae.and h_eq1) (left_mem_Icc.mpr (by norm_num)) zero_lt_one
    linarith [hs.1, hs.2]
  subst hc_one
  exact ⟨hu0, hu4, hf_cont, hf_c1, hf_fd_cont, hx_ac, hp_ac, hu_mem, ⟨1, fun t _ ↦ hu_norm t⟩,
    hx_deriv_ae, hp_deriv_ae, hmax_ae, hc_ae, hc_lub⟩

/-- **Sharpness counterexample for non-autonomous dynamics.**
For the explicitly time-dependent scalar field `f_t(x, v) = t * v` on `[0, 1]` with control
restraint set `[-1, 1]`, the curves `x(t) = t ^ 2 / 2`, `p(t) = 1`, and `u(t) = 1` are absolutely
continuous and bounded on `[0, 1]`, satisfy `x'(t) = f_t(x(t), u(t))` and `p'(t) = 0` everywhere,
and maximize `v ↦ p(t) * f_t(x(t), v)` over `[-1, 1]` at every `t ∈ [0, 1]`, yet the Hamiltonian
`t ↦ p(t) * f_t(x(t), u(t))` is not almost everywhere equal to any constant `c : ℝ` on `[0, 1]`. -/
theorem not_exists_ae_const_hamiltonian_time_dependent :
    let x : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let p : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun _ ↦ 1
    AbsolutelyContinuousOnInterval x 0 1 ∧
    AbsolutelyContinuousOnInterval p 0 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (-1 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (t * u t) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p 0 t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1, p t * (t * v) ≤ p t * (t * u t)) ∧
    ¬ ∃ c : ℝ, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), p t * (t * u t) = c := by
  dsimp only
  have hx_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  refine ⟨hx_c1.contDiffOn.absolutelyContinuousOnInterval,
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring),
    fun t _ ↦ hasDerivAt_const t 1,
    fun t ht v hv ↦ by nlinarith [ht.1, hv.2], ?_⟩
  rintro ⟨c, hc⟩
  have h_left : ∃ s ∈ Ioo (0 : ℝ) (1 / 3), s = c := by
    have hae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) (1 / 3)), (1 : ℝ) * (s * 1) = c :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (by norm_num)) le_rfl) hc
    obtain ⟨s, -, hs, hdist⟩ :=
      exists_mem_abs_sub_lt_of_ae_restrict_Icc (by norm_num : (0 : ℝ) < 1 / 3)
        hae (show (1 / 6 : ℝ) ∈ Icc 0 (1 / 3) by norm_num) (by norm_num : (0 : ℝ) < 1 / 6)
    rw [abs_sub_lt_iff] at hdist
    exact ⟨s, ⟨by linarith, by linarith⟩, by linarith [hs]⟩
  have h_right : ∃ s ∈ Ioo (2 / 3 : ℝ) 1, s = c := by
    have hae : ∀ᵐ s ∂volume.restrict (Icc (2 / 3 : ℝ) 1), (1 : ℝ) * (s * 1) = c :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc_left (by norm_num)) le_rfl) hc
    obtain ⟨s, -, hs, hdist⟩ :=
      exists_mem_abs_sub_lt_of_ae_restrict_Icc (by norm_num : (2 / 3 : ℝ) < 1)
        hae (show (5 / 6 : ℝ) ∈ Icc (2 / 3) 1 by norm_num) (by norm_num : (0 : ℝ) < 1 / 6)
    rw [abs_sub_lt_iff] at hdist
    exact ⟨s, ⟨by linarith, by linarith⟩, by linarith [hs]⟩
  obtain ⟨s₁, hs₁, rfl⟩ := h_left
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := h_right
  linarith [hs₁.2, hs₂.1, hs₂_eq]

end Examples

end PaperLib.Dynamics
