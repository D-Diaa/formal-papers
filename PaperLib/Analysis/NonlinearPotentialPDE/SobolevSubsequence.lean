/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BoccardoGallouet
public import PaperLib.Analysis.Sobolev.Duality.Basic

import PaperLib.MeasureTheory.Function.VitaliConvergence
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Sobolev Compactness, Diagonalization, Vitali Convergence, and Pointwise Tartar–Lindqvist

This module provides the functional-analytic tools and weak-compactness truncation extraction for
the Dal Maso–Murat–Orsina–Prignet renormalized stability theorem on a bounded open set `Ω ⊆ ℝ^N`:

1. Cantor diagonalization and weak/compact `W_0^{1,p}` and `L^p` convergence criteria (including
   weak lower semicontinuity of the `p`-Dirichlet energy, Urysohn-subsequence weak convergence,
   Egorov–Hölder weak `L^q` convergence, and Vitali strong `L^r` convergence).
2. Pointwise Tartar–Lindqvist convergence for all `1 < p < ∞`.
3. Compactness extraction of a subsequence with a.e.-finite limit `uLim` and weak `W_0^{1,p}` /
   strong `L^p` truncation limits `(tLim k, gradTruncLim k)` for every real `k > 0`.

## Main declarations

* `TauCeti.PDE.exists_diag_subseq`: Cantor diagonalization for subsequence-stable, shift-stable
  families of predicates.
* `TauCeti.PDE.tendsto_integral_inner_of_weak_w1p0`: gradient pairing limit under weak
  `W_0^{1,p}(Ω)` convergence.
* `TauCeti.PDE.integral_norm_rpow_le_of_weak_w1p0`: weak lower semicontinuity of the `p`-Dirichlet
  energy in `W_0^{1,p}(Ω)`.
* `TauCeti.PDE.exists_w1p0_subseq_weak_and_Lp`: Rellich–Kondrachov and weak `W_0^{1,p}(Ω)`
  subsequence extraction from uniformly bounded `p`-Dirichlet energies.
* `TauCeti.PDE.tendsto_toWeakSpace_of_bounded_of_ae`: Urysohn-subsequence weak convergence in
  `W_0^{1,p}(Ω)` from energy bounds and a.e. convergence.
* `TauCeti.PDE.tendsto_integral_inner_of_ae_of_bounded_eLpNorm`: weak `L^q` convergence on a
  finite measure space from a uniform `L^q` bound and a.e. convergence.
* `TauCeti.PDE.tendsto_eLpNorm_of_ae_of_bounded_rpow`: Vitali strong `L^r` convergence on a finite
  measure space from a uniform `L^{r'}` bound (`1 ≤ r < r'`) and a.e. convergence.
* `TauCeti.PDE.tendsto_of_inner_pLaplaceVec_sub_tendsto_zero`: pointwise Tartar–Lindqvist
  convergence for all `1 < p < ∞`.
* `TauCeti.PDE.exists_subseq_trunc_weak_compact`: weak-compactness extraction for sequences of
  `IsSignedRenormalizedPLaplaceSol` solutions with uniformly bounded total variation and singular
  masses.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

attribute [local instance] W1p0.instNormedAddCommGroup

/-! ### 1. Cantor Diagonalization and Weak / Compact `W_0^{1,p}` / `L^p` Tools -/

section FunctionalTools

/-- Reusable Cantor diagonalization: if each `P m` can be achieved along a further subsequence, is
preserved under passing to subsequences, and is implied by shifting by `+ m`, then there is a
single strictly increasing subsequence `φ` satisfying `P m φ` for all `m : ℕ`. -/
theorem exists_diag_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ η : ℕ → ℕ, StrictMono η ∧ P m (ψ ∘ η))
    (hsub : ∀ m {ψ η : ℕ → ℕ},
      StrictMono ψ → StrictMono η → P m ψ → P m (ψ ∘ η))
    (hshift : ∀ m {ψ : ℕ → ℕ}, StrictMono ψ → P m (fun k ↦ ψ (k + m)) → P m ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m φ := by
  let next : ∀ m (p : { ψ : ℕ → ℕ // StrictMono ψ }),
      { η : ℕ → ℕ // StrictMono η ∧ P m (p.1 ∘ η) } := fun m p ↦
    let h := hstep m p.1 p.2
    ⟨h.choose, h.choose_spec⟩
  let seq : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec
      (let r := next 0 ⟨id, strictMono_id⟩; ⟨id ∘ r.1, strictMono_id.comp r.2.1⟩)
      (fun m prev ↦ let r := next (m + 1) prev; ⟨prev.1 ∘ r.1, prev.2.comp r.2.1⟩)
  have hP_seq : ∀ m, P m (seq m).1 := fun m ↦ by
    cases m with
    | zero => exact (next 0 ⟨id, strictMono_id⟩).2.2
    | succ k => exact (next (k + 1) (seq k)).2.2
  have hfactor : ∀ m d,
      ∃ β : ℕ → ℕ, StrictMono β ∧ (seq (m + d)).1 = (seq m).1 ∘ β := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨β, hβ, hEq⟩ := ih
      let r := next (m + d + 1) (seq (m + d))
      refine ⟨β ∘ r.1, hβ.comp r.2.1, ?_⟩
      exact congrArg (· ∘ r.1) hEq
  let φ : ℕ → ℕ := fun n ↦ (seq n).1 n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    let r := next (n + 1) (seq n)
    have hlt : n < r.1 (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (r.2.1.id_le (n + 1))
    exact (seq n).2 hlt
  refine ⟨φ, hφ_mono, fun m ↦ hshift m hφ_mono ?_⟩
  choose β hβ_mono hβ_eq using hfactor m
  let γ : ℕ → ℕ := fun k ↦ β k (m + k)
  have hγ_eq : (fun k ↦ φ (k + m)) = (seq m).1 ∘ γ := funext fun k ↦ by
    change (seq (k + m)).1 (k + m) = (seq m).1 (β k (m + k))
    rw [Nat.add_comm k m, hβ_eq k]; rfl
  have hγ_mono : StrictMono γ := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : (seq m).1 (γ k) < (seq m).1 (γ (k + 1)) := by
      have hlt : φ (k + m) < φ (k + 1 + m) := hφ_mono (by omega)
      simpa only [congrFun hγ_eq k, congrFun hγ_eq (k + 1), Function.comp_apply] using hlt
    exact (seq m).2.lt_iff_lt.mp h1
  rw [hγ_eq]
  exact hsub m (seq m).2 hγ_mono (hP_seq m)

variable {N : ℕ}

/-- Continuity of evaluation of a strong dual functional on `WeakSpace ℝ E`. -/
private theorem tendsto_eval_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {v : E}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E v)))
    (f : StrongDual ℝ E) :
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f v)) :=
  ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip f).continuousAt.tendsto).comp hw

/-- Weak convergence in `WeakSpace ℝ E` is characterized by convergence against all `StrongDual`
functionals. -/
private theorem tendsto_toWeakSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {v : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E v)) ↔
      ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f v)) := by
  have hinj : Function.Injective (topDualPairing ℝ E).flip := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hf (by simpa using congrArg (fun g ↦ g f) hxy)
  exact WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ E).flip hinj

/-- Weak `W_0^{1,p}(Ω)` convergence (`1 < p`) pairs with any `F ∈ L^{p/(p-1)}(Ω; ℝ^N)` on the
weak gradients. -/
theorem tendsto_integral_inner_of_weak_w1p0 {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {uSeq : ℕ → W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    {v : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    {gwSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : Tendsto
      (fun n ↦ toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) (uSeq n))
      atTop (𝓝 (toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) v)))
    (hgSeq : ∀ n, (W1p.gradient (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict Ω] gwSeq n)
    (hgv : (W1p.gradient (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict Ω] gw)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) :
    Tendsto (fun n ↦ ∫ x in Ω, ⟪F x, gwSeq n x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, ⟪F x, gw x⟫_ℝ ∂volume)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq1 : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < p / (p - 1) := zero_lt_one.trans hq1
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨ENNReal.one_le_ofReal.mpr hq1.le⟩
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    ENNReal.holderConjugate_iff.mpr <| by
      rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : p⁻¹ + (p / (p - 1))⁻¹ = 1 := by
        have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
        field_simp; ring
      rw [hsum, ENNReal.ofReal_one]
  let f : StrongDual ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :=
    W1p0.divergencePairing (mu := volume) (Omega := ⟨Ω, hΩ⟩)
      (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) (0, hF.toLp F)
  have hpair := tendsto_eval_of_tendsto_toWeakSpace hw f
  have h0 : ∀ w : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      (∫ x in Ω, (0 : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) x *
        W1p.value (w : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) x ∂volume) = 0 := fun w ↦ by
    have hae : (fun x ↦ (0 : Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) x *
        W1p.value (w : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) x)
        =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)]
        with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  have heq_n : ∀ n, f (uSeq n) = ∫ x in Ω, ⟪F x, gwSeq n x⟫_ℝ ∂volume := fun n ↦ by
    dsimp only [f]
    rw [W1p0.divergencePairing_apply]
    simp only [Opens.coe_mk]
    rw [h0, zero_add]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hgSeq n] with x h1 h2
    rw [h1, h2]
  have heq_v : f v = ∫ x in Ω, ⟪F x, gw x⟫_ℝ ∂volume := by
    dsimp only [f]
    rw [W1p0.divergencePairing_apply]
    simp only [Opens.coe_mk]
    rw [h0, zero_add]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hgv] with x h1 h2
    rw [h1, h2]
  simpa only [heq_n, heq_v] using hpair

/-- Weak lower semicontinuity of the `p`-Dirichlet energy `∫_Ω ‖∇v‖^p` (`1 < p`) under weak
`W_0^{1,p}(Ω)` convergence: a uniform upper bound `M ≥ 0` on the sequence passes to the limit. -/
theorem integral_norm_rpow_le_of_weak_w1p0 {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {uSeq : ℕ → W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    {v : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    {gwSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : Tendsto
      (fun n ↦ toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) (uSeq n))
      atTop (𝓝 (toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) v)))
    (hgSeq : ∀ n, (W1p.gradient (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict Ω] gwSeq n)
    (hgv : (W1p.gradient (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict Ω] gw)
    {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ n, ∫ x in Ω, ‖gwSeq n x‖ ^ p ∂volume ≤ M) :
    ∫ x in Ω, ‖gw x‖ ^ p ∂volume ≤ M := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  have hgw_lp : MemLp gw (ENNReal.ofReal p) (volume.restrict Ω) :=
    (Lp.memLp (W1p.gradient (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)))).ae_eq hgv
  have hJp_lp : MemLp (fun x ↦ pLaplaceVec p (gw x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict Ω) := memLp_pLaplaceVec_of_memLp hp1 hgw_lp
  let I := ∫ x in Ω, ‖gw x‖ ^ p ∂volume
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · exact hI0.symm.trans_le hM
  · have htend := tendsto_integral_inner_of_weak_w1p0 hp1 hΩ hw hgSeq hgv hJp_lp
    have hdiag : ∫ x in Ω, ⟪pLaplaceVec p (gw x), gw x⟫_ℝ ∂volume = I :=
      integral_congr_ae (Eventually.of_forall fun x ↦ inner_pLaplaceVec_self hp1 (gw x))
    rw [hdiag] at htend
    have hJp_norm : (eLpNorm (fun x ↦ pLaplaceVec p (gw x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict Ω)).toReal = I ^ ((p - 1) / p) := by
      have heq := eLpNorm_toReal_rpow_eq_integral hq0 hJp_lp
      have hint_eq : ∫ x in Ω, ‖pLaplaceVec p (gw x)‖ ^ (p / (p - 1)) ∂volume = I := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_pLaplaceVec hp1, ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ (sub_ne_zero.mpr hp1.ne')]
      rw [hint_eq] at heq
      have h1 := congrArg (fun t : ℝ ↦ t ^ ((p - 1) / p)) heq
      rw [← Real.rpow_mul ENNReal.toReal_nonneg,
        div_mul_div_cancel₀ (sub_ne_zero.mpr hp1.ne'), div_self hp0.ne',
        Real.rpow_one] at h1
      exact h1
    have hle_n : ∀ n, ∫ x in Ω, ⟪pLaplaceVec p (gw x), gwSeq n x⟫_ℝ ∂volume ≤
        I ^ ((p - 1) / p) * M ^ (1 / p) := fun n ↦ by
      have hgwn_lp : MemLp (gwSeq n) (ENNReal.ofReal p) (volume.restrict Ω) :=
        (Lp.memLp (W1p.gradient
          (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)))).ae_eq (hgSeq n)
      have hcomm : ∫ x in Ω, ⟪pLaplaceVec p (gw x), gwSeq n x⟫_ℝ ∂volume =
          ∫ x in Ω, ⟪gwSeq n x, pLaplaceVec p (gw x)⟫_ℝ ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
      rw [hcomm]
      have hcs := (le_abs_self _).trans (abs_integral_inner_le_eLpNorm_mul hp1 hgwn_lp hJp_lp)
      have hn_le : (eLpNorm (gwSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          M ^ (1 / p) := by
        have heq := eLpNorm_toReal_rpow_eq_integral hp0 hgwn_lp
        have hpow := Real.rpow_le_rpow (by positivity)
          (heq ▸ hbdd n) (by positivity : 0 ≤ 1 / p)
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
          Real.rpow_one] at hpow
        exact hpow
      rw [hJp_norm, mul_comm] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hn_le (Real.rpow_nonneg hI_nn _))
    have hlim_le : I ≤ I ^ ((p - 1) / p) * M ^ (1 / p) :=
      le_of_tendsto htend (Eventually.of_forall hle_n)
    have hI_split : I = I ^ ((p - 1) / p) * I ^ (1 / p) := by
      rw [← Real.rpow_add hI_pos, show (p - 1) / p + 1 / p = 1 by field_simp; ring, Real.rpow_one]
    have hlim' : I ^ ((p - 1) / p) * I ^ (1 / p) ≤ I ^ ((p - 1) / p) * M ^ (1 / p) := by
      rwa [← hI_split]
    have hpow_le : I ^ (1 / p) ≤ M ^ (1 / p) :=
      le_of_mul_le_mul_left hlim' (Real.rpow_pos_of_pos hI_pos _)
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hpow_le hp0.le
    rw [← Real.rpow_mul hI_nn, ← Real.rpow_mul hM, one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one] at hfin
    exact hfin

/-- From a sequence of `HasWeakDirichletGrad` functions with uniformly bounded `p`-Dirichlet energy
on a bounded open domain `Ω`, extract a subsequence converging weakly in `W_0^{1,p}(Ω)`, strongly
in `L^p(Ω)`, and `volume`-a.e. on `Ω` to a measurable `HasWeakDirichletGrad` function. -/
theorem exists_w1p0_subseq_weak_and_Lp [NeZero N] {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {wSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gwSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hwSeq : ∀ n, HasWeakDirichletGrad p Ω (wSeq n) (gwSeq n))
    {C : ℝ} (hbdd : ∀ n, ∫ x in Ω, ‖gwSeq n x‖ ^ p ∂volume ≤ C) :
    ∃ (w : EuclideanSpace ℝ (Fin N) → ℝ)
      (gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (uSeq : ℕ → W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
      (v : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
      (φ : ℕ → ℕ),
      StrictMono φ ∧ Measurable w ∧ HasWeakDirichletGrad p Ω w gw ∧
      (∀ n, (W1p.value (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] wSeq n) ∧
      (∀ n, (W1p.gradient (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        =ᵐ[volume.restrict Ω] gwSeq n) ∧
      ((W1p.value (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] w) ∧
      ((W1p.gradient (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict Ω] gw) ∧
      Tendsto
        (fun n ↦ toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) (uSeq (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) v)) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ wSeq (φ n) x - w x) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ wSeq (φ n) x) atTop (𝓝 (w x))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpE_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  choose uSeq hu_val hu_grad using fun n ↦ toW1p0_of_hasWeakDirichletGrad hp1 hΩ hΩb (hwSeq n)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsob_ex := exists_sobolev_const_of_hasWeakDirichletGrad hp1 hΩ hΩb
    (q := p) le_rfl (by rw [sub_self]; exact inv_pos.mpr hNpos)
  let C_sob := hsob_ex.choose
  have hCsob_nn : 0 ≤ C_sob := hsob_ex.choose_spec.1
  have hu_bdd : IsBounded (range uSeq) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(C_sob + 1) * C ^ (1 / p), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hg_lp : MemLp (gwSeq n) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hasWeakDirichletGrad_iff.mp (hwSeq n)).2.2.1
    have hg_le : (eLpNorm (gwSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        C ^ (1 / p) := by
      have heq := eLpNorm_toReal_rpow_eq_integral hp0 hg_lp
      have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ hbdd n) (by positivity : 0 ≤ 1 / p)
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
        Real.rpow_one] at hpow
      exact hpow
    have hval_le : ‖W1p.value (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))‖ ≤
        C_sob * C ^ (1 / p) := by
      rw [Lp.norm_def]; simp only [Opens.coe_mk]; rw [eLpNorm_congr_ae (hu_val n)]
      exact (hsob_ex.choose_spec.2 (hwSeq n)).trans (mul_le_mul_of_nonneg_left hg_le hCsob_nn)
    have hgrad_le : ‖W1p.gradient (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))‖ ≤
        C ^ (1 / p) := by
      rw [Lp.norm_def]; simp only [Opens.coe_mk]; rw [eLpNorm_congr_ae (hu_grad n)]
      exact hg_le
    calc ‖uSeq n‖ = ‖(uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))‖ := rfl
      _ ≤ ‖W1p.value (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))‖ +
            ‖W1p.gradient (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ ≤ C_sob * C ^ (1 / p) + C ^ (1 / p) := add_le_add hval_le hgrad_le
      _ = (C_sob + 1) * C ^ (1 / p) := by ring
  have hweak_ex :=
    W1p0.exists_subseq_tendsto_toWeakSpace hpE_gt1 ENNReal.ofReal_ne_top hu_bdd
  let v := hweak_ex.choose
  let φ₁ := hweak_ex.choose_spec.choose
  have hφ₁ : StrictMono φ₁ := hweak_ex.choose_spec.choose_spec.1
  have hweak₁ : Tendsto
      (fun n ↦ toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) (uSeq (φ₁ n)))
      atTop (𝓝 (toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) v)) :=
    hweak_ex.choose_spec.choose_spec.2
  have hK := (W1p0.isCompactOperator_valueL (mu := volume) (Omega := ⟨Ω, hΩ⟩)
    ENNReal.ofReal_ne_top hΩb).isCompact_closure_image_of_bounded
    (hu_bdd.subset (range_comp_subset_range φ₁ uSeq))
  have hLp_ex := hK.tendsto_subseq (fun n ↦
    subset_closure ⟨uSeq (φ₁ n), mem_range_self n, rfl⟩)
  let L := hLp_ex.choose
  let φ₂ := hLp_ex.choose_spec.2.choose
  have hφ₂ : StrictMono φ₂ := hLp_ex.choose_spec.2.choose_spec.1
  have hLp_conv : Tendsto (fun n ↦ W1p0.valueL (uSeq (φ₁ (φ₂ n)))) atTop (𝓝 L) :=
    hLp_ex.choose_spec.2.choose_spec.2
  have hweak₂ : Tendsto
      (fun n ↦ toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
        (uSeq (φ₁ (φ₂ n))))
      atTop (𝓝 (toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) v)) :=
    hweak₁.comp hφ₂.tendsto_atTop
  have hL_eq : L = W1p0.valueL v := by
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    have h1 : Tendsto (fun n ↦ f (W1p0.valueL (uSeq (φ₁ (φ₂ n))))) atTop (𝓝 (f L)) :=
      (f.continuous.tendsto L).comp hLp_conv
    have h2 : Tendsto (fun n ↦ f (W1p0.valueL (uSeq (φ₁ (φ₂ n)))))
        atTop (𝓝 (f (W1p0.valueL v))) :=
      tendsto_eval_of_tendsto_toWeakSpace hweak₂ (f.comp W1p0.valueL)
    exact hf (tendsto_nhds_unique h1 h2)
  rw [hL_eq] at hLp_conv
  have hw_ex := exists_hasWeakDirichletGrad_of_w1p0 hp1 hΩ hΩb v
  let w := hw_ex.choose
  have hw_m : Measurable w := hw_ex.choose_spec.1
  have hw_ae_v : w =ᵐ[volume.restrict Ω]
      (W1p.value (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → ℝ) := hw_ex.choose_spec.2.1
  have hw_hw : HasWeakDirichletGrad p Ω w
      (Ω.indicator (W1p.gradient (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) := hw_ex.choose_spec.2.2
  let gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator (W1p.gradient (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  have heLp_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ wSeq (φ₁ (φ₂ n)) x - w x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
      (fun n ↦ W1p0.valueL (uSeq (φ₁ (φ₂ n)))) (W1p0.valueL v)).mp hLp_conv
    simp only [Opens.coe_mk] at h
    refine h.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hu_val (φ₁ (φ₂ n)), hw_ae_v] with x h1 h2
    rw [Pi.sub_apply, W1p0.valueL_apply, W1p0.valueL_apply, h1, h2]
  have hae_ex :=
    (tendstoInMeasure_of_tendsto_eLpNorm hpE_ne0 heLp_conv).exists_seq_tendsto_ae
  let φ₃ := hae_ex.choose
  have hφ₃ : StrictMono φ₃ := hae_ex.choose_spec.1
  have hae_conv : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ wSeq (φ₁ (φ₂ (φ₃ n))) x) atTop (𝓝 (w x)) :=
    hae_ex.choose_spec.2
  exact ⟨w, gw, uSeq, v, φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃),
    hw_m, hw_hw, hu_val, hu_grad, hw_ae_v.symm,
    (indicator_ae_eq_restrict hΩ.measurableSet _).symm,
    hweak₂.comp hφ₃.tendsto_atTop, heLp_conv.comp hφ₃.tendsto_atTop, hae_conv⟩

/-- Urysohn-subsequence weak convergence criterion in `W_0^{1,p}(Ω)`: if a sequence of
`HasWeakDirichletGrad` functions on a bounded open set `Ω` (`1 < p`, `N ≠ 0`) has uniformly
bounded `p`-Dirichlet energy and converges a.e. on `Ω` to `w`, then the full sequence converges
weakly in `W_0^{1,p}(Ω)` to an element representing `w`. -/
theorem tendsto_toWeakSpace_of_bounded_of_ae [NeZero N] {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {wSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gwSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hwSeq : ∀ n, HasWeakDirichletGrad p Ω (wSeq n) (gwSeq n))
    {uSeq : ℕ → W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    (hu_val : ∀ n, (W1p.value (uSeq n : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
      EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] wSeq n)
    {C : ℝ} (hbdd : ∀ n, ∫ x in Ω, ‖gwSeq n x‖ ^ p ∂volume ≤ C)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ wSeq n x) atTop (𝓝 (w x))) :
    ∃ v : W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p),
      ((W1p.value (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] w) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) (uSeq n))
        atTop (𝓝 (toWeakSpace ℝ (W1p0 volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) v)) := by
  have hex := exists_w1p0_subseq_weak_and_Lp hp1 hΩ hΩb hwSeq hbdd
  exact hex.elim fun _ h1 ↦ h1.elim fun _ h2 ↦ h2.elim fun _ h3 ↦
    h3.elim fun v h4 ↦ h4.elim fun φ hspec ↦ by
      have hφ : StrictMono φ := hspec.1
      have hv_val := hspec.2.2.2.2.2.1
      have hφ_ae := hspec.2.2.2.2.2.2.2.2.2
      have hv_ae_w : (W1p.value (v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
          EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] w := by
        filter_upwards [hv_val, hφ_ae, hae] with x hx1 hx2 hx3
        rw [hx1]
        exact tendsto_nhds_unique hx2 (hx3.comp hφ.tendsto_atTop)
      refine ⟨v, hv_ae_w, tendsto_toWeakSpace_iff.mpr fun f ↦ ?_⟩
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      have hpick : ∀ k : ℕ, ∃ n ≥ k, ε ≤ dist (f (uSeq n)) (f v) := hfreq
      choose g hg_ge hg_dist using hpick
      let ψ : ℕ → ℕ := Nat.rec (g 0) fun _ prev ↦ g (prev + 1)
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hg_ge (ψ k + 1))
      have hψ_dist : ∀ k, ε ≤ dist (f (uSeq (ψ k))) (f v) := fun k ↦ by
        cases k with
        | zero => exact hg_dist 0
        | succ m => exact hg_dist (ψ m + 1)
      have hex' := exists_w1p0_subseq_weak_and_Lp hp1 hΩ hΩb
        (fun k ↦ hwSeq (ψ k)) (fun k ↦ hbdd (ψ k))
      exact hex'.elim fun _ h1' ↦ h1'.elim fun _ h2' ↦ h2'.elim fun uSub h3' ↦
        h3'.elim fun v' h4' ↦ h4'.elim fun η hspec' ↦ by
          have hη : StrictMono η := hspec'.1
          have huSub_val := hspec'.2.2.2.1
          have hv'_val := hspec'.2.2.2.2.2.1
          have hweak' := hspec'.2.2.2.2.2.2.2.1
          have hη_ae := hspec'.2.2.2.2.2.2.2.2.2
          have huSub_eq : ∀ k, uSub k = uSeq (ψ k) := fun k ↦ by
            apply Subtype.ext; apply W1p.ext_value; apply Lp.ext
            exact (huSub_val k).trans (hu_val (ψ k)).symm
          have hv'_eq : v' = v := by
            apply Subtype.ext; apply W1p.ext_value; apply Lp.ext
            filter_upwards [hv'_val, hv_ae_w, hη_ae, hae] with x h1 h2 h3 h4
            rw [h1, h2]
            exact tendsto_nhds_unique h3 (h4.comp (hψ_mono.comp hη).tendsto_atTop)
          have ht_f : Tendsto (fun k ↦ f (uSeq (ψ (η k)))) atTop (𝓝 (f v)) := by
            have ht := tendsto_eval_of_tendsto_toWeakSpace hweak' f
            simpa only [huSub_eq, hv'_eq] using ht
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht_f ε hε
          linarith [hK K le_rfl, hψ_dist (η K)]

/-- Weak `L^q` convergence from a uniform `L^q` bound and a.e. convergence on a finite measure
space `(α, μ)` (via Egorov, truncation, and Hölder): if `1 < q`, `FSeq` is uniformly bounded in
`L^q(μ; E)`, `F ∈ L^q(μ; E)`, and `FSeq n → F` `μ`-a.e., then `∫ ⟪FSeq n, Φ⟫ ∂μ → ∫ ⟪F, Φ⟫ ∂μ`
for every `Φ ∈ L^{q/(q-1)}(μ; E)`. -/
theorem tendsto_integral_inner_of_ae_of_bounded_eLpNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ} (hq1 : 1 < q) {FSeq : ℕ → α → E} {F : α → E}
    (hFSeq_lp : ∀ n, MemLp (FSeq n) (ENNReal.ofReal q) μ)
    (hF_lp : MemLp F (ENNReal.ofReal q) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ n, (eLpNorm (FSeq n) (ENNReal.ofReal q) μ).toReal ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ FSeq n x) atTop (𝓝 (F x)))
    {Φ : α → E} (hΦ_lp : MemLp Φ (ENNReal.ofReal (q / (q - 1))) μ) :
    Tendsto (fun n ↦ ∫ x, ⟪FSeq n x, Φ x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪F x, Φ x⟫_ℝ ∂μ)) := by
  have hconj := real_holderConjugate_conj hq1
  set q' := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq'0 : 0 < q' := div_pos hq0 (sub_pos.mpr hq1)
  set M := C + (eLpNorm F (ENNReal.ofReal q) μ).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hdiff_le : ∀ n, (eLpNorm (fun x ↦ FSeq n x - F x) (ENNReal.ofReal q) μ).toReal ≤ M :=
    fun n ↦ by
      have hadd := eLpNorm_add_le (f := FSeq n) (g := -F) (p := ENNReal.ofReal q) (μ := μ)
        (ENNReal.one_le_ofReal.mpr hq1.le)
      have heq_f : (FSeq n + -F) = fun x ↦ FSeq n x - F x :=
        funext fun x ↦ (sub_eq_add_neg _ _).symm
      rw [heq_f, eLpNorm_neg] at hadd
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hFSeq_lp n).eLpNorm_lt_top.ne, hF_lp.eLpNorm_lt_top.ne⟩) hadd
      rw [ENNReal.toReal_add (hFSeq_lp n).eLpNorm_lt_top.ne hF_lp.eLpNorm_lt_top.ne] at htr
      linarith [hbdd n]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ΦR : ℕ → α → E := fun R x ↦ if ‖Φ x‖ ≤ (R : ℝ) then Φ x else 0
  have hΦR_meas : ∀ R, AEStronglyMeasurable (ΦR R) μ := fun R ↦ by
    let s : Set α := {x | ‖hΦ_lp.aestronglyMeasurable.mk Φ x‖ ≤ (R : ℝ)}
    have hs : MeasurableSet s :=
      measurableSet_le hΦ_lp.aestronglyMeasurable.stronglyMeasurable_mk.norm.measurable
        measurable_const
    refine (hΦ_lp.aestronglyMeasurable.indicator hs).congr ?_
    filter_upwards [hΦ_lp.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases h : ‖Φ x‖ ≤ (R : ℝ)
    · have hsx : x ∈ s := by simpa [s, hx] using h
      simp only [ΦR, h, ↓reduceIte, indicator_of_mem hsx]
    · have hsx : x ∉ s := by simpa [s, hx] using h
      simp only [ΦR, h, ↓reduceIte, indicator_of_notMem hsx]
  have hΦR_lp_all : ∀ R, MemLp (ΦR R) (ENNReal.ofReal q') μ := fun R ↦
    hΦ_lp.mono (hΦR_meas R) (Eventually.of_forall fun x ↦ by
      dsimp only [ΦR]; split_ifs <;> simp [norm_nonneg])
  have hΦR_tail : Tendsto (fun R : ℕ ↦
      ∫ x, ‖Φ x - ΦR R x‖ ^ q' ∂μ) atTop (𝓝 0) := by
    have hdom : Integrable (fun x ↦ ‖Φ x‖ ^ q') μ := by
      have hi := hΦ_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq'0).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hq'0.le] at hi
    have hmeas_diff : ∀ R,
        AEStronglyMeasurable (fun x ↦ ‖Φ x - ΦR R x‖ ^ q') μ := fun R ↦
      ((hΦ_lp.aestronglyMeasurable.sub
        (hΦR_meas R)).norm.aemeasurable.pow_const q').aestronglyMeasurable
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖Φ x‖ ^ q') hmeas_diff hdom
      (fun R ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        dsimp only [ΦR]
        split_ifs
        · simp [Real.zero_rpow hq'0.ne', Real.rpow_nonneg (norm_nonneg _) _]
        · simp)
      (Eventually.of_forall fun x ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖Φ x‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R₀, fun R hR ↦ ?_⟩)
        have hle : ‖Φ x‖ ≤ (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
        simp [ΦR, hle, Real.zero_rpow hq'0.ne'])
  have hΦR_norm_tend : Tendsto (fun R : ℕ ↦
      (eLpNorm (fun x ↦ Φ x - ΦR R x) (ENNReal.ofReal q') μ).toReal) atTop (𝓝 0) := by
    have hpow :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q')).tendsto 0).comp hΦR_tail
    rw [Real.zero_rpow (one_div_ne_zero hq'0.ne')] at hpow
    refine hpow.congr fun R ↦ ?_
    have hsub_lp : MemLp (fun x ↦ Φ x - ΦR R x) (ENNReal.ofReal q') μ :=
      hΦ_lp.sub (hΦR_lp_all R)
    have heq := eLpNorm_toReal_rpow_eq_integral hq'0 hsub_lp
    change (∫ x, ‖Φ x - ΦR R x‖ ^ q' ∂μ) ^ (1 / q') = _
    rw [← heq, ← Real.rpow_mul ENNReal.toReal_nonneg,
      mul_one_div_cancel hq'0.ne', Real.rpow_one]
  obtain ⟨R, hR_lt⟩ := Metric.tendsto_atTop.mp hΦR_norm_tend (ε / (3 * M)) (by positivity)
  have hR_tail :
      (eLpNorm (fun x ↦ Φ x - ΦR R x) (ENNReal.ofReal q') μ).toReal < ε / (3 * M) := by
    have h := hR_lt R le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  have hΦR_lp : MemLp (ΦR R) (ENNReal.ofReal q') μ := hΦR_lp_all R
  have hΦR_bdd : ∀ x, ‖ΦR R x‖ ≤ (R : ℝ) + 1 := fun x ↦ by
    dsimp only [ΦR]
    split_ifs with h
    · linarith
    · rw [norm_zero]; positivity
  set δ : ℝ := (ε / (3 * M * ((R : ℝ) + 1))) ^ q'
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) q'
  obtain ⟨t, htm, htμ, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun n ↦ (hFSeq_lp n).aestronglyMeasurable) hae (ENNReal.ofReal_pos.mpr hδ_pos)
  set η : ℝ := ε / (3 * ((R : ℝ) + 1) * ((μ univ).toReal + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif η hη_pos)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hsubF : MemLp (fun x ↦ FSeq n x - F x) (ENNReal.ofReal q) μ :=
    (hFSeq_lp n).sub hF_lp
  have hsubΦ : MemLp (fun x ↦ Φ x - ΦR R x) (ENNReal.ofReal q') μ :=
    hΦ_lp.sub hΦR_lp
  have hint_sub : (∫ x, ⟪FSeq n x, Φ x⟫_ℝ ∂μ) - (∫ x, ⟪F x, Φ x⟫_ℝ ∂μ) =
      ∫ x, ⟪FSeq n x - F x, Φ x⟫_ℝ ∂μ := by
    rw [← integral_sub (integrable_inner_of_memLp hq1 (hFSeq_lp n) hΦ_lp)
      (integrable_inner_of_memLp hq1 hF_lp hΦ_lp)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
  rw [hint_sub]
  have hsplit1 : ∫ x, ⟪FSeq n x - F x, Φ x⟫_ℝ ∂μ =
      (∫ x, ⟪FSeq n x - F x, Φ x - ΦR R x⟫_ℝ ∂μ) +
        ∫ x, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ := by
    rw [← integral_add
      (integrable_inner_of_memLp hq1 hsubF hsubΦ)
      (integrable_inner_of_memLp hq1 hsubF hΦR_lp)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← inner_add_right, sub_add_cancel]
  have hsplit2 : ∫ x, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ =
      (∫ x in t, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ) +
        ∫ x in tᶜ, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ :=
    (integral_add_compl htm (integrable_inner_of_memLp hq1 hsubF hΦR_lp)).symm
  have hT1 : |∫ x, ⟪FSeq n x - F x, Φ x - ΦR R x⟫_ℝ ∂μ| < ε / 3 := by
    calc |∫ x, ⟪FSeq n x - F x, Φ x - ΦR R x⟫_ℝ ∂μ|
        ≤ (eLpNorm (fun x ↦ FSeq n x - F x) (ENNReal.ofReal q) μ).toReal *
            (eLpNorm (fun x ↦ Φ x - ΦR R x) (ENNReal.ofReal q') μ).toReal :=
          abs_integral_inner_le_eLpNorm_mul hq1 hsubF hsubΦ
      _ ≤ M * (eLpNorm (fun x ↦ Φ x - ΦR R x) (ENNReal.ofReal q') μ).toReal :=
          mul_le_mul_of_nonneg_right (hdiff_le n) ENNReal.toReal_nonneg
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hR_tail hM_pos
      _ = ε / 3 := by field_simp
  have hT2 : |∫ x in t, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ| ≤ ε / 3 := by
    have h1 :
        (eLpNorm (fun x ↦ FSeq n x - F x) (ENNReal.ofReal q) (μ.restrict t)).toReal ≤ M :=
      (ENNReal.toReal_mono hsubF.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans (hdiff_le n)
    have h2 : (eLpNorm (ΦR R) (ENNReal.ofReal q') (μ.restrict t)).toReal ≤
        ((R : ℝ) + 1) * δ ^ (1 / q') := by
      have hle_e := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal q') (μ := μ.restrict t)
        (C := (R : ℝ) + 1) (hΦR_lp.restrict t).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hΦR_bdd x)
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq'0.le, mul_comm,
        ← one_div] at hle_e
      have hfin : ENNReal.ofReal ((R : ℝ) + 1) * (μ t) ^ (1 / q') ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ t))
      calc (eLpNorm (ΦR R) (ENNReal.ofReal q') (μ.restrict t)).toReal
          ≤ (ENNReal.ofReal ((R : ℝ) + 1) * (μ t) ^ (1 / q')).toReal :=
            ENNReal.toReal_mono hfin hle_e
        _ = ((R : ℝ) + 1) * (μ t).toReal ^ (1 / q') := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
              ← ENNReal.toReal_rpow]
        _ ≤ ((R : ℝ) + 1) * δ ^ (1 / q') := by
            gcongr
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htμ).trans_eq
              (ENNReal.toReal_ofReal hδ_pos.le)
    have hδ_pow : δ ^ (1 / q') = ε / (3 * M * ((R : ℝ) + 1)) := by
      dsimp only [δ]
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq'0.ne', Real.rpow_one]
    calc |∫ x in t, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ|
        ≤ (eLpNorm (fun x ↦ FSeq n x - F x) (ENNReal.ofReal q) (μ.restrict t)).toReal *
            (eLpNorm (ΦR R) (ENNReal.ofReal q') (μ.restrict t)).toReal :=
          abs_integral_inner_le_eLpNorm_mul hq1 (hsubF.restrict t) (hΦR_lp.restrict t)
      _ ≤ M * (((R : ℝ) + 1) * δ ^ (1 / q')) :=
          mul_le_mul h1 h2 ENNReal.toReal_nonneg hM_pos.le
      _ = ε / 3 := by rw [hδ_pow]; field_simp
  have hT3 : |∫ x in tᶜ, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ| < ε / 3 := by
    have hpt : ∀ x ∈ tᶜ,
        ‖⟪FSeq n x - F x, ΦR R x⟫_ℝ‖ ≤ η * ((R : ℝ) + 1) := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hd : ‖FSeq n x - F x‖ < η := by
        simpa [dist_eq_norm, norm_sub_rev] using hN₀ n hn x hx
      exact mul_le_mul hd.le (hΦR_bdd x) (norm_nonneg _) hη_pos.le
    calc |∫ x in tᶜ, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ|
        = ‖∫ x in tᶜ, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in tᶜ, ‖⟪FSeq n x - F x, ΦR R x⟫_ℝ‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in tᶜ, η * ((R : ℝ) + 1) ∂μ := by
          refine setIntegral_mono_on
            ((integrable_inner_of_memLp hq1 hsubF hΦR_lp).restrict.norm)
            (integrable_const _) htm.compl fun x hx ↦ hpt x hx
      _ = (μ tᶜ).toReal * (η * ((R : ℝ) + 1)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ < ((μ univ).toReal + 1) * (η * ((R : ℝ) + 1)) := by
          have hle : (μ tᶜ).toReal ≤ (μ univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
          exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 3 := by dsimp only [η]; field_simp
  rw [hsplit1, hsplit2]
  linarith [abs_add_le (∫ x, ⟪FSeq n x - F x, Φ x - ΦR R x⟫_ℝ ∂μ)
    ((∫ x in t, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ) +
      ∫ x in tᶜ, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ),
    abs_add_le (∫ x in t, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ)
      (∫ x in tᶜ, ⟪FSeq n x - F x, ΦR R x⟫_ℝ ∂μ)]

/-- Vitali strong `L^r` convergence on a finite measure space `(α, μ)` from a uniform `L^{r'}`
bound (`1 ≤ r < r'`) and `μ`-a.e. convergence (via Fatou, Egorov, and Hölder), yielding both
`MemLp F (ENNReal.ofReal r') μ` and `eLpNorm (FSeq n - F) (ENNReal.ofReal r) μ → 0`. -/
theorem tendsto_eLpNorm_of_ae_of_bounded_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {r r' : ℝ} (hr1 : 1 ≤ r) (hrr' : r < r') {FSeq : ℕ → α → E} {F : α → E}
    (hmeas : ∀ n, AEStronglyMeasurable (FSeq n) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ n, ∫⁻ x, ‖FSeq n x‖ₑ ^ r' ∂μ ≤ ENNReal.ofReal C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ FSeq n x) atTop (𝓝 (F x))) :
    MemLp F (ENNReal.ofReal r') μ ∧
    Tendsto (fun n ↦ eLpNorm (fun x ↦ FSeq n x - F x) (ENNReal.ofReal r) μ)
      atTop (𝓝 0) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr'0 : 0 < r' := hr0.trans hrr'
  have hF_meas : AEStronglyMeasurable F μ := aestronglyMeasurable_of_tendsto_ae atTop hmeas hae
  have hF_lin : ∫⁻ x, ‖F x‖ₑ ^ r' ∂μ ≤ ENNReal.ofReal C := by
    have hae_lim : ∀ᵐ x ∂μ,
        ‖F x‖ₑ ^ r' = liminf (fun n ↦ ‖FSeq n x‖ₑ ^ r') atTop := by
      filter_upwards [hae] with x hx
      have ht : Tendsto (fun n ↦ ‖FSeq n x‖ₑ ^ r') atTop (𝓝 (‖F x‖ₑ ^ r')) :=
        ((ENNReal.continuous_rpow_const (y := r')).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp hx)
      exact ht.liminf_eq.symm
    calc ∫⁻ x, ‖F x‖ₑ ^ r' ∂μ
        = ∫⁻ x, liminf (fun n ↦ ‖FSeq n x‖ₑ ^ r') atTop ∂μ :=
          lintegral_congr_ae hae_lim
      _ ≤ liminf (fun n ↦ ∫⁻ x, ‖FSeq n x‖ₑ ^ r' ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hmeas n).eNorm.pow_const r'
      _ ≤ ENNReal.ofReal C :=
          liminf_le_of_frequently_le' (Eventually.of_forall hbdd).frequently
  have hF_lp : MemLp F (ENNReal.ofReal r') μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr'0).ne'
      ENNReal.ofReal_ne_top hF_meas, ENNReal.toReal_ofReal hr'0.le]
    exact (ENNReal.rpow_le_rpow hF_lin (by positivity)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  refine ⟨hF_lp, ?_⟩
  set C_d : ℝ := (2 : ℝ) ^ r' * (2 * C + 1)
  have hCd_pos : 0 < C_d := by positivity
  have hdiff_lin : ∀ n,
      ∫⁻ x, ‖FSeq n x - F x‖ₑ ^ r' ∂μ ≤ ENNReal.ofReal C_d := fun n ↦ by
    have hpt : ∀ x, ‖FSeq n x - F x‖ₑ ^ r' ≤
        ENNReal.ofReal ((2 : ℝ) ^ r') * (‖FSeq n x‖ₑ ^ r' + ‖F x‖ₑ ^ r') :=
      fun x ↦ by
        have h1 : ‖FSeq n x - F x‖ₑ ≤ ‖FSeq n x‖ₑ + ‖F x‖ₑ := by
          simpa only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] using
            ENNReal.ofReal_le_ofReal (norm_sub_le (FSeq n x) (F x))
        have h2 : (‖FSeq n x‖ₑ + ‖F x‖ₑ) ^ r' ≤
            (2 * max ‖FSeq n x‖ₑ ‖F x‖ₑ) ^ r' :=
          ENNReal.rpow_le_rpow (by
            rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) hr'0.le
        calc ‖FSeq n x - F x‖ₑ ^ r'
            ≤ (‖FSeq n x‖ₑ + ‖F x‖ₑ) ^ r' := ENNReal.rpow_le_rpow h1 hr'0.le
          _ ≤ (2 * max ‖FSeq n x‖ₑ ‖F x‖ₑ) ^ r' := h2
          _ = (2 : ℝ≥0∞) ^ r' * (max ‖FSeq n x‖ₑ ‖F x‖ₑ) ^ r' :=
              ENNReal.mul_rpow_of_nonneg _ _ hr'0.le
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r') * (‖FSeq n x‖ₑ ^ r' + ‖F x‖ₑ ^ r') := by
              rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hr'0.le, ENNReal.ofReal_ofNat]
              gcongr
              rcases le_total ‖FSeq n x‖ₑ ‖F x‖ₑ with h | h
              · rw [max_eq_right h]; exact le_add_self
              · rw [max_eq_left h]; exact le_self_add
    calc ∫⁻ x, ‖FSeq n x - F x‖ₑ ^ r' ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ r') *
            (‖FSeq n x‖ₑ ^ r' + ‖F x‖ₑ ^ r') ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ r') *
            ((∫⁻ x, ‖FSeq n x‖ₑ ^ r' ∂μ) + ∫⁻ x, ‖F x‖ₑ ^ r' ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' ((hmeas n).eNorm.pow_const r')]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r') * (ENNReal.ofReal C + ENNReal.ofReal C) := by
          gcongr
          exact hbdd n
      _ ≤ ENNReal.ofReal C_d := by
          rw [← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by
            dsimp only [C_d]; nlinarith [Real.rpow_pos_of_pos zero_lt_two r'])
  have hlin_tend :
      Tendsto (fun n ↦ ∫⁻ x, ‖FSeq n x - F x‖ₑ ^ r ∂μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · exact ⟨0, fun _ _ ↦ hε_top ▸ le_top⟩
    set εr := ε.toReal
    have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
    set s : ℝ := r / r'
    have hs_pos : 0 < s := div_pos hr0 hr'0
    have hs_lt1 : s < 1 := (div_lt_one hr'0).mpr hrr'
    have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt1
    set δ : ℝ := (εr / (2 * C_d ^ s)) ^ (1 / (1 - s))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨t, htm, htμ, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto' hmeas hae
      (ENNReal.ofReal_pos.mpr hδ_pos)
    set η : ℝ := (εr / (2 * ((μ univ).toReal + 1))) ^ (1 / r)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif η hη_pos)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hsplit : ∫⁻ x, ‖FSeq n x - F x‖ₑ ^ r ∂μ =
        (∫⁻ x in t, ‖FSeq n x - F x‖ₑ ^ r ∂μ) +
          ∫⁻ x in tᶜ, ‖FSeq n x - F x‖ₑ ^ r ∂μ :=
      (lintegral_add_compl _ htm).symm
    have hOn_t : ∫⁻ x in t, ‖FSeq n x - F x‖ₑ ^ r ∂μ ≤ ENNReal.ofReal (εr / 2) := by
      have hrew : ∫⁻ x in t, ‖FSeq n x - F x‖ₑ ^ r ∂μ =
          ∫⁻ x in t, (‖FSeq n x - F x‖ₑ ^ r') ^ s * (1 : ℝ≥0∞) ^ (1 - s) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hr'0.ne']
      rw [hrew]
      have hhold := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict t)
        ((((hmeas n).sub hF_meas).mono_measure
          (Measure.restrict_le_self (s := t))).eNorm.pow_const r')
        (aemeasurable_const : AEMeasurable (fun _ ↦ (1 : ℝ≥0∞)) (μ.restrict t))
        hs_pos.le h1ms.le (add_sub_cancel s 1)
      calc ∫⁻ x in t, (‖FSeq n x - F x‖ₑ ^ r') ^ s * (1 : ℝ≥0∞) ^ (1 - s) ∂μ
          ≤ (∫⁻ x in t, ‖FSeq n x - F x‖ₑ ^ r' ∂μ) ^ s *
              (∫⁻ _ in t, (1 : ℝ≥0∞) ∂μ) ^ (1 - s) := hhold
        _ ≤ (ENNReal.ofReal C_d) ^ s * (ENNReal.ofReal δ) ^ (1 - s) := by
            have h1 : ∫⁻ x in t, ‖FSeq n x - F x‖ₑ ^ r' ∂μ ≤ ENNReal.ofReal C_d :=
              (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hdiff_lin n)
            have h2 : ∫⁻ _ in t, (1 : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal δ := by
              simpa [Measure.restrict_apply_univ] using htμ
            exact mul_le_mul' (ENNReal.rpow_le_rpow h1 hs_pos.le) (ENNReal.rpow_le_rpow h2 h1ms.le)
        _ = ENNReal.ofReal (εr / 2) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hCd_pos.le hs_pos.le,
              ENNReal.ofReal_rpow_of_nonneg hδ_pos.le h1ms.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp only [δ]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ms.ne', Real.rpow_one]
            field_simp
    have hOn_tc :
        ∫⁻ x in tᶜ, ‖FSeq n x - F x‖ₑ ^ r ∂μ ≤ ENNReal.ofReal (εr / 2) := by
      have hpt : ∀ᵐ x ∂(μ.restrict tᶜ),
          ‖FSeq n x - F x‖ₑ ^ r ≤ ENNReal.ofReal (η ^ r) := by
        filter_upwards [ae_restrict_mem htm.compl] with x hx
        have hd : ‖FSeq n x - F x‖ ≤ η := by
          simpa [dist_eq_norm, norm_sub_rev] using (hN₀ n hn x hx).le
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hd hr0.le)
      calc ∫⁻ x in tᶜ, ‖FSeq n x - F x‖ₑ ^ r ∂μ
          ≤ ∫⁻ _ in tᶜ, ENNReal.ofReal (η ^ r) ∂μ := lintegral_mono_ae hpt
        _ = ENNReal.ofReal (η ^ r) * μ tᶜ := by simp
        _ ≤ ENNReal.ofReal (η ^ r) * ENNReal.ofReal ((μ univ).toReal + 1) := by
            gcongr
            calc μ tᶜ ≤ μ univ := measure_mono (subset_univ _)
              _ = ENNReal.ofReal (μ univ).toReal :=
                  (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
              _ ≤ ENNReal.ofReal ((μ univ).toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (εr / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp only [η]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
            field_simp
    calc ∫⁻ x, ‖FSeq n x - F x‖ₑ ^ r ∂μ
        = (∫⁻ x in t, ‖FSeq n x - F x‖ₑ ^ r ∂μ) +
            ∫⁻ x in tᶜ, ‖FSeq n x - F x‖ₑ ^ r ∂μ := hsplit
      _ ≤ ENNReal.ofReal (εr / 2) + ENNReal.ofReal (εr / 2) := add_le_add hOn_t hOn_tc
      _ = ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
            ENNReal.ofReal_toReal hε_top]
  have hrpow_tend := ((ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0).comp hlin_tend
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hrpow_tend
  refine hrpow_tend.congr fun n ↦ ?_
  change (∫⁻ x, ‖FSeq n x - F x‖ₑ ^ r ∂μ) ^ (1 / r) = _
  have hsubm : AEStronglyMeasurable (fun x ↦ FSeq n x - F x) μ := (hmeas n).sub hF_meas
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top hsubm, ENNReal.toReal_ofReal hr0.le]

end FunctionalTools

/-! ### 2. Pointwise Tartar–Lindqvist Convergence -/

section PointwiseTartarLindqvist

/-- Pointwise Tartar–Lindqvist convergence for all `1 < p < ∞` in a real inner product space: if
`⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ → 0`, then `ξ n → η`. -/
theorem tendsto_of_inner_pLaplaceVec_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp1 : 1 < p) {ξ : ℕ → E} {η : E}
    (ht : Tendsto
      (fun n ↦ ⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ) atTop (𝓝 0)) :
    Tendsto ξ atTop (𝓝 η) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rcases le_or_gt 2 p with hp2 | hp2
  · have hpow_tend : Tendsto (fun n ↦ ‖ξ n - η‖ ^ p) atTop (𝓝 0) := by
      have hscale : Tendsto (fun n ↦ (2 : ℝ) ^ (p - 1) *
          ⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ) atTop (𝓝 0) := by
        simpa only [mul_zero] using ht.const_mul ((2 : ℝ) ^ (p - 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
        (fun n ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
      have htl := two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub hp2 (ξ n) η
      have hmul := mul_le_mul_of_nonneg_left htl (Real.rpow_nonneg zero_le_two (p - 1))
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, show (p - 1) + (1 - p) = 0 by ring,
        Real.rpow_zero, one_mul] at hmul
      exact hmul
    have hinv :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0).comp hpow_tend
    rw [Real.zero_rpow (one_div_ne_zero hp0.ne')] at hinv
    refine hinv.congr fun n ↦ ?_
    change (‖ξ n - η‖ ^ p) ^ (1 / p) = ‖ξ n - η‖
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  · obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).subset_closedBall 0
    set C_e := max C 0
    have hCe_nn : 0 ≤ C_e := le_max_right _ _
    have he_le : ∀ n,
        ⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ ≤ C_e := fun n ↦ by
      have h1 : |⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ| ≤ C := by
        simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hC (mem_range_self n)
      exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
    set R := max (max (4 * ‖η‖) ((4 : ℝ) ^ (1 / (p - 1)) * ‖η‖)) ((2 * C_e) ^ (1 / p))
    have hR_nn : 0 ≤ R := (by positivity : 0 ≤ (2 * C_e) ^ (1 / p)).trans (le_max_right _ _)
    have hξ_bdd : ∀ n, ‖ξ n‖ ≤ R := fun n ↦ by
      by_cases hbig : ‖ξ n‖ ≤ max (4 * ‖η‖) ((4 : ℝ) ^ (1 / (p - 1)) * ‖η‖)
      · exact hbig.trans (le_max_left _ _)
      · push Not at hbig
        have hξ_pos : 0 < ‖ξ n‖ :=
          lt_of_le_of_lt ((by positivity : 0 ≤ 4 * ‖η‖).trans (le_max_left _ _)) hbig
        have h1 : 4 * ‖η‖ < ‖ξ n‖ := lt_of_le_of_lt (le_max_left _ _) hbig
        have h2 : (4 : ℝ) ^ (1 / (p - 1)) * ‖η‖ < ‖ξ n‖ :=
          lt_of_le_of_lt (le_max_right _ _) hbig
        have hexp : ⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ =
            ‖ξ n‖ ^ p - ⟪pLaplaceVec p (ξ n), η⟫_ℝ -
              ⟪pLaplaceVec p η, ξ n⟫_ℝ + ‖η‖ ^ p := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_pLaplaceVec_self hp1,
            inner_pLaplaceVec_self hp1]; ring
        have hcs1 : ⟪pLaplaceVec p (ξ n), η⟫_ℝ ≤ (1 / 4) * ‖ξ n‖ ^ p := by
          calc ⟪pLaplaceVec p (ξ n), η⟫_ℝ
              ≤ ‖ξ n‖ ^ (p - 1) * ‖η‖ := inner_pLaplaceVec_le hp1 (ξ n) η
            _ ≤ ‖ξ n‖ ^ (p - 1) * ((1 / 4) * ‖ξ n‖) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hξ_pos.le _)
            _ = (1 / 4) * (‖ξ n‖ ^ (p - 1) * ‖ξ n‖) := by ring
            _ = (1 / 4) * ‖ξ n‖ ^ p := by
                rw [← Real.rpow_add_one hξ_pos.ne' (p - 1), sub_add_cancel]
        have hcs2 : ⟪pLaplaceVec p η, ξ n⟫_ℝ ≤ (1 / 4) * ‖ξ n‖ ^ p := by
          have hη_pow : ‖η‖ ^ (p - 1) ≤ (1 / 4) * ‖ξ n‖ ^ (p - 1) := by
            have hdiv : ‖η‖ ≤ ‖ξ n‖ / (4 : ℝ) ^ (1 / (p - 1)) := by
              rw [le_div_iff₀ (by positivity), mul_comm]; exact h2.le
            calc ‖η‖ ^ (p - 1)
                ≤ (‖ξ n‖ / (4 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) :=
                  Real.rpow_le_rpow (norm_nonneg _) hdiv hpm1.le
              _ = ‖ξ n‖ ^ (p - 1) / ((4 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) :=
                  Real.div_rpow hξ_pos.le (by positivity) _
              _ = (1 / 4) * ‖ξ n‖ ^ (p - 1) := by
                  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpm1.ne',
                    Real.rpow_one]; ring
          calc ⟪pLaplaceVec p η, ξ n⟫_ℝ
              ≤ ‖η‖ ^ (p - 1) * ‖ξ n‖ := inner_pLaplaceVec_le hp1 η (ξ n)
            _ ≤ ((1 / 4) * ‖ξ n‖ ^ (p - 1)) * ‖ξ n‖ :=
                mul_le_mul_of_nonneg_right hη_pow hξ_pos.le
            _ = (1 / 4) * (‖ξ n‖ ^ (p - 1) * ‖ξ n‖) := by ring
            _ = (1 / 4) * ‖ξ n‖ ^ p := by
                rw [← Real.rpow_add_one hξ_pos.ne' (p - 1), sub_add_cancel]
        have hhalf : (1 / 2) * ‖ξ n‖ ^ p ≤ C_e := by
          have hη_nn : 0 ≤ ‖η‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
          linarith [he_le n]
        have hle_pow : ‖ξ n‖ ^ p ≤ 2 * C_e := by linarith
        have hle_norm : ‖ξ n‖ ≤ (2 * C_e) ^ (1 / p) := by
          have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hξ_pos.le _) hle_pow
            (by positivity : 0 ≤ 1 / p)
          rwa [← Real.rpow_mul hξ_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at h3
        exact hle_norm.trans (le_max_right _ _)
    set M := R + ‖η‖ + 1
    have hM_pos : 0 < M := by positivity
    set c : ℝ := (p - 1) * M ^ (p - 2)
    have hc_pos : 0 < c := by positivity
    have hsq_tend : Tendsto (fun n ↦ ‖ξ n - η‖ ^ 2) atTop (𝓝 0) := by
      have hscale : Tendsto (fun n ↦ c⁻¹ *
          ⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ) atTop (𝓝 0) := by
        simpa only [mul_zero] using ht.const_mul c⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
        (fun n ↦ sq_nonneg _) fun n ↦ ?_
      rcases eq_or_ne (ξ n) η with heq | hne
      · simp [heq]
      · have hpos : 0 < ‖ξ n‖ + ‖η‖ := by
          by_contra h0
          push Not at h0
          have h1 : ξ n = 0 :=
            norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg η]) (norm_nonneg _))
          have h2 : η = 0 :=
            norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (ξ n)]) (norm_nonneg _))
          exact hne (h1.trans h2.symm)
        have hsum_le : ‖ξ n‖ + ‖η‖ ≤ M := by linarith [hξ_bdd n]
        have hpow_ge : M ^ (p - 2) ≤ (‖ξ n‖ + ‖η‖) ^ (p - 2) :=
          Real.rpow_le_rpow_of_nonpos hpos hsum_le (sub_nonpos.mpr hp2.le)
        have htl := subquadratic_mul_norm_sub_sq_le_inner_pLaplaceVec_sub hp1 hp2.le hpos
        have hcle : c * ‖ξ n - η‖ ^ 2 ≤
            ⟪pLaplaceVec p (ξ n) - pLaplaceVec p η, ξ n - η⟫_ℝ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge hpm1.le)
            (sq_nonneg _)).trans htl
        exact (le_inv_mul_iff₀ hc_pos).mpr hcle
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)

end PointwiseTartarLindqvist

/-! ### 3. Truncation Compactness and A.E. Limit Extraction -/

section StepThree

variable {N : ℕ}

/-- Compactness extraction for sequences of `IsSignedRenormalizedPLaplaceSol` solutions with
uniformly bounded total variation and singular masses on a bounded open set `Ω` (`1 < p`, `N ≠ 0`):
extracts a strictly increasing subsequence `φ` with a measurable a.e.-finite limit `uLim`
(vanishing outside `Ω`) and, for every real `k > 0`, truncation limit data
`(tLim k, gradTruncLim k)` satisfying `HasWeakDirichletGrad`, energy bound `≤ 3 k M_data`,
strong `L^p(Ω)` truncation convergence, and weak `L^p(Ω)` gradient convergence. -/
theorem exists_subseq_trunc_weak_compact [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {M_data : ℝ} (hM_nn : 0 ≤ M_data)
    (hμsP : ∀ n, (μsPosSeq n Ω).toReal ≤ M_data)
    (hμsN : ∀ n, (μsNegSeq n Ω).toReal ≤ M_data)
    (hTV : ∀ n {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
      Measurable ψ → 0 ≤ B → (∀ x, |ψ x| ≤ B) →
      |(∫ x in Ω, ψ x ∂(μ₀PosSeq n)) -
        (∫ x in Ω, ψ x ∂(μ₀NegSeq n))| ≤ B * M_data) :
    ∃ (φ : ℕ → ℕ) (uLim : EuclideanSpace ℝ (Fin N) → EReal)
      (tLim : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
      (gradTruncLim : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      StrictMono φ ∧ Measurable uLim ∧ (∀ x ∈ Ωᶜ, uLim x = 0) ∧
      (∀ᵐ x ∂(volume.restrict Ω), uLim x ≠ ⊥ ∧ uLim x ≠ ⊤) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (uLim x))) ∧
      (∀ k : ℝ, 0 < k →
        Measurable (tLim k) ∧ (∀ x, |tLim k x| ≤ k) ∧
        HasWeakDirichletGrad p Ω (tLim k) (gradTruncLim k) ∧
        (tLim k =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x)) ∧
        (∫ x in Ω, ‖gradTruncLim k x‖ ^ p ∂volume ≤ k * (3 * M_data)) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ symmTruncEReal k (uSeq (φ n) x) - tLim k x)
          (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) ∧
        (∀ {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
          MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) →
          Tendsto (fun n ↦ ∫ x in Ω, ⟪F x, renormGradTrunc (huSeq (φ n)) k x⟫_ℝ ∂volume)
            atTop (𝓝 (∫ x in Ω, ⟪F x, gradTruncLim k x⟫_ℝ ∂volume)))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  have hEn : ∀ (n : ℕ) {k : ℝ}, 0 < k →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) k x‖ ^ p ∂volume ≤ k * (3 * M_data) :=
    fun n {k} hk ↦
      (integral_norm_gradTrunc_rpow_le (huSeq n) hp1 hΩ hΩb (hTV n) hk).trans
        (mul_le_mul_of_nonneg_left (by linarith [hμsP n, hμsN n]) hk.le)
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦
    ∃ (w : EuclideanSpace ℝ (Fin N) → ℝ)
      (gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      Measurable w ∧ HasWeakDirichletGrad p Ω w gw ∧
      ∫ x in Ω, ‖gw x‖ ^ p ∂volume ≤ ((m + 1 : ℕ) : ℝ) * (3 * M_data) ∧
      ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun n ↦ symmTruncEReal ((m + 1 : ℕ) : ℝ) (uSeq (ψ n) x)) atTop (𝓝 (w x))
  have hP_step : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ η, StrictMono η ∧ P m (ψ ∘ η) := fun m ψ _ ↦ by
    have hk : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨w, gw, uS, v, η, hη, hwm, hwhw, _, huS_g, _, hv_g, hwk, _, hae⟩ :=
      exists_w1p0_subseq_weak_and_Lp hp1 hΩ hΩb
        (fun n ↦ hasWeakDirichletGrad_renormGradTrunc (huSeq (ψ n)) hk)
        (fun n ↦ hEn (ψ n) hk)
    have hle := integral_norm_rpow_le_of_weak_w1p0 hp1 hΩ hwk (fun n ↦ huS_g (η n)) hv_g
      (by positivity) (fun n ↦ hEn (ψ (η n)) hk)
    exact ⟨η, hη, w, gw, hwm, hwhw, hle, hae⟩
  have hP_sub : ∀ m {ψ η : ℕ → ℕ},
      StrictMono ψ → StrictMono η → P m ψ → P m (ψ ∘ η) :=
    fun m {ψ η} _ hη ⟨w, gw, hwm, hwhw, hle, hae⟩ ↦
      ⟨w, gw, hwm, hwhw, hle, hae.mono fun x hx ↦ hx.comp hη.tendsto_atTop⟩
  have hP_shift : ∀ m {ψ : ℕ → ℕ},
      StrictMono ψ → P m (fun k ↦ ψ (k + m)) → P m ψ :=
    fun m {ψ} _ ⟨w, gw, hwm, hwhw, hle, hae⟩ ↦
      ⟨w, gw, hwm, hwhw, hle, hae.mono fun x hx ↦ (tendsto_add_atTop_iff_nat m).mp hx⟩
  obtain ⟨φ, hφ, hPφ⟩ := exists_diag_subseq hP_step hP_sub hP_shift
  choose wNat gwNat hwNat_m hwNat_hw hwNat_en hwNat_ae using hPφ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨C_sob, hCsob_nn, hsob⟩ := exists_sobolev_const_of_hasWeakDirichletGrad hp1 hΩ hΩb
    (q := p) le_rfl (by rw [sub_self]; exact inv_pos.mpr hNpos)
  have hae_bdd_nat :
      ∀ᵐ x ∂(volume.restrict Ω), ∃ m : ℕ, |wNat m x| < ((m + 1 : ℕ) : ℝ) := by
    let E : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
      fun m ↦ {x | x ∈ Ω ∧ ((m + 1 : ℕ) : ℝ) ≤ |wNat m x|}
    have hEm : ∀ m, MeasurableSet (E m) := fun m ↦
      hΩ.measurableSet.inter
        (measurableSet_le measurable_const (continuous_abs.measurable.comp (hwNat_m m)))
    have hE_le : ∀ m, (volume (E m)).toReal ≤
        C_sob ^ p * (3 * M_data) * ((m + 1 : ℕ) : ℝ) ^ (1 - p) := fun m ↦ by
      have hk : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hw_lp : MemLp (wNat m) (ENNReal.ofReal p) (volume.restrict Ω) :=
        (hasWeakDirichletGrad_iff.mp (hwNat_hw m)).2.1
      have hgw_lp : MemLp (gwNat m) (ENNReal.ofReal p) (volume.restrict Ω) :=
        (hasWeakDirichletGrad_iff.mp (hwNat_hw m)).2.2.1
      have hg_le : (eLpNorm (gwNat m) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (((m + 1 : ℕ) : ℝ) * (3 * M_data)) ^ (1 / p) := by
        have heq := eLpNorm_toReal_rpow_eq_integral hp0 hgw_lp
        have hpow := Real.rpow_le_rpow (by positivity)
          (heq ▸ hwNat_en m) (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
          Real.rpow_one] at hpow
      have hw_le : ∫ x in Ω, |wNat m x| ^ p ∂volume ≤
          C_sob ^ p * (((m + 1 : ℕ) : ℝ) * (3 * M_data)) := by
        have heq := eLpNorm_toReal_rpow_eq_integral hp0 hw_lp
        simp only [Real.norm_eq_abs] at heq
        rw [← heq]
        have h1 := (hsob (hwNat_hw m)).trans (mul_le_mul_of_nonneg_left hg_le hCsob_nn)
        calc (eLpNorm (wNat m) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p
            ≤ (C_sob * (((m + 1 : ℕ) : ℝ) * (3 * M_data)) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg h1 hp0.le
          _ = C_sob ^ p * (((m + 1 : ℕ) : ℝ) * (3 * M_data)) := by
              rw [Real.mul_rpow hCsob_nn (by positivity), ← Real.rpow_mul (by positivity),
                one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hcheb : ((m + 1 : ℕ) : ℝ) ^ p * (volume (E m)).toReal ≤
          ∫ x in Ω, |wNat m x| ^ p ∂volume := by
        have hval_int : IntegrableOn (fun x ↦ |wNat m x| ^ p) Ω volume := by
          have hi := hw_lp.integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hp0.le] at hi
          rw [IntegrableOn]; simpa only [Real.norm_eq_abs] using hi
        have h1 : ((m + 1 : ℕ) : ℝ) ^ p * (volume (E m)).toReal =
            ∫ _ in E m, ((m + 1 : ℕ) : ℝ) ^ p ∂volume := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        rw [h1]
        have hEsub : E m ⊆ Ω := fun _ hx ↦ hx.1
        have hfinE : IsFiniteMeasure (volume.restrict (E m)) :=
          ⟨by simpa using (measure_mono hEsub).trans_lt hΩb.measure_lt_top⟩
        refine (setIntegral_mono_on (integrable_const _) (hval_int.mono_set hEsub)
          (hEm m) fun x hx ↦ Real.rpow_le_rpow hk.le hx.2 hp0.le).trans ?_
        exact setIntegral_mono_set hval_int (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall hEsub)
      have hdiv : (volume (E m)).toReal ≤
          C_sob ^ p * (((m + 1 : ℕ) : ℝ) * (3 * M_data)) / ((m + 1 : ℕ) : ℝ) ^ p :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hk p)).mpr
          ((mul_comm _ _).trans_le (hcheb.trans hw_le))
      refine hdiv.trans_eq ?_
      have hpow :
          ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ p = ((m + 1 : ℕ) : ℝ) ^ (1 - p) := by
        rw [Real.rpow_sub hk, Real.rpow_one]
      calc C_sob ^ p * (((m + 1 : ℕ) : ℝ) * (3 * M_data)) / ((m + 1 : ℕ) : ℝ) ^ p
          = C_sob ^ p * (3 * M_data) *
              (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ p) := by ring
        _ = C_sob ^ p * (3 * M_data) * ((m + 1 : ℕ) : ℝ) ^ (1 - p) := by rw [hpow]
    have hvol_zero : volume (⋂ m : ℕ, E m) = 0 := by
      have h0 : (volume (⋂ m : ℕ, E m)).toReal ≤ 0 := by
        have ht : Tendsto
            (fun m : ℕ ↦ C_sob ^ p * (3 * M_data) * ((m + 1 : ℕ) : ℝ) ^ (1 - p))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
          have h2 : Tendsto
              (fun m : ℕ ↦ C_sob ^ p * (3 * M_data) * ((m + 1 : ℕ) : ℝ) ^ (-(p - 1)))
              atTop (𝓝 0) := by
            simpa only [mul_zero, Function.comp_apply] using
              ((tendsto_rpow_neg_atTop (sub_pos.mpr hp1)).comp h1).const_mul
                (C_sob ^ p * (3 * M_data))
          refine h2.congr fun m ↦ ?_
          rw [show -(p - 1) = 1 - p by ring]
        exact ge_of_tendsto ht (Eventually.of_forall fun m ↦
          (ENNReal.toReal_mono ((measure_mono (fun _ hx ↦ hx.1 : E m ⊆ Ω)).trans_lt
            hΩb.measure_lt_top).ne (measure_mono (iInter_subset E m))).trans (hE_le m))
      have hfin : volume (⋂ m : ℕ, E m) ≠ ⊤ :=
        ((measure_mono ((iInter_subset E 0).trans (fun _ hx ↦ hx.1 : E 0 ⊆ Ω))).trans_lt
          hΩb.measure_lt_top).ne
      exact ((ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm h0 ENNReal.toReal_nonneg)).resolve_right hfin
    have hnot_inter : ∀ᵐ x ∂(volume.restrict Ω), x ∉ ⋂ m : ℕ, E m := by
      rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
      exact measure_mono_null (fun x ⟨hx, _⟩ ↦ by simpa using hx) hvol_zero
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hnot_inter] with x hxΩ hxnot
    simp only [mem_iInter, not_forall] at hxnot
    obtain ⟨m, hm⟩ := hxnot
    refine ⟨m, ?_⟩
    by_contra hge
    push Not at hge
    exact hm ⟨hxΩ, hge⟩
  let uLim : EuclideanSpace ℝ (Fin N) → EReal :=
    Ω.indicator (fun x ↦ liminf (fun n ↦ uSeq (φ n) x) atTop)
  have huLim_m : Measurable uLim :=
    (Measurable.liminf fun n ↦ (huSeq (φ n)).1).indicator hΩ.measurableSet
  have huLim_compl : ∀ x ∈ Ωᶜ, uLim x = 0 := fun x hx ↦ indicator_of_notMem hx _
  have hae_all_nat : ∀ᵐ x ∂(volume.restrict Ω), ∀ m : ℕ,
      Tendsto (fun n ↦ symmTruncEReal ((m + 1 : ℕ) : ℝ) (uSeq (φ n) x))
        atTop (𝓝 (wNat m x)) :=
    ae_all_iff.mpr hwNat_ae
  have hae_conv_and_fin : ∀ᵐ x ∂(volume.restrict Ω),
      (uLim x ≠ ⊥ ∧ uLim x ≠ ⊤) ∧
        Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (uLim x)) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hae_all_nat, hae_bdd_nat] with
      x hxΩ hnat ⟨m, hm⟩
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hev_lt : ∀ᶠ n in atTop, |symmTruncEReal ((m + 1 : ℕ) : ℝ) (uSeq (φ n) x)| <
        ((m + 1 : ℕ) : ℝ) :=
      ((continuous_abs.tendsto (wNat m x)).comp (hnat m)).eventually (gt_mem_nhds hm)
    have hev_eq : ∀ᶠ n in atTop,
        uSeq (φ n) x = ((symmTruncEReal ((m + 1 : ℕ) : ℝ) (uSeq (φ n) x) : ℝ) : EReal) :=
      hev_lt.mono fun n hn ↦ by
        cases hu : uSeq (φ n) x with
        | bot =>
          rw [hu, symmTruncEReal_bot, abs_neg, abs_of_pos hm_pos] at hn
          exact absurd hn (lt_irrefl _)
        | top =>
          rw [hu, symmTruncEReal_top, abs_of_pos hm_pos] at hn
          exact absurd hn (lt_irrefl _)
        | coe t =>
          rw [hu, symmTruncEReal_coe] at hn
          rw [symmTruncEReal_coe]
          congr 1
          by_contra hne
          have hge : ((m + 1 : ℕ) : ℝ) ≤ |t| := by
            by_contra hlt
            push Not at hlt
            rw [abs_lt] at hlt
            exact hne (by rw [symmTrunc_def, min_eq_right hlt.2.le, max_eq_right hlt.1.le])
          have heq_abs : |symmTrunc ((m + 1 : ℕ) : ℝ) t| = ((m + 1 : ℕ) : ℝ) := by
            rcases le_or_gt 0 t with ht0 | ht0
            · rw [abs_of_nonneg ht0] at hge
              rw [symmTrunc_def, min_eq_left hge, max_eq_right (by linarith), abs_of_pos hm_pos]
            · rw [abs_of_neg ht0] at hge
              rw [symmTrunc_def, min_eq_right (by linarith), max_eq_left (by linarith),
                abs_neg, abs_of_pos hm_pos]
          linarith
    have ht_coe : Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 ((wNat m x : ℝ) : EReal)) :=
      ((continuous_coe_real_ereal.tendsto (wNat m x)).comp (hnat m)).congr'
        (hev_eq.mono fun _ h ↦ h.symm)
    have hu_eq : uLim x = ((wNat m x : ℝ) : EReal) := by
      simp only [uLim, indicator_of_mem hxΩ, ht_coe.liminf_eq]
    rw [hu_eq]
    exact ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ht_coe⟩
  have hreal_k : ∀ k : ℝ, 0 < k →
      ∃ (tK : EuclideanSpace ℝ (Fin N) → ℝ)
        (gK : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        Measurable tK ∧ (∀ x, |tK x| ≤ k) ∧ HasWeakDirichletGrad p Ω tK gK ∧
        (tK =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x)) ∧
        (∫ x in Ω, ‖gK x‖ ^ p ∂volume ≤ k * (3 * M_data)) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ symmTruncEReal k (uSeq (φ n) x) - tK x)
          (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) ∧
        (∀ {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
          MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) →
          Tendsto (fun n ↦ ∫ x in Ω, ⟪F x, renormGradTrunc (huSeq (φ n)) k x⟫_ℝ ∂volume)
            atTop (𝓝 (∫ x in Ω, ⟪F x, gK x⟫_ℝ ∂volume))) := fun k hk ↦ by
    have htr_ae : ∀ᵐ x ∂(volume.restrict Ω),
        Tendsto (fun n ↦ symmTruncEReal k (uSeq (φ n) x)) atTop
          (𝓝 (symmTruncEReal k (uLim x))) :=
      hae_conv_and_fin.mono fun x hx ↦ ((continuous_symmTruncEReal hk.le).tendsto _).comp hx.2
    choose uK huK_val huK_grad using fun n ↦
      toW1p0_of_hasWeakDirichletGrad hp1 hΩ hΩb
        (hasWeakDirichletGrad_renormGradTrunc (huSeq (φ n)) hk)
    obtain ⟨vK, hvK_val, hweakK⟩ := tendsto_toWeakSpace_of_bounded_of_ae hp1 hΩ hΩb
      (fun n ↦ hasWeakDirichletGrad_renormGradTrunc (huSeq (φ n)) hk) huK_val
      (fun n ↦ hEn (φ n) hk) htr_ae
    obtain ⟨t₀, ht₀_m, ht₀_ae, ht₀_hw⟩ :=
      exists_hasWeakDirichletGrad_of_w1p0 hp1 hΩ hΩb vK
    let gK : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      Ω.indicator (W1p.gradient (vK : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    let tK : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ symmTrunc k (t₀ x)
    have ht₀_ae_tr : t₀ =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x) :=
      ht₀_ae.trans hvK_val
    have htK_ae : tK =ᵐ[volume.restrict Ω] fun x ↦ symmTruncEReal k (uLim x) := by
      filter_upwards [ht₀_ae_tr] with x hx
      dsimp only [tK]
      rw [hx]
      have hle := abs_le.mp (abs_symmTruncEReal_le hk.le (uLim x))
      rw [symmTrunc_def, min_eq_right hle.2, max_eq_right hle.1]
    have htK_hw : HasWeakDirichletGrad p Ω tK gK := by
      have hcomp := ht₀_hw.comp_symmTrunc hp1 hΩ hΩb hk.le
      have hgeq :
          Ω.indicator (fun x ↦ if -k ≤ t₀ x ∧ t₀ x ≤ k then gK x else 0)
            =ᵐ[volume.restrict Ω] gK := by
        filter_upwards [ht₀_ae_tr, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
        have hle : -k ≤ t₀ x ∧ t₀ x ≤ k :=
          abs_le.mp (hx ▸ abs_symmTruncEReal_le hk.le (uLim x))
        simp only [indicator_of_mem hxΩ, hle, and_self, ↓reduceIte]
      have h1 := hcomp.congr_grad hp1 hΩ hgeq
      have hind_gK : Ω.indicator gK = gK := funext fun x ↦ by
        by_cases hx : x ∈ Ω <;> simp [gK, hx]
      rwa [hind_gK] at h1
    have hgvK : (W1p.gradient (vK : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =ᵐ[volume.restrict Ω] gK :=
      (indicator_ae_eq_restrict hΩ.measurableSet _).symm
    have hen_K : ∫ x in Ω, ‖gK x‖ ^ p ∂volume ≤ k * (3 * M_data) :=
      integral_norm_rpow_le_of_weak_w1p0 hp1 hΩ hweakK huK_grad hgvK
        (by positivity) (fun n ↦ hEn (φ n) hk)
    have hLp_K : Tendsto (fun n ↦ eLpNorm (fun x ↦ symmTruncEReal k (uSeq (φ n) x) - tK x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      have : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
      have hint_tend : Tendsto (fun n ↦ ∫ x in Ω,
          ‖symmTruncEReal k (uSeq (φ n) x) - tK x‖ ^ p ∂volume) atTop (𝓝 0) := by
        have hm_n : ∀ n, AEStronglyMeasurable
            (fun x ↦ ‖symmTruncEReal k (uSeq (φ n) x) - tK x‖ ^ p)
            (volume.restrict Ω) := fun n ↦
          ((((continuous_symmTruncEReal hk.le).measurable.comp (huSeq (φ n)).1).sub
            ((continuous_symmTrunc k).measurable.comp ht₀_m)).norm.pow_const
            p).aestronglyMeasurable
        have hdom := tendsto_integral_of_dominated_convergence
          (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (2 * k) ^ p) hm_n (integrable_const _)
          (fun n ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
            rw [Real.norm_eq_abs]
            exact (abs_sub _ _).trans (by
              linarith [abs_symmTruncEReal_le hk.le (uSeq (φ n) x),
                abs_symmTrunc_le hk.le (t₀ x)]))
          (by
            filter_upwards [htr_ae, htK_ae] with x hx1 hx2
            rw [hx2]
            have hsub : Tendsto (fun n ↦ ‖symmTruncEReal k (uSeq (φ n) x) -
                symmTruncEReal k (uLim x)‖) atTop (𝓝 0) := by
              have hd : Tendsto (fun n ↦ symmTruncEReal k (uSeq (φ n) x) -
                  symmTruncEReal k (uLim x)) atTop (𝓝 (0 : ℝ)) := by
                simpa only [sub_self] using
                  hx1.sub (tendsto_const_nhds (x := symmTruncEReal k (uLim x)))
              simpa only [norm_zero, Function.comp_def] using
                (continuous_norm.tendsto (0 : ℝ)).comp hd
            simpa only [Real.zero_rpow hp0.ne', Function.comp_def] using
              ((Real.continuous_rpow_const hp0.le).tendsto 0).comp hsub)
        rwa [integral_zero] at hdom
      have hrpow := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp
        (((ENNReal.continuous_ofReal.tendsto 0).comp hint_tend).trans
          (by rw [ENNReal.ofReal_zero]))
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at hrpow
      refine hrpow.congr fun n ↦ ?_
      change (ENNReal.ofReal
        (∫ x in Ω, ‖symmTruncEReal k (uSeq (φ n) x) - tK x‖ ^ p ∂volume)) ^ (1 / p) = _
      have hdiff_lp : MemLp (fun x ↦ symmTruncEReal k (uSeq (φ n) x) - tK x) (ENNReal.ofReal p)
          (volume.restrict Ω) :=
        ((hasWeakDirichletGrad_iff.mp
          (hasWeakDirichletGrad_renormGradTrunc (huSeq (φ n)) hk)).2.1).sub
          (hasWeakDirichletGrad_iff.mp htK_hw).2.1
      rw [← lintegral_enorm_rpow_eq_ofReal_integral hp0 hdiff_lp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hdiff_lp.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
    exact ⟨tK, gK, (continuous_symmTrunc k).measurable.comp ht₀_m,
      fun x ↦ abs_symmTrunc_le hk.le (t₀ x), htK_hw, htK_ae, hen_K, hLp_K,
      fun {F} hF ↦ tendsto_integral_inner_of_weak_w1p0 hp1 hΩ hweakK huK_grad hgvK hF⟩
  let tLim : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun k ↦
    if hk : 0 < k then (hreal_k k hk).choose else 0
  let gradTruncLim : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun k ↦
    if hk : 0 < k then (hreal_k k hk).choose_spec.choose else 0
  refine ⟨φ, uLim, tLim, gradTruncLim, hφ, huLim_m, huLim_compl,
    hae_conv_and_fin.mono fun _ h ↦ h.1, hae_conv_and_fin.mono fun _ h ↦ h.2, fun k hk ↦ ?_⟩
  simp only [tLim, gradTruncLim, hk, ↓reduceDIte]
  exact (hreal_k k hk).choose_spec.choose_spec

end StepThree

end TauCeti.PDE
