/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Weierstrass
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

/-!
# Slice Non-Verticality Propagation for Multivariate Meromorphic Functions

This module establishes the propagation of slice non-verticality for meromorphic functions on a
product `U_w ×ˢ Δ' ⊆ ℂ × (ℂ × E)` (`exists_countable_singular_slice_of_isMeromorphicExtOn`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): if `U_w ⊆ ℂ` is connected and
open, `z'₀ ∈ Δ'`, and `(w₁⁰, z'₀)` lies outside the intrinsic singular locus for at least one
`w₁⁰ ∈ U_w`, then `{w₁ ∈ U_w | (w₁, z'₀) ∈ Σ}` is closed and discrete in `U_w` (and countable).

## Main results

* `PaperLib.SeveralComplexVariables.exists_countable_singular_slice_of_isMeromorphicExtOn`:
  propagation of slice non-verticality (`lem:levi-mero-propagation`).

## References

* E. E. Levi, *Studii sui punti singolari essenziali delle funzioni analitiche di due o più
  variabili complesse*, Ann. Mat. Pura Appl. (3) **17** (1910), 61–87.
* Y.-T. Siu, *Techniques of Extension of Analytic Objects*, Marcel Dekker, 1974.
* R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
  Springer, 1986, `doi:10.1007/978-1-4757-1918-5`.
-/

public section

noncomputable section

open Complex Filter Function Metric Polynomial Real Set Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Private Topological, Taylor-Coefficient, and Weierstrass Helpers -/

section Helpers

/-- Any locally discrete subset `A` of `ℂ` (`∀ a ∈ A, ∃ V, IsOpen V ∧ a ∈ V ∧ V ∩ A ⊆ {a}`) is
countable. -/
private lemma countable_of_locally_discrete {A : Set ℂ}
    (hA : ∀ a ∈ A, ∃ V, IsOpen V ∧ a ∈ V ∧ V ∩ A ⊆ {a}) :
    A.Countable := by
  classical
  have hrad : ∀ a : ℂ, ∃ r > 0, ∃ V, IsOpen V ∧ (a ∈ A → a ∈ V ∧ V ∩ A ⊆ {a} ∧
      Metric.ball a (2 * r) ⊆ V) := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨V, hVo, haV, hVA⟩ := hA a ha
      obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hVo a haV
      refine ⟨R / 2, half_pos hR, V, hVo, fun _ ↦ ⟨haV, hVA, ?_⟩⟩
      have h2R : 2 * (R / 2) = R := by ring
      rwa [h2R]
    · exact ⟨1, zero_lt_one, Set.univ, isOpen_univ, fun h ↦ absurd h ha⟩
  choose rad hrad_pos V _ hV_prop using hrad
  have hdisj : A.PairwiseDisjoint (fun a ↦ Metric.ball a (rad a)) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hza hzb
    have hda : dist a z < rad a := by simpa only [dist_comm] using Metric.mem_ball.mp hza
    have hdb : dist z b < rad b := Metric.mem_ball.mp hzb
    have hdab : dist a b < rad a + rad b := (dist_triangle a z b).trans_lt (add_lt_add hda hdb)
    rcases le_total (rad a) (rad b) with hle | hle
    · obtain ⟨_, hVA, hsub⟩ := hV_prop b hb
      have haVb : a ∈ V b ∩ A := ⟨hsub (Metric.mem_ball.mpr (by linarith)), ha⟩
      exact hab (Set.mem_singleton_iff.mp (hVA haVb))
    · obtain ⟨_, hVA, hsub⟩ := hV_prop a ha
      have hbVa : b ∈ V a ∩ A :=
        ⟨hsub (Metric.mem_ball.mpr (by rw [dist_comm]; linarith)), hb⟩
      exact hab (Set.mem_singleton_iff.mp (hVA hbVa)).symm
  exact hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    fun a _ ↦ ⟨a, Metric.mem_ball_self (hrad_pos a)⟩

/-- Any nonempty open subset of `ℂ` is uncountable. -/
private lemma not_countable_of_isOpen_nonempty {V : Set ℂ} (hVo : IsOpen V) (hVne : V.Nonempty) :
    ¬ V.Countable := by
  obtain ⟨z₀, hz₀⟩ := hVne
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hVo z₀ hz₀
  have hIoo_sub : (fun t : ℝ ↦ z₀ + (t : ℂ)) '' Set.Ioo 0 r ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    refine hrV ?_
    rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  intro hV_count
  have himg_count : ((fun t : ℝ ↦ z₀ + (t : ℂ)) '' Set.Ioo 0 r).Countable :=
    hV_count.mono hIoo_sub
  have hinj : Function.Injective (fun t : ℝ ↦ z₀ + (t : ℂ)) := fun _ _ h ↦
    Complex.ofReal_injective (add_left_cancel h)
  have hIoo_count : (Set.Ioo (0 : ℝ) r).Countable :=
    Set.countable_of_injective_of_countable_image hinj.injOn himg_count
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hr] at hIoo_count
  exact Cardinal.aleph0_lt_continuum.not_ge hIoo_count

/-- Analyticity of the directional Taylor coefficients
`w₁ ↦ iteratedDeriv m (t ↦ h(w₁, z'₀ + tξ)) 0` on `Metric.ball ζ₁ δ₁` for `h` analytic on
`Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁`. -/
private lemma analyticOnNhd_directionalIteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ζ₁ : ℂ} {δ₁ : ℝ} {z'₀ ξ : ℂ × E} {h : ℂ × (ℂ × E) → ℂ}
    (hδ₁ : 0 < δ₁) (hh : AnalyticOnNhd ℂ h (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁)) (m : ℕ) :
    AnalyticOnNhd ℂ
      (fun w₁ ↦ iteratedDeriv m (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ)) 0)
      (Metric.ball ζ₁ δ₁) := by
  let Rξ : ℝ := if ‖ξ‖ = 0 then 1 else δ₁ / (2 * ‖ξ‖)
  have hRξ_pos : 0 < Rξ := by
    dsimp only [Rξ]
    split_ifs with h0
    · exact zero_lt_one
    · positivity
  have hmap : ∀ t ∈ Metric.closedBall (0 : ℂ) Rξ, z'₀ + t • ξ ∈ Metric.ball z'₀ δ₁ := by
    intro t ht
    rw [Metric.mem_ball, dist_self_add_left, norm_smul]
    have ht_le : ‖t‖ ≤ Rξ := by simpa only [Metric.mem_closedBall, dist_zero_right] using ht
    by_cases hξ0 : ‖ξ‖ = 0
    · simpa only [hξ0, mul_zero] using hδ₁
    · have hRξ_eq : Rξ = δ₁ / (2 * ‖ξ‖) := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hξ0
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hξ0)
      calc
        ‖t‖ * ‖ξ‖ ≤ Rξ * ‖ξ‖ := mul_le_mul_of_nonneg_right ht_le hξ_pos.le
        _ = δ₁ / 2 := by rw [hRξ_eq]; field_simp
        _ < δ₁ := half_lt_self hδ₁
  let F : ℂ × ℂ → ℂ := fun p ↦ (1 / p.2 ^ (m + 1)) * h (p.1, z'₀ + p.2 • ξ)
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball ζ₁ δ₁ ×ˢ Metric.sphere (0 : ℂ) |Rξ|) := by
    rintro ⟨w₁, ζ⟩ ⟨hw₁, hζ⟩
    have hζ_norm : ‖ζ‖ = Rξ := by
      simpa only [Metric.mem_sphere, dist_zero_right, abs_of_pos hRξ_pos] using hζ
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm ▸ hRξ_pos.ne')
    have hz'_mem : z'₀ + ζ • ξ ∈ Metric.ball z'₀ δ₁ :=
      hmap ζ (Metric.mem_closedBall.mpr (by rw [dist_zero_right, hζ_norm]))
    have hpow_ne : ζ ^ (m + 1) ≠ 0 := pow_ne_zero _ hζ_ne
    have hinv_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ 1 / p.2 ^ (m + 1)) (w₁, ζ) :=
      analyticAt_const.div (analyticAt_snd.pow _) hpow_ne
    have hcomp_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ h (p.1, z'₀ + p.2 • ξ)) (w₁, ζ) := by
      refine (hh (w₁, z'₀ + ζ • ξ) ⟨hw₁, hz'_mem⟩).comp_of_eq ?_ rfl
      exact analyticAt_fst.prod (analyticAt_const.add (analyticAt_snd.smul analyticAt_const))
    exact hinv_an.mul hcomp_an
  have hJ_an : AnalyticOnNhd ℂ (fun w₁ ↦ ∮ ζ in C(0, Rξ), F (w₁, ζ)) (Metric.ball ζ₁ δ₁) :=
    TauCeti.analyticOnNhd_circleIntegral hF_an
  have hconst_an : AnalyticOnNhd ℂ
      (fun w₁ ↦ ((m.factorial : ℂ) / (2 * π * I)) * ∮ ζ in C(0, Rξ), F (w₁, ζ))
      (Metric.ball ζ₁ δ₁) :=
    analyticOnNhd_const.mul hJ_an
  refine hconst_an.congr isOpen_ball fun w₁ hw₁ ↦ ?_
  have hslice_diff : DifferentiableOn ℂ (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ))
      (Metric.closedBall 0 Rξ) := by
    intro t ht
    have ht_an : AnalyticAt ℂ (fun s : ℂ ↦ h (w₁, z'₀ + s • ξ)) t :=
      (hh (w₁, z'₀ + t • ξ) ⟨hw₁, hmap t ht⟩).comp_of_eq
        (analyticAt_const.prod
          (analyticAt_const.add ((analyticAt_id (𝕜 := ℂ)).smul analyticAt_const))) rfl
    exact ht_an.differentiableAt.differentiableWithinAt
  have hcauchy := hslice_diff.circleIntegral_one_div_sub_center_pow_smul hRξ_pos m
  simp only [sub_zero, smul_eq_mul] at hcauchy
  change ((m.factorial : ℂ) / (2 * π * I)) *
      (∮ ζ in C(0, Rξ), (1 / ζ ^ (m + 1)) * h (w₁, z'₀ + ζ • ξ)) =
    iteratedDeriv m (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ)) 0
  rw [hcauchy]
  have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, Real.pi_ne_zero,
      Complex.I_ne_zero, or_self, not_false_eq_true]
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [h2pi, hm_ne]

/-- If `h` is analytic on `Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁` and takes a nonzero value there,
then there exists `(ξ, m)` such that `w₁ ↦ iteratedDeriv m (t ↦ h(w₁, z'₀ + tξ)) 0` is not
identically zero on `Metric.ball ζ₁ δ₁`. -/
private lemma exists_directionalIteratedDeriv_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ζ₁ : ℂ} {δ₁ : ℝ} {z'₀ : ℂ × E} {h : ℂ × (ℂ × E) → ℂ}
    (hδ₁ : 0 < δ₁) (hh : AnalyticOnNhd ℂ h (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁))
    (hne : ∃ q ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁, h q ≠ 0) :
    ∃ (ξ : ℂ × E) (m : ℕ), ∃ w₁ ∈ Metric.ball ζ₁ δ₁,
      iteratedDeriv m (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ)) 0 ≠ 0 := by
  by_contra! hall
  obtain ⟨⟨w₁, z'⟩, ⟨hw₁, hz'⟩, hq_ne⟩ := hne
  let ξ : ℂ × E := z' - z'₀
  let Ωt : Set ℂ := {t : ℂ | ‖t • ξ‖ < δ₁}
  have hΩtc : Convex ℝ Ωt := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have ht₁' : ‖t₁ • ξ‖ < δ₁ := ht₁
    have ht₂' : ‖t₂ • ξ‖ < δ₁ := ht₂
    change ‖(a • t₁ + b • t₂) • ξ‖ < δ₁
    have hsmul : (a • t₁ + b • t₂) • ξ = a • (t₁ • ξ) + b • (t₂ • ξ) := by
      rw [add_smul]
      congr 1 <;> rw [← smul_assoc, Complex.real_smul]
    rw [hsmul]
    calc
      ‖a • (t₁ • ξ) + b • (t₂ • ξ)‖ ≤ ‖a • (t₁ • ξ)‖ + ‖b • (t₂ • ξ)‖ := norm_add_le _ _
      _ = a * ‖t₁ • ξ‖ + b * ‖t₂ • ξ‖ := by
        simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * δ₁ + b * δ₁ := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          simpa using ht₂'
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁' ha_pos)
            (mul_le_mul_of_nonneg_left ht₂'.le hb)
      _ = δ₁ := by
        calc
          a * δ₁ + b * δ₁ = (a + b) * δ₁ := by ring
          _ = δ₁ := by rw [hab, one_mul]
  have h0_mem : (0 : ℂ) ∈ Ωt := by
    change ‖(0 : ℂ) • ξ‖ < δ₁
    simpa only [zero_smul, norm_zero] using hδ₁
  have h1_mem : (1 : ℂ) ∈ Ωt := by
    change ‖(1 : ℂ) • ξ‖ < δ₁
    simpa only [one_smul, ξ, ← dist_eq_norm] using Metric.mem_ball.mp hz'
  let φ : ℂ → ℂ := fun t ↦ h (w₁, z'₀ + t • ξ)
  have hφ_an : AnalyticOnNhd ℂ φ Ωt := by
    intro t ht
    have ht' : ‖t • ξ‖ < δ₁ := ht
    have hz'_mem : z'₀ + t • ξ ∈ Metric.ball z'₀ δ₁ := by
      simpa only [Metric.mem_ball, dist_self_add_left] using ht'
    exact (hh (w₁, z'₀ + t • ξ) ⟨hw₁, hz'_mem⟩).comp_of_eq
      (AnalyticAt.prod (𝕜 := ℂ) analyticAt_const
        (analyticAt_const.add ((analyticAt_id (𝕜 := ℂ)).smul analyticAt_const))) rfl
  have hφ_ord : analyticOrderAt φ 0 = ⊤ := by
    cases h : analyticOrderAt φ 0 using ENat.recTopCoe with
    | top => rfl
    | coe n =>
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt φ 0 := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hφ_an 0 h0_mem)]
        intro i _
        exact hall ξ i w₁ hw₁
      rw [h, Nat.cast_le] at hle
      omega
  have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := analyticOrderAt_eq_top.mp hφ_ord
  have hφ_zero : Set.EqOn φ 0 Ωt :=
    hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩtc.isPreconnected h0_mem hφ_ev
  have h1_zero : h (w₁, z') = 0 := by
    have hval := hφ_zero h1_mem
    simpa only [φ, one_smul, ξ, add_sub_cancel, Pi.zero_apply] using hval
  exact hq_ne h1_zero

/-- Zero set of a non-identically-zero analytic function on a connected open disc `Metric.ball c r`
is locally discrete in `Metric.ball c r` (and hence countable). -/
private lemma zeroSet_locally_discrete_on_ball {c : ℂ} {r : ℝ} {φ : ℂ → ℂ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball c r)) (hne : ∃ w ∈ Metric.ball c r, φ w ≠ 0) :
    ∀ ζ ∈ Metric.ball c r, ∃ V, IsOpen V ∧ ζ ∈ V ∧ V ∩ {w ∈ Metric.ball c r | φ w = 0} ⊆ {ζ} := by
  intro ζ hζ
  rcases (hφ ζ hζ).eventually_eq_zero_or_eventually_ne_zero with hzero | hne_nhds
  · have hEq : Set.EqOn φ 0 (Metric.ball c r) :=
      hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball c r).isPreconnected hζ hzero
    obtain ⟨w, hw, hwnz⟩ := hne
    exact absurd (hEq hw) hwnz
  · rw [eventually_nhdsWithin_iff] at hne_nhds
    obtain ⟨V, hV_sub, hVo, hζV⟩ := _root_.eventually_nhds_iff.mp hne_nhds
    refine ⟨V, hVo, hζV, fun w ⟨hwV, _, hφw⟩ ↦ ?_⟩
    by_contra hw_ne
    exact hV_sub w hwV hw_ne hφw

/-- Analytic vanishing order `k` from vanishing of iterated derivatives `< k` and nonvanishing at
`k`. -/
private lemma analyticOrderAt_eq_natCast_of_iteratedDeriv {φ : ℂ → ℂ} {z₀ : ℂ} {k : ℕ}
    (hφ : AnalyticAt ℂ φ z₀)
    (hlt : ∀ j < k, iteratedDeriv j φ z₀ = 0) (hk : iteratedDeriv k φ z₀ ≠ 0) :
    analyticOrderAt φ z₀ = (k : ℕ∞) := by
  have hle : (k : ℕ∞) ≤ analyticOrderAt φ z₀ :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hφ).mpr hlt
  have hnot : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt φ z₀ := by
    intro hge
    exact hk
      ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hφ).mp hge k (Nat.lt_succ_self k))
  cases htop : analyticOrderAt φ z₀ using ENat.recTopCoe with
  | top => exact absurd (htop ▸ le_top) hnot
  | coe n =>
    rw [htop, Nat.cast_le] at hle hnot
    have hkeqn : k = n := by omega
    rw [hkeqn]

/-- Core Weierstrass preparation/division step of `lem:levi-mero-propagation`: for any
`w₁_1 ∈ (Metric.ball ζ₁ δ₁ \ D₀) ∩ closure U_hol`, the point `(w₁_1, z'₀)` belongs to
`regLocus f S (U_w ×ˢ Δ')`. -/
private lemma mem_regLocus_of_mem_closure_Uhol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U_w : Set ℂ} {Δ' : Set (ℂ × E)} {z'₀ : ℂ × E}
    {S : Set (ℂ × (ℂ × E))} {f g h : ℂ × (ℂ × E) → ℂ} {ζ₁ w₁_1 : ℂ} {δ₁ : ℝ} {k : ℕ}
    {ξ₀ : ℂ × E} (hξ₀ : ξ₀ ≠ 0) (hδ₁ : 0 < δ₁)
    (hball_Uw : Metric.ball ζ₁ δ₁ ⊆ U_w) (hball_Δ' : Metric.ball z'₀ δ₁ ⊆ Δ')
    (hS_closed : IsOpen ((U_w ×ˢ Δ') \ S)) (hS_nd : interior S = ∅)
    (hf : Complex.IsMeromorphicExtOn f S (U_w ×ˢ Δ'))
    (hg : AnalyticOnNhd ℂ g (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁))
    (hh : AnalyticOnNhd ℂ h (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁))
    (hSig : intrinsicSingularLocus f S (U_w ×ˢ Δ') ∩
      (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁) ⊆
        {z ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ | h z = 0})
    (hmul : ∀ z ∈ (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁) \
        intrinsicSingularLocus f S (U_w ×ˢ Δ'),
      h z * regularize f S (U_w ×ˢ Δ') z = g z)
    (hk_min : ∀ j < k, ∀ w₁ ∈ Metric.ball ζ₁ δ₁,
      iteratedDeriv j (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ₀)) 0 = 0)
    (hw₁_1_mem : w₁_1 ∈ Metric.ball ζ₁ δ₁)
    (hw₁_1_nz : iteratedDeriv k (fun t : ℂ ↦ h (w₁_1, z'₀ + t • ξ₀)) 0 ≠ 0)
    (hw₁_1_cl :
      w₁_1 ∈ closure {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ')}) :
    (w₁_1, z'₀) ∈ regLocus f S (U_w ×ˢ Δ') := by
  by_cases hk0 : k = 0
  · subst hk0
    have hh0 : h (w₁_1, z'₀) ≠ 0 := by
      simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hw₁_1_nz
    have hmem_prod : (w₁_1, z'₀) ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ :=
      ⟨hw₁_1_mem, Metric.mem_ball_self hδ₁⟩
    by_contra hnot
    have hmem_Sig : (w₁_1, z'₀) ∈ intrinsicSingularLocus f S (U_w ×ˢ Δ') :=
      mem_intrinsicSingularLocus_iff.mpr
        ⟨⟨hball_Uw hw₁_1_mem, hball_Δ' (Metric.mem_ball_self hδ₁)⟩, hnot⟩
    exact hh0 (hSig ⟨hmem_Sig, hmem_prod⟩).2
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have : NeZero k := ⟨hk0⟩
    let L₁ : Submodule ℂ (ℂ × E) := Submodule.span ℂ {ξ₀}
    obtain ⟨E', hcompl⟩ := Submodule.exists_isCompl L₁
    let L_lin : ℂ × (ℂ × E') →ₗ[ℂ] ℂ × (ℂ × E) :=
      { toFun := fun p ↦ (p.2.1, p.1 • ξ₀ + (p.2.2 : ℂ × E))
        map_add' := fun p q ↦ by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul] <;> abel
        map_smul' := fun a p ↦ by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply,
            smul_add, smul_smul, smul_eq_mul] }
    have hL_bij : Function.Bijective L_lin := by
      refine ⟨fun p q hpq ↦ ?_, fun ⟨w₁, z'⟩ ↦ ?_⟩
      · have hw : p.2.1 = q.2.1 := (Prod.ext_iff.mp hpq).1
        have hz : p.1 • ξ₀ + (p.2.2 : ℂ × E) = q.1 • ξ₀ + (q.2.2 : ℂ × E) :=
          (Prod.ext_iff.mp hpq).2
        have hdiff_mem_L₁ : (p.1 - q.1) • ξ₀ ∈ L₁ :=
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ξ₀))
        have hdiff_eq : (p.1 - q.1) • ξ₀ = ((q.2.2 - p.2.2 : E') : ℂ × E) := by
          rw [sub_smul, Submodule.coe_sub, sub_eq_sub_iff_add_eq_add, hz]
          abel
        have hdiff_mem_E' : (p.1 - q.1) • ξ₀ ∈ E' := by
          rw [hdiff_eq]
          exact (q.2.2 - p.2.2).2
        have hzero : (p.1 - q.1) • ξ₀ = 0 := by
          rw [← Submodule.mem_bot (R := ℂ), ← hcompl.disjoint.eq_bot]
          exact ⟨hdiff_mem_L₁, hdiff_mem_E'⟩
        have hpq1 : p.1 = q.1 :=
          sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hξ₀)
        have hpq2 : p.2.2 = q.2.2 := by
          apply Subtype.ext
          rw [hpq1, sub_self, zero_smul, eq_comm, Submodule.coe_sub, sub_eq_zero] at hdiff_eq
          exact hdiff_eq.symm
        exact Prod.ext hpq1 (Prod.ext hw hpq2)
      · have hz_sup : z' ∈ L₁ ⊔ E' := by rw [hcompl.codisjoint.eq_top]; trivial
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hz_sup
        obtain ⟨z₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
        exact ⟨(z₁, (w₁, ⟨v, hv⟩)), Prod.ext rfl huv⟩
    let L : (ℂ × (ℂ × E')) ≃L[ℂ] (ℂ × (ℂ × E)) :=
      (LinearEquiv.ofBijective L_lin hL_bij).toContinuousLinearEquiv
    let Φ : ℂ × (ℂ × E') → ℂ × (ℂ × E) := fun p ↦ L p + ((0 : ℂ), z'₀)
    let Φ_inv : ℂ × (ℂ × E) → ℂ × (ℂ × E') := fun q ↦ L.symm (q - ((0 : ℂ), z'₀))
    have hΦ_inv : ∀ p, Φ_inv (Φ p) = p := fun p ↦ by
      simp only [Φ_inv, Φ, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    have hinv_Φ : ∀ q, Φ (Φ_inv q) = q := fun q ↦ by
      simp only [Φ, Φ_inv, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
    have hΦ_apply : ∀ z₁ : ℂ, ∀ w₁ : ℂ, ∀ w'' : E',
        Φ (z₁, (w₁, w'')) = (w₁, z'₀ + z₁ • ξ₀ + (w'' : ℂ × E)) := fun z₁ w₁ w'' ↦ by
      change L_lin (z₁, (w₁, w'')) + ((0 : ℂ), z'₀) = (w₁, z'₀ + z₁ • ξ₀ + (w'' : ℂ × E))
      simp only [L_lin, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero]
      exact Prod.ext rfl (by abel_nf)
    have hΦ_cont : Continuous Φ := L.continuous.add continuous_const
    have hΦ_inv_cont : Continuous Φ_inv :=
      L.symm.continuous.comp (continuous_id.sub continuous_const)
    have hΦ_an : AnalyticOnNhd ℂ Φ Set.univ := fun p _ ↦
      (L.toContinuousLinearMap.analyticAt p).add analyticAt_const
    have hΦ_inv_an : AnalyticOnNhd ℂ Φ_inv Set.univ := fun q _ ↦
      (L.symm.toContinuousLinearMap.analyticAt (q - ((0 : ℂ), z'₀))).comp_of_eq
        ((analyticAt_id (𝕜 := ℂ) (E := ℂ × (ℂ × E)) (z := q)).sub analyticAt_const) rfl
    let Ω_Φ : Set (ℂ × (ℂ × E')) := Φ ⁻¹' (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁)
    have hΩ_Φ_open : IsOpen Ω_Φ := (isOpen_ball.prod isOpen_ball).preimage hΦ_cont
    have hp0_mem : ((0 : ℂ), (w₁_1, (0 : E'))) ∈ Ω_Φ := by
      change Φ (0, (w₁_1, 0)) ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁
      rw [hΦ_apply, zero_smul, add_zero, Submodule.coe_zero, add_zero]
      exact ⟨hw₁_1_mem, Metric.mem_ball_self hδ₁⟩
    have hhΦ_an : AnalyticOnNhd ℂ (h ∘ Φ) Ω_Φ := fun p hp ↦
      (hh (Φ p) hp).comp (hΦ_an p (Set.mem_univ p))
    have hgΦ_an : AnalyticOnNhd ℂ (g ∘ Φ) Ω_Φ := fun p hp ↦
      (hg (Φ p) hp).comp (hΦ_an p (Set.mem_univ p))
    have hck_an : AnalyticOnNhd ℂ
        (fun w₁ ↦ iteratedDeriv k (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ₀)) 0)
        (Metric.ball ζ₁ δ₁) :=
      analyticOnNhd_directionalIteratedDeriv hδ₁ hh k
    have hck_cont : ContinuousAt
        (fun w₁ ↦ iteratedDeriv k (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ₀)) 0) w₁_1 :=
      (hck_an w₁_1 hw₁_1_mem).continuousAt
    obtain ⟨η₁, hη₁, hη₁_sub, hη₁_nz⟩ :
        ∃ η₁ > 0, Metric.ball w₁_1 η₁ ⊆ Metric.ball ζ₁ δ₁ ∧
          ∀ w₁ ∈ Metric.ball w₁_1 η₁,
            iteratedDeriv k (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ₀)) 0 ≠ 0 := by
      have hev : ∀ᶠ w₁ in 𝓝 w₁_1,
          w₁ ∈ Metric.ball ζ₁ δ₁ ∧
            iteratedDeriv k (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ₀)) 0 ≠ 0 :=
        Filter.Eventually.and (isOpen_ball.mem_nhds hw₁_1_mem) (hck_cont.eventually_ne hw₁_1_nz)
      obtain ⟨η₁, hη₁, hη₁_prop⟩ := Metric.mem_nhds_iff.mp hev
      exact ⟨η₁, hη₁, fun w hw ↦ (hη₁_prop hw).1, fun w hw ↦ (hη₁_prop hw).2⟩
    have hord_w₁_1 : analyticOrderAt (fun z₁ ↦ (h ∘ Φ) (z₁, (w₁_1, (0 : E')))) 0 = (k : ℕ∞) := by
      have hfun_eq : (fun z₁ ↦ (h ∘ Φ) (z₁, (w₁_1, (0 : E')))) =
          fun t : ℂ ↦ h (w₁_1, z'₀ + t • ξ₀) := by
        ext z₁
        simp only [Function.comp_apply, hΦ_apply, Submodule.coe_zero, add_zero]
      rw [hfun_eq]
      have hslice_an : AnalyticAt ℂ (fun t : ℂ ↦ h (w₁_1, z'₀ + t • ξ₀)) 0 :=
        (hh (w₁_1, z'₀) ⟨hw₁_1_mem, Metric.mem_ball_self hδ₁⟩).comp_of_eq
          (AnalyticAt.prod (𝕜 := ℂ) analyticAt_const
            (analyticAt_const.add ((analyticAt_id (𝕜 := ℂ)).smul analyticAt_const)))
          (by simp)
      exact analyticOrderAt_eq_natCast_of_iteratedDeriv hslice_an
        (fun j hj ↦ hk_min j hj w₁_1 hw₁_1_mem) hw₁_1_nz
    obtain ⟨ε₁, δ'₁, hε₁, hδ'₁, c, u, hsub_Ω, hc_an, hc0, hu_an, hu_ne, hprep⟩ :=
      weierstrassPreparation_on_prod hΩ_Φ_open hp0_mem hhΦ_an hord_w₁_1
    obtain ⟨δ'₂, hδ'₂, q, r, hδ'₂_sub, hq_an, hr_an, hdiv⟩ :=
      weierstrassDivision_monic_on_prod hε₁ isOpen_ball (Metric.mem_ball_self hδ'₁)
        (hgΦ_an.mono hsub_Ω) hc_an hc0 (R := ε₁ / 2) ⟨half_pos hε₁, half_lt_self hε₁⟩
    let δ₀ : ℝ := min (min δ'₂ η₁) (ε₁ / 2)
    have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ'₂ hη₁) (half_pos hε₁)
    have hδ₀_δ'₂ : δ₀ ≤ δ'₂ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₀_η₁ : δ₀ ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₀_eps2 : δ₀ ≤ ε₁ / 2 := min_le_right _ _
    have hδ₀_eps1 : δ₀ < ε₁ := hδ₀_eps2.trans_lt (half_lt_self hε₁)
    have hbox_sub_δ'₂ : Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀ ⊆
        Metric.ball (w₁_1, (0 : E')) δ'₂ := by
      intro p hp
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball hδ₀_δ'₂ hp.1, Metric.ball_subset_ball hδ₀_δ'₂ hp.2⟩
    have hbox_sub_δ'₁ : Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀ ⊆
        Metric.ball (w₁_1, (0 : E')) δ'₁ := hbox_sub_δ'₂.trans hδ'₂_sub
    have hfull_sub_Ω :
        Metric.ball (0 : ℂ) δ₀ ×ˢ (Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀) ⊆ Ω_Φ := by
      rintro ⟨z₁, ⟨w₁, w''⟩⟩ ⟨hz₁, hw⟩
      exact hsub_Ω ⟨Metric.ball_subset_ball hδ₀_eps1.le hz₁, hbox_sub_δ'₁ hw⟩
    have hc_zero_axis : ∀ w₁ ∈ Metric.ball w₁_1 δ₀, ∀ m : Fin k, c m (w₁, (0 : E')) = 0 := by
      intro w₁ hw₁ m
      have hw₁_η₁ : w₁ ∈ Metric.ball w₁_1 η₁ := Metric.ball_subset_ball hδ₀_η₁ hw₁
      have hw₁_ζ₁ : w₁ ∈ Metric.ball ζ₁ δ₁ := hη₁_sub hw₁_η₁
      have hslice_an : AnalyticAt ℂ (fun z₁ : ℂ ↦ h (w₁, z'₀ + z₁ • ξ₀)) 0 :=
        (hh (w₁, z'₀) ⟨hw₁_ζ₁, Metric.mem_ball_self hδ₁⟩).comp_of_eq
          ((analyticAt_const (𝕜 := ℂ) (E := ℂ) (x := (0 : ℂ))).prod
            ((analyticAt_const (𝕜 := ℂ) (E := ℂ) (x := (0 : ℂ))).add
              ((analyticAt_id (𝕜 := ℂ) (E := ℂ) (z := (0 : ℂ))).smul
                (analyticAt_const (𝕜 := ℂ) (E := ℂ) (x := (0 : ℂ))))))
          (by simp)
      have hord_w₁ : analyticOrderAt (fun z₁ : ℂ ↦ h (w₁, z'₀ + z₁ • ξ₀)) 0 = (k : ℕ∞) :=
        analyticOrderAt_eq_natCast_of_iteratedDeriv hslice_an
          (fun j hj ↦ hk_min j hj w₁ hw₁_ζ₁) (hη₁_nz w₁ hw₁_η₁)
      let Q : Polynomial ℂ := TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (w₁, (0 : E')))
      have hQ_eq : ∀ z₁ ∈ Metric.ball (0 : ℂ) ε₁,
          h (w₁, z'₀ + z₁ • ξ₀) = Q.eval z₁ * u (z₁, (w₁, (0 : E'))) := by
        intro z₁ hz₁
        have hp := hprep z₁ hz₁ (w₁, (0 : E'))
          (hδ'₂_sub (hbox_sub_δ'₂ ⟨hw₁, Metric.mem_ball_self hδ₀⟩))
        simp only [Function.comp_apply, hΦ_apply, Submodule.coe_zero, add_zero, sub_zero] at hp
        simpa only [Q, TauCeti.Polynomial.eval_monicOfCoeff] using hp
      have hu_slice_mem : (0, (w₁, (0 : E'))) ∈
          Metric.ball (0 : ℂ) ε₁ ×ˢ Metric.ball (w₁_1, (0 : E')) δ'₁ :=
        ⟨Metric.mem_ball_self hε₁, hbox_sub_δ'₁ ⟨hw₁, Metric.mem_ball_self hδ₀⟩⟩
      have hu_slice_an : AnalyticAt ℂ (fun z₁ ↦ u (z₁, (w₁, (0 : E')))) 0 :=
        (hu_an _ hu_slice_mem).comp_of_eq
          (AnalyticAt.prod (𝕜 := ℂ) analyticAt_id analyticAt_const) rfl
      have hu_slice_ord : analyticOrderAt (fun z₁ ↦ u (z₁, (w₁, (0 : E')))) 0 = 0 :=
        hu_slice_an.analyticOrderAt_eq_zero.mpr (hu_ne _ hu_slice_mem)
      have hQ_an : AnalyticAt ℂ (fun z₁ ↦ Q.eval z₁) 0 :=
        (AnalyticOnNhd.eval_polynomial Q) 0 trivial
      have hev : (fun z₁ ↦ h (w₁, z'₀ + z₁ • ξ₀)) =ᶠ[𝓝 0]
          fun z₁ ↦ Q.eval z₁ * u (z₁, (w₁, (0 : E'))) :=
        eventuallyEq_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)) hQ_eq
      have hord_mul : (k : ℕ∞) = Q.trailingDegree := by
        rw [← hord_w₁, analyticOrderAt_congr hev]
        rw [analyticOrderAt_fun_mul hQ_an hu_slice_an, hu_slice_ord, add_zero,
          Polynomial.analyticOrderAt_eval_zero]
      by_contra hcm_ne
      have hcoeff_ne : Q.coeff (m : ℕ) ≠ 0 := by
        simpa only [Q, TauCeti.Polynomial.coeff_monicOfCoeff] using hcm_ne
      have hle_m := Polynomial.trailingDegree_le_of_ne_zero hcoeff_ne
      rw [← hord_mul] at hle_m
      have hm_lt : (m : ℕ) < k := m.2
      exact absurd (Nat.cast_le.mp hle_m) hm_lt.not_ge
    have hr_zero_on_box : ∀ j : Fin k, ∀ p ∈ Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀,
        r j p = 0 := by
      have hUhol_meet : (Metric.ball w₁_1 δ₀ ∩
          {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ')}).Nonempty :=
        _root_.mem_closure_iff_nhds.mp hw₁_1_cl (Metric.ball w₁_1 δ₀)
          (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
      obtain ⟨w₁_star, hw₁_star_ball, _, hw₁_star_Uhol⟩ := hUhol_meet
      have hw₁_star_reg : (w₁_star, z'₀) ∈ regLocus f S (U_w ×ˢ Δ') := by
        by_contra hnot
        exact hw₁_star_Uhol (mem_intrinsicSingularLocus_iff.mpr
          ⟨⟨hball_Uw (hη₁_sub (Metric.ball_subset_ball hδ₀_η₁ hw₁_star_ball)),
            hball_Δ' (Metric.mem_ball_self hδ₁)⟩, hnot⟩)
      obtain ⟨_, W_star, hW_sub, hW_open, hstar_in_W, φ_star, hφ_star_an, hφ_star_eq⟩ :=
        mem_regLocus_iff.mp hw₁_star_reg
      have hfreg_eq_φ : Set.EqOn (regularize f S (U_w ×ˢ Δ')) φ_star W_star :=
        regularize_eqOn_of_analyticOnNhd hS_nd hW_sub hW_open hφ_star_an hφ_star_eq
      have hstar_in_ΦinvW : (0, (w₁_star, (0 : E'))) ∈ Φ ⁻¹' W_star := by
        change Φ (0, (w₁_star, 0)) ∈ W_star
        rw [hΦ_apply, zero_smul, add_zero, Submodule.coe_zero, add_zero]
        exact hstar_in_W
      have hΦinvW_open : IsOpen (Φ ⁻¹' W_star) := hW_open.preimage hΦ_cont
      obtain ⟨δ_star_raw, hδ_star_raw, hδ_star_sub⟩ :=
        Metric.isOpen_iff.mp hΦinvW_open (0, (w₁_star, (0 : E'))) hstar_in_ΦinvW
      obtain ⟨η_star_raw, hη_star_raw, hη_star_sub⟩ :=
        Metric.isOpen_iff.mp isOpen_ball w₁_star hw₁_star_ball
      let δ_star : ℝ := min (min δ_star_raw η_star_raw) δ₀
      have hδ_star : 0 < δ_star := lt_min (lt_min hδ_star_raw hη_star_raw) hδ₀
      have hδ_star_le_raw : δ_star ≤ δ_star_raw := (min_le_left _ _).trans (min_le_left _ _)
      have hδ_star_le_eta : δ_star ≤ η_star_raw := (min_le_left _ _).trans (min_le_right _ _)
      have hδ_star_le_δ₀ : δ_star ≤ δ₀ := min_le_right _ _
      have hstar_box_sub_W :
          Metric.ball (0 : ℂ) δ_star ×ˢ
              (Metric.ball w₁_star δ_star ×ˢ Metric.ball (0 : E') δ_star) ⊆
            Φ ⁻¹' W_star := by
        rintro ⟨z₁, ⟨w₁, w''⟩⟩ ⟨hz₁, hw₁, hw''⟩
        refine hδ_star_sub ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
        exact ⟨(Metric.mem_ball.mp hz₁).trans_le hδ_star_le_raw,
          (Metric.mem_ball.mp hw₁).trans_le hδ_star_le_raw,
          (Metric.mem_ball.mp hw'').trans_le hδ_star_le_raw⟩
      have hstar_box_sub_base :
          Metric.ball w₁_star δ_star ×ˢ Metric.ball (0 : E') δ_star ⊆
            Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀ := by
        rintro ⟨w₁, w''⟩ ⟨hw₁, hw''⟩
        exact ⟨hη_star_sub (Metric.ball_subset_ball hδ_star_le_eta hw₁),
          Metric.ball_subset_ball hδ_star_le_δ₀ hw''⟩
      have hstar_box_sub_full :
          Metric.ball (0 : ℂ) δ_star ×ˢ
              (Metric.ball w₁_star δ_star ×ˢ Metric.ball (0 : E') δ_star) ⊆
            Metric.ball (0 : ℂ) δ₀ ×ˢ (Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀) := by
        rintro ⟨z₁, ⟨w₁, w''⟩⟩ ⟨hz₁, hw⟩
        exact ⟨Metric.ball_subset_ball hδ_star_le_δ₀ hz₁, hstar_box_sub_base hw⟩
      have hfregΦ_an : AnalyticOnNhd ℂ (regularize f S (U_w ×ˢ Δ') ∘ Φ)
          (Metric.ball (0 : ℂ) δ_star ×ˢ
            (Metric.ball w₁_star δ_star ×ˢ Metric.ball (0 : E') δ_star)) := by
        intro p hp
        have hW_mem : Φ p ∈ W_star := hstar_box_sub_W hp
        have hφ_comp_an : AnalyticAt ℂ (φ_star ∘ Φ) p :=
          (hφ_star_an (Φ p) hW_mem).comp (hΦ_an p (Set.mem_univ p))
        refine hφ_comp_an.congr ?_
        filter_upwards [hΦinvW_open.mem_nhds hW_mem] with y hy
        exact (hfreg_eq_φ hy).symm
      have hPQ_eq_R : ∀ z₁ ∈ Metric.ball (0 : ℂ) δ_star,
          ∀ w₁ ∈ Metric.ball w₁_star δ_star, ∀ w'' ∈ Metric.ball (0 : E') δ_star,
          (z₁ ^ k + ∑ m : Fin k, c m (w₁, w'') * z₁ ^ (m : ℕ)) *
            (u (z₁, (w₁, w'')) * regularize f S (U_w ×ˢ Δ') (Φ (z₁, (w₁, w''))) -
              q (z₁, (w₁, w''))) =
            ∑ j : Fin k, r j (w₁, w'') * z₁ ^ (j : ℕ) := by
        intro z₁ hz₁ w₁ hw₁ w'' hw''
        let B_star :=
          Metric.ball (0 : ℂ) δ_star ×ˢ (Metric.ball w₁_star δ_star ×ˢ Metric.ball (0 : E') δ_star)
        have hB_star_open : IsOpen B_star := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
        have hSig_int : interior (intrinsicSingularLocus f S (U_w ×ˢ Δ')) = ∅ :=
          interior_intrinsicSingularLocus hf hS_closed hS_nd
        have hΦSig_int : interior (Φ ⁻¹' intrinsicSingularLocus f S (U_w ×ˢ Δ')) = ∅ :=
          interior_preimage_affine_eq_empty L ((0 : ℂ), z'₀) hSig_int
        have hdense : B_star ⊆ closure (B_star \ (Φ ⁻¹' intrinsicSingularLocus f S (U_w ×ˢ Δ'))) :=
          subset_closure_sdiff_of_isOpen_of_interior_eq_empty hB_star_open hΦSig_int
        have hmul_Φ : Set.EqOn
            (fun p ↦ (h ∘ Φ) p * (regularize f S (U_w ×ˢ Δ') ∘ Φ) p)
            (g ∘ Φ) (B_star \ (Φ ⁻¹' intrinsicSingularLocus f S (U_w ×ˢ Δ'))) := by
          intro p ⟨hpB, hpSig⟩
          exact hmul (Φ p) ⟨hfull_sub_Ω (hstar_box_sub_full hpB), hpSig⟩
        have hLHS_cont : ContinuousOn
            (fun p ↦ (h ∘ Φ) p * (regularize f S (U_w ×ˢ Δ') ∘ Φ) p) B_star :=
          ((hhΦ_an.mono (hstar_box_sub_full.trans hfull_sub_Ω)).continuousOn).mul
            hfregΦ_an.continuousOn
        have hRHS_cont : ContinuousOn (g ∘ Φ) B_star :=
          (hgΦ_an.mono (hstar_box_sub_full.trans hfull_sub_Ω)).continuousOn
        have hmul_all : (h ∘ Φ) (z₁, (w₁, w'')) *
            (regularize f S (U_w ×ˢ Δ') ∘ Φ) (z₁, (w₁, w'')) = (g ∘ Φ) (z₁, (w₁, w'')) :=
          hmul_Φ.of_subset_closure hLHS_cont hRHS_cont Set.sdiff_subset hdense ⟨hz₁, hw₁, hw''⟩
        have hw_δ'₂ : (w₁, w'') ∈ Metric.ball (w₁_1, (0 : E')) δ'₂ :=
          hbox_sub_δ'₂ (hstar_box_sub_base ⟨hw₁, hw''⟩)
        have hprep_p := hprep z₁ (Metric.ball_subset_ball (hδ_star_le_δ₀.trans hδ₀_eps1.le) hz₁)
          (w₁, w'') (hδ'₂_sub hw_δ'₂)
        have hdiv_p := hdiv z₁ (Metric.ball_subset_ball (hδ_star_le_δ₀.trans hδ₀_eps2) hz₁)
          (w₁, w'') hw_δ'₂
        simp only [sub_zero] at hprep_p hdiv_p
        dsimp only [Function.comp_apply] at hmul_all hprep_p hdiv_p
        rw [hprep_p, hdiv_p] at hmul_all
        linear_combination hmul_all
      have hc_cont_star : ∀ m : Fin k, ContinuousAt (c m) (w₁_star, (0 : E')) := fun m ↦
        (hc_an m _ (hδ'₂_sub (hbox_sub_δ'₂ (hstar_box_sub_base
          ⟨Metric.mem_ball_self hδ_star, Metric.mem_ball_self hδ_star⟩)))).continuousAt
      have hsmall_exists : ∀ m : Fin k, ∃ r_m > 0, ∀ p ∈ Metric.ball (w₁_star, (0 : E')) r_m,
          ‖c m p‖ < (δ_star / 2) ^ (k - (m : ℕ)) / (k : ℝ) := by
        intro m
        have hpos_rhs : 0 < (δ_star / 2) ^ (k - (m : ℕ)) / (k : ℝ) := by positivity
        have hcm0 : c m (w₁_star, (0 : E')) = 0 := hc_zero_axis w₁_star hw₁_star_ball m
        have hev : ∀ᶠ p in 𝓝 (w₁_star, (0 : E')),
            ‖c m p‖ < (δ_star / 2) ^ (k - (m : ℕ)) / (k : ℝ) := by
          have hnorm_cont : ContinuousAt (fun p ↦ ‖c m p‖) (w₁_star, (0 : E')) :=
            (hc_cont_star m).norm
          have h0_lt : ‖c m (w₁_star, (0 : E'))‖ < (δ_star / 2) ^ (k - (m : ℕ)) / (k : ℝ) := by
            simpa only [hcm0, norm_zero] using hpos_rhs
          exact hnorm_cont.eventually_lt continuousAt_const h0_lt
        exact Metric.mem_nhds_iff.mp hev
      choose rad_c hrad_c_pos hrad_c_lt using hsmall_exists
      let rad_min : ℝ := Finset.univ.inf' Finset.univ_nonempty rad_c
      have hrad_min_pos : 0 < rad_min :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hrad_c_pos m
      let δ_ss : ℝ := min δ_star rad_min
      have hδ_ss : 0 < δ_ss := lt_min hδ_star hrad_min_pos
      have hr_zero_ss : ∀ j : Fin k, ∀ p ∈ Metric.ball w₁_star δ_ss ×ˢ Metric.ball (0 : E') δ_ss,
          r j p = 0 := by
        intro j ⟨w₁, w''⟩ ⟨hw₁, hw''⟩
        have hw₁_s : w₁ ∈ Metric.ball w₁_star δ_star :=
          Metric.ball_subset_ball (min_le_left _ _) hw₁
        have hw''_s : w'' ∈ Metric.ball (0 : E') δ_star :=
          Metric.ball_subset_ball (min_le_left _ _) hw''
        let Q : Polynomial ℂ := TauCeti.Polynomial.monicOfCoeff (fun m ↦ c m (w₁, w''))
        let R_poly : Polynomial ℂ :=
          ∑ i : Fin k, Polynomial.C (r i (w₁, w'')) * Polynomial.X ^ (i : ℕ)
        have hQ_roots_ball : ∀ α ∈ Q.roots, α ∈ Metric.ball (0 : ℂ) δ_star := by
          intro α hα
          have hQ_ne : Q ≠ 0 := (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero
          have hα_eval : Q.eval α = 0 := (Polynomial.mem_roots hQ_ne).mp hα
          rw [TauCeti.Polynomial.eval_monicOfCoeff] at hα_eval
          rw [Metric.mem_ball, dist_zero_right]
          by_contra! hα_ge
          have hα_ge2 : δ_star / 2 ≤ ‖α‖ := by linarith
          have hα_pos : 0 < ‖α‖ := lt_of_lt_of_le (half_pos hδ_star) hα_ge2
          have hnorm_sum : ‖α‖ ^ k = ‖∑ m : Fin k, c m (w₁, w'') * α ^ (m : ℕ)‖ := by
            have hneg : α ^ k = - ∑ m : Fin k, c m (w₁, w'') * α ^ (m : ℕ) :=
              eq_neg_of_add_eq_zero_left hα_eval
            rw [← norm_pow α k, hneg, norm_neg]
          have hsum_lt : ‖∑ m : Fin k, c m (w₁, w'') * α ^ (m : ℕ)‖ < ‖α‖ ^ k := by
            calc
              ‖∑ m : Fin k, c m (w₁, w'') * α ^ (m : ℕ)‖
                ≤ ∑ m : Fin k, ‖c m (w₁, w'') * α ^ (m : ℕ)‖ := norm_sum_le _ _
              _ = ∑ m : Fin k, ‖c m (w₁, w'')‖ * ‖α‖ ^ (m : ℕ) := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [norm_mul, norm_pow]
              _ < ∑ m : Fin k, ((δ_star / 2) ^ (k - (m : ℕ)) / (k : ℝ)) * ‖α‖ ^ (m : ℕ) := by
                refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ ?_
                have hm_mem : (w₁, w'') ∈ Metric.ball (w₁_star, (0 : E')) (rad_c m) := by
                  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
                  have hle : δ_ss ≤ rad_c m :=
                    (min_le_right _ _).trans (Finset.inf'_le rad_c (Finset.mem_univ m))
                  exact ⟨(Metric.mem_ball.mp hw₁).trans_le hle,
                    (Metric.mem_ball.mp hw'').trans_le hle⟩
                exact mul_lt_mul_of_pos_right (hrad_c_lt m (w₁, w'') hm_mem) (pow_pos hα_pos _)
              _ ≤ ∑ m : Fin k, (‖α‖ ^ (k - (m : ℕ)) / (k : ℝ)) * ‖α‖ ^ (m : ℕ) := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα_pos.le _)
                refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
                exact pow_le_pow_left₀ (half_pos hδ_star).le hα_ge2 _
              _ = ‖α‖ ^ k := by
                have hk_real_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
                have hterm : ∀ m : Fin k,
                    (‖α‖ ^ (k - (m : ℕ)) / (k : ℝ)) * ‖α‖ ^ (m : ℕ) = ‖α‖ ^ k / (k : ℝ) := by
                  intro m
                  have hm_le : (m : ℕ) ≤ k := m.2.le
                  rw [div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel hm_le]
                simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                exact mul_div_cancel₀ (‖α‖ ^ k) hk_real_ne
          linarith
        have hR_poly_zero : R_poly = 0 := by
          by_contra hR_ne
          have hQ_ne : Q ≠ 0 := (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero
          have hcount_le : ∀ α : ℂ, Q.roots.count α ≤ R_poly.roots.count α := by
            intro α
            by_cases hα : α ∈ Q.roots
            · have hα_ball : α ∈ Metric.ball (0 : ℂ) δ_star := hQ_roots_ball α hα
              rw [Polynomial.count_roots, Polynomial.count_roots]
              let ψ : ℂ → ℂ := fun z₁ ↦
                u (z₁, (w₁, w'')) * regularize f S (U_w ×ˢ Δ') (Φ (z₁, (w₁, w''))) -
                  q (z₁, (w₁, w''))
              have hψ_an : AnalyticAt ℂ ψ α := by
                have hpt_star : (α, (w₁, w'')) ∈ Metric.ball (0 : ℂ) δ_star ×ˢ
                    (Metric.ball w₁_star δ_star ×ˢ Metric.ball (0 : E') δ_star) :=
                  ⟨hα_ball, hw₁_s, hw''_s⟩
                have hpt_full := hstar_box_sub_full hpt_star
                have hu_at : AnalyticAt ℂ (fun z₁ ↦ u (z₁, (w₁, w''))) α :=
                  (hu_an _ ⟨Metric.ball_subset_ball hδ₀_eps1.le hpt_full.1,
                    hbox_sub_δ'₁ hpt_full.2⟩).comp_of_eq
                      (AnalyticAt.prod (𝕜 := ℂ) analyticAt_id analyticAt_const) rfl
                have hfreg_at : AnalyticAt ℂ
                    (fun z₁ ↦ regularize f S (U_w ×ˢ Δ') (Φ (z₁, (w₁, w'')))) α :=
                  (hfregΦ_an _ hpt_star).comp_of_eq
                    (AnalyticAt.prod (𝕜 := ℂ) analyticAt_id analyticAt_const) rfl
                have hq_at : AnalyticAt ℂ (fun z₁ ↦ q (z₁, (w₁, w''))) α :=
                  (hq_an _ ⟨Metric.ball_subset_ball hδ₀_eps2 hpt_full.1,
                    hbox_sub_δ'₂ hpt_full.2⟩).comp_of_eq
                      (AnalyticAt.prod (𝕜 := ℂ) analyticAt_id analyticAt_const) rfl
                exact (hu_at.mul hfreg_at).sub hq_at
              have hQ_an : AnalyticAt ℂ (fun z₁ ↦ Q.eval z₁) α :=
                (AnalyticOnNhd.eval_polynomial Q) α trivial
              have hR_an : AnalyticAt ℂ (fun z₁ ↦ R_poly.eval z₁) α :=
                (AnalyticOnNhd.eval_polynomial R_poly) α trivial
              have hev : (fun z₁ ↦ Q.eval z₁ * ψ z₁) =ᶠ[𝓝 α] fun z₁ ↦ R_poly.eval z₁ := by
                refine eventuallyEq_of_mem (isOpen_ball.mem_nhds hα_ball) fun z₁ hz₁ ↦ ?_
                have hrel := hPQ_eq_R z₁ hz₁ w₁ hw₁_s w'' hw''_s
                have hQ_val : Q.eval z₁ = z₁ ^ k + ∑ m : Fin k, c m (w₁, w'') * z₁ ^ (m : ℕ) :=
                  TauCeti.Polynomial.eval_monicOfCoeff _ z₁
                have hR_val : R_poly.eval z₁ = ∑ i : Fin k, r i (w₁, w'') * z₁ ^ (i : ℕ) := by
                  dsimp only [R_poly]
                  rw [← Polynomial.coe_evalRingHom, map_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                    Polynomial.eval_pow, Polynomial.eval_X]
                dsimp only [ψ]
                rw [hQ_val, hR_val]
                exact hrel
              have hord_le : analyticOrderAt (fun z₁ ↦ Q.eval z₁) α ≤
                  analyticOrderAt (fun z₁ ↦ R_poly.eval z₁) α := by
                rw [← analyticOrderAt_congr hev, analyticOrderAt_fun_mul hQ_an hψ_an]
                exact le_self_add
              rw [Polynomial.analyticOrderAt_eval hQ_ne α, Polynomial.analyticOrderAt_eval hR_ne α,
                Nat.cast_le] at hord_le
              exact hord_le
            · simp only [Polynomial.count_roots, Polynomial.rootMultiplicity_eq_zero
                (fun h0 ↦ hα ((Polynomial.mem_roots hQ_ne).mpr h0)), Nat.zero_le]
          have hcard_le : Q.roots.card ≤ R_poly.roots.card :=
            Multiset.card_le_card (Multiset.le_iff_count.mpr hcount_le)
          have hQ_card : Q.roots.card = k := by
            rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
            exact TauCeti.Polynomial.natDegree_monicOfCoeff _
          have hR_deg : R_poly.natDegree < k := by
            refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_lt]
            refine ⟨hk_pos, fun i _ ↦ ?_⟩
            refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) i.2
          have hR_card : R_poly.roots.card ≤ R_poly.natDegree := Polynomial.card_roots' R_poly
          omega
        have hcoeff_j : R_poly.coeff (j : ℕ) = 0 := by rw [hR_poly_zero, Polynomial.coeff_zero]
        have hcoeff_eq : R_poly.coeff (j : ℕ) = r j (w₁, w'') := by
          dsimp only [R_poly]
          rw [← Polynomial.lcoeff_apply, map_sum]
          rw [Finset.sum_eq_single j]
          · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
          · intro i _ hij
            simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            rw [ite_eq_right_iff]
            intro hval
            exact absurd (Fin.ext hval.symm) hij
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
        exact hcoeff_eq ▸ hcoeff_j
      intro j
      have hr_box_an : AnalyticOnNhd ℂ (r j) (Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀) :=
        fun p hp ↦ hr_an j p (hbox_sub_δ'₂ hp)
      have hr_box_conn : IsPreconnected (Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀) :=
        ((convex_ball w₁_1 δ₀).prod (convex_ball (0 : E') δ₀)).isPreconnected
      have hss_mem : (w₁_star, (0 : E')) ∈ Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀ :=
        hstar_box_sub_base ⟨Metric.mem_ball_self hδ_star, Metric.mem_ball_self hδ_star⟩
      have hr_ev : ∀ᶠ p in 𝓝 (w₁_star, (0 : E')), r j p = 0 := by
        refine eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self hδ_ss, Metric.mem_ball_self hδ_ss⟩) (fun p hp ↦ hr_zero_ss j p hp)
      exact hr_box_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hr_box_conn hss_mem hr_ev
    let B_box : Set (ℂ × (ℂ × E')) :=
      Metric.ball (0 : ℂ) δ₀ ×ˢ (Metric.ball w₁_1 δ₀ ×ˢ Metric.ball (0 : E') δ₀)
    have hB_box_open : IsOpen B_box := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
    have hB_box_conn : IsPreconnected B_box :=
      ((convex_ball (0 : ℂ) δ₀).prod
        ((convex_ball w₁_1 δ₀).prod (convex_ball (0 : E') δ₀))).isPreconnected
    let W : Set (ℂ × (ℂ × E)) := Φ_inv ⁻¹' B_box
    have hW_open : IsOpen W := hB_box_open.preimage hΦ_inv_cont
    have hW_sub : W ⊆ U_w ×ˢ Δ' := by
      intro p hp
      have hΩ_mem : Φ (Φ_inv p) ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ := hfull_sub_Ω hp
      rw [hinv_Φ] at hΩ_mem
      exact ⟨hball_Uw hΩ_mem.1, hball_Δ' hΩ_mem.2⟩
    have hmem_W : (w₁_1, z'₀) ∈ W := by
      change Φ_inv (w₁_1, z'₀) ∈ B_box
      have hinv_pt : Φ_inv (w₁_1, z'₀) = ((0 : ℂ), (w₁_1, (0 : E'))) := by
        rw [← hΦ_inv ((0 : ℂ), (w₁_1, (0 : E')))]
        congr 1
        rw [hΦ_apply, zero_smul, add_zero, Submodule.coe_zero, add_zero]
      rw [hinv_pt]
      exact ⟨Metric.mem_ball_self hδ₀, Metric.mem_ball_self hδ₀, Metric.mem_ball_self hδ₀⟩
    let φ : ℂ × (ℂ × E) → ℂ := fun p ↦ q (Φ_inv p) / u (Φ_inv p)
    have hφ_an : AnalyticOnNhd ℂ φ W := by
      intro p hp
      have hp_q : AnalyticAt ℂ (fun x ↦ q (Φ_inv x)) p :=
        (hq_an (Φ_inv p) ⟨Metric.ball_subset_ball hδ₀_eps2 hp.1,
          hbox_sub_δ'₂ hp.2⟩).comp (hΦ_inv_an p (Set.mem_univ p))
      have hp_u : AnalyticAt ℂ (fun x ↦ u (Φ_inv x)) p :=
        (hu_an (Φ_inv p) ⟨Metric.ball_subset_ball hδ₀_eps1.le hp.1,
          hbox_sub_δ'₁ hp.2⟩).comp (hΦ_inv_an p (Set.mem_univ p))
      have hu_nz : u (Φ_inv p) ≠ 0 :=
        hu_ne (Φ_inv p) ⟨Metric.ball_subset_ball hδ₀_eps1.le hp.1, hbox_sub_δ'₁ hp.2⟩
      exact hp_q.div hp_u hu_nz
    let P_fun : ℂ × (ℂ × E') → ℂ := fun p ↦
      p.1 ^ k + ∑ m : Fin k, c m p.2 * p.1 ^ (m : ℕ)
    have hP_an : AnalyticOnNhd ℂ P_fun B_box := by
      intro p hp
      have hpow : AnalyticAt ℂ (fun x : ℂ × (ℂ × E') ↦ x.1 ^ k) p := analyticAt_fst.pow k
      have hsum : AnalyticAt ℂ
          (fun x : ℂ × (ℂ × E') ↦ ∑ m : Fin k, c m x.2 * x.1 ^ (m : ℕ)) p :=
        Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
          ((hc_an m p.2 (hbox_sub_δ'₁ hp.2)).comp analyticAt_snd).mul
            (analyticAt_fst.pow (m : ℕ))
      exact hpow.add hsum
    have hP_nz : ∃ p ∈ B_box, P_fun p ≠ 0 := by
      have hhalf_mem : ((δ₀ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hδ₀).le]
        exact half_lt_self hδ₀
      refine ⟨(((δ₀ / 2 : ℝ) : ℂ), (w₁_1, (0 : E'))),
        ⟨hhalf_mem, Metric.mem_ball_self hδ₀, Metric.mem_ball_self hδ₀⟩, ?_⟩
      have hval : P_fun (((δ₀ / 2 : ℝ) : ℂ), (w₁_1, (0 : E'))) = ((δ₀ / 2 : ℝ) : ℂ) ^ k := by
        simp only [P_fun, hc_zero_axis w₁_1 (Metric.mem_ball_self hδ₀), zero_mul,
          Finset.sum_const_zero, add_zero]
      rw [hval]
      exact pow_ne_zero k (Complex.ofReal_ne_zero.mpr (half_pos hδ₀).ne')
    have hZP_box_int : interior {p ∈ B_box | P_fun p = 0} = ∅ :=
      zeroSet_interior_eq_empty hP_an hB_box_conn hP_nz
    let Z_P : Set (ℂ × (ℂ × E)) := Φ_inv ⁻¹' {p ∈ B_box | P_fun p = 0}
    have hZP_int : interior Z_P = ∅ := by
      have hΦ_inv_eq : Φ_inv = fun q ↦ L.symm q + (- L.symm ((0 : ℂ), z'₀)) := by
        funext q
        dsimp only [Φ_inv]
        rw [sub_eq_add_neg, map_add, map_neg]
      rw [show Z_P = (fun q ↦ L.symm q + (- L.symm ((0 : ℂ), z'₀))) ⁻¹' {p ∈ B_box | P_fun p = 0}
        by rw [← hΦ_inv_eq]]
      exact interior_preimage_affine_eq_empty L.symm (- L.symm ((0 : ℂ), z'₀)) hZP_box_int
    have hWsdiff_open : IsOpen (W \ S) := by
      have h_eq : W \ S = W ∩ ((U_w ×ˢ Δ') \ S) := by
        ext p
        simp only [Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨hpW, hpS⟩ ↦ ⟨hpW, hW_sub hpW, hpS⟩, fun ⟨hpW, _, hpS⟩ ↦ ⟨hpW, hpS⟩⟩
      rw [h_eq]
      exact hW_open.inter hS_closed
    have hdense : W \ S ⊆ closure ((W \ S) \ Z_P) :=
      subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWsdiff_open hZP_int
    have hφ_eq_dense : Set.EqOn φ f ((W \ S) \ Z_P) := by
      intro p ⟨⟨hpW, hpS⟩, hpZP⟩
      have hp_box : Φ_inv p ∈ B_box := hpW
      have hp_P_ne : P_fun (Φ_inv p) ≠ 0 := fun h0 ↦ hpZP ⟨hp_box, h0⟩
      have hp_Ω : p ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ := by
        have hmem := hfull_sub_Ω hp_box
        change Φ (Φ_inv p) ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ at hmem
        rwa [hinv_Φ] at hmem
      have hp_not_Sig : p ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ') :=
        fun hSigp ↦ hpS (intrinsicSingularLocus_subset hf hS_closed hSigp)
      have hmul_p := hmul p ⟨hp_Ω, hp_not_Sig⟩
      have hfreg_p : regularize f S (U_w ×ˢ Δ') p = f p :=
        regularize_eqOn_sdiff hf hS_closed hS_nd ⟨hW_sub hpW, hpS⟩
      have hΦ_inv_p : Φ (Φ_inv p) = p := hinv_Φ p
      have hprep_p := hprep (Φ_inv p).1 (Metric.ball_subset_ball hδ₀_eps1.le hp_box.1)
        (Φ_inv p).2 (hbox_sub_δ'₁ hp_box.2)
      have hdiv_p := hdiv (Φ_inv p).1 (Metric.ball_subset_ball hδ₀_eps2 hp_box.1)
        (Φ_inv p).2 (hbox_sub_δ'₂ hp_box.2)
      simp only [Function.comp_apply, Prod.mk.eta, hΦ_inv_p, sub_zero] at hprep_p hdiv_p
      have hr_zero_p : ∑ j : Fin k, r j (Φ_inv p).2 * (Φ_inv p).1 ^ (j : ℕ) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hr_zero_on_box j (Φ_inv p).2 hp_box.2, zero_mul]
      rw [hr_zero_p, add_zero] at hdiv_p
      have hu_nz : u (Φ_inv p) ≠ 0 :=
        hu_ne (Φ_inv p) ⟨Metric.ball_subset_ball hδ₀_eps1.le hp_box.1, hbox_sub_δ'₁ hp_box.2⟩
      have hP_eq : ((Φ_inv p).1 ^ k + ∑ m : Fin k, c m (Φ_inv p).2 * (Φ_inv p).1 ^ (m : ℕ)) =
          P_fun (Φ_inv p) := rfl
      rw [hP_eq] at hprep_p hdiv_p
      rw [hfreg_p, hprep_p, hdiv_p] at hmul_p
      have h_eq_f : f p = q (Φ_inv p) / u (Φ_inv p) := by
        refine (eq_div_iff hu_nz).mpr ?_
        apply mul_left_cancel₀ hp_P_ne
        calc
          P_fun (Φ_inv p) * (f p * u (Φ_inv p))
            = P_fun (Φ_inv p) * u (Φ_inv p) * f p := by ring
          _ = P_fun (Φ_inv p) * q (Φ_inv p) := hmul_p
      exact h_eq_f.symm
    have hφ_cont : ContinuousOn φ (W \ S) := hφ_an.continuousOn.mono Set.sdiff_subset
    have hf_cont : ContinuousOn f (W \ S) :=
      hf.analyticOnNhd.continuousOn.mono fun p ⟨hpW, hpS⟩ ↦ ⟨hW_sub hpW, hpS⟩
    have hφ_eq : Set.EqOn φ f (W \ S) :=
      hφ_eq_dense.of_subset_closure hφ_cont hf_cont Set.sdiff_subset hdense
    exact mem_regLocus_iff.mpr ⟨⟨hball_Uw hw₁_1_mem, hball_Δ' (Metric.mem_ball_self hδ₁)⟩,
      W, hW_sub, hW_open, hmem_W, φ, hφ_an, hφ_eq⟩

end Helpers

/-! ### Propagation of Slice Non-Verticality -/

/-- **Propagation of slice non-verticality (`lem:levi-mero-propagation`)**: let `U_w ⊆ ℂ` be
connected and open, `Δ' ⊆ ℂ × E` open containing `z'₀`, and `S ⊆ U_w ×ˢ Δ'` relatively closed and
nowhere dense. If `f` is meromorphic on `U_w ×ˢ Δ'` off `S` and
`U_hol := {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ')}` is nonempty, then
`U_hol` is open, `U_w \ U_hol` is closed and discrete in `U_w` (every point of `U_w` admits an open
neighborhood inside `U_w` meeting `U_w \ U_hol` in at most itself), and `U_w \ U_hol` is
countable. -/
theorem exists_countable_singular_slice_of_isMeromorphicExtOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U_w : Set ℂ} {Δ' : Set (ℂ × E)} {z'₀ : ℂ × E} {S : Set (ℂ × (ℂ × E))}
    {f : ℂ × (ℂ × E) → ℂ}
    (hUwo : IsOpen U_w) (hUwc : IsPreconnected U_w) (_hΔ'o : IsOpen Δ') (hz'₀ : z'₀ ∈ Δ')
    (_hS_sub : S ⊆ U_w ×ˢ Δ') (hS_closed : IsOpen ((U_w ×ˢ Δ') \ S)) (hS_nd : interior S = ∅)
    (hf : Complex.IsMeromorphicExtOn f S (U_w ×ˢ Δ'))
    (hU_hol_ne :
      {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ')}.Nonempty) :
    IsOpen {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ')} ∧
      (∀ ζ ∈ U_w, ∃ V ⊆ U_w, IsOpen V ∧ ζ ∈ V ∧
        V ∩ (U_w \ {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ')}) ⊆ {ζ}) ∧
      (U_w \ {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f S (U_w ×ˢ Δ')}).Countable := by
  let Sig := intrinsicSingularLocus f S (U_w ×ˢ Δ')
  let U_hol : Set ℂ := {w₁ ∈ U_w | (w₁, z'₀) ∉ Sig}
  have hU_hol_eq : U_hol = U_w ∩ (fun w₁ : ℂ ↦ (w₁, z'₀)) ⁻¹' regLocus f S (U_w ×ˢ Δ') := by
    ext w₁
    simp only [U_hol, Sig, mem_intrinsicSingularLocus_iff, Set.mem_sep_iff, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_prod, not_and, not_not]
    exact ⟨fun ⟨hw₁, h⟩ ↦ ⟨hw₁, h ⟨hw₁, hz'₀⟩⟩, fun ⟨hw₁, hreg⟩ ↦ ⟨hw₁, fun _ ↦ hreg⟩⟩
  have hU_hol_open : IsOpen U_hol := by
    rw [hU_hol_eq]
    exact hUwo.inter
      ((isOpen_regLocus f S (U_w ×ˢ Δ')).preimage (continuous_id.prodMk continuous_const))
  let 𝒰 : Set ℂ :=
    {ζ ∈ U_w | ∃ W ⊆ U_w, IsOpen W ∧ ζ ∈ W ∧
      ∀ w ∈ W, ∃ V, IsOpen V ∧ w ∈ V ∧ V ∩ (W \ U_hol) ⊆ {w}}
  have h𝒰_sub : 𝒰 ⊆ U_w := fun _ h ↦ h.1
  have h𝒰_open : IsOpen 𝒰 := by
    rw [isOpen_iff_forall_mem_open]
    intro ζ ⟨_, W, hW_sub, hWo, hζW, hW_disc⟩
    exact ⟨W, fun w hw ↦ ⟨hW_sub hw, W, hW_sub, hWo, hw, hW_disc⟩, hWo, hζW⟩
  have h𝒰_ne : 𝒰.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hU_hol_ne
    refine ⟨w₀, hw₀.1, U_hol, fun _ h ↦ h.1, hU_hol_open, hw₀, fun w _ ↦ ?_⟩
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ w, by simp only [Set.sdiff_self, Set.inter_empty,
      Set.empty_subset]⟩
  have h𝒰_closed : U_w ∩ closure 𝒰 ⊆ 𝒰 := by
    rintro ζ₁ ⟨hζ₁_Uw, hζ₁_cl⟩
    obtain ⟨_, r₀, hr₀, hball_r₀, g, h, hg, hh, hq_ne, hmul_raw⟩ :=
      hf.2 (ζ₁, z'₀) ⟨hζ₁_Uw, hz'₀⟩
    let δ₁ : ℝ := r₀
    have hδ₁ : 0 < δ₁ := hr₀
    have hball_prod : Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ = Metric.ball (ζ₁, z'₀) r₀ :=
      _root_.ball_prod_same ζ₁ z'₀ δ₁
    have hball_Uw : Metric.ball ζ₁ δ₁ ⊆ U_w := fun w₁ hw₁ ↦ by
      have hmem : (w₁, z'₀) ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ :=
        ⟨hw₁, Metric.mem_ball_self hδ₁⟩
      rw [hball_prod] at hmem
      exact (hball_r₀ hmem).1
    have hball_Δ' : Metric.ball z'₀ δ₁ ⊆ Δ' := fun z' hz' ↦ by
      have hmem : (ζ₁, z') ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ :=
        ⟨Metric.mem_ball_self hδ₁, hz'⟩
      rw [hball_prod] at hmem
      exact (hball_r₀ hmem).2
    have hg_prod : AnalyticOnNhd ℂ g (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁) := by
      rwa [hball_prod]
    have hh_prod : AnalyticOnNhd ℂ h (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁) := by
      rwa [hball_prod]
    obtain ⟨hSig_raw, hmul_raw_reg⟩ := intrinsicSingularLocus_inter_ball_subset_zeroSet hS_nd
      hball_r₀ hg hh hq_ne hmul_raw
    have hSig : Sig ∩ (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁) ⊆
        {z ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁ | h z = 0} := by
      rwa [hball_prod]
    have hmul : ∀ z ∈ (Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁) \ Sig,
        h z * regularize f S (U_w ×ˢ Δ') z = g z := by
      rwa [hball_prod]
    have hq_ne_prod : ∃ q ∈ Metric.ball ζ₁ δ₁ ×ˢ Metric.ball z'₀ δ₁, h q ≠ 0 := by
      rwa [hball_prod]
    have hM_ne : ∃ m : ℕ, ∃ ξ : ℂ × E, ∃ w₁ ∈ Metric.ball ζ₁ δ₁,
        iteratedDeriv m (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ)) 0 ≠ 0 := by
      obtain ⟨ξ, m, w₁, hw₁, hne⟩ := exists_directionalIteratedDeriv_ne_zero hδ₁ hh_prod hq_ne_prod
      exact ⟨m, ξ, w₁, hw₁, hne⟩
    classical
    let k : ℕ := Nat.find hM_ne
    have hk_spec : ∃ ξ : ℂ × E, ∃ w₁ ∈ Metric.ball ζ₁ δ₁,
        iteratedDeriv k (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ)) 0 ≠ 0 := Nat.find_spec hM_ne
    have hk_min : ∀ j < k, ∀ ξ : ℂ × E, ∀ w₁ ∈ Metric.ball ζ₁ δ₁,
        iteratedDeriv j (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ)) 0 = 0 := by
      intro j hj ξ w₁ hw₁
      by_contra hne
      exact Nat.find_min hM_ne hj ⟨ξ, w₁, hw₁, hne⟩
    obtain ⟨ξ₁, w₁_ex, hw₁_ex, hne_ex⟩ := hk_spec
    let ξ₀ : ℂ × E := if k = 0 then ((1 : ℂ), (0 : E)) else ξ₁
    have hξ₀ : ξ₀ ≠ 0 := by
      dsimp only [ξ₀]
      split_ifs with hk0
      · intro h0
        exact one_ne_zero (congrArg Prod.fst h0)
      · intro hξ₁_0
        subst hξ₁_0
        have hconst_zero : iteratedDeriv k (fun _ : ℂ ↦ h (w₁_ex, z'₀)) 0 = 0 := by
          rw [iteratedDeriv_const, ite_eq_right_iff]
          intro hk0'
          exact absurd hk0' hk0
        have hfun_eq : (fun t : ℂ ↦ h (w₁_ex, z'₀ + t • (0 : ℂ × E))) =
            fun _ : ℂ ↦ h (w₁_ex, z'₀) := by
          ext t; simp only [smul_zero, add_zero]
        rw [hfun_eq] at hne_ex
        exact hne_ex hconst_zero
    have hck_nz : ∃ w₁ ∈ Metric.ball ζ₁ δ₁,
        iteratedDeriv k (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ₀)) 0 ≠ 0 := by
      dsimp only [ξ₀]
      split_ifs with hk0
      · refine ⟨w₁_ex, hw₁_ex, ?_⟩
        simpa only [hk0, iteratedDeriv_zero, zero_smul, add_zero] using hne_ex
      · exact ⟨w₁_ex, hw₁_ex, hne_ex⟩
    let c₀ : ℂ → ℂ := fun w₁ ↦ iteratedDeriv k (fun t : ℂ ↦ h (w₁, z'₀ + t • ξ₀)) 0
    have hc₀_an : AnalyticOnNhd ℂ c₀ (Metric.ball ζ₁ δ₁) :=
      analyticOnNhd_directionalIteratedDeriv hδ₁ hh_prod k
    let D₀ : Set ℂ := {w₁ ∈ Metric.ball ζ₁ δ₁ | c₀ w₁ = 0}
    have hD₀_count : D₀.Countable :=
      zeroSet_countable hc₀_an (convex_ball ζ₁ δ₁).isPreconnected hck_nz
    have hD₀_disc : ∀ w ∈ Metric.ball ζ₁ δ₁,
        ∃ V, IsOpen V ∧ w ∈ V ∧ V ∩ D₀ ⊆ {w} :=
      zeroSet_locally_discrete_on_ball hc₀_an hck_nz
    have hUhol_clopen : ∀ w₁ ∈ (Metric.ball ζ₁ δ₁ \ D₀) ∩ closure U_hol, w₁ ∈ U_hol := by
      rintro w₁ ⟨⟨hw₁_ball, hw₁_D₀⟩, hw₁_cl⟩
      have hc₀_ne : c₀ w₁ ≠ 0 := fun h0 ↦ hw₁_D₀ ⟨hw₁_ball, h0⟩
      have hreg := mem_regLocus_of_mem_closure_Uhol hξ₀ hδ₁ hball_Uw hball_Δ' hS_closed hS_nd hf
        hg_prod hh_prod hSig hmul (fun j hj w₁' hw₁' ↦ hk_min j hj ξ₀ w₁' hw₁') hw₁_ball
        hc₀_ne hw₁_cl
      exact ⟨hball_Uw hw₁_ball, fun hSig_pt ↦ (mem_intrinsicSingularLocus_iff.mp hSig_pt).2 hreg⟩
    have h𝒰_meet : (Metric.ball ζ₁ δ₁ ∩ 𝒰).Nonempty :=
      _root_.mem_closure_iff_nhds.mp hζ₁_cl (Metric.ball ζ₁ δ₁)
        (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))
    obtain ⟨ζ', hζ'_ball, _, W', hW'_sub, hW'_open, hζ'W', hW'_disc⟩ := h𝒰_meet
    have hW'_diff_count : (W' \ U_hol).Countable := by
      refine countable_of_locally_discrete fun a ha ↦ ?_
      obtain ⟨V, hVo, haV, hVA⟩ := hW'_disc a ha.1
      exact ⟨V, hVo, haV, fun x hx ↦ hVA hx⟩
    let V₁ : Set ℂ := Metric.ball ζ₁ δ₁ ∩ W'
    have hV₁_open : IsOpen V₁ := isOpen_ball.inter hW'_open
    have hV₁_ne : V₁.Nonempty := ⟨ζ', hζ'_ball, hζ'W'⟩
    have hV₁_uncount : ¬ V₁.Countable := not_countable_of_isOpen_nonempty hV₁_open hV₁_ne
    have hV₁_diff_ne : (V₁ \ (D₀ ∪ (W' \ U_hol))).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
      exact hV₁_uncount ((hD₀_count.union hW'_diff_count).mono h_empty)
    obtain ⟨w_good, ⟨hw_ball, hw_W'⟩, hw_not⟩ := hV₁_diff_ne
    have hw_not_D₀ : w_good ∉ D₀ := fun h0 ↦ hw_not (Or.inl h0)
    have hw_in_Uhol : w_good ∈ U_hol := by
      by_contra hw_not_Uhol
      exact hw_not (Or.inr ⟨hw_W', hw_not_Uhol⟩)
    have hconn_diff : IsPreconnected (Metric.ball ζ₁ δ₁ \ D₀) :=
      (Complex.isPathConnected_convex_diff_countable isOpen_ball (convex_ball ζ₁ δ₁)
        (Metric.nonempty_ball.mpr hδ₁) hD₀_count).isConnected.isPreconnected
    have hsub_Uhol : Metric.ball ζ₁ δ₁ \ D₀ ⊆ U_hol := by
      have hcov : Metric.ball ζ₁ δ₁ \ D₀ ⊆ U_hol ∪ (closure U_hol)ᶜ := by
        intro w hw
        by_cases hcl : w ∈ closure U_hol
        · exact Or.inl (hUhol_clopen w ⟨hw, hcl⟩)
        · exact Or.inr hcl
      have hdisj : Disjoint U_hol (closure U_hol)ᶜ :=
        _root_.disjoint_compl_right.mono_left subset_closure
      rcases hconn_diff.subset_or_subset hU_hol_open isClosed_closure.isOpen_compl hdisj hcov with
        hL | hR
      · exact hL
      · exact absurd (subset_closure hw_in_Uhol) (hR ⟨hw_ball, hw_not_D₀⟩)
    refine ⟨hζ₁_Uw, Metric.ball ζ₁ δ₁, hball_Uw, isOpen_ball,
      Metric.mem_ball_self hδ₁, fun w hw ↦ ?_⟩
    obtain ⟨V, hVo, hwV, hVD₀⟩ := hD₀_disc w hw
    refine ⟨V, hVo, hwV, fun x ⟨hxV, hx_ball, hx_not_Uhol⟩ ↦ ?_⟩
    have hx_D₀ : x ∈ D₀ := by
      by_contra hx_not_D₀
      exact hx_not_Uhol (hsub_Uhol ⟨hx_ball, hx_not_D₀⟩)
    exact hVD₀ ⟨hxV, hx_D₀⟩
  have h𝒰_compl_open : IsOpen (U_w \ 𝒰) := by
    have h_eq : U_w \ 𝒰 = U_w ∩ (closure 𝒰)ᶜ := by
      ext ζ
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hcl ↦ h2 (h𝒰_closed ⟨h1, hcl⟩)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h𝒰 ↦ h2 (subset_closure h𝒰)⟩⟩
    rw [h_eq]
    exact hUwo.inter isClosed_closure.isOpen_compl
  have hUw_sub_𝒰 : U_w ⊆ 𝒰 := by
    have hcov : U_w ⊆ 𝒰 ∪ (U_w \ 𝒰) := fun ζ hζ ↦ by
      by_cases h : ζ ∈ 𝒰
      · exact Or.inl h
      · exact Or.inr ⟨hζ, h⟩
    have hdisj : Disjoint 𝒰 (U_w \ 𝒰) := disjoint_sdiff_self_right
    rcases hUwc.subset_or_subset h𝒰_open h𝒰_compl_open hdisj hcov with hL | hR
    · exact hL
    · obtain ⟨ζ₀, hζ₀⟩ := h𝒰_ne
      exact absurd hζ₀ (hR (h𝒰_sub hζ₀)).2
  have hdisc_Uw : ∀ ζ ∈ U_w, ∃ V ⊆ U_w, IsOpen V ∧ ζ ∈ V ∧ V ∩ (U_w \ U_hol) ⊆ {ζ} := by
    intro ζ hζ
    obtain ⟨_, W, hW_sub, hWo, hζW, hW_disc⟩ := hUw_sub_𝒰 hζ
    obtain ⟨V, hVo, hζV, hVW⟩ := hW_disc ζ hζW
    refine ⟨V ∩ W, Set.inter_subset_right.trans hW_sub, hVo.inter hWo, ⟨hζV, hζW⟩, ?_⟩
    rintro x ⟨⟨hxV, hxW⟩, _, hx_not_Uhol⟩
    exact hVW ⟨hxV, hxW, hx_not_Uhol⟩
  have hcount : (U_w \ U_hol).Countable := by
    refine countable_of_locally_discrete fun a ha ↦ ?_
    obtain ⟨V, _, hVo, haV, hVA⟩ := hdisc_Uw a ha.1
    exact ⟨V, hVo, haV, hVA⟩
  exact ⟨hU_hol_open, hdisc_Uw, hcount⟩

end PaperLib.SeveralComplexVariables

