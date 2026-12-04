module

public import PaperLib.Geometry.ComplexAnalytic.LocalParametrization

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Submanifold.Dimension
import TauCeti.Analysis.Analytic.Submanifold.Transport
import TauCeti.Analysis.Polynomial.SimpleRoots.Basic

/-!
# One-Dimensional Complex-Analytic Parametrization and Local Defining Equations

Establishes local Weierstrass localization, Puiseux branch lifting and uniformization for
holomorphic monic polynomials over a one-dimensional base, local holomorphic curve
parametrization through arbitrary points of pure one-dimensional complex-analytic sets in `ℂ^N`,
and single-equation holomorphic defining functions for pure one-dimensional complex-analytic
sets in `ℂ^2`.

## Main declarations

* `ComplexAnalytic.IsWeierstrassBounded.exists_localized_at_mem`:
  localization of a bounded Weierstrass analytic set around a member point so every bounding
  monic polynomial collapses to a single power `(X - C (w_p q)) ^ d'_q` at the base point.
* `ComplexAnalytic.exists_puiseux_branches_monicOfCoeff`,
  `ComplexAnalytic.exists_puiseux_monicOfCoeff`:
  Puiseux lifting on a left half-plane and holomorphic Puiseux disc factorization for a
  holomorphic monic polynomial over a punctured disc.
* `ComplexAnalytic.exists_analyticOnNhd_curve_of_isPureDim_one`:
  local nonconstant holomorphic disc parametrization passing through any point of a pure
  one-dimensional complex-analytic set in `ℂ^N`.
* `ComplexAnalytic.exists_analyticOnNhd_eq_zero_of_isPureDim_one_finTwo`:
  local single-equation holomorphic defining function for any pure one-dimensional
  complex-analytic set in `ℂ^2`.
-/

public section

open Complex Filter Function Metric Polynomial Real Set Topology
open ContinuousLinearMap (proj)
open scoped Manifold
open PaperLib.Geometry.Complex.Analytic (IsComplexAnalyticSetIn IsPureDimComplexAnalyticSetIn
  complexAnalyticRegLocus complexAnalyticRegLocus_subset isComplexAnalyticSetIn_iff
  isMComplexAnalyticSetIn_model_iff isPureDimComplexAnalyticSetIn_iff
  mem_complexAnalyticRegLocus_iff)
open TauCeti (IsAnalyticChart IsAnalyticSubmanifold IsMAnalyticSubmanifold firstCoords
  firstCoords_apply_of_le firstCoords_firstCoords_of_forall firstCoords_firstCoords_of_le
  isMAnalyticSubmanifold_model_refl_iff)
open TauCeti.Polynomial (analyticAt_eval_monicOfCoeff coeff_monicOfCoeff
  coeff_monicOfCoeff_self eval_monicOfCoeff monic_monicOfCoeff monicOfCoeff
  monicOfCoeff_coeff natDegree_monicOfCoeff)

namespace ComplexAnalytic

/-! ### 1. Weierstrass localization around a point -/

private lemma map_piRoots_one (M : Multiset ℂ) :
    (piRoots fun _ : Fin 1 ↦ M).map (fun α : Fin 1 → ℂ ↦ α 0) = M := by
  rw [piRoots_succ, piRoots_zero, Multiset.map_bind]
  simp only [Multiset.map_singleton, Fin.cons_zero]
  exact (Multiset.bind_singleton M id).trans (Multiset.map_id' M)

/-- Localize a bounded Weierstrass analytic set `Z` around a member point `p ∈ Z`: there exist
a smaller cylinder `ball u₀ r ×ˢ ∏ q, ball (w_p q) (R₁ q)` inside the original cylinder and
local monic polynomials for `Z_loc = Z ∩ Cyl_loc` whose evaluation at `u₀` has `w_p q` as its
sole root. -/
theorem IsWeierstrassBounded.exists_localized_at_mem
    {c m : ℕ} {Z : Set (Fin (c + m) → ℂ)} {B : Set (Fin m → ℂ)} {w₀ : Fin c → ℂ}
    {R : Fin c → ℝ} (hZ : IsWeierstrassBounded c m Z B w₀ R) {p : Fin (c + m) → ℂ}
    (hp : p ∈ Z) :
    let u₀ := baseCoords c m p
    let w_p := fiberCoords c m p
    ∃ (r : ℝ) (R₁ : Fin c → ℝ), 0 < r ∧ Metric.ball u₀ r ⊆ B ∧ (∀ q, 0 < R₁ q) ∧
      weierstrassCylinder c m (Metric.ball u₀ r) w_p R₁ ⊆ weierstrassCylinder c m B w₀ R ∧
      let Z_loc := Z ∩ weierstrassCylinder c m (Metric.ball u₀ r) w_p R₁
      IsWeierstrassBounded c m Z_loc (Metric.ball u₀ r) w_p R₁ ∧
      ∀ q : Fin c, ∃ (d' : ℕ) (_ : 0 < d') (b : Fin d' → (Fin m → ℂ) → ℂ),
        (∀ k, AnalyticOnNhd ℂ (b k) (Metric.ball u₀ r)) ∧
        (TauCeti.Polynomial.monicOfCoeff (fun k ↦ b k u₀) =
          (Polynomial.X - Polynomial.C (w_p q)) ^ d') ∧
        (∀ u ∈ Metric.ball u₀ r, ∀ w,
          (TauCeti.Polynomial.monicOfCoeff fun k ↦ b k u).eval w = 0 →
            w ∈ Metric.closedBall (w_p q) (R₁ q / 2)) ∧
        (∀ v ∈ Z_loc,
          (TauCeti.Polynomial.monicOfCoeff fun k ↦ b k (baseCoords c m v)).eval
            (fiberCoords c m v q) = 0) := by
  classical
  dsimp only; set u₀ := baseCoords c m p; set w_p := fiberCoords c m p
  have hu₀B : u₀ ∈ B := hZ.baseCoords_mem hp
  choose d hd a ha_an ha_root ha_van using hZ.exists_monic
  let P (q : Fin c) (u : Fin m → ℂ) : ℂ[X] := monicOfCoeff fun k ↦ a q k u
  choose R₁ hR₁_pos' hR₁_lt hR₁_sep using fun q : Fin c ↦
    (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <|
      (eventually_lt_nhds (by linarith [hZ.radius_pos q] : 0 < R q / 4)).and <|
      (eventually_all_finset (P q u₀).roots.toFinset).2 fun z _ ↦
        eventually_imp_distrib_left.2 fun hne : z ≠ w_p q ↦
          eventually_lt_nhds (dist_pos.2 hne)).exists (f := 𝓝[>] 0)
  have hR₁_pos (q : Fin c) : 0 < R₁ q := hR₁_pos' q
  let M_q (q : Fin c) (u : Fin m → ℂ) : Multiset ℂ :=
    (P q u).roots.filter (· ∈ ball (w_p q) (R₁ q / 2))
  let d' (q : Fin c) : ℕ := (M_q q u₀).card
  have hd'_pos (q : Fin c) : 0 < d' q := Multiset.card_pos.2 fun h0 ↦
    Multiset.notMem_zero (w_p q) <| h0 ▸ Multiset.mem_filter.2
      ⟨(mem_roots (monic_monicOfCoeff _).ne_zero).2 (ha_van q p hp),
        mem_ball_self (half_pos (hR₁_pos q))⟩
  have hM₀_eq (q : Fin c) : M_q q u₀ = Multiset.replicate (d' q) (w_p q) := by
    refine Multiset.eq_replicate.2 ⟨rfl, fun z hz ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨hzr, hzb⟩ := Multiset.mem_filter.1 hz
    linarith [hR₁_sep q z (Multiset.mem_toFinset.2 hzr) hne, mem_ball.1 hzb, hR₁_pos q]
  have hsphere (q : Fin c) (_ : Fin 1) (ζ : ℂ) (hζ : ζ ∈ sphere (w_p q) (R₁ q / 2)) :
      (P q u₀).eval ζ ≠ 0 := fun h0 ↦ by
    have hne : ζ ≠ w_p q := fun heq ↦ by
      rw [mem_sphere, heq, dist_self] at hζ; linarith [hR₁_pos q]
    linarith [hR₁_sep q ζ (Multiset.mem_toFinset.2
      ((mem_roots (monic_monicOfCoeff _).ne_zero).2 h0)) hne, mem_sphere.1 hζ, hR₁_pos q]
  let b (q : Fin c) (k : Fin (d' q)) (u : Fin m → ℂ) : ℂ :=
    (-1 : ℂ) ^ (d' q - (k : ℕ)) * (M_q q u).esymm (d' q - (k : ℕ))
  have hb_at (q : Fin c) (k : Fin (d' q)) : AnalyticAt ℂ (b q k) u₀ :=
    ((analyticAt_const (v := (-1 : ℂ) ^ (d' q - (k : ℕ)))).mul
      (analyticAt_esymm_map_piRoots_filter (V := Fin m → ℂ) (c := 1)
        (d := fun _ ↦ d q) (a := fun _ ↦ a q) (w := fun _ ↦ w_p q) (r := fun _ ↦ R₁ q / 2)
        (fun _ ↦ half_pos (hR₁_pos q)) (fun _ i ↦ ha_an q i u₀ hu₀B) (hsphere q)
        (G := fun x ↦ x.2 0) (fun _ _ ↦ ((proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt
          _).comp_of_eq (analyticAt_snd (𝕜 := ℂ)) rfl) (d' q - (k : ℕ)))).congr
      (Filter.Eventually.of_forall fun u ↦ by dsimp [b, M_q]; rw [map_piRoots_one])
  have hcard_ev (q : Fin c) : ∀ᶠ u in 𝓝 u₀, (M_q q u).card = d' q := by
    simpa only [card_piRoots, Fin.prod_univ_one] using
      eventually_card_piRoots_filter_eq (c := 1) (d := fun _ ↦ d q) (a := fun _ ↦ a q)
        (w := fun _ ↦ w_p q) (r := fun _ ↦ R₁ q / 2) (fun _ ↦ half_pos (hR₁_pos q))
        (fun _ i ↦ ha_an q i u₀ hu₀B) (hsphere q)
  have hno_root_ann (q : Fin c) : ∀ᶠ u in 𝓝 u₀,
      ∀ ζ ∈ closedBall (w_p q) (R₁ q) \ ball (w_p q) (R₁ q / 4), (P q u).eval ζ ≠ 0 :=
    ((isCompact_closedBall (w_p q) (R₁ q)).diff
      isOpen_ball).eventually_forall_of_forall_eventually fun ζ hζ ↦
      ((analyticAt_eval_monicOfCoeff ((fun k ↦ a q k u₀), ζ)).comp_of_eq
        (((AnalyticAt.pi fun k ↦ ha_an q k u₀ hu₀B).comp_of_eq (analyticAt_fst (𝕜 := ℂ))
          rfl).prod (analyticAt_snd (𝕜 := ℂ))) rfl).continuousAt.eventually_ne fun h0 ↦ by
        have hzr := Multiset.mem_toFinset.2 ((mem_roots (monic_monicOfCoeff _).ne_zero).2 h0)
        by_cases hne : ζ = w_p q
        · exact hζ.2 (hne ▸ mem_ball_self (by linarith [hR₁_pos q]))
        · linarith [hR₁_sep q ζ hzr hne, mem_closedBall.1 hζ.1]
  obtain ⟨r, hr, hr_props⟩ := Metric.mem_nhds_iff.1 <| (hZ.isOpen_base.eventually_mem hu₀B).and <|
    (eventually_all.2 fun q ↦ eventually_all.2 fun k ↦ (hb_at q k).eventually_analyticAt).and <|
      (eventually_all.2 hcard_ev).and (eventually_all.2 hno_root_ann)
  have hcyl_sub : weierstrassCylinder c m (ball u₀ r) w_p R₁ ⊆
      weierstrassCylinder c m B w₀ R := fun v hv ↦ mem_weierstrassCylinder.2
    ⟨(hr_props (mem_weierstrassCylinder.1 hv).1).1, fun q ↦ mem_ball.2 <| by
      linarith [mem_closedBall.1 (hZ.fiberCoords_mem_closedBall hp q), hZ.radius_pos q,
        dist_triangle (fiberCoords c m v q) (w_p q) (w₀ q),
        mem_ball.1 ((mem_weierstrassCylinder.1 hv).2 q), hR₁_lt q]⟩
  let Z_loc := Z ∩ weierstrassCylinder c m (ball u₀ r) w_p R₁
  have hQ_eq (q : Fin c) {u : Fin m → ℂ} (hu : u ∈ ball u₀ r) :
      monicOfCoeff (fun k ↦ b q k u) = ((M_q q u).map fun t ↦ X - C t).prod := by
    have hmf : ∀ p ∈ (M_q q u).map fun t ↦ X - C t, p.Monic := fun _ hp ↦
      let ⟨_, _, h⟩ := Multiset.mem_map.1 hp; h ▸ monic_X_sub_C _
    refine (congrArg monicOfCoeff (funext fun k ↦ ?_)).trans (monicOfCoeff_coeff
      (by simpa only [Multiset.map_id] using monic_multiset_prod_of_monic _ id hmf)
      (by rw [natDegree_multiset_prod_of_monic _ hmf, Multiset.map_map]
          simp [(hr_props hu).2.2.1 q]))
    rw [Multiset.prod_X_sub_C_coeff _ (by rw [(hr_props hu).2.2.1 q]; exact k.2.le),
      (hr_props hu).2.2.1 q]
  have hb_root (q : Fin c) (u : Fin m → ℂ) (hu : u ∈ ball u₀ r) (w : ℂ)
      (hw : (monicOfCoeff fun k ↦ b q k u).eval w = 0) : w ∈ closedBall (w_p q) (R₁ q / 2) := by
    rw [hQ_eq q hu, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hw
    obtain ⟨_, hmem, hw0⟩ := Multiset.mem_map.1 hw
    obtain ⟨t, htM, rfl⟩ := Multiset.mem_map.1 hmem
    exact ball_subset_closedBall
      ((sub_eq_zero.1 (by simpa using hw0)) ▸ (Multiset.mem_filter.1 htM).2)
  have hb_van (q : Fin c) (v : Fin (c + m) → ℂ) (hv : v ∈ Z_loc) :
      (monicOfCoeff fun k ↦ b q k (baseCoords c m v)).eval (fiberCoords c m v q) = 0 := by
    have hvcyl := mem_weierstrassCylinder.1 hv.2
    have hwin : fiberCoords c m v q ∈ ball (w_p q) (R₁ q / 4) := by_contra fun hnot ↦
      (hr_props hvcyl.1).2.2.2 q _ ⟨ball_subset_closedBall (hvcyl.2 q), hnot⟩ (ha_van q v hv.1)
    rw [hQ_eq q hvcyl.1, eval_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.2 ⟨X - C (fiberCoords c m v q), Multiset.mem_map.2 ⟨_,
      Multiset.mem_filter.2 ⟨(mem_roots (monic_monicOfCoeff _).ne_zero).2 (ha_van q v hv.1),
        ball_subset_ball (by linarith [hR₁_pos q]) hwin⟩, rfl⟩, by simp⟩
  have hZ_loc_an := (inter_eq_right.2 hcyl_sub) ▸
    hZ.isComplexAnalyticSetIn.inter_open (isOpen_weierstrassCylinder isOpen_ball)
  refine ⟨r, R₁, hr, fun _ hu ↦ (hr_props hu).1, hR₁_pos, hcyl_sub, ⟨isOpen_ball, hR₁_pos,
    hZ_loc_an, fun q ↦ ⟨d' q, hd'_pos q, b q, fun k _ hu ↦ (hr_props hu).2.1 q k, hb_root q,
      hb_van q⟩⟩, fun q ↦ ⟨d' q, hd'_pos q, b q, fun k _ hu ↦ (hr_props hu).2.1 q k, by
      rw [hQ_eq q (mem_ball_self hr), hM₀_eq q, Multiset.map_replicate, Multiset.prod_replicate],
      hb_root q, hb_van q⟩⟩

/-! ### 2. Puiseux branch lifting and disc parametrization for 1D monic polynomials -/

private lemma eventually_roots_mem_ball_of_eq_X_sub_C_pow
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {u₀ : V} {w₀ : ℂ} {d : ℕ}
    {b : Fin d → V → ℂ} (hb : ∀ k, AnalyticAt ℂ (b k) u₀)
    (hu₀ : monicOfCoeff (fun k ↦ b k u₀) = (X - C w₀) ^ d) {M : ℝ}
    (hM : ∀ᶠ u in 𝓝 u₀, ∀ w, (monicOfCoeff fun k ↦ b k u).eval w = 0 → w ∈ closedBall w₀ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 u₀, ∀ w, (monicOfCoeff fun k ↦ b k u).eval w = 0 → w ∈ ball w₀ ε := by
  have hno_root : ∀ᶠ u in 𝓝 u₀, ∀ ζ ∈ closedBall w₀ M \ ball w₀ ε,
      (monicOfCoeff fun k ↦ b k u).eval ζ ≠ 0 :=
    ((isCompact_closedBall w₀ M).diff isOpen_ball).eventually_forall_of_forall_eventually
      fun ζ hζ ↦ ((analyticAt_eval_monicOfCoeff ((fun k ↦ b k u₀), ζ)).comp_of_eq
        (((AnalyticAt.pi fun k ↦ hb k).comp_of_eq (analyticAt_fst (𝕜 := ℂ)) rfl).prod
          (analyticAt_snd (𝕜 := ℂ))) rfl).continuousAt.eventually_ne fun h0 ↦ by
        dsimp only [Function.comp_apply] at h0; rw [hu₀, eval_pow, eval_sub, eval_X, eval_C] at h0
        exact hζ.2 ((sub_eq_zero.1 (eq_zero_of_pow_eq_zero h0)) ▸ mem_ball_self hε)
  filter_upwards [hM, hno_root] with u huM huc w hw
  exact by_contra fun hnot ↦ huc w ⟨huM w hw, hnot⟩ hw

private lemma coeff_insert_X_sub_C {ι : Type*} [DecidableEq ι] (a : ι) {S : Finset ι}
    (ha : a ∉ S) (f : ι → ℂ) (k : ℕ) :
    (∏ i ∈ insert a S, (X - C (f i))).coeff k =
      (if k = 0 then 0 else (∏ i ∈ S, (X - C (f i))).coeff (k - 1)) -
        f a * (∏ i ∈ S, (X - C (f i))).coeff k := by
  rw [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
  cases k with | zero => simp | succ n => simp [coeff_X_mul]

private lemma analyticAt_coeff_finset_prod_X_sub_C {ι : Type*} (S : Finset ι)
    {f : ι → ℂ → ℂ} {s₁ : ℂ} (hf : ∀ i ∈ S, AnalyticAt ℂ (f i) s₁) (k : ℕ) :
    AnalyticAt ℂ (fun s ↦ (∏ i ∈ S, (X - C (f i s))).coeff k) s₁ := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simpa using analyticAt_const
  | insert a S ha ih =>
    simp_rw [coeff_insert_X_sub_C a ha _ k]
    have hfS := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine AnalyticAt.sub ?_ ((hf a (Finset.mem_insert_self a S)).mul (ih hfS k))
    by_cases hk : k = 0 <;> [simpa [hk] using analyticAt_const; simpa [hk] using ih hfS _]

private lemma norm_coeff_finset_prod_X_sub_C_le {ι : Type*} (S : Finset ι)
    {f : ι → ℂ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ S, ‖f i‖ ≤ M) (k : ℕ) :
    ‖(∏ i ∈ S, (X - C (f i))).coeff k‖ ≤ (1 + M) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]; split_ifs <;> simp
  | insert a S ha ih =>
    rw [coeff_insert_X_sub_C a ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hS k' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) k'
    have h1 : ‖if k = 0 then 0 else (∏ i ∈ S, (X - C (f i))).coeff (k - 1)‖ ≤
        (1 + M) ^ S.card := by
      split_ifs <;> [simpa using pow_nonneg (by linarith) _; exact hS _]
    have h2 : ‖f a * (∏ i ∈ S, (X - C (f i))).coeff k‖ ≤ M * (1 + M) ^ S.card := by
      rw [norm_mul]; exact mul_le_mul (hf a (Finset.mem_insert_self a S))
        (hS k) (norm_nonneg _) hM
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma tendsto_coeff_finset_prod_X_sub_C {ι : Type*} (S : Finset ι)
    {f : ι → ℂ → ℂ} {F : Filter ℂ} {w₀ : ℂ} (hf : ∀ i ∈ S, Tendsto (f i) F (𝓝 w₀)) (k : ℕ) :
    Tendsto (fun s ↦ (∏ i ∈ S, (X - C (f i s))).coeff k) F
      (𝓝 ((∏ _i ∈ S, (X - C w₀)).coeff k)) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simpa using tendsto_const_nhds
  | insert a S ha ih =>
    simp_rw [coeff_insert_X_sub_C a ha]; have hfS := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine Tendsto.sub ?_ ((hf a (Finset.mem_insert_self a S)).mul (ih hfS k))
    by_cases hk : k = 0 <;> [simpa [hk] using tendsto_const_nhds; simpa [hk] using ih hfS _]

private lemma count_roots_prod_X_sub_C_pow' {e : ℕ} (z : Fin e → ℂ) (μ : Fin e → ℕ) (w : ℂ) :
    (∏ j : Fin e, (X - C (z j)) ^ μ j).roots.count w =
      ∑ j : Fin e, if w = z j then μ j else 0 := by
  have hprod : ∏ j : Fin e, (X - C (z j)) ^ μ j = ((Finset.univ.val.bind fun j : Fin e ↦
      Multiset.replicate (μ j) (z j)).map fun a ↦ X - C a).prod := by
    rw [Multiset.map_bind, Multiset.prod_bind]
    simp only [Multiset.map_replicate, Multiset.prod_replicate]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_bind]
  simp_rw [Multiset.count_replicate, eq_comm]; rfl

private lemma count_roots_prod_X_sub_C_pow_apply {e : ℕ} {z : Fin e → ℂ} (hz : Injective z)
    (μ : Fin e → ℕ) (i : Fin e) :
    (∏ j : Fin e, (X - C (z j)) ^ μ j).roots.count (z i) = μ i := by
  rw [count_roots_prod_X_sub_C_pow', Finset.sum_eq_single i
    (fun k _ hki ↦ ite_eq_right fun h ↦ hki (hz h).symm)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]

private lemma exists_eq_of_eval_prod_X_sub_C_pow {e : ℕ} {f : Fin e → ℂ} {μ : Fin e → ℕ}
    {w : ℂ} (h : (∏ j : Fin e, (X - C (f j)) ^ μ j).eval w = 0) : ∃ j, w = f j := by
  rw [eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h; exact ⟨j, sub_eq_zero.1 (eq_zero_of_pow_eq_zero (by simpa using hj))⟩

private lemma natDegree_prod_X_sub_C_pow {e : ℕ} (f : Fin e → ℂ) (μ : Fin e → ℕ) :
    (∏ j : Fin e, (X - C (f j)) ^ μ j).natDegree = ∑ j : Fin e, μ j := by
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _]
  simp only [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]

private lemma eval_prod_X_sub_C_pow_self {e : ℕ} (f : Fin e → ℂ) {μ : Fin e → ℕ} {i : Fin e}
    (hi : 0 < μ i) : (∏ j : Fin e, (X - C (f j)) ^ μ j).eval (f i) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.ne'])

private lemma exists_separable_on_punctured_ball {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {d : ℕ}
    (hd : 0 < d) {a : Fin d → ℂ → ℂ} (ha : ∀ k, AnalyticOnNhd ℂ (a k) (ball z₀ r)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r / 2 ∧
      ∀ z₁ ∈ ball z₀ r₁ \ {z₀},
        ∃ (e : ℕ) (_ : 0 < e) (μ : Fin e → ℕ) (W : Set ℂ) (ψ : Fin e → ℂ → ℂ),
          (∀ j, 0 < μ j) ∧ IsOpen W ∧ z₁ ∈ W ∧ W ⊆ ball z₀ r₁ \ {z₀} ∧
          (∀ j, AnalyticOnNhd ℂ (ψ j) W) ∧ (∀ z ∈ W, Injective (fun j ↦ ψ j z)) ∧
          ∀ z ∈ W, monicOfCoeff (fun k ↦ a k z) = ∏ j : Fin e, (X - C (ψ j z)) ^ μ j := by
  obtain ⟨δ, hδ_an, ⟨u_nz, hu_nz, hδu_nz⟩, hδ_loc⟩ :=
    exists_analyticOnNhd_separable_roots isOpen_ball ⟨z₀, mem_ball_self hr⟩ hd ha
  have hfin := hδ_an.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball z₀ r).isPreconnected
    hu_nz hδu_nz (isCompact_closedBall z₀ (r / 2)) (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨ρ, hρ, hρ_mem⟩ := Metric.mem_nhds_iff.1 <|
    ((hfin.subset (sdiff_subset (t := {z₀}))).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)
  let r₁ := min ρ (r / 2); refine ⟨r₁, lt_min hρ (half_pos hr), min_le_right _ _, fun z₁ hz₁ ↦ ?_⟩
  have hz₁_b : z₁ ∈ ball z₀ (r / 2) := ball_subset_ball (min_le_right _ _) hz₁.1
  obtain ⟨e, he, μ, W₀, ψ, hμ, hW₀, hz₁W₀, _, hψ_an, hψ_inj, hP_fac⟩ := hδ_loc z₁
    (ball_subset_ball (half_lt_self hr).le hz₁_b) fun h0 ↦
      hρ_mem (ball_subset_ball (min_le_left _ _) hz₁.1)
        ⟨⟨ball_subset_closedBall hz₁_b, h0⟩, hz₁.2⟩
  exact ⟨e, he, μ, W₀ ∩ (ball z₀ r₁ \ {z₀}), ψ, hμ,
    hW₀.inter (isOpen_ball.sdiff isClosed_singleton), ⟨hz₁W₀, hz₁⟩, inter_subset_right,
    fun j ↦ (hψ_an j).mono inter_subset_left, fun z hz ↦ hψ_inj z hz.1, fun z hz ↦ hP_fac z hz.1⟩

/-- Puiseux covering lift on a left half-plane: if a parametric monic degree-`d` polynomial
over `ball z₀ r₁` splits locally into holomorphic distinct-root branches on every open subset of
`ball z₀ r₁ \ {z₀}`, then pulling back along `ζ ↦ z₀ + Complex.exp ζ` on `{ζ | ζ.re < log r₁}`
yields global holomorphic branches `F j`, pairwise distinct at every point, permuted by
`ζ ↦ ζ + 2πi` via a permutation `σ`. -/
theorem exists_puiseux_branches_monicOfCoeff
    {z₀ : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁) {d : ℕ} (hd : 0 < d) {a : Fin d → ℂ → ℂ}
    (hsep : ∀ z₁ ∈ Metric.ball z₀ r₁ \ {z₀},
      ∃ (e : ℕ) (_ : 0 < e) (μ : Fin e → ℕ) (W : Set ℂ) (ψ : Fin e → ℂ → ℂ),
        (∀ j, 0 < μ j) ∧ IsOpen W ∧ z₁ ∈ W ∧ W ⊆ Metric.ball z₀ r₁ \ {z₀} ∧
        (∀ j, AnalyticOnNhd ℂ (ψ j) W) ∧
        (∀ z ∈ W, Function.Injective (fun j ↦ ψ j z)) ∧
        ∀ z ∈ W, TauCeti.Polynomial.monicOfCoeff (fun k ↦ a k z) =
          ∏ j : Fin e, (Polynomial.X - Polynomial.C (ψ j z)) ^ μ j) :
    ∃ (e : ℕ) (_ : 0 < e) (μ : Fin e → ℕ) (σ : Equiv.Perm (Fin e)) (F : Fin e → ℂ → ℂ),
      (∀ j, 0 < μ j) ∧
      (∀ j, AnalyticOnNhd ℂ (F j) {ζ : ℂ | ζ.re < Real.log r₁}) ∧
      (∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}, Function.Injective (fun j ↦ F j ζ)) ∧
      (∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
        TauCeti.Polynomial.monicOfCoeff (fun k ↦ a k (z₀ + Complex.exp ζ)) =
          ∏ j : Fin e, (Polynomial.X - Polynomial.C (F j ζ)) ^ μ j) ∧
      (∀ j, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
        F j (ζ + 2 * Real.pi * Complex.I) = F (σ j) ζ) := by
  classical
  let P (z : ℂ) : ℂ[X] := monicOfCoeff fun k ↦ a k z
  let B_punct : Set ℂ := ball z₀ r₁ \ {z₀}
  let E_P : Set (↥B_punct × ℂ) := {p | (P p.1.1).eval p.2 = 0}
  let π_cov (p : ↥E_P) : ↥B_punct := p.1.1
  have hπ_cont : Continuous π_cov := continuous_fst.comp continuous_subtype_val
  choose e_x he_x μ_x W_x ψ_x hμ_x hW_x hxW_x _ hψ_an_x hψ_inj_x hP_fac_x using
    fun x : ↥B_punct ↦ hsep x.1 x.2
  choose η_x hη_x hη_sep using fun x : ↥B_punct ↦ show ∃ η > 0, ∀ i j : Fin (e_x x),
      i ≠ j → 2 * η < dist (ψ_x x i x.1) (ψ_x x j x.1) from
    (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <| eventually_all.2 fun i ↦
      eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun hij ↦
        (eventually_lt_nhds (half_pos (dist_pos.2 ((hψ_inj_x x x.1 (hxW_x x)).ne hij)))).mono
          fun _ _ ↦ by linarith).exists (f := 𝓝[>] 0)
  choose ε_x hε_x hε_mem using fun x : ↥B_punct ↦ Metric.mem_nhds_iff.1 <|
    ((hW_x x).eventually_mem (hxW_x x)).and <| eventually_all.2 fun j ↦
      (hψ_an_x x j x.1 (hxW_x x)).continuousAt.eventually (ball_mem_nhds _ (hη_x x))
  let V_x (x : ↥B_punct) : Set ↥B_punct := Subtype.val ⁻¹' ball x.1 (ε_x x)
  let U_x (x : ↥B_punct) (j : Fin (e_x x)) : Set ↥E_P :=
    {p | p.1.1 ∈ V_x x ∧ p.1.2 ∈ ball (ψ_x x j x.1) (η_x x)}
  have hU_mem_eq {x : ↥B_punct} {i : Fin (e_x x)} {p : ↥E_P} (hp : p ∈ U_x x i) :
      p.1.2 = ψ_x x i p.1.1.1 := by
    have hp_ev : (P p.1.1.1).eval p.1.2 = 0 := p.2
    dsimp only [P] at hp_ev; rw [hP_fac_x x p.1.1.1 (hε_mem x hp.1).1] at hp_ev
    obtain ⟨j, hj_eq⟩ := exists_eq_of_eval_prod_X_sub_C_pow hp_ev
    have hji : j = i := by_contra fun hne ↦ by
      have h2 : dist (ψ_x x j p.1.1.1) _ < _ := hj_eq ▸ mem_ball.1 hp.2
      linarith [hη_sep x j i hne, mem_ball.1 ((hε_mem x hp.1).2 j),
        dist_triangle_left (ψ_x x j x.1) (ψ_x x i x.1) (ψ_x x j p.1.1.1)]
    exact hj_eq.trans (congrArg (fun k ↦ ψ_x x k p.1.1.1) hji)
  have hcov : IsCoveringMap π_cov := fun x ↦ by
    have : Nonempty (Fin (e_x x)) := ⟨⟨0, he_x x⟩⟩
    have hV_open : IsOpen (V_x x) := isOpen_ball.preimage continuous_subtype_val
    have hψ_root (u : ↥(V_x x)) (i : Fin (e_x x)) : (P u.1.1).eval (ψ_x x i u.1.1) = 0 := by
      rw [show P u.1.1 = monicOfCoeff fun k ↦ a k u.1.1 from rfl,
        hP_fac_x x u.1.1 (hε_mem x u.2).1]
      exact eval_prod_X_sub_C_pow_self (fun j ↦ ψ_x x j u.1.1) (hμ_x x i)
    have : Nonempty ↥E_P :=
      ⟨⟨(x, ψ_x x ⟨0, he_x x⟩ x.1), hψ_root ⟨x, mem_ball_self (hε_x x)⟩ ⟨0, he_x x⟩⟩⟩
    let t := IsOpen.trivializationDiscrete (U_x x) (V_x x) hV_open
      (fun i W' hW'V ↦ ⟨fun hW' ↦ (hW'.preimage hπ_cont).inter ((hV_open.preimage hπ_cont).inter
          (isOpen_ball.preimage (continuous_snd.comp continuous_subtype_val))), fun hWU ↦ by
        let σ_sec (u : ↥(V_x x)) : ↥E_P := ⟨(u.1, ψ_x x i u.1.1), hψ_root u i⟩
        have hσ_cont : Continuous σ_sec := Continuous.subtype_mk (continuous_subtype_val.prodMk
          ((hψ_an_x x i).continuousOn.comp_continuous (continuous_subtype_val.comp
            continuous_subtype_val) fun u ↦ (hε_mem x u.2).1)) _
        have hpre : σ_sec ⁻¹' (π_cov ⁻¹' W' ∩ U_x x i) = Subtype.val ⁻¹' W' :=
          Set.ext fun u ↦ ⟨(·.1), fun hu ↦ ⟨hu, u.2, (hε_mem x u.2).2 i⟩⟩
        have himg : Subtype.val '' (Subtype.val ⁻¹' W' : Set ↥(V_x x)) = W' := by
          rw [Subtype.image_preimage_val, inter_eq_right.2 hW'V]
        exact himg ▸ hV_open.isOpenEmbedding_subtypeVal.isOpenMap _
          (hpre ▸ hWU.preimage hσ_cont)⟩)
      (fun _ p hp q hq hpq ↦ Subtype.ext (Prod.ext hpq <| by
        rw [hU_mem_eq hp, hU_mem_eq hq, show p.1.1.1 = q.1.1.1 from congrArg Subtype.val hpq]))
      (fun i u hu ↦ ⟨⟨(u, ψ_x x i u.1), hψ_root ⟨u, hu⟩ i⟩, ⟨hu, (hε_mem x hu).2 i⟩, rfl⟩)
      (fun i j hij ↦ disjoint_left.2 fun p hpi hpj ↦ by
        linarith [hη_sep x i j hij, mem_ball.1 hpi.2, mem_ball.1 hpj.2,
          dist_triangle_left (ψ_x x i x.1) (ψ_x x j x.1) p.1.2])
      (fun p hp ↦ by
        have hp_ev : (P p.1.1.1).eval p.1.2 = 0 := p.2
        dsimp only [P] at hp_ev; rw [hP_fac_x x p.1.1.1 (hε_mem x hp).1] at hp_ev
        obtain ⟨j, hj_eq⟩ := exists_eq_of_eval_prod_X_sub_C_pow hp_ev
        exact mem_iUnion.2 ⟨j, hp, hj_eq ▸ (hε_mem x hp).2 j⟩)
    exact (IsEvenlyCovered.of_trivialization (t := t)
      (show x ∈ t.baseSet from mem_ball_self (hε_x x))).to_isEvenlyCovered_preimage
  let H : Set ℂ := {ζ : ℂ | ζ.re < Real.log r₁}
  have hH_open : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  let ζ₀ : ℂ := ((Real.log (r₁ / 2) : ℝ) : ℂ)
  have hζ₀ : ζ₀ ∈ H := by simpa [H, ζ₀] using Real.log_lt_log (half_pos hr₁) (half_lt_self hr₁)
  have : ContractibleSpace ↥H := (convex_halfSpace_re_lt _).contractibleSpace ⟨ζ₀, hζ₀⟩
  have : SimplyConnectedSpace ↥H := SimplyConnectedSpace.ofContractible ↥H
  have : LocallyPathConnectedSpace ↥H := hH_open.locallyPathConnectedSpace
  have : PreconnectedSpace ↥H :=
    isPreconnected_iff_preconnectedSpace.1 (convex_halfSpace_re_lt (Real.log r₁)).isPreconnected
  let expMap : C(↥H, ↥B_punct) := ⟨fun ζ ↦ ⟨z₀ + Complex.exp ζ.1, ⟨mem_ball.2 <| by
      rw [dist_self_add_left, Complex.norm_exp, ← Real.exp_log hr₁]; exact Real.exp_lt_exp.2 ζ.2,
    fun h0 ↦ Complex.exp_ne_zero ζ.1 (add_eq_left.1 h0)⟩⟩,
    (continuous_const.add (Complex.continuous_exp.comp continuous_subtype_val)).subtype_mk _⟩
  let z₀' : ℂ := z₀ + Complex.exp ζ₀; let T₀ : Finset ℂ := (P z₀').roots.toFinset
  have hT₀_ne : T₀.Nonempty := let ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.1 (by
    rw [← (IsAlgClosed.splits (P z₀')).natDegree_eq_card_roots, natDegree_monicOfCoeff]; exact hd)
    ⟨w, Multiset.mem_toFinset.2 hw⟩
  let e₀ : ℕ := T₀.card; have he₀ : 0 < e₀ := hT₀_ne.card_pos; let eqv := T₀.equivFin
  let w₀ (j : Fin e₀) : ℂ := (eqv.symm j).1
  have hw₀_inj : Injective w₀ := fun _ _ h ↦ eqv.symm.injective (Subtype.ext h)
  have hw₀_root (j : Fin e₀) : (P z₀').eval (w₀ j) = 0 :=
    (mem_roots (monic_monicOfCoeff _).ne_zero).1 (Multiset.mem_toFinset.1 (eqv.symm j).2)
  choose L hL₀ hL_comp using fun j : Fin e₀ ↦ (hcov.existsUnique_continuousMap_lifts expMap
    ⟨ζ₀, hζ₀⟩ ⟨(expMap ⟨ζ₀, hζ₀⟩, w₀ j), hw₀_root j⟩ rfl).exists
  let F (j : Fin e₀) (ζ : ℂ) : ℂ := if h : ζ ∈ H then (L j ⟨ζ, h⟩).1.2 else 0
  have hF_eval (j : Fin e₀) {ζ : ℂ} (hζ : ζ ∈ H) : (P (z₀ + Complex.exp ζ)).eval (F j ζ) = 0 := by
    have h2 := (L j ⟨ζ, hζ⟩).2; change (P ((π_cov ∘ L j) ⟨ζ, hζ⟩).1).eval _ = 0 at h2
    rw [congrFun (hL_comp j) ⟨ζ, hζ⟩] at h2
    simpa only [F, hζ, ↓reduceDIte, expMap, ContinuousMap.coe_mk] using h2
  have hF_local (j : Fin e₀) {ζ₁ : ℂ} (hζ₁ : ζ₁ ∈ H) :
      ∃ i : Fin (e_x (expMap ⟨ζ₁, hζ₁⟩)),
        F j =ᶠ[𝓝 ζ₁] fun ζ ↦ ψ_x (expMap ⟨ζ₁, hζ₁⟩) i (z₀ + Complex.exp ζ) := by
    let x₁ : ↥B_punct := expMap ⟨ζ₁, hζ₁⟩
    have h_ev₁ := hF_eval j hζ₁; change (monicOfCoeff fun k ↦ a k x₁.1).eval (F j ζ₁) = 0 at h_ev₁
    rw [hP_fac_x x₁ x₁.1 (hxW_x x₁)] at h_ev₁
    obtain ⟨i, hFj_eq⟩ := exists_eq_of_eval_prod_X_sub_C_pow h_ev₁
    let S_op : Set ↥H := {ζ : ↥H | dist (L j ζ).1.2 (ψ_x x₁ i x₁.1) < η_x x₁}
    have hS_img_open : IsOpen (Subtype.val '' S_op) :=
      hH_open.isOpenEmbedding_subtypeVal.isOpenMap S_op <| isOpen_ball.preimage
        (continuous_snd.comp (continuous_subtype_val.comp (L j).continuous))
    refine ⟨i, ?_⟩
    filter_upwards [hS_img_open.mem_nhds ⟨⟨ζ₁, hζ₁⟩,
        by simpa [S_op, ← hFj_eq, F, hζ₁, ↓reduceDIte] using hη_x x₁, rfl⟩,
      (continuous_const.add Complex.continuous_exp).continuousAt.preimage_mem_nhds
        (ball_mem_nhds x₁.1 (hε_x x₁))] with ζ ⟨⟨ζ', hζ'⟩, hSζ, hζ_eq⟩ hball
    dsimp only at hζ_eq; subst hζ_eq; have hπ := congrFun (hL_comp j) ⟨ζ', hζ'⟩
    have h_eq := hU_mem_eq (i := i)
      ⟨by change ((π_cov ∘ L j) ⟨ζ', hζ'⟩).1 ∈ ball x₁.1 (ε_x x₁); rw [hπ]; exact hball, hSζ⟩
    rw [show (L j ⟨ζ', hζ'⟩).1.1 = (π_cov ∘ L j) ⟨ζ', hζ'⟩ from rfl, hπ] at h_eq
    simpa only [F, hζ', ↓reduceDIte, x₁, expMap, ContinuousMap.coe_mk] using h_eq
  have hF_an (j : Fin e₀) : AnalyticOnNhd ℂ (F j) H := fun ζ₁ hζ₁ ↦
    let ⟨_, hloc⟩ := hF_local j hζ₁
    ((hψ_an_x _ _ _ (hxW_x _)).comp_of_eq (analyticAt_const.add analyticAt_cexp) rfl).congr
      hloc.symm
  have hF_inj (ζ : ℂ) (hζ : ζ ∈ H) : Injective (fun j ↦ F j ζ) := fun j₁ j₂ h_eq ↦ by
    have hpt := congrArg (fun f : C(↥H, ↥E_P) ↦ (f ⟨ζ₀, hζ₀⟩).1.2) <| DFunLike.coe_injective <|
      hcov.eq_of_comp_eq (L j₁).continuous (L j₂).continuous
        ((hL_comp j₁).trans (hL_comp j₂).symm) ⟨ζ, hζ⟩ (Subtype.ext (Prod.ext
          ((congrFun (hL_comp j₁) ⟨ζ, hζ⟩).trans (congrFun (hL_comp j₂) ⟨ζ, hζ⟩).symm)
          (by simpa only [F, hζ, ↓reduceDIte] using h_eq)))
    simp only [hL₀] at hpt; exact hw₀_inj hpt
  let μ (j : Fin e₀) : ℕ := rootMultiplicity (w₀ j) (P z₀')
  have hμ_pos (j : Fin e₀) : 0 < μ j :=
    (rootMultiplicity_pos (monic_monicOfCoeff _).ne_zero).2 (hw₀_root j)
  have hμ_const (j : Fin e₀) (ζ : ℂ) (hζ : ζ ∈ H) :
      rootMultiplicity (F j ζ) (P (z₀ + Complex.exp ζ)) = μ j := by
    have hloc (ζ₁ : ℂ) (hζ₁ : ζ₁ ∈ H) : ∀ᶠ ζ in 𝓝 ζ₁,
        rootMultiplicity (F j ζ) (P (z₀ + Complex.exp ζ)) =
          rootMultiplicity (F j ζ₁) (P (z₀ + Complex.exp ζ₁)) := by
      obtain ⟨i, hFj_loc⟩ := hF_local j hζ₁; let x₁ : ↥B_punct := expMap ⟨ζ₁, hζ₁⟩
      have hmult_eq (ζ : ℂ) (hW : z₀ + Complex.exp ζ ∈ W_x x₁) :
          rootMultiplicity (ψ_x x₁ i (z₀ + Complex.exp ζ)) (P (z₀ + Complex.exp ζ)) = μ_x x₁ i :=
        by dsimp only [P]; rw [← Polynomial.count_roots, hP_fac_x x₁ _ hW,
          count_roots_prod_X_sub_C_pow_apply (hψ_inj_x x₁ _ hW) _ i]
      filter_upwards [hFj_loc,
        (continuous_const.add Complex.continuous_exp).continuousAt.preimage_mem_nhds
          ((hW_x x₁).mem_nhds (hxW_x x₁))] with ζ hFj hW
      rw [hFj, hmult_eq ζ hW, ← hmult_eq ζ₁ (hxW_x x₁),
        show F j ζ₁ = ψ_x x₁ i (z₀ + Complex.exp ζ₁) from hFj_loc.self_of_nhds]
    have h_lc : IsLocallyConstant fun z : ↥H ↦
        rootMultiplicity (F j z.1) (P (z₀ + Complex.exp z.1)) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
        continuousAt_subtype_val.tendsto.eventually (hloc z.1 z.2)
    simpa only [F, hζ₀, ↓reduceDIte, hL₀] using
      h_lc.apply_eq_of_preconnectedSpace ⟨ζ, hζ⟩ ⟨ζ₀, hζ₀⟩
  have hsum_μ : ∑ j : Fin e₀, μ j = d := by
    have hroots_eq : (P z₀').roots = (∏ j : Fin e₀, (X - C (w₀ j)) ^ μ j).roots := by
      refine Multiset.ext.2 fun w ↦ ?_
      by_cases hw : ∃ j : Fin e₀, w = w₀ j
      · obtain ⟨j, rfl⟩ := hw
        rw [count_roots_prod_X_sub_C_pow_apply hw₀_inj, Polynomial.count_roots]
      · rw [count_roots_prod_X_sub_C_pow', Finset.sum_eq_zero fun j _ ↦
            ite_eq_right fun h ↦ absurd ⟨j, h⟩ hw]
        exact by_contra fun hne ↦ hw ⟨eqv ⟨w, Multiset.mem_toFinset.2
          (Multiset.count_ne_zero.1 hne)⟩, by simp [w₀]⟩
    have hcard := congrArg Multiset.card hroots_eq
    rw [← (IsAlgClosed.splits (P z₀')).natDegree_eq_card_roots, natDegree_monicOfCoeff,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_prod_X_sub_C_pow] at hcard
    exact hcard.symm
  have hF_fac (ζ : ℂ) (hζ : ζ ∈ H) :
      P (z₀ + Complex.exp ζ) = ∏ j : Fin e₀, (X - C (F j ζ)) ^ μ j := by
    let Q := ∏ j : Fin e₀, (X - C (F j ζ)) ^ μ j
    have hQ_roots : Q.roots = (P (z₀ + Complex.exp ζ)).roots := by
      refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun w ↦ ?_) ?_
      · by_cases hw : ∃ j : Fin e₀, w = F j ζ
        · obtain ⟨j, rfl⟩ := hw
          rw [count_roots_prod_X_sub_C_pow_apply (hF_inj ζ hζ), Polynomial.count_roots,
            hμ_const j ζ hζ]
        · rw [count_roots_prod_X_sub_C_pow', Finset.sum_eq_zero fun j _ ↦
              ite_eq_right fun h ↦ absurd ⟨j, h⟩ hw]
          exact Nat.zero_le _
      · rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots,
          ← (IsAlgClosed.splits (P (z₀ + Complex.exp ζ))).natDegree_eq_card_roots,
          natDegree_prod_X_sub_C_pow, hsum_μ, natDegree_monicOfCoeff]
    rw [(IsAlgClosed.splits (P (z₀ + Complex.exp ζ))).eq_prod_roots_of_monic
        (monic_monicOfCoeff _), ← hQ_roots, ← (IsAlgClosed.splits Q).eq_prod_roots_of_monic
        (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _)]
  have hshift_mem {ζ : ℂ} (hζ : ζ ∈ H) : ζ + 2 * Real.pi * Complex.I ∈ H :=
    by simpa [H, Complex.add_re, Complex.mul_re] using hζ
  let shift : C(↥H, ↥H) := ⟨fun ζ ↦ ⟨ζ.1 + 2 * Real.pi * Complex.I, hshift_mem ζ.2⟩,
    (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  have hexp_shift : expMap.comp shift = expMap := by
    ext ζ; simp [expMap, shift, Complex.exp_add, Complex.exp_two_pi_mul_I]
  choose σ₀ hσ₀ using fun j : Fin e₀ ↦ show ∃ k : Fin e₀,
      F j (ζ₀ + 2 * Real.pi * Complex.I) = w₀ k from
    ⟨eqv ⟨_, Multiset.mem_toFinset.2 ((mem_roots (monic_monicOfCoeff _).ne_zero).2 (by
      simpa [z₀', Complex.exp_add, Complex.exp_two_pi_mul_I] using hF_eval j (hshift_mem hζ₀)))⟩,
      by simp [w₀]⟩
  have hL_shift (j : Fin e₀) : (L j).comp shift = L (σ₀ j) := by
    refine DFunLike.coe_injective <| hcov.eq_of_comp_eq ((L j).comp shift).continuous
      (L (σ₀ j)).continuous ?_ ⟨ζ₀, hζ₀⟩ (Subtype.ext (Prod.ext ?_ ?_))
    · change π_cov ∘ (L j ∘ shift) = π_cov ∘ L (σ₀ j)
      rw [← Function.comp_assoc, hL_comp j, hL_comp (σ₀ j)]
      exact congrArg DFunLike.coe hexp_shift
    · exact (congrFun (hL_comp j) (shift ⟨ζ₀, hζ₀⟩)).trans <|
        (congrArg (fun f : C(↥H, ↥B_punct) ↦ f ⟨ζ₀, hζ₀⟩) hexp_shift).trans
          (congrFun (hL_comp (σ₀ j)) ⟨ζ₀, hζ₀⟩).symm
    · dsimp only [ContinuousMap.comp_apply, shift, ContinuousMap.coe_mk]
      have hpt := hσ₀ j; simp only [F, hshift_mem hζ₀, ↓reduceDIte] at hpt
      rw [hL₀ (σ₀ j)]; exact hpt
  let σ : Equiv.Perm (Fin e₀) := Equiv.ofBijective σ₀ <| Finite.injective_iff_bijective.1
    fun j₁ j₂ h_eq ↦ hF_inj _ (hshift_mem hζ₀)
      ((hσ₀ j₁).trans ((congrArg w₀ h_eq).trans (hσ₀ j₂).symm))
  refine ⟨e₀, he₀, μ, σ, F, hμ_pos, hF_an, hF_inj, hF_fac, fun j ζ hζ ↦ ?_⟩
  have hpt := congrArg (fun f : C(↥H, ↥E_P) ↦ (f ⟨ζ, hζ⟩).1.2) (hL_shift j)
  simp only [F, ContinuousMap.comp_apply, shift, ContinuousMap.coe_mk, σ,
    Equiv.ofBijective_apply] at hpt ⊢
  rw [dite_eq_left (hshift_mem hζ), dite_eq_left hζ]; exact hpt

private lemma norm_root_le_of_monicOfCoeff {d : ℕ} (hd : 0 < d) {c : Fin d → ℂ} {w : ℂ}
    (hw : (monicOfCoeff c).eval w = 0) : ‖w‖ ≤ max 1 (∑ k : Fin d, ‖c k‖) := by
  by_cases hw1 : ‖w‖ ≤ 1
  · exact hw1.trans (le_max_left _ _)
  · have hw_gt : 1 < ‖w‖ := not_le.1 hw1
    have hpow : w ^ d = - ∑ k : Fin d, c k * w ^ (k : ℕ) :=
      eq_neg_of_add_eq_zero_left (by simpa only [eval_monicOfCoeff] using hw)
    have hle : ‖w‖ ^ d ≤ (∑ k : Fin d, ‖c k‖) * ‖w‖ ^ (d - 1) :=
      calc ‖w‖ ^ d = ‖∑ k : Fin d, c k * w ^ (k : ℕ)‖ := by rw [← norm_pow, hpow, norm_neg]
        _ ≤ ∑ k : Fin d, ‖c k‖ * ‖w‖ ^ (k : ℕ) :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ (∑ k : Fin d, ‖c k‖) * ‖w‖ ^ (d - 1) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hw_gt.le (by omega)) (norm_nonneg _)
    have hd_eq : ‖w‖ ^ d = ‖w‖ * ‖w‖ ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd).symm, pow_succ']
    exact (le_of_mul_le_mul_right (hd_eq ▸ hle)
      (pow_pos (zero_lt_one.trans hw_gt) (d - 1))).trans (le_max_right _ _)

private lemma add_exp_mem_ball {u₀ : Fin 1 → ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁) {ζ : ℂ}
    (hζ : ζ.re < Real.log r₁) : u₀ + (fun _ : Fin 1 ↦ Complex.exp ζ) ∈ ball u₀ r₁ := by
  rw [mem_ball, dist_pi_lt_iff hr₁]; intro _
  rw [Pi.add_apply, dist_self_add_left, Complex.norm_exp, ← Real.exp_log hr₁]
  exact Real.exp_lt_exp.2 hζ

private lemma nat_mul_log_re_lt {K : ℕ} {r₁ ρ : ℝ}
    (hρ_pow : ∀ s ∈ ball (0 : ℂ) ρ, ‖s‖ ^ K < r₁) {s : ℂ} (hs : s ∈ ball (0 : ℂ) ρ \ {0}) :
    ((K : ℂ) * Complex.log s).re < Real.log r₁ := by
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.log_re, ← Real.log_pow]
  exact Real.log_lt_log (pow_pos (norm_pos_iff.2 hs.2) K) (hρ_pow s hs.1)

private lemma splitCoords_symm_eq {c m : ℕ} {v : Fin (c + m) → ℂ} {w : Fin c → ℂ}
    {u : Fin m → ℂ} (hw : fiberCoords c m v = w) (hu : baseCoords c m v = u) :
    (splitCoords c m).symm (w, u) = v :=
  (splitCoords c m).symm_apply_eq.2 <| by rw [splitCoords_apply, hw, hu]

private lemma exists_analyticOnNhd_descend_of_periodic {r₁ ρ : ℝ} (hρ : 0 < ρ) {K : ℕ}
    (hρ_pow : ∀ s ∈ ball (0 : ℂ) ρ, ‖s‖ ^ K < r₁)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {ζ : ℂ | ζ.re < Real.log r₁})
    (hper : ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}, f (ζ + (K : ℂ) * (2 * Real.pi * Complex.I)) = f ζ)
    {M : ℝ} (hbdd : ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}, ‖f ζ‖ ≤ M) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ (ball 0 ρ) ∧
      ∀ s ∈ ball (0 : ℂ) ρ \ {0}, φ s = f ((K : ℂ) * Complex.log s) := by
  let H : Set ℂ := {ζ : ℂ | ζ.re < Real.log r₁}
  have hper_nat (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ H) :
      f (ζ + (n : ℂ) * ((K : ℂ) * (2 * Real.pi * Complex.I))) = f ζ := by
    induction n with | zero => simp | succ n ih =>
      have hζ' : ζ + (n : ℂ) * ((K : ℂ) * (2 * Real.pi * Complex.I)) ∈ H :=
        by simpa [H, Complex.add_re, Complex.mul_re] using hζ
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper _ hζ', ih]
  have hper_int (n : ℤ) {ζ : ℂ} (hζ : ζ ∈ H) :
      f (ζ + (n : ℂ) * ((K : ℂ) * (2 * Real.pi * Complex.I))) = f ζ := by
    cases n with
    | ofNat m => simpa using hper_nat m hζ
    | negSucc m =>
      let ζ' := ζ + ((Int.negSucc m : ℤ) : ℂ) * ((K : ℂ) * (2 * Real.pi * Complex.I))
      simpa [ζ'] using (hper_nat (m + 1) (ζ := ζ') (by
        simpa [H, ζ', Complex.add_re, Complex.mul_re] using hζ)).symm.trans
        (congrArg f (by dsimp [ζ']; push_cast; ring))
  let φ₀ (s : ℂ) : ℂ := if s = 0 then 0 else f ((K : ℂ) * Complex.log s)
  have hφ₀_diff : DifferentiableOn ℂ φ₀ (ball 0 ρ \ {0}) := fun s₁ hs₁ ↦ by
    have hs₁_ne : s₁ ≠ 0 := hs₁.2; let ℓ (s : ℂ) : ℂ := Complex.log s₁ + Complex.log (s / s₁)
    have hℓ_diff : DifferentiableAt ℂ ℓ s₁ := ((differentiableAt_id.div_const s₁).clog
      (by rw [div_self hs₁_ne]; exact Complex.one_mem_slitPlane)).const_add _
    have hℓ_s₁ : ℓ s₁ = Complex.log s₁ := by simp [ℓ, div_self hs₁_ne, Complex.log_one]
    refine (((hf _ (hℓ_s₁ ▸ nat_mul_log_re_lt hρ_pow hs₁)).differentiableAt.comp s₁
      (hℓ_diff.const_mul (K : ℂ))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hs₁] with s hs
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 <|
      show Complex.exp (Complex.log s) = Complex.exp (ℓ s) by
        dsimp only [ℓ]; rw [Complex.exp_log hs.2, Complex.exp_add, Complex.exp_log hs₁_ne,
          Complex.exp_log (div_ne_zero hs.2 hs₁_ne), mul_div_cancel₀ _ hs₁_ne]
    have hK_eq : (K : ℂ) * Complex.log s =
        (K : ℂ) * ℓ s + (n : ℂ) * ((K : ℂ) * (2 * Real.pi * Complex.I)) := by rw [hn]; ring
    have hKℓ_mem : (K : ℂ) * ℓ s ∈ H := by
      have h2 := congrArg Complex.re hK_eq
      rw [Complex.add_re, show ((n : ℂ) * ((K : ℂ) * (2 * Real.pi * Complex.I))).re = 0 by
        simp [Complex.mul_re], add_zero] at h2
      change ((K : ℂ) * ℓ s).re < Real.log r₁
      exact h2 ▸ nat_mul_log_re_lt hρ_pow hs
    dsimp only [φ₀]; rw [ite_eq_right (show s ≠ 0 from hs.2), hK_eq, hper_int n hKℓ_mem]; rfl
  refine ⟨Function.update φ₀ 0 ((𝓝[≠] 0).limUnder φ₀),
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).2
      (Complex.differentiableOn_update_limUnder_of_bddAbove
        (isOpen_ball.mem_nhds (mem_ball_self hρ)) hφ₀_diff ⟨M, by
          rintro _ ⟨s, hs, rfl⟩; dsimp only [Function.comp_apply, φ₀]
          rw [ite_eq_right (show s ≠ 0 from hs.2)]; exact hbdd _ (nat_mul_log_re_lt hρ_pow hs)⟩),
    fun s hs ↦ by rw [Function.update_of_ne hs.2]; dsimp only [φ₀]; exact ite_eq_right hs.2⟩

private lemma shift_nat_eq_perm_pow {e : ℕ} {r₁ : ℝ} {σ : Equiv.Perm (Fin e)} {F : Fin e → ℂ → ℂ}
    (hF_shift : ∀ j, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
      F j (ζ + 2 * Real.pi * Complex.I) = F (σ j) ζ)
    (j : Fin e) (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}) :
    F j (ζ + (n : ℂ) * (2 * Real.pi * Complex.I)) = F ((σ ^ n) j) ζ := by
  induction n generalizing j with | zero => simp | succ n ih =>
    have hζ' : ζ + (n : ℂ) * (2 * Real.pi * Complex.I) ∈ {ζ : ℂ | ζ.re < Real.log r₁} :=
      by simpa [Complex.add_re, Complex.mul_re] using hζ
    rw [Nat.cast_succ, show ζ + ((n : ℂ) + 1) * (2 * Real.pi * Complex.I) =
      (ζ + (n : ℂ) * (2 * Real.pi * Complex.I)) + 2 * Real.pi * Complex.I by ring,
      hF_shift j _ hζ', ih (σ j), pow_succ, Equiv.Perm.mul_apply]

private lemma norm_pow_lt_of_mem_ball_min_one {K : ℕ} {r₁ : ℝ} (hK : 0 < K) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) (min 1 r₁)) : ‖s‖ ^ K < r₁ :=
  ((pow_le_pow_of_le_one (norm_nonneg s) ((mem_ball_zero_iff.1 hs).le.trans (min_le_left _ _))
    hK).trans_eq (pow_one _)).trans_lt ((mem_ball_zero_iff.1 hs).trans_le (min_le_right _ _))

/-- Puiseux disc factorization for a holomorphic monic polynomial over a disc: after pulling back
by `s ↦ z₀ + s ^ K` for a positive integer `K`, the polynomial factors over `ball 0 ρ` into
holomorphic root branches `φ j` that are pairwise distinct away from `s = 0`. -/
theorem exists_puiseux_monicOfCoeff
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 0 < d) {a : Fin d → ℂ → ℂ}
    (ha : ∀ k, AnalyticOnNhd ℂ (a k) (Metric.ball z₀ r)) :
    ∃ (e : ℕ) (_ : 0 < e) (μ : Fin e → ℕ) (K : ℕ) (_ : 0 < K) (ρ : ℝ) (_ : 0 < ρ)
      (φ : Fin e → ℂ → ℂ),
      (∀ j, 0 < μ j) ∧
      (∀ s ∈ Metric.ball 0 ρ, z₀ + s ^ K ∈ Metric.ball z₀ r) ∧
      (∀ j, AnalyticOnNhd ℂ (φ j) (Metric.ball 0 ρ)) ∧
      (∀ s ∈ Metric.ball 0 ρ \ {0}, Function.Injective (fun j ↦ φ j s)) ∧
      (∀ s ∈ Metric.ball 0 ρ,
        TauCeti.Polynomial.monicOfCoeff (fun k ↦ a k (z₀ + s ^ K)) =
          ∏ j : Fin e, (Polynomial.X - Polynomial.C (φ j s)) ^ μ j) := by
  obtain ⟨r₁, hr₁, hr₁_le, hsep⟩ := exists_separable_on_punctured_ball hr hd ha
  obtain ⟨e, he, μ, σ, F, hμ, hF_an, hF_inj, hF_fac, hF_shift⟩ :=
    exists_puiseux_branches_monicOfCoeff hr₁ hd hsep
  let K : ℕ := orderOf σ; have hK : 0 < K := orderOf_pos_iff.2 (isOfFinOrder_of_finite σ)
  let H : Set ℂ := {ζ : ℂ | ζ.re < Real.log r₁}
  choose boundC hboundC using fun k : Fin d ↦
    (isCompact_closedBall z₀ r₁).exists_bound_of_continuousOn
      ((ha k).continuousOn.mono (closedBall_subset_ball (hr₁_le.trans_lt (half_lt_self hr))))
  have hF_bdd (j : Fin e) (ζ : ℂ) (hζ : ζ ∈ H) : ‖F j ζ‖ ≤ max 1 (∑ k : Fin d, boundC k) :=
    (norm_root_le_of_monicOfCoeff hd
      (by rw [hF_fac ζ hζ]; exact eval_prod_X_sub_C_pow_self (fun j' ↦ F j' ζ) (hμ j))).trans <|
      max_le (le_max_left _ _) ((Finset.sum_le_sum fun k _ ↦ hboundC k _ <|
        ball_subset_closedBall <| by
          rw [mem_ball, dist_self_add_left, Complex.norm_exp, ← Real.exp_log hr₁]
          exact Real.exp_lt_exp.2 hζ).trans (le_max_right _ _))
  let ρ : ℝ := min 1 r₁; have hρ : 0 < ρ := lt_min one_pos hr₁
  choose φ hφ_an hφ_eq using fun j ↦ exists_analyticOnNhd_descend_of_periodic hρ
    (fun _ hs ↦ norm_pow_lt_of_mem_ball_min_one hK hs) (hF_an j) (fun ζ hζ ↦ by
      rw [shift_nat_eq_perm_pow hF_shift j K hζ, pow_orderOf_eq_one σ, Equiv.Perm.one_apply])
    (hF_bdd j)
  have hball_sub (s : ℂ) (hs : s ∈ ball (0 : ℂ) ρ) : z₀ + s ^ K ∈ ball z₀ r := by
    rw [mem_ball, dist_self_add_left, norm_pow]
    exact (norm_pow_lt_of_mem_ball_min_one hK hs).trans (hr₁_le.trans_lt (half_lt_self hr))
  have hlog_mem {s : ℂ} (hs : s ∈ ball (0 : ℂ) ρ \ {0}) : (K : ℂ) * Complex.log s ∈ H :=
    nat_mul_log_re_lt (fun _ ht ↦ norm_pow_lt_of_mem_ball_min_one hK ht) hs
  have hfac_punct {s : ℂ} (hs : s ∈ ball (0 : ℂ) ρ \ {0}) :
      monicOfCoeff (fun k ↦ a k (z₀ + s ^ K)) = ∏ j : Fin e, (X - C (φ j s)) ^ μ j := by
    have hfac := hF_fac ((K : ℂ) * Complex.log s) (hlog_mem hs)
    rw [Complex.exp_nat_mul, Complex.exp_log hs.2] at hfac
    exact hfac.trans (Finset.prod_congr rfl fun j _ ↦ by rw [hφ_eq j s hs])
  have hs₁ : ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ \ {0} := ⟨mem_ball_zero_iff.2 <| by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]; exact half_lt_self hρ,
    Complex.ofReal_ne_zero.2 (half_pos hρ).ne'⟩
  have hsum_μ : ∑ j : Fin e, μ j = d := by
    have hdeg := congrArg Polynomial.natDegree (hfac_punct hs₁)
    rw [natDegree_monicOfCoeff, natDegree_prod_X_sub_C_pow] at hdeg; exact hdeg.symm
  refine ⟨e, he, μ, K, hK, ρ, hρ, φ, hμ, hball_sub, hφ_an, fun s hs j₁ j₂ h_eq ↦
    hF_inj _ (hlog_mem hs) (by dsimp only at h_eq ⊢; rwa [← hφ_eq j₁ s hs, ← hφ_eq j₂ s hs]),
    fun s hs ↦ ?_⟩
  let Q (t : ℂ) : ℂ[X] := ∏ j : Fin e, (X - C (φ j t)) ^ μ j
  have hQ_deg : (Q s).natDegree = d := (natDegree_prod_X_sub_C_pow _ _).trans hsum_μ
  change _ = Q s; rw [← monicOfCoeff_coeff (p := Q s)
    (monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _) hQ_deg]
  congr 1; ext k
  let S : Finset ((j : Fin e) × Fin (μ j)) := Finset.univ.sigma fun _ ↦ Finset.univ
  have hQ_eq (t : ℂ) : Q t = ∏ x ∈ S, (X - C (φ x.1 t)) := (Finset.prod_congr rfl fun j _ ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]).trans
    (Finset.prod_sigma' Finset.univ (fun _ ↦ Finset.univ) fun j _ ↦ X - C (φ j t))
  have hQ_an : AnalyticOnNhd ℂ (fun t ↦ (Q t).coeff (k : ℕ)) (ball 0 ρ) := fun t ht ↦ by
    simp_rw [hQ_eq]; exact analyticAt_coeff_finset_prod_X_sub_C S (fun x _ ↦ hφ_an x.1 t ht) k
  exact (sub_eq_zero.1 ((hQ_an.sub fun t ht ↦ (ha k _ (hball_sub t ht)).comp_of_eq
    (analyticAt_const.add (analyticAt_id.pow K))
    rfl).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 ρ).isPreconnected hs₁.1 (by
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hs₁] with t ht
      have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (k : ℕ)) (hfac_punct ht)
      rw [coeff_monicOfCoeff] at hcoeff; exact sub_eq_zero.2 hcoeff.symm) hs)).symm

/-! ### 3. Pure one-dimensional reduction and continuation along Puiseux sheets -/

private lemma infinite_inter_open_of_isPureDim_one {N : ℕ} {C U V : Set (Fin N → ℂ)}
    (hC : IsPureDimComplexAnalyticSetIn (.refl ℂ (Fin N → ℂ)) 1 C U) (hV : IsOpen V)
    (hne : (C ∩ V).Nonempty) : (C ∩ V).Infinite := by
  obtain ⟨q₀, hq₀C, hq₀V⟩ := hne
  obtain ⟨q₁, hq₁V, hq₁_reg⟩ :=
    mem_closure_iff.1 ((isPureDimComplexAnalyticSetIn_iff.1 hC).2 hq₀C) V hV hq₀V
  obtain ⟨hq₁C, W₁, _, hq₁W₁, _, hsubm₁⟩ := mem_complexAnalyticRegLocus_iff.1 hq₁_reg
  rw [isMAnalyticSubmanifold_model_refl_iff] at hsubm₁
  have hsubm := hsubm₁.inter hV ⟨q₁, ⟨hq₁C, hq₁W₁⟩, hq₁V⟩
  obtain ⟨e, hq₁e, he⟩ := hsubm.exists_isAnalyticChart q₁ ⟨⟨hq₁C, hq₁W₁⟩, hq₁V⟩
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhds_iff.1 <|
    (he.eventually_symm_firstCoords_mem hq₁e ⟨⟨hq₁C, hq₁W₁⟩, hq₁V⟩).and <|
      (firstCoords ℂ 1 N).continuous.continuousAt.preimage_mem_nhds <|
        e.open_target.mem_nhds <| by
          rw [he.firstCoords_firstCoords_apply hq₁e ⟨⟨hq₁C, hq₁W₁⟩, hq₁V⟩]
          exact e.map_source hq₁e
  let seq (n : ℕ) : Fin N → ℂ := e.symm (firstCoords ℂ 1 N
    (firstCoords ℂ N 1 (e q₁) + fun _ ↦ ((δ / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)))
  have hseq_ball (n : ℕ) : firstCoords ℂ N 1 (e q₁) +
      (fun _ : Fin 1 ↦ ((δ / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)) ∈
      ball (firstCoords ℂ N 1 (e q₁)) δ := by
    rw [mem_ball, dist_pi_lt_iff hδ]; intro _
    rw [Pi.add_apply, dist_self_add_left, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hδ).le,
      show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact (div_le_self (half_pos hδ).le (by exact_mod_cast Nat.succ_pos n)).trans_lt
      (half_lt_self hδ)
  refine Set.infinite_of_injective_forall_mem (fun n₁ n₂ h_eq ↦ ?_)
    (fun n ↦ ⟨(hδ_mem (hseq_ball n)).1.2.1.1, (hδ_mem (hseq_ball n)).1.2.2⟩)
  have h1 (n : ℕ) : firstCoords ℂ N 1 (e (seq n)) =
      firstCoords ℂ N 1 (e q₁) + fun _ ↦ ((δ / 2 : ℝ) : ℂ) / ((n : ℂ) + 1) := by
    dsimp only [seq]
    rw [e.right_inv (hδ_mem (hseq_ball n)).2, firstCoords_firstCoords_of_le hsubm.le]
  have h0 := add_left_cancel <| congrArg (fun u : Fin 1 → ℂ ↦ u 0)
    ((h1 n₁).symm.trans ((congrArg (fun y ↦ firstCoords ℂ N 1 (e y)) h_eq).trans (h1 n₂)))
  exact Nat.cast_injective (add_right_cancel (inv_injective (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (half_pos hδ).ne') (by simpa only [div_eq_mul_inv] using h0))))

private lemma exists_weierstrass_one_descent {N : ℕ} {C U : Set (Fin N → ℂ)}
    (hC : IsPureDimComplexAnalyticSetIn (.refl ℂ (Fin N → ℂ)) 1 C U) {p : Fin N → ℂ} :
    ∀ {m c : ℕ}, 1 ≤ m →
      ∀ (L : (Fin (c + m) → ℂ) ≃L[ℂ] Fin N → ℂ) (Z : Set (Fin (c + m) → ℂ))
        (B : Set (Fin m → ℂ)) (w₀ : Fin c → ℂ) (R : Fin c → ℝ),
        IsWeierstrassBounded c m Z B w₀ R → L '' weierstrassCylinder c m B w₀ R ⊆ U →
        L '' Z = C ∩ (L '' weierstrassCylinder c m B w₀ R) → ∀ v₀ ∈ Z, L v₀ = p →
        ∃ (c' : ℕ) (L' : (Fin (c' + 1) → ℂ) ≃L[ℂ] Fin N → ℂ) (Z' : Set (Fin (c' + 1) → ℂ))
          (B' : Set (Fin 1 → ℂ)) (w₀' : Fin c' → ℂ) (R' : Fin c' → ℝ),
          IsWeierstrassBounded c' 1 Z' B' w₀' R' ∧
          L' '' weierstrassCylinder c' 1 B' w₀' R' ⊆ U ∧
          L' '' Z' = C ∩ (L' '' weierstrassCylinder c' 1 B' w₀' R') ∧ ∃ v₀' ∈ Z', L' v₀' = p
  | 0, _, hm, _, _, _, _, _, _, _, _, _, _, _ => absurd hm (by omega)
  | m' + 1, c, _, L, Z, B, w₀, R, hZ, hL_sub, hL_eq, v₀, hv₀, hLv₀ => by
    by_cases hm' : m' = 0
    · subst hm'; exact ⟨c, L, Z, B, w₀, R, hZ, hL_sub, hL_eq, v₀, hv₀, hLv₀⟩
    · have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero hm'
      have hnot : baseCoords c (m' + 1) v₀ ∉ interior (baseCoords c (m' + 1) '' Z) := by
        intro hu₀_int
        obtain ⟨ρ, Δ, _, _, _, hΔ_an, _, hreg⟩ :=
          hZ.exists_open_base_smooth_sheet_discriminant hu₀_int
        let V₀ : Set (Fin (c + (m' + 1)) → ℂ) := {v ∈ weierstrassCylinder c (m' + 1) B w₀ R |
          baseCoords c (m' + 1) v ∈ ball (baseCoords c (m' + 1) v₀) ρ ∧
            Δ (baseCoords c (m' + 1) v) ≠ 0}
        have hW₀_open : IsOpen (L '' V₀) := L.toHomeomorph.isOpenMap V₀ <| isOpen_iff_mem_nhds.2
          fun v ⟨hv_c, hv_b, hv_nz⟩ ↦ inter_mem
            ((isOpen_weierstrassCylinder hZ.isOpen_base).mem_nhds hv_c) <|
            inter_mem ((continuous_baseCoords c (m' + 1)).continuousAt.preimage_mem_nhds
              (isOpen_ball.mem_nhds hv_b)) <| ((hΔ_an _ hv_b).comp_of_eq
                (analyticAt_baseCoords c (m' + 1) v) rfl).continuousAt.eventually_ne hv_nz
        have h1 : Z ∩ V₀ = {v ∈ Z | baseCoords c (m' + 1) v ∈ ball _ ρ ∧ Δ _ ≠ 0} :=
          Set.ext fun v ↦ ⟨fun ⟨h, _, h'⟩ ↦ ⟨h, h'⟩,
            fun ⟨h, h'⟩ ↦ ⟨h, hZ.subset_weierstrassCylinder h, h'⟩⟩
        have hCW₀ : C ∩ (L '' V₀) = L '' (Z ∩ V₀) := by
          rw [Set.image_inter L.injective, hL_eq, inter_assoc,
            inter_eq_right.2 (image_mono (show V₀ ⊆ _ from fun _ hv ↦ hv.1))]
        have hsubm₀ : IsAnalyticSubmanifold (m' + 1) (C ∩ (L '' V₀)) :=
          (hCW₀.trans (congrArg _ h1)) ▸ hreg.image_continuousLinearEquiv L
        obtain ⟨q₀, hq₀⟩ := hsubm₀.nonempty
        obtain ⟨q₁, hq₁W₀, hq₁_reg⟩ := mem_closure_iff.1
          ((isPureDimComplexAnalyticSetIn_iff.1 hC).2 hq₀.1) (L '' V₀) hW₀_open hq₀.2
        obtain ⟨hq₁C, W₁, hW₁_open, hq₁W₁, _, hsubm₁⟩ := mem_complexAnalyticRegLocus_iff.1 hq₁_reg
        rw [isMAnalyticSubmanifold_model_refl_iff] at hsubm₁
        have hdim := (hsubm₀.inter hW₁_open ⟨q₁, ⟨hq₁C, hq₁W₀⟩, hq₁W₁⟩).dim_eq
          (by rw [inter_right_comm]; exact hsubm₁.inter hW₀_open ⟨q₁, ⟨hq₁C, hq₁W₁⟩, hq₁W₀⟩)
        omega
      obtain ⟨L_base, U₀, B', w₀', R', _, hu₀U₀, _, hcyl_eq, hZ'⟩ :=
        hZ.exists_step_of_notMem_interior (hZ.baseCoords_mem hv₀) hnot
      let E_eqv := liftBaseEquiv c m' L_base; let L' := E_eqv.trans L
      let Z' : Set (Fin ((c + 1) + m') → ℂ) := E_eqv ⁻¹' (Z ∩ {v | baseCoords c (m' + 1) v ∈ U₀})
      let A := {v ∈ weierstrassCylinder c (m' + 1) B w₀ R | baseCoords c (m' + 1) v ∈ U₀}
      have hZA : Z ∩ {v | baseCoords c (m' + 1) v ∈ U₀} = Z ∩ A := Set.ext fun v ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hZ.subset_weierstrassCylinder h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      exact exists_weierstrass_one_descent hC hm'_pos L' Z' B' w₀' R' hZ'
        (by rw [show (L' : _ → _) = ⇑L ∘ ⇑E_eqv from rfl, Set.image_comp, hcyl_eq]
            rintro _ ⟨v, hv, rfl⟩; exact hL_sub ⟨v, hv.1, rfl⟩)
        (by rw [show (L' : _ → _) = ⇑L ∘ ⇑E_eqv from rfl, Set.image_comp, Set.image_comp,
              Set.image_preimage_eq _ E_eqv.surjective, hZA, hcyl_eq, Set.image_inter L.injective,
              hL_eq, inter_assoc, inter_eq_right.2 (image_mono (show A ⊆ _ from fun _ h ↦ h.1))])
        (E_eqv.symm v₀) (by simpa [Z', E_eqv.apply_symm_apply] using ⟨hv₀, hu₀U₀⟩)
        (by simp [L', hLv₀])

private lemma exists_weierstrass_one_of_isPureDim_one {N : ℕ} {C U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hC : IsPureDimComplexAnalyticSetIn (.refl ℂ (Fin N → ℂ)) 1 C U)
    {p : Fin N → ℂ} (hp : p ∈ C) :
    ∃ (c : ℕ) (L : (Fin (c + 1) → ℂ) ≃L[ℂ] Fin N → ℂ) (Z : Set (Fin (c + 1) → ℂ))
      (u₀ : Fin 1 → ℂ) (r : ℝ) (w_p : Fin c → ℂ) (R₁ : Fin c → ℝ),
      0 < r ∧ (∀ q, 0 < R₁ q) ∧ L ((splitCoords c 1).symm (w_p, u₀)) = p ∧
      L '' weierstrassCylinder c 1 (Metric.ball u₀ r) w_p R₁ ⊆ U ∧
      L '' Z = C ∩ (L '' weierstrassCylinder c 1 (Metric.ball u₀ r) w_p R₁) ∧
      IsWeierstrassBounded c 1 Z (Metric.ball u₀ r) w_p R₁ ∧
      u₀ ∈ interior (baseCoords c 1 '' Z) ∧
      ∀ q : Fin c, ∃ (d' : ℕ) (_ : 0 < d') (b : Fin d' → (Fin 1 → ℂ) → ℂ),
        (∀ k, AnalyticOnNhd ℂ (b k) (Metric.ball u₀ r)) ∧
        (TauCeti.Polynomial.monicOfCoeff (fun k ↦ b k u₀) =
          (Polynomial.X - Polynomial.C (w_p q)) ^ d') ∧
        (∀ u ∈ Metric.ball u₀ r, ∀ w, (TauCeti.Polynomial.monicOfCoeff fun k ↦ b k u).eval w = 0 →
          w ∈ Metric.closedBall (w_p q) (R₁ q / 2)) ∧
        (∀ v ∈ Z, (TauCeti.Polynomial.monicOfCoeff fun k ↦ b k (baseCoords c 1 v)).eval
          (fiberCoords c 1 v q) = 0) := by
  have hC_an : IsComplexAnalyticSetIn C U :=
    isMComplexAnalyticSetIn_model_iff.1 (isPureDimComplexAnalyticSetIn_iff.1 hC).1
  have hN : 1 ≤ N :=
    let ⟨_, _, hq₁⟩ := mem_closure_iff.1 ((isPureDimComplexAnalyticSetIn_iff.1 hC).2 hp) U hU
      ((isComplexAnalyticSetIn_iff.1 hC_an).1 hp)
    let ⟨_, _, _, _, _, hsubm₁⟩ := mem_complexAnalyticRegLocus_iff.1 hq₁
    (isMAnalyticSubmanifold_model_refl_iff.1 hsubm₁).le
  let L₀ : (Fin (0 + N) → ℂ) ≃L[ℂ] Fin N → ℂ := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i ↦ proj (Fin.natAdd 0 i))
    (ContinuousLinearMap.pi fun j ↦ proj (Fin.cast (zero_add N) j))
    (fun _ ↦ funext fun _ ↦ by simp) (fun _ ↦ funext fun _ ↦ by simp)
  have hL₀_coe : (L₀ : (Fin (0 + N) → ℂ) → Fin N → ℂ) = baseCoords 0 N :=
    funext fun v ↦ funext fun i ↦ (baseCoords_apply 0 N v i).symm
  have hL₀_eq : L₀ '' (baseCoords 0 N ⁻¹' C) =
      C ∩ (L₀ '' weierstrassCylinder 0 N U Fin.elim0 Fin.elim0) := by
    rw [← hL₀_coe, Set.image_preimage_eq _ L₀.surjective]; ext y
    simp only [mem_inter_iff, mem_image, mem_weierstrassCylinder]
    exact ⟨fun hy ↦ ⟨hy, L₀.symm y, ⟨by rw [← hL₀_coe, L₀.apply_symm_apply]; exact
      (isComplexAnalyticSetIn_iff.1 hC_an).1 hy, fun q ↦ q.elim0⟩, L₀.apply_symm_apply y⟩, (·.1)⟩
  obtain ⟨c, L, Z, _, _, _, hZ, hL_sub, hL_eq, v₀, hv₀, hLv₀⟩ :=
    exists_weierstrass_one_descent hC hN L₀ (baseCoords 0 N ⁻¹' C) U Fin.elim0 Fin.elim0
      (isWeierstrassBounded_zero hU hC_an)
      (by rintro _ ⟨v, hv, rfl⟩; simpa only [hL₀_coe] using (mem_weierstrassCylinder.1 hv).1)
      hL₀_eq (L₀.symm p) (by simpa [← hL₀_coe] using hp) (L₀.apply_symm_apply p)
  obtain ⟨r, R₁, hr, _, hR₁_pos, hcyl_sub, hZ_loc, hmonic⟩ := hZ.exists_localized_at_mem hv₀
  set u₀ := baseCoords c 1 v₀; set w_p := fiberCoords c 1 v₀
  let Cyl_loc := weierstrassCylinder c 1 (ball u₀ r) w_p R₁; let Z_loc := Z ∩ Cyl_loc
  have hL_eq_loc : L '' Z_loc = C ∩ (L '' Cyl_loc) := by
    rw [Set.image_inter L.injective, hL_eq, inter_assoc, inter_eq_right.2 (image_mono hcyl_sub)]
  have hu₀_int : u₀ ∈ interior (baseCoords c 1 '' Z_loc) := by
    by_contra hnot
    obtain ⟨L_base, U₀, _, _, _, hU₀_open, hu₀U₀, _, hcyl_eq, hZ'⟩ :=
      hZ_loc.exists_step_of_notMem_interior (mem_ball_self hr) hnot
    let E_eqv := liftBaseEquiv c 0 L_base
    let Z' : Set (Fin ((c + 1) + 0) → ℂ) := E_eqv ⁻¹' {v ∈ Z_loc | baseCoords c 1 v ∈ U₀}
    let V₀ : Set (Fin (c + 1) → ℂ) := {v ∈ Cyl_loc | baseCoords c 1 v ∈ U₀}
    have hZ'_fin : Z'.Finite := ((hZ'.finite_fiber 0).image
        (fun w ↦ (splitCoords (c + 1) 0).symm (w, 0))).subset fun y hy ↦
      have hy_eq := splitCoords_symm_eq (c := c + 1) (m := 0) rfl (Subsingleton.elim _ _)
      ⟨_, show _ ∈ Z' from hy_eq.symm ▸ hy, hy_eq⟩
    have hCV_eq : C ∩ (L '' V₀) = L '' (E_eqv '' Z') := by
      rw [Set.image_preimage_eq _ E_eqv.surjective, show {v ∈ Z_loc | baseCoords c 1 v ∈ U₀} =
          Z_loc ∩ V₀ from Set.ext fun v ↦ ⟨fun ⟨h1, h2⟩ ↦
            ⟨h1, hZ_loc.subset_weierstrassCylinder h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩,
        Set.image_inter L.injective, hL_eq_loc, inter_assoc,
        inter_eq_right.2 (image_mono (show V₀ ⊆ Cyl_loc from fun _ hv ↦ hv.1))]
    exact infinite_inter_open_of_isPureDim_one hC (L.toHomeomorph.isOpenMap V₀
        ((isOpen_weierstrassCylinder isOpen_ball).inter
          (hU₀_open.preimage (continuous_baseCoords c 1))))
      ⟨p, hp, v₀, ⟨mem_weierstrassCylinder.2 ⟨mem_ball_self hr,
        fun q ↦ mem_ball_self (hR₁_pos q)⟩, hu₀U₀⟩, hLv₀⟩ (hCV_eq ▸ (hZ'_fin.image _).image _)
  exact ⟨c, L, Z_loc, u₀, r, w_p, R₁, hr, hR₁_pos, by rw [splitCoords_symm_eq rfl rfl, hLv₀],
    (image_mono hcyl_sub).trans hL_sub, hL_eq_loc, hZ_loc, hu₀_int, hmonic⟩

private lemma forall_mem_Z_of_exists_mem_Z
    {N c : ℕ} {C U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hC : IsPureDimComplexAnalyticSetIn (.refl ℂ (Fin N → ℂ)) 1 C U)
    (L : (Fin (c + 1) → ℂ) ≃L[ℂ] Fin N → ℂ)
    {Z : Set (Fin (c + 1) → ℂ)} {u₀ : Fin 1 → ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    {w_p : Fin c → ℂ} {R₁ : Fin c → ℝ}
    (hL_sub : L '' weierstrassCylinder c 1 (Metric.ball u₀ r₁) w_p R₁ ⊆ U)
    (hL_eq : L '' Z = C ∩ (L '' weierstrassCylinder c 1 (Metric.ball u₀ r₁) w_p R₁))
    {d' : Fin c → ℕ} {b : ∀ q, Fin (d' q) → (Fin 1 → ℂ) → ℂ}
    (hb_van : ∀ q, ∀ v ∈ Z,
      (monicOfCoeff fun k ↦ b q k (baseCoords c 1 v)).eval (fiberCoords c 1 v q) = 0)
    {e : Fin c → ℕ} {F : ∀ q, Fin (e q) → ℂ → ℂ} {μ : ∀ q, Fin (e q) → ℕ}
    (hF_an : ∀ q j, AnalyticOnNhd ℂ (F q j) {ζ : ℂ | ζ.re < Real.log r₁})
    (hF_inj : ∀ q, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}, Injective (fun j ↦ F q j ζ))
    (hF_fac : ∀ q, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
      monicOfCoeff (fun k ↦ b q k (u₀ + fun _ ↦ Complex.exp ζ)) =
        ∏ j : Fin (e q), (X - Polynomial.C (F q j ζ)) ^ μ q j)
    (j₀ : ∀ q : Fin c, Fin (e q))
    (hF_ball : ∀ q, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
      F q (j₀ q) ζ ∈ Metric.ball (w_p q) (R₁ q))
    (h_ex : ∃ ζ₀ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
      (splitCoords c 1).symm ((fun q ↦ F q (j₀ q) ζ₀), u₀ + fun _ ↦ Complex.exp ζ₀) ∈ Z) :
    ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
      (splitCoords c 1).symm ((fun q ↦ F q (j₀ q) ζ), u₀ + fun _ ↦ Complex.exp ζ) ∈ Z := by
  classical
  let H : Set ℂ := {ζ : ℂ | ζ.re < Real.log r₁}
  have hH_open : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  let Ψ (ζ : ℂ) : Fin (c + 1) → ℂ :=
    (splitCoords c 1).symm ((fun q ↦ F q (j₀ q) ζ), u₀ + fun _ ↦ Complex.exp ζ)
  have hΨ_cyl {ζ : ℂ} (hζ : ζ ∈ H) : Ψ ζ ∈ weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁ := by
    rw [mem_weierstrassCylinder, baseCoords_splitCoords_symm, fiberCoords_splitCoords_symm]
    exact ⟨add_exp_mem_ball hr₁ hζ, fun q ↦ hF_ball q ζ hζ⟩
  have hΨ_Z_iff {ζ : ℂ} (hζ : ζ ∈ H) : Ψ ζ ∈ Z ↔ L (Ψ ζ) ∈ C := by
    rw [← L.injective.mem_set_image, hL_eq]; exact ⟨(·.1), fun h ↦ ⟨h, Ψ ζ, hΨ_cyl hζ, rfl⟩⟩
  have hLΨ_an : AnalyticOnNhd ℂ (fun ζ ↦ L (Ψ ζ)) H := fun ζ hζ ↦
    (L.analyticAt _).comp <| ((splitCoords c 1).symm.analyticAt _).comp <|
      (AnalyticAt.pi fun q ↦ hF_an q (j₀ q) ζ hζ).prod <|
        analyticAt_const.add (AnalyticAt.pi fun _ ↦ analyticAt_cexp)
  have hS_out_open : IsOpen {ζ ∈ H | Ψ ζ ∉ Z} := isOpen_iff_mem_nhds.2 fun ζ₁ ⟨hζ₁H, hζ₁nZ⟩ ↦ by
    filter_upwards [hH_open.mem_nhds hζ₁H, (hLΨ_an ζ₁ hζ₁H).continuousAt.preimage_mem_nhds
      (((isPureDimComplexAnalyticSetIn_iff.1 hC).1.isOpen_sdiff hU).mem_nhds
        ⟨hL_sub ⟨Ψ ζ₁, hΨ_cyl hζ₁H, rfl⟩, fun h ↦ hζ₁nZ ((hΨ_Z_iff hζ₁H).2 h)⟩)]
      with ζ hζH hUC; exact ⟨hζH, fun hZ ↦ hUC.2 ((hΨ_Z_iff hζH).1 hZ)⟩
  have hS_in_open : IsOpen {ζ ∈ H | Ψ ζ ∈ Z} := isOpen_iff_mem_nhds.2 fun ζ₁ ⟨hζ₁H, hζ₁Z⟩ ↦ by
    let q₁ : Fin N → ℂ := L (Ψ ζ₁); have hq₁C : q₁ ∈ C := (hΨ_Z_iff hζ₁H).1 hζ₁Z
    have hq₁U : q₁ ∈ U := hL_sub ⟨Ψ ζ₁, hΨ_cyl hζ₁H, rfl⟩
    obtain ⟨V, hV_nhd, -, m, f, hf_an, hCV⟩ := ((isComplexAnalyticSetIn_iff.1
      (isMComplexAnalyticSetIn_model_iff.1 (isPureDimComplexAnalyticSetIn_iff.1 hC).1)).2
        q₁ hq₁U).exists_subset (hU.mem_nhds hq₁U)
    obtain ⟨η, hη, hη_sep, hη_ball⟩ : ∃ η > 0,
        (∀ (q : Fin c) (j : Fin (e q)), j ≠ j₀ q → 2 * η < dist (F q j ζ₁) (F q (j₀ q) ζ₁)) ∧
        (∀ q : Fin c, η < R₁ q - dist (F q (j₀ q) ζ₁) (w_p q)) :=
      (eventually_mem_nhdsWithin.and <| nhdsWithin_le_nhds <| (eventually_all.2 fun q ↦
        eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun hj : j ≠ j₀ q ↦
          (eventually_lt_nhds (half_pos (dist_pos.2 ((hF_inj q ζ₁ hζ₁H).ne hj)))).mono
            fun _ _ ↦ by linarith).and <| eventually_all.2 fun q ↦
        eventually_lt_nhds (sub_pos.2 (mem_ball.1 (hF_ball q ζ₁ hζ₁H)))).exists (f := 𝓝[>] 0)
    let g₀ (u : Fin 1 → ℂ) : ℂ := (u 0 - u₀ 0) / Complex.exp ζ₁
    have hg₀_one : g₀ (u₀ + fun _ ↦ Complex.exp ζ₁) = 1 :=
      by dsimp [g₀]; rw [add_sub_cancel_left, div_self (Complex.exp_ne_zero _)]
    let ζ_of (u : Fin 1 → ℂ) : ℂ := ζ₁ + Complex.log (g₀ u)
    have hg₀_cont : ContinuousAt g₀ (u₀ + fun _ ↦ Complex.exp ζ₁) :=
      (((continuous_apply 0).sub continuous_const).div_const _).continuousAt
    have hζ_of_cont : ContinuousAt ζ_of (u₀ + fun _ ↦ Complex.exp ζ₁) := continuousAt_const.add
      ((Complex.differentiableAt_log (hg₀_one ▸ Complex.one_mem_slitPlane)).continuousAt.comp
        hg₀_cont)
    obtain ⟨δ, hδ, hδ_props⟩ := Metric.mem_nhds_iff.1 <|
      (isOpen_ball.eventually_mem (mem_ball_self one_pos)).and <|
        (hH_open.eventually_mem hζ₁H).and <|
          (((hLΨ_an ζ₁ hζ₁H).continuousAt.eventually (isOpen_interior.mem_nhds
            (mem_interior_iff_mem_nhds.2 hV_nhd))).and <| eventually_all.2 fun q ↦
              eventually_all.2 fun j ↦ (hF_an q j ζ₁ hζ₁H).continuousAt.eventually
                (ball_mem_nhds _ hη))
    obtain ⟨ε, hε, hε_props⟩ := Metric.mem_nhds_iff.1 <|
      (isOpen_ball.eventually_mem (add_exp_mem_ball hr₁ hζ₁H)).and <|
        ((hζ_of_cont.eventually (ball_mem_nhds _ hδ)).mono fun _ h ↦ by
          rwa [show ζ_of (u₀ + fun _ ↦ Complex.exp ζ₁) = ζ₁ by
            simp [ζ_of, hg₀_one]] at h).and
          (hg₀_cont.eventually_ne (hg₀_one ▸ one_ne_zero))
    let O := weierstrassCylinder c 1 (ball (u₀ + fun _ ↦ Complex.exp ζ₁) ε)
      (fun q ↦ F q (j₀ q) ζ₁) (fun _ ↦ η)
    have hO_cyl : O ⊆ weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁ := fun v hv ↦
      have ⟨hu, hw⟩ := mem_weierstrassCylinder.1 hv
      mem_weierstrassCylinder.2 ⟨(hε_props hu).1, fun q ↦ mem_ball.2 <| by
        linarith [mem_ball.1 (hw q), hη_ball q,
          dist_triangle (fiberCoords c 1 v q) (F q (j₀ q) ζ₁) (w_p q)]⟩
    have hOZ {v} (hvO : v ∈ O) (hLC : L v ∈ C) : v ∈ Z :=
      L.injective.mem_set_image.1 (hL_eq ▸ ⟨hLC, v, hO_cyl hvO, rfl⟩)
    have hZO_eq {v : Fin (c + 1) → ℂ} (hvZ : v ∈ Z) (hvO : v ∈ O) :
        v = Ψ (ζ_of (baseCoords c 1 v)) ∧ ζ_of (baseCoords c 1 v) ∈ ball ζ₁ δ := by
      obtain ⟨hvO₁, hvO₂⟩ := mem_weierstrassCylinder.1 hvO
      set u := baseCoords c 1 v; set ζ := ζ_of u; have hζ_b : ζ ∈ ball ζ₁ δ := (hε_props hvO₁).2.1
      have hu_eq : u₀ + (fun _ : Fin 1 ↦ Complex.exp ζ) = u := funext fun i ↦ by
        rw [Subsingleton.elim i 0, Pi.add_apply]; dsimp only [ζ, ζ_of, g₀]
        rw [Complex.exp_add, Complex.exp_log (hε_props hvO₁).2.2,
          mul_div_cancel₀ _ (Complex.exp_ne_zero ζ₁), add_sub_cancel]
      refine ⟨(splitCoords c 1).injective ?_, hζ_b⟩
      rw [splitCoords_apply, ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext (funext fun q ↦ ?_) hu_eq.symm
      have hev := hb_van q v hvZ; change (monicOfCoeff fun k ↦ b q k u).eval _ = 0 at hev
      rw [← hu_eq, hF_fac q ζ (hδ_props hζ_b).2.1] at hev
      obtain ⟨j, hj_eq⟩ := exists_eq_of_eval_prod_X_sub_C_pow hev
      have hj_j₀ : j = j₀ q := by_contra fun hne ↦ by
        linarith [hη_sep q j hne, mem_ball.1 ((hδ_props hζ_b).2.2.2 q j),
          (hj_eq ▸ mem_ball.1 (hvO₂ q) : dist (F q j ζ) (F q (j₀ q) ζ₁) < η),
          dist_triangle_left (F q j ζ₁) (F q (j₀ q) ζ₁) (F q j ζ)]
      exact hj_eq.trans (congrArg (fun j' ↦ F q j' ζ) hj_j₀)
    let O_C : Set (Fin N → ℂ) := (L '' O) ∩ interior V
    have hO_C_open : IsOpen O_C :=
      (L.toHomeomorph.isOpenMap O (isOpen_weierstrassCylinder isOpen_ball)).inter isOpen_interior
    have hq₁O_C : q₁ ∈ O_C := ⟨⟨Ψ ζ₁, mem_weierstrassCylinder.2
      ⟨by rw [baseCoords_splitCoords_symm]; exact mem_ball_self hε,
       fun q ↦ by rw [fiberCoords_splitCoords_symm]; exact mem_ball_self hη⟩, rfl⟩,
      mem_interior_iff_mem_nhds.2 hV_nhd⟩
    obtain ⟨q₂, hq₂O_C, hq₂_reg⟩ :=
      mem_closure_iff.1 ((isPureDimComplexAnalyticSetIn_iff.1 hC).2 hq₁C) O_C hO_C_open hq₁O_C
    obtain ⟨hq₂C, W₂, _, hq₂W₂, _, hsubm₂⟩ := mem_complexAnalyticRegLocus_iff.1 hq₂_reg
    rw [isMAnalyticSubmanifold_model_refl_iff] at hsubm₂
    obtain ⟨v₂, hv₂O, hv₂_eq⟩ := hq₂O_C.1
    obtain ⟨hv₂_Ψ, hζ₂_ball⟩ := hZO_eq (hOZ hv₂O (hv₂_eq.symm ▸ hq₂C)) hv₂O
    set ζ₂ : ℂ := ζ_of (baseCoords c 1 v₂)
    have hq₂M : q₂ ∈ (C ∩ W₂) ∩ O_C := ⟨⟨hq₂C, hq₂W₂⟩, hq₂O_C⟩
    obtain ⟨χ, hq₂χ, hχ⟩ := (hsubm₂.inter hO_C_open ⟨q₂, hq₂M⟩).exists_isAnalyticChart q₂ hq₂M
    let z₂ : ℂ := firstCoords ℂ N 1 (χ q₂) 0
    let σ (z : ℂ) : Fin N → ℂ := χ.symm (firstCoords ℂ 1 N fun _ ↦ z)
    have hσ_1N : (fun _ : Fin 1 ↦ z₂) = firstCoords ℂ N 1 (χ q₂) :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]
    have hσ_an : AnalyticAt ℂ σ z₂ := (hχ.analyticAt_symm_firstCoords hq₂χ hq₂M).comp_of_eq
      (AnalyticAt.pi fun _ ↦ analyticAt_id) hσ_1N
    have hσz₂ : σ z₂ = q₂ :=
      by dsimp only [σ]; rw [hσ_1N]; exact hχ.symm_firstCoords_firstCoords_apply hq₂χ hq₂M
    have hσ_ev : ∀ᶠ z in 𝓝 z₂,
        σ z ∈ (C ∩ W₂) ∩ O_C ∧ (firstCoords ℂ 1 N fun _ ↦ z) ∈ χ.target :=
      ((show Tendsto (fun z : ℂ ↦ (fun _ : Fin 1 ↦ z)) (𝓝 z₂) (𝓝 (firstCoords ℂ N 1 (χ q₂))) from
          hσ_1N ▸ continuousAt_pi.2 fun _ ↦ continuousAt_id).eventually
        ((hχ.eventually_symm_firstCoords_mem hq₂χ hq₂M).and <|
          (firstCoords ℂ 1 N).continuous.continuousAt.preimage_mem_nhds <| χ.open_target.mem_nhds
            (by rw [hχ.firstCoords_firstCoords_apply hq₂χ hq₂M]; exact χ.map_source hq₂χ))).mono
        fun _ hz ↦ ⟨hz.1.2, hz.2⟩
    obtain ⟨ρ₂, hρ₂, hρ₂_mem⟩ := Metric.mem_nhds_iff.1 hσ_ev
    let g (z : ℂ) : ℂ := baseCoords c 1 (L.symm (σ z)) 0
    have hg_an : AnalyticAt ℂ g z₂ := ((proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt
      _).comp <| (analyticAt_baseCoords c 1 _).comp ((L.symm.analyticAt _).comp hσ_an)
    have hg_not_const : ¬ (∀ᶠ z in 𝓝 z₂, g z = g z₂) := fun hconst ↦ by
      obtain ⟨z, ⟨hz_b, hz_eq⟩, hz_ne⟩ := (((Filter.Eventually.and (ball_mem_nhds z₂ hρ₂)
        hconst).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ({z₂}ᶜ : Set ℂ) ∈ 𝓝[≠] z₂)).exists
      have hσ_O_C := (hρ₂_mem hz_b).1; obtain ⟨v, hvO, hv_eq⟩ := hσ_O_C.2.1
      have hbase_eq : baseCoords c 1 v = baseCoords c 1 v₂ := funext fun i ↦ by
        rw [Subsingleton.elim i 0, ← L.symm_apply_eq.2 hv_eq.symm]
        dsimp only [g] at hz_eq; rw [hz_eq, hσz₂, ← hv₂_eq, L.symm_apply_apply]
      have hσ_eq : σ z = q₂ := hv_eq.symm.trans ((congrArg L <|
        (hZO_eq (hOZ hvO (hv_eq.symm ▸ hσ_O_C.1.1)) hvO).1.trans
          ((congrArg (fun u ↦ Ψ (ζ_of u)) hbase_eq).trans hv₂_Ψ.symm)).trans hv₂_eq)
      have h1 : firstCoords ℂ N 1 (χ (σ z)) = fun _ ↦ z := by
        dsimp only [σ]; rw [χ.right_inv (hρ₂_mem hz_b).2, firstCoords_firstCoords_of_le hsubm₂.le]
      exact hz_ne <| congrFun (h1.symm.trans
        ((congrArg (fun y ↦ firstCoords ℂ N 1 (χ y)) hσ_eq).trans hσ_1N.symm)) 0
    have himg_nhd : g '' ball z₂ ρ₂ ∈ 𝓝 (g z₂) :=
      (hg_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hg_not_const)
        (image_mem_map (ball_mem_nhds z₂ hρ₂))
    have hval_exp : u₀ 0 + Complex.exp ζ₂ = g z₂ := by
      dsimp only [g]; rw [hσz₂, hv₂_eq.symm.trans (congrArg L hv₂_Ψ), L.symm_apply_apply,
        baseCoords_splitCoords_symm]; rfl
    have hev_C : ∀ᶠ ζ in 𝓝 ζ₂, L (Ψ ζ) ∈ C := by
      filter_upwards [isOpen_ball.mem_nhds hζ₂_ball,
        (continuousAt_const.add Complex.continuous_exp.continuousAt).preimage_mem_nhds
          (hval_exp ▸ himg_nhd)] with ζ hζ_b ⟨z, hz_b, hz_g⟩
      have hσ_mem := (hρ₂_mem hz_b).1; obtain ⟨v, hvO, hv_eq⟩ := hσ_mem.2.1
      have hbase_v : baseCoords c 1 v = u₀ + fun _ ↦ Complex.exp ζ := funext fun i ↦ by
        rw [Subsingleton.elim i 0, Pi.add_apply]
        change g z = u₀ 0 + Complex.exp ζ at hz_g; dsimp only [g] at hz_g
        rwa [L.symm_apply_eq.2 hv_eq.symm] at hz_g
      have him : |(ζ - ζ₁).im| < Real.pi := (Complex.abs_im_le_norm _).trans_lt <|
        (dist_eq_norm ζ ζ₁ ▸ mem_ball.1 (hδ_props hζ_b).1).trans (by linarith [Real.two_le_pi])
      have hζ_eq : ζ_of (baseCoords c 1 v) = ζ := by
        rw [hbase_v]; dsimp only [ζ_of, g₀, Pi.add_apply]
        rw [add_sub_cancel_left, ← Complex.exp_sub,
          Complex.log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le]; ring
      rw [← (hZO_eq (hOZ hvO (hv_eq.symm ▸ hσ_mem.1.1)) hvO).1.trans (congrArg Ψ hζ_eq), hv_eq]
      exact hσ_mem.1.1
    have hzero_ball (i : Fin m) : ∀ ζ ∈ ball ζ₁ δ, f i (L (Ψ ζ)) = 0 := fun ζ hζ ↦
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun ζ' hζ' ↦ (hf_an i _ (interior_subset (hδ_props hζ').2.2.1)).comp_of_eq
          (hLΨ_an ζ' (hδ_props hζ').2.1) rfl) (convex_ball ζ₁ δ).isPreconnected hζ₂_ball (by
          filter_upwards [isOpen_ball.mem_nhds hζ₂_ball, hev_C] with ζ' hζ'_b hζ'_C
          exact (hCV.subset ⟨hζ'_C, interior_subset (hδ_props hζ'_b).2.2.1⟩).1 i) hζ
    refine mem_nhds_iff.2 ⟨ball ζ₁ δ, fun ζ hζ ↦ ⟨(hδ_props hζ).2.1, (hΨ_Z_iff
      (hδ_props hζ).2.1).2 (hCV.symm.subset ⟨fun i ↦ hzero_ball i ζ hζ,
        interior_subset (hδ_props hζ).2.2.1⟩).1⟩, isOpen_ball, mem_ball_self hδ⟩
  intro ζ hζ; by_contra hnot; obtain ⟨ζ₀, hζ₀H, hζ₀Z⟩ := h_ex
  obtain ⟨_, -, h1, h2⟩ := (convex_halfSpace_re_lt (Real.log r₁)).isPreconnected _ _ hS_in_open
    hS_out_open (fun x hx ↦ if h : Ψ x ∈ Z then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩)
    ⟨ζ₀, hζ₀H, hζ₀H, hζ₀Z⟩ ⟨ζ, hζ, hζ, hnot⟩
  exact h2.2 h1.2

private lemma tendsto_comp_nat_mul_log_of_eval_eq_zero {d K : ℕ} (hK : 0 < K) {r r₁ ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hρ_pow : ∀ s ∈ ball (0 : ℂ) ρ, ‖s‖ ^ K < r₁) {u₀ : Fin 1 → ℂ}
    {w₀ : ℂ} {M : ℝ} {b : Fin d → (Fin 1 → ℂ) → ℂ}
    (hb : ∀ k, AnalyticOnNhd ℂ (b k) (ball u₀ r))
    (hu₀ : monicOfCoeff (fun k ↦ b k u₀) = (X - Polynomial.C w₀) ^ d)
    (hM : ∀ u ∈ ball u₀ r, ∀ w, (monicOfCoeff fun k ↦ b k u).eval w = 0 → w ∈ closedBall w₀ M)
    {f : ℂ → ℂ} (hf : ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
      (monicOfCoeff fun k ↦ b k (u₀ + fun _ ↦ Complex.exp ζ)).eval (f ζ) = 0) :
    Tendsto (fun s ↦ f ((K : ℂ) * Complex.log s)) (𝓝[≠] 0) (𝓝 w₀) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hpow : Tendsto (fun s : ℂ ↦ u₀ + fun _ : Fin 1 ↦ s ^ K) (𝓝[≠] 0) (𝓝 u₀) :=
    ((continuousAt_const.add (continuousAt_pi.2 fun _ ↦ continuousAt_id.pow K)).tendsto.mono_right
      (le_of_eq (congrArg 𝓝 (funext fun _ ↦ by dsimp; rw [zero_pow hK.ne', add_zero])))).mono_left
      nhdsWithin_le_nhds
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds 0 hρ), hpow.eventually
    (eventually_roots_mem_ball_of_eq_X_sub_C_pow (fun k ↦ hb k u₀ (mem_ball_self hr)) hu₀
      ((isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun u hu w hw ↦ hM u hu w hw) hε)]
    with s ⟨hs_ne, hs_b⟩ hs_roots
  have hexp : s ^ K = Complex.exp ((K : ℂ) * Complex.log s) := by
    rw [Complex.exp_nat_mul, Complex.exp_log hs_ne]
  exact mem_ball.1 <| hs_roots _ <| hexp ▸ hf _ (nat_mul_log_re_lt hρ_pow ⟨hs_b, hs_ne⟩)

private lemma exists_puiseux_cylinder_of_weierstrass_one
    {N c : ℕ} (hc : 0 < c) {C U : Set (Fin N → ℂ)}
    (L : (Fin (c + 1) → ℂ) ≃L[ℂ] Fin N → ℂ) {Z : Set (Fin (c + 1) → ℂ)} {u₀ : Fin 1 → ℂ}
    {r : ℝ} (hr : 0 < r) {w_p : Fin c → ℂ} {R₁ : Fin c → ℝ} (hR₁_pos : ∀ q, 0 < R₁ q)
    (hL_sub : L '' weierstrassCylinder c 1 (ball u₀ r) w_p R₁ ⊆ U)
    (hL_eq : L '' Z = C ∩ (L '' weierstrassCylinder c 1 (ball u₀ r) w_p R₁))
    (hZ : IsWeierstrassBounded c 1 Z (ball u₀ r) w_p R₁)
    (hu₀_int : u₀ ∈ interior (baseCoords c 1 '' Z))
    {d' : Fin c → ℕ} (hd' : ∀ q, 0 < d' q) {b : ∀ q, Fin (d' q) → (Fin 1 → ℂ) → ℂ}
    (hb_an : ∀ q k, AnalyticOnNhd ℂ (b q k) (ball u₀ r))
    (hb_root : ∀ q, ∀ u ∈ ball u₀ r, ∀ w,
      (monicOfCoeff fun k ↦ b q k u).eval w = 0 → w ∈ closedBall (w_p q) (R₁ q / 2)) :
    ∃ (r₁ : ℝ) (_ : 0 < r₁) (e : Fin c → ℕ) (μ : ∀ q, Fin (e q) → ℕ)
      (σ : ∀ q, Equiv.Perm (Fin (e q))) (F : ∀ q, Fin (e q) → ℂ → ℂ),
      (∀ q j, 0 < μ q j) ∧
      (∀ q j, AnalyticOnNhd ℂ (F q j) {ζ : ℂ | ζ.re < Real.log r₁}) ∧
      (∀ q, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}, Injective (fun j ↦ F q j ζ)) ∧
      (∀ q, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
        monicOfCoeff (fun k ↦ b q k (u₀ + fun _ ↦ Complex.exp ζ)) =
          ∏ j : Fin (e q), (X - Polynomial.C (F q j ζ)) ^ μ q j) ∧
      (∀ q j, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁},
        F q j (ζ + 2 * Real.pi * Complex.I) = F q (σ q j) ζ) ∧
      (∀ q j, ∀ ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}, F q j ζ ∈ ball (w_p q) (R₁ q)) ∧
      weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁ ⊆
        weierstrassCylinder c 1 (ball u₀ r) w_p R₁ ∧
      L '' weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁ ⊆ U ∧
      L '' (Z ∩ weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁) =
        C ∩ (L '' weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁) ∧
      (∃ v₁ ∈ Z ∩ weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁,
        baseCoords c 1 v₁ = u₀ + fun _ ↦ Complex.exp ((Real.log (r₁ / 2) : ℝ) : ℂ)) := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu₀_int)
  choose r_sep hr_sep hr_sep_le hsep_q using fun q : Fin c ↦
    exists_separable_on_punctured_ball (a := fun k z ↦ b q k (u₀ + fun _ ↦ z)) hr (hd' q)
      fun k z hz ↦ (hb_an q k (u₀ + fun _ ↦ z) (by
        rw [mem_ball, dist_pi_lt_iff hr]; intro _; simpa using mem_ball_zero_iff.1 hz)).comp_of_eq
        (analyticAt_const.add (AnalyticAt.pi fun _ ↦ analyticAt_id)) rfl
  have hne : (Finset.univ : Finset (Fin c)).Nonempty := ⟨⟨0, hc⟩, Finset.mem_univ _⟩
  let r₁ : ℝ := min r₀ (Finset.univ.inf' hne r_sep)
  have hr₁ : 0 < r₁ := lt_min hr₀ ((Finset.lt_inf'_iff hne).2 fun q _ ↦ hr_sep q)
  have hr₁_sep (q : Fin c) : r₁ ≤ r_sep q :=
    (min_le_right _ _).trans (Finset.inf'_le r_sep (Finset.mem_univ q))
  have hr₁_le : r₁ ≤ r := (hr₁_sep ⟨0, hc⟩).trans ((hr_sep_le ⟨0, hc⟩).trans (half_le_self hr.le))
  choose e _ μ σ F hμ hF_an hF_inj hF_fac hF_shift using fun q : Fin c ↦
    exists_puiseux_branches_monicOfCoeff (a := fun k z ↦ b q k (u₀ + fun _ ↦ z))
      (z₀ := 0) hr₁ (hd' q) fun z₁ hz₁ ↦ by
      obtain ⟨e, he, μ, W₀, ψ, hμ, hW₀, hz₁W₀, _, hψ_an, hψ_inj, hfac⟩ :=
        hsep_q q z₁ ⟨ball_subset_ball (hr₁_sep q) hz₁.1, hz₁.2⟩
      exact ⟨e, he, μ, W₀ ∩ (ball 0 r₁ \ {0}), ψ, hμ,
        hW₀.inter (isOpen_ball.sdiff isClosed_singleton), ⟨hz₁W₀, hz₁⟩, inter_subset_right,
        fun j ↦ (hψ_an j).mono inter_subset_left,
        fun z hz ↦ hψ_inj z hz.1, fun z hz ↦ hfac z hz.1⟩
  have hF_fac' (q : Fin c) (ζ : ℂ) (hζ : ζ ∈ {ζ : ℂ | ζ.re < Real.log r₁}) :
      monicOfCoeff (fun k ↦ b q k (u₀ + fun _ ↦ Complex.exp ζ)) =
        ∏ j : Fin (e q), (X - Polynomial.C (F q j ζ)) ^ μ q j :=
    by simpa only [zero_add] using hF_fac q ζ hζ
  have hCyl₁_sub : weierstrassCylinder c 1 (ball u₀ r₁) w_p R₁ ⊆
      weierstrassCylinder c 1 (ball u₀ r) w_p R₁ := fun _ hv ↦ mem_weierstrassCylinder.2
    ⟨ball_subset_ball hr₁_le (mem_weierstrassCylinder.1 hv).1, (mem_weierstrassCylinder.1 hv).2⟩
  have hζ₀ : ((Real.log (r₁ / 2) : ℝ) : ℂ).re < Real.log r₁ :=
    by simpa only [Complex.ofReal_re] using Real.log_lt_log (half_pos hr₁) (half_lt_self hr₁)
  obtain ⟨v₁, hv₁Z, hv₁u⟩ :=
    hr₀_sub (ball_subset_ball (min_le_left _ _) (add_exp_mem_ball hr₁ hζ₀))
  refine ⟨r₁, hr₁, e, μ, σ, F, hμ, hF_an, hF_inj, hF_fac', hF_shift,
    fun q j ζ hζ ↦ closedBall_subset_ball (half_lt_self (hR₁_pos q)) (hb_root q _
      (ball_subset_ball hr₁_le (add_exp_mem_ball hr₁ hζ)) _
      (by rw [hF_fac' q ζ hζ]; exact eval_prod_X_sub_C_pow_self (fun j' ↦ F q j' ζ) (hμ q j))),
    hCyl₁_sub, (image_mono hCyl₁_sub).trans hL_sub,
    by rw [Set.image_inter L.injective, hL_eq, inter_assoc,
        inter_eq_right.2 (image_mono hCyl₁_sub)],
    v₁, ⟨hv₁Z, mem_weierstrassCylinder.2 ⟨hv₁u.symm ▸ add_exp_mem_ball hr₁ hζ₀, fun q ↦
      (mem_weierstrassCylinder.1 (hZ.subset_weierstrassCylinder hv₁Z)).2 q⟩⟩, hv₁u⟩

/-! ### 4. Local holomorphic curve parametrization of pure one-dimensional analytic sets -/

/-- Local holomorphic curve parametrization through an arbitrary point of a pure one-dimensional
complex-analytic set in `ℂ^N`: near any `p ∈ C`, there exists a holomorphic disc `γ : ball 0 ρ →
ℂ^N` centered at `γ 0 = p`, contained in `C`, and taking values distinct from `p` for `s ≠ 0`. -/
theorem exists_analyticOnNhd_curve_of_isPureDim_one
    {N n' : ℕ} {e : (Fin N → ℂ) ≃L[ℂ] Fin n' → ℂ} {C U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hC : IsPureDimComplexAnalyticSetIn e 1 C U)
    {p : Fin N → ℂ} (hp : p ∈ C) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (γ : ℂ → Fin N → ℂ),
      AnalyticOnNhd ℂ γ (Metric.ball 0 ρ) ∧ γ 0 = p ∧
      (∀ s ∈ Metric.ball 0 ρ, γ s ∈ C) ∧ ∀ s ∈ Metric.ball 0 ρ, s ≠ 0 → γ s ≠ p := by
  classical
  have hC' := hC.of_continuousLinearEquiv (.refl ℂ (Fin N → ℂ))
  obtain ⟨c, L, Z, u₀, r, w_p, R₁, hr, hR₁_pos, hLv₀, hL_sub, hL_eq, hZ, hu₀_int, hmonic⟩ :=
    exists_weierstrass_one_of_isPureDim_one hU hC' hp
  by_cases hc : c = 0
  · subst hc
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu₀_int)
    refine ⟨min r r₁, lt_min hr hr₁,
      fun s ↦ L ((splitCoords 0 1).symm (w_p, u₀ + fun _ ↦ s)), fun s _ ↦
        (L.analyticAt _).comp (((splitCoords 0 1).symm.analyticAt _).comp
          (analyticAt_const.prod (analyticAt_const.add (AnalyticAt.pi fun _ ↦ analyticAt_id)))),
      by dsimp only; rw [show u₀ + (fun _ : Fin 1 ↦ (0 : ℂ)) = u₀ from add_zero u₀, hLv₀],
      fun s hs ↦ ?_, fun s _ hs heq ↦ ?_⟩
    · obtain ⟨v, hvZ, hvu⟩ := hr₁_sub (a := u₀ + fun _ ↦ s) <| mem_ball.2 <|
        (dist_pi_lt_iff hr₁).2 fun _ ↦ by
          rw [Pi.add_apply, dist_eq_norm, add_sub_cancel_left]
          exact (mem_ball_zero_iff.1 hs).trans_le (min_le_right _ _)
      dsimp only; rw [splitCoords_symm_eq (Subsingleton.elim (fiberCoords 0 1 v) w_p) hvu]
      exact (hL_eq.subset ⟨v, hvZ, rfl⟩).1
    · rw [← hLv₀] at heq; exact hs <| by
        simpa using congrFun
          (congrArg Prod.snd ((splitCoords 0 1).symm.injective (L.injective heq))) 0
  · choose d' hd' b hb_an hb_u0 hb_root hb_van using hmonic
    obtain ⟨r₁, hr₁, e, μ, σ, F, hμ, hF_an, hF_inj, hF_fac, hF_shift, hF_ball,
        _, hL_sub₁, hL_eq₁, v₁, hv₁, hv₁_base⟩ := exists_puiseux_cylinder_of_weierstrass_one
      (Nat.pos_of_ne_zero hc) L hr hR₁_pos hL_sub hL_eq hZ hu₀_int hd' hb_an hb_root
    let H : Set ℂ := {ζ : ℂ | ζ.re < Real.log r₁}; let ζ₀ : ℂ := ((Real.log (r₁ / 2) : ℝ) : ℂ)
    have hζ₀ : ζ₀ ∈ H :=
      by simpa [H, ζ₀] using Real.log_lt_log (half_pos hr₁) (half_lt_self hr₁)
    choose j₀ hj₀ using fun q : Fin c ↦ exists_eq_of_eval_prod_X_sub_C_pow <| by
      have hev := hb_van q v₁ hv₁.1; rwa [hv₁_base, hF_fac q ζ₀ hζ₀] at hev
    have hmem_Z₁ := forall_mem_Z_of_exists_mem_Z hU hC' L hr₁ hL_sub₁ hL_eq₁
      (fun q v hv ↦ hb_van q v hv.1) hF_an hF_inj hF_fac j₀ (fun q ζ hζ ↦ hF_ball q (j₀ q) ζ hζ)
      ⟨ζ₀, hζ₀, (splitCoords_symm_eq (funext hj₀) hv₁_base).symm ▸ hv₁⟩
    let K : ℕ := ∏ q : Fin c, orderOf (σ q)
    have hK : 0 < K := Finset.prod_pos fun q _ ↦ orderOf_pos_iff.2 (isOfFinOrder_of_finite (σ q))
    let ρ : ℝ := min 1 r₁; have hρ : 0 < ρ := lt_min one_pos hr₁
    choose φ hφ_an hφ_eq using fun q ↦ exists_analyticOnNhd_descend_of_periodic hρ
      (fun _ hs ↦ norm_pow_lt_of_mem_ball_min_one hK hs) (hF_an q (j₀ q)) (fun ζ hζ ↦ by
        rw [shift_nat_eq_perm_pow (hF_shift q) (j₀ q) K hζ, orderOf_dvd_iff_pow_eq_one.1
          (Finset.dvd_prod_of_mem (fun i ↦ orderOf (σ i)) (Finset.mem_univ q)),
          Equiv.Perm.one_apply])
      (M := ‖w_p q‖ + R₁ q) (fun ζ hζ ↦ by linarith [norm_sub_norm_le (F q (j₀ q) ζ) (w_p q),
        (dist_eq_norm (F q (j₀ q) ζ) (w_p q)).symm.trans_lt (mem_ball.1 (hF_ball q (j₀ q) ζ hζ))])
    have hφ_zero (q : Fin c) : φ q 0 = w_p q := tendsto_nhds_unique
      ((hφ_an q 0 (mem_ball_self hρ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_comp_nat_mul_log_of_eval_eq_zero hK hr hρ
        (fun _ hs ↦ norm_pow_lt_of_mem_ball_min_one hK hs) (hb_an q) (hb_u0 q) (hb_root q)
        fun ζ hζ ↦ by
          rw [hF_fac q ζ hζ]
          exact eval_prod_X_sub_C_pow_self (fun j ↦ F q j ζ) (hμ q (j₀ q))).congr'
        (by filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds 0 hρ)] with s hs
            exact (hφ_eq q s ⟨hs.2, hs.1⟩).symm))
    let γ (s : ℂ) : Fin N → ℂ := L ((splitCoords c 1).symm ((fun q ↦ φ q s), u₀ + fun _ ↦ s ^ K))
    have hγ0 : γ 0 = p := by
      dsimp only [γ]; rw [show (fun q ↦ φ q 0) = w_p from funext hφ_zero, zero_pow hK.ne',
        show u₀ + (fun _ : Fin 1 ↦ (0 : ℂ)) = u₀ from add_zero u₀, hLv₀]
    refine ⟨ρ, hρ, γ, fun s hs ↦ (L.analyticAt _).comp <|
        ((splitCoords c 1).symm.analyticAt _).comp <| (AnalyticAt.pi fun q ↦ hφ_an q s hs).prod
          (analyticAt_const.add (AnalyticAt.pi fun _ ↦ analyticAt_id.pow K)),
      hγ0, fun s hs ↦ ?_, fun s _ hs heq ↦ ?_⟩
    · by_cases hs0 : s = 0
      · subst hs0; exact hγ0 ▸ hp
      · have hv_mem := hmem_Z₁ _
          (nat_mul_log_re_lt (fun _ ht ↦ norm_pow_lt_of_mem_ball_min_one hK ht) ⟨hs, hs0⟩)
        rw [← funext fun q ↦ hφ_eq q s ⟨hs, hs0⟩, Complex.exp_nat_mul,
          Complex.exp_log hs0] at hv_mem
        exact (hL_eq₁.subset ⟨_, hv_mem, rfl⟩).1
    · rw [← hLv₀] at heq; exact hs <| (pow_eq_zero_iff hK.ne').1 <| by
        simpa using congrFun
          (congrArg Prod.snd ((splitCoords c 1).symm.injective (L.injective heq))) 0

/-! ### 5. Local holomorphic defining equation in `ℂ^2` -/

/-- Local single-equation holomorphic defining function for a pure one-dimensional
complex-analytic set `C ⊆ U ⊆ ℂ^2`: near any point `p ∈ C`, there exist an open neighborhood
`W ⊆ U` of `p` and a holomorphic function `g : (Fin 2 → ℂ) → ℂ` on `W` such that
`C ∩ W = {z ∈ W | g z = 0}`. -/
theorem exists_analyticOnNhd_eq_zero_of_isPureDim_one_finTwo
    {n' : ℕ} {e : (Fin 2 → ℂ) ≃L[ℂ] Fin n' → ℂ} {C U : Set (Fin 2 → ℂ)}
    (hU : IsOpen U) (hC : IsPureDimComplexAnalyticSetIn e 1 C U)
    {p : Fin 2 → ℂ} (hp : p ∈ C) :
    ∃ (W : Set (Fin 2 → ℂ)), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ∃ g : (Fin 2 → ℂ) → ℂ, AnalyticOnNhd ℂ g W ∧ C ∩ W = {z ∈ W | g z = 0} := by
  classical
  have hC' := hC.of_continuousLinearEquiv (.refl ℂ (Fin 2 → ℂ))
  obtain ⟨c, L, Z, u₀, r, w_p, R₁, hr, hR₁_pos, hLv₀, hL_sub, hL_eq, hZ, hu₀_int, hmonic⟩ :=
    exists_weierstrass_one_of_isPureDim_one hU hC' hp
  obtain rfl : c = 1 := by
    have hdim := L.toLinearEquiv.finrank_eq; simp only [Module.finrank_fin_fun] at hdim; omega
  choose d' hd' b hb_an hb_u0 hb_root hb_van using hmonic
  obtain ⟨r₁, hr₁, e₀, μ, σ, F, hμ, hF_an, hF_inj, hF_fac, hF_shift, hF_ball,
      hCyl₁_sub, hL_sub₁, hL_eq₁, v₁, hv₁, hv₁_base⟩ := exists_puiseux_cylinder_of_weierstrass_one
    one_pos L hr hR₁_pos hL_sub hL_eq hZ hu₀_int hd' hb_an hb_root
  let H : Set ℂ := {ζ : ℂ | ζ.re < Real.log r₁}; let ζ₀ : ℂ := ((Real.log (r₁ / 2) : ℝ) : ℂ)
  let Cyl₁ := weierstrassCylinder 1 1 (ball u₀ r₁) w_p R₁; let Z₁ := Z ∩ Cyl₁
  have hζ₀ : ζ₀ ∈ H := by simpa [H, ζ₀] using Real.log_lt_log (half_pos hr₁) (half_lt_self hr₁)
  let Ψ (j : Fin (e₀ 0)) (ζ : ℂ) : Fin (1 + 1) → ℂ :=
    (splitCoords 1 1).symm ((fun _ ↦ F 0 j ζ), u₀ + fun _ ↦ Complex.exp ζ)
  have hsplit_eq {v : Fin (1 + 1) → ℂ} {w₀' : ℂ} {u₀' : Fin 1 → ℂ}
      (hw : fiberCoords 1 1 v 0 = w₀') (hu : baseCoords 1 1 v = u₀') :
      (splitCoords 1 1).symm ((fun _ ↦ w₀'), u₀') = v :=
    splitCoords_symm_eq (funext fun q ↦ Subsingleton.elim q 0 ▸ hw) hu
  let S_act : Finset (Fin (e₀ 0)) := Finset.univ.filter fun j ↦ Ψ j ζ₀ ∈ Z₁
  have hS_ne : S_act.Nonempty := by
    have hev := hb_van 0 v₁ hv₁.1; rw [hv₁_base, hF_fac 0 ζ₀ hζ₀] at hev
    obtain ⟨j, hj⟩ := exists_eq_of_eval_prod_X_sub_C_pow hev
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j,
      (show Ψ j ζ₀ = v₁ from hsplit_eq hj hv₁_base).symm ▸ hv₁⟩⟩
  have hZ₁_iff (j : Fin (e₀ 0)) {ζ : ℂ} (hζ : ζ ∈ H) : Ψ j ζ ∈ Z₁ ↔ j ∈ S_act := by
    let j_of (q : Fin 1) : Fin (e₀ q) := ⟨j.1, Subsingleton.elim q 0 ▸ j.2⟩
    have hΨ_eq (ζ' : ℂ) : (splitCoords 1 1).symm
        ((fun q ↦ F q (j_of q) ζ'), u₀ + fun _ ↦ Complex.exp ζ') = Ψ j ζ' :=
      congrArg (fun w ↦ (splitCoords 1 1).symm (w, _))
        (funext fun q ↦ by obtain rfl := Fin.eq_zero q; rfl)
    have h_all {ζ₁ : ℂ} (hζ₁ : ζ₁ ∈ H) (hm : Ψ j ζ₁ ∈ Z₁) {ζ₂ : ℂ} (hζ₂ : ζ₂ ∈ H) :
        Ψ j ζ₂ ∈ Z₁ := hΨ_eq ζ₂ ▸ forall_mem_Z_of_exists_mem_Z hU hC' L hr₁ hL_sub₁ hL_eq₁
      (fun q v hv ↦ hb_van q v hv.1) hF_an hF_inj hF_fac j_of
      (fun q ζ' hζ' ↦ by obtain rfl := Fin.eq_zero q; exact hF_ball 0 j ζ' hζ')
      ⟨ζ₁, hζ₁, (hΨ_eq ζ₁).symm ▸ hm⟩ ζ₂ hζ₂
    exact ⟨fun h ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j, h_all hζ h hζ₀⟩,
      fun hjS ↦ h_all hζ₀ (Finset.mem_filter.1 hjS).2 hζ⟩
  have hS_img : S_act.image (σ 0) = S_act := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_)
      (Finset.card_image_of_injective S_act (σ 0).injective).ge
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hj
    have hΨ_s : Ψ (σ 0 j') ζ₀ = Ψ j' (ζ₀ + 2 * Real.pi * Complex.I) := by
      simp only [Ψ, hF_shift 0 j' ζ₀ hζ₀, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (hZ₁_iff (σ 0 j') hζ₀).1 (hΨ_s ▸ (hZ₁_iff j' (by
      simpa [H, mem_ofPred_eq, Complex.add_re, Complex.mul_re] using hζ₀)).2 hj')
  choose c_disc hc_an hc_eq using fun k : Fin S_act.card ↦
    exists_analyticOnNhd_descend_of_periodic hr₁ (K := 1)
      (fun _ hs ↦ by simpa only [pow_one] using mem_ball_zero_iff.1 hs)
      (fun ζ hζ ↦ analyticAt_coeff_finset_prod_X_sub_C S_act (fun j _ ↦ hF_an 0 j ζ hζ) k)
      (fun ζ hζ ↦ by
        simp only [Nat.cast_one, one_mul, hF_shift 0 _ ζ hζ]
        rw [← Finset.prod_image (f := fun j ↦ X - Polynomial.C (F 0 j ζ))
          (fun _ _ _ _ h ↦ (σ 0).injective h), hS_img])
      (fun ζ hζ ↦ norm_coeff_finset_prod_X_sub_C_le S_act
        (add_nonneg (norm_nonneg _) (hR₁_pos 0).le) (fun j _ ↦ by
          have hd := mem_ball.1 (hF_ball 0 j ζ hζ); rw [dist_eq_norm] at hd
          linarith [norm_sub_norm_le (F 0 j ζ) (w_p 0)]) k)
  have hc_zero : monicOfCoeff (fun k ↦ c_disc k 0) = (X - Polynomial.C (w_p 0)) ^ S_act.card := by
    have hQ0_deg : ((X - Polynomial.C (w_p 0)) ^ S_act.card).natDegree = S_act.card := by simp
    rw [← monicOfCoeff_coeff ((monic_X_sub_C (w_p 0)).pow S_act.card) hQ0_deg]; congr 1; ext k
    have ht_Fj (j : Fin (e₀ 0)) :
        Tendsto (fun s ↦ F 0 j (Complex.log s)) (𝓝[≠] 0) (𝓝 (w_p 0)) := by
      simpa only [Nat.cast_one, one_mul] using tendsto_comp_nat_mul_log_of_eval_eq_zero one_pos hr
        hr₁ (fun _ hs ↦ by simpa only [pow_one] using mem_ball_zero_iff.1 hs) (hb_an 0)
        (hb_u0 0) (hb_root 0) fun ζ hζ ↦ by
          rw [hF_fac 0 ζ hζ]; exact eval_prod_X_sub_C_pow_self (fun j' ↦ F 0 j' ζ) (hμ 0 j)
    have hev : c_disc k =ᶠ[𝓝[≠] 0] fun s ↦
        (∏ j ∈ S_act, (X - Polynomial.C (F 0 j (Complex.log s)))).coeff (k : ℕ) := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds 0 hr₁)] with s hs
      simpa only [Nat.cast_one, one_mul] using hc_eq k s ⟨hs.2, hs.1⟩
    simpa only [Finset.prod_const] using tendsto_nhds_unique
      ((hc_an k 0 (mem_ball_self hr₁)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_coeff_finset_prod_X_sub_C S_act (fun j _ ↦ ht_Fj j) k).congr' hev.symm)
  let g (z : Fin 2 → ℂ) : ℂ :=
    (monicOfCoeff fun k ↦ c_disc k (baseCoords 1 1 (L.symm z) 0 - u₀ 0)).eval
      (fiberCoords 1 1 (L.symm z) 0)
  have hp_cyl : (splitCoords 1 1).symm (w_p, u₀) ∈ Cyl₁ := mem_weierstrassCylinder.2
    ⟨by rw [baseCoords_splitCoords_symm]; exact mem_ball_self hr₁,
      fun q ↦ by rw [fiberCoords_splitCoords_symm]; exact mem_ball_self (hR₁_pos q)⟩
  have hp_Z₁ : (splitCoords 1 1).symm (w_p, u₀) ∈ Z₁ :=
    ⟨L.injective.mem_set_image.1 (hL_eq ▸ ⟨hLv₀.symm ▸ hp, _, hCyl₁_sub hp_cyl, rfl⟩), hp_cyl⟩
  refine ⟨L '' Cyl₁, L.toHomeomorph.isOpenMap Cyl₁ (isOpen_weierstrassCylinder isOpen_ball),
    ⟨_, hp_cyl, hLv₀⟩, (image_mono hCyl₁_sub).trans hL_sub, g, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hz
    have hs_ball : baseCoords 1 1 (L.symm (L v)) 0 - u₀ 0 ∈ ball (0 : ℂ) r₁ := by
      rw [L.symm_apply_apply, mem_ball_zero_iff, ← dist_eq_norm]
      exact (dist_pi_lt_iff hr₁).1 (mem_ball.1 (mem_weierstrassCylinder.1 hv).1) 0
    exact (analyticAt_eval_monicOfCoeff _).comp_of_eq ((AnalyticAt.pi fun k ↦
      (hc_an k _ hs_ball).comp_of_eq ((((proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt
        _).comp ((analyticAt_baseCoords 1 1 _).comp (L.symm.analyticAt _))).sub
          analyticAt_const) rfl).prod (((proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt
        _).comp ((analyticAt_fiberCoords 1 1 _).comp (L.symm.analyticAt _)))) rfl
  · have h_iff (v : Fin (1 + 1) → ℂ) (hv : v ∈ Cyl₁) : L v ∈ C ↔ g (L v) = 0 := by
      set s := baseCoords 1 1 v 0 - u₀ 0; set w := fiberCoords 1 1 v 0
      have hv_Z₁ : L v ∈ C ↔ v ∈ Z₁ := by
        rw [← L.injective.mem_set_image (s := Z₁), hL_eq₁]; exact ⟨fun h ↦ ⟨h, v, hv, rfl⟩, (·.1)⟩
      rw [show g (L v) = (monicOfCoeff fun k ↦ c_disc k s).eval w from
        by dsimp only [g]; rw [L.symm_apply_apply], hv_Z₁]
      by_cases hs0 : s = 0
      · have hbase_u₀ : baseCoords 1 1 v = u₀ :=
          funext fun i ↦ (Subsingleton.elim i 0).symm ▸ sub_eq_zero.1 hs0
        rw [hs0, hc_zero, eval_pow, eval_sub, eval_X, eval_C,
          pow_eq_zero_iff hS_ne.card_pos.ne', sub_eq_zero]
        refine ⟨fun hvZ₁ ↦ ?_, fun hw_wp ↦ ?_⟩
        · have hev := hb_van 0 v hvZ₁.1
          rwa [hbase_u₀, hb_u0 0, eval_pow, eval_sub, eval_X, eval_C,
            pow_eq_zero_iff (hd' 0).ne', sub_eq_zero] at hev
        · exact splitCoords_symm_eq (w := w_p)
            (funext fun q ↦ Subsingleton.elim 0 q ▸ hw_wp) hbase_u₀ ▸ hp_Z₁
      · have hs_punct : s ∈ ball (0 : ℂ) r₁ \ {0} := ⟨mem_ball_zero_iff.2 <|
          (dist_eq_norm (baseCoords 1 1 v 0) (u₀ 0)).symm ▸
            (dist_pi_lt_iff hr₁).1 (mem_ball.1 (mem_weierstrassCylinder.1 hv).1) 0, hs0⟩
        let ζ : ℂ := Complex.log s
        have hζ : ζ ∈ H := (Complex.log_re s).trans_lt
          (Real.log_lt_log (norm_pos_iff.2 hs0) (mem_ball_zero_iff.1 hs_punct.1))
        have hexp : u₀ + (fun _ : Fin 1 ↦ Complex.exp ζ) = baseCoords 1 1 v := funext fun i ↦ by
          rw [Subsingleton.elim i 0, Pi.add_apply, Complex.exp_log hs0]; dsimp only [s]; ring
        have hQ_eq :
            monicOfCoeff (fun k ↦ c_disc k s) = ∏ j ∈ S_act, (X - Polynomial.C (F 0 j ζ)) :=
          (congrArg monicOfCoeff (funext fun k ↦ by
            simpa only [Nat.cast_one, one_mul] using hc_eq k s hs_punct)).trans
            (monicOfCoeff_coeff (monic_prod_of_monic S_act (fun j ↦ X - Polynomial.C (F 0 j ζ))
              fun _ _ ↦ monic_X_sub_C _)
              (by rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp))
        rw [hQ_eq, eval_prod, Finset.prod_eq_zero_iff]
        refine ⟨fun hvZ₁ ↦ ?_, fun ⟨j, hjS, hw_eq⟩ ↦ ?_⟩
        · have hev := hb_van 0 v hvZ₁.1; rw [← hexp, hF_fac 0 ζ hζ] at hev
          obtain ⟨j, hj_eq⟩ := exists_eq_of_eval_prod_X_sub_C_pow hev
          exact ⟨j, (hZ₁_iff j hζ).1 ((show Ψ j ζ = v from hsplit_eq hj_eq hexp.symm) ▸ hvZ₁),
            by simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hj_eq⟩
        · exact (show Ψ j ζ = v from hsplit_eq
            (by simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hw_eq) hexp.symm) ▸
            (hZ₁_iff j hζ).2 hjS
    ext z; exact ⟨by rintro ⟨hzC, v, hv, rfl⟩; exact ⟨⟨v, hv, rfl⟩, (h_iff v hv).1 hzC⟩,
      by rintro ⟨⟨v, hv, rfl⟩, hgz⟩; exact ⟨(h_iff v hv).2 hgz, v, hv, rfl⟩⟩

end ComplexAnalytic
