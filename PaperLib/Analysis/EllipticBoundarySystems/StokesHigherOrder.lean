/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesTangential

/-!
# Higher-Order Regularity for the Flattened Half-Space Stokes System

Assembles `stokes_halfSpace_tangential_diff` (from `StokesTangential`) and proves the full
higher-order shift theorem `stokes_halfSpace_higher_regularity` by induction on `m : ℕ`:
on `H = normalHalfSpace 0 ⊆ WithLp 2 (ℝ × E)` with `a ∈ C_b^{m+1}` and
`‖a - a₀‖ ≤ 1 / 4`, every weak solution `(u₀, u', p) ∈ H^1(H) × L^2(H)` with data
`(f₀, f') ∈ H^m(H)`, `g ∈ H^{m+1}(H)`, `(G₀, G') ∈ H^{m+1}(H)` lifts to
`(U₀, U', P) ∈ H^{m+2}(H) × H^{m+1}(H)` with a uniform shift estimate.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real Topology ContDiff
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap

namespace TauCeti.PDE

section HigherOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `Wkp.firstOrder k` is contractive in the Sobolev norm. -/
lemma wkp_norm_firstOrder_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} :
    ∀ (k : ℕ) (u : Wkp (volume : Measure F) Ω 2 (k + 1)), ‖Wkp.firstOrder k u‖ ≤ ‖u‖
  | 0, u => by rw [Wkp.firstOrder_zero]; exact le_rfl
  | k + 1, u => by
    rw [Wkp.firstOrder_succ]
    exact (wkp_norm_firstOrder_le k (Wkp.lowerOrder (k + 1) u)).trans
      (Wkp.norm_lowerOrder_le (k + 1) u)

private lemma real_combine_stokes {ν V0 Vs P0 Ps F0 Fs G0 Gs : ℝ}
    (h0 : ν * V0 - P0 = F0 + G0) (hs : ν * Vs - Ps = Fs + Gs) :
    ν * (V0 + Vs) - (P0 + Ps) = (F0 + Fs) + (G0 + Gs) := by
  linarith

private lemma tangential_diff_div {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    {g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2)}
    (hdiv : ∀ᵐ x ∂volume.restrict
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      shearDiv b (a x.snd)
        (W1p.gradient (Wkp.firstOrder (m + 1) U₀) x)
        (fun i => W1p.gradient (Wkp.firstOrder (m + 1) (U' i)) x) =
      Wkp.value (m + 2) g x)
    (γ : ι) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
    let gt : Wkp volume H 2 (m + 1) :=
      wkpLineDerivL (Ω := H) (m + 1) eγ g +
        ∑ β : ι, wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
          (wkpLineDerivL (Ω := H) (m + 1) e₀ (U' β))
    ∀ᵐ x ∂volume.restrict (H : Set (WithLp 2 (ℝ × E))),
      shearDiv b (a x.snd)
        (W1p.gradient (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1) eγ U₀)) x)
        (fun i => W1p.gradient
          (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1) eγ (U' i))) x) =
      Wkp.value (m + 1) gt x := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
  let ha_c : ∀ β : ι,
      IsBoundedContDiff (m + 2) (fun x : WithLp 2 (ℝ × E) => ⟪a x.snd, b β⟫_ℝ) :=
    fun β => ha.coord_comp_snd β
  let Dt2 : Wkp volume H 2 (m + 2) →L[ℝ] Wkp volume H 2 (m + 1) :=
    wkpLineDerivL (Ω := H) (m + 1) e₀
  let Dt1 : Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 m :=
    wkpLineDerivL (Ω := H) m e₀
  let Dτ2 : ι → Wkp volume H 2 (m + 2) →L[ℝ] Wkp volume H 2 (m + 1) :=
    fun β => wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β))
  let Dτ1 : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 m :=
    fun β => wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β))
  let Mda : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 (m + 1) :=
    fun β => wkpBoundedSMulL (Ω := H) (m + 1) ((ha_c β).deriv eγ)
  let dU₀ : Wkp volume H 2 (m + 1) := Dτ2 γ U₀
  let dU' : ι → Wkp volume H 2 (m + 1) := fun i => Dτ2 γ (U' i)
  let gt : Wkp volume H 2 (m + 1) := Dτ2 γ g + ∑ β : ι, Mda β (Dt2 (U' β))
  have hdiv_wkp : Dt2 U₀ + ∑ β : ι, (Dτ2 β (U' β) -
        wkpBoundedSMulL (Ω := H) (m + 1) ((ha_c β).of_le (Nat.le_succ (m + 1)))
          (Dt2 (U' β))) =
      Wkp.lowerOrder (m + 1) g := by
    refine Wkp.ext (m + 1) (Lp.ext ?_)
    have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
        Wkp.value (m + 1) (Dτ2 β (U' β) -
          wkpBoundedSMulL (Ω := H) (m + 1) ((ha_c β).of_le (Nat.le_succ (m + 1)))
            (Dt2 (U' β))) x =
        ⟪(W1p.gradient (Wkp.firstOrder (m + 1) (U' β)) x).snd, b β⟫_ℝ -
        (W1p.gradient (Wkp.firstOrder (m + 1) (U' β)) x).fst * ⟪a x.snd, b β⟫_ℝ :=
      (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
        filter_upwards [wkp_value_sub_ae (m + 1) _ _,
          value_wkpLineDerivL_eq_inner_gradient (m + 1)
            (WithLp.toLp 2 ((0 : ℝ), b β)) (U' β),
          value_wkpBoundedSMulL_ae (Ω := H) (m + 1)
            ((ha_c β).of_le (Nat.le_succ (m + 1))) _,
          value_wkpLineDerivL_eq_inner_gradient (m + 1) e₀ (U' β)]
          with x hsub h1 h2 h3
        rw [hsub, h1, h2, h3]; simp [WithLp.prod_inner_apply, e₀, mul_comm]
    filter_upwards [wkp_value_add_ae (m + 1) _ _,
      value_wkpLineDerivL_eq_inner_gradient (m + 1) e₀ U₀,
      Wkp.value_finsetSum_ae (p := 2) (m + 1) (Finset.univ : Finset ι) _,
      hall, hdiv] with x hadd h1 hsum hallx hdivx
    rw [hadd, h1, hsum, ← Wkp.value_succ, ← hdivx, shearDiv_def]
    have hfst : ⟪W1p.gradient (Wkp.firstOrder (m + 1) U₀) x, e₀⟫_ℝ =
        (W1p.gradient (Wkp.firstOrder (m + 1) U₀) x).fst := by
      simp [WithLp.prod_inner_apply, e₀]
    rw [hfst]; congr 1
    exact Finset.sum_congr rfl fun β hβ => hallx β hβ
  have hd_eq : Dt1 dU₀ + ∑ β : ι, (Dτ1 β (dU' β) -
        wkpBoundedSMulL (Ω := H) m ((ha_c β).of_le (by omega)) (Dt1 (dU' β))) =
      Wkp.lowerOrder m gt := by
    have h1 := congrArg (Dτ1 γ) hdiv_wkp
    rw [ContinuousLinearMap.map_add, map_sum] at h1
    have hLHS_eq : Dτ1 γ (Dt2 U₀) + ∑ β : ι, Dτ1 γ (Dτ2 β (U' β) -
          wkpBoundedSMulL (Ω := H) (m + 1) ((ha_c β).of_le (Nat.le_succ (m + 1)))
            (Dt2 (U' β))) =
        (Dt1 dU₀ + ∑ β : ι, (Dτ1 β (dU' β) -
          wkpBoundedSMulL (Ω := H) m ((ha_c β).of_le (by omega)) (Dt1 (dU' β)))) -
        ∑ β : ι, Wkp.lowerOrder m (Mda β (Dt2 (U' β))) := by
      dsimp only [Dt1, Dτ1, Dt2, Dτ2, dU₀, dU', Mda]
      rw [wkpLineDerivL_comm m eγ e₀ U₀]
      have hsum : ∑ β : ι, wkpLineDerivL (Ω := H) m eγ
            (wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β)) (U' β) -
              wkpBoundedSMulL (Ω := H) (m + 1) ((ha_c β).of_le (Nat.le_succ (m + 1)))
                (wkpLineDerivL (Ω := H) (m + 1) e₀ (U' β))) =
          (∑ β : ι, (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β))
              (wkpLineDerivL (Ω := H) (m + 1) eγ (U' β)) -
            wkpBoundedSMulL (Ω := H) m ((ha_c β).of_le (by omega))
              (wkpLineDerivL (Ω := H) m e₀
                (wkpLineDerivL (Ω := H) (m + 1) eγ (U' β))))) -
          ∑ β : ι, Wkp.lowerOrder m (wkpBoundedSMulL (Ω := H) (m + 1) ((ha_c β).deriv eγ)
            (wkpLineDerivL (Ω := H) (m + 1) e₀ (U' β))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [ContinuousLinearMap.map_sub,
          wkpLineDerivL_comm m eγ (WithLp.toLp 2 ((0 : ℝ), b β)) (U' β),
          wkpLineDerivL_wkpBoundedSMulL m ((ha_c β).of_le (Nat.le_succ (m + 1))) eγ _,
          wkpLineDerivL_comm m eγ e₀ (U' β), lowerOrder_wkpBoundedSMulL]
        abel
      rw [hsum]; abel
    have hRHS_eq : Dτ1 γ (Wkp.lowerOrder (m + 1) g) = Wkp.lowerOrder m (Dτ2 γ g) :=
      (wkpLineDerivL_lowerOrder m eγ g).symm
    rw [hLHS_eq, hRHS_eq] at h1
    dsimp only [gt]
    rw [← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
      wkp_lowerOrder_finsetSum]
    exact eq_add_of_sub_eq h1
  have hall_dU' : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
      Wkp.value m (Dτ1 β (dU' β) -
        wkpBoundedSMulL (Ω := H) m ((ha_c β).of_le (by omega)) (Dt1 (dU' β))) x =
      ⟪(W1p.gradient (Wkp.firstOrder m (dU' β)) x).snd, b β⟫_ℝ -
      (W1p.gradient (Wkp.firstOrder m (dU' β)) x).fst * ⟪a x.snd, b β⟫_ℝ :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
      filter_upwards [wkp_value_sub_ae m _ _,
        value_wkpLineDerivL_eq_inner_gradient m (WithLp.toLp 2 ((0 : ℝ), b β)) (dU' β),
        value_wkpBoundedSMulL_ae (Ω := H) m ((ha_c β).of_le (by omega)) _,
        value_wkpLineDerivL_eq_inner_gradient m e₀ (dU' β)] with x hsub h1 h2 h3
      rw [hsub, h1, h2, h3]; simp [WithLp.prod_inner_apply, e₀, mul_comm]
  have hval_eq : (Wkp.value m (Dt1 dU₀ + ∑ β : ι, (Dτ1 β (dU' β) -
        wkpBoundedSMulL (Ω := H) m ((ha_c β).of_le (by omega)) (Dt1 (dU' β)))) : _ → ℝ)
      =ᵐ[μH] (Wkp.value (m + 1) gt : _ → ℝ) := by
    rw [hd_eq, ← Wkp.value_succ]
  filter_upwards [hval_eq, wkp_value_add_ae m _ _,
    value_wkpLineDerivL_eq_inner_gradient m e₀ dU₀,
    Wkp.value_finsetSum_ae (p := 2) m (Finset.univ : Finset ι) _, hall_dU']
    with x hveq hadd h1 hsum hallx
  rw [← hveq, hadd, h1, hsum, shearDiv_def]
  have hfst : ⟪W1p.gradient (Wkp.firstOrder m dU₀) x, e₀⟫_ℝ =
      (W1p.gradient (Wkp.firstOrder m dU₀) x).fst := by simp [WithLp.prod_inner_apply, e₀]
  rw [hfst]; congr 1
  exact (Finset.sum_congr rfl fun β hβ => hallx β hβ).symm

private lemma tangential_diff_norm_bound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    {ν : ℝ} (hν : 0 < ν) (γ : ι)
    (f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    (f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 1))
    (g G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2))
    (G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2))
    (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2))
    (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2))
    (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    let Mds : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 (m + 1) := fun δ =>
      wkpBoundedSMulL (Ω := H) (m + 1)
        (ha.one_add_norm_sq_comp_snd.deriv (WithLp.toLp 2 ((0 : ℝ), b δ)))
    let Mda : ι → ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 (m + 1) := fun δ β =>
      wkpBoundedSMulL (Ω := H) (m + 1)
        ((ha.coord_comp_snd β).deriv (WithLp.toLp 2 ((0 : ℝ), b δ)))
    let Dt1 := wkpLineDerivL (Ω := H) m e₀
    let Dt2 := wkpLineDerivL (Ω := H) (m + 1) e₀
    let Dτ1 : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 m :=
      fun β => wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β))
    let Dτ2 : ι → Wkp volume H 2 (m + 2) →L[ℝ] Wkp volume H 2 (m + 1) :=
      fun β => wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β))
    let Kcoeff : ℝ :=
      (∑ δ : ι, ‖Mds δ‖) + (∑ δ : ι, ∑ β : ι, ‖Mda δ β‖) + 1
    let Kder : ℝ :=
      ‖Dt1‖ + (∑ β : ι, ‖Dτ1 β‖) + ‖Dt2‖ + (∑ β : ι, ‖Dτ2 β‖) + 1
    let C : ℝ :=
      Kder + (3 * ν * Kder + 2 * ν + 1) * Kcoeff * Kder + (Kder + 1) * Kcoeff + 1
    let R_A : Wkp volume H 2 (m + 2) → Wkp volume H 2 (m + 1) := fun U =>
      Mds γ (Dt2 U) - ∑ β : ι, Mda γ β (Dτ2 β U)
    let R_B : Wkp volume H 2 (m + 2) → ι → Wkp volume H 2 (m + 1) := fun U β =>
      -(Mda γ β (Dt2 U))
    let F₀ : Wkp volume H 2 m :=
      Dτ1 γ f₀ + ν • (Dt1 (R_A U₀) + ∑ β : ι, Dτ1 β (R_B U₀ β))
    let F' : ι → Wkp volume H 2 m := fun i =>
      Dτ1 γ (f' i) + ν • (Dt1 (R_A (U' i)) + ∑ β : ι, Dτ1 β (R_B (U' i) β)) +
        Dt1 (Mda γ i P)
    let gt : Wkp volume H 2 (m + 1) := Dτ2 γ g + ∑ β : ι, Mda γ β (Dt2 (U' β))
    let Gt₀ : Wkp volume H 2 (m + 1) := Dτ2 γ G₀ + ν • R_A U₀
    let Gt' : ι → Wkp volume H 2 (m + 1) := fun i =>
      Dτ2 γ (G' i) + ν • R_A (U' i) + Mda γ i P
    (‖F₀‖ + ∑ i, ‖F' i‖) + ‖gt‖ + (‖Gt₀‖ + ∑ i, ‖Gt' i‖) ≤
      C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) +
        (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖) := by
  intro H e₀ Mds Mda Dt1 Dt2 Dτ1 Dτ2 Kcoeff Kder C R_A R_B F₀ F' gt Gt₀ Gt'
  have hKcoeff_pos : 0 < Kcoeff := by
    have h1 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) => norm_nonneg (Mds δ)
    have h2 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) =>
      Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda δ β)
    dsimp only [Kcoeff]; linarith
  have hKder_pos : 0 < Kder := by
    have h1 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ1 β)
    have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ2 β)
    dsimp only [Kder]; linarith [norm_nonneg Dt1, norm_nonneg Dt2]
  let R := (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i : ι, ‖G' i‖) +
    (‖U₀‖ + ∑ i : ι, ‖U' i‖) + ‖P‖
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (G' i)
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (U' i)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg G₀, norm_nonneg U₀,
      norm_nonneg P, h1, h2, h3]
  have hMds_le : ∀ z, ‖Mds γ z‖ ≤ Kcoeff * ‖z‖ := fun z =>
    ((Mds γ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 : ‖Mds γ‖ ≤ ∑ δ : ι, ‖Mds δ‖ :=
        Finset.single_le_sum (fun δ _ => norm_nonneg (Mds δ)) (Finset.mem_univ γ)
      have h2 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) =>
        Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda δ β)
      dsimp only [Kcoeff]; linarith) (norm_nonneg z))
  have hMda_sum : ∑ β : ι, ‖Mda γ β‖ ≤ Kcoeff := by
    have h1 : ∑ β : ι, ‖Mda γ β‖ ≤ ∑ δ : ι, ∑ β : ι, ‖Mda δ β‖ :=
      Finset.single_le_sum (fun δ _ => Finset.sum_nonneg fun β _ => norm_nonneg (Mda δ β))
        (Finset.mem_univ γ)
    have h2 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) => norm_nonneg (Mds δ)
    dsimp only [Kcoeff]; linarith
  have hMda_le : ∀ β z, ‖Mda γ β z‖ ≤ Kcoeff * ‖z‖ := fun β z =>
    ((Mda γ β).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun δ _ => norm_nonneg (Mda γ δ)) (Finset.mem_univ β)).trans
        hMda_sum) (norm_nonneg z))
  have hDt1_le : ∀ z, ‖Dt1 z‖ ≤ Kder * ‖z‖ := fun z =>
    (Dt1.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ1 β)
      have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ2 β)
      dsimp only [Kder]; linarith [norm_nonneg Dt2]) (norm_nonneg z))
  have hDτ1_le : ∀ β z, ‖Dτ1 β z‖ ≤ Kder * ‖z‖ := fun β z =>
    ((Dτ1 β).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 : ‖Dτ1 β‖ ≤ ∑ δ : ι, ‖Dτ1 δ‖ :=
        Finset.single_le_sum (fun δ _ => norm_nonneg (Dτ1 δ)) (Finset.mem_univ β)
      have h2 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) => norm_nonneg (Dτ2 δ)
      dsimp only [Kder]; linarith [norm_nonneg Dt1, norm_nonneg Dt2]) (norm_nonneg z))
  have hDt2_le : ∀ z, ‖Dt2 z‖ ≤ Kder * ‖z‖ := fun z =>
    (Dt2.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ1 β)
      have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ2 β)
      dsimp only [Kder]; linarith [norm_nonneg Dt1]) (norm_nonneg z))
  have hDτ2_le : ∀ β z, ‖Dτ2 β z‖ ≤ Kder * ‖z‖ := fun β z =>
    ((Dτ2 β).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) => norm_nonneg (Dτ1 δ)
      have h2 : ‖Dτ2 β‖ ≤ ∑ δ : ι, ‖Dτ2 δ‖ :=
        Finset.single_le_sum (fun δ _ => norm_nonneg (Dτ2 δ)) (Finset.mem_univ β)
      dsimp only [Kder]; linarith [norm_nonneg Dt1, norm_nonneg Dt2]) (norm_nonneg z))
  have hRA_le : ∀ U : Wkp volume H 2 (m + 2),
      ‖R_A U‖ ≤ 2 * Kcoeff * Kder * ‖U‖ := fun U => by
    have h1 : ‖Mds γ (Dt2 U)‖ ≤ Kcoeff * Kder * ‖U‖ :=
      (hMds_le _).trans ((mul_le_mul_of_nonneg_left (hDt2_le U) hKcoeff_pos.le).trans_eq (by ring))
    have h2 : ‖∑ β : ι, Mda γ β (Dτ2 β U)‖ ≤ Kcoeff * Kder * ‖U‖ := by
      calc ‖∑ β : ι, Mda γ β (Dτ2 β U)‖
          ≤ ∑ β : ι, ‖Mda γ β (Dτ2 β U)‖ := norm_sum_le _ _
        _ ≤ ∑ β : ι, ‖Mda γ β‖ * (Kder * ‖U‖) := Finset.sum_le_sum fun β _ =>
            ((Mda γ β).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hDτ2_le β U) (norm_nonneg _))
        _ = (∑ β : ι, ‖Mda γ β‖) * (Kder * ‖U‖) := (Finset.sum_mul ..).symm
        _ ≤ Kcoeff * (Kder * ‖U‖) := mul_le_mul_of_nonneg_right hMda_sum (by positivity)
        _ = Kcoeff * Kder * ‖U‖ := by ring
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hRB_sum_le : ∀ U : Wkp volume H 2 (m + 2),
      ‖∑ β : ι, Dτ1 β (R_B U β)‖ ≤ Kder * Kcoeff * Kder * ‖U‖ := fun U => by
    calc ‖∑ β : ι, Dτ1 β (R_B U β)‖
        ≤ ∑ β : ι, ‖Dτ1 β (R_B U β)‖ := norm_sum_le _ _
      _ ≤ ∑ β : ι, Kder * (‖Mda γ β‖ * (Kder * ‖U‖)) :=
          Finset.sum_le_sum fun β _ => by
            refine (hDτ1_le β _).trans (mul_le_mul_of_nonneg_left ?_ hKder_pos.le)
            dsimp only [R_B]; rw [norm_neg]
            exact ((Mda γ β).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hDt2_le U) (norm_nonneg _))
      _ = Kder * ((∑ β : ι, ‖Mda γ β‖) * (Kder * ‖U‖)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ Kder * (Kcoeff * (Kder * ‖U‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMda_sum (by positivity))
            hKder_pos.le
      _ = Kder * Kcoeff * Kder * ‖U‖ := by ring
  have hComm_le : ∀ U : Wkp volume H 2 (m + 2),
      ‖Dt1 (R_A U) + ∑ β : ι, Dτ1 β (R_B U β)‖ ≤
        3 * Kder * Kcoeff * Kder * ‖U‖ := fun U => by
    have h1 : ‖Dt1 (R_A U)‖ ≤ 2 * Kder * Kcoeff * Kder * ‖U‖ :=
      (hDt1_le _).trans ((mul_le_mul_of_nonneg_left (hRA_le U) hKder_pos.le).trans_eq (by ring))
    exact (norm_add_le _ _).trans (by linarith only [h1, hRB_sum_le U])
  have hF0_le : ‖F₀‖ ≤
      Kder * ‖f₀‖ + ν * (3 * Kder * Kcoeff * Kder * ‖U₀‖) := by
    dsimp only [F₀]
    exact (norm_add_le _ _).trans (add_le_add (hDτ1_le γ f₀)
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
          exact mul_le_mul_of_nonneg_left (hComm_le U₀) hν.le))
  have hF'_le : ∑ i : ι, ‖F' i‖ ≤ Kder * (∑ i : ι, ‖f' i‖) +
      ν * (3 * Kder * Kcoeff * Kder * (∑ i : ι, ‖U' i‖)) + Kder * Kcoeff * ‖P‖ := by
    have hcomp : ∀ i : ι, ‖F' i‖ ≤ Kder * ‖f' i‖ +
        ν * (3 * Kder * Kcoeff * Kder * ‖U' i‖) +
        Kder * (‖Mda γ i‖ * ‖P‖) := fun i => by
      dsimp only [F']
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_add_le _ _).trans (add_le_add (hDτ1_le γ (f' i))
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
              exact mul_le_mul_of_nonneg_left (hComm_le (U' i)) hν.le))
      · exact (hDt1_le _).trans (mul_le_mul_of_nonneg_left ((Mda γ i).le_opNorm P) hKder_pos.le)
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs1
    rw [← Finset.sum_mul] at hs1
    have hP_bd : Kder * ((∑ i : ι, ‖Mda γ i‖) * ‖P‖) ≤ Kder * Kcoeff * ‖P‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMda_sum hKder_pos.le)
        (norm_nonneg P)
    linarith only [hs1, hP_bd]
  have hgt_le : ‖gt‖ ≤ Kder * ‖g‖ + Kcoeff * Kder * (∑ i : ι, ‖U' i‖) := by
    have hsum : ‖∑ β : ι, Mda γ β (Dt2 (U' β))‖ ≤
        Kcoeff * Kder * ∑ i : ι, ‖U' i‖ := by
      calc ‖∑ β : ι, Mda γ β (Dt2 (U' β))‖
          ≤ ∑ β : ι, ‖Mda γ β (Dt2 (U' β))‖ := norm_sum_le _ _
        _ ≤ ∑ β : ι, Kcoeff * (Kder * ‖U' β‖) := Finset.sum_le_sum fun β _ =>
            (hMda_le β _).trans (mul_le_mul_of_nonneg_left (hDt2_le _) hKcoeff_pos.le)
        _ = Kcoeff * Kder * ∑ β : ι, ‖U' β‖ := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    exact (norm_add_le _ _).trans (add_le_add (hDτ2_le γ g) hsum)
  have hGt0_le : ‖Gt₀‖ ≤ Kder * ‖G₀‖ + ν * (2 * Kcoeff * Kder * ‖U₀‖) := by
    dsimp only [Gt₀]
    exact (norm_add_le _ _).trans (add_le_add (hDτ2_le γ G₀)
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
          exact mul_le_mul_of_nonneg_left (hRA_le U₀) hν.le))
  have hGt'_le : ∑ i : ι, ‖Gt' i‖ ≤ Kder * (∑ i : ι, ‖G' i‖) +
      ν * (2 * Kcoeff * Kder * (∑ i : ι, ‖U' i‖)) + Kcoeff * ‖P‖ := by
    have hcomp : ∀ i : ι, ‖Gt' i‖ ≤ Kder * ‖G' i‖ +
        ν * (2 * Kcoeff * Kder * ‖U' i‖) + ‖Mda γ i‖ * ‖P‖ := fun i => by
      dsimp only [Gt']
      refine (norm_add_le _ _).trans (add_le_add ?_ ((Mda γ i).le_opNorm P))
      exact (norm_add_le _ _).trans (add_le_add (hDτ2_le γ (G' i))
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
            exact mul_le_mul_of_nonneg_left (hRA_le (U' i)) hν.le))
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs1
    rw [← Finset.sum_mul] at hs1
    have hP_bd : (∑ i : ι, ‖Mda γ i‖) * ‖P‖ ≤ Kcoeff * ‖P‖ :=
      mul_le_mul_of_nonneg_right hMda_sum (norm_nonneg P)
    linarith only [hs1, hP_bd]
  have htot1 : (‖F₀‖ + ∑ i : ι, ‖F' i‖) + ‖gt‖ +
        (‖Gt₀‖ + ∑ i : ι, ‖Gt' i‖) ≤
      Kder * ((‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
          (‖G₀‖ + ∑ i : ι, ‖G' i‖)) +
      (3 * ν * Kder + 2 * ν + 1) * Kcoeff * Kder * (‖U₀‖ + ∑ i : ι, ‖U' i‖) +
      (Kder + 1) * Kcoeff * ‖P‖ := by
    have hU_extra : 0 ≤ Kcoeff * Kder * ‖U₀‖ := by positivity
    linarith only [hF0_le, hF'_le, hgt_le, hGt0_le, hGt'_le, hU_extra]
  have h1R : (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
      (‖G₀‖ + ∑ i : ι, ‖G' i‖) ≤ R := by
    dsimp only [R]
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (U' i)
    linarith only [norm_nonneg U₀, norm_nonneg P, h3]
  have h2R : ‖U₀‖ + ∑ i : ι, ‖U' i‖ ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (G' i)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg G₀, norm_nonneg P, h1, h2]
  have h3R : ‖P‖ ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (G' i)
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (U' i)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg G₀, norm_nonneg U₀, h1, h2, h3]
  have hA : Kder * ((‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
      (‖G₀‖ + ∑ i : ι, ‖G' i‖)) ≤ Kder * R :=
    mul_le_mul_of_nonneg_left h1R hKder_pos.le
  have hB : (3 * ν * Kder + 2 * ν + 1) * Kcoeff * Kder * (‖U₀‖ + ∑ i : ι, ‖U' i‖) ≤
      (3 * ν * Kder + 2 * ν + 1) * Kcoeff * Kder * R :=
    mul_le_mul_of_nonneg_left h2R (by positivity)
  have hC_p : (Kder + 1) * Kcoeff * ‖P‖ ≤ (Kder + 1) * Kcoeff * R :=
    mul_le_mul_of_nonneg_left h3R (by positivity)
  have hC_ge : (Kder + (3 * ν * Kder + 2 * ν + 1) * Kcoeff * Kder +
      (Kder + 1) * Kcoeff) * R ≤ C * R :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hR_nn
  linarith only [htot1, hA, hB, hC_p, hC_ge]

/-- **Tangential differentiation of the weak flattened Stokes system**: for any weak solution
`(U₀, U', P) ∈ H^{m+2}(H) × H^{m+1}(H)` with `H^{m+1} × H^{m+2} × H^{m+2}` data and
`a ∈ C_b^{m+2}`, each tangential derivative `(∂_γ U₀, ∂_γ U', ∂_γ P)` solves
`IsWeakFlattenedStokes` with modified data controlled uniformly in the data and solution. -/
theorem stokes_halfSpace_tangential_diff {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1)),
        IsWeakFlattenedStokes b a ν isDirichlet
          (Wkp.value (m + 1) f₀) (fun i => Wkp.value (m + 1) (f' i))
          (Wkp.value (m + 2) g)
          (Wkp.firstOrder (m + 1) G₀) (fun i => Wkp.firstOrder (m + 1) (G' i))
          (Wkp.firstOrder (m + 1) U₀) (fun i => Wkp.firstOrder (m + 1) (U' i))
          (Wkp.value (m + 1) P) →
        ∀ γ : ι,
          ∃ (F₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
            (F' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
            (gt : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
            (Gt₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
            (Gt' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1)),
            IsWeakFlattenedStokes b a ν isDirichlet
              (Wkp.value m F₀) (fun i => Wkp.value m (F' i))
              (Wkp.value (m + 1) gt)
              (Wkp.firstOrder m Gt₀) (fun i => Wkp.firstOrder m (Gt' i))
              (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1)
                (WithLp.toLp 2 ((0 : ℝ), b γ)) U₀))
              (fun i => Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1)
                (WithLp.toLp 2 ((0 : ℝ), b γ)) (U' i)))
              (Wkp.value m (wkpLineDerivL (Ω := H) m
                (WithLp.toLp 2 ((0 : ℝ), b γ)) P)) ∧
            (‖F₀‖ + ∑ i, ‖F' i‖) + ‖gt‖ + (‖Gt₀‖ + ∑ i, ‖Gt' i‖) ≤
              C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) +
                (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  obtain ⟨Ma_bd, hMa_bd0, hMa_bd⟩ := ha.bounded
  let ha_c : ∀ β : ι,
      IsBoundedContDiff (m + 2) (fun x : WithLp 2 (ℝ × E) => ⟪a x.snd, b β⟫_ℝ) :=
    fun β => ha.coord_comp_snd β
  let Mds : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 (m + 1) := fun δ =>
    wkpBoundedSMulL (Ω := H) (m + 1)
      (ha.one_add_norm_sq_comp_snd.deriv (WithLp.toLp 2 ((0 : ℝ), b δ)))
  let Mda : ι → ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 (m + 1) := fun δ β =>
    wkpBoundedSMulL (Ω := H) (m + 1)
      ((ha_c β).deriv (WithLp.toLp 2 ((0 : ℝ), b δ)))
  let Dt1 := wkpLineDerivL (Ω := H) m e₀
  let Dt2 := wkpLineDerivL (Ω := H) (m + 1) e₀
  let Dτ1 : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 m :=
    fun β => wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β))
  let Dτ2 : ι → Wkp volume H 2 (m + 2) →L[ℝ] Wkp volume H 2 (m + 1) :=
    fun β => wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β))
  let Kcoeff : ℝ := (∑ δ : ι, ‖Mds δ‖) + (∑ δ : ι, ∑ β : ι, ‖Mda δ β‖) + 1
  let Kder : ℝ :=
    ‖Dt1‖ + (∑ β : ι, ‖Dτ1 β‖) + ‖Dt2‖ + (∑ β : ι, ‖Dτ2 β‖) + 1
  have hKcoeff_pos : 0 < Kcoeff := by
    have h1 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) => norm_nonneg (Mds δ)
    have h2 := Finset.sum_nonneg fun δ (_ : δ ∈ Finset.univ) =>
      Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Mda δ β)
    dsimp only [Kcoeff]; linarith
  have hKder_pos : 0 < Kder := by
    have h1 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ1 β)
    have h2 := Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => norm_nonneg (Dτ2 β)
    dsimp only [Kder]; linarith [norm_nonneg Dt1, norm_nonneg Dt2]
  let C : ℝ := Kder + (3 * ν * Kder + 2 * ν + 1) * Kcoeff * Kder + (Kder + 1) * Kcoeff + 1
  refine ⟨C, by positivity, fun f₀ f' g G₀ G' U₀ U' P hsol γ => ?_⟩
  let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
  let R_A : Wkp volume H 2 (m + 2) → Wkp volume H 2 (m + 1) := fun U =>
    Mds γ (Dt2 U) - ∑ β : ι, Mda γ β (Dτ2 β U)
  let R_B : Wkp volume H 2 (m + 2) → ι → Wkp volume H 2 (m + 1) := fun U β =>
    -(Mda γ β (Dt2 U))
  let F₀ : Wkp volume H 2 m :=
    Dτ1 γ f₀ + ν • (Dt1 (R_A U₀) + ∑ β : ι, Dτ1 β (R_B U₀ β))
  let F' : ι → Wkp volume H 2 m := fun i =>
    Dτ1 γ (f' i) + ν • (Dt1 (R_A (U' i)) + ∑ β : ι, Dτ1 β (R_B (U' i) β)) +
      Dt1 (Mda γ i P)
  let gt : Wkp volume H 2 (m + 1) := Dτ2 γ g + ∑ β : ι, Mda γ β (Dt2 (U' β))
  let Gt₀ : Wkp volume H 2 (m + 1) := Dτ2 γ G₀ + ν • R_A U₀
  let Gt' : ι → Wkp volume H 2 (m + 1) := fun i =>
    Dτ2 γ (G' i) + ν • R_A (U' i) + Mda γ i P
  refine ⟨F₀, F', gt, Gt₀, Gt', ?_,
    tangential_diff_norm_bound b m ha hν γ f₀ f' g G₀ G' U₀ U' P⟩
  rw [isWeakFlattenedStokes_iff]
  refine ⟨?_, ?_, tangential_diff_div b m ha ((isWeakFlattenedStokes_iff ..).mp hsol).2.2 γ⟩
  · intro hD
    have htr := ((isWeakFlattenedStokes_iff ..).mp hsol).1 hD
    have h0 : Wkp.firstOrder m (Dτ2 γ U₀) ∈ w1p0Submodule volume H 2 :=
      mem_w1p0_tangential_deriv (b γ) htr.1 (by
        rw [Wkp.value_firstOrder (m + 1) U₀, Wkp.value_firstOrder m (Dτ2 γ U₀)]
        exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) (m + 1) eγ U₀)
    have hi : ∀ i : ι, Wkp.firstOrder m (Dτ2 γ (U' i)) ∈ w1p0Submodule volume H 2 := fun i =>
      mem_w1p0_tangential_deriv (b γ) (htr.2 i) (by
        rw [Wkp.value_firstOrder (m + 1) (U' i), Wkp.value_firstOrder m (Dτ2 γ (U' i))]
        exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) (m + 1) eγ (U' i))
    exact ⟨h0, hi⟩
  · intro v₀ v' hv
    have h0 := tangential_diff_comp_zero b m ha hsol γ v₀ (fun hD => (hv hD).1)
    have hi : ∀ i : ι, _ := fun i =>
      tangential_diff_comp_tang b m ha hsol γ i (v' i) (fun hD => (hv hD).2 i)
    have hsum_i := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ => hi i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_i
    have hp_tot : ∫ x in H, Wkp.value m (Dτ1 γ P) x *
          shearDiv b (a x.snd) (W1p.gradient v₀ x) (fun i => W1p.gradient (v' i) x) =
        (∫ x in H, Wkp.value m (Dτ1 γ P) x * (W1p.gradient v₀ x).fst) +
        ∑ i : ι, ∫ x in H, Wkp.value m (Dτ1 γ P) x *
          (⟪(W1p.gradient (v' i) x).snd, b i⟫_ℝ -
            (W1p.gradient (v' i) x).fst * ⟪a x.snd, b i⟫_ℝ) := by
      have hint0 : Integrable
          (fun x => Wkp.value m (Dτ1 γ P) x * (W1p.gradient v₀ x).fst) μH :=
        (Lp.memLp _).integrable_mul ((WithLp.fstL 2 ℝ ℝ E).comp_memLp (W1p.gradient v₀))
      have hint_i : ∀ i : ι, Integrable (fun x => Wkp.value m (Dτ1 γ P) x *
          (⟪(W1p.gradient (v' i) x).snd, b i⟫_ℝ -
            (W1p.gradient (v' i) x).fst * ⟪a x.snd, b i⟫_ℝ)) μH := fun i => by
        have hm1 : MemLp (fun x => ⟪(W1p.gradient (v' i) x).snd, b i⟫_ℝ) 2 μH :=
          (((innerSL ℝ (b i)).comp (WithLp.sndL 2 ℝ ℝ E)).comp_memLp
            (W1p.gradient (v' i))).ae_eq
            (Eventually.of_forall fun x => by simp [real_inner_comm])
        have hm2 : MemLp
            (fun x => (W1p.gradient (v' i) x).fst * ⟪a x.snd, b i⟫_ℝ) 2 μH := by
          have hf := (WithLp.fstL 2 ℝ ℝ E).comp_memLp (W1p.gradient (v' i))
          exact (hf.norm.const_mul Ma_bd).mono'
            (hf.aestronglyMeasurable.mul (ha_c i).continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              simp only [Function.comp_apply, WithLp.fstL_apply]
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Ma_bd]
              exact mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans
                  (by rw [b.orthonormal.1 i, mul_one]; exact hMa_bd x.snd))
                (abs_nonneg _))
        exact (Lp.memLp _).integrable_mul (hm1.sub hm2)
      rw [← integral_finsetSum Finset.univ fun i _ => hint_i i,
        ← integral_add hint0 (integrable_finsetSum Finset.univ fun i _ => hint_i i)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [shearDiv_def, mul_add, Finset.mul_sum]
    rw [hp_tot]
    exact real_combine_stokes h0 hsum_i

private theorem stokes_halfSpace_higher_regularity_zero [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {a : E → E} {a₀ : E} (ha : IsBoundedContDiffVec b 1 a)
    (hosc : ∀ y, ‖a y - a₀‖ ≤ 1 / 4) {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 0)
        (f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 0)
        (g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 1)
        (G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 1)
        (G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 1)
        (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (p : Lp ℝ 2 (volume.restrict (H : Set (WithLp 2 (ℝ × E))))),
        IsWeakFlattenedStokes b a ν isDirichlet
          (Wkp.value 0 f₀) (fun i => Wkp.value 0 (f' i))
          (Wkp.value 1 g)
          (Wkp.firstOrder 0 G₀) (fun i => Wkp.firstOrder 0 (G' i))
          u₀ u' p →
        ∃ (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 2)
          (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 2)
          (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 1),
          Wkp.firstOrder 1 U₀ = u₀ ∧
          (∀ i, Wkp.firstOrder 1 (U' i) = u' i) ∧
          Wkp.value 1 P = p ∧
          (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖ ≤
            C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) +
              (‖u₀‖ + ∑ i, ‖u' i‖) + ‖p‖) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  obtain ⟨Ct, hCt0, hCt⟩ :=
    stokes_halfSpace_tangential_regularity b ha hosc hν isDirichlet
  obtain ⟨Cn, hCn0, hCn⟩ :=
    stokes_halfSpace_normal_recovery b 0 ha hν isDirichlet
  let C : ℝ := Cn * (1 + Ct) + 1
  refine ⟨C, by positivity, fun f₀ f' g G₀ G' u₀ u' p hsol => ?_⟩
  have hf0_v : Wkp.value 0 f₀ = f₀ := Wkp.value_zero f₀
  have hf'_v : (fun i => Wkp.value 0 (f' i)) = f' := funext fun i => Wkp.value_zero (f' i)
  have hg_v : Wkp.value 1 g = W1p.value g := Wkp.value_one g
  have hG0_f : Wkp.firstOrder 0 G₀ = G₀ := Wkp.firstOrder_zero G₀
  have hG'_f : (fun i => Wkp.firstOrder 0 (G' i)) = G' :=
    funext fun i => Wkp.firstOrder_zero (G' i)
  have hu0_f : Wkp.firstOrder 0 (u₀ : Wkp volume H 2 1) = u₀ := Wkp.firstOrder_zero u₀
  have hu'_f : (fun i => Wkp.firstOrder 0 (u' i : Wkp volume H 2 1)) = u' :=
    funext fun i => Wkp.firstOrder_zero (u' i)
  have hp_v : Wkp.value 0 (p : Wkp volume H 2 0) = p := Wkp.value_zero p
  have hsol0 : IsWeakFlattenedStokes b a ν isDirichlet
      f₀ f' (W1p.value g) G₀ G' u₀ u' p := by
    rwa [hf0_v, hf'_v, hg_v, hG0_f, hG'_f] at hsol
  obtain ⟨du₀, du', dp, hdu₀, hdu', hdp, hdt_bd⟩ := hCt f₀ f' g G₀ G' u₀ u' p hsol0
  have hsol_n : IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value 0 f₀) (fun i => Wkp.value 0 (f' i)) (Wkp.value 1 g) G₀ G'
      (Wkp.firstOrder 0 (u₀ : Wkp volume H 2 1))
      (fun i => Wkp.firstOrder 0 (u' i : Wkp volume H 2 1))
      (Wkp.value 0 (p : Wkp volume H 2 0)) := by
    rw [hf0_v, hf'_v, hg_v, hu0_f, hu'_f, hp_v]
    exact hsol0
  obtain ⟨U₀, U', P, hU₀_low, hU'_low, hP_low, hU_bd⟩ :=
    hCn f₀ f' g G₀ G' u₀ u' p du₀ du' dp hsol_n
      (fun γ => by
        have h1 : Wkp.value 1 (u₀ : Wkp volume H 2 1) = W1p.value u₀ := Wkp.value_one u₀
        have h2 : Wkp.value 1 (du₀ γ : Wkp volume H 2 1) = W1p.value (du₀ γ) :=
          Wkp.value_one (du₀ γ)
        rw [h1, h2]; exact hdu₀ γ)
      (fun γ i => by
        have h1 : Wkp.value 1 (u' i : Wkp volume H 2 1) = W1p.value (u' i) :=
          Wkp.value_one (u' i)
        have h2 : Wkp.value 1 (du' γ i : Wkp volume H 2 1) = W1p.value (du' γ i) :=
          Wkp.value_one (du' γ i)
        rw [h1, h2]; exact hdu' γ i)
      (fun γ => by
        have h1 : Wkp.value 0 (p : Wkp volume H 2 0) = p := Wkp.value_zero p
        have h2 : Wkp.value 0 (dp γ : Wkp volume H 2 0) = dp γ := Wkp.value_zero (dp γ)
        rw [h1, h2]; exact hdp γ)
  refine ⟨U₀, U', P, ?_, ?_, ?_, ?_⟩
  · rw [Wkp.firstOrder_one]; exact hU₀_low
  · intro i; rw [Wkp.firstOrder_one]; exact hU'_low i
  · rw [Wkp.value_succ, Wkp.value_zero]; exact hP_low
  · let R : ℝ := (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
      (‖G₀‖ + ∑ i : ι, ‖G' i‖) + (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖
    have hR_nn : 0 ≤ R := by
      dsimp only [R]
      have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
      have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (G' i)
      have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
      linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg G₀, norm_nonneg u₀,
        norm_nonneg p, h1, h2, h3]
    have hG_nn : 0 ≤ ‖G₀‖ + ∑ i : ι, ‖G' i‖ :=
      add_nonneg (norm_nonneg G₀) (Finset.sum_nonneg fun i _ => norm_nonneg (G' i))
    have hdt_R : (∑ γ : ι, ‖(du₀ γ : Wkp volume H 2 1)‖) +
          (∑ γ : ι, ∑ i : ι, ‖(du' γ i : Wkp volume H 2 1)‖) +
          (∑ γ : ι, ‖(dp γ : Wkp volume H 2 0)‖) ≤ Ct * R := hdt_bd
    have hU_bd' : (‖U₀‖ + ∑ i : ι, ‖U' i‖) + ‖P‖ ≤
        Cn * ((‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
          (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖ +
          (∑ γ : ι, ‖(du₀ γ : Wkp volume H 2 1)‖) +
          (∑ γ : ι, ∑ i : ι, ‖(du' γ i : Wkp volume H 2 1)‖) +
          (∑ γ : ι, ‖(dp γ : Wkp volume H 2 0)‖)) := hU_bd
    have hmid : (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
          (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖ +
          (∑ γ : ι, ‖(du₀ γ : Wkp volume H 2 1)‖) +
          (∑ γ : ι, ∑ i : ι, ‖(du' γ i : Wkp volume H 2 1)‖) +
          (∑ γ : ι, ‖(dp γ : Wkp volume H 2 0)‖) ≤ (1 + Ct) * R := by
      have hbase : (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
          (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖ ≤ R := by
        dsimp only [R]; linarith only [hG_nn]
      linarith only [hbase, hdt_R]
    calc (‖U₀‖ + ∑ i : ι, ‖U' i‖) + ‖P‖
        ≤ Cn * ((1 + Ct) * R) := hU_bd'.trans (mul_le_mul_of_nonneg_left hmid hCn0.le)
      _ = (Cn * (1 + Ct)) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hR_nn

private theorem stokes_halfSpace_higher_regularity_succ
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool)
    (ih :
      let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
      ∃ C : ℝ, 0 < C ∧
        ∀ (f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
          (f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
          (g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
          (G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
          (G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
          (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
          (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
          (p : Lp ℝ 2 (volume.restrict (H : Set (WithLp 2 (ℝ × E))))),
          IsWeakFlattenedStokes b a ν isDirichlet
            (Wkp.value m f₀) (fun i => Wkp.value m (f' i))
            (Wkp.value (m + 1) g)
            (Wkp.firstOrder m G₀) (fun i => Wkp.firstOrder m (G' i))
            u₀ u' p →
          ∃ (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
            (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
            (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1)),
            Wkp.firstOrder (m + 1) U₀ = u₀ ∧
            (∀ i, Wkp.firstOrder (m + 1) (U' i) = u' i) ∧
            Wkp.value (m + 1) P = p ∧
            (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖ ≤
              C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) +
                (‖u₀‖ + ∑ i, ‖u' i‖) + ‖p‖)) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
        (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (p : Lp ℝ 2 (volume.restrict (H : Set (WithLp 2 (ℝ × E))))),
        IsWeakFlattenedStokes b a ν isDirichlet
          (Wkp.value (m + 1) f₀) (fun i => Wkp.value (m + 1) (f' i))
          (Wkp.value (m + 2) g)
          (Wkp.firstOrder (m + 1) G₀) (fun i => Wkp.firstOrder (m + 1) (G' i))
          u₀ u' p →
        ∃ (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 3))
          (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 3))
          (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2)),
          Wkp.firstOrder (m + 2) U₀ = u₀ ∧
          (∀ i, Wkp.firstOrder (m + 2) (U' i) = u' i) ∧
          Wkp.value (m + 2) P = p ∧
          (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖ ≤
            C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) +
              (‖u₀‖ + ∑ i, ‖u' i‖) + ‖p‖) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  obtain ⟨Cih, hCih0, hCih⟩ := ih
  obtain ⟨Cd, hCd0, hCd⟩ := stokes_halfSpace_tangential_diff b m ha hν isDirichlet
  obtain ⟨Cn, hCn0, hCn⟩ := stokes_halfSpace_normal_recovery b (m + 1) ha hν isDirichlet
  let Dτ2 : ι → Wkp volume H 2 (m + 2) →L[ℝ] Wkp volume H 2 (m + 1) :=
    fun γ => wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b γ))
  let Dτ1 : ι → Wkp volume H 2 (m + 1) →L[ℝ] Wkp volume H 2 m :=
    fun γ => wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b γ))
  let Kd : ℝ := (∑ γ : ι, (‖Dτ2 γ‖ + ‖Dτ1 γ‖)) + 1
  have hKd_pos : 0 < Kd := by
    have h1 := Finset.sum_nonneg fun γ (_ : γ ∈ Finset.univ) =>
      add_nonneg (norm_nonneg (Dτ2 γ)) (norm_nonneg (Dτ1 γ))
    dsimp only [Kd]; linarith
  have hDτ2_le : ∀ γ z, ‖Dτ2 γ z‖ ≤ Kd * ‖z‖ := fun γ z =>
    ((Dτ2 γ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 : ‖Dτ2 γ‖ + ‖Dτ1 γ‖ ≤ ∑ δ : ι, (‖Dτ2 δ‖ + ‖Dτ1 δ‖) :=
        Finset.single_le_sum (fun δ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ γ)
      dsimp only [Kd]; linarith [norm_nonneg (Dτ1 γ)]) (norm_nonneg z))
  have hDτ1_le : ∀ γ z, ‖Dτ1 γ z‖ ≤ Kd * ‖z‖ := fun γ z =>
    ((Dτ1 γ).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by
      have h1 : ‖Dτ2 γ‖ + ‖Dτ1 γ‖ ≤ ∑ δ : ι, (‖Dτ2 δ‖ + ‖Dτ1 δ‖) :=
        Finset.single_le_sum (fun δ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ γ)
      dsimp only [Kd]; linarith [norm_nonneg (Dτ2 γ)]) (norm_nonneg z))
  let n : ℝ := (Fintype.card ι : ℝ)
  let Kstep : ℝ := Cih * (Cd * (1 + Cih) + Kd * Cih)
  let C : ℝ := Cn * (1 + Cih + n * Kstep) + 1
  refine ⟨C, by positivity, fun f₀ f' g G₀ G' u₀ u' p hsol => ?_⟩
  let R := (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
    (‖G₀‖ + ∑ i : ι, ‖G' i‖) + (‖u₀‖ + ∑ i : ι, ‖u' i‖) + ‖p‖
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (f' i)
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (G' i)
    have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
    linarith only [norm_nonneg f₀, norm_nonneg g, norm_nonneg G₀, norm_nonneg u₀,
      norm_nonneg p, h1, h2, h3]
  -- Step 1: Lower data to order `m` and apply IH to obtain `(U₀_m, U'_m, P_m)`
  have hsol_low : IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value m (Wkp.lowerOrder m f₀))
      (fun i => Wkp.value m (Wkp.lowerOrder m (f' i)))
      (Wkp.value (m + 1) (Wkp.lowerOrder (m + 1) g))
      (Wkp.firstOrder m (Wkp.lowerOrder (m + 1) G₀))
      (fun i => Wkp.firstOrder m (Wkp.lowerOrder (m + 1) (G' i)))
      u₀ u' p := by
    simpa only [← Wkp.value_succ, ← Wkp.firstOrder_succ] using hsol
  obtain ⟨U₀_m, U'_m, P_m, hU₀m_fo, hU'm_fo, hPm_val, hUm_bd0⟩ :=
    hCih (Wkp.lowerOrder m f₀) (fun i => Wkp.lowerOrder m (f' i))
      (Wkp.lowerOrder (m + 1) g) (Wkp.lowerOrder (m + 1) G₀)
      (fun i => Wkp.lowerOrder (m + 1) (G' i)) u₀ u' p hsol_low
  have hUm_bd : (‖U₀_m‖ + ∑ i : ι, ‖U'_m i‖) + ‖P_m‖ ≤ Cih * R := by
    refine hUm_bd0.trans (mul_le_mul_of_nonneg_left ?_ hCih0.le)
    have hf0 : ‖Wkp.lowerOrder m f₀‖ ≤ ‖f₀‖ := Wkp.norm_lowerOrder_le m f₀
    have hf' : ∑ i : ι, ‖Wkp.lowerOrder m (f' i)‖ ≤ ∑ i : ι, ‖f' i‖ :=
      Finset.sum_le_sum fun i _ => Wkp.norm_lowerOrder_le m (f' i)
    have hg : ‖Wkp.lowerOrder (m + 1) g‖ ≤ ‖g‖ := Wkp.norm_lowerOrder_le (m + 1) g
    have hG0 : ‖Wkp.lowerOrder (m + 1) G₀‖ ≤ ‖G₀‖ :=
      Wkp.norm_lowerOrder_le (m + 1) G₀
    have hG' : ∑ i : ι, ‖Wkp.lowerOrder (m + 1) (G' i)‖ ≤ ∑ i : ι, ‖G' i‖ :=
      Finset.sum_le_sum fun i _ => Wkp.norm_lowerOrder_le (m + 1) (G' i)
    dsimp only [R]; linarith only [hf0, hf', hg, hG0, hG']
  -- Step 2: Tangential differentiation + IH for each direction `γ : ι`
  have hsol_m : IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value (m + 1) f₀) (fun i => Wkp.value (m + 1) (f' i))
      (Wkp.value (m + 2) g)
      (Wkp.firstOrder (m + 1) G₀) (fun i => Wkp.firstOrder (m + 1) (G' i))
      (Wkp.firstOrder (m + 1) U₀_m) (fun i => Wkp.firstOrder (m + 1) (U'_m i))
      (Wkp.value (m + 1) P_m) := by
    have hU'eq : (fun i => Wkp.firstOrder (m + 1) (U'_m i)) = u' := funext hU'm_fo
    rw [hU₀m_fo, hU'eq, hPm_val]; exact hsol
  have hstep_ex : ∀ γ : ι,
      ∃ (du₀_γ : Wkp volume H 2 (m + 2))
        (du'_γ : ι → Wkp volume H 2 (m + 2))
        (dp_γ : Wkp volume H 2 (m + 1)),
        Wkp.value (m + 2) du₀_γ = Wkp.value (m + 1) (Dτ2 γ U₀_m) ∧
        (∀ i, Wkp.value (m + 2) (du'_γ i) = Wkp.value (m + 1) (Dτ2 γ (U'_m i))) ∧
        Wkp.value (m + 1) dp_γ = Wkp.value m (Dτ1 γ P_m) ∧
        (‖du₀_γ‖ + ∑ i, ‖du'_γ i‖) + ‖dp_γ‖ ≤ Kstep * R := fun γ => by
    obtain ⟨F₀, F', gt, Gt₀, Gt', hsol_γ, hdata_γ⟩ :=
      hCd f₀ f' g G₀ G' U₀_m U'_m P_m hsol_m γ
    obtain ⟨du₀_γ, du'_γ, dp_γ, hdu₀_fo, hdu'_fo, hdp_val, hdu_bd⟩ :=
      hCih F₀ F' gt Gt₀ Gt'
        (Wkp.firstOrder m (Dτ2 γ U₀_m)) (fun i => Wkp.firstOrder m (Dτ2 γ (U'_m i)))
        (Wkp.value m (Dτ1 γ P_m)) hsol_γ
    refine ⟨du₀_γ, du'_γ, dp_γ, ?_, ?_, hdp_val, ?_⟩
    · rw [← Wkp.value_firstOrder (m + 1) du₀_γ, hdu₀_fo, Wkp.value_firstOrder]
    · intro i
      rw [← Wkp.value_firstOrder (m + 1) (du'_γ i), hdu'_fo i, Wkp.value_firstOrder]
    · have hdata_R : (‖F₀‖ + ∑ i : ι, ‖F' i‖) + ‖gt‖ +
            (‖Gt₀‖ + ∑ i : ι, ‖Gt' i‖) ≤ Cd * (1 + Cih) * R := by
        have h1 : (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
            (‖G₀‖ + ∑ i : ι, ‖G' i‖) ≤ R := by
          dsimp only [R]
          have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
          linarith only [norm_nonneg u₀, norm_nonneg p, h3]
        calc (‖F₀‖ + ∑ i : ι, ‖F' i‖) + ‖gt‖ +
              (‖Gt₀‖ + ∑ i : ι, ‖Gt' i‖)
            ≤ Cd * (R + Cih * R) :=
              hdata_γ.trans (mul_le_mul_of_nonneg_left (by linarith only [h1, hUm_bd]) hCd0.le)
          _ = Cd * (1 + Cih) * R := by ring
      have hsol_R : (‖Wkp.firstOrder m (Dτ2 γ U₀_m)‖ +
            ∑ i : ι, ‖Wkp.firstOrder m (Dτ2 γ (U'_m i))‖) +
            ‖Wkp.value m (Dτ1 γ P_m)‖ ≤ Kd * Cih * R := by
        have h1 : ‖Wkp.firstOrder m (Dτ2 γ U₀_m)‖ ≤ Kd * ‖U₀_m‖ :=
          (wkp_norm_firstOrder_le m _).trans (hDτ2_le γ U₀_m)
        have h2 : ∑ i : ι, ‖Wkp.firstOrder m (Dτ2 γ (U'_m i))‖ ≤
            Kd * ∑ i : ι, ‖U'_m i‖ := by
          calc ∑ i : ι, ‖Wkp.firstOrder m (Dτ2 γ (U'_m i))‖
              ≤ ∑ i : ι, Kd * ‖U'_m i‖ := Finset.sum_le_sum fun i _ =>
                (wkp_norm_firstOrder_le m _).trans (hDτ2_le γ (U'_m i))
            _ = Kd * ∑ i : ι, ‖U'_m i‖ := (Finset.mul_sum ..).symm
        have h3 : ‖Wkp.value m (Dτ1 γ P_m)‖ ≤ Kd * ‖P_m‖ :=
          (Wkp.norm_value_le m _).trans (hDτ1_le γ P_m)
        calc (‖Wkp.firstOrder m (Dτ2 γ U₀_m)‖ +
              ∑ i : ι, ‖Wkp.firstOrder m (Dτ2 γ (U'_m i))‖) +
              ‖Wkp.value m (Dτ1 γ P_m)‖
            ≤ Kd * ((‖U₀_m‖ + ∑ i : ι, ‖U'_m i‖) + ‖P_m‖) := by
              linarith only [h1, h2, h3]
          _ ≤ Kd * (Cih * R) := mul_le_mul_of_nonneg_left hUm_bd hKd_pos.le
          _ = Kd * Cih * R := by ring
      calc (‖du₀_γ‖ + ∑ i : ι, ‖du'_γ i‖) + ‖dp_γ‖
          ≤ Cih * (Cd * (1 + Cih) * R + Kd * Cih * R) :=
            hdu_bd.trans (mul_le_mul_of_nonneg_left (by linarith only [hdata_R, hsol_R]) hCih0.le)
        _ = Kstep * R := by dsimp only [Kstep]; ring
  choose du₀ du' dp hdu₀_val hdu'_val hdp_val hdu_bd using hstep_ex
  -- Step 3: Normal recovery at order `m + 1`
  have hdu₀_ld : ∀ γ : ι, HasWeakLineDerivOn volume H
      (Wkp.value (m + 2) U₀_m) (Wkp.value (m + 2) (du₀ γ))
      (WithLp.toLp 2 ((0 : ℝ), b γ)) := fun γ => by
    rw [hdu₀_val γ]
    exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) (m + 1)
      (WithLp.toLp 2 ((0 : ℝ), b γ)) U₀_m
  have hdu'_ld : ∀ (γ : ι) (i : ι), HasWeakLineDerivOn volume H
      (Wkp.value (m + 2) (U'_m i)) (Wkp.value (m + 2) (du' γ i))
      (WithLp.toLp 2 ((0 : ℝ), b γ)) := fun γ i => by
    rw [hdu'_val γ i]
    exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) (m + 1)
      (WithLp.toLp 2 ((0 : ℝ), b γ)) (U'_m i)
  have hdp_ld : ∀ γ : ι, HasWeakLineDerivOn volume H
      (Wkp.value (m + 1) P_m) (Wkp.value (m + 1) (dp γ))
      (WithLp.toLp 2 ((0 : ℝ), b γ)) := fun γ => by
    rw [hdp_val γ]
    exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) m
      (WithLp.toLp 2 ((0 : ℝ), b γ)) P_m
  obtain ⟨U₀, U', P, hU₀_low, hU'_low, hP_low, hU_bd⟩ :=
    hCn f₀ f' g (Wkp.firstOrder (m + 1) G₀) (fun i => Wkp.firstOrder (m + 1) (G' i))
      U₀_m U'_m P_m du₀ du' dp hsol_m hdu₀_ld hdu'_ld hdp_ld
  refine ⟨U₀, U', P, ?_, ?_, ?_, ?_⟩
  · rw [Wkp.firstOrder_succ, hU₀_low, hU₀m_fo]
  · intro i; rw [Wkp.firstOrder_succ, hU'_low i, hU'm_fo i]
  · rw [Wkp.value_succ, hP_low, hPm_val]
  · have hdata_R : (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ ≤ R := by
      dsimp only [R]
      have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (G' i)
      have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (u' i)
      linarith only [norm_nonneg G₀, norm_nonneg u₀, norm_nonneg p, h2, h3]
    have hdu_sum : (∑ γ : ι, ‖du₀ γ‖) + (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) +
          (∑ γ : ι, ‖dp γ‖) ≤ n * Kstep * R := by
      calc (∑ γ : ι, ‖du₀ γ‖) + (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) +
            (∑ γ : ι, ‖dp γ‖)
          = ∑ γ : ι, ((‖du₀ γ‖ + ∑ i : ι, ‖du' γ i‖) + ‖dp γ‖) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ ∑ _γ : ι, (Kstep * R) := Finset.sum_le_sum fun γ _ => hdu_bd γ
        _ = n * Kstep * R := by simp [n, mul_assoc]
    have htot_R : (‖f₀‖ + ∑ i : ι, ‖f' i‖) + ‖g‖ +
          (‖U₀_m‖ + ∑ i : ι, ‖U'_m i‖) + ‖P_m‖ + (∑ γ : ι, ‖du₀ γ‖) +
          (∑ γ : ι, ∑ i : ι, ‖du' γ i‖) + (∑ γ : ι, ‖dp γ‖) ≤
        (1 + Cih + n * Kstep) * R := by
      linarith only [hdata_R, hUm_bd, hdu_sum]
    calc (‖U₀‖ + ∑ i : ι, ‖U' i‖) + ‖P‖
        ≤ Cn * ((1 + Cih + n * Kstep) * R) :=
          hU_bd.trans (mul_le_mul_of_nonneg_left htot_R hCn0.le)
      _ = (Cn * (1 + Cih + n * Kstep)) * R := by ring
      _ ≤ C * R := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hR_nn

/-- **Higher-order elliptic shift for the flattened half-space Stokes system**:
on `H = normalHalfSpace 0 ⊆ WithLp 2 (ℝ × E)` with `a ∈ C_b^{m+1}` and
`‖a - a₀‖ ≤ 1 / 4`, every weak solution `(u₀, u', p) ∈ H¹(H) × L²(H)` with data
`(f₀, f') ∈ H^m(H)`, `g ∈ H^{m+1}(H)`, and `(G₀, G') ∈ H^{m+1}(H)` lifts to
`(U₀, U', P) ∈ H^{m+2}(H) × H^{m+1}(H)` with a uniform shift estimate. -/
theorem stokes_halfSpace_higher_regularity [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} {a₀ : E} (ha : IsBoundedContDiffVec b (m + 1) a)
    (hosc : ∀ y, ‖a y - a₀‖ ≤ 1 / 4) {ν : ℝ} (hν : 0 < ν) (isDirichlet : Bool) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
        (f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 m)
        (g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1))
        (u₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (u' : ι → W1p (volume : Measure (WithLp 2 (ℝ × E))) H 2)
        (p : Lp ℝ 2 (volume.restrict (H : Set (WithLp 2 (ℝ × E))))),
        IsWeakFlattenedStokes b a ν isDirichlet
          (Wkp.value m f₀) (fun i => Wkp.value m (f' i))
          (Wkp.value (m + 1) g)
          (Wkp.firstOrder m G₀) (fun i => Wkp.firstOrder m (G' i))
          u₀ u' p →
        ∃ (U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
          (U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 2))
          (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H 2 (m + 1)),
          Wkp.firstOrder (m + 1) U₀ = u₀ ∧
          (∀ i, Wkp.firstOrder (m + 1) (U' i) = u' i) ∧
          Wkp.value (m + 1) P = p ∧
          (‖U₀‖ + ∑ i, ‖U' i‖) + ‖P‖ ≤
            C * ((‖f₀‖ + ∑ i, ‖f' i‖) + ‖g‖ + (‖G₀‖ + ∑ i, ‖G' i‖) +
              (‖u₀‖ + ∑ i, ‖u' i‖) + ‖p‖) := by
  revert ha
  induction m with
  | zero =>
    intro ha
    exact stokes_halfSpace_higher_regularity_zero b ha hosc hν isDirichlet
  | succ m ih =>
    intro ha
    exact stokes_halfSpace_higher_regularity_succ b m ha hν isDirichlet
      (ih (ha.of_le (Nat.le_succ (m + 1))))

end HigherOrder

end TauCeti.PDE
