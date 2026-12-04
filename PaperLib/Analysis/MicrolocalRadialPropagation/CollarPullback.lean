module

public import PaperLib.Analysis.MicrolocalRadialPropagation.PrincipalSymbol
public import PaperLib.Analysis.MicrolocalRadialPropagation.SobolevDuality

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collar Pullbacks and Exponential Tail Multiplier Bounds

Provides uniform derivative bounds for smooth functions pulled back from $[0, \varepsilon / 4]
\times \partial X$ to logarithmic collar coordinates, together with the $O(e^R)$ operator-norm
bound for Hadamard remainder multipliers on Bessel potential spaces:

- `Microlocal.collarRadCut`, `Microlocal.bounded_derivs_collarRadCut`: smooth radial collar cutoff
  equal to $1$ on $(-\infty, \log(\varepsilon / 5)]$ and $0$ on $[\log(2\varepsilon / 9), \infty)$.
- `Microlocal.collarLeftCut`, `Microlocal.contDiff_collarLeftCut`,
  `Microlocal.bounded_derivs_collarLeftCut`: smooth left-tail cutoff equal to $1$ on $(-\infty, R]$
  and $0$ on $[R + 1, \infty)$.
- `Microlocal.bounded_derivs_collarPullback_of_contDiffOn`,
  `Microlocal.contDiffOn_collar_smooth`: global derivative bounds for log-collar pullbacks.
- `Microlocal.exists_norm_smulBoundedCLM_leftTail_exp_le`: $O(e^R)$ operator-norm bound via
  translation invariance (`norm_smulBoundedCLM_translate`).

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: Hadamard remainder and
  log-collar multiplier bounds for Melrose's $\mathrm{b}$-calculus.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap LineDeriv BesselPotentialSpace
open Bundle MeasureTheory Set Filter

noncomputable section

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

section CollarPullbackBounds

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

private lemma iteratedFDeriv_const_zero_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (x : E) : iteratedFDeriv ℝ j (fun _ : E ↦ (0 : ℂ)) x = 0 := by
  cases j with
  | zero => ext m; simp
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]

private lemma iteratedFDerivWithin_const_zero_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (j : ℕ) (S : Set E) (x : E) :
    iteratedFDerivWithin ℝ j (fun _ : E ↦ (0 : ℂ)) S x = 0 := by
  cases j with
  | zero => ext m; simp
  | succ k => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]

/-- Smooth radial collar cutoff equal to `1` for `x ≤ log (c.eps / 5)` and `0` for
`x ≥ log (c.eps * 2 / 9)`. -/
def collarRadCut (c : RhoCollar ρ) (x : ℝ) : ℂ :=
  ((1 - Real.smoothTransition
    ((x - Real.log (c.eps / 5)) /
      (Real.log (c.eps * 2 / 9) - Real.log (c.eps / 5))) : ℝ) : ℂ)

lemma log_div_five_lt_log_two_ninths (c : RhoCollar ρ) :
    Real.log (c.eps / 5) < Real.log (c.eps * 2 / 9) :=
  Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])

lemma log_two_ninths_lt_log_div_four (c : RhoCollar ρ) :
    Real.log (c.eps * 2 / 9) < Real.log (c.eps / 4) :=
  Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])

lemma contDiff_collarRadCut (c : RhoCollar ρ) : ContDiff ℝ ∞ (collarRadCut c) :=
  Complex.ofRealCLM.contDiff.comp <|
    contDiff_const.sub <|
      Real.smoothTransition.contDiff.comp <|
        (contDiff_id.sub contDiff_const).div_const _

lemma collarRadCut_eq_one_of_le (c : RhoCollar ρ) {x : ℝ} (hx : x ≤ Real.log (c.eps / 5)) :
    collarRadCut c x = 1 := by
  have hden : 0 < Real.log (c.eps * 2 / 9) - Real.log (c.eps / 5) :=
    sub_pos.mpr (log_div_five_lt_log_two_ninths c)
  have hle :
      (x - Real.log (c.eps / 5)) / (Real.log (c.eps * 2 / 9) - Real.log (c.eps / 5)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hden.le
  simp [collarRadCut, Real.smoothTransition.zero_of_nonpos hle]

lemma collarRadCut_eq_zero_of_ge (c : RhoCollar ρ) {x : ℝ}
    (hx : Real.log (c.eps * 2 / 9) ≤ x) :
    collarRadCut c x = 0 := by
  have hden : 0 < Real.log (c.eps * 2 / 9) - Real.log (c.eps / 5) :=
    sub_pos.mpr (log_div_five_lt_log_two_ninths c)
  have hge :
      1 ≤ (x - Real.log (c.eps / 5)) / (Real.log (c.eps * 2 / 9) - Real.log (c.eps / 5)) :=
    (one_le_div hden).mpr (by linarith)
  simp [collarRadCut, Real.smoothTransition.one_of_one_le hge]

lemma bounded_derivs_collarRadCut (c : RhoCollar ρ) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ m (collarRadCut c) x‖ ≤ C :=
  bounded_derivs_of_eventually_const (contDiff_collarRadCut c)
    (a := Real.log (c.eps / 5)) (b := Real.log (c.eps * 2 / 9))
    (fun x hx ↦ by rw [collarRadCut_eq_one_of_le c hx, collarRadCut_eq_one_of_le c le_rfl])
    (fun x hx ↦ by rw [collarRadCut_eq_zero_of_ge c hx, collarRadCut_eq_zero_of_ge c le_rfl])

/-- Smooth left-tail radial cutoff equal to `1` for `x ≤ R` and `0` for `R + 1 ≤ x`. -/
def collarLeftCut (R x : ℝ) : ℂ :=
  ((1 - Real.smoothTransition (x - R) : ℝ) : ℂ)

lemma contDiff_collarLeftCut (R : ℝ) : ContDiff ℝ ∞ (collarLeftCut R) :=
  Complex.ofRealCLM.contDiff.comp <|
    contDiff_const.sub <| Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma collarLeftCut_eq_one_of_le (R : ℝ) {x : ℝ} (hx : x ≤ R) : collarLeftCut R x = 1 := by
  simp [collarLeftCut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

lemma collarLeftCut_eq_zero_of_ge (R : ℝ) {x : ℝ} (hx : R + 1 ≤ x) :
    collarLeftCut R x = 0 := by
  simp [collarLeftCut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - R)]

lemma bounded_derivs_collarLeftCut (R : ℝ) :
    ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ m (collarLeftCut R) x‖ ≤ C :=
  bounded_derivs_of_eventually_const (contDiff_collarLeftCut R) (a := R) (b := R + 1)
    (fun x hx ↦ by rw [collarLeftCut_eq_one_of_le R hx, collarLeftCut_eq_one_of_le R le_rfl])
    (fun x hx ↦ by rw [collarLeftCut_eq_zero_of_ge R hx, collarLeftCut_eq_zero_of_ge R le_rfl])

/-- Uniform derivative bounds for the log-collar pullback
`p ↦ χ (p 0) * F (exp (p 0), tailCoord p)` when `F` is smooth on `[0, ε / 4] × ℝⁿ` with
compact spatial support and `χ` vanishes above some `b < log (ε / 4)`. -/
lemma bounded_derivs_collarPullback_of_contDiffOn (c : RhoCollar ρ)
    {K : Set (TauCeti.CoordinateSpace n)} (hK : IsCompact K)
    {F : ℝ × TauCeti.CoordinateSpace n → ℂ}
    (hF_cd : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) (c.eps / 4) ×ˢ univ))
    (hF_zero : ∀ q : ℝ × TauCeti.CoordinateSpace n, q.2 ∉ K → F q = 0)
    {χ : ℝ → ℂ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_bd : ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ m χ x‖ ≤ C)
    {b : ℝ} (hb : b < Real.log (c.eps / 4)) (hχ_zero : ∀ x : ℝ, b ≤ x → χ x = 0) :
    ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
        χ (p 0) * F (Real.exp (p 0), tailCoord p)) ∧
      ∀ m : ℕ, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
        ‖iteratedFDeriv ℝ m
          (fun q : TauCeti.CoordinateSpace (n + 1) ↦
            χ (q 0) * F (Real.exp (q 0), tailCoord q)) p‖ ≤ C := by
  let S : Set (ℝ × TauCeti.CoordinateSpace n) := Icc (0 : ℝ) (c.eps / 4) ×ˢ univ
  have hS_ud : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (by linarith [c.eps_pos])).prod uniqueDiffOn_univ
  let U₀ : Set (TauCeti.CoordinateSpace (n + 1)) := {p | p 0 < Real.log (c.eps / 4)}
  have hU₀_open : IsOpen U₀ := isOpen_lt (headCLM n).continuous continuous_const
  let Φ : TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n :=
    fun p ↦ (Real.exp (p 0), tailCoord p)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    (Real.contDiff_exp.comp (headCLM n).contDiff).prodMk (tailCLM n).contDiff
  have hΦ_maps : MapsTo Φ U₀ S := fun p hp ↦ by
    refine ⟨⟨(Real.exp_pos _).le, ?_⟩, trivial⟩
    have hpos : 0 < c.eps / 4 := by linarith [c.eps_pos]
    calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 4)) := Real.exp_le_exp.mpr hp.le
      _ = c.eps / 4 := Real.exp_log hpos
  have hF_bd : ∀ j : ℕ, ∃ C_F : ℝ, 0 ≤ C_F ∧
      ∀ q ∈ S, ‖iteratedFDerivWithin ℝ j F S q‖ ≤ C_F := by
    intro j
    have hcont : ContinuousOn (fun q ↦ ‖iteratedFDerivWithin ℝ j F S q‖) S :=
      (hF_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hS_ud).norm
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      (hcont.mono (prod_mono Subset.rfl (subset_univ _)))
    refine ⟨max M 0, le_max_right _ _, fun q hq ↦ ?_⟩
    by_cases hqK : q.2 ∈ K
    · have hqM := hM q ⟨hq.1, hqK⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hqM
      exact hqM.trans (le_max_left _ _)
    · have hop : IsOpen (univ ×ˢ Kᶜ : Set (ℝ × TauCeti.CoordinateSpace n)) :=
        isOpen_univ.prod hK.isClosed.isOpen_compl
      have hev : F =ᶠ[𝓝[S] q] fun _ ↦ (0 : ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hop.mem_nhds ⟨trivial, hqK⟩)] with r hr
        exact hF_zero r hr.2
      rw [hev.iteratedFDerivWithin_eq (hF_zero q hqK),
        iteratedFDerivWithin_const_zero_aux, norm_zero]
      exact le_max_right _ _
  let D : ℝ := max 1 (c.eps / 4 + 1)
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hΦ_bd : ∀ j : ℕ, 1 ≤ j →
      ∀ p ∈ U₀, ‖iteratedFDerivWithin ℝ j Φ U₀ p‖ ≤ D ^ j := by
    intro j hj p hp
    rw [iteratedFDerivWithin_of_isOpen j hU₀_open hp]
    have hsplit : Φ = (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n) ∘
        fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) +
        (ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n) := by
      funext q; ext <;> simp [Φ]
    have hexp_cd : ContDiff ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) :=
      Real.contDiff_exp.comp (headCLM n).contDiff
    have h1_cd : ContDiff ℝ ∞ (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n) ∘
        fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) :=
      (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n)).contDiff.comp hexp_cd
    have h2_cd : ContDiff ℝ ∞
        (((ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n) :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ × TauCeti.CoordinateSpace n) :
          TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n) :=
      ContinuousLinearMap.contDiff _
    rw [hsplit, iteratedFDeriv_add (h1_cd.of_le (by exact_mod_cast le_top))
      (h2_cd.of_le (by exact_mod_cast le_top))]
    have hpart1 : ‖iteratedFDeriv ℝ j
        (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n) ∘
          fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) p‖ ≤ c.eps / 4 := by
      rw [(ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n)).iteratedFDeriv_comp_left
        hexp_cd.contDiffAt (by exact_mod_cast le_top)]
      have hle1 := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
        (ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n))
        (iteratedFDeriv ℝ j (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) p)
      have hinl : ‖ContinuousLinearMap.inl ℝ ℝ (TauCeti.CoordinateSpace n)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Prod.norm_def]
      have hhead : ‖iteratedFDeriv ℝ j
          (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (q 0)) p‖ ≤ Real.exp (p 0) := by
        change ‖iteratedFDeriv ℝ j (Real.exp ∘ headCLM n) p‖ ≤ _
        rw [(headCLM n).iteratedFDeriv_comp_right Real.contDiff_exp p (by exact_mod_cast le_top)]
        calc ‖(iteratedFDeriv ℝ j Real.exp (p 0)).compContinuousLinearMap fun _ ↦ headCLM n‖
            ≤ ‖iteratedFDeriv ℝ j Real.exp (p 0)‖ * ∏ _ : Fin j, ‖headCLM n‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖iteratedFDeriv ℝ j Real.exp (p 0)‖ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_one₀ (norm_nonneg _) (norm_headCLM_le n)
          _ = Real.exp (p 0) := by
              rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              have hexp_d : iteratedDeriv j Real.exp (p 0) = Real.exp (p 0) := by
                have h := congrFun (iteratedDeriv_exp_const_mul j (1 : ℝ)) (p 0)
                simpa using h
              rw [hexp_d, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (p 0) ≤ c.eps / 4 := by
        calc Real.exp (p 0) ≤ Real.exp (Real.log (c.eps / 4)) := Real.exp_le_exp.mpr hp.le
          _ = c.eps / 4 := Real.exp_log (by linarith [c.eps_pos])
      exact hle1.trans ((mul_le_mul hinl hhead (norm_nonneg _) zero_le_one).trans (by linarith))
    have hpart2 : ‖iteratedFDeriv ℝ j
        (((ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n) :
          TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ × TauCeti.CoordinateSpace n) :
          TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n) p‖ ≤ 1 := by
      cases j with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
          have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [Prod.norm_def]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hinr (norm_tailCLM_le n) (norm_nonneg _) zero_le_one).trans (by norm_num))
        | succ m =>
          let L := (ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n)).comp (tailCLM n)
          rw [← norm_iteratedFDeriv_fderiv]
          have hfderiv : fderiv ℝ (L : TauCeti.CoordinateSpace (n + 1) →
              ℝ × TauCeti.CoordinateSpace n) = fun _ ↦ L := funext fun _ ↦ L.fderiv
          rw [hfderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
          exact zero_le_one
    exact ((norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans (le_max_right _ _))).trans
      (le_self_pow₀ hD_ge1 (by omega))
  have hH_bd : ∀ j : ℕ, ∃ B_H : ℝ, 0 ≤ B_H ∧ ∀ p ∈ U₀,
      ‖iteratedFDeriv ℝ j (F ∘ Φ) p‖ ≤ B_H := by
    intro j
    choose C_F hC_F_nn hC_F using hF_bd
    let Cmax : ℝ := ∑ r ∈ Finset.range (j + 1), C_F r
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun r _ ↦ hC_F_nn r
    refine ⟨(j.factorial : ℝ) * Cmax * D ^ j, by positivity, fun p hp ↦ ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen j hU₀_open hp]
    refine norm_iteratedFDerivWithin_comp_le hF_cd hΦ_cd.contDiffOn (by exact_mod_cast le_top)
      hS_ud hU₀_open.uniqueDiffOn hΦ_maps hp (fun r hr ↦ ?_)
      (fun r hr1 _ ↦ hΦ_bd r hr1 p hp)
    exact (hC_F r (Φ p) (hΦ_maps hp)).trans
      (Finset.single_le_sum (fun m _ ↦ hC_F_nn m) (Finset.mem_range.mpr (by omega)))
  obtain ⟨hχH_cd, hχH_bd⟩ := bounded_derivs_comp_head (n := n) hχ_cd hχ_bd
  let g : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦ χ (p 0) * (F ∘ Φ) p
  have hg_cd : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    by_cases hp : p ∈ U₀
    · exact hχH_cd.contDiffAt.mul ((hF_cd.comp hΦ_cd.contDiffOn hΦ_maps).contDiffAt
        (hU₀_open.mem_nhds hp))
    · have hgt : b < p 0 := lt_of_lt_of_le hb (not_lt.mp hp)
      have hop : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | b < q 0} :=
        isOpen_lt continuous_const (headCLM n).continuous
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hop.mem_nhds hgt] with q hq
      simp only [g, hχ_zero (q 0) hq.le, zero_mul]
  refine ⟨hg_cd, fun m ↦ ?_⟩
  choose C_χ hC_χ using hχH_bd
  choose B_H hB_H_nn hB_H using hH_bd
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * max (C_χ j) 0 * B_H (m - j),
    fun p ↦ ?_⟩
  by_cases hp : p ∈ U₀
  · have hH_on : ContDiffOn ℝ ∞ (F ∘ Φ) U₀ := hF_cd.comp hΦ_cd.contDiffOn hΦ_maps
    have hmul_le := norm_iteratedFDerivWithin_mul_le (n := m) hχH_cd.contDiffOn hH_on
      hU₀_open.uniqueDiffOn hp (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen m hU₀_open hp] at hmul_le
    refine hmul_le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [iteratedFDerivWithin_of_isOpen j hU₀_open hp,
      iteratedFDerivWithin_of_isOpen (m - j) hU₀_open hp]
    have h1 :
        ‖iteratedFDeriv ℝ j (fun q : TauCeti.CoordinateSpace (n + 1) ↦ χ (q 0)) p‖ ≤
          max (C_χ j) 0 := (hC_χ j p).trans (le_max_left _ _)
    have h2 : ‖iteratedFDeriv ℝ (m - j) (F ∘ Φ) p‖ ≤ B_H (m - j) := hB_H (m - j) p hp
    have hmul := mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (m.choose j))
  · have hgt : b < p 0 := lt_of_lt_of_le hb (not_lt.mp hp)
    have hop : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | b < q 0} :=
      isOpen_lt continuous_const (headCLM n).continuous
    have hev : g =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hop.mem_nhds hgt] with q hq
      simp only [g, hχ_zero (q 0) hq.le, zero_mul]
    change ‖iteratedFDeriv ℝ m g p‖ ≤ _
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_zero_aux, norm_zero]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (hB_H_nn _)

/-- Smoothness on `[0, ε / 4] × ℝⁿ` of a smooth manifold function pulled back through a
boundary collar chart and multiplied by a compactly supported boundary cutoff. -/
lemma contDiffOn_collar_smooth [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη_cs : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hη_sub : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆
      (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target) :
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    ContDiffOn ℝ ∞
      (fun q : ℝ × TauCeti.CoordinateSpace n ↦
        let _ := Classical.dec (q.2 ∈ ei.target)
        if _ : q.2 ∈ ei.target then
          if ht : q.1 ∈ Ico (0 : ℝ) c.eps then
            η q.2 * f (collarParam c (ei.symm q.2) ht)
          else 0
        else 0)
      (Icc (0 : ℝ) (c.eps / 4) ×ˢ univ) := by
  intro ei
  let S : Set (ℝ × TauCeti.CoordinateSpace n) := Icc (0 : ℝ) (c.eps / 4) ×ˢ univ
  let K : Set (TauCeti.CoordinateSpace n) := tsupport (η : TauCeti.CoordinateSpace n → ℂ)
  let F : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦
    let _ := Classical.dec (q.2 ∈ ei.target)
    if _ : q.2 ∈ ei.target then
      if ht : q.1 ∈ Ico (0 : ℝ) c.eps then
        η q.2 * f (collarParam c (ei.symm q.2) ht)
      else 0
    else 0
  have hF_zero : ∀ r : ℝ × TauCeti.CoordinateSpace n, r.2 ∉ K → F r = 0 := fun r hr ↦ by
    dsimp only [F]
    by_cases hzt : r.2 ∈ ei.target
    · rw [dite_eq_left hzt]
      by_cases htm : r.1 ∈ Ico (0 : ℝ) c.eps
      · rw [dite_eq_left htm, image_eq_zero_of_notMem_tsupport hr, zero_mul]
      · exact dite_eq_right htm
    · exact dite_eq_right hzt
  intro q hq
  by_cases hzt : q.2 ∈ ei.target
  · let S_loc : Set (ℝ × TauCeti.CoordinateSpace n) := Icc (0 : ℝ) (c.eps / 4) ×ˢ ei.target
    let tMap : ℝ × TauCeti.CoordinateSpace n → NormalHalf c.eps := fun r ↦
      if hr : r.1 ∈ Ico (0 : ℝ) c.eps then
        ⟨TauCeti.EuclideanHalfSpace.normalRay r.1, by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hr.1]
          exact hr.2⟩
      else
        ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
          exact c.eps_pos⟩
    have ht_md : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡∂ 1) ∞
        tMap S_loc := by
      intro r hr
      rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
      have hbase := contMDiffOn_normalRay_of_nonneg (S := S_loc) contDiff_fst.contDiffOn
        (fun w hw ↦ hw.1.1) r hr
      have hmem : ∀ w ∈ S_loc, w.1 ∈ Ico (0 : ℝ) c.eps := fun w hw ↦
        ⟨hw.1.1, by linarith [c.eps_pos, hw.1.2]⟩
      refine hbase.congr (fun w hw ↦ ?_) ?_
      · change (tMap w).1 = _; dsimp only [tMap]; rw [dite_eq_left (hmem w hw)]
      · change (tMap r).1 = _; dsimp only [tMap]; rw [dite_eq_left (hmem r hr)]
    have hy_md : ContMDiffOn 𝓘(ℝ, ℝ × TauCeti.CoordinateSpace n) (𝓡 n) ∞
        (fun r ↦ ei.symm r.2) S_loc := by
      have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
        simpa [extChartAt, ei] using
          contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
      exact hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun _ hr ↦ hr.2
    have hf_cd : ContDiffOn ℝ ∞
        (fun r ↦ f (c.toDiffeomorph.symm (ei.symm r.2, tMap r)).1) S_loc :=
      contMDiffOn_iff_contDiffOn.mp <|
        (f.contMDiff.comp
          (contMDiff_subtype_val.comp c.toDiffeomorph.symm.contMDiff)).comp_contMDiffOn
          (hy_md.prodMk ht_md)
    have hη_cd : ContDiffOn ℝ ∞ (fun r : ℝ × TauCeti.CoordinateSpace n ↦ η r.2) S_loc :=
      η.smooth'.comp_contDiffOn contDiff_snd.contDiffOn
    have hloc_cd : ContDiffOn ℝ ∞ F S_loc := by
      refine (hη_cd.mul hf_cd).congr fun r hr ↦ ?_
      have hmem : r.1 ∈ Ico (0 : ℝ) c.eps := ⟨hr.1.1, by linarith [c.eps_pos, hr.1.2]⟩
      dsimp only [F, tMap]
      rw [dite_eq_left hr.2, dite_eq_left hmem, dite_eq_left hmem, collarParam_eq]
    have hmem_nhds : S_loc ∈ 𝓝[S] q := by
      rw [mem_nhdsWithin]
      exact ⟨univ ×ˢ ei.target, isOpen_univ.prod ei.open_target, ⟨trivial, hzt⟩,
        fun r ⟨hr1, hr2⟩ ↦ ⟨hr2.1, hr1.2⟩⟩
    exact (hloc_cd q ⟨hq.1, hzt⟩).mono_of_mem_nhdsWithin hmem_nhds
  · have hnotK : q.2 ∉ K := fun hm ↦ hzt (hη_sub hm)
    have hop : IsOpen (univ ×ˢ Kᶜ : Set (ℝ × TauCeti.CoordinateSpace n)) :=
      isOpen_univ.prod hη_cs.isClosed.isOpen_compl
    refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ (hF_zero q hnotK)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hop.mem_nhds ⟨trivial, hnotK⟩)] with r hr
    exact hF_zero r hr.2

/-- $O(e^R)$ operator-norm bound for Hadamard remainder multipliers supported in `{p 0 ≤ R + 1}`,
proved by factoring out `e^R` and applying `norm_smulBoundedCLM_translate`. -/
theorem exists_norm_smulBoundedCLM_leftTail_exp_le (c : RhoCollar ρ) (r : ℝ)
    {K : Set (TauCeti.CoordinateSpace n)} (hK : IsCompact K)
    {F : ℝ × TauCeti.CoordinateSpace n → ℂ}
    (hF_cd : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) (c.eps / 4) ×ˢ univ))
    (hF_zero : ∀ q : ℝ × TauCeti.CoordinateSpace n, q.2 ∉ K → F q = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, R ≤ Real.log (c.eps / 5) - 2 →
      ‖smulBoundedCLM r (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          ((Real.exp (p 0) : ℝ) : ℂ) * collarLeftCut R (p 0) *
            F (Real.exp (p 0), tailCoord p))‖ ≤ C * Real.exp R := by
  let ψ1 : ℝ → ℂ := fun x ↦ ((Real.exp (1 * x) : ℝ) : ℂ) * collarLeftCut 0 x
  have hψ1_supp : ∀ x : ℝ, (1 : ℝ) ≤ x → collarLeftCut 0 x = 0 := fun x hx ↦
    collarLeftCut_eq_zero_of_ge 0 (by linarith)
  obtain ⟨hψ1_cd, hψ1_bd⟩ := bounded_derivs_exp_mul_of_supp_le (δ := 1) zero_lt_one
    (contDiff_collarLeftCut 0) (bounded_derivs_collarLeftCut 0) hψ1_supp
  obtain ⟨hψ_cd, hψ_bd⟩ := bounded_derivs_comp_head (n := n) hψ1_cd hψ1_bd
  let ψ : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦ ψ1 (p 0)
  obtain ⟨hgF_cd, hgF_bd⟩ := bounded_derivs_collarPullback_of_contDiffOn c hK hF_cd hF_zero
    (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
    (log_two_ninths_lt_log_div_four c) (fun x hx ↦ collarRadCut_eq_zero_of_ge c hx)
  let gF : TauCeti.CoordinateSpace (n + 1) → ℂ :=
    fun p ↦ collarRadCut c (p 0) * F (Real.exp (p 0), tailCoord p)
  refine ⟨‖smulBoundedCLM r ψ‖ * ‖smulBoundedCLM r gF‖, by positivity, fun R hR ↦ ?_⟩
  let aR : TauCeti.CoordinateSpace (n + 1) := consCoord R 0
  let ψR : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦ ψ (p - aR)
  have hψR_cd : ContDiff ℝ ∞ ψR := hψ_cd.comp (contDiff_id.sub contDiff_const)
  have hψR_bd : ∀ m : ℕ, ∃ C : ℝ,
      ∀ p, ‖iteratedFDeriv ℝ m ψR p‖ ≤ C := fun m ↦ by
    obtain ⟨C, hC⟩ := hψ_bd m
    refine ⟨C, fun p ↦ ?_⟩
    have heq : ψR = fun q ↦ ψ (q + (-aR)) := by ext q; simp [ψR, sub_eq_add_neg]
    rw [heq, iteratedFDeriv_comp_add_right]
    exact hC (p + (-aR))
  obtain ⟨hprod_cd, hprod_bd⟩ := bounded_derivs_mul hψR_cd hgF_cd hψR_bd hgF_bd
  have hfac : (fun p : TauCeti.CoordinateSpace (n + 1) ↦
      ((Real.exp (p 0) : ℝ) : ℂ) * collarLeftCut R (p 0) * F (Real.exp (p 0), tailCoord p)) =
      fun p ↦ (Real.exp R : ℂ) * (ψR p * gF p) := by
    ext p
    have hsub0 : (p - aR) 0 = p 0 - R := by simp [aR, consCoord_zero]
    have hlt_eq : collarLeftCut R (p 0) = collarLeftCut 0 (p 0 - R) := by
      simp [collarLeftCut]
    by_cases hle : p 0 ≤ R + 1
    · have hcut1 : collarRadCut c (p 0) = 1 := collarRadCut_eq_one_of_le c (by linarith)
      have hexp_eq : (Real.exp (p 0) : ℂ) =
          (Real.exp R : ℂ) * (Real.exp (1 * (p 0 - R)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, show R + 1 * (p 0 - R) = p 0 by ring]
      simp only [ψR, ψ, ψ1, gF, hsub0, hcut1, one_mul, hlt_eq]
      nth_rw 1 [hexp_eq]
      ring_nf
    · have hge : R + 1 ≤ p 0 := by linarith
      have h0 : collarLeftCut R (p 0) = 0 := collarLeftCut_eq_zero_of_ge R hge
      have h0' : collarLeftCut 0 (p 0 - R) = 0 := by rwa [← hlt_eq]
      rw [h0, mul_zero, zero_mul]
      simp only [ψR, ψ, ψ1, hsub0, h0', mul_zero, zero_mul]
  have hsmul_eq :
      smulBoundedCLM r (fun p : TauCeti.CoordinateSpace (n + 1) ↦
        ((Real.exp (p 0) : ℝ) : ℂ) * collarLeftCut R (p 0) * F (Real.exp (p 0), tailCoord p)) =
      (Real.exp R : ℂ) • (smulBoundedCLM r ψR ∘L smulBoundedCLM r gF) := by
    rw [hfac]
    have hsc_cd : ContDiff ℝ ∞ (fun p ↦ (Real.exp R : ℂ) * (ψR p * gF p)) :=
      contDiff_const.mul hprod_cd
    have hsc_bd : ∀ m : ℕ, ∃ C : ℝ,
        ∀ p, ‖iteratedFDeriv ℝ m (fun q ↦ (Real.exp R : ℂ) * (ψR q * gF q)) p‖ ≤ C :=
      fun m ↦ by
        obtain ⟨C, hC⟩ := hprod_bd m
        refine ⟨Real.exp R * max C 0, fun p ↦ ?_⟩
        change ‖iteratedFDeriv ℝ m ((Real.exp R : ℂ) • fun q ↦ ψR q * gF q) p‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply (hprod_cd.of_le (by exact_mod_cast le_top)).contDiffAt,
          norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le]
        exact mul_le_mul_of_nonneg_left ((hC p).trans (le_max_left _ _)) (Real.exp_pos R).le
    have htg_sc := hasTemperateGrowth_of_bounded_derivs hsc_cd hsc_bd
    have htg_ψR := hasTemperateGrowth_of_bounded_derivs hψR_cd hψR_bd
    have htg_gF := hasTemperateGrowth_of_bounded_derivs hgF_cd hgF_bd
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    rw [smulBoundedCLM_toBessel r hsc_cd hsc_bd, smulBoundedCLM_toBessel r hgF_cd hgF_bd,
      smulBoundedCLM_toBessel r hψR_cd hψR_bd, ← map_smul]
    congr 1
    ext p
    simp only [smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply htg_sc,
      SchwartzMap.smulLeftCLM_apply_apply htg_ψR,
      SchwartzMap.smulLeftCLM_apply_apply htg_gF]
    ring
  rw [hsmul_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le]
  calc Real.exp R * ‖smulBoundedCLM r ψR ∘L smulBoundedCLM r gF‖
      ≤ Real.exp R * (‖smulBoundedCLM r ψR‖ * ‖smulBoundedCLM r gF‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (Real.exp_pos R).le
    _ = (‖smulBoundedCLM r ψ‖ * ‖smulBoundedCLM r gF‖) * Real.exp R := by
        rw [norm_smulBoundedCLM_translate r aR hψ_cd hψ_bd]; ring

end CollarPullbackBounds

end Microlocal
