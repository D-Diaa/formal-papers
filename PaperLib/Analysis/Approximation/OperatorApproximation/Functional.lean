module

public import PaperLib.Analysis.Approximation.OperatorApproximation.BranchTrunk
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.OperatorApproximation.Witnesses
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# Compact-Family CLM Ridge Approximation and Continuous Functional Approximation

Develops Chen & Chen's (1995) uniform Tauber–Wiener approximation of compact function families via
continuous linear functionals and universal approximation of continuous nonlinear functionals on
compact families under standard Lean axioms:

1. **Compact-family CLM ridge approximation**
   (`PaperLib.Real.IsTauberWiener.exists_pos_compact_inner_ridge_clm_approx`,
   `PaperLib.Real.IsTauberWiener.exists_compact_inner_ridge_clm_approx`,
   `PaperLib.Real.IsTauberWiener.exists_pos_compact_ridge_clm_approx`,
   `PaperLib.Real.IsTauberWiener.exists_compact_ridge_clm_approx`): for every (continuous or
   discontinuous) Tauber–Wiener function `g : ℝ → ℝ`, compact subset `H` of a real inner product
   space (in particular `EuclideanSpace ℝ (Fin d)`), compact family `U ⊆ C(H, ℝ)`, and `ε > 0`,
   there exist continuous linear functionals `c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)`, weight vectors `w`,
   and biases `p` such that `∑ k, c k f * g (⟪w k, y⟫_ℝ + p k)` uniformly approximates `f y`
   within `ε` on `U × H` (both pointwise and in `sSup`).
2. **Continuous functional universal approximation**
   (`PaperLib.Real.IsTauberWiener.exists_pos_functional_approx`,
   `PaperLib.Real.IsTauberWiener.exists_functional_approx`): for every Tauber–Wiener function
   `g : ℝ → ℝ`, compact subset `K` of a topological space `Y`, compact family `U ⊆ C(K, ℝ)`,
   continuous functional `f : U → ℝ`, and `ε > 0`, finite-sensor ridge networks
   `∑ k, c k * g (⟪w k, (u (y j))_j⟫_ℝ + p k)` uniformly approximate `f u` within `ε` on `U`.
3. **Hypothesis sharpness** (`PaperLib.Real.not_exists_const_compact_ridge_clm_approx`,
   `PaperLib.Real.const_compact_ridge_clm_approx_lower_bound_half`,
   `PaperLib.Real.not_exists_const_functional_approx`,
   `PaperLib.Real.const_functional_approx_lower_bound_half`,
   `PaperLib.Real.exists_pos_lower_bound_poly_compact_ridge_clm_approx`,
   `PaperLib.Real.exists_pos_lower_bound_poly_functional_approx`,
   `PaperLib.Real.not_exists_compact_ridge_clm_approx_closedBall`,
   `PaperLib.Real.not_exists_compact_ridge_clm_approx_univ`,
   `PaperLib.Real.not_exists_functional_approx_closedBall`,
   `PaperLib.Real.not_exists_functional_approx_univ_of_bounded`).

## Main results

* `PaperLib.Real.IsTauberWiener.exists_pos_compact_inner_ridge_clm_approx`,
  `PaperLib.Real.IsTauberWiener.exists_compact_inner_ridge_clm_approx`,
  `PaperLib.Real.IsTauberWiener.exists_pos_compact_ridge_clm_approx`,
  `PaperLib.Real.IsTauberWiener.exists_compact_ridge_clm_approx`: compact-family CLM ridge
  approximation on real inner product and Euclidean spaces.
* `PaperLib.Real.IsTauberWiener.exists_pos_functional_approx`,
  `PaperLib.Real.IsTauberWiener.exists_functional_approx`: Chen–Chen continuous functional
  universal approximation theorem.
* `PaperLib.Real.not_exists_const_compact_ridge_clm_approx`,
  `PaperLib.Real.const_compact_ridge_clm_approx_lower_bound_half`,
  `PaperLib.Real.not_exists_const_functional_approx`,
  `PaperLib.Real.const_functional_approx_lower_bound_half`,
  `PaperLib.Real.exists_pos_lower_bound_poly_compact_ridge_clm_approx`,
  `PaperLib.Real.exists_pos_lower_bound_poly_functional_approx`: constant and polynomial activation
  sharpness obstructions.
* `PaperLib.Real.not_exists_compact_ridge_clm_approx_closedBall`,
  `PaperLib.Real.not_exists_compact_ridge_clm_approx_univ`,
  `PaperLib.Real.not_exists_functional_approx_closedBall`,
  `PaperLib.Real.not_exists_functional_approx_univ_of_bounded`: compactness sharpness obstructions
  on noncompact unit balls and unbounded function spaces.

## References

* T. Chen and H. Chen, *Universal approximation to nonlinear operators by neural networks with
  arbitrary activation functions and its application to dynamical systems*, IEEE Transactions on
  Neural Networks **6** (1995), no. 4, 911–917. DOI: `10.1109/72.392253`.
* L. Lu, P. Jin, G. Pang, Z. Zhang, and G. E. Karniadakis, *Learning nonlinear operators via
  DeepONet based on the universal approximation theorem of operators*, Nature Machine Intelligence
  **3** (2021), 218–229. DOI: `10.1038/s42256-021-00302-5`.
* S. Lanthaler, S. Mishra, and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning
  framework in infinite dimensions*, Transactions of Mathematics and Its Applications **6** (2022),
  no. 1, tnac001. DOI: `10.1093/imatrm/tnac001`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften, Springer, Berlin, 1993. DOI: `10.1007/978-3-662-02888-9`.
* K. Yosida, *Functional Analysis*, Grundlehren der mathematischen Wissenschaften, Springer,
  Berlin, 1965. DOI: `10.1007/978-3-642-52814-9`.
-/

public section

noncomputable section

open scoped InnerProductSpace Polynomial

namespace PaperLib.Real

/-! ### 1. Compact-Family Uniform CLM Ridge Approximation -/

private lemma exists_pos_compact_eval_partition_approx {E : Type*} [NormedAddCommGroup E]
    {H : Set E} (hH : IsCompact H) (hHne : H.Nonempty)
    {U : Set C(H, ℝ)} (hU : IsCompact U) (hUne : U.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (_ : 0 < R) (yPts : Fin R → H) (φ : Fin R → C(H, ℝ)),
      ∀ (f : U) (y : H), |(f : C(H, ℝ)) y - ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) * φ r y| <
        3 * δ := by
  classical
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have : Nonempty H := hHne.to_subtype
  have : Nonempty U := hUne.to_subtype
  obtain ⟨s, hs_cov⟩ := hU.elim_finite_subcover (fun f₀ : U ↦ Metric.ball (f₀ : C(H, ℝ)) δ)
    (fun _ ↦ Metric.isOpen_ball) (by
      intro f hf
      exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, Metric.mem_ball_self hδ⟩)
  have hs_mem : ∀ f : U, ∃ f₀ ∈ s, ‖(f : C(H, ℝ)) - (f₀ : C(H, ℝ))‖ < δ := fun f ↦ by
    rcases Set.mem_iUnion₂.mp (hs_cov f.2) with ⟨f₀, hf₀s, hf₀_ball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hf₀_ball
    exact ⟨f₀, hf₀s, hf₀_ball⟩
  obtain ⟨uInit⟩ := ‹Nonempty U›
  obtain ⟨f₀Init, hf₀Init, -⟩ := hs_mem uInit
  have hs_ne : s.Nonempty := ⟨f₀Init, hf₀Init⟩
  have huc : ∀ f₀ : U, ∃ ρ₀ > 0,
      ∀ y z : H, dist y z < ρ₀ → |(f₀ : C(H, ℝ)) y - (f₀ : C(H, ℝ)) z| < δ := fun f₀ ↦ by
    obtain ⟨ρ₀, hρ₀, hdist⟩ := (f₀ : C(H, ℝ)).uniform_continuity δ hδ
    exact ⟨ρ₀, hρ₀, fun y z hyz ↦ by simpa [Real.dist_eq] using hdist hyz⟩
  choose ρ₀ hρ₀_pos hρ₀_uc using huc
  let ρ : ℝ := s.inf' hs_ne ρ₀
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hs_ne).mpr fun f₀ _ ↦ hρ₀_pos f₀
  have hequi : ∀ (f : U) (y z : H), dist y z < ρ →
      |(f : C(H, ℝ)) y - (f : C(H, ℝ)) z| < 3 * δ := fun f y z hyz ↦ by
    obtain ⟨f₀, hf₀s, hff₀⟩ := hs_mem f
    have hρ_le : ρ ≤ ρ₀ f₀ := Finset.inf'_le ρ₀ hf₀s
    have hy : |(f : C(H, ℝ)) y - (f₀ : C(H, ℝ)) y| < δ := by
      have h1 := ContinuousMap.norm_coe_le_norm ((f : C(H, ℝ)) - (f₀ : C(H, ℝ))) y
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt hff₀
    have hz : |(f₀ : C(H, ℝ)) z - (f : C(H, ℝ)) z| < δ := by
      have h1 := ContinuousMap.norm_coe_le_norm ((f : C(H, ℝ)) - (f₀ : C(H, ℝ))) z
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
      exact h1.trans_lt hff₀
    have hmid : |(f₀ : C(H, ℝ)) y - (f₀ : C(H, ℝ)) z| < δ := hρ₀_uc f₀ y z (hyz.trans_le hρ_le)
    have htri₁ := abs_sub_le ((f : C(H, ℝ)) y) ((f₀ : C(H, ℝ)) y) ((f : C(H, ℝ)) z)
    have htri₂ := abs_sub_le ((f₀ : C(H, ℝ)) y) ((f₀ : C(H, ℝ)) z) ((f : C(H, ℝ)) z)
    linarith
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover (fun y₀ : H ↦ Metric.ball y₀ ρ)
    (fun _ ↦ Metric.isOpen_ball) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hρ_pos⟩)
  have ht_mem : ∀ y : H, ∃ y₀ ∈ t, dist y y₀ < ρ := fun y ↦ by
    rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y)) with ⟨y₀, hy₀t, hy₀_ball⟩
    rw [Metric.mem_ball] at hy₀_ball
    exact ⟨y₀, hy₀t, hy₀_ball⟩
  obtain ⟨yInit⟩ := ‹Nonempty H›
  obtain ⟨y₀Init, hy₀Init, -⟩ := ht_mem yInit
  let R : ℕ := t.card
  have hR : 0 < R := Finset.card_pos.mpr ⟨y₀Init, hy₀Init⟩
  let eH : Fin R ≃ t := (Fintype.equivFinOfCardEq (by simp [R])).symm
  let yPts : Fin R → H := fun r ↦ (eH r).1
  let tent : Fin R → C(H, ℝ) := fun r ↦
    ⟨fun y : H ↦ max 0 (ρ - dist y (yPts r)),
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have htent_nonneg : ∀ (r : Fin R) (y : H), 0 ≤ tent r y := fun _ _ ↦ le_max_left 0 _
  have hex_pos : ∀ y : H, ∃ r : Fin R, dist y (yPts r) < ρ ∧ 0 < tent r y := fun y ↦ by
    obtain ⟨y₀, hy₀t, hlt⟩ := ht_mem y
    let r : Fin R := eH.symm ⟨y₀, hy₀t⟩
    have her : yPts r = y₀ := by simp [yPts, r]
    refine ⟨r, her ▸ hlt, ?_⟩
    change 0 < max 0 (ρ - dist y (yPts r))
    rw [her]
    exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right 0 _)
  let denom : C(H, ℝ) := ∑ r : Fin R, tent r
  have hdenom_pos : ∀ y : H, 0 < denom y := fun y ↦ by
    obtain ⟨r₀, -, hr₀⟩ := hex_pos y
    have hsum : denom y = ∑ r : Fin R, tent r y := by simp [denom, ContinuousMap.coe_sum]
    rw [hsum]
    exact lt_of_lt_of_le hr₀
      (Finset.single_le_sum (fun r _ ↦ htent_nonneg r y) (Finset.mem_univ r₀))
  let φ : Fin R → C(H, ℝ) := fun r ↦
    ⟨fun y ↦ tent r y / denom y,
      (tent r).continuous.div denom.continuous fun y ↦ (hdenom_pos y).ne'⟩
  have hφ_nonneg : ∀ (r : Fin R) (y : H), 0 ≤ φ r y :=
    fun r y ↦ div_nonneg (htent_nonneg r y) (hdenom_pos y).le
  have hφ_sum : ∀ y : H, ∑ r : Fin R, φ r y = 1 := fun y ↦ by
    have hsum : ∑ r : Fin R, tent r y = denom y := by simp [denom, ContinuousMap.coe_sum]
    calc ∑ r : Fin R, φ r y
        = (∑ r : Fin R, tent r y) / denom y := (Finset.sum_div _ _ _).symm
      _ = denom y / denom y := by rw [hsum]
      _ = 1 := div_self (hdenom_pos y).ne'
  refine ⟨R, hR, yPts, φ, fun f y ↦ ?_⟩
  have hdiff : (f : C(H, ℝ)) y - ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) * φ r y =
      ∑ r : Fin R, φ r y * ((f : C(H, ℝ)) y - (f : C(H, ℝ)) (yPts r)) := by
    calc (f : C(H, ℝ)) y - ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) * φ r y
        = (∑ r : Fin R, φ r y) * (f : C(H, ℝ)) y -
            ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) * φ r y := by rw [hφ_sum y, one_mul]
      _ = ∑ r : Fin R, (φ r y * (f : C(H, ℝ)) y - φ r y * (f : C(H, ℝ)) (yPts r)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin R, φ r y * ((f : C(H, ℝ)) y - (f : C(H, ℝ)) (yPts r)) :=
          Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  obtain ⟨r₀, -, hr₀_tent⟩ := hex_pos y
  have hr₀_φ : 0 < φ r₀ y := div_pos hr₀_tent (hdenom_pos y)
  have hterm_lt : ∀ {r : Fin R}, 0 < φ r y →
      |(f : C(H, ℝ)) y - (f : C(H, ℝ)) (yPts r)| < 3 * δ := fun {r} hr_pos ↦ by
    have htent_pos : 0 < tent r y := by
      change 0 < tent r y / denom y at hr_pos
      exact (div_pos_iff_of_pos_right (hdenom_pos y)).mp hr_pos
    have hdist_lt : dist y (yPts r) < ρ := by
      change 0 < max 0 (ρ - dist y (yPts r)) at htent_pos
      have hsub : 0 < ρ - dist y (yPts r) := by
        by_contra hle; push Not at hle
        rw [max_eq_left hle] at htent_pos; exact lt_irrefl 0 htent_pos
      exact sub_pos.mp hsub
    exact hequi f y (yPts r) hdist_lt
  rw [hdiff]
  calc |∑ r : Fin R, φ r y * ((f : C(H, ℝ)) y - (f : C(H, ℝ)) (yPts r))|
      ≤ ∑ r : Fin R, |φ r y * ((f : C(H, ℝ)) y - (f : C(H, ℝ)) (yPts r))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin R, φ r y * |(f : C(H, ℝ)) y - (f : C(H, ℝ)) (yPts r)| := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hφ_nonneg r y)]
    _ < ∑ r : Fin R, φ r y * (3 * δ) := by
        refine Finset.sum_lt_sum (fun r _ ↦ ?_)
          ⟨r₀, Finset.mem_univ r₀, mul_lt_mul_of_pos_left (hterm_lt hr₀_φ) hr₀_φ⟩
        rcases eq_or_lt_of_le (hφ_nonneg r y) with h0 | hpos
        · simp [← h0]
        · exact mul_le_mul_of_nonneg_left (hterm_lt hpos).le (hφ_nonneg r y)
    _ = 3 * δ := by rw [← Finset.sum_mul, hφ_sum y, one_mul]

/-- **Compact-family CLM ridge approximation on real inner product spaces**: for any (continuous or
discontinuous) Tauber–Wiener function `g : ℝ → ℝ`, compact subset `H` of a real inner product space
`E`, compact family `U ⊆ C(H, ℝ)`, and `ε > 0`, there exist `K > 0`, continuous linear functionals
`c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)`, directions `w : Fin K → E`, and biases `p : Fin K → ℝ` such that
`∑ k, c k f * g (⟪w k, y⟫_ℝ + p k)` uniformly approximates `f y` within `ε` on `U × H` (both
pointwise and in `sSup`). -/
theorem IsTauberWiener.exists_pos_compact_inner_ridge_clm_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Set E} (hH : IsCompact H)
    {U : Set C(H, ℝ)} (hU : IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)) (w : Fin K → E) (p : Fin K → ℝ),
      (∀ (f : U) (y : H),
        |(f : C(H, ℝ)) y - ∑ k : Fin K, c k (f : C(H, ℝ)) * g (⟪w k, (y : E)⟫_ℝ + p k)| < ε) ∧
        BddAbove (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) * g (⟪w k, (fy.2 : E)⟫_ℝ + p k)|) ∧
        sSup (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) * g (⟪w k, (fy.2 : E)⟫_ℝ + p k)|) < ε := by
  classical
  by_cases hHne : H.Nonempty
  · by_cases hUne : U.Nonempty
    · have : CompactSpace H := isCompact_iff_compactSpace.mp hH
      have hδ16 : (0 : ℝ) < ε / 16 := by positivity
      obtain ⟨R, hR, yPts, φ, hpart⟩ :=
        exists_pos_compact_eval_partition_approx hH hHne hU hUne hδ16
      obtain ⟨M₀, hM₀⟩ := hU.isBounded.subset_closedBall (0 : C(H, ℝ))
      let M_U : ℝ := 1 + max 0 M₀
      have hM_U_pos : 0 < M_U := by linarith [le_max_left 0 M₀]
      have hf_le : ∀ (f : U) (y : H), |(f : C(H, ℝ)) y| ≤ M_U := fun f y ↦ by
        have h1 : |(f : C(H, ℝ)) y| ≤ ‖(f : C(H, ℝ))‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f : C(H, ℝ)) y
        have h2 : ‖(f : C(H, ℝ))‖ ≤ M₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ f.2
        linarith [le_max_right 0 M₀]
      let η : ℝ := (ε / 4) / ((R : ℝ) * M_U)
      have hη_pos : 0 < η :=
        div_pos (div_pos hε (by norm_num)) (mul_pos (Nat.cast_pos.mpr hR) hM_U_pos)
      have hridge_ex : ∀ r : Fin R, ∃ (S : ℕ) (_ : 0 < S) (β p' : Fin S → ℝ) (w' : Fin S → E),
          ∀ y : H, |φ r y - ∑ s : Fin S, β s * g (⟪w' s, (y : E)⟫_ℝ + p' s)| < η := fun r ↦ by
        obtain ⟨S, hS, β, p', w', hpt, -, -⟩ := hg.exists_inner_ridge_approx hH (φ r) hη_pos
        exact ⟨S, hS, β, p', w', hpt⟩
      choose S hS β p' w' hridge using hridge_ex
      let Idx := Σ r : Fin R, Fin (S r)
      let r₀ : Fin R := ⟨0, hR⟩
      have : Nonempty Idx := ⟨⟨r₀, ⟨0, hS r₀⟩⟩⟩
      let K : ℕ := Fintype.card Idx
      have hK_pos : 0 < K := Fintype.card_pos
      let e : Fin K ≃ Idx := (Fintype.equivFin Idx).symm
      let c : Fin K → (C(H, ℝ) →L[ℝ] ℝ) := fun k ↦
        (β (e k).1 (e k).2) • ContinuousMap.evalCLM ℝ (yPts (e k).1)
      let w : Fin K → E := fun k ↦ w' (e k).1 (e k).2
      let p : Fin K → ℝ := fun k ↦ p' (e k).1 (e k).2
      have hhalf : ∀ fy : U × H,
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) * g (⟪w k, (fy.2 : E)⟫_ℝ + p k)| < ε / 2 := by
        rintro ⟨f, y⟩
        have hsum_eq : (∑ k : Fin K, c k (f : C(H, ℝ)) * g (⟪w k, (y : E)⟫_ℝ + p k)) =
            ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) *
              ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s) := by
          calc (∑ k : Fin K, c k (f : C(H, ℝ)) * g (⟪w k, (y : E)⟫_ℝ + p k))
              = ∑ q : Idx, (β q.1 q.2 * (f : C(H, ℝ)) (yPts q.1)) *
                  g (⟪w' q.1 q.2, (y : E)⟫_ℝ + p' q.1 q.2) :=
                Fintype.sum_equiv e _ _ fun k ↦ by
                  simp [c, w, p, smul_eq_mul, ContinuousMap.evalCLM_apply]
            _ = ∑ r : Fin R, ∑ s : Fin (S r),
                  (f : C(H, ℝ)) (yPts r) * (β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s)) := by
                rw [Fintype.sum_sigma]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
            _ = ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) *
                  ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s) :=
                Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
        have h1 : |(f : C(H, ℝ)) y - ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) * φ r y| <
            3 * (ε / 16) := hpart f y
        have h2 : |(∑ r : Fin R, (f : C(H, ℝ)) (yPts r) * φ r y) -
            ∑ r : Fin R, (f : C(H, ℝ)) (yPts r) *
              ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s)| < ε / 4 := by
          rw [← Finset.sum_sub_distrib]
          calc |∑ r : Fin R, ((f : C(H, ℝ)) (yPts r) * φ r y - (f : C(H, ℝ)) (yPts r) *
                  ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s))|
              ≤ ∑ r : Fin R, |(f : C(H, ℝ)) (yPts r)| *
                  |φ r y - ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
                rw [← mul_sub, abs_mul]
            _ < ∑ _r : Fin R, M_U * η := by
                refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨r₀⟩)
                  fun r _ ↦ ?_
                have hmul1 : |(f : C(H, ℝ)) (yPts r)| *
                    |φ r y - ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s)| ≤
                    M_U * |φ r y - ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s)| :=
                  mul_le_mul_of_nonneg_right (hf_le f (yPts r)) (abs_nonneg _)
                exact hmul1.trans_lt (mul_lt_mul_of_pos_left (hridge r y) hM_U_pos)
            _ = ε / 4 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                dsimp only [η]
                have hRne : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR).ne'
                have hMne : M_U ≠ 0 := hM_U_pos.ne'
                field_simp
        rw [hsum_eq]
        have htri := abs_sub_le ((f : C(H, ℝ)) y)
          (∑ r : Fin R, (f : C(H, ℝ)) (yPts r) * φ r y)
          (∑ r : Fin R, (f : C(H, ℝ)) (yPts r) *
            ∑ s : Fin (S r), β r s * g (⟪w' r s, (y : E)⟫_ℝ + p' r s))
        linarith
      obtain ⟨hpt, hbdd, hsup⟩ := forall_lt_and_sSup_range_lt_of_forall_lt_half hε hhalf
      exact ⟨K, hK_pos, c, w, p, fun f y ↦ hpt (f, y), hbdd, hsup⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      have hhalf : ∀ fy : U × H,
          |(fy.1 : C(H, ℝ)) fy.2 - ∑ _k : Fin 1,
            (0 : C(H, ℝ) →L[ℝ] ℝ) (fy.1 : C(H, ℝ)) *
              g (⟪(0 : E), (fy.2 : E)⟫_ℝ + 0)| < ε / 2 := fun fy ↦ by
        exfalso; simpa [hUne] using fy.1.2
      obtain ⟨hpt, hbdd, hsup⟩ := forall_lt_and_sSup_range_lt_of_forall_lt_half hε hhalf
      exact ⟨1, Nat.one_pos, 0, 0, 0, fun f y ↦ hpt (f, y), hbdd, hsup⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hHne
    have hhalf : ∀ fy : U × H,
        |(fy.1 : C(H, ℝ)) fy.2 - ∑ _k : Fin 1,
          (0 : C(H, ℝ) →L[ℝ] ℝ) (fy.1 : C(H, ℝ)) *
            g (⟪(0 : E), (fy.2 : E)⟫_ℝ + 0)| < ε / 2 := fun fy ↦ by
      exfalso; simpa [hHne] using fy.2.2
    obtain ⟨hpt, hbdd, hsup⟩ := forall_lt_and_sSup_range_lt_of_forall_lt_half hε hhalf
    exact ⟨1, Nat.one_pos, 0, 0, 0, fun f y ↦ hpt (f, y), hbdd, hsup⟩

/-- General-width form of
`PaperLib.Real.IsTauberWiener.exists_pos_compact_inner_ridge_clm_approx`. -/
theorem IsTauberWiener.exists_compact_inner_ridge_clm_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Set E} (hH : IsCompact H)
    {U : Set C(H, ℝ)} (hU : IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)) (w : Fin K → E) (p : Fin K → ℝ),
      (∀ (f : U) (y : H),
        |(f : C(H, ℝ)) y - ∑ k : Fin K, c k (f : C(H, ℝ)) * g (⟪w k, (y : E)⟫_ℝ + p k)| < ε) ∧
        BddAbove (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) * g (⟪w k, (fy.2 : E)⟫_ℝ + p k)|) ∧
        sSup (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) * g (⟪w k, (fy.2 : E)⟫_ℝ + p k)|) < ε := by
  obtain ⟨K, -, c, w, p, hpt, hbdd, hsup⟩ :=
    hg.exists_pos_compact_inner_ridge_clm_approx hH hU hε
  exact ⟨K, c, w, p, hpt, hbdd, hsup⟩

/-- **Chen–Chen compact-family CLM ridge approximation**: for any (continuous or discontinuous)
Tauber–Wiener function `g : ℝ → ℝ`, compact subset `H ⊆ EuclideanSpace ℝ (Fin d)`, compact family
`U ⊆ C(H, ℝ)`, and `ε > 0`, there exist a positive width `K > 0`, continuous linear functionals
`c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)`, weight vectors `w : Fin K → EuclideanSpace ℝ (Fin d)`, and biases
`p : Fin K → ℝ` such that `∑ k, c k f * g (⟪w k, y⟫_ℝ + p k)` uniformly approximates `f y` within
`ε` on `U × H` (both pointwise and in `sSup`). -/
theorem IsTauberWiener.exists_pos_compact_ridge_clm_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))} (hH : IsCompact H) {U : Set C(H, ℝ)}
    (hU : IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ))
      (w : Fin K → EuclideanSpace ℝ (Fin d)) (p : Fin K → ℝ),
      (∀ (f : U) (y : H),
        |(f : C(H, ℝ)) y -
          ∑ k : Fin K, c k (f : C(H, ℝ)) * g (⟪w k, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ + p k)| <
          ε) ∧
        BddAbove (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K,
              c k (fy.1 : C(H, ℝ)) *
                g (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + p k)|) ∧
        sSup (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K,
              c k (fy.1 : C(H, ℝ)) *
                g (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + p k)|) < ε :=
  hg.exists_pos_compact_inner_ridge_clm_approx hH hU hε

/-- General-width form of `PaperLib.Real.IsTauberWiener.exists_pos_compact_ridge_clm_approx`. -/
theorem IsTauberWiener.exists_compact_ridge_clm_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))} (hH : IsCompact H) {U : Set C(H, ℝ)}
    (hU : IsCompact U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ))
      (w : Fin K → EuclideanSpace ℝ (Fin d)) (p : Fin K → ℝ),
      (∀ (f : U) (y : H),
        |(f : C(H, ℝ)) y -
          ∑ k : Fin K, c k (f : C(H, ℝ)) * g (⟪w k, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ + p k)| <
          ε) ∧
        BddAbove (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K,
              c k (fy.1 : C(H, ℝ)) *
                g (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + p k)|) ∧
        sSup (Set.range fun fy : U × H ↦
          |(fy.1 : C(H, ℝ)) fy.2 -
            ∑ k : Fin K,
              c k (fy.1 : C(H, ℝ)) *
                g (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + p k)|) < ε :=
  hg.exists_compact_inner_ridge_clm_approx hH hU hε

/-! ### 2. Continuous Functional Universal Approximation -/

private lemma continuous_mvPolynomial_eval {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      have heq : (fun v : ι → ℝ ↦ MvPolynomial.eval v (MvPolynomial.C a)) = fun _ ↦ a :=
        funext fun _ ↦ MvPolynomial.eval_C a
      rw [heq]; exact continuous_const
  | add P₁ P₂ ih₁ ih₂ =>
      have heq : (fun v : ι → ℝ ↦ MvPolynomial.eval v (P₁ + P₂)) =
          fun v ↦ MvPolynomial.eval v P₁ + MvPolynomial.eval v P₂ :=
        funext fun v ↦ map_add (MvPolynomial.eval v) P₁ P₂
      rw [heq]; fun_prop
  | mul_X P₁ j ih =>
      have heq : (fun v : ι → ℝ ↦ MvPolynomial.eval v (P₁ * MvPolynomial.X j)) =
          fun v ↦ MvPolynomial.eval v P₁ * v j :=
        funext fun v ↦ by simp
      rw [heq]; fun_prop

private lemma exists_functional_approx_of_sensors {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {U : Set C(K, ℝ)}
    (hU : IsCompact U) {f : U → ℝ} {ε : ℝ} (hε : 0 < ε) {I : ℕ} (y : Fin I → K)
    (P : MvPolynomial (Fin I) ℝ)
    (hpoly : ∀ u : U, |f u - MvPolynomial.eval (fun j ↦ (u : C(K, ℝ)) (y j)) P| < ε / 4) :
    ∃ (K' : ℕ) (_ : 0 < K') (c p : Fin K' → ℝ) (w : Fin K' → EuclideanSpace ℝ (Fin I)),
      (∀ u : U,
        |f u - ∑ k : Fin K',
          c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)| < ε) ∧
        BddAbove (Set.range fun u : U ↦
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) ∧
        sSup (Set.range fun u : U ↦
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let samp : U → EuclideanSpace ℝ (Fin I) :=
    fun u ↦ WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)
  have hsamp_coord : ∀ j : Fin I, Continuous (fun u : U ↦ (u : C(K, ℝ)) (y j)) := fun j ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun u₁ u₂ ↦ by
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (y j)).continuous
  have hsamp : Continuous samp :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hsamp_coord)
  have hKsamp : IsCompact (Set.range samp) := isCompact_range hsamp
  let Q : EuclideanSpace ℝ (Fin I) → ℝ := fun z ↦ MvPolynomial.eval z.ofLp P
  have hQ : Continuous Q := (continuous_mvPolynomial_eval P).comp (PiLp.continuous_ofLp 2 _)
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  obtain ⟨K', hK', c, p, w, hridge, -, -⟩ :=
    hg.exists_euclidean_ridge_approx_of_continuousOn hKsamp hQ.continuousOn hε4
  have hhalf : ∀ u : U,
      |f u - ∑ k : Fin K', c k * g (⟪w k, samp u⟫_ℝ + p k)| < ε / 2 := fun u ↦ by
    have h1 := hpoly u
    have h2 := hridge (samp u) (Set.mem_range_self u)
    have hQ_eq : Q (samp u) = MvPolynomial.eval (fun j ↦ (u : C(K, ℝ)) (y j)) P := rfl
    rw [hQ_eq] at h2
    have htri := abs_sub_le (f u) (MvPolynomial.eval (fun j ↦ (u : C(K, ℝ)) (y j)) P)
      (∑ k : Fin K', c k * g (⟪w k, samp u⟫_ℝ + p k))
    linarith
  exact ⟨K', hK', c, p, w, forall_lt_and_sSup_range_lt_of_forall_lt_half hε hhalf⟩

/-- **Chen–Chen continuous functional universal approximation** (positive-sensor form):
for any (continuous or discontinuous) Tauber–Wiener function `g : ℝ → ℝ`, topological space `Y`,
nonempty compact subset `K ⊆ Y`, compact family `U ⊆ C(K, ℝ)`, continuous functional `f : U → ℝ`,
and `ε > 0`, there exist positive widths `I, K' > 0`, sensors `y : Fin I → K`, scalar weights
`c, p : Fin K' → ℝ`, and weight vectors `w : Fin K' → EuclideanSpace ℝ (Fin I)` uniformly
approximating `f` within `ε` on `U` (both pointwise and in `sSup`). -/
theorem IsTauberWiener.exists_pos_functional_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hKne : K.Nonempty) (hK : IsCompact K)
    {U : Set C(K, ℝ)} (hU : IsCompact U) {f : U → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I K' : ℕ) (_ : 0 < I) (_ : 0 < K') (c : Fin K' → ℝ) (p : Fin K' → ℝ)
      (w : Fin K' → EuclideanSpace ℝ (Fin I)) (y : Fin I → K),
      (∀ u : U,
        |f u - ∑ k : Fin K',
          c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)| < ε) ∧
        BddAbove (Set.range fun u : U ↦
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) ∧
        sSup (Set.range fun u : U ↦
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) < ε := by
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  obtain ⟨I, hI, y, P, hpoly, -⟩ := ContinuousMap.exists_pos_sensor_mvPolynomial_approx hKne hU
    (fun _ : Fin 1 ↦ (⟨f, hf⟩ : C(U, ℝ))) hε4
  obtain ⟨K', hK', c, p, w, hpt, hbdd, hsup⟩ :=
    exists_functional_approx_of_sensors hg hK hU hε y (P 0) fun u ↦ hpoly 0 u
  exact ⟨I, K', hI, hK', c, p, w, y, hpt, hbdd, hsup⟩

/-- **Chen–Chen continuous functional universal approximation** (general `K` form, allowing empty
`K`): for any Tauber–Wiener function `g : ℝ → ℝ`, topological space `Y`, compact subset `K ⊆ Y`,
compact family `U ⊆ C(K, ℝ)`, continuous functional `f : U → ℝ`, and `ε > 0`, there exist `I : ℕ`,
`K' > 0`, sensors `y : Fin I → K`, and ridge network parameters uniformly approximating `f` within
`ε` on `U`. -/
theorem IsTauberWiener.exists_functional_approx {g : ℝ → ℝ} (hg : IsTauberWiener g)
    {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {U : Set C(K, ℝ)} (hU : IsCompact U) {f : U → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I K' : ℕ) (_ : 0 < K') (c : Fin K' → ℝ) (p : Fin K' → ℝ)
      (w : Fin K' → EuclideanSpace ℝ (Fin I)) (y : Fin I → K),
      (∀ u : U,
        |f u - ∑ k : Fin K',
          c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)| < ε) ∧
        BddAbove (Set.range fun u : U ↦
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) ∧
        sSup (Set.range fun u : U ↦
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) < ε := by
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  obtain ⟨I, y, P, hpoly, -⟩ := ContinuousMap.exists_sensor_mvPolynomial_approx hU
    (fun _ : Fin 1 ↦ (⟨f, hf⟩ : C(U, ℝ))) hε4
  obtain ⟨K', hK', c, p, w, hpt, hbdd, hsup⟩ :=
    exists_functional_approx_of_sensors hg hK hU hε y (P 0) fun u ↦ hpoly 0 u
  exact ⟨I, K', hK', c, p, w, y, hpt, hbdd, hsup⟩

/-! ### 3. Non-Vacuity Witnesses and Hypothesis Sharpness -/

private lemma not_finiteDimensional_continuousMap_ball2 :
    ¬ FiniteDimensional ℝ
      C((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set (EuclideanSpace ℝ (Fin 2))),
        ℝ) := by
  let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  intro hfd
  let monom : ℕ → C(B₂, ℝ) := fun n ↦
    ⟨fun x : B₂ ↦ ((x : EuclideanSpace ℝ (Fin 2)).ofLp 0) ^ n,
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        continuous_subtype_val).pow n⟩
  have hli : LinearIndependent ℝ monom := by
    rw [linearIndependent_iff']
    intro s coeff hsum j hj
    let P : ℝ[X] := ∑ n ∈ s, Polynomial.C (coeff n) * Polynomial.X ^ n
    have hinf : Set.Infinite {t : ℝ | P.eval t = (0 : ℝ[X]).eval t} := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹)
        (fun a b hab ↦ by exact_mod_cast add_right_cancel (inv_inj.mp hab)) fun k ↦ ?_
      let t : ℝ := ((k : ℝ) + 1)⁻¹
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
      have hpt_mem : pt ∈ B₂ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖pt‖ ^ 2 = t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [pt, Fin.sum_univ_two]
        have hle1 : ‖pt‖ ^ 2 ≤ 1 ^ 2 := by rw [hsq]; nlinarith
        nlinarith [norm_nonneg pt]
      have hev : (∑ i ∈ s, coeff i • monom i) ⟨pt, hpt_mem⟩ = 0 := by
        simpa using DFunLike.congr_fun hsum ⟨pt, hpt_mem⟩
      have hev' : ∑ n ∈ s, coeff n * t ^ n = 0 := by
        rw [← hev, ContinuousMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [ContinuousMap.smul_apply, smul_eq_mul]
        congr 1
      change P.eval t = (0 : ℝ[X]).eval t
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      exact hev'
    have hP0 : P = 0 := Polynomial.eq_of_infinite_eval_eq P 0 hinf
    have hcoeff : P.coeff j = 0 := by rw [hP0, Polynomial.coeff_zero]
    simpa [P, hj] using hcoeff
  have : Finite ℕ := LinearIndependent.finite hli
  exact not_finite ℕ

/-- **Non-vacuity witness for compact-family CLM ridge approximation** on the 2-dimensional unit
closed ball `B₂ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`: `C(B₂, ℝ)` is
infinite-dimensional, and a nontrivial non-affine compact family `U ⊆ C(B₂, ℝ)` admits uniform
`< 1 / 10` ridge-CLM approximation for both `Real.tanh` and discontinuous
`PaperLib.Real.heavisideStep`. -/
private theorem compact_ridge_clm_approx_witness :
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    ¬ FiniteDimensional ℝ C(B₂, ℝ) ∧
      ∃ (U : Set C(B₂, ℝ)), IsCompact U ∧ U.Nonempty ∧
        (∃ f₁ f₂ : U, (f₁ : C(B₂, ℝ)) ≠ (f₂ : C(B₂, ℝ))) ∧
        (∀ g ∈ ({Real.tanh, heavisideStep} : Set (ℝ → ℝ)),
          ∃ (K : ℕ) (_ : 0 < K) (c : Fin K → (C(B₂, ℝ) →L[ℝ] ℝ))
            (w : Fin K → EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ),
            (∀ (f : U) (y : B₂),
              |(f : C(B₂, ℝ)) y - ∑ k : Fin K, c k (f : C(B₂, ℝ)) *
                g (⟪w k, (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ + p k)| < 1 / 10) ∧
              BddAbove (Set.range fun fy : U × B₂ ↦
                |(fy.1 : C(B₂, ℝ)) fy.2 - ∑ k : Fin K, c k (fy.1 : C(B₂, ℝ)) *
                  g (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 2))⟫_ℝ + p k)|) ∧
              sSup (Set.range fun fy : U × B₂ ↦
                |(fy.1 : C(B₂, ℝ)) fy.2 - ∑ k : Fin K, c k (fy.1 : C(B₂, ℝ)) *
                  g (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 2))⟫_ℝ + p k)|) < 1 / 10) := by
  intro B₂
  have hB₂_c : IsCompact B₂ := isCompact_closedBall 0 1
  have : CompactSpace B₂ := isCompact_iff_compactSpace.mp hB₂_c
  let bilin : C(B₂, ℝ) :=
    ⟨fun x : B₂ ↦ (x : EuclideanSpace ℝ (Fin 2)).ofLp 0 * (x : EuclideanSpace ℝ (Fin 2)).ofLp 1,
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)⟩
  let U : Set C(B₂, ℝ) := (fun α : ℝ ↦ α • bilin) '' Set.Icc (-1 : ℝ) 1
  have hU_c : IsCompact U := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hU_ne : U.Nonempty := ⟨(0 : ℝ) • bilin, 0, by norm_num, rfl⟩
  let fPos : U := ⟨(1 : ℝ) • bilin, 1, by norm_num, rfl⟩
  let fNeg : U := ⟨(-1 : ℝ) • bilin, -1, by norm_num, rfl⟩
  have hdiff : (fPos : C(B₂, ℝ)) ≠ (fNeg : C(B₂, ℝ)) := by
    let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hpt : pt ∈ B₂ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖pt‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [pt, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg pt]
    intro heq
    have hval := DFunLike.congr_fun heq ⟨pt, hpt⟩
    change (1 : ℝ) * (pt.ofLp 0 * pt.ofLp 1) = (-1 : ℝ) * (pt.ofLp 0 * pt.ofLp 1) at hval
    simp [pt] at hval
    norm_num at hval
  refine ⟨not_finiteDimensional_continuousMap_ball2, U, hU_c, hU_ne, ⟨fPos, fNeg, hdiff⟩, ?_⟩
  rintro g (rfl | rfl)
  · exact isTauberWiener_tanh.exists_pos_compact_ridge_clm_approx hB₂_c hU_c (by norm_num)
  · exact isTauberWiener_heavisideStep.exists_pos_compact_ridge_clm_approx hB₂_c hU_c (by norm_num)

/-- **Non-vacuity witness for continuous functional universal approximation** on the
infinite-dimensional Banach space `X = C(Set.Icc (0 : ℝ) 1, ℝ)`: constructs compact `K₁ ⊆ X`,
compact `U ⊆ C(K₁, ℝ)`, and a strictly nonlinear continuous Volterra integral functional
`f : U → ℝ` (`f(u₁ + u₂) ≠ f(u₁) + f(u₂)`) satisfying uniform `< 1 / 10` approximation for both
`Real.tanh` and discontinuous `PaperLib.Real.heavisideStep`. -/
private theorem volterra_functional_approx_witness :
    let X := C(Set.Icc (0 : ℝ) 1, ℝ)
    ¬ FiniteDimensional ℝ X ∧
      ∃ (K₁ : Set X) (U : Set C(K₁, ℝ)) (f : U → ℝ),
        K₁.Nonempty ∧ IsCompact K₁ ∧ IsCompact U ∧ Continuous f ∧
        (∃ (u₁ u₂ : C(K₁, ℝ)) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₁₂ : u₁ + u₂ ∈ U),
          f ⟨u₁ + u₂, hu₁₂⟩ ≠ f ⟨u₁, hu₁⟩ + f ⟨u₂, hu₂⟩) ∧
        (∀ g ∈ ({Real.tanh, heavisideStep} : Set (ℝ → ℝ)),
          ∃ (I K' : ℕ) (_ : 0 < I) (_ : 0 < K') (c : Fin K' → ℝ) (p : Fin K' → ℝ)
            (w : Fin K' → EuclideanSpace ℝ (Fin I)) (y : Fin I → K₁),
            (∀ u : U,
              |f u - ∑ k : Fin K',
                c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)⟫_ℝ + p k)| < 1 / 10) ∧
              BddAbove (Set.range fun u : U ↦
                |f u - ∑ k : Fin K',
                  c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)⟫_ℝ + p k)|) ∧
              sSup (Set.range fun u : U ↦
                |f u - ∑ k : Fin K',
                  c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K₁, ℝ)) (y j)⟫_ℝ + p k)|) <
                1 / 10) := by
  intro X
  let x₁ : unitIntervalFin1 := ⟨WithLp.toLp 2 ![1], mem_unitIntervalFin1_iff.mpr (by norm_num)⟩
  let f : volterraCompactSet → ℝ := fun u ↦ volterraOperator u x₁
  have hf_cont : Continuous f :=
    (continuous_eval_const x₁).comp continuous_volterraOperator
  obtain ⟨hu₁, hneg, hsum, x₁', hval_sum, hval_add, -⟩ := volterraOperator_nonadditive
  have hx₁_eq : x₁ = x₁' := by
    apply Subtype.ext; ext i; fin_cases i
    have h1 : volterraOperator ⟨volterraFunctional 1, hu₁⟩ x₁' = 1 / 3 := by
      have hneg' : volterraOperator ⟨-volterraFunctional 1, hneg⟩ x₁' =
          volterraOperator ⟨volterraFunctional 1, hu₁⟩ x₁' := by
        have hsub : (⟨-volterraFunctional 1, hneg⟩ : volterraCompactSet) =
            ⟨volterraFunctional (-1), volterraFunctional_mem_volterraCompactSet (by norm_num)⟩ :=
          Subtype.ext (by ext z; simp)
        rw [hsub, volterraOperator_volterraFunctional_apply (α := -1) (by norm_num) x₁']
        have hsub1 : (⟨volterraFunctional 1, hu₁⟩ : volterraCompactSet) =
            ⟨volterraFunctional 1, volterraFunctional_mem_volterraCompactSet (by norm_num)⟩ := rfl
        rw [hsub1, volterraOperator_volterraFunctional_apply (α := 1) (by norm_num) x₁']
        ring
      linarith
    have hx' : ((x₁' : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ 3 = 1 := by
      rw [volterraOperator_volterraFunctional_apply (α := 1) (by norm_num) x₁'] at h1
      linarith
    have hpow : (x₁' : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 := by
      nlinarith [sq_nonneg ((x₁' : EuclideanSpace ℝ (Fin 1)).ofLp 0 - 1),
        (mem_unitIntervalFin1_iff.mp x₁'.2).1]
    simpa [x₁] using hpow.symm
  have hnonlin : f ⟨volterraFunctional 1 + (-volterraFunctional 1), hsum⟩ ≠
      f ⟨volterraFunctional 1, hu₁⟩ + f ⟨-volterraFunctional 1, hneg⟩ := by
    dsimp only [f]; rw [hx₁_eq]; linarith
  refine ⟨not_finiteDimensional_continuousMap_Icc_zero_one, volterraInputSet, volterraCompactSet,
    f, nonempty_volterraInputSet, isCompact_volterraInputSet, isCompact_volterraCompactSet,
    hf_cont, ⟨volterraFunctional 1, -volterraFunctional 1, hu₁, hneg, hsum, hnonlin⟩, ?_⟩
  rintro g (rfl | rfl)
  · exact isTauberWiener_tanh.exists_pos_functional_approx nonempty_volterraInputSet
      isCompact_volterraInputSet isCompact_volterraCompactSet hf_cont (by norm_num)
  · exact isTauberWiener_heavisideStep.exists_pos_functional_approx nonempty_volterraInputSet
      isCompact_volterraInputSet isCompact_volterraCompactSet hf_cont (by norm_num)

/-- **Constant-activation sharpness for compact-family CLM ridge approximation**: for any constant
`c₀ : ℝ`, if `f₀ ∈ U` satisfies `|f₀ y₁ - f₀ y₂| ≥ 2 * ε`, no CLM-ridge network with activation
`fun _ ↦ c₀` uniformly approximates `U` on `H` within `ε`. -/
theorem not_exists_const_compact_ridge_clm_approx {d : ℕ} {H : Set (EuclideanSpace ℝ (Fin d))}
    {U : Set C(H, ℝ)} (c₀ : ℝ) {ε : ℝ} (f₀ : U) (y₁ y₂ : H)
    (hsep : 2 * ε ≤ |(f₀ : C(H, ℝ)) y₁ - (f₀ : C(H, ℝ)) y₂|) :
    ¬ ∃ (K : ℕ) (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)) (w : Fin K → EuclideanSpace ℝ (Fin d))
        (p : Fin K → ℝ),
      ∀ (f : U) (y : H),
        |(f : C(H, ℝ)) y - ∑ k : Fin K, c k (f : C(H, ℝ)) *
          (fun _ : ℝ ↦ c₀) (⟪w k, (y : EuclideanSpace ℝ (Fin d))⟫_ℝ + p k)| < ε := by
  rintro ⟨K, c, w, _, h⟩
  let S : ℝ := ∑ k : Fin K, c k (f₀ : C(H, ℝ)) * c₀
  have h₁ : |(f₀ : C(H, ℝ)) y₁ - S| < ε := h f₀ y₁
  have h₂ : |(f₀ : C(H, ℝ)) y₂ - S| < ε := h f₀ y₂
  have htri : |(f₀ : C(H, ℝ)) y₁ - (f₀ : C(H, ℝ)) y₂| ≤
      |(f₀ : C(H, ℝ)) y₁ - S| + |(f₀ : C(H, ℝ)) y₂ - S| := by
    calc |(f₀ : C(H, ℝ)) y₁ - (f₀ : C(H, ℝ)) y₂|
        = |((f₀ : C(H, ℝ)) y₁ - S) - ((f₀ : C(H, ℝ)) y₂ - S)| := by ring_nf
      _ ≤ |(f₀ : C(H, ℝ)) y₁ - S| + |(f₀ : C(H, ℝ)) y₂ - S| := abs_sub _ _
  linarith

/-- Explicit `1 / 2` uniform error lower bound for constant activations in compact-family CLM ridge
approximation on `H = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc 0 1}` and
`U = {x ↦ x.ofLp 0}`. -/
theorem const_compact_ridge_clm_approx_lower_bound_half (c₀ : ℝ) :
    let H : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    let f₀ : C(H, ℝ) :=
      ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin 1)).ofLp 0,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val⟩
    let U : Set C(H, ℝ) := {f₀}
    ∀ {K : ℕ} (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)) (w : Fin K → EuclideanSpace ℝ (Fin 1))
      (p : Fin K → ℝ),
      BddAbove (Set.range fun fy : U × H ↦
        |(fy.1 : C(H, ℝ)) fy.2 - ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) *
          (fun _ : ℝ ↦ c₀) (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + p k)|) ∧
      (1 / 2 : ℝ) ≤ sSup (Set.range fun fy : U × H ↦
        |(fy.1 : C(H, ℝ)) fy.2 - ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) *
          (fun _ : ℝ ↦ c₀) (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + p k)|) := by
  intro H f₀ U K c w p
  let S : ℝ := ∑ k : Fin K, c k f₀ * c₀
  let err : U × H → ℝ := fun fy ↦ |(fy.2 : EuclideanSpace ℝ (Fin 1)).ofLp 0 - S|
  have herr_eq : (fun fy : U × H ↦
      |(fy.1 : C(H, ℝ)) fy.2 - ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) *
        (fun _ : ℝ ↦ c₀) (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + p k)|) = err := by
    ext fy
    have hf_eq : (fy.1 : C(H, ℝ)) = f₀ := fy.1.2
    rw [hf_eq]; rfl
  rw [herr_eq]
  have hbdd : BddAbove (Set.range err) := ⟨1 + |S|, by
    rintro _ ⟨fy, rfl⟩
    have htri := abs_sub ((fy.2 : EuclideanSpace ℝ (Fin 1)).ofLp 0) S
    rw [abs_of_nonneg fy.2.2.1] at htri
    linarith [fy.2.2.2]⟩
  refine ⟨hbdd, ?_⟩
  let u₀ : U := ⟨f₀, Set.mem_singleton f₀⟩
  let y₀ : H := ⟨0, by simp [H]⟩
  let y₁ : H := ⟨WithLp.toLp 2 ![1], by simp [H]⟩
  have hle₀ : |0 - S| ≤ sSup (Set.range err) := le_csSup hbdd ⟨(u₀, y₀), rfl⟩
  have hle₁ : |1 - S| ≤ sSup (Set.range err) := le_csSup hbdd ⟨(u₀, y₁), rfl⟩
  have hsum : (1 : ℝ) ≤ |0 - S| + |1 - S| := by
    calc (1 : ℝ) = |(1 - S) - (0 - S)| := by norm_num
      _ ≤ |1 - S| + |0 - S| := abs_sub _ _
      _ = |0 - S| + |1 - S| := add_comm _ _
  linarith

/-- **Constant-activation sharpness for continuous functional approximation**: for any constant
`c₀ : ℝ`, if `u₁, u₂ ∈ U` satisfy `|f u₁ - f u₂| ≥ 2 * ε`, no functional ridge network with
activation `fun _ ↦ c₀` uniformly approximates `f` on `U` within `ε`. -/
theorem not_exists_const_functional_approx {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    {U : Set C(K, ℝ)} (f : U → ℝ) (c₀ : ℝ) {ε : ℝ} (u₁ u₂ : U)
    (hsep : 2 * ε ≤ |f u₁ - f u₂|) :
    ¬ ∃ (I K' : ℕ) (c p : Fin K' → ℝ) (w : Fin K' → EuclideanSpace ℝ (Fin I)) (y : Fin I → K),
      ∀ u : U,
        |f u - ∑ k : Fin K', c k * (fun _ : ℝ ↦ c₀)
          (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)| < ε := by
  rintro ⟨I, K', c, p, w, _, h⟩
  let S : ℝ := ∑ k : Fin K', c k * c₀
  have h₁ : |f u₁ - S| < ε := h u₁
  have h₂ : |f u₂ - S| < ε := h u₂
  have htri : |f u₁ - f u₂| ≤ |f u₁ - S| + |f u₂ - S| := by
    calc |f u₁ - f u₂| = |(f u₁ - S) - (f u₂ - S)| := by ring_nf
      _ ≤ |f u₁ - S| + |f u₂ - S| := abs_sub _ _
  linarith

/-- Explicit `1 / 2` uniform error lower bound for constant activations in continuous functional
approximation on `K = {0}`, `U = {u_α | α ∈ [0, 1]}`, and `f(u_α) = α`. -/
theorem const_functional_approx_lower_bound_half (c₀ : ℝ) :
    let K : Set ℝ := {0}
    let U : Set C(K, ℝ) := (fun α : ℝ ↦ ContinuousMap.const K α) '' Set.Icc (0 : ℝ) 1
    let f : U → ℝ := fun u ↦ (u : C(K, ℝ)) ⟨0, rfl⟩
    ∀ {I K' : ℕ} (c p : Fin K' → ℝ) (w : Fin K' → EuclideanSpace ℝ (Fin I)) (y : Fin I → K),
      BddAbove (Set.range fun u : U ↦
        |f u - ∑ k : Fin K', c k * (fun _ : ℝ ↦ c₀)
          (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) ∧
      (1 / 2 : ℝ) ≤ sSup (Set.range fun u : U ↦
        |f u - ∑ k : Fin K', c k * (fun _ : ℝ ↦ c₀)
          (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) := by
  intro K U f I K' c p w y
  let S : ℝ := ∑ k : Fin K', c k * c₀
  let err : U → ℝ := fun u ↦ |(u : C(K, ℝ)) ⟨0, rfl⟩ - S|
  change BddAbove (Set.range err) ∧ (1 / 2 : ℝ) ≤ sSup (Set.range err)
  have hbdd : BddAbove (Set.range err) := ⟨1 + |S|, by
    rintro _ ⟨u, rfl⟩
    rcases u.2 with ⟨α, hα, hαeq⟩
    have hval : (u : C(K, ℝ)) ⟨0, rfl⟩ = α := by rw [← hαeq]; rfl
    dsimp only [err]; rw [hval]
    have htri := abs_sub α S
    rw [abs_of_nonneg hα.1] at htri
    linarith [hα.2]⟩
  refine ⟨hbdd, ?_⟩
  let u₀ : U := ⟨ContinuousMap.const K 0, 0, by norm_num, rfl⟩
  let u₁ : U := ⟨ContinuousMap.const K 1, 1, by norm_num, rfl⟩
  have hle₀ : |0 - S| ≤ sSup (Set.range err) := le_csSup hbdd ⟨u₀, rfl⟩
  have hle₁ : |1 - S| ≤ sSup (Set.range err) := le_csSup hbdd ⟨u₁, rfl⟩
  have hsum : (1 : ℝ) ≤ |0 - S| + |1 - S| := by
    calc (1 : ℝ) = |(1 - S) - (0 - S)| := by norm_num
      _ ≤ |1 - S| + |0 - S| := abs_sub _ _
      _ = |0 - S| + |1 - S| := add_comm _ _
  linarith

/-- **Polynomial-activation sharpness for compact-family CLM ridge approximation**: for any
polynomial `P : ℝ[X]` of natural degree `m`, there exists `ε₀ > 0` such that on
`H = {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ [0, 1]}` and `U = {x ↦ (x.ofLp 0) ^ (m + 1)}`,
every CLM-ridge network with activation `t ↦ P.eval t` incurs uniform `sSup` error at least
`ε₀`. -/
theorem exists_pos_lower_bound_poly_compact_ridge_clm_approx (P : ℝ[X]) :
    let H : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    let f₀ : C(H, ℝ) :=
      ⟨fun x ↦ ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ (P.natDegree + 1),
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          continuous_subtype_val).pow (P.natDegree + 1)⟩
    let U : Set C(H, ℝ) := {f₀}
    ∃ ε₀ > 0, ∀ {K : ℕ} (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ))
      (w : Fin K → EuclideanSpace ℝ (Fin 1)) (p : Fin K → ℝ),
      BddAbove (Set.range fun fy : U × H ↦
        |(fy.1 : C(H, ℝ)) fy.2 - ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) *
          P.eval (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + p k)|) ∧
      ε₀ ≤ sSup (Set.range fun fy : U × H ↦
        |(fy.1 : C(H, ℝ)) fy.2 - ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) *
          P.eval (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + p k)|) := by
  intro H f₀ U
  obtain ⟨ε₀, hε₀, hlb⟩ := Polynomial.exists_pos_lower_bound_ridgeSubmodule P
  have hH_comp : IsCompact H := by
    have heq : H = unitIntervalFin1 := unitIntervalFin1_def.symm
    exact heq ▸ isCompact_unitIntervalFin1
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH_comp
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_singleton
  refine ⟨ε₀, hε₀, fun {K} c w p ↦ ?_⟩
  let net : U × H → ℝ := fun fy ↦
    ∑ k : Fin K, c k (fy.1 : C(H, ℝ)) *
      P.eval (⟪w k, (fy.2 : EuclideanSpace ℝ (Fin 1))⟫_ℝ + p k)
  have hnet_cont : Continuous net := by
    dsimp only [net]
    fun_prop
  have hf_cont : Continuous (fun fy : U × H ↦ (fy.1 : C(H, ℝ)) fy.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let errC : C(U × H, ℝ) := ⟨fun fy ↦ |(fy.1 : C(H, ℝ)) fy.2 - net fy|, (hf_cont.sub hnet_cont).abs⟩
  have hbdd : BddAbove (Set.range fun fy : U × H ↦ |(fy.1 : C(H, ℝ)) fy.2 - net fy|) :=
    ⟨‖errC‖, by
      rintro _ ⟨fy, rfl⟩
      exact (le_abs_self (errC fy)).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm errC fy)⟩
  refine ⟨hbdd, ?_⟩
  let u₀ : U := ⟨f₀, Set.mem_singleton f₀⟩
  let h₁ : ℝ → ℝ := ridgeComb (fun t ↦ P.eval t) (fun k ↦ c k f₀) (fun k ↦ (w k).ofLp 0) p
  have hge := (hlb h₁ (ridgeComb_mem_ridgeSubmodule _ _ _ _)).2
  refine hge.trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨t, rfl⟩
  let yt : H := ⟨WithLp.toLp 2 ![(t : ℝ)], t.2⟩
  have hnet_eq : net (u₀, yt) = h₁ (t : ℝ) := by
    simp only [net, h₁, ridgeComb_apply, u₀]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [yt, dotProduct, mul_comm]
  have hf_eq : (u₀ : C(H, ℝ)) yt = (t : ℝ) ^ (P.natDegree + 1) := rfl
  dsimp only
  rw [← hf_eq, ← hnet_eq]
  exact le_csSup hbdd ⟨(u₀, yt), rfl⟩

/-- **Polynomial-activation sharpness for continuous functional approximation**: for any polynomial
`P : ℝ[X]` of natural degree `m`, there exists `ε₀ > 0` such that on `K = {0}`,
`U = {u_α | α ∈ [0, 1]} ⊆ C(K, ℝ)`, and `f(u) = (u(0)) ^ (m + 1)`, every functional ridge network
with activation `t ↦ P.eval t` incurs uniform `sSup` error at least `ε₀`. -/
theorem exists_pos_lower_bound_poly_functional_approx (P : ℝ[X]) :
    let K : Set ℝ := {0}
    let U : Set C(K, ℝ) := (fun α : ℝ ↦ ContinuousMap.const K α) '' Set.Icc (0 : ℝ) 1
    let f : U → ℝ := fun u ↦ ((u : C(K, ℝ)) ⟨0, rfl⟩) ^ (P.natDegree + 1)
    ∃ ε₀ > 0, ∀ {I K' : ℕ} (c p : Fin K' → ℝ) (w : Fin K' → EuclideanSpace ℝ (Fin I))
      (y : Fin I → K),
      BddAbove (Set.range fun u : U ↦
        |f u - ∑ k : Fin K', c k * P.eval
          (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) ∧
      ε₀ ≤ sSup (Set.range fun u : U ↦
        |f u - ∑ k : Fin K', c k * P.eval
          (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)|) := by
  intro K U f
  obtain ⟨ε₀, hε₀, hlb⟩ := Polynomial.exists_pos_lower_bound_ridgeSubmodule P
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
  have hconst_cont : Continuous (fun α : ℝ ↦ ContinuousMap.const K α) := by
    have heq : (fun α : ℝ ↦ ContinuousMap.const K α) = fun α : ℝ ↦ α • (1 : C(K, ℝ)) := by
      ext α z; simp
    rw [heq]; exact continuous_id.smul continuous_const
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_Icc.image hconst_cont)
  refine ⟨ε₀, hε₀, fun {I K'} c p w y ↦ ?_⟩
  let net : U → ℝ := fun u ↦
    ∑ k : Fin K', c k * P.eval (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)
  have hnet_cont : Continuous net := by
    dsimp only [net]
    fun_prop
  have hf_cont : Continuous f :=
    ((continuous_eval_const (⟨0, rfl⟩ : K)).comp continuous_subtype_val).pow (P.natDegree + 1)
  let errC : C(U, ℝ) := ⟨fun u ↦ |f u - net u|, (hf_cont.sub hnet_cont).abs⟩
  have hbdd : BddAbove (Set.range fun u : U ↦ |f u - net u|) :=
    ⟨‖errC‖, by
      rintro _ ⟨u, rfl⟩
      exact (le_abs_self (errC u)).trans
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm errC u)⟩
  refine ⟨hbdd, ?_⟩
  let lam : Fin K' → ℝ := fun k ↦ ∑ j : Fin I, (w k).ofLp j
  let h₁ : ℝ → ℝ := ridgeComb (fun t ↦ P.eval t) c lam p
  have hge := (hlb h₁ (ridgeComb_mem_ridgeSubmodule _ _ _ _)).2
  refine hge.trans (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨α, rfl⟩
  let uα : U := ⟨ContinuousMap.const K (α : ℝ), (α : ℝ), α.2, rfl⟩
  have hnet_eq : net uα = h₁ (α : ℝ) := by
    simp only [net, h₁, ridgeComb_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, uα, ContinuousMap.const_apply]
    have hsum : (∑ x : Fin I, (α : ℝ) * (w k).ofLp x) = lam k * (α : ℝ) := by
      rw [← Finset.mul_sum]; dsimp only [lam]; ring
    rw [hsum]
  have hf_eq : f uα = (α : ℝ) ^ (P.natDegree + 1) := rfl
  dsimp only
  rw [← hf_eq, ← hnet_eq]
  exact le_csSup hbdd ⟨uα, rfl⟩

private lemma exists_norm_eq_and_ker_clm {H : Type*} [TopologicalSpace H] [CompactSpace H]
    (hinf : ¬ FiniteDimensional ℝ C(H, ℝ)) {K : ℕ} (c : Fin K → (C(H, ℝ) →L[ℝ] ℝ)) {r : ℝ}
    (hr : 0 < r) :
    ∃ (f : C(H, ℝ)) (y₀ : H), ‖f‖ = r ∧ (∀ k : Fin K, c k f = 0) ∧ r ≤ |f y₀| := by
  let Φ : C(H, ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun f k ↦ c k f
      map_add' := fun f₁ f₂ ↦ by ext k; simp
      map_smul' := fun a f ↦ by ext k; simp }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    exact hinf (FiniteDimensional.of_injective Φ (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨f₀, hf₀_ker, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hnorm_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
  let f : C(H, ℝ) := (r / ‖f₀‖) • f₀
  have hf_norm : ‖f‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hnorm_pos),
      div_mul_cancel₀ r hnorm_pos.ne']
  have hc_zero : ∀ k : Fin K, c k f = 0 := fun k ↦ by
    have hk : c k f₀ = 0 := congrFun (LinearMap.mem_ker.mp hf₀_ker) k
    simp [f, hk]
  have hnot_lt : ¬ ‖f‖ < r := by rw [hf_norm]; exact lt_irrefl r
  rw [ContinuousMap.norm_lt_iff f hr] at hnot_lt
  push Not at hnot_lt
  obtain ⟨y₀, hy₀⟩ := hnot_lt
  exact ⟨f, y₀, hf_norm, hc_zero, by simpa [Real.norm_eq_abs] using hy₀⟩

/-- **Compactness sharpness of `U` for CLM ridge approximation (closed bounded noncompact unit
ball)**: on `B₂ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` and the noncompact closed unit
ball `U = Metric.closedBall (0 : C(B₂, ℝ)) 1`, compact-family CLM ridge approximation fails for
every activation `g : ℝ → ℝ` and every `ε ≤ 1`. -/
theorem not_exists_compact_ridge_clm_approx_closedBall (g : ℝ → ℝ) {ε : ℝ} (hε : ε ≤ 1) :
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    have : CompactSpace B₂ := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    let U : Set C(B₂, ℝ) := Metric.closedBall 0 1
    ¬ IsCompact U ∧
      ¬ ∃ (K : ℕ) (c : Fin K → (C(B₂, ℝ) →L[ℝ] ℝ)) (w : Fin K → EuclideanSpace ℝ (Fin 2))
          (p : Fin K → ℝ),
        ∀ (f : U) (y : B₂),
          |(f : C(B₂, ℝ)) y - ∑ k : Fin K, c k (f : C(B₂, ℝ)) *
            g (⟪w k, (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ + p k)| < ε := by
  intro B₂ _ U
  have hnoncomp : ¬ IsCompact U := fun hcomp ↦
    not_finiteDimensional_continuousMap_ball2
      (FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hcomp)
  refine ⟨hnoncomp, ?_⟩
  rintro ⟨K, c, w, p, h⟩
  obtain ⟨f, y₀, hf_norm, hc_zero, hy₀⟩ :=
    exists_norm_eq_and_ker_clm not_finiteDimensional_continuousMap_ball2 c zero_lt_one
  have hf_mem : f ∈ U := by simpa [U, Metric.mem_closedBall, dist_zero_right] using hf_norm.le
  have hlt := h ⟨f, hf_mem⟩ y₀
  have hsum0 : (∑ k : Fin K, c k f * g (⟪w k, (y₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ + p k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hc_zero k]
  rw [hsum0, sub_zero] at hlt
  linarith

/-- **Compactness sharpness of `U` for CLM ridge approximation (unbounded space)**: on
`B₂ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` and `U = Set.univ : Set C(B₂, ℝ)`,
compact-family CLM ridge approximation fails for every activation `g : ℝ → ℝ` and every
`ε > 0`. -/
theorem not_exists_compact_ridge_clm_approx_univ (g : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let U : Set C(B₂, ℝ) := Set.univ
    ¬ IsCompact U ∧
      ¬ ∃ (K : ℕ) (c : Fin K → (C(B₂, ℝ) →L[ℝ] ℝ)) (w : Fin K → EuclideanSpace ℝ (Fin 2))
          (p : Fin K → ℝ),
        ∀ (f : U) (y : B₂),
          |(f : C(B₂, ℝ)) y - ∑ k : Fin K, c k (f : C(B₂, ℝ)) *
            g (⟪w k, (y : EuclideanSpace ℝ (Fin 2))⟫_ℝ + p k)| < ε := by
  intro B₂ U
  have : CompactSpace B₂ := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hnoncomp : ¬ IsCompact U := fun hcomp ↦ by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : C(B₂, ℝ))
    let B : ℝ := max 0 R + 1
    let fConst : C(B₂, ℝ) := ContinuousMap.const B₂ B
    have hle : ‖fConst‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_univ _)
    have hge : B ≤ ‖fConst‖ := by
      simpa [fConst, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < B)] using
        ContinuousMap.norm_coe_le_norm fConst ⟨0, by simp [B₂]⟩
    linarith [le_max_right 0 R]
  refine ⟨hnoncomp, ?_⟩
  rintro ⟨K, c, w, p, h⟩
  obtain ⟨f, y₀, -, hc_zero, hy₀⟩ :=
    exists_norm_eq_and_ker_clm not_finiteDimensional_continuousMap_ball2 c hε
  have hlt := h ⟨f, Set.mem_univ f⟩ y₀
  have hsum0 : (∑ k : Fin K, c k f * g (⟪w k, (y₀ : EuclideanSpace ℝ (Fin 2))⟫_ℝ + p k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hc_zero k]
  rw [hsum0, sub_zero] at hlt
  linarith

/-- **Compactness sharpness of `U` for continuous functional approximation (closed bounded
noncompact unit ball)**: on the noncompact closed unit ball
`U = Metric.closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) 1` with the continuous linear functional
`f(u) = ∫_0^1 u(t) dt`, finite-sensor ridge approximation fails for every activation `g` and
every `ε ≤ 1 / 2`. -/
theorem not_exists_functional_approx_closedBall (g : ℝ → ℝ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    let K : Set ℝ := Set.Icc 0 1
    let U : Set C(K, ℝ) := Metric.closedBall 0 1
    let f : U → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, (u : C(K, ℝ))
      ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
    ¬ IsCompact U ∧ Continuous f ∧
      ¬ ∃ (I K' : ℕ) (c p : Fin K' → ℝ) (w : Fin K' → EuclideanSpace ℝ (Fin I)) (y : Fin I → K),
        ∀ u : U,
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)| < ε := by
  intro K U f
  have hf_eq : ∀ u : U, f u = unitBallIntegralOp u ⟨0, rfl⟩ :=
    fun u ↦ (unitBallIntegralOp_apply u ⟨0, rfl⟩).symm
  have hf_cont : Continuous f := by
    have : CompactSpace ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) :=
      isCompact_iff_compactSpace.mp isCompact_singleton
    have hcont : Continuous (fun u : U ↦ unitBallIntegralOp u ⟨0, rfl⟩) :=
      (continuous_eval_const (⟨0, rfl⟩ :
        ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))))).comp
          continuous_unitBallIntegralOp
    exact hcont.congr fun u ↦ (hf_eq u).symm
  refine ⟨not_isCompact_closedBall_continuousMap_Icc_zero_one, hf_cont, ?_⟩
  rintro ⟨I, K', c, p, w, y, h⟩
  let H : (Fin I → ℝ) → ℝ := fun v ↦ ∑ k : Fin K', c k * g (⟪w k, WithLp.toLp 2 v⟫_ℝ + p k)
  obtain ⟨u, hu, hge⟩ := exists_mem_closedBall_integral_sub_sensor_ge_half y H
  have hlt := h ⟨u, hu⟩
  dsimp only [H] at hge
  rw [hf_eq ⟨u, hu⟩] at hlt
  linarith

/-- **Compactness sharpness of `U` for continuous functional approximation (unbounded space)**: on
the noncompact space `U = Set.univ : Set C({(0 : ℝ)}, ℝ)` with `f(u) = u(0)`, finite-sensor ridge
approximation fails for every bounded activation `g : ℝ → ℝ` and every `ε > 0`. -/
theorem not_exists_functional_approx_univ_of_bounded {g : ℝ → ℝ}
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, |g t| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    let K : Set ℝ := {0}
    let U : Set C(K, ℝ) := Set.univ
    let f : U → ℝ := fun u ↦ (u : C(K, ℝ)) ⟨0, rfl⟩
    ¬ IsCompact U ∧ Continuous f ∧
      ¬ ∃ (I K' : ℕ) (c p : Fin K' → ℝ) (w : Fin K' → EuclideanSpace ℝ (Fin I)) (y : Fin I → K),
        ∀ u : U,
          |f u - ∑ k : Fin K',
            c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (u : C(K, ℝ)) (y j)⟫_ℝ + p k)| < ε := by
  intro K U f
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_singleton
  have hf_cont : Continuous f :=
    (continuous_eval_const (⟨0, rfl⟩ : K)).comp continuous_subtype_val
  refine ⟨not_isCompact_univ_continuousMap_singleton_zero, hf_cont, ?_⟩
  rintro ⟨I, K', c, p, w, y, h⟩
  obtain ⟨B₀, hB₀⟩ := hbdd
  let B : ℝ := max 0 B₀
  have hg_le : ∀ t : ℝ, |g t| ≤ B := fun t ↦ (hB₀ t).trans (le_max_right 0 B₀)
  let L : ℝ := ∑ k : Fin K', |c k| * B
  let uStar : U := ⟨ContinuousMap.const K (L + ε), Set.mem_univ _⟩
  let S : ℝ := ∑ k : Fin K',
    c k * g (⟪w k, WithLp.toLp 2 fun j ↦ (uStar : C(K, ℝ)) (y j)⟫_ℝ + p k)
  have hnet_le : |S| ≤ L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg_le _) (abs_nonneg _)
  have hlt := h uStar
  have hval : f uStar = L + ε := rfl
  change |f uStar - S| < ε at hlt
  rw [hval, abs_of_pos (by linarith [(abs_le.mp hnet_le).2])] at hlt
  linarith [(abs_le.mp hnet_le).2]

end PaperLib.Real
