module

public import PaperLib.Optimization.Stochastic.MomentChance.QuadraticCVaR.MomentDuality

import Mathlib.Topology.MetricSpace.Sequences
import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk

/-!
# Distributionally Robust Quadratic Chance Constraints via CVaR and SDP

Building on `PaperLib.Optimization.Stochastic.MomentChance.QuadraticCVaR.MomentDuality`, this
module establishes the exact Zymler–Kuhn–Rustem worst-case Conditional Value-at-Risk
($\mathrm{CVaR}$) and semidefinite programming (SDP) equivalences for quadratic chance constraints
over mean–covariance ambiguity sets `PaperLib.ChanceConstrained.meanCovAmbiguitySet m S` on
`EuclideanSpace ℝ ι`:

1. **Quadratic boundary density**:
   for every real quadratic form `L` on `EuclideanSpace ℝ ι`, whenever `{x | 0 < L x}` is
   nonempty, every point `x₀` with `L x₀ = 0` is a limit of strict-positivity points
   (`L x > 0`).
2. **Worst-case quadratic chance-constraint SDP and CVaR equivalence (Lemma 1 + Lemma 2)**:
   under `S.PosDef`, symmetric `Q`, and `ρ ∈ Set.Ioo 0 1`, exact equivalence between
   - `∀ P ∈ meanCovAmbiguitySet m S, 1 - ρ ≤ P.real {ξ | L ξ ≤ 0}`,
   - `∀ P ∈ meanCovAmbiguitySet m S, rvExpectedShortfall P (1 - ρ) L ≤ 0`
     (`PaperLib.ChanceConstrained.forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_cvar`), and
   - `∃ β M, IsQuadCVaRSDPFeasible Q q q₀ β M ∧ β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M ≤ 0`
     (`PaperLib.ChanceConstrained.forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_sdp`).
3. **Non-vacuity and boundary sharpness witnesses**:
   explicit `Fin 1` non-vacuity witness
   `PaperLib.ChanceConstrained.exists_quadCVaR_witness_fin_one` and `ρ = 0` boundary sharpness
   counterexample
   `PaperLib.ChanceConstrained.not_forall_mem_meanCovAmbiguitySet_quad_le_zero_of_rho_zero`.

## Main declarations

- `PaperLib.ChanceConstrained.forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_sdp`.
- `PaperLib.ChanceConstrained.forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_cvar`.
- `PaperLib.ChanceConstrained.exists_quadCVaR_witness_fin_one`.
- `PaperLib.ChanceConstrained.not_forall_mem_meanCovAmbiguitySet_quad_le_zero_of_rho_zero`.

## References

- Steve Zymler, Daniel Kuhn, and Berç Rustem, *Distributionally robust joint chance constraints
  with second-order moment information*, Mathematical Programming 137 (2013; online 2011),
  167–198, DOI `10.1007/s10107-011-0494-7`.
- Laurent El Ghaoui, Maksim Oks, and François Oustry, *Worst-Case Value-At-Risk and Robust
  Portfolio Optimization: A Conic Programming Approach*, Operations Research 51(4) (2003),
  543–556, DOI `10.1287/opre.51.4.543.16101`.
- Dimitris Bertsimas and Ioana Popescu, *Optimal Inequalities in Probability Theory: A Convex
  Optimization Approach*, SIAM Journal on Optimization 15(3) (2005), 780–804,
  DOI `10.1137/s1052623401399903`.
- Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński, *Lectures on Stochastic
  Programming*, SIAM, Philadelphia, 2009, DOI `10.1137/1.9780898718751`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press,
  2004, DOI `10.1017/cbo9780511804441`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set ChanceConstrained
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ChanceConstrained

/-! ### Worst-case quadratic chance-constraint equivalence (Lemma 1 + SDP) -/

section QuadChanceEquiv

variable {ι : Type*} [Fintype ι]

private lemma exists_seq_pos_tendsto_of_quadratic {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ ι) (q₀ : ℝ) {x₁ : EuclideanSpace ℝ ι}
    (hx₁ : 0 < x₁.ofLp ⬝ᵥ Q *ᵥ x₁.ofLp + q.ofLp ⬝ᵥ x₁.ofLp + q₀)
    {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp + q.ofLp ⬝ᵥ x₀.ofLp + q₀ = 0) :
    ∀ ε > 0, ∃ x : EuclideanSpace ℝ ι, dist x x₀ < ε ∧
      0 < x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + q.ofLp ⬝ᵥ x.ofLp + q₀ := by
  intro ε hε
  let L : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + q.ofLp ⬝ᵥ x.ofLp + q₀
  let d : EuclideanSpace ℝ ι := x₁ - x₀
  have hQsym : d.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp = x₀.ofLp ⬝ᵥ Q *ᵥ d.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  have hray : ∀ t : ℝ, L (x₀ + t • d) =
      (d.ofLp ⬝ᵥ Q *ᵥ d.ofLp) * t ^ 2 + (2 * (x₀.ofLp ⬝ᵥ Q *ᵥ d.ofLp) + q.ofLp ⬝ᵥ d.ofLp) * t :=
      fun t ↦ by
    simp only [L, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← hQsym]
    have hL0 : x₀.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp + q.ofLp ⬝ᵥ x₀.ofLp + q₀ = 0 := hx₀
    calc x₀.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp + t * (d.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp) +
          t * (d.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp + t * (d.ofLp ⬝ᵥ Q *ᵥ d.ofLp)) +
          (q.ofLp ⬝ᵥ x₀.ofLp + t * (q.ofLp ⬝ᵥ d.ofLp)) + q₀
      _ = (x₀.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp + q.ofLp ⬝ᵥ x₀.ofLp + q₀) +
            ((d.ofLp ⬝ᵥ Q *ᵥ d.ofLp) * t ^ 2 +
              (2 * (d.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp) + q.ofLp ⬝ᵥ d.ofLp) * t) := by ring
      _ = (d.ofLp ⬝ᵥ Q *ᵥ d.ofLp) * t ^ 2 +
            (2 * (d.ofLp ⬝ᵥ Q *ᵥ x₀.ofLp) + q.ofLp ⬝ᵥ d.ofLp) * t := by rw [hL0, zero_add]
  let a : ℝ := d.ofLp ⬝ᵥ Q *ᵥ d.ofLp
  let b : ℝ := 2 * (x₀.ofLp ⬝ᵥ Q *ᵥ d.ofLp) + q.ofLp ⬝ᵥ d.ofLp
  have hab : a + b = L x₁ := by
    have h1 := hray 1
    rw [one_smul, add_sub_cancel] at h1
    linarith
  have hab_pos : 0 < a + b := hab.symm ▸ hx₁
  by_cases hb : 0 < b
  · let t : ℝ := min (1 / 2 : ℝ) (min (b / (2 * (|a| + 1))) (ε / (2 * (‖d‖ + 1))))
    have ht_pos : 0 < t := by positivity
    have ht_b : t ≤ b / (2 * (|a| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have ht_eps : t ≤ ε / (2 * (‖d‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hat : |a * t| ≤ b / 2 := by
      have ha1 : 0 < |a| + 1 := by positivity
      calc |a * t| = |a| * t := by rw [abs_mul, abs_of_pos ht_pos]
        _ ≤ |a| * (b / (2 * (|a| + 1))) := mul_le_mul_of_nonneg_left ht_b (abs_nonneg a)
        _ = (|a| / (|a| + 1)) * (b / 2) := by field_simp
        _ ≤ 1 * (b / 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one ha1).mpr (by linarith)) (by positivity)
        _ = b / 2 := one_mul _
    have hL_pos : 0 < L (x₀ + t • d) := by
      rw [hray t]
      change 0 < a * t ^ 2 + b * t
      have hlin : a * t ^ 2 + b * t = t * (b + a * t) := by ring
      rw [hlin]
      exact mul_pos ht_pos (by linarith [(abs_le.mp hat).1])
    refine ⟨x₀ + t • d, ?_, hL_pos⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖d‖ ≤ (ε / (2 * (‖d‖ + 1))) * ‖d‖ :=
          mul_le_mul_of_nonneg_right ht_eps (norm_nonneg d)
      _ = (‖d‖ / (‖d‖ + 1)) * (ε / 2) := by field_simp
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ < ε := by linarith
  · push Not at hb
    have ha_pos : 0 < a := by linarith [hab_pos]
    let t : ℝ := ε / (2 * (‖d‖ + 1))
    have ht_pos : 0 < t := by positivity
    have hL_pos : 0 < L (x₀ + (-t) • d) := by
      rw [hray (-t)]
      change 0 < a * (-t) ^ 2 + b * (-t)
      have hlin : a * (-t) ^ 2 + b * (-t) = t * (a * t + (-b)) := by ring
      rw [hlin]
      exact mul_pos ht_pos (add_pos_of_pos_of_nonneg (mul_pos ha_pos ht_pos) (neg_nonneg.mpr hb))
    refine ⟨x₀ + (-t) • d, ?_, hL_pos⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖d‖ = (‖d‖ / (‖d‖ + 1)) * (ε / 2) := by dsimp [t]; field_simp
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ < ε := by linarith

private lemma inner_nonneg_of_ray_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {z p g : E} (hzC : ∀ c ∈ C, inner ℝ z p ≤ inner ℝ z c)
    (hray : ∀ t : ℝ, 0 < t → t • g ∈ C) :
    0 ≤ inner ℝ z g := by
  by_contra! hneg
  let t : ℝ := (|inner ℝ z p| + 1) / (-inner ℝ z g)
  have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
  have hle := hzC (t • g) (hray t ht_pos)
  rw [inner_smul_right] at hle
  have hcancel : t * inner ℝ z g = -(|inner ℝ z p| + 1) := by
    dsimp [t]
    field_simp [hneg.ne]
  linarith [neg_abs_le (inner ℝ z p)]

private lemma withLp_sum_fst {α β ι : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (s : Finset ι) (f : ι → WithLp 2 (α × β)) :
    (∑ k ∈ s, f k).fst = ∑ k ∈ s, (f k).fst := by
  induction s using Finset.cons_induction with
  | empty => simp [WithLp.zero_fst]
  | cons a s ha ih => simp [WithLp.add_fst, ih]

private lemma withLp_sum_snd {α β ι : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (s : Finset ι) (f : ι → WithLp 2 (α × β)) :
    (∑ k ∈ s, f k).snd = ∑ k ∈ s, (f k).snd := by
  induction s using Finset.cons_induction with
  | empty => simp [WithLp.zero_snd]
  | cons a s ha ih => simp [WithLp.add_snd, ih]

private lemma exists_psd_moment_sep_of_forall_prob_le (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (Q : Matrix ι ι ℝ)
    (q : EuclideanSpace ℝ ι) (q₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    (hprob_le : ∀ P ∈ meanCovAmbiguitySet m S,
      P.real {ξ : EuclideanSpace ℝ ι | 0 < ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀} ≤ ρ) :
    ∃ M : Matrix.SymmFrobenius (ι ⊕ Unit),
      M ∈ ProperCone.psdCone (ι ⊕ Unit) ∧
      inner ℝ (momentAugMatrix m S) M ≤ ρ ∧
      ∀ ξ : EuclideanSpace ℝ ι,
        0 < ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀ →
          1 ≤ (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ M.toMatrix *ᵥ
            (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) := by
  classical
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let L : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀
  let E := WithLp 2 (Matrix.SymmFrobenius (ι ⊕ Unit) × ℝ)
  let G : Set E :=
    {z | ∃ ξ : EuclideanSpace ℝ ι,
      (0 < L ξ ∧ z = WithLp.toLp 2 (Matrix.SymmFrobenius.outerSelf (sumLiftVec ξ), (1 : ℝ))) ∨
      (L ξ ≤ 0 ∧ z = WithLp.toLp 2 (Matrix.SymmFrobenius.outerSelf (sumLiftVec ξ), (0 : ℝ)))}
  let C₀ : Set E :=
    {u | ∃ (n : ℕ) (c : Fin n → ℝ) (g : Fin n → E),
      (∀ k, 0 < c k) ∧ (∀ k, g k ∈ G) ∧ u = ∑ k : Fin n, c k • g k}
  let C : Set E :=
    {w | ∃ u ∈ C₀, ∃ R ∈ ProperCone.psdCone (ι ⊕ Unit),
      w = u + WithLp.toLp 2 (R, (0 : ℝ))}
  have h0_mem_C₀ : (0 : E) ∈ C₀ :=
    ⟨0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, by simp⟩
  have h0_mem_C : (0 : E) ∈ C :=
    ⟨0, h0_mem_C₀, 0, (ProperCone.psdCone (ι ⊕ Unit)).zero_mem, (add_zero (0 : E)).symm⟩
  have hC₀_conv : Convex ℝ C₀ := by
    rintro u₁ ⟨n₁, c₁, g₁, hc₁, hg₁, rfl⟩ u₂ ⟨n₂, c₂, g₂, hc₂, hg₂, rfl⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_smul, one_smul, zero_add]
      exact ⟨n₂, c₂, g₂, hc₂, hg₂, rfl⟩
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        rw [ha1, one_smul, zero_smul, add_zero]
        exact ⟨n₁, c₁, g₁, hc₁, hg₁, rfl⟩
      · let e := Fintype.equivFin (Fin n₁ ⊕ Fin n₂)
        let c : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)) → ℝ :=
          (Sum.elim (fun k ↦ a * c₁ k) (fun k ↦ b * c₂ k)) ∘ e.symm
        let g : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)) → E := (Sum.elim g₁ g₂) ∘ e.symm
        refine ⟨Fintype.card (Fin n₁ ⊕ Fin n₂), c, g, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
        · dsimp [c]
          rcases e.symm k with k₁ | k₂
          · exact mul_pos ha_pos (hc₁ k₁)
          · exact mul_pos hb_pos (hc₂ k₂)
        · dsimp [g]
          rcases e.symm k with k₁ | k₂
          · exact hg₁ k₁
          · exact hg₂ k₂
        · rw [Fintype.sum_equiv e.symm
            (fun k ↦ c k • g k)
            (fun k ↦ (Sum.elim (fun j ↦ a * c₁ j) (fun j ↦ b * c₂ j) k) • Sum.elim g₁ g₂ k)
            (fun _ ↦ rfl), Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, mul_smul, ← Finset.smul_sum]
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨u₁, hu₁, R₁, hR₁, rfl⟩ _ ⟨u₂, hu₂, R₂, hR₂, rfl⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, hC₀_conv hu₁ hu₂ ha hb hab,
      a • R₁ + b • R₂, (ProperCone.psdCone (ι ⊕ Unit)).convex hR₁ hR₂ ha hb hab, ?_⟩
    have hR_eq : a • WithLp.toLp 2 (R₁, (0 : ℝ)) + b • WithLp.toLp 2 (R₂, (0 : ℝ)) =
        WithLp.toLp 2 (a • R₁ + b • R₂, (0 : ℝ)) := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
      simp
    rw [smul_add, smul_add, add_add_add_comm, hR_eq]
  have hC₀_mem : ∀ {u : E}, u ∈ C₀ → u ∈ C := fun {u} hu ↦
    ⟨u, hu, 0, (ProperCone.psdCone (ι ⊕ Unit)).zero_mem, (add_zero u).symm⟩
  have hnot_mem_C : ∀ {ε : ℝ}, 0 < ε → WithLp.toLp 2 (momentAugMatrix m S, ρ + ε) ∉ C := by
    intro ε hε ⟨u, ⟨n, c, g, hc_pos, hg_mem, hu_eq⟩, R, hR_psd, hz_eq⟩
    let ξ : Fin n → EuclideanSpace ℝ ι := fun k ↦ Classical.choose (hg_mem k)
    have hξ_spec : ∀ k : Fin n,
        (0 < L (ξ k) ∧
          g k = WithLp.toLp 2 (Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k)), (1 : ℝ))) ∨
        (L (ξ k) ≤ 0 ∧
          g k = WithLp.toLp 2 (Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k)), (0 : ℝ))) :=
      fun k ↦ Classical.choose_spec (hg_mem k)
    have hu2 : u.ofLp.2 = ∑ k : Fin n, c k * (if 0 < L (ξ k) then 1 else 0) := by
      have h := congrArg WithLp.snd hu_eq
      rw [withLp_sum_snd] at h
      change u.ofLp.2 = ∑ k : Fin n, (c k • g k).snd at h
      rw [h]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [WithLp.smul_snd, smul_eq_mul]
      rcases hξ_spec k with ⟨hk_pos, hgk⟩ | ⟨hk_le, hgk⟩
      · simp [hgk, hk_pos]
      · simp [hgk, hk_le]
    have hz2 := congrArg (fun z : E ↦ z.ofLp.2) hz_eq
    change ρ + ε = u.ofLp.2 + 0 at hz2
    rw [add_zero] at hz2
    have hsum_pos : (∑ k : Fin n, c k * (if 0 < L (ξ k) then (1 : ℝ) else 0)) = ρ + ε := by
      rw [← hu2, ← hz2]
    have hex_k₀ : ∃ k₀ : Fin n, 0 < L (ξ k₀) := by
      by_contra! hall_le
      have hzero : (∑ k : Fin n, c k * (if 0 < L (ξ k) then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [not_lt.mpr (hall_le k)]
      linarith [hρ.1, hsum_pos]
    obtain ⟨k₀, hk₀⟩ := hex_k₀
    let θ : ℝ := min (1 / 2 : ℝ) (ε / (2 * c k₀))
    have hθ_pos : 0 < θ :=
      lt_min (by norm_num) (div_pos hε (mul_pos zero_lt_two (hc_pos k₀)))
    have hθ_lt_one : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hθ_c : θ * c k₀ ≤ ε / 2 := by
      calc θ * c k₀ ≤ (ε / (2 * c k₀)) * c k₀ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (hc_pos k₀).le
        _ = ε / 2 := by field_simp [(hc_pos k₀).ne']
    let W_R : Matrix.SymmFrobenius (ι ⊕ Unit) :=
      (θ * c k₀) • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k₀)) + R
    have hW_R_psd : W_R.toMatrix.PosSemidef := by
      rw [map_add, map_smul]
      exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul
        (mul_nonneg hθ_pos.le (hc_pos k₀).le) |>.add (ProperCone.mem_psdCone_iff.mp hR_psd)
    have hW_R_rr : 0 < W_R.toMatrix (.inr ()) (.inr ()) := by
      simp only [W_R, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, sumLiftVec_apply_inr,
        smul_eq_mul, mul_one]
      have hR_rr : 0 ≤ R.toMatrix (.inr ()) (.inr ()) :=
        (ProperCone.mem_psdCone_iff.mp hR_psd).diag_nonneg
      linarith [mul_pos hθ_pos (hc_pos k₀)]
    obtain ⟨nR, wR, ξR, hwR, _, hW_R_decomp⟩ :=
      exists_finset_atomic_eq_of_posSemidef hW_R_psd hW_R_rr
    let c' : Fin n → ℝ := fun k ↦ if k = k₀ then (1 - θ) * c k₀ else c k
    have hc' : ∀ k, 0 ≤ c' k := fun k ↦ by
      dsimp [c']
      split_ifs
      · exact mul_nonneg (sub_nonneg.mpr hθ_lt_one.le) (hc_pos k₀).le
      · exact (hc_pos k).le
    have hmom : (∑ idx : Fin n ⊕ Fin nR, (Sum.elim c' wR idx) •
        Matrix.SymmFrobenius.outerSelf (sumLiftVec (Sum.elim ξ ξR idx))) =
        momentAugMatrix m S := by
      have hz1 := congrArg (fun z : E ↦ z.ofLp.1) hz_eq
      change momentAugMatrix m S = u.ofLp.1 + R at hz1
      have hsum_u : (∑ k : Fin n, c k •
          Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) = u.ofLp.1 := by
        have hu1 := congrArg WithLp.fst hu_eq
        rw [withLp_sum_fst] at hu1
        change u.ofLp.1 = ∑ k : Fin n, (c k • g k).fst at hu1
        rw [hu1]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [WithLp.smul_fst]
        rcases hξ_spec k with ⟨_, hgk⟩ | ⟨_, hgk⟩ <;> rw [hgk] <;> rfl
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hc'_split :
          (∑ k : Fin n, c' k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) +
            θ • (c k₀ • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k₀))) =
            ∑ k : Fin n, c k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k)) := by
        have hfn : ∀ k : Fin n, c' k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k)) =
            c k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k)) -
              (if k = k₀ then (θ * c k₀) • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k₀))
                else 0) := fun k ↦ by
          dsimp [c']
          split_ifs with hk
          · subst hk; module
          · simp
        simp_rw [hfn, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k₀, Finset.mem_univ,
          ite_true, smul_smul]
        abel
      calc (∑ k : Fin n, c' k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) +
            ∑ j : Fin nR, wR j • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξR j))
        _ = (∑ k : Fin n, c' k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) +
              ((θ * c k₀) • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k₀)) + R) := by
            rw [← hW_R_decomp]
        _ = (∑ k : Fin n, c k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) + R := by
            rw [← smul_smul, ← add_assoc, hc'_split]
        _ = u.ofLp.1 + R := by rw [hsum_u]
        _ = momentAugMatrix m S := hz1.symm
    obtain ⟨P, hP_mem, hP_int⟩ := exists_discrete_measure_of_atomic_decomp m hS_symm
      (Sum.elim c' wR) (Sum.elim ξ ξR)
      (fun idx ↦ by rcases idx with k | j <;> [exact hc' k; exact hwR j])
      hmom
    let Spos : Set (EuclideanSpace ℝ ι) := {x | 0 < L x}
    have hSpos_meas : MeasurableSet Spos := measurableSet_lt measurable_const (by fun_prop)
    have hSpos_prob : P.real Spos =
        ∫ x, Set.indicator Spos (fun _ ↦ (1 : ℝ)) x ∂P := by
      change P.real Spos = ∫ x, Set.indicator Spos 1 x ∂P
      rw [integral_indicator_one hSpos_meas]
    rw [(hP_int _ (Measurable.indicator measurable_const hSpos_meas)).2, Fintype.sum_sum_type]
      at hSpos_prob
    simp only [Sum.elim_inl, Sum.elim_inr] at hSpos_prob
    have hR_nn : 0 ≤ ∑ j : Fin nR, wR j * Set.indicator Spos (fun _ ↦ (1 : ℝ)) (ξR j) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hwR j) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hL_sum : ∑ k : Fin n, c k * (if 0 < L (ξ k) then (1 : ℝ) else 0) - θ * c k₀ ≤
        ∑ k : Fin n, c' k * Set.indicator Spos (fun _ ↦ (1 : ℝ)) (ξ k) := by
      have hsub_eq :
          ∑ k : Fin n, c k * (if 0 < L (ξ k) then (1 : ℝ) else 0) - θ * c k₀ =
            ∑ k : Fin n, c' k * (if 0 < L (ξ k) then (1 : ℝ) else 0) := by
        have hfn : ∀ k : Fin n, c' k * (if 0 < L (ξ k) then (1 : ℝ) else 0) =
            c k * (if 0 < L (ξ k) then (1 : ℝ) else 0) -
              (if k = k₀ then θ * c k₀ else 0) := fun k ↦ by
          by_cases hk : k = k₀
          · subst hk
            simp [c', hk₀]
            ring
          · simp [c', hk]
        simp_rw [hfn, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k₀, Finset.mem_univ,
          ite_true]
      rw [hsub_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : 0 < L (ξ k)
      · simp [Spos, hk]
      · simp [Spos, hk]
    have hP_gt : ρ < P.real Spos := by linarith
    linarith [hprob_le P hP_mem]
  have hsep_eps : ∀ k : ℕ, ∃ z : E, ‖z‖ = 1 ∧
      inner ℝ z.fst (momentAugMatrix m S) + z.snd * (ρ + ((k : ℝ) + 1)⁻¹) ≤ 0 ∧
      (∀ R ∈ ProperCone.psdCone (ι ⊕ Unit), 0 ≤ inner ℝ z.fst R) ∧
      ∀ ξ : EuclideanSpace ℝ ι,
        0 ≤ inner ℝ z.fst (Matrix.SymmFrobenius.outerSelf (sumLiftVec ξ)) +
          z.snd * (if 0 < L ξ then 1 else 0) := by
    intro k
    let p : E := WithLp.toLp 2 (momentAugMatrix m S, ρ + ((k : ℝ) + 1)⁻¹)
    let W : Set E := {w | ∃ c ∈ C, w = c - p}
    have hW_conv : Convex ℝ W := by
      rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ a b ha hb hab
      refine ⟨a • c₁ + b • c₂, hC_conv hc₁ hc₂ ha hb hab, ?_⟩
      calc a • (c₁ - p) + b • (c₂ - p)
        _ = (a • c₁ + b • c₂) - (a + b) • p := by module
        _ = (a • c₁ + b • c₂) - p := by rw [hab, one_smul]
    have hW_ne : W.Nonempty := ⟨-p, 0, h0_mem_C, (zero_sub p).symm⟩
    have h0_W : (0 : E) ∉ W := by
      rintro ⟨c, hc, heq⟩
      have hcp : c = p := sub_eq_zero.mp heq.symm
      exact hnot_mem_C (by positivity) (hcp ▸ hc)
    obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_W
    let z : E := ‖v‖⁻¹ • v
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hzC : ∀ c ∈ C, inner ℝ z p ≤ inner ℝ z c := fun c hc ↦ by
      have h1 := hvW (c - p) ⟨c, hc, rfl⟩
      have h2 : 0 ≤ inner ℝ z (c - p) := by
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) h1
      rw [inner_sub_right] at h2
      linarith
    refine ⟨z, hz_norm, ?_, fun R hR ↦ ?_, fun ξ ↦ ?_⟩
    · have h0 := hzC 0 h0_mem_C
      rw [inner_zero_right, WithLp.prod_inner_apply] at h0
      dsimp [p] at h0
      rw [WithLp.toLp_fst, WithLp.toLp_snd] at h0
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, conj_trivial] at h0
      linarith
    · have hray := inner_nonneg_of_ray_mem hzC (g := WithLp.toLp 2 (R, (0 : ℝ))) fun t ht ↦ by
        refine ⟨0, h0_mem_C₀, t • R, (ProperCone.psdCone (ι ⊕ Unit)).smul_mem hR ht.le, ?_⟩
        rw [zero_add, ← WithLp.toLp_smul]
        simp
      rw [WithLp.prod_inner_apply] at hray
      simpa using hray
    · by_cases hL : 0 < L ξ
      · simp only [hL, ↓reduceIte, mul_one]
        let gx : E := WithLp.toLp 2 (Matrix.SymmFrobenius.outerSelf (sumLiftVec ξ), (1 : ℝ))
        have hgx : gx ∈ G := ⟨ξ, Or.inl ⟨hL, rfl⟩⟩
        have hray := inner_nonneg_of_ray_mem hzC (g := gx) fun t ht ↦
          hC₀_mem ⟨1, fun _ ↦ t, fun _ ↦ gx, fun _ ↦ ht, fun _ ↦ hgx, by simp⟩
        rw [WithLp.prod_inner_apply] at hray
        simpa [gx, RCLike.inner_apply] using hray
      · push Not at hL
        simp only [not_lt.mpr hL, ↓reduceIte, mul_zero, add_zero]
        let gx : E := WithLp.toLp 2 (Matrix.SymmFrobenius.outerSelf (sumLiftVec ξ), (0 : ℝ))
        have hgx : gx ∈ G := ⟨ξ, Or.inr ⟨hL, rfl⟩⟩
        have hray := inner_nonneg_of_ray_mem hzC (g := gx) fun t ht ↦
          hC₀_mem ⟨1, fun _ ↦ t, fun _ ↦ gx, fun _ ↦ ht, fun _ ↦ hgx, by simp⟩
        rw [WithLp.prod_inner_apply] at hray
        simpa [gx] using hray
  choose z hz_norm hz_top hz_psd hz_gen using hsep_eps
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨zinf, hzinf_mem, φ, hφ_strict, hφ_tendsto⟩ :=
    hcomp.tendsto_subseq (fun k ↦ mem_sphere_zero_iff_norm.mpr (hz_norm k))
  let M₀ := zinf.fst
  let α₀ := zinf.snd
  have hzinf_norm : ‖zinf‖ = 1 :=
    mem_sphere_zero_iff_norm.mp hzinf_mem
  have hfst : Tendsto (fun k ↦ (z (φ k)).fst) atTop (nhds M₀) :=
    (WithLp.fstL 2 ℝ (Matrix.SymmFrobenius (ι ⊕ Unit)) ℝ).continuous.continuousAt.tendsto.comp
      hφ_tendsto
  have hsnd : Tendsto (fun k ↦ (z (φ k)).snd) atTop (nhds α₀) :=
    (WithLp.sndL 2 ℝ (Matrix.SymmFrobenius (ι ⊕ Unit)) ℝ).continuous.continuousAt.tendsto.comp
      hφ_tendsto
  have htop_lim : inner ℝ M₀ (momentAugMatrix m S) + α₀ * ρ ≤ 0 := by
    have ht1 : Tendsto (fun k ↦ inner ℝ (z (φ k)).fst (momentAugMatrix m S) +
        (z (φ k)).snd * (ρ + (((φ k) : ℝ) + 1)⁻¹)) atTop
        (nhds (inner ℝ M₀ (momentAugMatrix m S) + α₀ * (ρ + 0))) := by
      have hinv : Tendsto (fun k ↦ (((φ k) : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.comp hφ_strict.tendsto_atTop))
      exact (hfst.inner tendsto_const_nhds).add (hsnd.mul (tendsto_const_nhds.add hinv))
    rw [add_zero] at ht1
    exact le_of_tendsto' ht1 fun k ↦ hz_top (φ k)
  have hM₀_psd : M₀ ∈ ProperCone.psdCone (ι ⊕ Unit) := by
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro R hR
    exact ge_of_tendsto' (hfst.inner tendsto_const_nhds) fun k ↦ hz_psd (φ k) R hR
  have hgen_lim : ∀ ξ : EuclideanSpace ℝ ι,
      0 ≤ inner ℝ M₀ (Matrix.SymmFrobenius.outerSelf (sumLiftVec ξ)) +
        α₀ * (if 0 < L ξ then 1 else 0) := fun ξ ↦
    ge_of_tendsto' ((hfst.inner tendsto_const_nhds).add (hsnd.mul tendsto_const_nhds))
      fun k ↦ hz_gen (φ k) ξ
  have hα_neg : α₀ < 0 := by
    by_contra! hα_nn
    have hΩ_int := posDef_momentAugMatrix m hS
    have hM₀_dual : M₀ ∈ ProperCone.innerDual (ProperCone.psdCone (ι ⊕ Unit) : Set _) := by
      rwa [ProperCone.innerDual_psdCone]
    by_cases hM0 : M₀ = 0
    · have hα_sq : α₀ ^ 2 = 1 := by
        have hns := hzinf_norm
        rw [← sq_eq_sq₀ (norm_nonneg zinf) zero_le_one, one_pow,
          WithLp.prod_norm_sq_eq_of_L2] at hns
        simp only [Real.norm_eq_abs, sq_abs, M₀, hM0, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add] at hns
        exact hns
      have hα1 : α₀ = 1 := by
        rcases sq_eq_one_iff.mp hα_sq with h1 | h1 <;> linarith
      rw [hM0, inner_zero_left, zero_add, hα1, one_mul] at htop_lim
      linarith [hρ.1]
    · have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hΩ_int hM₀_dual hM0
      rw [real_inner_comm] at hpos
      have hαρ : 0 ≤ α₀ * ρ := mul_nonneg hα_nn hρ.1.le
      linarith
  let τ : ℝ := -α₀
  have hτ_pos : 0 < τ := neg_pos.mpr hα_neg
  let M : Matrix.SymmFrobenius (ι ⊕ Unit) := τ⁻¹ • M₀
  have hM_psd : M ∈ ProperCone.psdCone (ι ⊕ Unit) :=
    (ProperCone.psdCone (ι ⊕ Unit)).smul_mem hM₀_psd (inv_nonneg.mpr hτ_pos.le)
  have hquad_pos : ∀ ξ : EuclideanSpace ℝ ι, 0 < L ξ →
      1 ≤ (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ M.toMatrix *ᵥ
        (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) := fun ξ hξ ↦ by
    have hg := hgen_lim ξ
    simp only [hξ, ↓reduceIte, mul_one] at hg
    have hinner : inner ℝ M₀ (Matrix.SymmFrobenius.outerSelf (sumLiftVec ξ)) =
        (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ M₀.toMatrix *ᵥ
          (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) :=
      inner_outerSelf_sumLiftVec M₀ ξ
    rw [hinner] at hg
    simp only [M, map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [le_inv_mul_iff₀ hτ_pos]
    linarith
  refine ⟨M, hM_psd, ?_, hquad_pos⟩
  rw [inner_smul_right, inv_mul_le_iff₀ hτ_pos, real_inner_comm]
  linarith

/-- **Distributionally robust quadratic chance-constraint SDP equivalence (Lemma 1 + Lemma 2)**:
when `S` is positive definite, `Q` is symmetric, and `ρ ∈ Set.Ioo 0 1`, the worst-case chance
constraint `∀ P ∈ meanCovAmbiguitySet m S, 1 - ρ ≤ P.real {ξ | L ξ ≤ 0}` holds if and only if
there exist `β : ℝ` and `M : Matrix.SymmFrobenius (ι ⊕ Unit)` satisfying
`IsQuadCVaRSDPFeasible Q q q₀ β M` and `β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M ≤ 0`. -/
theorem forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_sdp (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ ι) (q₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    (∀ P ∈ meanCovAmbiguitySet m S,
        1 - ρ ≤ P.real {ξ : EuclideanSpace ℝ ι |
          ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀ ≤ 0}) ↔
      ∃ (β : ℝ) (M : Matrix.SymmFrobenius (ι ⊕ Unit)),
        IsQuadCVaRSDPFeasible Q q q₀ β M ∧
        β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M ≤ 0 := by
  classical
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let L : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀
  have hL_eq : L = fun ξ ↦ Matrix.inhomogQuad Q ((1 / 2 : ℝ) • q.ofLp) q₀ ξ.ofLp := by
    ext ξ
    simp only [L, Matrix.inhomogQuad_apply, smul_dotProduct, smul_eq_mul]
    ring
  constructor
  · intro hjcc
    have hprob_le : ∀ P ∈ meanCovAmbiguitySet m S,
        P.real {ξ : EuclideanSpace ℝ ι | 0 < L ξ} ≤ ρ := fun P hP ↦ by
      have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
      have hmeas : MeasurableSet {ξ : EuclideanSpace ℝ ι | L ξ ≤ 0} :=
        measurableSet_le (by fun_prop) measurable_const
      have hcompl : {ξ : EuclideanSpace ℝ ι | L ξ ≤ 0}ᶜ =
          {ξ : EuclideanSpace ℝ ι | 0 < L ξ} := by
        ext ξ
        simp
      have h1 := hjcc P hP
      have h2 := measureReal_add_measureReal_compl (μ := P) hmeas
      rw [probReal_univ, hcompl] at h2
      linarith
    by_cases hex : ∃ x₁ : EuclideanSpace ℝ ι, 0 < L x₁
    · obtain ⟨x₁, hx₁⟩ := hex
      obtain ⟨Mtilde, hMtilde_psd, hMtilde_tr, hMtilde_quad⟩ :=
        exists_psd_moment_sep_of_forall_prob_le m hS Q q q₀ hρ hprob_le
      have hge_nonneg : ∀ x₀ : EuclideanSpace ℝ ι, 0 ≤ L x₀ →
          1 ≤ (x₀.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ Mtilde.toMatrix *ᵥ
            (x₀.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) := by
        intro x₀ hx₀
        rcases eq_or_lt_of_le hx₀ with h0 | hpos
        · let g : EuclideanSpace ℝ ι → ℝ := fun x ↦
            (x.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ Mtilde.toMatrix *ᵥ
              (x.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))
          have hg_cont : Continuous g := by
            have hsum_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦
                x.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) := by
              refine continuous_pi fun u ↦ ?_
              rcases u with i | ⟨⟩
              · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
              · exact continuous_const
            exact hsum_cont.dotProduct (Continuous.matrix_mulVec continuous_const hsum_cont)
          rw [Metric.continuous_iff] at hg_cont
          by_contra! hlt
          obtain ⟨δ, hδ_pos, hball⟩ := hg_cont x₀ (1 - g x₀) (by linarith)
          obtain ⟨x, hx_dist, hx_pos⟩ :=
            exists_seq_pos_tendsto_of_quadratic hQ q q₀ hx₁ h0.symm δ hδ_pos
          have hx_ge := hMtilde_quad x hx_pos
          have hx_diff := hball x hx_dist
          rw [Real.dist_eq, abs_lt] at hx_diff
          linarith
        · exact hMtilde_quad x₀ hpos
      let Q_M : Matrix ι ι ℝ := fun i j ↦ Mtilde.toMatrix (.inl i) (.inl j)
      let b_M : ι → ℝ := fun i ↦ Mtilde.toMatrix (.inl i) (.inr ())
      let c_M : ℝ := Mtilde.toMatrix (.inr ()) (.inr ())
      have hQ_M_symm : Q_M.IsSymm := by
        ext i j
        exact Mtilde.toMatrix_apply_comm (.inl j) (.inl i)
      have hM_eq : Mtilde.toMatrix = Matrix.homogQuadMatrix Q_M b_M c_M :=
        toMatrix_eq_homogQuadMatrix Mtilde
      have hslemma : ∃ τ : ℝ, 0 ≤ τ ∧
          Matrix.homogQuadMatrix (-Q_M) (-b_M) (1 - c_M) -
            τ • Matrix.homogQuadMatrix (-Q) (-((1 / 2 : ℝ) • q.ofLp)) (-q₀) ≤ 0 := by
        refine (Matrix.sLemma_inhomog_lmi_iff hQ_M_symm.neg hQ.neg
          ⟨x₁.ofLp, by rw [Matrix.inhomogQuad_neg, neg_lt_zero]; simpa [← hL_eq] using hx₁⟩
          ).mp fun x hx ↦ ?_
        rw [Matrix.inhomogQuad_neg, neg_nonpos] at hx
        have hge := hge_nonneg (WithLp.toLp 2 x) (by simpa [← hL_eq] using hx)
        rw [hM_eq, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec] at hge
        simp only [Matrix.inhomogQuad_apply, Matrix.neg_mulVec, dotProduct_neg,
          neg_dotProduct] at hge ⊢
        linarith
      obtain ⟨τ, hτ_nn, hLMI⟩ := hslemma
      have hτ_pos : 0 < τ := by
        refine lt_of_le_of_ne hτ_nn fun hτ0 ↦ ?_
        rw [← hτ0, zero_smul, sub_zero, Matrix.homogQuadMatrix_le_zero_iff] at hLMI
        obtain ⟨_, hfor⟩ := hLMI
        let P₀ := multivariateGaussian m S
        have hP₀ : P₀ ∈ meanCovAmbiguitySet m S :=
          multivariateGaussian_mem_meanCovAmbiguitySet m hS.posSemidef
        have hint_ge : 1 ≤ inner ℝ (momentAugMatrix m S) Mtilde := by
          rw [← integral_sumElim_dotProduct_mulVec_of_mem_meanCovAmbiguitySet hS_symm hP₀ Mtilde]
          have hprob₀ : IsProbabilityMeasure P₀ := (mem_meanCovAmbiguitySet_iff.mp hP₀).1
          have hfun_ge : ∀ ξ : EuclideanSpace ℝ ι, (1 : ℝ) ≤
              (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ Mtilde.toMatrix *ᵥ
                (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) := fun ξ ↦ by
            have hx := hfor ξ.ofLp
            rw [hM_eq, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec]
            simp only [Matrix.inhomogQuad_apply, Matrix.neg_mulVec, dotProduct_neg,
              neg_dotProduct] at hx ⊢
            linarith
          have hfM_eq : (fun ξ : EuclideanSpace ℝ ι ↦
              (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ Mtilde.toMatrix *ᵥ
                (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))) =
              fun ξ ↦ Matrix.inhomogQuad Q_M b_M c_M ξ.ofLp := by
            ext ξ
            rw [hM_eq, Matrix.sumElim_one_dotProduct_homogQuadMatrix_mulVec]
          have hfM_int : Integrable (fun ξ : EuclideanSpace ℝ ι ↦
              (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ Mtilde.toMatrix *ᵥ
                (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))) P₀ := by
            rw [hfM_eq]
            exact integrable_inhomogQuad_of_mem_meanCovAmbiguitySet hP₀ Q_M b_M c_M
          calc (1 : ℝ) = ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂P₀ := by
                rw [integral_const, probReal_univ, one_smul]
            _ ≤ ∫ ξ : EuclideanSpace ℝ ι,
                  (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ Mtilde.toMatrix *ᵥ
                    (ξ.ofLp ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) ∂P₀ :=
                integral_mono (integrable_const 1) hfM_int hfun_ge
        linarith [hρ.2]
      let β : ℝ := -τ⁻¹
      let M : Matrix.SymmFrobenius (ι ⊕ Unit) := τ⁻¹ • Mtilde
      refine ⟨β, M,
        ⟨(ProperCone.psdCone (ι ⊕ Unit)).smul_mem hMtilde_psd (inv_nonneg.mpr hτ_pos.le), ?_⟩, ?_⟩
      · rw [ProperCone.mem_psdCone_iff]
        have hpos_neg : (-(Matrix.homogQuadMatrix (-Q_M) (-b_M) (1 - c_M) -
            τ • Matrix.homogQuadMatrix (-Q) (-((1 / 2 : ℝ) • q.ofLp)) (-q₀))).PosSemidef := by
          rw [Matrix.le_iff, zero_sub] at hLMI
          exact hLMI
        have hscaled := hpos_neg.smul (inv_nonneg.mpr hτ_pos.le)
        have heq_mat : τ⁻¹ • -(Matrix.homogQuadMatrix (-Q_M) (-b_M) (1 - c_M) -
            τ • Matrix.homogQuadMatrix (-Q) (-((1 / 2 : ℝ) • q.ofLp)) (-q₀)) =
            (M - quadShiftMat Q q q₀ β).toMatrix := by
          ext u v
          rcases u with i | ⟨⟩ <;> rcases v with j | ⟨⟩
          · simp only [M, map_smul, map_sub, Matrix.smul_apply, Matrix.neg_apply,
              Matrix.sub_apply, Matrix.homogQuadMatrix_inl_inl, toMatrix_quadShiftMat hQ,
              smul_eq_mul]
            dsimp [Q_M]
            field_simp [hτ_pos.ne']
            ring
          · simp only [M, map_smul, map_sub, Matrix.smul_apply, Matrix.neg_apply,
              Matrix.sub_apply, Matrix.homogQuadMatrix_inl_inr, toMatrix_quadShiftMat hQ,
              Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
            dsimp [b_M]
            field_simp [hτ_pos.ne']
            ring
          · simp only [M, map_smul, map_sub, Matrix.smul_apply, Matrix.neg_apply,
              Matrix.sub_apply, Matrix.homogQuadMatrix_inr_inl, toMatrix_quadShiftMat hQ,
              Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
            rw [Mtilde.toMatrix_apply_comm (.inr ()) (.inl j)]
            dsimp [b_M]
            field_simp [hτ_pos.ne']
            ring
          · simp only [M, β, map_smul, map_sub, Matrix.smul_apply, Matrix.neg_apply,
              Matrix.sub_apply, Matrix.homogQuadMatrix_inr_inr, toMatrix_quadShiftMat hQ,
              smul_eq_mul]
            dsimp [c_M]
            field_simp [hτ_pos.ne']
            ring
        rwa [heq_mat] at hscaled
      · rw [inner_smul_right]
        dsimp [β]
        have hnum : inner ℝ (momentAugMatrix m S) Mtilde - ρ ≤ 0 := sub_nonpos.mpr hMtilde_tr
        have hden : 0 < ρ * τ := mul_pos hρ.1 hτ_pos
        have heq_val : -τ⁻¹ + ρ⁻¹ * (τ⁻¹ * inner ℝ (momentAugMatrix m S) Mtilde) =
            (inner ℝ (momentAugMatrix m S) Mtilde - ρ) / (ρ * τ) := by
          field_simp [hρ.1.ne', hτ_pos.ne']
          ring
        rw [heq_val]
        exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    · push Not at hex
      refine ⟨0, 0, ⟨(ProperCone.psdCone (ι ⊕ Unit)).zero_mem, ?_⟩, ?_⟩
      · rw [zero_sub, ProperCone.mem_psdCone_iff]
        have hle0 : Matrix.homogQuadMatrix Q ((1 / 2 : ℝ) • q.ofLp) (q₀ - 0) ≤ 0 := by
          rw [Matrix.homogQuadMatrix_le_zero_iff]
          refine ⟨hQ, fun x ↦ ?_⟩
          rw [sub_zero, ← congrFun hL_eq (WithLp.toLp 2 x)]
          exact hex (WithLp.toLp 2 x)
        rw [Matrix.le_iff, zero_sub] at hle0
        have heq_mat : (-quadShiftMat Q q q₀ 0).toMatrix =
            -Matrix.homogQuadMatrix Q ((1 / 2 : ℝ) • q.ofLp) (q₀ - 0) := by
          rw [map_neg, toMatrix_quadShiftMat hQ]
        rw [heq_mat]
        exact hle0
      · simp
  · rintro ⟨β, M, hM, hval⟩ P hP
    have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
    have hL_int : Integrable L P := by
      rw [hL_eq]
      exact integrable_inhomogQuad_of_mem_meanCovAmbiguitySet hP Q ((1 / 2 : ℝ) • q.ofLp) q₀
    have hES_le : ProbabilityTheory.rvExpectedShortfall P (1 - ρ) L ≤ 0 :=
      (rvExpectedShortfall_quad_le_sdp hS_symm hP hQ q q₀ hρ hM).trans hval
    have hCVaR : IsMeasureCVaRFeasible P L ρ :=
      (isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hρ).mpr ⟨hL_int, hES_le⟩
    exact measureJCC_real_of_isMeasureCVaRFeasible hρ hCVaR

/-- **Zymler–Kuhn–Rustem quadratic CVaR chance-constraint equivalence (Lemma 1)**: when `S` is
positive definite, `Q` is symmetric, and `ρ ∈ Set.Ioo 0 1`, worst-case chance-constraint
satisfaction `∀ P ∈ meanCovAmbiguitySet m S, 1 - ρ ≤ P.real {ξ | L ξ ≤ 0}` holds if and only if
worst-case CVaR is nonpositive:
`∀ P ∈ meanCovAmbiguitySet m S, rvExpectedShortfall P (1 - ρ) L ≤ 0`. -/
theorem forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_cvar (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ ι) (q₀ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    (∀ P ∈ meanCovAmbiguitySet m S,
        1 - ρ ≤ P.real {ξ : EuclideanSpace ℝ ι |
          ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀ ≤ 0}) ↔
      (∀ P ∈ meanCovAmbiguitySet m S,
        ProbabilityTheory.rvExpectedShortfall P (1 - ρ)
          (fun ξ : EuclideanSpace ℝ ι ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀) ≤ 0) := by
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let L : EuclideanSpace ℝ ι → ℝ := fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀
  have hL_eq : L = fun ξ ↦ Matrix.inhomogQuad Q ((1 / 2 : ℝ) • q.ofLp) q₀ ξ.ofLp := by
    ext ξ
    simp only [L, Matrix.inhomogQuad_apply, smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨fun hjcc P hP ↦ ?_, fun hcvar P hP ↦ ?_⟩
  · obtain ⟨β, M, hM, hval⟩ :=
      (forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_sdp m hS hQ q q₀ hρ).mp hjcc
    exact (rvExpectedShortfall_quad_le_sdp hS_symm hP hQ q q₀ hρ hM).trans hval
  · have hprob : IsProbabilityMeasure P := (mem_meanCovAmbiguitySet_iff.mp hP).1
    have hL_int : Integrable L P := by
      rw [hL_eq]
      exact integrable_inhomogQuad_of_mem_meanCovAmbiguitySet hP Q ((1 / 2 : ℝ) • q.ofLp) q₀
    exact measureJCC_real_of_isMeasureCVaRFeasible hρ
      ((isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hρ).mpr ⟨hL_int, hcvar P hP⟩)

end QuadChanceEquiv

/-! ### Non-vacuity and sharpness witnesses on `Fin 1` -/

section Witnesses

/-- Concrete `Fin 1` non-vacuity witness for quadratic worst-case CVaR and distributionally robust
chance constraints: for `(m, S) = (0, I₁)`, `ρ = 1 / 2`, and `L(ξ) = ξ₀² - 2`, both the worst-case
chance constraint `1 / 2 ≤ P.real {ξ | ξ₀² - 2 ≤ 0}` and the SDP reformulation hold across all
`P ∈ meanCovAmbiguitySet 0 1` (certified via `(β, M) = (-2, diag(1, 0))`). -/
theorem exists_quadCVaR_witness_fin_one :
    let m : EuclideanSpace ℝ (Fin 1) := 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let q : EuclideanSpace ℝ (Fin 1) := 0
    let q₀ : ℝ := -2
    let ρ : ℝ := 1 / 2
    S.PosDef ∧ Q.IsSymm ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ P ∈ meanCovAmbiguitySet m S,
        1 - ρ ≤ P.real {ξ : EuclideanSpace ℝ (Fin 1) |
          ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀ ≤ 0}) ∧
      (∃ (β : ℝ) (M : Matrix.SymmFrobenius (Fin 1 ⊕ Unit)),
        IsQuadCVaRSDPFeasible Q q q₀ β M ∧
        β + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M ≤ 0) := by
  intro m S Q q q₀ ρ
  have hS : S.PosDef := by
    simpa [S] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  have hQ : Q.IsSymm := Matrix.isSymm_one
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [ρ]
  let M : Matrix.SymmFrobenius (Fin 1 ⊕ Unit) :=
    Matrix.SymmFrobenius.symmSingle (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1))
  have hM_psd : M ∈ ProperCone.psdCone (Fin 1 ⊕ Unit) :=
    ProperCone.symmSingle_self_mem_psdCone (Sum.inl (0 : Fin 1))
  have hM_eq : M - quadShiftMat Q q q₀ (-2) = 0 := by
    ext u v
    rcases u with i | ⟨⟩ <;> rcases v with j | ⟨⟩
    · fin_cases i; fin_cases j
      simp [M, Q, toMatrix_quadShiftMat hQ]
    · fin_cases i
      simp [M, q, toMatrix_quadShiftMat hQ, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · fin_cases j
      simp [M, q, toMatrix_quadShiftMat hQ, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    · simp [M, q₀, toMatrix_quadShiftMat hQ, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hM_sub : M - quadShiftMat Q q q₀ (-2) ∈ ProperCone.psdCone (Fin 1 ⊕ Unit) := by
    rw [hM_eq]
    exact (ProperCone.psdCone (Fin 1 ⊕ Unit)).zero_mem
  have hfeas : IsQuadCVaRSDPFeasible Q q q₀ (-2) M := ⟨hM_psd, hM_sub⟩
  have hval : (-2 : ℝ) + ρ⁻¹ * inner ℝ (momentAugMatrix m S) M ≤ 0 := by
    have hinner : inner ℝ (momentAugMatrix m S) M = 1 := by
      rw [Matrix.SymmFrobenius.inner_eq_sum]
      simp [M, toMatrix_momentAugMatrix m hS.isHermitian.isSymm, m, S,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [hinner]
    norm_num [ρ]
  exact ⟨hS, hQ, hρ,
    (forall_mem_meanCovAmbiguitySet_quad_le_zero_iff_sdp m hS hQ q q₀ hρ).mpr
      ⟨-2, M, hfeas, hval⟩,
    ⟨-2, M, hfeas, hval⟩⟩

/-- Boundary sharpness witness at `ρ = 0`: the `1 - ρ = 1` worst-case probability bound for
`L(ξ) = ξ₀² - 2` fails on a 3-point measure in `meanCovAmbiguitySet 0 1` supported at `{-2, 0, 2}`
with weights `(1/8, 3/4, 1/8)` (giving satisfaction probability `3/4 < 1`), showing necessity of
`0 < ρ`. -/
theorem not_forall_mem_meanCovAmbiguitySet_quad_le_zero_of_rho_zero :
    let m : EuclideanSpace ℝ (Fin 1) := 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let q : EuclideanSpace ℝ (Fin 1) := 0
    let q₀ : ℝ := -2
    ¬ (∀ P ∈ meanCovAmbiguitySet m S,
        1 - (0 : ℝ) ≤ P.real {ξ : EuclideanSpace ℝ (Fin 1) |
          ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp + q.ofLp ⬝ᵥ ξ.ofLp + q₀ ≤ 0}) := by
  intro m S Q q q₀ hall
  have hS : S.IsSymm := Matrix.isSymm_one
  let w : Fin 3 → ℝ := ![1 / 8, 3 / 4, 1 / 8]
  let ξ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![(-2 : ℝ)], WithLp.toLp 2 ![(0 : ℝ)], WithLp.toLp 2 ![(2 : ℝ)]]
  have hw : ∀ k : Fin 3, 0 ≤ w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hmom : (∑ k : Fin 3, w k • Matrix.SymmFrobenius.outerSelf (sumLiftVec (ξ k))) =
      momentAugMatrix m S := by
    ext u v
    rcases u with i | ⟨⟩ <;> rcases v with j | ⟨⟩
    · fin_cases i; fin_cases j
      simp [Fin.sum_univ_three, w, ξ, m, S, toMatrix_momentAugMatrix m hS]
      norm_num
    · fin_cases i
      simp [Fin.sum_univ_three, w, ξ, m, S]
    · fin_cases j
      simp [Fin.sum_univ_three, w, ξ, m, S]
    · simp [Fin.sum_univ_three, w, ξ, m, S]
      norm_num
  obtain ⟨P, hP_mem, hP_int⟩ := exists_discrete_measure_of_atomic_decomp m hS w ξ hw hmom
  let E : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | x.ofLp ⬝ᵥ Q *ᵥ x.ofLp + q.ofLp ⬝ᵥ x.ofLp + q₀ ≤ 0}
  have hE_meas : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hreal : P.real E = ∫ x, Set.indicator E (fun _ ↦ (1 : ℝ)) x ∂P := by
    change P.real E = ∫ x, Set.indicator E 1 x ∂P
    rw [integral_indicator_one hE_meas]
  rw [(hP_int _ (Measurable.indicator measurable_const hE_meas)).2] at hreal
  have h0 : ξ 0 ∉ E := by simp [E, ξ, Q, q, q₀]
  have h1 : ξ 1 ∈ E := by simp [E, ξ, Q, q, q₀]
  have h2 : ξ 2 ∉ E := by simp [E, ξ, Q, q, q₀]
  have hP_lt : P.real E < 1 := by
    rw [hreal, Fin.sum_univ_three, Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
      Set.indicator_of_notMem h2]
    norm_num [w]
  linarith [hall P hP_mem]

end Witnesses

end PaperLib.ChanceConstrained
