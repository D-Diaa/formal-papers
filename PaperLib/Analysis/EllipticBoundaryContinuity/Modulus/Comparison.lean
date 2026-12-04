module

public import PaperLib.Analysis.EllipticBoundaryContinuity.Barrier

import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Quantitative Perron Barrier Moduli and Bouligand Comparison

This module converts quantitative upper and lower shell bounds on classical and superharmonic
barriers into explicit boundary moduli of continuity and Hölder estimates, first for Perron
solutions of Laplace's equation (`TauCeti.perronSolution`) on finite-dimensional real inner product
spaces, and then via Bouligand's quantitative local barrier comparison theorem for inhomogeneous
variable-coefficient equations `ℒ_{a,b,c} u = f` (`TauCeti.PDE.nonDivergenceOp`) with `c ≤ 0`,
culminating in two-scale Hölder interpolation from a fixed strong elliptic barrier and a
scale-invariant family of local elliptic barriers.

## Main declarations

* `TauCeti.PDE.abs_perronSolution_sub_le_of_isBarrier`,
  `TauCeti.PDE.abs_perronSolution_sub_le_rpow_of_isBarrier`,
  `TauCeti.PDE.exists_abs_perronSolution_sub_le_rpow_of_isBarrier`: quantitative barrier modulus
  and explicit `α p / (α + p)`-Hölder continuity at `ξ` for Perron solutions.
* `TauCeti.PDE.le_of_nonDivergenceOp_ge_neg_of_le_frontier`: local differential comparison
  principle on bounded open subsets of `ℝⁿ` for `ℒ_{a,b,c}` with `c ≤ 0` against strict
  nonnegative supersolutions of `ℒ_{a,b,0}`.
* `TauCeti.PDE.abs_sub_le_of_isStrongEllipticBarrier`,
  `TauCeti.PDE.abs_sub_le_of_two_ellipticBarriers`: Bouligand's single-strong-barrier and
  two-barrier local boundary oscillation and interior forcing estimates.
* `TauCeti.PDE.abs_sub_le_rpow_of_two_scale_barriers`: quantitative `α p / (α + p)`-Hölder
  interpolation from a fixed strong elliptic barrier and a scale-invariant family of local
  elliptic barriers.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Quantitative scale-balancing helper identities -/

section ScaleBalancing

/-- Intersection of `closure (Ω ∩ ball ξ r)` with a smaller concentric ball `ball ξ δ` lies inside
`closure (Ω ∩ ball ξ δ)`. -/
private lemma closure_inter_ball_inter_ball_subset {E : Type*} [PseudoMetricSpace E]
    {Ω : Set E} {ξ : E} {r δ : ℝ} :
    closure (Ω ∩ ball ξ r) ∩ ball ξ δ ⊆ closure (Ω ∩ ball ξ δ) := fun _ hx ↦
  closure_mono (fun _ (hy : _ ∈ ball ξ δ ∩ (Ω ∩ ball ξ r)) ↦ Set.mem_inter hy.2.1 hy.1)
    (isOpen_ball.inter_closure (Set.mem_inter hx.2 hx.1))

/-- Algebraic scale-balancing identities for `0 < d < ρ`, `0 < α`, and `0 < p` at the intermediate
radius `δ = ρ (d / ρ)^(p / (α + p)) ∈ (d, ρ)` with balanced Hölder exponent
`μ = α p / (α + p)`. -/
private lemma rpow_balance_identities {ρ d α p : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hdρ : d < ρ)
    (hα : 0 < α) (hp : 0 < p) :
    let δ := ρ * (d / ρ) ^ (p / (α + p))
    let μ := α * p / (α + p)
    0 < δ ∧ d < δ ∧ δ < ρ ∧
      δ ^ α = ρ ^ (α ^ 2 / (α + p)) * d ^ μ ∧
      (d / δ) ^ p = ρ ^ (-μ) * d ^ μ ∧
      d ^ p / δ ^ p = ρ ^ (-μ) * d ^ μ ∧
      d ^ p ≤ ρ ^ (p ^ 2 / (α + p)) * d ^ μ := by
  intro δ μ
  have hαp : 0 < α + p := add_pos hα hp
  have hd_div_pos : 0 < d / ρ := div_pos hd hρ
  have hd_div_lt : d / ρ < 1 := (div_lt_one hρ).mpr hdρ
  have hθ_pos : 0 < p / (α + p) := div_pos hp hαp
  have hθ_lt : p / (α + p) < 1 := (div_lt_one hαp).mpr (by linarith)
  have hδ_pos : 0 < δ := mul_pos hρ (Real.rpow_pos_of_pos hd_div_pos _)
  have hδ_lt : δ < ρ := mul_lt_of_lt_one_right hρ
    (Real.rpow_lt_one hd_div_pos.le hd_div_lt hθ_pos)
  have hd_lt_δ : d < δ := by
    have h1 : (d / ρ) ^ (1 : ℝ) < (d / ρ) ^ (p / (α + p)) :=
      Real.rpow_lt_rpow_of_exponent_gt hd_div_pos hd_div_lt hθ_lt
    rw [Real.rpow_one] at h1
    calc d = ρ * (d / ρ) := by rw [mul_div_cancel₀ _ hρ.ne']
      _ < ρ * (d / ρ) ^ (p / (α + p)) := mul_lt_mul_of_pos_left h1 hρ
  have hδ_eq : δ = ρ ^ (α / (α + p)) * d ^ (p / (α + p)) := by
    dsimp only [δ]
    rw [Real.div_rpow hd.le hρ.le, div_eq_mul_inv, ← Real.rpow_neg hρ.le]
    calc ρ * (d ^ (p / (α + p)) * ρ ^ (-(p / (α + p))))
        = (ρ ^ (1 : ℝ) * ρ ^ (-(p / (α + p)))) * d ^ (p / (α + p)) := by rw [Real.rpow_one]; ring
      _ = ρ ^ (α / (α + p)) * d ^ (p / (α + p)) := by
          rw [← Real.rpow_add hρ]
          congr 2; field_simp [hαp.ne']; ring
  have hδα : δ ^ α = ρ ^ (α ^ 2 / (α + p)) * d ^ μ := by
    rw [hδ_eq, Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hρ.le, ← Real.rpow_mul hd.le]
    congr 2 <;> [ring; (dsimp only [μ]; ring)]
  have hd_div_δ : d / δ = ρ ^ (-(α / (α + p))) * d ^ (α / (α + p)) := by
    rw [hδ_eq, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_neg hρ.le, ← Real.rpow_neg hd.le]
    calc d * ρ ^ (-(α / (α + p))) * d ^ (-(p / (α + p)))
        = ρ ^ (-(α / (α + p))) * (d ^ (1 : ℝ) * d ^ (-(p / (α + p)))) := by
            rw [Real.rpow_one]; ring
      _ = ρ ^ (-(α / (α + p))) * d ^ (α / (α + p)) := by
          rw [← Real.rpow_add hd]
          congr 2; field_simp [hαp.ne']; ring
  have hquot1 : (d / δ) ^ p = ρ ^ (-μ) * d ^ μ := by
    rw [hd_div_δ, Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_mul hρ.le, ← Real.rpow_mul hd.le]
    congr 2 <;> (dsimp only [μ]; ring)
  have hquot2 : d ^ p / δ ^ p = ρ ^ (-μ) * d ^ μ := by
    rw [← Real.div_rpow hd.le hδ_pos.le, hquot1]
  have hdp_le : d ^ p ≤ ρ ^ (p ^ 2 / (α + p)) * d ^ μ := by
    have hexp_pos : 0 ≤ p ^ 2 / (α + p) := div_nonneg (sq_nonneg p) hαp.le
    have hsplit : p = p ^ 2 / (α + p) + μ := by dsimp only [μ]; field_simp [hαp.ne']; ring
    conv_lhs => rw [hsplit, Real.rpow_add hd]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hdρ.le hexp_pos)
      (Real.rpow_nonneg hd.le _)
  exact ⟨hδ_pos, hd_lt_δ, hδ_lt, hδα, hquot1, hquot2, hdp_le⟩

end ScaleBalancing

/-! ### Quantitative barrier modulus and Hölder continuity for Perron solutions -/

section PerronModulus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Quantitative barrier modulus for Perron solutions.** On a bounded open subset `Ω` of a
nontrivial finite-dimensional real inner product space `E`, if `|g(z) - g(ξ)| ≤ M` on
`frontier Ω`, `w` is a superharmonic Perron barrier (`TauCeti.IsBarrier Ω ξ w`), `|g(z) - g(ξ)| ≤ ε`
on `frontier Ω ∩ ball ξ δ`, and `m ≤ w(z)` outside `ball ξ δ`, then the Perron solution satisfies
`|perronSolution Ω g x - g ξ| ≤ ε + (M / m) * w x` across `closure Ω`. -/
theorem abs_perronSolution_sub_le_of_isBarrier
    {Ω : Set E} {g w : E → ℝ} {ξ : E} {M δ m ε : ℝ}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hM : 0 ≤ M) (hgM : ∀ z ∈ frontier Ω, |g z - g ξ| ≤ M)
    (hw : TauCeti.IsBarrier Ω ξ w)
    (hδ : 0 < δ) (hm : 0 < m) (hε : 0 ≤ ε)
    (hgε : ∀ z ∈ frontier Ω ∩ ball ξ δ, |g z - g ξ| ≤ ε)
    (hwm : ∀ z ∈ closure Ω \ ball ξ δ, m ≤ w z) :
    ∀ x ∈ closure Ω, |TauCeti.perronSolution Ω g x - g ξ| ≤ ε + (M / m) * w x := by
  set k := M / m
  have hk : 0 ≤ k := div_nonneg hM hm.le
  have hfr : ∀ z ∈ frontier Ω, |g z - g ξ| ≤ ε + k * w z := fun z hz ↦ by
    have hzc : z ∈ closure Ω := frontier_subset_closure hz
    rcases eq_or_ne z ξ with rfl | hne
    · rw [hw.apply_self, mul_zero, add_zero]
      exact hgε z ⟨hz, mem_ball_self hδ⟩
    · have hwz : 0 ≤ w z := (hw.pos z hzc hne).le
      by_cases hzδ : z ∈ ball ξ δ
      · exact (hgε z ⟨hz, hzδ⟩).trans (le_add_of_nonneg_right (mul_nonneg hk hwz))
      · have h1 : M ≤ k * w z := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm]
          exact mul_le_mul_of_nonneg_left (hwm z ⟨hzc, hzδ⟩) hM
        exact (hgM z hz).trans (h1.trans (le_add_of_nonneg_left hε))
  have hsub_add : ∀ c : ℝ, TauCeti.SubharmonicOn (-fun x ↦ c + k * w x) Ω := fun c ↦ by
    have h := (hw.subharmonicOn_neg.const_smul hk).sub_harmonicOnNhd (harmonicOnNhd_const c) hΩ
    have heq : (k • -w) - (fun _ ↦ c) = -fun x ↦ c + k * w x := by
      ext x; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    rwa [heq] at h
  have hlow : (fun x ↦ (g ξ - ε) + -k * w x) ∈ TauCeti.perronFamily Ω g := by
    refine TauCeti.mem_perronFamily.2 ⟨?_, continuousOn_const.add (hw.continuousOn.const_smul (-k)),
      fun z hz ↦ by linarith [(abs_le.1 (hfr z hz)).1]⟩
    convert hsub_add (ε - g ξ) using 2 with x
    simp only [Pi.neg_apply]; ring
  have hg_bdd : BddAbove (g '' frontier Ω) := ⟨g ξ + M, forall_mem_image.2 fun z hz ↦ by
    linarith [(abs_le.1 (hgM z hz)).2]⟩
  intro x hx
  refine abs_le.2 ⟨?_, ?_⟩
  · have := TauCeti.le_perronSolution hΩ hb hg_bdd hlow hx
    linarith
  · have hup : TauCeti.perronSolution Ω g x ≤ (g ξ + ε) + k * w x :=
      TauCeti.perronSolution_le_of_forall_le ⟨_, hlow⟩ fun v hv ↦ by
        obtain ⟨hv_sub, hv_cont, hv_fr⟩ := TauCeti.mem_perronFamily.1 hv
        exact hv_sub.le_of_le_frontier_of_subharmonicOn_neg hΩ hb hv_cont
          (hsub_add (g ξ + ε)) (continuousOn_const.add (hw.continuousOn.const_smul k))
          (fun z hz ↦ (hv_fr z hz).trans (by linarith [(abs_le.1 (hfr z hz)).2])) x hx
    linarith

/-- Explicit closed-form `α p / (α + p)`-Hölder bound for `TauCeti.perronSolution Ω g` at `ξ` when
`g` is `α`-Hölder at `ξ` along `frontier Ω` and the barrier `w` obeys two-sided power bounds of
order `p` on `ball ξ ρ` together with the far-field collar bound `c_w * ρ^p ≤ w`. -/
theorem abs_perronSolution_sub_le_rpow_of_isBarrier
    {Ω : Set E} {g w : E → ℝ} {ξ : E} {M L α ρ c_w C_w p : ℝ}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hM : 0 ≤ M) (hgM : ∀ z ∈ frontier Ω, |g z - g ξ| ≤ M)
    (hw : TauCeti.IsBarrier Ω ξ w)
    (hL : 0 ≤ L) (hα : 0 < α) (hgL : ∀ z ∈ frontier Ω, |g z - g ξ| ≤ L * ‖z - ξ‖ ^ α)
    (hρ : 0 < ρ) (hcw : 0 < c_w) (hp : 0 < p)
    (hw_hi : ∀ x ∈ closure Ω ∩ ball ξ ρ, w x ≤ C_w * ‖x - ξ‖ ^ p)
    (hw_lo : ∀ z ∈ closure Ω ∩ closedBall ξ ρ, c_w * ‖z - ξ‖ ^ p ≤ w z)
    (hw_far : ∀ z ∈ closure Ω \ ball ξ ρ, c_w * ρ ^ p ≤ w z) :
    let μ := α * p / (α + p)
    let CStar := max (M * ρ ^ (-μ))
      (L * ρ ^ (α ^ 2 / (α + p)) + (M * C_w / c_w) * ρ ^ (-μ))
    0 ≤ CStar ∧ ∀ x ∈ closure Ω, |TauCeti.perronSolution Ω g x - g ξ| ≤ CStar * ‖x - ξ‖ ^ μ := by
  intro μ CStar
  have hαp : 0 < α + p := add_pos hα hp
  have hμ : 0 < μ := div_pos (mul_pos hα hp) hαp
  have hC_nonneg : 0 ≤ CStar := le_max_of_le_left (mul_nonneg hM (Real.rpow_nonneg hρ.le _))
  refine ⟨hC_nonneg, fun x hx ↦ ?_⟩
  set d := ‖x - ξ‖
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  have hglobal : |TauCeti.perronSolution Ω g x - g ξ| ≤ M := by
    have hlow_c : (fun _ : E ↦ g ξ - M) ∈ TauCeti.perronFamily Ω g :=
      TauCeti.mem_perronFamily.2 ⟨(harmonicOnNhd_const _).subharmonicOn, continuousOn_const,
        fun z hz ↦ by linarith [(abs_le.1 (hgM z hz)).1]⟩
    have hg_bdd : BddAbove (g '' frontier Ω) := ⟨g ξ + M, forall_mem_image.2 fun z hz ↦ by
      linarith [(abs_le.1 (hgM z hz)).2]⟩
    refine abs_le.2 ⟨?_, ?_⟩
    · have := TauCeti.le_perronSolution hΩ hb hg_bdd hlow_c hx
      linarith
    · have := TauCeti.perronSolution_le (M := g ξ + M) hΩ hb ⟨_, hlow_c⟩
        (fun z hz ↦ by linarith [(abs_le.1 (hgM z hz)).2]) hx
      linarith
  have hstep_δ : ∀ δ : ℝ, 0 < δ → δ ≤ ρ → ∀ y ∈ closure Ω,
      |TauCeti.perronSolution Ω g y - g ξ| ≤
        L * δ ^ α + (M / (c_w * δ ^ p)) * w y := fun δ hδ hδρ y hy ↦ by
    have hm_pos : 0 < c_w * δ ^ p := mul_pos hcw (Real.rpow_pos_of_pos hδ p)
    have hwm_δ : ∀ z ∈ closure Ω \ ball ξ δ, c_w * δ ^ p ≤ w z := fun z hz ↦ by
      by_cases hzρ : z ∈ ball ξ ρ
      · have h1 : δ ≤ ‖z - ξ‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz.2)
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le h1 hp.le) hcw.le).trans
          (hw_lo z ⟨hz.1, ball_subset_closedBall hzρ⟩)
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hδρ hp.le) hcw.le).trans
          (hw_far z ⟨hz.1, hzρ⟩)
    have hg_δ : ∀ z ∈ frontier Ω ∩ ball ξ δ, |g z - g ξ| ≤ L * δ ^ α := fun z hz ↦ by
      have h1 : ‖z - ξ‖ ≤ δ := (by simpa [mem_ball, dist_eq_norm] using hz.2 : ‖z - ξ‖ < δ).le
      exact (hgL z hz.1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hα.le) hL)
    exact abs_perronSolution_sub_le_of_isBarrier hΩ hb hM hgM hw hδ hm_pos
      (mul_nonneg hL (Real.rpow_nonneg hδ.le α)) hg_δ hwm_δ y hy
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hx_eq : x = ξ := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
    subst hx_eq
    have hd_z : d = 0 := by simp [d]
    rw [hd_z, Real.zero_rpow hμ.ne', mul_zero]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    set δ := min ρ ((η / (L + 1)) ^ (1 / α))
    have hδ_pos : 0 < δ := lt_min hρ (Real.rpow_pos_of_pos (by positivity) _)
    have hLδ : L * δ ^ α ≤ η := by
      have h1 : δ ^ α ≤ ((η / (L + 1)) ^ (1 / α)) ^ α :=
        Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
      have h2 : L * (η / (L + 1)) ≤ (L + 1) * (η / (L + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      exact (mul_le_mul_of_nonneg_left h1 hL).trans h2
    have ha := hstep_δ δ hδ_pos (min_le_left _ _) x hx
    rw [hw.apply_self, mul_zero, add_zero] at ha
    exact ha.trans hLδ
  · rcases le_or_gt ρ d with hρd | hdρ
    · calc |TauCeti.perronSolution Ω g x - g ξ| ≤ M := hglobal
        _ = M * (ρ ^ (-μ) * ρ ^ μ) := by
            rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ M * (ρ ^ (-μ) * d ^ μ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρd hμ.le)
                (Real.rpow_nonneg hρ.le _)) hM
        _ = (M * ρ ^ (-μ)) * d ^ μ := by ring
        _ ≤ CStar * d ^ μ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le _)
    · obtain ⟨hδ_pos, _, hδ_lt_ρ, hδα, _, hquot, _⟩ :=
        rpow_balance_identities hρ hd_pos hdρ hα hp
      set δ := ρ * (d / ρ) ^ (p / (α + p))
      have ha := hstep_δ δ hδ_pos hδ_lt_ρ.le x hx
      have hx_ball : x ∈ ball ξ ρ := by simpa [mem_ball, dist_eq_norm, d] using hdρ
      have hwx : w x ≤ C_w * d ^ p := hw_hi x ⟨hx, hx_ball⟩
      have hm_pos : 0 < c_w * δ ^ p := mul_pos hcw (Real.rpow_pos_of_pos hδ_pos p)
      have hterm2 : (M / (c_w * δ ^ p)) * w x ≤ (M * C_w / c_w) * ρ ^ (-μ) * d ^ μ := by
        calc (M / (c_w * δ ^ p)) * w x
            ≤ (M / (c_w * δ ^ p)) * (C_w * d ^ p) :=
              mul_le_mul_of_nonneg_left hwx (div_nonneg hM hm_pos.le)
          _ = (M * C_w / c_w) * (d ^ p / δ ^ p) := by ring
          _ = (M * C_w / c_w) * ρ ^ (-μ) * d ^ μ := by rw [hquot]; ring
      calc |TauCeti.perronSolution Ω g x - g ξ|
          ≤ L * δ ^ α + (M / (c_w * δ ^ p)) * w x := ha
        _ ≤ L * (ρ ^ (α ^ 2 / (α + p)) * d ^ μ) + (M * C_w / c_w) * ρ ^ (-μ) * d ^ μ := by
            rw [← hδα]; linarith
        _ = (L * ρ ^ (α ^ 2 / (α + p)) + (M * C_w / c_w) * ρ ^ (-μ)) * d ^ μ := by ring
        _ ≤ CStar * d ^ μ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _)

end PerronModulus

/-- **Quantitative Hölder continuity for Perron solutions.** Given scalar parameters `0 ≤ M`,
`0 ≤ L`, `0 < α`, `0 < ρ`, `0 < c_w`, `C_w : ℝ`, and `0 < p`, there exists `C_* ≥ 0` (depending
only on `M, L, α, ρ, c_w, C_w, p`) such that on any bounded open subset `Ω` of a nontrivial
finite-dimensional real inner product space `E`, under `α`-Hölder boundary oscillation of `g` at `ξ`
and two-sided power bounds of order `p` on a superharmonic Perron barrier `w`,
`|perronSolution Ω g x - g ξ| ≤ C_* * ‖x - ξ‖ ^ (α * p / (α + p))` holds on `closure Ω`. -/
theorem exists_abs_perronSolution_sub_le_rpow_of_isBarrier.{u}
    {M L α ρ c_w C_w p : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hα : 0 < α)
    (hρ : 0 < ρ) (hcw : 0 < c_w) (hp : 0 < p) :
    ∃ CStar ≥ 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
      {Ω : Set E} {g w : E → ℝ} {ξ : E},
      IsOpen Ω → Bornology.IsBounded Ω →
      (∀ z ∈ frontier Ω, |g z - g ξ| ≤ M) →
      TauCeti.IsBarrier Ω ξ w →
      (∀ z ∈ frontier Ω, |g z - g ξ| ≤ L * ‖z - ξ‖ ^ α) →
      (∀ x ∈ closure Ω ∩ ball ξ ρ, w x ≤ C_w * ‖x - ξ‖ ^ p) →
      (∀ z ∈ closure Ω ∩ closedBall ξ ρ, c_w * ‖z - ξ‖ ^ p ≤ w z) →
      (∀ z ∈ closure Ω \ ball ξ ρ, c_w * ρ ^ p ≤ w z) →
      ∀ x ∈ closure Ω,
        |TauCeti.perronSolution Ω g x - g ξ| ≤ CStar * ‖x - ξ‖ ^ (α * p / (α + p)) := by
  let μ := α * p / (α + p)
  refine ⟨max (M * ρ ^ (-μ)) (L * ρ ^ (α ^ 2 / (α + p)) + (M * C_w / c_w) * ρ ^ (-μ)),
    le_max_of_le_left (mul_nonneg hM (Real.rpow_nonneg hρ.le _)),
    fun hΩ hb hgM hw hgL hw_hi hw_lo hw_far ↦
      (abs_perronSolution_sub_le_rpow_of_isBarrier hΩ hb hM hgM hw hL hα hgL
        hρ hcw hp hw_hi hw_lo hw_far).2⟩

/-! ### Bouligand's quantitative local barrier comparison theorem -/

section BouligandComparison

variable {n : ℕ}

/-- **Local non-divergence comparison against a strict nonnegative supersolution.** On a bounded
open set `U ⊆ ℝⁿ` where `a` has nonnegative quadratic form and `c ≤ 0`, if `v ∈ C⁰(closure U) ∩
C²(U)` satisfies `-F₀ ≤ ℒ_{a,b,c} v` on `U` and `Φ ∈ C⁰(closure U) ∩ C²(U)` satisfies `0 ≤ Φ` on
`closure U`, `v ≤ Φ` on `frontier U`, and `ℒ_{a,b,0} Φ ≤ -F₀ - τ` on `U` for some `τ > 0`, then
`v ≤ Φ` throughout `closure U`. -/
theorem le_of_nonDivergenceOp_ge_neg_of_le_frontier
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c v Φ : EuclideanSpace ℝ (Fin n) → ℝ} {F₀ τ : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (ha : ∀ x ∈ U, ∀ η : EuclideanSpace ℝ (Fin n), 0 ≤ (a x).toQuadraticForm' η)
    (hc : ∀ x ∈ U, c x ≤ 0) (hτ : 0 < τ)
    (hv_cont : ContinuousOn v (closure U)) (hv_c2 : ContDiffOn ℝ 2 v U)
    (hΦ_cont : ContinuousOn Φ (closure U)) (hΦ_c2 : ContDiffOn ℝ 2 Φ U)
    (hΦ_nonneg : ∀ x ∈ closure U, 0 ≤ Φ x)
    (hfr : ∀ z ∈ frontier U, v z ≤ Φ z)
    (hv_op : ∀ x ∈ U, -F₀ ≤ nonDivergenceOp a b c v x)
    (hΦ_op : ∀ x ∈ U, nonDivergenceOp a b 0 Φ x ≤ -F₀ - τ) :
    ∀ x ∈ closure U, v x ≤ Φ x := by
  intro x hx
  by_contra! hlt
  obtain ⟨xStar, hxStar_cl, hxStar_max⟩ :=
    hUb.isCompact_closure.exists_isMaxOn ⟨x, hx⟩ (hv_cont.sub hΦ_cont)
  have hpos : 0 < (v - Φ) xStar :=
    (sub_pos.mpr hlt).trans_le (isMaxOn_iff.mp hxStar_max x hx)
  have hxStar_U : xStar ∈ U := by
    by_contra hxStar_not_U
    have hfr_x : xStar ∈ frontier U := hU.frontier_eq ▸ ⟨hxStar_cl, hxStar_not_U⟩
    exact (sub_nonpos.mpr (hfr xStar hfr_x)).not_gt hpos
  have hv_pos : Φ xStar < v xStar := sub_pos.mp hpos
  have hcv : c xStar * v xStar ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hc xStar hxStar_U)
      ((hΦ_nonneg xStar hxStar_cl).trans hv_pos.le)
  have hv_at : ContDiffAt ℝ 2 v xStar := hv_c2.contDiffAt (hU.mem_nhds hxStar_U)
  have hΦ_at : ContDiffAt ℝ 2 Φ xStar := hΦ_c2.contDiffAt (hU.mem_nhds hxStar_U)
  have hsub_at : ContDiffAt ℝ 2 (v - Φ) xStar := hv_at.sub hΦ_at
  have hop_pos : 0 < nonDivergenceOp a b 0 (v - Φ) xStar := by
    rw [nonDivergenceOp_sub a b 0 hv_at hΦ_at]
    have hv0 : nonDivergenceOp a b c v xStar ≤ nonDivergenceOp a b 0 v xStar := by
      rw [nonDivergenceOp_apply, nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero]
      linarith
    linarith [hv_op xStar hxStar_U, hΦ_op xStar hxStar_U]
  rw [nonDivergenceOp_apply, Pi.zero_apply, zero_mul, add_zero] at hop_pos
  have hloc : IsLocalMax (v - Φ) xStar :=
    hxStar_max.isLocalMax (mem_of_superset (hU.mem_nhds hxStar_U) subset_closure)
  exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (ha xStar hxStar_U)
    hsub_at hop_pos hloc

/-- Pointwise operator lower bounds for `±(u - k)` when `-γ_c ≤ c ≤ 0` and `|ℒ_{a,b,c} u| ≤ F`. -/
private lemma nonDivergenceOp_sub_const_ge_neg {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u : EuclideanSpace ℝ (Fin n) → ℝ} {γ_c F k : ℝ}
    (hc : ∀ x ∈ U, -γ_c ≤ c x ∧ c x ≤ 0) (hu_c2 : ContDiffOn ℝ 2 u U)
    (hu_op : ∀ x ∈ U, |nonDivergenceOp a b c u x| ≤ F) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) :
    -(F + γ_c * |k|) ≤ nonDivergenceOp a b c (fun y ↦ u y - k) x ∧
      -(F + γ_c * |k|) ≤ nonDivergenceOp a b c (fun y ↦ -(u y - k)) x := by
  have hu_at : ContDiffAt ℝ 2 u x := hu_c2.contDiffAt (hU.mem_nhds hx)
  have hsub_eq : (fun y ↦ u y - k) = u - fun _ ↦ k := rfl
  have hneg_eq : (fun y ↦ -(u y - k)) = -(u - fun _ ↦ k) := rfl
  have hcx_abs : |c x| ≤ γ_c :=
    abs_le.mpr ⟨(hc x hx).1, (hc x hx).2.trans (by linarith [(hc x hx).1, (hc x hx).2])⟩
  have hck : |c x * k| ≤ γ_c * |k| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hcx_abs (abs_nonneg k)
  have hop_u := abs_le.mp (hu_op x hx)
  have hop_ck := abs_le.mp hck
  constructor
  · rw [hsub_eq, nonDivergenceOp_sub a b c hu_at contDiffAt_const, nonDivergenceOp_const]
    linarith
  · rw [hneg_eq, nonDivergenceOp_neg, nonDivergenceOp_sub a b c hu_at contDiffAt_const,
      nonDivergenceOp_const]
    linarith

/-- Linearity of `nonDivergenceOp a b 0` on affine-conic barrier combinations
`x ↦ ε + k₁ * w x + k₂ * W x`. -/
private lemma nonDivergenceOp_const_add_smul_add_smul
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε k₁ k₂ : ℝ) {w W : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffAt ℝ 2 w y) (hW : ContDiffAt ℝ 2 W y) :
    nonDivergenceOp a b 0 (fun x ↦ ε + k₁ * w x + k₂ * W x) y =
      k₁ * nonDivergenceOp a b 0 w y + k₂ * nonDivergenceOp a b 0 W y := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := (fun _ ↦ ε) + k₁ • w
  have hkw : ContDiffAt ℝ 2 (k₁ • w) y := hw.const_smul k₁
  have hkW : ContDiffAt ℝ 2 (k₂ • W) y := hW.const_smul k₂
  have hf : ContDiffAt ℝ 2 f y := contDiffAt_const.add hkw
  have heq : (fun x ↦ ε + k₁ * w x + k₂ * W x) = f + k₂ • W := rfl
  rw [heq, nonDivergenceOp_add a b 0 hf hkW,
    nonDivergenceOp_add a b 0 contDiffAt_const hkw,
    nonDivergenceOp_const, Pi.zero_apply, zero_mul, zero_add,
    nonDivergenceOp_smul, nonDivergenceOp_smul]

/-- **Bouligand's quantitative single-strong-barrier comparison.** Given a strong elliptic barrier
`W` at `ξ ∈ frontier Ω` relative to `Ω ∩ ball ξ ρ` for `(a, b)`, if `-γ_c ≤ c ≤ 0`,
`|u - u ξ| ≤ M` on `closure (Ω ∩ ball ξ ρ)`, `|ℒ_{a,b,c} u| ≤ F` on `Ω ∩ ball ξ ρ`,
`|u - u ξ| ≤ ε` on `frontier Ω ∩ ball ξ δ` (`0 < δ ≤ ρ`), and `m ≤ W` outside `ball ξ δ`, then
`|u x - u ξ| ≤ ε + (M / m + F + γ_c * |u ξ|) * W x` on `closure (Ω ∩ ball ξ ρ)`. -/
theorem abs_sub_le_of_isStrongEllipticBarrier
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u W : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} {ρ γ_c M F δ m ε : ℝ}
    (hΩ : IsOpen Ω) (hξ : ξ ∈ frontier Ω)
    (ha : ∀ x ∈ Ω ∩ ball ξ ρ, ∀ η : EuclideanSpace ℝ (Fin n), 0 ≤ (a x).toQuadraticForm' η)
    (hγc : 0 ≤ γ_c) (hc : ∀ x ∈ Ω ∩ ball ξ ρ, -γ_c ≤ c x ∧ c x ≤ 0)
    (hu_cont : ContinuousOn u (closure (Ω ∩ ball ξ ρ)))
    (hu_c2 : ContDiffOn ℝ 2 u (Ω ∩ ball ξ ρ))
    (hM : 0 ≤ M) (huM : ∀ x ∈ closure (Ω ∩ ball ξ ρ), |u x - u ξ| ≤ M)
    (hF : 0 ≤ F) (huF : ∀ x ∈ Ω ∩ ball ξ ρ, |nonDivergenceOp a b c u x| ≤ F)
    (hW : IsStrongEllipticBarrier (Ω ∩ ball ξ ρ) a b ξ W)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hm : 0 < m) (hε : 0 ≤ ε)
    (huε : ∀ z ∈ frontier Ω ∩ ball ξ δ, |u z - u ξ| ≤ ε)
    (hWm : ∀ z ∈ closure (Ω ∩ ball ξ ρ) \ ball ξ δ, m ≤ W z) :
    ∀ x ∈ closure (Ω ∩ ball ξ ρ),
      |u x - u ξ| ≤ ε + (M / m + F + γ_c * |u ξ|) * W x := by
  set U := Ω ∩ ball ξ ρ
  have hU_open : IsOpen U := hΩ.inter isOpen_ball
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  set F₀ := F + γ_c * |u ξ|
  have hF₀ : 0 ≤ F₀ := add_nonneg hF (mul_nonneg hγc (abs_nonneg _))
  have hk_base : 0 ≤ M / m + F₀ := add_nonneg (div_nonneg hM hm.le) hF₀
  intro x hx
  suffices hτ_all : ∀ τ > 0, |u x - u ξ| ≤ ε + (M / m + F₀ + τ) * W x by
    have hWx_nn : 0 ≤ W x := hW.nonneg x hx
    rcases eq_or_lt_of_le hWx_nn with hWx0 | hWx_pos
    · have h1 := hτ_all 1 zero_lt_one
      rw [← hWx0, mul_zero] at h1 ⊢
      exact h1
    · refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h1 := hτ_all (η / W x) (div_pos hη hWx_pos)
      have h2 : (M / m + F₀ + η / W x) * W x = (M / m + F₀) * W x + η := by
        rw [add_mul, div_mul_cancel₀ _ hWx_pos.ne']
      dsimp only [F₀] at h1 h2
      linarith
  intro τ hτ
  set K := M / m + F₀ + τ
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos hk_base hτ
  set Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ε + K * W y
  have hΦ_cont : ContinuousOn Φ (closure U) :=
    continuousOn_const.add (hW.continuousOn.const_smul K)
  have hΦ_c2 : ContDiffOn ℝ 2 Φ U :=
    contDiffOn_const.add (hW.contDiffOn.const_smul K)
  have hΦ_nonneg : ∀ y ∈ closure U, 0 ≤ Φ y := fun y hy ↦
    add_nonneg hε (mul_nonneg hK_pos.le (hW.nonneg y hy))
  have hΦ_op : ∀ y ∈ U, nonDivergenceOp a b 0 Φ y ≤ -F₀ - τ := fun y hy ↦ by
    have hW_at : ContDiffAt ℝ 2 W y := hW.contDiffOn.contDiffAt (hU_open.mem_nhds hy)
    have hΦ_eq : Φ = fun z ↦ ε + 0 * W z + K * W z := by ext z; dsimp only [Φ]; ring
    rw [hΦ_eq, nonDivergenceOp_const_add_smul_add_smul a b ε 0 K hW_at hW_at, zero_mul, zero_add]
    have hW_op := hW.nonDivergenceOp_le_neg_one y hy
    have hmul : K * nonDivergenceOp a b 0 W y ≤ -K := by nlinarith
    have hMm : 0 ≤ M / m := div_nonneg hM hm.le
    dsimp only [K] at hmul
    linarith
  have hfr_abs : ∀ z ∈ frontier U, |u z - u ξ| ≤ Φ z := fun z hz ↦ by
    dsimp only [Φ]
    have hz_cl : z ∈ closure U := frontier_subset_closure hz
    have hz_not : z ∉ U := (hU_open.frontier_eq ▸ hz).2
    rcases eq_or_ne z ξ with rfl | hne
    · rw [hW.apply_self, mul_zero, add_zero]
      exact huε z ⟨hξ, mem_ball_self hδ⟩
    · by_cases hzδ : z ∈ ball ξ δ
      · have hz_frΩ : z ∈ frontier Ω := hΩ.frontier_eq ▸
          ⟨closure_mono inter_subset_left hz_cl, fun hzΩ ↦ hz_not ⟨hzΩ, ball_subset_ball hδρ hzδ⟩⟩
        have hWz_nn : 0 ≤ W z := (hW.pos z hz_cl hne).le
        exact (huε z ⟨hz_frΩ, hzδ⟩).trans (le_add_of_nonneg_right (mul_nonneg hK_pos.le hWz_nn))
      · have hM_le : M ≤ (M / m) * W z := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm]
          exact mul_le_mul_of_nonneg_left (hWm z ⟨hz_cl, hzδ⟩) hM
        have hWz_nn : 0 ≤ W z := hm.le.trans (hWm z ⟨hz_cl, hzδ⟩)
        have hKW : M ≤ K * W z := hM_le.trans
          (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hWz_nn)
        exact (huM z hz_cl).trans (hKW.trans (le_add_of_nonneg_left hε))
  have hc0 : ∀ y ∈ U, c y ≤ 0 := fun y hy ↦ (hc y hy).2
  have hv_plus := le_of_nonDivergenceOp_ge_neg_of_le_frontier hU_open hU_bdd ha hc0 hτ
    (hu_cont.sub continuousOn_const) (hu_c2.sub contDiffOn_const) hΦ_cont hΦ_c2 hΦ_nonneg
    (fun z hz ↦ (le_abs_self _).trans (hfr_abs z hz))
    (fun y hy ↦ (nonDivergenceOp_sub_const_ge_neg hU_open hc hu_c2 huF hy).1) hΦ_op x hx
  have hv_minus := le_of_nonDivergenceOp_ge_neg_of_le_frontier hU_open hU_bdd ha hc0 hτ
    (hu_cont.sub continuousOn_const).neg (hu_c2.sub contDiffOn_const).neg hΦ_cont hΦ_c2 hΦ_nonneg
    (fun z hz ↦ (neg_le_abs _).trans (hfr_abs z hz))
    (fun y hy ↦ (nonDivergenceOp_sub_const_ge_neg hU_open hc hu_c2 huF hy).2) hΦ_op x hx
  have hp : u x - u ξ ≤ ε + K * W x := hv_plus
  have hm' : -(u x - u ξ) ≤ ε + K * W x := hv_minus
  exact abs_le.mpr ⟨by linarith, hp⟩

/-- **Bouligand's two-barrier decoupling comparison.** Combining a fixed strong elliptic barrier `W`
on `Ω ∩ ball ξ ρ` (absorbing the interior forcing `F + γ_c |u ξ|`) with a local elliptic barrier
`w_δ` on `Ω ∩ ball ξ δ` (`0 < δ ≤ ρ`, `m_δ ≤ w_δ` on `closure (Ω ∩ ball ξ δ) ∩ sphere ξ δ`,
absorbing the global oscillation `M`) yields
`|u x - u ξ| ≤ ε + (M / m_δ) * w_δ x + (F + γ_c * |u ξ|) * W x` on `closure (Ω ∩ ball ξ δ)`. -/
theorem abs_sub_le_of_two_ellipticBarriers
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u W w_δ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} {ρ γ_c M F δ m_δ ε : ℝ}
    (hΩ : IsOpen Ω) (hξ : ξ ∈ frontier Ω)
    (ha : ∀ x ∈ Ω ∩ ball ξ ρ, ∀ η : EuclideanSpace ℝ (Fin n), 0 ≤ (a x).toQuadraticForm' η)
    (hγc : 0 ≤ γ_c) (hc : ∀ x ∈ Ω ∩ ball ξ ρ, -γ_c ≤ c x ∧ c x ≤ 0)
    (hu_cont : ContinuousOn u (closure (Ω ∩ ball ξ ρ)))
    (hu_c2 : ContDiffOn ℝ 2 u (Ω ∩ ball ξ ρ))
    (hM : 0 ≤ M) (huM : ∀ x ∈ closure (Ω ∩ ball ξ ρ), |u x - u ξ| ≤ M)
    (hF : 0 ≤ F) (huF : ∀ x ∈ Ω ∩ ball ξ ρ, |nonDivergenceOp a b c u x| ≤ F)
    (hW : IsStrongEllipticBarrier (Ω ∩ ball ξ ρ) a b ξ W)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hwδ : IsEllipticBarrier (Ω ∩ ball ξ δ) a b ξ w_δ)
    (hmδ : 0 < m_δ)
    (hwm : ∀ z ∈ closure (Ω ∩ ball ξ δ) ∩ sphere ξ δ, m_δ ≤ w_δ z)
    (hε : 0 ≤ ε)
    (huε : ∀ z ∈ frontier Ω ∩ closedBall ξ δ, |u z - u ξ| ≤ ε) :
    ∀ x ∈ closure (Ω ∩ ball ξ δ),
      |u x - u ξ| ≤ ε + (M / m_δ) * w_δ x + (F + γ_c * |u ξ|) * W x := by
  set U := Ω ∩ ball ξ δ
  have hsub : U ⊆ Ω ∩ ball ξ ρ := inter_subset_inter_right Ω (ball_subset_ball hδρ)
  have hcl_sub : closure U ⊆ closure (Ω ∩ ball ξ ρ) := closure_mono hsub
  have hU_open : IsOpen U := hΩ.inter isOpen_ball
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  have hW_δ : IsStrongEllipticBarrier U a b ξ W := hW.mono hsub
  set F₀ := F + γ_c * |u ξ|
  have hF₀ : 0 ≤ F₀ := add_nonneg hF (mul_nonneg hγc (abs_nonneg _))
  have hk_w : 0 ≤ M / m_δ := div_nonneg hM hmδ.le
  intro x hx
  suffices hτ_all : ∀ τ > 0, |u x - u ξ| ≤ ε + (M / m_δ) * w_δ x + (F₀ + τ) * W x by
    have hWx_nn : 0 ≤ W x := hW_δ.nonneg x hx
    rcases eq_or_lt_of_le hWx_nn with hWx0 | hWx_pos
    · have h1 := hτ_all 1 zero_lt_one
      rw [← hWx0, mul_zero] at h1 ⊢
      exact h1
    · refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h1 := hτ_all (η / W x) (div_pos hη hWx_pos)
      have h2 : (F₀ + η / W x) * W x = F₀ * W x + η := by
        rw [add_mul, div_mul_cancel₀ _ hWx_pos.ne']
      dsimp only [F₀] at h1 h2
      linarith
  intro τ hτ
  set K := F₀ + τ
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos hF₀ hτ
  set Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ε + (M / m_δ) * w_δ y + K * W y
  have hΦ_cont : ContinuousOn Φ (closure U) :=
    (continuousOn_const.add (hwδ.continuousOn.const_smul (M / m_δ))).add
      (hW_δ.continuousOn.const_smul K)
  have hΦ_c2 : ContDiffOn ℝ 2 Φ U :=
    (contDiffOn_const.add (hwδ.contDiffOn.const_smul (M / m_δ))).add
      (hW_δ.contDiffOn.const_smul K)
  have hΦ_nonneg : ∀ y ∈ closure U, 0 ≤ Φ y := fun y hy ↦
    add_nonneg (add_nonneg hε (mul_nonneg hk_w (hwδ.nonneg y hy)))
      (mul_nonneg hK_pos.le (hW_δ.nonneg y hy))
  have hΦ_op : ∀ y ∈ U, nonDivergenceOp a b 0 Φ y ≤ -F₀ - τ := fun y hy ↦ by
    have hw_at : ContDiffAt ℝ 2 w_δ y := hwδ.contDiffOn.contDiffAt (hU_open.mem_nhds hy)
    have hW_at : ContDiffAt ℝ 2 W y := hW_δ.contDiffOn.contDiffAt (hU_open.mem_nhds hy)
    rw [nonDivergenceOp_const_add_smul_add_smul a b ε (M / m_δ) K hw_at hW_at]
    have h1 : (M / m_δ) * nonDivergenceOp a b 0 w_δ y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk_w (hwδ.nonDivergenceOp_nonpos y hy)
    have h2 : K * nonDivergenceOp a b 0 W y ≤ -K := by
      have := hW_δ.nonDivergenceOp_le_neg_one y hy; nlinarith
    dsimp only [K] at h2
    linarith
  have hfr_abs : ∀ z ∈ frontier U, |u z - u ξ| ≤ Φ z := fun z hz ↦ by
    have hz_cl : z ∈ closure U := frontier_subset_closure hz
    have hz_not : z ∉ U := (hU_open.frontier_eq ▸ hz).2
    have hz_cb : z ∈ closedBall ξ δ :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hz_cl
    rcases eq_or_ne z ξ with rfl | hne
    · rw [show Φ z = ε + (M / m_δ) * w_δ z + K * W z from rfl, hwδ.apply_self, hW_δ.apply_self,
        mul_zero, mul_zero, add_zero, add_zero]
      exact huε z ⟨hξ, mem_closedBall_self hδ.le⟩
    · by_cases hzδ : z ∈ ball ξ δ
      · have hz_frΩ : z ∈ frontier Ω := hΩ.frontier_eq ▸
          ⟨closure_mono inter_subset_left hz_cl, fun hzΩ ↦ hz_not ⟨hzΩ, hzδ⟩⟩
        have hw_nn : 0 ≤ (M / m_δ) * w_δ z := mul_nonneg hk_w (hwδ.pos z hz_cl hne).le
        have hW_nn : 0 ≤ K * W z := mul_nonneg hK_pos.le (hW_δ.pos z hz_cl hne).le
        have hεz := huε z ⟨hz_frΩ, hz_cb⟩
        dsimp only [Φ]
        linarith
      · have hz_sph : z ∈ sphere ξ δ := mem_sphere.mpr
          (le_antisymm (mem_closedBall.mp hz_cb) (not_lt.mp (hzδ ∘ mem_ball.mpr)))
        have hM_le : M ≤ (M / m_δ) * w_δ z := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hmδ]
          exact mul_le_mul_of_nonneg_left (hwm z ⟨hz_cl, hz_sph⟩) hM
        have hW_nn : 0 ≤ K * W z := mul_nonneg hK_pos.le (hW_δ.nonneg z hz_cl)
        have huMz := huM z (hcl_sub hz_cl)
        dsimp only [Φ]
        linarith
  have hc0 : ∀ y ∈ U, c y ≤ 0 := fun y hy ↦ (hc y (hsub hy)).2
  have hc_sub : ∀ y ∈ U, -γ_c ≤ c y ∧ c y ≤ 0 := fun y hy ↦ hc y (hsub hy)
  have ha_sub : ∀ y ∈ U, ∀ η : EuclideanSpace ℝ (Fin n), 0 ≤ (a y).toQuadraticForm' η :=
    fun y hy ↦ ha y (hsub hy)
  have hu_cont_sub : ContinuousOn u (closure U) := hu_cont.mono hcl_sub
  have hu_c2_sub : ContDiffOn ℝ 2 u U := hu_c2.mono hsub
  have huF_sub : ∀ y ∈ U, |nonDivergenceOp a b c u y| ≤ F := fun y hy ↦ huF y (hsub hy)
  have hv_plus := le_of_nonDivergenceOp_ge_neg_of_le_frontier hU_open hU_bdd ha_sub hc0 hτ
    (hu_cont_sub.sub continuousOn_const) (hu_c2_sub.sub contDiffOn_const) hΦ_cont hΦ_c2 hΦ_nonneg
    (fun z hz ↦ (le_abs_self _).trans (hfr_abs z hz))
    (fun y hy ↦ (nonDivergenceOp_sub_const_ge_neg hU_open hc_sub hu_c2_sub huF_sub hy).1)
    hΦ_op x hx
  have hv_minus := le_of_nonDivergenceOp_ge_neg_of_le_frontier hU_open hU_bdd ha_sub hc0 hτ
    (hu_cont_sub.sub continuousOn_const).neg (hu_c2_sub.sub contDiffOn_const).neg
    hΦ_cont hΦ_c2 hΦ_nonneg
    (fun z hz ↦ (neg_le_abs _).trans (hfr_abs z hz))
    (fun y hy ↦ (nonDivergenceOp_sub_const_ge_neg hU_open hc_sub hu_c2_sub huF_sub hy).2)
    hΦ_op x hx
  have hp : u x - u ξ ≤ ε + (M / m_δ) * w_δ x + K * W x := hv_plus
  have hm' : -(u x - u ξ) ≤ ε + (M / m_δ) * w_δ x + K * W x := hv_minus
  exact abs_le.mpr ⟨by linarith, hp⟩

/-- **Two-scale barrier Hölder interpolation.** Given a fixed strong elliptic barrier `W` of
order `p` on `Ω ∩ ball ξ r₀` and a scale-invariant family of local elliptic barriers `w_δ` on
`Ω ∩ ball ξ δ` (`δ ∈ (0, r₀]`) bounded above by `C_w (‖x - ξ‖ / δ)^p` and below by `m₁ > 0` on
`sphere ξ δ`, any `C⁰(closure (Ω ∩ ball ξ r₀)) ∩ C²(Ω ∩ ball ξ r₀)` solution of
`|ℒ_{a,b,c} u| ≤ F` (`-γ_c ≤ c ≤ 0`) with `α`-Hölder boundary data at `ξ` satisfies an explicit
`α p / (α + p)`-Hölder bound on `closure (Ω ∩ ball ξ r₀)`. -/
theorem abs_sub_le_rpow_of_two_scale_barriers
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u W : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} {r₀ γ_c M F L α p C_W C_w m₁ u₀ : ℝ}
    (hΩ : IsOpen Ω) (hξ : ξ ∈ frontier Ω) (hr₀ : 0 < r₀)
    (ha : ∀ x ∈ Ω ∩ ball ξ r₀, ∀ η : EuclideanSpace ℝ (Fin n), 0 ≤ (a x).toQuadraticForm' η)
    (hγc : 0 ≤ γ_c) (hc : ∀ x ∈ Ω ∩ ball ξ r₀, -γ_c ≤ c x ∧ c x ≤ 0)
    (hu_cont : ContinuousOn u (closure (Ω ∩ ball ξ r₀)))
    (hu_c2 : ContDiffOn ℝ 2 u (Ω ∩ ball ξ r₀))
    (huξ : |u ξ| ≤ u₀) (hu₀ : 0 ≤ u₀)
    (hM : 0 ≤ M) (huM : ∀ x ∈ closure (Ω ∩ ball ξ r₀), |u x - u ξ| ≤ M)
    (hF : 0 ≤ F) (huF : ∀ x ∈ Ω ∩ ball ξ r₀, |nonDivergenceOp a b c u x| ≤ F)
    (hL : 0 ≤ L) (hα : 0 < α) (hp : 0 < p)
    (hu_hol : ∀ z ∈ frontier Ω ∩ closedBall ξ r₀, |u z - u ξ| ≤ L * ‖z - ξ‖ ^ α)
    (hCW : 0 ≤ C_W) (hW : IsStrongEllipticBarrier (Ω ∩ ball ξ r₀) a b ξ W)
    (hW_hi : ∀ x ∈ closure (Ω ∩ ball ξ r₀), W x ≤ C_W * ‖x - ξ‖ ^ p)
    (hm₁ : 0 < m₁)
    (hw_fam : ∀ δ ∈ Ioc 0 r₀, ∃ w_δ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsEllipticBarrier (Ω ∩ ball ξ δ) a b ξ w_δ ∧
        (∀ x ∈ closure (Ω ∩ ball ξ δ), w_δ x ≤ C_w * (‖x - ξ‖ / δ) ^ p) ∧
        ∀ z ∈ closure (Ω ∩ ball ξ δ) ∩ sphere ξ δ, m₁ ≤ w_δ z) :
    let μ := α * p / (α + p)
    let CStar := max (M * r₀ ^ (-μ))
      (L * r₀ ^ (α ^ 2 / (α + p)) + (C_w * M / m₁) * r₀ ^ (-μ) +
        (F + γ_c * u₀) * C_W * r₀ ^ (p ^ 2 / (α + p)))
    ∀ x ∈ closure (Ω ∩ ball ξ r₀), |u x - u ξ| ≤ CStar * ‖x - ξ‖ ^ μ := by
  intro μ CStar x hx
  have hμ_pos : 0 < μ := div_pos (mul_pos hα hp) (add_pos hα hp)
  set d := ‖x - ξ‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hx_cb : x ∈ closedBall ξ r₀ :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hx
  have hd_le_r₀ : d ≤ r₀ := by simpa [mem_closedBall, dist_eq_norm, d] using hx_cb
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · have hx_eq : x = ξ := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
    subst hx_eq
    have hd_z : d = 0 := by simp [d]
    rw [hd_z, Real.zero_rpow hμ_pos.ne', mul_zero, sub_self, abs_zero]
  · rcases eq_or_lt_of_le hd_le_r₀ with hdr₀ | hd_lt_r₀
    · calc |u x - u ξ| ≤ M := huM x hx
        _ = (M * r₀ ^ (-μ)) * r₀ ^ μ := by
            rw [mul_assoc, ← Real.rpow_add hr₀, neg_add_cancel, Real.rpow_zero, mul_one]
        _ = (M * r₀ ^ (-μ)) * d ^ μ := by rw [hdr₀]
        _ ≤ CStar * d ^ μ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le _)
    · obtain ⟨hδ_pos, hd_lt_δ, hδ_lt_r₀, hδα, hquot1, _, hdp_le⟩ :=
        rpow_balance_identities hr₀ hd_pos hd_lt_r₀ hα hp
      set δ := r₀ * (d / r₀) ^ (p / (α + p))
      obtain ⟨w_δ, hwδ_bar, hwδ_hi, hwδ_sph⟩ := hw_fam δ ⟨hδ_pos, hδ_lt_r₀.le⟩
      have hx_cl_δ : x ∈ closure (Ω ∩ ball ξ δ) :=
        closure_inter_ball_inter_ball_subset
          ⟨hx, by simpa [mem_ball, dist_eq_norm, d] using hd_lt_δ⟩
      have hu_δ : ∀ z ∈ frontier Ω ∩ closedBall ξ δ, |u z - u ξ| ≤ L * δ ^ α := fun z hz ↦ by
        have hzd : ‖z - ξ‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hz.2
        exact (hu_hol z ⟨hz.1, closedBall_subset_closedBall hδ_lt_r₀.le hz.2⟩).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hzd hα.le) hL)
      have htwo := abs_sub_le_of_two_ellipticBarriers hΩ hξ ha hγc hc hu_cont hu_c2
        hM huM hF huF hW hδ_pos hδ_lt_r₀.le hwδ_bar hm₁ hwδ_sph
        (mul_nonneg hL (Real.rpow_nonneg hδ_pos.le α)) hu_δ x hx_cl_δ
      have hw_bound : (M / m₁) * w_δ x ≤ (C_w * M / m₁) * r₀ ^ (-μ) * d ^ μ := by
        calc (M / m₁) * w_δ x
            ≤ (M / m₁) * (C_w * (d / δ) ^ p) :=
              mul_le_mul_of_nonneg_left (hwδ_hi x hx_cl_δ) (div_nonneg hM hm₁.le)
          _ = (C_w * M / m₁) * (d / δ) ^ p := by ring
          _ = (C_w * M / m₁) * r₀ ^ (-μ) * d ^ μ := by rw [hquot1]; ring
      have hW_bound : (F + γ_c * |u ξ|) * W x ≤
          (F + γ_c * u₀) * C_W * r₀ ^ (p ^ 2 / (α + p)) * d ^ μ := by
        have hc1 : F + γ_c * |u ξ| ≤ F + γ_c * u₀ := by
          linarith [mul_le_mul_of_nonneg_left huξ hγc]
        have hc_nn : 0 ≤ F + γ_c * u₀ := add_nonneg hF (mul_nonneg hγc hu₀)
        calc (F + γ_c * |u ξ|) * W x
            ≤ (F + γ_c * u₀) * (C_W * d ^ p) :=
              (mul_le_mul_of_nonneg_right hc1 (hW.nonneg x hx)).trans
                (mul_le_mul_of_nonneg_left (hW_hi x hx) hc_nn)
          _ ≤ (F + γ_c * u₀) * (C_W * (r₀ ^ (p ^ 2 / (α + p)) * d ^ μ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdp_le hCW) hc_nn
          _ = (F + γ_c * u₀) * C_W * r₀ ^ (p ^ 2 / (α + p)) * d ^ μ := by ring
      calc |u x - u ξ|
          ≤ L * δ ^ α + (M / m₁) * w_δ x + (F + γ_c * |u ξ|) * W x := htwo
        _ ≤ L * (r₀ ^ (α ^ 2 / (α + p)) * d ^ μ) + (C_w * M / m₁) * r₀ ^ (-μ) * d ^ μ +
              (F + γ_c * u₀) * C_W * r₀ ^ (p ^ 2 / (α + p)) * d ^ μ := by
            rw [← hδα]; linarith
        _ = (L * r₀ ^ (α ^ 2 / (α + p)) + (C_w * M / m₁) * r₀ ^ (-μ) +
              (F + γ_c * u₀) * C_W * r₀ ^ (p ^ 2 / (α + p))) * d ^ μ := by ring
        _ ≤ CStar * d ^ μ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _)

end BouligandComparison

end TauCeti.PDE

end
