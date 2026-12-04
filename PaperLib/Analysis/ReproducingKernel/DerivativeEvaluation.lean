module

public import PaperLib.Analysis.ReproducingKernel.DerivativeKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Existence, Point Evaluation, and Interior Reproducing for Derivative Kernels

This module proves the inductive existence, uniqueness, pointwise evaluation, and continuity on
$X \subseteq \overline{\mathring{X}}$ of the derivative kernel vectors
$\partial_2^{\mathbf{r}} K(\cdot, x) e_q \in H$ and $D K(\cdot, x) \in H$ for mixed
$\mathcal{C}^{s, s}$ matrix-valued kernels $K$, together with $\mathcal{C}^s(\mathring{X})$
regularity of RKHS functions, the interior derivative reproducing identity
$(D f)(x) = \langle f, D K(\cdot, x) \rangle_H$, and interior boundary limits.

## Main declarations

* **Derivative kernel evaluation & continuity (`RKHS`)**:
  `existsUnique_derivKerVec`, `coe_derivKerVec_apply`, `continuousOn_derivKerVec`,
  `VectorDiffOp.coe_kerElem_apply`, `VectorDiffOp.continuousOn_kerElem`.
* **Interior derivative reproducing (`RKHS`)**:
  `contDiffOn_interior_of_isMixedContDiffOn`, `VectorDiffOp.inner_kerElem_eq_interior`,
  `VectorDiffOp.tendsto_apply_nhdsWithin_interior`.
-/

public section

open Filter Set Topology
open scoped Matrix ContDiff InnerProductSpace

namespace RKHS

noncomputable section

/-! ### 1. Inductive Proof of Derivative Kernel Existence and Interior Reproducing -/

section ReproducingInduction

private lemma norm_single_euclideanSpace {d : ℕ} (p : Fin d) :
    ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by
  simp

private def IndHyp {d Q : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))] (k : ℕ) : Prop :=
  (∀ r : Fin d → ℕ, (∑ p : Fin d, r p) ≤ k → ∀ (q : Fin Q) (x : EuclideanSpace ℝ (Fin d)),
    x ∈ X → ∃ v : H, ∀ (x' : X) (p : Fin Q),
      (v x') p = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x) ∧
  (∀ r : Fin d → ℕ, (∑ p : Fin d, r p) ≤ k → ∀ q : Fin Q,
    ContinuousOn (derivKerVec X K H r q) X) ∧
  (∀ (f : H) (q : Fin Q),
    ContDiffOn ℝ k (fun z ↦ extendByZero X (fun y ↦ f y q) z) (interior X) ∧
    ∀ r : Fin d → ℕ, (∑ p : Fin d, r p) ≤ k → ∀ x ∈ interior X,
      multiPartialDerivWithin (interior X) r
        (fun z ↦ extendByZero X (fun y ↦ f y q) z) x = ⟪f, derivKerVec X K H r q x⟫_ℝ) ∧
  (∀ r : Fin d → ℕ, (∑ p : Fin d, r p) ≤ k → ∀ (q₁ q₂ : Fin Q)
    (x' x : EuclideanSpace ℝ (Fin d)), x' ∈ X → x ∈ X →
      ⟪derivKerVec X K H r q₁ x', derivKerVec X K H r q₂ x⟫_ℝ =
        mixedPartialDerivWithin X r r (fun a b ↦ K a b q₁ q₂) x' x)

private lemma indHyp_zero {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H) :
    IndHyp K X H 0 := by
  have hr0 : ∀ r : Fin d → ℕ, (∑ p : Fin d, r p) ≤ 0 → r = 0 := fun r hr ↦ by
    ext p
    have h0 : ∑ q : Fin d, r q = 0 := Nat.le_zero.mp hr
    exact Finset.sum_eq_zero_iff.mp h0 p (Finset.mem_univ p)
  have hcont0 : ∀ q : Fin Q, ContinuousOn (derivKerVec X K H 0 q) X := by
    intro q
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mixedPartialDerivWithin X 0 0 (fun a b ↦ K a b q q) z.1 z.2) (X ×ˢ X) :=
      hK.continuousOn_mixed 0 0 (by simp) (by simp) q q
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp hcont (x₀, x₀) (Set.mk_mem_prod hx₀ hx₀)
        (ε ^ 2 / 4) (by positivity)
    refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
    rw [derivKerVec_zero hRep q hx, derivKerVec_zero hRep q hx₀]
    have hsq : ‖RKHS.kerFun H ⟨x, hx⟩ (EuclideanSpace.single q 1) -
        RKHS.kerFun H ⟨x₀, hx₀⟩ (EuclideanSpace.single q 1)‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hRep.inner_kerFun_single ⟨x, hx⟩ ⟨x, hx⟩ q q,
        hRep.inner_kerFun_single ⟨x₀, hx₀⟩ ⟨x₀, hx₀⟩ q q,
        hRep.inner_kerFun_single ⟨x, hx⟩ ⟨x₀, hx₀⟩ q q]
      have h1 : |K x x q q - K x₀ x₀ q q| < ε ^ 2 / 4 := by
        have hd1 : dist (x, x) (x₀, x₀) < δ := by rw [Prod.dist_eq]; exact max_lt hdist hdist
        simpa [Real.dist_eq, mixedPartialDerivWithin_def] using
          hδ (x, x) (Set.mk_mem_prod hx hx) hd1
      have h2 : |K x x₀ q q - K x₀ x₀ q q| < ε ^ 2 / 4 := by
        have hd2 : dist (x, x₀) (x₀, x₀) < δ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt hdist hδ_pos
        simpa [Real.dist_eq, mixedPartialDerivWithin_def] using
          hδ (x, x₀) (Set.mk_mem_prod hx hx₀) hd2
      rw [abs_sub_lt_iff] at h1 h2
      dsimp only
      linarith [h1.1, h2.2]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (RKHS.kerFun H ⟨x, hx⟩ (EuclideanSpace.single q 1) -
      RKHS.kerFun H ⟨x₀, hx₀⟩ (EuclideanSpace.single q 1))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr q x hx
    have hr0_eq := hr0 r hr
    subst hr0_eq
    refine ⟨RKHS.kerFun H ⟨x, hx⟩ (EuclideanSpace.single q 1), fun x' p ↦ ?_⟩
    simpa [mixedPartialDerivWithin_def] using hRep.kerFun_apply_single x' ⟨x, hx⟩ p q
  · intro r hr q
    have hr0_eq := hr0 r hr
    subst hr0_eq
    exact hcont0 q
  · intro f q
    have heval : ∀ x ∈ X, extendByZero X (fun y ↦ f y q) x = ⟪f, derivKerVec X K H 0 q x⟫_ℝ := by
      intro x hx
      rw [extendByZero_of_mem _ _ hx, derivKerVec_zero hRep q hx, RKHS.inner_kerFun,
        ← EuclideanSpace.inner_basisFun_real (Fin Q) _ q, EuclideanSpace.basisFun_apply]
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      have hcont_inner : ContinuousOn (fun x ↦ ⟪f, derivKerVec X K H 0 q x⟫_ℝ) X :=
        (continuous_const.inner continuous_id).comp_continuousOn (hcont0 q)
      exact (hcont_inner.mono interior_subset).congr fun x hx ↦ heval x (interior_subset hx)
    · intro r hr x hx
      have hr0_eq := hr0 r hr
      subst hr0_eq
      simpa using heval x (interior_subset hx)
  · intro r hr q₁ q₂ x' x hx' hx
    have hr0_eq := hr0 r hr
    subst hr0_eq
    rw [derivKerVec_zero hRep q₁ hx', derivKerVec_zero hRep q₂ hx,
      hRep.inner_kerFun_single ⟨x', hx'⟩ ⟨x, hx⟩ q₁ q₂]
    simp [mixedPartialDerivWithin_def]

private lemma exists_dq_limit_step {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    {r : Fin d → ℕ} (p : Fin d) (hr' : ∑ k : Fin d, (r + Pi.single p 1 : Fin d → ℕ) k ≤ s)
    (hEval_r : ∀ (q : Fin Q) (x : EuclideanSpace ℝ (Fin d)), x ∈ X →
      ∀ (x' : X) (i : Fin Q),
        (derivKerVec X K H r q x x') i = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q) x'.1 x)
    (hInner : ∀ (q₁ q₂ : Fin Q) (x' x : EuclideanSpace ℝ (Fin d)), x' ∈ X → x ∈ X →
      ⟪derivKerVec X K H r q₁ x', derivKerVec X K H r q₂ x⟫_ℝ =
        mixedPartialDerivWithin X r r (fun a b ↦ K a b q₁ q₂) x' x)
    (q : Fin Q) :
    (∀ x ∈ X, ∃ v : H, ∀ (x' : X) (i : Fin Q),
      (v x') i = mixedPartialDerivWithin X 0 (r + Pi.single p 1) (fun a b ↦ K a b i q) x'.1 x) ∧
    ContinuousOn (derivKerVec X K H (r + Pi.single p 1) q) X ∧
    ∀ x ∈ interior X,
      Tendsto (fun h : ℝ ↦ dqVec X K H r q p x h) (𝓝[≠] 0)
        (𝓝 (derivKerVec X K H (r + Pi.single p 1) q x)) := by
  classical
  let r' : Fin d → ℕ := r + Pi.single p 1
  have hr : ∑ k : Fin d, r k ≤ s := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte] at hr'
    omega
  have hr_succ : ∑ k : Fin d, r k + 1 ≤ s := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte] at hr'
    exact hr'
  have hlim_int : ∀ x ∈ interior X, ∃ v : H,
      Tendsto (fun h : ℝ ↦ dqVec X K H r q p x h) (𝓝[≠] 0) (𝓝 v) := by
    intro x hx
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let seq : ℕ → ℝ := fun n ↦ ρ / (n + 2)
    have hseq_ne : ∀ n, seq n ≠ 0 := fun n ↦ by positivity
    have hseq_lt : ∀ n, |seq n| < ρ := fun n ↦ by
      rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
    have hcauchy : CauchySeq (fun n ↦ dqVec X K H r q p x (seq n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := dqVec_cauchy_near hK p hr' hInner q (interior_subset hx) hε
      obtain ⟨N, hN⟩ := exists_nat_gt (ρ / min ρ (δ / 2))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm_lt : |seq m| < min ρ (δ / 2) := by
        rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        have hpos : 0 < min ρ (δ / 2) := lt_min hρ_pos (by positivity)
        have hlt1 : ρ < N * min ρ (δ / 2) := (div_lt_iff₀ hpos).mp hN
        have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        nlinarith
      have hn_lt : |seq n| < min ρ (δ / 2) := by
        rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        have hpos : 0 < min ρ (δ / 2) := lt_min hρ_pos (by positivity)
        have hlt1 : ρ < N * min ρ (δ / 2) := (div_lt_iff₀ hpos).mp hN
        have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        nlinarith
      rw [dist_eq_norm]
      exact hδ hball hball (by simp [hδ_pos]) (by simp [hδ_pos])
        hm_lt (hseq_ne m) hn_lt (hseq_ne n)
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨v, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      dqVec_cauchy_near hK p hr' hInner q (interior_subset hx) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (ρ / min ρ (δ / 2))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (half_pos hε)
    let M := max N N₂
    have hvM := hN₂ M (le_max_right N N₂)
    have hM_lt : |seq M| < min ρ (δ / 2) := by
      rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      have hpos : 0 < min ρ (δ / 2) := lt_min hρ_pos (by positivity)
      have hlt1 : ρ < N * min ρ (δ / 2) := (div_lt_iff₀ hpos).mp hN
      have hNM : (N : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left N N₂)
      nlinarith
    refine ⟨min ρ (δ / 2), lt_min hρ_pos (by positivity), fun {h} hh_ne hh_dist ↦ ?_⟩
    have hh_abs : |h| < min ρ (δ / 2) := by simpa [Real.dist_eq] using hh_dist
    have h1 := hδ hball hball (by simp [hδ_pos]) (by simp [hδ_pos])
      hh_abs hh_ne hM_lt (hseq_ne M)
    rw [dist_eq_norm] at hvM ⊢
    calc ‖dqVec X K H r q p x h - v‖
        ≤ ‖dqVec X K H r q p x h - dqVec X K H r q p x (seq M)‖ +
          ‖dqVec X K H r q p x (seq M) - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 hvM
      _ = ε := add_halves ε
  choose L_int hL_int using hlim_int
  have hL_int_cauchy : ∀ {x₀ : EuclideanSpace ℝ (Fin d)}, x₀ ∈ X → ∀ {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ {x₁ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ interior X)
        {x₂ : EuclideanSpace ℝ (Fin d)} (hx₂ : x₂ ∈ interior X),
        dist x₁ x₀ < δ / 2 → dist x₂ x₀ < δ / 2 → ‖L_int x₁ hx₁ - L_int x₂ hx₂‖ ≤ ε := by
    intro x₀ hx₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := dqVec_cauchy_near hK p hr' hInner q hx₀ hε
    refine ⟨δ, hδ_pos, fun {x₁} hx₁ {x₂} hx₂ hd₁ hd₂ ↦ ?_⟩
    obtain ⟨ρ₁, hρ₁_pos, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior x₁ hx₁
    obtain ⟨ρ₂, hρ₂_pos, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior x₂ hx₂
    let η : ℝ := min (min ρ₁ (δ / 2)) (min ρ₂ (δ / 2))
    have hη_pos : 0 < η := lt_min (lt_min hρ₁_pos (by positivity)) (lt_min hρ₂_pos (by positivity))
    let seq : ℕ → ℝ := fun n ↦ η / (n + 2)
    have hseq_ne : ∀ n, seq n ≠ 0 := fun n ↦ by positivity
    have hseq_lt : ∀ n, |seq n| < η := fun n ↦ by
      rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
    have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall hseq_ne⟩
      have h0 : Tendsto (fun n : ℕ ↦ η * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (η * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      simpa [seq, div_eq_mul_inv] using h0
    have hlim₁ := (hL_int x₁ hx₁).comp hseq_tend
    have hlim₂ := (hL_int x₂ hx₂).comp hseq_tend
    have hnorm_lim : Tendsto (fun n ↦ ‖dqVec X K H r q p x₁ (seq n) - dqVec X K H r q p x₂ (seq n)‖)
        atTop (𝓝 ‖L_int x₁ hx₁ - L_int x₂ hx₂‖) :=
      (hlim₁.sub hlim₂).norm
    exact le_of_tendsto' hnorm_lim fun n ↦
      (hδ hb₁ hb₂ hd₁ hd₂ (lt_of_lt_of_le (hseq_lt n) (min_le_left _ _)) (hseq_ne n)
        (lt_of_lt_of_le (hseq_lt n) (min_le_right _ _)) (hseq_ne n)).le
  let L : EuclideanSpace ℝ (Fin d) → H := fun x ↦
    limUnder (𝓝[interior X] x) fun y ↦ if hy : y ∈ interior X then L_int y hy else 0
  have hL_tend : ∀ x ∈ X,
      Tendsto (fun y ↦ if hy : y ∈ interior X then L_int y hy else 0)
        (𝓝[interior X] x) (𝓝 (L x)) := by
    intro x hx
    have hne : (𝓝[interior X] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hX hx)
    have hcauchy : Cauchy ((𝓝[interior X] x).map
        fun y ↦ if hy : y ∈ interior X then L_int y hy else 0) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := hL_int_cauchy hx (half_pos hε)
      refine ⟨(fun y ↦ if hy : y ∈ interior X then L_int y hy else 0) ''
          (interior X ∩ Metric.ball x (δ / 2)), ?_, ?_⟩
      · exact Filter.image_mem_map
          (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (by positivity)))
      · rintro _ ⟨y₁, ⟨hy₁_int, hy₁_b⟩, rfl⟩ _ ⟨y₂, ⟨hy₂_int, hy₂_b⟩, rfl⟩
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hy₁_int),
          dite_eq_left_of_eq_true (eq_true hy₂_int), dist_eq_norm]
        exact lt_of_le_of_lt (hδ hy₁_int hy₂_int hy₁_b hy₂_b) (half_lt_self hε)
    exact tendsto_nhds_limUnder (cauchy_iff_exists_le_nhds.mp hcauchy)
  have hL_int_eq : ∀ x (hx : x ∈ interior X), L x = L_int x hx := by
    intro x hx
    have hnhds : 𝓝[interior X] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hx)
    have h1 := hL_tend x (interior_subset hx)
    rw [hnhds] at h1
    have h2 : Tendsto (fun y ↦ if hy : y ∈ interior X then L_int y hy else 0) (𝓝 x)
        (𝓝 (L_int x hx)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hL_int_cauchy (interior_subset hx) (half_pos hε)
      obtain ⟨ρ, hρ_pos, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      rw [Metric.eventually_nhds_iff]
      refine ⟨min ρ (δ / 2), lt_min hρ_pos (by positivity), fun {y} hy ↦ ?_⟩
      have hy_int : y ∈ interior X := hb (Metric.mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _)))
      rw [dite_eq_left_of_eq_true (eq_true hy_int), dist_eq_norm]
      exact lt_of_le_of_lt (hδ hy_int hx (lt_of_lt_of_le hy (min_le_right _ _)) (by simp [hδ_pos]))
        (half_lt_self hε)
    exact tendsto_nhds_unique h1 h2
  have hL_cont : ContinuousOn L X := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hL_int_cauchy hx₀ (ε := ε / 3) (by positivity)
    refine ⟨δ / 2, by positivity, fun x hx hd ↦ ?_⟩
    have hne_x : (𝓝[interior X] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hX hx)
    have hne_x₀ : (𝓝[interior X] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hX hx₀)
    have hev_x : ∀ᶠ y in 𝓝[interior X] x,
        dist (if hy : y ∈ interior X then L_int y hy else 0) (L x) < ε / 3 ∧
        y ∈ Metric.ball x₀ (δ / 2) :=
      (Metric.tendsto_nhds.mp (hL_tend x hx) (ε / 3) (by positivity)).and
        (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hd))
    have hev_x₀ : ∀ᶠ y in 𝓝[interior X] x₀,
        dist (if hy : y ∈ interior X then L_int y hy else 0) (L x₀) < ε / 3 ∧
        y ∈ Metric.ball x₀ (δ / 2) :=
      (Metric.tendsto_nhds.mp (hL_tend x₀ hx₀) (ε / 3) (by positivity)).and
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ (by positivity)))
    obtain ⟨y₁, hy₁_int, hy₁_d, hy₁_b⟩ := (eventually_mem_nhdsWithin.and hev_x).exists
    obtain ⟨y₂, hy₂_int, hy₂_d, hy₂_b⟩ := (eventually_mem_nhdsWithin.and hev_x₀).exists
    rw [dite_eq_left_of_eq_true (eq_true hy₁_int)] at hy₁_d
    rw [dite_eq_left_of_eq_true (eq_true hy₂_int)] at hy₂_d
    rw [dist_eq_norm] at hy₁_d hy₂_d ⊢
    have hmid := hδ hy₁_int hy₂_int hy₁_b hy₂_b
    calc ‖L x - L x₀‖
        ≤ ‖L x - L_int y₁ hy₁_int‖ + ‖L_int y₁ hy₁_int - L_int y₂ hy₂_int‖ +
          ‖L_int y₂ hy₂_int - L x₀‖ :=
          by linarith [norm_sub_le_norm_sub_add_norm_sub (L x) (L_int y₁ hy₁_int) (L x₀),
            norm_sub_le_norm_sub_add_norm_sub (L_int y₁ hy₁_int) (L_int y₂ hy₂_int) (L x₀)]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev (L x) _]
          linarith
      _ = ε := by ring
  have hL_eval : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ X → ∀ (x' : X) (i : Fin Q),
      (L x x') i = mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) x'.1 x := by
    have hL_eval_int : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ interior X →
        ∀ {x' : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ interior X) (i : Fin Q),
        (L x ⟨x', interior_subset hx'⟩) i =
          mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) x' x := by
      intro x hx x' hx' i
      rw [hL_int_eq x hx]
      have hcoord_cont : Continuous (fun v : H ↦ (v ⟨x', interior_subset hx'⟩) i) := by
        have hfn : (fun v : H ↦ (v ⟨x', interior_subset hx'⟩) i) =
            (coordProj Q i ∘L RKHS.eval H ⟨x', interior_subset hx'⟩) := by
          ext v
          simp [coordProj_apply, RKHS.eval_apply]
        rw [hfn]
        exact ContinuousLinearMap.continuous _
      have hlim1 : Tendsto (fun h : ℝ ↦ (dqVec X K H r q p x h ⟨x', interior_subset hx'⟩) i)
          (𝓝[≠] 0) (𝓝 ((L_int x hx ⟨x', interior_subset hx'⟩) i)) :=
        (hcoord_cont.tendsto _).comp (hL_int x hx)
      have hcd_snd : ContDiffOn ℝ 1
          (fun w ↦ mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q) x' w) X :=
        (hK.contDiffOn_snd 0 r (by simp) hr x' (interior_subset hx') i q).of_le
          (by norm_cast; omega)
      have hdiff_snd : DifferentiableAt ℝ
          (fun w ↦ mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q) x' w) x :=
        (hcd_snd.differentiableOn one_ne_zero).differentiableAt (mem_interior_iff_mem_nhds.mp hx)
      have hderiv_line := hasDerivAt_line_of_fderivWithin (t₀ := 0) (by simpa using hx)
        (by simpa using hdiff_snd) (v := EuclideanSpace.single p 1)
      rw [zero_smul, add_zero, ← partialDerivWithin_def,
        hK.comm_interior_snd 0 r p (by simp) hr_succ x' hx' x hx i q] at hderiv_line
      have hlim2 : Tendsto (fun h : ℝ ↦
          h⁻¹ * (mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q) x'
            (x + h • EuclideanSpace.single p 1) -
            mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q) x' x))
          (𝓝[≠] 0) (𝓝 (mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) x' x)) := by
        simpa [hasDerivAt_iff_tendsto_slope_zero, div_eq_inv_mul] using hderiv_line
      have hev_eq : (fun h : ℝ ↦ (dqVec X K H r q p x h ⟨x', interior_subset hx'⟩) i) =ᶠ[𝓝[≠] 0]
          (fun h : ℝ ↦ h⁻¹ * (mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q) x'
            (x + h • EuclideanSpace.single p 1) -
            mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q) x' x)) := by
        obtain ⟨ρ, hρ_pos, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ_pos)] with h hh
        have hxh : x + h • EuclideanSpace.single p 1 ∈ X := by
          apply interior_subset
          apply hb
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            norm_single_euclideanSpace, mul_one]
          simpa [Real.dist_eq] using hh
        have hdq_app : (dqVec X K H r q p x h ⟨x', interior_subset hx'⟩) i =
            h⁻¹ * ((derivKerVec X K H r q (x + h • EuclideanSpace.single p 1)
              ⟨x', interior_subset hx'⟩) i -
              (derivKerVec X K H r q x ⟨x', interior_subset hx'⟩) i) := by
          rw [dqVec_def]
          rw [← RKHS.eval_apply, map_smul, map_sub, RKHS.eval_apply, RKHS.eval_apply,
            WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [hdq_app, hEval_r q _ hxh ⟨x', interior_subset hx'⟩ i,
          hEval_r q x (interior_subset hx) ⟨x', interior_subset hx'⟩ i]
      exact tendsto_nhds_unique hlim1 (hlim2.congr' hev_eq.symm)
    have hL_eval_x_int : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ interior X →
        ∀ (x' : X) (i : Fin Q),
        (L x x') i = mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) x'.1 x := by
      intro x hx x' i
      let f_lhs : EuclideanSpace ℝ (Fin d) → ℝ :=
        extendByZero X (fun y : X ↦ (L x y) i)
      have hcont_lhs : ContinuousOn f_lhs X := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hrest : X.domRestrict f_lhs = fun y : X ↦ (L x y) i := by
          ext y
          exact extendByZero_of_mem X (fun y : X ↦ (L x y) i) y.2
        rw [hrest]
        exact (coordProj Q i).continuous.comp
          (continuous_coe_of_isMatrixKernelRepresentation hK hRep (L x))
      have hcont_rhs : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin d) ↦
            mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) z x) X :=
        (hK.contDiffOn_fst 0 r' (by simp) hr' x (interior_subset hx) i q).continuousOn
      have heq_int : EqOn f_lhs
          (fun z ↦ mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) z x) (interior X) := by
        intro z hz
        dsimp [f_lhs]
        rw [extendByZero_of_mem X (fun y : X ↦ (L x y) i) (interior_subset hz)]
        exact hL_eval_int hx hz i
      have hres := eqOn_of_eqOn_interior hX hcont_lhs hcont_rhs heq_int x'.2
      simpa [f_lhs, extendByZero_of_mem X (fun y : X ↦ (L x y) i) x'.2] using hres
    intro x hx x' i
    have hcont_lhs : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (L z x') i) X := by
      have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ (L z x') i) =
          (coordProj Q i ∘L RKHS.eval H x') ∘ L := by
        ext z
        simp [coordProj_apply, RKHS.eval_apply]
      rw [hfn]
      exact (ContinuousLinearMap.continuous _).comp_continuousOn hL_cont
    have hcont_rhs : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) x'.1 z) X :=
      (hK.contDiffOn_snd 0 r' (by simp) hr' x'.1 x'.2 i q).continuousOn
    have heq_int : EqOn (fun z ↦ (L z x') i)
        (fun z ↦ mixedPartialDerivWithin X 0 r' (fun a b ↦ K a b i q) x'.1 z) (interior X) :=
      fun z hz ↦ hL_eval_x_int hz x' i
    exact eqOn_of_eqOn_interior hX hcont_lhs hcont_rhs heq_int hx
  have hderiv_eq_L : ∀ x ∈ X, derivKerVec X K H r' q x = L x :=
    fun x hx ↦ derivKerVec_eq_of_spec (hL_eval hx)
  refine ⟨fun x hx ↦ ⟨L x, hL_eval hx⟩, hL_cont.congr hderiv_eq_L, fun x hx ↦ ?_⟩
  rw [hderiv_eq_L x (interior_subset hx), hL_int_eq x hx]
  exact hL_int x hx

private lemma indHyp_step {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    {k : ℕ} (hk : k + 1 ≤ s) (ih : IndHyp K X H k) :
    IndHyp K X H (k + 1) := by
  classical
  have hdecomp : ∀ r' : Fin d → ℕ, (∑ p : Fin d, r' p) = k + 1 →
      ∃ (r : Fin d → ℕ) (p₀ : Fin d), (∑ p : Fin d, r p) = k ∧ r' = r + Pi.single p₀ 1 := by
    intro r' hr'
    have hex : ∃ p : Fin d, 0 < r' p := by
      by_contra hall
      push Not at hall
      have h0 : ∑ p : Fin d, r' p = 0 := Finset.sum_eq_zero fun p _ ↦ Nat.le_zero.mp (hall p)
      omega
    obtain ⟨p₀, hp₀⟩ := hex
    refine ⟨fun p ↦ if p = p₀ then r' p - 1 else r' p, p₀, ?_, ?_⟩
    · have hsum : (∑ p : Fin d, if p = p₀ then r' p - 1 else r' p) + 1 = ∑ p : Fin d, r' p := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
        have herase : ∑ p ∈ Finset.univ.erase p₀, (if p = p₀ then r' p - 1 else r' p) =
            ∑ p ∈ Finset.univ.erase p₀, r' p :=
          Finset.sum_congr rfl fun p hp ↦
            ite_eq_right fun heq ↦ absurd heq (Finset.ne_of_mem_erase hp)
        rw [herase]
        change (if p₀ = p₀ then r' p₀ - 1 else r' p₀) + _ + 1 = r' p₀ + _
        simp only [↓reduceIte]
        omega
      dsimp only
      omega
    · ext p
      by_cases hp : p = p₀
      · subst hp; simp; omega
      · simp [hp]
  have hEval_ih : ∀ (r : Fin d → ℕ) (hr : ∑ p : Fin d, r p ≤ k) (q' : Fin Q)
      (x : EuclideanSpace ℝ (Fin d)), x ∈ X → ∀ (x' : X) (i : Fin Q),
      (derivKerVec X K H r q' x x') i =
        mixedPartialDerivWithin X 0 r (fun a b ↦ K a b i q') x'.1 x := by
    intro r hr q' x hx x' i
    have hex := ih.1 r hr q' x hx
    have hdef : derivKerVec X K H r q' x = Classical.choose hex := by
      rw [derivKerVec_def]; split_ifs; rfl
    rw [hdef]
    exact Classical.choose_spec hex x' i
  have hstep_all : ∀ (r : Fin d → ℕ) (p₀ : Fin d),
      (∑ p : Fin d, r p) ≤ k → (∑ p : Fin d, (r + Pi.single p₀ 1 : Fin d → ℕ) p) ≤ s →
      ∀ q : Fin Q,
      (∀ x ∈ X, ∃ v : H, ∀ (x' : X) (i : Fin Q),
        (v x') i = mixedPartialDerivWithin X 0 (r + Pi.single p₀ 1) (fun a b ↦ K a b i q) x'.1 x) ∧
      ContinuousOn (derivKerVec X K H (r + Pi.single p₀ 1) q) X ∧
      ∀ x ∈ interior X,
        Tendsto (fun h : ℝ ↦ dqVec X K H r q p₀ x h) (𝓝[≠] 0)
          (𝓝 (derivKerVec X K H (r + Pi.single p₀ 1) q x)) :=
    fun r p₀ hr hr' q ↦ exists_dq_limit_step hX hK hRep p₀ hr'
      (fun q' x hx x' i ↦ hEval_ih r hr q' x hx x' i)
      (ih.2.2.2 r hr) q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r' hr' q x hx
    rcases Nat.lt_or_eq_of_le hr' with hlt | heq
    · exact ih.1 r' (Nat.lt_succ_iff.mp hlt) q x hx
    · obtain ⟨r, p₀, hr, rfl⟩ := hdecomp r' heq
      exact (hstep_all r p₀ hr.le (by omega) q).1 x hx
  · intro r' hr' q
    rcases Nat.lt_or_eq_of_le hr' with hlt | heq
    · exact ih.2.1 r' (Nat.lt_succ_iff.mp hlt) q
    · obtain ⟨r, p₀, hr, rfl⟩ := hdecomp r' heq
      exact (hstep_all r p₀ hr.le (by omega) q).2.1
  · intro f q
    let g_f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ extendByZero X (fun y ↦ f y q) z
    have hdiff_step : ∀ (r : Fin d → ℕ) (p₀ : Fin d),
        (∑ p : Fin d, r p) ≤ k →
        ∀ x ∈ interior X,
          HasDerivAt (fun t : ℝ ↦ multiPartialDerivWithin (interior X) r g_f
              (x + t • EuclideanSpace.single p₀ 1))
            ⟪f, derivKerVec X K H (r + Pi.single p₀ 1) q x⟫_ℝ 0 := by
      intro r p₀ hr x hx
      obtain ⟨ρ, hρ_pos, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have htend_dq := (hstep_all r p₀ hr (by
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte]; omega) q).2.2 x hx
      have htend_inner : Tendsto (fun h : ℝ ↦ ⟪f, dqVec X K H r q p₀ x h⟫_ℝ)
          (𝓝[≠] 0) (𝓝 ⟪f, derivKerVec X K H (r + Pi.single p₀ 1) q x⟫_ℝ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp htend_dq
      refine htend_inner.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ_pos),
        self_mem_nhdsWithin] with h hh hh_ne
      have hxh : x + h • EuclideanSpace.single p₀ 1 ∈ interior X := by
        apply hb
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          norm_single_euclideanSpace, mul_one]
        simpa [Real.dist_eq] using hh
      rw [dqVec_def, inner_smul_right, inner_sub_right, smul_eq_mul,
        ← (ih.2.2.1 f q).2 r hr _ hxh, ← (ih.2.2.1 f q).2 r hr x hx]
      simp only [zero_add, zero_smul, add_zero, g_f]
    have hpart_all : ∀ l : List (Fin d), l.length ≤ k →
        ContDiffOn ℝ 1 (l.foldr (partialDerivWithin (interior X)) g_f) (interior X) := by
      intro l hl
      let r : Fin d → ℕ := multiIndexOfList l
      have hr : ∑ p : Fin d, r p ≤ k := by rw [sum_multiIndexOfList]; exact hl
      have hfd_at : ∀ z ∈ interior X,
          HasFDerivAt (l.foldr (partialDerivWithin (interior X)) g_f)
            (∑ p₀ : Fin d, (coordProj d p₀).smulRight
              ⟪f, derivKerVec X K H (r + Pi.single p₀ 1) q z⟫_ℝ) z := by
        intro z hz
        have hev : l.foldr (partialDerivWithin (interior X)) g_f =ᶠ[𝓝 z]
            multiPartialDerivWithin (interior X) r g_f :=
          eventuallyEq_of_mem (isOpen_interior.mem_nhds hz)
            (iter_partialDerivWithin_eq_multi_open isOpen_interior (ih.2.2.1 f q).1 l hl)
        have hhas := hasFDerivAt_of_continuousOn_partialDeriv isOpen_interior
          (fun p₀ w hw ↦ hdiff_step r p₀ hr w hw)
          (fun p₀ ↦ (continuous_const.inner continuous_id).comp_continuousOn
            (((hstep_all r p₀ hr (by
              simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
                Finset.mem_univ, ↓reduceIte]; omega) q).2.1).mono interior_subset)) hz
        exact hhas.congr_of_eventuallyEq hev
      rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_fderivWithin isOpen_interior.uniqueDiffOn]
      refine ⟨fun z hz ↦ (hfd_at z hz).differentiableAt.differentiableWithinAt,
        fun hω ↦ absurd hω (by decide), contDiffOn_zero.mpr ?_⟩
      have hfd : EqOn
          (fderivWithin ℝ (l.foldr (partialDerivWithin (interior X)) g_f) (interior X))
          (fun z ↦ ∑ p₀ : Fin d, (coordProj d p₀).smulRight
            ⟪f, derivKerVec X K H (r + Pi.single p₀ 1) q z⟫_ℝ) (interior X) := fun z hz ↦ by
        rw [fderivWithin_of_mem_nhds (isOpen_interior.mem_nhds hz), (hfd_at z hz).fderiv]
      refine ContinuousOn.congr ?_ hfd
      exact ContDiffOn.continuousOn (ContDiffOn.sum fun p₀ _ ↦
        ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℝ
          (coordProj d p₀)).contDiff.comp_contDiffOn
          (contDiffOn_zero.mpr ((continuous_const.inner continuous_id).comp_continuousOn
            (((hstep_all r p₀ hr (by
              simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
                Finset.mem_univ, ↓reduceIte]; omega) q).2.1).mono interior_subset)))))
    have hcd_succ : ContDiffOn ℝ (k + 1 : ℕ) g_f (interior X) :=
      contDiffOn_of_iter_partialDerivWithin_open isOpen_interior k hpart_all
    refine ⟨hcd_succ, ?_⟩
    intro r' hr' x hx
    rcases Nat.lt_or_eq_of_le hr' with hlt | heq
    · exact (ih.2.2.1 f q).2 r' (Nat.lt_succ_iff.mp hlt) x hx
    · obtain ⟨r, p₀, hr, rfl⟩ := hdecomp r' heq
      change multiPartialDerivWithin (interior X) (r + Pi.single p₀ 1) g_f x = _
      have hcomm := partialDerivWithin_multiPartialDerivWithin_comm_open isOpen_interior
        p₀ r (hcd_succ.of_le (by norm_cast; omega)) hx
      rw [← hcomm, partialDerivWithin_def]
      have hcd_r : ContDiffOn ℝ (1 + ∑ p : Fin d, r p : ℕ) g_f (interior X) :=
        hcd_succ.of_le (by norm_cast; omega)
      have hcd1 : ContDiffOn ℝ 1 (multiPartialDerivWithin (interior X) r g_f) (interior X) := by
        simpa using hcd_r.multiPartialDerivWithin r isOpen_interior.uniqueDiffOn
      have hdiff_r : DifferentiableAt ℝ (multiPartialDerivWithin (interior X) r g_f) x :=
        (hcd1.differentiableOn one_ne_zero).differentiableAt (isOpen_interior.mem_nhds hx)
      have hl := hasDerivAt_line_of_fderivWithin (X := interior X) (t₀ := 0)
        (by simpa [isOpen_interior.interior_eq] using hx) (by simpa using hdiff_r)
        (v := EuclideanSpace.single p₀ 1)
      rw [zero_smul, add_zero] at hl
      exact hl.unique (hdiff_step r p₀ hr.le x hx)
  · intro r' hr' q₁ q₂ x' x hx' hx
    rcases Nat.lt_or_eq_of_le hr' with hlt | heq
    · exact ih.2.2.2 r' (Nat.lt_succ_iff.mp hlt) q₁ q₂ x' x hx' hx
    · obtain ⟨r, p₀, hr, rfl⟩ := hdecomp r' heq
      let r₁ : Fin d → ℕ := r + Pi.single p₀ 1
      have hr₁_le : ∑ p : Fin d, r₁ p ≤ s := by
        simp only [r₁, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte]
        omega
      have hr_le_s : ∑ p : Fin d, r p ≤ s := by omega
      have hinner_int : ∀ {y' y : EuclideanSpace ℝ (Fin d)},
          y' ∈ interior X → y ∈ interior X →
          ⟪derivKerVec X K H r₁ q₁ y', derivKerVec X K H r₁ q₂ y⟫_ℝ =
            mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂) y' y := by
        intro y' y hy' hy
        obtain ⟨ρ₁, hρ₁_pos, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior y' hy'
        obtain ⟨ρ₂, hρ₂_pos, hb₂⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
        let η : ℝ := min ρ₁ ρ₂
        have hη_pos : 0 < η := lt_min hρ₁_pos hρ₂_pos
        let seq : ℕ → ℝ := fun n ↦ η / (n + 2)
        have hseq_ne : ∀ n, seq n ≠ 0 := fun n ↦ by positivity
        have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall hseq_ne⟩
          have h0 : Tendsto (fun n : ℕ ↦ η * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (η * 0)) :=
            tendsto_const_nhds.mul
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
          simpa [seq, div_eq_mul_inv] using h0
        have hlim_lhs : Tendsto (fun n ↦
            ⟪dqVec X K H r q₁ p₀ y' (seq n), dqVec X K H r q₂ p₀ y (seq n)⟫_ℝ)
            atTop (𝓝 ⟪derivKerVec X K H r₁ q₁ y', derivKerVec X K H r₁ q₂ y⟫_ℝ) :=
          (((hstep_all r p₀ hr.le hr₁_le q₁).2.2 y' hy').inner
            ((hstep_all r p₀ hr.le hr₁_le q₂).2.2 y hy)).comp hseq_tend
        have hseq_lt : ∀ n, |seq n| < η := fun n ↦ by
          rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
          nlinarith
        have hex_tu : ∀ n : ℕ, ∃ t₁ u₂ : ℝ, |t₁| ≤ |seq n| ∧ |u₂| ≤ |seq n| ∧
            ⟪dqVec X K H r q₁ p₀ y' (seq n), dqVec X K H r q₂ p₀ y (seq n)⟫_ℝ =
              mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1)
                (y + u₂ • EuclideanSpace.single p₀ 1) := by
          intro n
          have hmem₁ : y' + seq n • EuclideanSpace.single p₀ 1 ∈ interior X := by
            apply hb₁
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              norm_single_euclideanSpace, mul_one]
            exact lt_of_lt_of_le (hseq_lt n) (min_le_left _ _)
          have hmem₂ : y + seq n • EuclideanSpace.single p₀ 1 ∈ interior X := by
            apply hb₂
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              norm_single_euclideanSpace, mul_one]
            exact lt_of_lt_of_le (hseq_lt n) (min_le_right _ _)
          rw [dqVec_def, dqVec_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            inner_sub_left, inner_sub_right, inner_sub_right,
            ih.2.2.2 r hr.le q₁ q₂ _ _ (interior_subset hmem₁) (interior_subset hmem₂),
            ih.2.2.2 r hr.le q₁ q₂ _ _ (interior_subset hy') (interior_subset hmem₂),
            ih.2.2.2 r hr.le q₁ q₂ _ _ (interior_subset hmem₁) (interior_subset hy),
            ih.2.2.2 r hr.le q₁ q₂ _ _ (interior_subset hy') (interior_subset hy)]
          let F₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
            mixedPartialDerivWithin X r r (fun a b ↦ K a b q₁ q₂) z
              (y + seq n • EuclideanSpace.single p₀ 1)
          let F₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
            mixedPartialDerivWithin X r r (fun a b ↦ K a b q₁ q₂) z y
          have hcdF₁ : ContDiffOn ℝ 1 F₁ X :=
            (hK.contDiffOn_fst r r hr_le_s hr_le_s _ (interior_subset hmem₂) q₁ q₂).of_le
              (by norm_cast; omega)
          have hcdF₂ : ContDiffOn ℝ 1 F₂ X :=
            (hK.contDiffOn_fst r r hr_le_s hr_le_s y (interior_subset hy) q₁ q₂).of_le
              (by norm_cast; omega)
          have hderiv1 : ∀ t₀ : ℝ, |t₀| ≤ |seq n| → HasDerivAt (fun t : ℝ ↦
              F₁ (y' + t • EuclideanSpace.single p₀ 1) -
              F₂ (y' + t • EuclideanSpace.single p₀ 1))
              (mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₀ • EuclideanSpace.single p₀ 1)
                (y + seq n • EuclideanSpace.single p₀ 1) -
              mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₀ • EuclideanSpace.single p₀ 1) y) t₀ := by
            intro t₀ ht₀
            have hzt : y' + t₀ • EuclideanSpace.single p₀ 1 ∈ interior X := by
              apply hb₁
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                norm_single_euclideanSpace, mul_one]
              exact lt_of_le_of_lt ht₀ (lt_of_lt_of_le (hseq_lt n) (min_le_left _ _))
            have hd1 : DifferentiableAt ℝ F₁ (y' + t₀ • EuclideanSpace.single p₀ 1) :=
              (hcdF₁.differentiableOn one_ne_zero).differentiableAt
                (mem_interior_iff_mem_nhds.mp hzt)
            have hd2 : DifferentiableAt ℝ F₂ (y' + t₀ • EuclideanSpace.single p₀ 1) :=
              (hcdF₂.differentiableOn one_ne_zero).differentiableAt
                (mem_interior_iff_mem_nhds.mp hzt)
            have hl := hasDerivAt_line_of_fderivWithin hzt (hd1.sub hd2)
              (v := EuclideanSpace.single p₀ 1)
            change HasDerivAt (fun t : ℝ ↦ F₁ (y' + t • EuclideanSpace.single p₀ 1) -
                F₂ (y' + t • EuclideanSpace.single p₀ 1))
              (fderivWithin ℝ (F₁ - F₂) X (y' + t₀ • EuclideanSpace.single p₀ 1)
                (EuclideanSpace.single p₀ 1)) t₀ at hl
            rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hzt),
              fderiv_sub hd1 hd2, sub_apply,
              ← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hzt),
              ← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hzt),
              ← partialDerivWithin_def, ← partialDerivWithin_def,
              hK.comm_interior_fst r r p₀ (by omega) hr_le_s _ hzt _ hmem₂ q₁ q₂,
              hK.comm_interior_fst r r p₀ (by omega) hr_le_s _ hzt y hy q₁ q₂] at hl
            exact hl
          obtain ⟨t₁, ht₁, hmvt1⟩ := scalar_mvt_step hderiv1
          have hzt₁ : y' + t₁ • EuclideanSpace.single p₀ 1 ∈ interior X := by
            apply hb₁
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              norm_single_euclideanSpace, mul_one]
            exact lt_of_le_of_lt ht₁ (lt_of_lt_of_le (hseq_lt n) (min_le_left _ _))
          have hcd2 : ContDiffOn ℝ 1 (fun w ↦
              mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1) w) X :=
            (hK.contDiffOn_snd r₁ r hr₁_le hr_le_s _ (interior_subset hzt₁) q₁ q₂).of_le
              (by norm_cast; omega)
          have hderiv2 : ∀ u₀ : ℝ, |u₀| ≤ |seq n| → HasDerivAt (fun u : ℝ ↦
              mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1)
                (y + u • EuclideanSpace.single p₀ 1))
              (mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1)
                (y + u₀ • EuclideanSpace.single p₀ 1)) u₀ := by
            intro u₀ hu₀
            have hwu : y + u₀ • EuclideanSpace.single p₀ 1 ∈ interior X := by
              apply hb₂
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                norm_single_euclideanSpace, mul_one]
              exact lt_of_le_of_lt hu₀ (lt_of_lt_of_le (hseq_lt n) (min_le_right _ _))
            have hd_diff := (hcd2.differentiableOn one_ne_zero).differentiableAt
              (mem_interior_iff_mem_nhds.mp hwu)
            have hl := hasDerivAt_line_of_fderivWithin hwu hd_diff (v := EuclideanSpace.single p₀ 1)
            rw [← partialDerivWithin_def,
              hK.comm_interior_snd r₁ r p₀ hr₁_le (by omega) _ hzt₁ _ hwu q₁ q₂] at hl
            exact hl
          obtain ⟨u₂, hu₂, hmvt2⟩ := scalar_mvt_step hderiv2
          refine ⟨t₁, u₂, ht₁, hu₂, ?_⟩
          have hm1 : F₁ (y' + seq n • EuclideanSpace.single p₀ 1) -
              F₂ (y' + seq n • EuclideanSpace.single p₀ 1) - (F₁ y' - F₂ y') =
              seq n * (mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1)
                (y + seq n • EuclideanSpace.single p₀ 1) -
              mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1) y) := by
            simpa [F₁, F₂] using hmvt1
          have hm2 : mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1)
                (y + seq n • EuclideanSpace.single p₀ 1) -
              mixedPartialDerivWithin X r₁ r (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1) y =
              seq n * mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂)
                (y' + t₁ • EuclideanSpace.single p₀ 1)
                (y + u₂ • EuclideanSpace.single p₀ 1) := by
            simpa using hmvt2
          change (seq n)⁻¹ * ((seq n)⁻¹ * (F₁ (y' + seq n • EuclideanSpace.single p₀ 1) -
              F₂ (y' + seq n • EuclideanSpace.single p₀ 1) - (F₁ y' - F₂ y'))) = _
          rw [hm1, hm2]
          field_simp [hseq_ne n]
        choose t₁ u₂ ht₁ hu₂ heq_n using hex_tu
        have hM_cont : ContinuousOn (Function.uncurry
            (mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂))) (X ×ˢ X) :=
          hK.continuousOn_mixed r₁ r₁ hr₁_le hr₁_le q₁ q₂
        have htend_pt : Tendsto (fun n ↦
            (y' + t₁ n • EuclideanSpace.single p₀ 1,
             y + u₂ n • EuclideanSpace.single p₀ 1))
            atTop (𝓝 (y', y)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (η / ε)
          refine ⟨N, fun n hn ↦ ?_⟩
          have hseq_eps : |seq n| < ε := by
            rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
            have hlt1 : η < N * ε := (div_lt_iff₀ hε).mp hN
            have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
            nlinarith
          rw [Prod.dist_eq, max_lt_iff]
          constructor
          · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              norm_single_euclideanSpace, mul_one]
            exact lt_of_le_of_lt (ht₁ n) hseq_eps
          · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              norm_single_euclideanSpace, mul_one]
            exact lt_of_le_of_lt (hu₂ n) hseq_eps
        have hmem_prod : ∀ n, (y' + t₁ n • EuclideanSpace.single p₀ 1,
            y + u₂ n • EuclideanSpace.single p₀ 1) ∈ X ×ˢ X := fun n ↦
          Set.mk_mem_prod
            (interior_subset (hb₁ (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                norm_single_euclideanSpace, mul_one]
              exact lt_of_le_of_lt (ht₁ n) (lt_of_lt_of_le (hseq_lt n) (min_le_left _ _)))))
            (interior_subset (hb₂ (by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                norm_single_euclideanSpace, mul_one]
              exact lt_of_le_of_lt (hu₂ n) (lt_of_lt_of_le (hseq_lt n) (min_le_right _ _)))))
        have hlim_rhs : Tendsto (fun n ↦
            mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂)
              (y' + t₁ n • EuclideanSpace.single p₀ 1)
              (y + u₂ n • EuclideanSpace.single p₀ 1))
            atTop (𝓝 (mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂) y' y)) := by
          have hcomp := (hM_cont (y', y)
            (Set.mk_mem_prod (interior_subset hy') (interior_subset hy))).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_pt
              (Filter.Eventually.of_forall hmem_prod))
          dsimp only [Function.comp_def, Function.uncurry_apply_pair] at hcomp
          exact hcomp
        exact tendsto_nhds_unique (hlim_lhs.congr heq_n) hlim_rhs
      have hinner_x'_int : ∀ {y' : EuclideanSpace ℝ (Fin d)}, y' ∈ interior X →
          ∀ {y : EuclideanSpace ℝ (Fin d)}, y ∈ X →
          ⟪derivKerVec X K H r₁ q₁ y', derivKerVec X K H r₁ q₂ y⟫_ℝ =
            mixedPartialDerivWithin X r₁ r₁ (fun a b ↦ K a b q₁ q₂) y' y := by
        intro y' hy' y hy
        exact eqOn_of_eqOn_interior hX
          ((continuous_const.inner continuous_id).comp_continuousOn
            (hstep_all r p₀ hr.le hr₁_le q₂).2.1)
          (hK.contDiffOn_snd r₁ r₁ hr₁_le hr₁_le y' (interior_subset hy') q₁ q₂).continuousOn
          (fun z hz ↦ hinner_int hy' hz) hy
      exact eqOn_of_eqOn_interior hX
        ((continuous_id.inner continuous_const).comp_continuousOn
          (hstep_all r p₀ hr.le hr₁_le q₁).2.1)
        (hK.contDiffOn_fst r₁ r₁ hr₁_le hr₁_le x hx q₁ q₂).continuousOn
        (fun z hz ↦ hinner_x'_int hz hx) hx'

private lemma indHyp_of_le {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H) {k : ℕ} (hk : k ≤ s) :
    IndHyp K X H k := by
  induction k with
  | zero => exact indHyp_zero hK hRep
  | succ k ih => exact indHyp_step hX hK hRep hk (ih (Nat.le_of_succ_le hk))

/-! ### 2. Public Derivative Kernel and Interior Reproducing API -/

/-- Existence and uniqueness of the derivative kernel element `derivKerVec X K H r q x`
for every multi-index `r` of order `≤ s` and every `x ∈ X`. -/
theorem existsUnique_derivKerVec {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    {r : Fin d → ℕ} (hr : ∑ p : Fin d, r p ≤ s) (q : Fin Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ∃! v : H, ∀ (x' : X) (p : Fin Q),
      (v x') p = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x := by
  obtain ⟨v, hv⟩ := (indHyp_of_le hX hK hRep le_rfl).1 r hr q x hx
  exact ⟨v, hv, fun w hw ↦ rkhs_eq_of_coord_eq fun x' p ↦ (hw x' p).trans (hv x' p).symm⟩

/-- Pointwise coordinate evaluation of `derivKerVec X K H r q x` at `x' : X`. -/
theorem coe_derivKerVec_apply {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    {r : Fin d → ℕ} (hr : ∑ p : Fin d, r p ≤ s) (q : Fin Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (x' : X) (p : Fin Q) :
    (derivKerVec X K H r q x x') p =
      mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x := by
  classical
  have hex := (indHyp_of_le hX hK hRep le_rfl).1 r hr q x hx
  have hdef : derivKerVec X K H r q x = Classical.choose hex := by
    rw [derivKerVec_def]; split_ifs; rfl
  rw [hdef]
  exact Classical.choose_spec hex x' p

/-- Continuity of `x ↦ derivKerVec X K H r q x` on `X`. -/
theorem continuousOn_derivKerVec {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    {r : Fin d → ℕ} (hr : ∑ p : Fin d, r p ≤ s) (q : Fin Q) :
    ContinuousOn (derivKerVec X K H r q) X :=
  (indHyp_of_le hX hK hRep le_rfl).2.1 r hr q

/-- Pointwise evaluation `(D.kerElem X K H x) x' = D.applyKernelLeft X K x'.1 x`. -/
theorem VectorDiffOp.coe_kerElem_apply {d Q s : ℕ} (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (x' : X) :
    D.kerElem X K H x x' = D.applyKernelLeft X K x'.1 x := by
  ext p
  rw [← RKHS.eval_apply, VectorDiffOp.kerElem_def, map_sum, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, map_smul, Finsupp.sum, map_sum, RKHS.eval_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    VectorDiffOp.applyKernelLeft_apply, ScalarDiffOp.apply_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coe_derivKerVec_apply hX hK hRep r.2 q hx x' p, mixedPartialDerivWithin_def,
    multiPartialDerivWithin_zero]

private lemma continuousOn_finset_sum_helper {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F] {ι : Type*}
    (s : Finset ι) {f : ι → E → F} {X : Set E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) X) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : ContinuousOn (fun x ↦ f a x + ∑ i ∈ s, f i x) X :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]

/-- Continuity of `x ↦ D.kerElem X K H x` on `X`. -/
theorem VectorDiffOp.continuousOn_kerElem {d Q s : ℕ} (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H) :
    ContinuousOn (D.kerElem X K H) X := by
  refine continuousOn_finset_sum_helper Finset.univ fun q _ ↦ ?_
  refine ContinuousOn.const_smul ?_ (D.beta q)
  refine continuousOn_finset_sum_helper (D.ops q).coeff.support fun r _ ↦ ?_
  exact (continuousOn_derivKerVec hX hK hRep r.2 q).const_smul ((D.ops q).coeff r)

/-- Every `f : H` is `C^s` on `interior X` when extended by zero outside `X`. -/
theorem contDiffOn_interior_of_isMixedContDiffOn {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H) (f : H) :
    ContDiffOn ℝ s (fun z ↦ extendByZero X (fun y ↦ f y) z) (interior X) := by
  have hcomp : ∀ q : Fin Q,
      ContDiffOn ℝ s (fun z ↦ (extendByZero X (fun y ↦ f y) z) q) (interior X) := by
    intro q
    have heq : EqOn (fun z ↦ (extendByZero X (fun y ↦ f y) z) q)
        (fun z ↦ extendByZero X (fun y : X ↦ (f y) q) z) (interior X) := by
      intro z hz
      dsimp only
      rw [extendByZero_of_mem X (fun y : X ↦ f y) (interior_subset hz),
        extendByZero_of_mem X (fun y : X ↦ (f y) q) (interior_subset hz)]
    exact ((indHyp_of_le hX hK hRep le_rfl).2.2.1 f q).1.congr heq
  have heq_sum : EqOn (fun z ↦ extendByZero X (fun y ↦ f y) z)
      (fun z ↦ ∑ q : Fin Q, ((extendByZero X (fun y ↦ f y) z) q) •
        EuclideanSpace.single q (1 : ℝ)) (interior X) :=
    fun z _ ↦ eq_sum_single_euclideanSpace (extendByZero X (fun y ↦ f y) z)
  exact (ContDiffOn.sum fun q _ ↦ (hcomp q).smul contDiffOn_const).congr heq_sum

/-- Derivative reproducing identity `(D f)(x) = ⟪f, D K(·, x)⟫_ℝ` at every interior point
`x ∈ interior X`. -/
theorem VectorDiffOp.inner_kerElem_eq_interior {d Q s : ℕ} (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    (f : H) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior X) :
    D.apply X (fun z ↦ extendByZero X (fun y ↦ f y) z) x =
      ⟪f, D.kerElem X K H x⟫_ℝ := by
  simp only [VectorDiffOp.apply_def, VectorDiffOp.kerElem_def, ScalarDiffOp.apply_def,
    Finsupp.sum, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r (_ : r ∈ (D.ops q).coeff.support) ↦ ?_
  have hcongr : EqOn (fun z ↦ (extendByZero X (fun y ↦ f y) z) q)
      (fun z ↦ extendByZero X (fun y : X ↦ (f y) q) z) X := by
    intro z hz
    dsimp only
    rw [extendByZero_of_mem X (fun y : X ↦ f y) hz,
      extendByZero_of_mem X (fun y : X ↦ (f y) q) hz]
  rw [multiPartialDerivWithin_congr X hcongr r.1 (interior_subset hx),
    ← multiPartialDerivWithin_interior_eq_of_mem_interior r.1 _ hx,
    ((indHyp_of_le hX hK hRep le_rfl).2.2.1 f q).2 r.1 r.2 x hx]

/-- Interior limit of `(D f)(z)` as `z → x` within `interior X` equals `⟪f, D K(·, x)⟫_ℝ` for
every `x ∈ X`. -/
theorem VectorDiffOp.tendsto_apply_nhdsWithin_interior {d Q s : ℕ} (D : VectorDiffOp d Q s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X ⊆ closure (interior X))
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    (f : H) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    Tendsto (fun z ↦ D.apply X (fun w ↦ extendByZero X (fun y ↦ f y) w) z)
      (𝓝[interior X] x) (𝓝 ⟪f, D.kerElem X K H x⟫_ℝ) := by
  have hcont : ContinuousWithinAt (fun z ↦ ⟪f, D.kerElem X K H z⟫_ℝ) (interior X) x :=
    (((continuous_const.inner continuous_id).comp_continuousOn
      (D.continuousOn_kerElem hX hK hRep)).continuousWithinAt hx).mono interior_subset
  refine hcont.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (D.inner_kerElem_eq_interior hX hK hRep f hz).symm

end ReproducingInduction

end

end RKHS
