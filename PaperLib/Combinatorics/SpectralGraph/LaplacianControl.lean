/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianZero
public import PaperLib.Optimization.Control.FrequencyOutputGain
public import PaperLib.Optimization.Control.TransferFunction

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Polynomial

/-!
# Graph-Laplacian Consensus Zero-Sum Decay, Kirchhoff Cofactor, and Time-Domain Output Gain

This module specializes the continuous-time SISO Duhamel / Plancherel $H_\infty$ output-to-output
gain theory (`PaperLib.Optimization.Control.FrequencyOutputGain`) to consensus dynamics
$\dot{x} = -L_G x + e_{v_a} u$ on finite simple graphs `G : SimpleGraph V`.

Even though $-L_G$ has a zero eigenvalue along the consensus line $\mathbb{R}\mathbf{1}$ (so $-L_G$
is only marginally stable on $\mathbb{R}^V$), we prove that:
1. All nonzero eigenvalues of $-L_G$ lie in the open left half-plane, and for $\omega \neq 0$ the
   real part of the imaginary-axis resolvent $(i\omega I + L_G)^{-1} e_{v_a}$ has zero coordinate
   sum;
2. On a connected graph, $L_G + J$ ($J = \mathbf{1}\mathbf{1}^\top$) is positive definite,
   $-(L_G + J)$ is Hurwitz stable, and $e^{-t L_G} w = e^{-t (L_G + J)} w$ decays uniformly
   exponentially on the zero-sum subspace $\{w \in \mathbb{R}^V \mid \sum_i w_i = 0\}$;
3. Every adjugate numerator polynomial $P_{m a}(s) = e_{v_m}^\top \mathrm{adj}(s I + L_G) e_{v_a}$
   satisfies the Kirchhoff constant-term identity $P_{m a}(0) = \det(L_G + J) / |V|^2 > 0$, so
   closed-RHP roots of $P_{m a}$ coincide exactly with closed-RHP finite invariant zeros of
   $(-L_G, e_{v_a}, e_{v_m}^\top)$;
4. Consequently, the time-domain $\mathcal{L}_2[0, \infty)$ output-to-output gain
   `Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a 1) (Pi.single v_τ 1)
   (Pi.single v_m 1)` over $\mathcal{L}_{2e}[0, \infty)$ equals $1$ when $v_\tau = v_m$, equals
   $\infty$ whenever $\mathrm{dist}_G(v_a, v_\tau) < \mathrm{dist}_G(v_a, v_m)$ or an open-RHP zero
   separates $v_m$ from $v_\tau$, and under absence of closed-RHP finite invariant zeros is finite
   if and only if $\mathrm{dist}_G(v_a, v_m) \le \mathrm{dist}_G(v_a, v_\tau)$, in which case it
   equals $\sup_{\omega \in \mathbb{R}} |P_{\tau a}(i\omega) / P_{m a}(i\omega)|^2$.

## Main declarations

- **Spectrum, zero-sum Hurwitz decay, and Kirchhoff cofactor (`namespace SimpleGraph`)**:
  `SimpleGraph.eval_sisoDenomPoly_neg_lapMatrix_ne_zero`,
  `SimpleGraph.sum_re_imagAxis_resolvent_neg_lapMatrix_eq_zero`,
  `SimpleGraph.Connected.posDef_lapMatrix_add_ones`,
  `SimpleGraph.Connected.isHurwitzStable_neg_lapMatrix_add_ones`,
  `SimpleGraph.exp_neg_lapMatrix_mulVec_eq_of_sum_eq_zero`,
  `SimpleGraph.Connected.exists_exp_neg_lapMatrix_decay_of_sum_eq_zero`,
  `SimpleGraph.Connected.eval_zero_sisoNumerPoly_neg_lapMatrix`,
  `SimpleGraph.Connected.eval_zero_sisoNumerPoly_neg_lapMatrix_pos`,
  `SimpleGraph.Connected.isFiniteInvariantZero_neg_lapMatrix_iff_eval_sisoNumerPoly_eq_zero`.
- **Shortest-path relative degree and time-domain output-to-output gain (`namespace SimpleGraph`)**:
  `SimpleGraph.Reachable.hasRelativeDegree_neg_lapMatrix`,
  `SimpleGraph.Connected.sisoOutputToOutputGain_neg_lapMatrix_self`,
  `SimpleGraph.Connected.sisoOutputToOutputGain_neg_lapMatrix_eq_top_of_dist_lt`,
  `SimpleGraph.Connected.dist_le_of_sisoOutputToOutputGain_neg_lapMatrix_lt_top`,
  `SimpleGraph.Connected.sisoOutputToOutputGain_neg_lapMatrix_eq_top_of_openRHP_zero`,
  `SimpleGraph.Connected.sisoOutputToOutputGain_neg_lapMatrix_lt_top_iff_dist_le`,
  `SimpleGraph.Connected.sisoOutputToOutputGain_neg_lapMatrix_eq_iSup_numerRatioSq`.
- **Non-vacuity and sharpness witnesses (under standard Lean axioms)**:
  `SimpleGraph.sisoOutputToOutputGain_pathGraph_three_self_witness`,
  `SimpleGraph.sisoOutputToOutputGain_pathGraph_three_dist_witnesses`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial
open scoped ENNReal Matrix Topology Matrix.Norms.Operator

namespace SimpleGraph

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma comp_ofReal_single (v : V) :
    (Complex.ofReal ∘ Pi.single v (1 : ℝ)) = Pi.single v (1 : ℂ) := by
  ext i
  by_cases h : i = v <;> simp [h]

private lemma map_ofReal_neg_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-G.lapMatrix ℝ).map Complex.ofReal = -(G.lapMatrix ℂ) := by
  have h : (-G.lapMatrix ℝ).map Complex.ofRealHom = -(G.lapMatrix ℂ) := by
    rw [Matrix.map_neg _ (map_neg Complex.ofRealHom), G.map_lapMatrix Complex.ofRealHom]
  exact h

@[simp]
theorem sisoNumerPoly_neg_lapMatrix_map_complex (G : SimpleGraph V) [DecidableRel G.Adj]
    (v_a v_m : V) :
    (Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).map Complex.ofRealHom =
      Matrix.sisoNumerPoly (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
        (Pi.single v_m (1 : ℂ)) := by
  rw [← Matrix.sisoNumerPoly_map Complex.ofRealHom]
  have hA : (-G.lapMatrix ℝ).map Complex.ofRealHom = -(G.lapMatrix ℂ) := by
    rw [Matrix.map_neg _ (map_neg Complex.ofRealHom), G.map_lapMatrix Complex.ofRealHom]
  have hb : (Complex.ofRealHom ∘ Pi.single v_a (1 : ℝ)) = Pi.single v_a (1 : ℂ) :=
    comp_ofReal_single v_a
  have hc : (Complex.ofRealHom ∘ Pi.single v_m (1 : ℝ)) = Pi.single v_m (1 : ℂ) :=
    comp_ofReal_single v_m
  rw [hA, hb, hc]

@[simp]
theorem sisoDenomPoly_neg_lapMatrix_map_complex (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Matrix.sisoDenomPoly (-G.lapMatrix ℝ)).map Complex.ofRealHom =
      Matrix.sisoDenomPoly (-(G.lapMatrix ℂ)) := by
  rw [← Matrix.sisoDenomPoly_map Complex.ofRealHom, Matrix.map_neg _ (map_neg Complex.ofRealHom),
    G.map_lapMatrix Complex.ofRealHom]

omit [DecidableEq V] in
/-- Hermitian quadratic pairing of a real symmetric matrix $S$ on $v = a + i b \in \mathbb{C}^V$. -/
private lemma star_dotProduct_map_ofReal_mulVec {S : Matrix V V ℝ} (hS : S.IsSymm) (v : V → ℂ) :
    dotProduct (star v) ((S.map Complex.ofReal) *ᵥ v) =
      ((dotProduct (fun i ↦ (v i).re) (S *ᵥ fun i ↦ (v i).re) +
        dotProduct (fun i ↦ (v i).im) (S *ᵥ fun i ↦ (v i).im)) : ℝ) := by
  set a : V → ℝ := fun i ↦ (v i).re
  set b : V → ℝ := fun i ↦ (v i).im
  have hv : ∀ i : V, v i = (a i : ℂ) + Complex.I * (b i : ℂ) := fun i ↦ by
    simpa [a, b, mul_comm] using (Complex.re_add_im (v i)).symm
  have hstar : ∀ i : V, star (v i) = (a i : ℂ) - Complex.I * (b i : ℂ) := fun i ↦ by
    change starRingEnd ℂ (v i) = _
    rw [hv i]
    simp [sub_eq_add_neg]
  have hcross : dotProduct a (S *ᵥ b) = dotProduct b (S *ᵥ a) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS.apply j i]
    ring
  have expand_real : ∀ x y : V → ℝ,
      ((dotProduct x (S *ᵥ y) : ℝ) : ℂ) =
        ∑ i : V, ∑ j : V, (x i : ℂ) * (S i j : ℂ) * (y j : ℂ) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have lhs_eq : dotProduct (star v) ((S.map Complex.ofReal) *ᵥ v) =
      ∑ i : V, ∑ j : V, ((a i : ℂ) - Complex.I * (b i : ℂ)) * (S i j : ℂ) *
        ((a j : ℂ) + Complex.I * (b j : ℂ)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hstar i, hv j]
    ring
  rw [lhs_eq, Complex.ofReal_add]
  have cross_zero :
      ((dotProduct a (S *ᵥ b) : ℝ) : ℂ) - ((dotProduct b (S *ᵥ a) : ℝ) : ℂ) = 0 := by
    rw [hcross, sub_self]
  rw [expand_real a a, expand_real b b]
  rw [expand_real a b, expand_real b a, ← Finset.sum_sub_distrib] at cross_zero
  have cross_zero' : (∑ i : V, ∑ j : V,
      ((a i : ℂ) * (S i j : ℂ) * (b j : ℂ) - (b i : ℂ) * (S i j : ℂ) * (a j : ℂ))) = 0 := by
    rw [← cross_zero]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_sub_distrib _ _
  have alg : (∑ i : V, ∑ j : V, ((a i : ℂ) - Complex.I * (b i : ℂ)) * (S i j : ℂ) *
        ((a j : ℂ) + Complex.I * (b j : ℂ))) =
      (∑ i : V, ∑ j : V, (a i : ℂ) * (S i j : ℂ) * (a j : ℂ)) +
        (∑ i : V, ∑ j : V, (b i : ℂ) * (S i j : ℂ) * (b j : ℂ)) +
        Complex.I * (∑ i : V, ∑ j : V,
          ((a i : ℂ) * (S i j : ℂ) * (b j : ℂ) - (b i : ℂ) * (S i j : ℂ) * (a j : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination -((b i : ℂ) * (S i j : ℂ) * (b j : ℂ)) * hI2
  rw [alg, cross_zero', mul_zero, add_zero]

omit [DecidableEq V] in
private lemma star_dotProduct_self_eq_sum_normSq (v : V → ℂ) :
    dotProduct (star v) v = ((∑ i : V, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change starRingEnd ℂ (v i) * v i = _
  rw [mul_comm, Complex.mul_conj]

omit [DecidableEq V] in
private lemma sum_normSq_pos_of_ne_zero {v : V → ℂ} (hv : v ≠ 0) :
    0 < ∑ i : V, Complex.normSq (v i) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩

end Helpers

/-! ### Section 1: Nonzero Spectrum, Zero-Sum Hurwitz Decay, and Kirchhoff Cofactor -/

section CofactorAndDecay

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Nonzero closed-RHP spectrum exclusion for `-G.lapMatrix`**: for *any* finite simple graph
`G`, `-G.lapMatrix` has no nonzero eigenvalues in
$\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$. -/
theorem eval_sisoDenomPoly_neg_lapMatrix_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : ℂ} (hz_re : 0 ≤ z.re) (hz_ne : z ≠ 0) :
    ((Matrix.sisoDenomPoly (-G.lapMatrix ℝ)).map Complex.ofRealHom).eval z ≠ 0 := by
  rw [sisoDenomPoly_neg_lapMatrix_map_complex, Matrix.sisoDenomPoly_eval]
  intro hdet
  set M : Matrix V V ℂ := z • (1 : Matrix V V ℂ) - -(G.lapMatrix ℂ)
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hLv : (G.lapMatrix ℝ).map Complex.ofReal *ᵥ v = (-z) • v := by
    have heq : z • v + G.lapMatrix ℂ *ᵥ v = 0 := by
      simpa [M, sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec] using hMv
    have hmap : (G.lapMatrix ℝ).map Complex.ofReal = G.lapMatrix ℂ :=
      G.map_lapMatrix Complex.ofRealHom
    rw [hmap]
    exact eq_neg_of_add_eq_zero_right heq |>.trans (neg_smul z v).symm
  have hpair := congrArg (dotProduct (star v)) hLv
  rw [star_dotProduct_map_ofReal_mulVec (G.isSymm_lapMatrix ℝ), dotProduct_smul,
    star_dotProduct_self_eq_sum_normSq, smul_eq_mul] at hpair
  have hnorm_pos : 0 < ∑ i : V, Complex.normSq (v i) := sum_normSq_pos_of_ne_zero hv_ne
  have hpsd := G.posSemidef_lapMatrix ℝ
  have hquad_nn : 0 ≤ dotProduct (fun i ↦ (v i).re) (G.lapMatrix ℝ *ᵥ fun i ↦ (v i).re) +
      dotProduct (fun i ↦ (v i).im) (G.lapMatrix ℝ *ᵥ fun i ↦ (v i).im) :=
    add_nonneg (by simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (v i).re))
      (by simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ (v i).im))
  have hre := congrArg Complex.re hpair
  have him := congrArg Complex.im hpair
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, mul_zero, sub_zero] at hre him
  have hz_re_zero : z.re = 0 := by nlinarith
  have hz_im_zero : z.im = 0 := by nlinarith
  exact hz_ne (Complex.ext hz_re_zero hz_im_zero)

/-- **Zero real-coordinate sum of the imaginary-axis Laplacian resolvent**: for every $\omega \neq
0$ and vertex $v_a \in V$, $\sum_{i \in V} \mathrm{Re}(((i\omega I + L_G)^{-1} e_{v_a})_i) = 0$. -/
theorem sum_re_imagAxis_resolvent_neg_lapMatrix_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (v_a : V) {ω : ℝ} (hω : ω ≠ 0) :
    (∑ i : V, ((((Complex.I * ω) • (1 : Matrix V V ℂ) -
      (-G.lapMatrix ℝ).map Complex.ofReal)⁻¹ *ᵥ
        (Complex.ofReal ∘ Pi.single v_a (1 : ℝ))) i).re) = 0 := by
  set M : Matrix V V ℂ := (Complex.I * ω) • (1 : Matrix V V ℂ) -
    (-G.lapMatrix ℝ).map Complex.ofReal
  set b : V → ℂ := Complex.ofReal ∘ Pi.single v_a (1 : ℝ)
  set v : V → ℂ := M⁻¹ *ᵥ b
  have hω_c : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hdet_ne : M.det ≠ 0 := by
    have hev := G.eval_sisoDenomPoly_neg_lapMatrix_ne_zero (z := Complex.I * ω)
      (by simp [Complex.mul_re]) hω_c
    rwa [← Matrix.sisoDenomPoly_map Complex.ofRealHom, Matrix.sisoDenomPoly_eval] at hev
  have hMv : M *ᵥ v = b := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  have hsum_L : dotProduct (1 : V → ℂ) (G.lapMatrix ℂ *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℂ).eq,
      G.lapMatrix_mulVec_one_eq_zero ℂ, zero_dotProduct]
  have hdot := congrArg (dotProduct (1 : V → ℂ)) hMv
  have hM_expand : M *ᵥ v = (Complex.I * ω) • v + G.lapMatrix ℂ *ᵥ v := by
    simp only [M, map_ofReal_neg_lapMatrix, sub_neg_eq_add, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hM_expand, dotProduct_add, dotProduct_smul, hsum_L, add_zero, smul_eq_mul] at hdot
  have hb_sum : dotProduct (1 : V → ℂ) b = 1 := by
    rw [show b = Pi.single v_a (1 : ℂ) from comp_ofReal_single v_a]
    simp [dotProduct]
  rw [hb_sum, one_dotProduct] at hdot
  have him := congrArg Complex.im hdot
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_add, Complex.re_sum, Complex.one_im] at him
  exact (mul_eq_zero.mp him).resolve_left hω

/-- **Positive definiteness of `G.lapMatrix ℝ + J`** on a connected finite simple graph `G`, where
`J = Matrix.of fun _ _ ↦ 1` is the all-ones matrix. -/
theorem Connected.posDef_lapMatrix_add_ones {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (G.lapMatrix ℝ + Matrix.of fun _ _ : V ↦ (1 : ℝ)).PosDef := by
  set J : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hJ_symm : J.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have hBJ_herm : (G.lapMatrix ℝ + J).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact (G.isSymm_lapMatrix ℝ).add hJ_symm
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hBJ_herm, fun x hx ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have hJ_quad : dotProduct x (J *ᵥ x) = (∑ i : V, x i) ^ 2 := by
    simp only [J, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
  rw [hJ_quad]
  have hL_nn : 0 ≤ dotProduct x (G.lapMatrix ℝ *ᵥ x) := by
    simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  have hsq_nn : 0 ≤ (∑ i : V, x i) ^ 2 := sq_nonneg _
  by_contra hnot_pos
  have hsum_zero : dotProduct x (G.lapMatrix ℝ *ᵥ x) + (∑ i : V, x i) ^ 2 = 0 := by linarith
  have hLx_zero : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x = 0 := by
    rw [Matrix.toLinearMap₂'_apply']
    linarith
  have hconst := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x).mp hLx_zero
  have hsum_x : ∑ i : V, x i = 0 := sq_eq_zero_iff.mp (by linarith)
  have : Nonempty V := hG.nonempty
  let i₀ : V := Classical.arbitrary V
  have hx_eq : ∀ i : V, x i = x i₀ := fun i ↦ hconst i i₀ (hG.preconnected i i₀)
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hxi₀ : x i₀ = 0 := by
    have h1 : (∑ i : V, x i) = (Fintype.card V : ℝ) * x i₀ := by
      simp [hx_eq]
    rw [hsum_x] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hcard_pos.ne'
  exact hx (funext fun i ↦ (hx_eq i).trans hxi₀)

/-- **Hurwitz stability of `-(G.lapMatrix ℝ + J)`** on a connected finite simple graph `G`. -/
theorem Connected.isHurwitzStable_neg_lapMatrix_add_ones {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    Matrix.IsHurwitzStable (-(G.lapMatrix ℝ + Matrix.of fun _ _ : V ↦ (1 : ℝ))) := by
  set B : Matrix V V ℝ := G.lapMatrix ℝ + Matrix.of fun _ _ : V ↦ (1 : ℝ)
  have hB_pd : B.PosDef := hG.posDef_lapMatrix_add_ones
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB_pd.isHermitian
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  have hBv : (B.map Complex.ofReal) *ᵥ v = (-z) • v := by
    have hneg : ((-B).map ⇑(algebraMap ℝ ℂ)) = -(B.map Complex.ofReal) := by
      ext i j; simp
    rw [hneg, Matrix.neg_mulVec] at heig
    exact neg_eq_iff_eq_neg.mp heig |>.trans (neg_smul z v).symm
  have hpair := congrArg (dotProduct (star v)) hBv
  rw [star_dotProduct_map_ofReal_mulVec hB_symm, dotProduct_smul,
    star_dotProduct_self_eq_sum_normSq, smul_eq_mul] at hpair
  set a : V → ℝ := fun i ↦ (v i).re
  set b : V → ℝ := fun i ↦ (v i).im
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hv (funext fun i ↦ Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i))
  have ha_nn : 0 ≤ dotProduct a (B *ᵥ a) := by
    simpa using hB_pd.posSemidef.dotProduct_mulVec_nonneg a
  have hb_nn : 0 ≤ dotProduct b (B *ᵥ b) := by
    simpa using hB_pd.posSemidef.dotProduct_mulVec_nonneg b
  have hquad_pos : 0 < dotProduct a (B *ᵥ a) + dotProduct b (B *ᵥ b) := by
    rcases hab_ne with ha | hb
    · have ha_pos : 0 < dotProduct a (B *ᵥ a) := by
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hB_pd).2 ha
      linarith
    · have hb_pos : 0 < dotProduct b (B *ᵥ b) := by
        simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hB_pd).2 hb
      linarith
  have hnorm_pos : 0 < ∑ i : V, Complex.normSq (v i) := sum_normSq_pos_of_ne_zero hv
  have hre := congrArg Complex.re hpair
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  nlinarith

/-- **Zero-sum semigroup coincidence**: for any finite simple graph `G`, zero-sum state
`w : V → ℝ` (`∑ i, w i = 0`), and `t ≥ 0`,
`exp (t • (-G.lapMatrix ℝ)) *ᵥ w = exp (t • (-(G.lapMatrix ℝ + J))) *ᵥ w`. -/
theorem exp_neg_lapMatrix_mulVec_eq_of_sum_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} (hw : ∑ i : V, w i = 0) {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp (t • (-G.lapMatrix ℝ)) *ᵥ w =
      NormedSpace.exp (t • (-(G.lapMatrix ℝ + Matrix.of fun _ _ : V ↦ (1 : ℝ)))) *ᵥ w := by
  set L : Matrix V V ℝ := G.lapMatrix ℝ
  set J : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
  let y : ℝ → V → ℝ := fun s ↦ NormedSpace.exp (s • (-L)) *ᵥ w
  have hy_deriv : ∀ s : ℝ, HasDerivAt y ((-L) *ᵥ y s) s := fun s ↦ by
    simpa [y, Matrix.mulVec_mulVec] using Matrix.hasDerivAt_exp_smul_mulVec (-L) w s
  have hsum_zero : ∀ s : ℝ, dotProduct (1 : V → ℝ) (y s) = 0 := by
    have hd_sum : ∀ s : ℝ, HasDerivAt (fun τ ↦ dotProduct (1 : V → ℝ) (y τ)) 0 s := fun s ↦ by
      let φsum : (V → ℝ) →L[ℝ] ℝ :=
        ({ toFun := fun v ↦ dotProduct (1 : V → ℝ) v
           map_add' := fun u v ↦ dotProduct_add _ u v
           map_smul' := fun c v ↦ by simp [dotProduct_smul] } :
          (V → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
      have hd_raw : HasDerivAt (fun τ ↦ dotProduct (1 : V → ℝ) (y τ))
          (dotProduct (1 : V → ℝ) ((-L) *ᵥ y s)) s :=
        φsum.hasFDerivAt.comp_hasDerivAt s (hy_deriv s)
      have hz : dotProduct (1 : V → ℝ) ((-L) *ᵥ y s) = 0 := by
        rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq, G.lapMatrix_mulVec_one_eq_zero ℝ,
          zero_dotProduct, neg_zero]
      exact hd_raw.congr_deriv hz
    intro s
    have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hd_sum τ).differentiableAt)
      (fun τ ↦ (hd_sum τ).deriv) s 0
    have hy0 : dotProduct (1 : V → ℝ) (y 0) = 0 := by
      simp [y, one_dotProduct, hw]
    exact hconst.trans hy0
  have hJy_zero : ∀ s : ℝ, J *ᵥ y s = 0 := fun s ↦ by
    ext i
    change dotProduct (1 : V → ℝ) (y s) = 0
    exact hsum_zero s
  have hy_deriv_BJ : ∀ s : ℝ, HasDerivAt y ((-(L + J)) *ᵥ y s) s := fun s ↦ by
    refine (hy_deriv s).congr_deriv ?_
    have hnegJ : (-J) *ᵥ y s = 0 := by rw [Matrix.neg_mulVec, hJy_zero s, neg_zero]
    rw [neg_add, Matrix.add_mulVec, hnegJ, add_zero]
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy_deriv s).continuousAt
  have heq := Matrix.eq_exp_smul_mulVec_of_hasDerivAt_zero (a := 0) (b := t) ht
    hy_cont.continuousOn (fun s _ ↦ hy_deriv_BJ s) t ⟨ht, le_rfl⟩
  simpa [y] using heq

/-- **Uniform zero-sum exponential decay for `-G.lapMatrix ℝ`** on a connected finite simple graph:
there exist $K, \alpha > 0$ depending only on $G$ such that
$\|e^{-t L_G} w\| \le (K \|w\|) e^{-\alpha t}$ for all zero-sum $w$ and $t \ge 0$. -/
theorem Connected.exists_exp_neg_lapMatrix_decay_of_sum_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ (w : V → ℝ), (∑ i : V, w i = 0) → ∀ (t : ℝ), 0 ≤ t →
      ‖NormedSpace.exp (t • (-G.lapMatrix ℝ)) *ᵥ w‖ ≤ (K * ‖w‖) * Real.exp (-α * t) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := hG.isHurwitzStable_neg_lapMatrix_add_ones.exists_exp_mulVec_decay
  refine ⟨K, α, hK, hα, fun w hw t ht ↦ ?_⟩
  rw [G.exp_neg_lapMatrix_mulVec_eq_of_sum_eq_zero hw ht]
  exact hdec w t ht

/-- Determinant of `t • 1 + J` ($J = \mathbf{1}\mathbf{1}^\top$) for $t \neq 0$:
`det (t • 1 + J) = t ^ (Fintype.card V - 1) * (t + Fintype.card V)`. -/
private lemma det_smul_one_add_ones {t : ℝ} (ht : t ≠ 0) [Nonempty V] :
    (t • (1 : Matrix V V ℝ) + Matrix.of fun _ _ : V ↦ (1 : ℝ)).det =
      t ^ (Fintype.card V - 1) * (t + Fintype.card V) := by
  set J : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
  have hJ_rep : t⁻¹ • J =
      Matrix.replicateCol Unit (fun _ : V ↦ t⁻¹) * Matrix.replicateRow Unit (1 : V → ℝ) := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hfactor : t • (1 : Matrix V V ℝ) + J =
      t • ((1 : Matrix V V ℝ) +
        Matrix.replicateCol Unit (fun _ : V ↦ t⁻¹) * Matrix.replicateRow Unit (1 : V → ℝ)) := by
    rw [smul_add, ← hJ_rep, smul_inv_smul₀ ht]
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : t ^ Fintype.card V = t ^ (Fintype.card V - 1) * t := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega]
    exact pow_succ t (Fintype.card V - 1)
  rw [hfactor, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, hpow]
  have hdot : dotProduct (1 : V → ℝ) (fun _ : V ↦ t⁻¹) = (Fintype.card V : ℝ) * t⁻¹ := by
    simp [dotProduct]
  rw [hdot, mul_assoc]
  congr 1
  rw [mul_add, mul_one, mul_comm t, mul_assoc, inv_mul_cancel₀ ht, mul_one]

/-- **Kirchhoff constant-term cofactor identity**: on a connected finite simple graph `G`, for every
pair of vertices `v_a, v_m : V`,
`P_{m a}(0) = det (G.lapMatrix ℝ + J) / (Fintype.card V) ^ 2`. -/
theorem Connected.eval_zero_sisoNumerPoly_neg_lapMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v_a v_m : V) :
    (Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).eval 0 =
      (G.lapMatrix ℝ + Matrix.of fun _ _ : V ↦ (1 : ℝ)).det / (Fintype.card V : ℝ) ^ 2 := by
  have : Nonempty V := hG.nonempty
  set L : Matrix V V ℝ := G.lapMatrix ℝ
  set J : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hLJ : L * J = 0 := by
    ext i j
    change (L *ᵥ (1 : V → ℝ)) i = 0
    rw [G.lapMatrix_mulVec_one_eq_zero ℝ, Pi.zero_apply]
  have hpos_id : ∀ t : ℝ, 0 < t →
      (t + n) * (Matrix.sisoNumerPoly (-L) (Pi.single v_a (1 : ℝ)) (Pi.single v_m (1 : ℝ))).eval t =
        t * (Matrix.sisoNumerPoly (-(L + J)) (Pi.single v_a (1 : ℝ))
            (Pi.single v_m (1 : ℝ))).eval t +
          (Matrix.sisoNumerPoly (-(L + J)) (1 : V → ℝ) (Pi.single v_m (1 : ℝ))).eval t := by
    intro t ht
    set ML : Matrix V V ℝ := t • (1 : Matrix V V ℝ) + L
    set MB : Matrix V V ℝ := t • (1 : Matrix V V ℝ) + (L + J)
    have hprod_mat : ML * (t • (1 : Matrix V V ℝ) + J) = t • MB := by
      dsimp [ML, MB]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, hLJ, add_zero, smul_add,
        smul_add, add_assoc]
    have hdet_eq : (t + n) * ML.det = t * MB.det := by
      have hd := congrArg Matrix.det hprod_mat
      rw [Matrix.det_mul, det_smul_one_add_ones ht.ne', Matrix.det_smul] at hd
      have hpow : t ^ Fintype.card V = t ^ (Fintype.card V - 1) * t := by
        conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by
          have := Fintype.card_pos (α := V); omega]
        exact pow_succ t (Fintype.card V - 1)
      rw [hpow] at hd
      set P : ℝ := t ^ (Fintype.card V - 1)
      have hP_ne : P ≠ 0 := pow_ne_zero _ ht.ne'
      have hmulP : P * ((t + n) * ML.det) = P * (t * MB.det) := by
        calc P * ((t + n) * ML.det)
            = ML.det * (P * (t + n)) := by ring
          _ = P * t * MB.det := hd
          _ = P * (t * MB.det) := by ring
      exact mul_left_cancel₀ hP_ne hmulP
    have hML_det_ne : ML.det ≠ 0 := by
      have hev := G.eval_sisoDenomPoly_neg_lapMatrix_ne_zero (z := (t : ℂ))
        (by simp [ht.le]) (Complex.ofReal_ne_zero.mpr ht.ne')
      change ((Matrix.sisoDenomPoly (-G.lapMatrix ℝ)).map Complex.ofRealHom).eval
        (Complex.ofRealHom t) ≠ 0 at hev
      rw [Polynomial.eval_map_apply, Matrix.sisoDenomPoly_eval, sub_neg_eq_add] at hev
      exact fun h0 ↦ hev (by simp [ML, L, h0])
    set w : V → ℝ := ML.adjugate *ᵥ Pi.single v_a (1 : ℝ)
    have hML_w : ML *ᵥ w = ML.det • Pi.single v_a (1 : ℝ) := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsum_w : t * dotProduct (1 : V → ℝ) w = ML.det := by
      have hd1 := congrArg (dotProduct (1 : V → ℝ)) hML_w
      have hsumL : dotProduct (1 : V → ℝ) (L *ᵥ w) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq,
          G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
      simp only [ML, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hsumL, add_zero, dotProduct_single, Pi.one_apply,
        mul_one] at hd1
      exact hd1
    have hJw : t • (J *ᵥ w) = ML.det • (1 : V → ℝ) := by
      ext i
      simp only [J, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
      exact hsum_w
    have hMB_tw : MB *ᵥ (t • w) =
        ML.det • (t • Pi.single v_a (1 : ℝ) + (1 : V → ℝ)) := by
      have hMB_split : MB = ML + J := by simp [MB, ML, add_assoc]
      rw [hMB_split, Matrix.add_mulVec, Matrix.mulVec_smul, hML_w, Matrix.mulVec_smul, hJw,
        smul_add, smul_comm t ML.det]
    have hadj_MB := congrArg (MB.adjugate *ᵥ ·) hMB_tw
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul] at hadj_MB
    have hvec_eq : (t + n) • w =
        MB.adjugate *ᵥ (t • Pi.single v_a (1 : ℝ) + (1 : V → ℝ)) := by
      ext i
      have hi := congrFun hadj_MB i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul] at hi ⊢
      have hlhs : MB.det * (t * w i) = ML.det * ((t + n) * w i) := by
        calc MB.det * (t * w i)
            = (t * MB.det) * w i := by ring
          _ = ((t + n) * ML.det) * w i := by rw [← hdet_eq]
          _ = ML.det * ((t + n) * w i) := by ring
      rw [hlhs] at hi
      exact mul_left_cancel₀ hML_det_ne hi
    have hdot_m := congrArg (dotProduct (Pi.single v_m (1 : ℝ))) hvec_eq
    rw [dotProduct_smul, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul] at hdot_m
    rw [Matrix.sisoNumerPoly_eval, Matrix.sisoNumerPoly_eval, Matrix.sisoNumerPoly_eval,
      sub_neg_eq_add, sub_neg_eq_add]
    exact hdot_m
  let tn : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have htn_pos : ∀ k : ℕ, 0 < tn k := fun k ↦ by dsimp [tn]; positivity
  have htn_lim : Tendsto tn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs_lim : Tendsto (fun k : ℕ ↦ (tn k + n) *
      (Matrix.sisoNumerPoly (-L) (Pi.single v_a (1 : ℝ)) (Pi.single v_m (1 : ℝ))).eval (tn k))
      atTop (𝓝 ((0 + n) *
        (Matrix.sisoNumerPoly (-L) (Pi.single v_a (1 : ℝ)) (Pi.single v_m (1 : ℝ))).eval 0)) :=
    ((htn_lim.add tendsto_const_nhds).mul
      ((Matrix.sisoNumerPoly (-L) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).continuous.tendsto 0 |>.comp htn_lim))
  have hrhs_lim : Tendsto (fun k : ℕ ↦ tn k *
        (Matrix.sisoNumerPoly (-(L + J)) (Pi.single v_a (1 : ℝ))
          (Pi.single v_m (1 : ℝ))).eval (tn k) +
      (Matrix.sisoNumerPoly (-(L + J)) (1 : V → ℝ) (Pi.single v_m (1 : ℝ))).eval (tn k))
      atTop (𝓝 (0 * (Matrix.sisoNumerPoly (-(L + J)) (Pi.single v_a (1 : ℝ))
          (Pi.single v_m (1 : ℝ))).eval 0 +
        (Matrix.sisoNumerPoly (-(L + J)) (1 : V → ℝ) (Pi.single v_m (1 : ℝ))).eval 0)) :=
    ((htn_lim.mul ((Matrix.sisoNumerPoly (-(L + J)) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).continuous.tendsto 0 |>.comp htn_lim)).add
      ((Matrix.sisoNumerPoly (-(L + J)) (1 : V → ℝ)
        (Pi.single v_m (1 : ℝ))).continuous.tendsto 0 |>.comp htn_lim))
  have hlim_eq := tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr fun k ↦ (hpos_id (tn k) (htn_pos k)).symm)
  rw [zero_add, zero_mul, zero_add] at hlim_eq
  have hrhs0 : (Matrix.sisoNumerPoly (-(L + J)) (1 : V → ℝ) (Pi.single v_m (1 : ℝ))).eval 0 =
      dotProduct (Pi.single v_m (1 : ℝ)) ((L + J).adjugate *ᵥ (1 : V → ℝ)) := by
    rw [Matrix.sisoNumerPoly_eval, zero_smul, zero_sub, neg_neg]
  rw [hrhs0] at hlim_eq
  have hBJ_one : (L + J) *ᵥ (1 : V → ℝ) = n • (1 : V → ℝ) := by
    rw [Matrix.add_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_add]
    ext i
    simp [J, n, Matrix.mulVec, dotProduct]
  have hadj_one : n • ((L + J).adjugate *ᵥ (1 : V → ℝ)) = (L + J).det • (1 : V → ℝ) := by
    have h := congrArg ((L + J).adjugate *ᵥ ·) hBJ_one
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    exact h.symm
  have hdot_one : n * dotProduct (Pi.single v_m (1 : ℝ)) ((L + J).adjugate *ᵥ (1 : V → ℝ)) =
      (L + J).det := by
    have hd := congrArg (dotProduct (Pi.single v_m (1 : ℝ))) hadj_one
    simpa [dotProduct_smul, smul_eq_mul] using hd
  have hn2 : n ^ 2 * (Matrix.sisoNumerPoly (-L) (Pi.single v_a (1 : ℝ))
      (Pi.single v_m (1 : ℝ))).eval 0 = (L + J).det := by
    calc n ^ 2 * (Matrix.sisoNumerPoly (-L) (Pi.single v_a (1 : ℝ))
            (Pi.single v_m (1 : ℝ))).eval 0
        = n * (n * (Matrix.sisoNumerPoly (-L) (Pi.single v_a (1 : ℝ))
            (Pi.single v_m (1 : ℝ))).eval 0) := by ring
      _ = n * dotProduct (Pi.single v_m (1 : ℝ)) ((L + J).adjugate *ᵥ (1 : V → ℝ)) := by
          rw [hlim_eq]
      _ = (L + J).det := hdot_one
  exact eq_div_of_mul_eq (pow_ne_zero 2 hn_pos.ne') (by rw [mul_comm, hn2])

/-- On a connected finite simple graph `G`, `P_{m a}(0) > 0` (and in particular `P_{m a} ≠ 0`). -/
theorem Connected.eval_zero_sisoNumerPoly_neg_lapMatrix_pos {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v_a v_m : V) :
    0 < (Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_m (1 : ℝ))).eval 0 := by
  have : Nonempty V := hG.nonempty
  rw [hG.eval_zero_sisoNumerPoly_neg_lapMatrix v_a v_m]
  exact div_pos hG.posDef_lapMatrix_add_ones.det_pos
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2)

/-- **Closed-RHP invariant-zero / numerator-root equivalence on connected graphs**: for every
$z \in \mathbb{C}$ with $\mathrm{Re}\,z \ge 0$, $z$ is a finite invariant zero of
`(-(G.lapMatrix ℂ), Pi.single v_a 1, Pi.single v_m 1)` if and only if $P_{m a}(z) = 0$. -/
theorem Connected.isFiniteInvariantZero_neg_lapMatrix_iff_eval_sisoNumerPoly_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v_a v_m : V) {z : ℂ}
    (hz : 0 ≤ z.re) :
    Matrix.IsFiniteInvariantZero (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
        (Pi.single v_m (1 : ℂ)) z ↔
      (Matrix.sisoNumerPoly (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
        (Pi.single v_m (1 : ℂ))).eval z = 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    have hnot_eval : (Matrix.sisoNumerPoly (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
        (Pi.single v_m (1 : ℂ))).eval 0 ≠ 0 := by
      rw [← G.sisoNumerPoly_neg_lapMatrix_map_complex v_a v_m]
      change ((Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).map Complex.ofRealHom).eval (Complex.ofRealHom 0) ≠ 0
      rw [Polynomial.eval_map_apply]
      exact Complex.ofReal_ne_zero.mpr (hG.eval_zero_sisoNumerPoly_neg_lapMatrix_pos v_a v_m).ne'
    have hnot_zero : ¬ Matrix.IsFiniteInvariantZero (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
        (Pi.single v_m (1 : ℂ)) 0 := by
      rintro ⟨v, g, hv_ne, h_eq, hv_m⟩
      simp only [sub_neg_eq_add] at h_eq
      simp only [single_dotProduct, one_mul] at hv_m
      let a : V → ℝ := fun i ↦ (v i).re
      let b : V → ℝ := fun i ↦ (v i).im
      have hre_eq : ((0 : ℝ) • (1 : Matrix V V ℝ) + G.lapMatrix ℝ) *ᵥ a =
          g.re • Pi.single v_a (1 : ℝ) := by
        ext i
        have hi := congrArg Complex.re (congrFun h_eq i)
        have hmap : G.lapMatrix ℂ = (G.lapMatrix ℝ).map Complex.ofReal :=
          (G.map_lapMatrix Complex.ofRealHom).symm
        rw [hmap] at hi
        simp only [zero_smul, zero_add, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Complex.re_sum, Complex.re_ofReal_mul, Pi.smul_apply, smul_eq_mul] at hi ⊢
        rw [hi]
        by_cases hia : i = v_a <;> simp [hia]
      have him_eq : ((0 : ℝ) • (1 : Matrix V V ℝ) + G.lapMatrix ℝ) *ᵥ b =
          g.im • Pi.single v_a (1 : ℝ) := by
        ext i
        have hi := congrArg Complex.im (congrFun h_eq i)
        have hmap : G.lapMatrix ℂ = (G.lapMatrix ℝ).map Complex.ofReal :=
          (G.map_lapMatrix Complex.ofRealHom).symm
        rw [hmap] at hi
        simp only [zero_smul, zero_add, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Complex.im_sum, Complex.im_ofReal_mul, Pi.smul_apply, smul_eq_mul] at hi ⊢
        rw [hi]
        by_cases hia : i = v_a <;> simp [hia]
      have ha0 : a = 0 := hG.eq_zero_of_lapMatrix_zeroDynamics_of_nonneg (v_m := v_m) le_rfl hre_eq
        (by dsimp [a]; rw [hv_m]; rfl)
      have hb0 : b = 0 := hG.eq_zero_of_lapMatrix_zeroDynamics_of_nonneg (v_m := v_m) le_rfl him_eq
        (by dsimp [b]; rw [hv_m]; rfl)
      exact hv_ne (funext fun i ↦ Complex.ext (congrFun ha0 i) (congrFun hb0 i))
    exact ⟨fun h ↦ (hnot_zero h).elim, fun h ↦ (hnot_eval h).elim⟩
  · have hden : (Matrix.sisoDenomPoly (-(G.lapMatrix ℂ))).eval z ≠ 0 := by
      rw [← G.sisoDenomPoly_neg_lapMatrix_map_complex]
      exact G.eval_sisoDenomPoly_neg_lapMatrix_ne_zero hz hz0
    have hb_ne : (Pi.single v_a (1 : ℂ) : V → ℂ) ≠ 0 := fun h ↦ by
      have h1 := congrFun h v_a
      rw [Pi.single_eq_same, Pi.zero_apply] at h1
      exact one_ne_zero h1
    exact Matrix.isFiniteInvariantZero_iff_eval_sisoNumerPoly_eq_zero hden hb_ne

end CofactorAndDecay

/-! ### Section 2: Shortest-Path Relative Degree and Time-Domain Output-to-Output Gain -/

section ConsensusOutputGain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Shortest-path relative degree of `-G.lapMatrix R`**: over any characteristic-zero commutative
ring `R`, if `v` is reachable from `v_a` in `G`, then `(-(G.lapMatrix R), e_{v_a}, e_v)` has
relative degree `G.dist v_a v + 1`. -/
theorem Reachable.hasRelativeDegree_neg_lapMatrix {R : Type*} [CommRing R] [CharZero R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v_a v : V} (h : G.Reachable v_a v) :
    Matrix.HasRelativeDegree (-(G.lapMatrix R)) (Pi.single v_a (1 : R)) (Pi.single v (1 : R))
      (G.dist v_a v + 1) := by
  have hmarkov : ∀ k : ℕ,
      Matrix.markovParam (-(G.lapMatrix R)) (Pi.single v_a (1 : R)) (Pi.single v (1 : R)) k =
        ((-(G.lapMatrix R)) ^ k) v v_a := fun k ↦ by
    rw [Matrix.markovParam_def, Matrix.mulVec_single]
    simp
  refine ⟨Nat.succ_pos _, fun k hk ↦ ?_, ?_⟩
  · rw [hmarkov]
    have hlt : (k : ℕ∞) < G.edist v_a v := by
      rw [← h.coe_dist_eq_edist]
      exact Nat.cast_lt.mpr (by omega)
    exact G.neg_lapMatrix_pow_apply_eq_zero_of_lt_edist hlt
  · rw [Nat.add_sub_cancel, hmarkov]
    exact h.neg_lapMatrix_pow_dist_ne_zero

/-- Helper: uniform exponential transient decay of the imaginary-axis resolvent on a connected
graph for every $\omega \neq 0$. -/
private lemma Connected.imagAxis_resolvent_exp_decay {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v_a : V) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ s : ℝ, 0 ≤ s →
      ‖NormedSpace.exp (s • (-G.lapMatrix ℝ)) *ᵥ fun i ↦
        ((((Complex.I * ω) • (1 : Matrix V V ℂ) - (-G.lapMatrix ℝ).map Complex.ofReal)⁻¹ *ᵥ
          (Complex.ofReal ∘ Pi.single v_a (1 : ℝ))) i).re‖ ≤ C * Real.exp (-α * s) := by
  obtain ⟨K, α, hK, hα, hdec⟩ := hG.exists_exp_neg_lapMatrix_decay_of_sum_eq_zero
  set w : V → ℝ := fun i ↦
    ((((Complex.I * ω) • (1 : Matrix V V ℂ) - (-G.lapMatrix ℝ).map Complex.ofReal)⁻¹ *ᵥ
      (Complex.ofReal ∘ Pi.single v_a (1 : ℝ))) i).re
  have hw_sum : ∑ i : V, w i = 0 := G.sum_re_imagAxis_resolvent_neg_lapMatrix_eq_zero v_a hω
  exact ⟨K * ‖w‖, α, by positivity, hα, fun s hs ↦ hdec w hw_sum s hs⟩

/-- **Exact unit self-gain on connected graphs**: for any connected finite simple graph `G` and
vertices `v_a, v : V`,
`Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a 1) (Pi.single v 1)
(Pi.single v 1) = 1`. -/
theorem Connected.sisoOutputToOutputGain_neg_lapMatrix_self {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v_a v : V) :
    Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v (1 : ℝ)) (Pi.single v (1 : ℝ)) = 1 := by
  refine le_antisymm (Dynamics.unitPrimalOutputGain_self_le_one _) ?_
  set P : ℂ[X] := Matrix.sisoNumerPoly (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
    (Pi.single v (1 : ℂ))
  have hP_ne : P ≠ 0 := (hG v_a v).hasRelativeDegree_neg_lapMatrix.sisoNumerPoly_ne_zero
  have hcob : Tendsto (fun ω : ℝ ↦ Complex.I * (ω : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_id.congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun ω hω ↦ by simp [abs_of_nonneg hω]
  have hsub : {z : ℂ | P.eval z ≠ 0}ᶜ ⊆ (P.roots.toFinset : Set ℂ) := fun z hz ↦ by
    have hz0 : P.eval z = 0 := Classical.not_not.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hz0)
  have hev_P : ∀ᶠ ω : ℝ in atTop, P.eval (Complex.I * ω) ≠ 0 :=
    hcob.eventually <| Bornology.isBounded_compl_iff.mp <|
      (P.roots.toFinset.finite_toSet.subset hsub).isBounded
  obtain ⟨ω, hω_pos, hP_ω⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev_P).exists
  have hden_ω : ((Matrix.sisoDenomPoly (-G.lapMatrix ℝ)).map Complex.ofRealHom).eval
      (Complex.I * ω) ≠ 0 :=
    G.eval_sisoDenomPoly_neg_lapMatrix_ne_zero (by simp [Complex.mul_re])
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_pos.ne'))
  have hP_real_ω : ((Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v (1 : ℝ))).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := by
    rwa [G.sisoNumerPoly_neg_lapMatrix_map_complex v_a v]
  set s : ℂ := Complex.I * ω
  set M : Matrix V V ℂ := s • (1 : Matrix V V ℂ) - (-G.lapMatrix ℝ).map Complex.ofReal
  set v_res : V → ℂ := M⁻¹ *ᵥ (Complex.ofReal ∘ Pi.single v_a (1 : ℝ))
  have hden_s : (Matrix.sisoDenomPoly ((-G.lapMatrix ℝ).map Complex.ofReal)).eval s ≠ 0 := by
    change (Matrix.sisoDenomPoly ((-G.lapMatrix ℝ).map Complex.ofRealHom)).eval s ≠ 0
    rwa [Matrix.sisoDenomPoly_map]
  have hdet_u : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    rwa [← Matrix.sisoDenomPoly_eval ((-G.lapMatrix ℝ).map Complex.ofReal) s])
  have hres : M *ᵥ v_res = Complex.ofReal ∘ Pi.single v_a (1 : ℝ) := by
    dsimp [v_res]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet_u, Matrix.one_mulVec]
  have hc_ne : dotProduct (Complex.ofReal ∘ Pi.single v (1 : ℝ)) v_res ≠ 0 := by
    change Matrix.sisoTransferFun ((-G.lapMatrix ℝ).map Complex.ofReal)
      (Complex.ofReal ∘ Pi.single v_a (1 : ℝ)) (Complex.ofReal ∘ Pi.single v (1 : ℝ)) s ≠ 0
    rw [Matrix.sisoTransferFun_eq_div _ _ _ hden_s]
    refine div_ne_zero ?_ hden_s
    change (Matrix.sisoNumerPoly ((-G.lapMatrix ℝ).map Complex.ofRealHom)
      (Complex.ofRealHom ∘ Pi.single v_a (1 : ℝ))
      (Complex.ofRealHom ∘ Pi.single v (1 : ℝ))).eval s ≠ 0
    rwa [Matrix.sisoNumerPoly_map]
  have hle := Dynamics.le_sisoOutputToOutputGain_of_resolvent_ne_zero
    (c₁ := Pi.single v (1 : ℝ)) hω_pos.ne' hres hc_ne
    (hG.imagAxis_resolvent_exp_decay v_a hω_pos.ne')
  rwa [div_self hc_ne, norm_one, one_pow, ENNReal.ofReal_one] at hle

/-- **Strict shortest-path blowup**: on a connected finite simple graph `G`, if
`G.dist v_a v_τ < G.dist v_a v_m`, then
`Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a 1) (Pi.single v_τ 1)
(Pi.single v_m 1) = ⊤`. -/
theorem Connected.sisoOutputToOutputGain_neg_lapMatrix_eq_top_of_dist_lt {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v_τ v_a v_m : V}
    (hlt : G.dist v_a v_τ < G.dist v_a v_m) :
    Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_τ (1 : ℝ)) (Pi.single v_m (1 : ℝ)) = ⊤ :=
  Dynamics.sisoOutputToOutputGain_eq_top_of_hasRelativeDegree_lt
    (hG v_a v_τ).hasRelativeDegree_neg_lapMatrix
    (hG v_a v_m).hasRelativeDegree_neg_lapMatrix
    (Nat.add_lt_add_right hlt 1)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hω ↦
      hG.imagAxis_resolvent_exp_decay v_a hω.ne')

/-- **Unconditional shortest-path necessity**: on a connected finite simple graph `G`, if
`Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a 1) (Pi.single v_τ 1)
(Pi.single v_m 1) < ⊤`, then `G.dist v_a v_m ≤ G.dist v_a v_τ`. -/
theorem Connected.dist_le_of_sisoOutputToOutputGain_neg_lapMatrix_lt_top {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v_τ v_a v_m : V}
    (hfin : Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_τ (1 : ℝ)) (Pi.single v_m (1 : ℝ)) < ⊤) :
    G.dist v_a v_m ≤ G.dist v_a v_τ := by
  by_contra hnot_le
  have htop := hG.sisoOutputToOutputGain_neg_lapMatrix_eq_top_of_dist_lt
    (Nat.lt_of_not_ge hnot_le)
  exact hfin.ne htop

/-- **Open right-half-plane zero-dynamics blowup on connected graphs**: if $\mathrm{Re}\,\mu > 0$,
$(\mu I + L_G) v = g e_{v_a}$, $v_{v_m} = 0$, and $v_{v_\tau} \neq 0$, then
`Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a 1) (Pi.single v_τ 1)
(Pi.single v_m 1) = ⊤`. -/
theorem Connected.sisoOutputToOutputGain_neg_lapMatrix_eq_top_of_openRHP_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v_τ v_a v_m : V} {μ g : ℂ} {v : V → ℂ}
    (hμ : 0 < μ.re)
    (hzero_eq : (μ • (1 : Matrix V V ℂ) + G.lapMatrix ℂ) *ᵥ v = g • Pi.single v_a (1 : ℂ))
    (hvm : v v_m = 0) (hvτ : v v_τ ≠ 0) :
    Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_τ (1 : ℝ)) (Pi.single v_m (1 : ℝ)) = ⊤ := by
  have him_ne : μ.im ≠ 0 := by
    intro him0
    let a : V → ℝ := fun i ↦ (v i).re
    let b : V → ℝ := fun i ↦ (v i).im
    have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him0
    have hmap : G.lapMatrix ℂ = (G.lapMatrix ℝ).map Complex.ofReal :=
      (G.map_lapMatrix Complex.ofRealHom).symm
    have hexpand : μ • v + ((G.lapMatrix ℝ).map Complex.ofReal) *ᵥ v =
        g • Pi.single v_a (1 : ℂ) := by
      have h := hzero_eq
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmap] at h
      exact h
    have hre_eq : (μ.re • (1 : Matrix V V ℝ) + G.lapMatrix ℝ) *ᵥ a =
        g.re • Pi.single v_a (1 : ℝ) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      have hi := congrArg Complex.re (congrFun hexpand i)
      rw [hμ_eq] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum] at hi ⊢
      rw [hi]
      by_cases hia : i = v_a <;> simp [hia]
    have him_eq : (μ.re • (1 : Matrix V V ℝ) + G.lapMatrix ℝ) *ᵥ b =
        g.im • Pi.single v_a (1 : ℝ) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      have hi := congrArg Complex.im (congrFun hexpand i)
      rw [hμ_eq] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum] at hi ⊢
      rw [hi]
      by_cases hia : i = v_a <;> simp [hia]
    have ha0 : a = 0 := hG.eq_zero_of_lapMatrix_zeroDynamics_of_nonneg (v_m := v_m) hμ.le hre_eq
      (by dsimp [a]; rw [hvm]; rfl)
    have hb0 : b = 0 := hG.eq_zero_of_lapMatrix_zeroDynamics_of_nonneg (v_m := v_m) hμ.le him_eq
      (by dsimp [b]; rw [hvm]; rfl)
    exact hvτ (Complex.ext (congrFun ha0 v_τ) (congrFun hb0 v_τ))
  set S : ℂ := ∑ i : V, v i
  let ζ : ℂ := if S = 0 then 1 else Complex.I * star S
  have hζ_ne : ζ ≠ 0 := by
    dsimp [ζ]
    split_ifs with hS
    · exact one_ne_zero
    · exact mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr hS)
  set v' : V → ℂ := ζ • v
  set g' : ℂ := ζ * g
  have hv'_sum_re : ∑ i : V, (v' i).re = 0 := by
    have hsum_v' : (∑ i : V, v' i) = ζ * S := by
      simp [v', S, Finset.mul_sum]
    have hre_sum : (∑ i : V, (v' i).re) = (ζ * S).re := by
      rw [← Complex.re_sum, hsum_v']
    rw [hre_sum]
    dsimp [ζ]
    split_ifs with hS
    · simp [hS]
    · have hconj : starRingEnd ℂ S * S = (Complex.normSq S : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      change (Complex.I * starRingEnd ℂ S * S).re = 0
      rw [mul_assoc, hconj]
      simp [Complex.mul_re]
  obtain ⟨K, α, hK, hα, hdec⟩ := hG.exists_exp_neg_lapMatrix_decay_of_sum_eq_zero
  have hzero_eq' : (μ • (1 : Matrix V V ℂ) - (-G.lapMatrix ℝ).map Complex.ofReal) *ᵥ v' =
      g' • (Complex.ofReal ∘ Pi.single v_a (1 : ℝ)) := by
    rw [map_ofReal_neg_lapMatrix, sub_neg_eq_add, comp_ofReal_single, Matrix.mulVec_smul,
      hzero_eq, smul_smul]
  have hc₂' : dotProduct (Complex.ofReal ∘ Pi.single v_m (1 : ℝ)) v' = 0 := by
    rw [comp_ofReal_single]
    simp [v', hvm]
  have hc₁' : dotProduct (Complex.ofReal ∘ Pi.single v_τ (1 : ℝ)) v' ≠ 0 := by
    rw [comp_ofReal_single]
    simp [v', mul_ne_zero hζ_ne hvτ]
  exact Dynamics.sisoOutputToOutputGain_eq_top_of_openRHP_zero hμ hzero_eq' hc₂' hc₁'
    (fun h ↦ (him_ne h).elim)
    ⟨K * ‖fun i ↦ (v' i).re‖, α, by positivity, hα, fun t ht ↦ hdec _ hv'_sum_re t ht⟩

/-- **Exact Plancherel $H_\infty$ formula for the graph-Laplacian output-to-output gain**: on a
connected finite simple graph `G`, if `G.dist v_a v_m ≤ G.dist v_a v_τ` and
`(-(G.lapMatrix ℂ), e_{v_a}, e_{v_m})` has no finite invariant zeros in
$\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$, then
`Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a 1) (Pi.single v_τ 1)
(Pi.single v_m 1) = ⨆ ω : ℝ, ENNReal.ofReal (‖P_{τ a}(iω) / P_{m a}(iω)‖ ^ 2)`. -/
theorem Connected.sisoOutputToOutputGain_neg_lapMatrix_eq_iSup_numerRatioSq {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v_τ v_a v_m : V}
    (hdist : G.dist v_a v_m ≤ G.dist v_a v_τ)
    (hno_rhp : ∀ μ : ℂ, 0 ≤ μ.re →
      ¬ Matrix.IsFiniteInvariantZero (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
        (Pi.single v_m (1 : ℂ)) μ) :
    Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_τ (1 : ℝ)) (Pi.single v_m (1 : ℝ)) =
      ⨆ ω : ℝ, ENNReal.ofReal
        (‖(Matrix.sisoNumerPoly (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
            (Pi.single v_τ (1 : ℂ))).eval (Complex.I * ω) /
          (Matrix.sisoNumerPoly (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
            (Pi.single v_m (1 : ℂ))).eval (Complex.I * ω)‖ ^ 2) := by
  have hrel_τ := (hG v_a v_τ).hasRelativeDegree_neg_lapMatrix (R := ℝ)
  have hrel_m := (hG v_a v_m).hasRelativeDegree_neg_lapMatrix (R := ℝ)
  have hPm_ne : Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_m (1 : ℝ)) ≠ 0 := hrel_m.sisoNumerPoly_ne_zero
  have hdeg : (Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_τ (1 : ℝ))).natDegree ≤
      (Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).natDegree := by
    rw [hrel_τ.natDegree_sisoNumerPoly, hrel_m.natDegree_sisoNumerPoly]
    omega
  have hno_rhp_poly : ∀ z : ℂ, 0 ≤ z.re →
      ((Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).map Complex.ofRealHom).eval z ≠ 0 := by
    intro z hz
    rw [G.sisoNumerPoly_neg_lapMatrix_map_complex v_a v_m]
    exact mt (hG.isFiniteInvariantZero_neg_lapMatrix_iff_eval_sisoNumerPoly_eq_zero v_a v_m hz).mpr
      (hno_rhp z hz)
  have hno_imag_eig : ∀ ω : ℝ, ω ≠ 0 →
      ((Matrix.sisoDenomPoly (-G.lapMatrix ℝ)).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    fun ω hω ↦ G.eval_sisoDenomPoly_neg_lapMatrix_ne_zero (by simp [Complex.mul_re])
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
  have heq := Dynamics.sisoOutputToOutputGain_eq_iSup_numerRatioSq (-G.lapMatrix ℝ)
    (Pi.single v_a (1 : ℝ)) (Pi.single v_τ (1 : ℝ)) (Pi.single v_m (1 : ℝ))
    hPm_ne hdeg hno_rhp_poly hno_imag_eig
    (fun _ hω ↦ hG.imagAxis_resolvent_exp_decay v_a hω)
  simpa only [G.sisoNumerPoly_neg_lapMatrix_map_complex] using heq

/-- **Sharp time-domain output-to-output gain finiteness criterion on connected graphs**: when
`(-(G.lapMatrix ℂ), e_{v_a}, e_{v_m})` has no finite invariant zeros in
$\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$, the time-domain output-to-output gain is
strictly finite (`< ⊤`) if and only if `G.dist v_a v_m ≤ G.dist v_a v_τ`. -/
theorem Connected.sisoOutputToOutputGain_neg_lapMatrix_lt_top_iff_dist_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v_τ v_a v_m : V}
    (hno_rhp : ∀ μ : ℂ, 0 ≤ μ.re →
      ¬ Matrix.IsFiniteInvariantZero (-(G.lapMatrix ℂ)) (Pi.single v_a (1 : ℂ))
        (Pi.single v_m (1 : ℂ)) μ) :
    Dynamics.sisoOutputToOutputGain (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_τ (1 : ℝ)) (Pi.single v_m (1 : ℝ)) < ⊤ ↔
      G.dist v_a v_m ≤ G.dist v_a v_τ := by
  refine ⟨hG.dist_le_of_sisoOutputToOutputGain_neg_lapMatrix_lt_top, fun hdist ↦ ?_⟩
  have hrel_τ := (hG v_a v_τ).hasRelativeDegree_neg_lapMatrix (R := ℝ)
  have hrel_m := (hG v_a v_m).hasRelativeDegree_neg_lapMatrix (R := ℝ)
  have hdeg : (Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
      (Pi.single v_τ (1 : ℝ))).natDegree ≤
      (Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).natDegree := by
    rw [hrel_τ.natDegree_sisoNumerPoly, hrel_m.natDegree_sisoNumerPoly]
    omega
  have hno_rhp_poly : ∀ z : ℂ, 0 ≤ z.re →
      ((Matrix.sisoNumerPoly (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
        (Pi.single v_m (1 : ℝ))).map Complex.ofRealHom).eval z ≠ 0 := by
    intro z hz
    rw [G.sisoNumerPoly_neg_lapMatrix_map_complex v_a v_m]
    exact mt (hG.isFiniteInvariantZero_neg_lapMatrix_iff_eval_sisoNumerPoly_eq_zero v_a v_m hz).mpr
      (hno_rhp z hz)
  exact Dynamics.sisoOutputToOutputGain_lt_top (-G.lapMatrix ℝ) (Pi.single v_a (1 : ℝ))
    (Pi.single v_τ (1 : ℝ)) (Pi.single v_m (1 : ℝ)) hrel_m.sisoNumerPoly_ne_zero hdeg hno_rhp_poly

end ConsensusOutputGain

/-! ### Section 3: Standard Lean axioms Non-Vacuity and Hypothesis-Sharpness Witnesses on `pathGraph
  3` -/

section Witnesses

/-- Non-vacuity witness on `pathGraph 3`: the consensus time-domain self-gain from endpoint `0` to
endpoint `2` equals `1`. -/
theorem sisoOutputToOutputGain_pathGraph_three_self_witness :
    Dynamics.sisoOutputToOutputGain (-(pathGraph 3).lapMatrix ℝ) (Pi.single 0 (1 : ℝ))
      (Pi.single 2 (1 : ℝ)) (Pi.single 2 (1 : ℝ)) = 1 :=
  (connected_pathGraph_add_one 2).sisoOutputToOutputGain_neg_lapMatrix_self 0 2

/-- Finite-vs-infinite distance-domination sharpness witnesses on `pathGraph 3` with attack vertex
`0`:
1. Monitor `1` (`dist 0 1 = 1 ≤ 2 = dist 0 2`) has degree-1 Hurwitz numerator polynomial and yields
   strictly finite consensus output-to-output gain `< ⊤` against target `2`;
2. Reversing monitor and target (`dist 0 1 = 1 < 2 = dist 0 2`) yields infinite consensus
   output-to-output gain `= ⊤`. -/
theorem sisoOutputToOutputGain_pathGraph_three_dist_witnesses :
    Dynamics.sisoOutputToOutputGain (-(pathGraph 3).lapMatrix ℝ) (Pi.single 0 (1 : ℝ))
        (Pi.single 2 (1 : ℝ)) (Pi.single 1 (1 : ℝ)) < ⊤ ∧
      Dynamics.sisoOutputToOutputGain (-(pathGraph 3).lapMatrix ℝ) (Pi.single 0 (1 : ℝ))
        (Pi.single 1 (1 : ℝ)) (Pi.single 2 (1 : ℝ)) = ⊤ := by
  have hG : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hadj01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hnadj02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
  have hdist01 : (pathGraph 3).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr hadj01
  have hedist02 : (pathGraph 3).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, hnadj02, ⟨1, hadj01, hadj12.symm⟩⟩
  have hdist02 : (pathGraph 3).dist 0 2 = 2 := by simp [SimpleGraph.dist, hedist02]
  refine ⟨?_, hG.sisoOutputToOutputGain_neg_lapMatrix_eq_top_of_dist_lt
    (by rw [hdist01, hdist02]; decide)⟩
  set P : ℝ[X] := Matrix.sisoNumerPoly (-(pathGraph 3).lapMatrix ℝ) (Pi.single 0 (1 : ℝ))
    (Pi.single 1 (1 : ℝ))
  have hrel1 : Matrix.HasRelativeDegree (-(pathGraph 3).lapMatrix ℝ) (Pi.single 0 (1 : ℝ))
      (Pi.single 1 (1 : ℝ)) 2 := by
    simpa [hdist01] using (hG 0 1).hasRelativeDegree_neg_lapMatrix (R := ℝ)
  have hdeg_P : P.natDegree = 1 := by
    have hd := hrel1.natDegree_sisoNumerPoly
    simpa [P] using hd
  have hc1_pos : 0 < P.coeff 1 := by
    have hlead : P.coeff P.natDegree =
        Matrix.markovParam (-(pathGraph 3).lapMatrix ℝ) (Pi.single 0 (1 : ℝ))
          (Pi.single 1 (1 : ℝ)) 1 := hrel1.leadingCoeff_sisoNumerPoly
    rw [hdeg_P] at hlead
    rw [hlead]
    have hm : Matrix.markovParam (-(pathGraph 3).lapMatrix ℝ) (Pi.single 0 (1 : ℝ))
        (Pi.single 1 (1 : ℝ)) 1 = ((-(pathGraph 3).lapMatrix ℝ) ^ 1) 1 0 := by
      rw [Matrix.markovParam_def, Matrix.mulVec_single]
      simp
    rw [hm, ← hdist01]
    exact (hG 0 1).neg_lapMatrix_pow_dist_pos
  have hc0_pos : 0 < P.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hG.eval_zero_sisoNumerPoly_neg_lapMatrix_pos 0 1
  have hP_linear : P = C (P.coeff 0) + C (P.coeff 1) * X :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_P.le |>.trans (by ring)
  have hno_rhp : ∀ μ : ℂ, 0 ≤ μ.re →
      ¬ Matrix.IsFiniteInvariantZero (-((pathGraph 3).lapMatrix ℂ)) (Pi.single 0 (1 : ℂ))
        (Pi.single 1 (1 : ℂ)) μ := by
    intro μ hμ hzero
    have hev := (hG.isFiniteInvariantZero_neg_lapMatrix_iff_eval_sisoNumerPoly_eq_zero 0 1 hμ).mp
      hzero
    rw [← (pathGraph 3).sisoNumerPoly_neg_lapMatrix_map_complex 0 1] at hev
    change (P.map Complex.ofRealHom).eval μ = 0 at hev
    rw [hP_linear] at hev
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Complex.ofRealHom_eq_coe] at hev
    have hre := congrArg Complex.re hev
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.zero_re] at hre
    nlinarith
  exact (hG.sisoOutputToOutputGain_neg_lapMatrix_lt_top_iff_dist_le hno_rhp).mpr
    (by rw [hdist01, hdist02]; decide)

end Witnesses

end SimpleGraph
