module

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Optimization.MonotoneOperator.LinearRelation
import PaperLib.Optimization.MonotoneOperator.Yosida
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Mignot's Almost-Everywhere Differentiability Theorem for Monotone Operators

Every single-valued monotone operator $f : E \to E$ on a finite-dimensional real inner product
space is Fréchet differentiable almost everywhere with respect to any additive Haar measure, with
positive semidefinite Fréchet derivative at every point of differentiability. All results are
established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We develop the complete operator-theoretic chain of Mignot (1976):
1. **Maximal monotone extension**: Every set-valued monotone operator on a real inner product
   space admits a maximally monotone graph extension via Zorn's lemma (Bauschke–Combettes).
2. **Boundedness and singleton continuity**: Every full-domain monotone operator on a
   finite-dimensional real inner product space maps bounded (in particular, compact) sets to
   bounded sets via an orthonormal cross-polytope cage estimate, and is continuous at every point
   where a maximally monotone extension is single-valued.
3. **Mignot's theorem and positive semidefinite derivatives**: Composing Rademacher's theorem and
   Lipschitz/critical-set Haar-null image estimates for the firmly nonexpansive resolvent
   $J_M = (\mathrm{Id} + M)^{-1}$ yields single-valuedness of $M$ and Fréchet differentiability
   of $f$ almost everywhere, together with $\langle v, Df(x) v \rangle \ge 0$.
4. **Sharpness benchmarks**: A jump-discontinuous monotone operator on $\mathbb{R}$ that fails to
   be continuous at $0$ yet is differentiable almost everywhere, and non-monotonicity of the
   $1$-Lipschitz absolute-value map $x \mapsto |x|$.

## Main declarations

- `MonotoneOperator.IsSetMonotone.exists_isMaximalMonotone_superset`,
  `MonotoneOperator.exists_isMaximalMonotone_mem_of_isMonotoneOperator`
- `MonotoneOperator.exists_norm_bound_of_isBounded`,
  `MonotoneOperator.isBounded_image_of_isMonotoneOperator`,
  `MonotoneOperator.exists_norm_bound_on_isCompact`,
  `MonotoneOperator.IsMaximalMonotone.continuousAt_of_forall_mem_of_singleton`
- `MonotoneOperator.IsMaximalMonotone.ae_singleton_and_differentiableAt_of_forall_mem`,
  `MonotoneOperator.ae_differentiableAt_of_isMonotoneOperator`,
  `MonotoneOperator.inner_fderiv_self_nonneg_of_isMonotoneOperator`,
  `MonotoneOperator.ae_inner_fderiv_self_nonneg_of_isMonotoneOperator`
- `MonotoneOperator.jumpMonotoneOp`,
  `MonotoneOperator.isMonotoneOperator_jumpMonotoneOp`,
  `MonotoneOperator.not_continuousAt_jumpMonotoneOp_zero`,
  `MonotoneOperator.ae_differentiableAt_jumpMonotoneOp`,
  `MonotoneOperator.not_isMonotoneOperator_abs`
-/

public section

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Maximal Monotone Extensions via Zorn's Lemma -/

section MaximalExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every set-valued monotone operator $A : H \rightrightarrows H$ on a real inner product space
admits a maximally monotone extension $M : H \rightrightarrows H$ satisfying
$A(x) \subseteq M(x)$ for all $x \in H$. -/
theorem IsSetMonotone.exists_isMaximalMonotone_superset {A : H → Set H}
    (hA : IsSetMonotone A) :
    ∃ M : H → Set H, IsMaximalMonotone M ∧ ∀ x : H, A x ⊆ M x := by
  let S : Set (Set (H × H)) :=
    {G | graph A ⊆ G ∧ ∀ p ∈ G, ∀ q ∈ G, 0 ≤ ⟪p.1 - q.1, p.2 - q.2⟫_ℝ}
  have hA_mem : graph A ∈ S := ⟨Subset.rfl, fun p hp q hq ↦ hA hp hq⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    rintro c hcS hch ⟨G₀, hG₀⟩
    refine ⟨⋃₀ c, ⟨(hcS hG₀).1.trans (subset_sUnion_of_mem hG₀), ?_⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro p ⟨G₁, hG₁, hp₁⟩ q ⟨G₂, hG₂, hq₂⟩
    rcases hch.total hG₁ hG₂ with h12 | h21
    · exact (hcS hG₂).2 p (h12 hp₁) q hq₂
    · exact (hcS hG₁).2 p hp₁ q (h21 hq₂)
  obtain ⟨G, hAG, hmax⟩ := zorn_subset_nonempty S hchain (graph A) hA_mem
  let M : H → Set H := fun x ↦ {u | (x, u) ∈ G}
  refine ⟨M, ⟨fun x y u v hu hv ↦ hmax.prop.2 (x, u) hu (y, v) hv, fun x u hrel ↦ ?_⟩,
    fun x u hu ↦ hAG hu⟩
  have hins : insert (x, u) G ∈ S := by
    refine ⟨hAG.trans (subset_insert (x, u) G), ?_⟩
    rintro p (rfl | hp) q (rfl | hq)
    · simp
    · exact hrel hq
    · have hsym : ⟪p.1 - x, p.2 - u⟫_ℝ = ⟪x - p.1, u - p.2⟫_ℝ := by
        rw [show p.1 - x = -(x - p.1) by abel, show p.2 - u = -(u - p.2) by abel,
          inner_neg_left, inner_neg_right, neg_neg]
      rw [hsym]
      exact hrel hp
    · exact hmax.prop.2 p hp q hq
  exact hmax.2 hins (subset_insert (x, u) G) (mem_insert (x, u) G)

/-- Every single-valued monotone operator $f : H \to H$ on a real inner product space admits a
maximally monotone set-valued extension $M : H \rightrightarrows H$ with $f(x) \in M(x)$ for
every $x \in H$. -/
theorem exists_isMaximalMonotone_mem_of_isMonotoneOperator {f : H → H}
    (hf : IsMonotoneOperator f) :
    ∃ M : H → Set H, IsMaximalMonotone M ∧ ∀ x : H, f x ∈ M x := by
  obtain ⟨M, hM, hsub⟩ := (isSetMonotone_ofFun_iff.mpr hf).exists_isMaximalMonotone_superset
  exact ⟨M, hM, fun x ↦ hsub x rfl⟩

end MaximalExtension

/-! ### Boundedness on Bounded and Compact Sets and Continuity at Singleton Points -/

section BoundedAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every full-domain monotone operator $f : E \to E$ on a finite-dimensional real inner product
space is uniformly norm-bounded on every bounded subset $K \subseteq E$. -/
theorem exists_norm_bound_of_isBounded {f : E → E} (hf : IsMonotoneOperator f)
    {K : Set E} (hK : IsBounded K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M := by
  classical
  obtain ⟨R, hR, hKR⟩ := hK.subset_closedBall_lt 0 (0 : E)
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · refine ⟨0, le_rfl, fun x _ ↦ ?_⟩
    have hsq : ‖f x‖ ^ 2 = 0 := by
      rw [← b.sum_sq_inner_right (f x)]
      have hemp : IsEmpty (Fin (Module.finrank ℝ E)) := by
        rw [show Module.finrank ℝ E = 0 from hd0]
        infer_instance
      exact Finset.sum_eq_zero fun i _ ↦ hemp.elim i
    nlinarith [norm_nonneg (f x)]
  · let s : ℝ := 2 * (d : ℝ) * R
    have hs_nonneg : 0 ≤ s := by positivity
    let C : ℝ := ∑ i : Fin d, (‖f (s • b i)‖ + ‖f (-(s • b i))‖)
    have hC_nonneg : 0 ≤ C :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    refine ⟨C * (2 * (d : ℝ) + 1), by positivity, fun x hxK ↦ ?_⟩
    have hx_norm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hKR hxK
    have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |⟪b i, f x⟫_ℝ|) hfin_ne
    have hfx_le : ‖f x‖ ≤ (d : ℝ) * |⟪b i₀, f x⟫_ℝ| := by
      have hsum_le : ‖f x‖ ^ 2 ≤ (d : ℝ) * |⟪b i₀, f x⟫_ℝ| ^ 2 := by
        rw [← b.sum_sq_inner_right (f x)]
        calc ∑ i : Fin d, ⟪b i, f x⟫_ℝ ^ 2
            ≤ ∑ _i : Fin d, |⟪b i₀, f x⟫_ℝ| ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hi₀_max i (Finset.mem_univ i)) 2
          _ = (d : ℝ) * |⟪b i₀, f x⟫_ℝ| ^ 2 := by simp [d]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hsq_le : ‖f x‖ ^ 2 ≤ ((d : ℝ) * |⟪b i₀, f x⟫_ℝ|) ^ 2 := by
        calc ‖f x‖ ^ 2 ≤ (d : ℝ) * |⟪b i₀, f x⟫_ℝ| ^ 2 := hsum_le
          _ ≤ (d : ℝ) ^ 2 * |⟪b i₀, f x⟫_ℝ| ^ 2 := by gcongr
          _ = ((d : ℝ) * |⟪b i₀, f x⟫_ℝ|) ^ 2 := by ring
      have hrhs_nn : 0 ≤ (d : ℝ) * |⟪b i₀, f x⟫_ℝ| := by positivity
      nlinarith [norm_nonneg (f x)]
    let e : E := if 0 ≤ ⟪b i₀, f x⟫_ℝ then b i₀ else -b i₀
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      split_ifs <;> simp [b.orthonormal.1 i₀]
    have he_inner : ⟪e, f x⟫_ℝ = |⟪b i₀, f x⟫_ℝ| := by
      dsimp only [e]
      split_ifs with hsgn
      · exact (abs_of_nonneg hsgn).symm
      · rw [inner_neg_left, abs_of_neg (lt_of_not_ge hsgn)]
    let p : E := s • e
    have hfp_le : ‖f p‖ ≤ C := by
      have hterm : ‖f (s • b i₀)‖ + ‖f (-(s • b i₀))‖ ≤ C :=
        Finset.single_le_sum (f := fun i : Fin d ↦ ‖f (s • b i)‖ + ‖f (-(s • b i))‖)
          (fun i _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i₀)
      dsimp only [p, e]
      split_ifs
      · linarith [norm_nonneg (f (-(s • b i₀)))]
      · rw [smul_neg]
        linarith [norm_nonneg (f (s • b i₀))]
    have hp_sub_norm : ‖p - x‖ ≤ (2 * (d : ℝ) + 1) * R := by
      calc ‖p - x‖ ≤ ‖p‖ + ‖x‖ := norm_sub_le p x
        _ = s * ‖e‖ + ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs_nonneg]
        _ ≤ 2 * (d : ℝ) * R * 1 + R := by rw [he_norm]; linarith
        _ = (2 * (d : ℝ) + 1) * R := by ring
    have hupper : ⟪f x, p - x⟫_ℝ ≤ C * ((2 * (d : ℝ) + 1) * R) := by
      have hmono : 0 ≤ ⟪f p - f x, p - x⟫_ℝ := isMonotoneOperator_iff.mp hf p x
      rw [inner_sub_left] at hmono
      calc ⟪f x, p - x⟫_ℝ ≤ ⟪f p, p - x⟫_ℝ := by linarith
        _ ≤ ‖f p‖ * ‖p - x‖ := real_inner_le_norm _ _
        _ ≤ C * ((2 * (d : ℝ) + 1) * R) :=
          mul_le_mul hfp_le hp_sub_norm (norm_nonneg _) hC_nonneg
    have hlower : R * ‖f x‖ ≤ ⟪f x, p - x⟫_ℝ := by
      have h1 : ⟪f x, p - x⟫_ℝ = 2 * R * ((d : ℝ) * |⟪b i₀, f x⟫_ℝ|) - ⟪f x, x⟫_ℝ := by
        rw [inner_sub_right, show p = s • e from rfl, real_inner_smul_right,
          real_inner_comm e (f x), he_inner]
        dsimp only [s]
        ring
      have h2 : ⟪f x, x⟫_ℝ ≤ ‖f x‖ * R :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _))
      nlinarith
    have hmul : R * ‖f x‖ ≤ R * (C * (2 * (d : ℝ) + 1)) := by linarith
    exact le_of_mul_le_mul_left hmul hR

/-- Every full-domain monotone operator $f : E \to E$ on a finite-dimensional real inner product
space maps bounded sets to bounded sets. -/
theorem isBounded_image_of_isMonotoneOperator {f : E → E} (hf : IsMonotoneOperator f)
    {K : Set E} (hK : IsBounded K) :
    IsBounded (f '' K) := by
  obtain ⟨M, -, hM⟩ := exists_norm_bound_of_isBounded hf hK
  rw [isBounded_iff_forall_norm_le]
  exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩

/-- Local boundedness on compact sets: if $f : E \to E$ is a monotone operator on a
finite-dimensional real inner product space and $K \subseteq E$ is compact, there exists
$M \ge 0$ such that $\|f(x)\| \le M$ for all $x \in K$. -/
theorem exists_norm_bound_on_isCompact {f : E → E} (hf : IsMonotoneOperator f)
    {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M :=
  exists_norm_bound_of_isBounded hf hK.isBounded

/-- If $M : E \rightrightarrows E$ is maximally monotone on a finite-dimensional real inner
product space, $f(x) \in M(x)$ for all $x \in E$, and $M(x_0) = \{f(x_0)\}$, then $f$ is
continuous at $x_0$. -/
theorem IsMaximalMonotone.continuousAt_of_forall_mem_of_singleton
    {M : E → Set E} (hM : IsMaximalMonotone M) {f : E → E}
    (hf : ∀ x : E, f x ∈ M x) {x₀ : E} (hx₀ : M x₀ = {f x₀}) :
    ContinuousAt f x₀ := by
  have hf_mono : IsMonotoneOperator f := isMonotoneOperator_iff.mpr fun x y ↦ by
    rw [real_inner_comm]
    exact hM.isSetMonotone (hf x) (hf y)
  by_contra hnot
  rw [Metric.continuousAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex : ∀ n : ℕ, ∃ y : E, dist y x₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f y) (f x₀) :=
    fun n ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx_dist hx_far using hex
  have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ (hx_dist n).le) ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hx_ball : ∀ n : ℕ, x n ∈ closedBall x₀ 1 := fun n ↦ by
    rw [mem_closedBall]
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact (hx_dist n).le.trans hn1
  obtain ⟨B, -, hB⟩ := exists_norm_bound_on_isCompact hf_mono (isCompact_closedBall x₀ 1)
  have hfx_ball : ∀ n : ℕ, f (x n) ∈ closedBall (0 : E) B := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    exact hB (x n) (hx_ball n)
  obtain ⟨u, -, φ, hφ, hfu⟩ :=
    (isCompact_closedBall (0 : E) B).tendsto_subseq hfx_ball
  have hpair : Tendsto (fun k ↦ (x (φ k), f (x (φ k)))) atTop (𝓝 (x₀, u)) :=
    (hx_tendsto.comp hφ.tendsto_atTop).prodMk_nhds hfu
  have hmem : (x₀, u) ∈ graph M :=
    hM.isClosed_graph.mem_of_tendsto hpair (Filter.Eventually.of_forall fun k ↦ hf (x (φ k)))
  have hu_eq : u = f x₀ := by
    have huM : u ∈ M x₀ := hmem
    rwa [hx₀, mem_singleton_iff] at huM
  subst hu_eq
  have hdist_zero : Tendsto (fun k ↦ dist (f (x (φ k))) (f x₀)) atTop (𝓝 0) := by
    simpa using hfu.dist (tendsto_const_nhds (x := f x₀))
  have hle : ε ≤ 0 := ge_of_tendsto hdist_zero (Filter.Eventually.of_forall fun k ↦ hx_far (φ k))
  linarith

end BoundedAndContinuity

/-! ### Mignot's Almost-Everywhere Differentiability Theorem and Derivative Positivity -/

section Mignot

/-- Left-inverse Fréchet differentiability at a continuity point: if $J \circ g = \mathrm{id}$,
$g$ is continuous at $x_0$, and $J$ has invertible Fréchet derivative $e$ at $g(x_0)$, then $g$
has Fréchet derivative $e^{-1}$ at $x_0$. -/
private lemma hasFDerivAt_of_left_inverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J g : F → F} {x₀ : F} (hJg : ∀ x : F, J (g x) = x) (hg : ContinuousAt g x₀)
    {e : F ≃L[ℝ] F} (hJ : HasFDerivAt J (e : F →L[ℝ] F) (g x₀)) :
    HasFDerivAt g (e.symm : F →L[ℝ] F) x₀ := by
  let z₀ : F := g x₀
  have hJz₀ : J z₀ = x₀ := hJg x₀
  have hrem : (fun x ↦ (x - x₀) - e (g x - z₀)) =o[𝓝 x₀] (fun x ↦ g x - z₀) := by
    have hcomp := (hasFDerivAt_iff_isLittleO.mp hJ).comp_tendsto hg.tendsto
    refine hcomp.congr' (Filter.Eventually.of_forall fun x ↦ ?_) Filter.EventuallyEq.rfl
    simp [hJg x, hJz₀, z₀]
  have hu : (fun x ↦ g x - z₀ - e.symm (x - x₀)) =o[𝓝 x₀] (fun x ↦ g x - z₀) := by
    have hlin :=
      ((-(e.symm : F →L[ℝ] F)).isBigO_comp (fun x ↦ (x - x₀) - e (g x - z₀)) (𝓝 x₀)).trans_isLittleO
        hrem
    refine hlin.congr' (Filter.Eventually.of_forall fun x ↦ ?_) Filter.EventuallyEq.rfl
    simp only [neg_apply, map_sub,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    abel
  have hbig : (fun x ↦ g x - z₀) =O[𝓝 x₀] (fun x ↦ x - x₀) := by
    refine IsBigO.of_bound (2 * ‖(e.symm : F →L[ℝ] F)‖) ?_
    filter_upwards [hu.bound (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have htri : ‖g x - z₀‖ ≤ ‖e.symm (x - x₀)‖ + ‖g x - z₀ - e.symm (x - x₀)‖ := by
      simpa [sub_add_cancel] using norm_add_le (e.symm (x - x₀)) (g x - z₀ - e.symm (x - x₀))
    have hle : ‖e.symm (x - x₀)‖ ≤ ‖(e.symm : F →L[ℝ] F)‖ * ‖x - x₀‖ :=
      (e.symm : F →L[ℝ] F).le_opNorm (x - x₀)
    linarith
  exact hasFDerivAt_iff_isLittleO.mpr (hu.trans_isBigO hbig)

/-- At any point $x_0$ where the resolvent $J_M = (\mathrm{Id} + M)^{-1}$ is Fréchet
differentiable at $x_0 + f(x_0)$ with injective derivative, $M(x_0)$ collapses to $\{f(x_0)\}$. -/
private lemma singleton_of_hasFDerivAt_resolvent_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : H → Set H} (hM : IsMaximalMonotone M)
    {f : H → H} (hfM : ∀ x : H, f x ∈ M x) {x₀ : H} {e : H ≃L[ℝ] H}
    (hJ : HasFDerivAt (resolvent M 1) (e : H →L[ℝ] H) (x₀ + f x₀)) :
    M x₀ = {f x₀} := by
  refine Subset.antisymm (fun u hu ↦ ?_) (singleton_subset_iff.mpr (hfM x₀))
  rw [mem_singleton_iff]
  let z₀ : H := x₀ + f x₀
  let w : H := u - f x₀
  let φ : ℝ → H := fun t ↦ resolvent M 1 (z₀ + t • w)
  have hφ_const : ∀ t ∈ Icc (0 : ℝ) 1, φ t = x₀ := by
    rintro t ⟨ht0, ht1⟩
    have hconv : (1 - t) • f x₀ + t • u ∈ M x₀ :=
      hM.convex_apply x₀ (hfM x₀) hu (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hsum : z₀ + t • w = x₀ + ((1 - t) • f x₀ + t • u) := by
      dsimp only [z₀, w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    symm
    rw [hM.eq_resolvent_iff_mem zero_lt_one, hsum, add_sub_cancel_left, inv_one, one_smul]
    exact hconv
  have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • w) w 0 := by
    simpa [z₀] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z₀
  have hJ0 : HasFDerivAt (resolvent M 1) (e : H →L[ℝ] H) (z₀ + (0 : ℝ) • w) := by
    simpa [z₀] using hJ
  have hφ_deriv1 : HasDerivWithinAt φ (e w) (Icc (0 : ℝ) 1) 0 := by
    have hcomp := HasFDerivAt.comp_hasDerivAt 0 hJ0 hline
    exact hcomp.hasDerivWithinAt
  have hφ_deriv0 : HasDerivWithinAt φ 0 (Icc (0 : ℝ) 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) x₀).congr
      (fun t ht ↦ hφ_const t ht) (hφ_const 0 ⟨le_rfl, zero_le_one⟩)
  have hew : e w = 0 :=
    (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hφ_deriv1 hφ_deriv0
  have hw0 : w = 0 := e.injective (by simpa using hew)
  exact sub_eq_zero.mp hw0

/-- **Mignot's theorem for selections of maximally monotone operators**: if
$M : E \rightrightarrows E$ is maximally monotone on a finite-dimensional real inner product
space $E$ with additive Haar measure $\mu$, and $f : E \to E$ satisfies $f(x) \in M(x)$ for all
$x \in E$, then for $\mu$-almost every $x \in E$ one has $M(x) = \{f(x)\}$ and $f$ is Fréchet
differentiable at $x$. -/
theorem IsMaximalMonotone.ae_singleton_and_differentiableAt_of_forall_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {M : E → Set E} (hM : IsMaximalMonotone M) {f : E → E} (hfM : ∀ x : E, f x ∈ M x) :
    ∀ᵐ x ∂μ, M x = {f x} ∧ DifferentiableAt ℝ f x := by
  let J : E → E := resolvent M 1
  have hJ_lip : LipschitzWith 1 J :=
    (hM.isFirmlyNonexpansive_resolvent zero_lt_one).lipschitzWith_one
  let g : E → E := fun x ↦ x + f x
  have hJg : ∀ x : E, J (g x) = x := fun x ↦ by
    symm
    rw [hM.eq_resolvent_iff_mem zero_lt_one]
    simpa [g] using hfM x
  let N₁ : Set E := {z : E | ¬ DifferentiableAt ℝ J z}
  have hN₁ : μ N₁ = 0 := ae_iff.mp (hJ_lip.ae_differentiableAt (μ := μ))
  have hJN₁ : μ (J '' N₁) = 0 :=
    LipschitzOnWith.addHaar_image_eq_zero μ μ le_rfl hJ_lip.lipschitzOnWith hN₁
  let Z : Set E := {z : E | DifferentiableAt ℝ J z ∧ (fderiv ℝ J z).det = 0}
  have hJZ : μ (J '' Z) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (μ := μ) (f' := fderiv ℝ J)
      (fun z hz ↦ hz.1.hasFDerivAt.hasFDerivWithinAt) (fun z hz ↦ hz.2)
  have hbad_null : μ (J '' N₁ ∪ J '' Z) = 0 := measure_union_null hJN₁ hJZ
  have hae_good : ∀ᵐ x ∂μ, x ∉ J '' N₁ ∪ J '' Z := compl_mem_ae_iff.mpr hbad_null
  filter_upwards [hae_good] with x₀ hx₀
  let z₀ : E := g x₀
  have hJz₀ : J z₀ = x₀ := hJg x₀
  have hz₀_diff : DifferentiableAt ℝ J z₀ := by
    by_contra hnd
    exact hx₀ (Or.inl ⟨z₀, hnd, hJz₀⟩)
  have hz₀_det : (fderiv ℝ J z₀).det ≠ 0 := by
    intro hdet
    exact hx₀ (Or.inr ⟨z₀, ⟨hz₀_diff, hdet⟩, hJz₀⟩)
  let e : E ≃L[ℝ] E := (fderiv ℝ J z₀).toContinuousLinearEquivOfDetNeZero hz₀_det
  have hJ_fderiv : HasFDerivAt J (e : E →L[ℝ] E) z₀ := by
    simpa [e] using hz₀_diff.hasFDerivAt
  have hsing : M x₀ = {f x₀} :=
    singleton_of_hasFDerivAt_resolvent_one hM hfM hJ_fderiv
  have hf_cont : ContinuousAt f x₀ :=
    hM.continuousAt_of_forall_mem_of_singleton hfM hsing
  have hg_cont : ContinuousAt g x₀ := continuousAt_id.add hf_cont
  have hg_fderiv : HasFDerivAt g (e.symm : E →L[ℝ] E) x₀ :=
    hasFDerivAt_of_left_inverse hJg hg_cont hJ_fderiv
  have hf_fderiv : HasFDerivAt f ((e.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x₀ :=
    (hg_fderiv.sub (hasFDerivAt_id x₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [g])
  exact ⟨hsing, hf_fderiv.differentiableAt⟩

/-- **Mignot's theorem**: every single-valued monotone operator $f : E \to E$ on a
finite-dimensional real inner product space is Fréchet differentiable almost everywhere with
respect to any additive Haar measure $\mu$ on $E$. -/
theorem ae_differentiableAt_of_isMonotoneOperator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → E} (hf : IsMonotoneOperator f) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := by
  obtain ⟨M, hM, hfM⟩ := exists_isMaximalMonotone_mem_of_isMonotoneOperator hf
  filter_upwards [hM.ae_singleton_and_differentiableAt_of_forall_mem hfM] with x hx
  exact hx.2

/-- At any point $x$ where a monotone operator $f : E \to E$ on a real inner product space is
Fréchet differentiable, its Fréchet derivative is positive semidefinite:
$\langle v, Df(x) v \rangle \ge 0$ for all $v \in E$. -/
theorem inner_fderiv_self_nonneg_of_isMonotoneOperator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → E} (hf : IsMonotoneOperator f) {x : E} (hd : DifferentiableAt ℝ f x) (v : E) :
    0 ≤ ⟪v, fderiv ℝ f x v⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hd0.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x v)) := by
    simpa using hcomp.tendsto_slope_zero_right
  have hinner : Tendsto (fun t : ℝ ↦ ⟪v, t⁻¹ • (f (x + t • v) - f x)⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪v, fderiv ℝ f x v⟫_ℝ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hslope
  refine ge_of_tendsto hinner (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall ?_))
  intro t (ht : 0 < t)
  have hmono : 0 ≤ ⟪f (x + t • v) - f x, (x + t • v) - x⟫_ℝ :=
    isMonotoneOperator_iff.mp hf (x + t • v) x
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_comm v] at hmono
  have hnn : 0 ≤ ⟪v, f (x + t • v) - f x⟫_ℝ := nonneg_of_mul_nonneg_right hmono ht
  rw [real_inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr ht.le) hnn

/-- For any monotone operator $f : E \to E$ on a finite-dimensional real inner product space with
additive Haar measure $\mu$, the Fréchet derivative $Df(x)$ satisfies
$\langle v, Df(x) v \rangle \ge 0$ for all $v \in E$ at $\mu$-almost every $x \in E$. -/
theorem ae_inner_fderiv_self_nonneg_of_isMonotoneOperator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → E} (hf : IsMonotoneOperator f) :
    ∀ᵐ x ∂μ, ∀ v : E, 0 ≤ ⟪v, fderiv ℝ f x v⟫_ℝ := by
  filter_upwards [ae_differentiableAt_of_isMonotoneOperator hf] with x hx v
  exact inner_fderiv_self_nonneg_of_isMonotoneOperator hf hx v

end Mignot

/-! ### Discontinuity and Non-Monotonicity Sharpness Witnesses -/

section SharpnessWitnesses

/-- The canonical jump-discontinuous monotone operator on $\mathbb{R}$ given by
$x \mapsto x + 1$ for $x \ge 0$ and $x \mapsto x$ for $x < 0$. -/
noncomputable def jumpMonotoneOp (x : ℝ) : ℝ :=
  if 0 ≤ x then x + 1 else x

/-- Unapplied definitional unfolding of `MonotoneOperator.jumpMonotoneOp`. -/
theorem jumpMonotoneOp_def : jumpMonotoneOp = fun x : ℝ ↦ if 0 ≤ x then x + 1 else x := by
  rfl

/-- Pointwise evaluation of `MonotoneOperator.jumpMonotoneOp`. -/
@[simp, grind =]
theorem jumpMonotoneOp_apply (x : ℝ) :
    jumpMonotoneOp x = if 0 ≤ x then x + 1 else x := by
  rfl

/-- The jump operator `jumpMonotoneOp` on $\mathbb{R}$ is monotone everywhere on $\mathbb{R}$. -/
theorem isMonotoneOperator_jumpMonotoneOp : IsMonotoneOperator jumpMonotoneOp := by
  rw [isMonotoneOperator_iff]
  intro x y
  simp only [jumpMonotoneOp_apply, RCLike.inner_apply, conj_trivial]
  split_ifs
  · rw [add_sub_add_right_eq_sub]
    exact mul_self_nonneg (x - y)
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_self_nonneg (x - y)

/-- Sharpness of Mignot's theorem: `jumpMonotoneOp` is a full-domain monotone operator on
$\mathbb{R}$ that fails to be continuous at $0$. -/
theorem not_continuousAt_jumpMonotoneOp_zero : ¬ ContinuousAt jumpMonotoneOp 0 := by
  rw [Metric.continuousAt_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
  let x : ℝ := -(min (δ / 2) 1)
  have hx_neg : x < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ) zero_lt_one)
  refine ⟨x, ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_neg hx_neg]
    have hle : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
    linarith
  · have hx_val : jumpMonotoneOp x = x := by simp [hx_neg.not_ge]
    have h0_val : jumpMonotoneOp 0 = 1 := by simp
    rw [hx_val, h0_val, Real.dist_eq, abs_of_neg (by linarith)]
    linarith

/-- Despite its jump discontinuity at $0$, `jumpMonotoneOp` is differentiable almost everywhere
on $\mathbb{R}$ with respect to Lebesgue measure. -/
theorem ae_differentiableAt_jumpMonotoneOp :
    ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ jumpMonotoneOp x :=
  ae_differentiableAt_of_isMonotoneOperator isMonotoneOperator_jumpMonotoneOp

/-- Sharpness of the monotonicity hypothesis: the $1$-Lipschitz absolute-value map
$\mathrm{abs} : \mathbb{R} \to \mathbb{R}$ is not a monotone operator. -/
theorem not_isMonotoneOperator_abs : ¬ IsMonotoneOperator (abs : ℝ → ℝ) := by
  intro h
  have hineq := isMonotoneOperator_iff.mp h (-1) 0
  simp only [RCLike.inner_apply, conj_trivial] at hineq
  norm_num at hineq

end SharpnessWitnesses

end MonotoneOperator
