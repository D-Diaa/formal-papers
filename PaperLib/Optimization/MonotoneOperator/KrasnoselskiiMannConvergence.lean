/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import PaperLib.Optimization.QuasiFejer.Averaged

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Strong Convergence of Krasnosel'skii–Mann and Davis–Yin Iterations

Strong norm convergence of Krasnosel'skii–Mann fixed-point iterations and Davis–Yin
three-operator splitting iterations on finite-dimensional real inner product spaces:

1. **Strong convergence of Krasnosel'skii–Mann iterations**: for an $\alpha$-averaged operator
   $T : E \to E$ on `Set.univ` ($\alpha \in (0, 1]$) with nonempty fixed-point set on a
   finite-dimensional real inner product space $E$, and relaxation parameters
   $\lambda_k \in [0, 1 / \alpha]$ satisfying $\sum_{k=0}^\infty \lambda_k(1 - \alpha \lambda_k) =
   \infty$, the sequence $x_{k+1} = (1 - \lambda_k) x_k + \lambda_k T(x_k)$ converges strongly in
   norm to a unique fixed point $x^* \in \mathrm{Fix}(T)$.
2. **Picard iteration of strictly averaged operators**: specializing to $\lambda_k \equiv 1$ for
   $\alpha \in (0, 1)$, the Picard iterates $T^k(x_0)$ converge strongly in norm to a unique fixed
   point of $T$.
3. **Strong convergence of Davis–Yin three-operator splitting**: for maximally monotone operators
   $A, B : E \to \mathcal{P}(E)$, a $\beta$-cocoercive operator $C : E \to E$ ($\beta > 0$), and
   strict stepsize $0 < \gamma < 2\beta$, whenever $\mathrm{zer}(A + B + \widehat{C}) \neq
   \emptyset$, the Davis–Yin iterates $T_{\mathrm{DY}}^k(z_0)$ converge strongly to a unique
   fixed point $z^* \in \mathrm{Fix}(T_{\mathrm{DY}})$ and the shadow iterates
   $J_{\gamma B}(T_{\mathrm{DY}}^k(z_0))$ converge strongly to
   $J_{\gamma B}(z^*) \in \mathrm{zer}(A + B + \widehat{C})$.
4. **Base-case and boundary-sharpness theorems**: strong convergence of Picard iterates of the
   identity operator and non-convergence of Picard iterates of $x \mapsto -x$ from any nonzero
   initial point (demonstrating sharpness of $\alpha < 1$, since $x \mapsto -x$ is $1$-averaged).

## Main results

- `PaperLib.Optimization.MonotoneOperator.tendsto_krasnoselskiiMann_of_isAveragedOn`
- `PaperLib.Optimization.MonotoneOperator.tendsto_iterate_of_isAveraged`
- `PaperLib.Optimization.MonotoneOperator.tendsto_iterate_davisYinOp`
- `PaperLib.Optimization.MonotoneOperator.tendsto_resolvent_iterate_davisYinOp`
- `PaperLib.Optimization.MonotoneOperator.tendsto_iterate_id`
- `PaperLib.Optimization.MonotoneOperator.isAveragedOn_one_neg`
- `PaperLib.Optimization.MonotoneOperator.not_tendsto_iterate_neg_of_ne_zero`

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017, Ch. 5 (§5.2) and Ch. 26,
  ISBN 978-3-319-48310-8, doi:10.1007/978-3-319-48311-5.
* D. Davis and W. Yin, *A three-operator splitting scheme and its optimization applications*,
  Set-Valued and Variational Analysis **25** (2017), no. 4, 829–858.
* C. W. Groetsch, *A note on segmenting Mann iterates*, Journal of Mathematical Analysis and
  Applications **40** (1972), 369–372.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, Ch. 1 and Ch. 3,
  ISBN 0-07-054236-8.

## Tags

Krasnoselskii-Mann iteration, Davis-Yin splitting, averaged operator, fixed point, strong
convergence, monotone operator
-/

public section

open Filter Set Topology
open _root_.MonotoneOperator (IsMaximalMonotone davisYinOp
  exists_isFixedPt_davisYinOp_of_mem_zeroSet_opAdd isAveraged_davisYinOp_of_lt
  mem_zeroSet_opAdd_of_isFixedPt_davisYinOp ofFun opAdd resolvent zeroSet)
open _root_.Optimization (IsAveragedOn isAveragedOn_one_iff isAveragedOn_univ_of_isAveraged)

namespace PaperLib.Optimization.MonotoneOperator

private lemma tendsto_of_tendsto_toWeakSpace_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℕ → E} {xStar : E}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E xStar))) :
    Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨r, hr⟩ := hw.isBounded_range_of_toWeakSpace.subset_closedBall 0
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : E) r)
    (Eventually.of_forall fun k ↦ hr (mem_range_self k)) hw

private lemma tendsto_toWeakSpace_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {xStar : E} (hu : Tendsto u atTop (𝓝 xStar)) :
    Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E xStar)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
    (f.continuous.tendsto xStar).comp hu

/-- **Strong convergence of Krasnosel'skii–Mann iterations** on finite-dimensional real inner
product spaces: if $T : E \to E$ is $\alpha$-averaged on `Set.univ` ($\alpha \in (0, 1]$) with
nonempty fixed-point set and $\lambda_k \in [0, 1/\alpha]$ satisfies
$\sum_{k=0}^{\infty} \lambda_k (1 - \alpha \lambda_k) = \infty$, then the Krasnosel'skii–Mann
iterates `krasnoselskiiMann T lam x₀` converge strongly in norm to a unique fixed point
$x^* \in \mathrm{Fix}(T)$. -/
theorem tendsto_krasnoselskiiMann_of_isAveragedOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {α : ℝ} {T : E → E} (hT : IsAveragedOn α Set.univ T)
    (hfix : (Function.fixedPoints T).Nonempty) {lam : ℕ → ℝ}
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∀ k, lam k ≤ 1 / α)
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 - α * lam k))) (x₀ : E) :
    ∃! xStar : E, xStar ∈ Function.fixedPoints T ∧
      Tendsto (krasnoselskiiMann T lam x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hx_fix, hx_weak⟩, hx_uniq⟩ :=
    hT.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann hfix hlam0 hlam1 hdiv x₀
  refine ⟨xStar, ⟨hx_fix, tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak⟩, ?_⟩
  rintro y ⟨hy_fix, hy_strong⟩
  exact hx_uniq y ⟨hy_fix, tendsto_toWeakSpace_of_tendsto hy_strong⟩

private lemma krasnoselskiiMann_const_one_eq_iterate
    {E : Type*} [AddCommGroup E] [Module ℝ E] (T : E → E) (x₀ : E) (k : ℕ) :
    krasnoselskiiMann T (fun _ ↦ 1) x₀ k = T^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [krasnoselskiiMann_succ, ih, Function.iterate_succ_apply', sub_self, zero_smul, zero_add,
      one_smul]

/-- **Strong convergence of Picard iterations for averaged operators**: on a finite-dimensional
real inner product space $E$, if $T : E \to E$ is $\alpha$-averaged ($\alpha \in (0, 1)$) with
nonempty fixed-point set, then for every $x_0 \in E$ the iterates $T^k(x_0)$ converge strongly in
norm to a unique fixed point $x^* \in \mathrm{Fix}(T)$. -/
theorem tendsto_iterate_of_isAveraged
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {α : ℝ} {T : E → E} (hT : IsAveraged α T)
    (hfix : (Function.fixedPoints T).Nonempty) (x₀ : E) :
    ∃! xStar : E, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) := by
  have hT_on : IsAveragedOn α Set.univ T := isAveragedOn_univ_of_isAveraged hT
  obtain ⟨⟨hα0, hα1⟩, _⟩ := hT
  have hlam0 : ∀ _ : ℕ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hlam1 : ∀ _ : ℕ, (1 : ℝ) ≤ 1 / α := fun _ ↦ (le_div_iff₀ hα0).mpr (by linarith)
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (1 - α * 1)) := fun hsum ↦ by
    rw [summable_const_iff] at hsum
    linarith
  have hkm : krasnoselskiiMann T (fun _ ↦ 1) x₀ = fun k ↦ T^[k] x₀ :=
    funext (krasnoselskiiMann_const_one_eq_iterate T x₀)
  simpa only [hkm] using tendsto_krasnoselskiiMann_of_isAveragedOn hT_on hfix hlam0 hlam1 hdiv x₀

/-- **Strong convergence of Davis–Yin three-operator splitting**: on a finite-dimensional real
inner product space $E$, if $A, B : E \to \mathcal{P}(E)$ are maximally monotone, $C : E \to E$ is
$\beta$-cocoercive ($\beta > 0$), $0 < \gamma < 2\beta$, and
$\mathrm{zer}(A + B + \widehat{C}) \neq \emptyset$, then for every $z_0 \in E$ the iterates
$T_{\mathrm{DY}}^k(z_0)$ converge strongly in norm to a unique fixed point
$z^* \in \mathrm{Fix}(T_{\mathrm{DY}})$ satisfying
$J_{\gamma B}(z^*) \in \mathrm{zer}(A + B + \widehat{C})$. -/
theorem tendsto_iterate_davisYinOp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A B : E → Set E) (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (C : E → E) {β γ : ℝ} (hC : IsCocoercive β C) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 2 * β)
    (hz : (zeroSet (opAdd A (opAdd B (ofFun C)))).Nonempty) (z₀ : E) :
    ∃! zStar : E, zStar ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
      resolvent B γ zStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) ∧
      Tendsto (fun k ↦ (davisYinOp A B C γ)^[k] z₀) atTop (𝓝 zStar) := by
  have havg : IsAveraged (2 * β / (4 * β - γ)) (davisYinOp A B C γ) :=
    isAveraged_davisYinOp_of_lt hA hB hC hβ hγ0 hγ1
  have hfix : (Function.fixedPoints (davisYinOp A B C γ)).Nonempty := by
    obtain ⟨z, hzm⟩ := hz
    obtain ⟨zStar, hzStar, _⟩ := exists_isFixedPt_davisYinOp_of_mem_zeroSet_opAdd hA hB C hγ0 hzm
    exact ⟨zStar, hzStar⟩
  obtain ⟨zStar, ⟨hzStar_fix, hzStar_tendsto⟩, hzStar_uniq⟩ :=
    tendsto_iterate_of_isAveraged havg hfix z₀
  refine ⟨zStar, ⟨hzStar_fix,
    mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C hγ0 hzStar_fix, hzStar_tendsto⟩, ?_⟩
  rintro y ⟨hy_fix, _, hy_tendsto⟩
  exact hzStar_uniq y ⟨hy_fix, hy_tendsto⟩

/-- **Strong convergence of Davis–Yin shadow iterates**: when $B$ is maximally monotone and
$\gamma > 0$, any Davis–Yin sequence $T_{\mathrm{DY}}^k(z_0)$ converging strongly to $z^*$ has
shadow iterates $J_{\gamma B}(T_{\mathrm{DY}}^k(z_0))$ converging strongly in norm to
$J_{\gamma B}(z^*)$. -/
theorem tendsto_resolvent_iterate_davisYinOp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A B : E → Set E) (hB : IsMaximalMonotone B)
    (C : E → E) {γ : ℝ} (hγ0 : 0 < γ) (z₀ : E) {zStar : E}
    (hzStar : Tendsto (fun k ↦ (davisYinOp A B C γ)^[k] z₀) atTop (𝓝 zStar)) :
    Tendsto (fun k ↦ resolvent B γ ((davisYinOp A B C γ)^[k] z₀)) atTop
      (𝓝 (resolvent B γ zStar)) := by
  have hcont : Continuous (resolvent B γ) :=
    (hB.isFirmlyNonexpansive_resolvent hγ0).lipschitzWith_one.continuous
  exact (hcont.tendsto zStar).comp hzStar

/-- Base-case convergence for Picard iteration: the iterates of the identity operator on a
topological space converge trivially to the initial point $x_0$. -/
theorem tendsto_iterate_id
    {E : Type*} [TopologicalSpace E] (x₀ : E) :
    Tendsto (fun k ↦ (id : E → E)^[k] x₀) atTop (𝓝 x₀) := by
  simpa only [Function.iterate_id, id_eq] using tendsto_const_nhds

private lemma neg_iterate_even_and_odd {E : Type*} [AddGroup E] (x₀ : E) (k : ℕ) :
    (fun x : E ↦ -x)^[2 * k] x₀ = x₀ ∧ (fun x : E ↦ -x)^[2 * k + 1] x₀ = -x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heven : (fun x : E ↦ -x)^[2 * (k + 1)] x₀ = x₀ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', ih.2,
        neg_neg]
    refine ⟨heven, ?_⟩
    rw [Function.iterate_succ_apply', heven]

/-- The reflection $x \mapsto -x$ is $1$-averaged on `Set.univ` on any real inner product
space $E$. -/
theorem isAveragedOn_one_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsAveragedOn 1 Set.univ (fun x : E ↦ -x) :=
  isAveragedOn_one_iff.mpr fun x _ y _ ↦ by rw [neg_sub_neg, norm_sub_rev]

/-- Boundary sharpness of $\alpha < 1$ in `tendsto_iterate_of_isAveraged`: on any real normed
space $E$ (and in particular on any real inner product space, where $x \mapsto -x$ is $1$-averaged
by `isAveragedOn_one_neg`), for every $x_0 \neq 0$ the Picard sequence $((-1)^k x_0)_{k \ge 0}$
fails to converge. -/
theorem not_tendsto_iterate_neg_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ zStar : E, Tendsto (fun k ↦ (fun x : E ↦ -x)^[k] x₀) atTop (𝓝 zStar) := by
  rintro ⟨zStar, hconv⟩
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have heven : Tendsto (fun _ : ℕ ↦ x₀) atTop (𝓝 zStar) := by
    simpa only [Function.comp_def, fun k ↦ (neg_iterate_even_and_odd x₀ k).1] using hconv.comp h2k
  have hodd : Tendsto (fun _ : ℕ ↦ -x₀) atTop (𝓝 zStar) := by
    simpa only [Function.comp_def, fun k ↦ (neg_iterate_even_and_odd x₀ k).2] using hconv.comp h2k1
  have hzx : zStar = x₀ := tendsto_nhds_unique heven tendsto_const_nhds
  have hznx : zStar = -x₀ := tendsto_nhds_unique hodd tendsto_const_nhds
  have hx_neg : x₀ = -x₀ := hzx.symm.trans hznx
  have htwo : (2 : ℝ) • x₀ = 0 := by
    rw [two_smul]
    nth_rw 2 [hx_neg]
    rw [add_neg_cancel]
  exact hx₀ ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

end PaperLib.Optimization.MonotoneOperator
