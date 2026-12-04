module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Restricted Demiclosedness, Projection Convergence, Maingé Dichotomy, and Suzuki's Lemma

This module provides four reusable Hilbert-space and sequence-convergence tools extending
`PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive` and
`PaperLib.Optimization.GameTheory.VariationalInequality`:

1. **Restricted Browder demiclosedness on closed convex subsets**: if $C \subseteq H$ is closed and
   convex in a real inner product space and $S : H \to H$ is nonexpansive on $C$, then any weakly
   convergent sequence $(x_n) \subseteq C$ with $x_n \rightharpoonup x^*$ and $x_n - S(x_n) \to y$
   satisfies $x^* \in C$ and $x^* - S(x^*) = y$ (in particular, $I - S$ is demiclosed at $0$ on
   $C$).
2. **Martínez-Yanes–Xu projection convergence principle**: on a real Hilbert space, if $C$ is
   nonempty closed convex, $u = P_C(v)$, every weak subsequential limit of $(x_n)$ belongs to $C$,
   and $\|x_n - v\| \le \|u - v\|$ for all $n$, then $x_n \to u$ strongly.
3. **Maingé's ascent-index dichotomy**: any real sequence $(\Gamma_n)$ failing eventual
   antitonicity admits a monotone divergent index map $\tau : \mathbb{N} \to \mathbb{N}$ such
   that eventually $\tau(n) \le n$, $\Gamma_{\tau(n)} < \Gamma_{\tau(n)+1}$, and
   $\Gamma_n \le \Gamma_{\tau(n)+1}$.
4. **Suzuki's asymptotic-regularity lemma**: for bounded sequences $(x_n), (y_n)$ in a real inner
   product space linked by $x_{n+1} = \beta_n x_n + (1 - \beta_n) y_n$ with
   $\beta_n \in [a, b] \subset (0, 1)$ and $\limsup (\|y_{n+1} - y_n\| - \|x_{n+1} - x_n\|) \le 0$,
   one has $\|y_n - x_n\| \to 0$.

## Main declarations

- `MonotoneOperator.mem_of_tendsto_toWeakSpace_of_isClosed_convex`
- `MonotoneOperator.browder_demiclosed_on`, `MonotoneOperator.isFixedPt_of_tendsto_toWeakSpace_on`,
  `MonotoneOperator.isFixedPt_subtype_of_tendsto_toWeakSpace`
- `MonotoneOperator.tendsto_nearestPointProj_of_weakCluster_of_norm_le`,
  `MonotoneOperator.tendsto_hilbertProjection_of_weakCluster_of_norm_le`
- `MonotoneOperator.exists_monotone_tendsto_atTop_of_not_eventually_antitone`
- `MonotoneOperator.tendsto_sub_zero_of_convexCombo_limsup_le`
- `MonotoneOperator.demiclosed_on_unitBall_witness`,
  `MonotoneOperator.suzuki_sharpness_unbounded_witness`
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### Weak Closedness and Restricted Browder Demiclosedness -/

section RestrictedDemiclosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every closed convex subset $C \subseteq H$ of a real inner product space is sequentially
weakly closed. -/
theorem mem_of_tendsto_toWeakSpace_of_isClosed_convex {C : Set H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x : ℕ → H} {x_star : H}
    (hx_mem : ∀ᶠ n in atTop, x n ∈ C)
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_star))) :
    x_star ∈ C := by
  have hweak_closed : IsClosed (toWeakSpace ℝ H '' C) := by
    rw [← hC_closed.closure_eq, hC_conv.toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hmem_img : toWeakSpace ℝ H x_star ∈ toWeakSpace ℝ H '' C :=
    hweak_closed.mem_of_tendsto hx_weak (hx_mem.mono fun _ hn ↦ mem_image_of_mem _ hn)
  obtain ⟨z, hzC, hzx⟩ := hmem_img
  rwa [← (toWeakSpace ℝ H).injective hzx]

/-- **Restricted Browder demiclosedness**: if $C \subseteq H$ is closed and convex and
$S : H \to H$ is nonexpansive on $C$, then whenever $(x_n) \subseteq C$ converges weakly to $x^*$
and $x_n - S(x_n) \to y$ strongly, we have $x^* \in C$ and $x^* - S(x^*) = y$. -/
theorem browder_demiclosed_on {C : Set H} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {S : H → H} (hS : LipschitzOnWith 1 S C)
    {x : ℕ → H} (hx_mem : ∀ n, x n ∈ C) {x_star y : H}
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_star)))
    (hy : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 y)) :
    x_star ∈ C ∧ x_star - S x_star = y := by
  have hx_star_mem : x_star ∈ C :=
    mem_of_tendsto_toWeakSpace_of_isClosed_convex hC_closed hC_conv
      (Eventually.of_forall hx_mem) hx_weak
  refine ⟨hx_star_mem, ?_⟩
  let S' : H → H := fun u ↦ S u + y
  have hS'_lip : ∀ u ∈ C, ‖S' u - S' x_star‖ ≤ ‖u - x_star‖ := fun u hu ↦ by
    have hsub : S' u - S' x_star = S u - S x_star := by dsimp only [S']; abel
    rw [hsub, ← dist_eq_norm, ← dist_eq_norm]
    simpa using hS.dist_le_mul u hu x_star hx_star_mem
  let r : ℕ → H := fun n ↦ x n - S' (x n)
  have hr : Tendsto (fun n ↦ ‖r n‖) atTop (𝓝 0) := by
    have hr_sub : ∀ n, r n = (x n - S (x n)) - y := fun n ↦ by dsimp only [r, S']; abel
    simp_rw [hr_sub]
    simpa using (hy.sub (tendsto_const_nhds (x := y))).norm
  have hstep : ∀ n : ℕ,
      ‖x_star - S' x_star‖ ^ 2 ≤
        ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - x_star‖ - 2 * ⟪x n - x_star, x_star - S' x_star⟫_ℝ := by
    intro n
    have h1 : x n - S' x_star = r n + (S' (x n) - S' x_star) := by dsimp only [r]; abel
    have hupper : ‖x n - S' x_star‖ ^ 2 ≤
        ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - x_star‖ + ‖x n - x_star‖ ^ 2 := by
      rw [h1, norm_add_sq_real]
      have hlip_n := hS'_lip (x n) (hx_mem n)
      have hcs : ⟪r n, S' (x n) - S' x_star⟫_ℝ ≤ ‖r n‖ * ‖x n - x_star‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hlip_n (norm_nonneg _))
      have hnsq : ‖S' (x n) - S' x_star‖ ^ 2 ≤ ‖x n - x_star‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlip_n 2
      linarith
    have h2 : x n - S' x_star = (x n - x_star) + (x_star - S' x_star) := by abel
    have hlower : ‖x n - S' x_star‖ ^ 2 =
        ‖x n - x_star‖ ^ 2 + 2 * ⟪x n - x_star, x_star - S' x_star⟫_ℝ +
          ‖x_star - S' x_star‖ ^ 2 := by
      rw [h2, norm_add_sq_real]
    linarith
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hx_weak.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 B + ‖x_star‖
  have hbound : ∀ n : ℕ, ‖x n - x_star‖ ≤ M := fun n ↦ by
    calc ‖x n - x_star‖ ≤ ‖x n‖ + ‖x_star‖ := norm_sub_le (x n) x_star
      _ ≤ B + ‖x_star‖ := add_le_add_left (hB (x n) (mem_range_self n)) _
      _ ≤ M := add_le_add_left (le_max_right 0 B) _
  have hinner : Tendsto (fun n ↦ ⟪x n - x_star, x_star - S' x_star⟫_ℝ) atTop (𝓝 0) := by
    let f : StrongDual ℝ H := innerSL ℝ (x_star - S' x_star)
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) f
    have hsub : Tendsto (fun n ↦ f (x n) - f x_star) atTop (𝓝 0) := by
      simpa using hf.sub (tendsto_const_nhds (x := f x_star))
    refine hsub.congr fun n ↦ ?_
    change ⟪x_star - S' x_star, x n⟫_ℝ - ⟪x_star - S' x_star, x_star⟫_ℝ =
      ⟪x n - x_star, x_star - S' x_star⟫_ℝ
    rw [← inner_sub_right, real_inner_comm]
  have hprod : Tendsto (fun n ↦ 2 * ‖r n‖ * ‖x n - x_star‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun n ↦ 2 * ‖r n‖ * M) (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (hbound n) (by positivity))
      (by simpa using (hr.const_mul 2).mul_const M)
  have hrhs : Tendsto
      (fun n ↦ ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - x_star‖ - 2 * ⟪x n - x_star, x_star - S' x_star⟫_ℝ)
      atTop (𝓝 0) := by
    simpa using ((hr.pow 2).add hprod).sub (hinner.const_mul 2)
  have hsq_le : ‖x_star - S' x_star‖ ^ 2 ≤ 0 := ge_of_tendsto hrhs (Eventually.of_forall hstep)
  have hzero : x_star - S' x_star = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x_star - S' x_star)])
  dsimp only [S'] at hzero
  exact eq_of_sub_eq_zero (by rw [← sub_sub] at hzero; exact hzero)

/-- Fixed-point form of restricted Browder demiclosedness on closed convex $C \subseteq H$. -/
theorem isFixedPt_of_tendsto_toWeakSpace_on {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {S : H → H} (hS : LipschitzOnWith 1 S C)
    {x : ℕ → H} (hx_mem : ∀ n, x n ∈ C) {x_star : H}
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_star)))
    (hres : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 0)) :
    x_star ∈ C ∧ Function.IsFixedPt S x_star := by
  obtain ⟨hxC, hdiff⟩ := browder_demiclosed_on hC_closed hC_conv hS hx_mem hx_weak hres
  exact ⟨hxC, (sub_eq_zero.mp hdiff).symm⟩

/-- Subtype form of restricted Browder demiclosedness for a nonexpansive self-map $S : C \to C$
on a closed convex subset $C \subseteq H$. -/
theorem isFixedPt_subtype_of_tendsto_toWeakSpace {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {S : C → C} (hS : LipschitzWith 1 S) {x : ℕ → C} {x_star : H}
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n).1) atTop (𝓝 (toWeakSpace ℝ H x_star)))
    (hres : Tendsto (fun n ↦ (x n).1 - (S (x n)).1) atTop (𝓝 0)) :
    ∃ hx : x_star ∈ C, S ⟨x_star, hx⟩ = ⟨x_star, hx⟩ := by
  classical
  let S_ext : H → H := fun u ↦ if hu : u ∈ C then (S ⟨u, hu⟩).1 else u
  have hlip : LipschitzOnWith 1 S_ext C := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    simp only [S_ext, hu, hv, ↓reduceDIte, NNReal.coe_one, one_mul]
    simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using hS.dist_le_mul ⟨u, hu⟩ ⟨v, hv⟩
  have hx_mem : ∀ n, (x n).1 ∈ C := fun n ↦ (x n).2
  have hres' : Tendsto (fun n ↦ (x n).1 - S_ext (x n).1) atTop (𝓝 0) :=
    hres.congr fun n ↦ by simp [S_ext, (x n).2]
  obtain ⟨hxC, hfix⟩ :=
    isFixedPt_of_tendsto_toWeakSpace_on hC_closed hC_conv hlip hx_mem hx_weak hres'
  refine ⟨hxC, Subtype.ext ?_⟩
  have heq : S_ext x_star = x_star := hfix.eq
  simpa only [S_ext, hxC, ↓reduceDIte] using heq

end RestrictedDemiclosed

/-! ### Martínez-Yanes–Xu Projection Convergence Principle -/

section MartinezYanesXu

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma surjective_inclusionInDoubleDual_proj :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x = (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

/-- **Martínez-Yanes–Xu strong convergence principle**: let $C \subseteq H$ be a nonempty closed
convex subset of a real Hilbert space, let $v \in H$, and let $u = P_C(v)$. If every weak
subsequential cluster point of $(x_n)$ belongs to $C$ and $\|x_n - v\| \le \|u - v\|$ for all $n$,
then $(x_n)$ converges strongly to $u$. -/
theorem tendsto_nearestPointProj_of_weakCluster_of_norm_le {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (v : H) {x : ℕ → H}
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ q : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H q)) → q ∈ C)
    (hnorm : ∀ n, ‖x n - v‖ ≤ ‖Metric.nearestPointProj C v - v‖) :
    Tendsto x atTop (𝓝 (Metric.nearestPointProj C v)) := by
  set u : H := Metric.nearestPointProj C v
  have hunp : v ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have hu_mem : u ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hu_vi : ∀ y ∈ C, ⟪v - u, y - u⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv v).2
  have hbdd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖u - v‖ + ‖v‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc ‖x n‖ = ‖(x n - v) + v‖ := by abel_nf
      _ ≤ ‖x n - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖u - v‖ + ‖v‖ := add_le_add_left (hnorm n) _
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_proj hbdd
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨q, τ, hτ, hq_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
    (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
  have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
  have hq_mem : q ∈ C := hcluster (fun k ↦ ν (σ (τ k))) hψ q hq_weak
  have hq_norm_ge : ‖u - v‖ ≤ ‖q - v‖ := by
    have h1 : ⟪v - u, q - u⟫_ℝ ≤ 0 := hu_vi q hq_mem
    have hid : ‖q - v‖ ^ 2 = ‖q - u‖ ^ 2 + 2 * ⟪q - u, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
      have hsub : q - v = (q - u) + (u - v) := by abel
      rw [hsub, norm_add_sq_real]
    have hinner_nn : 0 ≤ ⟪q - u, u - v⟫_ℝ := by
      rw [real_inner_comm, show u - v = -(v - u) by abel, inner_neg_left]
      linarith
    have hsq : ‖u - v‖ ^ 2 ≤ ‖q - v‖ ^ 2 := by nlinarith [sq_nonneg ‖q - u‖]
    nlinarith [norm_nonneg (u - v), norm_nonneg (q - v)]
  have hinner_zero : Tendsto (fun k ↦ ⟪x (ν (σ (τ k))) - q, q - v⟫_ℝ) atTop (𝓝 0) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq_weak)
      (innerSL ℝ (q - v))
    have hsub := heval.sub_const ⟪q - v, q⟫_ℝ
    simp only [innerSL_apply_apply, sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [← inner_sub_right, real_inner_comm]
  have hdiff_sq_zero : Tendsto (fun k ↦ ‖x (ν (σ (τ k))) - q‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun k ↦ ?_) (by simpa using hinner_zero.const_mul (-2))
    have hexp : ‖x (ν (σ (τ k))) - v‖ ^ 2 =
        ‖x (ν (σ (τ k))) - q‖ ^ 2 + 2 * ⟪x (ν (σ (τ k))) - q, q - v⟫_ℝ + ‖q - v‖ ^ 2 := by
      have hsub : x (ν (σ (τ k))) - v = (x (ν (σ (τ k))) - q) + (q - v) := by abel
      rw [hsub, norm_add_sq_real]
    have hxn_sq : ‖x (ν (σ (τ k))) - v‖ ^ 2 ≤ ‖q - v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm _) 2).trans
        (pow_le_pow_left₀ (norm_nonneg _) hq_norm_ge 2)
    linarith
  have hstrong_q : Tendsto (fun k ↦ x (ν (σ (τ k)))) atTop (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdiff_sq_zero
  have hq_norm_le : ‖q - v‖ ≤ ‖u - v‖ := by
    have hcont : Tendsto (fun k ↦ ‖x (ν (σ (τ k))) - v‖) atTop (𝓝 ‖q - v‖) :=
      (hstrong_q.sub tendsto_const_nhds).norm
    exact le_of_tendsto hcont (Eventually.of_forall fun k ↦ hnorm _)
  have hqu : q = u := by
    have h1 : ⟪v - u, q - u⟫_ℝ ≤ 0 := hu_vi q hq_mem
    have hid : ‖q - v‖ ^ 2 = ‖q - u‖ ^ 2 + 2 * ⟪q - u, u - v⟫_ℝ + ‖u - v‖ ^ 2 := by
      have hsub : q - v = (q - u) + (u - v) := by abel
      rw [hsub, norm_add_sq_real]
    have hinner_nn : 0 ≤ ⟪q - u, u - v⟫_ℝ := by
      rw [real_inner_comm, show u - v = -(v - u) by abel, inner_neg_left]
      linarith
    have hsq0 : ‖q - u‖ ^ 2 ≤ 0 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hq_norm_le 2]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (q - u)]))
  exact ⟨fun k ↦ σ (τ k), hqu ▸ hstrong_q⟩

/-- `GameTheory.hilbertProjection` form of the Martínez-Yanes–Xu strong convergence principle. -/
theorem tendsto_hilbertProjection_of_weakCluster_of_norm_le {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (v : H) {x : ℕ → H}
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ q : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H q)) → q ∈ C)
    (hnorm : ∀ n,
      ‖x n - v‖ ≤ ‖GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv v - v‖) :
    Tendsto x atTop (𝓝 (GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv v)) := by
  have heq : GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv v =
      Metric.nearestPointProj C v := by
    symm
    refine (GameTheory.eq_hilbertProjection_iff hC_ne hC_closed.isComplete hC_conv).mpr ?_
    exact VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv v
  rw [heq] at hnorm ⊢
  exact tendsto_nearestPointProj_of_weakCluster_of_norm_le hC_ne hC_closed hC_conv v hcluster hnorm

end MartinezYanesXu

/-! ### Maingé's Ascent-Index Dichotomy and Suzuki's Regularity Lemma -/

section IterativeLemmas

/-- **Maingé's ascent-index dichotomy lemma**: if a real sequence `Γ : ℕ → ℝ` is not eventually
nonincreasing (`∃ᶠ n in atTop, Γ n < Γ (n + 1)`), then there exist a threshold `n₀ : ℕ` and a
monotone divergent index map `τ : ℕ → ℕ` such that for all `n ≥ n₀`, `τ n ≤ n`,
`Γ (τ n) < Γ (τ n + 1)`, and `Γ n ≤ Γ (τ n + 1)`. -/
theorem exists_monotone_tendsto_atTop_of_not_eventually_antitone {Γ : ℕ → ℝ}
    (hfreq : ∃ᶠ n in atTop, Γ n < Γ (n + 1)) :
    ∃ (n₀ : ℕ) (τ : ℕ → ℕ), Monotone τ ∧ Tendsto τ atTop atTop ∧
      (∀ n ≥ n₀, τ n ≤ n) ∧ (∀ n ≥ n₀, Γ (τ n) < Γ (τ n + 1)) ∧
      (∀ n ≥ n₀, Γ n ≤ Γ (τ n + 1)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := (frequently_atTop.mp hfreq) 0
  let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter fun k ↦ Γ k < Γ (k + 1)
  have hS_ne : ∀ n ≥ n₀, (S n).Nonempty := fun n hn ↦
    ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hn₀.2⟩⟩
  let τ : ℕ → ℕ := fun n ↦ if h : (S n).Nonempty then (S n).max' h else 0
  have hτ_mem : ∀ n ≥ n₀, τ n ∈ S n := fun n hn ↦ by
    simp only [τ, hS_ne n hn, ↓reduceDIte]
    exact Finset.max'_mem (S n) (hS_ne n hn)
  have hτ_le : ∀ n ≥ n₀, τ n ≤ n := fun n hn ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hτ_mem n hn)).1)
  have hτ_lt : ∀ n ≥ n₀, Γ (τ n) < Γ (τ n + 1) := fun n hn ↦
    (Finset.mem_filter.mp (hτ_mem n hn)).2
  have hτ_mono : Monotone τ := by
    intro m n hmn
    by_cases hm : (S m).Nonempty
    · have hsub : S m ⊆ S n := Finset.filter_subset_filter _
        (Finset.range_mono (Nat.add_le_add_right hmn 1))
      have hn : (S n).Nonempty := hm.mono hsub
      simp only [τ, hm, hn, ↓reduceDIte]
      exact Finset.le_max' (S n) _ (hsub (Finset.max'_mem (S m) hm))
    · simp only [τ, hm, ↓reduceDIte]
      exact Nat.zero_le _
  have hτ_top : Tendsto τ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨k, hkM, hk_lt⟩ := (frequently_atTop.mp hfreq) (max M n₀)
    refine ⟨k, fun n hkn ↦ ?_⟩
    have hn_ge : n ≥ n₀ := le_trans (le_max_right M n₀) (le_trans hkM hkn)
    have hk_mem : k ∈ S n := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hk_lt⟩
    have hkle : k ≤ τ n := by
      simp only [τ, hS_ne n hn_ge, ↓reduceDIte]
      exact Finset.le_max' (S n) k hk_mem
    exact le_trans (le_trans (le_max_left M n₀) hkM) hkle
  have hΓ_le : ∀ n ≥ n₀, Γ n ≤ Γ (τ n + 1) := fun n hn ↦ by
    have hdesc : ∀ d : ℕ, τ n + 1 + d ≤ n → Γ (τ n + 1 + d) ≤ Γ (τ n + 1) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hprev : Γ (τ n + 1 + d) ≤ Γ (τ n + 1) := ih (by omega)
        have hstep_not : ¬ Γ (τ n + 1 + d) < Γ (τ n + 1 + d + 1) := fun hbad ↦ by
          have hmem : τ n + 1 + d ∈ S n := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hbad⟩
          have hle : τ n + 1 + d ≤ τ n := by
            have hmax : τ n = (S n).max' (hS_ne n hn) := by
              simp only [τ, hS_ne n hn, ↓reduceDIte]
            have hmem_le : τ n + 1 + d ≤ (S n).max' (hS_ne n hn) := Finset.le_max' (S n) _ hmem
            linarith only [hmax, hmem_le]
          omega
        rw [← Nat.add_assoc]
        linarith only [hprev, not_lt.mp hstep_not]
    have hτn := hτ_le n hn
    rcases eq_or_lt_of_le hτn with heq | hlt
    · calc Γ n = Γ (τ n) := by rw [heq]
        _ ≤ Γ (τ n + 1) := (hτ_lt n hn).le
    · have := hdesc (n - (τ n + 1)) (by omega)
      rwa [show τ n + 1 + (n - (τ n + 1)) = n by omega] at this
  exact ⟨n₀, τ, hτ_mono, hτ_top, hτ_le, hτ_lt, hΓ_le⟩

/-- **Suzuki's asymptotic-regularity lemma** in real inner product spaces: if $(x_n), (y_n)$ are
bounded sequences in $H$ with $x_{n+1} = \beta_n x_n + (1 - \beta_n) y_n$,
$\beta_n \in [a, b] \subset (0, 1)$ eventually, and
$\|y_{n+1} - y_n\| - \|x_{n+1} - x_n\| \le \varepsilon$ eventually for every $\varepsilon > 0$,
then $\|y_n - x_n\| \to 0$. -/
theorem tendsto_sub_zero_of_convexCombo_limsup_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : ℕ → H} {β : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : b < 1)
    (hβ : ∀ᶠ n in atTop, a ≤ β n ∧ β n ≤ b)
    (hx_bd : Bornology.IsBounded (Set.range x)) (hy_bd : Bornology.IsBounded (Set.range y))
    (hrec : ∀ n, x (n + 1) = β n • x n + (1 - β n) • y n)
    (hdiff : ∀ ε > 0, ∀ᶠ n in atTop, ‖y (n + 1) - y n‖ - ‖x (n + 1) - x n‖ ≤ ε) :
    Tendsto (fun n ↦ ‖y n - x n‖) atTop (𝓝 0) := by
  let d : ℕ → H := fun n ↦ y n - x n
  have hd_bd : ∃ D > 0, ∀ n, ‖d n‖ ≤ D := by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx_bd
    obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy_bd
    refine ⟨max 1 (Cx + Cy), by positivity, fun n ↦ ?_⟩
    have h1 : ‖y n‖ ≤ Cy := hCy (y n) (mem_range_self n)
    have h2 : ‖x n‖ ≤ Cx := hCx (x n) (mem_range_self n)
    exact ((norm_sub_le (y n) (x n)).trans (by linarith only [h1, h2])).trans
      (le_max_right 1 (Cx + Cy))
  obtain ⟨D, hD_pos, hD⟩ := hd_bd
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx_bd
  let M' : ℝ := max 1 M
  have hM'_pos : 0 < M' := lt_max_of_lt_left zero_lt_one
  have hx_le_M' : ∀ n, ‖x n‖ ≤ M' := fun n ↦ (hM (x n) (mem_range_self n)).trans (le_max_right 1 M)
  have hxdiff : ∀ n, x (n + 1) - x n = (1 - β n) • d n := fun n ↦ by
    dsimp only [d]; rw [hrec n]; module
  have hdsucc : ∀ n, d (n + 1) = (y (n + 1) - y n) + β n • d n := fun n ↦ by
    dsimp only [d]; rw [hrec n]; module
  have h_limsup_zero : limsup (fun n ↦ ‖d n‖) atTop ≤ 0 := by
    by_contra hpos_lt
    push Not at hpos_lt
    set s : ℝ := limsup (fun n ↦ ‖d n‖) atTop
    have hs_pos : 0 < s := hpos_lt
    have h1b_pos : 0 < 1 - b := sub_pos.mpr hb
    let K : ℕ := Nat.ceil (4 * M' / ((1 - b) * s)) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hK_gt : (4 : ℝ) * M' < (K : ℝ) * (1 - b) * s := by
      have hceil := Nat.le_ceil (4 * M' / ((1 - b) * s))
      have hlt : 4 * M' / ((1 - b) * s) < (K : ℝ) := by
        dsimp only [K]; push_cast; linarith only [hceil]
      calc (4 : ℝ) * M' = (4 * M' / ((1 - b) * s)) * ((1 - b) * s) := by
            field_simp [h1b_pos.ne', hs_pos.ne']
        _ < (K : ℝ) * ((1 - b) * s) := mul_lt_mul_of_pos_right hlt (mul_pos h1b_pos hs_pos)
        _ = (K : ℝ) * (1 - b) * s := by ring
    let rhs_sq : ℝ := a * (s / (4 * (K : ℝ))) ^ 2
    have hrhs_sq_pos : 0 < rhs_sq := by positivity
    let θ : ℝ := min (s / 8) (rhs_sq / (4 * (2 * s + 1)))
    have hθ_pos : 0 < θ := by positivity
    have hθ_le_s : θ ≤ s / 8 := min_le_left _ _
    have hθ_rhs : (2 * s + 1) * θ ≤ rhs_sq / 4 := by
      have hle : θ ≤ rhs_sq / (4 * (2 * s + 1)) := min_le_right _ _
      calc (2 * s + 1) * θ ≤ (2 * s + 1) * (rhs_sq / (4 * (2 * s + 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = rhs_sq / 4 := by field_simp
    let δ : ℝ := min 1 (min (θ / ((K : ℝ) + 1))
      (min (rhs_sq / (4 * (2 * s + 1))) (rhs_sq * (1 - b) / (4 * (K : ℝ) * (2 * D + 1)))))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_1 : δ ≤ 1 := min_le_left _ _
    have hKδ : (K : ℝ) * δ ≤ θ := by
      have hle : δ ≤ θ / ((K : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have hkle : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
      calc (K : ℝ) * δ ≤ ((K : ℝ) + 1) * (θ / ((K : ℝ) + 1)) :=
            mul_le_mul hkle hle hδ_pos.le (by positivity)
        _ = θ := by field_simp
    have hδ_s : (2 * s + 1) * δ ≤ rhs_sq / 4 := by
      have hle : δ ≤ rhs_sq / (4 * (2 * s + 1)) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      calc (2 * s + 1) * δ ≤ (2 * s + 1) * (rhs_sq / (4 * (2 * s + 1))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = rhs_sq / 4 := by field_simp
    have hδ_D : (K : ℝ) * ((2 * D + 1) / (1 - b) * δ) ≤ rhs_sq / 4 := by
      have hle : δ ≤ rhs_sq * (1 - b) / (4 * (K : ℝ) * (2 * D + 1)) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      calc (K : ℝ) * ((2 * D + 1) / (1 - b) * δ)
          ≤ (K : ℝ) * ((2 * D + 1) / (1 - b) * (rhs_sq * (1 - b) / (4 * (K : ℝ) * (2 * D + 1)))) :=
            by gcongr
        _ = rhs_sq / 4 := by
            field_simp [h1b_pos.ne', (Nat.cast_pos.mpr hK_pos).ne']
    have hbd_limsup : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖d n‖) :=
      isBoundedUnder_of ⟨D, hD⟩
    have hev_s : ∀ᶠ n in atTop, ‖d n‖ ≤ s + δ :=
      (eventually_lt_of_limsup_lt (lt_add_of_pos_right s hδ_pos) hbd_limsup).mono fun _ h ↦ h.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hβ.and ((hdiff δ hδ_pos).and hev_s))
    have hfreq_s : ∃ᶠ m in atTop, s - θ < ‖d m‖ :=
      frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun _ ↦ norm_nonneg _)) (by linarith only [hθ_pos])
    obtain ⟨m, hm_ge, hm_gt⟩ := (frequently_atTop.mp hfreq_s) (N + K)
    let n : ℕ := m - K
    have hn_ge_N : N ≤ n := by omega
    have hnK_eq : n + K = m := by omega
    have hstep_norm : ∀ j ≥ N, ‖d (j + 1)‖ ≤ ‖d j‖ + δ := fun j hj ↦ by
      have hj_β := (hN j hj).1
      have hj_diff := (hN j hj).2.1
      have hxd : ‖x (j + 1) - x j‖ = (1 - β j) * ‖d j‖ := by
        rw [hxdiff j, norm_smul, Real.norm_of_nonneg (by linarith only [hj_β.2, hb])]
      calc ‖d (j + 1)‖ = ‖(y (j + 1) - y j) + β j • d j‖ := by rw [hdsucc j]
        _ ≤ ‖y (j + 1) - y j‖ + ‖β j • d j‖ := norm_add_le _ _
        _ = ‖y (j + 1) - y j‖ + β j * ‖d j‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [hj_β.1, ha])]
        _ ≤ ((1 - β j) * ‖d j‖ + δ) + β j * ‖d j‖ := by linarith only [hj_diff, hxd]
        _ = ‖d j‖ + δ := by ring
    have hmulti : ∀ k t : ℕ, N ≤ k → ‖d (k + t)‖ ≤ ‖d k‖ + (t : ℝ) * δ := fun k t hk ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hstep_norm (k + t) (by omega)
        have h1 : ‖d (k + (t + 1))‖ ≤ ‖d (k + t)‖ + δ := by
          simpa only [Nat.add_assoc] using hstep
        push_cast
        linarith only [ih, h1]
    have hdn_gt : s - 2 * θ < ‖d n‖ := by
      have hm_le := hmulti n K hn_ge_N
      rw [hnK_eq] at hm_le
      linarith only [hm_gt, hm_le, hKδ]
    have hstep_sq : ∀ k ≥ N,
        a * ‖d (k + 1) - d k‖ ^ 2 ≤
          ‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2 + (2 * D + 1) / (1 - b) * δ := fun k hk ↦ by
      have hk_β := (hN k hk).1
      have hk_diff := (hN k hk).2.1
      have h1m_pos : 0 < 1 - β k := by linarith only [hk_β.2, hb]
      have h1m_le : 1 - b ≤ 1 - β k := by linarith only [hk_β.2]
      have h1m_le1 : 1 - β k ≤ 1 := by linarith only [hk_β.1, ha]
      have hy_eq : y (k + 1) - y k = (1 - β k) • d (k + 1) + β k • (d (k + 1) - d k) := by
        rw [hdsucc k]; module
      have hy_sq : ‖y (k + 1) - y k‖ ^ 2 =
          (1 - β k) * ‖d (k + 1)‖ ^ 2 + β k * ‖d (k + 1) - d k‖ ^ 2 -
            β k * (1 - β k) * ‖d k‖ ^ 2 := by
        rw [hy_eq, norm_one_sub_smul_add_smul_sq,
          show d (k + 1) - (d (k + 1) - d k) = d k by abel]
      have hy_upper : ‖y (k + 1) - y k‖ ≤ (1 - β k) * ‖d k‖ + δ := by
        rw [hxdiff k, norm_smul, Real.norm_of_nonneg h1m_pos.le] at hk_diff
        linarith only [hk_diff]
      have hy_upper_sq : ‖y (k + 1) - y k‖ ^ 2 ≤ ((1 - β k) * ‖d k‖ + δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_upper 2
      have hβ_diff_sq :
          β k * ‖d (k + 1) - d k‖ ^ 2 ≤
            (1 - β k) * (‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2) +
              (2 * (1 - β k) * ‖d k‖ + δ) * δ := by
        nlinarith only [hy_sq, hy_upper_sq]
      have hdiv_step :
          β k / (1 - β k) * ‖d (k + 1) - d k‖ ^ 2 ≤
            ‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2 + (2 * ‖d k‖ + δ / (1 - β k)) * δ := by
        have hmul := mul_le_mul_of_nonneg_left hβ_diff_sq (inv_nonneg.mpr h1m_pos.le)
        calc β k / (1 - β k) * ‖d (k + 1) - d k‖ ^ 2
            = (1 - β k)⁻¹ * (β k * ‖d (k + 1) - d k‖ ^ 2) := by ring
          _ ≤ (1 - β k)⁻¹ * ((1 - β k) * (‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2) +
                (2 * (1 - β k) * ‖d k‖ + δ) * δ) := hmul
          _ = ‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2 + (2 * ‖d k‖ + δ / (1 - β k)) * δ := by
              field_simp [h1m_pos.ne']
      have hcoef_le : a ≤ β k / (1 - β k) := by
        rw [le_div_iff₀ h1m_pos]
        nlinarith only [hk_β.1, h1m_le1, ha]
      have herr_le : (2 * ‖d k‖ + δ / (1 - β k)) * δ ≤ (2 * D + 1) / (1 - b) * δ := by
        have h1b_le1 : 1 - b ≤ 1 := by linarith only [h1m_le, h1m_le1]
        have h2D : 2 * ‖d k‖ ≤ 2 * D / (1 - b) := by
          rw [le_div_iff₀ h1b_pos]
          nlinarith only [hD k, h1b_le1, norm_nonneg (d k)]
        have hδ1b : δ / (1 - β k) ≤ 1 / (1 - b) := by
          calc δ / (1 - β k) ≤ 1 / (1 - β k) := by gcongr
            _ ≤ 1 / (1 - b) := by gcongr
        have hsum_err : 2 * ‖d k‖ + δ / (1 - β k) ≤ (2 * D + 1) / (1 - b) := by
          rw [add_div]; linarith only [h2D, hδ1b]
        exact mul_le_mul_of_nonneg_right hsum_err hδ_pos.le
      calc a * ‖d (k + 1) - d k‖ ^ 2
          ≤ β k / (1 - β k) * ‖d (k + 1) - d k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
        _ ≤ ‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2 + (2 * ‖d k‖ + δ / (1 - β k)) * δ := hdiv_step
        _ ≤ ‖d k‖ ^ 2 - ‖d (k + 1)‖ ^ 2 + (2 * D + 1) / (1 - b) * δ := by
            linarith only [herr_le]
    have hsum_sq :
        ∑ j ∈ Finset.range K, ‖d (n + j + 1) - d (n + j)‖ ^ 2 ≤ (s / (4 * (K : ℝ))) ^ 2 := by
      have htel :
          a * ∑ j ∈ Finset.range K, ‖d (n + j + 1) - d (n + j)‖ ^ 2 ≤
            (‖d n‖ ^ 2 - ‖d (n + K)‖ ^ 2) + (K : ℝ) * ((2 * D + 1) / (1 - b) * δ) := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ Finset.range K, a * ‖d (n + j + 1) - d (n + j)‖ ^ 2
            ≤ ∑ j ∈ Finset.range K,
                (‖d (n + j)‖ ^ 2 - ‖d (n + j + 1)‖ ^ 2 + (2 * D + 1) / (1 - b) * δ) := by
              refine Finset.sum_le_sum fun j _ ↦ hstep_sq (n + j) (by omega)
          _ = (∑ j ∈ Finset.range K, (‖d (n + j)‖ ^ 2 - ‖d (n + (j + 1))‖ ^ 2)) +
                ∑ _ ∈ Finset.range K, ((2 * D + 1) / (1 - b) * δ) := by
              simp_rw [Finset.sum_add_distrib, Nat.add_assoc]
          _ = (‖d n‖ ^ 2 - ‖d (n + K)‖ ^ 2) + (K : ℝ) * ((2 * D + 1) / (1 - b) * δ) := by
              rw [Finset.sum_range_sub' (fun j ↦ ‖d (n + j)‖ ^ 2) K, add_zero,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdn_le : ‖d n‖ ≤ s + δ := (hN n hn_ge_N).2.2
      have hdm_ge : s - θ < ‖d (n + K)‖ := hnK_eq ▸ hm_gt
      have hdm_nonneg : 0 ≤ s - θ := by linarith only [hθ_le_s, hs_pos]
      have hdiff_sq : ‖d n‖ ^ 2 - ‖d (n + K)‖ ^ 2 ≤ rhs_sq / 2 := by
        have h1 : ‖d n‖ ^ 2 ≤ (s + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdn_le 2
        have h2 : (s - θ) ^ 2 ≤ ‖d (n + K)‖ ^ 2 := pow_le_pow_left₀ hdm_nonneg hdm_ge.le 2
        have h3 : (s + δ) ^ 2 - (s - θ) ^ 2 ≤ (2 * s + 1) * δ + (2 * s + 1) * θ := by
          nlinarith only [sq_nonneg θ, hδ_le_1, hδ_pos, hθ_pos]
        linarith only [h1, h2, h3, hθ_rhs, hδ_s]
      have htot : a * ∑ j ∈ Finset.range K, ‖d (n + j + 1) - d (n + j)‖ ^ 2 ≤ rhs_sq := by
        linarith only [htel, hdiff_sq, hδ_D, hrhs_sq_pos]
      exact le_of_mul_le_mul_left htot ha
    have hstep_le : ∀ j ∈ Finset.range K, ‖d (n + j + 1) - d (n + j)‖ ≤ s / (4 * (K : ℝ)) := by
      intro j hj
      have hsq_j : ‖d (n + j + 1) - d (n + j)‖ ^ 2 ≤ (s / (4 * (K : ℝ))) ^ 2 :=
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖d (n + i + 1) - d (n + i)‖) hj).trans hsum_sq
      nlinarith only [hsq_j, norm_nonneg (d (n + j + 1) - d (n + j)),
        show (0 : ℝ) ≤ s / (4 * (K : ℝ)) by positivity]
    have hdev : ∀ j ≤ K, ‖d (n + j) - d n‖ ≤ s / 4 := fun j hj ↦ by
      have htel : d (n + j) - d n = ∑ i ∈ Finset.range j, (d (n + i + 1) - d (n + i)) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ← ih (by omega), ← Nat.add_assoc]
          abel
      rw [htel]
      calc ‖∑ i ∈ Finset.range j, (d (n + i + 1) - d (n + i))‖
          ≤ ∑ i ∈ Finset.range j, ‖d (n + i + 1) - d (n + i)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range j, (s / (4 * (K : ℝ))) :=
            Finset.sum_le_sum fun i hi ↦ hstep_le i (Finset.mem_range.mpr
              (lt_of_lt_of_le (Finset.mem_range.mp hi) hj))
        _ = (j : ℝ) * (s / (4 * (K : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (s / (4 * (K : ℝ))) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
        _ = s / 4 := by field_simp [(Nat.cast_pos.mpr hK_pos).ne']
    let S_wt : ℝ := ∑ j ∈ Finset.range K, (1 - β (n + j))
    have hwt_ge : (K : ℝ) * (1 - b) ≤ S_wt := by
      calc (K : ℝ) * (1 - b) = ∑ _ ∈ Finset.range K, (1 - b) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ S_wt := Finset.sum_le_sum fun j _ ↦ by linarith only [(hN (n + j) (by omega)).1.2]
    have hS_pos : 0 < S_wt := lt_of_lt_of_le (by positivity) hwt_ge
    have hx_split : x (n + K) - x n =
        S_wt • d n + ∑ j ∈ Finset.range K, (1 - β (n + j)) • (d (n + j) - d n) := by
      have htel : x (n + K) - x n = ∑ j ∈ Finset.range K, (x (n + j + 1) - x (n + j)) := by
        simpa [Nat.add_assoc] using (Finset.sum_range_sub (fun j ↦ x (n + j)) K).symm
      rw [htel]
      have hterm : ∀ j ∈ Finset.range K,
          x (n + j + 1) - x (n + j) = (1 - β (n + j)) • d n + (1 - β (n + j)) • (d (n + j) - d n) :=
        fun j _ ↦ by rw [hxdiff (n + j), ← smul_add, add_sub_cancel]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
    have herr_norm : ‖∑ j ∈ Finset.range K, (1 - β (n + j)) • (d (n + j) - d n)‖ ≤
        S_wt * (s / 4) := by
      calc ‖∑ j ∈ Finset.range K, (1 - β (n + j)) • (d (n + j) - d n)‖
          ≤ ∑ j ∈ Finset.range K, ‖(1 - β (n + j)) • (d (n + j) - d n)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range K, (1 - β (n + j)) * ‖d (n + j) - d n‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [(hN (n + j) (by omega)).1.2, hb])]
        _ ≤ ∑ j ∈ Finset.range K, (1 - β (n + j)) * (s / 4) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact mul_le_mul_of_nonneg_left (hdev j (Finset.mem_range.mp hj).le)
              (by linarith only [(hN (n + j) (by omega)).1.2, hb])
        _ = S_wt * (s / 4) := by rw [← Finset.sum_mul]
    have hmain_lower : 2 * M' < ‖x (n + K) - x n‖ := by
      have htri : ‖S_wt • d n‖ ≤ ‖x (n + K) - x n‖ +
          ‖∑ j ∈ Finset.range K, (1 - β (n + j)) • (d (n + j) - d n)‖ := by
        calc ‖S_wt • d n‖
            = ‖(x (n + K) - x n) - ∑ j ∈ Finset.range K, (1 - β (n + j)) • (d (n + j) - d n)‖ := by
              rw [hx_split, add_sub_cancel_right]
          _ ≤ ‖x (n + K) - x n‖ +
              ‖∑ j ∈ Finset.range K, (1 - β (n + j)) • (d (n + j) - d n)‖ := norm_sub_le _ _
      have h1 : S_wt * (s - 2 * θ) < ‖S_wt • d n‖ := by
        rw [norm_smul, Real.norm_of_nonneg hS_pos.le]
        exact mul_lt_mul_of_pos_left hdn_gt hS_pos
      have h2 : S_wt * (s / 2) ≤ S_wt * (s - 2 * θ - s / 4) := by
        refine mul_le_mul_of_nonneg_left (by linarith only [hθ_le_s]) hS_pos.le
      have h3 : 2 * M' < S_wt * (s / 2) := by
        have hK_half : 2 * M' < (K : ℝ) * (1 - b) * (s / 2) := by linarith only [hK_gt]
        have hwt_half : (K : ℝ) * (1 - b) * (s / 2) ≤ S_wt * (s / 2) := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hwt_ge (by positivity : 0 ≤ s / 2)
        linarith only [hK_half, hwt_half]
      have hdiff_mul : S_wt * (s - 2 * θ - s / 4) = S_wt * (s - 2 * θ) - S_wt * (s / 4) := by ring
      linarith only [htri, herr_norm, h1, h2, h3, hdiff_mul]
    have hmain_upper : ‖x (n + K) - x n‖ ≤ 2 * M' := by
      calc ‖x (n + K) - x n‖ ≤ ‖x (n + K)‖ + ‖x n‖ := norm_sub_le _ _
        _ ≤ M' + M' := add_le_add (hx_le_M' (n + K)) (hx_le_M' n)
        _ = 2 * M' := by ring
    linarith only [hmain_lower, hmain_upper]
  have hbd_below : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖d n‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have hbd_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖d n‖) :=
    isBoundedUnder_of ⟨D, hD⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖d n‖) :=
    isCoboundedUnder_ge_of_le atTop hD
  have hliminf : 0 ≤ liminf (fun n ↦ ‖d n‖) atTop :=
    le_liminf_of_le hcobdd_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  exact tendsto_of_le_liminf_of_limsup_le hliminf h_limsup_zero hbd_above hbd_below

end IterativeLemmas

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and separation witness for `browder_demiclosed_on`: on any nontrivial real inner
product space $H$, the truncated scaling $S(x) = \frac{1}{2} x$ on $\|x\| \le 1$ and $2x$ outside
the closed unit ball is $1$-Lipschitz on the closed unit ball $B$ (though not globally $1$-Lipschitz
on $H$), and for $(x_n) \subseteq B$ converging weakly to $0$ with $x_n - S(x_n) \to 0$,
`browder_demiclosed_on` recovers $0 \in B$ and $0 - S(0) = 0$. -/
theorem demiclosed_on_unitBall_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (C : Set H) (S : H → H) (x : ℕ → H),
      IsClosed C ∧ Convex ℝ C ∧ LipschitzOnWith 1 S C ∧ ¬ LipschitzWith 1 S ∧
      (∀ n, x n ∈ C) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H 0)) ∧
      Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 0) ∧
      (0 ∈ C ∧ (0 : H) - S 0 = 0) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let C : Set H := Metric.closedBall (0 : H) 1
  let S : H → H := fun z ↦ if ‖z‖ ≤ 1 then (1 / 2 : ℝ) • z else (2 : ℝ) • z
  let x : ℕ → H := fun n ↦ ((n + 1 : ℝ)⁻¹) • u
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have hS_on : LipschitzOnWith 1 S C := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    rw [Metric.mem_closedBall, dist_zero_right] at ha hb
    simp only [S, ha, hb, ↓reduceIte, NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_nonneg (a - b)]
  have hS_not : ¬ LipschitzWith 1 S := fun hlip ↦ by
    have hd := hlip.dist_le_mul ((2 : ℝ) • u) 0
    have hnorm2 : ‖(2 : ℝ) • u‖ = 2 := by
      rw [norm_smul, Real.norm_ofNat, hu_norm, mul_one]
    have hS2 : S ((2 : ℝ) • u) = (4 : ℝ) • u := by
      have hnle : ¬ ‖(2 : ℝ) • u‖ ≤ 1 := by linarith
      simp only [S, hnle, ↓reduceIte, smul_smul]
      norm_num
    have hS0 : S 0 = 0 := by simp [S]
    rw [hS2, hS0, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul, norm_smul,
      Real.norm_ofNat, hu_norm, hnorm2] at hd
    norm_num at hd
  have hx_mem : ∀ n, x n ∈ C := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), hu_norm, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hx_strong : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u
  have hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hx_strong
  have hx_res : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 0) := by
    have hsub : ∀ n, x n - S (x n) = (1 / 2 : ℝ) • x n := fun n ↦ by
      have hn := hx_mem n
      rw [Metric.mem_closedBall, dist_zero_right] at hn
      simp only [S, hn, ↓reduceIte]
      module
    simp_rw [hsub]
    simpa only [smul_zero] using (hx_strong.const_smul (1 / 2 : ℝ))
  exact ⟨C, S, x, hC_closed, hC_conv, hS_on, hS_not, hx_mem, hx_weak, hx_res,
    browder_demiclosed_on hC_closed hC_conv hS_on hx_mem hx_weak hx_res⟩

/-- Sharpness witness for boundedness in Suzuki's lemma
(`tendsto_sub_zero_of_convexCombo_limsup_le`): on any nontrivial real inner product space $H$, the
unbounded arithmetic progressions $x_n = n v$, $y_n = (n + 2) v$ with $\beta_n = \frac{1}{2}$
satisfy $x_{n+1} = \frac{1}{2} x_n + \frac{1}{2} y_n$ and $\|y_{n+1} - y_n\| - \|x_{n+1} - x_n\|
= 0$, yet $\|y_n - x_n\| = 2 \|v\| \not\to 0$. -/
theorem suzuki_sharpness_unbounded_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (x y : ℕ → H) (β : ℕ → ℝ),
      (∀ n, β n = 1 / 2) ∧
      (∀ n, x (n + 1) = β n • x n + (1 - β n) • y n) ∧
      (∀ n, ‖y (n + 1) - y n‖ - ‖x (n + 1) - x n‖ = 0) ∧
      ¬ Bornology.IsBounded (Set.range x) ∧
      ¬ Tendsto (fun n ↦ ‖y n - x n‖) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : ℕ → H := fun n ↦ (n : ℝ) • v
  let y : ℕ → H := fun n ↦ ((n : ℝ) + 2) • v
  let β : ℕ → ℝ := fun _ ↦ 1 / 2
  have hrec : ∀ n, x (n + 1) = β n • x n + (1 - β n) • y n := fun n ↦ by
    dsimp only [x, y, β]
    push_cast
    module
  have hdiff : ∀ n, ‖y (n + 1) - y n‖ - ‖x (n + 1) - x n‖ = 0 := fun n ↦ by
    have hy_sub : y (n + 1) - y n = v := by dsimp only [y]; push_cast; module
    have hx_sub : x (n + 1) - x n = v := by dsimp only [x]; push_cast; module
    rw [hy_sub, hx_sub, sub_self]
  have hx_unbdd : ¬ Bornology.IsBounded (Set.range x) := fun hbdd ↦ by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ‖v‖)
    have hle := hB (x N) (mem_range_self N)
    simp only [x, norm_smul, Real.norm_natCast] at hle
    exact (lt_irrefl B) (((div_lt_iff₀ hv_pos).mp hN).trans_le hle)
  have hnot_lim : ¬ Tendsto (fun n ↦ ‖y n - x n‖) atTop (𝓝 0) := fun hlim ↦ by
    have hconst : ∀ n, ‖y n - x n‖ = 2 * ‖v‖ := fun n ↦ by
      have hsub : y n - x n = (2 : ℝ) • v := by dsimp only [y, x]; module
      rw [hsub, norm_smul, Real.norm_ofNat]
    have heq : 2 * ‖v‖ = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)
      hlim
    exact hv (norm_eq_zero.mp (by linarith))
  exact ⟨x, y, β, fun _ ↦ rfl, hrec, hdiff, hx_unbdd, hnot_lim⟩

end Witnesses

end MonotoneOperator
