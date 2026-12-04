module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Convex.MaxAffineEnvelope
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Hilbert Proximal Calculus, Subdifferential Compactness, and Constrained Optimality

Reusable convex-analytic and proximal calculus primitives on Banach and Hilbert spaces underlying
proximal and extragradient methods for equilibrium problems:

1. **Automatic continuity of lower semicontinuous global convex functions**: Baire category theorem
   upgrades `ConvexOn ℝ Set.univ g` and `LowerSemicontinuous g` on any complete real normed space
   to global continuity (`PaperLib.ConvexOn.continuous_of_lowerSemicontinuous`), yielding
   constrained Fermat optimality
   (`PaperLib.Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_lsc`) without an
   explicit `ContinuousAt` hypothesis, together with the exact quadratic subdifferential
   `PaperLib.Optimization.subdifferential_innerₗ_half_norm_sq_sub`.
2. **Subdifferential nonemptiness, boundedness, and weak-vs-norm compactness**: for a global convex
   lower semicontinuous function `g : H → ℝ` on a real Hilbert space, `∂g(x₀)` is nonempty,
   norm-bounded, and weakly compact
   (`PaperLib.Optimization.nonempty_subdifferential_of_lowerSemicontinuous`,
   `PaperLib.Optimization.isBounded_subdifferential_of_lowerSemicontinuous`,
   `PaperLib.Optimization.isCompact_toWeakSpace_subdifferential_of_lowerSemicontinuous`), and
   norm-compact when `[FiniteDimensional ℝ H]`
   (`PaperLib.Optimization.isCompact_subdifferential_of_finiteDimensional`), contrasted with
   `∂‖·‖(0) = Metric.closedBall 0 1`
   (`PaperLib.Optimization.subdifferential_norm_zero_eq_closedBall`), which fails norm compactness
   in any infinite-dimensional inner product space and specifically on `lp (fun _ : ℕ ↦ ℝ) 2`
   (`PaperLib.Optimization.not_isCompact_subdifferential_norm_zero_of_not_finiteDimensional`,
   `PaperLib.Optimization.not_isCompact_subdifferential_norm_zero_lp_two`).
3. **Constrained `erealIndicator` Moreau–Yosida proximal calculus**: properness, epigraphical
   convexity, and lower semicontinuity of `z ↦ (g z : EReal) + erealIndicator C z` from
   `ConvexOn ℝ C g` and `LowerSemicontinuousOn g C`, identification of
   `proximalMap (erealIndicator C)` with `metricProj C`, feasibility
   (`PaperLib.Optimization.proximalMap_add_erealIndicator_mem`), constrained quadratic minimization
   equivalence (`PaperLib.Optimization.isMinOn_iff_eq_proximalMap_add_erealIndicator`), proximal
   variational inequality (`PaperLib.Optimization.proximalMap_add_erealIndicator_inner_le`), and
   proximal KKT normal-cone decomposition
   (`PaperLib.Optimization.exists_mem_subdifferential_mem_normalCone_of_proximalMap`).

## Main declarations

- `PaperLib.ConvexOn.continuous_of_lowerSemicontinuous`,
  `PaperLib.Optimization.subdifferential_innerₗ_half_norm_sq_sub`,
  `PaperLib.Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_lsc`: Baire
  automatic continuity, quadratic subdifferential, and constrained Fermat optimality for LSC convex
  functions.
- `PaperLib.Optimization.nonempty_subdifferential_of_lowerSemicontinuous`,
  `PaperLib.Optimization.isBounded_subdifferential_of_lowerSemicontinuous`,
  `PaperLib.Optimization.isCompact_toWeakSpace_subdifferential_of_lowerSemicontinuous`,
  `PaperLib.Optimization.isCompact_subdifferential_of_finiteDimensional`,
  `PaperLib.Optimization.subdifferential_norm_zero_eq_closedBall`,
  `PaperLib.Optimization.not_isCompact_subdifferential_norm_zero_of_not_finiteDimensional`,
  `PaperLib.Optimization.not_isCompact_subdifferential_norm_zero_lp_two`: subdifferential
  nonemptiness, boundedness, weak and finite-dimensional compactness, and infinite-dimensional
  sharpness.
- `PaperLib.Optimization.isProper_add_erealIndicator`,
  `PaperLib.Optimization.convex_epigraph_add_erealIndicator`,
  `PaperLib.Optimization.lowerSemicontinuous_add_erealIndicator`,
  `PaperLib.Optimization.proximalMap_erealIndicator_eq_metricProj`,
  `PaperLib.Optimization.proximalMap_add_erealIndicator_mem`,
  `PaperLib.Optimization.isMinOn_iff_eq_proximalMap_add_erealIndicator`,
  `PaperLib.Optimization.mem_and_isMinOn_iff_eq_proximalMap_add_erealIndicator`,
  `PaperLib.Optimization.proximalMap_add_erealIndicator_inner_le`,
  `PaperLib.Optimization.exists_mem_subdifferential_mem_normalCone_of_proximalMap`: constrained
  Moreau–Yosida proximal calculus with `erealIndicator`.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998,
  doi:10.1007/978-3-642-02431-3.
- P. L. Combettes and C. L. Müller, *Perspective functions: Proximal calculus and applications in
  high-dimensional statistics*, J. Math. Anal. Appl. 457 (2018), 1283–1306 (online 2016),
  doi:10.1016/j.jmaa.2016.12.021.
- S. Becker, J. M. Fadili, and P. Ochs, *On Quasi-Newton Forward-Backward Splitting: Proximal
  Calculus and Convergence*, SIAM J. Optim. 29 (2019), 2445–2481, doi:10.1137/18m1167152.
- S. Takahashi and W. Takahashi, *Strong convergence theorem for a generalized equilibrium problem
  and a nonexpansive mapping in a Hilbert space*, Nonlinear Anal. 69 (2008), 1025–1033,
  doi:10.1016/j.na.2008.02.042.
-/

public section

open Filter Set Topology Optimization
open scoped ENNReal NNReal Pointwise InnerProductSpace RealInnerProductSpace

namespace PaperLib.ConvexOn

/-- **Baire automatic continuity of global lower semicontinuous convex functions**: on any complete
real normed space `E`, every `g : E → ℝ` that is convex on `Set.univ` and lower semicontinuous is
globally continuous. -/
theorem continuous_of_lowerSemicontinuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : E → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lsc : LowerSemicontinuous g) : Continuous g := by
  let A : ℕ → Set E := fun n ↦ {x : E | g x ≤ (n : ℝ)}
  have hclosed : ∀ n : ℕ, IsClosed (A n) := fun n ↦
    (lowerSemicontinuous_iff_isClosed_preimage.mp hg_lsc) (n : ℝ)
  have hcover : (⋃ n : ℕ, A n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A]
    exact exists_nat_ge (g x)
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  refine hg_conv.continuous_of_bddAbove_nhds
    ⟨x₀, A n, mem_interior_iff_mem_nhds.mp hx₀, (n : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hx

end PaperLib.ConvexOn

namespace PaperLib.Optimization

section BaireAndQuadratic

/-- Exact inner-product subdifferential of the shifted quadratic energy
`z ↦ (1 / 2) * ‖w - z‖ ^ 2` at `z₀`: equals `{z₀ - w}`. -/
theorem subdifferential_innerₗ_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w z₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (((1 / 2 : ℝ) * ‖w - z‖ ^ 2 : ℝ) : EReal)) z₀ =
      {z₀ - w} := by
  ext u
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun hu z ↦ ?_⟩
  · have hstep := hu (z₀ + (u - (z₀ - w)))
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_comm] at hstep
    have hnorm : ‖w - (z₀ + (u - (z₀ - w)))‖ ^ 2 =
        ‖w - z₀‖ ^ 2 + 2 * ⟪u - (z₀ - w), z₀ - w⟫_ℝ + ‖u - (z₀ - w)‖ ^ 2 := by
      have hrew : w - (z₀ + (u - (z₀ - w))) = -((z₀ - w) + (u - (z₀ - w))) := by abel
      rw [hrew, norm_neg, norm_add_sq_real, norm_sub_rev z₀ w, real_inner_comm (z₀ - w)]
    have hself : ⟪u, u - (z₀ - w)⟫_ℝ - ⟪u - (z₀ - w), z₀ - w⟫_ℝ = ‖u - (z₀ - w)‖ ^ 2 := by
      have hcomm : ⟪u, u - (z₀ - w)⟫_ℝ = ⟪u - (z₀ - w), u⟫_ℝ := real_inner_comm _ _
      rw [hcomm, ← inner_sub_right, real_inner_self_eq_norm_sq]
    have hsq : ‖u - (z₀ - w)‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖u - (z₀ - w)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · subst hu
    rw [innerₗ_apply_apply, real_inner_comm]
    have hnorm : ‖w - z‖ ^ 2 = ‖w - z₀‖ ^ 2 + 2 * ⟪z₀ - w, z - z₀⟫_ℝ + ‖z - z₀‖ ^ 2 := by
      have hrew : w - z = -((z - z₀) + (z₀ - w)) := by abel
      rw [hrew, norm_neg, norm_add_sq_real, norm_sub_rev z₀ w, real_inner_comm (z - z₀) (z₀ - w)]
      ring
    linarith [sq_nonneg ‖z - z₀‖]

/-- **Constrained Fermat optimality for lower semicontinuous convex functions**: on a real Hilbert
space `H`, for convex `C`, `x₀ ∈ C`, and globally convex lower semicontinuous `g : H → ℝ`,
`IsMinOn g C x₀ ↔ (0 : H) ∈ ∂g(x₀) + N_C(x₀)`. -/
theorem isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_lsc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hC : Convex ℝ C) {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lsc : LowerSemicontinuous g) {x₀ : H} (hx₀ : x₀ ∈ C) :
    IsMinOn g C x₀ ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x₀ + normalCone C x₀ :=
  isMinOn_iff_zero_mem_subdifferential_add_normalCone hC hg_conv hx₀
    (PaperLib.ConvexOn.continuous_of_lowerSemicontinuous hg_conv hg_lsc).continuousAt

end BaireAndQuadratic

section SubdifferentialCompactness

/-- On a real Hilbert space, every global convex lower semicontinuous function `g : H → ℝ` has a
nonempty subdifferential `∂g(x₀)` at every point `x₀ : H`. -/
theorem nonempty_subdifferential_of_lowerSemicontinuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lsc : LowerSemicontinuous g) (x₀ : H) :
    (TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x₀).Nonempty :=
  TauCeti.nonempty_subdifferential_innerₗ_coe hg_conv
    (PaperLib.ConvexOn.continuous_of_lowerSemicontinuous hg_conv hg_lsc).continuousAt

/-- On a real Hilbert space, the subdifferential `∂g(x₀)` of every global convex lower
semicontinuous function `g : H → ℝ` is norm-bounded. -/
theorem isBounded_subdifferential_of_lowerSemicontinuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lsc : LowerSemicontinuous g) (x₀ : H) :
    Bornology.IsBounded (TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x₀) := by
  have hcont : ContinuousAt g x₀ :=
    (PaperLib.ConvexOn.continuous_of_lowerSemicontinuous hg_conv hg_lsc).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hbound : ∀ z ∈ Metric.closedBall x₀ r, |g z| ≤ |g x₀| + 1 := fun z hz ↦ by
    have hz_lt : dist z x₀ < δ := by
      have hle : dist z x₀ ≤ r := Metric.mem_closedBall.mp hz
      dsimp only [r] at hle
      linarith
    have hdiff : |g z - g x₀| < 1 := by simpa [Real.dist_eq] using hδ hz_lt
    linarith [abs_sub_abs_le_abs_sub (g z) (g x₀)]
  rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
  refine ⟨2 * (|g x₀| + 1) / r, fun v hv ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hr_pos, mul_comm]
  refine TauCeti.mul_norm_le_of_forall_add_inner_le hr_pos.le (Set.subset_univ _) hbound
    fun z _ ↦ ?_
  simpa only [innerₗ_apply_apply] using (TauCeti.mem_subdifferential_coe_iff (innerₗ H) g).mp hv z

/-- On a real Hilbert space, the subdifferential `∂g(x₀)` of every global convex lower
semicontinuous function `g : H → ℝ` is weakly compact in `WeakSpace ℝ H`. -/
theorem isCompact_toWeakSpace_subdifferential_of_lowerSemicontinuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_lsc : LowerSemicontinuous g) (x₀ : H) :
    IsCompact (toWeakSpace ℝ H '' TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x₀) :=
  TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (TauCeti.isClosed_subdifferential (innerₗ H)
      (fun x ↦ show Continuous fun y : H ↦ (innerₗ H x) y from
        Continuous.inner continuous_const continuous_id) _ x₀)
    (TauCeti.convex_subdifferential (innerₗ H) _ x₀)
    (isBounded_subdifferential_of_lowerSemicontinuous hg_conv hg_lsc x₀)

/-- In a finite-dimensional real inner product space, the subdifferential `∂g(x₀)` of every
globally convex function `g : H → ℝ` is norm-compact. -/
theorem isCompact_subdifferential_of_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (x₀ : H) :
    IsCompact (TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x₀) :=
  Metric.isCompact_of_isClosed_isBounded
    (TauCeti.isClosed_subdifferential (innerₗ H)
      (fun x ↦ show Continuous fun y : H ↦ (innerₗ H x) y from
        Continuous.inner continuous_const continuous_id) _ x₀)
    (isBounded_subdifferential_of_lowerSemicontinuous hg_conv
      hg_conv.locallyLipschitz.continuous.lowerSemicontinuous x₀)

/-- On any real inner product space `H`, the Hilbert subdifferential of the norm `z ↦ ‖z‖` at `0`
equals the closed unit ball `Metric.closedBall (0 : H) 1`. -/
theorem subdifferential_norm_zero_eq_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) 0 =
      Metric.closedBall (0 : H) 1 := by
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hv ↦ ?_, fun hv z ↦ ?_⟩
  · have hself := hv v
    simp only [norm_zero, sub_zero, zero_add, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq] at hself
    rcases le_or_gt ‖v‖ 1 with hle | hgt
    · exact hle
    · nlinarith
  · simp only [norm_zero, sub_zero, zero_add, innerₗ_apply_apply]
    exact (real_inner_le_norm z v).trans (by nlinarith [norm_nonneg z])

/-- In any infinite-dimensional real inner product space `H`, the subdifferential `∂‖·‖(0)` is not
norm-compact. -/
theorem not_isCompact_subdifferential_norm_zero_of_not_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (hinf : ¬ FiniteDimensional ℝ H) :
    ¬ IsCompact (TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (‖z‖ : EReal)) 0) := by
  rw [subdifferential_norm_zero_eq_closedBall]
  intro hcomp
  exact hinf (FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos hcomp)

/-- Concrete infinite-dimensional sharpness witness on `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2`: the
subdifferential `∂‖·‖(0)` is weakly compact in `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` yet fails norm
compactness. -/
theorem not_isCompact_subdifferential_norm_zero_lp_two :
    ¬ IsCompact
        (TauCeti.subdifferential (innerₗ (lp (fun _ : ℕ ↦ ℝ) 2)) (fun z ↦ (‖z‖ : EReal)) 0) ∧
      IsCompact
        (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ''
          TauCeti.subdifferential (innerₗ (lp (fun _ : ℕ ↦ ℝ) 2)) (fun z ↦ (‖z‖ : EReal)) 0) := by
  have hinf : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    intro hfin
    let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    have hli : LinearIndependent ℝ
        (fun i : Fin (d + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 (i : ℕ) (1 : ℝ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f (i : ℕ)) hc
      simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        lp.single_apply, lp.coeFn_zero, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji
        simp [Fin.val_injective.ne hji]
      · simp
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  exact ⟨not_isCompact_subdifferential_norm_zero_of_not_finiteDimensional hinf,
    isCompact_toWeakSpace_subdifferential_of_lowerSemicontinuous convexOn_univ_norm
      continuous_norm.lowerSemicontinuous 0⟩

end SubdifferentialCompactness

section ConstrainedProximalCalculus

/-- For any nonempty set `C : Set E` and any `g : E → ℝ`, the extended-real sum
`z ↦ (g z : EReal) + erealIndicator C z` is proper (`TauCeti.IsProper`). -/
theorem isProper_add_erealIndicator {E : Type*} {C : Set E} (hC : C.Nonempty) (g : E → ℝ) :
    TauCeti.IsProper (fun z ↦ (g z : EReal) + erealIndicator C z) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [ne_eq, EReal.add_eq_bot_iff]
    push Not
    exact ⟨EReal.coe_ne_bot _, erealIndicator_ne_bot C z⟩
  · obtain ⟨z₀, hz₀⟩ := hC
    exact ⟨z₀, by simp [hz₀]⟩

private lemma add_erealIndicator_eq_ite {E : Type*} (C : Set E) [DecidablePred (· ∈ C)]
    (g : E → ℝ) :
    (fun z ↦ (g z : EReal) + erealIndicator C z) =
      fun z ↦ if z ∈ C then (g z : EReal) else ⊤ := by
  ext z
  by_cases hz : z ∈ C
  · simp [hz]
  · simp [hz]

/-- If `g : E → ℝ` is convex on `C`, then `z ↦ (g z : EReal) + erealIndicator C z` has convex real
epigraph. -/
theorem convex_epigraph_add_erealIndicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {g : E → ℝ} (hg : ConvexOn ℝ C g) :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) + erealIndicator C p.1 ≤ p.2} := by
  classical
  have heq : {p : E × ℝ | (g p.1 : EReal) + erealIndicator C p.1 ≤ p.2} =
      {p : E × ℝ | (if p.1 ∈ C then (g p.1 : EReal) else ⊤) ≤ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, congrFun (add_erealIndicator_eq_ite C g) p.1]
  exact heq ▸ TauCeti.convexOn_iff_convex_epigraph_ite.mp hg

/-- If `C : Set X` is closed and `g : X → ℝ` is lower semicontinuous on `C`, then
`z ↦ (g z : EReal) + erealIndicator C z` is globally lower semicontinuous on `X`. -/
theorem lowerSemicontinuous_add_erealIndicator {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) {g : X → ℝ} (hg : LowerSemicontinuousOn g C) :
    LowerSemicontinuous (fun z ↦ (g z : EReal) + erealIndicator C z) := by
  classical
  rw [add_erealIndicator_eq_ite, lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | top =>
    have huniv : (fun z ↦ if z ∈ C then (g z : EReal) else ⊤) ⁻¹' Set.Iic ⊤ = Set.univ := by simp
    exact huniv ▸ isClosed_univ
  | bot =>
    have hempty : (fun z ↦ if z ∈ C then (g z : EReal) else ⊤) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
      exact TauCeti.ite_ne_bot z
    exact hempty ▸ isClosed_empty
  | coe r =>
    obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hg r
    have hsub : (fun z ↦ if z ∈ C then (g z : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal) =
        C ∩ g ⁻¹' Set.Iic r := by
      ext z
      by_cases hz : z ∈ C <;> simp [hz]
    exact (hsub.trans hv_eq) ▸ hC.inter hv_closed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a nonempty closed convex set `C` in a real Hilbert space `H` and any `τ > 0`, the proximal
operator of the indicator functional `erealIndicator C` equals `Optimization.metricProj C`. -/
theorem proximalMap_erealIndicator_eq_metricProj {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap (erealIndicator C) τ x = metricProj C x := by
  have hprop : TauCeti.IsProper (erealIndicator C) := by
    simpa using isProper_add_erealIndicator hne (fun _ ↦ (0 : ℝ))
  have hepi : Convex ℝ {p : H × ℝ | erealIndicator C p.1 ≤ p.2} := by
    simpa using convex_epigraph_add_erealIndicator (convexOn_const (0 : ℝ) hconv)
  have hlsc : LowerSemicontinuous (erealIndicator C) := by
    simpa using lowerSemicontinuous_add_erealIndicator hclosed
      (continuousOn_const : ContinuousOn (fun _ : H ↦ (0 : ℝ)) C).lowerSemicontinuousOn
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hτ,
    ← erealSubdifferential_def, erealSubdifferential_erealIndicator_eq_normalCone,
    mem_normalCone_iff]
  refine ⟨metricProj_mem hne hclosed hconv x, fun y hy ↦ ?_⟩
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg τ))
    (inner_sub_metricProj_le_zero hne hclosed hconv x hy)

/-- Feasibility of the constrained proximal step: for nonempty closed `C`, convex `g` on `C` that
is lower semicontinuous on `C`, and `0 < τ`, `proximalMap (g + erealIndicator C) τ x ∈ C`. -/
theorem proximalMap_add_erealIndicator_mem {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    {g : H → ℝ} (hg_conv : ConvexOn ℝ C g) (hg_lsc : LowerSemicontinuousOn g C) {τ : ℝ≥0}
    (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) τ x ∈ C := by
  have htop := TauCeti.apply_proximalMap_ne_top (isProper_add_erealIndicator hne g)
    (convex_epigraph_add_erealIndicator hg_conv)
    (lowerSemicontinuous_add_erealIndicator hclosed hg_lsc) hτ x
  by_contra hnot
  exact htop (by simp [hnot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])

/-- Constrained quadratic minimization characterization of the proximal map at a feasible point
`p ∈ C`: `p` minimizes `z ↦ (τ : ℝ) * g z + (1 / 2) * ‖x - z‖ ^ 2` over `C` if and only if
`p = TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) τ x`. -/
theorem isMinOn_iff_eq_proximalMap_add_erealIndicator {C : Set H} (hclosed : IsClosed C)
    {g : H → ℝ} (hg_conv : ConvexOn ℝ C g) (hg_lsc : LowerSemicontinuousOn g C) {τ : ℝ≥0}
    (hτ : 0 < τ) {x p : H} (hp : p ∈ C) :
    IsMinOn (fun z ↦ (τ : ℝ) * g z + (1 / 2 : ℝ) * ‖x - z‖ ^ 2) C p ↔
      p = TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) τ x := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hprop := isProper_add_erealIndicator ⟨p, hp⟩ g
  have hepi := convex_epigraph_add_erealIndicator hg_conv
  have hlsc := lowerSemicontinuous_add_erealIndicator hclosed hg_lsc
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun h z ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, dist_eq_norm, dist_eq_norm]
    by_cases hz : z ∈ C
    · simp only [erealIndicator_of_mem hp, erealIndicator_of_mem hz, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hmul := mul_le_mul_of_nonneg_left (h z hz) (inv_nonneg.mpr hτ_pos.le)
      have h1 : (τ : ℝ)⁻¹ * ((τ : ℝ) * g p + (1 / 2 : ℝ) * ‖x - p‖ ^ 2) =
          g p + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) := by field_simp [hτ_pos.ne']
      have h2 : (τ : ℝ)⁻¹ * ((τ : ℝ) * g z + (1 / 2 : ℝ) * ‖x - z‖ ^ 2) =
          g z + ‖x - z‖ ^ 2 / (2 * (τ : ℝ)) := by field_simp [hτ_pos.ne']
      linarith
    · simp only [erealIndicator_of_notMem hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
  · have hz' := h z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, dist_eq_norm, dist_eq_norm] at hz'
    simp only [erealIndicator_of_mem hp, erealIndicator_of_mem hz, add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hz'
    have hmul := mul_le_mul_of_nonneg_left hz' hτ_pos.le
    have h1 : (τ : ℝ) * (g p + ‖x - p‖ ^ 2 / (2 * (τ : ℝ))) =
        (τ : ℝ) * g p + (1 / 2 : ℝ) * ‖x - p‖ ^ 2 := by field_simp [hτ_pos.ne']
    have h2 : (τ : ℝ) * (g z + ‖x - z‖ ^ 2 / (2 * (τ : ℝ))) =
        (τ : ℝ) * g z + (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by field_simp [hτ_pos.ne']
    linarith

/-- Joint membership-and-minimization characterization of the constrained proximal map. -/
theorem mem_and_isMinOn_iff_eq_proximalMap_add_erealIndicator {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) {g : H → ℝ} (hg_conv : ConvexOn ℝ C g)
    (hg_lsc : LowerSemicontinuousOn g C) {τ : ℝ≥0} (hτ : 0 < τ) {x p : H} :
    (p ∈ C ∧ IsMinOn (fun z ↦ (τ : ℝ) * g z + (1 / 2 : ℝ) * ‖x - z‖ ^ 2) C p) ↔
      p = TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) τ x :=
  ⟨fun ⟨hp, hmin⟩ ↦ (isMinOn_iff_eq_proximalMap_add_erealIndicator hclosed hg_conv hg_lsc hτ hp).mp
      hmin,
    fun heq ↦ let hp := heq ▸ proximalMap_add_erealIndicator_mem hne hclosed hg_conv hg_lsc hτ x
      ⟨hp, (isMinOn_iff_eq_proximalMap_add_erealIndicator hclosed hg_conv hg_lsc hτ hp).mpr heq⟩⟩

/-- **Proximal variational inequality**: for `p := proximalMap (g + erealIndicator C) τ x` with
`0 < τ`, every `z ∈ C` satisfies `⟪x - p, z - p⟫_ℝ ≤ (τ : ℝ) * (g z - g p)`. -/
theorem proximalMap_add_erealIndicator_inner_le {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) {g : H → ℝ} (hg_conv : ConvexOn ℝ C g)
    (hg_lsc : LowerSemicontinuousOn g C) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let p := TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) τ x
    ∀ z ∈ C, ⟪x - p, z - p⟫_ℝ ≤ (τ : ℝ) * (g z - g p) := by
  intro p z hz
  have hpC : p ∈ C := proximalMap_add_erealIndicator_mem hne hclosed hg_conv hg_lsc hτ x
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (isProper_add_erealIndicator hne g) (convex_epigraph_add_erealIndicator hg_conv)
    (lowerSemicontinuous_add_erealIndicator hclosed hg_lsc) hτ x
  have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsub z
  change (g p : EReal) + erealIndicator C p + ((innerₗ H) (z - p) ((τ : ℝ)⁻¹ • (x - p)) : EReal) ≤
      (g z : EReal) + erealIndicator C z at hle
  simp only [erealIndicator_of_mem hpC, erealIndicator_of_mem hz, add_zero, ← EReal.coe_add,
    EReal.coe_le_coe_iff, innerₗ_apply_apply, real_inner_smul_right] at hle
  rw [real_inner_comm] at hle
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hmul := mul_le_mul_of_nonneg_left hle hτ_pos.le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτ_pos.ne', one_mul] at hmul
  linarith

/-- **Proximal KKT decomposition**: for convex closed nonempty `C`, globally convex lower
semicontinuous `g : H → ℝ`, and `0 < τ`, the constrained proximal step
`p := proximalMap (g + erealIndicator C) τ x` belongs to `C` and admits `v ∈ ∂g(p)` and
`b ∈ N_C(p)` with `b = x - (τ : ℝ) • v - p`. -/
theorem exists_mem_subdifferential_mem_normalCone_of_proximalMap {C : Set H} (hne : C.Nonempty)
    (hclosed : IsClosed C) (hconv : Convex ℝ C) {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lsc : LowerSemicontinuous g) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let p := TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) τ x
    p ∈ C ∧ ∃ v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) p,
      ∃ b ∈ normalCone C p, b = x - (τ : ℝ) • v - p := by
  intro p
  have hpC : p ∈ C := proximalMap_add_erealIndicator_mem hne hclosed
    (hg_conv.subset (Set.subset_univ C) hconv) (hg_lsc.lowerSemicontinuousOn C) hτ x
  have hcont : Continuous g := PaperLib.ConvexOn.continuous_of_lowerSemicontinuous hg_conv hg_lsc
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (isProper_add_erealIndicator hne g)
    (convex_epigraph_add_erealIndicator (hg_conv.subset (Set.subset_univ C) hconv))
    (lowerSemicontinuous_add_erealIndicator hclosed (hg_lsc.lowerSemicontinuousOn C)) hτ x
  have hsum_fn : (fun z ↦ (g z : EReal) + erealIndicator C z) =
      erealIndicator C + fun z ↦ (g z : EReal) :=
    funext fun z ↦ add_comm _ _
  have hepi_ind : Convex ℝ {q : H × ℝ | erealIndicator C q.1 ≤ q.2} := by
    simpa using convex_epigraph_add_erealIndicator (convexOn_const (0 : ℝ) hconv)
  have hepi_g : Convex ℝ {q : H × ℝ | (g q.1 : EReal) ≤ q.2} := by
    classical
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := g)).mp hg_conv
  have hqual : ∃ z₀ : H, erealIndicator C z₀ ≠ ⊤ ∧ (g z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (g w : EReal) ≤ M :=
    ⟨p, by simp [hpC], EReal.coe_ne_top _, g p + 1,
      (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (g p)))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  have hmr := TauCeti.subdifferential_innerₗ_add_eq hepi_ind hepi_g (erealIndicator_ne_bot C)
    (fun z ↦ EReal.coe_ne_bot (g z)) hqual p
  change (τ : ℝ)⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal) + erealIndicator C z) p at hsub
  rw [hsum_fn, hmr, ← erealSubdifferential_def, erealSubdifferential_erealIndicator_eq_normalCone,
    Set.mem_add] at hsub
  obtain ⟨b₀, hb₀, v, hv, hbv⟩ := hsub
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  refine ⟨hpC, v, hv, (τ : ℝ) • b₀, smul_mem_normalCone hτ_pos.le hb₀, ?_⟩
  have hstep : (τ : ℝ) • (b₀ + v) = (τ : ℝ) • ((τ : ℝ)⁻¹ • (x - p)) := congrArg ((τ : ℝ) • ·) hbv
  rw [smul_add, smul_inv_smul₀ hτ_pos.ne'] at hstep
  have hres : (τ : ℝ) • b₀ = (x - p) - (τ : ℝ) • v := eq_sub_of_add_eq hstep
  rw [hres]
  abel

end ConstrainedProximalCalculus

section Witnesses

/-- Active constrained proximal and KKT witness on the closed right half-plane
`C = {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0}` for `g z = |z 0| + |z 1|` at `x = (-2, 2)` and
`τ = 1`: `p = (0, 1)` is the exact constrained proximal point, `v = (0, 1) ∈ ∂g(p)` is a
nonzero subgradient at the kink `p 0 = 0`, and `b = (-2, 0) ∈ N_C(p)` is a nonzero active normal
vector satisfying `b = x - (1 : ℝ) • v - p`. -/
private theorem proximalMap_halfspace_l1_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 ≤ z 0}
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |z 0| + |z 1|
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), 2]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), 0]
    C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ ConvexOn ℝ Set.univ g ∧ LowerSemicontinuous g ∧
      x ∉ C ∧ p ∈ C ∧ p ≠ 0 ∧
      p = TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) 1 x ∧
      v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun z ↦ (g z : EReal)) p ∧
      b ∈ normalCone C p ∧ b ≠ 0 ∧ b = x - ((1 : ℝ≥0) : ℝ) • v - p := by
  intro C g x p v b
  have hC_ne : C.Nonempty := ⟨p, by simp [C, p]⟩
  have hC_closed : IsClosed C := isClosed_Ici.preimage (PiLp.continuous_apply 2 _ 0)
  have hC_conv : Convex ℝ C := fun u hu w hw s t hs ht _ ↦ by
    change 0 ≤ (s • u + t • w) 0
    have hu0 : 0 ≤ u 0 := hu
    have hw0 : 0 ≤ w 0 := hw
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ w _ s t hs ht _ ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : |s * u 0 + t * w 0| ≤ s * |u 0| + t * |w 0| :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
    have h1 : |s * u 1 + t * w 1| ≤ s * |u 1| + t * |w 1| :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
    linarith
  have hg_cont : Continuous g :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs.add
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs
  have hg_lsc : LowerSemicontinuous g := hg_cont.lowerSemicontinuous
  have hx_not : x ∉ C := by
    change ¬ (0 ≤ x 0)
    simp [x]
  have hpC : p ∈ C := by
    change 0 ≤ p 0
    simp [p]
  have hp_ne : p ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp [p] at h1
  have hb_ne : b ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [b] at h0
  have hmin : IsMinOn (fun z ↦ ((1 : ℝ≥0) : ℝ) * g z + (1 / 2 : ℝ) * ‖x - z‖ ^ 2) C p := by
    intro z hz
    have hz0 : 0 ≤ z 0 := hz
    have hgp : g p = 1 := by simp [g, p]
    have hxp : ‖x - p‖ ^ 2 = 5 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x, p, Fin.sum_univ_two]
      norm_num
    have hxz : ‖x - z‖ ^ 2 = (-2 - z 0) ^ 2 + (2 - z 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.sub_apply, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
      norm_num [x]
    change ((1 : ℝ≥0) : ℝ) * g p + (1 / 2 : ℝ) * ‖x - p‖ ^ 2 ≤
        ((1 : ℝ≥0) : ℝ) * g z + (1 / 2 : ℝ) * ‖x - z‖ ^ 2
    rw [NNReal.coe_one, one_mul, one_mul, hgp, hxp, hxz]
    dsimp only [g]
    nlinarith [abs_of_nonneg hz0, le_abs_self (z 1), sq_nonneg (z 0), sq_nonneg (z 1 - 1)]
  have hp_prox : p = TauCeti.proximalMap (fun z ↦ (g z : EReal) + erealIndicator C z) 1 x :=
    (isMinOn_iff_eq_proximalMap_add_erealIndicator hC_closed
      (hg_conv.subset (Set.subset_univ C) hC_conv) (hg_lsc.lowerSemicontinuousOn C)
      zero_lt_one hpC).mp hmin
  have hv_sub : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (g z : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, g, p, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, abs_one, zero_add]
    linarith [abs_nonneg (z 0), le_abs_self (z 1)]
  have hb_norm : b ∈ normalCone C p := by
    refine ⟨hpC, fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ y 0 := hy
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, b, p,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hkk : b = x - ((1 : ℝ≥0) : ℝ) • v - p := by
    ext i
    fin_cases i <;> norm_num [b, x, v, p]
  exact ⟨hC_ne, hC_closed, hC_conv, hg_conv, hg_lsc, hx_not, hpC, hp_ne, hp_prox, hv_sub,
    hb_norm, hb_ne, hkk⟩

end Witnesses

end PaperLib.Optimization
