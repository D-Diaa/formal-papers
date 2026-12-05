module

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import PaperLib.Analysis.NonlinearKineticDecoupling.ShockEntropy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Self-Similar Piecewise-Smooth Riemann Fans and Weak Conservation Solutions

This module develops the general theory of self-similar piecewise-smooth Riemann fan profiles
$u(t, x) = w(x / t)$ for one-dimensional systems of hyperbolic conservation laws
$\partial_t u + \partial_x F(u) = 0$ on $\mathbb{R}^n$.

A unified predicate `IsSelfSimilarRiemannFan` packages an arbitrary number $m \in \mathbb{N}$ of
interior smooth self-similar sectors $(\xi_k, \xi_{k+1})$ separated by $m + 1$ monotone ray speeds
$\xi_0 \le \dots \le \xi_m$, where each interior sector profile solves the self-similar ODE
$(F \circ \mathrm{piece}_{k+1})'(s) = s\,\mathrm{piece}_{k+1}'(s)$ and every interface $\xi_j$
satisfies the Rankine–Hugoniot jump relation
$F(\mathrm{piece}_{j+1}(\xi_j)) - F(\mathrm{piece}_j(\xi_j)) =
\xi_j (\mathrm{piece}_{j+1}(\xi_j) - \mathrm{piece}_j(\xi_j))$. This covers single shocks
($m = 0$), pure rarefaction fans (continuous transitions via `satisfiesRankineHugoniot_refl`), and
composite multi-wave shock–rarefaction–contact fans uniformly.

We prove that every continuous-flux `IsSelfSimilarRiemannFan` generates:
1. a distributional weak conservation solution `MeasureTheory.IsWeakConservationSolutionOn` on the
   open upper half-plane $(0, \infty) \times \mathbb{R}$;
2. a classical solution `PaperLib.Analysis.PDE.HyperbolicGTV.SatisfiesFluxConservationSystem`
   on every open interior sector wedge and on the left/right constant wedges;
3. pointwise convergence for $x \neq 0$ and $L^1([a, b])$ convergence as $t \to 0^+$ to the
   Riemann step initial datum
   $x \mapsto u_L \mathbf{1}_{(-\infty, 0)}(x) + u_R \mathbf{1}_{[0, \infty)}(x)$.

## Main declarations

- **Self-similar Riemann fan predicate and API**:
  `satisfiesRankineHugoniot_refl`, `IsSelfSimilarRiemannFan`, `isSelfSimilarRiemannFan_def`,
  `isSelfSimilarRiemannFan_iff`.
- **Distributional weak conservation solution**:
  `IsSelfSimilarRiemannFan.isWeakConservationSolutionOn`.
- **Classical conservation law on open sector wedges**:
  `IsSelfSimilarRiemannFan.satisfiesFluxConservationSystem_wedge`,
  `IsSelfSimilarRiemannFan.satisfiesFluxConservationSystem_leftWedge`,
  `IsSelfSimilarRiemannFan.satisfiesFluxConservationSystem_rightWedge`.
- **Pointwise and $L^1([a, b])$ initial-trace convergence as $t \to 0^+$**:
  `IsSelfSimilarRiemannFan.tendsto_riemannStep_of_neg`,
  `IsSelfSimilarRiemannFan.tendsto_riemannStep_of_pos`,
  `IsSelfSimilarRiemannFan.tendsto_riemannStep_of_ne_zero`,
  `IsSelfSimilarRiemannFan.tendsto_l1_riemannStep`.
- **Single-shock constructor ($m = 0$) and $2 \times 2$ nontrivial witnesses**:
  `singleShockPiece`, `singleShockFan`, `isSelfSimilarRiemannFan_singleShock`,
  `isSelfSimilarRiemannFan_singleShockFan_iff`,
  `exists_isSelfSimilarRiemannFan_singleShock`, `exists_isSelfSimilarRiemannFan`,
  `exists_not_isSelfSimilarRiemannFan`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace ConservationLaw

/-! ### Section 1: Self-Similar Piecewise-Smooth Riemann Fan Predicate and API -/

section RiemannFanDefs

/-- Every state $u$ satisfies the Rankine–Hugoniot jump condition across a zero-amplitude
interface (`u_- = u_+ = u`) at any speed $\sigma \in \mathbb{R}$, enabling continuous rarefaction
edges to be treated uniformly alongside shock and contact discontinuities. -/
theorem satisfiesRankineHugoniot_refl {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → E) (σ : ℝ) (u : E) :
    MeasureTheory.SatisfiesRankineHugoniot F σ u u := by
  simp [MeasureTheory.satisfiesRankineHugoniot_iff]

/-- Unified self-similar piecewise-smooth Riemann fan predicate on $\mathbb{R}^n$: given flux $F$,
asymptotic states $u_L, u_R$, interior sector count $m \in \mathbb{N}$, monotone breakpoints
$\xi : \mathrm{Fin}(m + 1) \to \mathbb{R}$, extended sector pieces
$\mathrm{piece} : \mathrm{Fin}(m + 2) \to \mathbb{R} \to \mathbb{R}^n$ (with
$\mathrm{piece}_0 \equiv u_L$ and $\mathrm{piece}_{m+1} \equiv u_R$), and measurable bounded
profile $w : \mathbb{R} \to \mathbb{R}^n$, asserts agreement of $w$ on all open sectors, the
interior self-similar ODE $(F \circ \mathrm{piece}_{k+1})'(s) = s\,\mathrm{piece}_{k+1}'(s)$ on
$(\xi_k, \xi_{k+1})$ with continuity on $[\xi_k, \xi_{k+1}]$, and the Rankine–Hugoniot jump
balance at every breakpoint $\xi_j$. -/
def IsSelfSimilarRiemannFan {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uL uR : EuclideanSpace ℝ (Fin n)) (m : ℕ)
    (ξ : Fin (m + 1) → ℝ) (piece : Fin (m + 2) → ℝ → EuclideanSpace ℝ (Fin n))
    (w : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Monotone ξ ∧
  ((∀ s : ℝ, piece 0 s = uL) ∧ (∀ s : ℝ, piece (Fin.last (m + 1)) s = uR)) ∧
  ((∀ s < ξ 0, w s = uL) ∧ (∀ s > ξ (Fin.last m), w s = uR) ∧
    (∀ k : Fin m, ∀ s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ), w s = piece k.castSucc.succ s)) ∧
  (Measurable w ∧ ∃ C : ℝ, ∀ s : ℝ, ‖w s‖ ≤ C) ∧
  (∀ k : Fin m, ContinuousOn (piece k.castSucc.succ) (Set.Icc (ξ k.castSucc) (ξ k.succ)) ∧
    ∀ s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ),
      DifferentiableAt ℝ (piece k.castSucc.succ) s ∧
      DifferentiableAt ℝ (F ∘ piece k.castSucc.succ) s ∧
      deriv (F ∘ piece k.castSucc.succ) s = s • deriv (piece k.castSucc.succ) s) ∧
  ∀ j : Fin (m + 1),
    MeasureTheory.SatisfiesRankineHugoniot F (ξ j) (piece j.castSucc (ξ j)) (piece j.succ (ξ j))

/-- Function-level definitional unfolding of `IsSelfSimilarRiemannFan`. -/
lemma isSelfSimilarRiemannFan_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (uL uR : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    IsSelfSimilarRiemannFan F uL uR m = fun ξ piece w ↦
      Monotone ξ ∧
      ((∀ s : ℝ, piece 0 s = uL) ∧ (∀ s : ℝ, piece (Fin.last (m + 1)) s = uR)) ∧
      ((∀ s < ξ 0, w s = uL) ∧ (∀ s > ξ (Fin.last m), w s = uR) ∧
        (∀ k : Fin m, ∀ s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ), w s = piece k.castSucc.succ s)) ∧
      (Measurable w ∧ ∃ C : ℝ, ∀ s : ℝ, ‖w s‖ ≤ C) ∧
      (∀ k : Fin m, ContinuousOn (piece k.castSucc.succ) (Set.Icc (ξ k.castSucc) (ξ k.succ)) ∧
        ∀ s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ),
          DifferentiableAt ℝ (piece k.castSucc.succ) s ∧
          DifferentiableAt ℝ (F ∘ piece k.castSucc.succ) s ∧
          deriv (F ∘ piece k.castSucc.succ) s = s • deriv (piece k.castSucc.succ) s) ∧
      ∀ j : Fin (m + 1), MeasureTheory.SatisfiesRankineHugoniot F (ξ j)
        (piece j.castSucc (ξ j)) (piece j.succ (ξ j)) := by rfl

section Projections

variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {uL uR : EuclideanSpace ℝ (Fin n)} {m : ℕ} {ξ : Fin (m + 1) → ℝ}
  {piece : Fin (m + 2) → ℝ → EuclideanSpace ℝ (Fin n)}
  {w : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Characterization of `IsSelfSimilarRiemannFan` by its six defining conditions. -/
lemma isSelfSimilarRiemannFan_iff :
    IsSelfSimilarRiemannFan F uL uR m ξ piece w ↔
      Monotone ξ ∧
      ((∀ s : ℝ, piece 0 s = uL) ∧ (∀ s : ℝ, piece (Fin.last (m + 1)) s = uR)) ∧
      ((∀ s < ξ 0, w s = uL) ∧ (∀ s > ξ (Fin.last m), w s = uR) ∧
        (∀ k : Fin m, ∀ s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ), w s = piece k.castSucc.succ s)) ∧
      (Measurable w ∧ ∃ C : ℝ, ∀ s : ℝ, ‖w s‖ ≤ C) ∧
      (∀ k : Fin m, ContinuousOn (piece k.castSucc.succ) (Set.Icc (ξ k.castSucc) (ξ k.succ)) ∧
        ∀ s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ),
          DifferentiableAt ℝ (piece k.castSucc.succ) s ∧
          DifferentiableAt ℝ (F ∘ piece k.castSucc.succ) s ∧
          deriv (F ∘ piece k.castSucc.succ) s = s • deriv (piece k.castSucc.succ) s) ∧
      ∀ j : Fin (m + 1), MeasureTheory.SatisfiesRankineHugoniot F (ξ j)
        (piece j.castSucc (ξ j)) (piece j.succ (ξ j)) := by rfl

variable (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w)
include hfan

/-- Breakpoint speeds of a self-similar Riemann fan are monotone nondecreasing. -/
lemma IsSelfSimilarRiemannFan.monotone : Monotone ξ := hfan.1

/-- Leftmost extended piece $\mathrm{piece}_0$ equals the constant left state $u_L$. -/
lemma IsSelfSimilarRiemannFan.piece_zero (s : ℝ) : piece 0 s = uL := hfan.2.1.1 s

/-- Rightmost extended piece $\mathrm{piece}_{m+1}$ equals the constant right state $u_R$. -/
lemma IsSelfSimilarRiemannFan.piece_last (s : ℝ) : piece (Fin.last (m + 1)) s = uR :=
  hfan.2.1.2 s

/-- Left of $\xi_0$, the fan profile $w$ equals $u_L$. -/
lemma IsSelfSimilarRiemannFan.eq_uL_of_lt {s : ℝ} (hs : s < ξ 0) : w s = uL := hfan.2.2.1.1 s hs

/-- Right of $\xi_m$, the fan profile $w$ equals $u_R$. -/
lemma IsSelfSimilarRiemannFan.eq_uR_of_gt {s : ℝ} (hs : s > ξ (Fin.last m)) : w s = uR :=
  hfan.2.2.1.2.1 s hs

/-- On each open interior sector $(\xi_k, \xi_{k+1})$, $w$ agrees with $\mathrm{piece}_{k+1}$. -/
lemma IsSelfSimilarRiemannFan.eq_piece_of_mem_Ioo (k : Fin m) {s : ℝ}
    (hs : s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ)) : w s = piece k.castSucc.succ s :=
  hfan.2.2.1.2.2 k s hs

/-- Measurability of the self-similar fan profile $w$. -/
lemma IsSelfSimilarRiemannFan.measurable : Measurable w := hfan.2.2.2.1.1

/-- Uniform norm bound on the self-similar fan profile $w$. -/
lemma IsSelfSimilarRiemannFan.exists_norm_le : ∃ C : ℝ, ∀ s : ℝ, ‖w s‖ ≤ C := hfan.2.2.2.1.2

/-- Continuity of each interior sector profile on the closed interval $[\xi_k, \xi_{k+1}]$. -/
lemma IsSelfSimilarRiemannFan.continuousOn_piece (k : Fin m) :
    ContinuousOn (piece k.castSucc.succ) (Set.Icc (ξ k.castSucc) (ξ k.succ)) :=
  (hfan.2.2.2.2.1 k).1

/-- Differentiability of each interior sector profile at every $s \in (\xi_k, \xi_{k+1})$. -/
lemma IsSelfSimilarRiemannFan.differentiableAt_piece (k : Fin m) {s : ℝ}
    (hs : s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ)) : DifferentiableAt ℝ (piece k.castSucc.succ) s :=
  ((hfan.2.2.2.2.1 k).2 s hs).1

/-- Differentiability of $F \circ \mathrm{piece}_{k+1}$ at every $s \in (\xi_k, \xi_{k+1})$. -/
lemma IsSelfSimilarRiemannFan.differentiableAt_flux_comp_piece (k : Fin m) {s : ℝ}
    (hs : s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ)) :
    DifferentiableAt ℝ (F ∘ piece k.castSucc.succ) s :=
  ((hfan.2.2.2.2.1 k).2 s hs).2.1

/-- Self-similar ODE $(F \circ \mathrm{piece}_{k+1})'(s) = s\,\mathrm{piece}_{k+1}'(s)$ on
$(\xi_k, \xi_{k+1})$. -/
lemma IsSelfSimilarRiemannFan.deriv_flux_comp_piece (k : Fin m) {s : ℝ}
    (hs : s ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ)) :
    deriv (F ∘ piece k.castSucc.succ) s = s • deriv (piece k.castSucc.succ) s :=
  ((hfan.2.2.2.2.1 k).2 s hs).2.2

/-- Rankine–Hugoniot jump condition across breakpoint $\xi_j$. -/
lemma IsSelfSimilarRiemannFan.satisfiesRankineHugoniot (j : Fin (m + 1)) :
    MeasureTheory.SatisfiesRankineHugoniot F (ξ j)
      (piece j.castSucc (ξ j)) (piece j.succ (ξ j)) :=
  hfan.2.2.2.2.2 j

end Projections

end RiemannFanDefs

/-! ### Section 2: Distributional Weak Solution on $(0, \infty) \times \mathbb{R}$ -/

section WeakSolution

private lemma hasDerivAt_coord {n : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    {g' : EuclideanSpace ℝ (Fin n)} {s : ℝ} (hg : HasDerivAt g g' s) (i : Fin n) :
    HasDerivAt (fun σ ↦ g σ i) (g' i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hg

private lemma deriv_fst_contDiff {φ : ℝ × ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ) (t x : ℝ) :
    deriv (fun τ ↦ φ (τ, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
  (((hφ1.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

private lemma deriv_snd_contDiff {φ : ℝ × ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ) (t x : ℝ) :
    deriv (fun y ↦ φ (t, y)) x = fderiv ℝ φ (t, x) (0, 1) :=
  (((hφ1.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv

private lemma integrableOn_of_measurable_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hfin : μ s < ⊤) {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hbd : ∀ x ∈ s, ‖f x‖ ≤ C) : IntegrableOn f s μ := by
  have hfact : Fact (μ s < ⊤) := ⟨hfin⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall hbd))

private lemma exists_support_cone_bounds {φ : ℝ × ℝ → ℝ}
    (hφ : MeasureTheory.IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) (a b : ℝ) :
    ∃ t₀ t₁ M : ℝ, 0 < t₀ ∧ t₀ < t₁ ∧ 0 < M ∧ -M < a ∧ b < M ∧
      ∀ p ∈ tsupport φ, p.1 ∈ Set.Ioo t₀ t₁ ∧ |p.2 / p.1| < M := by
  let M₀ : ℝ := max |a| |b| + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have haM₀ : -M₀ < a := by linarith [neg_abs_le a, le_max_left |a| |b|]
  have hbM₀ : b < M₀ := by linarith [le_abs_self b, le_max_right |a| |b|]
  by_cases hne : (tsupport φ).Nonempty
  · have hK : IsCompact (tsupport φ) := hφ.hasCompactSupport.isCompact
    obtain ⟨pMin, hpMin_mem, hpMin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨pMax, _, hpMax⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
    have hpMin_pos : 0 < pMin.1 := (hφ.tsupport_subset hpMin_mem).1
    let t₀ : ℝ := pMin.1 / 2
    let t₁ : ℝ := max pMax.1 t₀ + 1
    have ht₀_pos : 0 < t₀ := half_pos hpMin_pos
    let M : ℝ := max (max R 0 / t₀ + 1) M₀
    refine ⟨t₀, t₁, M, ht₀_pos, by linarith [le_max_right pMax.1 t₀],
      hM₀_pos.trans_le (le_max_right _ _), by linarith [le_max_right (max R 0 / t₀ + 1) M₀],
      hbM₀.trans_le (le_max_right _ _), fun p hp ↦ ?_⟩
    have ht_lo : t₀ < p.1 := (half_lt_self hpMin_pos).trans_le (hpMin hp)
    have ht_hi : p.1 < t₁ := by linarith [show p.1 ≤ pMax.1 from hpMax hp, le_max_left pMax.1 t₀]
    have hp_pos : 0 < p.1 := ht₀_pos.trans ht_lo
    have hx_le : |p.2| ≤ max R 0 := (Real.norm_eq_abs p.2 ▸ hR p hp).trans (le_max_left R 0)
    have hdiv : |p.2 / p.1| ≤ max R 0 / t₀ := by
      rw [abs_div, abs_of_pos hp_pos]
      exact (div_le_div_of_nonneg_left (le_max_right R 0) ht₀_pos ht_lo.le).trans'
        (div_le_div_of_nonneg_right hx_le hp_pos.le)
    exact ⟨⟨ht_lo, ht_hi⟩, by linarith [le_max_left (max R 0 / t₀ + 1) M₀]⟩
  · exact ⟨1, 2, M₀, zero_lt_one, one_lt_two, hM₀_pos, haM₀, hbM₀, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩

private lemma hasDerivAt_mul_ray {φ : ℝ × ℝ → ℝ} (hφ1 : ContDiff ℝ 1 φ) (t s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ * φ (τ, τ * s))
      (φ (t, t * s) + t * (deriv (fun τ ↦ φ (τ, t * s)) t +
        s * deriv (fun x ↦ φ (t, x)) (t * s))) t := by
  have hd := (hφ1.differentiable one_ne_zero (t, t * s)).hasFDerivAt
  have hray : HasDerivAt (fun τ : ℝ ↦ φ (τ, τ * s))
      (deriv (fun τ ↦ φ (τ, t * s)) t + s * deriv (fun x ↦ φ (t, x)) (t * s)) t := by
    refine (hd.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk ((hasDerivAt_id t).mul_const s))).congr_deriv ?_
    rw [deriv_fst_contDiff hφ1 t (t * s), deriv_snd_contDiff hφ1 t (t * s),
      show ((1 : ℝ), 1 * s) = (1, 0) + s • (0, 1) by ext <;> simp, map_add, map_smul, smul_eq_mul]
  exact ((hasDerivAt_id t).fun_mul hray).congr_deriv (by simp)

private lemma hasDerivAt_rayTestIntegral {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t₀ t₁ : ℝ) :
    let Ψ : ℝ → ℝ := fun s ↦ ∫ t in t₀..t₁, φ (t, t * s)
    let Ψ' : ℝ → ℝ := fun s ↦ ∫ t in t₀..t₁, t * deriv (fun x ↦ φ (t, x)) (t * s)
    Continuous Ψ ∧ Continuous Ψ' ∧ ∀ s : ℝ, HasDerivAt Ψ (Ψ' s) s := by
  intro Ψ Ψ'
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hcomp_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ φ (q.2, q.2 * q.1)) :=
    hφ.comp (contDiff_snd.prodMk (contDiff_snd.mul contDiff_fst))
  have hΨ_cont : Continuous Ψ :=
    (hcomp_cd.parametric_intervalIntegral (a := t₀) (b := t₁)).continuous
  have hΨ'_cont : Continuous Ψ' := by
    have hcd0 : ContDiff ℝ (0 : ℕ∞)
        (fun q : ℝ × ℝ ↦ q.2 * deriv (fun x ↦ φ (q.2, x)) (q.2 * q.1)) :=
      contDiff_zero.mpr <| by
        simp_rw [deriv_snd_contDiff hφ1]
        exact continuous_snd.mul (((hφ1.continuous_fderiv one_ne_zero).comp
          (continuous_snd.prodMk (continuous_snd.mul continuous_fst))).clm_apply continuous_const)
    exact (hcd0.parametric_intervalIntegral (a := t₀) (b := t₁)).continuous
  refine ⟨hΨ_cont, hΨ'_cont, fun s ↦ ?_⟩
  let F : ℝ → ℝ → ℝ := fun σ t ↦ φ (t, t * σ)
  have hFd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := F) (x₀ := s) (u := Set.univ) Filter.univ_mem (a := t₀) (b := t₁)
    (hcomp_cd.of_le (by simp)).contDiffOn
  have hpoint : ∀ t : ℝ, fderiv ℝ (fun σ ↦ F σ t) s =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (t * deriv (fun x ↦ φ (t, x)) (t * s)) := by
    intro t
    have h1 : ContDiff ℝ 1 (fun x ↦ φ (t, x)) := hφ1.comp (contDiff_const.prodMk contDiff_id)
    have hmul_t : HasDerivAt (fun σ : ℝ ↦ t * σ) t s := by simpa using (hasDerivAt_id s).const_mul t
    have hd_slice : HasDerivAt (fun σ ↦ φ (t, t * σ))
        (t * deriv (fun x ↦ φ (t, x)) (t * s)) s :=
      (((h1.differentiable one_ne_zero (t * s)).hasDerivAt).comp s hmul_t).congr_deriv
        (mul_comm _ _)
    rw [show F = fun σ t ↦ φ (t, t * σ) from rfl, hd_slice.hasFDerivAt.fderiv]
    ext; simp
  have hint_clm : IntervalIntegrable (fun t ↦ fderiv ℝ (fun σ ↦ F σ t) s) volume t₀ t₁ := by
    simp_rw [hpoint]
    refine (Continuous.intervalIntegrable ?_ t₀ t₁)
    refine (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp ?_
    simp_rw [deriv_snd_contDiff hφ1]
    exact continuous_id.mul (((hφ1.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk (continuous_id.mul continuous_const))).clm_apply continuous_const)
  have heval : (∫ t in t₀..t₁, fderiv ℝ (fun σ ↦ F σ t) s) (1 : ℝ) = Ψ' s := by
    have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_clm
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ t in t₀..t₁, fderiv ℝ (fun σ ↦ F σ t) s) = Ψ' s
    rw [← happ]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [hpoint t]
  have hd := hFd.hasDerivAt
  rwa [heval] at hd

private lemma sum_intervalIntegral_fin {N : ℕ} (pts : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    ∑ r : Fin N, ∫ s in (pts r.castSucc)..(pts r.succ), f s =
      ∫ s in (pts 0)..(pts (Fin.last N)), f s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j ↦ pts j.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hprev
    rw [hprev]
    exact intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)

private lemma sum_piecewise_sub_eq_jumps {N : ℕ} (pts : Fin (N + 2) → ℝ)
    (Φ : Fin (N + 1) → ℝ → ℝ)
    (h0 : Φ 0 (pts 0) = 0) (hlast : Φ (Fin.last N) (pts (Fin.last (N + 1))) = 0) :
    ∑ r : Fin (N + 1), (Φ r (pts r.succ) - Φ r (pts r.castSucc)) =
      - ∑ j : Fin N, (Φ j.succ (pts j.castSucc.succ) - Φ j.castSucc (pts j.castSucc.succ)) := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (f := fun r : Fin (N + 1) ↦ Φ r (pts r.castSucc))]
  simp only [Fin.succ_last, Fin.castSucc_zero, Fin.castSucc_succ, hlast, h0, add_zero, zero_add,
    Finset.sum_sub_distrib]
  ring

private lemma sector_intervalIntegral_eq_sub {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : Continuous F)
    {Ψ Ψ' : ℝ → ℝ} (hΨ_cont : Continuous Ψ) (hΨ'_cont : Continuous Ψ')
    (hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ (Ψ' s) s)
    {w p : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hw_eq : ∀ s ∈ Set.Ioo a b, w s = p s) (hp_cont : ContinuousOn p (Set.Icc a b))
    (hp_ode : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ p s ∧ DifferentiableAt ℝ (F ∘ p) s ∧
      deriv (F ∘ p) s = s • deriv p s)
    (i : Fin n) :
    ∫ s in a..b, (Ψ' s * (F (w s) i - s * w s i) - Ψ s * w s i) =
      Ψ b * (F (p b) i - b * p b i) - Ψ a * (F (p a) i - a * p a i) := by
  let g : ℝ → ℝ := fun s ↦ F (p s) i - s * p s i
  let Φ : ℝ → ℝ := fun s ↦ Ψ s * g s
  let Φ' : ℝ → ℝ := fun s ↦ Ψ' s * g s - Ψ s * p s i
  have hpi_cont : ContinuousOn (fun s ↦ p s i) (Set.Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hp_cont
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (hF.comp_continuousOn hp_cont)).sub (continuousOn_id.mul hpi_cont)
  have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := hΨ_cont.continuousOn.mul hg_cont
  have hΦ'_cont : ContinuousOn Φ' (Set.Icc a b) :=
    (hΨ'_cont.continuousOn.mul hg_cont).sub (hΨ_cont.continuousOn.mul hpi_cont)
  have hae : ∀ᵐ s : ℝ, s ∈ Set.uIoc a b →
      Ψ' s * (F (w s) i - s * w s i) - Ψ s * w s i = Φ' s := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := b))] with s hsb hs
    rw [Set.uIoc_of_le hab] at hs
    simp only [Φ', g, hw_eq s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩]
  rw [intervalIntegral.integral_congr_ae hae]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont (fun s hs ↦ ?_)
    (hΦ'_cont.intervalIntegrable_of_Icc hab)
  obtain ⟨hpd, hFpd, hode⟩ := hp_ode s hs
  have hpi_d : HasDerivAt (fun σ ↦ p σ i) (deriv p s i) s := hasDerivAt_coord hpd.hasDerivAt i
  have hFpi_d : HasDerivAt (fun σ ↦ F (p σ) i) (s * deriv p s i) s :=
    (hasDerivAt_coord hFpd.hasDerivAt i).congr_deriv (by simp [hode])
  have hg_d : HasDerivAt g (-p s i) s :=
    (hFpi_d.fun_sub ((hasDerivAt_id s).fun_mul hpi_d)).congr_deriv (by simp)
  exact ((hΨ_deriv s).fun_mul hg_d).congr_deriv (by dsimp only [Φ']; ring)

private def fanExtBreakpoint {m : ℕ} (M : ℝ) (ξ : Fin (m + 1) → ℝ) : Fin (m + 3) → ℝ :=
  Fin.cases (-M) (Fin.lastCases M ξ)

private lemma fanExtBreakpoint_zero {m : ℕ} (M : ℝ) (ξ : Fin (m + 1) → ℝ) :
    fanExtBreakpoint M ξ 0 = -M := by rfl

private lemma fanExtBreakpoint_succ_castSucc {m : ℕ} (M : ℝ) (ξ : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) : fanExtBreakpoint M ξ j.castSucc.succ = ξ j := by
  simp [fanExtBreakpoint]

private lemma fanExtBreakpoint_zero_succ {m : ℕ} (M : ℝ) (ξ : Fin (m + 1) → ℝ) :
    fanExtBreakpoint M ξ (0 : Fin (m + 2)).succ = ξ 0 :=
  fanExtBreakpoint_succ_castSucc M ξ 0

private lemma fanExtBreakpoint_castSucc_succ_succ {m : ℕ} (M : ℝ) (ξ : Fin (m + 1) → ℝ)
    (k : Fin m) : fanExtBreakpoint M ξ k.castSucc.succ.succ = ξ k.succ :=
  fanExtBreakpoint_succ_castSucc M ξ k.succ

private lemma fanExtBreakpoint_last {m : ℕ} (M : ℝ) (ξ : Fin (m + 1) → ℝ) :
    fanExtBreakpoint M ξ (Fin.last (m + 2)) = M := by
  change Fin.cases (-M) (Fin.lastCases M ξ) (Fin.last (m + 1)).succ = M
  rw [Fin.cases_succ, Fin.lastCases_last]

private lemma fanExtPiece_spec {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {uL uR : EuclideanSpace ℝ (Fin n)} {ξ : Fin (m + 1) → ℝ}
    {piece : Fin (m + 2) → ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w)
    {M : ℝ} (ha : -M < ξ 0) (hb : ξ (Fin.last m) < M) (r : Fin (m + 2)) :
    let pts := fanExtBreakpoint M ξ
    pts r.castSucc ≤ pts r.succ ∧
      (∀ s ∈ Set.Ioo (pts r.castSucc) (pts r.succ), w s = piece r s) ∧
      ContinuousOn (piece r) (Set.Icc (pts r.castSucc) (pts r.succ)) ∧
      (∀ s ∈ Set.Ioo (pts r.castSucc) (pts r.succ),
        DifferentiableAt ℝ (piece r) s ∧ DifferentiableAt ℝ (F ∘ piece r) s ∧
          deriv (F ∘ piece r) s = s • deriv (piece r) s) := by
  dsimp only
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) r
  · rw [Fin.castSucc_zero, fanExtBreakpoint_zero, fanExtBreakpoint_zero_succ,
      show piece 0 = fun _ ↦ uL from funext hfan.piece_zero,
      show F ∘ (fun _ : ℝ ↦ uL) = fun _ ↦ F uL from rfl]
    exact ⟨ha.le, fun _ hs ↦ hfan.eq_uL_of_lt hs.2, continuousOn_const, fun _ _ ↦ by simp⟩
  · rw [Fin.castSucc_succ, fanExtBreakpoint_succ_castSucc,
      Fin.succ_last, Fin.succ_last, fanExtBreakpoint_last,
      show piece (Fin.last (m + 1)) = fun _ ↦ uR from funext hfan.piece_last,
      show F ∘ (fun _ : ℝ ↦ uR) = fun _ ↦ F uR from rfl]
    exact ⟨hb.le, fun _ hs ↦ hfan.eq_uR_of_gt hs.1, continuousOn_const, fun _ _ ↦ by simp⟩
  · rw [Fin.castSucc_succ, fanExtBreakpoint_succ_castSucc, fanExtBreakpoint_castSucc_succ_succ]
    exact ⟨hfan.monotone k.castSucc_le_succ, fun _ hs ↦ hfan.eq_piece_of_mem_Ioo k hs,
      hfan.continuousOn_piece k, fun _ hs ↦ ⟨hfan.differentiableAt_piece k hs,
        hfan.differentiableAt_flux_comp_piece k hs, hfan.deriv_flux_comp_piece k hs⟩⟩

private lemma raySlice_fubini_eq {φ : ℝ × ℝ → ℝ}
    (hφ : MeasureTheory.IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {wi Fi : ℝ → ℝ} {Bwi BFi : ℝ} (hwi_meas : Measurable wi) (hFi_meas : Measurable Fi)
    (hwi_bd : ∀ s : ℝ, ‖wi s‖ ≤ Bwi) (hFi_bd : ∀ s : ℝ, ‖Fi s‖ ≤ BFi)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁) (hM : 0 < M)
    (hsupp : ∀ p ∈ tsupport φ, p.1 ∈ Set.Ioo t₀ t₁ ∧ |p.2 / p.1| < M)
    (hH_int : Integrable (fun p : ℝ × ℝ ↦
      deriv (fun t ↦ φ (t, p.2)) p.1 * wi (p.2 / p.1) +
        deriv (fun x ↦ φ (p.1, x)) p.2 * Fi (p.2 / p.1)) volume) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (deriv (fun t ↦ φ (t, p.2)) p.1 * wi (p.2 / p.1) +
          deriv (fun x ↦ φ (p.1, x)) p.2 * Fi (p.2 / p.1)) =
      ∫ s in (-M)..M,
        ((∫ t in t₀..t₁, t * deriv (fun x ↦ φ (t, x)) (t * s)) * (Fi s - s * wi s) -
          (∫ t in t₀..t₁, φ (t, t * s)) * wi s) := by
  let H : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun t ↦ φ (t, p.2)) p.1 * wi (p.2 / p.1) +
      deriv (fun x ↦ φ (p.1, x)) p.2 * Fi (p.2 / p.1)
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hH_zero : ∀ p : ℝ × ℝ, p ∉ tsupport φ → H p = 0 := fun p hp ↦ by
    simp [H, deriv_fst_contDiff hφ1, deriv_snd_contDiff hφ1,
      MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hp]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
      hH_zero p fun hm ↦ hp (hφ.tsupport_subset hm),
    Measure.volume_eq_prod, integral_prod H (by rwa [← Measure.volume_eq_prod]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc t₀ t₁) fun t ht ↦ by
      have h0 : ∀ x : ℝ, H (t, x) = 0 := fun x ↦ hH_zero (t, x) fun hm ↦
        ht ⟨(hsupp (t, x) hm).1.1, (hsupp (t, x) hm).1.2.le⟩
      simp [h0]]
  let K' : ℝ × ℝ → ℝ := fun q ↦
    q.1 * (deriv (fun τ ↦ φ (τ, q.1 * q.2)) q.1 * wi q.2 +
      deriv (fun x ↦ φ (q.1, x)) (q.1 * q.2) * Fi q.2)
  have hslice_x : ∀ t ∈ Set.Ioc t₀ t₁,
      ∫ x : ℝ, H (t, x) = ∫ s in Set.Ioc (-M) M, K' (t, s) := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans ht.1
    have hmul := Measure.integral_comp_mul_left (fun x ↦ H (t, x)) t
    rw [abs_inv, abs_of_pos ht_pos, smul_eq_mul] at hmul
    have hx_eq : ∫ x : ℝ, H (t, x) = ∫ s : ℝ, t * H (t, t * s) := by
      calc ∫ x : ℝ, H (t, x) = t * (t⁻¹ * ∫ x : ℝ, H (t, x)) := by field_simp [ht_pos.ne']
        _ = t * ∫ s : ℝ, H (t, t * s) := by rw [hmul]
        _ = ∫ s : ℝ, t * H (t, t * s) := by rw [← integral_const_mul]
    rw [hx_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-M) M) fun s hs ↦ by
      rw [hH_zero (t, t * s) fun hm ↦ ?_, mul_zero]
      have hbd := (hsupp (t, t * s) hm).2
      rw [mul_div_cancel_left₀ s ht_pos.ne', abs_lt] at hbd
      exact hs ⟨hbd.1, hbd.2.le⟩]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      simp [K', H, mul_div_cancel_left₀ s ht_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioc hslice_x]
  have hK'_int : Integrable K'
      ((volume.restrict (Set.Ioc t₀ t₁)).prod (volume.restrict (Set.Ioc (-M) M))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    let c1 : ℝ × ℝ → ℝ := fun q ↦ q.1 * fderiv ℝ φ (q.1, q.1 * q.2) (1, 0)
    let c2 : ℝ × ℝ → ℝ := fun q ↦ q.1 * fderiv ℝ φ (q.1, q.1 * q.2) (0, 1)
    have hc1 : Continuous c1 := continuous_fst.mul (((hφ1.continuous_fderiv one_ne_zero).comp
      (continuous_fst.prodMk (continuous_fst.mul continuous_snd))).clm_apply continuous_const)
    have hc2 : Continuous c2 := continuous_fst.mul (((hφ1.continuous_fderiv one_ne_zero).comp
      (continuous_fst.prodMk (continuous_fst.mul continuous_snd))).clm_apply continuous_const)
    have hK'_eq2 : K' = fun q ↦ c1 q * wi q.2 + c2 q * Fi q.2 := by
      ext ⟨t, s⟩; simp [K', c1, c2, deriv_fst_contDiff hφ1, deriv_snd_contDiff hφ1]; ring
    rw [hK'_eq2]
    let rectC : Set (ℝ × ℝ) := Set.Icc t₀ t₁ ×ˢ Set.Icc (-M) M
    obtain ⟨B1, hB1⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact rectC)
      |>.exists_bound_of_continuousOn hc1.continuousOn
    obtain ⟨B2, hB2⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact rectC)
      |>.exists_bound_of_continuousOn hc2.continuousOn
    refine integrableOn_of_measurable_bound (measurableSet_Ioc.prod measurableSet_Ioc)
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
      ((hc1.measurable.mul (hwi_meas.comp measurable_snd)).add
        (hc2.measurable.mul (hFi_meas.comp measurable_snd)))
      (C := max B1 0 * Bwi + max B2 0 * BFi) fun q hq ↦ ?_
    have hqC : q ∈ rectC := ⟨Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul ((hB1 q hqC).trans (le_max_left B1 0)) (hwi_bd q.2)
        (norm_nonneg _) (le_max_right B1 0)
    · rw [norm_mul]
      exact mul_le_mul ((hB2 q hqC).trans (le_max_left B2 0)) (hFi_bd q.2)
        (norm_nonneg _) (le_max_right B2 0)
  rw [← integral_prod K' hK'_int, integral_prod_symm K' hK'_int,
    ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← intervalIntegral.integral_of_le ht₀₁.le]
  let A' : ℝ → ℝ := fun t ↦ φ (t, t * s) +
    t * (deriv (fun τ ↦ φ (τ, t * s)) t + s * deriv (fun x ↦ φ (t, x)) (t * s))
  have hK'_decomp : ∀ t : ℝ, K' (t, s) =
      (A' t * wi s - φ (t, t * s) * wi s) +
        (t * deriv (fun x ↦ φ (t, x)) (t * s)) * (Fi s - s * wi s) := fun t ↦ by
    dsimp only [K', A']; ring
  have hφ_ray_cont : Continuous (fun t : ℝ ↦ φ (t, t * s)) :=
    hφ1.continuous.comp (continuous_id.prodMk (continuous_id.mul continuous_const))
  have htx_cont : Continuous (fun t : ℝ ↦ t * deriv (fun x ↦ φ (t, x)) (t * s)) := by
    simp_rw [deriv_snd_contDiff hφ1]
    exact continuous_id.mul (((hφ1.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk (continuous_id.mul continuous_const))).clm_apply continuous_const)
  have hA'_cont : Continuous A' := by
    dsimp only [A']; simp_rw [deriv_fst_contDiff hφ1, deriv_snd_contDiff hφ1]
    have hf1 : Continuous (fun t : ℝ ↦ fderiv ℝ φ (t, t * s) (1, 0)) :=
      ((hφ1.continuous_fderiv one_ne_zero).comp
        (continuous_id.prodMk (continuous_id.mul continuous_const))).clm_apply continuous_const
    have hf2 : Continuous (fun t : ℝ ↦ fderiv ℝ φ (t, t * s) (0, 1)) :=
      ((hφ1.continuous_fderiv one_ne_zero).comp
        (continuous_id.prodMk (continuous_id.mul continuous_const))).clm_apply continuous_const
    exact hφ_ray_cont.add (continuous_id.mul (hf1.add (continuous_const.mul hf2)))
  have hiA : IntervalIntegrable A' volume t₀ t₁ := hA'_cont.intervalIntegrable t₀ t₁
  have hiφ : IntervalIntegrable (fun t ↦ φ (t, t * s)) volume t₀ t₁ :=
    hφ_ray_cont.intervalIntegrable t₀ t₁
  have hitx : IntervalIntegrable (fun t ↦ t * deriv (fun x ↦ φ (t, x)) (t * s)) volume t₀ t₁ :=
    htx_cont.intervalIntegrable t₀ t₁
  simp_rw [hK'_decomp]
  rw [intervalIntegral.integral_add ((hiA.mul_const (wi s)).sub (hiφ.mul_const (wi s)))
      (hitx.mul_const (Fi s - s * wi s)),
    intervalIntegral.integral_sub (hiA.mul_const (wi s)) (hiφ.mul_const (wi s)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_mul_ray hφ1 t s) hiA,
    MeasureTheory.eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl t₁ (hsupp (t₁, t₁ * s) hm).1.2,
    MeasureTheory.eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl t₀ (hsupp (t₀, t₀ * s) hm).1.1]
  ring

private lemma fan_rayIntegral_eq_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {uL uR : EuclideanSpace ℝ (Fin n)} {m : ℕ} {ξ : Fin (m + 1) → ℝ}
    {piece : Fin (m + 2) → ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : Continuous F) (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w)
    {Cw CF : ℝ} (hCw : ∀ s : ℝ, ‖w s‖ ≤ Cw) (hFw : ∀ s : ℝ, ‖F (w s)‖ ≤ CF)
    {M : ℝ} (haM : -M < ξ 0) (hbM : ξ (Fin.last m) < M)
    {Ψ Ψ' : ℝ → ℝ} (hΨ_cont : Continuous Ψ) (hΨ'_cont : Continuous Ψ')
    (hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ (Ψ' s) s)
    (hΨ_negM : Ψ (-M) = 0) (hΨ_M : Ψ M = 0) (i : Fin n) :
    ∫ s in (-M)..M, (Ψ' s * (F (w s) i - s * w s i) - Ψ s * w s i) = 0 := by
  let wi : ℝ → ℝ := fun s ↦ w s i
  let Fi : ℝ → ℝ := fun s ↦ F (w s) i
  have hwi_meas : Measurable wi := (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hfan.measurable
  have hFi_meas : Measurable Fi :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hF.measurable.comp hfan.measurable)
  have hwi_bd : ∀ s : ℝ, ‖wi s‖ ≤ max Cw 0 := fun s ↦
    (PiLp.norm_apply_le (w s) i).trans ((hCw s).trans (le_max_left Cw 0))
  have hFi_bd : ∀ s : ℝ, ‖Fi s‖ ≤ max CF 0 := fun s ↦
    (PiLp.norm_apply_le (F (w s)) i).trans ((hFw s).trans (le_max_left CF 0))
  let S : ℝ → ℝ := fun s ↦ Ψ' s * (Fi s - s * wi s) - Ψ s * wi s
  have hS_int : ∀ a b : ℝ, IntervalIntegrable S volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    obtain ⟨BΨ, hBΨ⟩ := isCompact_uIcc (a := a) (b := b) |>.exists_bound_of_continuousOn
      hΨ_cont.continuousOn
    obtain ⟨BΨ', hBΨ'⟩ := isCompact_uIcc (a := a) (b := b) |>.exists_bound_of_continuousOn
      hΨ'_cont.continuousOn
    let Babs : ℝ := max |a| |b|
    refine integrableOn_of_measurable_bound measurableSet_uIoc measure_Ioc_lt_top
      ((hΨ'_cont.measurable.mul (hFi_meas.sub (measurable_id.mul hwi_meas))).sub
        (hΨ_cont.measurable.mul hwi_meas))
      (C := max BΨ' 0 * (max CF 0 + Babs * max Cw 0) + max BΨ 0 * max Cw 0) fun s hs ↦ ?_
    have hs_cc : s ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hs
    have hs_abs : ‖s‖ ≤ Babs := by
      rw [Real.norm_eq_abs, abs_le]
      rcases Set.mem_uIcc.mp hs_cc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [neg_abs_le a, neg_abs_le b, le_max_left |a| |b|, le_max_right |a| |b|],
          by linarith [le_abs_self a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|]⟩
    dsimp only [S]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul ((hBΨ' s hs_cc).trans (le_max_left BΨ' 0))
        ((norm_sub_le _ _).trans (add_le_add (hFi_bd s) ?_)) (norm_nonneg _) (le_max_right BΨ' 0)
      rw [norm_mul]
      exact mul_le_mul hs_abs (hwi_bd s) (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul ((hBΨ s hs_cc).trans (le_max_left BΨ 0)) (hwi_bd s)
        (norm_nonneg _) (le_max_right BΨ 0)
  let pts : Fin (m + 3) → ℝ := fanExtBreakpoint M ξ
  have hpts0 : pts 0 = -M := fanExtBreakpoint_zero M ξ
  have hpts_last : pts (Fin.last (m + 2)) = M := fanExtBreakpoint_last M ξ
  change ∫ s in (-M)..M, S s = 0
  rw [← hpts0, ← hpts_last, ← sum_intervalIntegral_fin pts hS_int]
  let Φsec : Fin (m + 2) → ℝ → ℝ := fun r s ↦ Ψ s * (F (piece r s) i - s * piece r s i)
  have hsec_eq : ∀ r : Fin (m + 2),
      ∫ s in (pts r.castSucc)..(pts r.succ), S s =
        Φsec r (pts r.succ) - Φsec r (pts r.castSucc) := fun r ↦ by
    obtain ⟨hle, heq, hcont, hode⟩ := fanExtPiece_spec hfan haM hbM r
    exact sector_intervalIntegral_eq_sub hF hΨ_cont hΨ'_cont hΨ_deriv hle heq hcont hode i
  simp_rw [hsec_eq]
  rw [sum_piecewise_sub_eq_jumps pts Φsec
      (by simp [Φsec, hpts0, hΨ_negM]) (by simp [Φsec, hpts_last, hΨ_M]),
    neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [show pts j.castSucc.succ = ξ j from fanExtBreakpoint_succ_castSucc M ξ j]
  have hrh := MeasureTheory.satisfiesRankineHugoniot_iff.mp (hfan.satisfiesRankineHugoniot j)
  have hrh_i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hrh
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hrh_i
  have hdiff : (F (piece j.succ (ξ j)) i - ξ j * piece j.succ (ξ j) i) -
      (F (piece j.castSucc (ξ j)) i - ξ j * piece j.castSucc (ξ j) i) = 0 := by linarith
  dsimp only [Φsec]
  rw [← mul_sub, hdiff, mul_zero]

/-- **Theorem 1 (Distributional weak conservation solution for self-similar Riemann fans)**:
for any continuous flux $F : \mathbb{R}^n \to \mathbb{R}^n$ and any self-similar Riemann fan
profile $w$ satisfying `IsSelfSimilarRiemannFan F uL uR m ξ piece w`, the space-time field
$(t, x) \mapsto w(x / t)$ is a distributional weak solution of
$\partial_t u + \partial_x F(u) = 0$ on $(0, \infty) \times \mathbb{R}$. -/
theorem IsSelfSimilarRiemannFan.isWeakConservationSolutionOn {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {uL uR : EuclideanSpace ℝ (Fin n)} {m : ℕ} {ξ : Fin (m + 1) → ℝ}
    {piece : Fin (m + 2) → ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : Continuous F) (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) :
    MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
      (fun p : ℝ × ℝ ↦ w (p.2 / p.1)) := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let u : ℝ × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦ w (p.2 / p.1)
  obtain ⟨Cw, hCw⟩ := hfan.exists_norm_le
  have hu_meas : Measurable u := hfan.measurable.comp (measurable_snd.div measurable_fst)
  have hu_top : MemLp u ∞ volume :=
    memLp_top_of_bound hu_meas.aestronglyMeasurable Cw
      (Filter.Eventually.of_forall fun p ↦ hCw (p.2 / p.1))
  obtain ⟨CF, hCF⟩ := (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max Cw 0))
    |>.exists_bound_of_continuousOn hF.continuousOn
  have hFw_le : ∀ s : ℝ, ‖F (w s)‖ ≤ max CF 0 := fun s ↦
    (hCF (w s) (by simp [(hCw s).trans (le_max_left Cw 0)])).trans (le_max_left CF 0)
  have hFu_top : MemLp (F ∘ u) ∞ volume :=
    memLp_top_of_bound (hF.measurable.comp hu_meas).aestronglyMeasurable (max CF 0)
      (Filter.Eventually.of_forall fun p ↦ hFw_le (p.2 / p.1))
  rw [MeasureTheory.isWeakConservationSolutionOn_iff]
  refine ⟨(hu_top.locallyIntegrable le_top).locallyIntegrableOn D,
    (hFu_top.locallyIntegrable le_top).locallyIntegrableOn D, fun φ hφ ↦ ?_⟩
  have hΦ_int : Integrable (fun p : ℝ × ℝ ↦
      deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
        deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p)) volume :=
    ((MeasureTheory.integrable_deriv_t_smoothCompactTest hφ).smul_of_top_left hu_top).add
      ((MeasureTheory.integrable_deriv_x_smoothCompactTest hφ).smul_of_top_left hFu_top)
  ext i
  rw [PiLp.zero_apply]
  change EuclideanSpace.proj (𝕜 := ℝ) i (∫ p in D,
    (deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
      deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p))) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hΦ_int.integrableOn]
  let wi : ℝ → ℝ := fun s ↦ w s i
  let Fi : ℝ → ℝ := fun s ↦ F (w s) i
  have hH_eq : (fun p : ℝ × ℝ ↦ EuclideanSpace.proj (𝕜 := ℝ) i
      (deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
        deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p))) =
      fun p ↦ deriv (fun t ↦ φ (t, p.2)) p.1 * wi (p.2 / p.1) +
        deriv (fun x ↦ φ (p.1, x)) p.2 * Fi (p.2 / p.1) := by
    ext p; simp [wi, Fi, u]
  rw [hH_eq]
  have hH_int : Integrable (fun p : ℝ × ℝ ↦
      deriv (fun t ↦ φ (t, p.2)) p.1 * wi (p.2 / p.1) +
        deriv (fun x ↦ φ (p.1, x)) p.2 * Fi (p.2 / p.1)) volume := by
    rw [← hH_eq]; exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hΦ_int
  obtain ⟨t₀, t₁, M, ht₀, ht₀₁, hM, haM, hbM, hsupp⟩ :=
    exists_support_cone_bounds hφ (ξ 0) (ξ (Fin.last m))
  rw [raySlice_fubini_eq (wi := wi) (Fi := Fi) hφ
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hfan.measurable)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hF.measurable.comp hfan.measurable))
    (fun s ↦ (PiLp.norm_apply_le (w s) i).trans ((hCw s).trans (le_max_left Cw 0)))
    (fun s ↦ (PiLp.norm_apply_le (F (w s)) i).trans (hFw_le s))
    ht₀ ht₀₁ hM hsupp hH_int]
  obtain ⟨hΨ_cont, hΨ'_cont, hΨ_deriv⟩ := hasDerivAt_rayTestIntegral hφ.contDiff t₀ t₁
  have hΨ_end : ∀ s₀ : ℝ, |s₀| = M → (∫ t in t₀..t₁, φ (t, t * s₀)) = 0 := fun s₀ hs₀ ↦ by
    rw [intervalIntegral.integral_of_le ht₀₁.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      have ht_pos : 0 < t := ht₀.trans ht.1
      exact MeasureTheory.eq_zero_of_notMem_tsupport fun hm ↦ by
        have hbd := (hsupp (t, t * s₀) hm).2
        rw [mul_div_cancel_left₀ s₀ ht_pos.ne', hs₀] at hbd
        exact lt_irrefl M hbd
  exact fan_rayIntegral_eq_zero hF hfan hCw hFw_le haM hbM hΨ_cont hΨ'_cont hΨ_deriv
    (hΨ_end (-M) (by rw [abs_neg, abs_of_pos hM])) (hΨ_end M (abs_of_pos hM)) i

end WeakSolution

/-! ### Section 3: Classical Conservation Law on Open Sector Wedges -/

section ClassicalWedges

variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {uL uR : EuclideanSpace ℝ (Fin n)} {m : ℕ} {ξ : Fin (m + 1) → ℝ}
  {piece : Fin (m + 2) → ℝ → EuclideanSpace ℝ (Fin n)}
  {w : ℝ → EuclideanSpace ℝ (Fin n)}

/-- **Theorem 2a (Classical conservation law on interior sector wedges)**:
for every interior sector $k \in \mathrm{Fin}\, m$, the self-similar fan $(t, x) \mapsto w(x / t)$
satisfies the classical 1D flux conservation system $\partial_t u + \partial_x F(u) = 0$ on the
open space-time wedge $\{(t, x) \mid t > 0 \wedge \xi_k t < x < \xi_{k+1} t\}$. -/
theorem IsSelfSimilarRiemannFan.satisfiesFluxConservationSystem_wedge
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) (k : Fin m) :
    PaperLib.Analysis.PDE.HyperbolicGTV.SatisfiesFluxConservationSystem
      (fun v ↦ F (WithLp.toLp 2 v)) (fun t x ↦ w (x / t))
      {p : ℝ × ℝ | 0 < p.1 ∧ ξ k.castSucc * p.1 < p.2 ∧ p.2 < ξ k.succ * p.1} := by
  rw [PaperLib.Analysis.PDE.HyperbolicGTV.satisfiesFluxConservationSystem_iff]
  rintro ⟨t, x⟩ ⟨ht, hlo, hhi⟩ i
  dsimp only at ht hlo hhi ⊢
  have hs_mem : x / t ∈ Set.Ioo (ξ k.castSucc) (ξ k.succ) :=
    ⟨(lt_div_iff₀ ht).mpr hlo, (div_lt_iff₀ ht).mpr hhi⟩
  have hopen_t : IsOpen {τ : ℝ | 0 < τ ∧ ξ k.castSucc * τ < x ∧ x < ξ k.succ * τ} :=
    isOpen_Ioi.inter ((isOpen_lt (continuous_const.mul continuous_id) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
  have heq_t : (fun τ : ℝ ↦ (w (x / τ) : Fin n → ℝ) i) =ᶠ[nhds t]
      fun τ ↦ piece k.castSucc.succ (x / τ) i := by
    filter_upwards [hopen_t.mem_nhds ⟨ht, hlo, hhi⟩] with τ ⟨hτ, hτ_lo, hτ_hi⟩
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (hfan.eq_piece_of_mem_Ioo k ⟨(lt_div_iff₀ hτ).mpr hτ_lo, (div_lt_iff₀ hτ).mpr hτ_hi⟩)
  have heq_x : (fun y : ℝ ↦ (F (w (y / t)) : Fin n → ℝ) i) =ᶠ[nhds x]
      ((fun σ ↦ (F ∘ piece k.castSucc.succ) σ i) ∘ fun y : ℝ ↦ id y / t) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩] with y ⟨hy_lo, hy_hi⟩
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ F v i)
      (hfan.eq_piece_of_mem_Ioo k ⟨(lt_div_iff₀ ht).mpr hy_lo, (div_lt_iff₀ ht).mpr hy_hi⟩)
  have hpi_d : HasDerivAt (fun σ ↦ piece k.castSucc.succ σ i)
      (deriv (piece k.castSucc.succ) (x / t) i) (x / t) :=
    hasDerivAt_coord (hfan.differentiableAt_piece k hs_mem).hasDerivAt i
  have hFpi_d : HasDerivAt (fun σ ↦ (F ∘ piece k.castSucc.succ) σ i)
      ((x / t) * deriv (piece k.castSucc.succ) (x / t) i) (x / t) :=
    (hasDerivAt_coord (hfan.differentiableAt_flux_comp_piece k hs_mem).hasDerivAt i).congr_deriv
      (by simp [hfan.deriv_flux_comp_piece k hs_mem])
  have hdt : HasDerivAt (fun τ : ℝ ↦ (w (x / τ) : Fin n → ℝ) i)
      (deriv (piece k.castSucc.succ) (x / t) i * (-x / t ^ 2)) t :=
    (hpi_d.comp t (((hasDerivAt_const t x).fun_div (hasDerivAt_id t) ht.ne').congr_deriv
      (by simp))).congr_of_eventuallyEq heq_t
  have hdx : HasDerivAt (fun y : ℝ ↦ (F (w (y / t)) : Fin n → ℝ) i)
      (((x / t) * deriv (piece k.castSucc.succ) (x / t) i) * (1 / t)) x :=
    (hFpi_d.comp x ((hasDerivAt_id x).div_const t)).congr_of_eventuallyEq heq_x
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  field_simp [ht.ne']
  ring

private lemma satisfiesFluxConservationSystem_of_const_open {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (uConst : EuclideanSpace ℝ (Fin n)) (heq : ∀ p ∈ Ω, w (p.2 / p.1) = uConst) :
    PaperLib.Analysis.PDE.HyperbolicGTV.SatisfiesFluxConservationSystem
      (fun v ↦ F (WithLp.toLp 2 v)) (fun t x ↦ w (x / t)) Ω := by
  rw [PaperLib.Analysis.PDE.HyperbolicGTV.satisfiesFluxConservationSystem_iff]
  rintro ⟨t, x⟩ hp i
  dsimp only
  have hdt : HasDerivAt (fun τ : ℝ ↦ (w (x / τ) : Fin n → ℝ) i) 0 t :=
    (hasDerivAt_const t (uConst i)).congr_of_eventuallyEq <| by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto t).eventually
        (hΩ.mem_nhds hp)] with τ hτ
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (heq (τ, x) hτ)
  have hdx : HasDerivAt (fun y : ℝ ↦ (F (w (y / t)) : Fin n → ℝ) i) 0 x :=
    (hasDerivAt_const x (F uConst i)).congr_of_eventuallyEq <| by
      filter_upwards [((continuous_const.prodMk continuous_id).tendsto x).eventually
        (hΩ.mem_nhds hp)] with y hy
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ F v i) (heq (t, y) hy)
  exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv, add_zero]⟩

/-- **Theorem 2b (Classical conservation law on the left constant wedge)**:
the self-similar fan $(t, x) \mapsto w(x / t)$ satisfies the classical conservation system on
$\{(t, x) \mid t > 0 \wedge x < \xi_0 t\}$. -/
theorem IsSelfSimilarRiemannFan.satisfiesFluxConservationSystem_leftWedge
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) :
    PaperLib.Analysis.PDE.HyperbolicGTV.SatisfiesFluxConservationSystem
      (fun v ↦ F (WithLp.toLp 2 v)) (fun t x ↦ w (x / t))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < ξ 0 * p.1} :=
  satisfiesFluxConservationSystem_of_const_open
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)))
    uL fun _ ⟨ht, hhi⟩ ↦ hfan.eq_uL_of_lt ((div_lt_iff₀ ht).mpr hhi)

/-- **Theorem 2c (Classical conservation law on the right constant wedge)**:
the self-similar fan $(t, x) \mapsto w(x / t)$ satisfies the classical conservation system on
$\{(t, x) \mid t > 0 \wedge \xi_m t < x\}$. -/
theorem IsSelfSimilarRiemannFan.satisfiesFluxConservationSystem_rightWedge
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) :
    PaperLib.Analysis.PDE.HyperbolicGTV.SatisfiesFluxConservationSystem
      (fun v ↦ F (WithLp.toLp 2 v)) (fun t x ↦ w (x / t))
      {p : ℝ × ℝ | 0 < p.1 ∧ ξ (Fin.last m) * p.1 < p.2} :=
  satisfiesFluxConservationSystem_of_const_open
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd))
    uR fun _ ⟨ht, hlo⟩ ↦ hfan.eq_uR_of_gt ((lt_div_iff₀ ht).mpr hlo)

end ClassicalWedges

/-! ### Section 4: Pointwise and $L^1([a, b])$ Convergence to the Riemann Step Datum -/

section InitialTrace

variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {uL uR : EuclideanSpace ℝ (Fin n)} {m : ℕ} {ξ : Fin (m + 1) → ℝ}
  {piece : Fin (m + 2) → ℝ → EuclideanSpace ℝ (Fin n)}
  {w : ℝ → EuclideanSpace ℝ (Fin n)}

/-- **Theorem 3a (Pointwise left initial trace)**: for every $x < 0$,
$\lim_{t \to 0^+} w(x / t) = u_L$. -/
theorem IsSelfSimilarRiemannFan.tendsto_riemannStep_of_neg
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) {x : ℝ} (hx : x < 0) :
    Filter.Tendsto (fun t : ℝ ↦ w (x / t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds uL) := by
  let B : ℝ := max (1 - ξ 0) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_xi : -B < ξ 0 := by linarith [le_max_left (1 - ξ 0) 1]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (neg_pos.mpr hx) hB_pos)] with t ⟨ht0, ht_lt⟩
  have hxt : x / t < -B :=
    (div_lt_iff₀ ht0).mpr (by linarith [(lt_div_iff₀' hB_pos).mp ht_lt])
  exact (hfan.eq_uL_of_lt (hxt.trans hB_xi)).symm

/-- **Theorem 3b (Pointwise right initial trace)**: for every $x > 0$,
$\lim_{t \to 0^+} w(x / t) = u_R$. -/
theorem IsSelfSimilarRiemannFan.tendsto_riemannStep_of_pos
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun t : ℝ ↦ w (x / t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds uR) := by
  let B : ℝ := max (ξ (Fin.last m) + 1) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_xi : ξ (Fin.last m) < B := by linarith [le_max_left (ξ (Fin.last m) + 1) 1]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hx hB_pos)] with t ⟨ht0, ht_lt⟩
  have hxt : B < x / t := (lt_div_iff₀ ht0).mpr ((lt_div_iff₀' hB_pos).mp ht_lt)
  exact (hfan.eq_uR_of_gt (hB_xi.trans hxt)).symm

/-- **Theorem 3c (Unified pointwise initial trace off $x = 0$)**: for every $x \neq 0$,
$\lim_{t \to 0^+} w(x / t)$ equals $u_L$ if $x < 0$ and $u_R$ if $x > 0$. -/
theorem IsSelfSimilarRiemannFan.tendsto_riemannStep_of_ne_zero
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ w (x / t)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if x < 0 then uL else uR)) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp only [hlt, ↓reduceIte]; exact hfan.tendsto_riemannStep_of_neg hlt
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]; exact hfan.tendsto_riemannStep_of_pos hgt

/-- **Theorem 3d ($L^1([a, b])$ convergence to the Riemann step datum as $t \to 0^+$)**:
for every compact interval $[a, b]$ ($a \le b$),
$\lim_{t \to 0^+} \int_a^b \|w(x / t) - u_0(x)\|\,\mathrm{d}x = 0$, where
$u_0(x) = u_L$ for $x < 0$ and $u_0(x) = u_R$ for $x \ge 0$. -/
theorem IsSelfSimilarRiemannFan.tendsto_l1_riemannStep
    (hfan : IsSelfSimilarRiemannFan F uL uR m ξ piece w) {a b : ℝ} (hab : a ≤ b) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ x in Set.Icc a b, ‖w (x / t) - (if x < 0 then uL else uR)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨Cw, hCw⟩ := hfan.exists_norm_le
  let Mbd : ℝ := max Cw 0 + max ‖uL‖ ‖uR‖
  have hMbd_nn : 0 ≤ Mbd := by positivity
  let R : ℝ := max |ξ 0| |ξ (Fin.last m)| + 1
  have hR_pos : 0 < R := by positivity
  have hR_lo : -R < ξ 0 := by linarith [neg_abs_le (ξ 0), le_max_left |ξ 0| |ξ (Fin.last m)|]
  have hR_hi : ξ (Fin.last m) < R := by
    linarith [le_abs_self (ξ (Fin.last m)), le_max_right |ξ 0| |ξ (Fin.last m)|]
  let err : ℝ → ℝ → ℝ := fun t x ↦ ‖w (x / t) - (if x < 0 then uL else uR)‖
  let dom : ℝ → ℝ → ℝ := fun t ↦ Set.indicator (Set.Icc (-R * t) (R * t)) (fun _ ↦ Mbd)
  have herr_le : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ, err t x ≤ dom t x := by
    intro t ht x
    dsimp only [dom]
    by_cases hx : x ∈ Set.Icc (-R * t) (R * t)
    · rw [Set.indicator_of_mem hx]
      refine (norm_sub_le _ _).trans (add_le_add ((hCw _).trans (le_max_left Cw 0)) ?_)
      split_ifs
      exacts [le_max_left _ _, le_max_right _ _]
    · rw [Set.indicator_of_notMem hx]
      rcases not_and_or.mp hx with hlt | hgt
      · have hx_lt : x < -R * t := not_le.mp hlt
        have hx_neg : x < 0 := hx_lt.trans (by nlinarith)
        simp [err, hx_neg, hfan.eq_uL_of_lt (((div_lt_iff₀ ht).mpr hx_lt).trans hR_lo)]
      · have hx_gt : R * t < x := not_le.mp hgt
        have hx_pos : 0 < x := (by positivity : 0 < R * t).trans hx_gt
        simp [err, not_lt.mpr hx_pos.le,
          hfan.eq_uR_of_gt (hR_hi.trans ((lt_div_iff₀ ht).mpr hx_gt))]
  have hbound : ∀ {t : ℝ}, 0 < t →
      0 ≤ (∫ x in Set.Icc a b, err t x) ∧
        (∫ x in Set.Icc a b, err t x) ≤ (2 * R * Mbd) * t := by
    intro t ht
    have herr_ii : IntervalIntegrable (err t) volume a b := by
      rw [intervalIntegrable_iff]
      refine integrableOn_of_measurable_bound measurableSet_uIoc measure_Ioc_lt_top
        (((hfan.measurable.comp (measurable_id.div_const t)).sub
          (Measurable.ite measurableSet_Iio measurable_const measurable_const)).norm)
        (C := Mbd) fun x _ ↦ ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans (add_le_add ((hCw _).trans (le_max_left Cw 0)) ?_)
      split_ifs
      exacts [le_max_left _ _, le_max_right _ _]
    have hdom_int : Integrable (dom t) volume :=
      (integrable_indicator_iff isClosed_Icc.measurableSet).mpr
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine ⟨intervalIntegral.integral_nonneg hab fun x _ ↦ norm_nonneg _, ?_⟩
    calc ∫ x in a..b, err t x
        ≤ ∫ x in a..b, dom t x :=
          intervalIntegral.integral_mono_on hab herr_ii hdom_int.intervalIntegrable
            fun x _ ↦ herr_le ht x
      _ = ∫ x in Set.Ioc a b, dom t x := intervalIntegral.integral_of_le hab
      _ ≤ ∫ x : ℝ, dom t x :=
          setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun x ↦
            Set.indicator_nonneg (fun _ _ ↦ hMbd_nn) x)
      _ = (2 * R * Mbd) * t := by
          dsimp only [dom]
          rw [integral_indicator isClosed_Icc.measurableSet, setIntegral_const,
            Real.volume_real_Icc_of_le (by nlinarith : -R * t ≤ R * t), smul_eq_mul]
          ring
  have htend_hi : Filter.Tendsto (fun t : ℝ ↦ (2 * R * Mbd) * t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ (2 * R * Mbd) * t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hbound ht).1)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hbound ht).2)

end InitialTrace

/-! ### Section 5: Single-Shock Constructor ($m = 0$) and Nontrivial $2 \times 2$ Witnesses -/

section SingleShockAndWitnesses

/-- Extended two-piece constant sector family for a single-shock Riemann fan ($m = 0$):
$\mathrm{piece}_0 \equiv u_L$ and $\mathrm{piece}_1 \equiv u_R$. -/
def singleShockPiece {n : ℕ} (uL uR : EuclideanSpace ℝ (Fin n)) (j : Fin 2) (_ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if j = 0 then uL else uR

/-- Function-level definitional unfolding of `singleShockPiece`. -/
lemma singleShockPiece_def {n : ℕ} (uL uR : EuclideanSpace ℝ (Fin n)) :
    singleShockPiece uL uR = fun j _ ↦ if j = 0 then uL else uR := by rfl

/-- Pointwise evaluation formula for `singleShockPiece`. -/
@[simp, grind =]
lemma singleShockPiece_apply {n : ℕ} (uL uR : EuclideanSpace ℝ (Fin n)) (j : Fin 2) (s : ℝ) :
    singleShockPiece uL uR j s = if j = 0 then uL else uR := by rfl

/-- Single-shock self-similar profile $w(s) = u_L$ for $s < \sigma$ and $w(s) = u_R$ for
$s \ge \sigma$. -/
noncomputable def singleShockFan {n : ℕ} (σ : ℝ) (uL uR : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if s < σ then uL else uR

/-- Function-level definitional unfolding of `singleShockFan`. -/
lemma singleShockFan_def {n : ℕ} (σ : ℝ) (uL uR : EuclideanSpace ℝ (Fin n)) :
    singleShockFan σ uL uR = fun s ↦ if s < σ then uL else uR := by rfl

/-- Pointwise evaluation formula for `singleShockFan`. -/
@[simp, grind =]
lemma singleShockFan_apply {n : ℕ} (σ : ℝ) (uL uR : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    singleShockFan σ uL uR s = if s < σ then uL else uR := by rfl

/-- **Single-shock constructor ($m = 0$)**: any measurable bounded profile $w$ equal to $u_L$ for
$s < \sigma$ and $u_R$ for $s > \sigma$ forms a self-similar Riemann fan with $m = 0$ sectors
whenever $(u_L, u_R)$ satisfies the Rankine–Hugoniot condition at speed $\sigma$. -/
theorem isSelfSimilarRiemannFan_singleShock {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {uL uR : EuclideanSpace ℝ (Fin n)} {σ : ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hw_left : ∀ s < σ, w s = uL) (hw_right : ∀ s > σ, w s = uR)
    (hw_meas : Measurable w) (hw_bd : ∃ C : ℝ, ∀ s : ℝ, ‖w s‖ ≤ C)
    (hrh : MeasureTheory.SatisfiesRankineHugoniot F σ uL uR) :
    IsSelfSimilarRiemannFan F uL uR 0 (fun _ ↦ σ) (singleShockPiece uL uR) w := by
  refine ⟨monotone_const, ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩,
    ⟨hw_left, hw_right, fun k ↦ Fin.elim0 k⟩, ⟨hw_meas, hw_bd⟩,
    fun k ↦ Fin.elim0 k, fun j ↦ ?_⟩
  fin_cases j
  simpa using hrh

/-- Exact equivalence between `IsSelfSimilarRiemannFan` for `singleShockFan σ uL uR` ($m = 0$) and
`MeasureTheory.SatisfiesRankineHugoniot F σ uL uR`. -/
@[grind =]
theorem isSelfSimilarRiemannFan_singleShockFan_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {uL uR : EuclideanSpace ℝ (Fin n)} {σ : ℝ} :
    IsSelfSimilarRiemannFan F uL uR 0 (fun _ ↦ σ)
        (singleShockPiece uL uR) (singleShockFan σ uL uR) ↔
      MeasureTheory.SatisfiesRankineHugoniot F σ uL uR := by
  refine ⟨fun h ↦ by simpa using h.satisfiesRankineHugoniot 0, fun hrh ↦ ?_⟩
  refine isSelfSimilarRiemannFan_singleShock (fun s hs ↦ by simp [hs])
    (fun s hs ↦ by simp [not_lt.mpr hs.le])
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    ⟨max ‖uL‖ ‖uR‖, fun s ↦ ?_⟩ hrh
  dsimp only [singleShockFan]
  split_ifs
  exacts [le_max_left _ _, le_max_right _ _]

private lemma continuous_burgersAdvectionFlux : Continuous MeasureTheory.burgersAdvectionFlux :=
  continuous_iff_continuousAt.mpr fun v ↦
    (MeasureTheory.hasFDerivAt_burgersAdvectionFlux v).continuousAt

/-- **Concrete nontrivial single-shock witness ($m = 0$) on `EuclideanSpace ℝ (Fin 2)`**:
a compressive shock separating distinct states $u_L = (1, 0) \neq (0, 0) = u_R$ at speed
$\sigma = 1 / 2$ for `MeasureTheory.burgersAdvectionFlux` satisfies `IsSelfSimilarRiemannFan` and
defines a weak conservation solution on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_isSelfSimilarRiemannFan_singleShock :
    let uL : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let uR : EuclideanSpace ℝ (Fin 2) := 0
    uL ≠ uR ∧
      IsSelfSimilarRiemannFan MeasureTheory.burgersAdvectionFlux uL uR 0 (fun _ ↦ (1 / 2 : ℝ))
        (singleShockPiece uL uR) (singleShockFan (1 / 2) uL uR) ∧
      MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        MeasureTheory.burgersAdvectionFlux
        (fun p : ℝ × ℝ ↦ singleShockFan (1 / 2) uL uR (p.2 / p.1)) := by
  intro uL uR
  have hne : uL ≠ uR := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [uL, uR] at h0
  have hfan : IsSelfSimilarRiemannFan MeasureTheory.burgersAdvectionFlux uL uR 0
      (fun _ ↦ (1 / 2 : ℝ)) (singleShockPiece uL uR) (singleShockFan (1 / 2) uL uR) := by
    rw [isSelfSimilarRiemannFan_singleShockFan_iff, MeasureTheory.satisfiesRankineHugoniot_iff]
    ext i
    fin_cases i <;> simp [uL, uR]
  exact ⟨hne, hfan, hfan.isWeakConservationSolutionOn continuous_burgersAdvectionFlux⟩

/-- **Concrete nontrivial multi-wave Riemann fan witness ($m = 1$) on `EuclideanSpace ℝ (Fin 2)`**:
for `MeasureTheory.burgersAdvectionFlux`, the fan connecting $u_L = (0, 0)$ to $u_R = (1, 1)$
via a genuine nonlinear Burgers rarefaction sector $\mathrm{piece}_1(s) = (s, 0)$ on $(0, 1)$
followed by a nonzero contact jump to $(1, 1)$ at speed $\xi_1 = 1$ satisfies
`IsSelfSimilarRiemannFan` and yields a weak conservation solution on
$(0, \infty) \times \mathbb{R}$. -/
theorem exists_isSelfSimilarRiemannFan :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (uL uR : EuclideanSpace ℝ (Fin 2))
      (ξ : Fin 2 → ℝ) (piece : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2))
      (w : ℝ → EuclideanSpace ℝ (Fin 2)),
      uL ≠ uR ∧ ξ 0 < ξ 1 ∧ piece 1 (ξ 1) ≠ piece 2 (ξ 1) ∧
      IsSelfSimilarRiemannFan F uL uR 1 ξ piece w ∧
      MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
        (fun p : ℝ × ℝ ↦ w (p.2 / p.1)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let uL : EuclideanSpace ℝ (Fin 2) := 0
  let uR : EuclideanSpace ℝ (Fin 2) := e0 + e1
  let ξ : Fin 2 → ℝ := ![0, 1]
  let piece : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun j s ↦ if j = 0 then uL else if j = 1 then s • e0 else uR
  let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ (max 0 (min 1 s)) • e0 + (if s < 1 then (0 : ℝ) else 1) • e1
  have hne : uL ≠ uR := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [uL, uR, e0, e1] at h0
  have hjump_ne : piece 1 (ξ 1) ≠ piece 2 (ξ 1) := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [piece, ξ, uR, e0, e1] at h1
  have hfan : IsSelfSimilarRiemannFan MeasureTheory.burgersAdvectionFlux uL uR 1 ξ piece w := by
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [ξ] at hij ⊢,
      ⟨fun _ ↦ by simp [piece], fun _ ↦ by simp [piece]⟩,
      ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun k s hs ↦ ?_⟩,
      ⟨?_, ⟨2, fun s ↦ ?_⟩⟩, fun k ↦ ?_, fun j ↦ ?_⟩
    · have hs0 : s < 0 := by simpa [ξ] using hs
      have hs1 : s < 1 := hs0.trans zero_lt_one
      simp [w, uL, min_eq_right hs1.le, max_eq_left hs0.le, hs1]
    · have hs1 : 1 < s := by simpa [ξ] using hs
      simp [w, uR, min_eq_left hs1.le, not_lt.mpr hs1.le]
    · fin_cases k
      have hs0 : 0 < s := by simpa [ξ] using hs.1
      have hs1 : s < 1 := by simpa [ξ] using hs.2
      simp [w, piece, min_eq_right hs1.le, max_eq_right hs0.le, hs1]
    · exact ((measurable_const.max (measurable_const.min measurable_id)).smul_const e0).add
        ((Measurable.ite measurableSet_Iio measurable_const measurable_const).smul_const e1)
    · dsimp only [w]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(max (0 : ℝ) (min 1 s)) • e0‖ ≤ 1 := by
        rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one,
          Real.norm_of_nonneg (le_max_left 0 (min 1 s))]
        exact max_le zero_le_one (min_le_left 1 s)
      have h2 : ‖(if s < 1 then (0 : ℝ) else 1) • e1‖ ≤ 1 := by
        rw [norm_smul, show ‖e1‖ = 1 by simp [e1], mul_one]
        split_ifs <;> norm_num
      linarith
    · fin_cases k
      change ContinuousOn (piece 1) _ ∧
        ∀ s ∈ _, DifferentiableAt ℝ (piece 1) s ∧
          DifferentiableAt ℝ (MeasureTheory.burgersAdvectionFlux ∘ piece 1) s ∧
          deriv (MeasureTheory.burgersAdvectionFlux ∘ piece 1) s = s • deriv (piece 1) s
      have hp1 : piece 1 = fun s : ℝ ↦ s • e0 := by rfl
      have hFp1 : MeasureTheory.burgersAdvectionFlux ∘ piece 1 =
          fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • e0 := by
        ext s i; fin_cases i <;> simp [piece, e0]
      refine ⟨hp1 ▸ (continuous_id.smul continuous_const).continuousOn, fun s _ ↦ ?_⟩
      have hd1 : HasDerivAt (piece 1) e0 s := by
        rw [hp1]; simpa using (hasDerivAt_id s).smul_const e0
      have hd2 : HasDerivAt (MeasureTheory.burgersAdvectionFlux ∘ piece 1) (s • e0) s := by
        rw [hFp1]
        have hsq : HasDerivAt (fun σ : ℝ ↦ (1 / 2 : ℝ) * σ ^ 2) s s :=
          (((hasDerivAt_id s).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)
        exact hsq.smul_const e0
      exact ⟨hd1.differentiableAt, hd2.differentiableAt, by rw [hd1.deriv, hd2.deriv]⟩
    · fin_cases j
      · simp [piece, ξ, uL]
      · rw [MeasureTheory.satisfiesRankineHugoniot_iff]
        ext i; fin_cases i <;> simp [piece, ξ, uR, e0, e1]
  exact ⟨MeasureTheory.burgersAdvectionFlux, uL, uR, ξ, piece, w, hne, by simp [ξ], hjump_ne,
    hfan, hfan.isWeakConservationSolutionOn continuous_burgersAdvectionFlux⟩

/-- **Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`**:
violating the Rankine–Hugoniot jump condition at speed $\sigma = 0$ between $u_L = (1, 0)$ and
$u_R = (0, 0)$ refutes both `IsSelfSimilarRiemannFan` and
`MeasureTheory.IsWeakConservationSolutionOn` for `MeasureTheory.burgersAdvectionFlux`, even though
all monotonicity, measurability, boundedness, and sector regularity conditions hold. -/
theorem exists_not_isSelfSimilarRiemannFan :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (uL uR : EuclideanSpace ℝ (Fin 2))
      (ξ : Fin 1 → ℝ) (piece : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2))
      (w : ℝ → EuclideanSpace ℝ (Fin 2)),
      Continuous F ∧ uL ≠ uR ∧
      ¬ IsSelfSimilarRiemannFan F uL uR 0 ξ piece w ∧
      ¬ MeasureTheory.IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
          (fun p : ℝ × ℝ ↦ w (p.2 / p.1)) := by
  let uL : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let uR : EuclideanSpace ℝ (Fin 2) := 0
  have hne : uL ≠ uR := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [uL, uR] at h0
  have hnot_rh : ¬ MeasureTheory.SatisfiesRankineHugoniot
      MeasureTheory.burgersAdvectionFlux 0 uL uR := fun h ↦ by
    rw [MeasureTheory.satisfiesRankineHugoniot_iff] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [uL, uR] at h0
  refine ⟨MeasureTheory.burgersAdvectionFlux, uL, uR, fun _ ↦ 0,
    singleShockPiece uL uR, singleShockFan 0 uL uR, continuous_burgersAdvectionFlux, hne, ?_, ?_⟩
  · rwa [isSelfSimilarRiemannFan_singleShockFan_iff]
  · intro hweak
    let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
    have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
    have heq : Set.EqOn (fun p : ℝ × ℝ ↦ singleShockFan 0 uL uR (p.2 / p.1))
        (MeasureTheory.travelingStep 0 uL uR) D := fun p hp ↦ by
      simp [singleShockFan_apply, MeasureTheory.travelingStep_apply, div_lt_iff₀ hp.1]
    have hae : (fun p : ℝ × ℝ ↦ singleShockFan 0 uL uR (p.2 / p.1)) =ᵐ[volume.restrict D]
        MeasureTheory.travelingStep 0 uL uR :=
      Filter.eventuallyEq_of_mem (self_mem_ae_restrict hD_meas) heq
    have hstep_weak : MeasureTheory.IsWeakConservationSolutionOn D
        MeasureTheory.burgersAdvectionFlux (MeasureTheory.travelingStep 0 uL uR) := by
      rw [MeasureTheory.isWeakConservationSolutionOn_iff] at hweak ⊢
      refine ⟨hweak.1.congr hae,
        hweak.2.1.congr (hae.mono fun p hp ↦ congrArg MeasureTheory.burgersAdvectionFlux hp),
        fun φ hφ ↦ ?_⟩
      rw [← hweak.2.2 φ hφ]
      exact setIntegral_congr_fun hD_meas fun p hp ↦ by
        have hp_eq : singleShockFan 0 uL uR (p.2 / p.1) =
            MeasureTheory.travelingStep 0 uL uR p := heq hp
        rw [hp_eq]
    exact hnot_rh ((MeasureTheory.isWeakConservationSolutionOn_travelingStep_iff
      continuous_burgersAdvectionFlux 0 uL uR).mp hstep_weak)

end SingleShockAndWitnesses

end ConservationLaw
