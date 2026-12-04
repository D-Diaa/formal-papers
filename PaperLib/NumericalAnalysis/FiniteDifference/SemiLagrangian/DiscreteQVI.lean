module

public import PaperLib.NumericalAnalysis.FiniteDifference.SemiLagrangian.TensorInterp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order

import Mathlib.Analysis.Complex.Exponential

/-!
# Discrete Semi-Lagrangian Quasi-Variational Inequality Operator and Contraction

Reusable discrete multidimensional semi-Lagrangian Bellman and quasi-variational inequality (QVI)
operators on `EuclideanSpace ℝ (Fin d)` over a finite mode space `Q` under standard Lean axioms:

- Continuation operator `PaperLib.NumericalAnalysis.slContStep` built on multilinear $\mathbb{Q}_1$
  tensor-product interpolation `PaperLib.NumericalAnalysis.euclidGridInterp`, with constant/shift
  equivariance, global and open-ball monotonicity, and $\ell^\infty$ contraction factor
  $e^{-\lambda h}$.
- Discrete switching cost `PaperLib.NumericalAnalysis.slSwitchCost` in `WithTop ℝ` (`⊤` when
  `P q = ∅`), pointwise QVI operator `PaperLib.NumericalAnalysis.slQVIApply`, and bundled operator
  `PaperLib.NumericalAnalysis.slQVIStep` on `((Fin d → ℤ) × Q) →ᵇ ℝ`.
- Invariant box $[0, M_\ell (1 / \lambda + h)]$, global $1$-Lipschitz nonexpansivity, $(K + 1)$-step
  contraction under an acyclic mode rank `rk : Q → ℕ`, Banach fixed-point existence and uniqueness
  (`PaperLib.NumericalAnalysis.slQVIFixedPt`), and geometric convergence of value iteration.

## Main definitions

- `PaperLib.NumericalAnalysis.slContStep`: one-step semi-Lagrangian continuation operator.
- `PaperLib.NumericalAnalysis.slSwitchCost`: discrete switching cost in `WithTop ℝ`.
- `PaperLib.NumericalAnalysis.slQVIApply`: pointwise discrete semi-Lagrangian QVI operator.
- `PaperLib.NumericalAnalysis.slQVIStep`: bundled discrete QVI operator on
  `((Fin d → ℤ) × Q) →ᵇ ℝ`.
- `PaperLib.NumericalAnalysis.slQVIFixedPt`: unique fixed point of `slQVIStep` under an acyclic
  mode rank.

## Main results

- **Continuation step**: `PaperLib.NumericalAnalysis.slContStep_def`,
  `PaperLib.NumericalAnalysis.slContStep_const`,
  `PaperLib.NumericalAnalysis.slContStep_add_const`,
  `PaperLib.NumericalAnalysis.slContStep_mono`,
  `PaperLib.NumericalAnalysis.slContStep_mono_of_ball`,
  `PaperLib.NumericalAnalysis.abs_slContStep_sub_le`.
- **Switching & QVI operator**: `PaperLib.NumericalAnalysis.slSwitchCost_def`,
  `PaperLib.NumericalAnalysis.slSwitchCost_eq_top_iff`,
  `PaperLib.NumericalAnalysis.slSwitchCost_le_coe`,
  `PaperLib.NumericalAnalysis.le_slSwitchCost_iff`,
  `PaperLib.NumericalAnalysis.slSwitchCost_mono`,
  `PaperLib.NumericalAnalysis.min_cont_switch_ne_top`,
  `PaperLib.NumericalAnalysis.slQVIApply_def`,
  `PaperLib.NumericalAnalysis.slQVIApply_of_mem_dirichlet`,
  `PaperLib.NumericalAnalysis.slQVIApply_of_not_mem_empty`,
  `PaperLib.NumericalAnalysis.slQVIApply_le_slContStep`,
  `PaperLib.NumericalAnalysis.slQVIApply_le_switch`,
  `PaperLib.NumericalAnalysis.le_slQVIApply_of_not_mem`,
  `PaperLib.NumericalAnalysis.slQVIApply_mono`,
  `PaperLib.NumericalAnalysis.abs_slQVIApply_sub_le`,
  `PaperLib.NumericalAnalysis.slQVIApply_bounded`,
  `PaperLib.NumericalAnalysis.slQVIStep_def`,
  `PaperLib.NumericalAnalysis.slQVIStep_apply`.
- **Order, box & contraction**: `PaperLib.NumericalAnalysis.slQVIStep_mono`,
  `PaperLib.NumericalAnalysis.slQVIStep_mem_box`,
  `PaperLib.NumericalAnalysis.lipschitzWith_one_slQVIStep`,
  `PaperLib.NumericalAnalysis.lipschitzWith_one_iterate_slQVIStep`,
  `PaperLib.NumericalAnalysis.iterate_slQVIStep_sub_le_of_rk`,
  `PaperLib.NumericalAnalysis.contractingWith_iterate_slQVIStep`,
  `PaperLib.NumericalAnalysis.slQVIFixedPt_def`,
  `PaperLib.NumericalAnalysis.slQVIFixedPt_isFixedPt`,
  `PaperLib.NumericalAnalysis.slQVIFixedPt_unique`,
  `PaperLib.NumericalAnalysis.existsUnique_isFixedPt_slQVIStep`,
  `PaperLib.NumericalAnalysis.dist_iterate_slQVIStep_fixedPt_le`,
  `PaperLib.NumericalAnalysis.tendsto_iterate_slQVIStep_fixedPt`,
  `PaperLib.NumericalAnalysis.slQVIFixedPt_mem_box`.

## References

- Maurizio Falcone and Roberto Ferretti, *Semi-Lagrangian Approximation Schemes for Linear and
  Hamilton-Jacobi Equations*, SIAM, 2013, `doi:10.1137/1.9781611973051`.
- Guy Barles and Panagiotis E. Souganidis, *Convergence of approximation schemes for fully
  nonlinear second order equations*, Asymptotic Analysis (1991), `doi:10.3233/asy-1991-4305`.
-/

public section

namespace PaperLib.NumericalAnalysis

open scoped BoundedContinuousFunction Topology

section Helpers

private lemma abs_sInf_sub_sInf_le_of_forall {A : Type*} {U : Set A} (hU : U.Nonempty)
    {g₁ g₂ : A → ℝ} (hb₁ : BddBelow { r : ℝ | ∃ a ∈ U, r = g₁ a })
    (hb₂ : BddBelow { r : ℝ | ∃ a ∈ U, r = g₂ a }) {M : ℝ}
    (hM : ∀ a ∈ U, |g₁ a - g₂ a| ≤ M) :
    |sInf { r : ℝ | ∃ a ∈ U, r = g₁ a } - sInf { r : ℝ | ∃ a ∈ U, r = g₂ a }| ≤ M := by
  let S₁ : Set ℝ := { r : ℝ | ∃ a ∈ U, r = g₁ a }
  let S₂ : Set ℝ := { r : ℝ | ∃ a ∈ U, r = g₂ a }
  have hS₁ : S₁.Nonempty := let ⟨a, ha⟩ := hU; ⟨g₁ a, a, ha, rfl⟩
  have hS₂ : S₂.Nonempty := let ⟨a, ha⟩ := hU; ⟨g₂ a, a, ha, rfl⟩
  have h12 : sInf S₁ - sInf S₂ ≤ M := by
    have hle : sInf S₁ - M ≤ sInf S₂ := by
      refine le_csInf hS₂ ?_
      rintro r ⟨a, ha, rfl⟩
      linarith [csInf_le hb₁ (⟨a, ha, rfl⟩ : g₁ a ∈ S₁), (abs_le.mp (hM a ha)).2]
    linarith
  have h21 : sInf S₂ - sInf S₁ ≤ M := by
    have hle : sInf S₂ - M ≤ sInf S₁ := by
      refine le_csInf hS₁ ?_
      rintro r ⟨a, ha, rfl⟩
      linarith [csInf_le hb₂ (⟨a, ha, rfl⟩ : g₂ a ∈ S₂), (abs_le.mp (hM a ha)).1]
    linarith
  exact abs_le.mpr ⟨by linarith, h12⟩

private lemma bddBelow_euclidGridInterp_image {d : ℕ} {A : Type*} {Δx m : ℝ} (hΔx : 0 < Δx)
    (U : Set A) (v : (Fin d → ℤ) → ℝ) (y : A → EuclideanSpace ℝ (Fin d)) (hm : ∀ w, m ≤ v w) :
    BddBelow { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx v (y a) } := by
  refine ⟨m, ?_⟩
  rintro r ⟨a, _, rfl⟩
  rw [← euclidGridInterp_const hΔx m (y a)]
  exact euclidGridInterp_le_of_le Δx hm (y a)

private lemma abs_euclidGridInterp_le_pow {d : ℕ} (Δx : ℝ) {v : (Fin d → ℤ) → ℝ} {B : ℝ}
    (hB : ∀ w, |v w| ≤ B) (y : EuclideanSpace ℝ (Fin d)) :
    |euclidGridInterp Δx v y| ≤ (2 : ℝ) ^ d * B := by
  rw [euclidGridInterp_def, gridTensorInterp_def]
  calc |∑ w ∈ activeGridCell Δx y.ofLp, gridTensorHat Δx w y.ofLp * v w|
      ≤ ∑ w ∈ activeGridCell Δx y.ofLp, |gridTensorHat Δx w y.ofLp * v w| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ activeGridCell Δx y.ofLp, B := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (gridTensorHat_nonneg Δx w y.ofLp)]
        calc gridTensorHat Δx w y.ofLp * |v w|
            ≤ 1 * B := mul_le_mul (gridTensorHat_le_one Δx w y.ofLp) (hB w) (abs_nonneg _)
              zero_le_one
          _ = B := one_mul B
    _ = (2 : ℝ) ^ d * B := by
        rw [Finset.sum_const, card_activeGridCell, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

private lemma bddAbove_apply_row {d : ℕ} {Q : Type*} [TopologicalSpace Q]
    (V : ((Fin d → ℤ) × Q) →ᵇ ℝ) (q : Q) :
    ∃ B, ∀ w : Fin d → ℤ, |V (w, q)| ≤ B := by
  obtain ⟨D, hD⟩ := V.bounded
  refine ⟨|V (0, q)| + D, fun w ↦ ?_⟩
  have hd := hD (w, q) (0, q)
  rw [Real.dist_eq] at hd
  have habs : |V (w, q)| ≤ |V (w, q) - V (0, q)| + |V (0, q)| := by
    simpa [sub_add_cancel] using abs_add_le (V (w, q) - V (0, q)) (V (0, q))
  linarith

end Helpers

section ContinuationStep

variable {d : ℕ} {A Q : Type*}

/-- One-step semi-Lagrangian continuation operator:
`h * ℓ (x_z) + exp (-lam * h) * inf_{a ∈ U} I_Δx[v_q](x_z + h * f(x_z, a, q))`. -/
noncomputable def slContStep (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (v_q : (Fin d → ℤ) → ℝ) (q : Q) (z : Fin d → ℤ) :
    ℝ :=
  h * ℓ (euclidGridNode Δx z) +
    Real.exp (-lam * h) *
      sInf { r : ℝ | ∃ a ∈ U,
        r = euclidGridInterp Δx v_q (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }

/-- Definitional expansion of `slContStep`. -/
lemma slContStep_def (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (v_q : (Fin d → ℤ) → ℝ) (q : Q) (z : Fin d → ℤ) :
    slContStep Δx h lam U f ℓ v_q q z =
      h * ℓ (euclidGridNode Δx z) +
        Real.exp (-lam * h) *
          sInf { r : ℝ | ∃ a ∈ U,
            r = euclidGridInterp Δx v_q
              (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } := by rfl

/-- Evaluation of `slContStep` on a constant grid function when `Δx > 0` and `U.Nonempty`. -/
@[simp]
theorem slContStep_const {Δx : ℝ} (hΔx : 0 < Δx) (h lam c : ℝ) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (q : Q) (z : Fin d → ℤ) :
    slContStep Δx h lam U f ℓ (fun _ ↦ c) q z =
      h * ℓ (euclidGridNode Δx z) + Real.exp (-lam * h) * c := by
  rw [slContStep_def]
  have hs : { r : ℝ | ∃ a ∈ U,
      r = euclidGridInterp Δx (fun _ ↦ c)
        (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } = {c} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, euclidGridInterp_const hΔx]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; obtain ⟨a, ha⟩ := hU; exact ⟨a, ha, rfl⟩
  rw [hs, csInf_singleton]

/-- Constant-shift equivariance of `slContStep` when `Δx > 0`, `U.Nonempty`, and the
continuation values are bounded below. -/
theorem slContStep_add_const {Δx : ℝ} (hΔx : 0 < Δx) (h lam c : ℝ) {U : Set A}
    (hU : U.Nonempty) (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (v_q : (Fin d → ℤ) → ℝ) (q : Q) (z : Fin d → ℤ)
    (hb : BddBelow { r : ℝ | ∃ a ∈ U,
      r = euclidGridInterp Δx v_q (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }) :
    slContStep Δx h lam U f ℓ (fun w ↦ v_q w + c) q z =
      slContStep Δx h lam U f ℓ v_q q z + Real.exp (-lam * h) * c := by
  rw [slContStep_def, slContStep_def]
  let S : Set ℝ := { r : ℝ | ∃ a ∈ U,
    r = euclidGridInterp Δx v_q (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }
  have hS_ne : S.Nonempty := let ⟨a, ha⟩ := hU; ⟨_, a, ha, rfl⟩
  have hshift : { r : ℝ | ∃ a ∈ U,
      r = euclidGridInterp Δx (fun w ↦ v_q w + c)
        (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } =
      (fun r ↦ r + c) '' S := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, S, euclidGridInterp_add_const hΔx]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  have hsinf : sInf ((fun r ↦ r + c) '' S) = sInf S + c := by
    apply le_antisymm
    · rw [← sub_le_iff_le_add]
      refine le_csInf hS_ne fun r hr ↦ ?_
      have hb_shift : BddBelow ((fun t ↦ t + c) '' S) := by
        obtain ⟨m, hm⟩ := hb
        exact ⟨m + c, by rintro _ ⟨t, ht, rfl⟩; linarith [hm ht]⟩
      linarith [csInf_le hb_shift (⟨r, hr, rfl⟩ : r + c ∈ (fun t ↦ t + c) '' S)]
    · refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      linarith [csInf_le hb hr]
  rw [hshift, hsinf]
  ring

/-- Global monotonicity of `slContStep` when `Δx > 0`, `U.Nonempty`, and `v₁` is bounded
below. -/
theorem slContStep_mono {Δx : ℝ} (hΔx : 0 < Δx) (h lam : ℝ) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) {v₁ v₂ : (Fin d → ℤ) → ℝ}
    (hle : ∀ w, v₁ w ≤ v₂ w) (hb : ∃ m, ∀ w, m ≤ v₁ w) (q : Q) (z : Fin d → ℤ) :
    slContStep Δx h lam U f ℓ v₁ q z ≤ slContStep Δx h lam U f ℓ v₂ q z := by
  rw [slContStep_def, slContStep_def]
  obtain ⟨m, hm⟩ := hb
  have hb₁ := bddBelow_euclidGridInterp_image hΔx U v₁
    (fun a ↦ euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) hm
  have hne₂ : { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx v₂
      (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }.Nonempty :=
    let ⟨a, ha⟩ := hU; ⟨_, a, ha, rfl⟩
  have hinf : sInf { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx v₁
        (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } ≤
      sInf { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx v₂
        (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } := by
    refine le_csInf hne₂ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (csInf_le hb₁ ⟨a, ha, rfl⟩).trans (euclidGridInterp_le_of_le Δx hle _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinf (Real.exp_pos _).le)

/-- Local open-ball monotonicity of `slContStep`: if all characteristic feet stay within
`Metric.ball x₀ r` by margin `√d * Δx` and `v₁ ≤ v₂` on nodes inside `Metric.ball x₀ r`
(with `v₁` bounded below there), then `slContStep` preserves the order at `z`. -/
theorem slContStep_mono_of_ball {Δx r : ℝ} (hΔx : 0 < Δx) (h lam : ℝ) {U : Set A}
    (hU : U.Nonempty) (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) {v₁ v₂ : (Fin d → ℤ) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (q : Q) (z : Fin d → ℤ)
    (hball : ∀ a ∈ U,
      dist (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) x₀ + Real.sqrt d * Δx < r)
    (hle : ∀ w, euclidGridNode Δx w ∈ Metric.ball x₀ r → v₁ w ≤ v₂ w)
    (hb : ∃ m, ∀ w, euclidGridNode Δx w ∈ Metric.ball x₀ r → m ≤ v₁ w) :
    slContStep Δx h lam U f ℓ v₁ q z ≤ slContStep Δx h lam U f ℓ v₂ q z := by
  rw [slContStep_def, slContStep_def]
  obtain ⟨m, hm⟩ := hb
  have hb₁ : BddBelow { t : ℝ | ∃ a ∈ U, t = euclidGridInterp Δx v₁
      (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } := by
    refine ⟨m, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [← euclidGridInterp_const hΔx m (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q)]
    exact euclidGridInterp_mono_of_ball hΔx (hball a ha) hm
  have hne₂ : { t : ℝ | ∃ a ∈ U, t = euclidGridInterp Δx v₂
      (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }.Nonempty :=
    let ⟨a, ha⟩ := hU; ⟨_, a, ha, rfl⟩
  have hinf : sInf { t : ℝ | ∃ a ∈ U, t = euclidGridInterp Δx v₁
        (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } ≤
      sInf { t : ℝ | ∃ a ∈ U, t = euclidGridInterp Δx v₂
        (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } := by
    refine le_csInf hne₂ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (csInf_le hb₁ ⟨a, ha, rfl⟩).trans
      (euclidGridInterp_mono_of_ball hΔx (hball a ha) hle)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinf (Real.exp_pos _).le)

/-- `ℓ^∞` contraction estimate for `slContStep` with factor `exp (-lam * h)`. -/
theorem abs_slContStep_sub_le {Δx : ℝ} (hΔx : 0 < Δx) (h lam : ℝ) {U : Set A}
    (hU : U.Nonempty) (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) {v₁ v₂ : (Fin d → ℤ) → ℝ} {M : ℝ}
    (hM : ∀ w, |v₁ w - v₂ w| ≤ M) (hb : ∃ B, ∀ w, |v₁ w| ≤ B) (q : Q) (z : Fin d → ℤ) :
    |slContStep Δx h lam U f ℓ v₁ q z - slContStep Δx h lam U f ℓ v₂ q z| ≤
      Real.exp (-lam * h) * M := by
  rw [slContStep_def, slContStep_def]
  obtain ⟨B, hB⟩ := hb
  have hb₁ := bddBelow_euclidGridInterp_image (m := -B) hΔx U v₁
    (fun a ↦ euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q)
    fun w ↦ (abs_le.mp (hB w)).1
  have hb₂ := bddBelow_euclidGridInterp_image (m := -B - M) hΔx U v₂
    (fun a ↦ euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q)
    fun w ↦ by linarith [(abs_le.mp (hB w)).1, (abs_le.mp (hM w)).2]
  have hdiff :
      (h * ℓ (euclidGridNode Δx z) + Real.exp (-lam * h) * sInf { r : ℝ | ∃ a ∈ U,
        r = euclidGridInterp Δx v₁ (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }) -
      (h * ℓ (euclidGridNode Δx z) + Real.exp (-lam * h) * sInf { r : ℝ | ∃ a ∈ U,
        r = euclidGridInterp Δx v₂ (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }) =
      Real.exp (-lam * h) * (sInf { r : ℝ | ∃ a ∈ U,
        r = euclidGridInterp Δx v₁ (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } -
        sInf { r : ℝ | ∃ a ∈ U,
        r = euclidGridInterp Δx v₂ (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }) := by
    ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact abs_sInf_sub_sInf_le_of_forall hU hb₁ hb₂ fun a _ ↦
    abs_euclidGridInterp_sub_le_of_forall hΔx v₁ v₂ _ hM

end ContinuationStep

section DiscreteQVI

variable {d : ℕ} {A Q : Type*}

/-- Discrete switching cost `min_{q' ∈ P q} (V (z, q') + C q q' (euclidGridNode Δx z))`
in `WithTop ℝ`, evaluating to `⊤` when `P q` is empty. -/
noncomputable def slSwitchCost [Fintype Q] (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (Δx : ℝ)
    (V : (Fin d → ℤ) × Q → ℝ) (q : Q) (z : Fin d → ℤ) : WithTop ℝ := by
  classical
  exact (Finset.univ.filter fun q' ↦ q' ∈ P q).inf fun q' ↦
    ((V (z, q') + C q q' (euclidGridNode Δx z) : ℝ) : WithTop ℝ)

/-- Definitional expansion of `slSwitchCost`. -/
lemma slSwitchCost_def [Fintype Q] (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (Δx : ℝ)
    (V : (Fin d → ℤ) × Q → ℝ) (q : Q) (z : Fin d → ℤ) :
    slSwitchCost P C Δx V q z =
      @Finset.inf (WithTop ℝ) Q _ _
        (@Finset.filter Q (· ∈ P q) (Classical.decPred _) Finset.univ)
        (fun q' ↦ ((V (z, q') + C q q' (euclidGridNode Δx z) : ℝ) : WithTop ℝ)) := by rfl

/-- `slSwitchCost` equals `⊤` if and only if no target mode lies in `P q`. -/
theorem slSwitchCost_eq_top_iff [Fintype Q] (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (Δx : ℝ)
    (V : (Fin d → ℤ) × Q → ℝ) (q : Q) (z : Fin d → ℤ) :
    slSwitchCost P C Δx V q z = ⊤ ↔ ∀ q', q' ∉ P q := by
  classical
  change (Finset.univ.filter fun q' ↦ q' ∈ P q).inf (fun q' ↦
    ((V (z, q') + C q q' (euclidGridNode Δx z) : ℝ) : WithTop ℝ)) = ⊤ ↔ ∀ q', q' ∉ P q
  rw [Finset.inf_eq_top_iff]
  simp [WithTop.coe_ne_top]

/-- Any admissible switch `q' ∈ P q` gives an upper bound on `slSwitchCost`. -/
theorem slSwitchCost_le_coe [Fintype Q] (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (Δx : ℝ)
    (V : (Fin d → ℤ) × Q → ℝ) {q q' : Q} (hq' : q' ∈ P q) (z : Fin d → ℤ) :
    slSwitchCost P C Δx V q z ≤
      ((V (z, q') + C q q' (euclidGridNode Δx z) : ℝ) : WithTop ℝ) := by
  classical
  refine Finset.inf_le ?_
  simp [hq']

/-- Lower-bound characterization for `slSwitchCost` in `WithTop ℝ`. -/
theorem le_slSwitchCost_iff [Fintype Q] (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (Δx : ℝ)
    (V : (Fin d → ℤ) × Q → ℝ) (q : Q) (z : Fin d → ℤ) (m : WithTop ℝ) :
    m ≤ slSwitchCost P C Δx V q z ↔
      ∀ q' ∈ P q, m ≤ ((V (z, q') + C q q' (euclidGridNode Δx z) : ℝ) : WithTop ℝ) := by
  classical
  change m ≤ (Finset.univ.filter fun q' ↦ q' ∈ P q).inf (fun q' ↦
    ((V (z, q') + C q q' (euclidGridNode Δx z) : ℝ) : WithTop ℝ)) ↔ _
  rw [Finset.le_inf_iff]
  simp

/-- Monotonicity of `slSwitchCost` with respect to `V` on `P q`. -/
theorem slSwitchCost_mono [Fintype Q] (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (Δx : ℝ)
    {V₁ V₂ : (Fin d → ℤ) × Q → ℝ} {q : Q} {z : Fin d → ℤ}
    (h : ∀ q' ∈ P q, V₁ (z, q') ≤ V₂ (z, q')) :
    slSwitchCost P C Δx V₁ q z ≤ slSwitchCost P C Δx V₂ q z := by
  rw [le_slSwitchCost_iff]
  intro q' hq'
  exact (slSwitchCost_le_coe P C Δx V₁ hq' z).trans
    (WithTop.coe_le_coe.mpr (add_le_add (h q' hq') le_rfl))

/-- Proof that `min (cont : WithTop ℝ) (slSwitchCost ...)` is never `⊤`. -/
lemma min_cont_switch_ne_top [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : (Fin d → ℤ) × Q → ℝ) (z : Fin d → ℤ) (q : Q) :
    min (slContStep Δx h lam U f ℓ (fun w ↦ V (w, q)) q z : WithTop ℝ)
      (slSwitchCost P C Δx V q z) ≠ ⊤ :=
  (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top _)).ne

/-- Pointwise evaluation of the discrete semi-Lagrangian QVI operator at `(z, q)`, combining
Dirichlet boundary condition `0` on `𝒜 × {qTerm}`, continuation `slContStep`, and discrete
switching `slSwitchCost`. -/
noncomputable def slQVIApply [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) (V : (Fin d → ℤ) × Q → ℝ) (z : Fin d → ℤ) (q : Q) : ℝ :=
  @ite ℝ (euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm) (Classical.propDecidable _) 0
    ((min (slContStep Δx h lam U f ℓ (fun w ↦ V (w, q)) q z : WithTop ℝ)
      (slSwitchCost P C Δx V q z)).untop
      (min_cont_switch_ne_top Δx h lam U f ℓ P C V z q))

/-- Definitional expansion of `slQVIApply`. -/
lemma slQVIApply_def [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) (V : (Fin d → ℤ) × Q → ℝ) (z : Fin d → ℤ) (q : Q) :
    slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V z q =
      @ite ℝ (euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm) (Classical.propDecidable _) 0
        ((min (slContStep Δx h lam U f ℓ (fun w ↦ V (w, q)) q z : WithTop ℝ)
          (slSwitchCost P C Δx V q z)).untop
          (min_cont_switch_ne_top Δx h lam U f ℓ P C V z q)) := by rfl

/-- On the terminal Dirichlet region `𝒜 × {qTerm}`, `slQVIApply` evaluates to `0`. -/
@[simp]
theorem slQVIApply_of_mem_dirichlet [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) (V : (Fin d → ℤ) × Q → ℝ) {z : Fin d → ℤ} {q : Q}
    (h𝒜 : euclidGridNode Δx z ∈ 𝒜) (hq : q = qTerm) :
    slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V z q = 0 := by
  rw [slQVIApply_def]
  split_ifs with hdir
  · rfl
  · exact (hdir ⟨h𝒜, hq⟩).elim

/-- Off `𝒜 × {qTerm}`, `slQVIApply` reduces to `slContStep` when `P q` is empty. -/
theorem slQVIApply_of_not_mem_empty [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) (V : (Fin d → ℤ) × Q → ℝ) {z : Fin d → ℤ} {q : Q}
    (hnot : ¬ (euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm)) (hP : ∀ q', q' ∉ P q) :
    slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V z q =
      slContStep Δx h lam U f ℓ (fun w ↦ V (w, q)) q z := by
  rw [slQVIApply_def]
  split_ifs
  · have hsw : slSwitchCost P C Δx V q z = ⊤ := (slSwitchCost_eq_top_iff P C Δx V q z).mpr hP
    simp [hsw]

/-- Off `𝒜 × {qTerm}`, `slQVIApply` is bounded above by the continuation value. -/
theorem slQVIApply_le_slContStep [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) (V : (Fin d → ℤ) × Q → ℝ) {z : Fin d → ℤ} {q : Q}
    (hnot : ¬ (euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm)) :
    slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V z q ≤
      slContStep Δx h lam U f ℓ (fun w ↦ V (w, q)) q z := by
  rw [slQVIApply_def]
  split_ifs
  · rw [← WithTop.coe_le_coe, WithTop.coe_untop]
    exact min_le_left _ _

/-- Off `𝒜 × {qTerm}`, `slQVIApply` is bounded above by every admissible switching cost. -/
theorem slQVIApply_le_switch [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) (V : (Fin d → ℤ) × Q → ℝ) {z : Fin d → ℤ} {q q' : Q}
    (hnot : ¬ (euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm)) (hq' : q' ∈ P q) :
    slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V z q ≤
      V (z, q') + C q q' (euclidGridNode Δx z) := by
  rw [slQVIApply_def]
  split_ifs
  · rw [← WithTop.coe_le_coe, WithTop.coe_untop]
    exact le_trans (min_le_right _ _) (slSwitchCost_le_coe P C Δx V hq' z)

/-- Lower bound characterization for `slQVIApply` off `𝒜 × {qTerm}`. -/
theorem le_slQVIApply_of_not_mem [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) (V : (Fin d → ℤ) × Q → ℝ) {z : Fin d → ℤ} {q : Q} {m : ℝ}
    (hnot : ¬ (euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm))
    (hcont : m ≤ slContStep Δx h lam U f ℓ (fun w ↦ V (w, q)) q z)
    (hsw : ∀ q' ∈ P q, m ≤ V (z, q') + C q q' (euclidGridNode Δx z)) :
    m ≤ slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V z q := by
  rw [slQVIApply_def]
  split_ifs
  · rw [← WithTop.coe_le_coe, WithTop.coe_untop]
    refine le_min (WithTop.coe_le_coe.mpr hcont) ?_
    rw [le_slSwitchCost_iff]
    exact fun q' hq' ↦ WithTop.coe_le_coe.mpr (hsw q' hq')

/-- Pointwise monotonicity of `slQVIApply` for `Δx > 0`, `U.Nonempty`, and bounded-below `V₁`. -/
theorem slQVIApply_mono [Fintype Q] {Δx : ℝ} (hΔx : 0 < Δx) (h lam : ℝ) {U : Set A}
    (hU : U.Nonempty) (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {V₁ V₂ : (Fin d → ℤ) × Q → ℝ} (hle : ∀ p, V₁ p ≤ V₂ p)
    (hb : ∀ q, ∃ m, ∀ w, m ≤ V₁ (w, q)) (z : Fin d → ℤ) (q : Q) :
    slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₁ z q ≤
      slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₂ z q := by
  by_cases hdir : euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm
  · simp [slQVIApply_of_mem_dirichlet Δx h lam U f ℓ P C 𝒜 qTerm _ hdir.1 hdir.2]
  · refine le_slQVIApply_of_not_mem Δx h lam U f ℓ P C 𝒜 qTerm V₂ hdir ?_ ?_
    · exact (slQVIApply_le_slContStep Δx h lam U f ℓ P C 𝒜 qTerm V₁ hdir).trans
        (slContStep_mono hΔx h lam hU f ℓ (fun w ↦ hle (w, q)) (hb q) q z)
    · intro q' hq'
      exact (slQVIApply_le_switch Δx h lam U f ℓ P C 𝒜 qTerm V₁ hdir hq').trans
        (add_le_add (hle (z, q')) le_rfl)

/-- Pointwise `ℓ^∞` difference bound for `slQVIApply` controlled by continuation and
switching bounds. -/
theorem abs_slQVIApply_sub_le [Fintype Q] (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (P : Q → Set Q)
    (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {V₁ V₂ : (Fin d → ℤ) × Q → ℝ} {z : Fin d → ℤ} {q : Q} {D : ℝ}
    (hcont : |slContStep Δx h lam U f ℓ (fun w ↦ V₁ (w, q)) q z -
      slContStep Δx h lam U f ℓ (fun w ↦ V₂ (w, q)) q z| ≤ D)
    (hsw : ∀ q' ∈ P q, |V₁ (z, q') - V₂ (z, q')| ≤ D) :
    |slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₁ z q -
      slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₂ z q| ≤ D := by
  by_cases hdir : euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm
  · have hD0 : 0 ≤ D := (abs_nonneg _).trans hcont
    simpa [slQVIApply_of_mem_dirichlet Δx h lam U f ℓ P C 𝒜 qTerm _ hdir.1 hdir.2] using hD0
  · rw [abs_sub_le_iff]
    constructor
    · have hle : slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₁ z q - D ≤
          slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₂ z q := by
        refine le_slQVIApply_of_not_mem Δx h lam U f ℓ P C 𝒜 qTerm V₂ hdir ?_ ?_
        · have h1 := slQVIApply_le_slContStep Δx h lam U f ℓ P C 𝒜 qTerm V₁ hdir
          linarith [(abs_le.mp hcont).2]
        · intro q' hq'
          have h1 := slQVIApply_le_switch Δx h lam U f ℓ P C 𝒜 qTerm V₁ hdir hq'
          linarith [(abs_le.mp (hsw q' hq')).2]
      linarith
    · have hle : slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₂ z q - D ≤
          slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V₁ z q := by
        refine le_slQVIApply_of_not_mem Δx h lam U f ℓ P C 𝒜 qTerm V₁ hdir ?_ ?_
        · have h1 := slQVIApply_le_slContStep Δx h lam U f ℓ P C 𝒜 qTerm V₂ hdir
          linarith [(abs_le.mp hcont).1]
        · intro q' hq'
          have h1 := slQVIApply_le_switch Δx h lam U f ℓ P C 𝒜 qTerm V₂ hdir hq'
          linarith [(abs_le.mp (hsw q' hq')).1]
      linarith

/-- Uniform boundedness of `slQVIApply` on `(Fin d → ℤ) × Q` for any `V : ((Fin d → ℤ) × Q) →ᵇ ℝ`,
bounded running cost `ℓ`, and switching cost `C` bounded below on `P`. -/
theorem slQVIApply_bounded [Fintype Q] [TopologicalSpace Q]
    (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q)
    (V : ((Fin d → ℤ) × Q) →ᵇ ℝ) :
    ∃ K : ℝ, ∀ p₁ p₂ : (Fin d → ℤ) × Q,
      dist (slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p₁.1 p₁.2)
        (slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p₂.1 p₂.2) ≤ K := by
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨q₀⟩⟩
  · exact ⟨0, fun p₁ _ ↦ isEmptyElim p₁.2⟩
  · obtain ⟨D, hD⟩ := V.bounded
    let B_V : ℝ := |V ((0 : Fin d → ℤ), q₀)| + D
    have hV : ∀ p : (Fin d → ℤ) × Q, |V p| ≤ B_V := fun p ↦ by
      have hp : dist (V p) (V ((0 : Fin d → ℤ), q₀)) ≤ D := hD p ((0 : Fin d → ℤ), q₀)
      rw [Real.dist_eq] at hp
      have habs : |V p| ≤ |V p - V ((0 : Fin d → ℤ), q₀)| + |V ((0 : Fin d → ℤ), q₀)| := by
        simpa [sub_add_cancel] using abs_add_le (V p - V ((0 : Fin d → ℤ), q₀))
          (V ((0 : Fin d → ℤ), q₀))
      linarith
    have hBV0 : 0 ≤ B_V := (abs_nonneg _).trans (hV ((0 : Fin d → ℤ), q₀))
    obtain ⟨M_ℓ, hM_ℓ⟩ := hℓ
    obtain ⟨m_C, hm_C⟩ := hC
    let B_cont : ℝ := |h| * M_ℓ + Real.exp (-lam * h) * ((2 : ℝ) ^ d * B_V)
    have hcont_bdd : ∀ q z, |slContStep Δx h lam U f ℓ (fun w ↦ V (w, q)) q z| ≤ B_cont := by
      intro q z
      rw [slContStep_def]
      have hI : ∀ a : A, |euclidGridInterp Δx (fun w ↦ V (w, q))
          (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q)| ≤ (2 : ℝ) ^ d * B_V :=
        fun a ↦ abs_euclidGridInterp_le_pow Δx (fun w ↦ hV (w, q)) _
      have hsInf : |sInf { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx (fun w ↦ V (w, q))
          (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) }| ≤ (2 : ℝ) ^ d * B_V := by
        rcases U.eq_empty_or_nonempty with rfl | hUne
        · simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
            Real.sInf_empty, abs_zero]
          positivity
        · refine abs_le.mpr ⟨?_, ?_⟩
          · refine le_csInf (let ⟨a, ha⟩ := hUne; ⟨_, a, ha, rfl⟩) ?_
            rintro _ ⟨a, _, rfl⟩
            exact (abs_le.mp (hI a)).1
          · obtain ⟨a, ha⟩ := hUne
            have hbb : BddBelow { r : ℝ | ∃ a ∈ U, r = euclidGridInterp Δx (fun w ↦ V (w, q))
                (euclidGridNode Δx z + h • f (euclidGridNode Δx z) a q) } := by
              refine ⟨-((2 : ℝ) ^ d * B_V), ?_⟩
              rintro _ ⟨b, _, rfl⟩
              exact (abs_le.mp (hI b)).1
            exact (csInf_le hbb ⟨a, ha, rfl⟩).trans (abs_le.mp (hI a)).2
      calc |h * ℓ (euclidGridNode Δx z) + Real.exp (-lam * h) * sInf _|
          ≤ |h * ℓ (euclidGridNode Δx z)| + |Real.exp (-lam * h) * sInf _| := abs_add_le _ _
        _ = |h| * |ℓ (euclidGridNode Δx z)| + Real.exp (-lam * h) * |sInf _| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |h| * M_ℓ + Real.exp (-lam * h) * ((2 : ℝ) ^ d * B_V) := by
            gcongr; exact hM_ℓ _
    let B_all : ℝ := max (|B_cont|) (|B_V| + |m_C|)
    refine ⟨2 * B_all, fun p₁ p₂ ↦ ?_⟩
    have hpt : ∀ p : (Fin d → ℤ) × Q,
        |slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p.1 p.2| ≤ B_all := fun p ↦ by
      by_cases hdir : euclidGridNode Δx p.1 ∈ 𝒜 ∧ p.2 = qTerm
      · rw [slQVIApply_of_mem_dirichlet Δx h lam U f ℓ P C 𝒜 qTerm V hdir.1 hdir.2, abs_zero]
        exact le_trans (abs_nonneg _) (le_max_left _ _)
      · refine abs_le.mpr ⟨?_, ?_⟩
        · exact le_slQVIApply_of_not_mem Δx h lam U f ℓ P C 𝒜 qTerm V hdir
            (le_trans (neg_le_neg (le_trans (le_abs_self _) (le_max_left _ _)))
              (abs_le.mp (hcont_bdd p.2 p.1)).1)
            fun q' hq' ↦ by
              have h1 : -(B_V + |m_C|) ≤ V (p.1, q') + C p.2 q' (euclidGridNode Δx p.1) := by
                linarith [(abs_le.mp (hV (p.1, q'))).1, neg_abs_le m_C,
                  hm_C p.2 q' (euclidGridNode Δx p.1) hq']
              have h2 : B_V + |m_C| ≤ B_all := by
                have hb_abs : |B_V| = B_V := abs_of_nonneg hBV0
                linarith [le_max_right (|B_cont|) (|B_V| + |m_C|)]
              linarith
        · exact (slQVIApply_le_slContStep Δx h lam U f ℓ P C 𝒜 qTerm V hdir).trans
            ((abs_le.mp (hcont_bdd p.2 p.1)).2.trans
              (le_trans (le_abs_self _) (le_max_left _ _)))
    rw [Real.dist_eq]
    calc |slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p₁.1 p₁.2 -
            slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p₂.1 p₂.2|
        ≤ |slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p₁.1 p₁.2| +
            |slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p₂.1 p₂.2| := abs_sub _ _
      _ ≤ B_all + B_all := add_le_add (hpt p₁) (hpt p₂)
      _ = 2 * B_all := by ring

/-- Bundled discrete semi-Lagrangian QVI operator mapping `((Fin d → ℤ) × Q) →ᵇ ℝ` to
itself. -/
noncomputable def slQVIStep [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q)
    (V : ((Fin d → ℤ) × Q) →ᵇ ℝ) : ((Fin d → ℤ) × Q) →ᵇ ℝ :=
  let bnd := slQVIApply_bounded Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V
  BoundedContinuousFunction.mkOfDiscrete
    (fun p ↦ slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p.1 p.2)
    bnd.choose bnd.choose_spec

/-- Definitional expansion of `slQVIStep` as a bounded continuous function. -/
lemma slQVIStep_def [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q) (V : ((Fin d → ℤ) × Q) →ᵇ ℝ) :
    slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V =
      BoundedContinuousFunction.mkOfDiscrete
        (fun p ↦ slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p.1 p.2)
        (slQVIApply_bounded Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V).choose
        (slQVIApply_bounded Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V).choose_spec := by rfl

/-- Pointwise evaluation of `slQVIStep V` at `(z, q)`. -/
theorem slQVIStep_apply [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (Δx h lam : ℝ) (U : Set A)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q)
    (V : ((Fin d → ℤ) × Q) →ᵇ ℝ) (p : (Fin d → ℤ) × Q) :
    slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V p =
      slQVIApply Δx h lam U f ℓ P C 𝒜 qTerm V p.1 p.2 := by rfl

/-- Monotonicity of `slQVIStep` on `((Fin d → ℤ) × Q) →ᵇ ℝ` when `Δx > 0` and
`U.Nonempty`. -/
theorem slQVIStep_mono [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx : ℝ} (hΔx : 0 < Δx) (h lam : ℝ) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q)
    {V₁ V₂ : ((Fin d → ℤ) × Q) →ᵇ ℝ} (hle : ∀ p, V₁ p ≤ V₂ p) :
    ∀ p, slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V₁ p ≤
      slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V₂ p := by
  intro ⟨z, q⟩
  simp only [slQVIStep_apply]
  have hb : ∀ q', ∃ m, ∀ w, m ≤ V₁ (w, q') := fun q' ↦ by
    obtain ⟨B, hB⟩ := bddAbove_apply_row V₁ q'
    exact ⟨-B, fun w ↦ (abs_le.mp (hB w)).1⟩
  exact slQVIApply_mono hΔx h lam hU f ℓ P C 𝒜 qTerm hle hb z q

/-- Invariant box `[0, M_ℓ * (1 / lam + h)]` for `slQVIStep` when `0 ≤ ℓ ≤ M_ℓ`, `0 ≤ C`,
`0 < Δx`, `0 < lam`, `0 < h`, and `U.Nonempty`. -/
theorem slQVIStep_mem_box [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam M_ℓ : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam)
    {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x ∧ ℓ x ≤ M_ℓ)
    (P : Q → Set Q) {C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ}
    (hC : ∀ q q' x, 0 ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q)
    {V : ((Fin d → ℤ) × Q) →ᵇ ℝ} (hV : ∀ p, V p ∈ Set.Icc 0 (M_ℓ * (1 / lam + h))) :
    ∀ p, slQVIStep Δx h lam U f ℓ
        ⟨M_ℓ, fun x ↦ by rw [abs_of_nonneg (hℓ x).1]; exact (hℓ x).2⟩
        P C ⟨0, fun q q' x _ ↦ hC q q' x⟩ 𝒜 qTerm V p ∈
      Set.Icc 0 (M_ℓ * (1 / lam + h)) := by
  have hMℓ0 : 0 ≤ M_ℓ := (hℓ 0).1.trans (hℓ 0).2
  have hM0 : 0 ≤ M_ℓ * (1 / lam + h) := mul_nonneg hMℓ0 (by positivity)
  intro ⟨z, q⟩
  simp only [slQVIStep_apply, Set.mem_Icc]
  by_cases hdir : euclidGridNode Δx z ∈ 𝒜 ∧ q = qTerm
  · simp only [slQVIApply_of_mem_dirichlet Δx h lam U f ℓ P C 𝒜 qTerm V hdir.1 hdir.2,
      le_refl, true_and]
    exact hM0
  · constructor
    · refine le_slQVIApply_of_not_mem Δx h lam U f ℓ P C 𝒜 qTerm V hdir ?_ ?_
      · have hconst := slContStep_const hΔx h lam 0 hU f ℓ q z
        have hmono := slContStep_mono hΔx h lam hU f ℓ (fun w ↦ (hV (w, q)).1)
          ⟨0, fun _ ↦ le_rfl⟩ q z
        have h0 : 0 ≤ h * ℓ (euclidGridNode Δx z) + Real.exp (-lam * h) * 0 := by
          linarith [mul_nonneg hh.le (hℓ (euclidGridNode Δx z)).1]
        linarith
      · intro q' _
        exact add_nonneg (hV (z, q')).1 (hC q q' (euclidGridNode Δx z))
    · refine (slQVIApply_le_slContStep Δx h lam U f ℓ P C 𝒜 qTerm V hdir).trans ?_
      have hmono := slContStep_mono hΔx h lam hU f ℓ (fun w ↦ (hV (w, q)).2)
        ⟨0, fun w ↦ (hV (w, q)).1⟩ q z
      rw [slContStep_const hΔx h lam _ hU] at hmono
      refine hmono.trans ?_
      have hexp : Real.exp (-lam * h) * (1 + lam * h) ≤ 1 := by
        have hadd := Real.add_one_le_exp (lam * h)
        have hexp_pos : 0 < Real.exp (lam * h) := Real.exp_pos _
        rw [show -lam * h = -(lam * h) by ring, Real.exp_neg]
        calc (Real.exp (lam * h))⁻¹ * (1 + lam * h)
            ≤ (Real.exp (lam * h))⁻¹ * Real.exp (lam * h) := by gcongr; linarith
          _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
      have hlam_ineq : Real.exp (-lam * h) * (1 / lam + h) ≤ 1 / lam := by
        have hmul : lam * (Real.exp (-lam * h) * (1 / lam + h)) =
            Real.exp (-lam * h) * (1 + lam * h) := by field_simp [hlam.ne']
        have hmul' : lam * (Real.exp (-lam * h) * (1 / lam + h)) ≤ lam * (1 / lam) := by
          rw [hmul, mul_one_div_cancel hlam.ne']; exact hexp
        exact le_of_mul_le_mul_left hmul' hlam
      calc h * ℓ (euclidGridNode Δx z) + Real.exp (-lam * h) * (M_ℓ * (1 / lam + h))
          ≤ h * M_ℓ + M_ℓ * (Real.exp (-lam * h) * (1 / lam + h)) := by
            linarith [mul_le_mul_of_nonneg_left (hℓ (euclidGridNode Δx z)).2 hh.le]
        _ ≤ h * M_ℓ + M_ℓ * (1 / lam) := by gcongr
        _ = M_ℓ * (1 / lam + h) := by ring

/-- Global `1`-Lipschitz nonexpansivity of `slQVIStep` when `Δx > 0`, `0 ≤ lam * h`,
and `U.Nonempty`. -/
theorem lipschitzWith_one_slQVIStep [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hlh : 0 ≤ lam * h) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q) :
    LipschitzWith 1 (slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm) := by
  refine LipschitzWith.mk_one fun V₁ V₂ ↦ ?_
  rw [BoundedContinuousFunction.dist_le dist_nonneg]
  rintro ⟨z, q⟩
  simp only [Real.dist_eq, slQVIStep_apply]
  refine abs_slQVIApply_sub_le Δx h lam U f ℓ P C 𝒜 qTerm ?_ ?_
  · have hcont := abs_slContStep_sub_le hΔx h lam hU f ℓ
      (fun w ↦ by simpa [Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (w, q) (f := V₁) (g := V₂))
      (bddAbove_apply_row V₁ q) q z
    have hexp_le : Real.exp (-lam * h) ≤ 1 := by
      rw [show -lam * h = -(lam * h) by ring, Real.exp_le_one_iff]
      linarith
    exact hcont.trans (mul_le_of_le_one_left dist_nonneg hexp_le)
  · intro q' _
    simpa [Real.dist_eq] using
      BoundedContinuousFunction.dist_coe_le_dist (z, q') (f := V₁) (g := V₂)

/-- Every iterate `(slQVIStep ...)^[m]` is `1`-Lipschitz. -/
theorem lipschitzWith_one_iterate_slQVIStep [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hlh : 0 ≤ lam * h) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q) (m : ℕ) :
    LipschitzWith 1 ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[m]) := by
  simpa using (lipschitzWith_one_slQVIStep hΔx hlh hU f ℓ hℓ P C hC 𝒜 qTerm).iterate m

/-- Inductive `(j + 1)`-step contraction estimate along mode ranks `rk q ≤ j` when every
switching transition strictly lowers rank (`q' ∈ P q → rk q' < rk q`). -/
theorem iterate_slQVIStep_sub_le_of_rk [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hlh : 0 ≤ lam * h) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q)
    {rk : Q → ℕ} (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q)
    (V₁ V₂ : ((Fin d → ℤ) × Q) →ᵇ ℝ) :
    ∀ j : ℕ, ∀ z q, rk q ≤ j →
      |((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[j + 1] V₁) (z, q) -
        ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[j + 1] V₂) (z, q)| ≤
          Real.exp (-lam * h) * dist V₁ V₂ := by
  let T := slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm
  have hlip := lipschitzWith_one_iterate_slQVIStep hΔx hlh hU f ℓ hℓ P C hC 𝒜 qTerm
  have hcont_bound : ∀ (m : ℕ) (z : Fin d → ℤ) (q : Q),
      |slContStep Δx h lam U f ℓ (fun w ↦ (T^[m] V₁) (w, q)) q z -
        slContStep Δx h lam U f ℓ (fun w ↦ (T^[m] V₂) (w, q)) q z| ≤
          Real.exp (-lam * h) * dist V₁ V₂ := by
    intro m z q
    have hstep := abs_slContStep_sub_le hΔx h lam hU f ℓ
      (fun w ↦ by simpa [Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (w, q) (f := T^[m] V₁) (g := T^[m] V₂))
      (bddAbove_apply_row (T^[m] V₁) q) q z
    have hdist_le : dist (T^[m] V₁) (T^[m] V₂) ≤ dist V₁ V₂ := by
      simpa using (hlip m).dist_le_mul V₁ V₂
    exact hstep.trans (mul_le_mul_of_nonneg_left hdist_le (Real.exp_pos _).le)
  intro j
  induction j with
  | zero =>
    intro z q hq
    have hP0 : ∀ q', q' ∉ P q := fun q' hq' ↦ by have := hrk_lt q q' hq'; omega
    change |(slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V₁) (z, q) -
      (slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm V₂) (z, q)| ≤ _
    rw [slQVIStep_apply, slQVIStep_apply]
    exact abs_slQVIApply_sub_le Δx h lam U f ℓ P C 𝒜 qTerm (hcont_bound 0 z q)
      fun q' hq' ↦ (hP0 q' hq').elim
  | succ j ih =>
    intro z q hq
    rw [Function.iterate_succ_apply' T (j + 1) V₁, Function.iterate_succ_apply' T (j + 1) V₂,
      slQVIStep_apply, slQVIStep_apply]
    refine abs_slQVIApply_sub_le Δx h lam U f ℓ P C 𝒜 qTerm (hcont_bound (j + 1) z q) ?_
    intro q' hq'
    exact ih z q' (Nat.lt_succ_iff.mp (lt_of_lt_of_le (hrk_lt q q' hq') hq))

/-- Under `rk q ≤ K` and strict rank descent `q' ∈ P q → rk q' < rk q`, the `(K + 1)`-th iterate
`slQVIStep^[K + 1]` is a contraction with factor `exp (-lam * h) < 1`. -/
theorem contractingWith_iterate_slQVIStep [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) :
    ContractingWith ⟨Real.exp (-lam * h), (Real.exp_pos _).le⟩
      ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[K + 1]) := by
  have hlh : 0 ≤ lam * h := mul_nonneg hlam.le hh.le
  refine ⟨?_, ?_⟩
  · change Real.exp (-lam * h) < 1
    rw [Real.exp_lt_one_iff]; nlinarith
  · refine LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ ?_
    change dist ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[K + 1] V₁)
        ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[K + 1] V₂) ≤
      Real.exp (-lam * h) * dist V₁ V₂
    rw [BoundedContinuousFunction.dist_le (mul_nonneg (Real.exp_pos _).le dist_nonneg)]
    rintro ⟨z, q⟩; rw [Real.dist_eq]
    exact iterate_slQVIStep_sub_le_of_rk hΔx hlh hU f ℓ hℓ P C hC 𝒜 qTerm hrk_lt
      V₁ V₂ K z q (hrk_le q)

/-- Unique fixed point of `slQVIStep` obtained from the `(K + 1)`-step contraction. -/
noncomputable def slQVIFixedPt [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) : ((Fin d → ℤ) × Q) →ᵇ ℝ :=
  (contractingWith_iterate_slQVIStep hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt).fixedPoint
    ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[K + 1])

/-- Definitional expansion of `slQVIFixedPt`. -/
lemma slQVIFixedPt_def [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) :
    slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt =
      (contractingWith_iterate_slQVIStep
        hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt).fixedPoint
        ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[K + 1]) := by rfl

/-- `slQVIFixedPt` is a fixed point of `slQVIStep`. -/
theorem slQVIFixedPt_isFixedPt [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) :
    Function.IsFixedPt (slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)
      (slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt) :=
  (contractingWith_iterate_slQVIStep hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm
    hrk_le hrk_lt).isFixedPt_fixedPoint_iterate

/-- Any fixed point of `slQVIStep` coincides with `slQVIFixedPt`. -/
theorem slQVIFixedPt_unique [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) {V : ((Fin d → ℤ) × Q) →ᵇ ℝ}
    (hV : Function.IsFixedPt (slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm) V) :
    V = slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt :=
  (contractingWith_iterate_slQVIStep hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm
    hrk_le hrk_lt).fixedPoint_unique (hV.iterate (K + 1))

/-- Existence and uniqueness of a fixed point of `slQVIStep` in `((Fin d → ℤ) × Q) →ᵇ ℝ`. -/
theorem existsUnique_isFixedPt_slQVIStep [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) :
    ∃! V : ((Fin d → ℤ) × Q) →ᵇ ℝ,
      Function.IsFixedPt (slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm) V :=
  ⟨slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt,
   slQVIFixedPt_isFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt,
   fun _ hV ↦ slQVIFixedPt_unique hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt hV⟩

/-- Explicit geometric error estimate `exp (-lam * h) ^ (n / (K + 1)) * dist V₀ V*` for
value iteration from any initial bounded grid function `V₀`. -/
theorem dist_iterate_slQVIStep_fixedPt_le [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) (V₀ : ((Fin d → ℤ) × Q) →ᵇ ℝ) (n : ℕ) :
    dist ((slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[n] V₀)
        (slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt) ≤
      Real.exp (-lam * h) ^ (n / (K + 1)) *
        dist V₀ (slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt) := by
  let T := slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm
  let Vstar := slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt
  have hfix : Function.IsFixedPt T Vstar :=
    slQVIFixedPt_isFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt
  have hcontract :=
    contractingWith_iterate_slQVIStep hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt
  have hlip := lipschitzWith_one_iterate_slQVIStep hΔx (mul_nonneg hlam.le hh.le) hU
    f ℓ hℓ P C hC 𝒜 qTerm
  have hpow : ∀ q : ℕ, dist ((T^[K + 1])^[q] V₀) Vstar ≤
      Real.exp (-lam * h) ^ q * dist V₀ Vstar := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc dist (T^[K + 1] ((T^[K + 1])^[q] V₀)) Vstar
          = dist (T^[K + 1] ((T^[K + 1])^[q] V₀)) (T^[K + 1] Vstar) := by
            rw [(hfix.iterate (K + 1)).eq]
        _ ≤ Real.exp (-lam * h) * dist ((T^[K + 1])^[q] V₀) Vstar := hcontract.dist_le_mul _ _
        _ ≤ Real.exp (-lam * h) * (Real.exp (-lam * h) ^ q * dist V₀ Vstar) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (-lam * h) ^ q * Real.exp (-lam * h) * dist V₀ Vstar := by ring
  have hdecomp : n = n % (K + 1) + (K + 1) * (n / (K + 1)) := (Nat.mod_add_div n (K + 1)).symm
  calc dist (T^[n] V₀) Vstar
      = dist (T^[n % (K + 1)] ((T^[K + 1])^[n / (K + 1)] V₀)) (T^[n % (K + 1)] Vstar) := by
        rw [(hfix.iterate (n % (K + 1))).eq, ← Function.iterate_mul, ← Function.iterate_add_apply,
          ← hdecomp]
    _ ≤ dist ((T^[K + 1])^[n / (K + 1)] V₀) Vstar := by
        simpa using (hlip (n % (K + 1))).dist_le_mul _ _
    _ ≤ Real.exp (-lam * h) ^ (n / (K + 1)) * dist V₀ Vstar := hpow (n / (K + 1))

/-- Convergence of value iteration `(slQVIStep ...)^[n] V₀ → V*` as `n → ∞`. -/
theorem tendsto_iterate_slQVIStep_fixedPt [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : ∃ M_ℓ : ℝ, ∀ x, |ℓ x| ≤ M_ℓ)
    (P : Q → Set Q) (C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hC : ∃ m_C : ℝ, ∀ q q' x, q' ∈ P q → m_C ≤ C q q' x) (𝒜 : Set (EuclideanSpace ℝ (Fin d)))
    (qTerm : Q) {K : ℕ} {rk : Q → ℕ} (hrk_le : ∀ q, rk q ≤ K)
    (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) (V₀ : ((Fin d → ℤ) × Q) →ᵇ ℝ) :
    Filter.Tendsto (fun n ↦ (slQVIStep Δx h lam U f ℓ hℓ P C hC 𝒜 qTerm)^[n] V₀) Filter.atTop
      (𝓝 (slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt)) := by
  let Vstar := slQVIFixedPt hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (dist_iterate_slQVIStep_fixedPt_le hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 qTerm hrk_le hrk_lt V₀) ?_
  have hlt1 : Real.exp (-lam * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpow : Filter.Tendsto (fun m : ℕ ↦ Real.exp (-lam * h) ^ m) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ n / (K + 1)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b * (K + 1), fun n hn ↦ (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mpr hn⟩
  simpa using (hpow.comp hdiv).mul_const (dist V₀ Vstar)

/-- The unique QVI fixed point lies in `[0, M_ℓ * (1 / lam + h)]` when `0 ≤ ℓ ≤ M_ℓ` and
`0 ≤ C`. -/
theorem slQVIFixedPt_mem_box [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {Δx h lam M_ℓ : ℝ} (hΔx : 0 < Δx) (hh : 0 < h) (hlam : 0 < lam) {U : Set A} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → A → Q → EuclideanSpace ℝ (Fin d))
    {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x ∧ ℓ x ≤ M_ℓ)
    (P : Q → Set Q) {C : Q → Q → EuclideanSpace ℝ (Fin d) → ℝ} (hC : ∀ q q' x, 0 ≤ C q q' x)
    (𝒜 : Set (EuclideanSpace ℝ (Fin d))) (qTerm : Q) {K : ℕ} {rk : Q → ℕ}
    (hrk_le : ∀ q, rk q ≤ K) (hrk_lt : ∀ q q', q' ∈ P q → rk q' < rk q) :
    ∀ p, slQVIFixedPt hΔx hh hlam hU f ℓ
        ⟨M_ℓ, fun x ↦ by rw [abs_of_nonneg (hℓ x).1]; exact (hℓ x).2⟩
        P C ⟨0, fun q q' x _ ↦ hC q q' x⟩ 𝒜 qTerm hrk_le hrk_lt p ∈
      Set.Icc 0 (M_ℓ * (1 / lam + h)) := by
  let hℓ' : ∃ M, ∀ x, |ℓ x| ≤ M :=
    ⟨M_ℓ, fun x ↦ by rw [abs_of_nonneg (hℓ x).1]; exact (hℓ x).2⟩
  let hC' : ∃ m, ∀ q q' x, q' ∈ P q → m ≤ C q q' x := ⟨0, fun q q' x _ ↦ hC q q' x⟩
  let T := slQVIStep Δx h lam U f ℓ hℓ' P C hC' 𝒜 qTerm
  have hMℓ0 : 0 ≤ M_ℓ := (hℓ 0).1.trans (hℓ 0).2
  have hM0 : 0 ≤ M_ℓ * (1 / lam + h) := mul_nonneg hMℓ0 (by positivity)
  have hiter_box : ∀ n p, (T^[n] 0) p ∈ Set.Icc 0 (M_ℓ * (1 / lam + h)) := by
    intro n; induction n with
    | zero =>
      intro p
      simp only [Function.iterate_zero, id_eq, FunLike.coe_zero, Pi.zero_apply, Set.mem_Icc,
        le_refl, true_and]
      exact hM0
    | succ n ih =>
      intro p; rw [Function.iterate_succ_apply']
      exact slQVIStep_mem_box hΔx hh hlam hU f hℓ P hC 𝒜 qTerm ih p
  intro p
  have htend :=
    (BoundedContinuousFunction.lipschitz_eval_const p).continuous.continuousAt.tendsto.comp
      (tendsto_iterate_slQVIStep_fixedPt hΔx hh hlam hU f ℓ hℓ' P C hC' 𝒜 qTerm hrk_le hrk_lt 0)
  exact isClosed_Icc.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hiter_box n p)

end DiscreteQVI

section Witnesses

/-- Nontrivial 2D 2-mode grid QVI contraction, unique fixed point, and invariant-box witness
with `d = 2`, `Q = Fin 2`, `rk q = 1 - q`, `P 0 = {1}`, `P 1 = ∅`, `Δx = h = 0.1`, `lam = 1`. -/
private theorem slQVIStep_witness_fin2_twoMode :
    let U : Set Unit := {()}
    let f : EuclideanSpace ℝ (Fin 2) → Unit → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ q ↦ if q = 0 then !₂[1, 0] else !₂[0, 1]
    let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / (1 + ‖x‖ ^ 2)
    let hℓ : ∃ M : ℝ, ∀ x, |ℓ x| ≤ M := ⟨1, fun x ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [sq_nonneg ‖x‖]) (by positivity)⟩
    let P : Fin 2 → Set (Fin 2) := fun q ↦ if q = 0 then {1} else ∅
    let C : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ _ ↦ 1
    let hC : ∃ m : ℝ, ∀ q q' x, q' ∈ P q → m ≤ C q q' x := ⟨0, fun _ _ _ _ ↦ zero_le_one⟩
    let 𝒜 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let T := slQVIStep (1 / 10 : ℝ) (1 / 10 : ℝ) (1 : ℝ) U f ℓ hℓ P C hC 𝒜 (1 : Fin 2)
    ContractingWith ⟨Real.exp (-(1 / 10 : ℝ)), (Real.exp_pos _).le⟩ (T^[2]) ∧
      (∃! V : ((Fin 2 → ℤ) × Fin 2) →ᵇ ℝ, Function.IsFixedPt T V) ∧
      (∃ Vstar : ((Fin 2 → ℤ) × Fin 2) →ᵇ ℝ,
        Function.IsFixedPt T Vstar ∧ ∀ p, Vstar p ∈ Set.Icc (0 : ℝ) (11 / 10)) := by
  intro U f ℓ hℓ P C hC 𝒜 T
  let rk : Fin 2 → ℕ := fun q ↦ 1 - q.val
  have hrk_le : ∀ q : Fin 2, rk q ≤ 1 := by
    rw [Fin.forall_fin_two]
    decide
  have hrk_lt : ∀ q q' : Fin 2, q' ∈ P q → rk q' < rk q := by
    rw [Fin.forall_fin_two]
    constructor
    · intro q' hq'
      simp only [P, ↓reduceIte, Set.mem_singleton_iff] at hq'
      subst hq'
      decide
    · intro q' hq'
      simp only [P, one_ne_zero, ↓reduceIte, Set.mem_empty_iff_false] at hq'
  have hΔx : (0 : ℝ) < 1 / 10 := by norm_num
  have hh : (0 : ℝ) < 1 / 10 := by norm_num
  have hlam : (0 : ℝ) < 1 := by norm_num
  have hU : U.Nonempty := Set.singleton_nonempty ()
  have hc := contractingWith_iterate_slQVIStep hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 (1 : Fin 2)
    hrk_le hrk_lt
  have hex := existsUnique_isFixedPt_slQVIStep hΔx hh hlam hU f ℓ hℓ P C hC 𝒜 (1 : Fin 2)
    hrk_le hrk_lt
  have hℓ_box : ∀ x, 0 ≤ ℓ x ∧ ℓ x ≤ (1 : ℝ) := fun x ↦
    ⟨by dsimp [ℓ]; positivity, div_le_one_of_le₀ (by linarith [sq_nonneg ‖x‖]) (by positivity)⟩
  have hC_box : ∀ q q' x, 0 ≤ C q q' x := fun _ _ _ ↦ zero_le_one
  have hbox := slQVIFixedPt_mem_box hΔx hh hlam hU f hℓ_box P hC_box 𝒜 (1 : Fin 2)
    hrk_le hrk_lt
  refine ⟨?_, hex, ?_⟩
  · rw [show (-1 : ℝ) * (1 / 10) = -(1 / 10) by ring] at hc
    exact hc
  · refine ⟨_, slQVIFixedPt_isFixedPt hΔx hh hlam hU f ℓ _ P C _ 𝒜 (1 : Fin 2) hrk_le hrk_lt,
      fun p ↦ ?_⟩
    have hp := hbox p
    rw [show (1 : ℝ) * (1 / 1 + 1 / 10) = 11 / 10 by norm_num] at hp
    convert hp

end Witnesses

end PaperLib.NumericalAnalysis
