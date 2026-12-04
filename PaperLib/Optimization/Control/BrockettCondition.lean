module

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.FixedPoints.IterateDegreeParity

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Brockett's Necessary Condition for Discrete-Time Feedback Stabilization

This module develops Brockett's topological necessary condition for discrete-time state-feedback
stabilization of nonlinear control systems $x_{k+1} = f(x_k, u_k)$ around the origin under
standard Lean axioms.

## Main declarations

- `Dynamics.brockettMap`, `Dynamics.brockettMap_def`, `Dynamics.brockettMap_apply`.
- `Dynamics.LocallyStabilizesOrigin`, `Dynamics.locallyStabilizesOrigin_def`,
  `Dynamics.locallyStabilizesOrigin_iff`.
- `Dynamics.eq_zero_of_lyapunovStable_bound`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_zero_iff_punctured_norm`.
- `Dynamics.brouwerDegree_open_image_zero`, `Dynamics.zero_mem_interior_range_brockettMap`,
  `Dynamics.zero_mem_interior_range_brockettMap_of_contDiff`,
  `Dynamics.not_locallyStabilizesOrigin_of_notMem_range`,
  `Dynamics.not_locallyStabilizesOrigin_of_contDiff_of_notMem_range`.
- `Dynamics.brockettCondition_witnesses`, `Dynamics.brockettIntegrator_not_mem_interior_range`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Dynamics

/-! ### Brockett displacement map, closed-loop stabilization, and punctured equivalence -/

section BrockettDefs

/-- The **discrete-time Brockett displacement map** associated with `f : E × U → E`, sending
`(x, u)` to `f (x, u) - x`. -/
def brockettMap {E U : Type*} [Sub E] (f : E × U → E) (xu : E × U) : E :=
  f xu - xu.1

/-- Definitional equality for `Dynamics.brockettMap`. -/
theorem brockettMap_def {E U : Type*} [Sub E] (f : E × U → E) :
    brockettMap f = fun xu ↦ f xu - xu.1 := rfl

/-- Pointwise evaluation of `Dynamics.brockettMap`. -/
@[simp, grind =]
theorem brockettMap_apply {E U : Type*} [Sub E] (f : E × U → E) (x : E) (u : U) :
    brockettMap f (x, u) = f (x, u) - x := rfl

/-- A state-feedback law `u : E → U` **locally asymptotically stabilizes the origin** for the
discrete-time control map `f : E × U → E` if `0` is discrete-time locally asymptotically stable
under the closed-loop map `x ↦ f (x, u x)`. -/
def LocallyStabilizesOrigin {E U : Type*} [NormedAddCommGroup E]
    (f : E × U → E) (u : E → U) : Prop :=
  IsDiscreteLocallyAsymptoticallyStable (fun x ↦ f (x, u x)) 0

/-- Definitional equality for `Dynamics.LocallyStabilizesOrigin`. -/
theorem locallyStabilizesOrigin_def {E U : Type*} [NormedAddCommGroup E]
    (f : E × U → E) (u : E → U) :
    LocallyStabilizesOrigin f u =
      IsDiscreteLocallyAsymptoticallyStable (fun x ↦ f (x, u x)) 0 := rfl

/-- Logical characterization of `Dynamics.LocallyStabilizesOrigin`. -/
@[simp, grind =]
theorem locallyStabilizesOrigin_iff {E U : Type*} [NormedAddCommGroup E]
    (f : E × U → E) (u : E → U) :
    LocallyStabilizesOrigin f u ↔
      IsDiscreteLocallyAsymptoticallyStable (fun x ↦ f (x, u x)) 0 := Iff.rfl

/-- Every self-map `g : E → E` satisfying the `ε`-`δ` Lyapunov stability bound at `0`
automatically fixes `0`. -/
theorem eq_zero_of_lyapunovStable_bound {E : Type*} [NormedAddCommGroup E] {g : E → E}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x : E, ‖x‖ < δ → ∀ k : ℕ, ‖g^[k] x‖ < ε) :
    g 0 = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg (g 0))
  obtain ⟨δ, hδ, hx⟩ := h ε hε
  have h1 : ‖g 0‖ < ε := by simpa using hx 0 (by simpa using hδ) 1
  linarith

/-- Punctured-neighborhood characterization of
`Dynamics.IsDiscreteLocallyAsymptoticallyStable g 0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_zero_iff_punctured_norm
    {E : Type*} [NormedAddCommGroup E] (g : E → E) :
    IsDiscreteLocallyAsymptoticallyStable g 0 ↔
      (g 0 = 0 ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x : E, 0 < ‖x‖ → ‖x‖ < δ → ∀ k : ℕ, ‖g^[k] x‖ < ε) ∧
      ∃ r₀ > 0, ∀ x : E, 0 < ‖x‖ → ‖x‖ < r₀ → Tendsto (fun k ↦ g^[k] x) atTop (nhds 0) := by
  rw [isDiscreteLocallyAsymptoticallyStable_zero_iff_norm,
    isDiscreteLyapunovStable_zero_iff_punctured_norm]
  refine and_congr_right fun ⟨hg0, _⟩ ↦ exists_congr fun r₀ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x _ hx ↦ h x hx, fun h x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hne
  · have h0 : (fun k ↦ g^[k] (0 : E)) = fun _ ↦ 0 := funext fun k ↦ by
      induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih, hg0]
    rw [h0]; exact tendsto_const_nhds
  · exact h x (norm_pos_iff.2 hne) hx

end BrockettDefs

/-! ### Open-image lemma and Brockett's necessary condition -/

section BrockettMain

/-- **Open image near the origin from nonvanishing Brouwer degree**: if `ψ : E → E` on a
finite-dimensional real normed space is continuous on `Metric.closedBall 0 r`, avoids `0` on
`frontier (Metric.ball 0 r)`, and satisfies `TauCeti.brouwerDegree ψ (Metric.ball 0 r) 0 ≠ 0`,
then `ψ '' Metric.ball 0 r` contains an open ball around `0` (hence `0` lies in its interior). -/
theorem brouwerDegree_open_image_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → E} {r : ℝ} (hcont : ContinuousOn ψ (Metric.closedBall 0 r))
    (hfr : (0 : E) ∉ ψ '' frontier (Metric.ball 0 r))
    (hdeg : TauCeti.brouwerDegree ψ (Metric.ball 0 r) 0 ≠ 0) :
    ∃ η > 0, Metric.ball (0 : E) η ⊆ ψ '' Metric.ball 0 r ∧
      (0 : E) ∈ interior (ψ '' Metric.ball 0 r) := by
  have hcomp_fr : IsCompact (frontier (Metric.ball (0 : E) r)) :=
    isBounded_ball.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have himg_closed : IsClosed (ψ '' frontier (Metric.ball 0 r)) :=
    (hcomp_fr.image_of_continuousOn
      (hcont.mono (frontier_subset_closure.trans closure_ball_subset_closedBall))).isClosed
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (himg_closed.compl_mem_nhds hfr)
  have hsub : Metric.ball (0 : E) η ⊆ ψ '' Metric.ball 0 r := by
    intro y hy
    let H : ℝ × E → E := fun tx ↦ ψ tx.2 - tx.1 • y
    have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure (Metric.ball (0 : E) r)) := by
      refine ContinuousOn.sub ?_ (continuousOn_fst.smul continuousOn_const)
      exact hcont.comp continuousOn_snd fun tx htx ↦ closure_ball_subset_closedBall htx.2
    have hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (Metric.ball (0 : E) r), H (t, x) ≠ 0 := by
      intro t ht x hx hHx
      have hψx : ψ x = t • y := sub_eq_zero.1 hHx
      have hty_norm : ‖t • y‖ < η := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        have hy_lt : ‖y‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hy
        calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
          _ = ‖y‖ := one_mul ‖y‖
          _ < η := hy_lt
      have hty_mem : t • y ∈ Metric.ball (0 : E) η := by
        simpa [Metric.mem_ball, dist_zero_right] using hty_norm
      exact hball hty_mem ⟨x, hx, hψx⟩
    have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn
      isOpen_ball isBounded_ball hH_cont hH_fr
    have hdeg_y : TauCeti.brouwerDegree (fun x ↦ ψ x - y) (Metric.ball 0 r) 0 ≠ 0 := by
      rw [show (fun x ↦ ψ x - y) = fun x ↦ H (1, x) by ext x; simp [H], ← hhom]
      simpa [H] using hdeg
    obtain ⟨x, hx, hxy⟩ := TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_y
    exact ⟨x, hx, sub_eq_zero.1 hxy⟩
  exact ⟨η, hη, hsub,
    mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (ball_mem_nhds 0 hη) hsub)⟩

/-- **Brockett's necessary condition (continuous form)**: if `f : ℝⁿ × ℝᵖ → ℝⁿ` is continuous
on an open neighborhood `W` of `(0, u 0)`, `u : ℝⁿ → ℝᵖ` is continuous on an open neighborhood `V`
of `0`, and `u` locally asymptotically stabilizes the origin for `f`, then `0` lies in the
topological interior of the range of `Dynamics.brockettMap f`. -/
theorem zero_mem_interior_range_brockettMap {n p : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p))} (hW : IsOpen W)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (h0W : ((0 : EuclideanSpace ℝ (Fin n)), u 0) ∈ W)
    (hf : ContinuousOn f W) (hu : ContinuousOn u V)
    (hstab : LocallyStabilizesOrigin f u) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Set.range (brockettMap f)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin p)
  have hW_nhds : W ∈ nhds ((0 : E), u 0) := hW.mem_nhds h0W
  rw [nhds_prod_eq] at hW_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.1 hW_nhds
  have hu_pre : u ⁻¹' U₂ ∈ nhds (0 : E) := (hu.continuousAt (hV.mem_nhds h0V)).preimage_mem_nhds hU₂
  let D : Set E := interior (V ∩ U₁ ∩ u ⁻¹' U₂)
  have hD_open : IsOpen D := isOpen_interior
  have h0D : (0 : E) ∈ D := mem_interior_iff_mem_nhds.2
    (Filter.inter_mem (Filter.inter_mem (hV.mem_nhds h0V) hU₁) hu_pre)
  have hD_sub : D ⊆ V ∩ U₁ ∩ u ⁻¹' U₂ := interior_subset
  let g : E → E := fun x ↦ f (x, u x)
  have hg_cont : ContinuousOn g D := by
    refine hf.comp (continuousOn_id.prodMk (hu.mono fun x hx ↦ (hD_sub hx).1.1)) ?_
    intro x hx
    exact hU₁₂ ⟨(hD_sub hx).1.2, (hD_sub hx).2⟩
  obtain ⟨r, hr, hcb_D, hfix, hdeg⟩ :=
    brouwerDegree_id_sub_ne_zero_of_isDiscreteLocallyAsymptoticallyStable hD_open h0D hg_cont hstab
  let ψ : E → E := fun x ↦ x - g x
  have hψ_cont : ContinuousOn ψ (Metric.closedBall 0 r) :=
    continuousOn_id.sub (hg_cont.mono hcb_D)
  have hψ_fr : (0 : E) ∉ ψ '' frontier (Metric.ball 0 r) := by
    rintro ⟨x, hx, hψx⟩
    have hx_cb : x ∈ Metric.closedBall (0 : E) r :=
      closure_ball_subset_closedBall (frontier_subset_closure hx)
    have hx0 : x = 0 := hfix x hx_cb (sub_eq_zero.1 hψx).symm
    rw [isOpen_ball.frontier_eq] at hx
    exact hx.2 (hx0 ▸ mem_ball_self hr)
  obtain ⟨η, hη, hball, _⟩ := brouwerDegree_open_image_zero hψ_cont hψ_fr hdeg
  refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (ball_mem_nhds 0 hη) fun y hy ↦ ?_)
  have hny : -y ∈ Metric.ball (0 : E) η := by simpa [Metric.mem_ball, dist_zero_right] using hy
  obtain ⟨x, _, hψx⟩ := hball hny
  refine ⟨(x, u x), ?_⟩
  rw [brockettMap_apply]
  have hsub : x - g x = -y := hψx
  calc f (x, u x) - x = g x - x := rfl
    _ = -(x - g x) := by abel
    _ = -(-y) := by rw [hsub]
    _ = y := neg_neg y

/-- **Brockett's necessary condition (smooth form)**: if `f : ℝⁿ × ℝᵖ → ℝⁿ` and `u : ℝⁿ → ℝᵖ`
are `C^∞` smooth with `u 0 = 0`, and `u` locally asymptotically stabilizes the origin for `f`,
then `0 ∈ interior (Set.range (Dynamics.brockettMap f))`. -/
theorem zero_mem_interior_range_brockettMap_of_contDiff {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hf : ContDiff ℝ ⊤ f) (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = 0)
    (hstab : LocallyStabilizesOrigin f u) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Set.range (brockettMap f)) :=
  zero_mem_interior_range_brockettMap isOpen_univ isOpen_univ (Set.mem_univ _)
    (by simp [hu0]) hf.continuous.continuousOn hu.continuous.continuousOn hstab

/-- **Contrapositive of Brockett's condition (continuous form)**: if every neighborhood of `0`
contains a point outside `Set.range (Dynamics.brockettMap f)`, then no locally continuous
feedback `u` locally asymptotically stabilizes the origin for `f`. -/
theorem not_locallyStabilizesOrigin_of_notMem_range {n p : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p))} (hW : IsOpen W)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (h0V : (0 : EuclideanSpace ℝ (Fin n)) ∈ V)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (h0W : ((0 : EuclideanSpace ℝ (Fin n)), u 0) ∈ W)
    (hf : ContinuousOn f W) (hu : ContinuousOn u V)
    (hnot : ∀ ε > 0, ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ < ε ∧ y ∉ Set.range (brockettMap f)) :
    ¬ LocallyStabilizesOrigin f u := by
  intro hstab
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (mem_interior_iff_mem_nhds.1 (zero_mem_interior_range_brockettMap hW hV h0V h0W hf hu hstab))
  obtain ⟨y, hy_norm, hy_not⟩ := hnot ε hε
  exact hy_not (hball (by simpa [Metric.mem_ball, dist_zero_right] using hy_norm))

/-- **Contrapositive of Brockett's condition (smooth form)**: if every neighborhood of `0`
contains a point outside `Set.range (Dynamics.brockettMap f)`, then no `C^∞` feedback `u` with
`u 0 = 0` locally asymptotically stabilizes the origin for a `C^∞` map `f`. -/
theorem not_locallyStabilizesOrigin_of_contDiff_of_notMem_range {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hf : ContDiff ℝ ⊤ f) (hu : ContDiff ℝ ⊤ u) (hu0 : u 0 = 0)
    (hnot : ∀ ε > 0, ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ < ε ∧ y ∉ Set.range (brockettMap f)) :
    ¬ LocallyStabilizesOrigin f u :=
  not_locallyStabilizesOrigin_of_notMem_range isOpen_univ isOpen_univ (Set.mem_univ _)
    (by simp [hu0]) hf.continuous.continuousOn hu.continuous.continuousOn hnot

end BrockettMain

/-! ### Stabilizable, obstructed, and non-sufficient witnesses -/

section BrockettWitnesses

private lemma norm_smul_single_e1 (c : ℝ) :
    ‖c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

private lemma eq_smul_single_e1 (x : EuclideanSpace ℝ (Fin 1)) :
    x = x 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; fin_cases i; simp [EuclideanSpace.single]

private lemma iterate_smul_single_e1 (c : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦ (c * y 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))^[k]
      x = (c ^ k * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  induction k with
  | zero => simp [← eq_smul_single_e1 x]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [EuclideanSpace.single, pow_succ', mul_assoc]

/-- **Concrete witnesses for Brockett's necessary condition on `ℝ¹ × ℝ¹`**:
1. `f₁(x, u) = 2x + u` satisfies `0 ∈ interior (Set.range (brockettMap f₁))` and is globally (hence
   locally) asymptotically stabilized at `0` by the smooth feedback `u₁(x) = -(3 / 2) x`.
2. Both `f₂(x, u) = x + u^2` and `f₂_aut(x, u) = x + x^2` satisfy
   `0 ∉ interior (Set.range (brockettMap ·))` and admit no locally continuous stabilizing feedback.
3. `f₃(x, u) = 2x` satisfies `0 ∈ interior (Set.range (brockettMap f₃))` yet admits no
   stabilizing feedback at all, showing that Brockett's condition is not sufficient. -/
theorem brockettCondition_witnesses :
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let f₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun xu ↦ (2 * xu.1 0 + xu.2 0) • e0
    let u₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (-(3 / 2 : ℝ) * x 0) • e0
    let f₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun xu ↦ (xu.1 0 + (xu.2 0) ^ 2) • e0
    let f₂_aut : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun xu ↦ (xu.1 0 + (xu.1 0) ^ 2) • e0
    let f₃ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun xu ↦ (2 * xu.1 0) • e0
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (Set.range (brockettMap f₁)) ∧
      ContDiff ℝ ⊤ u₁ ∧ u₁ 0 = 0 ∧ LocallyStabilizesOrigin f₁ u₁) ∧
    ((0 : EuclideanSpace ℝ (Fin 1)) ∉ interior (Set.range (brockettMap f₂)) ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin 1)))
        (u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        IsOpen V → (0 : EuclideanSpace ℝ (Fin 1)) ∈ V → ContinuousOn u V →
        ¬ LocallyStabilizesOrigin f₂ u) ∧
    ((0 : EuclideanSpace ℝ (Fin 1)) ∉ interior (Set.range (brockettMap f₂_aut)) ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin 1)))
        (u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        IsOpen V → (0 : EuclideanSpace ℝ (Fin 1)) ∈ V → ContinuousOn u V →
        ¬ LocallyStabilizesOrigin f₂_aut u) ∧
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (Set.range (brockettMap f₃)) ∧
      ∀ u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        ¬ LocallyStabilizesOrigin f₃ u) := by
  intro e0 f₁ u₁ f₂ f₂_aut f₃
  have hf₁_range : Set.range (brockettMap f₁) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun y ↦ ⟨(0, y), ?_⟩
    rw [brockettMap_apply]; ext i; fin_cases i; simp [f₁, e0, EuclideanSpace.single]
  have hu₁_cd : ContDiff ℝ ⊤ u₁ :=
    ((contDiff_const (c := -(3 / 2 : ℝ))).mul
      (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).smul
      (contDiff_const (c := e0))
  have hu₁_0 : u₁ 0 = 0 := by simp [u₁]
  have hu₁_stab : LocallyStabilizesOrigin f₁ u₁ := by
    rw [locallyStabilizesOrigin_iff, isDiscreteLocallyAsymptoticallyStable_zero_iff_norm,
      isDiscreteLyapunovStable_zero_iff_norm]
    have hcl : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f₁ (x, u₁ x)) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ ((1 / 2 : ℝ) * x 0) • e0 := by
      ext x i; fin_cases i
      simp [f₁, u₁, e0, EuclideanSpace.single]
      ring
    have h0_eq : f₁ (0, u₁ 0) = 0 := by
      change (fun x : EuclideanSpace ℝ (Fin 1) ↦ f₁ (x, u₁ x)) 0 = 0
      rw [hcl]; ext i; simp
    rw [hcl]
    refine ⟨⟨h0_eq, fun ε hε ↦ ⟨ε, hε, fun x hx k ↦ ?_⟩⟩,
      ⟨1, zero_lt_one, fun x _ ↦ ?_⟩⟩
    · rw [iterate_smul_single_e1, norm_smul_single_e1, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [eq_smul_single_e1 x, norm_smul_single_e1] at hx
      have hpow : (1 / 2 : ℝ) ^ k * |x 0| ≤ 1 * |x 0| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num)) (abs_nonneg _)
      linarith
    · rw [tendsto_zero_iff_norm_tendsto_zero, show (fun k : ℕ ↦
        ‖(fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 / 2 : ℝ) * y 0) • e0)^[k] x‖) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * |x 0| by
          funext k
          rw [iterate_smul_single_e1, norm_smul_single_e1, abs_mul, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const |x 0|
  have hf₂_not_mem : ∀ ε > 0,
      ∃ y : EuclideanSpace ℝ (Fin 1), ‖y‖ < ε ∧ y ∉ Set.range (brockettMap f₂) := by
    intro ε hε
    refine ⟨(-(ε / 2)) • e0, ?_, ?_⟩
    · rw [norm_smul_single_e1, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    · rintro ⟨⟨x, u'⟩, hxu⟩
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxu
      simp [brockettMap_apply, f₂, e0, EuclideanSpace.single] at h0
      nlinarith [sq_nonneg (u' 0)]
  have hf₂_aut_not_mem : ∀ ε > 0,
      ∃ y : EuclideanSpace ℝ (Fin 1), ‖y‖ < ε ∧ y ∉ Set.range (brockettMap f₂_aut) := by
    intro ε hε
    refine ⟨(-(ε / 2)) • e0, ?_, ?_⟩
    · rw [norm_smul_single_e1, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    · rintro ⟨⟨x, u'⟩, hxu⟩
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxu
      simp [brockettMap_apply, f₂_aut, e0, EuclideanSpace.single] at h0
      nlinarith [sq_nonneg (x 0)]
  have hf₂_not_int :
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ interior (Set.range (brockettMap f₂)) := by
    intro h0
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    obtain ⟨y, hy_norm, hy_not⟩ := hf₂_not_mem ε hε
    exact hy_not (hball (by simpa [Metric.mem_ball, dist_zero_right] using hy_norm))
  have hf₂_aut_not_int :
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ interior (Set.range (brockettMap f₂_aut)) := by
    intro h0
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    obtain ⟨y, hy_norm, hy_not⟩ := hf₂_aut_not_mem ε hε
    exact hy_not (hball (by simpa [Metric.mem_ball, dist_zero_right] using hy_norm))
  have hf₂_cont : Continuous f₂ := by
    have h1 : Continuous
        (fun xu : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          xu.1 0 + (xu.2 0) ^ 2) :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).add
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).pow 2)
    exact h1.smul continuous_const
  have hf₂_aut_cont : Continuous f₂_aut := by
    have h1 : Continuous
        (fun xu : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          xu.1 0 + (xu.1 0) ^ 2) :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).add
        (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).pow 2)
    exact h1.smul continuous_const
  have hf₃_range : Set.range (brockettMap f₃) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun y ↦ ⟨(y, 0), ?_⟩
    rw [brockettMap_apply]; ext i; fin_cases i
    simp [f₃, e0, EuclideanSpace.single]
    ring
  have hf₃_unstab :
      ∀ u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        ¬ LocallyStabilizesOrigin f₃ u := by
    intro u hstab
    have hcl : (fun x : EuclideanSpace ℝ (Fin 1) ↦ f₃ (x, u x)) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (2 * x 0) • e0 := rfl
    rw [locallyStabilizesOrigin_iff, hcl, isDiscreteLocallyAsymptoticallyStable_zero_iff_norm,
      isDiscreteLyapunovStable_zero_iff_norm] at hstab
    obtain ⟨⟨_, hlyap⟩, _⟩ := hstab
    obtain ⟨δ, hδ, hspec⟩ := hlyap 1 zero_lt_one
    let x : EuclideanSpace ℝ (Fin 1) := (δ / 2) • e0
    have hx_lt : ‖x‖ < δ := by
      rw [norm_smul_single_e1, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
    have h1 : ‖(fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 * y 0) • e0)^[k] x‖ < 1 := hspec x hx_lt k
    rw [iterate_smul_single_e1, norm_smul_single_e1, abs_mul, abs_pow,
      abs_of_pos two_pos] at h1
    have hx0 : x 0 = δ / 2 := by simp [x, e0, EuclideanSpace.single]
    rw [hx0, abs_of_pos (half_pos hδ)] at h1
    have hmul : 2 < (2 : ℝ) ^ k * δ :=
      (div_lt_iff₀ hδ).1 (hk.trans (by exact_mod_cast Nat.lt_pow_self one_lt_two))
    linarith
  refine ⟨⟨hf₁_range ▸ by simp, hu₁_cd, hu₁_0, hu₁_stab⟩,
    ⟨hf₂_not_int, fun V u hV h0V hu ↦
      not_locallyStabilizesOrigin_of_notMem_range isOpen_univ hV h0V (Set.mem_univ _)
        hf₂_cont.continuousOn hu hf₂_not_mem⟩,
    ⟨hf₂_aut_not_int, fun V u hV h0V hu ↦
      not_locallyStabilizesOrigin_of_notMem_range isOpen_univ hV h0V (Set.mem_univ _)
        hf₂_aut_cont.continuousOn hu hf₂_aut_not_mem⟩,
    ⟨hf₃_range ▸ by simp, hf₃_unstab⟩⟩

/-- **Discrete-time Brockett integrator obstruction**: for the nonholonomic integrator on `ℝ³ × ℝ²`
defined by `f(x, u) = (x₁ + u₁, x₂ + u₂, x₃ + x₁ u₂ - x₂ u₁)`, every target `(0, 0, ε)` with
`ε ≠ 0` lies outside `Set.range (Dynamics.brockettMap f)`, so
`0 ∉ interior (Set.range (Dynamics.brockettMap f))` and no locally continuous state-feedback law
locally asymptotically stabilizes the origin. -/
theorem brockettIntegrator_not_mem_interior_range :
    let f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun xu ↦
        (xu.1 0 + xu.2 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (xu.1 1 + xu.2 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (xu.1 2 + xu.1 0 * xu.2 1 - xu.1 1 * xu.2 0) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    (∀ ε : ℝ, ε ≠ 0 →
      (ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∉ Set.range (brockettMap f)) ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ interior (Set.range (brockettMap f)) ∧
    ∀ (V : Set (EuclideanSpace ℝ (Fin 3)))
      (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      IsOpen V → (0 : EuclideanSpace ℝ (Fin 3)) ∈ V → ContinuousOn u V →
      ¬ LocallyStabilizesOrigin f u := by
  intro f
  have hnot_eps : ∀ ε : ℝ, ε ≠ 0 →
      (ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∉ Set.range (brockettMap f) := by
    rintro ε hε ⟨⟨x, u⟩, hxu⟩
    have h0 : u 0 = 0 := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hxu
      simp [brockettMap_apply, f, EuclideanSpace.single] at h
      linarith
    have h1 : u 1 = 0 := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hxu
      simp [brockettMap_apply, f, EuclideanSpace.single] at h
      linarith
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hxu
    simp [brockettMap_apply, f, EuclideanSpace.single, h0, h1] at h2
    exact hε h2.symm
  have hnot_ball : ∀ δ > 0,
      ∃ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < δ ∧ y ∉ Set.range (brockettMap f) := by
    intro δ hδ
    refine ⟨(δ / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), ?_,
      hnot_eps (δ / 2) (half_pos hδ).ne'⟩
    rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one]
    exact half_lt_self hδ
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  refine ⟨hnot_eps, ?_, fun V u hV h0V hu ↦
    not_locallyStabilizesOrigin_of_notMem_range isOpen_univ hV h0V (Set.mem_univ _)
      hf_cont.continuousOn hu hnot_ball⟩
  intro h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  obtain ⟨y, hy_norm, hy_not⟩ := hnot_ball δ hδ
  exact hy_not (hball (by simpa [Metric.mem_ball, dist_zero_right] using hy_norm))

end BrockettWitnesses

end Dynamics
