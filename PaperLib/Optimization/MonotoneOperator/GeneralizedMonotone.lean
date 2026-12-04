/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Generalized Monotone Operators, Dao–Phan Resolvents, and Forward–Backward Splitting

Maximal $\eta$-strong monotonicity ($\eta \in \mathbb{R}$, unifying strong monotonicity for
$\eta > 0$, classical maximal monotonicity for $\eta = 0$, and maximal weak monotonicity for
$\eta < 0$), Dao–Phan's generalized resolvent theorem (single-valuedness, cocoercivity,
Minty surjectivity, and Lipschitz continuity of $J_{\gamma F}$ for $1 + \gamma \eta > 0$),
forward–backward splitting contractions and residual error bounds across all signed monotonicity
regimes, variational and composite optimization bridges, and nontrivial separation witnesses.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `MonotoneOperator.IsMaximalStronglyMonotone`: maximal $\eta$-strong monotonicity
  ($\eta \in \mathbb{R}$).
- `MonotoneOperator.fbMap`, `MonotoneOperator.fbStepResidual`: forward–backward splitting operator
  $T_{\mathrm{FB}}(z) = J_{\gamma F}(z - \gamma G(z))$ and step residual
  $R_\gamma(z) = z - T_{\mathrm{FB}}(z)$.
- `MonotoneOperator.IsFBContractionRegime`, `MonotoneOperator.fbContractionFactor`,
  `MonotoneOperator.fbContractionConst`: step-size regime and contraction constants across signed
  monotonicity parameters.

## Main results

- **Maximal $\eta$-strong monotonicity**:
  `MonotoneOperator.isMaximalStronglyMonotone_zero_iff`,
  `MonotoneOperator.isMaximalStronglyMonotone_iff_isMaximalMonotone_sub_smul_id`,
  `MonotoneOperator.isMaximalStronglyMonotone_iff_graph_maximal`,
  `MonotoneOperator.IsMaximalStronglyMonotone.eq_of_graph_subset`,
  `MonotoneOperator.isMaximalStronglyMonotone_ofFun_of_continuous`.
- **Generalized resolvent calculus (Dao–Phan)**:
  `MonotoneOperator.isAtMostSingleValued_setResolvent_of_isSetStronglyMonotone`,
  `MonotoneOperator.isCocoercive_of_mem_setResolvent_isSetStronglyMonotone`,
  `MonotoneOperator.effectiveDomain_setResolvent_eq_univ_iff_isMaximalStronglyMonotone`,
  `MonotoneOperator.IsMaximalStronglyMonotone.hasSingleValuedResolvent`,
  `MonotoneOperator.IsMaximalStronglyMonotone.isCocoercive_resolvent`,
  `MonotoneOperator.IsMaximalStronglyMonotone.lipschitzWith_resolvent`,
  `MonotoneOperator.IsMaximalStronglyMonotone.norm_resolvent_sub_le`.
- **Forward–backward splitting & contraction regimes**:
  `MonotoneOperator.mem_zeroSet_opAdd_iff_isFixedPt_fbMap`,
  `MonotoneOperator.isFBContractionRegime_of_add_pos`,
  `MonotoneOperator.isFBContractionRegime_of_add_zero`,
  `MonotoneOperator.isFBContractionRegime_of_add_neg`,
  `MonotoneOperator.isFBContractionRegime_convexOpt`,
  `MonotoneOperator.fbContractionFactor_lt_one`,
  `MonotoneOperator.fbContractionConst_mem_Ioo`,
  `MonotoneOperator.norm_fbMap_sub_le_factor`, `MonotoneOperator.norm_fbMap_sub_le`,
  `MonotoneOperator.lipschitzWith_fbMap_of_isFBContractionRegime`,
  `MonotoneOperator.contractingWith_fbMap_of_isFBContractionRegime`,
  `MonotoneOperator.existsUnique_fixedPt_fbMap_of_isFBContractionRegime`,
  `MonotoneOperator.existsUnique_zeroSet_opAdd_of_isFBContractionRegime`,
  `MonotoneOperator.fbStepResidual_lower_inner`,
  `MonotoneOperator.fbStepResidual_norm_bounds`,
  `MonotoneOperator.fbStepResidual_upper_inner`.
- **Optimization, MVIP, and VI bridges**:
  `MonotoneOperator.isStronglyMonotoneOperator_gradient_of_strongConvexOn`,
  `MonotoneOperator.mem_zeroSet_subdifferential_add_iff_mvip`,
  `MonotoneOperator.mem_zeroSet_subdifferential_add_gradient_iff_isMinOn`,
  `MonotoneOperator.mem_zeroSet_subdifferential_add_gradient_iff_isMinOn_epigraph`,
  `MonotoneOperator.mem_zeroSet_convexNormalCone_add_iff_isVariationalInequalitySol`,
  `MonotoneOperator.fbMap_convexNormalCone_eq_hilbertProjection`,
  `MonotoneOperator.isMaximalStronglyMonotone_subdifferential_coe`,
  `MonotoneOperator.isMaximalStronglyMonotone_convexNormalCone`,
  `MonotoneOperator.isMaximalStronglyMonotone_clarkeGradSubdiff_of_strongConvexOn`.
- **Separation & regime witnesses**:
  `MonotoneOperator.isMaximalStronglyMonotone_ofFun_neg_one`,
  `MonotoneOperator.exists_nontrivial_isMaximalStronglyMonotone_neg_not_isSetMonotone`,
  `MonotoneOperator.exists_nontrivial_fb_weak_strong_witness`,
  `MonotoneOperator.exists_nontrivial_fbContractionRegime_add_neg_witness`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  ISBN 978-3-319-48310-8, doi:10.1007/978-3-319-48311-5.
* M. N. Dao and H. M. Phan, *Adaptive Douglas–Rachford splitting algorithm for the sum of two
  operators*, SIAM Journal on Optimization **29** (2019), no. 4, 2697–2724.
* F. H. Clarke, *Optimization and Nonsmooth Analysis*, Classics in Applied Mathematics, Vol. 5,
  SIAM, Philadelphia, 1990.

## Tags

generalized monotone operator, weak monotonicity, strong monotonicity, Dao-Phan resolvent,
forward-backward splitting, Clarke generalized gradient, variational inequality
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Maximal η-Strong Monotonicity -/

section MaximalStronglyMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $F : H \to \mathcal{P}(H)$ on a real inner product space is
*maximally $\eta$-strongly monotone* ($\eta \in \mathbb{R}$, covering $\eta < 0$ weak monotonicity)
if it is $\eta$-strongly monotone and every pair $(x, u)$ satisfying
$\eta \|x - y\|^2 \le \langle x - y, u - v \rangle$ for all $(y, v) \in \mathrm{gra}(F)$ belongs
to $\mathrm{gra}(F)$. -/
@[expose]
def IsMaximalStronglyMonotone (η : ℝ) (F : H → Set H) : Prop :=
  IsSetStronglyMonotone η F ∧
    ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ F y → η * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ F x

/-- Definitional unfolding of `MonotoneOperator.IsMaximalStronglyMonotone`. -/
theorem isMaximalStronglyMonotone_def (η : ℝ) (F : H → Set H) :
    IsMaximalStronglyMonotone η F ↔
      IsSetStronglyMonotone η F ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ F y → η * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ F x :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsMaximalStronglyMonotone`. -/
@[simp, grind =]
theorem isMaximalStronglyMonotone_iff {η : ℝ} {F : H → Set H} :
    IsMaximalStronglyMonotone η F ↔
      IsSetStronglyMonotone η F ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ F y → η * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ F x :=
  Iff.rfl

/-- Every maximally $\eta$-strongly monotone operator is $\eta$-strongly monotone. -/
theorem IsMaximalStronglyMonotone.isSetStronglyMonotone {η : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) : IsSetStronglyMonotone η F :=
  hF.1

/-- Maximality criterion for `IsMaximalStronglyMonotone`: if $(x, u)$ is $\eta$-strongly
monotonically related to every pair in `graph F`, then `u ∈ F x`. -/
theorem IsMaximalStronglyMonotone.mem_of_stronglyMonotone {η : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) {x u : H}
    (h : ∀ ⦃y v : H⦄, v ∈ F y → η * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) : u ∈ F x :=
  hF.2 x u h

/-- Every maximally $\eta$-strongly monotone operator has a nonempty graph. -/
theorem IsMaximalStronglyMonotone.graph_nonempty {η : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) : (graph F).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : (0 : H) ∈ F 0 := hF.mem_of_stronglyMonotone fun y v hv ↦
    False.elim (show (y, v) ∈ (∅ : Set (H × H)) from hne ▸ hv)
  exact False.elim (show ((0 : H), (0 : H)) ∈ (∅ : Set (H × H)) from hne ▸ h0)

/-- Maximal $0$-strong monotonicity coincides with maximal monotonicity. -/
theorem isMaximalStronglyMonotone_zero_iff {F : H → Set H} :
    IsMaximalStronglyMonotone 0 F ↔ IsMaximalMonotone F := by
  simp only [isMaximalStronglyMonotone_iff, isMaximalMonotone_iff, isSetStronglyMonotone_iff,
    isSetMonotone_iff, zero_mul]

/-- Every maximally monotone operator is maximally $0$-strongly monotone. -/
theorem IsMaximalMonotone.isMaximalStronglyMonotone_zero {F : H → Set H}
    (hF : IsMaximalMonotone F) : IsMaximalStronglyMonotone 0 F :=
  isMaximalStronglyMonotone_zero_iff.mpr hF

/-- A set-valued operator $F$ is maximally $\eta$-strongly monotone if and only if
$F - \eta \mathrm{Id}$ is maximally monotone. -/
theorem isMaximalStronglyMonotone_iff_isMaximalMonotone_sub_smul_id {η : ℝ} {F : H → Set H} :
    IsMaximalStronglyMonotone η F ↔
      IsMaximalMonotone (opAdd F (ofFun fun x ↦ -(η • x))) := by
  rw [isMaximalStronglyMonotone_iff, isMaximalMonotone_iff, isSetStronglyMonotone_iff_sub_smul_id]
  refine and_congr_right fun _ ↦ ?_
  have hrew : ∀ x y u v : H,
      ⟪x - y, u - (v + -(η • y))⟫_ℝ = ⟪x - y, (u + η • x) - v⟫_ℝ - η * ‖x - y‖ ^ 2 := by
    intro x y u v
    rw [show u - (v + -(η • y)) = ((u + η • x) - v) - η • (x - y) by rw [smul_sub]; abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  constructor
  · intro hmax x u h
    refine ⟨u + η • x, hmax x (u + η • x) fun y v hv ↦ ?_, -(η • x), rfl,
      add_neg_cancel_right u (η • x)⟩
    have hineq := h (y := y) (v := v + -(η • y)) ⟨v, hv, -(η • y), rfl, rfl⟩
    rw [hrew] at hineq
    linarith
  · intro hmax x u h
    have hu_mem : u - η • x ∈ opAdd F (ofFun fun z ↦ -(η • z)) x := by
      refine hmax x (u - η • x) fun y w hw ↦ ?_
      rcases mem_opAdd_iff.mp hw with ⟨v, hv, _, rfl, rfl⟩
      have hrew' := hrew x y (u - η • x) v
      rw [sub_add_cancel] at hrew'
      rw [hrew']
      exact sub_nonneg.mpr (h hv)
    rcases mem_opAdd_iff.mp hu_mem with ⟨v, hv, _, rfl, heq⟩
    have hv_eq : v = u := by
      calc v = (v + -(η • x)) + η • x := (neg_add_cancel_right v (η • x)).symm
        _ = (u - η • x) + η • x := by rw [heq]
        _ = u := sub_add_cancel u (η • x)
    rwa [← hv_eq]

/-- Graph-maximality characterization: $F$ is maximally $\eta$-strongly monotone if and only if
$F$ is $\eta$-strongly monotone and admits no proper $\eta$-strongly monotone graph extension. -/
theorem isMaximalStronglyMonotone_iff_graph_maximal {η : ℝ} {F : H → Set H} :
    IsMaximalStronglyMonotone η F ↔
      IsSetStronglyMonotone η F ∧
        ¬ ∃ F' : H → Set H, graph F ⊂ graph F' ∧ IsSetStronglyMonotone η F' := by
  rw [isMaximalStronglyMonotone_iff]
  refine and_congr_right fun hmono ↦ ?_
  constructor
  · rintro hmax ⟨F', ⟨hsub, hnot⟩, hF'⟩
    apply hnot
    rintro ⟨x, u⟩ hx'
    rw [mem_graph_iff]
    exact hmax x u fun y v hv ↦
      hF' hx' (mem_graph_iff.mp (hsub (mem_graph_iff (p := (y, v)).mpr hv)))
  · intro hnomax x u hrel
    by_contra hu
    let F' : H → Set H := fun z ↦ F z ∪ {w | z = x ∧ w = u}
    have hsub : graph F ⊆ graph F' := fun p hp ↦ Or.inl hp
    have hssub : graph F ⊂ graph F' := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hu ?_⟩
      have hx' : (x, u) ∈ graph F' := Or.inr ⟨rfl, rfl⟩
      rwa [← heq, mem_graph_iff] at hx'
    have hF' : IsSetStronglyMonotone η F' := by
      rintro z₁ z₂ w₁ w₂ (hw₁ | ⟨hz₁, hw₁⟩) (hw₂ | ⟨hz₂, hw₂⟩)
      · exact hmono hw₁ hw₂
      · rw [hz₂, hw₂, norm_sub_rev z₁ x, show ⟪z₁ - x, w₁ - u⟫_ℝ = ⟪x - z₁, u - w₁⟫_ℝ by
          rw [show z₁ - x = -(x - z₁) by abel, show w₁ - u = -(u - w₁) by abel, inner_neg_neg]]
        exact hrel hw₁
      · rw [hz₁, hw₁]
        exact hrel hw₂
      · rw [hz₁, hw₁, hz₂, hw₂]
        simp
    exact hnomax ⟨F', hssub, hF'⟩

/-- If $F$ is maximally $\eta$-strongly monotone and $F'$ is an $\eta$-strongly monotone operator
with $\mathrm{gra}(F) \subseteq \mathrm{gra}(F')$, then $F' = F$. -/
theorem IsMaximalStronglyMonotone.eq_of_graph_subset {η : ℝ} {F F' : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) (hsub : graph F ⊆ graph F')
    (hF' : IsSetStronglyMonotone η F') : F' = F := by
  funext x
  ext u
  exact ⟨fun hu ↦ hF.mem_of_stronglyMonotone fun y v hv ↦
      hF' hu (mem_graph_iff.mp (hsub (mem_graph_iff (p := (y, v)).mpr hv))),
    fun hu ↦ mem_graph_iff.mp (hsub (mem_graph_iff (p := (x, u)).mpr hu))⟩

/-- Every continuous single-valued $\eta$-strongly monotone operator $B : H \to H$ lifts to a
maximally $\eta$-strongly monotone operator `ofFun B`. -/
theorem isMaximalStronglyMonotone_ofFun_of_continuous {η : ℝ} {B : H → H}
    (hB_strong : IsStronglyMonotoneOperator η B) (hB_cont : Continuous B) :
    IsMaximalStronglyMonotone η (ofFun B) := by
  rw [isMaximalStronglyMonotone_iff_isMaximalMonotone_sub_smul_id, opAdd_ofFun]
  have hB_mono : IsMonotoneOperator (fun x ↦ B x + -(η • x)) := by
    simpa only [sub_eq_add_neg] using isStronglyMonotoneOperator_iff_sub_smul_id.mp hB_strong
  exact isMaximalMonotone_ofFun_of_continuous hB_mono
    (hB_cont.add (continuous_const.smul continuous_id).neg)

end MaximalStronglyMonotone

/-! ### Generalized Resolvent Theorem (Dao–Phan) -/

section GeneralizedResolvent

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $F : H \to \mathcal{P}(H)$ is $\eta$-strongly monotone ($\eta \in \mathbb{R}$),
$\gamma > 0$, and $1 + \gamma \eta > 0$, then the set-valued resolvent $J_{\gamma F}$ is at most
single-valued. -/
theorem isAtMostSingleValued_setResolvent_of_isSetStronglyMonotone {η γ : ℝ} {F : H → Set H}
    (hF : IsSetStronglyMonotone η F) (hγ : 0 < γ) (hpos : 0 < 1 + γ * η) :
    IsAtMostSingleValued (setResolvent F γ) :=
  isAtMostSingleValued_setResolvent_of_isSetHypomonotone (μ := -η)
    (isSetHypomonotone_iff_isSetStronglyMonotone.mpr (by simpa only [neg_neg] using hF))
    hγ.le (by linarith)

/-- If $F : H \to \mathcal{P}(H)$ is $\eta$-strongly monotone ($\eta \in \mathbb{R}$) and
$\gamma > 0$, then every selection $J : H \to H$ satisfying $J(u) \in J_{\gamma F}(u)$ for all
$u \in H$ is $(1 + \gamma \eta)$-cocoercive. -/
theorem isCocoercive_of_mem_setResolvent_isSetStronglyMonotone {η γ : ℝ} {F : H → Set H}
    (hF : IsSetStronglyMonotone η F) (hγ : 0 < γ) {J : H → H}
    (hJ : ∀ u : H, J u ∈ setResolvent F γ u) :
    IsCocoercive (1 + γ * η) J := by
  simpa only [sub_eq_add_neg, mul_neg, neg_neg] using
    isCocoercive_of_mem_setResolvent_isSetHypomonotone (μ := -η)
      (isSetHypomonotone_iff_isSetStronglyMonotone.mpr (by simpa only [neg_neg] using hF))
      hγ.le hJ

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Dao–Phan generalized Minty surjectivity**: on a real Hilbert space $H$, if $F$ is
$\eta$-strongly monotone ($\eta \in \mathbb{R}$), $\gamma > 0$, and $1 + \gamma \eta > 0$, then
$\mathrm{dom}(J_{\gamma F}) = H$ if and only if $F$ is maximally $\eta$-strongly monotone. -/
theorem effectiveDomain_setResolvent_eq_univ_iff_isMaximalStronglyMonotone {η γ : ℝ}
    {F : H → Set H} (hF : IsSetStronglyMonotone η F) (hγ : 0 < γ) (hpos : 0 < 1 + γ * η) :
    effectiveDomain (setResolvent F γ) = Set.univ ↔ IsMaximalStronglyMonotone η F := by
  let A : H → Set H := opAdd F (ofFun fun x ↦ -(η • x))
  let c : ℝ := γ / (1 + γ * η)
  have hc : 0 < c := div_pos hγ hpos
  -- Step 1: Identify `x ∈ J_{γ F}((1 + γ η) y)` with `y - x ∈ c (F - η Id)(x)`.
  have hrel : ∀ x y : H, y - x ∈ opSmul c A x ↔ x ∈ setResolvent F γ ((1 + γ * η) • y) := by
    intro x y
    simp only [mem_opSmul_iff, A, mem_opAdd_iff, mem_ofFun_iff, mem_setResolvent_iff]
    constructor
    · rintro ⟨_, ⟨v, hv, _, rfl, rfl⟩, heq⟩
      refine ⟨v, hv, ?_⟩
      have hmul := congrArg ((1 + γ * η) • ·) heq
      rw [smul_smul, show (1 + γ * η) * c = γ by dsimp only [c]; field_simp [hpos.ne']] at hmul
      simp only [smul_add, smul_neg, smul_smul, smul_sub, add_smul, one_smul] at hmul
      rw [add_smul, one_smul]
      calc x + γ • v = ((x + (γ * η) • x) + (γ • v + -((γ * η) • x))) := by abel
        _ = y + (γ * η) • y := by rw [hmul]; abel
    · rintro ⟨v, hv, heq⟩
      refine ⟨v + -(η • x), ⟨v, hv, -(η • x), rfl, rfl⟩, ?_⟩
      have hscale : γ • (v + -(η • x)) = (1 + γ * η) • (y - x) := by
        simp only [smul_add, smul_neg, smul_smul, smul_sub, add_smul, one_smul]
        rw [add_smul, one_smul] at heq
        calc γ • v + -((γ * η) • x) = (x + γ • v) - x - (γ * η) • x := by abel
          _ = (y + (γ * η) • y) - x - (γ * η) • x := by rw [heq]
          _ = y + (γ * η) • y - (x + (γ * η) • x) := by abel
      calc c • (v + -(η • x)) = ((1 + γ * η)⁻¹ * γ) • (v + -(η • x)) := by
            congr 1; dsimp only [c]; ring
        _ = (1 + γ * η)⁻¹ • (γ • (v + -(η • x))) := mul_smul _ _ _
        _ = (1 + γ * η)⁻¹ • ((1 + γ * η) • (y - x)) := by rw [hscale]
        _ = y - x := inv_smul_smul₀ hpos.ne' (y - x)
  -- Step 2: Reduce maximal η-strong monotonicity of `F` to Minty surjectivity of `c A`.
  rw [isMaximalStronglyMonotone_iff_isMaximalMonotone_sub_smul_id]
  have hc_iff : IsMaximalMonotone A ↔ IsMaximalMonotone (opSmul c A) := by
    refine ⟨fun hA ↦ hA.opSmul hc, fun hcA ↦ ?_⟩
    have hinv := hcA.opSmul (inv_pos.mpr hc)
    rwa [opSmul_smul, inv_mul_cancel₀ hc.ne', opSmul_one] at hinv
  rw [hc_iff, isMaximalMonotone_iff_surjective_id_add]
  -- Step 3: Transport surjectivity between `Id + c A` and `setResolvent F γ` via `(1 + γ η) • ·`.
  have hmono_cA : IsSetMonotone (opSmul c A) :=
    isSetMonotone_opSmul hc.le (isSetStronglyMonotone_iff_sub_smul_id.mp hF)
  refine ⟨fun heff ↦ ⟨hmono_cA, fun y ↦ ?_⟩, fun ⟨_, hsurj⟩ ↦ ?_⟩
  · have hmem : (1 + γ * η) • y ∈ effectiveDomain (setResolvent F γ) := by
      rw [heff]; exact Set.mem_univ _
    obtain ⟨x, hx⟩ := mem_effectiveDomain_iff.mp hmem
    exact ⟨x, (hrel x y).mpr hx⟩
  · ext z
    simp only [mem_effectiveDomain_iff, Set.Nonempty, Set.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := hsurj ((1 + γ * η)⁻¹ • z)
    refine ⟨x, ?_⟩
    have hx' := (hrel x ((1 + γ * η)⁻¹ • z)).mp hx
    rwa [smul_inv_smul₀ hpos.ne'] at hx'

/-- If $F$ is maximally $\eta$-strongly monotone ($\eta \in \mathbb{R}$) on a real Hilbert space
$H$, $\gamma > 0$, and $1 + \gamma \eta > 0$, then `resolvent F γ` is a single-valued resolvent of
$F$. -/
theorem IsMaximalStronglyMonotone.hasSingleValuedResolvent {η γ : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) (hγ : 0 < γ) (hpos : 0 < 1 + γ * η) :
    HasSingleValuedResolvent F γ (resolvent F γ) := by
  intro u
  have heff : effectiveDomain (setResolvent F γ) = Set.univ :=
    (effectiveDomain_setResolvent_eq_univ_iff_isMaximalStronglyMonotone
      hF.isSetStronglyMonotone hγ hpos).mpr hF
  have hne : (setResolvent F γ u).Nonempty := by
    rw [← mem_effectiveDomain_iff, heff]; exact Set.mem_univ u
  obtain ⟨x, hx⟩ := hne
  have hex : ∃ x' : H, ∃ v ∈ F x', x' + γ • v = u := ⟨x, mem_setResolvent_iff.mp hx⟩
  have hmem : resolvent F γ u ∈ setResolvent F γ u :=
    mem_setResolvent_iff.mpr (resolvent_spec_of_exists hex)
  exact (isAtMostSingleValued_setResolvent_of_isSetStronglyMonotone
    hF.isSetStronglyMonotone hγ hpos u).eq_singleton_of_mem hmem

/-- If $F$ is maximally $\eta$-strongly monotone ($\eta \in \mathbb{R}$) on a real Hilbert space
$H$, $\gamma > 0$, and $1 + \gamma \eta > 0$, then `resolvent F γ` is
$(1 + \gamma \eta)$-cocoercive. -/
theorem IsMaximalStronglyMonotone.isCocoercive_resolvent {η γ : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) (hγ : 0 < γ) (hpos : 0 < 1 + γ * η) :
    IsCocoercive (1 + γ * η) (resolvent F γ) :=
  isCocoercive_of_mem_setResolvent_isSetStronglyMonotone hF.isSetStronglyMonotone hγ
    fun u ↦ (hF.hasSingleValuedResolvent hγ hpos).mem_setResolvent u

/-- If $F$ is maximally $\eta$-strongly monotone ($\eta \in \mathbb{R}$) on a real Hilbert space
$H$, $\gamma > 0$, and $1 + \gamma \eta > 0$, then `resolvent F γ` is
$(1 + \gamma \eta)^{-1}$-Lipschitz. -/
theorem IsMaximalStronglyMonotone.lipschitzWith_resolvent {η γ : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) (hγ : 0 < γ) (hpos : 0 < 1 + γ * η) :
    LipschitzWith (Real.toNNReal (1 + γ * η)⁻¹) (resolvent F γ) :=
  (hF.isCocoercive_resolvent hγ hpos).lipschitzWith hpos

/-- Explicit norm bound for the resolvent of a maximally $\eta$-strongly monotone operator:
$\|J_{\gamma F}(x) - J_{\gamma F}(y)\| \le (1 + \gamma \eta)^{-1} \|x - y\|$ when $\gamma > 0$
and $1 + \gamma \eta > 0$. -/
theorem IsMaximalStronglyMonotone.norm_resolvent_sub_le {η γ : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) (hγ : 0 < γ) (hpos : 0 < 1 + γ * η) (x y : H) :
    ‖resolvent F γ x - resolvent F γ y‖ ≤ (1 + γ * η)⁻¹ * ‖x - y‖ :=
  (hF.isCocoercive_resolvent hγ hpos).norm_sub_le hpos x y

end Hilbert

end GeneralizedResolvent

/-! ### Forward–Backward Splitting Operator, Contraction & Residual Bounds -/

section ForwardBackward

section FBDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The forward–backward splitting operator $T_{\mathrm{FB}}(z) := J_{\gamma F}(z - \gamma G(z))$.
-/
@[expose]
noncomputable def fbMap (F : H → Set H) (G : H → H) (γ : ℝ) (z : H) : H :=
  resolvent F γ (z - γ • G z)

/-- Definitional unfolding of `MonotoneOperator.fbMap`. -/
theorem fbMap_def (F : H → Set H) (G : H → H) (γ : ℝ) :
    fbMap F G γ = fun z ↦ resolvent F γ (z - γ • G z) :=
  rfl

/-- Pointwise evaluation formula for `MonotoneOperator.fbMap`. -/
@[simp, grind =]
theorem fbMap_apply (F : H → Set H) (G : H → H) (γ : ℝ) (z : H) :
    fbMap F G γ z = resolvent F γ (z - γ • G z) :=
  rfl

/-- The forward–backward step residual $R_{\gamma}(z) := z - T_{\mathrm{FB}}(z)$. -/
@[expose]
noncomputable def fbStepResidual (F : H → Set H) (G : H → H) (γ : ℝ) (z : H) : H :=
  z - fbMap F G γ z

/-- Definitional unfolding of `MonotoneOperator.fbStepResidual`. -/
theorem fbStepResidual_def (F : H → Set H) (G : H → H) (γ : ℝ) :
    fbStepResidual F G γ = fun z ↦ z - fbMap F G γ z :=
  rfl

/-- Pointwise evaluation formula for `MonotoneOperator.fbStepResidual`. -/
@[simp, grind =]
theorem fbStepResidual_apply (F : H → Set H) (G : H → H) (γ : ℝ) (z : H) :
    fbStepResidual F G γ z = z - fbMap F G γ z :=
  rfl

/-- Relation between `fbStepResidual` and the scaled forward–backward gradient mapping `fbResidual`:
$R_\gamma(z) = \gamma \mathcal{G}_\gamma(z)$ for $\gamma \ne 0$. -/
theorem fbStepResidual_eq_smul_fbResidual (F : H → Set H) (G : H → H) {γ : ℝ} (hγ : γ ≠ 0)
    (z : H) :
    fbStepResidual F G γ z = γ • fbResidual G (resolvent F γ) γ z := by
  rw [fbStepResidual_apply, fbMap_apply, fbResidual_apply, smul_inv_smul₀ hγ]

end FBDefs

/-- Fixed-point characterization of $\mathrm{zer}(F + G)$: for a maximally $\eta$-strongly
monotone operator $F$ on a real Hilbert space, $\gamma > 0$, and $1 + \gamma \eta > 0$,
$z^* \in \mathrm{zer}(F + G) \iff T_{\mathrm{FB}}(z^*) = z^*$. -/
theorem mem_zeroSet_opAdd_iff_isFixedPt_fbMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {η γ : ℝ} {F : H → Set H}
    (hF : IsMaximalStronglyMonotone η F) (hγ : 0 < γ) (hpos : 0 < 1 + γ * η)
    (G : H → H) (zStar : H) :
    zStar ∈ zeroSet (opAdd F (ofFun G)) ↔ fbMap F G γ zStar = zStar := by
  have hJ := hF.hasSingleValuedResolvent hγ hpos
  rw [opAdd_comm, ← fbResidual_eq_zero_iff_mem_zeroSet hγ.ne' hJ zStar,
    fbResidual_apply, smul_eq_zero, or_iff_right (inv_ne_zero hγ.ne'), sub_eq_zero, eq_comm,
    fbMap_apply]

section ContractionRegime

/-- Parameter regime in which the forward–backward operator $J_{\gamma F} \circ (\mathrm{Id} -
\gamma G)$ is a strict contraction for $\eta_F$-strongly monotone $F$ and $\eta_G$-strongly
monotone, $L$-Lipschitz $G$. -/
@[expose]
def IsFBContractionRegime (ηF ηG L γ : ℝ) : Prop :=
  0 < γ ∧ 0 ≤ L ∧ 0 < 1 + γ * ηF ∧ 0 < 2 * (ηF + ηG) + γ * ηF ^ 2 - γ * L ^ 2

/-- Definitional unfolding of `MonotoneOperator.IsFBContractionRegime`. -/
theorem isFBContractionRegime_def (ηF ηG L γ : ℝ) :
    IsFBContractionRegime ηF ηG L γ ↔
      0 < γ ∧ 0 ≤ L ∧ 0 < 1 + γ * ηF ∧ 0 < 2 * (ηF + ηG) + γ * ηF ^ 2 - γ * L ^ 2 :=
  Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsFBContractionRegime`. -/
@[simp, grind =]
theorem isFBContractionRegime_iff {ηF ηG L γ : ℝ} :
    IsFBContractionRegime ηF ηG L γ ↔
      0 < γ ∧ 0 ≤ L ∧ 0 < 1 + γ * ηF ∧ 0 < 2 * (ηF + ηG) + γ * ηF ^ 2 - γ * L ^ 2 :=
  Iff.rfl

/-- Sufficient step-size condition for `IsFBContractionRegime` when $\eta_F + \eta_G > 0$. -/
theorem isFBContractionRegime_of_add_pos {ηF ηG L γ : ℝ}
    (hadd : 0 < ηF + ηG) (hL : 0 ≤ L) (hγ : 0 < γ) (h1 : 0 < 1 + γ * ηF)
    (h2 : |ηF| < L → γ < 2 * (ηF + ηG) / (L ^ 2 - ηF ^ 2)) :
    IsFBContractionRegime ηF ηG L γ := by
  refine ⟨hγ, hL, h1, ?_⟩
  rcases lt_or_ge |ηF| L with hlt | hle
  · have hsq : ηF ^ 2 < L ^ 2 := by
      have habs : |ηF| ^ 2 < L ^ 2 := by nlinarith [abs_nonneg ηF]
      simpa [sq_abs] using habs
    have hmul : γ * (L ^ 2 - ηF ^ 2) < 2 * (ηF + ηG) :=
      (lt_div_iff₀ (sub_pos.mpr hsq)).mp (h2 hlt)
    linarith
  · have hsq : L ^ 2 ≤ ηF ^ 2 := by
      have habs : L ^ 2 ≤ |ηF| ^ 2 := by nlinarith [abs_nonneg ηF]
      simpa [sq_abs] using habs
    have hmul : 0 ≤ γ * (ηF ^ 2 - L ^ 2) := mul_nonneg hγ.le (sub_nonneg.mpr hsq)
    linarith

/-- Sufficient step-size condition for `IsFBContractionRegime` when $\eta_F + \eta_G = 0$ and
$L < \eta_F$: every step size $\gamma > 0$ yields a contraction. -/
theorem isFBContractionRegime_of_add_zero {ηF ηG L γ : ℝ}
    (hadd : ηF + ηG = 0) (hL : 0 ≤ L) (hL_lt : L < ηF) (hγ : 0 < γ) :
    IsFBContractionRegime ηF ηG L γ := by
  have hηF : 0 < ηF := lt_of_le_of_lt hL hL_lt
  have hsq : L ^ 2 < ηF ^ 2 := by nlinarith
  refine ⟨hγ, hL, by positivity, ?_⟩
  have hmul : 0 < γ * (ηF ^ 2 - L ^ 2) := mul_pos hγ (sub_pos.mpr hsq)
  linarith

/-- Sufficient step-size condition for `IsFBContractionRegime` when $\eta_F + \eta_G < 0$ and
$L < \eta_F$: every step size $\gamma > -2(\eta_F + \eta_G) / (\eta_F^2 - L^2)$ yields a
contraction. -/
theorem isFBContractionRegime_of_add_neg {ηF ηG L γ : ℝ}
    (hadd : ηF + ηG < 0) (hL : 0 ≤ L) (hL_lt : L < ηF)
    (hγ : -2 * (ηF + ηG) / (ηF ^ 2 - L ^ 2) < γ) :
    IsFBContractionRegime ηF ηG L γ := by
  have hηF : 0 < ηF := lt_of_le_of_lt hL hL_lt
  have hsq : 0 < ηF ^ 2 - L ^ 2 := sub_pos.mpr (by nlinarith)
  have hlb_pos : 0 < -2 * (ηF + ηG) / (ηF ^ 2 - L ^ 2) := div_pos (by linarith) hsq
  have hγ_pos : 0 < γ := lt_trans hlb_pos hγ
  have hmul : -2 * (ηF + ηG) < γ * (ηF ^ 2 - L ^ 2) := (div_lt_iff₀ hsq).mp hγ
  refine ⟨hγ_pos, hL, by positivity, ?_⟩
  linarith

/-- Standard strongly convex composite optimization regime ($\eta_F = 0$, $\eta_G > 0$,
$0 < \gamma < 2\eta_G / L^2$). -/
theorem isFBContractionRegime_convexOpt {ηG L γ : ℝ}
    (hηG : 0 < ηG) (hL : 0 ≤ L) (hγ_pos : 0 < γ)
    (hγ_lt : 0 < L → γ < 2 * ηG / L ^ 2) :
    IsFBContractionRegime 0 ηG L γ := by
  refine ⟨hγ_pos, hL, by norm_num, ?_⟩
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · linarith
  · have hmul : γ * L ^ 2 < 2 * ηG := (lt_div_iff₀ (sq_pos_of_pos hL_pos)).mp (hγ_lt hL_pos)
    linarith

/-- Strongly convex composite optimization regime with strictly positive Lipschitz modulus
($\eta_F = 0$, $L > 0$, $0 < \gamma < 2\eta_G / L^2$). -/
theorem isFBContractionRegime_convexOpt_of_pos {ηG L γ : ℝ}
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * ηG / L ^ 2) :
    IsFBContractionRegime 0 ηG L γ :=
  isFBContractionRegime_convexOpt (by
    have hmul : γ * L ^ 2 < 2 * ηG := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hγ_lt
    nlinarith [sq_pos_of_pos hL]) hL.le hγ_pos fun _ ↦ hγ_lt

/-- Raw forward–backward contraction factor
$\sqrt{1 - 2\gamma \eta_G + \gamma^2 L^2} / (1 + \gamma \eta_F)$. -/
@[expose]
noncomputable def fbContractionFactor (ηF ηG L γ : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * γ * ηG + γ ^ 2 * L ^ 2) / (1 + γ * ηF)

/-- Definitional unfolding of `MonotoneOperator.fbContractionFactor`. -/
theorem fbContractionFactor_def (ηF ηG L γ : ℝ) :
    fbContractionFactor ηF ηG L γ =
      Real.sqrt (1 - 2 * γ * ηG + γ ^ 2 * L ^ 2) / (1 + γ * ηF) :=
  rfl

/-- Strictly positive contraction constant $\max(1/2,\, \mathrm{fbContractionFactor}(\eta_F, \eta_G,
L, \gamma))$ lying in $(0, 1)$ across the entire contraction regime. -/
@[expose]
noncomputable def fbContractionConst (ηF ηG L γ : ℝ) : ℝ :=
  max (1 / 2) (fbContractionFactor ηF ηG L γ)

/-- Definitional unfolding of `MonotoneOperator.fbContractionConst`. -/
theorem fbContractionConst_def (ηF ηG L γ : ℝ) :
    fbContractionConst ηF ηG L γ = max (1 / 2) (fbContractionFactor ηF ηG L γ) :=
  rfl

/-- `fbContractionConst` is unconditionally nonnegative. -/
theorem fbContractionConst_nonneg (ηF ηG L γ : ℝ) :
    0 ≤ fbContractionConst ηF ηG L γ :=
  le_trans (by norm_num) (le_max_left _ _)

/-- Nonnegativity of `fbContractionFactor` whenever $1 + \gamma \eta_F > 0$. -/
theorem fbContractionFactor_nonneg {ηF ηG L γ : ℝ} (hreg : IsFBContractionRegime ηF ηG L γ) :
    0 ≤ fbContractionFactor ηF ηG L γ :=
  div_nonneg (Real.sqrt_nonneg _) hreg.2.2.1.le

/-- Strict contraction bound `fbContractionFactor ηF ηG L γ < 1` under `IsFBContractionRegime`. -/
theorem fbContractionFactor_lt_one {ηF ηG L γ : ℝ} (hreg : IsFBContractionRegime ηF ηG L γ) :
    fbContractionFactor ηF ηG L γ < 1 := by
  rcases hreg with ⟨hγ, _, h1, h2⟩
  rw [fbContractionFactor_def, div_lt_one h1, Real.sqrt_lt' h1]
  have hdiff : (1 + γ * ηF) ^ 2 - (1 - 2 * γ * ηG + γ ^ 2 * L ^ 2) =
      γ * (2 * (ηF + ηG) + γ * ηF ^ 2 - γ * L ^ 2) := by
    ring
  have hpos : 0 < (1 + γ * ηF) ^ 2 - (1 - 2 * γ * ηG + γ ^ 2 * L ^ 2) := by
    rw [hdiff]
    exact mul_pos hγ h2
  linarith

/-- Under `IsFBContractionRegime`, `fbContractionConst ηF ηG L γ` lies strictly in `(0, 1)`. -/
theorem fbContractionConst_mem_Ioo {ηF ηG L γ : ℝ} (hreg : IsFBContractionRegime ηF ηG L γ) :
    fbContractionConst ηF ηG L γ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (fbContractionFactor_lt_one hreg)⟩

end ContractionRegime

section FBContractionTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sharp Lipschitz bound on `fbMap F G γ` with constant `fbContractionFactor ηF ηG L γ`. -/
theorem norm_fbMap_sub_le_factor {ηF ηG L γ : ℝ} {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ) (z w : H) :
    ‖fbMap F G γ z - fbMap F G γ w‖ ≤ fbContractionFactor ηF ηG L γ * ‖z - w‖ := by
  rcases hreg with ⟨hγ, _, h1, _⟩
  have hres_lip := (hF.lipschitzWith_resolvent hγ h1).dist_le_mul (z - γ • G z) (w - γ • G w)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr h1.le)] at hres_lip
  have hfwd_sq := hG_strong.norm_sub_smul_sub_sq_le hG_lip hγ.le 0 z w
  simp only [sub_zero] at hfwd_sq
  set r : ℝ := 1 - 2 * γ * ηG + γ ^ 2 * L ^ 2
  have hfwd : ‖(z - γ • G z) - (w - γ • G w)‖ ≤ Real.sqrt r * ‖z - w‖ := by
    rcases le_or_gt r 0 with hr0 | hr_pos
    · have hsq0 : ‖(z - γ • G z) - (w - γ • G w)‖ ^ 2 ≤ 0 :=
        hfwd_sq.trans (mul_nonpos_of_nonpos_of_nonneg hr0 (sq_nonneg _))
      have hnorm0 : ‖(z - γ • G z) - (w - γ • G w)‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      rw [hnorm0, Real.sqrt_eq_zero_of_nonpos hr0, zero_mul]
    · have hnn : 0 ≤ Real.sqrt r * ‖z - w‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hsq : ‖(z - γ • G z) - (w - γ • G w)‖ ^ 2 ≤ (Real.sqrt r * ‖z - w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr_pos.le]
        exact hfwd_sq
      exact (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq
  calc ‖fbMap F G γ z - fbMap F G γ w‖
      ≤ (1 + γ * ηF)⁻¹ * ‖(z - γ • G z) - (w - γ • G w)‖ := hres_lip
    _ ≤ (1 + γ * ηF)⁻¹ * (Real.sqrt r * ‖z - w‖) :=
        mul_le_mul_of_nonneg_left hfwd (inv_nonneg.mpr h1.le)
    _ = fbContractionFactor ηF ηG L γ * ‖z - w‖ := by
        rw [fbContractionFactor_def, div_eq_inv_mul, mul_assoc]

/-- Norm Lipschitz bound on `fbMap F G γ` with constant
`c = fbContractionConst ηF ηG L γ ∈ Set.Ioo 0 1`. -/
theorem norm_fbMap_sub_le {ηF ηG L γ : ℝ} {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ) (z w : H) :
    ‖fbMap F G γ z - fbMap F G γ w‖ ≤ fbContractionConst ηF ηG L γ * ‖z - w‖ :=
  (norm_fbMap_sub_le_factor hF hG_strong hG_lip hreg z w).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- `LipschitzWith` bound on `fbMap F G γ` with constant
`fbContractionConst ηF ηG L γ ∈ Set.Ioo 0 1`. -/
theorem lipschitzWith_fbMap_of_isFBContractionRegime {ηF ηG L γ : ℝ}
    {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ) :
    LipschitzWith ⟨fbContractionConst ηF ηG L γ, fbContractionConst_nonneg ηF ηG L γ⟩
      (fbMap F G γ) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_fbMap_sub_le hF hG_strong hG_lip hreg z w

/-- `ContractingWith` instance for `fbMap F G γ` under `IsFBContractionRegime`. -/
theorem contractingWith_fbMap_of_isFBContractionRegime {ηF ηG L γ : ℝ}
    {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ) :
    ContractingWith ⟨fbContractionConst ηF ηG L γ, fbContractionConst_nonneg ηF ηG L γ⟩
      (fbMap F G γ) :=
  ⟨by exact_mod_cast (fbContractionConst_mem_Ioo hreg).2,
    lipschitzWith_fbMap_of_isFBContractionRegime hF hG_strong hG_lip hreg⟩

/-- Existence and uniqueness of the fixed point of `fbMap F G γ` under `IsFBContractionRegime`. -/
theorem existsUnique_fixedPt_fbMap_of_isFBContractionRegime {ηF ηG L γ : ℝ}
    {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ) :
    ∃! zStar : H, fbMap F G γ zStar = zStar := by
  have hcon := contractingWith_fbMap_of_isFBContractionRegime hF hG_strong hG_lip hreg
  exact ⟨hcon.fixedPoint (fbMap F G γ), hcon.fixedPoint_isFixedPt,
    fun _ hy ↦ hcon.fixedPoint_unique hy⟩

/-- Existence and uniqueness of a solution $z^* \in \mathrm{zer}(F + G)$ under
`IsFBContractionRegime`. -/
theorem existsUnique_zeroSet_opAdd_of_isFBContractionRegime {ηF ηG L γ : ℝ}
    {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ) :
    ∃! zStar : H, zStar ∈ zeroSet (opAdd F (ofFun G)) :=
  (existsUnique_congr fun z ↦
    mem_zeroSet_opAdd_iff_isFixedPt_fbMap hF hreg.1 hreg.2.2.1 G z).mpr
    (existsUnique_fixedPt_fbMap_of_isFBContractionRegime hF hG_strong hG_lip hreg)

private lemma norm_fbMap_sub_zeroSet_le {ηF ηG L γ : ℝ} {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ)
    {zStar : H} (hzStar : zStar ∈ zeroSet (opAdd F (ofFun G))) (z : H) :
    ‖fbMap F G γ z - zStar‖ ≤ fbContractionConst ηF ηG L γ * ‖z - zStar‖ := by
  have hfix : fbMap F G γ zStar = zStar :=
    (mem_zeroSet_opAdd_iff_isFixedPt_fbMap hF hreg.1 hreg.2.2.1 G zStar).mp hzStar
  simpa only [hfix] using norm_fbMap_sub_le hF hG_strong hG_lip hreg z zStar

/-- Strong-monotonicity-like lower inner-product bound for the forward–backward step residual:
$(1 - c) \|z - z^*\|^2 \le \langle z - z^*, R_\gamma(z) \rangle$. -/
theorem fbStepResidual_lower_inner {ηF ηG L γ : ℝ} {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ)
    {zStar : H} (hzStar : zStar ∈ zeroSet (opAdd F (ofFun G))) (z : H) :
    (1 - fbContractionConst ηF ηG L γ) * ‖z - zStar‖ ^ 2 ≤
      ⟪z - zStar, fbStepResidual F G γ z⟫_ℝ := by
  have hc := norm_fbMap_sub_zeroSet_le hF hG_strong hG_lip hreg hzStar z
  have hsub : fbStepResidual F G γ z = (z - zStar) - (fbMap F G γ z - zStar) := by
    rw [fbStepResidual_apply]; abel
  have hcs : ⟪z - zStar, fbMap F G γ z - zStar⟫_ℝ ≤
      fbContractionConst ηF ηG L γ * ‖z - zStar‖ ^ 2 := by
    calc ⟪z - zStar, fbMap F G γ z - zStar⟫_ℝ
        ≤ ‖z - zStar‖ * ‖fbMap F G γ z - zStar‖ := real_inner_le_norm _ _
      _ ≤ ‖z - zStar‖ * (fbContractionConst ηF ηG L γ * ‖z - zStar‖) :=
          mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ = fbContractionConst ηF ηG L γ * ‖z - zStar‖ ^ 2 := by ring
  rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Two-sided error-bound equivalence between the forward–backward step residual and the distance
to the solution: $(1 - c)\|z - z^*\| \le \|R_\gamma(z)\| \le (1 + c)\|z - z^*\|$. -/
theorem fbStepResidual_norm_bounds {ηF ηG L γ : ℝ} {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ)
    {zStar : H} (hzStar : zStar ∈ zeroSet (opAdd F (ofFun G))) (z : H) :
    (1 - fbContractionConst ηF ηG L γ) * ‖z - zStar‖ ≤ ‖fbStepResidual F G γ z‖ ∧
      ‖fbStepResidual F G γ z‖ ≤ (1 + fbContractionConst ηF ηG L γ) * ‖z - zStar‖ := by
  have hc := norm_fbMap_sub_zeroSet_le hF hG_strong hG_lip hreg hzStar z
  have htri : ‖z - zStar‖ ≤ ‖fbStepResidual F G γ z‖ + ‖fbMap F G γ z - zStar‖ := by
    calc ‖z - zStar‖ = ‖fbStepResidual F G γ z + (fbMap F G γ z - zStar)‖ := by
          rw [fbStepResidual_apply]; congr 1; abel
      _ ≤ ‖fbStepResidual F G γ z‖ + ‖fbMap F G γ z - zStar‖ := norm_add_le _ _
  have hhigh : ‖fbStepResidual F G γ z‖ ≤ (1 + fbContractionConst ηF ηG L γ) * ‖z - zStar‖ := by
    calc ‖fbStepResidual F G γ z‖ = ‖(z - zStar) - (fbMap F G γ z - zStar)‖ := by
          rw [fbStepResidual_apply]; congr 1; abel
      _ ≤ ‖z - zStar‖ + ‖fbMap F G γ z - zStar‖ := norm_sub_le _ _
      _ ≤ ‖z - zStar‖ + fbContractionConst ηF ηG L γ * ‖z - zStar‖ := add_le_add le_rfl hc
      _ = (1 + fbContractionConst ηF ηG L γ) * ‖z - zStar‖ := by ring
  exact ⟨by linarith, hhigh⟩

/-- Upper inner-product bound for the forward–backward step residual:
$\langle z - z^*, R_\gamma(z) \rangle \le (1 + c) \|z - z^*\|^2$. -/
theorem fbStepResidual_upper_inner {ηF ηG L γ : ℝ} {F : H → Set H} {G : H → H}
    (hF : IsMaximalStronglyMonotone ηF F)
    (hG_strong : IsStronglyMonotoneOperator ηG G)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hreg : IsFBContractionRegime ηF ηG L γ)
    {zStar : H} (hzStar : zStar ∈ zeroSet (opAdd F (ofFun G))) (z : H) :
    ⟪z - zStar, fbStepResidual F G γ z⟫_ℝ ≤
      (1 + fbContractionConst ηF ηG L γ) * ‖z - zStar‖ ^ 2 := by
  have hhigh := (fbStepResidual_norm_bounds hF hG_strong hG_lip hreg hzStar z).2
  calc ⟪z - zStar, fbStepResidual F G γ z⟫_ℝ
      ≤ ‖z - zStar‖ * ‖fbStepResidual F G γ z‖ := real_inner_le_norm _ _
    _ ≤ ‖z - zStar‖ * ((1 + fbContractionConst ηF ηG L γ) * ‖z - zStar‖) :=
        mul_le_mul_of_nonneg_left hhigh (norm_nonneg _)
    _ = (1 + fbContractionConst ηF ηG L γ) * ‖z - zStar‖ ^ 2 := by ring

end FBContractionTheorems

end ForwardBackward

/-! ### Optimization, MVIP, and VI Bridges -/

section Bridges

private lemma tendsto_inv_mul_sub_of_hasGradientAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : H → ℝ} {g x : H} (hh : HasGradientAt h g x) (v : H) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (h (x + t • v) - h x)) (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, v⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ h (x + t • v)) ⟪g, v⟫_ℝ 0 := by
    have hf : HasFDerivAt h (InnerProductSpace.toDual ℝ H g) (x + (0 : ℝ) • v) := by
      simpa using hh.hasFDerivAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt 0 hline
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  refine hslope.congr fun t ↦ ?_
  simp only [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, smul_eq_mul]

private lemma strongConvexOn_tangent_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {η : ℝ} {h : H → ℝ} {g : H} (hh : StrongConvexOn Set.univ η h)
    {x : H} (hx : HasGradientAt h g x) (y : H) :
    h x + ⟪g, y - x⟫_ℝ + (η / 2) * ‖y - x‖ ^ 2 ≤ h y := by
  have htend_lhs := tendsto_inv_mul_sub_of_hasGradientAt hx (y - x)
  have htend_rhs : Tendsto (fun t : ℝ ↦ (h y - h x) - (1 - t) * (η / 2) * ‖y - x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((h y - h x) - (η / 2) * ‖y - x‖ ^ 2)) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 (1 - (0 : ℝ))) :=
      (tendsto_const_nhds.sub continuous_id.continuousAt).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub ((h1.mul_const (η / 2)).mul_const (‖y - x‖ ^ 2))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (h (x + t • (y - x)) - h x) ≤ (h y - h x) - (1 - t) * (η / 2) * ‖y - x‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcvx := hh.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb, smul_eq_mul, smul_eq_mul, norm_sub_rev x y] at hcvx
    have hmul : t * (t⁻¹ * (h (x + t • (y - x)) - h x)) ≤
        t * ((h y - h x) - (1 - t) * (η / 2) * ‖y - x‖ ^ 2) := by
      rw [mul_inv_cancel_left₀ ht.1.ne']
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs hev
  linarith

/-- If $h : H \to \mathbb{R}$ is $\eta$-strongly convex ($\eta \in \mathbb{R}$) and Fréchet
differentiable everywhere with gradient map $\mathrm{gradH}$, then $\mathrm{gradH}$ is
$\eta$-strongly monotone. -/
theorem isStronglyMonotoneOperator_gradient_of_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {η : ℝ} {h : H → ℝ} {gradH : H → H}
    (hh : StrongConvexOn Set.univ η h) (hgrad : ∀ x : H, HasGradientAt h (gradH x) x) :
    IsStronglyMonotoneOperator η gradH := by
  intro x y
  have h1 := strongConvexOn_tangent_le hh (hgrad x) y
  have h2 := strongConvexOn_tangent_le hh (hgrad y) x
  rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at h1
  rw [inner_sub_left]
  linarith

/-- Mixed variational inequality (MVIP) characterization of $\mathrm{zer}(\partial \varphi + G)$:
$z^* \in \mathrm{zer}(\partial \varphi + G) \iff
\forall z \in H,\, 0 \le \langle G(z^*), z - z^* \rangle + \varphi(z) - \varphi(z^*)$. -/
theorem mem_zeroSet_subdifferential_add_iff_mvip {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {G : H → H} {zStar : H} :
    zStar ∈ zeroSet (opAdd (TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)))
      (ofFun G)) ↔ ∀ z : H, 0 ≤ ⟪G zStar, z - zStar⟫_ℝ + φ z - φ zStar := by
  rw [mem_zeroSet_iff, mem_opAdd_iff]
  simp only [mem_ofFun_iff]
  have hneg_iff : (∃ u ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) zStar,
      ∃ v : H, v = G zStar ∧ u + v = 0) ↔
      -G zStar ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) zStar := by
    refine ⟨?_, fun h ↦ ⟨-G zStar, h, G zStar, rfl, neg_add_cancel _⟩⟩
    rintro ⟨u, hu, v, rfl, huv⟩
    rwa [eq_neg_of_add_eq_zero_left huv] at hu
  rw [hneg_iff, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun z ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (z - zStar) (G zStar)]
  constructor <;> intro h <;> linarith

/-- Composite convex minimization optimality condition: for convex $h, \varphi : H \to \mathbb{R}$
where $h$ has gradient $\mathrm{gradH}$ everywhere,
$z^* \in \mathrm{zer}(\partial \varphi + \mathrm{gradH}) \iff z^* \in \arg\min_{z \in H} (h(z) +
\varphi(z))$. -/
theorem mem_zeroSet_subdifferential_add_gradient_iff_isMinOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h φ : H → ℝ} {gradH : H → H}
    (hh : ConvexOn ℝ Set.univ h) (hgrad : ∀ x : H, HasGradientAt h (gradH x) x)
    (hφ : ConvexOn ℝ Set.univ φ) {zStar : H} :
    zStar ∈ zeroSet (opAdd (TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)))
      (ofFun gradH)) ↔ IsMinOn (fun z ↦ h z + φ z) Set.univ zStar := by
  rw [mem_zeroSet_subdifferential_add_iff_mvip, isMinOn_univ_iff]
  refine ⟨fun hmvip z ↦ ?_, fun hmin z ↦ ?_⟩
  · have htan := strongConvexOn_tangent_le (strongConvexOn_zero.mpr hh) (hgrad zStar) z
    linarith [hmvip z]
  · have htend := (tendsto_inv_mul_sub_of_hasGradientAt (hgrad zStar) (z - zStar)).neg
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        -(t⁻¹ * (h (zStar + t • (z - zStar)) - h zStar)) ≤ φ z - φ zStar := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmin_w := hmin ((1 - t) • zStar + t • z)
      have hcomb : (1 - t) • zStar + t • z = zStar + t • (z - zStar) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hcvx := hφ.2 (Set.mem_univ zStar) (Set.mem_univ z) (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      rw [smul_eq_mul, smul_eq_mul] at hcvx
      rw [hcomb] at hmin_w hcvx
      have hmul : -(h (zStar + t • (z - zStar)) - h zStar) ≤ t * (φ z - φ zStar) := by
        linarith
      have hmul' : t * -(t⁻¹ * (h (zStar + t • (z - zStar)) - h zStar)) ≤
          t * (φ z - φ zStar) := by
        rw [mul_neg, mul_inv_cancel_left₀ ht.1.ne']
        exact hmul
      exact le_of_mul_le_mul_left hmul' ht.1
    have hlim : -⟪gradH zStar, z - zStar⟫_ℝ ≤ φ z - φ zStar :=
      le_of_tendsto htend hev
    linarith

/-- Epigraph-convexity variant of `mem_zeroSet_subdifferential_add_gradient_iff_isMinOn`:
for convex $h : H \to \mathbb{R}$ with gradient $\mathrm{gradH}$ everywhere and $\varphi : H \to
\mathbb{R}$ with convex real epigraph $\{(z, r) \mid \varphi(z) \le r\}$,
$z^* \in \mathrm{zer}(\partial \varphi + \mathrm{gradH}) \iff z^* \in \arg\min_{z \in H} (h(z) +
\varphi(z))$. -/
theorem mem_zeroSet_subdifferential_add_gradient_iff_isMinOn_epigraph {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h φ : H → ℝ} {gradH : H → H}
    (hh : ConvexOn ℝ Set.univ h) (hgrad : ∀ x : H, HasGradientAt h (gradH x) x)
    (hφ : Convex ℝ {q : H × ℝ | (φ q.1 : EReal) ≤ q.2}) {zStar : H} :
    zStar ∈ zeroSet (opAdd (TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)))
      (ofFun gradH)) ↔ IsMinOn (fun z ↦ h z + φ z) Set.univ zStar := by
  have hφ_cvx : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmem := hφ (x := (x, φ x)) (y := (y, φ y))
      (by simp) (by simp) ha hb hab
    simpa [smul_eq_mul] using hmem
  exact mem_zeroSet_subdifferential_add_gradient_iff_isMinOn hh hgrad hφ_cvx

/-- Variational inequality characterization of $\mathrm{zer}(N_\Omega + G)$:
$z^* \in \mathrm{zer}(N_\Omega + G) \iff \mathrm{VI}(\Omega, G)$ holds at $z^*$. -/
theorem mem_zeroSet_convexNormalCone_add_iff_isVariationalInequalitySol {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} {G : H → H} {zStar : H} :
    zStar ∈ zeroSet (opAdd (VariationalAnalysis.convexNormalCone Ω) (ofFun G)) ↔
      GameTheory.IsVariationalInequalitySol Ω G zStar := by
  rw [mem_zeroSet_iff, mem_opAdd_iff, GameTheory.isVariationalInequalitySol_iff]
  simp only [mem_ofFun_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨?_, fun ⟨hz, hvi⟩ ↦ ⟨-G zStar, ⟨hz, fun y hy ↦ ?_⟩, G zStar, rfl, neg_add_cancel _⟩⟩
  · rintro ⟨u, ⟨hz, hu⟩, v, rfl, huv⟩
    refine ⟨hz, fun y hy ↦ ?_⟩
    have hle := hu y hy
    rwa [eq_neg_of_add_eq_zero_left huv, inner_neg_left, neg_nonpos] at hle
  · rw [inner_neg_left, neg_nonpos]
    exact hvi y hy

/-- Projected gradient identity: for a nonempty closed convex set $\Omega \subseteq H$ and
$\gamma > 0$, `fbMap (convexNormalCone Ω) G γ z` coincides with `hilbertProjection Ω` at
$z - \gamma G(z)$. -/
theorem fbMap_convexNormalCone_eq_hilbertProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (G : H → H) {γ : ℝ} (hγ : 0 < γ) (z : H) :
    fbMap (VariationalAnalysis.convexNormalCone Ω) G γ z =
      GameTheory.hilbertProjection Ω hΩ_ne hΩ_closed.isComplete hΩ_conv (z - γ • G z) := by
  rw [fbMap_apply, resolvent_convexNormalCone_eq_nearestPointProj hΩ_ne hΩ_closed hΩ_conv hγ]
  exact (GameTheory.eq_hilbertProjection_iff hΩ_ne hΩ_closed.isComplete hΩ_conv).mpr
    (VariationalAnalysis.mem_convexNormalCone_iff.mp
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        hΩ_ne hΩ_closed hΩ_conv (z - γ • G z)))

/-- For convex lower-semicontinuous $\varphi : H \to \mathbb{R}$, its subdifferential
`TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal))` is maximally $0$-strongly monotone.
-/
theorem isMaximalStronglyMonotone_subdifferential_coe {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) :
    IsMaximalStronglyMonotone 0
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal))) := by
  refine (isMaximalMonotone_subdifferential ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
    ?_ (continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc
      EReal.coe_strictMono.monotone)).isMaximalStronglyMonotone_zero
  intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  have hcvx := hφ.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hcvx
  exact hcvx.trans (add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
    (mul_le_mul_of_nonneg_left hx₂ hb))

/-- For nonempty closed convex $\Omega \subseteq H$, `VariationalAnalysis.convexNormalCone Ω` is
maximally $0$-strongly monotone. -/
theorem isMaximalStronglyMonotone_convexNormalCone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) :
    IsMaximalStronglyMonotone 0 (VariationalAnalysis.convexNormalCone Ω) :=
  (isMaximalMonotone_convexNormalCone hΩ_ne hΩ_closed hΩ_conv).isMaximalStronglyMonotone_zero

/-- For locally Lipschitz $\eta$-strongly convex (including $\eta < 0$ weakly convex)
$\varphi : H \to \mathbb{R}$, its Clarke generalized gradient
`VariationalAnalysis.clarkeGradSubdiff φ` is maximally $\eta$-strongly monotone. -/
theorem isMaximalStronglyMonotone_clarkeGradSubdiff_of_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {η : ℝ} {φ : H → ℝ} (hφ : StrongConvexOn Set.univ η φ)
    (hlip : ∀ x : H, VariationalAnalysis.IsLocallyLipschitzAt φ x) :
    IsMaximalStronglyMonotone η (VariationalAnalysis.clarkeGradSubdiff φ) := by
  let q : H → ℝ := fun z ↦ (η / 2) * ‖z‖ ^ 2
  let ψ : H → ℝ := fun z ↦ φ z - q z
  have hψ_cvx : ConvexOn ℝ Set.univ ψ := strongConvexOn_iff_convex.mp hφ
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun z ↦
    (hlip z).continuousAt.sub (continuous_const.mul (continuous_norm.pow 2)).continuousAt
  have hψ_max : IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (ψ z : EReal))) :=
    isMaximalStronglyMonotone_zero_iff.mp
      (isMaximalStronglyMonotone_subdifferential_coe hψ_cvx hψ_cont.lowerSemicontinuous)
  have hsub_eq : opAdd (VariationalAnalysis.clarkeGradSubdiff φ) (ofFun fun x ↦ -(η • x)) =
      TauCeti.subdifferential (innerₗ H) (fun z ↦ (ψ z : EReal)) := by
    funext x
    ext g
    have hadd : ψ + q = φ := by ext w; change φ w - q w + q w = φ w; ring
    have hq_strict : HasStrictFDerivAt q (innerSL ℝ (η • x)) x := by
      convert (hasStrictFDerivAt_norm_sq x).const_mul (η / 2) using 1
      ext v
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      ring
    have hclarke := VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt
      (f := ψ) hq_strict
    rw [hadd] at hclarke
    have hcvx_sub := VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
      hψ_cvx (hψ_cont.continuousAt (x := x))
    rw [mem_opAdd_iff]
    simp only [mem_ofFun_iff, hclarke, Set.mem_add, Set.mem_singleton_iff, hcvx_sub,
      Set.mem_ofPred_eq]
    rw [TauCeti.mem_subdifferential_coe_iff]
    simp only [innerₗ_apply_apply]
    constructor
    · rintro ⟨u, ⟨w, hw, _, rfl, rfl⟩, _, rfl, rfl⟩ y
      rw [show w + η • x + -(η • x) = w by abel, real_inner_comm]
      exact hw y
    · intro hg
      refine ⟨g + η • x, ⟨g, fun y ↦ ?_, η • x, rfl, rfl⟩, -(η • x), rfl, by abel⟩
      rw [real_inner_comm]
      exact hg y
  rw [isMaximalStronglyMonotone_iff_isMaximalMonotone_sub_smul_id, hsub_eq]
  exact hψ_max

end Bridges

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On any real inner product space, `ofFun (-id)` is maximally $(-1)$-strongly monotone. -/
theorem isMaximalStronglyMonotone_ofFun_neg_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsMaximalStronglyMonotone (-1) (ofFun (fun x : H ↦ -x)) := by
  refine isMaximalStronglyMonotone_ofFun_of_continuous ?_ continuous_neg
  intro x y
  rw [show (-x : H) - (-y) = -(x - y) by abel, inner_neg_left, real_inner_self_eq_norm_sq,
    neg_one_mul]

/-- Nontrivial separation witness: on any nontrivial real inner product space, `ofFun (-id)` has
nonempty graph and is maximally $(-1)$-strongly monotone, yet fails to be monotone. -/
theorem exists_nontrivial_isMaximalStronglyMonotone_neg_not_isSetMonotone (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (η : ℝ) (F : H → Set H),
      η < 0 ∧ (graph F).Nonempty ∧ IsMaximalStronglyMonotone η F ∧ ¬ IsSetMonotone F :=
  ⟨-1, ofFun (fun x : H ↦ -x), by norm_num, ⟨(0, 0), by simp⟩,
    isMaximalStronglyMonotone_ofFun_neg_one, not_isSetMonotone_ofFun_neg⟩

/-- Nontrivial forward–backward witness with maximally $(-1)$-strongly monotone (non-monotone)
$F(x) = \{-x\}$ and $3$-strongly monotone $3$-Lipschitz $G(x) = 3 x$ at $\gamma = 1/4$:
`(ηF, ηG, L, γ) = (-1, 3, 3, 1/4)` satisfies `IsFBContractionRegime` with contraction factor
`1 / 3` and unique zero `0 ∈ zer(F + G)`. -/
theorem exists_nontrivial_fb_weak_strong_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (F : H → Set H) (G : H → H) (v : H),
      v ≠ 0 ∧ v ∈ effectiveDomain F ∧
      IsMaximalStronglyMonotone (-1) F ∧ ¬ IsSetMonotone F ∧
      IsStronglyMonotoneOperator 3 G ∧ (∀ x y : H, ‖G x - G y‖ ≤ 3 * ‖x - y‖) ∧
      IsFBContractionRegime (-1) 3 3 (1 / 4) ∧
      fbContractionFactor (-1) 3 3 (1 / 4) = 1 / 3 ∧
      (∀ z : H, fbMap F G (1 / 4) z = (1 / 3 : ℝ) • z) ∧
      (∀ zStar : H, zStar ∈ zeroSet (opAdd F (ofFun G)) ↔ zStar = 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let F : H → Set H := ofFun (fun x : H ↦ -x)
  let G : H → H := fun x : H ↦ (3 : ℝ) • x
  have hF : IsMaximalStronglyMonotone (-1) F := isMaximalStronglyMonotone_ofFun_neg_one
  have hG_strong : IsStronglyMonotoneOperator 3 G := by
    intro x y
    dsimp only [G]
    rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ 3 * ‖x - y‖ := by
    intro x y
    dsimp only [G]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hreg : IsFBContractionRegime (-1) 3 3 (1 / 4) := by
    refine isFBContractionRegime_of_add_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) fun _ ↦ by norm_num
  have hfac : fbContractionFactor (-1) 3 3 (1 / 4) = 1 / 3 := by
    rw [fbContractionFactor_def]
    have hnum : Real.sqrt (1 - 2 * (1 / 4 : ℝ) * 3 + (1 / 4 : ℝ) ^ 2 * 3 ^ 2) = 1 / 4 := by
      rw [show (1 : ℝ) - 2 * (1 / 4) * 3 + (1 / 4) ^ 2 * 3 ^ 2 = (1 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hnum]
    norm_num
  have hfb : ∀ z : H, fbMap F G (1 / 4) z = (1 / 3 : ℝ) • z := by
    intro z
    rw [fbMap_apply, (hF.hasSingleValuedResolvent hreg.1 hreg.2.2.1).eq_iff]
    refine ⟨-((1 / 3 : ℝ) • z), rfl, ?_⟩
    dsimp only [G]
    have hlhs : (1 / 3 : ℝ) • z + (1 / 4 : ℝ) • -((1 / 3 : ℝ) • z) = (1 / 4 : ℝ) • z := by
      rw [smul_neg, smul_smul, ← neg_smul, ← add_smul]
      congr 1
      norm_num
    have hrhs : z - (1 / 4 : ℝ) • ((3 : ℝ) • z) = (1 / 4 : ℝ) • z := by
      calc z - (1 / 4 : ℝ) • ((3 : ℝ) • z)
          = (1 : ℝ) • z - (1 / 4 * 3 : ℝ) • z := by rw [one_smul, smul_smul]
        _ = ((1 : ℝ) - 1 / 4 * 3) • z := (sub_smul (1 : ℝ) (1 / 4 * 3 : ℝ) z).symm
        _ = (1 / 4 : ℝ) • z := by norm_num
    exact hlhs.trans hrhs.symm
  refine ⟨F, G, v, hv, ⟨-v, rfl⟩, hF, not_isSetMonotone_ofFun_neg, hG_strong, hG_lip,
    hreg, hfac, hfb, fun zStar ↦ ?_⟩
  rw [mem_zeroSet_opAdd_iff_isFixedPt_fbMap hF hreg.1 hreg.2.2.1 G zStar, hfb zStar]
  constructor
  · intro hz
    have hsub : (2 / 3 : ℝ) • zStar = 0 := by
      calc (2 / 3 : ℝ) • zStar = (1 - (1 / 3 : ℝ)) • zStar := by norm_num
        _ = zStar - (1 / 3 : ℝ) • zStar := by rw [sub_smul, one_smul]
        _ = zStar - zStar := by rw [hz]
        _ = 0 := sub_self zStar
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  · rintro rfl
    simp

/-- Nontrivial parameter witness for `isFBContractionRegime_of_add_neg` ($\eta_F + \eta_G < 0$):
for $(\eta_F, \eta_G, L, \gamma) = (5, -10, 2, 1)$, we have $\eta_F + \eta_G = -5 < 0$,
$0 < L < \eta_F$, `IsFBContractionRegime 5 (-10) 2 1`, and
`fbContractionConst 5 (-10) 2 1 = 5 / 6 < 1`. -/
theorem exists_nontrivial_fbContractionRegime_add_neg_witness :
    ∃ ηF ηG L γ : ℝ,
      ηF + ηG < 0 ∧ 0 < L ∧ L < ηF ∧ IsFBContractionRegime ηF ηG L γ ∧
        fbContractionConst ηF ηG L γ = 5 / 6 ∧ fbContractionConst ηF ηG L γ < 1 := by
  have hreg : IsFBContractionRegime 5 (-10) 2 1 :=
    isFBContractionRegime_of_add_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hconst : fbContractionConst 5 (-10) 2 1 = 5 / 6 := by
    rw [fbContractionConst_def, fbContractionFactor_def]
    have hsqrt : Real.sqrt (1 - 2 * (1 : ℝ) * (-10) + (1 : ℝ) ^ 2 * 2 ^ 2) = 5 := by
      rw [show (1 : ℝ) - 2 * 1 * (-10) + 1 ^ 2 * 2 ^ 2 = (5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  exact ⟨5, -10, 2, 1, by norm_num, by norm_num, by norm_num, hreg, hconst, by linarith⟩

end Witnesses

end MonotoneOperator
