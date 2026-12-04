/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.Optimization.MonotoneOperator.Halpern
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

/-!
# Dual Operators, Generalized Resolvents, and Over-Relaxed Resolvents

Set-valued operator duality, generalized resolvents, selection operators, and $\alpha$-over-relaxed
resolvents on real vector, normed, and Hilbert spaces, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Dual operators and generalized resolvents**: `PaperLib.MonotoneOperator.dualOp`,
   `PaperLib.MonotoneOperator.genSetResolvent`, and the primal--dual zero-set equivalence
   `PaperLib.MonotoneOperator.mem_zeroSet_dualOp_add_iff`.
2. **Selection operators**: `PaperLib.MonotoneOperator.IsSelectionOp` for set-valued operators.
3. **Over-relaxed resolvents**: `PaperLib.MonotoneOperator.overRelaxedResolvent`, boundary
   evaluations at $\alpha = -1, 0, 1$, fixed-point invariance, parameter and spatial continuity,
   and $(1 + 2\alpha)$-Lipschitz continuity when $J$ is nonexpansive and $0 \le \alpha$.
4. **Sharpness counterexamples**: `PaperLib.MonotoneOperator.setResolvent_dualOp_zero_ne_sub` and
   `PaperLib.MonotoneOperator.not_lipschitzWith_one_overRelaxedResolvent_const`.

## Main definitions

- `PaperLib.MonotoneOperator.dualOp`: Attouch--Théra dual operator
  $\lambda \mapsto \{ -M q - d \mid q \in H^{-1}(-M^* \lambda) \}$.
- `PaperLib.MonotoneOperator.genSetResolvent`: generalized set-valued resolvent
  $J_H^U := (U^* U + H)^{-1}$.
- `PaperLib.MonotoneOperator.IsSelectionOp`: single-valued selection predicate for a set-valued
  operator.
- `PaperLib.MonotoneOperator.overRelaxedResolvent`: $\alpha$-over-relaxed resolvent
  $R_J^\alpha(x) := (1 + \alpha) J(x) - \alpha x$.

## Main results

- `PaperLib.MonotoneOperator.mem_dualOp_iff`,
  `PaperLib.MonotoneOperator.mem_dualOp_iff_exists_mem`,
  `PaperLib.MonotoneOperator.mem_zeroSet_dualOp_iff`,
  `PaperLib.MonotoneOperator.mem_zeroSet_dualOp_add_iff`: membership and primal--dual zero-set
  characterizations for `dualOp`.
- `PaperLib.MonotoneOperator.mem_genSetResolvent_iff`,
  `PaperLib.MonotoneOperator.genSetResolvent_zero`: membership and zero-preconditioner reduction
  for `genSetResolvent`.
- `PaperLib.MonotoneOperator.overRelaxedResolvent_zero`,
  `PaperLib.MonotoneOperator.overRelaxedResolvent_one`,
  `PaperLib.MonotoneOperator.overRelaxedResolvent_neg_one`,
  `PaperLib.MonotoneOperator.overRelaxedResolvent_id`,
  `PaperLib.MonotoneOperator.sub_overRelaxedResolvent`,
  `PaperLib.MonotoneOperator.isFixedPt_overRelaxedResolvent_iff`,
  `PaperLib.MonotoneOperator.continuous_overRelaxedResolvent_param`,
  `PaperLib.MonotoneOperator.continuous_overRelaxedResolvent`,
  `PaperLib.MonotoneOperator.lipschitzWith_overRelaxedResolvent`: algebraic, fixed-point,
  continuity, and Lipschitz properties of `overRelaxedResolvent`.
- `PaperLib.MonotoneOperator.setResolvent_dualOp_zero_ne_sub`,
  `PaperLib.MonotoneOperator.not_lipschitzWith_one_overRelaxedResolvent_const`: non-realizability
  and Lipschitz-growth sharpness results.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  `doi:10.1007/978-3-319-48311-5`.
- J. Eckstein and D. P. Bertsekas, "On the Douglas--Rachford splitting method and the proximal
  point algorithm for maximal monotone operators", *Math. Program.* **55** (1992), 293--318,
  `doi:10.1007/bf01581204`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer, Berlin, 1998, `doi:10.1007/978-3-642-02431-3`.
-/

public section

open Set
open scoped NNReal

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

/-! ### Dual Operators and Generalized Resolvents -/

section DualOperators

variable {E E₁ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- The dual set-valued operator
$D_H(\lambda) := \{-M q - d \mid q \in H^{-1}(-M^* \lambda)\}$ associated with
$H : E_1 \to \mathcal{P}(E_1)$, a continuous linear operator $M : E_1 \to_L E$, and $d \in E$. -/
@[expose]
noncomputable def dualOp (H : E₁ → Set E₁) (M : E₁ →L[ℝ] E) (d : E) (lam : E) : Set E :=
  {y | ∃ q ∈ opInv H (-M.adjoint lam), y = -M q - d}

/-- Definitional unfolding of `PaperLib.MonotoneOperator.dualOp`. -/
theorem dualOp_def (H : E₁ → Set E₁) (M : E₁ →L[ℝ] E) (d : E) (lam : E) :
    dualOp H M d lam = {y | ∃ q ∈ opInv H (-M.adjoint lam), y = -M q - d} := rfl

/-- Membership characterization for `PaperLib.MonotoneOperator.dualOp`. -/
theorem mem_dualOp_iff {H : E₁ → Set E₁} {M : E₁ →L[ℝ] E} {d lam y : E} :
    y ∈ dualOp H M d lam ↔ ∃ q ∈ opInv H (-M.adjoint lam), y = -M q - d := Iff.rfl

/-- Direct membership characterization for `PaperLib.MonotoneOperator.dualOp` without `opInv`. -/
theorem mem_dualOp_iff_exists_mem {H : E₁ → Set E₁} {M : E₁ →L[ℝ] E} {d lam y : E} :
    y ∈ dualOp H M d lam ↔ ∃ q, -M.adjoint lam ∈ H q ∧ y = -M q - d := Iff.rfl

/-- Introduction rule for membership in `PaperLib.MonotoneOperator.dualOp`. -/
theorem neg_sub_mem_dualOp {H : E₁ → Set E₁} {M : E₁ →L[ℝ] E} {d lam : E} {q : E₁}
    (hq : -M.adjoint lam ∈ H q) : -M q - d ∈ dualOp H M d lam :=
  ⟨q, hq, rfl⟩

/-- When $d = 0$, `dualOp H M 0 lam` is the image of $H^{-1}(-M^* \lambda)$ under $-M$. -/
theorem dualOp_zero_shift (H : E₁ → Set E₁) (M : E₁ →L[ℝ] E) (lam : E) :
    dualOp H M 0 lam = (fun q ↦ -M q) '' opInv H (-M.adjoint lam) := by
  ext y
  simp [mem_dualOp_iff, eq_comm]

/-- Zero-set characterization for a single dual operator `dualOp H M d`. -/
theorem mem_zeroSet_dualOp_iff {H : E₁ → Set E₁} {M : E₁ →L[ℝ] E} {d lam : E} :
    lam ∈ zeroSet (dualOp H M d) ↔ ∃ q, -M.adjoint lam ∈ H q ∧ M q + d = 0 := by
  simp only [mem_zeroSet_iff, mem_dualOp_iff_exists_mem]
  constructor
  · rintro ⟨q, hq, hsum⟩
    refine ⟨q, hq, neg_eq_zero.mp ?_⟩
    calc -(M q + d) = -M q - d := by abel
      _ = 0 := hsum.symm
  · rintro ⟨q, hq, hsum⟩
    refine ⟨q, hq, ?_⟩
    calc (0 : E) = -(M q + d) := by rw [hsum, neg_zero]
      _ = -M q - d := by abel

/-- The generalized set-valued resolvent $J_H^U := (U^* U + H)^{-1}$ of
$H : E_1 \to \mathcal{P}(E_1)$ with respect to a continuous linear operator $U : E_1 \to_L E$. -/
@[expose]
noncomputable def genSetResolvent (H : E₁ → Set E₁) (U : E₁ →L[ℝ] E) : E₁ → Set E₁ :=
  opInv (opAdd (ofFun fun q ↦ U.adjoint (U q)) H)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.genSetResolvent`. -/
theorem genSetResolvent_def (H : E₁ → Set E₁) (U : E₁ →L[ℝ] E) :
    genSetResolvent H U = opInv (opAdd (ofFun fun q ↦ U.adjoint (U q)) H) := rfl

/-- Membership characterization for `PaperLib.MonotoneOperator.genSetResolvent`:
$q \in J_H^U(v) \iff v - U^* U q \in H(q)$. -/
@[simp, grind =]
theorem mem_genSetResolvent_iff {H : E₁ → Set E₁} {U : E₁ →L[ℝ] E} {v q : E₁} :
    q ∈ genSetResolvent H U v ↔ v - U.adjoint (U q) ∈ H q := by
  simp only [genSetResolvent_def, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff]
  refine ⟨fun ⟨_, rfl, b, hb, heq⟩ ↦ ?_,
    fun h ↦ ⟨U.adjoint (U q), rfl, v - U.adjoint (U q), h, add_sub_cancel _ _⟩⟩
  rw [← heq, add_sub_cancel_left]
  exact hb

/-- For the zero operator $U = 0$, `genSetResolvent H 0` reduces to $H^{-1}$. -/
@[simp]
theorem genSetResolvent_zero (H : E₁ → Set E₁) :
    genSetResolvent H (0 : E₁ →L[ℝ] E) = opInv H := by
  ext v q
  simp [mem_opInv_iff]

/-- Primal--dual inclusion equivalence for the sum of two dual operators:
$\lambda \in \mathrm{zer}(D_F + D_G)$ if and only if there exist $x \in F^{-1}(-A^* \lambda)$
and $z \in G^{-1}(-B^* \lambda)$ satisfying $-A^* \lambda \in F(x)$, $-B^* \lambda \in G(z)$,
and $A x + B z + d_F + d_G = 0$. -/
theorem mem_zeroSet_dualOp_add_iff {Hx Hz H : Type*}
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : Hx → Set Hx} {G : Hz → Set Hz} {A : Hx →L[ℝ] H} {B : Hz →L[ℝ] H}
    {dF dG lam : H} :
    lam ∈ zeroSet (opAdd (dualOp F A dF) (dualOp G B dG)) ↔
      ∃ x ∈ opInv F (-A.adjoint lam), ∃ z ∈ opInv G (-B.adjoint lam),
        -A.adjoint lam ∈ F x ∧ -B.adjoint lam ∈ G z ∧ A x + B z + dF + dG = 0 := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_dualOp_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, huv⟩
    refine ⟨x, hx, z, hz, mem_opInv_iff.mp hx, mem_opInv_iff.mp hz, neg_eq_zero.mp ?_⟩
    calc -(A x + B z + dF + dG) = (-A x - dF) + (-B z - dG) := by abel
      _ = 0 := huv
  · rintro ⟨x, hx, z, hz, _, _, hsum⟩
    refine ⟨-A x - dF, ⟨x, hx, rfl⟩, -B z - dG, ⟨z, hz, rfl⟩, ?_⟩
    calc (-A x - dF) + (-B z - dG) = -(A x + B z + dF + dG) := by abel
      _ = 0 := by rw [hsum, neg_zero]

end DualOperators

/-! ### Selection Operators -/

section SelectionOperators

/-- A single-valued map $S : H \to H$ is a *selection operator* for $J : H \to \mathcal{P}(H)$ if
$S(x) \in J(x)$ whenever $J(x)$ is nonempty. -/
@[expose]
def IsSelectionOp {H : Type*} (J : H → Set H) (S : H → H) : Prop :=
  ∀ x, (J x).Nonempty → S x ∈ J x

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsSelectionOp`. -/
theorem isSelectionOp_def {H : Type*} (J : H → Set H) (S : H → H) :
    IsSelectionOp J S = (∀ x, (J x).Nonempty → S x ∈ J x) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsSelectionOp`. -/
theorem isSelectionOp_iff {H : Type*} {J : H → Set H} {S : H → H} :
    IsSelectionOp J S ↔ ∀ x, (J x).Nonempty → S x ∈ J x := Iff.rfl

/-- Applying a selection operator `S` to a point `x` where `J x` is nonempty yields an element
of `J x`. -/
theorem IsSelectionOp.apply_mem {H : Type*} {J : H → Set H} {S : H → H}
    (hS : IsSelectionOp J S) {x : H} (hx : (J x).Nonempty) : S x ∈ J x :=
  hS x hx

/-- Every single-valued map `f : H → H` is a selection operator for `ofFun f`. -/
theorem isSelectionOp_ofFun {H : Type*} (f : H → H) : IsSelectionOp (ofFun f) f :=
  fun _ _ ↦ rfl

end SelectionOperators

/-! ### Over-Relaxed Resolvents and Homotopy Representation -/

section OverRelaxedResolvent

section VectorSpace

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The $\alpha$-over-relaxed resolvent $R_J^\alpha(x) := (1 + \alpha) J(x) - \alpha x$
associated with $J : H \to H$ and $\alpha \in \mathbb{R}$. -/
@[expose]
def overRelaxedResolvent (J : H → H) (α : ℝ) (x : H) : H :=
  (1 + α) • J x - α • x

/-- Definitional unfolding of `PaperLib.MonotoneOperator.overRelaxedResolvent`. -/
theorem overRelaxedResolvent_def (J : H → H) (α : ℝ) :
    overRelaxedResolvent J α = fun x ↦ (1 + α) • J x - α • x := rfl

/-- Pointwise evaluation formula for `PaperLib.MonotoneOperator.overRelaxedResolvent`. -/
theorem overRelaxedResolvent_apply (J : H → H) (α : ℝ) (x : H) :
    overRelaxedResolvent J α x = (1 + α) • J x - α • x := rfl

/-- At $\alpha = 0$, the over-relaxed resolvent $R_J^0$ coincides with $J$. -/
@[simp]
theorem overRelaxedResolvent_zero (J : H → H) (x : H) :
    overRelaxedResolvent J 0 x = J x := by
  simp [overRelaxedResolvent_apply]

/-- At $\alpha = 1$, the over-relaxed resolvent $R_J^1$ coincides with `reflectedOp J`. -/
theorem overRelaxedResolvent_one (J : H → H) (x : H) :
    overRelaxedResolvent J 1 x = reflectedOp J x := by
  rw [overRelaxedResolvent_apply, reflectedOp_apply, one_add_one_eq_two, one_smul]

/-- At $\alpha = -1$, the over-relaxed resolvent $R_J^{-1}$ coincides with the identity map. -/
@[simp]
theorem overRelaxedResolvent_neg_one (J : H → H) (x : H) :
    overRelaxedResolvent J (-1) x = x := by
  simp [overRelaxedResolvent_apply]

/-- The $\alpha$-over-relaxed resolvent of the identity map is the identity map. -/
@[simp]
theorem overRelaxedResolvent_id (α : ℝ) (x : H) :
    overRelaxedResolvent id α x = x := by
  rw [overRelaxedResolvent_apply, id_eq, add_smul, one_smul, add_sub_cancel_right]

/-- Residual identity $x - R_J^\alpha(x) = (1 + \alpha)(x - J(x))$. -/
theorem sub_overRelaxedResolvent (J : H → H) (α : ℝ) (x : H) :
    x - overRelaxedResolvent J α x = (1 + α) • (x - J x) := by
  simp only [overRelaxedResolvent_apply, smul_sub, add_smul, one_smul]
  abel

/-- Displacement identity $R_J^\alpha(x) - x = (1 + \alpha)(J(x) - x)$. -/
theorem overRelaxedResolvent_sub_eq (J : H → H) (α : ℝ) (x : H) :
    overRelaxedResolvent J α x - x = (1 + α) • (J x - x) := by
  simp only [overRelaxedResolvent_apply, smul_sub, add_smul, one_smul]
  abel

/-- Any fixed point of $J$ is a fixed point of $R_J^\alpha$. -/
theorem overRelaxedResolvent_of_isFixedPt {J : H → H} {x : H} (hx : Function.IsFixedPt J x)
    (α : ℝ) : overRelaxedResolvent J α x = x := by
  rw [overRelaxedResolvent_apply, hx.eq, add_smul, one_smul, add_sub_cancel_right]

/-- When $1 + \alpha \ne 0$, the fixed points of $R_J^\alpha$ coincide with those of $J$. -/
theorem isFixedPt_overRelaxedResolvent_iff {J : H → H} {α : ℝ} (hα : 1 + α ≠ 0) {x : H} :
    Function.IsFixedPt (overRelaxedResolvent J α) x ↔ Function.IsFixedPt J x := by
  constructor
  · intro hx
    have hres : (1 + α) • (x - J x) = 0 := by
      rw [← sub_overRelaxedResolvent, hx.eq, sub_self]
    have hsub : x - J x = 0 := (smul_eq_zero.mp hres).resolve_left hα
    exact (sub_eq_zero.mp hsub).symm
  · exact fun hx ↦ overRelaxedResolvent_of_isFixedPt hx α

end VectorSpace

/-- For fixed $y \in H$, the map $\alpha \mapsto R_J^\alpha(y)$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_overRelaxedResolvent_param {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    (J : H → H) (y : H) :
    Continuous fun α ↦ overRelaxedResolvent J α y := by
  simp only [overRelaxedResolvent_apply]
  exact ((continuous_const.add continuous_id).smul continuous_const).sub
    (continuous_id.smul continuous_const)

/-- If $J : H \to H$ is continuous, then $R_J^\alpha$ is continuous. -/
@[fun_prop]
theorem continuous_overRelaxedResolvent {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    {J : H → H} (hJ : Continuous J) (α : ℝ) :
    Continuous (overRelaxedResolvent J α) := by
  simp only [overRelaxedResolvent_def]
  exact (continuous_const.smul hJ).sub (continuous_const.smul continuous_id)

/-- If $J : H \to H$ is $1$-Lipschitz and $0 \le \alpha$, then $R_J^\alpha$ is
$(1 + 2\alpha)$-Lipschitz. -/
theorem lipschitzWith_overRelaxedResolvent {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {J : H → H} (hJ : LipschitzWith 1 J) {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith ⟨1 + 2 * α, by positivity⟩ (overRelaxedResolvent J α) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, overRelaxedResolvent_apply, overRelaxedResolvent_apply]
  have hsub : ((1 + α) • J x - α • x) - ((1 + α) • J y - α • y) =
      (1 + α) • (J x - J y) - α • (x - y) := by
    rw [smul_sub, smul_sub]
    abel
  have hJ_le : ‖J x - J y‖ ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using hJ.dist_le_mul x y
  calc ‖((1 + α) • J x - α • x) - ((1 + α) • J y - α • y)‖
      = ‖(1 + α) • (J x - J y) - α • (x - y)‖ := by rw [hsub]
    _ ≤ ‖(1 + α) • (J x - J y)‖ + ‖α • (x - y)‖ := norm_sub_le _ _
    _ = (1 + α) * ‖J x - J y‖ + α * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hα]
    _ ≤ (1 + α) * ‖x - y‖ + α * ‖x - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hJ_le (by positivity)) le_rfl
    _ = ↑(⟨1 + 2 * α, by positivity⟩ : ℝ≥0) * ‖x - y‖ := by
        dsimp
        ring

end OverRelaxedResolvent

/-! ### Sharpness Counterexamples and Private Sanity Checks -/

section Examples

/-- For $M = 0$, $d = v$, and $v \ne 0$, the shifted operator $y \mapsto \{y - v\}$ cannot be
realized as $\mathrm{setResolvent}(D_A, 1)$ for any $A : H \to \mathcal{P}(H)$, where
$D_A = \mathrm{dualOp}\ A\ 0\ v$. -/
theorem setResolvent_dualOp_zero_ne_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : H} (hv : v ≠ 0) (A : H → Set H) :
    setResolvent (dualOp A (0 : H →L[ℝ] H) v) 1 ≠ fun y ↦ {y - v} := by
  intro hAJ
  have hmem : -v ∈ setResolvent (dualOp A (0 : H →L[ℝ] H) v) 1 0 := by
    rw [hAJ]
    simp
  obtain ⟨p, hp, hsum⟩ := mem_setResolvent_iff.mp hmem
  obtain ⟨q, _, rfl⟩ := mem_dualOp_iff.mp hp
  simp only [zero_apply, neg_zero, zero_sub, one_smul] at hsum
  have h2 : (2 : ℝ) • (-v) = 0 := by
    rw [two_smul]
    exact hsum
  exact neg_ne_zero.mpr hv ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- On any nontrivial real normed space $H$, the over-relaxed resolvent of any constant map fails
to be $1$-Lipschitz whenever $1 < |\alpha|$. -/
theorem not_lipschitzWith_one_overRelaxedResolvent_const {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]
    (c : H) {α : ℝ} (hα : 1 < |α|) :
    ¬ LipschitzWith 1 (overRelaxedResolvent (fun _ : H ↦ c) α) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  intro hlip
  have hd := hlip.dist_le_mul v 0
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, sub_zero,
    overRelaxedResolvent_apply, overRelaxedResolvent_apply, smul_zero, sub_zero,
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at hd
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

private theorem exists_nontrivial_dualOp_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    (∃ (A : H → Set H) (M : H →L[ℝ] H) (d u lam : H),
      d ≠ 0 ∧ lam ≠ 0 ∧ lam ∈ setResolvent (dualOp A M d) 1 u ∧
        setResolvent (dualOp A M d) 1 u = {lam}) ∧
      (∃ (M : H →L[ℝ] H) (d : H) (J : H → Set H),
        d ∉ Set.range M ∧ ∀ A : H → Set H, setResolvent (dualOp A M d) 1 ≠ J) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨⟨ofFun id, ContinuousLinearMap.id ℝ H, v, v, v, hv, hv, ?_, ?_⟩,
    ⟨0, v, fun y ↦ {y - v}, ?_, fun A ↦ setResolvent_dualOp_zero_ne_sub hv A⟩⟩
  · refine mem_setResolvent_iff.mpr ⟨0, mem_dualOp_iff.mpr ⟨-v, ?_, ?_⟩, by simp⟩
    · simp [mem_opInv_iff, ContinuousLinearMap.adjoint_id]
    · simp
  · ext x
    simp only [mem_setResolvent_iff, mem_dualOp_iff, mem_opInv_iff, mem_ofFun_iff, id_eq,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, one_smul,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hsum⟩
      have hx_eq : x - v = v - x := by
        calc x - v = -(-x) - v := by rw [neg_neg]
          _ = -q - v := by rw [hq]
          _ = v - x := eq_sub_of_add_eq' hsum
      have h2 : (2 : ℝ) • x = (2 : ℝ) • v := by
        rw [two_smul, two_smul]
        calc x + x = (x - v) + (x + v) := by abel
          _ = (v - x) + (x + v) := by rw [hx_eq]
          _ = v + v := by abel
      exact smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) h2
    · intro hxv
      rw [hxv]
      exact ⟨0, ⟨-v, rfl, by simp⟩, by simp⟩
  · rintro ⟨q, hq⟩
    simp only [zero_apply] at hq
    exact hv hq.symm

private theorem exists_nontrivial_overRelaxedResolvent_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (J : H → H) (x : H), LipschitzWith 1 J ∧
      overRelaxedResolvent J 1 x = reflectedOp J x ∧
      overRelaxedResolvent J 1 x ≠ overRelaxedResolvent J 0 x ∧
      ¬ LipschitzWith 1 (overRelaxedResolvent J 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let J : H → H := fun _ ↦ 0
  refine ⟨J, v, LipschitzWith.const' 0, overRelaxedResolvent_one J v, ?_,
    not_lipschitzWith_one_overRelaxedResolvent_const 0 (by norm_num)⟩
  simp only [overRelaxedResolvent_apply, J, smul_zero, zero_sub, zero_smul, neg_zero, one_smul]
  exact neg_ne_zero.mpr hv

end Examples

end PaperLib.MonotoneOperator
