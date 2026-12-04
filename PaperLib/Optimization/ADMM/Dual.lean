/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.ADMM.Defs
public import PaperLib.Optimization.FirstOrder.OperatorInterpolation

/-!
# ADMM Dual and Augmented Dual Objectives, Moreau–Yosida Envelope, and Smoothness

Dual and augmented-dual variational analysis and Moreau–Yosida conjugate smoothness for the
two-block Alternating Direction Method of Multipliers solving `min_{x ∈ X, z ∈ Z} (θ₁ x + θ₂ z)`
subject to `A x + B z = c` on real Hilbert spaces `X`, `Z`, and `Y`:

1. **Standard and augmented dual objectives (`dualObj`, `augDualObj`)**:
   - Infimal Lagrangian and augmented-Lagrangian dual functionals with `_def` and `@[simp, grind =]`
     `_apply` lemmas, pointwise upper bounds (`dualObj_le_lagrangian`,
     `augDualObj_le_augLagrangian`), nonnegativity comparison (`dualObj_le_augDualObj`),
     Fenchel-conjugate decomposition `dualObj_eq_neg_fenchelConjugate`,
     subdifferential attainment (`dualObj_eq_of_mem_subdifferential`,
     `toReal_dualObj_eq_of_mem_subdifferential`), weak duality (`dualObj_le_primal_of_feasible`),
     and KKT strong duality (`IsKKT.dualObj_eq`, `IsKKT.dualObj_ne_bot`, `IsKKT.dualObj_ne_top`,
     `IsKKT.dualObj_le`, `IsKKT.augDualObj_le`, `IsKKT.augDualObj_eq`).
2. **Dual smoothness under primal strong convexity**:
   - When `θ₁` is `μ₁`-strongly convex (`0 < μ₁`) and `θ₂` is `μ₂`-strongly convex (`0 < μ₂`),
     `dualObj` is finite everywhere (`dualObj_eq_coe_of_stronglyConvex`,
     `dualObj_ne_bot_of_stronglyConvex`, `dualObj_ne_top_of_stronglyConvex`) and
     `lam ↦ -(dualObj θ₁ θ₂ A B c lam).toReal` is convex on `Y` and
     `(‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂)`-smooth (`TauCeti.HasLipschitzGrad`) with explicit
     proximal-adjoint Riesz gradient `negDualObjGrad`.
3. **Augmented dual envelope, `(1 / a)`-smoothness under attainment, and optimal-set equivalence**:
   - Pointwise subdifferential optimality at tilted multipliers `u_a(lam) = lam + a • r_a(lam)`,
     Moreau-envelope identities and bounds (`augDualObj_eq_dualObj_sub_half_mul_norm_sq`,
     `augDualObj_eq_dualObj_sub_div_norm_sq`, `dualObj_sub_div_norm_sq_le_augDualObj`),
     co-coercivity (`mul_norm_sub_sq_le_inner_of_attainment`) and `(1 / a)`-Lipschitz gradient of
     `lam ↦ -(augDualObj θ₁ θ₂ A B c a lam).toReal`
     (`hasLipschitzGrad_neg_toReal_augDualObj_of_attainment`), and exact equivalence of
     `dualObj = DStar`, `(augDualObj).toReal = DStar`, and `r_a(lam) = 0`.

## Main declarations

- **Dual & augmented dual objectives (`Optimization.ADMM`)**: `dualObj` (`_def`, `_apply`),
  `dualObj_le_lagrangian`, `augDualObj` (`_def`, `_apply`), `augDualObj_le_augLagrangian`,
  `dualObj_le_augDualObj`, `dualObj_le_primal_of_feasible`,
  `dualObj_sub_div_norm_sq_le_augDualObj`, `dualObj_eq_neg_fenchelConjugate`,
  `dualObj_eq_of_mem_subdifferential`, `toReal_dualObj_eq_of_mem_subdifferential`,
  `IsKKT.dualObj_eq`, `IsKKT.dualObj_ne_bot`, `IsKKT.dualObj_ne_top`, `IsKKT.dualObj_le`,
  `IsKKT.augDualObj_le`, `IsKKT.augDualObj_eq`.
- **Dual smoothness under primal strong convexity (`Optimization.ADMM`)**:
  `dualPrimalX` (`_def`), `dualPrimalZ` (`_def`), `negDualObjGrad` (`_def`),
  `neg_adjoint_mem_subdifferential_dualPrimalX`, `neg_adjoint_mem_subdifferential_dualPrimalZ`,
  `dualObj_eq_coe_of_stronglyConvex`, `dualObj_ne_bot_of_stronglyConvex`,
  `dualObj_ne_top_of_stronglyConvex`, `convexOn_neg_toReal_dualObj_of_stronglyConvex`,
  `hasFDerivAt_neg_toReal_dualObj_of_stronglyConvex`,
  `hasGradientAt_neg_dualObj_of_stronglyConvex`,
  `lipschitzWith_grad_neg_dualObj_of_stronglyConvex`,
  `hasLipschitzGrad_neg_dualObj_of_stronglyConvex`.
- **Augmented dual `(1 / a)`-smoothness & optimal-set equivalence (`Optimization.ADMM`)**:
  `neg_adjoint_mem_subdifferential_of_isMin_augLagrangian`,
  `augDualObj_eq_dualObj_sub_half_mul_norm_sq`, `augDualObj_eq_dualObj_sub_div_norm_sq`,
  `augDualObj_ne_bot_of_attainment`, `augDualObj_ne_top_of_attainment`,
  `mul_norm_sub_sq_le_inner_of_attainment`, `norm_neg_residual_sub_le_of_attainment`,
  `convexOn_neg_toReal_augDualObj_of_attainment`,
  `hasFDerivAt_neg_toReal_augDualObj_of_attainment`,
  `hasLipschitzGrad_neg_toReal_augDualObj_of_attainment`, `dualObj_eq_iff_toReal_augDualObj_eq`,
  `residual_eq_zero_iff_toReal_augDualObj_eq`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization.ADMM

/-! ### 1. Standard and Augmented Dual Objectives and Fenchel–KKT Duality -/

section DualObjectives

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Standard extended-real dual objective
`D(lam) = ⨅ x : X, ⨅ z : Z, lagrangian θ₁ θ₂ A B c x z lam`. -/
def dualObj (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (lam : Y) : EReal :=
  ⨅ x : X, ⨅ z : Z, lagrangian θ₁ θ₂ A B c x z lam

/-- Definitional unfolding of `Optimization.ADMM.dualObj`. -/
theorem dualObj_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) :
    dualObj θ₁ θ₂ A B c = fun lam ↦ ⨅ x : X, ⨅ z : Z, lagrangian θ₁ θ₂ A B c x z lam := rfl

/-- Pointwise evaluation of `Optimization.ADMM.dualObj`. -/
@[simp, grind =]
theorem dualObj_apply (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam = ⨅ x : X, ⨅ z : Z, lagrangian θ₁ θ₂ A B c x z lam := rfl

/-- Pointwise infimum bound `dualObj θ₁ θ₂ A B c lam ≤ lagrangian θ₁ θ₂ A B c x z lam`. -/
theorem dualObj_le_lagrangian (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y)
    (B : Z →L[ℝ] Y) (c : Y) (x : X) (z : Z) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam ≤ lagrangian θ₁ θ₂ A B c x z lam :=
  (iInf_le _ x).trans (iInf_le _ z)

/-- Augmented extended-real dual objective
`D^a(lam) = ⨅ x : X, ⨅ z : Z, augLagrangian θ₁ θ₂ A B c a x z lam`. -/
def augDualObj (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y)
    (a : ℝ) (lam : Y) : EReal :=
  ⨅ x : X, ⨅ z : Z, augLagrangian θ₁ θ₂ A B c a x z lam

/-- Definitional unfolding of `Optimization.ADMM.augDualObj`. -/
theorem augDualObj_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (a : ℝ) :
    augDualObj θ₁ θ₂ A B c a =
      fun lam ↦ ⨅ x : X, ⨅ z : Z, augLagrangian θ₁ θ₂ A B c a x z lam := rfl

/-- Pointwise evaluation of `Optimization.ADMM.augDualObj`. -/
@[simp, grind =]
theorem augDualObj_apply (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (a : ℝ) (lam : Y) :
    augDualObj θ₁ θ₂ A B c a lam = ⨅ x : X, ⨅ z : Z, augLagrangian θ₁ θ₂ A B c a x z lam := rfl

/-- Pointwise infimum bound `augDualObj θ₁ θ₂ A B c a lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam`. -/
theorem augDualObj_le_augLagrangian (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y)
    (B : Z →L[ℝ] Y) (c : Y) (a : ℝ) (x : X) (z : Z) (lam : Y) :
    augDualObj θ₁ θ₂ A B c a lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam :=
  (iInf_le _ x).trans (iInf_le _ z)

/-- For `0 ≤ a`, `dualObj` lies below `augDualObj` everywhere. -/
theorem dualObj_le_augDualObj (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y)
    (B : Z →L[ℝ] Y) (c : Y) {a : ℝ} (ha : 0 ≤ a) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam ≤ augDualObj θ₁ θ₂ A B c a lam := by
  refine iInf_mono fun x ↦ iInf_mono fun z ↦ ?_
  rw [lagrangian_apply, augLagrangian_apply]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
  have hnn : 0 ≤ a / 2 * ‖A x + B z - c‖ ^ 2 := by positivity
  linarith

/-- Weak duality: for any primal-feasible pair `(x, z)` (`A x + B z = c`) and any multiplier
`lam : Y`, `dualObj θ₁ θ₂ A B c lam ≤ θ₁ x + θ₂ z`. -/
theorem dualObj_le_primal_of_feasible (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y)
    (B : Z →L[ℝ] Y) (c : Y) {x : X} {z : Z} (hfeas : A x + B z = c) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam ≤ θ₁ x + θ₂ z := by
  refine (dualObj_le_lagrangian θ₁ θ₂ A B c x z lam).trans_eq ?_
  simp [lagrangian_apply, sub_eq_zero.mpr hfeas]

/-- **Unconditional quadratic envelope inequality** (`0 < a`): for all `u, lam : Y`,
`dualObj θ₁ θ₂ A B c u - ((1 / (2 * a) * ‖u - lam‖ ^ 2 : ℝ) : EReal) ≤
  augDualObj θ₁ θ₂ A B c a lam`. -/
theorem dualObj_sub_div_norm_sq_le_augDualObj (θ₁ : X → EReal) (θ₂ : Z → EReal)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) {a : ℝ} (ha : 0 < a) (u lam : Y) :
    dualObj θ₁ θ₂ A B c u - ((1 / (2 * a) * ‖u - lam‖ ^ 2 : ℝ) : EReal) ≤
      augDualObj θ₁ θ₂ A B c a lam := by
  set C : ℝ := 1 / (2 * a) * ‖u - lam‖ ^ 2
  have hle : dualObj θ₁ θ₂ A B c u ≤ augDualObj θ₁ θ₂ A B c a lam + (C : EReal) := by
    have hrhs : augDualObj θ₁ θ₂ A B c a lam + (C : EReal) =
        ⨅ x : X, ⨅ z : Z, (augLagrangian θ₁ θ₂ A B c a x z lam + (C : EReal)) := by
      have hsub_neg : ∀ w : EReal, w + (C : EReal) = w - ((-C : ℝ) : EReal) := fun w ↦ by
        rw [sub_eq_add_neg, EReal.coe_neg, neg_neg]
      calc augDualObj θ₁ θ₂ A B c a lam + (C : EReal)
          = (⨅ x : X, ⨅ z : Z, augLagrangian θ₁ θ₂ A B c a x z lam) - ((-C : ℝ) : EReal) :=
            hsub_neg _
        _ = ⨅ x : X, ((⨅ z : Z, augLagrangian θ₁ θ₂ A B c a x z lam) - ((-C : ℝ) : EReal)) :=
            (EReal.iInf_sub_coe _ (-C)).symm
        _ = ⨅ x : X, ⨅ z : Z, (augLagrangian θ₁ θ₂ A B c a x z lam - ((-C : ℝ) : EReal)) := by
            congr 1; ext x; exact (EReal.iInf_sub_coe _ (-C)).symm
        _ = ⨅ x : X, ⨅ z : Z, (augLagrangian θ₁ θ₂ A B c a x z lam + (C : EReal)) := by
            simp_rw [← hsub_neg]
    rw [hrhs, dualObj_apply]
    refine iInf_mono fun x ↦ iInf_mono fun z ↦ ?_
    rw [lagrangian_apply, augLagrangian_apply, add_assoc (θ₁ x + θ₂ z), ← EReal.coe_add]
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    set r : Y := A x + B z - c
    set d : Y := u - lam
    have hu : u = lam + d := by dsimp only [d]; abel
    have ha_ne : a ≠ 0 := ha.ne'
    have hsq_nn : 0 ≤ a / 2 * ‖r - (1 / a) • d‖ ^ 2 := by positivity
    have hexp : a / 2 * ‖r - (1 / a) • d‖ ^ 2 =
        a / 2 * ‖r‖ ^ 2 - ⟪d, r⟫ + C := by
      dsimp only [C, d]
      rw [norm_sub_sq_real r ((1 / a) • (u - lam)), real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow, real_inner_comm r (u - lam)]
      field_simp
    rw [hu, inner_add_left]
    linarith
  exact (EReal.sub_le_sub hle le_rfl).trans_eq EReal.add_sub_cancel_right

end DualObjectives

section HilbertDualCalculus

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma iInf_add_iInf_of_exists_ne_top {α β : Type*} {f : α → EReal} {g : β → EReal}
    (hf_nb : ∀ u, f u ≠ ⊥) (hf_ex : ∃ u₀, f u₀ ≠ ⊤)
    (hg_nb : ∀ w, g w ≠ ⊥) (hg_ex : ∃ w₀, g w₀ ≠ ⊤) :
    (⨅ u : α, ⨅ w : β, (f u + g w)) = (⨅ u : α, f u) + (⨅ w : β, g w) := by
  obtain ⟨u₀, hu₀⟩ := hf_ex
  obtain ⟨w₀, hw₀⟩ := hg_ex
  have hfi_nt : (⨅ u : α, f u) ≠ ⊤ := ne_top_of_le_ne_top hu₀ (iInf_le f u₀)
  have hgi_nt : (⨅ w : β, g w) ≠ ⊤ := ne_top_of_le_ne_top hw₀ (iInf_le g w₀)
  refine le_antisymm ?_ (le_iInf fun u ↦ le_iInf fun w ↦ add_le_add (iInf_le f u) (iInf_le g w))
  rcases eq_or_ne (⨅ u : α, f u) ⊥ with hfb | hfb
  · rw [hfb, EReal.bot_add]
    by_contra! hpos
    obtain ⟨r, -, hr_lt⟩ := EReal.exists_between_coe_real hpos
    have hf_all : ∀ u : α, ((r - (g w₀).toReal : ℝ) : EReal) ≤ f u := fun u ↦ by
      have hle : (r : EReal) ≤ f u + g w₀ := hr_lt.le.trans ((iInf_le _ u).trans (iInf_le _ w₀))
      rw [← EReal.coe_toReal hw₀ (hg_nb w₀)] at hle
      have hsub := EReal.sub_le_sub hle (le_refl (((g w₀).toReal : ℝ) : EReal))
      rwa [← EReal.coe_sub, EReal.add_sub_cancel_right] at hsub
    have hbot_ge : ((r - (g w₀).toReal : ℝ) : EReal) ≤ ⨅ u : α, f u := le_iInf hf_all
    rw [hfb] at hbot_ge
    exact absurd (le_antisymm hbot_ge bot_le) (EReal.coe_ne_bot _)
  rcases eq_or_ne (⨅ w : β, g w) ⊥ with hgb | hgb
  · rw [hgb, EReal.add_bot]
    by_contra! hpos
    obtain ⟨r, -, hr_lt⟩ := EReal.exists_between_coe_real hpos
    have hg_all : ∀ w : β, ((r - (f u₀).toReal : ℝ) : EReal) ≤ g w := fun w ↦ by
      have hle : (r : EReal) ≤ f u₀ + g w := hr_lt.le.trans ((iInf_le _ u₀).trans (iInf_le _ w))
      rw [← EReal.coe_toReal hu₀ (hf_nb u₀), add_comm] at hle
      have hsub := EReal.sub_le_sub hle (le_refl (((f u₀).toReal : ℝ) : EReal))
      rwa [← EReal.coe_sub, EReal.add_sub_cancel_right] at hsub
    have hbot_ge : ((r - (f u₀).toReal : ℝ) : EReal) ≤ ⨅ w : β, g w := le_iInf hg_all
    rw [hgb] at hbot_ge
    exact absurd (le_antisymm hbot_ge bot_le) (EReal.coe_ne_bot _)
  set a := (⨅ u : α, f u).toReal
  set b := (⨅ w : β, g w).toReal
  rw [← EReal.coe_toReal hfi_nt hfb, ← EReal.coe_toReal hgi_nt hgb, ← EReal.coe_add]
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
  have hlt_real : a + b < r := EReal.coe_lt_coe_iff.mp hr_gt
  set ε : ℝ := (r - (a + b)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hex_u : ∃ u₁ : α, f u₁ < ((a + ε : ℝ) : EReal) := by
    by_contra! hall
    have hle : ((a + ε : ℝ) : EReal) ≤ ⨅ u : α, f u := le_iInf hall
    rw [← EReal.coe_toReal hfi_nt hfb, EReal.coe_le_coe_iff] at hle
    dsimp only [a] at hle; linarith
  have hex_w : ∃ w₁ : β, g w₁ < ((b + ε : ℝ) : EReal) := by
    by_contra! hall
    have hle : ((b + ε : ℝ) : EReal) ≤ ⨅ w : β, g w := le_iInf hall
    rw [← EReal.coe_toReal hgi_nt hgb, EReal.coe_le_coe_iff] at hle
    dsimp only [b] at hle; linarith
  obtain ⟨u₁, hu₁⟩ := hex_u
  obtain ⟨w₁, hw₁⟩ := hex_w
  have hsum_le : (⨅ u : α, ⨅ w : β, (f u + g w)) ≤ ((a + ε + (b + ε) : ℝ) : EReal) := by
    refine ((iInf_le _ u₁).trans (iInf_le _ w₁)).trans ?_
    rw [EReal.coe_add]
    exact add_le_add hu₁.le hw₁.le
  have heq_r : a + ε + (b + ε) = r := by dsimp only [ε]; ring
  rw [heq_r] at hsum_le
  exact not_lt_of_ge hsum_le hr_lt

private lemma iInf_add_inner_adjoint_eq_neg_fenchelConjugate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (θ : E → EReal) (T : E →L[ℝ] Y) (lam : Y) :
    (⨅ u : E, (θ u + ((⟪lam, T u⟫ : ℝ) : EReal))) =
      -TauCeti.fenchelConjugate (innerₗ E) θ (-(T.adjoint lam)) := by
  have hterm : ∀ u : E, θ u + ((⟪lam, T u⟫ : ℝ) : EReal) =
      -(((innerₗ E u (-(T.adjoint lam)) : ℝ) : EReal) - θ u) := fun u ↦ by
    rw [innerₗ_apply_apply, inner_neg_right, T.adjoint_inner_right, real_inner_comm,
      EReal.neg_coe_sub, EReal.coe_neg, sub_eq_add_neg, neg_neg]
  simp_rw [hterm]
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg]
    refine iSup_le fun u ↦ ?_
    rw [EReal.le_neg]
    exact iInf_le _ u
  · refine le_iInf fun u ↦ EReal.neg_le_neg_iff.mpr ?_
    exact le_iSup (fun x : E ↦ ((innerₗ E x (-(T.adjoint lam)) : ℝ) : EReal) - θ x) u

/-- **Fenchel-conjugate representation of `dualObj`** on real Hilbert spaces for proper functionals
`θ₁` and `θ₂`:
`dualObj θ₁ θ₂ A B c lam = -θ₁⋆(-A† lam) - θ₂⋆(-B† lam) - ⟪lam, c⟫`. -/
theorem dualObj_eq_neg_fenchelConjugate {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam =
      -TauCeti.fenchelConjugate (innerₗ X) θ₁ (-(A.adjoint lam)) -
        TauCeti.fenchelConjugate (innerₗ Z) θ₂ (-(B.adjoint lam)) -
        ((⟪lam, c⟫ : ℝ) : EReal) := by
  obtain ⟨hθ₁_nb, x₀, hx₀⟩ := TauCeti.isProper_iff.mp hθ₁
  obtain ⟨hθ₂_nb, z₀, hz₀⟩ := TauCeti.isProper_iff.mp hθ₂
  let f : X → EReal := fun x ↦ θ₁ x + ((⟪lam, A x⟫ : ℝ) : EReal)
  let g : Z → EReal := fun z ↦ θ₂ z + ((⟪lam, B z⟫ : ℝ) : EReal)
  have hf_nb : ∀ x, f x ≠ ⊥ := fun x ↦
    EReal.add_ne_bot_iff.mpr ⟨hθ₁_nb x, EReal.coe_ne_bot _⟩
  have hg_nb : ∀ z, g z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.mpr ⟨hθ₂_nb z, EReal.coe_ne_bot _⟩
  have hf_ex : ∃ x, f x ≠ ⊤ := ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
  have hg_ex : ∃ z, g z ≠ ⊤ := ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩
  have hlag : ∀ (x : X) (z : Z), lagrangian θ₁ θ₂ A B c x z lam =
      (f x + g z) - ((⟪lam, c⟫ : ℝ) : EReal) := fun x z ↦ by
    dsimp only [f, g]
    rw [lagrangian_apply, inner_sub_right, inner_add_right, EReal.coe_sub, EReal.coe_add,
      sub_eq_add_neg _ ((⟪lam, c⟫ : ℝ) : EReal), sub_eq_add_neg _ ((⟪lam, c⟫ : ℝ) : EReal)]
    ac_rfl
  calc dualObj θ₁ θ₂ A B c lam
      = ⨅ x : X, ⨅ z : Z, ((f x + g z) - ((⟪lam, c⟫ : ℝ) : EReal)) := by
        simp_rw [dualObj_apply, hlag]
    _ = ⨅ x : X, ((⨅ z : Z, (f x + g z)) - ((⟪lam, c⟫ : ℝ) : EReal)) := by
        congr 1; ext x; exact EReal.iInf_sub_coe _ _
    _ = (⨅ x : X, ⨅ z : Z, (f x + g z)) - ((⟪lam, c⟫ : ℝ) : EReal) :=
        EReal.iInf_sub_coe _ _
    _ = ((⨅ x : X, f x) + (⨅ z : Z, g z)) - ((⟪lam, c⟫ : ℝ) : EReal) := by
        rw [iInf_add_iInf_of_exists_ne_top hf_nb hf_ex hg_nb hg_ex]
    _ = -TauCeti.fenchelConjugate (innerₗ X) θ₁ (-(A.adjoint lam)) -
          TauCeti.fenchelConjugate (innerₗ Z) θ₂ (-(B.adjoint lam)) -
          ((⟪lam, c⟫ : ℝ) : EReal) := by
        rw [iInf_add_inner_adjoint_eq_neg_fenchelConjugate θ₁ A lam,
          iInf_add_inner_adjoint_eq_neg_fenchelConjugate θ₂ B lam, ← sub_eq_add_neg]

/-- **Subdifferential attainment of `dualObj`**: if `-A† lam ∈ ∂θ₁(xHat)` and
`-B† lam ∈ ∂θ₂(zHat)`, then `dualObj θ₁ θ₂ A B c lam = lagrangian θ₁ θ₂ A B c xHat zHat lam` and
its value is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem dualObj_eq_of_mem_subdifferential {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {lam : Y} {xHat : X} {zHat : Z}
    (hx : -(A.adjoint lam) ∈ TauCeti.subdifferential (innerₗ X) θ₁ xHat)
    (hz : -(B.adjoint lam) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zHat) :
    dualObj θ₁ θ₂ A B c lam = lagrangian θ₁ θ₂ A B c xHat zHat lam ∧
      dualObj θ₁ θ₂ A B c lam ≠ ⊥ ∧ dualObj θ₁ θ₂ A B c lam ≠ ⊤ := by
  have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hx
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx
  have hz_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Z) hz
  have hz_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Z) hz
  have hnb₁ : ∀ x, θ₁ x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hx
  have hnb₂ : ∀ z, θ₂ z ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ Z) hz
  have heq : dualObj θ₁ θ₂ A B c lam = lagrangian θ₁ θ₂ A B c xHat zHat lam := by
    refine le_antisymm (dualObj_le_lagrangian θ₁ θ₂ A B c xHat zHat lam)
      (le_iInf fun x ↦ le_iInf fun z ↦ ?_)
    rcases eq_or_ne (θ₁ x) ⊤ with hxt | hxt
    · rw [lagrangian_apply θ₁ θ₂ A B c x z lam, hxt, EReal.top_add_of_ne_bot (hnb₂ z),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    rcases eq_or_ne (θ₂ z) ⊤ with hzt | hzt
    · rw [lagrangian_apply θ₁ θ₂ A B c x z lam, hzt, EReal.add_top_of_ne_bot (hnb₁ x),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    have hle₁ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hx hxt
    have hle₂ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Z) hz hzt
    rw [innerₗ_apply_apply, inner_neg_right, A.adjoint_inner_right, real_inner_comm] at hle₁
    rw [innerₗ_apply_apply, inner_neg_right, B.adjoint_inner_right, real_inner_comm] at hle₂
    rw [lagrangian_apply, lagrangian_apply]
    conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot]
    conv_rhs => rw [← EReal.coe_toReal hxt (hnb₁ x), ← EReal.coe_toReal hzt (hnb₂ z)]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlin : ⟪lam, A x + B z - c⟫ - ⟪lam, A xHat + B zHat - c⟫ =
        ⟪lam, A (x - xHat)⟫ + ⟪lam, B (z - zHat)⟫ := by
      rw [← inner_sub_right, show (A x + B z - c) - (A xHat + B zHat - c) =
        A (x - xHat) + B (z - zHat) by simp only [map_sub]; abel, inner_add_right]
    linarith
  have hlag_coe : lagrangian θ₁ θ₂ A B c xHat zHat lam =
      (((θ₁ xHat).toReal + (θ₂ zHat).toReal + ⟪lam, A xHat + B zHat - c⟫ : ℝ) : EReal) := by
    rw [lagrangian_apply]
    conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot]
    rw [← EReal.coe_add, ← EReal.coe_add]
  exact ⟨heq, heq.trans hlag_coe ▸ EReal.coe_ne_bot _, heq.trans hlag_coe ▸ EReal.coe_ne_top _⟩

/-- Real-value evaluation of `dualObj` at a subdifferential attainment pair `(xHat, zHat)`. -/
theorem toReal_dualObj_eq_of_mem_subdifferential {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {lam : Y} {xHat : X} {zHat : Z}
    (hx : -(A.adjoint lam) ∈ TauCeti.subdifferential (innerₗ X) θ₁ xHat)
    (hz : -(B.adjoint lam) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ zHat) :
    (dualObj θ₁ θ₂ A B c lam).toReal =
      (θ₁ xHat).toReal + (θ₂ zHat).toReal + ⟪lam, A xHat + B zHat - c⟫ := by
  have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hx
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx
  have hz_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Z) hz
  have hz_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Z) hz
  rw [(dualObj_eq_of_mem_subdifferential hx hz).1, lagrangian_apply]
  conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]

/-- Strong duality at a KKT triple: `dualObj θ₁ θ₂ A B c lamStar = θ₁ xStar + θ₂ zStar`. -/
theorem IsKKT.dualObj_eq {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) :
    dualObj θ₁ θ₂ A B c lamStar = θ₁ xStar + θ₂ zStar := by
  rw [(dualObj_eq_of_mem_subdifferential hkkt.2.1 hkkt.2.2).1]
  simp [lagrangian_apply, sub_eq_zero.mpr hkkt.1]

/-- At a KKT multiplier `lamStar`, `dualObj θ₁ θ₂ A B c lamStar ≠ ⊥`. -/
theorem IsKKT.dualObj_ne_bot {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) :
    dualObj θ₁ θ₂ A B c lamStar ≠ ⊥ :=
  (dualObj_eq_of_mem_subdifferential hkkt.2.1 hkkt.2.2).2.1

/-- At a KKT multiplier `lamStar`, `dualObj θ₁ θ₂ A B c lamStar ≠ ⊤`. -/
theorem IsKKT.dualObj_ne_top {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) :
    dualObj θ₁ θ₂ A B c lamStar ≠ ⊤ :=
  (dualObj_eq_of_mem_subdifferential hkkt.2.1 hkkt.2.2).2.2

/-- Global optimality of `lamStar` for `dualObj`:
`dualObj θ₁ θ₂ A B c lam ≤ dualObj θ₁ θ₂ A B c lamStar` for every `lam : Y`. -/
theorem IsKKT.dualObj_le {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam ≤ dualObj θ₁ θ₂ A B c lamStar := by
  rw [hkkt.dualObj_eq]
  exact dualObj_le_primal_of_feasible θ₁ θ₂ A B c hkkt.1 lam

/-- Global upper bound on `augDualObj` at any `a : ℝ`:
`augDualObj θ₁ θ₂ A B c a lam ≤ dualObj θ₁ θ₂ A B c lamStar`. -/
theorem IsKKT.augDualObj_le {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) (a : ℝ) (lam : Y) :
    augDualObj θ₁ θ₂ A B c a lam ≤ dualObj θ₁ θ₂ A B c lamStar := by
  rw [hkkt.dualObj_eq]
  refine (augDualObj_le_augLagrangian θ₁ θ₂ A B c a xStar zStar lam).trans_eq ?_
  simp [augLagrangian_apply, sub_eq_zero.mpr hkkt.1]

/-- For `0 ≤ a`, `augDualObj θ₁ θ₂ A B c a lamStar = dualObj θ₁ θ₂ A B c lamStar`. -/
theorem IsKKT.augDualObj_eq {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {xStar : X} {zStar : Z} {lamStar : Y}
    (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar) {a : ℝ} (ha : 0 ≤ a) :
    augDualObj θ₁ θ₂ A B c a lamStar = dualObj θ₁ θ₂ A B c lamStar :=
  le_antisymm (hkkt.augDualObj_le a lamStar) (dualObj_le_augDualObj θ₁ θ₂ A B c ha lamStar)

end HilbertDualCalculus

/-! ### 2. Dual Smoothness under Primal Strong Convexity -/

section DualSmoothStrongConvex

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal `x`-block minimizer `prox_{(1 / μ₁) ψ₁}((1 / μ₁) • (-A† lam))` associated with a dual
multiplier `lam` under `μ₁`-strong convexity of `θ₁` (`0 < μ₁`). -/
def dualPrimalX (θ₁ : X → EReal) (A : X →L[ℝ] Y) (μ₁ : ℝ) (lam : Y) : X :=
  TauCeti.proximalMap (fun x ↦ θ₁ x - ((μ₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
    (Real.toNNReal (1 / μ₁)) ((1 / μ₁) • (-(A.adjoint lam)))

/-- Definitional unfolding of `Optimization.ADMM.dualPrimalX`. -/
theorem dualPrimalX_def (θ₁ : X → EReal) (A : X →L[ℝ] Y) (μ₁ : ℝ) (lam : Y) :
    dualPrimalX θ₁ A μ₁ lam =
      TauCeti.proximalMap (fun x ↦ θ₁ x - ((μ₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal (1 / μ₁)) ((1 / μ₁) • (-(A.adjoint lam))) := rfl

/-- Primal `z`-block minimizer `prox_{(1 / μ₂) ψ₂}((1 / μ₂) • (-B† lam))` associated with a dual
multiplier `lam` under `μ₂`-strong convexity of `θ₂` (`0 < μ₂`). -/
def dualPrimalZ (θ₂ : Z → EReal) (B : Z →L[ℝ] Y) (μ₂ : ℝ) (lam : Y) : Z :=
  TauCeti.proximalMap (fun z ↦ θ₂ z - ((μ₂ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
    (Real.toNNReal (1 / μ₂)) ((1 / μ₂) • (-(B.adjoint lam)))

/-- Definitional unfolding of `Optimization.ADMM.dualPrimalZ`. -/
theorem dualPrimalZ_def (θ₂ : Z → EReal) (B : Z →L[ℝ] Y) (μ₂ : ℝ) (lam : Y) :
    dualPrimalZ θ₂ B μ₂ lam =
      TauCeti.proximalMap (fun z ↦ θ₂ z - ((μ₂ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal (1 / μ₂)) ((1 / μ₂) • (-(B.adjoint lam))) := rfl

/-- Riesz gradient `c - A (dualPrimalX θ₁ A μ₁ lam) - B (dualPrimalZ θ₂ B μ₂ lam)` of the negated
real dual objective `lam ↦ -(dualObj θ₁ θ₂ A B c lam).toReal`. -/
def negDualObjGrad (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (μ₁ μ₂ : ℝ) (lam : Y) : Y :=
  c - A (dualPrimalX θ₁ A μ₁ lam) - B (dualPrimalZ θ₂ B μ₂ lam)

/-- Definitional unfolding of `Optimization.ADMM.negDualObjGrad`. -/
theorem negDualObjGrad_def (θ₁ : X → EReal) (θ₂ : Z → EReal) (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y)
    (c : Y) (μ₁ μ₂ : ℝ) (lam : Y) :
    negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam =
      c - A (dualPrimalX θ₁ A μ₁ lam) - B (dualPrimalZ θ₂ B μ₂ lam) := rfl

private lemma inv_stronglyConvex_of_stronglyConvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {θ : E → EReal} {μ : ℝ}
    (hθ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ E) μ θ) :
    Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ E) (1 / (1 / μ)) θ := by
  simpa only [one_div_one_div] using hθ

/-- Under `μ₁`-strong convexity of `θ₁` (`0 < μ₁`), `-A† lam ∈ ∂θ₁(dualPrimalX θ₁ A μ₁ lam)`. -/
theorem neg_adjoint_mem_subdifferential_dualPrimalX {θ₁ : X → EReal} {μ₁ : ℝ} (hμ₁ : 0 < μ₁)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (A : X →L[ℝ] Y) (lam : Y) :
    -(A.adjoint lam) ∈ TauCeti.subdifferential (innerₗ X) θ₁ (dualPrimalX θ₁ A μ₁ lam) := by
  have hL₁ : 0 < 1 / μ₁ := one_div_pos.mpr hμ₁
  have hinv₁ := inv_stronglyConvex_of_stronglyConvex hθ₁
  have heq : dualPrimalX θ₁ A μ₁ lam =
      TauCeti.proximalMap (fun x ↦ θ₁ x - (((1 / (1 / μ₁)) / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
        ⟨1 / μ₁, hL₁.le⟩ ((1 / μ₁) • (-(A.adjoint lam))) := by
    dsimp only [dualPrimalX]
    have hnn : Real.toNNReal (1 / μ₁) = ⟨1 / μ₁, hL₁.le⟩ := by
      ext; exact Real.coe_toNNReal _ hL₁.le
    rw [one_div_one_div, hnn]
  exact (Optimization.eq_proximalMap_smul_iff_mem_subdifferential hL₁ hinv₁
    (-(A.adjoint lam)) (dualPrimalX θ₁ A μ₁ lam)).mp heq

/-- Under `μ₂`-strong convexity of `θ₂` (`0 < μ₂`), `-B† lam ∈ ∂θ₂(dualPrimalZ θ₂ B μ₂ lam)`. -/
theorem neg_adjoint_mem_subdifferential_dualPrimalZ {θ₂ : Z → EReal} {μ₂ : ℝ} (hμ₂ : 0 < μ₂)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (B : Z →L[ℝ] Y) (lam : Y) :
    -(B.adjoint lam) ∈ TauCeti.subdifferential (innerₗ Z) θ₂ (dualPrimalZ θ₂ B μ₂ lam) := by
  have hL₂ : 0 < 1 / μ₂ := one_div_pos.mpr hμ₂
  have hinv₂ := inv_stronglyConvex_of_stronglyConvex hθ₂
  have heq : dualPrimalZ θ₂ B μ₂ lam =
      TauCeti.proximalMap (fun z ↦ θ₂ z - (((1 / (1 / μ₂)) / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        ⟨1 / μ₂, hL₂.le⟩ ((1 / μ₂) • (-(B.adjoint lam))) := by
    dsimp only [dualPrimalZ]
    have hnn : Real.toNNReal (1 / μ₂) = ⟨1 / μ₂, hL₂.le⟩ := by
      ext; exact Real.coe_toNNReal _ hL₂.le
    rw [one_div_one_div, hnn]
  exact (Optimization.eq_proximalMap_smul_iff_mem_subdifferential hL₂ hinv₂
    (-(B.adjoint lam)) (dualPrimalZ θ₂ B μ₂ lam)).mp heq

/-- Under primal strong convexity (`0 < μ₁`, `0 < μ₂`), `dualObj` is finite real everywhere and
attained at `(dualPrimalX θ₁ A μ₁ lam, dualPrimalZ θ₂ B μ₂ lam)`. -/
theorem dualObj_eq_coe_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam = (((dualObj θ₁ θ₂ A B c lam).toReal : ℝ) : EReal) ∧
      dualObj θ₁ θ₂ A B c lam =
        lagrangian θ₁ θ₂ A B c (dualPrimalX θ₁ A μ₁ lam) (dualPrimalZ θ₂ B μ₂ lam) lam := by
  obtain ⟨heq, hnb, hnt⟩ := dualObj_eq_of_mem_subdifferential (c := c)
    (neg_adjoint_mem_subdifferential_dualPrimalX hμ₁ hθ₁ A lam)
    (neg_adjoint_mem_subdifferential_dualPrimalZ hμ₂ hθ₂ B lam)
  exact ⟨(EReal.coe_toReal hnt hnb).symm, heq⟩

/-- Finiteness (`≠ ⊥`) of `dualObj` under primal strong convexity. -/
theorem dualObj_ne_bot_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam ≠ ⊥ := by
  rw [(dualObj_eq_coe_of_stronglyConvex hμ₁ hμ₂ hθ₁ hθ₂ A B c lam).1]
  exact EReal.coe_ne_bot _

/-- Finiteness (`≠ ⊤`) of `dualObj` under primal strong convexity. -/
theorem dualObj_ne_top_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (lam : Y) :
    dualObj θ₁ θ₂ A B c lam ≠ ⊤ := by
  rw [(dualObj_eq_coe_of_stronglyConvex hμ₁ hμ₂ hθ₁ hθ₂ A B c lam).1]
  exact EReal.coe_ne_top _

private lemma neg_toReal_dualObj_eq_sum_moreau {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (lam : Y) :
    -(dualObj θ₁ θ₂ A B c lam).toReal =
      ((1 / μ₁) / 2 * ‖-(A.adjoint lam)‖ ^ 2 -
        TauCeti.moreauEnvelope (fun x ↦ θ₁ x - (((1 / (1 / μ₁)) / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
          ⟨1 / μ₁, (one_div_pos.mpr hμ₁).le⟩ ((1 / μ₁) • (-(A.adjoint lam)))) +
      ((1 / μ₂) / 2 * ‖-(B.adjoint lam)‖ ^ 2 -
        TauCeti.moreauEnvelope (fun z ↦ θ₂ z - (((1 / (1 / μ₂)) / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
          ⟨1 / μ₂, (one_div_pos.mpr hμ₂).le⟩ ((1 / μ₂) • (-(B.adjoint lam)))) +
      ⟪lam, c⟫ := by
  have hL₁ : 0 < 1 / μ₁ := one_div_pos.mpr hμ₁
  have hL₂ : 0 < 1 / μ₂ := one_div_pos.mpr hμ₂
  have hinv₁ := inv_stronglyConvex_of_stronglyConvex hθ₁
  have hinv₂ := inv_stronglyConvex_of_stronglyConvex hθ₂
  have hc₁ := Optimization.fenchelConjugate_eq_coe_sub_moreauEnvelope hL₁ hinv₁ (-(A.adjoint lam))
  have hc₂ := Optimization.fenchelConjugate_eq_coe_sub_moreauEnvelope hL₂ hinv₂ (-(B.adjoint lam))
  have hdual := dualObj_eq_neg_fenchelConjugate hθ₁.isProper hθ₂.isProper A B c lam
  rw [hc₁, hc₂] at hdual
  have hcoe := (dualObj_eq_coe_of_stronglyConvex hμ₁ hμ₂ hθ₁ hθ₂ A B c lam).1
  rw [hcoe] at hdual
  rw [sub_eq_add_neg (-((_ : ℝ) : EReal)), sub_eq_add_neg _ ((⟪lam, c⟫ : ℝ) : EReal),
    ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at hdual
  linarith

/-- Convexity of `lam ↦ -(dualObj θ₁ θ₂ A B c lam).toReal` under primal strong convexity. -/
theorem convexOn_neg_toReal_dualObj_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) :
    ConvexOn ℝ univ (fun lam : Y ↦ -(dualObj θ₁ θ₂ A B c lam).toReal) := by
  have hL₁ : 0 < 1 / μ₁ := one_div_pos.mpr hμ₁
  have hL₂ : 0 < 1 / μ₂ := one_div_pos.mpr hμ₂
  have hF₁ := (Optimization.convexOn_sub_moreauEnvelope_of_inv_stronglyConvex hL₁
    (inv_stronglyConvex_of_stronglyConvex hθ₁)).comp_linearMap (-A.adjoint.toLinearMap)
  have hF₂ := (Optimization.convexOn_sub_moreauEnvelope_of_inv_stronglyConvex hL₂
    (inv_stronglyConvex_of_stronglyConvex hθ₂)).comp_linearMap (-B.adjoint.toLinearMap)
  have hlin : ConvexOn ℝ univ (fun lam : Y ↦ ⟪lam, c⟫) :=
    ((innerSL ℝ c).toLinearMap.convexOn convex_univ).congr fun lam _ ↦ by
      simp [real_inner_comm c lam]
  refine ((hF₁.add hF₂).add hlin).congr fun lam _ ↦ ?_
  simpa [Function.comp_def] using
    (neg_toReal_dualObj_eq_sum_moreau hμ₁ hμ₂ hθ₁ hθ₂ A B c lam).symm

/-- Fréchet derivative of `lam ↦ -(dualObj θ₁ θ₂ A B c lam).toReal` under primal strong
convexity: its derivative at `lam` is `innerSL ℝ (negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam)`. -/
theorem hasFDerivAt_neg_toReal_dualObj_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (lam : Y) :
    HasFDerivAt (fun u : Y ↦ -(dualObj θ₁ θ₂ A B c u).toReal)
      (innerSL ℝ (negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam)) lam := by
  have hL₁ : 0 < 1 / μ₁ := one_div_pos.mpr hμ₁
  have hL₂ : 0 < 1 / μ₂ := one_div_pos.mpr hμ₂
  have hinv₁ := inv_stronglyConvex_of_stronglyConvex hθ₁
  have hinv₂ := inv_stronglyConvex_of_stronglyConvex hθ₂
  have hd₁ := (hasGradientAt_iff_hasFDerivAt.mp
    (Optimization.hasGradientAt_sub_moreauEnvelope_of_inv_stronglyConvex hL₁ hinv₁
      (-(A.adjoint lam)))).comp lam (-A.adjoint).hasFDerivAt
  have hd₂ := (hasGradientAt_iff_hasFDerivAt.mp
    (Optimization.hasGradientAt_sub_moreauEnvelope_of_inv_stronglyConvex hL₂ hinv₂
      (-(B.adjoint lam)))).comp lam (-B.adjoint).hasFDerivAt
  have hd₃ : HasFDerivAt (fun u : Y ↦ ⟪u, c⟫) (innerSL ℝ c) lam := by
    refine ((innerSL ℝ c).hasFDerivAt (x := lam)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [real_inner_comm c u]
  have hfeq : (fun u : Y ↦ -(dualObj θ₁ θ₂ A B c u).toReal) = fun u ↦
      ((1 / μ₁) / 2 * ‖-(A.adjoint u)‖ ^ 2 -
        TauCeti.moreauEnvelope (fun x ↦ θ₁ x - (((1 / (1 / μ₁)) / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
          ⟨1 / μ₁, hL₁.le⟩ ((1 / μ₁) • (-(A.adjoint u)))) +
      ((1 / μ₂) / 2 * ‖-(B.adjoint u)‖ ^ 2 -
        TauCeti.moreauEnvelope (fun z ↦ θ₂ z - (((1 / (1 / μ₂)) / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
          ⟨1 / μ₂, hL₂.le⟩ ((1 / μ₂) • (-(B.adjoint u)))) +
      ⟪u, c⟫ := funext (neg_toReal_dualObj_eq_sum_moreau hμ₁ hμ₂ hθ₁ hθ₂ A B c)
  rw [hfeq]
  have hx_eq : TauCeti.proximalMap
      (fun x ↦ θ₁ x - (((1 / (1 / μ₁)) / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
      ⟨1 / μ₁, hL₁.le⟩ ((1 / μ₁) • (-(A.adjoint lam))) = dualPrimalX θ₁ A μ₁ lam := by
    dsimp only [dualPrimalX]
    have hnn : Real.toNNReal (1 / μ₁) = ⟨1 / μ₁, hL₁.le⟩ := by
      ext; exact Real.coe_toNNReal _ hL₁.le
    rw [one_div_one_div, hnn]
  have hz_eq : TauCeti.proximalMap
      (fun z ↦ θ₂ z - (((1 / (1 / μ₂)) / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
      ⟨1 / μ₂, hL₂.le⟩ ((1 / μ₂) • (-(B.adjoint lam))) = dualPrimalZ θ₂ B μ₂ lam := by
    dsimp only [dualPrimalZ]
    have hnn : Real.toNNReal (1 / μ₂) = ⟨1 / μ₂, hL₂.le⟩ := by
      ext; exact Real.coe_toNNReal _ hL₂.le
    rw [one_div_one_div, hnn]
  refine ((hd₁.add hd₂).add hd₃).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    neg_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    hx_eq, hz_eq, negDualObjGrad_def, inner_neg_right, A.adjoint_inner_right,
    B.adjoint_inner_right, inner_sub_left]
  ring

/-- `HasGradientAt` form of `hasFDerivAt_neg_toReal_dualObj_of_stronglyConvex`. -/
theorem hasGradientAt_neg_dualObj_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) (lam : Y) :
    HasGradientAt (fun u : Y ↦ -(dualObj θ₁ θ₂ A B c u).toReal)
      (negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam) lam := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_neg_toReal_dualObj_of_stronglyConvex hμ₁ hμ₂ hθ₁ hθ₂ A B c lam

/-- `(‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂)`-Lipschitz continuity of `negDualObjGrad` under primal strong
convexity (`0 < μ₁`, `0 < μ₂`). -/
theorem lipschitzWith_grad_neg_dualObj_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) :
    LipschitzWith (Real.toNNReal (‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂))
      (negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂) := by
  have hL₁ : 0 < 1 / μ₁ := one_div_pos.mpr hμ₁
  have hL₂ : 0 < 1 / μ₂ := one_div_pos.mpr hμ₂
  have hψ₁ : TauCeti.InGamma0 (fun x ↦ θ₁ x - ((μ₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    simpa using Optimization.isOperatorStronglyConvex_iff.mp hθ₁
  have hψ₂ : TauCeti.InGamma0 (fun z ↦ θ₂ z - ((μ₂ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) := by
    simpa using Optimization.isOperatorStronglyConvex_iff.mp hθ₂
  have hlipX := Optimization.lipschitzWith_proximalMap_smul hψ₁ hL₁
  have hlipZ := Optimization.lipschitzWith_proximalMap_smul hψ₂ hL₂
  have hL_nn : 0 ≤ ‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂ := by positivity
  refine LipschitzWith.of_dist_le_mul fun lam₁ lam₂ ↦ ?_
  rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm, dist_eq_norm]
  have hx_bound : ‖dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂‖ ≤
      (1 / μ₁) * ‖A.adjoint (lam₁ - lam₂)‖ := by
    have hnn : Real.toNNReal (1 / μ₁) = ⟨1 / μ₁, hL₁.le⟩ := by
      ext; exact Real.coe_toNNReal _ hL₁.le
    have hd := hlipX.dist_le_mul (-(A.adjoint lam₂)) (-(A.adjoint lam₁))
    rw [dist_eq_norm, dist_eq_norm, ← hnn, Real.coe_toNNReal _ hL₁.le, ← dualPrimalX_def,
      ← dualPrimalX_def, neg_sub_neg, norm_sub_rev, ← map_sub] at hd
    exact hd
  have hz_bound : ‖dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂‖ ≤
      (1 / μ₂) * ‖B.adjoint (lam₁ - lam₂)‖ := by
    have hnn : Real.toNNReal (1 / μ₂) = ⟨1 / μ₂, hL₂.le⟩ := by
      ext; exact Real.coe_toNNReal _ hL₂.le
    have hd := hlipZ.dist_le_mul (-(B.adjoint lam₂)) (-(B.adjoint lam₁))
    rw [dist_eq_norm, dist_eq_norm, ← hnn, Real.coe_toNNReal _ hL₂.le, ← dualPrimalZ_def,
      ← dualPrimalZ_def, neg_sub_neg, norm_sub_rev, ← map_sub] at hd
    exact hd
  have hAx : ‖A (dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂)‖ ≤
      ‖A‖ ^ 2 / μ₁ * ‖lam₁ - lam₂‖ := by
    calc ‖A (dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂)‖
        ≤ ‖A‖ * ‖dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂‖ := A.le_opNorm _
      _ ≤ ‖A‖ * ((1 / μ₁) * ‖A.adjoint (lam₁ - lam₂)‖) :=
          mul_le_mul_of_nonneg_left hx_bound (norm_nonneg _)
      _ ≤ ‖A‖ * ((1 / μ₁) * (‖A.adjoint‖ * ‖lam₁ - lam₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) hL₁.le) (norm_nonneg _)
      _ = ‖A‖ ^ 2 / μ₁ * ‖lam₁ - lam₂‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]; ring
  have hBz : ‖B (dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂)‖ ≤
      ‖B‖ ^ 2 / μ₂ * ‖lam₁ - lam₂‖ := by
    calc ‖B (dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂)‖
        ≤ ‖B‖ * ‖dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂‖ := B.le_opNorm _
      _ ≤ ‖B‖ * ((1 / μ₂) * ‖B.adjoint (lam₁ - lam₂)‖) :=
          mul_le_mul_of_nonneg_left hz_bound (norm_nonneg _)
      _ ≤ ‖B‖ * ((1 / μ₂) * (‖B.adjoint‖ * ‖lam₁ - lam₂‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm _) hL₂.le) (norm_nonneg _)
      _ = ‖B‖ ^ 2 / μ₂ * ‖lam₁ - lam₂‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]; ring
  have hsub : negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam₁ - negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam₂ =
      -(A (dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂)) -
        B (dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂) := by
    simp only [negDualObjGrad_def, map_sub]; abel
  calc ‖negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam₁ - negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂ lam₂‖
      = ‖-(A (dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂)) -
          B (dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂)‖ := by rw [hsub]
    _ ≤ ‖-(A (dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂))‖ +
          ‖B (dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂)‖ := norm_sub_le _ _
    _ = ‖A (dualPrimalX θ₁ A μ₁ lam₁ - dualPrimalX θ₁ A μ₁ lam₂)‖ +
          ‖B (dualPrimalZ θ₂ B μ₂ lam₁ - dualPrimalZ θ₂ B μ₂ lam₂)‖ := by rw [norm_neg]
    _ ≤ (‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂) * ‖lam₁ - lam₂‖ := by linarith

/-- **Global `(‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂)`-smoothness of `-(dualObj ·).toReal`** under primal
strong convexity (`0 < μ₁`, `0 < μ₂`). -/
theorem hasLipschitzGrad_neg_dualObj_of_stronglyConvex {θ₁ : X → EReal} {θ₂ : Z → EReal}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₁ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ X) μ₁ θ₁)
    (hθ₂ : Optimization.IsOperatorStronglyConvex (ContinuousLinearMap.id ℝ Z) μ₂ θ₂)
    (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) (c : Y) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂)
      (fun lam : Y ↦ -(dualObj θ₁ θ₂ A B c lam).toReal)
      (negDualObjGrad θ₁ θ₂ A B c μ₁ μ₂) := by
  have hL_nn : 0 ≤ ‖A‖ ^ 2 / μ₁ + ‖B‖ ^ 2 / μ₂ := by positivity
  have hlip := lipschitzWith_grad_neg_dualObj_of_stronglyConvex hμ₁ hμ₂ hθ₁ hθ₂ A B c
  refine ⟨hL_nn, hasFDerivAt_neg_toReal_dualObj_of_stronglyConvex hμ₁ hμ₂ hθ₁ hθ₂ A B c,
    fun lam₁ lam₂ ↦ ?_⟩
  have hd := hlip.dist_le_mul lam₁ lam₂
  rwa [Real.coe_toNNReal _ hL_nn, dist_eq_norm, dist_eq_norm] at hd

end DualSmoothStrongConvex

/-! ### 3. Augmented Dual Envelope, `(1 / a)`-Smoothness under Attainment, and Optimal Sets -/

section AugmentedDualSmoothness

variable {X Z Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- If `(xHat, zHat)` globally minimizes `(x, z) ↦ augLagrangian θ₁ θ₂ A B c a x z lam` with finite
block values, then at the tilted multiplier `u := lam + a • (A xHat + B zHat - c)` we have
`-A† u ∈ ∂θ₁(xHat)` and `-B† u ∈ ∂θ₂(zHat)`. -/
theorem neg_adjoint_mem_subdifferential_of_isMin_augLagrangian {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} {lam : Y} {xHat : X} {zHat : Z}
    (hx_top : θ₁ xHat ≠ ⊤) (hz_top : θ₂ zHat ≠ ⊤)
    (hmin : ∀ (x : X) (z : Z),
      augLagrangian θ₁ θ₂ A B c a xHat zHat lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    -(A.adjoint (lam + a • (A xHat + B zHat - c))) ∈
        TauCeti.subdifferential (innerₗ X) θ₁ xHat ∧
      -(B.adjoint (lam + a • (A xHat + B zHat - c))) ∈
        TauCeti.subdifferential (innerₗ Z) θ₂ zHat := by
  set u := lam + a • (A xHat + B zHat - c)
  have hx_bot : θ₁ xHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₁).1 xHat
  have hz_bot : θ₂ zHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1 zHat
  have hstep : IsADMMStep θ₁ θ₂ A B c a zHat lam xHat zHat u := by
    rw [isADMMStep_iff_augLagrangian_of_finite hz_bot hz_top]
    exact ⟨hx_bot, hx_top, fun x _ ↦ hmin x zHat, hz_bot, hz_top, fun z _ ↦ hmin xHat z, rfl⟩
  have hsub_x := hstep.neg_adjoint_mem_subdifferential_x hθ₁ hconv₁
  simp only [dualResidual_apply, sub_self, map_zero, smul_zero, add_zero] at hsub_x
  exact ⟨hsub_x, hstep.neg_adjoint_mem_subdifferential_z hθ₂ hconv₂⟩

/-- **Exact Moreau-envelope representation of `augDualObj` at an attaining primal pair**: for any
`a : ℝ`, if `(xHat, zHat)` minimizes `augLagrangian · · lam` with finite block values, then
`augDualObj θ₁ θ₂ A B c a lam = dualObj θ₁ θ₂ A B c u - ((a / 2 * ‖r‖ ^ 2 : ℝ) : EReal)` where
`r = A xHat + B zHat - c` and `u = lam + a • r`. -/
theorem augDualObj_eq_dualObj_sub_half_mul_norm_sq {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} {lam : Y} {xHat : X} {zHat : Z}
    (hx_top : θ₁ xHat ≠ ⊤) (hz_top : θ₂ zHat ≠ ⊤)
    (hmin : ∀ (x : X) (z : Z),
      augLagrangian θ₁ θ₂ A B c a xHat zHat lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    augDualObj θ₁ θ₂ A B c a lam =
      dualObj θ₁ θ₂ A B c (lam + a • (A xHat + B zHat - c)) -
        ((a / 2 * ‖A xHat + B zHat - c‖ ^ 2 : ℝ) : EReal) := by
  set r := A xHat + B zHat - c
  set u := lam + a • r
  have hx_bot : θ₁ xHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₁).1 xHat
  have hz_bot : θ₂ zHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1 zHat
  obtain ⟨hsub_x, hsub_z⟩ :=
    neg_adjoint_mem_subdifferential_of_isMin_augLagrangian hθ₁ hθ₂ hconv₁ hconv₂ hx_top hz_top hmin
  have haug_eq : augDualObj θ₁ θ₂ A B c a lam = augLagrangian θ₁ θ₂ A B c a xHat zHat lam :=
    le_antisymm (augDualObj_le_augLagrangian θ₁ θ₂ A B c a xHat zHat lam)
      (le_iInf fun x ↦ le_iInf fun z ↦ hmin x z)
  have hdual_eq := (dualObj_eq_of_mem_subdifferential (c := c) hsub_x hsub_z).1
  rw [haug_eq, hdual_eq, augLagrangian_apply, lagrangian_apply]
  conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot]
  conv_rhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hz_top hz_bot]
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  change (θ₁ xHat).toReal + (θ₂ zHat).toReal + (⟪lam, r⟫ + a / 2 * ‖r‖ ^ 2) =
    (θ₁ xHat).toReal + (θ₂ zHat).toReal + ⟪u, r⟫ - a / 2 * ‖r‖ ^ 2
  have hin : ⟪u, r⟫ = ⟪lam, r⟫ + a * ‖r‖ ^ 2 := by
    dsimp only [u]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- Proximal-envelope form (`0 < a`) of `augDualObj_eq_dualObj_sub_half_mul_norm_sq`:
`augDualObj θ₁ θ₂ A B c a lam =
  dualObj θ₁ θ₂ A B c u - ((1 / (2 * a) * ‖u - lam‖ ^ 2 : ℝ) : EReal)`. -/
theorem augDualObj_eq_dualObj_sub_div_norm_sq {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} (ha : 0 < a)
    {lam : Y} {xHat : X} {zHat : Z}
    (hx_top : θ₁ xHat ≠ ⊤) (hz_top : θ₂ zHat ≠ ⊤)
    (hmin : ∀ (x : X) (z : Z),
      augLagrangian θ₁ θ₂ A B c a xHat zHat lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    augDualObj θ₁ θ₂ A B c a lam =
      dualObj θ₁ θ₂ A B c (lam + a • (A xHat + B zHat - c)) -
        ((1 / (2 * a) * ‖(lam + a • (A xHat + B zHat - c)) - lam‖ ^ 2 : ℝ) : EReal) := by
  set r := A xHat + B zHat - c
  rw [augDualObj_eq_dualObj_sub_half_mul_norm_sq hθ₁ hθ₂ hconv₁ hconv₂ hx_top hz_top hmin]
  congr 2
  change a / 2 * ‖r‖ ^ 2 = 1 / (2 * a) * ‖(lam + a • r) - lam‖ ^ 2
  have hdiff : (lam + a • r) - lam = a • r := by abel
  have ha_ne : a ≠ 0 := ha.ne'
  rw [hdiff, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
  field_simp

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Finiteness (`≠ ⊥`) of `augDualObj` whenever a finite-valued primal minimizer exists. -/
theorem augDualObj_ne_bot_of_attainment {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} {lam : Y} {xHat : X} {zHat : Z}
    (hx_top : θ₁ xHat ≠ ⊤) (hz_top : θ₂ zHat ≠ ⊤)
    (hmin : ∀ (x : X) (z : Z),
      augLagrangian θ₁ θ₂ A B c a xHat zHat lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    augDualObj θ₁ θ₂ A B c a lam ≠ ⊥ := by
  have hx_bot : θ₁ xHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₁).1 xHat
  have hz_bot : θ₂ zHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1 zHat
  have haug_eq : augDualObj θ₁ θ₂ A B c a lam = augLagrangian θ₁ θ₂ A B c a xHat zHat lam :=
    le_antisymm (augDualObj_le_augLagrangian θ₁ θ₂ A B c a xHat zHat lam)
      (le_iInf fun x ↦ le_iInf fun z ↦ hmin x z)
  rw [haug_eq, augLagrangian_apply, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, ← EReal.coe_add]
  exact EReal.coe_ne_bot _

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Finiteness (`≠ ⊤`) of `augDualObj` whenever a finite-valued primal minimizer exists. -/
theorem augDualObj_ne_top_of_attainment {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} {lam : Y} {xHat : X} {zHat : Z}
    (hx_top : θ₁ xHat ≠ ⊤) (hz_top : θ₂ zHat ≠ ⊤)
    (hmin : ∀ (x : X) (z : Z),
      augLagrangian θ₁ θ₂ A B c a xHat zHat lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    augDualObj θ₁ θ₂ A B c a lam ≠ ⊤ := by
  have hx_bot : θ₁ xHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₁).1 xHat
  have hz_bot : θ₂ zHat ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1 zHat
  have haug_eq : augDualObj θ₁ θ₂ A B c a lam = augLagrangian θ₁ θ₂ A B c a xHat zHat lam :=
    le_antisymm (augDualObj_le_augLagrangian θ₁ θ₂ A B c a xHat zHat lam)
      (le_iInf fun x ↦ le_iInf fun z ↦ hmin x z)
  rw [haug_eq, augLagrangian_apply, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_add, ← EReal.coe_add]
  exact EReal.coe_ne_top _

/-- **Co-coercivity of the augmented-Lagrangian primal residual** under attainment: if `(x_a, z_a)`
minimizes `augLagrangian · · lam` for `lam = lam₁, lam₂`, then
`a * ‖r₁ - r₂‖ ^ 2 ≤ ⟪lam₂ - lam₁, r₁ - r₂⟫`. -/
theorem mul_norm_sub_sq_le_inner_of_attainment {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ}
    {lam₁ lam₂ : Y} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hx₁ : θ₁ x₁ ≠ ⊤) (hz₁ : θ₂ z₁ ≠ ⊤)
    (hmin₁ : ∀ x z, augLagrangian θ₁ θ₂ A B c a x₁ z₁ lam₁ ≤ augLagrangian θ₁ θ₂ A B c a x z lam₁)
    (hx₂ : θ₁ x₂ ≠ ⊤) (hz₂ : θ₂ z₂ ≠ ⊤)
    (hmin₂ : ∀ x z, augLagrangian θ₁ θ₂ A B c a x₂ z₂ lam₂ ≤ augLagrangian θ₁ θ₂ A B c a x z lam₂) :
    let r₁ := A x₁ + B z₁ - c
    let r₂ := A x₂ + B z₂ - c
    a * ‖r₁ - r₂‖ ^ 2 ≤ ⟪lam₂ - lam₁, r₁ - r₂⟫ := by
  intro r₁ r₂
  obtain ⟨hxsub₁, hzsub₁⟩ :=
    neg_adjoint_mem_subdifferential_of_isMin_augLagrangian hθ₁ hθ₂ hconv₁ hconv₂ hx₁ hz₁ hmin₁
  obtain ⟨hxsub₂, hzsub₂⟩ :=
    neg_adjoint_mem_subdifferential_of_isMin_augLagrangian hθ₁ hθ₂ hconv₁ hconv₂ hx₂ hz₂ hmin₂
  have hm₁ := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ X) hxsub₁ hxsub₂
  have hm₂ := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ Z) hzsub₁ hzsub₂
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right, inner_neg_right,
    A.adjoint_inner_right, A.adjoint_inner_right] at hm₁
  rw [innerₗ_apply_apply, innerₗ_apply_apply, inner_neg_right, inner_neg_right,
    B.adjoint_inner_right, B.adjoint_inner_right] at hm₂
  set u₁ := lam₁ + a • r₁
  set u₂ := lam₂ + a • r₂
  have hsum : 0 ≤ ⟪r₁ - r₂, u₂ - u₁⟫ := by
    have hr_diff : r₁ - r₂ = -(A (x₂ - x₁) + B (z₂ - z₁)) := by
      dsimp only [r₁, r₂]; simp only [map_sub]; abel
    rw [hr_diff, inner_neg_left, inner_add_left, inner_sub_right, inner_sub_right]
    linarith
  have hu_diff : u₂ - u₁ = (lam₂ - lam₁) - a • (r₁ - r₂) := by
    dsimp only [u₁, u₂]; module
  rw [hu_diff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (lam₂ - lam₁) (r₁ - r₂)] at hsum
  linarith

/-- `(1 / a)`-Lipschitz continuity of the negated residual `lam ↦ -(A (x_a lam) + B (z_a lam) - c)`
for `0 < a`. -/
theorem norm_neg_residual_sub_le_of_attainment {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} (ha : 0 < a)
    {lam₁ lam₂ : Y} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hx₁ : θ₁ x₁ ≠ ⊤) (hz₁ : θ₂ z₁ ≠ ⊤)
    (hmin₁ : ∀ x z, augLagrangian θ₁ θ₂ A B c a x₁ z₁ lam₁ ≤ augLagrangian θ₁ θ₂ A B c a x z lam₁)
    (hx₂ : θ₁ x₂ ≠ ⊤) (hz₂ : θ₂ z₂ ≠ ⊤)
    (hmin₂ : ∀ x z, augLagrangian θ₁ θ₂ A B c a x₂ z₂ lam₂ ≤ augLagrangian θ₁ θ₂ A B c a x z lam₂) :
    let r₁ := A x₁ + B z₁ - c
    let r₂ := A x₂ + B z₂ - c
    ‖(-r₁) - (-r₂)‖ ≤ (1 / a) * ‖lam₁ - lam₂‖ := by
  intro r₁ r₂
  have hco := mul_norm_sub_sq_le_inner_of_attainment hθ₁ hθ₂ hconv₁ hconv₂
    hx₁ hz₁ hmin₁ hx₂ hz₂ hmin₂
  change a * ‖r₁ - r₂‖ ^ 2 ≤ ⟪lam₂ - lam₁, r₁ - r₂⟫ at hco
  have hcs : a * ‖r₁ - r₂‖ ^ 2 ≤ ‖lam₁ - lam₂‖ * ‖r₁ - r₂‖ := by
    refine hco.trans ((real_inner_le_norm (lam₂ - lam₁) (r₁ - r₂)).trans_eq ?_)
    rw [norm_sub_rev lam₂ lam₁]
  rw [show (-r₁) - (-r₂) = -(r₁ - r₂) by abel, norm_neg]
  by_cases hr0 : ‖r₁ - r₂‖ = 0
  · rw [hr0]; positivity
  · have hr_pos : 0 < ‖r₁ - r₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    have hmul : a * ‖r₁ - r₂‖ ≤ ‖lam₁ - lam₂‖ :=
      le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hcs) hr_pos
    rwa [one_div, le_inv_mul_iff₀ ha]

omit [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y] in
/-- Convexity of `lam ↦ -(augDualObj θ₁ θ₂ A B c a lam).toReal` under attainment. -/
theorem convexOn_neg_toReal_augDualObj_of_attainment {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ}
    {x_a : Y → X} {z_a : Y → Z}
    (hx_top : ∀ lam, θ₁ (x_a lam) ≠ ⊤) (hz_top : ∀ lam, θ₂ (z_a lam) ≠ ⊤)
    (hmin : ∀ lam x z,
      augLagrangian θ₁ θ₂ A B c a (x_a lam) (z_a lam) lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    ConvexOn ℝ univ (fun lam : Y ↦ -(augDualObj θ₁ θ₂ A B c a lam).toReal) := by
  have hx_bot : ∀ x, θ₁ x ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₁).1
  have hz_bot : ∀ z, θ₂ z ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1
  have hval : ∀ lam : Y, (augDualObj θ₁ θ₂ A B c a lam).toReal =
      (θ₁ (x_a lam)).toReal + (θ₂ (z_a lam)).toReal +
        (⟪lam, A (x_a lam) + B (z_a lam) - c⟫ + a / 2 * ‖A (x_a lam) + B (z_a lam) - c‖ ^ 2) :=
    fun lam ↦ by
      have haug_eq : augDualObj θ₁ θ₂ A B c a lam =
          augLagrangian θ₁ θ₂ A B c a (x_a lam) (z_a lam) lam :=
        le_antisymm (augDualObj_le_augLagrangian θ₁ θ₂ A B c a (x_a lam) (z_a lam) lam)
          (le_iInf fun x ↦ le_iInf fun z ↦ hmin lam x z)
      rw [haug_eq, augLagrangian_apply]
      conv_lhs =>
        rw [← EReal.coe_toReal (hx_top lam) (hx_bot _), ← EReal.coe_toReal (hz_top lam) (hz_bot _)]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
  have hle_any : ∀ (lam : Y) (x : X) (z : Z), θ₁ x ≠ ⊤ → θ₂ z ≠ ⊤ →
      (augDualObj θ₁ θ₂ A B c a lam).toReal ≤
        (θ₁ x).toReal + (θ₂ z).toReal +
          (⟪lam, A x + B z - c⟫ + a / 2 * ‖A x + B z - c‖ ^ 2) := fun lam x z hxt hzt ↦ by
    have hm := hmin lam x z
    rw [augLagrangian_apply, augLagrangian_apply] at hm
    conv at hm =>
      lhs; rw [← EReal.coe_toReal (hx_top lam) (hx_bot _),
        ← EReal.coe_toReal (hz_top lam) (hz_bot _)]
    conv at hm =>
      rhs; rw [← EReal.coe_toReal hxt (hx_bot _), ← EReal.coe_toReal hzt (hz_bot _)]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hm
    rw [hval lam]; exact hm
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  set lam := s • lam₁ + t • lam₂
  have hb₁ := hle_any lam₁ (x_a lam) (z_a lam) (hx_top lam) (hz_top lam)
  have hb₂ := hle_any lam₂ (x_a lam) (z_a lam) (hx_top lam) (hz_top lam)
  have hcomb : s * ⟪lam₁, A (x_a lam) + B (z_a lam) - c⟫ +
      t * ⟪lam₂, A (x_a lam) + B (z_a lam) - c⟫ =
      ⟪lam, A (x_a lam) + B (z_a lam) - c⟫ := by
    dsimp only [lam]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  set C := (θ₁ (x_a lam)).toReal + (θ₂ (z_a lam)).toReal +
    a / 2 * ‖A (x_a lam) + B (z_a lam) - c‖ ^ 2
  have hb₁_C : (augDualObj θ₁ θ₂ A B c a lam₁).toReal ≤
      C + ⟪lam₁, A (x_a lam) + B (z_a lam) - c⟫ := by dsimp only [C]; linarith
  have hb₂_C : (augDualObj θ₁ θ₂ A B c a lam₂).toReal ≤
      C + ⟪lam₂, A (x_a lam) + B (z_a lam) - c⟫ := by dsimp only [C]; linarith
  have hv_C : (augDualObj θ₁ θ₂ A B c a lam).toReal =
      C + ⟪lam, A (x_a lam) + B (z_a lam) - c⟫ := by rw [hval lam]; dsimp only [C]; ring
  have hs₁ := mul_le_mul_of_nonneg_left hb₁_C hs
  have ht₂ := mul_le_mul_of_nonneg_left hb₂_C ht
  have hC : s * C + t * C = C := by linear_combination C * hst
  linarith

/-- Exact Fréchet derivative `innerSL ℝ (-(A (x_a lam) + B (z_a lam) - c))` of
`lam ↦ -(augDualObj θ₁ θ₂ A B c a lam).toReal` (`0 < a`). -/
theorem hasFDerivAt_neg_toReal_augDualObj_of_attainment {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} (ha : 0 < a)
    {x_a : Y → X} {z_a : Y → Z}
    (hx_top : ∀ lam, θ₁ (x_a lam) ≠ ⊤) (hz_top : ∀ lam, θ₂ (z_a lam) ≠ ⊤)
    (hmin : ∀ lam x z,
      augLagrangian θ₁ θ₂ A B c a (x_a lam) (z_a lam) lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam)
    (lam : Y) :
    HasFDerivAt (fun u : Y ↦ -(augDualObj θ₁ θ₂ A B c a u).toReal)
      (innerSL ℝ (-(A (x_a lam) + B (z_a lam) - c))) lam := by
  set F : Y → ℝ := fun u ↦ -(augDualObj θ₁ θ₂ A B c a u).toReal
  set g : Y → Y := fun u ↦ -(A (x_a u) + B (z_a u) - c)
  have hx_bot : ∀ x, θ₁ x ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₁).1
  have hz_bot : ∀ z, θ₂ z ≠ ⊥ := (TauCeti.isProper_iff.mp hθ₂).1
  have hval : ∀ u : Y, (augDualObj θ₁ θ₂ A B c a u).toReal =
      (θ₁ (x_a u)).toReal + (θ₂ (z_a u)).toReal +
        (⟪u, A (x_a u) + B (z_a u) - c⟫ + a / 2 * ‖A (x_a u) + B (z_a u) - c‖ ^ 2) := fun u ↦ by
    have haug_eq : augDualObj θ₁ θ₂ A B c a u =
        augLagrangian θ₁ θ₂ A B c a (x_a u) (z_a u) u :=
      le_antisymm (augDualObj_le_augLagrangian θ₁ θ₂ A B c a (x_a u) (z_a u) u)
        (le_iInf fun x ↦ le_iInf fun z ↦ hmin u x z)
    rw [haug_eq, augLagrangian_apply]
    conv_lhs =>
      rw [← EReal.coe_toReal (hx_top u) (hx_bot _), ← EReal.coe_toReal (hz_top u) (hz_bot _)]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
  have hsubgrad : ∀ u w : Y, F u + ⟪g u, w - u⟫ ≤ F w := fun u w ↦ by
    have hm := hmin w (x_a u) (z_a u)
    rw [augLagrangian_apply, augLagrangian_apply] at hm
    conv at hm =>
      lhs; rw [← EReal.coe_toReal (hx_top w) (hx_bot _), ← EReal.coe_toReal (hz_top w) (hz_bot _)]
    conv at hm =>
      rhs; rw [← EReal.coe_toReal (hx_top u) (hx_bot _), ← EReal.coe_toReal (hz_top u) (hz_bot _)]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hm
    dsimp only [F, g]
    rw [hval u, hval w, inner_neg_left]
    have hin : ⟪w, A (x_a u) + B (z_a u) - c⟫ - ⟪u, A (x_a u) + B (z_a u) - c⟫ =
        ⟪A (x_a u) + B (z_a u) - c, w - u⟫ := by
      rw [← inner_sub_left, real_inner_comm]
    linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Y) (mul_pos ha hε)] with v hv
  have hv_le : ‖v‖ ≤ a * ε := by simpa [dist_zero_right] using (Metric.mem_ball.1 hv).le
  have hlow : 0 ≤ F (lam + v) - F lam - (innerSL ℝ (g lam)) v := by
    have hs := hsubgrad lam (lam + v)
    rw [add_sub_cancel_left] at hs; rw [innerSL_apply_apply]; linarith
  have hhigh : F (lam + v) - F lam - (innerSL ℝ (g lam)) v ≤ (1 / a) * ‖v‖ ^ 2 := by
    have hs := hsubgrad (lam + v) lam
    rw [show lam - (lam + v) = -v by abel, inner_neg_right] at hs
    have hdiff_le : F (lam + v) - F lam - ⟪g lam, v⟫ ≤ ⟪g (lam + v) - g lam, v⟫ := by
      rw [inner_sub_left]; linarith
    have hlip := norm_neg_residual_sub_le_of_attainment hθ₁ hθ₂ hconv₁ hconv₂ ha
      (hx_top (lam + v)) (hz_top (lam + v)) (hmin (lam + v)) (hx_top lam) (hz_top lam) (hmin lam)
    change ‖g (lam + v) - g lam‖ ≤ (1 / a) * ‖(lam + v) - lam‖ at hlip
    rw [add_sub_cancel_left] at hlip
    rw [innerSL_apply_apply]
    calc F (lam + v) - F lam - ⟪g lam, v⟫
        ≤ ⟪g (lam + v) - g lam, v⟫ := hdiff_le
      _ ≤ ‖g (lam + v) - g lam‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ((1 / a) * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = (1 / a) * ‖v‖ ^ 2 := by ring
  rw [Real.norm_of_nonneg hlow]
  calc F (lam + v) - F lam - (innerSL ℝ (g lam)) v
      ≤ (1 / a) * ‖v‖ ^ 2 := hhigh
    _ = ((1 / a) * ‖v‖) * ‖v‖ := by ring
    _ ≤ ε * ‖v‖ := by
        gcongr
        rw [one_div, inv_mul_le_iff₀ ha]
        exact hv_le

/-- **Global `(1 / a)`-smoothness (`TauCeti.HasLipschitzGrad`) of `-(augDualObj ·).toReal`** under
primal attainment (`0 < a`). -/
theorem hasLipschitzGrad_neg_toReal_augDualObj_of_attainment {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} (ha : 0 < a)
    {x_a : Y → X} {z_a : Y → Z}
    (hx_top : ∀ lam, θ₁ (x_a lam) ≠ ⊤) (hz_top : ∀ lam, θ₂ (z_a lam) ≠ ⊤)
    (hmin : ∀ lam x z,
      augLagrangian θ₁ θ₂ A B c a (x_a lam) (z_a lam) lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    TauCeti.HasLipschitzGrad (1 / a)
      (fun lam : Y ↦ -(augDualObj θ₁ θ₂ A B c a lam).toReal)
      (fun lam : Y ↦ -(A (x_a lam) + B (z_a lam) - c)) :=
  ⟨by positivity,
    hasFDerivAt_neg_toReal_augDualObj_of_attainment hθ₁ hθ₂ hconv₁ hconv₂ ha hx_top hz_top hmin,
    fun lam₁ lam₂ ↦ norm_neg_residual_sub_le_of_attainment hθ₁ hθ₂ hconv₁ hconv₂ ha
      (hx_top lam₁) (hz_top lam₁) (hmin lam₁) (hx_top lam₂) (hz_top lam₂) (hmin lam₂)⟩

/-- **Optimal-set equivalence between `dualObj` and `augDualObj`** (`0 < a`): at any multiplier
`lam : Y` where `(xHat, zHat)` attains `augDualObj`, `dualObj θ₁ θ₂ A B c lam` equals the KKT
optimal value `(DStar : EReal)` iff `(augDualObj θ₁ θ₂ A B c a lam).toReal = DStar`. -/
theorem dualObj_eq_iff_toReal_augDualObj_eq {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} (ha : 0 < a)
    {xStar : X} {zStar : Z} {lamStar : Y} (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar)
    {lam : Y} {xHat : X} {zHat : Z} (hx_top : θ₁ xHat ≠ ⊤) (hz_top : θ₂ zHat ≠ ⊤)
    (hmin : ∀ x z,
      augLagrangian θ₁ θ₂ A B c a xHat zHat lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    let DStar := (dualObj θ₁ θ₂ A B c lamStar).toReal
    dualObj θ₁ θ₂ A B c lam = (DStar : EReal) ↔
      (augDualObj θ₁ θ₂ A B c a lam).toReal = DStar := by
  intro DStar
  have hD_coe : (DStar : EReal) = dualObj θ₁ θ₂ A B c lamStar :=
    EReal.coe_toReal hkkt.dualObj_ne_top hkkt.dualObj_ne_bot
  have haug_nb := augDualObj_ne_bot_of_attainment hθ₁ hθ₂ hx_top hz_top hmin
  have haug_nt := augDualObj_ne_top_of_attainment hθ₁ hθ₂ hx_top hz_top hmin
  refine ⟨fun hd ↦ ?_, fun haug ↦ ?_⟩
  · have hle1 : (DStar : EReal) ≤ augDualObj θ₁ θ₂ A B c a lam :=
      hd ▸ dualObj_le_augDualObj θ₁ θ₂ A B c ha.le lam
    have hle2 : augDualObj θ₁ θ₂ A B c a lam ≤ (DStar : EReal) :=
      hD_coe.symm ▸ hkkt.augDualObj_le a lam
    have heq := le_antisymm hle2 hle1
    rw [heq, EReal.toReal_coe]
  · set r := A xHat + B zHat - c
    set u := lam + a • r
    obtain ⟨hsub_x, hsub_z⟩ :=
      neg_adjoint_mem_subdifferential_of_isMin_augLagrangian
        hθ₁ hθ₂ hconv₁ hconv₂ hx_top hz_top hmin
    obtain ⟨-, hdu_nb, hdu_nt⟩ := dualObj_eq_of_mem_subdifferential (c := c) hsub_x hsub_z
    have hme := augDualObj_eq_dualObj_sub_half_mul_norm_sq hθ₁ hθ₂ hconv₁ hconv₂ hx_top hz_top hmin
    change augDualObj θ₁ θ₂ A B c a lam =
      dualObj θ₁ θ₂ A B c u - ((a / 2 * ‖r‖ ^ 2 : ℝ) : EReal) at hme
    have hdu_le : (dualObj θ₁ θ₂ A B c u).toReal ≤ DStar := by
      have h1 := hkkt.dualObj_le u
      rw [← hD_coe, ← EReal.coe_toReal hdu_nt hdu_nb, EReal.coe_le_coe_iff] at h1
      exact h1
    have hme_real : (augDualObj θ₁ θ₂ A B c a lam).toReal =
        (dualObj θ₁ θ₂ A B c u).toReal - a / 2 * ‖r‖ ^ 2 := by
      rw [← EReal.coe_toReal haug_nt haug_nb, ← EReal.coe_toReal hdu_nt hdu_nb,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hme
      exact hme
    have hsq0 : ‖r‖ ^ 2 ≤ 0 := by
      have hpos : 0 < a / 2 := half_pos ha
      nlinarith
    have hr0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have hu_eq : u = lam := by dsimp only [u]; rw [hr0, smul_zero, add_zero]
    rw [hu_eq, hr0, norm_zero] at hme
    have hme0 : augDualObj θ₁ θ₂ A B c a lam = dualObj θ₁ θ₂ A B c lam := by
      simpa using hme
    rw [← hme0, ← EReal.coe_toReal haug_nt haug_nb, haug]

/-- **Stationarity-optimality equivalence for `augDualObj`** (`0 < a`): the attaining primal
residual `r := A xHat + B zHat - c` vanishes iff `(augDualObj θ₁ θ₂ A B c a lam).toReal = DStar`. -/
theorem residual_eq_zero_iff_toReal_augDualObj_eq {θ₁ : X → EReal} {θ₂ : Z → EReal}
    (hθ₁ : TauCeti.IsProper θ₁) (hθ₂ : TauCeti.IsProper θ₂)
    (hconv₁ : Convex ℝ {p : X × ℝ | θ₁ p.1 ≤ (p.2 : EReal)})
    (hconv₂ : Convex ℝ {p : Z × ℝ | θ₂ p.1 ≤ (p.2 : EReal)})
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y} {a : ℝ} (ha : 0 < a)
    {xStar : X} {zStar : Z} {lamStar : Y} (hkkt : IsKKT θ₁ θ₂ A B c xStar zStar lamStar)
    {lam : Y} {xHat : X} {zHat : Z} (hx_top : θ₁ xHat ≠ ⊤) (hz_top : θ₂ zHat ≠ ⊤)
    (hmin : ∀ x z,
      augLagrangian θ₁ θ₂ A B c a xHat zHat lam ≤ augLagrangian θ₁ θ₂ A B c a x z lam) :
    let DStar := (dualObj θ₁ θ₂ A B c lamStar).toReal
    A xHat + B zHat - c = 0 ↔ (augDualObj θ₁ θ₂ A B c a lam).toReal = DStar := by
  intro DStar
  have hD_coe : (DStar : EReal) = dualObj θ₁ θ₂ A B c lamStar :=
    EReal.coe_toReal hkkt.dualObj_ne_top hkkt.dualObj_ne_bot
  have haug_nb := augDualObj_ne_bot_of_attainment hθ₁ hθ₂ hx_top hz_top hmin
  have haug_nt := augDualObj_ne_top_of_attainment hθ₁ hθ₂ hx_top hz_top hmin
  set r := A xHat + B zHat - c
  set u := lam + a • r
  obtain ⟨hsub_x, hsub_z⟩ :=
    neg_adjoint_mem_subdifferential_of_isMin_augLagrangian hθ₁ hθ₂ hconv₁ hconv₂ hx_top hz_top hmin
  obtain ⟨-, hdu_nb, hdu_nt⟩ := dualObj_eq_of_mem_subdifferential (c := c) hsub_x hsub_z
  have hme := augDualObj_eq_dualObj_sub_half_mul_norm_sq hθ₁ hθ₂ hconv₁ hconv₂ hx_top hz_top hmin
  change augDualObj θ₁ θ₂ A B c a lam =
    dualObj θ₁ θ₂ A B c u - ((a / 2 * ‖r‖ ^ 2 : ℝ) : EReal) at hme
  refine ⟨fun hr0 ↦ ?_, fun haug ↦ ?_⟩
  · have hu_eq : lam + a • (A xHat + B zHat - c) = lam := by
      change u = lam; dsimp only [u]; rw [hr0, smul_zero, add_zero]
    have hfeas : A xHat + B zHat = c := sub_eq_zero.mp hr0
    rw [hu_eq] at hsub_x hsub_z
    have hkkt_lam : IsKKT θ₁ θ₂ A B c xHat zHat lam := ⟨hfeas, hsub_x, hsub_z⟩
    have hd_eq : dualObj θ₁ θ₂ A B c lam = dualObj θ₁ θ₂ A B c lamStar :=
      le_antisymm (hkkt.dualObj_le lam) (hkkt_lam.dualObj_le lamStar)
    exact (dualObj_eq_iff_toReal_augDualObj_eq hθ₁ hθ₂ hconv₁ hconv₂ ha hkkt hx_top hz_top hmin).mp
      (hd_eq.trans hD_coe.symm)
  · have hdu_le : (dualObj θ₁ θ₂ A B c u).toReal ≤ DStar := by
      have h1 := hkkt.dualObj_le u
      rw [← hD_coe, ← EReal.coe_toReal hdu_nt hdu_nb, EReal.coe_le_coe_iff] at h1
      exact h1
    have hme_real : (augDualObj θ₁ θ₂ A B c a lam).toReal =
        (dualObj θ₁ θ₂ A B c u).toReal - a / 2 * ‖r‖ ^ 2 := by
      rw [← EReal.coe_toReal haug_nt haug_nb, ← EReal.coe_toReal hdu_nt hdu_nb,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hme
      exact hme
    have hsq0 : ‖r‖ ^ 2 ≤ 0 := by
      have hpos : 0 < a / 2 := half_pos ha
      nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

end AugmentedDualSmoothness

end Optimization.ADMM

end
