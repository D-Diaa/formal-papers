/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.HilbertComplex.Subcomplex

/-!
# Arnold–Li Generalized Canonical Projection

Formalizes the construction of the Arnold–Li generalized canonical projection
`Π_h : graphL2 d →L[ℝ] graphL2 d` for a closed densely defined operator `d` satisfying a Poincaré
bound, a conforming discrete subcomplex step `(V₀, V₁)`, and a bounded cochain projection step
`(π₀, π₁)`.

## Main declarations

* `PaperLib.FiniteElement.HilbertComplex.canonicalProjL`: definition
  `Π_h w = P_{𝔷_h} w + R_{k,h}(P_{𝔅_h} (d w))`.
* `PaperLib.FiniteElement.HilbertComplex.graphFstL_canonicalProjL`,
  `graphApplyL_canonicalProjL`, `graphFstL_canonicalProjL_mem`,
  `projDiscreteCocycleL_canonicalProjL`.
* `PaperLib.FiniteElement.HilbertComplex.inner_graphApplyL_canonicalProjL`,
  `canonicalProjL_unique`, `canonicalProjL_of_mem`, `canonicalProjL_idem`.
* `PaperLib.FiniteElement.HilbertComplex.norm_canonicalProjL_le`,
  `norm_graphFstL_sub_canonicalProjL_le`, `abs_inner_sub_canonicalProjL_le_detailed`,
  `abs_inner_sub_canonicalProjL_le`.
-/

public section

noncomputable section

open LinearPMap
open scoped InnerProductSpace LinearPMap

namespace PaperLib.FiniteElement.HilbertComplex

/-! ### Arnold–Li Generalized Canonical Projection -/

section GeneralizedCanonicalProj
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
  {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁} {c_P : ℝ}
  (hcl : d.IsClosed) (hp : HasPoincareBound d c_P)
  (hstep : IsDiscreteSubcomplexStep d V₀ V₁) (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁)
include hcl hp hstep hπ

/-- **Arnold–Li generalized canonical projection** $\Pi_h \colon V^k \to V^k$ landing in $V^k_h$,
defined by $\Pi_h w = P_{\mathfrak{Z}^k_h} w + R_{k, h}(P_{\mathfrak{B}^{k+1}_h} d^k w)$. -/
@[expose] def canonicalProjL : graphL2 d →L[ℝ] graphL2 d :=
  let PZ := projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom
  let hker (u : graphL2 d) : d ⟨PZ (graphFstL d u),
      ker_le_domain (projDiscreteCocycleL_mem d V₀ hcl hstep.isClosed_dom (graphFstL d u)).1⟩ = 0 :=
    coe_mem_ker_iff.mp (projDiscreteCocycleL_mem d V₀ hcl hstep.isClosed_dom (graphFstL d u)).1
  let termZ : graphL2 d →L[ℝ] graphL2 d := LinearMap.mkContinuous
    { toFun := fun w ↦ mkGraphL2 d ⟨PZ (graphFstL d w),
        ker_le_domain (projDiscreteCocycleL_mem d V₀ hcl hstep.isClosed_dom (graphFstL d w)).1⟩
      map_add' := fun u v ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
        (by change PZ (graphFstL d (u + v)) = PZ (graphFstL d u) + PZ (graphFstL d v)
            rw [_root_.map_add, _root_.map_add])
        (by change d _ = d _ + d _; rw [hker, hker, hker, add_zero])))
      map_smul' := fun c u ↦ Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
        (by change PZ (graphFstL d (c • u)) = c • PZ (graphFstL d u)
            rw [_root_.map_smul, _root_.map_smul])
        (by change d _ = c • d _; rw [hker, hker, smul_zero]))) } 1 fun w ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖mkGraphL2 d ⟨PZ (graphFstL d w), _⟩‖ ^ 2 ≤ ‖w‖ ^ 2
    rw [graphL2_norm_sq, graphFstL_mkGraphL2, graphApplyL_mkGraphL2, hker, norm_zero,
      zero_pow two_ne_zero, add_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((norm_projSubspaceL_le _ _ _).trans (norm_graphFstL_le w))
  let hB_cl := isClosed_discreteExactSubmodule hcl hp hstep hπ
  termZ + (discretePoincareLiftL hcl hp hstep hπ).comp
    (((projDiscreteExactL d V₀ hB_cl).comp (graphApplyL d)).codRestrict
      (discreteExactSubmodule d V₀) fun w ↦ projDiscreteExactL_mem d V₀ hB_cl (graphApplyL d w))

/-- First-coordinate formula for `canonicalProjL`. -/
theorem graphFstL_canonicalProjL (w : graphL2 d) : graphFstL d (canonicalProjL hcl hp hstep hπ w) =
    projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w) +
      graphFstL d (discretePoincareLiftL hcl hp hstep hπ
        ⟨projDiscreteExactL d V₀ (isClosed_discreteExactSubmodule hcl hp hstep hπ)
          (graphApplyL d w), projDiscreteExactL_mem _ _ _ _⟩) := rfl

/-- Discrete exact-range commuting: `d (Π_h w) = P_{B_h} (d w)`. -/
@[grind =] theorem graphApplyL_canonicalProjL (w : graphL2 d) :
    graphApplyL d (canonicalProjL hcl hp hstep hπ w) =
      projDiscreteExactL d V₀ (isClosed_discreteExactSubmodule hcl hp hstep hπ)
        (graphApplyL d w) := by
  have h1 : graphApplyL d (canonicalProjL hcl hp hstep hπ w) =
      d ⟨projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w),
        ker_le_domain (projDiscreteCocycleL_mem d V₀ hcl hstep.isClosed_dom _).1⟩ +
      graphApplyL d (discretePoincareLiftL hcl hp hstep hπ
        ⟨projDiscreteExactL d V₀ (isClosed_discreteExactSubmodule hcl hp hstep hπ)
          (graphApplyL d w), projDiscreteExactL_mem _ _ _ _⟩) := rfl
  rw [h1, coe_mem_ker_iff.mp (projDiscreteCocycleL_mem d V₀ hcl hstep.isClosed_dom _).1, zero_add,
    graphApplyL_discretePoincareLiftL]

/-- `canonicalProjL` lands in `V₀`. -/
lemma graphFstL_canonicalProjL_mem (w : graphL2 d) :
    graphFstL d (canonicalProjL hcl hp hstep hπ w) ∈ V₀ := by
  rw [graphFstL_canonicalProjL]
  exact V₀.add_mem (projDiscreteCocycleL_mem _ _ _ _ _).2
    (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ _).2

/-- Cocycle-projection invariance: `P_{Z_h}(Π_h w) = P_{Z_h} w`. -/
theorem projDiscreteCocycleL_canonicalProjL (w : graphL2 d) :
    projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom
        (graphFstL d (canonicalProjL hcl hp hstep hπ w)) =
      projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w) := by
  have : CompleteSpace (discreteCocycleSubmodule d V₀) :=
    (isClosed_discreteCocycleSubmodule hcl hstep.isClosed_dom).completeSpace_coe
  rw [graphFstL_canonicalProjL, _root_.map_add,
    show projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom
      (projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w)) =
      projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w) from
      projSubspaceL_of_mem _ _ (projDiscreteCocycleL_mem _ _ _ _ _),
    show projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom
      (graphFstL d (discretePoincareLiftL hcl hp hstep hπ _)) = 0 from
      projSubspaceL_eq_zero_of_mem_orthogonal _
        (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ _).1, add_zero]

/-- Variational differential orthogonality: `⟪d(Π_h w), d v_h⟫ = ⟪d w, d v_h⟫` for `v_h ∈ V₀`. -/
theorem inner_graphApplyL_canonicalProjL (w : graphL2 d) {v_h : W₀} (hv : v_h ∈ V₀) :
    ⟪graphApplyL d (canonicalProjL hcl hp hstep hπ w), d ⟨v_h, hstep.le_domain hv⟩⟫_ℝ =
      ⟪graphApplyL d w, d ⟨v_h, hstep.le_domain hv⟩⟫_ℝ := by
  rw [graphApplyL_canonicalProjL]
  have horth := (Submodule.mem_orthogonal _ _).mp
    (sub_projSubspaceL_mem_orthogonal (discreteExactSubmodule d V₀)
      (isClosed_discreteExactSubmodule hcl hp hstep hπ) (graphApplyL d w))
    (d ⟨v_h, hstep.le_domain hv⟩) (mem_discreteExactSubmodule.mpr ⟨_, hv, rfl⟩)
  rw [real_inner_comm, inner_sub_left, sub_eq_zero] at horth; exact horth.symm

/-- Unique variational characterization of `canonicalProjL`. -/
theorem canonicalProjL_unique {w u : graphL2 d} (huV : graphFstL d u ∈ V₀)
    (huZ : projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d u) =
      projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w))
    (huD : ∀ (v_h : W₀) (hv : v_h ∈ V₀), ⟪graphApplyL d u, d ⟨v_h, hstep.le_domain hv⟩⟫_ℝ =
      ⟪graphApplyL d w, d ⟨v_h, hstep.le_domain hv⟩⟫_ℝ) :
    u = canonicalProjL hcl hp hstep hπ w := by
  have hB_cl := isClosed_discreteExactSubmodule hcl hp hstep hπ
  have : CompleteSpace (discreteExactSubmodule d V₀) := hB_cl.completeSpace_coe
  have hdu : graphApplyL d u = projDiscreteExactL d V₀ hB_cl (graphApplyL d w) :=
    (Submodule.eq_starProjection_of_mem_orthogonal (K := discreteExactSubmodule d V₀)
      (mem_discreteExactSubmodule.mpr ⟨⟨graphFstL d u, graphFstL_mem_domain u⟩, huV,
        graphApplyL_eq_apply u⟩)
      ((Submodule.mem_orthogonal _ _).mpr fun b hb ↦ by
        obtain ⟨x, hxV, rfl⟩ := mem_discreteExactSubmodule.mp hb
        rw [real_inner_comm, inner_sub_left, huD (x : W₀) hxV, sub_self])).symm
  have hu_co_dom : projDiscreteCoexactL d V₀ hstep.isClosed_dom (graphFstL d u) ∈ d.domain :=
    hstep.le_domain (projDiscreteCoexactL_mem d V₀ hstep.isClosed_dom _).2
  have hu_co_d : d ⟨projDiscreteCoexactL d V₀ hstep.isClosed_dom (graphFstL d u), hu_co_dom⟩ =
      projDiscreteExactL d V₀ hB_cl (graphApplyL d w) := by
    have h1 := congrArg (fun z : d.domain ↦ d z) (show (⟨graphFstL d u, graphFstL_mem_domain u⟩ :
        d.domain) = ⟨_, hstep.le_domain (projDiscreteCocycleL_mem d V₀ hcl hstep.isClosed_dom
          (graphFstL d u)).2⟩ + ⟨_, hu_co_dom⟩ from
      Subtype.ext (eq_projDiscreteCocycleL_add_projDiscreteCoexactL hcl hstep.isClosed_dom huV))
    rw [graphApplyL_eq_apply, d.map_add, coe_mem_ker_iff.mp
      (projDiscreteCocycleL_mem d V₀ hcl hstep.isClosed_dom _).1, zero_add] at h1
    exact h1.symm.trans hdu
  have hlift := eq_discretePoincareLiftL_of_mem_discreteCoexact hcl hp hstep hπ
    (y := ⟨projDiscreteExactL d V₀ hB_cl (graphApplyL d w), projDiscreteExactL_mem _ _ _ _⟩)
    (u := mkGraphL2 d ⟨projDiscreteCoexactL d V₀ hstep.isClosed_dom (graphFstL d u), hu_co_dom⟩)
    (projDiscreteCoexactL_mem d V₀ hstep.isClosed_dom _) hu_co_d
  have hfst : graphFstL d u = graphFstL d (canonicalProjL hcl hp hstep hπ w) := by
    rw [graphFstL_canonicalProjL, ← huZ, ← congrArg (graphFstL d) hlift, graphFstL_mkGraphL2]
    exact eq_projDiscreteCocycleL_add_projDiscreteCoexactL hcl hstep.isClosed_dom huV
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext hfst ?_))
  change graphApplyL d u = graphApplyL d (canonicalProjL hcl hp hstep hπ w)
  rw [hdu, graphApplyL_canonicalProjL]

/-- Projection property on the discrete subspace: `Π_h v_h = v_h`. -/
theorem canonicalProjL_of_mem {w : graphL2 d} (hw : graphFstL d w ∈ V₀) :
    canonicalProjL hcl hp hstep hπ w = w :=
  (canonicalProjL_unique hcl hp hstep hπ hw rfl fun _ _ ↦ rfl).symm

/-- Idempotence `Π_h (Π_h w) = Π_h w`. -/
@[simp] theorem canonicalProjL_idem (w : graphL2 d) :
    canonicalProjL hcl hp hstep hπ (canonicalProjL hcl hp hstep hπ w) =
      canonicalProjL hcl hp hstep hπ w :=
  canonicalProjL_of_mem hcl hp hstep hπ (graphFstL_canonicalProjL_mem hcl hp hstep hπ w)

/-- Uniform $V$-norm boundedness of `canonicalProjL`. -/
theorem norm_canonicalProjL_le (w : graphL2 d) :
    ‖canonicalProjL hcl hp hstep hπ w‖ ≤ Real.sqrt (1 + c_P ^ 2 * ‖π₀‖ ^ 2) * ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [graphL2_norm_sq, graphFstL_canonicalProjL, graphApplyL_canonicalProjL, mul_pow,
    Real.sq_sqrt (by positivity), graphL2_norm_sq]
  set pZ := projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w)
  set yB : discreteExactSubmodule d V₀ :=
    ⟨projDiscreteExactL d V₀ (isClosed_discreteExactSubmodule hcl hp hstep hπ) (graphApplyL d w),
      projDiscreteExactL_mem _ _ _ _⟩
  set zR := graphFstL d (discretePoincareLiftL hcl hp hstep hπ yB)
  have hsum : ‖pZ + zR‖ ^ 2 = ‖pZ‖ ^ 2 + ‖zR‖ ^ 2 := by
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero pZ zR
      ((Submodule.mem_orthogonal _ _).mp (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ yB).1
        _ (projDiscreteCocycleL_mem _ _ _ _ _))
  have h1 : ‖pZ‖ ^ 2 ≤ ‖graphFstL d w‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_projSubspaceL_le _ _ _)
  have h2 : ‖(yB : W₁)‖ ^ 2 ≤ ‖graphApplyL d w‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_projSubspaceL_le _ _ _)
  have h3 : ‖zR‖ ^ 2 ≤ (c_P * ‖π₀‖ * ‖(yB : W₁)‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hp.pos.le (norm_nonneg _))
      (norm_nonneg _))).mpr (norm_graphFstL_discretePoincareLiftL_le hcl hp hstep hπ yB)
  change ‖pZ + zR‖ ^ 2 + ‖(yB : W₁)‖ ^ 2 ≤ _
  rw [hsum]
  have h_le : ‖(yB : W₁)‖ ^ 2 * (1 + c_P ^ 2 * ‖π₀‖ ^ 2) ≤
      ‖graphApplyL d w‖ ^ 2 * (1 + c_P ^ 2 * ‖π₀‖ ^ 2) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h3sq : ‖zR‖ ^ 2 ≤ c_P ^ 2 * ‖π₀‖ ^ 2 * ‖(yB : W₁)‖ ^ 2 := by
    have := h3; rwa [mul_pow, mul_pow] at this
  have h_fst : ‖graphFstL d w‖ ^ 2 ≤ (1 + c_P ^ 2 * ‖π₀‖ ^ 2) * ‖graphFstL d w‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by linarith [show 0 ≤ c_P ^ 2 * ‖π₀‖ ^ 2 by positivity])
  linarith

private lemma canonicalProjL_decomp_bounds (hdense : Dense (d.domain : Set W₀)) (w : graphL2 d) :
    let hB_cl := isClosed_discreteExactSubmodule hcl hp hstep hπ
    let η₀ := coexactConsistencyConst d hcl hdense hp π₀ π₁
    let wZ := projCocycleL d hcl (graphFstL d w)
    let wC := projCoexactL d hcl hdense (hp.isClosed_range hcl) (graphFstL d w)
    let yB : discreteExactSubmodule d V₀ := ⟨projDiscreteExactL d V₀ hB_cl (graphApplyL d w),
      projDiscreteExactL_mem _ _ _ _⟩
    let z_h := graphFstL d (discretePoincareLiftL hcl hp hstep hπ yB)
    let vt := projCoexactL d hcl hdense (hp.isClosed_range hcl) z_h
    wC ∈ d.kerᗮ ∧ vt ∈ d.kerᗮ ∧
      graphFstL d w - graphFstL d (canonicalProjL hcl hp hstep hπ w) =
        (wZ - projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ) + (wC - vt) + (vt - z_h) ∧
      ‖wZ - π₀ wZ‖ ≤ ‖graphFstL d w - π₀ (graphFstL d w)‖ + η₀ * ‖graphApplyL d w‖ ∧
      ‖vt - z_h‖ ≤ η₀ * ‖graphApplyL d w‖ ∧ ‖wC - vt‖ ≤ η₀ * ‖graphApplyL d w‖ ∧
      (∀ g ∈ d.kerᗮ, |⟪wC - vt, g⟫_ℝ| ≤ ‖graphApplyL d w‖ * η₀ * ‖g‖) := by
  dsimp only; set hB_cl := isClosed_discreteExactSubmodule hcl hp hstep hπ
  set η₀ := coexactConsistencyConst d hcl hdense hp π₀ π₁
  have hη₀_nn : 0 ≤ η₀ := coexactConsistencyConst_nonneg hcl hdense hp
  set wZ := projCocycleL d hcl (graphFstL d w)
  set wC := projCoexactL d hcl hdense (hp.isClosed_range hcl) (graphFstL d w)
  set yB : discreteExactSubmodule d V₀ := ⟨projDiscreteExactL d V₀ hB_cl (graphApplyL d w),
    projDiscreteExactL_mem _ _ _ _⟩
  set z_h := graphFstL d (discretePoincareLiftL hcl hp hstep hπ yB)
  set vt := projCoexactL d hcl hdense (hp.isClosed_range hcl) z_h
  have : CompleteSpace (cocycleSubmodule d) := (isClosed_cocycleSubmodule hcl).completeSpace_coe
  have : CompleteSpace (discreteCocycleSubmodule d V₀) :=
    (isClosed_discreteCocycleSubmodule hcl hstep.isClosed_dom).completeSpace_coe
  have hwC_sub : wC = graphFstL d w - wZ :=
    projCoexactL_eq_sub_projCocycleL hcl hdense (hp.isClosed_range hcl) (graphFstL d w)
  have hwC_perp : wC ∈ d.kerᗮ := hwC_sub ▸ (cocycleSubmodule d).sub_starProjection_mem_orthogonal _
  have hvt_perp : vt ∈ d.kerᗮ := by
    rw [show vt = z_h - projCocycleL d hcl z_h from
      projCoexactL_eq_sub_projCocycleL hcl hdense (hp.isClosed_range hcl) z_h]
    exact (cocycleSubmodule d).sub_starProjection_mem_orthogonal _
  have hPZ_eq : projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d w) =
      projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ := by
    rw [show graphFstL d w = wZ + wC by rw [hwC_sub]; abel, _root_.map_add,
      show projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wC = 0 from
        projSubspaceL_eq_zero_of_mem_orthogonal _ (Submodule.orthogonal_le inf_le_left hwC_perp),
      add_zero]
  have herr_split : graphFstL d w - graphFstL d (canonicalProjL hcl hp hstep hπ w) =
      (wZ - projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ) + (wC - vt) + (vt - z_h) := by
    rw [graphFstL_canonicalProjL, hPZ_eq, show graphFstL d w = wZ + wC by rw [hwC_sub]; abel]; abel
  obtain ⟨hwC_dom, hdwC⟩ := projCoexactL_mem_domain hcl hdense (hp.isClosed_range hcl)
    (graphFstL_mem_domain w)
  have hwC_lift : wC = graphFstL d (poincareLiftL hcl hp
      ⟨graphApplyL d w,
        (graphApplyL_eq_apply w).symm ▸ PaperLib.LinearPMap.apply_mem_range d _⟩) := by
    rw [← eq_poincareLiftL_of_mem_orthogonal_ker hcl hp (u := mkGraphL2 d ⟨wC, hwC_dom⟩)
      hwC_perp (hdwC.trans (graphApplyL_eq_apply w)), graphFstL_mkGraphL2]
  have hwZ_le : ‖wZ - π₀ wZ‖ ≤ ‖graphFstL d w - π₀ (graphFstL d w)‖ + η₀ * ‖graphApplyL d w‖ := by
    rw [show wZ - π₀ wZ = (graphFstL d w - π₀ (graphFstL d w)) - (wC - π₀ wC) by
      rw [show wZ = graphFstL d w - wC by rw [hwC_sub]; abel, _root_.map_sub]; abel]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [hwC_lift]; exact (norm_sub_apply_poincareLiftL_le hcl hp _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨hv_dom, hdv, _, hvv, hη, hη0⟩ := coexact_consistency hcl hdense hp hstep hπ
    (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ yB)
  have hdz_eq :
      d ⟨z_h, hstep.le_domain (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ yB).2⟩ =
      (yB : W₁) := by rw [graphApplyL_eq_apply, graphApplyL_discretePoincareLiftL]
  have hvt_le : ‖vt - z_h‖ ≤ η₀ * ‖graphApplyL d w‖ := (hvv.trans (hη.trans hη0)).trans <| by
    rw [hdz_eq]; exact mul_le_mul_of_nonneg_left (norm_projSubspaceL_le _ _ _)
      (coexactConsistencyConst_nonneg hcl hdense hp)
  have hy_mem : graphApplyL d w - (yB : W₁) ∈ PaperLib.LinearPMap.range d :=
    (PaperLib.LinearPMap.range d).sub_mem
      ((graphApplyL_eq_apply w).symm ▸ PaperLib.LinearPMap.apply_mem_range d _)
      (discreteExactSubmodule_le_range d V₀ yB.2)
  have he_eq : wC - vt = graphFstL d (poincareLiftL hcl hp ⟨_, hy_mem⟩) := by
    have hdiff := eq_poincareLiftL_of_mem_orthogonal_ker hcl hp
      (y := ⟨graphApplyL d w - (yB : W₁), hy_mem⟩)
      (u := mkGraphL2 d ⟨wC, hwC_dom⟩ - mkGraphL2 d ⟨vt, hv_dom⟩)
      (by rw [ContinuousLinearMap.map_sub, graphFstL_mkGraphL2, graphFstL_mkGraphL2]
          exact d.kerᗮ.sub_mem hwC_perp hvt_perp)
      (by rw [ContinuousLinearMap.map_sub, graphApplyL_mkGraphL2, graphApplyL_mkGraphL2]
          change d ⟨wC, hwC_dom⟩ - d ⟨vt, hv_dom⟩ = graphApplyL d w - (yB : W₁)
          rw [hdwC, graphApplyL_eq_apply, hdv, hdz_eq])
    have hf := congrArg (graphFstL d) hdiff
    rwa [ContinuousLinearMap.map_sub, graphFstL_mkGraphL2, graphFstL_mkGraphL2] at hf
  have hdual : ∀ g ∈ d.kerᗮ, |⟪wC - vt, g⟫_ℝ| ≤ ‖graphApplyL d w‖ * η₀ * ‖g‖ := fun g hg ↦ by
    have hg_ran : g ∈ PaperLib.LinearPMap.range d† :=
      (hp.range_adjoint_eq_orthogonal_ker hcl hdense).symm ▸ hg
    set ψ := poincareLiftL (adjoint_isClosed hdense) (hp.adjoint hcl hdense) ⟨g, hg_ran⟩
    have hψ_ran : graphFstL d† ψ ∈ PaperLib.LinearPMap.range d := by
      have h1 := graphFstL_poincareLiftL_mem_orthogonal_ker (adjoint_isClosed hdense)
        (hp.adjoint hcl hdense) ⟨g, hg_ran⟩
      rw [← topologicalClosure_range_eq_orthogonal_ker_adjoint hdense,
        (hp.isClosed_range hcl).submodule_topologicalClosure_eq] at h1; exact h1
    have horth : ⟪graphApplyL d w - (yB : W₁), π₁ (graphFstL d† ψ)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp
        (sub_projSubspaceL_mem_orthogonal _ _ (graphApplyL d w)) _ (hπ.map_range_mem hstep hψ_ran)
    have hpair : ⟪wC - vt, g⟫_ℝ =
        ⟪graphApplyL d w - (yB : W₁), graphFstL d† ψ - π₁ (graphFstL d† ψ)⟫_ℝ := by
      have hadj := adjoint_isFormalAdjoint hdense ⟨graphFstL d† ψ, graphFstL_mem_domain ψ⟩
        ⟨wC - vt, he_eq ▸ graphFstL_mem_domain _⟩
      have hd_e : d ⟨wC - vt, he_eq ▸ graphFstL_mem_domain _⟩ = graphApplyL d w - (yB : W₁) := by
        have h2 := graphApplyL_poincareLiftL hcl hp ⟨graphApplyL d w - (yB : W₁), hy_mem⟩
        rw [← graphApplyL_eq_apply] at h2; convert h2 using 2; exact Subtype.ext he_eq
      rw [graphApplyL_eq_apply, graphApplyL_poincareLiftL, hd_e] at hadj
      have hadj' : ⟪wC - vt, g⟫_ℝ = ⟪graphApplyL d w - (yB : W₁), graphFstL d† ψ⟫_ℝ := by
        calc ⟪wC - vt, g⟫_ℝ = ⟪g, wC - vt⟫_ℝ := real_inner_comm _ _
          _ = ⟪graphFstL d† ψ, graphApplyL d w - (yB : W₁)⟫_ℝ := hadj
          _ = ⟪graphApplyL d w - (yB : W₁), graphFstL d† ψ⟫_ℝ := real_inner_comm _ _
      rw [hadj', inner_sub_right, horth, sub_zero]
    have hy_le : ‖graphApplyL d w - (yB : W₁)‖ ≤ ‖graphApplyL d w‖ := by
      change ‖graphApplyL d w - projSubspaceL _ hB_cl (graphApplyL d w)‖ ≤ _
      simpa [sub_zero] using norm_sub_projSubspaceL_le (discreteExactSubmodule d V₀) hB_cl
        (graphApplyL d w) (discreteExactSubmodule d V₀).zero_mem
    have hψ_le : ‖graphFstL d† ψ - π₁ (graphFstL d† ψ)‖ ≤ η₀ * ‖g‖ :=
      (norm_sub_apply_adjoint_poincareLiftL_le hcl hdense hp ⟨g, hg_ran⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right (primalLiftError d hcl hp π₀) _) (norm_nonneg _))
    rw [hpair]; exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hy_le hψ_le (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  have he_le : ‖wC - vt‖ ≤ η₀ * ‖graphApplyL d w‖ := by
    by_cases h0 : ‖wC - vt‖ = 0
    · rw [h0]; exact mul_nonneg hη₀_nn (norm_nonneg _)
    · refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      have habs := hdual (wC - vt) (d.kerᗮ.sub_mem hwC_perp hvt_perp)
      rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (mul_self_nonneg _)] at habs; linarith
  exact ⟨hwC_perp, hvt_perp, herr_split, hwZ_le, hvt_le, he_le, hdual⟩

/-- $W^k$-norm error bound for `canonicalProjL`. -/
theorem norm_graphFstL_sub_canonicalProjL_le (hdense : Dense (d.domain : Set W₀)) (w : graphL2 d) :
    ‖graphFstL d w - graphFstL d (canonicalProjL hcl hp hstep hπ w)‖ ≤
      ‖graphFstL d w - π₀ (graphFstL d w)‖ +
        3 * coexactConsistencyConst d hcl hdense hp π₀ π₁ * ‖graphApplyL d w‖ := by
  obtain ⟨_, _, herr, hwZ, hvt, he, _⟩ := canonicalProjL_decomp_bounds hcl hp hstep hπ hdense w
  have hT1 : ‖projCocycleL d hcl (graphFstL d w) -
      projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (projCocycleL d hcl (graphFstL d w))‖ ≤
      ‖projCocycleL d hcl (graphFstL d w) - π₀ (projCocycleL d hcl (graphFstL d w))‖ :=
    norm_sub_projSubspaceL_le _ _ _ (hπ.map_ker_mem hstep (projCocycleL_mem d hcl _))
  rw [herr]
  have h12 : ∀ a b c : W₀, ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c ↦
    by linarith [norm_add_le (a + b) c, norm_add_le a b]
  exact (h12 _ _ _).trans (by linarith)

/-- **Superconvergent inner-product duality bound** (detailed 3-term form). -/
theorem abs_inner_sub_canonicalProjL_le_detailed (hdense : Dense (d.domain : Set W₀))
    (w v : graphL2 d) :
    let η₀ := coexactConsistencyConst d hcl hdense hp π₀ π₁
    let α₀ := c_P * ‖π₀‖ * η₀ + 2 * η₀ ^ 2
    |⟪graphFstL d w - graphFstL d (canonicalProjL hcl hp hstep hπ w), graphFstL d v⟫_ℝ| ≤
      (‖graphFstL d w - π₀ (graphFstL d w)‖ + 3 * η₀ * ‖graphApplyL d w‖) *
        (‖graphFstL d v - π₀ (graphFstL d v)‖ + 3 * η₀ * ‖graphApplyL d v‖) +
      (‖graphFstL d w - π₀ (graphFstL d w)‖ + η₀ * ‖graphApplyL d w‖) *
        (η₀ * ‖graphApplyL d v‖) +
      α₀ * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ := by
  dsimp only; set hB_cl := isClosed_discreteExactSubmodule hcl hp hstep hπ
  set η₀ := coexactConsistencyConst d hcl hdense hp π₀ π₁
  have hη₀_nn : 0 ≤ η₀ := coexactConsistencyConst_nonneg hcl hdense hp
  obtain ⟨hwC_perp, _, herr_w, hwZ_le, hvt_w_le, he_norm, hdual_w⟩ :=
    canonicalProjL_decomp_bounds hcl hp hstep hπ hdense w
  obtain ⟨_, hvt_v_perp, _, _, hvt_v_le, _, _⟩ :=
    canonicalProjL_decomp_bounds hcl hp hstep hπ hdense v
  set ew := graphFstL d w - graphFstL d (canonicalProjL hcl hp hstep hπ w)
  set ev := graphFstL d v - graphFstL d (canonicalProjL hcl hp hstep hπ v)
  set wZ := projCocycleL d hcl (graphFstL d w)
  set wC := projCoexactL d hcl hdense (hp.isClosed_range hcl) (graphFstL d w)
  set yBw : discreteExactSubmodule d V₀ := ⟨projDiscreteExactL d V₀ hB_cl (graphApplyL d w),
    projDiscreteExactL_mem _ _ _ _⟩
  set yBv : discreteExactSubmodule d V₀ := ⟨projDiscreteExactL d V₀ hB_cl (graphApplyL d v),
    projDiscreteExactL_mem _ _ _ _⟩
  set z_w := graphFstL d (discretePoincareLiftL hcl hp hstep hπ yBw)
  set z_v := graphFstL d (discretePoincareLiftL hcl hp hstep hπ yBv)
  set vt_w := projCoexactL d hcl hdense (hp.isClosed_range hcl) z_w
  set vt_v := projCoexactL d hcl hdense (hp.isClosed_range hcl) z_v
  have hzvt_v : ‖z_v - vt_v‖ ≤ η₀ * ‖graphApplyL d v‖ := by rw [norm_sub_rev]; exact hvt_v_le
  have hsplit_in : ⟪ew, graphFstL d v⟫_ℝ =
      ⟪ew, ev⟫_ℝ + ⟪ew, graphFstL d (canonicalProjL hcl hp hstep hπ v)⟫_ℝ := by
    rw [← inner_add_right]; congr 1; simp only [ev]; abel
  have hFirst : |⟪ew, ev⟫_ℝ| ≤ (‖graphFstL d w - π₀ (graphFstL d w)‖ + 3 * η₀ * ‖graphApplyL d w‖) *
      (‖graphFstL d v - π₀ (graphFstL d v)‖ + 3 * η₀ * ‖graphApplyL d v‖) :=
    (abs_real_inner_le_norm ew ev).trans (mul_le_mul
      (norm_graphFstL_sub_canonicalProjL_le hcl hp hstep hπ hdense w)
      (norm_graphFstL_sub_canonicalProjL_le hcl hp hstep hπ hdense v)
      (norm_nonneg _) (by positivity))
  have hPiv_in : ⟪ew, graphFstL d (canonicalProjL hcl hp hstep hπ v)⟫_ℝ =
      ⟪wZ - projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ, z_v⟫_ℝ + ⟪wC - z_w, z_v⟫_ℝ := by
    set pZv := projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom (graphFstL d v)
    have hzero1 : ⟪wZ - projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ, pZv⟫_ℝ = 0 :=
      real_inner_comm pZv _ ▸ (Submodule.mem_orthogonal _ _).mp
        (sub_projSubspaceL_mem_orthogonal _ _ wZ) _ (projDiscreteCocycleL_mem _ _ _ _ _)
    have hzero2 : ⟪wC - z_w, pZv⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_comm pZv wC, (Submodule.mem_orthogonal d.ker _).mp hwC_perp _
        (projDiscreteCocycleL_mem _ _ _ _ _).1, real_inner_comm pZv z_w,
        (Submodule.mem_orthogonal _ _).mp
          (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ yBw).1
          _ (projDiscreteCocycleL_mem _ _ _ _ _), sub_self]
    rw [graphFstL_canonicalProjL,
      show ew = (wZ - projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ)
      + (wC - z_w) by rw [herr_w]; abel, inner_add_right, inner_add_left, inner_add_left,
      hzero1, hzero2, add_zero, zero_add]
  have hTermA : |⟪wZ - projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ, z_v⟫_ℝ| ≤
      (‖graphFstL d w - π₀ (graphFstL d w)‖ + η₀ * ‖graphApplyL d w‖) *
        (η₀ * ‖graphApplyL d v‖) := by
    have h1 : ⟪projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ, z_v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ yBv).1
        _ (projDiscreteCocycleL_mem _ _ _ _ _)
    have h2 : ⟪π₀ wZ, z_v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp
      (graphFstL_discretePoincareLiftL_mem hcl hp hstep hπ yBv).1 _
      (hπ.map_ker_mem hstep (projCocycleL_mem d hcl _))
    have h3 : ⟪wZ - π₀ wZ, vt_v⟫_ℝ = 0 := (Submodule.mem_orthogonal d.ker _).mp hvt_v_perp _
      (d.ker.sub_mem (projCocycleL_mem d hcl _) (hπ.map_ker_mem hstep (projCocycleL_mem d hcl _)).1)
    rw [show ⟪wZ - projDiscreteCocycleL d V₀ hcl hstep.isClosed_dom wZ, z_v⟫_ℝ =
      ⟪wZ - π₀ wZ, z_v - vt_v⟫_ℝ by rw [inner_sub_left, h1, sub_zero, inner_sub_right, h3, sub_zero,
        inner_sub_left, h2, sub_zero]]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hwZ_le hzvt_v (norm_nonneg _) (by positivity))
  have hB1 : |⟪wC - vt_w, vt_v⟫_ℝ| ≤ c_P * ‖π₀‖ * η₀ * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ := by
    have : CompleteSpace (coexactSubmodule d) :=
      (hp.isClosed_range_adjoint hcl hdense).completeSpace_coe
    have hvt_v_norm : ‖vt_v‖ ≤ c_P * ‖π₀‖ * ‖graphApplyL d v‖ :=
      ((coexactSubmodule d).norm_starProjection_apply_le z_v).trans
        ((norm_graphFstL_discretePoincareLiftL_le hcl hp hstep hπ yBv).trans
          (mul_le_mul_of_nonneg_left (norm_projSubspaceL_le _ _ _)
            (mul_nonneg hp.pos.le (norm_nonneg _))))
    exact (hdual_w vt_v hvt_v_perp).trans
      ((mul_le_mul_of_nonneg_left hvt_v_norm (mul_nonneg (norm_nonneg _) hη₀_nn)).trans_eq
        (by ring))
  have hB2 : |⟪wC - vt_w, z_v - vt_v⟫_ℝ| ≤ η₀ ^ 2 * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ := by
    have h := (abs_real_inner_le_norm (wC - vt_w) (z_v - vt_v)).trans
      (mul_le_mul he_norm hzvt_v (norm_nonneg _) (mul_nonneg hη₀_nn (norm_nonneg _)))
    linarith [show η₀ * ‖graphApplyL d w‖ * (η₀ * ‖graphApplyL d v‖) =
      η₀ ^ 2 * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ by ring]
  have hB3 : |⟪vt_w - z_w, z_v⟫_ℝ| ≤ η₀ ^ 2 * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ := by
    have hker : vt_w - z_w ∈ d.ker := by
      rw [show vt_w - z_w = -projCocycleL d hcl z_w by
        rw [show vt_w = z_w - projCocycleL d hcl z_w from
          projCoexactL_eq_sub_projCocycleL hcl hdense (hp.isClosed_range hcl) z_w]; abel]
      exact d.ker.neg_mem (projCocycleL_mem d hcl z_w)
    rw [show ⟪vt_w - z_w, z_v⟫_ℝ = ⟪vt_w - z_w, z_v - vt_v⟫_ℝ by
      rw [inner_sub_right, (Submodule.mem_orthogonal d.ker _).mp hvt_v_perp _ hker, sub_zero]]
    have h := (abs_real_inner_le_norm (vt_w - z_w) (z_v - vt_v)).trans
      (mul_le_mul hvt_w_le hzvt_v (norm_nonneg _) (mul_nonneg hη₀_nn (norm_nonneg _)))
    linarith [show η₀ * ‖graphApplyL d w‖ * (η₀ * ‖graphApplyL d v‖) =
      η₀ ^ 2 * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ by ring]
  have hTermB : |⟪wC - z_w, z_v⟫_ℝ| ≤
      (c_P * ‖π₀‖ * η₀ + 2 * η₀ ^ 2) * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ := by
    have hsp : ⟪wC - z_w, z_v⟫_ℝ =
        ⟪wC - vt_w, vt_v⟫_ℝ + ⟪wC - vt_w, z_v - vt_v⟫_ℝ + ⟪vt_w - z_w, z_v⟫_ℝ := by
      rw [show wC - z_w = (wC - vt_w) + (vt_w - z_w) by abel, inner_add_left,
        show z_v = vt_v + (z_v - vt_v) by abel, inner_add_right]; simp only [add_sub_cancel]
    rw [hsp]
    have h12 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦
      by linarith [abs_add_le (a + b) c, abs_add_le a b]
    exact (h12 _ _ _).trans (by linarith)
  rw [hsplit_in, hPiv_in]
  have h12 : ∀ a b c : ℝ, |a + (b + c)| ≤ |a| + |b| + |c| := fun a b c ↦
    (abs_add_le a (b + c)).trans (by linarith [abs_add_le b c])
  exact (h12 _ _ _).trans (by linarith)

/-- **Superconvergent inner-product duality bound** (simplified 2-term form). -/
theorem abs_inner_sub_canonicalProjL_le (hdense : Dense (d.domain : Set W₀)) (w v : graphL2 d) :
    let η₀ := coexactConsistencyConst d hcl hdense hp π₀ π₁
    let α₀ := c_P * ‖π₀‖ * η₀ + 2 * η₀ ^ 2
    |⟪graphFstL d w - graphFstL d (canonicalProjL hcl hp hstep hπ w), graphFstL d v⟫_ℝ| ≤
      2 * (‖graphFstL d w - π₀ (graphFstL d w)‖ + 3 * η₀ * ‖graphApplyL d w‖) *
        (‖graphFstL d v - π₀ (graphFstL d v)‖ + 3 * η₀ * ‖graphApplyL d v‖) +
      α₀ * ‖graphApplyL d w‖ * ‖graphApplyL d v‖ := by
  dsimp only; set η₀ := coexactConsistencyConst d hcl hdense hp π₀ π₁
  have hη₀ : 0 ≤ η₀ := coexactConsistencyConst_nonneg hcl hdense hp
  have hdet := abs_inner_sub_canonicalProjL_le_detailed hcl hp hstep hπ hdense w v
  have hmul := mul_le_mul (show ‖graphFstL d w - π₀ (graphFstL d w)‖ + η₀ * ‖graphApplyL d w‖ ≤
      ‖graphFstL d w - π₀ (graphFstL d w)‖ + 3 * η₀ * ‖graphApplyL d w‖ by
        nlinarith [norm_nonneg (graphApplyL d w)])
    (show η₀ * ‖graphApplyL d v‖ ≤ ‖graphFstL d v - π₀ (graphFstL d v)‖ + 3 * η₀ * ‖graphApplyL d v‖
      by nlinarith [norm_nonneg (graphFstL d v - π₀ (graphFstL d v)),
        norm_nonneg (graphApplyL d v)])
    (mul_nonneg hη₀ (norm_nonneg _)) (by positivity)
  linarith
end GeneralizedCanonicalProj

end PaperLib.FiniteElement.HilbertComplex
end
