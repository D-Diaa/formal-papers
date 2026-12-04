module

public import PaperLib.Optimization.FrankWolfe.Polynomial
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Analysis.InnerProductSpace.StrictPositiveForm
import PaperLib.Optimization.FrankWolfe.ParabolicSection
import PaperLib.Optimization.FrankWolfe.ParametricCone
import PaperLib.Optimization.FrankWolfe.PolyhedralSelection
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Luo–Zhang Parabolic Frank–Wolfe Attainment Theorem

The Luo–Zhang attainment theorem for quadratic functions bounded below on the intersection of a
convex polyhedron and a convex quadratic sublevel set (Luo and Zhang, *Comput. Optim. Appl.* 13,
1999, 87–110), together with the $4$-dimensional two-paraboloid sharpness witness showing that
intersecting two convex quadratic sublevel sets can destroy quadratic attainment despite closed
orthogonal projections, proven under standard Lean axioms.

## Main declarations

* `Optimization.exists_isMinOn_isQuadFun_of_isConvexPolyhedron_sublevel_quad`: Luo–Zhang parabolic
  Frank–Wolfe theorem: every quadratic function bounded below on `{x ∈ P | g x ≤ 0}`, where `P` is a
  convex polyhedron and `g` is a convex quadratic function in a finite-dimensional real inner
  product space, attains its global minimum on `{x ∈ P | g x ≤ 0}`.
* `Optimization.twoParaboloidSet4`, `Optimization.twoParaboloidObstructionQuad`, and
  `Optimization.twoParaboloid_obstruction_witness` (with supporting properties): $4$-dimensional
  two-paraboloid sharpness witness.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace Optimization

/-! ### 1. Luo–Zhang parabolic Frank–Wolfe attainment theorem -/

section LuoZhangParabolic

universe u

private lemma inner_orthogonalProjectionOnto_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (U : Submodule ℝ W) (x : W) (u : U) :
    ⟪U.orthogonalProjectionOnto x, u⟫_ℝ = ⟪x, (u : W)⟫_ℝ := by
  have horth : ⟪x - U.starProjection x, (u : W)⟫_ℝ = 0 :=
    (real_inner_comm (u : W) _).trans ((U.sub_starProjection_mem_orthogonal x) (u : W) u.2)
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

private lemma aff_apply_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →ᴬ[ℝ] ℝ) (x : V) : a x = a.linear x + a 0 := by
  have h := a.toAffineMap.linear_apply_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at h
  exact eq_add_of_sub_eq h.symm

private lemma isCompactAddFGPointedCone_Iic_zero :
    IsCompactAddFGPointedCone ℝ (Set.Iic (0 : ℝ)) := by
  rw [isCompactAddFGPointedCone_def]
  let D : PointedCone ℝ ℝ := PointedCone.hull ℝ ({-1} : Set ℝ)
  refine ⟨{0}, D, isCompact_singleton, ⟨{-1}, by simp [D]⟩, ?_⟩
  ext x
  simp only [Set.mem_Iic, Set.singleton_add, Set.mem_image, SetLike.mem_coe, D,
    PointedCone.mem_hull_set]
  constructor
  · intro hx
    refine ⟨x, ⟨Finsupp.single (-1) (-x), fun y hy ↦ ?_, fun y ↦ ?_, ?_⟩, zero_add x⟩
    · have : y = -1 := by
        by_contra hne
        exact (Finsupp.mem_support_iff.mp hy) (Finsupp.single_eq_of_ne hne)
      simp [this]
    · by_cases hy : y = -1
      · subst hy; simp; linarith
      · simp [Finsupp.single_eq_of_ne hy]
    · rw [Finsupp.sum_single_index (by simp)]; simp
  · rintro ⟨_, ⟨μ, hsupp, hnonneg, rfl⟩, rfl⟩
    rw [zero_add, Finsupp.sum]
    refine Finset.sum_nonpos fun y hy ↦ ?_
    have hy1 : y = -1 := by simpa using hsupp (Finset.mem_coe.mpr hy)
    subst hy1; have hμ : 0 ≤ μ (-1) := hnonneg (-1); change μ (-1) * (-1 : ℝ) ≤ 0; linarith

private lemma isCompactAddFGPointedCone_isConvexPolyhedron
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    IsCompactAddFGPointedCone E P := by
  obtain ⟨m, a, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  have heq : {x : E | ∀ i : Fin m, a i x ≤ 0} =
      ⋂ i ∈ (Finset.univ : Finset (Fin m)), ((a i) ⁻¹' Set.Iic (0 : ℝ)) := by ext x; simp
  rw [heq]
  exact IsCompactAddFGPointedCone.biInter Finset.univ fun i _ ↦
    isCompactAddFGPointedCone_Iic_zero.preimage_affineMap (a i : E →ᵃ[ℝ] ℝ)

private lemma convexOn_univ_quad_psd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : E →ₗ[ℝ] E} (b : E) (c : ℝ)
    (hconv : ConvexOn ℝ Set.univ (fun x ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ + ⟪b, x⟫_ℝ + c))
    (x : E) : 0 ≤ ⟪x, Q x⟫_ℝ := by
  have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by module
  rw [h0] at hmid
  simp only [map_zero, map_neg, inner_zero_right, mul_zero, zero_add, smul_eq_mul, inner_neg_left,
    inner_neg_right] at hmid
  linarith

private lemma quad_lower_bound_of_coercive
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : V →ₗ[ℝ] V} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hcoerc : ∀ y : V, lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q y⟫_ℝ) (q : V) (c : ℝ) :
    ∃ M : ℝ, ∀ y : V,
      (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 + M ≤ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q, y⟫_ℝ + c := by
  refine ⟨c - ‖q‖ ^ 2 / lam₀, fun y ↦ ?_⟩
  have hQ : (1 / 2 : ℝ) * lam₀ * ‖y‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ := by
    have := hcoerc y; linarith
  have hcs : -(‖q‖ * ‖y‖) ≤ ⟪q, y⟫_ℝ := by
    have h1 := abs_real_inner_le_norm q y; linarith [neg_abs_le ⟪q, y⟫_ℝ]
  have hsq : 0 ≤ (1 / 4 : ℝ) * lam₀ * (‖y‖ - 2 * ‖q‖ / lam₀) ^ 2 := by positivity
  have hid : (1 / 4 : ℝ) * lam₀ * (‖y‖ - 2 * ‖q‖ / lam₀) ^ 2 =
      (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 - ‖q‖ * ‖y‖ + ‖q‖ ^ 2 / lam₀ := by
    have hne : lam₀ ≠ 0 := hlam₀.ne'; field_simp; ring
  linarith

private lemma convexOn_comp_affineMap {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {g : E₂ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (T : E₁ →ᵃ[ℝ] E₂) : ConvexOn ℝ Set.univ (g ∘ T) :=
  ⟨convex_univ, fun p₁ _ p₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ by
    have hc1 : c₁ = 1 - c₂ := by linarith
    have h1 : c₁ • p₁ + c₂ • p₂ = AffineMap.lineMap p₁ p₂ c₂ := by
      rw [AffineMap.lineMap_apply_module, hc1]
    have h2 : AffineMap.lineMap (T p₁) (T p₂) c₂ = c₁ • T p₁ + c₂ • T p₂ := by
      rw [AffineMap.lineMap_apply_module, hc1]
    simp only [Function.comp_apply]
    rw [h1, AffineMap.apply_lineMap, h2]
    exact hg.2 (Set.mem_univ _) (Set.mem_univ _) hc₁ hc₂ hsum⟩

private lemma parabolic_case_q0_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    {g : E → ℝ} (hg_quad : IsQuadFun g) {f : E → ℝ} (hf_quad : IsQuadFun f)
    {Q : E →ₗ[ℝ] E} {q q₁ : E} {c_g lam₀ : ℝ}
    (hg_eq : ∀ x : E, g x = (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ + ⟪q, x⟫_ℝ + c_g) (hlam₀ : 0 < lam₀)
    (hQ_coerc : ∀ y ∈ LinearMap.range Q, lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q y⟫_ℝ)
    (hq₁_mem : q₁ ∈ LinearMap.range Q) (hq₀ : q - q₁ = 0)
    (hg_orth_shift : ∀ (x v : E), v ∈ LinearMap.ker Q → g (x + v) = g x + ⟪q - q₁, v⟫_ℝ)
    (hV₁_orth : (LinearMap.range Q)ᗮ = LinearMap.ker Q)
    (hne : {x ∈ P | g x ≤ 0}.Nonempty) (hbdd : BddBelow (f '' {x ∈ P | g x ≤ 0})) :
    ∃ xStar ∈ {x ∈ P | g x ≤ 0}, IsMinOn f {x ∈ P | g x ≤ 0} xStar := by
  let V₁ : Submodule ℝ E := LinearMap.range Q
  let V₀ : Submodule ℝ E := LinearMap.ker Q
  let Q₁ : V₁ →ₗ[ℝ] V₁ := V₁.orthogonalProjectionOnto.toLinearMap.comp (Q.comp V₁.subtype)
  have hQ₁_inner : ∀ y₁ y₂ : V₁, ⟪y₁, Q₁ y₂⟫_ℝ = ⟪(y₁ : E), Q (y₂ : E)⟫_ℝ := fun y₁ y₂ ↦
    (real_inner_comm (Q₁ y₂) y₁).trans ((inner_orthogonalProjectionOnto_eq V₁ (Q (y₂ : E)) y₁).trans
      (real_inner_comm (y₁ : E) (Q (y₂ : E))))
  obtain ⟨M_g, hM_g⟩ := quad_lower_bound_of_coercive hlam₀
    (fun y : V₁ ↦ by rw [hQ₁_inner]; exact hQ_coerc y y.2) ⟨q₁, hq₁_mem⟩ c_g
  let R_g : ℝ := Real.sqrt ((|M_g| + 1) / ((1 / 4 : ℝ) * lam₀)) + 1
  let K_g : Set E := (V₁.subtype '' Metric.closedBall (0 : V₁) R_g) ∩ {x : E | g x ≤ 0}
  have hKg_cpt : IsCompact K_g :=
    ((isCompact_closedBall (0 : V₁) R_g).image V₁.subtypeL.continuous).inter_right
      (isClosed_le hg_quad.continuous continuous_const)
  have hV₀_cone : IsCompactAddFGPointedCone E (V₀ : Set E) := by
    have heq : (V₀ : Set E) = V₀.subtype.toAffineMap '' Set.univ := by ext x; simp
    rw [heq]; exact isCompactAddFGPointedCone_univ.image_affineMap V₀.subtype.toAffineMap
  obtain ⟨K₀, D₀, hK₀, hD₀, hV₀_eq⟩ := isCompactAddFGPointedCone_iff.mp hV₀_cone
  have hg_cone : IsCompactAddFGPointedCone E {x : E | g x ≤ 0} := by
    rw [isCompactAddFGPointedCone_iff]
    refine ⟨K_g + K₀, D₀, hKg_cpt.add hK₀, hD₀, ?_⟩
    rw [add_assoc, ← hV₀_eq]; ext x; constructor
    · intro hx
      let y : V₁ := V₁.orthogonalProjectionOnto x
      let v : E := x - (y : E)
      have hv_V₀ : v ∈ V₀ := by
        change v ∈ LinearMap.ker Q; rw [← hV₁_orth]; exact V₁.sub_starProjection_mem_orthogonal x
      have hxy : x = (y : E) + v := by dsimp [v]; abel
      have hgy : g (y : E) ≤ 0 := by
        have h1 := hg_orth_shift (y : E) v hv_V₀
        have hx_le : g x ≤ 0 := hx
        rw [← hxy, hq₀, inner_zero_left, add_zero] at h1
        exact (le_of_eq h1.symm).trans hx_le
      have hy_norm : ‖y‖ ≤ R_g := by
        have hgy_val :
            g (y : E) = (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪(⟨q₁, hq₁_mem⟩ : V₁), y⟫_ℝ + c_g := by
          have hq_eq : q = q₁ := sub_eq_zero.mp hq₀
          rw [hg_eq, hq_eq, hQ₁_inner]; rfl
        have hsq_le : ‖y‖ ^ 2 ≤ (|M_g| + 1) / ((1 / 4 : ℝ) * lam₀) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hM_g y, hgy, hgy_val, neg_abs_le M_g]
        calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
          _ ≤ Real.sqrt ((|M_g| + 1) / ((1 / 4 : ℝ) * lam₀)) := Real.sqrt_le_sqrt hsq_le
          _ ≤ R_g := by dsimp only [R_g]; linarith
      refine ⟨(y : E), ⟨⟨y, by simpa using hy_norm, rfl⟩, hgy⟩, v, hv_V₀, hxy.symm⟩
    · rintro ⟨y, ⟨_, hgy⟩, v, hv_V₀, rfl⟩
      change g (y + v) ≤ 0
      rw [hg_orth_shift y v hv_V₀, hq₀, inner_zero_left, add_zero]; exact hgy
  have hP_cone : IsCompactAddFGPointedCone E P :=
    isCompactAddFGPointedCone_isConvexPolyhedron hP
  have hF_cone : IsCompactAddFGPointedCone E {x ∈ P | g x ≤ 0} := hP_cone.inter hg_cone
  obtain ⟨K_f, D_f, hKf, hDf, hFeq⟩ := isCompactAddFGPointedCone_iff.mp hF_cone
  have hKf_ne : K_f.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne; rw [hFeq] at hx₀
    obtain ⟨k₀, hk₀, _, _, _⟩ := Set.mem_add.mp hx₀; exact ⟨k₀, hk₀⟩
  rw [hFeq] at hne hbdd ⊢
  exact exists_isMinOn_isQuadFun_of_isCompact_add_fg hKf hKf_ne hDf hf_quad hbdd

private lemma parabolic_case_W_ne_bot
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) {m : ℕ} {a : Fin m → E →ᴬ[ℝ] ℝ}
    (hP_eq : P = {x | ∀ i : Fin m, a i x ≤ 0})
    {g : E → ℝ} (hg_quad : IsQuadFun g) (hg_conv : ConvexOn ℝ Set.univ g)
    {f : E → ℝ} (hf_quad : IsQuadFun f)
    {A_f : E →ₗ[ℝ] E} {b_f : E} {c_f : ℝ} (hA_f : A_f.IsSymmetric)
    (hf_eq : ∀ x : E, f x = (1 / 2 : ℝ) * ⟪x, A_f x⟫_ℝ + ⟪b_f, x⟫_ℝ + c_f)
    {V₁ U_span W : Submodule ℝ E} {q₀ e₀ : E} {ψ : V₁ → ℝ}
    (hU_eq : U_span = V₁ ⊔ Submodule.span ℝ {e₀})
    (hx_decomp : ∀ x : E,
      x = (V₁.orthogonalProjectionOnto x : E) + (-⟪q₀, x⟫_ℝ) • e₀ +
        (W.orthogonalProjectionOnto x : E))
    (hg_coord : ∀ (y : V₁) (t : ℝ) (w : W), g ((y : E) + t • e₀ + (w : E)) = ψ y - t)
    (ih_U : ∀ {P' : Set U_span}, TauCeti.IsConvexPolyhedron P' →
      ∀ {g' : U_span → ℝ}, IsQuadFun g' → ConvexOn ℝ Set.univ g' →
      ∀ {f' : U_span → ℝ}, IsQuadFun f' →
      ({p ∈ P' | g' p ≤ 0}).Nonempty → BddBelow (f' '' {p ∈ P' | g' p ≤ 0}) →
      ∃ pStar ∈ {p ∈ P' | g' p ≤ 0}, IsMinOn f' {p ∈ P' | g' p ≤ 0} pStar)
    (hne : {x ∈ P | g x ≤ 0}.Nonempty) (hbdd : BddBelow (f '' {x ∈ P | g x ≤ 0})) :
    ∃ xStar ∈ {x ∈ P | g x ≤ 0}, IsMinOn f {x ∈ P | g x ≤ 0} xStar := by
  classical
  let F : Set E := {x ∈ P | g x ≤ 0}
  let M_W : W →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i ↦ (a i).linear (w : E)
      map_add' := fun w₁ w₂ ↦ by ext i; simp
      map_smul' := fun c w ↦ by ext i; simp }
  let G_W : W →ₗ[ℝ] W := W.orthogonalProjectionOnto.toLinearMap.comp (A_f.comp W.subtype)
  have hGW_sym : G_W.IsSymmetric := fun w₁ w₂ ↦ by
    calc ⟪G_W w₁, w₂⟫_ℝ
        = ⟪W.orthogonalProjectionOnto (A_f (w₁ : E)), w₂⟫_ℝ := rfl
      _ = ⟪A_f (w₁ : E), (w₂ : E)⟫_ℝ := inner_orthogonalProjectionOnto_eq W (A_f (w₁ : E)) w₂
      _ = ⟪(w₁ : E), A_f (w₂ : E)⟫_ℝ := hA_f (w₁ : E) (w₂ : E)
      _ = ⟪A_f (w₂ : E), (w₁ : E)⟫_ℝ := real_inner_comm (A_f (w₂ : E)) (w₁ : E)
      _ = ⟪W.orthogonalProjectionOnto (A_f (w₂ : E)), w₁⟫_ℝ :=
          (inner_orthogonalProjectionOnto_eq W (A_f (w₂ : E)) w₁).symm
      _ = ⟪w₁, W.orthogonalProjectionOnto (A_f (w₂ : E))⟫_ℝ :=
          real_inner_comm w₁ (W.orthogonalProjectionOnto (A_f (w₂ : E)))
      _ = ⟪w₁, G_W w₂⟫_ℝ := rfl
  obtain ⟨N, S, hS⟩ := exists_linearMap_selector_polyhedral_qp M_W G_W hGW_sym
  let C_lin : U_span →ₗ[ℝ] W :=
    W.orthogonalProjectionOnto.toLinearMap.comp (A_f.comp U_span.subtype)
  let w_b : W := W.orthogonalProjectionOnto b_f
  let R_lin : U_span →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u i ↦ -(a i).linear (u : E)
      map_add' := fun u₁ u₂ ↦ by ext i; simp; ring
      map_smul' := fun c u ↦ by ext i; simp }
  let r_0 : Fin m → ℝ := fun i ↦ -a i 0
  let Embed : Fin N → (U_span →ᵃ[ℝ] E) := fun k ↦
    { toFun := fun u ↦ (u : E) + (S k (C_lin u + w_b, R_lin u + r_0) : E)
      linear := U_span.subtype + W.subtype.comp ((S k).comp (LinearMap.prod C_lin R_lin))
      map_vadd' := fun u v ↦ by
        change ((v + u : U_span) : E) + (S k (C_lin (v + u) + w_b, R_lin (v + u) + r_0) : E) =
          (v : E) + (S k (C_lin v, R_lin v) : E) +
            ((u : E) + (S k (C_lin u + w_b, R_lin u + r_0) : E))
        have hSadd : S k (C_lin (v + u) + w_b, R_lin (v + u) + r_0) =
            S k (C_lin v, R_lin v) + S k (C_lin u + w_b, R_lin u + r_0) := by
          rw [← (S k).map_add]; congr 1; ext <;> simp [map_add] <;> abel
        rw [Submodule.coe_add, hSadd, Submodule.coe_add]; abel }
  have hf_split_w : ∀ (u : U_span) (w : W),
      f ((u : E) + (w : E)) =
        f (u : E) + (⟪C_lin u + w_b, w⟫_ℝ + (1 / 2 : ℝ) * ⟪w, G_W w⟫_ℝ) := fun u w ↦ by
    have h1 : ⟪C_lin u + w_b, w⟫_ℝ = ⟪A_f (u : E) + b_f, (w : E)⟫_ℝ := by
      change ⟪W.orthogonalProjectionOnto (A_f (u : E)) + W.orthogonalProjectionOnto b_f, w⟫_ℝ = _
      rw [← map_add, inner_orthogonalProjectionOnto_eq]
    have h2 : ⟪w, G_W w⟫_ℝ = ⟪(w : E), A_f (w : E)⟫_ℝ := by
      calc ⟪w, G_W w⟫_ℝ
          = ⟪W.orthogonalProjectionOnto (A_f (w : E)), w⟫_ℝ :=
            real_inner_comm (W.orthogonalProjectionOnto (A_f (w : E))) w
        _ = ⟪A_f (w : E), (w : E)⟫_ℝ := inner_orthogonalProjectionOnto_eq W (A_f (w : E)) w
        _ = ⟪(w : E), A_f (w : E)⟫_ℝ := real_inner_comm (w : E) (A_f (w : E))
    have hsym : ⟪(u : E), A_f (w : E)⟫_ℝ = ⟪A_f (u : E), (w : E)⟫_ℝ := (hA_f (u : E) (w : E)).symm
    rw [h1, h2, hf_eq ((u : E) + (w : E)), hf_eq (u : E), map_add,
      inner_add_left, inner_add_right, inner_add_right, inner_add_right, hsym,
      real_inner_comm (A_f (u : E)) (w : E), inner_add_left (A_f (u : E)) b_f (w : E)]
    ring
  have hP_iff_w : ∀ (u : U_span) (w : W),
      (u : E) + (w : E) ∈ P ↔ ∀ i : Fin m, M_W w i ≤ (R_lin u + r_0) i := fun u w ↦ by
    rw [hP_eq]; refine forall_congr' fun i ↦ ?_
    change a i ((u : E) + (w : E)) ≤ 0 ↔ (a i).linear (w : E) ≤ -(a i).linear (u : E) + (-a i 0)
    rw [aff_apply_zero (a i) ((u : E) + (w : E)), map_add]
    constructor <;> intro h <;> linarith
  have hex_sel : ∀ x ∈ F, ∃ k : Fin N, ∃ u : U_span,
      Embed k u ∈ F ∧ f (Embed k u) ≤ f x := by
    intro x hxF
    let y : V₁ := V₁.orthogonalProjectionOnto x
    let t : ℝ := -⟪q₀, x⟫_ℝ
    let u : U_span := ⟨(y : E) + t • e₀, hU_eq ▸ Submodule.add_mem _ (Submodule.mem_sup_left y.2)
      (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self e₀)))⟩
    let w : W := W.orthogonalProjectionOnto x
    have hxw : x = (u : E) + (w : E) := hx_decomp x
    have hw_ne : ({w' : W | ∀ i, M_W w' i ≤ (R_lin u + r_0) i}).Nonempty :=
      ⟨w, (hP_iff_w u w).mp (hxw ▸ hxF.1)⟩
    have hw_bdd : BddBelow ((fun w' : W ↦
        ⟪C_lin u + w_b, w'⟫_ℝ + (1 / 2 : ℝ) * ⟪w', G_W w'⟫_ℝ) ''
          {w' : W | ∀ i, M_W w' i ≤ (R_lin u + r_0) i}) := by
      rcases hbdd with ⟨γ₀, hγ₀⟩
      refine ⟨γ₀ - f (u : E), ?_⟩
      rintro _ ⟨w', hw', rfl⟩
      have hw'P : (u : E) + (w' : E) ∈ P := (hP_iff_w u w').mpr hw'
      have hw'g : g ((u : E) + (w' : E)) ≤ 0 := by
        have h1 : g ((u : E) + (w' : E)) = g x := by
          change g ((y : E) + t • e₀ + (w' : E)) = g x
          rw [hg_coord y t w', hxw]; exact (hg_coord y t w).symm
        rw [h1]; exact hxF.2
      have hle := hγ₀ ⟨(u : E) + (w' : E), ⟨hw'P, hw'g⟩, rfl⟩
      rw [hf_split_w u w'] at hle; linarith
    obtain ⟨k, hkP, hk_min⟩ := hS (C_lin u + w_b) (R_lin u + r_0) hw_ne hw_bdd
    have hEmbP : Embed k u ∈ P := (hP_iff_w u _).mpr hkP
    have hEmbg : g (Embed k u) ≤ 0 := by
      have h1 : g (Embed k u) = g x := by
        change g ((y : E) + t • e₀ + _) = g x
        rw [hg_coord y t _, hxw]; exact (hg_coord y t w).symm
      rw [h1]; exact hxF.2
    refine ⟨k, u, ⟨hEmbP, hEmbg⟩, ?_⟩
    have hEmb_val : Embed k u = (u : E) + (S k (C_lin u + w_b, R_lin u + r_0) : E) := rfl
    rw [hEmb_val, hf_split_w u _, hxw, hf_split_w u w]
    exact add_le_add_right (hk_min ((hP_iff_w u w).mp (hxw ▸ hxF.1))) (f (u : E))
  let I_sel : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (Embed k ⁻¹' F).Nonempty
  have hI_sel_ne : I_sel.Nonempty := by
    obtain ⟨x₀, hx₀F⟩ := hne
    obtain ⟨k₀, u₀, hu₀F, _⟩ := hex_sel x₀ hx₀F
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ⟨u₀, hu₀F⟩⟩⟩
  have hex_k : ∀ k ∈ I_sel, ∃ u_k ∈ Embed k ⁻¹' F,
      IsMinOn (f ∘ Embed k) (Embed k ⁻¹' F) u_k := by
    intro k hk
    let EmbA : U_span →ᴬ[ℝ] E := { toAffineMap := Embed k, cont := by dsimp [Embed]; fun_prop }
    have hpre_eq : {u | u ∈ EmbA ⁻¹' P ∧ (g ∘ Embed k) u ≤ 0} = Embed k ⁻¹' F := rfl
    have hsub_k : (f ∘ Embed k) '' {u | u ∈ EmbA ⁻¹' P ∧ (g ∘ Embed k) u ≤ 0} ⊆ f '' F := by
      rintro _ ⟨u, hu, rfl⟩; exact ⟨Embed k u, hu, rfl⟩
    rw [← hpre_eq]
    exact ih_U (hP.preimage EmbA) (hg_quad.comp_affineMap (Embed k))
      (convexOn_comp_affineMap hg_conv (Embed k)) (hf_quad.comp_affineMap (Embed k))
      (Finset.mem_filter.mp hk).2 (hbdd.mono hsub_k)
  choose u_sel hu_sel_mem hu_sel_min using hex_k
  obtain ⟨kStar, hkStar_mem, hkStar_min⟩ := Finset.exists_min_image I_sel
    (fun k ↦ if hk : k ∈ I_sel then f (Embed k (u_sel k hk)) else 0) hI_sel_ne
  refine ⟨Embed kStar (u_sel kStar hkStar_mem), hu_sel_mem kStar hkStar_mem, fun x hxF ↦ ?_⟩
  obtain ⟨k, u, huF, hfu⟩ := hex_sel x hxF
  have hkI : k ∈ I_sel := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨u, huF⟩⟩
  have h1 := hkStar_min k hkI
  simp only [hkStar_mem, hkI, ↓reduceDIte] at h1
  exact h1.trans ((hu_sel_min k hkI huF).trans hfu)

private lemma parabolic_case_alpha_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {g f : E → ℝ} (hF_closed : IsClosed {x ∈ P | g x ≤ 0}) (hf_quad : IsQuadFun f)
    {V₁ : Submodule ℝ E} {Q₁ : V₁ →ₗ[ℝ] V₁} {q₁_V : V₁} {c_g lam₀ M_ψ : ℝ}
    (hlam₀ : 0 < lam₀)
    (hM_ψ : ∀ y : V₁, (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 + M_ψ ≤
      (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g)
    {q₀ e₀ b_f : E} {A_f : E →ₗ[ℝ] E} {ψ : V₁ → ℝ}
    (hψ_eq : ∀ y : V₁, ψ y = (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g)
    (hx_decomp_bot : ∀ x : E, x = (V₁.orthogonalProjectionOnto x : E) + (-⟪q₀, x⟫_ℝ) • e₀)
    (hg_coord_bot : ∀ (y : V₁) (t : ℝ), g ((y : E) + t • e₀) = ψ y - t)
    {ℓ : V₁ →ᵃ[ℝ] ℝ} {f₀ : V₁ → ℝ} (hf₀_quad : IsQuadFun f₀)
    (hℓ_def : ∀ y : V₁, ℓ y = ⟪e₀, A_f (y : E)⟫_ℝ + ⟪b_f, e₀⟫_ℝ)
    {α : ℝ} (hα_pos : 0 < α)
    (hf_coord : ∀ (y : V₁) (t : ℝ), f ((y : E) + t • e₀) = (1 / 2 : ℝ) * α * t ^ 2 + t * ℓ y + f₀ y)
    {x₀ : E} (hx₀F : x₀ ∈ {x ∈ P | g x ≤ 0}) :
    ∃ xStar ∈ {x ∈ P | g x ≤ 0}, IsMinOn f {x ∈ P | g x ≤ 0} xStar := by
  let F : Set E := {x ∈ P | g x ≤ 0}
  let F_sub : Set E := F ∩ {x : E | f x ≤ f x₀}
  have hFsub_closed : IsClosed F_sub :=
    hF_closed.inter (isClosed_le hf_quad.continuous continuous_const)
  have hFsub_ne : F_sub.Nonempty := ⟨x₀, hx₀F, show f x₀ ≤ f x₀ from le_rfl⟩
  let C_ℓ : ℝ := ‖A_f.toContinuousLinearMap‖ * ‖e₀‖ + |⟪b_f, e₀⟫_ℝ| + 1
  have hℓ_bound : ∀ y : V₁, |ℓ y| ≤ C_ℓ * (‖y‖ + 1) := fun y ↦ by
    rw [hℓ_def y]
    have h1 : |⟪e₀, A_f (y : E)⟫_ℝ| ≤ ‖e₀‖ * (‖A_f.toContinuousLinearMap‖ * ‖y‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (A_f.toContinuousLinearMap.le_opNorm _) (norm_nonneg _))
    have h2 := abs_add_le ⟪e₀, A_f (y : E)⟫_ℝ ⟪b_f, e₀⟫_ℝ
    dsimp only [C_ℓ]; nlinarith [norm_nonneg y, norm_nonneg A_f.toContinuousLinearMap,
      norm_nonneg e₀, abs_nonneg ⟪b_f, e₀⟫_ℝ]
  obtain ⟨A₀, b₀, c₀, _, hf₀_eq⟩ := isQuadFun_iff_exists_isSymmetric.mp hf₀_quad
  let C_f0 : ℝ := (1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ + ‖b₀‖ + |c₀| + 1
  have hf₀_bound : ∀ y : V₁, |f₀ y| ≤ C_f0 * (‖y‖ ^ 2 + 1) := fun y ↦ by
    rw [hf₀_eq]
    have h1 : |⟪y, A₀ y⟫_ℝ| ≤ ‖A₀.toContinuousLinearMap‖ * ‖y‖ ^ 2 := by
      calc |⟪y, A₀ y⟫_ℝ| ≤ ‖y‖ * ‖A₀ y‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖A₀.toContinuousLinearMap‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (A₀.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
        _ = ‖A₀.toContinuousLinearMap‖ * ‖y‖ ^ 2 := by ring
    have h2 : |⟪b₀, y⟫_ℝ| ≤ ‖b₀‖ * ‖y‖ := abs_real_inner_le_norm _ _
    have h3 := abs_add_le ((1 / 2 : ℝ) * ⟪y, A₀ y⟫_ℝ + ⟪b₀, y⟫_ℝ) c₀
    have h4 := abs_add_le ((1 / 2 : ℝ) * ⟪y, A₀ y⟫_ℝ) ⟪b₀, y⟫_ℝ
    have h5 : |(1 / 2 : ℝ) * ⟪y, A₀ y⟫_ℝ| = (1 / 2 : ℝ) * |⟪y, A₀ y⟫_ℝ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hy_le : ‖y‖ ≤ ‖y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    dsimp only [C_f0]; nlinarith [norm_nonneg y, norm_nonneg A₀.toContinuousLinearMap,
      norm_nonneg b₀, abs_nonneg c₀, sq_nonneg ‖y‖]
  let K_quad : ℝ := 2 * C_ℓ ^ 2 / α + C_f0 + |f x₀| + 1
  have hK_nn : 0 ≤ K_quad := by dsimp only [K_quad]; positivity
  let c_lam : ℝ := (1 / 8 : ℝ) * lam₀
  have hclam_pos : 0 < c_lam := by positivity
  let R_y : ℝ := max (max 1 (Real.sqrt (|M_ψ| / c_lam) + 1))
    (Real.sqrt (2 * K_quad / ((1 / 4 : ℝ) * α * c_lam ^ 2)) + 1)
  let R_t : ℝ := Real.sqrt (K_quad * (R_y ^ 2 + 1) / ((1 / 4 : ℝ) * α)) + 1
  have hFsub_bdd : Bornology.IsBounded F_sub := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R_y + R_t * ‖e₀‖, fun x hxSub ↦ ?_⟩
    let y : V₁ := V₁.orthogonalProjectionOnto x
    let t : ℝ := -⟪q₀, x⟫_ℝ
    have hxt : x = (y : E) + t • e₀ := hx_decomp_bot x
    have ht_ge_ψ : ψ y ≤ t := by
      have hg := hxSub.1.2; rw [hxt, hg_coord_bot] at hg; linarith
    have hft_le : (1 / 2 : ℝ) * α * t ^ 2 + t * ℓ y + f₀ y ≤ f x₀ := by
      have hf : f x ≤ f x₀ := hxSub.2; rwa [hxt, hf_coord] at hf
    have ht_sq_ub : (1 / 4 : ℝ) * α * t ^ 2 ≤ K_quad * (‖y‖ ^ 2 + 1) := by
      have hsq : 0 ≤ (1 / 4 : ℝ) * α * (t + 2 * ℓ y / α) ^ 2 := by positivity
      have hid : (1 / 4 : ℝ) * α * (t + 2 * ℓ y / α) ^ 2 =
          (1 / 4 : ℝ) * α * t ^ 2 + t * ℓ y + (ℓ y) ^ 2 / α := by
        have hα_ne : α ≠ 0 := hα_pos.ne'; field_simp; ring
      have hℓ_sq : (ℓ y) ^ 2 ≤ 2 * C_ℓ ^ 2 * (‖y‖ ^ 2 + 1) := by
        have h1 : (ℓ y) ^ 2 ≤ (C_ℓ * (‖y‖ + 1)) ^ 2 := by
          rw [← sq_abs (ℓ y), sq, sq]
          exact mul_le_mul (hℓ_bound y) (hℓ_bound y) (abs_nonneg _) (by positivity)
        have h2 : (‖y‖ + 1) ^ 2 ≤ 2 * (‖y‖ ^ 2 + 1) := by nlinarith [sq_nonneg (‖y‖ - 1)]
        have hC_sq : 0 ≤ C_ℓ ^ 2 := sq_nonneg _
        nlinarith [show (C_ℓ * (‖y‖ + 1)) ^ 2 = C_ℓ ^ 2 * (‖y‖ + 1) ^ 2 by ring]
      have hℓ_div : (ℓ y) ^ 2 / α ≤ (2 * C_ℓ ^ 2 / α) * (‖y‖ ^ 2 + 1) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hα_pos]; exact hℓ_sq
      have hf0_ge : -(C_f0 * (‖y‖ ^ 2 + 1)) ≤ f₀ y := by
        linarith only [neg_abs_le (f₀ y), hf₀_bound y]
      have hfx0 : f x₀ ≤ |f x₀| * (‖y‖ ^ 2 + 1) :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg ‖y‖]))
      have hring : K_quad * (‖y‖ ^ 2 + 1) =
          (2 * C_ℓ ^ 2 / α) * (‖y‖ ^ 2 + 1) + C_f0 * (‖y‖ ^ 2 + 1) +
            |f x₀| * (‖y‖ ^ 2 + 1) + (‖y‖ ^ 2 + 1) := by dsimp only [K_quad]; ring
      linarith only [hft_le, hsq, hid, hℓ_div, hf0_ge, hfx0, hring,
        show (0 : ℝ) ≤ ‖y‖ ^ 2 + 1 by positivity]
    have hy_le : ‖y‖ ≤ R_y := by
      by_contra hgt; push Not at hgt
      have h1 : 1 ≤ ‖y‖ := le_trans (le_max_left _ _) ((le_max_left _ _).trans hgt.le)
      have h2 : Real.sqrt (|M_ψ| / c_lam) + 1 ≤ ‖y‖ :=
        le_trans (le_max_right _ _) ((le_max_left _ _).trans hgt.le)
      have h3 : Real.sqrt (2 * K_quad / ((1 / 4 : ℝ) * α * c_lam ^ 2)) + 1 ≤ ‖y‖ :=
        le_trans (le_max_right _ _) hgt.le
      have hM_sq : |M_ψ| / c_lam < ‖y‖ ^ 2 := by
        have hs := Real.sq_sqrt (by positivity : 0 ≤ |M_ψ| / c_lam)
        nlinarith [Real.sqrt_nonneg (|M_ψ| / c_lam)]
      have hM_le_c : |M_ψ| ≤ c_lam * ‖y‖ ^ 2 := by
        have h' := (div_lt_iff₀ hclam_pos).mp hM_sq; linarith only [h']
      have ht_ge : c_lam * ‖y‖ ^ 2 ≤ t := by
        have hψ_lb := hM_ψ y; rw [← hψ_eq] at hψ_lb
        dsimp only [c_lam] at *; linarith only [ht_ge_ψ, hψ_lb, hM_le_c, neg_abs_le M_ψ]
      have hK_sq : 2 * K_quad / ((1 / 4 : ℝ) * α * c_lam ^ 2) < ‖y‖ ^ 2 := by
        have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * K_quad / ((1 / 4 : ℝ) * α * c_lam ^ 2))
        nlinarith [Real.sqrt_nonneg (2 * K_quad / ((1 / 4 : ℝ) * α * c_lam ^ 2))]
      have hK_mul' := (div_lt_iff₀ (by positivity : 0 < (1 / 4 : ℝ) * α * c_lam ^ 2)).mp hK_sq
      have hy2 : 1 ≤ ‖y‖ ^ 2 := by nlinarith
      have hK_y4 : 2 * K_quad * ‖y‖ ^ 2 < (1 / 4 : ℝ) * α * (c_lam * ‖y‖ ^ 2) ^ 2 := by
        have h' := mul_lt_mul_of_pos_right hK_mul' (by linarith only [hy2] : 0 < ‖y‖ ^ 2)
        have hr : ‖y‖ ^ 2 * ((1 / 4 : ℝ) * α * c_lam ^ 2) * ‖y‖ ^ 2 =
            (1 / 4 : ℝ) * α * (c_lam * ‖y‖ ^ 2) ^ 2 := by ring
        linarith only [h', hr]
      have ht_sq : (c_lam * ‖y‖ ^ 2) ^ 2 ≤ t ^ 2 := by
        rw [sq (c_lam * ‖y‖ ^ 2), sq t]
        exact mul_le_mul ht_ge ht_ge (by positivity) (le_trans (by positivity) ht_ge)
      have hq_sq : (1 / 4 : ℝ) * α * (c_lam * ‖y‖ ^ 2) ^ 2 ≤ (1 / 4 : ℝ) * α * t ^ 2 :=
        mul_le_mul_of_nonneg_left ht_sq (by positivity)
      have hKy : K_quad * (‖y‖ ^ 2 + 1) ≤ 2 * K_quad * ‖y‖ ^ 2 := by
        calc K_quad * (‖y‖ ^ 2 + 1) ≤ K_quad * (2 * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [hy2]) hK_nn
          _ = 2 * K_quad * ‖y‖ ^ 2 := by ring
      exact absurd (ht_sq_ub.trans hKy) (not_le.mpr (hK_y4.trans_le hq_sq))
    have ht_abs : |t| ≤ R_t := by
      have hK_y : K_quad * (‖y‖ ^ 2 + 1) ≤ K_quad * (R_y ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left (by gcongr) hK_nn
      have ht_div : t ^ 2 ≤ K_quad * (R_y ^ 2 + 1) / ((1 / 4 : ℝ) * α) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [ht_sq_ub, hK_y,
          show (1 / 4 : ℝ) * α * t ^ 2 = t ^ 2 * ((1 / 4 : ℝ) * α) by ring]
      have hsqrt : |t| ≤ Real.sqrt (K_quad * (R_y ^ 2 + 1) / ((1 / 4 : ℝ) * α)) := by
        calc |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
          _ ≤ Real.sqrt (K_quad * (R_y ^ 2 + 1) / ((1 / 4 : ℝ) * α)) := Real.sqrt_le_sqrt ht_div
      dsimp only [R_t]; linarith only [hsqrt]
    calc ‖x‖ = ‖(y : E) + t • e₀‖ := by rw [← hxt]
      _ ≤ ‖(y : E)‖ + ‖t • e₀‖ := norm_add_le _ _
      _ = ‖y‖ + |t| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]; rfl
      _ ≤ R_y + R_t * ‖e₀‖ := add_le_add hy_le (mul_le_mul_of_nonneg_right ht_abs (norm_nonneg e₀))
  obtain ⟨xStar, hxStar_sub, hxStar_min⟩ :=
    (isCompact_of_isClosed_isBounded hFsub_closed hFsub_bdd).exists_isMinOn
      hFsub_ne hf_quad.continuous.continuousOn
  refine ⟨xStar, hxStar_sub.1, fun x hxF ↦ ?_⟩
  by_cases hfx : f x ≤ f x₀
  · exact hxStar_min ⟨hxF, hfx⟩
  · push Not at hfx; exact hxStar_sub.2.trans hfx.le

private lemma parabolic_case_alpha_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) {m : ℕ} {a : Fin m → E →ᴬ[ℝ] ℝ}
    (hP_eq : P = {x | ∀ i : Fin m, a i x ≤ 0})
    {g f : E → ℝ} {γ δ_min : ℝ} (hδ_pos : 0 < δ_min)
    (hγ_le : ∀ x ∈ {x ∈ P | g x ≤ 0}, γ ≤ f x)
    (hγ_lt : ∀ ε : ℝ, 0 < ε → ∃ x ∈ {x ∈ P | g x ≤ 0}, f x < γ + ε)
    (hfacet_strict : ∀ x ∈ {x ∈ P | g x ≤ 0}, f x ≤ γ + δ_min / 2 →
      ∀ i : Fin m, (a i).linear ≠ 0 → a i x < 0)
    {V₁ : Submodule ℝ E} {Q₁ : V₁ →ₗ[ℝ] V₁} (hQ₁_sym : Q₁.IsSymmetric)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hV₁_coerc : ∀ y : V₁, lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q₁ y⟫_ℝ)
    {q₁_V : V₁} {c_g M_ψ : ℝ}
    (hM_ψ : ∀ y : V₁, (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 + M_ψ ≤
      (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g)
    {q₀ e₀ : E} {ψ : V₁ → ℝ}
    (hψ_eq : ∀ y : V₁, ψ y = (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g)
    (hx_decomp_bot : ∀ x : E, x = (V₁.orthogonalProjectionOnto x : E) + (-⟪q₀, x⟫_ℝ) • e₀)
    (hg_coord_bot : ∀ (y : V₁) (t : ℝ), g ((y : E) + t • e₀) = ψ y - t)
    {ℓ : V₁ →ᵃ[ℝ] ℝ} {f₀ : V₁ → ℝ} (hf₀_quad : IsQuadFun f₀)
    (hf_lin_t : ∀ (y : V₁) (t : ℝ), f ((y : E) + t • e₀) = t * ℓ y + f₀ y)
    (hm_pos : 0 < m) (ha_e₀_le : ∀ i : Fin m, (a i).linear e₀ ≤ 0) :
    ∃ xStar ∈ {x ∈ P | g x ≤ 0}, IsMinOn f {x ∈ P | g x ≤ 0} xStar := by
  classical
  let _ : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let F : Set E := {x ∈ P | g x ≤ 0}
  let g_proj : Fin m → (V₁ →ᴬ[ℝ] ℝ) := fun i ↦
    if (a i).linear e₀ = 0 then (a i).comp V₁.subtypeL.toContinuousAffineMap else 0
  let P_proj : Set V₁ := {y : V₁ | ∀ i : Fin m, g_proj i y ≤ 0}
  have hP_proj_poly : TauCeti.IsConvexPolyhedron P_proj :=
    TauCeti.isConvexPolyhedron_setOf_forall g_proj
  have hP_proj_iff : ∀ y : V₁,
      y ∈ P_proj ↔ ∀ i : Fin m, (a i).linear e₀ = 0 → a i (y : E) ≤ 0 := fun y ↦ by
    refine forall_congr' fun i ↦ ?_; dsimp [g_proj]; split_ifs with h <;> simp [h]
  have hex_ray_t : ∀ y ∈ P_proj, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → (y : E) + t • e₀ ∈ F := by
    intro y hyP
    let b_i (i : Fin m) : ℝ :=
      if (a i).linear e₀ = 0 then 0 else a i (y : E) / (-(a i).linear e₀)
    let T₀ : ℝ := max (ψ y) (Finset.univ.sup' Finset.univ_nonempty b_i)
    refine ⟨T₀, fun t ht ↦ ⟨(hP_eq ▸ fun i ↦ ?_), ?_⟩⟩
    · rw [aff_apply_zero (a i) ((y : E) + t • e₀), map_add, map_smul, smul_eq_mul]
      have h0_eq : (a i).linear (y : E) + a i 0 = a i (y : E) :=
        (aff_apply_zero (a i) (y : E)).symm
      by_cases hi0 : (a i).linear e₀ = 0
      · rw [hi0, mul_zero, add_zero, h0_eq]; exact (hP_proj_iff y).mp hyP i hi0
      · have hi_neg : (a i).linear e₀ < 0 := lt_of_le_of_ne (ha_e₀_le i) hi0
        have hbi_le : a i (y : E) / (-(a i).linear e₀) ≤ t := by
          have hb := (Finset.le_sup' b_i (Finset.mem_univ i)).trans ((le_max_right _ _).trans ht)
          simp only [b_i, hi0, ↓reduceIte] at hb; exact hb
        have hmul := (div_le_iff₀ (by linarith only [hi_neg])).mp hbi_le
        nlinarith only [hmul, h0_eq]
    · rw [hg_coord_bot]; linarith only [(le_max_left _ _).trans ht]
  have hℓ_nn : ∀ y ∈ P_proj, 0 ≤ ℓ y := fun y hyP ↦ by
    by_contra hneg; push Not at hneg
    obtain ⟨T₀, hT₀⟩ := hex_ray_t y hyP
    let t : ℝ := max T₀ ((|f₀ y| + |γ| + 1) / (-ℓ y) + 1)
    have h1 := hγ_le _ (hT₀ t (le_max_left _ _)); rw [hf_lin_t] at h1
    have h2 : (|f₀ y| + |γ| + 1) / (-ℓ y) ≤ t := by
      have h := le_max_right T₀ ((|f₀ y| + |γ| + 1) / (-ℓ y) + 1)
      dsimp only [t] at h ⊢; linarith only [h]
    have hdiv : |f₀ y| + |γ| + 1 ≤ (-ℓ y) * t := by
      have h' := (div_le_iff₀ (by linarith only [hneg])).mp h2; nlinarith only [h']
    linarith only [h1, hdiv, show (-ℓ y) * t = -(t * ℓ y) by ring, neg_abs_le γ, le_abs_self (f₀ y)]
  let S_valid : Set V₁ := {y ∈ P_proj | (y : E) + ψ y • e₀ ∈ P}
  have hS_closed : IsClosed S_valid :=
    hP_proj_poly.isClosed.inter (hP.isClosed.preimage (by
      have hψ_cont : Continuous ψ := by
        rw [show ψ = fun y : V₁ ↦ (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g from
          funext hψ_eq]
        fun_prop
      fun_prop))
  have hS_sub : S_valid ⊆ P_proj := fun _ hy ↦ hy.1
  let I_neg : Finset (Fin m) := Finset.univ.filter fun i ↦ (a i).linear e₀ ≠ 0
  let μ_min : ℝ := if hI : I_neg.Nonempty then
    I_neg.inf' hI (fun i ↦ -(a i).linear e₀) else 1
  have hμ_pos : 0 < μ_min := by
    dsimp [μ_min]; split_ifs with hI
    · exact (Finset.lt_inf'_iff hI).mpr fun i hi ↦
        neg_pos.mpr (lt_of_le_of_ne (ha_e₀_le i) (Finset.mem_filter.mp hi).2)
    · exact zero_lt_one
  let C_a : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m ↦ ‖(a i).linear.toContinuousLinearMap‖ + |a i 0|) + 1
  let R₀ : ℝ := max 1 ((C_a + μ_min * |M_ψ| + 1) / (μ_min * ((1 / 4 : ℝ) * lam₀)))
  have hR₀ : ∀ y ∈ P_proj, R₀ ≤ ‖y‖ → y ∈ S_valid := by
    intro y hyP hnorm; refine ⟨hyP, hP_eq ▸ fun i ↦ ?_⟩
    rw [aff_apply_zero (a i) ((y : E) + ψ y • e₀), map_add, map_smul, smul_eq_mul]
    have h0_eq : (a i).linear (y : E) + a i 0 = a i (y : E) :=
      (aff_apply_zero (a i) (y : E)).symm
    by_cases hi0 : (a i).linear e₀ = 0
    · rw [hi0, mul_zero, add_zero, h0_eq]; exact (hP_proj_iff y).mp hyP i hi0
    · have hiI : i ∈ I_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
      have hμ_le : μ_min ≤ -(a i).linear e₀ := by
        simp only [μ_min, show I_neg.Nonempty from ⟨i, hiI⟩, ↓reduceDIte]
        exact Finset.inf'_le (fun j ↦ -(a j).linear e₀) hiI
      have hay_le : a i (y : E) ≤ C_a * ‖y‖ := by
        have h1 : |(a i).linear (y : E)| ≤ ‖(a i).linear.toContinuousLinearMap‖ * ‖y‖ :=
          (a i).linear.toContinuousLinearMap.le_opNorm _
        have h2 : ‖(a i).linear.toContinuousLinearMap‖ + |a i 0| ≤ C_a :=
          (Finset.le_sup' (fun j : Fin m ↦ ‖(a j).linear.toContinuousLinearMap‖ + |a j 0|)
            (Finset.mem_univ i)).trans (by linarith only)
        have hy1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hnorm
        rw [← h0_eq]; nlinarith [le_abs_self ((a i).linear (y : E)),
          le_abs_self (a i 0), norm_nonneg (a i).linear.toContinuousLinearMap, abs_nonneg (a i 0)]
      have hψ_lb := hM_ψ y; rw [← hψ_eq] at hψ_lb
      have hR_le : (C_a + μ_min * |M_ψ| + 1) / (μ_min * ((1 / 4 : ℝ) * lam₀)) ≤ ‖y‖ :=
        (le_max_right _ _).trans hnorm
      have hmul1 := (div_le_iff₀ (by positivity)).mp hR_le
      have hy1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hnorm
      have hmul2 : (C_a + μ_min * |M_ψ| + 1) * ‖y‖ ≤
          μ_min * ((1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2) := by nlinarith
      have h_cancel : C_a * ‖y‖ + μ_min * |M_ψ| ≤ μ_min * ((1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2) := by
        have h1 : μ_min * |M_ψ| ≤ μ_min * |M_ψ| * ‖y‖ :=
          le_mul_of_one_le_right (by positivity) hy1
        linarith only [hmul2, h1, show (C_a + μ_min * |M_ψ| + 1) * ‖y‖ =
          C_a * ‖y‖ + μ_min * |M_ψ| * ‖y‖ + ‖y‖ by ring, show (0 : ℝ) ≤ ‖y‖ from norm_nonneg y]
      have ha_sum : (a i).linear (y : E) + ψ y * (a i).linear e₀ + a i 0 =
          a i (y : E) + ψ y * (a i).linear e₀ := by linarith only [h0_eq]
      by_cases hψ_nn : 0 ≤ ψ y
      · have hp1 := mul_le_mul_of_nonneg_left (by linarith only [hμ_le] :
          (a i).linear e₀ ≤ -μ_min) hψ_nn
        have hp2 := mul_le_mul_of_nonpos_right hψ_lb (by linarith only [hμ_pos] : -μ_min ≤ 0)
        have hM_le : μ_min * (-M_ψ) ≤ μ_min * |M_ψ| :=
          mul_le_mul_of_nonneg_left (neg_le_abs M_ψ) hμ_pos.le
        linarith only [ha_sum, hay_le, hp1, hp2, hM_le, h_cancel,
          show ((1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 + M_ψ) * (-μ_min) =
            -(μ_min * ((1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2)) + μ_min * (-M_ψ) by ring]
      · push Not at hψ_nn
        have h_abs : μ_min * ((1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2) < μ_min * |M_ψ| :=
          mul_lt_mul_of_pos_left (by linarith only [hψ_lb, hψ_nn, neg_abs_le M_ψ]) hμ_pos
        have hCa_nn : 0 ≤ C_a * ‖y‖ := mul_nonneg (le_trans (by positivity)
          ((Finset.le_sup' (fun j : Fin m ↦ ‖(a j).linear.toContinuousLinearMap‖ + |a j 0|)
            (Finset.mem_univ ⟨0, hm_pos⟩)).trans (by linarith only : _ ≤ C_a))) (norm_nonneg y)
        linarith only [h_cancel, h_abs, hCa_nn]
  have happrox : ∀ k : ℕ, ∃ y ∈ S_valid, ψ y * ℓ y + f₀ y ≤ γ + 1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := min (δ_min / 2) (1 / ((k : ℝ) + 1))
    obtain ⟨x, hxF, hfx_lt⟩ := hγ_lt ε (lt_min (by positivity) (by positivity))
    let y : V₁ := V₁.orthogonalProjectionOnto x
    let t : ℝ := -⟪q₀, x⟫_ℝ
    have hxt : x = (y : E) + t • e₀ := hx_decomp_bot x
    have hxP_all : ∀ j : Fin m, a j x ≤ 0 := by have h := hxF.1; rwa [hP_eq] at h
    have hft : f x = t * ℓ y + f₀ y := by rw [hxt, hf_lin_t]
    have ht_ge_ψ : ψ y ≤ t := by
      have hg := hxF.2; rw [hxt, hg_coord_bot] at hg; linarith
    have hy_proj : y ∈ P_proj := (hP_proj_iff y).mpr fun i hi0 ↦ by
      have h1 : a i ((y : E) + t • e₀) ≤ 0 := by rw [← hxt]; exact hxP_all i
      rw [aff_apply_zero (a i) ((y : E) + t • e₀), map_add, map_smul, smul_eq_mul, hi0,
        mul_zero, add_zero, ← aff_apply_zero (a i) (y : E)] at h1
      exact h1
    have hy_valid : y ∈ S_valid := by
      refine ⟨hy_proj, ?_⟩
      by_contra hnotP
      have hnotP' : ¬∀ i : Fin m, a i ((y : E) + ψ y • e₀) ≤ 0 := fun h ↦ hnotP (hP_eq ▸ h)
      push Not at hnotP'
      let J_viol : Finset (Fin m) :=
        Finset.univ.filter fun j ↦ 0 < a j ((y : E) + ψ y • e₀)
      have hJ_ne : J_viol.Nonempty := by
        obtain ⟨j, hj⟩ := hnotP'; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let θ_hit (j : Fin m) : ℝ := (-a j x) / (a j ((y : E) + ψ y • e₀) - a j x)
      let θStar : ℝ := J_viol.inf' hJ_ne θ_hit
      obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hJ_ne θ_hit
      have hj₀_pos : 0 < a j₀ ((y : E) + ψ y • e₀) := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_le : a j₀ x ≤ 0 := hxP_all j₀
      have hθ_nn : 0 ≤ θStar := by
        dsimp only [θStar]; rw [Finset.le_inf'_iff]; intro j hj
        exact div_nonneg (by linarith [hxP_all j])
          (by linarith [hxP_all j, (Finset.mem_filter.mp hj).2])
      have hθ_lt1 : θStar < 1 := by
        have hle := Finset.inf'_le θ_hit hj₀_mem
        have hlt : θ_hit j₀ < 1 := by dsimp [θ_hit]; rw [div_lt_one (by linarith)]; linarith
        linarith
      let tStar : ℝ := (1 - θStar) * t + θStar * ψ y
      let z : E := (y : E) + tStar • e₀
      have hz_aff : ∀ j : Fin m,
          a j z = (1 - θStar) * a j x + θStar * a j ((y : E) + ψ y • e₀) := fun j ↦ by
        have hz_combo : z = (1 - θStar) • x + θStar • ((y : E) + ψ y • e₀) := by
          dsimp [z, tStar]; rw [hxt]; module
        rw [hz_combo, aff_apply_zero (a j) _, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          aff_apply_zero (a j) x, aff_apply_zero (a j) ((y : E) + ψ y • e₀)]
        ring
      have hzP : z ∈ P := hP_eq ▸ fun j ↦ by
        rw [hz_aff j]
        have hjx : a j x ≤ 0 := hxP_all j
        by_cases hj : j ∈ J_viol
        · have hjp : 0 < a j ((y : E) + ψ y • e₀) := (Finset.mem_filter.mp hj).2
          have hle := Finset.inf'_le θ_hit hj; dsimp [θ_hit] at hle
          have hmul := (le_div_iff₀ (by linarith)).mp hle; nlinarith
        · have hjp : a j ((y : E) + ψ y • e₀) ≤ 0 := not_lt.mp fun hgt ↦
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
          nlinarith
      have hzg : g z ≤ 0 := by dsimp [z]; rw [hg_coord_bot]; dsimp [tStar]; nlinarith
      have hfz : f z ≤ γ + δ_min / 2 := by
        dsimp [z]; rw [hf_lin_t]
        have h1 : tStar ≤ t := by dsimp [tStar]; nlinarith
        have h2 : tStar * ℓ y + f₀ y ≤ t * ℓ y + f₀ y := by
          have hℓ := hℓ_nn y hy_proj; gcongr
        have hε_le : ε ≤ δ_min / 2 := min_le_left _ _
        linarith only [h2, hft, hfx_lt, hε_le]
      have hj₀_lin : (a j₀).linear ≠ 0 := fun hlin0 ↦ by
        have h1 := aff_apply_zero (a j₀) x
        have h2 := aff_apply_zero (a j₀) ((y : E) + ψ y • e₀)
        rw [hlin0] at h1 h2; simp at h1 h2; linarith
      have hz_j₀_zero : a j₀ z = 0 := by
        rw [hz_aff j₀]
        have hden : a j₀ ((y : E) + ψ y • e₀) - a j₀ x ≠ 0 := by linarith
        have hθ_eq : θStar = θ_hit j₀ := hj₀_eq
        have hmul : θStar * (a j₀ ((y : E) + ψ y • e₀) - a j₀ x) = -a j₀ x := by
          rw [hθ_eq, div_mul_cancel₀ _ hden]
        linarith
      exact (hfacet_strict z ⟨hzP, hzg⟩ hfz j₀ hj₀_lin).ne hz_j₀_zero
    refine ⟨y, hy_valid, ?_⟩
    have h1 : ψ y * ℓ y + f₀ y ≤ t * ℓ y + f₀ y := by
      have hℓ := hℓ_nn y hy_proj; gcongr
    have hε_le : ε ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    linarith only [h1, hft, hfx_lt, hε_le]
  have hS_ne : S_valid.Nonempty := ⟨(happrox 0).choose, (happrox 0).choose_spec.1⟩
  have hbdd_S : BddBelow
      ((fun y : V₁ ↦ ((1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g) * ℓ y + f₀ y) ''
        S_valid) := by
    refine ⟨γ, ?_⟩; rintro _ ⟨y, hyS, rfl⟩; dsimp only
    rw [← hψ_eq y, ← hf_lin_t]
    exact hγ_le _ ⟨hyS.2, by rw [hg_coord_bot y (ψ y)]; linarith⟩
  obtain ⟨yStar, hyStar_S, hyStar_min⟩ := PaperLib.Optimization.exists_isMinOn_parabolic_section
    (Module.finrank ℝ V₁) rfl hP_proj_poly hQ₁_sym hlam₀ hV₁_coerc
    q₁_V c_g ℓ hℓ_nn hf₀_quad hS_closed hS_ne hS_sub R₀ hR₀ hbdd_S
  refine ⟨(yStar : E) + ψ yStar • e₀, ⟨hyStar_S.2, by rw [hg_coord_bot]; linarith⟩,
    fun x hxF ↦ ?_⟩
  have hle_γ : f ((yStar : E) + ψ yStar • e₀) ≤ γ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    obtain ⟨y_k, hy_kS, hy_k_val⟩ := happrox k
    have hstep : ((1 / 2 : ℝ) * ⟪yStar, Q₁ yStar⟫_ℝ + ⟪q₁_V, yStar⟫_ℝ + c_g) * ℓ yStar + f₀ yStar ≤
        ((1 / 2 : ℝ) * ⟪y_k, Q₁ y_k⟫_ℝ + ⟪q₁_V, y_k⟫_ℝ + c_g) * ℓ y_k + f₀ y_k :=
      hyStar_min hy_kS
    rw [← hψ_eq yStar, ← hψ_eq y_k, ← hf_lin_t yStar (ψ yStar)] at hstep
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfrac : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]; have h2 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk; nlinarith
    linarith only [hstep, hy_k_val, hfrac]
  exact hle_γ.trans (hγ_le x hxF)

private lemma parabolic_case_not_rec
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {m : ℕ} {a : Fin m → E →ᴬ[ℝ] ℝ}
    (hP_eq : P = {x | ∀ i : Fin m, a i x ≤ 0})
    {g f : E → ℝ} (hF_closed : IsClosed {x ∈ P | g x ≤ 0}) (hf_quad : IsQuadFun f)
    {V₁ : Submodule ℝ E} {Q : E →ₗ[ℝ] E} {Q₁ : V₁ →ₗ[ℝ] V₁}
    {q₁_V : V₁} {c_g lam₀ M_ψ : ℝ} (hlam₀ : 0 < lam₀)
    (hM_ψ : ∀ y : V₁, (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 + M_ψ ≤
      (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g)
    {q₀ e₀ : E} {ψ : V₁ → ℝ}
    (hψ_eq : ∀ y : V₁, ψ y = (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g)
    (he₀_V₀ : e₀ ∈ LinearMap.ker Q) (hq₀_e₀ : ⟪q₀, e₀⟫_ℝ = -1)
    (hg_orth_shift : ∀ (x v : E), v ∈ LinearMap.ker Q → g (x + v) = g x + ⟪q₀, v⟫_ℝ)
    (hx_decomp_bot : ∀ x : E, x = (V₁.orthogonalProjectionOnto x : E) + (-⟪q₀, x⟫_ℝ) • e₀)
    (hg_coord_bot : ∀ (y : V₁) (t : ℝ), g ((y : E) + t • e₀) = ψ y - t)
    (hrec : e₀ ∉ Set.recessionCone ℝ {x ∈ P | g x ≤ 0})
    (hne : {x ∈ P | g x ≤ 0}.Nonempty) :
    ∃ xStar ∈ {x ∈ P | g x ≤ 0}, IsMinOn f {x ∈ P | g x ≤ 0} xStar := by
  let F : Set E := {x ∈ P | g x ≤ 0}
  have hex_i₀ : ∃ i₀ : Fin m, 0 < (a i₀).linear e₀ := by
    by_contra hno; push Not at hno; apply hrec
    rw [Set.mem_recessionCone]; intro x hxF s hs
    refine ⟨hP_eq ▸ fun i ↦ ?_, ?_⟩
    · change a i (x + s • e₀) ≤ 0
      rw [aff_apply_zero (a i) (x + s • e₀), map_add, map_smul, smul_eq_mul]
      have h0 : (a i).linear x + a i 0 = a i x := (aff_apply_zero (a i) x).symm
      nlinarith [(hP_eq ▸ hxF.1) i, h0, mul_nonpos_of_nonneg_of_nonpos hs (hno i)]
    · rw [hg_orth_shift x (s • e₀) ((LinearMap.ker Q).smul_mem s he₀_V₀),
        inner_smul_right, hq₀_e₀]; linarith [hxF.2]
  obtain ⟨i₀, hi₀_pos⟩ := hex_i₀
  let C_a : ℝ := (‖(a i₀).linear.toContinuousLinearMap‖ + |a i₀ 0| + 1) / (a i₀).linear e₀
  have hCa_pos : 0 < C_a := by dsimp only [C_a]; positivity
  let R_y : ℝ := max 1 ((2 * C_a + |M_ψ| + 1) / ((1 / 4 : ℝ) * lam₀))
  let R_t : ℝ := max (|M_ψ| + 1) (C_a * (R_y + 1))
  have hF_bdd : Bornology.IsBounded F := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R_y + R_t * ‖e₀‖, fun x hxF ↦ ?_⟩
    let y : V₁ := V₁.orthogonalProjectionOnto x
    let t : ℝ := -⟪q₀, x⟫_ℝ
    have hxt : x = (y : E) + t • e₀ := hx_decomp_bot x
    have ht_ge_ψ : ψ y ≤ t := by
      have hg := hxF.2; rw [hxt, hg_coord_bot] at hg; linarith
    have ht_le_Ca : t ≤ C_a * (‖y‖ + 1) := by
      have hxP : a i₀ x ≤ 0 := (hP_eq ▸ hxF.1) i₀
      have h1 : a i₀ ((y : E) + t • e₀) ≤ 0 := by rwa [← hxt]
      rw [aff_apply_zero (a i₀) ((y : E) + t • e₀), map_add, map_smul, smul_eq_mul] at h1
      have h2 : |(a i₀).linear (y : E)| ≤ ‖(a i₀).linear.toContinuousLinearMap‖ * ‖y‖ :=
        (a i₀).linear.toContinuousLinearMap.le_opNorm _
      have hmul : t * (a i₀).linear e₀ ≤
          (‖(a i₀).linear.toContinuousLinearMap‖ + |a i₀ 0| + 1) * (‖y‖ + 1) := by
        nlinarith [neg_abs_le ((a i₀).linear (y : E)), neg_abs_le (a i₀ 0),
          norm_nonneg (a i₀).linear.toContinuousLinearMap, abs_nonneg (a i₀ 0), norm_nonneg y]
      have hdiv := (le_div_iff₀ hi₀_pos).mpr hmul
      dsimp only [C_a]; rw [div_mul_eq_mul_div]; exact hdiv
    have hy_le : ‖y‖ ≤ R_y := by
      by_contra hgt; push Not at hgt
      have h1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hgt.le
      have h2 : (2 * C_a + |M_ψ| + 1) / ((1 / 4 : ℝ) * lam₀) < ‖y‖ :=
        (le_max_right _ _).trans_lt hgt
      have hmul_lt := (div_lt_iff₀ (by positivity : 0 < (1 / 4 : ℝ) * lam₀)).mp h2
      have hψ_lb := hM_ψ y; rw [← hψ_eq] at hψ_lb
      have h1_lt : (2 * C_a + |M_ψ| + 1) * ‖y‖ < (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 := by
        calc (2 * C_a + |M_ψ| + 1) * ‖y‖ < (‖y‖ * ((1 / 4 : ℝ) * lam₀)) * ‖y‖ :=
              mul_lt_mul_of_pos_right hmul_lt (by linarith only [h1])
          _ = (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 := by ring
      have ht_2Ca : t ≤ 2 * C_a * ‖y‖ := by
        have hCa_1 : C_a ≤ C_a * ‖y‖ := le_mul_of_one_le_right hCa_pos.le h1
        linarith only [ht_le_Ca, hCa_1, show C_a * (‖y‖ + 1) = C_a * ‖y‖ + C_a by ring]
      have hM_le : |M_ψ| ≤ |M_ψ| * ‖y‖ := le_mul_of_one_le_right (abs_nonneg M_ψ) h1
      linarith only [h1_lt, ht_2Ca, hM_le, ht_ge_ψ, hψ_lb, neg_abs_le M_ψ,
        show (2 * C_a + |M_ψ| + 1) * ‖y‖ = 2 * C_a * ‖y‖ + |M_ψ| * ‖y‖ + ‖y‖ by ring,
        show (0 : ℝ) ≤ ‖y‖ from norm_nonneg y]
    have ht_abs : |t| ≤ R_t := by
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have hψ_lb := hM_ψ y; rw [← hψ_eq] at hψ_lb
        have hq_nn : 0 ≤ (1 / 4 : ℝ) * lam₀ * ‖y‖ ^ 2 := by positivity
        linarith only [ht_ge_ψ, hψ_lb, hq_nn, neg_abs_le M_ψ,
          le_max_left (|M_ψ| + 1) (C_a * (R_y + 1))]
      · have h1 : t ≤ C_a * (R_y + 1) :=
          ht_le_Ca.trans (mul_le_mul_of_nonneg_left (by linarith only [hy_le]) hCa_pos.le)
        exact h1.trans (le_max_right _ _)
    calc ‖x‖ = ‖(y : E) + t • e₀‖ := by rw [← hxt]
      _ ≤ ‖(y : E)‖ + ‖t • e₀‖ := norm_add_le _ _
      _ = ‖y‖ + |t| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]; rfl
      _ ≤ R_y + R_t * ‖e₀‖ := add_le_add hy_le (mul_le_mul_of_nonneg_right ht_abs (norm_nonneg e₀))
  exact (isCompact_of_isClosed_isBounded hF_closed hF_bdd).exists_isMinOn
    hne hf_quad.continuous.continuousOn

private lemma exists_isMinOn_parabolic_ind :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ {P : Set E}, TauCeti.IsConvexPolyhedron P →
      ∀ {g : E → ℝ}, IsQuadFun g → ConvexOn ℝ Set.univ g →
      ∀ {f : E → ℝ}, IsQuadFun f →
      ({x ∈ P | g x ≤ 0}).Nonempty →
      BddBelow (f '' {x ∈ P | g x ≤ 0}) →
      ∃ xStar ∈ {x ∈ P | g x ≤ 0}, IsMinOn f {x ∈ P | g x ≤ 0} xStar := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hn P hP g hg_quad hg_conv f hf_quad hne hbdd
    let F : Set E := {x ∈ P | g x ≤ 0}
    let γ : ℝ := sInf (f '' F)
    have hF_closed : IsClosed F :=
      hP.isClosed.inter (isClosed_le hg_quad.continuous continuous_const)
    have hγ_le : ∀ x ∈ F, γ ≤ f x := fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩
    by_cases hn0 : n = 0
    · subst hn0; have : Subsingleton E := Module.finrank_zero_iff.mp hn
      obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨x₀, hx₀, fun x _ ↦ le_of_eq (congrArg f (Subsingleton.elim x₀ x))⟩
    · obtain ⟨m₀, a₀, hP_eq₀⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
      let m : ℕ := m₀ + 1
      let a : Fin m → E →ᴬ[ℝ] ℝ := Fin.cons 0 a₀
      have hP_eq : P = {x | ∀ i : Fin m, a i x ≤ 0} := by
        rw [hP_eq₀]; ext x; simp [m, a, Fin.forall_fin_succ]
      let F_fac : Fin m → Set E := fun i ↦ F ∩ {x : E | a i x = 0}
      have hex_fac : ∀ i : Fin m, (a i).linear ≠ 0 → (F_fac i).Nonempty →
          ∃ x_i ∈ F_fac i, IsMinOn f (F_fac i) x_i := by
        intro i hi_lin ⟨z₀, hz₀F, hz₀H⟩
        let L_i : Submodule ℝ E := LinearMap.ker (a i).linear
        have hLi_ne_top : L_i ≠ ⊤ := fun htop ↦ hi_lin (LinearMap.ext fun v ↦ by
          have hv : v ∈ (⊤ : Submodule ℝ E) := Submodule.mem_top
          rw [← htop] at hv; exact LinearMap.mem_ker.mp hv)
        have hLi_lt : Module.finrank ℝ L_i < n := hn ▸ Submodule.finrank_lt hLi_ne_top
        let T_i : L_i →ᵃ[ℝ] E :=
          { toFun := fun w ↦ z₀ + (w : E)
            linear := L_i.subtype
            map_vadd' := fun w v ↦ by
              change z₀ + ((v : E) + (w : E)) = (v : E) + (z₀ + (w : E)); abel }
        have hTi_cont : Continuous T_i := by dsimp [T_i]; fun_prop
        have hTi_H : ∀ w : L_i, a i (T_i w) = 0 := fun w ↦ by
          change a i (z₀ + (w : E)) = 0
          rw [aff_apply_zero (a i) (z₀ + (w : E)), map_add, LinearMap.mem_ker.mp w.2, add_zero,
            ← aff_apply_zero (a i) z₀]; exact hz₀H
        have hpre_i : {w | w ∈ (⟨T_i, hTi_cont⟩ : L_i →ᴬ[ℝ] E) ⁻¹' P ∧ (g ∘ T_i) w ≤ 0} =
            T_i ⁻¹' F := rfl
        have hsub_i : (f ∘ T_i) ''
            {w | w ∈ (⟨T_i, hTi_cont⟩ : L_i →ᴬ[ℝ] E) ⁻¹' P ∧ (g ∘ T_i) w ≤ 0} ⊆ f '' F := by
          rintro _ ⟨w, hw, rfl⟩; exact ⟨T_i w, hw, rfl⟩
        obtain ⟨w_i, hw_iF, hw_imin⟩ := ih (Module.finrank ℝ L_i) hLi_lt rfl
          (hP.preimage ⟨T_i, hTi_cont⟩) (hg_quad.comp_affineMap T_i)
          (convexOn_comp_affineMap hg_conv T_i) (hf_quad.comp_affineMap T_i)
          ⟨0, by rw [hpre_i]; change T_i 0 ∈ F; have h0 : T_i 0 = z₀ := by dsimp [T_i]; simp
                 rwa [h0]⟩
          (hbdd.mono hsub_i)
        rw [hpre_i] at hw_iF hw_imin
        refine ⟨T_i w_i, ⟨hw_iF, hTi_H w_i⟩, fun z ⟨hzF, hzH⟩ ↦ ?_⟩
        have hmem_L : z - z₀ ∈ L_i := by
          rw [LinearMap.mem_ker]
          have h1 := (a i).linear_apply_vsub z z₀; simp only [vsub_eq_sub] at h1
          linarith only [h1, show (a i : E →ᵃ[ℝ] ℝ) z = 0 from hzH,
            show (a i : E →ᵃ[ℝ] ℝ) z₀ = 0 from hz₀H]
        let w_z : L_i := ⟨z - z₀, hmem_L⟩
        have hTwz : T_i w_z = z := by dsimp [T_i, w_z]; abel
        exact hw_imin (by change T_i w_z ∈ F; rwa [hTwz]) |>.trans (by simp [hTwz])
      classical
      let I_act : Finset (Fin m) :=
        Finset.univ.filter fun i ↦ (a i).linear ≠ 0 ∧ (F_fac i).Nonempty
      choose x_fac hx_fac_mem hx_fac_min using
        fun i (hi : i ∈ I_act) ↦ hex_fac i (Finset.mem_filter.mp hi).2.1
          (Finset.mem_filter.mp hi).2.2
      by_cases hex_att : ∃ (i : Fin m) (hi : i ∈ I_act), f (x_fac i hi) ≤ γ
      · obtain ⟨i, hi, hle⟩ := hex_att
        exact ⟨x_fac i hi, (hx_fac_mem i hi).1, fun x hx ↦ hle.trans (hγ_le x hx)⟩
      · push Not at hex_att
        let δ_min : ℝ := if hI : I_act.Nonempty then
          I_act.attach.inf' hI.attach (fun i ↦ f (x_fac i.1 i.2) - γ) else 1
        have hδ_pos : 0 < δ_min := by
          dsimp [δ_min]; split_ifs with hI
          · exact (Finset.lt_inf'_iff hI.attach).mpr fun i _ ↦ sub_pos.mpr (hex_att i.1 i.2)
          · exact zero_lt_one
        have hfacet_strict : ∀ x ∈ F, f x ≤ γ + δ_min / 2 →
            ∀ i : Fin m, (a i).linear ≠ 0 → a i x < 0 := fun x hxF hfx i hi_lin ↦ by
          have hle0 : a i x ≤ 0 := (hP_eq ▸ hxF.1) i
          refine lt_of_le_of_ne hle0 fun heq0 ↦ ?_
          have hiI : i ∈ I_act := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lin, ⟨x, hxF, heq0⟩⟩
          have hδ_le : δ_min ≤ f (x_fac i hiI) - γ := by
            simp only [δ_min, show I_act.Nonempty from ⟨i, hiI⟩, ↓reduceDIte]
            exact Finset.inf'_le (fun j : {x // x ∈ I_act} ↦ f (x_fac j.1 j.2) - γ)
              (Finset.mem_attach I_act ⟨i, hiI⟩)
          have hmin_i : f (x_fac i hiI) ≤ f x := hx_fac_min i hiI ⟨hxF, heq0⟩
          linarith only [hδ_pos, hδ_le, hmin_i, hfx]
        obtain ⟨Q, q, c_g, hQ, hg_eq⟩ := isQuadFun_iff_exists_isSymmetric.mp hg_quad
        have hQ_psd : ∀ x : E, 0 ≤ ⟪x, Q x⟫_ℝ := fun x ↦
          convexOn_univ_quad_psd q c_g (by convert hg_conv using 2; exact (hg_eq _).symm) x
        obtain ⟨lam₀, hlam₀, hQ_coerc⟩ := PaperLib.LinearMap.exists_pos_coercive_on_range hQ hQ_psd
        let V₁ : Submodule ℝ E := LinearMap.range Q
        let V₀ : Submodule ℝ E := LinearMap.ker Q
        have hV₁_orth : V₁ᗮ = V₀ := PaperLib.LinearMap.isSymmetric_ker_eq_orthogonal_range hQ
        let q₁ : E := V₁.starProjection q
        let q₀ : E := q - q₁
        have hq₁_mem : q₁ ∈ V₁ := V₁.starProjection_apply_mem q
        have hq₀_orth : q₀ ∈ V₁ᗮ := V₁.sub_starProjection_mem_orthogonal q
        have hq₀_ker : q₀ ∈ V₀ := hV₁_orth ▸ hq₀_orth
        have hg_orth_shift : ∀ (x v : E), v ∈ V₀ → g (x + v) = g x + ⟪q₀, v⟫_ℝ := by
          intro x v hv
          have hQv : Q v = 0 := LinearMap.mem_ker.mp hv
          have hvQx : ⟪v, Q x⟫_ℝ = 0 := by rw [← hQ v x, hQv, inner_zero_left]
          have hq₁_v : ⟪q₁, v⟫_ℝ = 0 := by
            have hv_orth : v ∈ V₁ᗮ := by rwa [hV₁_orth]
            exact hv_orth q₁ hq₁_mem
          have hq_split : q = q₁ + q₀ := by dsimp [q₀]; abel
          rw [hg_eq (x + v), hg_eq x, map_add, hQv, add_zero, inner_add_left,
            hq_split, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
            hq₁_v, hvQx]
          ring
        by_cases hq₀ : q₀ = 0
        · exact parabolic_case_q0_zero hP hg_quad hf_quad hg_eq hlam₀ hQ_coerc
            hq₁_mem hq₀ hg_orth_shift hV₁_orth hne hbdd
        · let e₀ : E := (-(‖q₀‖ ^ 2)⁻¹) • q₀
          have hq₀_norm_ne : ‖q₀‖ ≠ 0 := norm_ne_zero_iff.mpr hq₀
          have he₀_V₀ : e₀ ∈ V₀ := V₀.smul_mem _ hq₀_ker
          have hq₀_e₀ : ⟪q₀, e₀⟫_ℝ = -1 := by
            dsimp [e₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
          let U_span : Submodule ℝ E := V₁ ⊔ Submodule.span ℝ {e₀}
          let W : Submodule ℝ E := U_spanᗮ
          have hW_le_V₀ : W ≤ V₀ := hV₁_orth ▸ Submodule.orthogonal_le le_sup_left
          have hq₀_U : q₀ ∈ U_span := Submodule.mem_sup_right
            (Submodule.mem_span_singleton.mpr ⟨-(‖q₀‖ ^ 2), by
              dsimp [e₀]; rw [smul_smul]
              have : (-(‖q₀‖ ^ 2)) * (-(‖q₀‖ ^ 2)⁻¹) = 1 := by field_simp
              rw [this, one_smul]⟩)
          have hx_decomp : ∀ x : E,
              x = (V₁.orthogonalProjectionOnto x : E) + (-⟪q₀, x⟫_ℝ) • e₀ +
                (W.orthogonalProjectionOnto x : E) := by
            intro x
            let u : E := U_span.starProjection x
            let w : E := x - u
            have hu_mem : u ∈ U_span := U_span.starProjection_apply_mem x
            have hw_orth : w ∈ U_spanᗮ := U_span.sub_starProjection_mem_orthogonal x
            have hw_eq : w = (W.orthogonalProjectionOnto x : E) := by
              have hsum : u + (W.orthogonalProjectionOnto x : E) = x :=
                U_span.starProjection_add_starProjection_orthogonal x
              exact (eq_sub_of_add_eq' hsum).symm
            obtain ⟨y_u, hy_u, z_u, hz_u, hyz_eq⟩ := Submodule.mem_sup.mp hu_mem
            obtain ⟨t_u, rfl⟩ := Submodule.mem_span_singleton.mp hz_u
            have hxu : x = y_u + t_u • e₀ + w := by dsimp [w]; rw [← hyz_eq]; abel
            have hy_eq : (V₁.orthogonalProjectionOnto x : E) = y_u := by
              have hsub : V₁.orthogonalProjectionOnto x = (⟨y_u, hy_u⟩ : V₁) := by
                refine ext_inner_right ℝ fun y' ↦ ?_
                rw [inner_orthogonalProjectionOnto_eq, hxu, inner_add_left, inner_add_left,
                  inner_smul_left]
                have he₀_orth : e₀ ∈ V₁ᗮ := hV₁_orth.symm ▸ he₀_V₀
                have hw_V₁ : w ∈ V₁ᗮ := hV₁_orth.symm ▸ hW_le_V₀ hw_orth
                have hy1 : ⟪e₀, (y' : E)⟫_ℝ = 0 :=
                  (real_inner_comm (y' : E) e₀).trans (he₀_orth (y' : E) y'.2)
                have hy2 : ⟪w, (y' : E)⟫_ℝ = 0 :=
                  (real_inner_comm (y' : E) w).trans (hw_V₁ (y' : E) y'.2)
                rw [hy1, hy2]; simp [conj_trivial]
              exact congrArg Subtype.val hsub
            have ht_eq : -⟪q₀, x⟫_ℝ = t_u := by
              have hqy : ⟪q₀, y_u⟫_ℝ = 0 := (real_inner_comm y_u q₀).trans (hq₀_orth y_u hy_u)
              have hqw : ⟪q₀, w⟫_ℝ = 0 := hw_orth q₀ hq₀_U
              rw [hxu, inner_add_right, inner_add_right, inner_smul_right, hqy, hq₀_e₀, hqw]; ring
            rw [hy_eq, ht_eq, ← hw_eq]; exact hxu
          let ψ : V₁ → ℝ := fun y ↦
            (1 / 2 : ℝ) * ⟪(y : E), Q (y : E)⟫_ℝ + ⟪q₁, (y : E)⟫_ℝ + c_g
          have hg_coord : ∀ (y : V₁) (t : ℝ) (w : W),
              g ((y : E) + t • e₀ + (w : E)) = ψ y - t := fun y t w ↦ by
            have hv_V₀ : t • e₀ + (w : E) ∈ V₀ := V₀.add_mem (V₀.smul_mem t he₀_V₀) (hW_le_V₀ w.2)
            have h1 := hg_orth_shift (y : E) (t • e₀ + (w : E)) hv_V₀
            have hassoc : (y : E) + t • e₀ + (w : E) = (y : E) + (t • e₀ + (w : E)) := by abel
            have hgy : g (y : E) = ψ y := by
              have hq_split : q = q₁ + q₀ := by dsimp [q₀]; abel
              have hq₀y : ⟪q₀, (y : E)⟫_ℝ = 0 :=
                (real_inner_comm (y : E) q₀).trans (hq₀_orth (y : E) y.2)
              rw [hg_eq, hq_split, inner_add_left, hq₀y, add_zero]
            have hqw : ⟪q₀, (w : E)⟫_ℝ = 0 := w.2 q₀ hq₀_U
            rw [hassoc, h1, hgy, inner_add_right, inner_smul_right, hq₀_e₀, hqw]; ring
          obtain ⟨A_f, b_f, c_f, hA_f, hf_eq⟩ := isQuadFun_iff_exists_isSymmetric.mp hf_quad
          have hf_ray_gen : ∀ (u v : E) (t : ℝ),
              f (u + t • v) = (1 / 2 : ℝ) * ⟪v, A_f v⟫_ℝ * t ^ 2 +
                (⟪v, A_f u⟫_ℝ + ⟪b_f, v⟫_ℝ) * t + f u := fun u v t ↦ by
            have hsym : ⟪u, A_f v⟫_ℝ = ⟪v, A_f u⟫_ℝ :=
              (hA_f u v).symm.trans (real_inner_comm v (A_f u))
            rw [hf_eq (u + t • v), hf_eq u, map_add, map_smul, inner_add_left, inner_add_right,
              inner_add_right, inner_add_right]
            simp only [inner_smul_left, inner_smul_right, conj_trivial, hsym]; ring
          by_cases hW : W ≠ ⊥
          · have hfin_lt : Module.finrank ℝ U_span < n := by
              have hW_nt : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
              have hW_pos : 0 < Module.finrank ℝ W := Module.finrank_pos
              have horth := Submodule.finrank_add_finrank_orthogonal U_span
              linarith only [horth, hW_pos, hn]
            exact parabolic_case_W_ne_bot hP hP_eq hg_quad hg_conv hf_quad hA_f hf_eq rfl
              hx_decomp hg_coord (fun {P'} hP' {g'} hg' hc' {f'} hf' hne' hbdd' ↦
                ih (Module.finrank ℝ U_span) hfin_lt rfl hP' hg' hc' hf' hne' hbdd')
              hne hbdd
          · push Not at hW
            have hx_decomp_bot : ∀ x : E,
                x = (V₁.orthogonalProjectionOnto x : E) + (-⟪q₀, x⟫_ℝ) • e₀ := fun x ↦ by
              have hw0 : (W.orthogonalProjectionOnto x : E) = 0 := by
                have h2 : (W.orthogonalProjectionOnto x : E) ∈ (⊥ : Submodule ℝ E) :=
                  Eq.mp (congrArg (fun S : Submodule ℝ E ↦ (W.orthogonalProjectionOnto x : E) ∈ S)
                    hW) (W.orthogonalProjectionOnto x).2
                exact (Submodule.mem_bot ℝ).mp h2
              have h1 := hx_decomp x; rw [hw0, add_zero] at h1; exact h1
            have hg_coord_bot : ∀ (y : V₁) (t : ℝ), g ((y : E) + t • e₀) = ψ y - t := fun y t ↦ by
              have h1 := hg_coord y t 0; simp only [Submodule.coe_zero, add_zero] at h1; exact h1
            let Q₁ : V₁ →ₗ[ℝ] V₁ :=
              V₁.orthogonalProjectionOnto.toLinearMap.comp (Q.comp V₁.subtype)
            have hQ₁_inner : ∀ y₁ y₂ : V₁, ⟪y₁, Q₁ y₂⟫_ℝ = ⟪(y₁ : E), Q (y₂ : E)⟫_ℝ :=
              fun y₁ y₂ ↦ by
                dsimp only [Q₁, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
                  Submodule.coe_subtype]
                exact (real_inner_comm (V₁.orthogonalProjectionOnto (Q (y₂ : E))) y₁).trans
                  ((inner_orthogonalProjectionOnto_eq V₁ (Q (y₂ : E)) y₁).trans
                    (real_inner_comm (y₁ : E) (Q (y₂ : E))))
            have hQ₁_sym : Q₁.IsSymmetric := fun y₁ y₂ ↦ by
              change ⟪Q₁ y₁, y₂⟫_ℝ = ⟪y₁, Q₁ y₂⟫_ℝ
              rw [real_inner_comm y₂ (Q₁ y₁), hQ₁_inner y₂ y₁, hQ₁_inner y₁ y₂]
              exact (hQ (y₂ : E) (y₁ : E)).symm.trans (real_inner_comm (y₁ : E) (Q (y₂ : E)))
            let q₁_V : V₁ := V₁.orthogonalProjectionOnto q₁
            have hψ_eq : ∀ y : V₁,
                ψ y = (1 / 2 : ℝ) * ⟪y, Q₁ y⟫_ℝ + ⟪q₁_V, y⟫_ℝ + c_g := fun y ↦ by
              dsimp only [ψ, q₁_V]; rw [hQ₁_inner y y, inner_orthogonalProjectionOnto_eq V₁ q₁ y]
            let α : ℝ := ⟪e₀, A_f e₀⟫_ℝ
            let ℓ : V₁ →ᵃ[ℝ] ℝ :=
              { toFun := fun y ↦ ⟪e₀, A_f (y : E)⟫_ℝ + ⟪b_f, e₀⟫_ℝ
                linear :=
                  { toFun := fun y ↦ ⟪e₀, A_f (y : E)⟫_ℝ
                    map_add' := fun y₁ y₂ ↦ by
                      simp only [Submodule.coe_add, map_add, inner_add_right]
                    map_smul' := fun c y ↦ by
                      simp only [Submodule.coe_smul, map_smul, inner_smul_right, smul_eq_mul]; rfl }
                map_vadd' := fun y v ↦ by
                  simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
                    map_add, inner_add_right]; ring }
            let f₀ : V₁ → ℝ := fun y ↦ f (y : E)
            have hf₀_quad : IsQuadFun f₀ := hf_quad.comp_affineMap V₁.subtype.toAffineMap
            have hf_coord : ∀ (y : V₁) (t : ℝ),
                f ((y : E) + t • e₀) = (1 / 2 : ℝ) * α * t ^ 2 + t * ℓ y + f₀ y := fun y t ↦ by
              rw [hf_ray_gen (y : E) e₀ t]; simp only [α, ℓ, f₀, AffineMap.coe_mk]; ring
            obtain ⟨M_ψ, hM_ψ⟩ := quad_lower_bound_of_coercive hlam₀
              (fun y : V₁ ↦ by rw [hQ₁_inner]; exact hQ_coerc y y.2) q₁_V c_g
            obtain ⟨x₀, hx₀F⟩ := hne
            by_cases hrec : e₀ ∈ Set.recessionCone ℝ F
            · rw [Set.mem_recessionCone] at hrec
              have ha_e₀_le : ∀ i : Fin m, (a i).linear e₀ ≤ 0 := fun i ↦ by
                by_contra hpos; push Not at hpos
                let s : ℝ := (|a i x₀| + 1) / (a i).linear e₀
                have hm : a i (x₀ + s • e₀) ≤ 0 := (hP_eq ▸ (hrec x₀ hx₀F s (by positivity)).1) i
                rw [aff_apply_zero (a i) (x₀ + s • e₀), map_add, map_smul, smul_eq_mul] at hm
                have hmul : s * (a i).linear e₀ = |a i x₀| + 1 := div_mul_cancel₀ _ hpos.ne'
                have h0 : (a i).linear x₀ + a i 0 = a i x₀ := (aff_apply_zero (a i) x₀).symm
                linarith only [hm, hmul, h0, neg_abs_le (a i x₀)]
              have hα_nn : 0 ≤ α := by
                by_contra hneg; push Not at hneg
                rcases hbdd with ⟨γ₀, hγ₀⟩
                let L₀ : ℝ := ⟪e₀, A_f x₀⟫_ℝ + ⟪b_f, e₀⟫_ℝ
                let C : ℝ := |L₀| + |f x₀| + |γ₀| + 1
                let s : ℝ := max 1 (2 * C / (-α) + 1)
                have hs1 : 1 ≤ s := le_max_left _ _
                have hs_pos : 0 < s := by linarith only [hs1]
                have hf_ray := hf_ray_gen x₀ e₀ s
                have hle_γ₀ : γ₀ ≤ f (x₀ + s • e₀) :=
                  hγ₀ ⟨x₀ + s • e₀, hrec x₀ hx₀F s hs_pos.le, rfl⟩
                have h2 : 2 * C / (-α) ≤ s := by
                  have h := le_max_right (1 : ℝ) (2 * C / (-α) + 1)
                  dsimp only [s] at h ⊢; linarith only [h]
                have hdiv : 2 * C ≤ (-α) * s := by
                  have h' := (div_le_iff₀ (by linarith only [hneg])).mp h2; nlinarith only [h']
                have hsq : C * s ≤ (1 / 2 : ℝ) * (-α) * s ^ 2 := by
                  have hmul := mul_le_mul_of_nonneg_right hdiv hs_pos.le
                  nlinarith [show (-α) * s * s = (-α) * s ^ 2 by ring]
                have hrest : |f x₀| + |γ₀| + 1 ≤ (|f x₀| + |γ₀| + 1) * s :=
                  le_mul_of_one_le_right (by positivity) hs1
                have hL_le : L₀ * s ≤ |L₀| * s :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hs_pos.le
                linarith only [hle_γ₀, hf_ray, hsq, hrest, hL_le, neg_abs_le γ₀,
                  le_abs_self (f x₀),
                  show C * s = |L₀| * s + (|f x₀| + |γ₀| + 1) * s by dsimp only [C]; ring,
                  show (1 / 2 : ℝ) * (-α) * s ^ 2 = -((1 / 2 : ℝ) * α * s ^ 2) by ring]
              by_cases hα_pos : 0 < α
              · exact parabolic_case_alpha_pos hF_closed hf_quad hlam₀ hM_ψ hψ_eq
                  hx_decomp_bot hg_coord_bot hf₀_quad (fun _ ↦ rfl) hα_pos hf_coord hx₀F
              · have hα_zero : α = 0 := le_antisymm (not_lt.mp hα_pos) hα_nn
                have hf_lin_t : ∀ (y : V₁) (t : ℝ), f ((y : E) + t • e₀) = t * ℓ y + f₀ y :=
                  fun y t ↦ by rw [hf_coord, hα_zero]; ring
                have hγ_lt : ∀ ε : ℝ, 0 < ε → ∃ x ∈ F, f x < γ + ε := fun ε hε ↦ by
                  have hne_im : (f '' F).Nonempty := ⟨f x₀, x₀, hx₀F, rfl⟩
                  obtain ⟨_, ⟨x, hxF, rfl⟩, hx_lt⟩ :=
                    exists_lt_of_csInf_lt hne_im (by linarith : γ < γ + ε)
                  exact ⟨x, hxF, hx_lt⟩
                exact parabolic_case_alpha_zero hP hP_eq hδ_pos hγ_le hγ_lt hfacet_strict
                  hQ₁_sym hlam₀ (fun y : V₁ ↦ by rw [hQ₁_inner]; exact hQ_coerc y y.2)
                  hM_ψ hψ_eq hx_decomp_bot hg_coord_bot hf₀_quad
                  hf_lin_t (Nat.succ_pos m₀) ha_e₀_le
            · exact parabolic_case_not_rec hP_eq hF_closed hf_quad hlam₀ hM_ψ hψ_eq
                he₀_V₀ hq₀_e₀ hg_orth_shift hx_decomp_bot hg_coord_bot hrec ⟨x₀, hx₀F⟩

/-- **Luo–Zhang Parabolic Frank–Wolfe Attainment Theorem:** if `P` is a convex polyhedron and
`g` is a convex quadratic function in a finite-dimensional real inner product space `E`, then every
quadratic function `f` that is bounded below on `{x ∈ P | g x ≤ 0}` attains its global minimum on
`{x ∈ P | g x ≤ 0}` whenever `{x ∈ P | g x ≤ 0}` is nonempty. -/
theorem exists_isMinOn_isQuadFun_of_isConvexPolyhedron_sublevel_quad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    {g : E → ℝ} (hg_quad : IsQuadFun g) (hg_conv : ConvexOn ℝ Set.univ g)
    {f : E → ℝ} (hf_quad : IsQuadFun f)
    (hne : {x ∈ P | g x ≤ 0}.Nonempty)
    (hbdd : BddBelow (f '' {x ∈ P | g x ≤ 0})) :
    ∃ xStar ∈ {x ∈ P | g x ≤ 0}, IsMinOn f {x ∈ P | g x ≤ 0} xStar :=
  exists_isMinOn_parabolic_ind (Module.finrank ℝ E) rfl hP hg_quad hg_conv hf_quad hne hbdd

end LuoZhangParabolic

/-! ### 2. Four-dimensional two-paraboloid sharpness witness -/

section TwoParaboloidSharpness

/-- The $4$-dimensional intersection of two convex parabolic cylinders
`{x ∈ ℝ⁴ | x₀² - x₂ ≤ 0 ∧ x₁² - x₃ ≤ 0}`. -/
@[expose] def twoParaboloidSet4 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x.ofLp 0 ^ 2 - x.ofLp 2 ≤ 0 ∧ x.ofLp 1 ^ 2 - x.ofLp 3 ≤ 0}

/-- Definitional unfolding of `Optimization.twoParaboloidSet4`. -/
theorem twoParaboloidSet4_def :
    twoParaboloidSet4 =
      {x : EuclideanSpace ℝ (Fin 4) | x.ofLp 0 ^ 2 - x.ofLp 2 ≤ 0 ∧ x.ofLp 1 ^ 2 - x.ofLp 3 ≤ 0} :=
  rfl

/-- Membership characterization for `Optimization.twoParaboloidSet4`. -/
@[simp, grind =]
theorem mem_twoParaboloidSet4_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ twoParaboloidSet4 ↔ x.ofLp 0 ^ 2 - x.ofLp 2 ≤ 0 ∧ x.ofLp 1 ^ 2 - x.ofLp 3 ≤ 0 := Iff.rfl

/-- The indefinite quadratic objective
`f(x) = x₀² - 2 x₀ x₁ + x₂ x₃ + 1` on `EuclideanSpace ℝ (Fin 4)` attaining infimum `0` without a
global minimum on `twoParaboloidSet4`. -/
@[expose] def twoParaboloidObstructionQuad (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x.ofLp 0 ^ 2 - 2 * x.ofLp 0 * x.ofLp 1 + x.ofLp 2 * x.ofLp 3 + 1

/-- Definitional unfolding of `Optimization.twoParaboloidObstructionQuad`. -/
theorem twoParaboloidObstructionQuad_def (x : EuclideanSpace ℝ (Fin 4)) :
    twoParaboloidObstructionQuad x =
      x.ofLp 0 ^ 2 - 2 * x.ofLp 0 * x.ofLp 1 + x.ofLp 2 * x.ofLp 3 + 1 := rfl

/-- `twoParaboloidSet4` is nonempty (containing `0`). -/
theorem nonempty_twoParaboloidSet4 : twoParaboloidSet4.Nonempty := ⟨0, by simp⟩

/-- `twoParaboloidSet4` is closed in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isClosed_twoParaboloidSet4 : IsClosed twoParaboloidSet4 := by
  have heq : twoParaboloidSet4 = {x : EuclideanSpace ℝ (Fin 4) | x.ofLp 0 ^ 2 - x.ofLp 2 ≤ 0} ∩
      {x : EuclideanSpace ℝ (Fin 4) | x.ofLp 1 ^ 2 - x.ofLp 3 ≤ 0} := by ext x; simp
  rw [heq]; exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

private lemma twoParaboloid_coord_convexOn (i j : Fin 4) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp i ^ 2 - x.ofLp j) := by
  let p (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    (LinearMap.proj k).comp (EuclideanSpace.equiv (Fin 4) ℝ).toLinearEquiv.toLinearMap
  have hsq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp i ^ 2) :=
    (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).comp_linearMap (p i)
  have hsub : (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp i ^ 2 - x.ofLp j) =
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x.ofLp i ^ 2) + (-p j) := by
    ext x; simp [p, sub_eq_add_neg]
  rw [hsub]; exact hsq.add ((-p j).convexOn convex_univ)

/-- `twoParaboloidSet4` is convex. -/
theorem convex_twoParaboloidSet4 : Convex ℝ twoParaboloidSet4 := by
  have heq : twoParaboloidSet4 = {x : EuclideanSpace ℝ (Fin 4) | x.ofLp 0 ^ 2 - x.ofLp 2 ≤ 0} ∩
      {x : EuclideanSpace ℝ (Fin 4) | x.ofLp 1 ^ 2 - x.ofLp 3 ≤ 0} := by ext x; simp
  rw [heq]; simpa using ((twoParaboloid_coord_convexOn 0 2).convex_le 0).inter
    ((twoParaboloid_coord_convexOn 1 3).convex_le 0)

/-- Every orthogonal projection of `twoParaboloidSet4` onto a linear subspace of
`EuclideanSpace ℝ (Fin 4)` is closed. -/
theorem isClosed_starProjection_twoParaboloidSet4
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) :
    IsClosed (W.starProjection '' twoParaboloidSet4) := by
  let g₁ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x.ofLp 0 ^ 2 - x.ofLp 2
  let g₂ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x.ofLp 1 ^ 2 - x.ofLp 3
  have hg₁_poly : IsPolynomialFun g₁ := (isPolynomialFun_euclideanSpace_iff.mpr
    ⟨MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2, fun x ↦ by simp [g₁]⟩)
  have hg₂_poly : IsPolynomialFun g₂ := (isPolynomialFun_euclideanSpace_iff.mpr
    ⟨MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3, fun x ↦ by simp [g₂]⟩)
  have huniv_proj : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      IsClosed (U.starProjection '' (Set.univ : Set (EuclideanSpace ℝ (Fin 4)))) := fun U ↦ by
    have himg : U.starProjection '' (Set.univ : Set (EuclideanSpace ℝ (Fin 4))) = (U : Set _) := by
      ext y; constructor
      · rintro ⟨x, _, rfl⟩; exact U.starProjection_apply_mem x
      · intro hy; exact ⟨y, trivial, Submodule.starProjection_eq_self_iff.mpr hy⟩
    rw [himg]; exact U.isClosed_of_finiteDimensional
  let F₁ : Set (EuclideanSpace ℝ (Fin 4)) := {x ∈ Set.univ | g₁ x ≤ 0}
  have hF₁_conv : Convex ℝ F₁ := (twoParaboloid_coord_convexOn 0 2).convex_le 0
  have hF₁_proj : ∀ U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      IsClosed (U.starProjection '' F₁) :=
    fun U ↦ isClosed_starProjection_polynomial_sublevel convex_univ huniv_proj hg₁_poly
      (twoParaboloid_coord_convexOn 0 2) U
  have hset : twoParaboloidSet4 = {x ∈ F₁ | g₂ x ≤ 0} := by ext x; simp [F₁, g₁, g₂]
  rw [hset]; exact isClosed_starProjection_polynomial_sublevel hF₁_conv hF₁_proj hg₂_poly
    ((twoParaboloid_coord_convexOn 1 3).subset (Set.subset_univ F₁) hF₁_conv) W

/-- `twoParaboloidObstructionQuad` is a quadratic function on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isQuadFun_twoParaboloidObstructionQuad : IsQuadFun twoParaboloidObstructionQuad := by
  let p (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (EuclideanSpace.equiv (Fin 4) ℝ).toLinearEquiv.toLinearMap
  rw [isQuadFun_iff_exists_bilinear]
  refine ⟨(p 0).smulRight (p 0) - ((2 : ℝ) • (p 0)).smulRight (p 1) + (p 2).smulRight (p 3),
    0, 1, fun x ↦ ?_⟩
  simp [twoParaboloidObstructionQuad, p]; ring

/-- `twoParaboloidObstructionQuad` is strictly positive at every point of `twoParaboloidSet4`. -/
theorem twoParaboloidObstructionQuad_pos {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ twoParaboloidSet4) : 0 < twoParaboloidObstructionQuad x := by
  rw [mem_twoParaboloidSet4_iff] at hx
  have hx02 : x.ofLp 0 ^ 2 ≤ x.ofLp 2 := sub_nonpos.mp hx.1
  have hx13 : x.ofLp 1 ^ 2 ≤ x.ofLp 3 := sub_nonpos.mp hx.2
  have hprod : (x.ofLp 0 * x.ofLp 1) ^ 2 ≤ x.ofLp 2 * x.ofLp 3 := by
    rw [mul_pow]; exact mul_le_mul hx02 hx13 (sq_nonneg _) (le_trans (sq_nonneg _) hx02)
  have hid : twoParaboloidObstructionQuad x = x.ofLp 0 ^ 2 + (x.ofLp 0 * x.ofLp 1 - 1) ^ 2 +
      (x.ofLp 2 * x.ofLp 3 - (x.ofLp 0 * x.ofLp 1) ^ 2) := by
    dsimp [twoParaboloidObstructionQuad]; ring
  rw [hid]
  by_cases hx0 : x.ofLp 0 = 0
  · rw [hx0]; norm_num; nlinarith
  · have hx0_pos : 0 < x.ofLp 0 ^ 2 := sq_pos_of_ne_zero hx0
    linarith [sq_nonneg (x.ofLp 0 * x.ofLp 1 - 1)]

/-- `twoParaboloidObstructionQuad` is bounded below by `0` on `twoParaboloidSet4`. -/
theorem bddBelow_twoParaboloidObstructionQuad :
    BddBelow (twoParaboloidObstructionQuad '' twoParaboloidSet4) :=
  ⟨0, fun _ ⟨_, hx, h⟩ ↦ h ▸ (twoParaboloidObstructionQuad_pos hx).le⟩

/-- The infimum of `twoParaboloidObstructionQuad` over `twoParaboloidSet4` is `0`. -/
theorem sInf_twoParaboloidObstructionQuad :
    sInf (twoParaboloidObstructionQuad '' twoParaboloidSet4) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf (nonempty_twoParaboloidSet4.image _) fun _ ⟨_, hx, h⟩ ↦
      h ▸ (twoParaboloidObstructionQuad_pos hx).le)
  rw [zero_add]
  let t : ℝ := max 1 (Real.sqrt (2 / ε) + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / t, t, 1 / t ^ 2, t ^ 2]
  have hx_mem : x ∈ twoParaboloidSet4 := by rw [mem_twoParaboloidSet4_iff]; simp [x]
  have hval : twoParaboloidObstructionQuad x = 1 / t ^ 2 := by
    simp [twoParaboloidObstructionQuad, x]; have : t ≠ 0 := ht_pos.ne'; field_simp; ring
  have hlt : 1 / t ^ 2 ≤ ε := by
    have ht_ge : Real.sqrt (2 / ε) + 1 ≤ t := le_max_right _ _
    have hsq_lt : 2 / ε < t ^ 2 := by
      have h1 : Real.sqrt (2 / ε) ^ 2 = 2 / ε := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 / ε)]
    rw [div_le_iff₀ (by positivity)]
    have h2 : 2 < t ^ 2 * ε := (div_lt_iff₀ hε).mp hsq_lt
    nlinarith
  exact (csInf_le bddBelow_twoParaboloidObstructionQuad ⟨x, hx_mem, rfl⟩).trans (hval ▸ hlt)

/-- `twoParaboloidObstructionQuad` attains no global minimum on `twoParaboloidSet4`. -/
theorem not_exists_isMinOn_twoParaboloidObstructionQuad :
    ¬ ∃ x ∈ twoParaboloidSet4, IsMinOn twoParaboloidObstructionQuad twoParaboloidSet4 x := by
  rintro ⟨x, hx, hmin⟩
  have hle :
      twoParaboloidObstructionQuad x ≤ sInf (twoParaboloidObstructionQuad '' twoParaboloidSet4) :=
    le_csInf (nonempty_twoParaboloidSet4.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hmin hy
  rw [sInf_twoParaboloidObstructionQuad] at hle
  linarith [twoParaboloidObstructionQuad_pos hx]

/-- **Two-Paraboloid Sharpness Witness for the Luo–Zhang Theorem:** in `EuclideanSpace ℝ (Fin 4)`,
the intersection `twoParaboloidSet4` of two convex quadratic sublevel sets is nonempty, closed, and
convex, and has closed orthogonal projections onto every linear subspace, yet the quadratic
function `twoParaboloidObstructionQuad` is bounded below on `twoParaboloidSet4` with infimum `0`
and strictly positive values everywhere on `twoParaboloidSet4`, attaining no global minimum. -/
theorem twoParaboloid_obstruction_witness :
    twoParaboloidSet4.Nonempty ∧ IsClosed twoParaboloidSet4 ∧ Convex ℝ twoParaboloidSet4 ∧
      (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
        IsClosed (W.starProjection '' twoParaboloidSet4)) ∧
      IsQuadFun twoParaboloidObstructionQuad ∧
      BddBelow (twoParaboloidObstructionQuad '' twoParaboloidSet4) ∧
      sInf (twoParaboloidObstructionQuad '' twoParaboloidSet4) = 0 ∧
      (∀ x ∈ twoParaboloidSet4, 0 < twoParaboloidObstructionQuad x) ∧
      ¬ ∃ x ∈ twoParaboloidSet4, IsMinOn twoParaboloidObstructionQuad twoParaboloidSet4 x :=
  ⟨nonempty_twoParaboloidSet4, isClosed_twoParaboloidSet4, convex_twoParaboloidSet4,
    isClosed_starProjection_twoParaboloidSet4, isQuadFun_twoParaboloidObstructionQuad,
    bddBelow_twoParaboloidObstructionQuad, sInf_twoParaboloidObstructionQuad,
    fun _ hx ↦ twoParaboloidObstructionQuad_pos hx, not_exists_isMinOn_twoParaboloidObstructionQuad⟩

end TwoParaboloidSharpness
end Optimization
end
