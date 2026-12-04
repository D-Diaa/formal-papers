module

public import PaperLib.Optimization.FrankWolfe.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.HoffmanConstant.Defs
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Asymptotic Attainment on Parabolic Sections of Polyhedra

Attainment of the global infimum for quadratic functions and cubic-parabolic section objectives
$h(y) = (\tfrac{1}{2} \langle y, Q y \rangle + \langle q_1, y \rangle + c_g) \ell(y) + f_0(y)$
bounded below on closed exterior-complete subsets $S \subseteq P$ of a convex polyhedron $P$
(meaning $P \setminus B(0, R_0) \subseteq S$ for some $R_0 \in \mathbb{R}$), where $Q$ is
symmetric positive definite, $\ell$ is affine and nonnegative on $P$, and $f_0$ is quadratic.

## Main declarations

* `PaperLib.Optimization.exists_isMinOn_quad_of_polyhedron_compl_ball`: global minimum attainment
  for quadratic functions bounded below on $P$ over closed exterior-complete subsets
  $S \subseteq P$ of a convex polyhedron $P$.
* `PaperLib.Optimization.exists_isMinOn_parabolic_section`: global minimum attainment for
  cubic-parabolic section objectives bounded below on closed exterior-complete subsets
  $S \subseteq P$ of a convex polyhedron $P$.

## References

* Z.-Q. Luo and S. Zhang, *On Extensions of the Frank–Wolfe Theorems*, Computational Optimization
  and Applications **13** (1999), 87–110, DOI `10.1023/a:1008652705980`.
* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly **3** (1956), 95–110, DOI `10.1002/nav.3800030109`.
* E. G. Belousov and D. Klatte, *A Frank–Wolfe Type Theorem for Convex Polynomial Programs*,
  Computational Optimization and Applications **22** (2002), 37–48,
  DOI `10.1023/a:1014813701864`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
-/

public section

open Filter Metric Set Topology Optimization
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace PaperLib.Optimization

private lemma inner_orthogonalProjectionOnto_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (U : Submodule ℝ W) (x : W) (u : U) :
    ⟪U.orthogonalProjectionOnto x, u⟫_ℝ = ⟪x, (u : W)⟫_ℝ := by
  have horth : ⟪x - U.starProjection x, (u : W)⟫_ℝ = 0 :=
    (real_inner_comm (u : W) (x - U.starProjection x)).trans
      ((U.sub_starProjection_mem_orthogonal x) (u : W) u.2)
  rw [inner_sub_left, sub_eq_zero] at horth
  change ⟪(U.orthogonalProjectionOnto x : W), (u : W)⟫_ℝ = ⟪x, (u : W)⟫_ℝ
  exact horth.symm

/-! ### 1. Polyhedral representation, PSD spectral splitting, and parabolic section attainment -/

section ParabolicSectionAsymptotics


private lemma aff_apply_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (a : V →ᵃ[ℝ] ℝ) (x : V) :
    a x = a.linear x + a 0 := by
  have h := a.linear_apply_vsub x 0; simp only [vsub_eq_sub, sub_zero] at h; linarith

private lemma exists_isMinOn_isQuadFun_of_isConvexPolyhedron
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty)
    {f : E → ℝ} (hf : IsQuadFun f) (hbdd : BddBelow (f '' P)) :
    ∃ xStar ∈ P, IsMinOn f P xStar := by
  obtain ⟨A, b, c, _, hf_eq⟩ := isQuadFun_iff_exists_isSymmetric.mp hf
  have hq : f = fun x ↦ ((1 / 2 : ℝ) • (innerₗ E).compl₂ A) x x + (innerₗ E b) x + c := by
    ext x; simp [hf_eq x]
  have hbdd' : BddBelow ((fun x ↦
      ((1 / 2 : ℝ) • (innerₗ E).compl₂ A) x x + (innerₗ E b) x + c) '' P) := by rwa [← hq]
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_quad_of_isConvexPolyhedron
    hP hne ((1 / 2 : ℝ) • (innerₗ E).compl₂ A) (innerₗ E b) c hbdd'
  rw [← hq] at hmin
  exact ⟨xStar, hxStar, hmin⟩

private lemma quad_sub_abs_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric) (b : V) (c : ℝ) (x z : V) :
    |((1 / 2 : ℝ) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c) - ((1 / 2 : ℝ) * ⟪z, A z⟫_ℝ + ⟪b, z⟫_ℝ + c)| ≤
      ((1 / 2 : ℝ) * ‖A.toContinuousLinearMap‖ * (‖x‖ + ‖z‖) + ‖b‖) * ‖x - z‖ := by
  have hsym : ⟪z, A x⟫_ℝ = ⟪x, A z⟫_ℝ := (hA z x).symm.trans (real_inner_comm _ _)
  have hid : ((1 / 2 : ℝ) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + c) - ((1 / 2 : ℝ) * ⟪z, A z⟫_ℝ + ⟪b, z⟫_ℝ + c) =
      (1 / 2 : ℝ) * ⟪x - z, A (x + z)⟫_ℝ + ⟪b, x - z⟫_ℝ := by
    simp only [map_add, inner_sub_left, inner_sub_right, inner_add_right]; linarith
  rw [hid]
  have h1 : |⟪x - z, A (x + z)⟫_ℝ| ≤ ‖A.toContinuousLinearMap‖ * (‖x‖ + ‖z‖) * ‖x - z‖ := by
    calc |⟪x - z, A (x + z)⟫_ℝ| ≤ ‖x - z‖ * ‖A (x + z)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x - z‖ * (‖A.toContinuousLinearMap‖ * ‖x + z‖) :=
          mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖x - z‖ * (‖A.toContinuousLinearMap‖ * (‖x‖ + ‖z‖)) := by gcongr; exact norm_add_le x z
      _ = ‖A.toContinuousLinearMap‖ * (‖x‖ + ‖z‖) * ‖x - z‖ := by ring
  have h2 : |⟪b, x - z⟫_ℝ| ≤ ‖b‖ * ‖x - z‖ := abs_real_inner_le_norm _ _
  have htri : |(1 / 2 : ℝ) * ⟪x - z, A (x + z)⟫_ℝ + ⟪b, x - z⟫_ℝ| ≤
      (1 / 2 : ℝ) * |⟪x - z, A (x + z)⟫_ℝ| + |⟪b, x - z⟫_ℝ| := by
    calc |(1 / 2 : ℝ) * ⟪x - z, A (x + z)⟫_ℝ + ⟪b, x - z⟫_ℝ|
        ≤ |(1 / 2 : ℝ) * ⟪x - z, A (x + z)⟫_ℝ| + |⟪b, x - z⟫_ℝ| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |⟪x - z, A (x + z)⟫_ℝ| + |⟪b, x - z⟫_ℝ| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  nlinarith [norm_nonneg (x - z), norm_nonneg A.toContinuousLinearMap, norm_nonneg x, norm_nonneg z]

private lemma quad_shift_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric) (b : V) (c : ℝ) (y u : V) (s : ℝ) :
    ((1 / 2 : ℝ) * ⟪y + s • u, A (y + s • u)⟫_ℝ + ⟪b, y + s • u⟫_ℝ + c) =
      (1 / 2 : ℝ) * ⟪u, A u⟫_ℝ * s ^ 2 + (⟪u, A y⟫_ℝ + ⟪b, u⟫_ℝ) * s +
        ((1 / 2 : ℝ) * ⟪y, A y⟫_ℝ + ⟪b, y⟫_ℝ + c) := by
  have hsym : ⟪y, A u⟫_ℝ = ⟪u, A y⟫_ℝ := (hA y u).symm.trans (real_inner_comm _ _)
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_right, hsym]
  simp only [conj_trivial]; ring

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

/-- **Quadratic Attainment on Exterior-Complete Subsets of Convex Polyhedra:** if `P` is a convex
polyhedron in a finite-dimensional real inner product space `V`, `S_valid ⊆ P` is nonempty, closed,
and contains `P \ B(0, R₀)` (`∀ y ∈ P, R₀ ≤ ‖y‖ → y ∈ S_valid`), and `h` is a quadratic function
bounded below on `P`, then `h` attains its global minimum on `S_valid`. -/
theorem exists_isMinOn_quad_of_polyhedron_compl_ball
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (hP : TauCeti.IsConvexPolyhedron P)
    {S_valid : Set V} (hS_closed : IsClosed S_valid) (hS_ne : S_valid.Nonempty)
    (hS_sub : S_valid ⊆ P)
    (R₀ : ℝ) (hR₀ : ∀ y ∈ P, R₀ ≤ ‖y‖ → y ∈ S_valid)
    {h : V → ℝ} (hh : IsQuadFun h) (hbdd : BddBelow (h '' P)) :
    ∃ yStar ∈ S_valid, IsMinOn h S_valid yStar := by
  classical
  let d : ℕ := Module.finrank ℝ V
  let b_orth := stdOrthonormalBasis ℝ V
  let M_R : ℝ := max R₀ 0
  let R₁ : ℝ := M_R * Real.sqrt d + 1
  let coordAff (j : Fin d) : V →ᵃ[ℝ] ℝ := (innerₗ V (b_orth j)).toAffineMap
  let coordCAff (j : Fin d) : V →ᴬ[ℝ] ℝ :=
    (innerₗ V (b_orth j)).toContinuousLinearMap.toContinuousAffineMap
  let P_half (p : Fin d × Bool) : Set V :=
    P ∩ {y : V | if p.2 then M_R ≤ coordAff p.1 y else coordAff p.1 y ≤ -M_R}
  have hP_half_poly : ∀ p : Fin d × Bool, TauCeti.IsConvexPolyhedron (P_half p) := fun p ↦ by
    cases hb : p.2
    · let g_f : Fin 1 → (V →ᴬ[ℝ] ℝ) := fun _ ↦ coordCAff p.1 + ContinuousAffineMap.const ℝ V M_R
      have heq : P_half p = P ∩ {y : V | ∀ i : Fin 1, g_f i y ≤ 0} := by
        ext y; refine and_congr_right fun _ ↦ ?_
        simp only [Set.mem_ofPred_eq, hb, Bool.false_eq_true, ↓reduceIte, g_f]
        change coordAff p.1 y ≤ -M_R ↔ ∀ _ : Fin 1, coordAff p.1 y + M_R ≤ 0
        exact ⟨fun h1 _ ↦ by linarith, fun h1 ↦ by have := h1 0; linarith⟩
      rw [heq]; exact hP.inter (TauCeti.isConvexPolyhedron_setOf_forall g_f)
    · let g_t : Fin 1 → (V →ᴬ[ℝ] ℝ) := fun _ ↦ -coordCAff p.1 + ContinuousAffineMap.const ℝ V M_R
      have heq : P_half p = P ∩ {y : V | ∀ i : Fin 1, g_t i y ≤ 0} := by
        ext y; refine and_congr_right fun _ ↦ ?_
        simp only [Set.mem_ofPred_eq, hb, ↓reduceIte, g_t]
        change M_R ≤ coordAff p.1 y ↔ ∀ _ : Fin 1, -coordAff p.1 y + M_R ≤ 0
        exact ⟨fun h1 _ ↦ by linarith, fun h1 ↦ by have := h1 0; linarith⟩
      rw [heq]; exact hP.inter (TauCeti.isConvexPolyhedron_setOf_forall g_t)
  have hP_half_sub : ∀ p : Fin d × Bool, P_half p ⊆ S_valid := fun p y hy ↦ by
    have hcoord : |coordAff p.1 y| ≤ ‖y‖ := by
      change |⟪b_orth p.1, y⟫_ℝ| ≤ ‖y‖
      have h1 := abs_real_inner_le_norm (b_orth p.1) y
      rw [b_orth.orthonormal.1 p.1, one_mul] at h1; exact h1
    refine hR₀ y hy.1 (le_trans (le_max_left R₀ 0) (le_trans ?_ hcoord))
    cases hb : p.2 <;>
      simp only [P_half, Set.mem_inter_iff, Set.mem_ofPred_eq, hb, Bool.false_eq_true,
        ↓reduceIte] at hy
    · linarith [neg_le_abs (coordAff p.1 y)]
    · exact hy.2.trans (le_abs_self _)
  have hex_half : ∀ p : Fin d × Bool, (P_half p).Nonempty →
      ∃ yStar ∈ S_valid, ∀ y ∈ P_half p, h yStar ≤ h y := fun p hne_p ↦ by
    obtain ⟨yStar, hyStar, hmin⟩ := exists_isMinOn_isQuadFun_of_isConvexPolyhedron
      (hP_half_poly p) hne_p hh (hbdd.mono (Set.image_mono Set.inter_subset_left))
    exact ⟨yStar, hP_half_sub p hyStar, fun y hy ↦ hmin hy⟩
  let K_near : Set V := S_valid ∩ Metric.closedBall 0 R₁
  have hex_near : K_near.Nonempty → ∃ yStar ∈ S_valid, ∀ y ∈ K_near, h yStar ≤ h y := fun hne_k ↦ by
    obtain ⟨yStar, hyStar, hmin⟩ :=
      ((isCompact_closedBall (0 : V) R₁).inter_left hS_closed).exists_isMinOn
        hne_k hh.continuous.continuousOn
    exact ⟨yStar, hyStar.1, fun y hy ↦ hmin hy⟩
  have hcover : ∀ y ∈ S_valid, y ∈ K_near ∨ ∃ p : Fin d × Bool, y ∈ P_half p := by
    intro y hyS
    by_cases hnorm : ‖y‖ ≤ R₁
    · exact Or.inl ⟨hyS, by simpa using hnorm⟩
    · push Not at hnorm; right; by_contra hno; push Not at hno
      have hsq_sum : ‖y‖ ^ 2 = ∑ j : Fin d, (coordAff j y) ^ 2 := by
        rw [← b_orth.repr.norm_map y, EuclideanSpace.norm_eq, Real.sq_sqrt
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [coordAff, b_orth.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      have hsq_le : ‖y‖ ^ 2 ≤ (d : ℝ) * M_R ^ 2 := by
        rw [hsq_sum]
        calc ∑ j : Fin d, (coordAff j y) ^ 2
            ≤ ∑ _j : Fin d, M_R ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have h1 : coordAff j y < M_R := not_le.mp fun hge ↦ hno (j, true) ⟨hS_sub hyS, hge⟩
              have h2 : -M_R < coordAff j y := not_le.mp fun hle ↦ hno (j, false) ⟨hS_sub hyS, hle⟩
              nlinarith
          _ = (d : ℝ) * M_R ^ 2 := by simp
      have hR_sq : (d : ℝ) * M_R ^ 2 < R₁ ^ 2 := by
        have hsq_d : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
        have hprod_nn : 0 ≤ M_R * Real.sqrt d := mul_nonneg (le_max_right R₀ 0) (Real.sqrt_nonneg d)
        dsimp [R₁]; nlinarith
      have hR₁_nn : 0 ≤ R₁ := by dsimp [R₁]; positivity
      have hnorm_sq : R₁ ^ 2 < ‖y‖ ^ 2 := by nlinarith only [hnorm, hR₁_nn]
      linarith only [hsq_le, hR_sq, hnorm_sq]
  let cands : Finset V :=
    (if hk : K_near.Nonempty then {(hex_near hk).choose} else ∅) ∪
    Finset.univ.biUnion fun p : Fin d × Bool ↦
      if hp : (P_half p).Nonempty then {(hex_half p hp).choose} else ∅
  have hcands_sub : ∀ z ∈ cands, z ∈ S_valid := by
    intro z hz
    simp only [cands, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
    rcases hz with hk | ⟨p, hp⟩
    · split_ifs at hk with h <;>
        [exact Finset.mem_singleton.mp hk ▸ (hex_near h).choose_spec.1; simp at hk]
    · split_ifs at hp with h <;>
        [exact Finset.mem_singleton.mp hp ▸ (hex_half p h).choose_spec.1; simp at hp]
  obtain ⟨y₀, hy₀S⟩ := hS_ne
  have hcands_ne : cands.Nonempty := by
    rcases hcover y₀ hy₀S with hk | ⟨p, hp⟩
    · have hne_k : K_near.Nonempty := ⟨y₀, hk⟩
      exact ⟨(hex_near hne_k).choose, Finset.mem_union_left _ (by simp [hne_k])⟩
    · have hne_p : (P_half p).Nonempty := ⟨y₀, hp⟩
      exact ⟨(hex_half p hne_p).choose, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, by simp [hne_p]⟩)⟩
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := Finset.exists_min_image cands h hcands_ne
  refine ⟨yStar, hcands_sub yStar hyStar_mem, fun y hyS ↦ ?_⟩
  rcases hcover y hyS with hk | ⟨p, hp⟩
  · have hne_k : K_near.Nonempty := ⟨y, hk⟩
    exact (hyStar_min _ (Finset.mem_union_left _ (by simp [hne_k]))).trans
      ((hex_near hne_k).choose_spec.2 y hk)
  · have hne_p : (P_half p).Nonempty := ⟨y, hp⟩
    exact (hyStar_min _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, by simp [hne_p]⟩))).trans
      ((hex_half p hne_p).choose_spec.2 y hp)

private lemma exists_isMinOn_affine_slice_parabolic.{u}
    {d : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ih : ∀ m < d,
      ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
        Module.finrank ℝ W = m →
        ∀ {PW : Set W}, TauCeti.IsConvexPolyhedron PW →
        ∀ {QW : W →ₗ[ℝ] W}, QW.IsSymmetric →
        ∀ {lamW : ℝ}, 0 < lamW → (∀ w : W, lamW * ‖w‖ ^ 2 ≤ ⟪w, QW w⟫_ℝ) →
        ∀ (qW : W) (cgW : ℝ) (ℓW : W →ᵃ[ℝ] ℝ), (∀ w ∈ PW, 0 ≤ ℓW w) →
        ∀ {fW : W → ℝ}, IsQuadFun fW →
        ∀ {SW : Set W}, IsClosed SW → SW.Nonempty → SW ⊆ PW →
        ∀ (RW : ℝ), (∀ w ∈ PW, RW ≤ ‖w‖ → w ∈ SW) →
        BddBelow ((fun w ↦ ((1 / 2 : ℝ) * ⟪w, QW w⟫_ℝ + ⟪qW, w⟫_ℝ + cgW) * ℓW w + fW w) ''
          SW) →
        ∃ wStar ∈ SW,
          IsMinOn (fun w ↦ ((1 / 2 : ℝ) * ⟪w, QW w⟫_ℝ + ⟪qW, w⟫_ℝ + cgW) * ℓW w + fW w)
            SW wStar)
    (hd : Module.finrank ℝ V = d)
    {P : Set V} (hP : TauCeti.IsConvexPolyhedron P)
    {Q : V →ₗ[ℝ] V} (hQ : Q.IsSymmetric)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hQ_coerc : ∀ y : V, lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q y⟫_ℝ)
    (q₁ : V) (c_g : ℝ) (ℓ : V →ᵃ[ℝ] ℝ) (hℓ_nn : ∀ y ∈ P, 0 ≤ ℓ y)
    {f₀ : V → ℝ} (hf₀ : IsQuadFun f₀)
    {S_valid : Set V} (hS_closed : IsClosed S_valid) (hS_sub : S_valid ⊆ P)
    (R₀ : ℝ) (hR₀ : ∀ y ∈ P, R₀ ≤ ‖y‖ → y ∈ S_valid)
    (hbdd : BddBelow ((fun y ↦ ((1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g) * ℓ y + f₀ y) ''
      S_valid))
    (c₂ : V →ᵃ[ℝ] ℝ) (hc₂_lin : c₂.linear ≠ 0)
    {y₀ : V} (hy₀_zero : c₂ y₀ = 0)
    (hz_ex : ∃ z ∈ S_valid, c₂ z = 0) :
    ∃ xStar ∈ S_valid, ∀ z ∈ S_valid, c₂ z = 0 →
      ((1 / 2 : ℝ) * ⟪xStar, Q xStar⟫_ℝ + ⟪q₁, xStar⟫_ℝ + c_g) * ℓ xStar + f₀ xStar ≤
      ((1 / 2 : ℝ) * ⟪z, Q z⟫_ℝ + ⟪q₁, z⟫_ℝ + c_g) * ℓ z + f₀ z := by
  let ψ : V → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g
  let h : V → ℝ := fun y ↦ ψ y * ℓ y + f₀ y
  obtain ⟨L, hL_def⟩ : ∃ L : Submodule ℝ V, L = LinearMap.ker c₂.linear := ⟨_, rfl⟩
  have hL_ne_top : L ≠ ⊤ := fun htop ↦ by
    apply hc₂_lin; ext v
    have hv : v ∈ L := by rw [htop]; exact Submodule.mem_top
    rw [hL_def, LinearMap.mem_ker] at hv; exact hv
  have hL_lt : Module.finrank ℝ L < d := hd ▸ Submodule.finrank_lt hL_ne_top
  let T : L →ᵃ[ℝ] V :=
    { toFun := fun w ↦ y₀ + (w : V)
      linear := L.subtype
      map_vadd' := fun w v ↦ by
        change y₀ + ((v : V) + (w : V)) = (v : V) + (y₀ + (w : V)); abel }
  have hT_mem_L : ∀ y : V, c₂ y = 0 → y - y₀ ∈ L := fun y hy ↦ by
    rw [hL_def, LinearMap.mem_ker]
    have h1 := c₂.linear_apply_vsub y y₀; simp only [vsub_eq_sub] at h1
    linarith only [h1, hy, hy₀_zero]
  let Q_L : L →ₗ[ℝ] L := L.orthogonalProjectionOnto.toLinearMap.comp (Q.comp L.subtype)
  have hQL_inner : ∀ w₁ w₂ : L, ⟪w₁, Q_L w₂⟫_ℝ = ⟪(w₁ : V), Q (w₂ : V)⟫_ℝ := fun w₁ w₂ ↦
    (real_inner_comm (Q_L w₂) w₁).trans
      ((inner_orthogonalProjectionOnto_eq L (Q (w₂ : V)) w₁).trans
        (real_inner_comm (Q (w₂ : V)) (w₁ : V)).symm)
  let q₁_L : L := L.orthogonalProjectionOnto (Q y₀ + q₁)
  have hq₁L_inner : ∀ w : L, ⟪q₁_L, w⟫_ℝ = ⟪Q y₀ + q₁, (w : V)⟫_ℝ := fun w ↦
    inner_orthogonalProjectionOnto_eq L (Q y₀ + q₁) w
  have hψ_T : ∀ w : L, ((1 / 2 : ℝ) * ⟪w, Q_L w⟫_ℝ + ⟪q₁_L, w⟫_ℝ + ψ y₀) = ψ (T w) := fun w ↦ by
    rw [hQL_inner, hq₁L_inner]
    dsimp [ψ, T]; rw [← one_smul ℝ (w : V), quad_shift_eq hQ q₁ c_g y₀ (w : V) 1]
    rw [one_smul, inner_add_left, real_inner_comm (Q y₀) (w : V)]; ring
  let S_L : Set L := T ⁻¹' S_valid
  have hz_lift : ∀ z ∈ S_valid, c₂ z = 0 → ∃ w ∈ S_L, T w = z := fun z hzS hcz ↦ by
    let w : L := ⟨z - y₀, hT_mem_L z hcz⟩
    have hTw : T w = z := by dsimp [T, w]; abel
    exact ⟨w, by change T w ∈ S_valid; rwa [hTw], hTw⟩
  have hSL_ne : S_L.Nonempty := by
    obtain ⟨z, hzS, hcz⟩ := hz_ex; obtain ⟨w, hw, _⟩ := hz_lift z hzS hcz; exact ⟨w, hw⟩
  have hT_cont : Continuous T := by dsimp [T]; fun_prop
  have hQL_sym : Q_L.IsSymmetric := fun w₁ w₂ ↦ by
    rw [real_inner_comm w₂ (Q_L w₁), hQL_inner, hQL_inner]
    exact (hQ (w₂ : V) (w₁ : V)).symm.trans (real_inner_comm (w₁ : V) (Q (w₂ : V)))
  obtain ⟨wStar, hwStar_SL, hwStar_min⟩ := ih (Module.finrank ℝ L) hL_lt rfl
    (hP.preimage ⟨T, hT_cont⟩) hQL_sym
    hlam₀ (fun w ↦ by rw [hQL_inner]; exact hQ_coerc (w : V))
    q₁_L (ψ y₀) (ℓ.comp T) (fun w hw ↦ hℓ_nn (T w) hw) (hf₀.comp_affineMap T)
    (hS_closed.preimage hT_cont) hSL_ne (Set.preimage_mono hS_sub) (R₀ + ‖y₀‖)
    (fun w hwP hnorm_w ↦ by
      change T w ∈ S_valid; refine hR₀ (T w) hwP ?_
      have htri := norm_sub_le (y₀ + (w : V)) y₀
      rw [add_sub_cancel_left] at htri
      simpa [T] using show R₀ ≤ ‖y₀ + (w : V)‖ by
        have : ‖w‖ = ‖(w : V)‖ := rfl; linarith only [htri, hnorm_w, this])
    (by
      rcases hbdd with ⟨γ₀, hγ₀⟩; refine ⟨γ₀, ?_⟩; rintro _ ⟨w, hwSL, rfl⟩
      have heq : ((1 / 2 : ℝ) * ⟪w, Q_L w⟫_ℝ + ⟪q₁_L, w⟫_ℝ + ψ y₀) * (ℓ.comp T) w +
          (f₀ ∘ T) w = h (T w) := by rw [hψ_T w]; rfl
      dsimp only; rw [heq]; exact hγ₀ ⟨T w, hwSL, rfl⟩)
  refine ⟨T wStar, hwStar_SL, fun z hzS hcz ↦ ?_⟩
  obtain ⟨w_z, hw_z_SL, hw_z_eq⟩ := hz_lift z hzS hcz
  have hmin :
      ((1 / 2 : ℝ) * ⟪wStar, Q_L wStar⟫_ℝ + ⟪q₁_L, wStar⟫_ℝ + ψ y₀) * ℓ (T wStar) +
        f₀ (T wStar) ≤
      ((1 / 2 : ℝ) * ⟪w_z, Q_L w_z⟫_ℝ + ⟪q₁_L, w_z⟫_ℝ + ψ y₀) * ℓ (T w_z) +
        f₀ (T w_z) := hwStar_min hw_z_SL
  rw [hψ_T wStar, hψ_T w_z, hw_z_eq] at hmin
  dsimp [ψ] at hmin; exact hmin

private lemma exists_supporting_affine_of_unbdd_parabolic
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (hP : TauCeti.IsConvexPolyhedron P)
    {Q : V →ₗ[ℝ] V} (hQ : Q.IsSymmetric)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hQ_coerc : ∀ y : V, lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q y⟫_ℝ)
    (q₁ : V) (c_g : ℝ) (ℓ : V →ᵃ[ℝ] ℝ) (hℓ_nn : ∀ y ∈ P, 0 ≤ ℓ y)
    {f₀ : V → ℝ} (hf₀ : IsQuadFun f₀)
    {S_valid : Set V} (hS_ne : S_valid.Nonempty) (hS_sub : S_valid ⊆ P)
    (R₀ : ℝ) (hR₀ : ∀ y ∈ P, R₀ ≤ ‖y‖ → y ∈ S_valid)
    (hbdd : BddBelow ((fun y ↦ ((1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g) * ℓ y + f₀ y) ''
      S_valid))
    (y' : ℕ → V) (hy'S : ∀ k : ℕ, y' k ∈ S_valid)
    (hy'_val : ∀ k : ℕ,
      ((1 / 2 : ℝ) * ⟪y' k, Q (y' k)⟫_ℝ + ⟪q₁, y' k⟫_ℝ + c_g) * ℓ (y' k) + f₀ (y' k) ≤
        sInf (((fun y ↦ ((1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g) * ℓ y + f₀ y)) ''
          S_valid) + 1 / ((k : ℝ) + 1))
    (hr_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖y' k‖)
    {u : V} (hu_norm : ‖u‖ = 1)
    (hu_lim : Tendsto (fun k ↦ ‖y' k‖⁻¹ • y' k) atTop (𝓝 u)) :
    ∃ (q_uu a_uu : ℝ) (y₀ : V), 0 < q_uu ∧
      let c₂ : V →ᵃ[ℝ] ℝ := ((1 / 2 : ℝ) * q_uu) • ℓ + AffineMap.const ℝ V ((1 / 2 : ℝ) * a_uu)
      (∀ y ∈ P, 0 ≤ c₂ y) ∧ y₀ ∈ P ∧ c₂ y₀ = 0 ∧ Tendsto (fun k ↦ c₂ (y' k)) atTop (𝓝 0) := by
  let ψ : V → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g
  let h : V → ℝ := fun y ↦ ψ y * ℓ y + f₀ y
  let γ : ℝ := sInf (h '' S_valid)
  have hγ_le : ∀ y ∈ S_valid, γ ≤ h y := fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
  have hy'_h : ∀ k : ℕ, h (y' k) ≤ γ + 1 / ((k : ℝ) + 1) := hy'_val
  let r_norm : ℕ → ℝ := fun k ↦ ‖y' k‖
  have hr_pos : ∀ k : ℕ, 0 < r_norm k := fun k ↦ lt_of_lt_of_le (by positivity) (hr_ge k)
  have hr_inv_zero : Tendsto (fun k ↦ (r_norm k)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [one_div]; exact inv_anti₀ (by positivity) (hr_ge k)
  obtain ⟨m, b, hP_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  have hP_ne : P.Nonempty := hS_ne.mono hS_sub
  have hu_rec : u ∈ Set.recessionCone ℝ P := by
    have hP_eq' : P = {x : V | ∀ i : Fin m, (b i : V →ᵃ[ℝ] ℝ) x ≤ 0} := hP_eq
    rw [hP_eq', Set.mem_recessionCone_setOf_forall_iff
      (g := fun i ↦ (b i : V →ᵃ[ℝ] ℝ)) (by rwa [← hP_eq'])]
    intro i
    have hlim_i : Tendsto (fun k ↦ (b i).linear ((r_norm k)⁻¹ • y' k)) atTop
        (𝓝 ((b i).linear u)) :=
      ((b i).linear.toContinuousLinearMap.continuous.tendsto u).comp hu_lim
    have h_rhs : Tendsto (fun k ↦ (r_norm k)⁻¹ * (-b i 0)) atTop (𝓝 0) := by
      simpa using hr_inv_zero.mul_const (-b i 0)
    refine le_of_tendsto_of_tendsto hlim_i h_rhs (Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [map_smul, smul_eq_mul]
    have hby : (b i).linear (y' k) ≤ -b i 0 := by
      have h1 : (b i).toAffineMap (y' k) ≤ 0 := (hP_eq ▸ hS_sub (hy'S k)) i
      rw [aff_apply_zero (b i).toAffineMap] at h1
      change (b i).linear (y' k) + (b i) 0 ≤ 0 at h1; linarith
    exact mul_le_mul_of_nonneg_left hby (inv_nonneg.mpr (hr_pos k).le)
  have hℓu_nn : 0 ≤ ℓ.linear u := by
    obtain ⟨y_init, hy_init⟩ := hS_ne
    by_contra hneg; push Not at hneg
    let s : ℝ := (ℓ y_init + 1) / (-ℓ.linear u)
    have hs_nn : 0 ≤ s :=
      div_nonneg (by linarith [hℓ_nn y_init (hS_sub hy_init)]) (by linarith)
    have h1 := hℓ_nn _ (Set.mem_recessionCone.mp hu_rec y_init (hS_sub hy_init) s hs_nn)
    rw [aff_apply_zero ℓ (y_init + s • u), ℓ.linear.map_add, ℓ.linear.map_smul,
      smul_eq_mul] at h1
    have hy0_eq := aff_apply_zero ℓ y_init
    have hmul : s * (-ℓ.linear u) = ℓ y_init + 1 := div_mul_cancel₀ _ (by linarith)
    linarith only [h1, hy0_eq, hmul]
  obtain ⟨A₀, b₀, c₀, hA₀, hf₀_eq⟩ := isQuadFun_iff_exists_isSymmetric.mp hf₀
  let q_uu : ℝ := ⟪u, Q u⟫_ℝ
  have hq_uu_pos : 0 < q_uu := by
    have h1 := hQ_coerc u; rw [hu_norm] at h1; dsimp [q_uu]; linarith only [h1, hlam₀]
  let a_uu : ℝ := ⟪u, A₀ u⟫_ℝ
  let c₂ : V →ᵃ[ℝ] ℝ := ((1 / 2 : ℝ) * q_uu) • ℓ + AffineMap.const ℝ V ((1 / 2 : ℝ) * a_uu)
  have hc₂_apply : ∀ y : V, c₂ y = (1 / 2 : ℝ) * q_uu * ℓ y + (1 / 2 : ℝ) * a_uu :=
    fun y ↦ by simp [c₂]
  let c₁ : V → ℝ := fun y ↦
    (⟪u, Q y⟫_ℝ + ⟪q₁, u⟫_ℝ) * ℓ y + ψ y * ℓ.linear u + (⟪u, A₀ y⟫_ℝ + ⟪b₀, u⟫_ℝ)
  have hh_shift : ∀ (y : V) (s : ℝ),
      h (y + s • u) =
        ((1 / 2 : ℝ) * q_uu * ℓ.linear u) * s ^ 3 +
          (c₂ y + (⟪u, Q y⟫_ℝ + ⟪q₁, u⟫_ℝ) * ℓ.linear u) * s ^ 2 + c₁ y * s + h y :=
    fun y s ↦ by
      have hℓ_s : ℓ (y + s • u) = ℓ.linear u * s + ℓ y := by
        have h1 := aff_apply_zero ℓ (y + s • u)
        have h2 := aff_apply_zero ℓ y
        rw [ℓ.linear.map_add, ℓ.linear.map_smul, smul_eq_mul] at h1
        linarith only [h1, h2]
      dsimp [h, c₁, ψ]; rw [quad_shift_eq hQ q₁ c_g y u s, hℓ_s]
      conv_lhs => rw [hf₀_eq (y + s • u)]; rw [quad_shift_eq hA₀ b₀ c₀ y u s, ← hf₀_eq y]
      rw [hc₂_apply]; dsimp [q_uu, a_uu]; ring
  have hℓu_zero : ℓ.linear u = 0 := by
    let u_k : ℕ → V := fun k ↦ (r_norm k)⁻¹ • y' k
    have hy'_eq : ∀ k : ℕ, y' k = r_norm k • u_k k := fun k ↦ by
      dsimp [u_k]; rw [smul_smul, mul_inv_cancel₀ (hr_pos k).ne', one_smul]
    have hscaled_lim : Tendsto (fun k ↦ (r_norm k)⁻¹ ^ 3 * h (y' k)) atTop
        (𝓝 ((1 / 2 : ℝ) * q_uu * ℓ.linear u)) := by
      have heq : ∀ k : ℕ, (r_norm k)⁻¹ ^ 3 * h (y' k) =
          ((1 / 2 : ℝ) * ⟪u_k k, Q (u_k k)⟫_ℝ + (r_norm k)⁻¹ * ⟪q₁, u_k k⟫_ℝ +
            (r_norm k)⁻¹ ^ 2 * c_g) * (ℓ.linear (u_k k) + (r_norm k)⁻¹ * ℓ 0) +
          (r_norm k)⁻¹ * ((1 / 2 : ℝ) * ⟪u_k k, A₀ (u_k k)⟫_ℝ +
            (r_norm k)⁻¹ * ⟪b₀, u_k k⟫_ℝ + (r_norm k)⁻¹ ^ 2 * c₀) := fun k ↦ by
        conv_lhs => rw [hy'_eq k]
        have hr_ne : r_norm k ≠ 0 := (hr_pos k).ne'
        have hq_smul : ∀ (A : V →ₗ[ℝ] V) (b : V) (c : ℝ),
            (1 / 2 : ℝ) * ⟪r_norm k • u_k k, A (r_norm k • u_k k)⟫_ℝ +
              ⟪b, r_norm k • u_k k⟫_ℝ + c =
            r_norm k ^ 2 * ((1 / 2 : ℝ) * ⟪u_k k, A (u_k k)⟫_ℝ +
              (r_norm k)⁻¹ * ⟪b, u_k k⟫_ℝ + (r_norm k)⁻¹ ^ 2 * c) := fun A b c ↦ by
          rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_right]
          simp only [conj_trivial]; field_simp
        have hℓk : ℓ (r_norm k • u_k k) =
            r_norm k * (ℓ.linear (u_k k) + (r_norm k)⁻¹ * ℓ 0) := by
          rw [aff_apply_zero ℓ, map_smul, smul_eq_mul]; field_simp
        dsimp [h, ψ]; rw [hf₀_eq, hq_smul Q q₁ c_g, hq_smul A₀ b₀ c₀, hℓk]; field_simp
      simp_rw [heq]
      have hQu := ((by fun_prop : Continuous fun v : V ↦ ⟪v, Q v⟫_ℝ).tendsto u).comp hu_lim
      have hqu := ((by fun_prop : Continuous fun v : V ↦ ⟪q₁, v⟫_ℝ).tendsto u).comp hu_lim
      have hℓu := (ℓ.linear.toContinuousLinearMap.continuous.tendsto u).comp hu_lim
      have hAu := ((by fun_prop : Continuous fun v : V ↦ ⟪v, A₀ v⟫_ℝ).tendsto u).comp hu_lim
      have hbu := ((by fun_prop : Continuous fun v : V ↦ ⟪b₀, v⟫_ℝ).tendsto u).comp hu_lim
      have h1 := ((hQu.const_mul (1 / 2 : ℝ)).add (hr_inv_zero.mul hqu)).add
        ((hr_inv_zero.pow 2).mul_const c_g)
      have h2 := hℓu.add (hr_inv_zero.mul_const (ℓ 0))
      have h3 := hr_inv_zero.mul (((hAu.const_mul (1 / 2 : ℝ)).add
        (hr_inv_zero.mul hbu)).add ((hr_inv_zero.pow 2).mul_const c₀))
      simpa [u_k, q_uu] using (h1.mul h2).add h3
    have h_ub : Tendsto (fun k ↦ (r_norm k)⁻¹ ^ 3 * (|γ| + 1)) atTop (𝓝 0) := by
      simpa using (hr_inv_zero.pow 3).mul_const (|γ| + 1)
    have hc₃_le : (1 / 2 : ℝ) * q_uu * ℓ.linear u ≤ 0 := by
      refine le_of_tendsto_of_tendsto hscaled_lim h_ub (Eventually.of_forall fun k ↦ ?_)
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (hr_pos k).le) 3)
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith only [hy'_h k, le_abs_self γ, h1]
    have hc₃_eq : (1 / 2 : ℝ) * q_uu * ℓ.linear u = 0 := le_antisymm hc₃_le (by positivity)
    exact (mul_eq_zero.mp hc₃_eq).resolve_left (by positivity)
  have hh_quad_ray : ∀ (y : V) (s : ℝ), h (y + s • u) = c₂ y * s ^ 2 + c₁ y * s + h y :=
    fun y s ↦ by rw [hh_shift, hℓu_zero]; ring
  have hray : ∀ y ∈ P, ∃ S₀ : ℝ, ∀ s : ℝ, S₀ ≤ s → y + s • u ∈ S_valid := fun y hyP ↦ by
    let S₀ : ℝ := max 0 ((R₀ + ‖y‖) / ‖u‖)
    refine ⟨S₀, fun s hs ↦ ?_⟩
    have hs_nn : 0 ≤ s := (le_max_left _ _).trans hs
    have hmul : R₀ + ‖y‖ ≤ s * ‖u‖ :=
      (div_le_iff₀ (by rw [hu_norm]; exact zero_lt_one)).mp ((le_max_right _ _).trans hs)
    have htri := norm_sub_le (y + s • u) y
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_nn] at htri
    exact hR₀ _ (Set.mem_recessionCone.mp hu_rec y hyP s hs_nn) (by linarith only [hmul, htri])
  have hc₂_nn : ∀ y ∈ P, 0 ≤ c₂ y := fun y hyP ↦ by
    by_contra hneg; push Not at hneg
    obtain ⟨S₀, hS₀⟩ := hray y hyP
    let s : ℝ := max (max S₀ 1) ((|c₁ y| + |h y| + |γ| + 1) / (-c₂ y) + 1)
    have hs1 : 1 ≤ s := (le_max_right S₀ 1).trans (le_max_left _ _)
    have hs_pos : 0 < s := by linarith only [hs1]
    have h1 := hγ_le _ (hS₀ s ((le_max_left S₀ 1).trans (le_max_left _ _)))
    rw [hh_quad_ray] at h1
    have hdiv : |c₁ y| + |h y| + |γ| + 1 ≤ (-c₂ y) * s := by
      have h2 := le_max_right (max S₀ 1) ((|c₁ y| + |h y| + |γ| + 1) / (-c₂ y) + 1)
      have h2' : (|c₁ y| + |h y| + |γ| + 1) / (-c₂ y) ≤ s := by
        dsimp only [s] at h2 ⊢; linarith only [h2]
      have hdiv' := (div_le_iff₀ (by linarith only [hneg])).mp h2'
      rwa [mul_comm] at hdiv'
    have hsq : (|c₁ y| + |h y| + |γ| + 1) * s ≤ (-c₂ y) * s ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hdiv hs_pos.le
      have hr : (-c₂ y) * s * s = (-c₂ y) * s ^ 2 := by ring
      linarith only [hmul, hr]
    have hrest : |h y| + |γ| + 1 ≤ (|h y| + |γ| + 1) * s :=
      le_mul_of_one_le_right (by positivity) hs1
    have hc₁_le : c₁ y * s ≤ |c₁ y| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs_pos.le
    have hexp : (|c₁ y| + |h y| + |γ| + 1) * s = |c₁ y| * s + (|h y| + |γ| + 1) * s := by ring
    have hneg_sq : (-c₂ y) * s ^ 2 = -(c₂ y * s ^ 2) := by ring
    linarith only [h1, hsq, hexp, hrest, hneg_sq, hc₁_le, neg_abs_le γ, le_abs_self (h y)]
  obtain ⟨M_ψ, hM_ψ⟩ := quad_lower_bound_of_coercive hlam₀ hQ_coerc q₁ c_g
  let C_f0 : ℝ := (1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ + ‖b₀‖ + |c₀| + 1
  have hf₀_bound : ∀ y : V, |f₀ y| ≤ C_f0 * (‖y‖ ^ 2 + 1) := fun y ↦ by
    have h0 := quad_sub_abs_le hA₀ b₀ c₀ y 0
    simp only [map_zero, inner_zero_right, mul_zero, zero_add, norm_zero, add_zero, sub_zero,
      add_sub_cancel_right] at h0
    rw [hf₀_eq]
    have htri : |(1 / 2 : ℝ) * ⟪y, A₀ y⟫_ℝ + ⟪b₀, y⟫_ℝ + c₀| ≤
        |(1 / 2 : ℝ) * ⟪y, A₀ y⟫_ℝ + ⟪b₀, y⟫_ℝ| + |c₀| := abs_add_le _ _
    have hy_le : ‖y‖ ≤ ‖y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have hA_le := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one : ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 + 1)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖)
    have hb_le := mul_le_mul_of_nonneg_left hy_le (norm_nonneg b₀)
    have hc_le : |c₀| ≤ |c₀| * (‖y‖ ^ 2 + 1) :=
      le_mul_of_one_le_right (abs_nonneg c₀) (by linarith only [sq_nonneg ‖y‖])
    dsimp [C_f0]; nlinarith only [h0, htri, hA_le, hb_le, hc_le, sq_nonneg ‖y‖]
  let L_max : ℝ := (|γ| + 1 + 2 * C_f0) / ((1 / 8 : ℝ) * lam₀)
  have hL_max_pos : 0 < L_max := by positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (1 / 8 : ℝ) * lam₀ * r_norm k ^ 2 ≤ (1 / 4 : ℝ) * lam₀ * r_norm k ^ 2 + M_ψ := by
    have hlim : Tendsto (fun k ↦ (r_norm k)⁻¹ ^ 2 * |M_ψ|) atTop (𝓝 0) := by
      simpa using (hr_inv_zero.pow 2).mul_const |M_ψ|
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlim) ((1 / 8 : ℝ) * lam₀) (by positivity)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hd1 := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd1
    have hmul := mul_le_mul_of_nonneg_left hd1.le (sq_nonneg (r_norm k))
    have hr_ne : r_norm k ≠ 0 := (hr_pos k).ne'
    have hcancel : r_norm k ^ 2 * ((r_norm k)⁻¹ ^ 2 * |M_ψ|) = |M_ψ| := by field_simp
    rw [hcancel] at hmul; linarith only [hmul, neg_abs_le M_ψ]
  have hℓ_bdd : ∀ k : ℕ, K₀ ≤ k → ℓ (y' k) ≤ L_max := fun k hk ↦ by
    have hℓ_ge0 : 0 ≤ ℓ (y' k) := hℓ_nn _ (hS_sub (hy'S k))
    have hψ_ge : (1 / 8 : ℝ) * lam₀ * r_norm k ^ 2 ≤ ψ (y' k) := (hK₀ k hk).trans (hM_ψ (y' k))
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hh_le : h (y' k) ≤ |γ| + 1 := by linarith only [hy'_h k, le_abs_self γ, h1]
    have hf₀_ge : -(C_f0 * (r_norm k ^ 2 + 1)) ≤ f₀ (y' k) := by
      linarith only [neg_abs_le (f₀ (y' k)), hf₀_bound (y' k)]
    have hr1 : 1 ≤ r_norm k ^ 2 := by
      have : (1 : ℝ) ≤ r_norm k := by linarith [hr_ge k, show (0 : ℝ) ≤ k by positivity]
      nlinarith
    have hprod : (1 / 8 : ℝ) * lam₀ * r_norm k ^ 2 * ℓ (y' k) ≤
        (|γ| + 1 + 2 * C_f0) * r_norm k ^ 2 := by
      have hpm := mul_le_mul_of_nonneg_right hψ_ge hℓ_ge0
      have hc_r : C_f0 * (r_norm k ^ 2 + 1) ≤ 2 * C_f0 * r_norm k ^ 2 := by
        nlinarith [show 0 ≤ C_f0 by positivity]
      have hγ_r : |γ| + 1 ≤ (|γ| + 1) * r_norm k ^ 2 := le_mul_of_one_le_right (by positivity) hr1
      dsimp [h] at hh_le; linarith only [hpm, hh_le, hf₀_ge, hc_r, hγ_r]
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (hr_pos k))).mp (by linarith only [hprod])
  let s_seq : ℕ → ℝ := fun k ↦ ⟪u, y' k⟫_ℝ
  let w_seq : ℕ → V := fun k ↦ y' k - s_seq k • u
  have hy'_decomp : ∀ k : ℕ, y' k = w_seq k + s_seq k • u := fun k ↦ by dsimp [w_seq]; abel
  have hu_inner1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
  have hs_ratio : Tendsto (fun k ↦ s_seq k * (r_norm k)⁻¹) atTop (𝓝 1) := by
    have heq : ∀ k : ℕ, s_seq k * (r_norm k)⁻¹ = ⟪u, (r_norm k)⁻¹ • y' k⟫_ℝ := fun k ↦ by
      dsimp [s_seq]; rw [inner_smul_right]; ring
    simp_rw [heq]; rw [← hu_inner1]
    exact ((by fun_prop : Continuous fun v : V ↦ ⟪u, v⟫_ℝ).tendsto u).comp hu_lim
  have hw_ratio : Tendsto (fun k ↦ ‖w_seq k‖ * (r_norm k)⁻¹) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, ‖w_seq k‖ * (r_norm k)⁻¹ =
        ‖(r_norm k)⁻¹ • y' k - ⟪u, (r_norm k)⁻¹ • y' k⟫_ℝ • u‖ := fun k ↦ by
      have hw_eq : (r_norm k)⁻¹ • y' k - ⟪u, (r_norm k)⁻¹ • y' k⟫_ℝ • u =
          (r_norm k)⁻¹ • w_seq k := by
        dsimp [w_seq, s_seq]; rw [smul_sub, inner_smul_right, smul_smul]
      rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos k)), mul_comm]
    simp_rw [heq]
    have hlim := ((by fun_prop : Continuous fun v : V ↦ ‖v - ⟪u, v⟫_ℝ • u‖).tendsto u).comp hu_lim
    have h0 : ‖u - ⟪u, u⟫_ℝ • u‖ = 0 := by rw [hu_inner1, one_smul, sub_self, norm_zero]
    rw [h0] at hlim; exact hlim
  have hs_inv_zero : Tendsto (fun k ↦ (s_seq k)⁻¹) atTop (𝓝 0) := by
    have heq : ∀ᶠ k in atTop, (s_seq k)⁻¹ = (r_norm k)⁻¹ / (s_seq k * (r_norm k)⁻¹) := by
      filter_upwards [Eventually.of_forall hr_pos] with k hk
      have : r_norm k ≠ 0 := hk.ne'; field_simp
    rw [tendsto_congr' heq]; simpa [Pi.div_def] using hr_inv_zero.div hs_ratio one_ne_zero
  have hw_s_zero : Tendsto (fun k ↦ ‖w_seq k‖ * (s_seq k)⁻¹) atTop (𝓝 0) := by
    have heq : ∀ᶠ k in atTop, ‖w_seq k‖ * (s_seq k)⁻¹ =
        (‖w_seq k‖ * (r_norm k)⁻¹) / (s_seq k * (r_norm k)⁻¹) := by
      filter_upwards [Eventually.of_forall hr_pos] with k hk
      have : r_norm k ≠ 0 := hk.ne'; field_simp
    rw [tendsto_congr' heq]; simpa [Pi.div_def] using hw_ratio.div hs_ratio one_ne_zero
  have hc₂_tendsto : Tendsto (fun k ↦ c₂ (y' k)) atTop (𝓝 0) := by
    have hℓ_eq_w : ∀ k : ℕ, ℓ (y' k) = ℓ (w_seq k) := fun k ↦ by
      rw [hy'_decomp k, aff_apply_zero ℓ (w_seq k + s_seq k • u), map_add, map_smul,
        smul_eq_mul, hℓu_zero, mul_zero, add_zero, ← aff_apply_zero ℓ (w_seq k)]
    have hc₂_eq_w : ∀ k : ℕ, c₂ (y' k) = c₂ (w_seq k) := fun k ↦ by
      rw [hc₂_apply, hc₂_apply, hℓ_eq_w k]
    let C₁ : ℝ := (‖Q.toContinuousLinearMap‖ + ‖q₁‖) * L_max +
      ‖A₀.toContinuousLinearMap‖ + ‖b₀‖ + 1
    have hc₁_bound : ∀ k : ℕ, K₀ ≤ k → |c₁ (w_seq k)| ≤ C₁ * (‖w_seq k‖ + 1) := fun k hk ↦ by
      dsimp [c₁]; rw [hℓu_zero, mul_zero, add_zero, ← hℓ_eq_w k]
      have hℓ_k := hℓ_bdd k hk
      have hℓ_nn_k : 0 ≤ ℓ (y' k) := hℓ_nn _ (hS_sub (hy'S k))
      have hQ_w : |⟪u, Q (w_seq k)⟫_ℝ| ≤ ‖Q.toContinuousLinearMap‖ * ‖w_seq k‖ :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [hu_norm, one_mul]; exact Q.toContinuousLinearMap.le_opNorm _)
      have hA_w : |⟪u, A₀ (w_seq k)⟫_ℝ| ≤ ‖A₀.toContinuousLinearMap‖ * ‖w_seq k‖ :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [hu_norm, one_mul]; exact A₀.toContinuousLinearMap.le_opNorm _)
      have hq₁_u : |⟪q₁, u⟫_ℝ| ≤ ‖q₁‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [hu_norm, mul_one])
      have hb₀_u : |⟪b₀, u⟫_ℝ| ≤ ‖b₀‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [hu_norm, mul_one])
      have h1 : |(⟪u, Q (w_seq k)⟫_ℝ + ⟪q₁, u⟫_ℝ) * ℓ (y' k)| ≤
          (|⟪u, Q (w_seq k)⟫_ℝ| + |⟪q₁, u⟫_ℝ|) * ℓ (y' k) := by
        rw [abs_mul, abs_of_nonneg hℓ_nn_k]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hℓ_nn_k
      have h2 : |⟪u, A₀ (w_seq k)⟫_ℝ + ⟪b₀, u⟫_ℝ| ≤ |⟪u, A₀ (w_seq k)⟫_ℝ| + |⟪b₀, u⟫_ℝ| :=
        abs_add_le _ _
      have h3 := abs_add_le ((⟪u, Q (w_seq k)⟫_ℝ + ⟪q₁, u⟫_ℝ) * ℓ (y' k))
        (⟪u, A₀ (w_seq k)⟫_ℝ + ⟪b₀, u⟫_ℝ)
      have hw : 0 ≤ ‖w_seq k‖ := norm_nonneg _
      have hQ0 : 0 ≤ ‖Q.toContinuousLinearMap‖ := norm_nonneg _
      have hA0 : 0 ≤ ‖A₀.toContinuousLinearMap‖ := norm_nonneg _
      have hq0 : 0 ≤ ‖q₁‖ := norm_nonneg _
      have hb0 : 0 ≤ ‖b₀‖ := norm_nonneg _
      have hQ_le : ‖Q.toContinuousLinearMap‖ * ‖w_seq k‖ ≤
          ‖Q.toContinuousLinearMap‖ * (‖w_seq k‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) hQ0
      have hq_le : ‖q₁‖ ≤ ‖q₁‖ * (‖w_seq k‖ + 1) :=
        le_mul_of_one_le_right hq0 (by linarith only [hw])
      have hA_le : ‖A₀.toContinuousLinearMap‖ * ‖w_seq k‖ ≤
          ‖A₀.toContinuousLinearMap‖ * (‖w_seq k‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) hA0
      have hb_le : ‖b₀‖ ≤ ‖b₀‖ * (‖w_seq k‖ + 1) :=
        le_mul_of_one_le_right hb0 (by linarith only [hw])
      have h1' := mul_le_mul_of_nonneg_right (add_le_add hQ_le hq_le) hL_max_pos.le
      have hstep : (‖Q.toContinuousLinearMap‖ * ‖w_seq k‖ + ‖q₁‖) * L_max +
          (‖A₀.toContinuousLinearMap‖ * ‖w_seq k‖ + ‖b₀‖) ≤ C₁ * (‖w_seq k‖ + 1) := by
        dsimp [C₁]; linarith only [h1', hA_le, hb_le, hw]
      have hmid : (|⟪u, Q (w_seq k)⟫_ℝ| + |⟪q₁, u⟫_ℝ|) * ℓ (y' k) +
          (|⟪u, A₀ (w_seq k)⟫_ℝ| + |⟪b₀, u⟫_ℝ|) ≤
          (‖Q.toContinuousLinearMap‖ * ‖w_seq k‖ + ‖q₁‖) * L_max +
          (‖A₀.toContinuousLinearMap‖ * ‖w_seq k‖ + ‖b₀‖) := by gcongr
      linarith only [h1, h2, h3, hmid, hstep]
    have hs_pos_ev : ∀ᶠ k in atTop, 0 < s_seq k := by
      filter_upwards [hs_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        Eventually.of_forall hr_pos] with k hsr hrp
      have h1 := mul_lt_mul_of_pos_right hsr hrp
      have hr_ne : r_norm k ≠ 0 := hrp.ne'
      have hcancel : s_seq k * (r_norm k)⁻¹ * r_norm k = s_seq k := by field_simp
      rw [hcancel] at h1; linarith only [h1, hrp]
    let ub : ℕ → ℝ := fun k ↦
      (|γ| + 1 + |M_ψ| * L_max) * (s_seq k)⁻¹ ^ 2 +
      C₁ * (‖w_seq k‖ * (s_seq k)⁻¹ + (s_seq k)⁻¹) +
      C_f0 * ((‖w_seq k‖ * (s_seq k)⁻¹) ^ 2 + (s_seq k)⁻¹ ^ 2)
    have hub_tendsto : Tendsto ub atTop (𝓝 0) := by
      simpa [ub] using (((hs_inv_zero.pow 2).const_mul (|γ| + 1 + |M_ψ| * L_max)).add
        ((hw_s_zero.add hs_inv_zero).const_mul C₁)).add
        (((hw_s_zero.pow 2).add (hs_inv_zero.pow 2)).const_mul C_f0)
    refine squeeze_zero' (Eventually.of_forall fun k ↦ hc₂_nn _ (hS_sub (hy'S k))) ?_ hub_tendsto
    filter_upwards [eventually_ge_atTop K₀, hs_pos_ev] with k hk hsp
    have hh_expand : h (y' k) = c₂ (y' k) * s_seq k ^ 2 + c₁ (w_seq k) * s_seq k +
        (ψ (w_seq k) * ℓ (y' k) + f₀ (w_seq k)) := by
      conv_lhs => rw [hy'_decomp k]
      rw [hh_quad_ray, ← hc₂_eq_w k]; dsimp [h]; rw [← hℓ_eq_w k]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hh_le : h (y' k) ≤ |γ| + 1 := by linarith only [hy'_h k, le_abs_self γ, h1]
    have hψw_ge : -(|M_ψ| * L_max) ≤ ψ (w_seq k) * ℓ (y' k) := by
      have hℓ_nn_k : 0 ≤ ℓ (y' k) := hℓ_nn _ (hS_sub (hy'S k))
      have hM_le : M_ψ ≤ ψ (w_seq k) := by
        have hM := hM_ψ (w_seq k); dsimp [ψ]
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hlam₀.le, sq_nonneg ‖w_seq k‖]
      have h1' := mul_le_mul_of_nonneg_right ((neg_abs_le M_ψ).trans hM_le) hℓ_nn_k
      have h2' : -(|M_ψ| * L_max) ≤ -|M_ψ| * ℓ (y' k) := by
        nlinarith only [abs_nonneg M_ψ, hℓ_bdd k hk]
      linarith only [h1', h2']
    have hf₀w_ge : -(C_f0 * (‖w_seq k‖ ^ 2 + 1)) ≤ f₀ (w_seq k) := by
      linarith only [neg_abs_le (f₀ (w_seq k)), hf₀_bound (w_seq k)]
    have hc₁w_ge : -(C₁ * (‖w_seq k‖ + 1) * s_seq k) ≤ c₁ (w_seq k) * s_seq k := by
      have hb1 : -(C₁ * (‖w_seq k‖ + 1)) ≤ c₁ (w_seq k) := by
        linarith only [neg_abs_le (c₁ (w_seq k)), hc₁_bound k hk]
      have hb2 := mul_le_mul_of_nonneg_right hb1 hsp.le
      linarith only [hb2]
    have hmul_le : c₂ (y' k) * s_seq k ^ 2 ≤
        (|γ| + 1 + |M_ψ| * L_max) + C₁ * (‖w_seq k‖ + 1) * s_seq k +
          C_f0 * (‖w_seq k‖ ^ 2 + 1) := by
      linarith only [hh_expand, hh_le, hψw_ge, hf₀w_ge, hc₁w_ge]
    have hs_ne : s_seq k ≠ 0 := hsp.ne'
    have hdiv := mul_le_mul_of_nonneg_right hmul_le (sq_nonneg (s_seq k)⁻¹)
    have hlhs : c₂ (y' k) * s_seq k ^ 2 * (s_seq k)⁻¹ ^ 2 = c₂ (y' k) := by field_simp
    have hrhs : ((|γ| + 1 + |M_ψ| * L_max) + C₁ * (‖w_seq k‖ + 1) * s_seq k +
        C_f0 * (‖w_seq k‖ ^ 2 + 1)) * (s_seq k)⁻¹ ^ 2 = ub k := by
      dsimp [ub]; field_simp
    rwa [hlhs, hrhs] at hdiv
  have hc₂_zero : ∃ y₀ ∈ P, c₂ y₀ = 0 := by
    by_contra hno; push Not at hno
    have hc₂_quad : IsQuadFun c₂ := by
      have heq : (c₂ : V → ℝ) = fun y ↦ c₂.linear y + c₂ 0 := by ext y; exact aff_apply_zero c₂ y
      rw [heq]; exact (isQuadFun_linear c₂.linear).add (isQuadFun_const (c₂ 0))
    obtain ⟨y_c, hy_cP, hy_c_min⟩ := exists_isMinOn_isQuadFun_of_isConvexPolyhedron
      hP hP_ne hc₂_quad ⟨0, by rintro _ ⟨y, hyP, rfl⟩; exact hc₂_nn y hyP⟩
    change ∀ x ∈ P, c₂ y_c ≤ c₂ x at hy_c_min
    have hpos_c : 0 < c₂ y_c := lt_of_le_of_ne (hc₂_nn y_c hy_cP) (Ne.symm (hno y_c hy_cP))
    have hle_lim : c₂ y_c ≤ 0 := ge_of_tendsto' hc₂_tendsto fun k ↦ hy_c_min _ (hS_sub (hy'S k))
    linarith only [hpos_c, hle_lim]
  obtain ⟨y₀, hy₀P, hy₀_zero⟩ := hc₂_zero
  exact ⟨q_uu, a_uu, y₀, hq_uu_pos, hc₂_nn, hy₀P, hy₀_zero, hc₂_tendsto⟩

/-- **Asymptotic Attainment on Parabolic Sections of Polyhedra:** if `P` is a convex polyhedron
in a finite-dimensional real inner product space `V`, `Q` is symmetric and strictly coercive, `ℓ`
is affine and nonnegative on `P`, `f₀` is quadratic, and `S_valid ⊆ P` is nonempty, closed, and
contains `P \ B(0, R₀)` (`∀ y ∈ P, R₀ ≤ ‖y‖ → y ∈ S_valid`), then whenever
`h(y) = ((1 / 2) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g) * ℓ y + f₀ y` is bounded below on `S_valid`,
`h` attains its global minimum on `S_valid`. -/
theorem exists_isMinOn_parabolic_section.{u} :
    ∀ (d : ℕ) {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d →
      ∀ {P : Set V}, TauCeti.IsConvexPolyhedron P →
      ∀ {Q : V →ₗ[ℝ] V}, Q.IsSymmetric →
      ∀ {lam₀ : ℝ}, 0 < lam₀ → (∀ y : V, lam₀ * ‖y‖ ^ 2 ≤ ⟪y, Q y⟫_ℝ) →
      ∀ (q₁ : V) (c_g : ℝ) (ℓ : V →ᵃ[ℝ] ℝ), (∀ y ∈ P, 0 ≤ ℓ y) →
      ∀ {f₀ : V → ℝ}, IsQuadFun f₀ →
      ∀ {S_valid : Set V}, IsClosed S_valid → S_valid.Nonempty → S_valid ⊆ P →
      ∀ (R₀ : ℝ), (∀ y ∈ P, R₀ ≤ ‖y‖ → y ∈ S_valid) →
      BddBelow ((fun y ↦ ((1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g) * ℓ y + f₀ y) ''
        S_valid) →
      ∃ yStar ∈ S_valid,
        IsMinOn (fun y ↦ ((1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g) * ℓ y + f₀ y)
          S_valid yStar := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd P hP Q hQ lam₀ hlam₀ hQ_coerc q₁ c_g ℓ hℓ_nn f₀ hf₀
      S_valid hS_closed hS_ne hS_sub R₀ hR₀ hbdd
    let ψ : V → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g
    let h : V → ℝ := fun y ↦ ψ y * ℓ y + f₀ y
    change BddBelow (h '' S_valid) at hbdd
    change ∃ yStar ∈ S_valid, IsMinOn h S_valid yStar
    by_cases hd0 : d = 0
    · subst hd0
      have : Subsingleton V := Module.finrank_zero_iff.mp hd
      obtain ⟨y₀, hy₀⟩ := hS_ne
      exact ⟨y₀, hy₀, fun y _ ↦ le_of_eq (congrArg h (Subsingleton.elim y₀ y))⟩
    · by_cases hℓ_const : ℓ.linear = 0
      · have hh_eq : h = (ℓ 0) • ψ + f₀ := by
          ext y; dsimp [h]; rw [aff_apply_zero ℓ y, hℓ_const]; simp; ring
        have hψ_quad : IsQuadFun ψ := by
          rw [isQuadFun_iff_exists_isSymmetric]; exact ⟨Q, q₁, c_g, hQ, fun y ↦ by simp [ψ]⟩
        have hh_quad : IsQuadFun h := by rw [hh_eq]; exact (hψ_quad.smul (ℓ 0)).add hf₀
        have hbdd_P : BddBelow (h '' P) := by
          rcases hbdd with ⟨γ_S, hγ_S⟩
          let K_b : Set V := P ∩ Metric.closedBall 0 (max R₀ 0)
          have hKb_cpt : IsCompact K_b :=
            (isCompact_closedBall (0 : V) (max R₀ 0)).inter_left hP.isClosed
          rcases K_b.eq_empty_or_nonempty with hKb_empty | hKb_ne
          · refine ⟨γ_S, ?_⟩; rintro _ ⟨y, hyP, rfl⟩
            have hge : R₀ ≤ ‖y‖ := by
              by_contra hlt; push Not at hlt
              have hmem : y ∈ K_b := ⟨hyP, by simpa using le_trans hlt.le (le_max_left R₀ 0)⟩
              rw [hKb_empty] at hmem; exact False.elim hmem
            exact hγ_S ⟨y, hR₀ y hyP hge, rfl⟩
          · obtain ⟨y_b, _, hy_b_min⟩ :=
              hKb_cpt.exists_isMinOn hKb_ne hh_quad.continuous.continuousOn
            refine ⟨min γ_S (h y_b), ?_⟩; rintro _ ⟨y, hyP, rfl⟩
            by_cases hge : max R₀ 0 ≤ ‖y‖
            · exact (min_le_left _ _).trans
                (hγ_S ⟨y, hR₀ y hyP ((le_max_left R₀ 0).trans hge), rfl⟩)
            · push Not at hge
              exact (min_le_right _ _).trans (hy_b_min ⟨hyP, by simpa using hge.le⟩)
        exact exists_isMinOn_quad_of_polyhedron_compl_ball hP hS_closed hS_ne hS_sub R₀ hR₀
          hh_quad hbdd_P
      · let γ : ℝ := sInf (h '' S_valid)
        have hγ_le : ∀ y ∈ S_valid, γ ≤ h y := fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
        have hex_seq : ∀ k : ℕ, ∃ y ∈ S_valid, h y ≤ γ + 1 / ((k : ℝ) + 1) := fun k ↦ by
          have hlt : γ < γ + 1 / ((k : ℝ) + 1) := by
            linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
          obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt (hS_ne.image h) hlt
          exact ⟨y, hy, hy_lt.le⟩
        choose y_seq hy_seq_S hy_seq_val using hex_seq
        by_cases hseq_bdd : ∃ R : ℝ, ∀ k : ℕ, ‖y_seq k‖ ≤ R
        · obtain ⟨R, hR⟩ := hseq_bdd
          let K_R : Set V := S_valid ∩ Metric.closedBall 0 R
          have hKR_cpt : IsCompact K_R := (isCompact_closedBall (0 : V) R).inter_left hS_closed
          have hh_cont : Continuous h := by
            have hψ_cont : Continuous ψ := by
              rw [show ψ = fun y ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫_ℝ + ⟪q₁, y⟫_ℝ + c_g from rfl]; fun_prop
            have hℓ_cont : Continuous ℓ := by
              have heq : (ℓ : V → ℝ) = fun y ↦ ℓ.linear.toContinuousLinearMap y + ℓ 0 := by
                ext y; exact aff_apply_zero ℓ y
              rw [heq]; fun_prop
            exact (hψ_cont.mul hℓ_cont).add hf₀.continuous
          obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := hKR_cpt.exists_isMinOn
            ⟨y_seq 0, hy_seq_S 0, by simpa using hR 0⟩ hh_cont.continuousOn
          refine ⟨yStar, hyStar_mem.1, fun y hyS ↦ ?_⟩
          have hle_γ : h yStar ≤ γ := by
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
            have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h1 : 1 / ((k : ℝ) + 1) < ε := by
              rw [div_lt_iff₀ hk_pos]; have h2 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
              nlinarith
            have hstep : h yStar ≤ h (y_seq k) := hyStar_min ⟨hy_seq_S k, by simpa using hR k⟩
            linarith only [hstep, hy_seq_val k, h1]
          exact hle_γ.trans (hγ_le y hyS)
        · push Not at hseq_bdd
          have hex_unbdd : ∀ (k : ℕ) (M : ℕ), ∃ n : ℕ, M ≤ n ∧ (k : ℝ) + 1 ≤ ‖y_seq n‖ := by
            intro k M
            let supM : ℝ := (Finset.range (M + 1)).sup'
              ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun i ↦ ‖y_seq i‖)
            obtain ⟨n, hn⟩ := hseq_bdd (max ((k : ℝ) + 1) supM)
            refine ⟨n, ?_, (le_max_left _ _).trans hn.le⟩
            by_contra hlt; push Not at hlt
            have hle1 : ‖y_seq n‖ ≤ supM :=
              Finset.le_sup' (f := fun i ↦ ‖y_seq i‖) (Finset.mem_range.mpr (by omega))
            linarith [le_max_right ((k : ℝ) + 1) supM]
          let idx : ℕ → ℕ := Nat.rec (hex_unbdd 0 0).choose
            (fun k prev ↦ (hex_unbdd (k + 1) (prev + 1)).choose)
          have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦
            Nat.lt_of_succ_le (hex_unbdd (k + 1) (idx k + 1)).choose_spec.1
          have hidx_norm : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖y_seq (idx k)‖ := fun k ↦ by
            cases k with
            | zero => exact (hex_unbdd 0 0).choose_spec.2
            | succ k => exact (hex_unbdd (k + 1) (idx k + 1)).choose_spec.2
          let u_raw : ℕ → V := fun k ↦ ‖y_seq (idx k)‖⁻¹ • y_seq (idx k)
          have hu_raw_sphere : ∀ k : ℕ, u_raw k ∈ Metric.sphere (0 : V) 1 := fun k ↦ by
            have hpos : 0 < ‖y_seq (idx k)‖ := lt_of_lt_of_le (by positivity) (hidx_norm k)
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
          obtain ⟨u, hu_sphere, sub_φ, hsub_mono, hu_tendsto⟩ :=
            (isCompact_sphere (0 : V) 1).tendsto_subseq hu_raw_sphere
          have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sphere
          let y' : ℕ → V := fun k ↦ y_seq (idx (sub_φ k))
          let r_norm : ℕ → ℝ := fun k ↦ ‖y' k‖
          have hr_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ r_norm k := fun k ↦ by
            have hphi : (k : ℝ) ≤ (sub_φ k : ℝ) := Nat.cast_le.mpr (hsub_mono.id_le k)
            linarith [hidx_norm (sub_φ k)]
          have hr_pos : ∀ k : ℕ, 0 < r_norm k := fun k ↦ lt_of_lt_of_le (by positivity) (hr_ge k)
          have hy'_val : ∀ k : ℕ, h (y' k) ≤ γ + 1 / ((k : ℝ) + 1) := fun k ↦ by
            have hidx_ge : (k : ℝ) ≤ (idx (sub_φ k) : ℝ) :=
              Nat.cast_le.mpr ((hidx_mono.comp hsub_mono).id_le k)
            have hfrac : 1 / ((idx (sub_φ k) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by linarith only [hidx_ge])
            linarith only [hy_seq_val (idx (sub_φ k)), hfrac]
          obtain ⟨q_uu, a_uu, y₀, hq_uu_pos, hc₂_nn, hy₀P, hy₀_zero, hc₂_tendsto⟩ :=
            exists_supporting_affine_of_unbdd_parabolic hP hQ hlam₀ hQ_coerc q₁ c_g ℓ hℓ_nn hf₀
              hS_ne hS_sub R₀ hR₀ hbdd y' (fun k ↦ hy_seq_S (idx (sub_φ k))) hy'_val
              hr_ge hu_norm hu_tendsto
          let c₂ : V →ᵃ[ℝ] ℝ := ((1 / 2 : ℝ) * q_uu) • ℓ + AffineMap.const ℝ V ((1 / 2 : ℝ) * a_uu)
          have hc₂_apply : ∀ y : V, c₂ y = (1 / 2 : ℝ) * q_uu * ℓ y + (1 / 2 : ℝ) * a_uu :=
            fun y ↦ by simp [c₂]
          have hc₂_lin : c₂.linear ≠ 0 := fun hzero ↦ by
            have hsmul : ((1 / 2 : ℝ) * q_uu) • ℓ.linear = 0 := by simpa [c₂] using hzero
            exact hℓ_const ((smul_eq_zero.mp hsmul).resolve_left (by positivity))
          obtain ⟨C_h, hC_h_nn, hhoffman⟩ := exists_hoffman_supporting_hyperplane
            hP c₂ hc₂_nn ⟨y₀, hy₀P, hy₀_zero⟩
          choose z_seq hz_seq_P hz_seq_zero hz_seq_dist using fun k ↦
            hhoffman (y' k) (hS_sub (hy_seq_S (idx (sub_φ k))))
          obtain ⟨M_ψ, hM_ψ⟩ := quad_lower_bound_of_coercive hlam₀ hQ_coerc q₁ c_g
          obtain ⟨A₀, b₀, c₀, hA₀, hf₀_eq⟩ := isQuadFun_iff_exists_isSymmetric.mp hf₀
          let L_max : ℝ := |a_uu| / q_uu + 1
          let C_lin : ℝ := ((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * L_max * C_h +
            ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * C_h + 1
          obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k →
              C_h * c₂ (y' k) ≤ 1 ∧ R₀ + 1 ≤ r_norm k ∧
              C_lin * (r_norm k + 1) ≤
                ((1 / 4 : ℝ) * lam₀ * r_norm k ^ 2 + M_ψ) * (2 / q_uu) := by
            have h1 : ∀ᶠ k in atTop, C_h * c₂ (y' k) ≤ 1 :=
              (hc₂_tendsto.const_mul C_h).eventually (Iic_mem_nhds (by norm_num : C_h * 0 < 1))
            have h2 : ∀ᶠ k in atTop, R₀ + 1 ≤ r_norm k := by
              filter_upwards [eventually_ge_atTop (Nat.ceil (max (R₀ + 1) 0))] with k hk
              linarith only [(Nat.le_ceil _).trans (Nat.cast_le.mpr hk),
                le_max_left (R₀ + 1) 0, hr_ge k]
            have h3 : ∀ᶠ k in atTop, C_lin * (r_norm k + 1) ≤
                ((1 / 4 : ℝ) * lam₀ * r_norm k ^ 2 + M_ψ) * (2 / q_uu) := by
              let α_lead : ℝ := (1 / 4 : ℝ) * lam₀ * (2 / q_uu)
              have hα_pos : 0 < α_lead := by positivity
              let R_big : ℝ := max 1 ((C_lin * 2 + |M_ψ| * (2 / q_uu) + 1) / α_lead)
              filter_upwards [eventually_ge_atTop (Nat.ceil R_big)] with k hk
              have hr_big : R_big ≤ r_norm k :=
                le_trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)) (by linarith only [hr_ge k])
              have hr1 : 1 ≤ r_norm k := (le_max_left _ _).trans hr_big
              have hmul0 := (div_le_iff₀ hα_pos).mp ((le_max_right _ _).trans hr_big)
              have hmul_r := mul_le_mul_of_nonneg_right
                (by linarith only [hmul0] : C_lin * 2 + |M_ψ| * (2 / q_uu) + 1 ≤ α_lead * r_norm k)
                (by linarith only [hr1])
              have hlin : C_lin * (r_norm k + 1) ≤ C_lin * 2 * r_norm k := by
                nlinarith [show 0 < C_lin by positivity]
              have hM_r : |M_ψ| * (2 / q_uu) ≤ (|M_ψ| * (2 / q_uu)) * r_norm k :=
                le_mul_of_one_le_right (by positivity) hr1
              have hM_term : -(|M_ψ| * (2 / q_uu)) ≤ M_ψ * (2 / q_uu) := by
                simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le M_ψ) (by positivity)
              dsimp [α_lead] at hmul_r
              have hring_l : (C_lin * 2 + |M_ψ| * (2 / q_uu) + 1) * r_norm k =
                  C_lin * 2 * r_norm k + (|M_ψ| * (2 / q_uu)) * r_norm k + r_norm k := by ring
              have hring_r : ((1 / 4 : ℝ) * lam₀ * r_norm k ^ 2 + M_ψ) * (2 / q_uu) =
                  ((1 / 4 : ℝ) * lam₀ * (2 / q_uu) * r_norm k) * r_norm k +
                    M_ψ * (2 / q_uu) := by ring
              generalize (2 / q_uu) = inv_q at hmul_r hM_r hM_term hring_l hring_r ⊢
              linarith only [hlin, hmul_r, hM_r, hM_term, hring_l, hring_r, hr1]
            exact eventually_atTop.mp (h1.and (h2.and h3))
          have hz_valid_and_le : ∀ k : ℕ, K₁ ≤ k → z_seq k ∈ S_valid ∧ h (z_seq k) ≤ h (y' k) := by
            intro k hk
            obtain ⟨hdist1, hr_big, hdom⟩ := hK₁ k hk
            have hz_norm_le : ‖z_seq k‖ ≤ r_norm k + 1 := by
              have htri : ‖z_seq k‖ ≤ ‖y' k‖ + ‖y' k - z_seq k‖ := by
                simpa [sub_eq_add_neg] using norm_sub_le (y' k) (y' k - z_seq k)
              linarith only [htri, hz_seq_dist k, hdist1]
            have hz_norm_ge : R₀ ≤ ‖z_seq k‖ := by
              have htri : ‖y' k‖ ≤ ‖z_seq k‖ + ‖y' k - z_seq k‖ := by
                simpa using norm_add_le (z_seq k) (y' k - z_seq k)
              dsimp [r_norm] at hr_big; linarith only [htri, hr_big, hz_seq_dist k, hdist1]
            refine ⟨hR₀ (z_seq k) (hz_seq_P k) hz_norm_ge, ?_⟩
            have hc₂_k_nn : 0 ≤ c₂ (y' k) := hc₂_nn _ (hS_sub (hy_seq_S (idx (sub_φ k))))
            have hℓ_diff : ℓ (y' k) - ℓ (z_seq k) = (2 / q_uu) * c₂ (y' k) := by
              have h1 := hz_seq_zero k; rw [hc₂_apply] at h1 ⊢
              have hq_ne : q_uu ≠ 0 := hq_uu_pos.ne'; field_simp; linarith only [h1]
            have hℓz_nn : 0 ≤ ℓ (z_seq k) := hℓ_nn _ (hz_seq_P k)
            have hℓz_le : ℓ (z_seq k) ≤ L_max := by
              have h1 := hz_seq_zero k; rw [hc₂_apply] at h1
              have h2 : ℓ (z_seq k) = (-a_uu) / q_uu := by
                have hq_ne : q_uu ≠ 0 := hq_uu_pos.ne'; field_simp; linarith only [h1]
              have h3 : (-a_uu) / q_uu ≤ |a_uu| / q_uu :=
                div_le_div_of_nonneg_right (neg_le_abs a_uu) hq_uu_pos.le
              dsimp [L_max]; linarith only [h2, h3]
            have hsum_norm : ‖y' k‖ + ‖z_seq k‖ ≤ 3 * (r_norm k + 1) := by
              dsimp [r_norm] at *; linarith only [hz_norm_le, hr_pos k]
            have hψ_diff : |ψ (y' k) - ψ (z_seq k)| ≤
                ((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * (r_norm k + 1) *
                  ‖y' k - z_seq k‖ := by
              have hq1_le : ‖q₁‖ ≤ ‖q₁‖ * (r_norm k + 1) :=
                le_mul_of_one_le_right (norm_nonneg q₁) (by linarith only [(hr_pos k).le])
              calc |ψ (y' k) - ψ (z_seq k)|
                  ≤ ((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * (‖y' k‖ + ‖z_seq k‖) + ‖q₁‖) *
                      ‖y' k - z_seq k‖ := quad_sub_abs_le hQ q₁ c_g (y' k) (z_seq k)
                _ ≤ ((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * (3 * (r_norm k + 1)) +
                      ‖q₁‖ * (r_norm k + 1)) * ‖y' k - z_seq k‖ := by gcongr
                _ = ((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * (r_norm k + 1) *
                      ‖y' k - z_seq k‖ := by ring
            have hf₀_diff : |f₀ (y' k) - f₀ (z_seq k)| ≤
                ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * (r_norm k + 1) *
                  ‖y' k - z_seq k‖ := by
              rw [hf₀_eq (y' k), hf₀_eq (z_seq k)]
              have hb0_le : ‖b₀‖ ≤ ‖b₀‖ * (r_norm k + 1) :=
                le_mul_of_one_le_right (norm_nonneg b₀) (by linarith only [(hr_pos k).le])
              calc |((1 / 2 : ℝ) * ⟪y' k, A₀ (y' k)⟫_ℝ + ⟪b₀, y' k⟫_ℝ + c₀) -
                      ((1 / 2 : ℝ) * ⟪z_seq k, A₀ (z_seq k)⟫_ℝ + ⟪b₀, z_seq k⟫_ℝ + c₀)|
                  ≤ ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * (‖y' k‖ + ‖z_seq k‖) + ‖b₀‖) *
                      ‖y' k - z_seq k‖ := quad_sub_abs_le hA₀ b₀ c₀ (y' k) (z_seq k)
                _ ≤ ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * (3 * (r_norm k + 1)) +
                      ‖b₀‖ * (r_norm k + 1)) * ‖y' k - z_seq k‖ := by gcongr
                _ = ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * (r_norm k + 1) *
                      ‖y' k - z_seq k‖ := by ring
            have hdiff_id : h (y' k) - h (z_seq k) =
                ψ (y' k) * (ℓ (y' k) - ℓ (z_seq k)) +
                  (ψ (y' k) - ψ (z_seq k)) * ℓ (z_seq k) + (f₀ (y' k) - f₀ (z_seq k)) := by
              dsimp [h]; ring
            have ht1 : ((1 / 4 : ℝ) * lam₀ * r_norm k ^ 2 + M_ψ) * (2 / q_uu) * c₂ (y' k) ≤
                ψ (y' k) * (ℓ (y' k) - ℓ (z_seq k)) := by
              rw [hℓ_diff, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hM_ψ (y' k)) (by positivity)) (by positivity)
            have ht2 : -(((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * L_max * C_h *
                (r_norm k + 1) * c₂ (y' k)) ≤ (ψ (y' k) - ψ (z_seq k)) * ℓ (z_seq k) := by
              have hL_nn : 0 ≤ L_max := by positivity
              have h1 : |ψ (y' k) - ψ (z_seq k)| * ℓ (z_seq k) ≤
                  ((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * L_max * C_h *
                    (r_norm k + 1) * c₂ (y' k) := by
                calc |ψ (y' k) - ψ (z_seq k)| * ℓ (z_seq k)
                    ≤ (((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * (r_norm k + 1) *
                        ‖y' k - z_seq k‖) * L_max :=
                      mul_le_mul hψ_diff hℓz_le hℓz_nn (by positivity)
                  _ ≤ (((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * (r_norm k + 1) *
                        (C_h * c₂ (y' k))) * L_max := by gcongr; exact hz_seq_dist k
                  _ = _ := by ring
              have h2 := mul_le_mul_of_nonneg_right (neg_abs_le (ψ (y' k) - ψ (z_seq k))) hℓz_nn
              linarith only [h1, h2]
            have ht3 : -(((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * C_h *
                (r_norm k + 1) * c₂ (y' k)) ≤ f₀ (y' k) - f₀ (z_seq k) := by
              have h1 : |f₀ (y' k) - f₀ (z_seq k)| ≤
                  ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * C_h *
                    (r_norm k + 1) * c₂ (y' k) := by
                calc |f₀ (y' k) - f₀ (z_seq k)|
                    ≤ ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * (r_norm k + 1) *
                        ‖y' k - z_seq k‖ := hf₀_diff
                  _ ≤ ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * (r_norm k + 1) *
                        (C_h * c₂ (y' k)) := by gcongr; exact hz_seq_dist k
                  _ = _ := by ring
              linarith only [h1, neg_abs_le (f₀ (y' k) - f₀ (z_seq k))]
            have hdom_mul :
                (((1 / 2 : ℝ) * ‖Q.toContinuousLinearMap‖ * 3 + ‖q₁‖) * L_max * C_h +
                  ((1 / 2 : ℝ) * ‖A₀.toContinuousLinearMap‖ * 3 + ‖b₀‖) * C_h + 1) *
                  (r_norm k + 1) * c₂ (y' k) ≤
                ((1 / 4 : ℝ) * lam₀ * r_norm k ^ 2 + M_ψ) * (2 / q_uu) * c₂ (y' k) :=
              mul_le_mul_of_nonneg_right hdom hc₂_k_nn
            have hrem_nn : 0 ≤ (r_norm k + 1) * c₂ (y' k) := by positivity
            generalize (2 / q_uu) = inv_q at ht1 hdom_mul
            linarith only [hdiff_id, ht1, ht2, ht3, hdom_mul, hrem_nn]
          obtain ⟨xStar, hxStar_S, hxStar_min⟩ := exists_isMinOn_affine_slice_parabolic
            ih hd hP hQ hlam₀ hQ_coerc q₁ c_g ℓ hℓ_nn hf₀ hS_closed hS_sub R₀ hR₀ hbdd
            c₂ hc₂_lin hy₀_zero ⟨z_seq K₁, (hz_valid_and_le K₁ le_rfl).1, hz_seq_zero K₁⟩
          refine ⟨xStar, hxStar_S, fun y hyS ↦ ?_⟩
          have hle_γ : h xStar ≤ γ := by
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
            let k : ℕ := max K₁ k₀
            have hstep1 : h xStar ≤ h (z_seq k) :=
              hxStar_min (z_seq k) (hz_valid_and_le k (le_max_left _ _)).1 (hz_seq_zero k)
            have hstep2 : h (z_seq k) ≤ h (y' k) := (hz_valid_and_le k (le_max_left _ _)).2
            have hk_ge : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
            have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hfrac : 1 / ((k : ℝ) + 1) < ε := by
              rw [div_lt_iff₀ hk_pos]; have h3 : 1 < (k₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hk₀
              nlinarith
            linarith only [hstep1, hstep2, hy'_val k, hfrac]
          exact hle_γ.trans (hγ_le y hyS)

example :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g : Fin 1 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun _ ↦
      -(innerₗ (EuclideanSpace ℝ (Fin 2)) e₀).toContinuousLinearMap.toContinuousAffineMap
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∀ i : Fin 1, g i y ≤ 0}
    let S : Set (EuclideanSpace ℝ (Fin 2)) := P ∩ {y | (1 : ℝ) ≤ ‖y‖}
    let ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := (innerₗ (EuclideanSpace ℝ (Fin 2)) e₀).toAffineMap
    (∃ yStar ∈ S, IsMinOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ) S yStar) ∧
      (∃ yStar ∈ S,
        IsMinOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ((1 / 2 : ℝ) * ⟪y, LinearMap.id (R := ℝ) y⟫_ℝ +
            ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ + 1) * ℓ y + 0) S yStar) := by
  intro e₀ g P S ℓ
  have hP : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_setOf_forall g
  have hS_closed : IsClosed S := hP.isClosed.inter (isClosed_le continuous_const continuous_norm)
  have hS_ne : S.Nonempty := ⟨e₀, fun _ ↦ by
    change -(⟪e₀, e₀⟫_ℝ) ≤ 0
    linarith [real_inner_self_nonneg (x := e₀)], by simp [e₀]⟩
  have hR₀ : ∀ y ∈ P, (1 : ℝ) ≤ ‖y‖ → y ∈ S := fun _ hyP hnorm ↦ ⟨hyP, hnorm⟩
  have hℓ_nn : ∀ y ∈ P, 0 ≤ ℓ y := fun y hyP ↦ by
    have h := hyP 0; change -(⟪e₀, y⟫_ℝ) ≤ 0 at h; change 0 ≤ ⟪e₀, y⟫_ℝ; linarith
  have hquad : IsQuadFun (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ) := by
    rw [isQuadFun_iff_exists_isSymmetric]
    exact ⟨(2 : ℝ) • LinearMap.id (R := ℝ), 0, 0,
      fun x y ↦ by simp [inner_smul_left, inner_smul_right],
      fun y ↦ by simp [inner_smul_right]⟩
  refine ⟨exists_isMinOn_quad_of_polyhedron_compl_ball hP hS_closed hS_ne Set.inter_subset_left 1
      hR₀ hquad ⟨0, by rintro _ ⟨y, _, rfl⟩; exact real_inner_self_nonneg⟩,
    exists_isMinOn_parabolic_section 2 finrank_euclideanSpace_fin hP (fun _ _ ↦ rfl)
      zero_lt_one (fun y ↦ by rw [one_mul, LinearMap.id_apply, real_inner_self_eq_norm_sq])
      0 1 ℓ hℓ_nn (isQuadFun_const 0) hS_closed hS_ne Set.inter_subset_left 1 hR₀ ⟨0, by
        rintro _ ⟨y, hyS, rfl⟩
        have h1 : 0 ≤ (1 / 2 : ℝ) * ⟪y, LinearMap.id (R := ℝ) y⟫_ℝ +
            ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ + 1 := by
          rw [LinearMap.id_apply, inner_zero_left, add_zero]
          linarith [real_inner_self_nonneg (x := y)]
        have h2 : 0 ≤ ℓ y := hℓ_nn y hyS.1
        positivity⟩⟩

end ParabolicSectionAsymptotics

end PaperLib.Optimization
