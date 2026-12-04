module

public import PaperLib.Geometry.Convex.FlatAsymptote.Mirkil
public import PaperLib.Optimization.FrankWolfe.Polynomial
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Kummer's Parametric Quadratic Programming Theorem and Motzkin Subspace Slice Lemma

Parametric quadratic optimization over finitely generated (polyhedral) pointed convex cones in
finite-dimensional real inner product spaces (Kummer 1977; Bank–Guddat–Klatte–Kummer–Tammer 1983,
Theorem 5.5.1), attainment for quadratic functions on Minkowski sums `K + D` of compact sets and
finitely generated cones, the Motzkin subspace slice lemma, and stability of `K + D` sets under
finite intersections, Cartesian products, affine images, and affine preimages.

## Main declarations

* `Optimization.quadConeDomain`, `Optimization.quadConeDomain_def`,
  `Optimization.mem_quadConeDomain_iff`, `Optimization.quadConeVal`, `Optimization.quadConeVal_def`:
  effective domain and optimal value function of `q_c(x) = ⟪c, x⟫_ℝ + (1 / 2) * ⟪x, G x⟫_ℝ` on `D`.
* `Optimization.quadConeDomain_eq_empty_of_exists_neg`: emptiness of `quadConeDomain D G` when
  `⟪x₀, G x₀⟫_ℝ < 0` for some `x₀ ∈ D`.
* `Optimization.quadConeDomain_eq_setOf_of_forall_nonneg`,
  `Optimization.exists_fg_pointedCone_quadConeDomain_of_forall_nonneg`,
  `Optimization.isConvexPolyhedron_quadConeDomain_of_forall_nonneg`: recession characterization and
  finite generation / polyhedrality of `quadConeDomain D G` when `0 ≤ ⟪x, G x⟫_ℝ` on `D`.
* `Optimization.exists_isMinOn_quad_cone_of_mem_quadConeDomain`,
  `Optimization.convex_quadConeDomain`, `Optimization.concaveOn_quadConeVal`,
  `Optimization.continuousOn_quadConeVal`: attainment, concavity, and relative continuity of
  `quadConeVal D G` on `quadConeDomain D G`.
* `Optimization.exists_isMinOn_isQuadFun_of_isCompact_add_fg`: attainment for quadratic functions
  bounded below on `K + (D : Set E)` with `K` compact and `D.FG`.
* `Optimization.fg_inf_ofSubmodule`, `Optimization.exists_isCompact_sub_inter_submodule_add_fg`:
  Motzkin subspace slice decomposition `(K + D) ∩ L = K₀ + (D ∩ L)` with `K₀ ⊆ L` compact.
* `Optimization.IsCompactAddFGPointedCone`, `Optimization.isCompactAddFGPointedCone_def`,
  `Optimization.isCompactAddFGPointedCone_iff`, `Optimization.isCompactAddFGPointedCone_univ`,
  `Optimization.IsCompactAddFGPointedCone.inter`, `Optimization.IsCompactAddFGPointedCone.biInter`,
  `Optimization.IsCompactAddFGPointedCone.prod`,
  `Optimization.IsCompactAddFGPointedCone.image_affineMap`,
  `Optimization.IsCompactAddFGPointedCone.preimage_affineMap`: stability of `K + D` sets.
* `Optimization.not_mem_quadConeDomain_lorentzIceCreamCone`: $3$-dimensional Lorentz ice-cream
  cone sharpness witness using `PaperLib.Geometry.Convex.lorentzIceCreamCone`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Optimization

/-! ### 1. Effective domain, optimal value, attainment, and concavity -/

section ParametricConeCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Effective domain of the parametric quadratic program
`min { ⟪c, x⟫_ℝ + (1 / 2) * ⟪x, G x⟫_ℝ | x ∈ D }` over a pointed cone `D`. -/
@[expose] def quadConeDomain (D : PointedCone ℝ E) (G : E →ₗ[ℝ] E) : Set E :=
  {c : E | BddBelow ((fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) '' (D : Set E))}

/-- Definitional unfolding of `Optimization.quadConeDomain`. -/
theorem quadConeDomain_def (D : PointedCone ℝ E) (G : E →ₗ[ℝ] E) :
    quadConeDomain D G =
      {c : E | BddBelow ((fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) '' (D : Set E))} := rfl

/-- Membership characterization for `Optimization.quadConeDomain`. -/
@[simp, grind =]
theorem mem_quadConeDomain_iff {D : PointedCone ℝ E} {G : E →ₗ[ℝ] E} {c : E} :
    c ∈ quadConeDomain D G ↔
      BddBelow ((fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) '' (D : Set E)) := Iff.rfl

/-- Optimal value function `c ↦ inf_{x ∈ D} (⟪c, x⟫_ℝ + (1 / 2) * ⟪x, G x⟫_ℝ)` of the parametric
quadratic program over a pointed cone `D`. -/
@[expose] noncomputable def quadConeVal (D : PointedCone ℝ E) (G : E →ₗ[ℝ] E) (c : E) : ℝ :=
  sInf ((fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) '' (D : Set E))

/-- Definitional unfolding of `Optimization.quadConeVal`. -/
theorem quadConeVal_def (D : PointedCone ℝ E) (G : E →ₗ[ℝ] E) (c : E) :
    quadConeVal D G c = sInf ((fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) '' (D : Set E)) := rfl

private lemma inner_self_add_smul (G : E →ₗ[ℝ] E) (hG : G.IsSymmetric) (x y : E) (t : ℝ) :
    ⟪x + t • y, G (x + t • y)⟫_ℝ = ⟪x, G x⟫_ℝ + 2 * t * ⟪y, G x⟫_ℝ + t ^ 2 * ⟪y, G y⟫_ℝ := by
  have hsym : ⟪x, G y⟫_ℝ = ⟪y, G x⟫_ℝ := (hG x y).symm.trans (real_inner_comm y (G x))
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial, hsym]; ring

private lemma quadConeObj_smul (G : E →ₗ[ℝ] E) (c x : E) (t : ℝ) :
    ⟪c, t • x⟫_ℝ + (1 / 2 : ℝ) * ⟪t • x, G (t • x)⟫_ℝ =
      t * ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ * t ^ 2 := by
  rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring

private lemma quadConeObj_add (G : E →ₗ[ℝ] E) (hG : G.IsSymmetric) (c x y : E) :
    ⟪c, x + y⟫_ℝ + (1 / 2 : ℝ) * ⟪x + y, G (x + y)⟫_ℝ =
      (⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) +
        (⟪c, y⟫_ℝ + ⟪y, G x⟫_ℝ + (1 / 2 : ℝ) * ⟪y, G y⟫_ℝ) := by
  have hsym : ⟪x, G y⟫_ℝ = ⟪y, G x⟫_ℝ := (hG x y).symm.trans (real_inner_comm y (G x))
  rw [inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]; ring

private lemma quadConeObj_comb (G : E →ₗ[ℝ] E) (c₁ c₂ x : E) {a b : ℝ} (hab : a + b = 1) :
    ⟪a • c₁ + b • c₂, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ =
      a * (⟪c₁, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) +
        b * (⟪c₂, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) := by
  rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
  have h1 : (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ = (a + b) * ((1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) := by rw [hab, one_mul]
  linarith

/-- **Kummer's theorem (part (a)):** if `⟪x₀, G x₀⟫_ℝ < 0` for some `x₀ ∈ D`, then the parametric
quadratic objective is unbounded below on `D` for every linear parameter `c`, so
`quadConeDomain D G = ∅`. -/
theorem quadConeDomain_eq_empty_of_exists_neg {D : PointedCone ℝ E} {G : E →ₗ[ℝ] E}
    (hneg : ∃ x₀ ∈ D, ⟪x₀, G x₀⟫_ℝ < 0) :
    quadConeDomain D G = ∅ := by
  ext c; simp only [mem_quadConeDomain_iff, mem_empty_iff_false, iff_false]
  rintro ⟨γ, hγ⟩; obtain ⟨x₀, hx₀, hx₀_neg⟩ := hneg
  let a : ℝ := (1 / 2 : ℝ) * ⟪x₀, G x₀⟫_ℝ
  have ha : a < 0 := by dsimp [a]; linarith
  let b : ℝ := ⟪c, x₀⟫_ℝ
  let t : ℝ := max 1 ((|b| + |γ| + 1) / (-a))
  have ht1 : 1 ≤ t := le_max_left _ _
  have hbound : γ ≤ ⟪c, t • x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪t • x₀, G (t • x₀)⟫_ℝ :=
    hγ ⟨t • x₀, D.smul_mem (zero_le_one.trans ht1) hx₀, rfl⟩
  rw [quadConeObj_smul] at hbound
  have hmul : |b| + |γ| + 1 ≤ t * (-a) := (div_le_iff₀ (neg_pos.mpr ha)).mp (le_max_right _ _)
  have hprod : t * (a * t + b) ≤ 1 * (a * t + b) :=
    mul_le_mul_of_nonpos_right ht1 (by linarith [le_abs_self b, abs_nonneg γ])
  have heq : t * ⟪c, x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪x₀, G x₀⟫_ℝ * t ^ 2 = t * (a * t + b) := by
    dsimp [a, b]; ring
  linarith [le_abs_self b, neg_abs_le γ]

private lemma fg_isConvexPolyhedron {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : PointedCone ℝ V} (hC : C.FG) :
    TauCeti.IsConvexPolyhedron (C : Set V) := by
  obtain ⟨s, hs⟩ := PointedCone.fg_iff_dualFG.mp hC
  let g : s → (V →ᴬ[ℝ] ℝ) := fun f ↦ (-f.1).toContinuousLinearMap.toContinuousAffineMap
  have hC_eq : (C : Set V) = {x : V | ∀ f : s, g f x ≤ 0} := by
    ext x; rw [SetLike.mem_coe, ← hs, PointedCone.mem_dual]; simp [g]
  rw [hC_eq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isConvexPolyhedron_fg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : PointedCone ℝ V} (hC : TauCeti.IsConvexPolyhedron (C : Set V)) :
    C.FG := by
  classical
  obtain ⟨n, g, hC_eq⟩ := TauCeti.isConvexPolyhedron_iff.mp hC
  have h0 : ∀ i : Fin n, g i 0 ≤ 0 := fun i ↦ by
    have h : (0 : V) ∈ (C : Set V) := C.zero_mem; rw [hC_eq] at h; exact h i
  have haff : ∀ (i : Fin n) (x : V), g i x = (g i).contLinear x + g i 0 := fun i x ↦ by
    have h := (g i).contLinear_apply_vsub x 0; simp only [vsub_eq_sub, sub_zero] at h; linarith
  have hlin_le : ∀ x ∈ C, ∀ i : Fin n, (g i).contLinear x ≤ 0 := fun x hx i ↦ by
    by_contra hgt; push Not at hgt
    let t : ℝ := (-g i 0 + 1) / (g i).contLinear x
    have htx : t • x ∈ (C : Set V) := C.smul_mem (div_nonneg (by linarith [h0 i]) hgt.le) hx
    rw [hC_eq] at htx; have hle := htx i; rw [haff, map_smul, smul_eq_mul] at hle
    linarith [div_mul_cancel₀ (-g i 0 + 1) hgt.ne']
  let s : Finset (Module.Dual ℝ V) := Finset.univ.image fun i ↦ -(g i).contLinear.toLinearMap
  refine PointedCone.fg_iff_dualFG.mpr ⟨s, ?_⟩
  ext x; rw [PointedCone.mem_dual]
  simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.id_coe, id_eq, LinearMap.neg_apply,
    ContinuousLinearMap.coe_coe, Left.nonneg_neg_iff]
  refine ⟨fun hx ↦ ?_, fun hx i ↦ hlin_le x hx i⟩
  rw [← SetLike.mem_coe, hC_eq]; intro i; rw [haff]; linarith [hx i, h0 i]

private lemma submodule_isConvexPolyhedron {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℝ V) :
    TauCeti.IsConvexPolyhedron (L : Set V) := by
  classical
  let b := Module.Free.chooseBasis ℝ (V ⧸ L)
  let φ : _ → (V →ᴬ[ℝ] ℝ) := fun i ↦
    ((b.coord i).comp L.mkQ).toContinuousLinearMap.toContinuousAffineMap
  have hL_eq : (L : Set V) = {x : V | ∀ i, φ i x ≤ 0} ∩ {x : V | ∀ i, (-φ i) x ≤ 0} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq, φ,
      ContinuousAffineMap.neg_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, neg_nonpos, L.mkQ_apply]
    rw [← Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hq ↦ ⟨fun _ ↦ by simp [hq], fun _ ↦ by simp [hq]⟩, fun ⟨hle, hge⟩ ↦ ?_⟩
    apply b.ext_elem; intro i
    simp only [map_zero, Finsupp.zero_apply]; exact le_antisymm (hle i) (hge i)
  rw [hL_eq]; exact (TauCeti.isConvexPolyhedron_setOf_forall φ).inter
    (TauCeti.isConvexPolyhedron_setOf_forall fun i ↦ -φ i)

private lemma fg_isClosed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : PointedCone ℝ V} (hC : C.FG) : IsClosed (C : Set V) :=
  (fg_isConvexPolyhedron hC).isClosed

private lemma fg_exists_fin_dual {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {C : PointedCone ℝ V} (hC : C.FG) :
    ∃ (k : ℕ) (f : Fin k → Module.Dual ℝ V), ∀ x : V, x ∈ C ↔ ∀ i : Fin k, 0 ≤ f i x := by
  classical
  obtain ⟨S, hS⟩ := PointedCone.fg_iff_dualFG.mp hC
  let e := S.equivFin
  refine ⟨S.card, fun i ↦ (e.symm i).1, fun x ↦ ?_⟩
  rw [← hS, PointedCone.mem_dual]; simp only [LinearMap.id_coe, id_eq]
  exact ⟨fun hx i ↦ hx (e.symm i).2, fun hx g hg ↦ by simpa [e] using hx (e ⟨g, hg⟩)⟩

/-- **Kummer's theorem (part (c)):** when `D` is finitely generated in a finite-dimensional real
inner product space, for every `c ∈ quadConeDomain D G` the quadratic objective attains its global
minimum over `D`. -/
theorem exists_isMinOn_quad_cone_of_mem_quadConeDomain [FiniteDimensional ℝ E]
    {D : PointedCone ℝ E} (hD : D.FG) (G : E →ₗ[ℝ] E) {c : E}
    (hc : c ∈ quadConeDomain D G) :
    ∃ xStar ∈ D,
      IsMinOn (fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) (D : Set E) xStar := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • ((innerₗ E).compl₂ G)
  let ℓ : E →ₗ[ℝ] ℝ := innerₗ E c
  have hq : (fun x ↦ B x x + ℓ x + (0 : ℝ)) =
      (fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) := by
    ext x; simp only [B, ℓ, LinearMap.smul_apply, LinearMap.compl₂_apply, innerₗ_apply_apply,
      smul_eq_mul, add_zero]; ring
  have hbdd : BddBelow ((fun x ↦ B x x + ℓ x + (0 : ℝ)) '' (D : Set E)) := by rwa [hq]
  obtain ⟨xStar, hxStar, hmin⟩ :=
    exists_isMinOn_quad_of_isConvexPolyhedron (fg_isConvexPolyhedron hD) ⟨0, D.zero_mem⟩ B ℓ 0 hbdd
  rw [hq] at hmin; exact ⟨xStar, hxStar, hmin⟩

/-- Convexity of the effective domain `quadConeDomain D G`. -/
theorem convex_quadConeDomain (D : PointedCone ℝ E) (G : E →ₗ[ℝ] E) :
    Convex ℝ (quadConeDomain D G) := by
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [mem_quadConeDomain_iff] at hc₁ hc₂ ⊢
  rcases hc₁ with ⟨γ₁, hγ₁⟩; rcases hc₂ with ⟨γ₂, hγ₂⟩
  refine ⟨a * γ₁ + b * γ₂, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [quadConeObj_comb G c₁ c₂ x hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (hγ₁ ⟨x, hx, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (hγ₂ ⟨x, hx, rfl⟩) hb)

/-- **Kummer's theorem (part (d), concavity):** the optimal value function `quadConeVal D G` is
concave on its effective domain `quadConeDomain D G`. -/
theorem concaveOn_quadConeVal (D : PointedCone ℝ E) (G : E →ₗ[ℝ] E) :
    ConcaveOn ℝ (quadConeDomain D G) (quadConeVal D G) := by
  refine ⟨convex_quadConeDomain D G, ?_⟩
  intro c₁ hc₁ c₂ hc₂ a b ha hb hab
  rw [quadConeVal_def, smul_eq_mul, smul_eq_mul]
  refine le_csInf ⟨_, ⟨0, D.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [quadConeObj_comb G c₁ c₂ x hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (csInf_le hc₁ ⟨x, hx, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (csInf_le hc₂ ⟨x, hx, rfl⟩) hb)

end ParametricConeCore

/-! ### 2. Effective domain characterization and polyhedrality (Part (b)) -/

section DomainCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma inner_G_nonneg_of_inner_G_eq_zero {D : PointedCone ℝ E} {G : E →ₗ[ℝ] E}
    (hG : G.IsSymmetric) (hG_nonneg : ∀ x ∈ D, 0 ≤ ⟪x, G x⟫_ℝ)
    {d y : E} (hd : d ∈ D) (hd0 : ⟪d, G d⟫_ℝ = 0) (hy : y ∈ D) :
    0 ≤ ⟪d, G y⟫_ℝ := by
  by_contra hneg; push Not at hneg
  let t : ℝ := (|⟪y, G y⟫_ℝ| + 1) / (-2 * ⟪d, G y⟫_ℝ)
  have hq := hG_nonneg (y + t • d)
    (D.add_mem hy (D.smul_mem (div_nonneg (by positivity) (by linarith)) hd))
  rw [inner_self_add_smul G hG, hd0] at hq
  linarith [div_mul_cancel₀ (|⟪y, G y⟫_ℝ| + 1) (by linarith : -2 * ⟪d, G y⟫_ℝ ≠ 0),
    le_abs_self ⟪y, G y⟫_ℝ]

private lemma quadConeObj_bddBelow_of_forall_nonneg :
    ∀ (d : ℕ) {D : PointedCone ℝ E},
      Module.finrank ℝ (Submodule.span ℝ (D : Set E)) = d →
      D.FG → ∀ {G : E →ₗ[ℝ] E}, G.IsSymmetric →
      (∀ x ∈ D, 0 ≤ ⟪x, G x⟫_ℝ) →
      ∀ {c : E}, (∀ x ∈ D, ⟪x, G x⟫_ℝ = 0 → 0 ≤ ⟪c, x⟫_ℝ) →
      BddBelow ((fun x ↦ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ) '' (D : Set E)) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro D hd hD G hG hG_nonneg c hc
    by_cases hd0 : d = 0
    · subst hd0
      have hspan_bot : Submodule.span ℝ (D : Set E) = ⊥ := Submodule.finrank_eq_zero.mp hd
      refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
      have hx0 : x = 0 := by
        simpa [hspan_bot] using (Submodule.subset_span hx : x ∈ Submodule.span ℝ (D : Set E))
      simp [hx0]
    · let V : Submodule ℝ E := Submodule.span ℝ (D : Set E)
      let D_V : PointedCone ℝ V := D.comap V.subtype
      let K_V : Set V := (D_V : Set V) ∩ Metric.sphere (0 : V) 1
      have hKV_compact : IsCompact K_V :=
        (isCompact_sphere (0 : V) 1).inter_left ((fg_isClosed hD).preimage continuous_subtype_val)
      have hunit : ∀ {x : E}, x ∈ D → x ≠ 0 → ∃ t : ℝ, ∃ u ∈ K_V, 0 < t ∧ x = t • (u : E) := by
        intro x hx hx0
        let xV : V := ⟨x, Submodule.subset_span hx⟩
        have ht : 0 < ‖xV‖ := norm_pos_iff.mpr fun h ↦ hx0 (congrArg Subtype.val h)
        refine ⟨‖xV‖, ‖xV‖⁻¹ • xV, ⟨D_V.smul_mem (inv_nonneg.mpr ht.le) hx, ?_⟩, ht, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
            inv_mul_cancel₀ ht.ne']
        · change x = ‖xV‖ • (‖xV‖⁻¹ • x); rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rcases K_V.eq_empty_or_nonempty with hKV_empty | hKV_ne
      · refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
        by_cases hx0 : x = 0
        · simp [hx0]
        · obtain ⟨_, u, hu, _, _⟩ := hunit hx hx0; rw [hKV_empty] at hu; exact False.elim hu
      · let a : V → ℝ := fun u ↦ (1 / 2 : ℝ) * ⟪(u : E), G (u : E)⟫_ℝ
        let b : V → ℝ := fun u ↦ ⟪c, (u : E)⟫_ℝ
        obtain ⟨u_min, hu_min_mem, hu_min⟩ := hKV_compact.exists_isMinOn hKV_ne
          (by dsimp [a]; fun_prop : Continuous a).continuousOn
        obtain ⟨u_b, -, hu_b⟩ := hKV_compact.exists_isMinOn hKV_ne
          (by dsimp [b]; fun_prop : Continuous b).continuousOn
        have hm_nonneg : 0 ≤ a u_min := mul_nonneg (by norm_num) (hG_nonneg u_min.1 hu_min_mem.1)
        by_cases hm_pos : 0 < a u_min
        · refine ⟨-(b u_b) ^ 2 / (4 * a u_min) - 1, ?_⟩; rintro _ ⟨x, hx, rfl⟩
          have hdiv : 0 ≤ (b u_b) ^ 2 / (4 * a u_min) := div_nonneg (sq_nonneg _) (by linarith)
          have hneg_div : -(b u_b) ^ 2 / (4 * a u_min) = -((b u_b) ^ 2 / (4 * a u_min)) :=
            neg_div _ _
          by_cases hx0 : x = 0
          · simp only [hx0, inner_zero_right, map_zero, mul_zero, add_zero]; linarith
          · obtain ⟨t, uV, huV_mem, ht_pos, hx_eq⟩ := hunit hx hx0
            have hobj : ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ = a uV * t ^ 2 + b uV * t := by
              rw [hx_eq, quadConeObj_smul]; dsimp [a, b]; ring
            have hquad : a u_min * t ^ 2 + b u_b * t ≤ a uV * t ^ 2 + b uV * t :=
              add_le_add (mul_le_mul_of_nonneg_right (hu_min huV_mem) (sq_nonneg t))
                (mul_le_mul_of_nonneg_right (hu_b huV_mem) ht_pos.le)
            have hsq : 0 ≤ a u_min * (t + b u_b / (2 * a u_min)) ^ 2 :=
              mul_nonneg hm_pos.le (sq_nonneg _)
            have hid : a u_min * (t + b u_b / (2 * a u_min)) ^ 2 =
                a u_min * t ^ 2 + b u_b * t + (b u_b) ^ 2 / (4 * a u_min) := by
              have hne : a u_min ≠ 0 := hm_pos.ne'; field_simp; ring
            linarith
        · have hm_zero : a u_min = 0 := le_antisymm (not_lt.mp hm_pos) hm_nonneg
          let d₀ : E := u_min.1
          have hd₀_mem : d₀ ∈ D := hu_min_mem.1
          have hd₀_ne : d₀ ≠ 0 := fun h ↦ by
            have h1 : ‖u_min‖ = 1 := mem_sphere_zero_iff_norm.mp hu_min_mem.2
            have hu0 : u_min = 0 := Subtype.ext h
            rw [hu0, norm_zero] at h1; exact zero_ne_one h1
          have hd₀_quad : ⟪d₀, G d₀⟫_ℝ = 0 := by
            linarith [(show (1 / 2 : ℝ) * ⟪d₀, G d₀⟫_ℝ = 0 from hm_zero)]
          have hcd₀_nonneg : 0 ≤ ⟪c, d₀⟫_ℝ := hc d₀ hd₀_mem hd₀_quad
          have hd₀_G_nonneg : ∀ y ∈ D, 0 ≤ ⟪d₀, G y⟫_ℝ := fun y hy ↦
            inner_G_nonneg_of_inner_G_eq_zero hG hG_nonneg hd₀_mem hd₀_quad hy
          obtain ⟨k, f, hD_iff⟩ := fg_exists_fin_dual hD
          by_cases hall_zero : ∀ i : Fin k, f i d₀ = 0
          · have hneg_d₀_mem : -d₀ ∈ D := (hD_iff _).mpr fun i ↦ by simp [hall_zero i]
            have hneg_d₀_quad : ⟪-d₀, G (-d₀)⟫_ℝ = 0 := by simp [hd₀_quad]
            have hcd₀_zero : ⟪c, d₀⟫_ℝ = 0 := by
              have h1 := hc (-d₀) hneg_d₀_mem hneg_d₀_quad; rw [inner_neg_right] at h1; linarith
            have hd₀_G_zero : ∀ y ∈ D, ⟪d₀, G y⟫_ℝ = 0 := fun y hy ↦ by
              have h1 := hd₀_G_nonneg y hy
              have h2 := inner_G_nonneg_of_inner_G_eq_zero hG hG_nonneg hneg_d₀_mem hneg_d₀_quad hy
              rw [inner_neg_left] at h2; linarith
            let H : Submodule ℝ E := (Submodule.span ℝ {d₀})ᗮ
            let P_H : E →ₗ[ℝ] E := H.starProjection.toLinearMap
            let D_H : PointedCone ℝ E := D.map P_H
            have hex_orth : ∀ x : E, ∃ t : ℝ, x = P_H x + t • d₀ := fun x ↦ by
              have horth := H.sub_starProjection_mem_orthogonal x
              rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at horth
              obtain ⟨t, ht⟩ := horth
              exact ⟨t, by change x = H.starProjection x + t • d₀; rw [ht, add_sub_cancel]⟩
            have hDH_le_D : D_H ≤ D := by
              rintro _ ⟨x, hx, rfl⟩; obtain ⟨t, ht⟩ := hex_orth x
              have hpx : P_H x = x + (-t) • d₀ := by
                calc P_H x = (P_H x + t • d₀) + (-t) • d₀ := by module
                  _ = x + (-t) • d₀ := by rw [← ht]
              change P_H x ∈ D; rw [hpx]
              rcases le_total 0 (-t) with hnt | hnt
              · exact D.add_mem hx (D.smul_mem hnt hd₀_mem)
              · rw [show x + (-t) • d₀ = x + t • (-d₀) by rw [neg_smul, smul_neg]]
                exact D.add_mem hx (D.smul_mem (by linarith) hneg_d₀_mem)
            have hDH_span_lt : Submodule.span ℝ (D_H : Set E) < V := by
              refine lt_of_le_of_ne (Submodule.span_mono hDH_le_D) fun heq ↦ ?_
              have hd₀_span : d₀ ∈ Submodule.span ℝ (D_H : Set E) := by
                rw [heq]; exact Submodule.subset_span hd₀_mem
              have hDH_le_H : Submodule.span ℝ (D_H : Set E) ≤ H :=
                Submodule.span_le.mpr (by rintro _ ⟨x, -, rfl⟩; exact H.starProjection_apply_mem x)
              exact hd₀_ne (inner_self_eq_zero.mp
                (hDH_le_H hd₀_span d₀ (Submodule.mem_span_singleton_self d₀)))
            obtain ⟨γ, hγ⟩ := ih _
              (by rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt hDH_span_lt)
              rfl (Submodule.FG.map (P_H.restrictScalars _) hD) hG
              (fun x hx ↦ hG_nonneg x (hDH_le_D hx)) (fun x hx h0 ↦ hc x (hDH_le_D hx) h0)
            refine ⟨γ, ?_⟩; rintro _ ⟨x, hx, rfl⟩; obtain ⟨t, hx_eq⟩ := hex_orth x
            have hpx_mem : P_H x ∈ (D_H : Set E) := ⟨x, hx, rfl⟩
            have hadd := quadConeObj_add G hG c (P_H x) (t • d₀)
            have hval_eq : ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ =
                ⟪c, P_H x⟫_ℝ + (1 / 2 : ℝ) * ⟪P_H x, G (P_H x)⟫_ℝ := by
              conv_lhs => rw [hx_eq, hadd, inner_smul_right, inner_smul_left, map_smul,
                inner_smul_left, inner_smul_right]
              simp only [conj_trivial, hcd₀_zero, hd₀_quad, hd₀_G_zero (P_H x) (hDH_le_D hpx_mem)]
              ring
            dsimp only; rw [hval_eq]; exact hγ ⟨P_H x, hpx_mem, rfl⟩
          · push Not at hall_zero
            let I_pos : Finset (Fin k) := Finset.univ.filter (fun i ↦ 0 < f i d₀)
            have hI_pos : I_pos.Nonempty := by
              obtain ⟨i, hi_ne⟩ := hall_zero
              exact ⟨i, Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, lt_of_le_of_ne ((hD_iff d₀).mp hd₀_mem i) (Ne.symm hi_ne)⟩⟩
            let facet : Fin k → PointedCone ℝ E :=
              fun i ↦ D ⊓ PointedCone.ofSubmodule (LinearMap.ker (f i))
            have hfacet_fg : ∀ i : Fin k, (facet i).FG := fun i ↦
              isConvexPolyhedron_fg ((fg_isConvexPolyhedron hD).inter
                (submodule_isConvexPolyhedron (LinearMap.ker (f i))))
            have hfacet_dim : ∀ i ∈ I_pos,
                Module.finrank ℝ (Submodule.span ℝ ((facet i : PointedCone ℝ E) : Set E)) < d := by
              intro i hi; have hi_pos : 0 < f i d₀ := (Finset.mem_filter.mp hi).2
              have hlt : Submodule.span ℝ ((facet i : PointedCone ℝ E) : Set E) < V := by
                refine lt_of_le_of_ne (Submodule.span_mono (fun x hx ↦ hx.1)) fun heq ↦ ?_
                have hd₀_span : d₀ ∈ Submodule.span ℝ ((facet i : PointedCone ℝ E) : Set E) := by
                  rw [heq]; exact Submodule.subset_span hd₀_mem
                have hd₀_ker : f i d₀ = 0 := LinearMap.mem_ker.mp
                  ((Submodule.span_le (p := LinearMap.ker (f i))).mpr
                    (fun _ (hz : _ ∈ (D ⊓ PointedCone.ofSubmodule (LinearMap.ker (f i)) :
                      PointedCone ℝ E)) ↦ hz.2) hd₀_span)
                linarith
              rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt hlt
            choose γ hγ using fun i (hi : i ∈ I_pos) ↦
              ih _ (hfacet_dim i hi) rfl (hfacet_fg i) hG
                (fun x hx ↦ hG_nonneg x hx.1) (fun x hx h0 ↦ hc x hx.1 h0)
            let γ₀ : ℝ := I_pos.inf' hI_pos (fun i ↦ if hi : i ∈ I_pos then γ i hi else 0)
            refine ⟨γ₀, ?_⟩; rintro _ ⟨x, hx, rfl⟩
            let tStar : ℝ := I_pos.inf' hI_pos (fun i ↦ f i x / f i d₀)
            have htStar_nonneg : 0 ≤ tStar :=
              (Finset.le_inf'_iff hI_pos (fun i ↦ f i x / f i d₀)).mpr fun i hi ↦
                div_nonneg ((hD_iff x).mp hx i) ((Finset.mem_filter.mp hi).2).le
            obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hI_pos (fun i ↦ f i x / f i d₀)
            let y : E := x - tStar • d₀
            have hy_mem : y ∈ D := by
              rw [hD_iff]; intro i; simp only [y, map_sub, map_smul, smul_eq_mul]
              by_cases hi : i ∈ I_pos
              · have hfd : 0 < f i d₀ := (Finset.mem_filter.mp hi).2
                have hmul : tStar * f i d₀ ≤ f i x := (le_div_iff₀ hfd).mp (Finset.inf'_le _ hi)
                linarith
              · have hfd_zero : f i d₀ = 0 := by
                  by_contra hne
                  exact hi (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ i, lt_of_le_of_ne ((hD_iff d₀).mp hd₀_mem i) (Ne.symm hne)⟩)
                rw [hfd_zero, mul_zero, sub_zero]; exact (hD_iff x).mp hx i
            have hy_facet : y ∈ (facet i₀ : PointedCone ℝ E) := by
              refine ⟨hy_mem, LinearMap.mem_ker.mpr ?_⟩
              have hfd : 0 < f i₀ d₀ := (Finset.mem_filter.mp hi₀).2
              dsimp only [y, tStar]
              rw [map_sub, map_smul, smul_eq_mul, hi₀_eq, div_mul_cancel₀ _ hfd.ne', sub_self]
            have hadd := quadConeObj_add G hG c y (tStar • d₀)
            rw [show y + tStar • d₀ = x by simp [y], inner_smul_right, inner_smul_left, map_smul,
              inner_smul_left, inner_smul_right] at hadd
            simp only [conj_trivial, hd₀_quad] at hadd
            have h1 := mul_nonneg htStar_nonneg hcd₀_nonneg
            have h2 := mul_nonneg htStar_nonneg (hd₀_G_nonneg y hy_mem)
            have hγ_le := hγ i₀ hi₀ ⟨y, hy_facet, rfl⟩
            have hγ₀_le : γ₀ ≤ γ i₀ hi₀ := le_trans (Finset.inf'_le _ hi₀) (by simp [hi₀])
            dsimp only; linarith

/-- **Kummer's theorem (part (b), domain formula):** when `0 ≤ ⟪x, G x⟫_ℝ` for all `x ∈ D`,
`quadConeDomain D G` consists precisely of those `c : E` that are nonnegative on the quadratic
recession cone `{x ∈ D | ⟪x, G x⟫_ℝ = 0}`. -/
theorem quadConeDomain_eq_setOf_of_forall_nonneg {D : PointedCone ℝ E} (hD : D.FG)
    {G : E →ₗ[ℝ] E} (hG : G.IsSymmetric) (hG_nonneg : ∀ x ∈ D, 0 ≤ ⟪x, G x⟫_ℝ) :
    quadConeDomain D G = {c : E | ∀ x ∈ D, ⟪x, G x⟫_ℝ = 0 → 0 ≤ ⟪c, x⟫_ℝ} := by
  ext c; simp only [mem_quadConeDomain_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨γ, hγ⟩ x hx hGx ↦ ?_,
    fun hc ↦ quadConeObj_bddBelow_of_forall_nonneg _ rfl hD hG hG_nonneg hc⟩
  by_contra hneg; push Not at hneg
  let t : ℝ := max 0 ((γ - 1) / ⟪c, x⟫_ℝ)
  have hbound : γ ≤ ⟪c, t • x⟫_ℝ + (1 / 2 : ℝ) * ⟪t • x, G (t • x)⟫_ℝ :=
    hγ ⟨t • x, D.smul_mem (le_max_left _ _) hx, rfl⟩
  rw [quadConeObj_smul, hGx] at hbound
  have hmul : t * ⟪c, x⟫_ℝ ≤ γ - 1 :=
    (div_le_iff_of_neg hneg).mp (le_max_right 0 ((γ - 1) / ⟪c, x⟫_ℝ))
  linarith

/-- **Kummer's theorem (part (b), finite generation):** when `0 ≤ ⟪x, G x⟫_ℝ` for all `x ∈ D`,
`quadConeDomain D G` is the carrier of a finitely generated pointed convex cone in `E`. -/
theorem exists_fg_pointedCone_quadConeDomain_of_forall_nonneg {D : PointedCone ℝ E} (hD : D.FG)
    {G : E →ₗ[ℝ] E} (hG : G.IsSymmetric) (hG_nonneg : ∀ x ∈ D, 0 ≤ ⟪x, G x⟫_ℝ) :
    ∃ C : PointedCone ℝ E, C.FG ∧ (C : Set E) = quadConeDomain D G := by
  classical
  obtain ⟨k, f, hD_iff⟩ := fg_exists_fin_dual hD
  let F : Finset (Fin k) → PointedCone ℝ E := fun I ↦
    D ⊓ PointedCone.ofSubmodule (⨅ i ∈ I, LinearMap.ker (f i))
  have hF_mem : ∀ (I : Finset (Fin k)) (x : E), x ∈ F I ↔ x ∈ D ∧ ∀ i ∈ I, f i x = 0 :=
    fun I x ↦ by simp [F, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  have hF_fg : ∀ I : Finset (Fin k), (F I).FG := fun I ↦
    isConvexPolyhedron_fg ((fg_isConvexPolyhedron hD).inter
      (submodule_isConvexPolyhedron (⨅ i ∈ I, LinearMap.ker (f i))))
  let W : Finset (Fin k) → Submodule ℝ E :=
    fun I ↦ Submodule.span ℝ ((F I : PointedCone ℝ E) : Set E)
  let K_sub : Finset (Fin k) → Submodule ℝ E := fun I ↦
    { carrier := {w ∈ W I | ∀ u ∈ W I, ⟪u, G w⟫_ℝ = 0}
      zero_mem' := ⟨(W I).zero_mem, fun _ _ ↦ by simp⟩
      add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ ⟨(W I).add_mem hw₁.1 hw₂.1, fun u hu ↦ by
        rw [map_add, inner_add_right, hw₁.2 u hu, hw₂.2 u hu, add_zero]⟩
      smul_mem' := fun r {w} hw ↦ ⟨(W I).smul_mem r hw.1, fun u hu ↦ by
        rw [map_smul, inner_smul_right, hw.2 u hu, mul_zero]⟩ }
  let C_I : Finset (Fin k) → PointedCone ℝ E := fun I ↦
    F I ⊓ PointedCone.ofSubmodule (K_sub I)
  have hCI_fg : ∀ I : Finset (Fin k), (C_I I).FG := fun I ↦
    isConvexPolyhedron_fg
      ((fg_isConvexPolyhedron (hF_fg I)).inter (submodule_isConvexPolyhedron (K_sub I)))
  let valid : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun I ↦ ∃ x₀ ∈ F I, (∀ i ∉ I, 0 < f i x₀) ∧ ⟪x₀, G x₀⟫_ℝ = 0)
  have hvalid_spec : ∀ I ∈ valid, ∀ y ∈ C_I I, y ∈ D ∧ ⟪y, G y⟫_ℝ = 0 := fun I _ y hy ↦
    ⟨((hF_mem I y).mp hy.1).1, hy.2.2 y (Submodule.subset_span hy.1)⟩
  have hcover : ∀ x ∈ D, ⟪x, G x⟫_ℝ = 0 → ∃ I ∈ valid, x ∈ C_I I := by
    intro x hx hGx
    let I : Finset (Fin k) := Finset.univ.filter (fun i ↦ f i x = 0)
    have hxFI : x ∈ F I := (hF_mem I x).mpr ⟨hx, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
    have hx_strict : ∀ i ∉ I, 0 < f i x := fun i hi ↦ lt_of_le_of_ne ((hD_iff x).mp hx i)
      (Ne.symm fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩))
    have hI_valid : I ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ I, ⟨x, hxFI, hx_strict, hGx⟩⟩
    have hW_psd : ∀ w ∈ W I, 0 ≤ ⟪w, G w⟫_ℝ := fun w hw ↦ by
      let J : Finset (Fin k) := Finset.univ.filter (fun i ↦ i ∉ I)
      let δ : ℝ := if hJ : J.Nonempty then J.inf' hJ (fun i ↦ f i x / (|f i w| + 1)) else 1
      have hδ_pos : 0 < δ := by
        dsimp [δ]; split_ifs with hJ
        · exact (Finset.lt_inf'_iff hJ).mpr fun i hi ↦
            div_pos (hx_strict i (Finset.mem_filter.mp hi).2) (by positivity)
        · exact zero_lt_one
      have hw_zero_I : ∀ i ∈ I, f i w = 0 := fun i hi ↦ LinearMap.mem_ker.mp
        ((Submodule.span_le.mpr fun z hz ↦ LinearMap.mem_ker.mpr (((hF_mem I z).mp hz).2 i hi)) hw)
      have hδ_le : ∀ i ∉ I, δ * (|f i w| + 1) ≤ f i x := fun i hi_not ↦ by
        have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not⟩
        have hJ : J.Nonempty := ⟨i, hiJ⟩
        exact (le_div_iff₀ (by positivity)).mp
          (by simp only [δ, hJ, ↓reduceDIte]; exact Finset.inf'_le _ hiJ)
      have hpm : ∀ s : ℝ, |s| ≤ 1 → x + (s * δ) • w ∈ F I := fun s hs ↦ by
        rw [hF_mem]; refine ⟨(hD_iff _).mpr fun i ↦ ?_, fun i hi ↦ ?_⟩
        · simp only [map_add, map_smul, smul_eq_mul]
          by_cases hiI : i ∈ I
          · rw [hw_zero_I i hiI, mul_zero, add_zero]; exact (hD_iff x).mp hx i
          · have hmul := hδ_le i hiI
            have h1 : -(s * δ * f i w) ≤ |s * δ * f i w| := neg_le_abs _
            have h2 : |s * δ * f i w| = |s| * (δ * |f i w|) := by
              rw [abs_mul, abs_mul, abs_of_pos hδ_pos]; ring
            have h3 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ δ * |f i w|)
            linarith
        · simp [((hF_mem I x).mp hxFI).2 i hi, hw_zero_I i hi]
      have h1 := hG_nonneg _ ((hF_mem I _).mp (hpm 1 (by norm_num))).1
      have h2 := hG_nonneg _ ((hF_mem I _).mp (hpm (-1) (by norm_num))).1
      rw [inner_self_add_smul G hG, hGx] at h1 h2
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 2 * δ ^ 2 * ⟪w, G w⟫_ℝ) (by positivity)
    have hx_ker : x ∈ K_sub I := ⟨Submodule.subset_span hxFI, fun u hu ↦ by
      by_contra hne
      let t : ℝ := (|⟪u, G u⟫_ℝ| + 1) / (-2 * ⟪u, G x⟫_ℝ)
      have hpsd := hW_psd (u + t • x)
        ((W I).add_mem hu ((W I).smul_mem t (Submodule.subset_span hxFI)))
      have hsym : ⟪x, G u⟫_ℝ = ⟪u, G x⟫_ℝ := (hG x u).symm.trans (real_inner_comm u (G x))
      rw [inner_self_add_smul G hG, hGx, hsym] at hpsd
      linarith [div_mul_cancel₀ (|⟪u, G u⟫_ℝ| + 1) (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hne),
        le_abs_self ⟪u, G u⟫_ℝ]⟩
    exact ⟨I, hI_valid, ⟨hxFI, hx_ker⟩⟩
  let dualCI : Finset (Fin k) → PointedCone ℝ E :=
    fun I ↦ PointedCone.dual (innerₗ E) ((C_I I : PointedCone ℝ E) : Set E)
  let C : PointedCone ℝ E := ⨅ I ∈ valid, dualCI I
  have hC_fg : C.FG := by
    have hdual_fg : (⨅ I ∈ valid, dualCI I).DualFG (innerₗ E) := by
      induction valid using Finset.induction with
      | empty =>
        rw [show (⨅ I ∈ (∅ : Finset (Finset (Fin k))), dualCI I) = ⊤ by ext; simp]
        exact PointedCone.DualFG.top
      | @insert a V' _ha ih =>
        have hinf : (⨅ I ∈ insert a V', dualCI I) = dualCI a ⊓ (⨅ I ∈ V', dualCI I) := by
          ext x
          simp only [Submodule.mem_iInf, Finset.mem_insert, forall_eq_or_imp, Submodule.mem_inf]
        rw [hinf]; exact (PointedCone.DualFG.dual_of_fg (innerₗ E) (hCI_fg a)).inf ih
    exact PointedCone.DualFG.fg hdual_fg
  refine ⟨C, hC_fg, ?_⟩
  rw [quadConeDomain_eq_setOf_of_forall_nonneg hD hG hG_nonneg]
  ext c; simp only [SetLike.mem_coe, C, dualCI, Submodule.mem_iInf, PointedCone.mem_dual,
    innerₗ_apply_apply, Set.mem_ofPred_eq]
  refine ⟨fun hc x hx hGx ↦ ?_, fun hc I hI x hxCI ↦ ?_⟩
  · obtain ⟨I, hI, hxCI⟩ := hcover x hx hGx; have h := hc I hI hxCI; rwa [real_inner_comm]
  · obtain ⟨hxD, hGx⟩ := hvalid_spec I hI x hxCI; rw [real_inner_comm]; exact hc x hxD hGx

/-- **Kummer's theorem (part (b), polyhedrality):** when `0 ≤ ⟪x, G x⟫_ℝ` for all `x ∈ D`,
`quadConeDomain D G` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_quadConeDomain_of_forall_nonneg {D : PointedCone ℝ E} (hD : D.FG)
    {G : E →ₗ[ℝ] E} (hG : G.IsSymmetric) (hG_nonneg : ∀ x ∈ D, 0 ≤ ⟪x, G x⟫_ℝ) :
    TauCeti.IsConvexPolyhedron (quadConeDomain D G) := by
  obtain ⟨C, hC_fg, hC_eq⟩ := exists_fg_pointedCone_quadConeDomain_of_forall_nonneg hD hG hG_nonneg
  rw [← hC_eq]; exact fg_isConvexPolyhedron hC_fg

end DomainCharacterization

/-! ### 3. Relative continuity of `quadConeVal` (Part (d)) and attainment on `K + D` (Part (e)) -/

section RelativeContinuityAndAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_nonneg_coords_of_mem_hull {ι : Type*} [Fintype ι]
    (v : ι → E) {c : E} (hc : c ∈ PointedCone.hull ℝ (Set.range v)) :
    ∃ α : ι → ℝ, (∀ i : ι, 0 ≤ α i) ∧ ∑ i : ι, α i • v i = c := by
  classical
  rw [PointedCone.mem_hull_set] at hc; rcases hc with ⟨μ, hsupp, hnonneg, hsum⟩
  choose idx hidx using fun m : μ.support ↦ hsupp (Finset.mem_coe.mpr m.2)
  refine ⟨fun i ↦ ∑ m : μ.support, if idx m = i then μ m.1 else 0,
    fun i ↦ Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact hnonneg m.1; exact le_rfl], ?_⟩
  calc ∑ i : ι, (∑ m : μ.support, if idx m = i then μ m.1 else 0) • v i
      = ∑ i : ι, ∑ m : μ.support, (if idx m = i then μ m.1 else 0) • v i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul
    _ = ∑ m : μ.support, ∑ i : ι, (if idx m = i then μ m.1 else 0) • v i := Finset.sum_comm
    _ = ∑ m : μ.support, μ m.1 • m.1 := Finset.sum_congr rfl fun m _ ↦ by simp [hidx m]
    _ = ∑ m ∈ μ.support, μ m • m := Finset.sum_coe_sort μ.support (fun m ↦ μ m • m)
    _ = c := hsum

private lemma exists_linearIndependent_sub_hull_aux {k : ℕ} (g : Fin k → E) {c : E} :
    ∀ (n : ℕ) (α : Fin k → ℝ),
      (Finset.univ.filter (fun i : Fin k ↦ 0 < α i)).card = n →
      (∀ i : Fin k, 0 ≤ α i) → (∑ i : Fin k, α i • g i = c) →
      ∃ (I : Finset (Fin k)) (β : I → ℝ),
        LinearIndependent ℝ (fun i : I ↦ g i) ∧ (∀ i : I, 0 ≤ β i) ∧ ∑ i : I, β i • g i = c := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hcard hnonneg hsum
    let supp : Finset (Fin k) := Finset.univ.filter (fun i ↦ 0 < α i)
    have hsupp_sum : ∑ i : supp, α i.1 • g i.1 = c := by
      rw [← hsum, Finset.sum_coe_sort supp (fun i ↦ α i • g i)]
      refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_
      have hle : α i ≤ 0 := by
        by_contra hgt; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hgt⟩)
      simp [le_antisymm hle (hnonneg i)]
    by_cases hLI : LinearIndependent ℝ (fun i : supp ↦ g i.1)
    · exact ⟨supp, fun i ↦ α i.1, hLI, fun i ↦ (Finset.mem_filter.mp i.2).2.le, hsupp_sum⟩
    · rw [Fintype.not_linearIndependent_iff] at hLI
      rcases hLI with ⟨w, hw_sum, j₀, hj₀⟩
      have hex_pos : ∃ w' : supp → ℝ, (∑ i : supp, w' i • g i.1 = 0) ∧ ∃ j₁ : supp, 0 < w' j₁ := by
        rcases lt_trichotomy (w j₀) 0 with hlt | heq | hgt
        · exact ⟨fun i ↦ -w i, by simp only [neg_smul, Finset.sum_neg_distrib, hw_sum, neg_zero],
            j₀, neg_pos.mpr hlt⟩
        · exact absurd heq hj₀
        · exact ⟨w, hw_sum, j₀, hgt⟩
      rcases hex_pos with ⟨w', hw'_sum, j₁, hj₁⟩
      let J : Finset supp := Finset.univ.filter (fun i : supp ↦ 0 < w' i)
      have hJ : J.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
      let t : ℝ := J.inf' hJ (fun i ↦ α i.1 / w' i)
      have ht_pos : 0 < t := (Finset.lt_inf'_iff hJ).mpr fun i hi ↦
        div_pos ((Finset.mem_filter.mp i.2).2) ((Finset.mem_filter.mp hi).2)
      obtain ⟨iStar, hiStar, hiStar_eq⟩ := Finset.exists_mem_eq_inf' hJ (fun i ↦ α i.1 / w' i)
      let α' : Fin k → ℝ := fun i ↦ if hi : i ∈ supp then α i - t * w' ⟨i, hi⟩ else 0
      have hα'_nonneg : ∀ i : Fin k, 0 ≤ α' i := fun i ↦ by
        dsimp [α']; split_ifs with hi
        · by_cases hwi : 0 < w' ⟨i, hi⟩
          · have hiJ : (⟨i, hi⟩ : supp) ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
            linarith [(le_div_iff₀ hwi).mp (Finset.inf'_le (fun j : supp ↦ α j.1 / w' j) hiJ)]
          · push Not at hwi
            have hmul : t * w' ⟨i, hi⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hwi
            linarith [hnonneg i]
        · exact le_rfl
      have hα'_sum : ∑ i : Fin k, α' i • g i = c := by
        have h1 : ∑ i : supp, α' i.1 • g i.1 = ∑ i : Fin k, α' i • g i := by
          rw [Finset.sum_coe_sort supp (fun i ↦ α' i • g i)]
          refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ by simp [α', hi]
        rw [← h1, show ∑ i : supp, α' i.1 • g i.1 =
          ∑ i : supp, (α i.1 • g i.1 - t • (w' i • g i.1)) from
          Finset.sum_congr rfl fun i _ ↦ by simp only [α', i.2, ↓reduceDIte, sub_smul, smul_smul],
          Finset.sum_sub_distrib, ← Finset.smul_sum, hw'_sum, smul_zero, sub_zero, hsupp_sum]
      let supp' : Finset (Fin k) := Finset.univ.filter (fun i ↦ 0 < α' i)
      have hsupp'_sub : supp' ⊆ supp.erase iStar.1 := by
        intro i hi; have hα'i : 0 < α' i := (Finset.mem_filter.mp hi).2
        have hisupp : i ∈ supp := by by_contra hnot; simp [α', hnot] at hα'i
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hisupp⟩
        have hwi : 0 < w' iStar := (Finset.mem_filter.mp hiStar).2
        have hzero : α' iStar.1 = 0 := by
          simp only [α', iStar.2, ↓reduceDIte]; dsimp only [t]
          rw [hiStar_eq, div_mul_cancel₀ _ hwi.ne', sub_self]
        rw [heq, hzero] at hα'i; exact lt_irrefl 0 hα'i
      have hcard_lt : supp'.card < n := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_le_card hsupp'_sub) (Finset.card_erase_lt_of_mem iStar.2)
      exact ih supp'.card hcard_lt α' rfl hα'_nonneg hα'_sum

private lemma exists_linearIndependent_sub_hull {k : ℕ} (g : Fin k → E) {c : E}
    (hc : c ∈ PointedCone.hull ℝ (Set.range g)) :
    ∃ (I : Finset (Fin k)) (α : I → ℝ),
      LinearIndependent ℝ (fun i : I ↦ g i) ∧ (∀ i : I, 0 ≤ α i) ∧ ∑ i : I, α i • g i = c := by
  obtain ⟨α, hα_nonneg, hα_sum⟩ := exists_nonneg_coords_of_mem_hull g hc
  exact exists_linearIndependent_sub_hull_aux g _ α rfl hα_nonneg hα_sum

private lemma exists_norm_le_linearCombination_of_linearIndependent {ι : Type*} [Fintype ι]
    {v : ι → E} (hv : LinearIndependent ℝ v) :
    ∃ M : ℝ, 0 < M ∧ ∀ α : ι → ℝ, ‖α‖ ≤ M * ‖∑ i : ι, α i • v i‖ := by
  classical
  by_cases hι : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun α ↦ by simp [Subsingleton.elim α 0]⟩
  · rw [not_isEmpty_iff] at hι
    let Φ : (ι → ℝ) →L[ℝ] E := (Fintype.linearCombination ℝ v).toContinuousLinearMap
    rw [Fintype.linearIndependent_iff] at hv
    have hΦ_inj : Function.Injective Φ := fun a b hab ↦ by
      have hsub : ∑ i : ι, (a i - b i) • v i = 0 := by
        have h1 : Φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
        simpa [Φ, Fintype.linearCombination_apply] using h1
      exact funext fun i ↦ sub_eq_zero.mp (hv (a - b) hsub i)
    obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) (continuous_norm.comp Φ.continuous).continuousOn
    have hα₀_ne : α₀ ≠ 0 := fun h ↦ by
      have h1 : ‖α₀‖ = 1 := mem_sphere_zero_iff_norm.mp hα₀_mem
      rw [h, norm_zero] at h1; exact zero_ne_one h1
    have hΦα₀_pos : 0 < ‖Φ α₀‖ :=
      norm_pos_iff.mpr fun h ↦ hα₀_ne (hΦ_inj (h.trans Φ.map_zero.symm))
    refine ⟨1 / ‖Φ α₀‖, one_div_pos.mpr hΦα₀_pos, fun α ↦ ?_⟩
    by_cases hα0 : α = 0
    · simp [hα0]
    · have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
      have hu_mem : ‖α‖⁻¹ • α ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      have hle : ‖Φ α₀‖ ≤ ‖α‖⁻¹ * ‖Φ α‖ := by
        simpa [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)]
          using hα₀_min hu_mem
      have hmul : ‖α‖ * ‖Φ α₀‖ ≤ ‖Φ α‖ := by
        have := mul_le_mul_of_nonneg_left hle hnorm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at this
      rw [← Fintype.linearCombination_apply ℝ v α, one_div, inv_mul_eq_div, le_div_iff₀ hΦα₀_pos]
      exact hmul

private lemma concaveOn_le_finset_sum {ι : Type*} {C : Set E} {v : E → ℝ}
    (hv : ConcaveOn ℝ C v) :
    ∀ (s : Finset ι) (w : ι → ℝ) (p : ι → E),
      (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → (∀ i ∈ s, p i ∈ C) →
      ∑ i ∈ s, w i * v (p i) ≤ v (∑ i ∈ s, w i • p i) := by
  classical
  intro s; induction s using Finset.induction with
  | empty => intro _ _ _ hsum _; simp at hsum
  | @insert a s' ha ih =>
    intro w p hw hsum hp
    rw [Finset.sum_insert ha] at hsum ⊢; rw [Finset.sum_insert ha]
    let S := ∑ i ∈ s', w i
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s')
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    by_cases hS0 : S = 0
    · have hw_zero : ∀ i ∈ s', w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)).mp hS0
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_mul],
        Finset.sum_eq_zero fun i hi ↦ by rw [hw_zero i hi, zero_smul],
        (by linarith : w a = 1), one_mul, one_smul, add_zero, add_zero]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      have hsum_div : ∑ i ∈ s', (w i / S) = 1 := by rw [← Finset.sum_div, div_self hS_pos.ne']
      have hw' : ∀ i ∈ s', 0 ≤ w i / S :=
        fun i hi ↦ div_nonneg (hw i (Finset.mem_insert_of_mem hi)) hS_pos.le
      have hp' : ∀ i ∈ s', p i ∈ C := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
      have h2 := hv.2 (hp a (Finset.mem_insert_self a s')) (hv.1.sum_mem hw' hsum_div hp')
        hwa hS_pos.le (by linarith)
      rw [smul_eq_mul, smul_eq_mul, Finset.smul_sum] at h2
      have hsmul_eq : ∑ i ∈ s', S • ((w i / S) • p i) = ∑ i ∈ s', w i • p i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
      have hmul_eq : S * ∑ i ∈ s', (w i / S) * v (p i) = ∑ i ∈ s', w i * v (p i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
      rw [hsmul_eq] at h2; have h3 := mul_le_mul_of_nonneg_left (ih _ p hw' hsum_div hp') hS_pos.le
      linarith

private lemma concave_lower_bound_on_simplex {ι : Type*} [Fintype ι] {C : PointedCone ℝ E}
    {v : E → ℝ} (hv : ConcaveOn ℝ (C : Set E) v) (w : ι → E) {M : ℝ} (hM : 0 < M)
    {N W : ℝ} (hN : N = (Fintype.card ι : ℝ) + 1) (hW : 0 < W)
    {β : ι → ℝ} (hβ_nonneg : ∀ i : ι, 0 ≤ β i) (hβ_le : ∀ i : ι, β i ≤ M * W)
    (pts : Option ι → E) (hpts_none : pts none = 0)
    (hpts_some : ∀ i : ι, pts (some i) = (N * (M * W)) • w i)
    (hpts : ∀ o : Option ι, pts o ∈ C) :
    (Finset.univ : Finset (Option ι)).inf' ⟨none, Finset.mem_univ none⟩ (fun o ↦ v (pts o)) ≤
      v (∑ i : ι, β i • w i) := by
  have hN_pos : 0 < N := by rw [hN]; positivity
  have hNMW_ne : N * (M * W) ≠ 0 := mul_ne_zero hN_pos.ne' (mul_pos hM hW).ne'
  let lam : Option ι → ℝ := fun o ↦ match o with
    | none => 1 - ∑ i : ι, β i / (N * (M * W))
    | some i => β i / (N * (M * W))
  have hlam_nonneg : ∀ o : Option ι, 0 ≤ lam o := fun o ↦ by
    cases o with
    | none =>
      have hle_sum : ∑ i : ι, β i / (N * (M * W)) ≤ 1 := by
        calc ∑ i : ι, β i / (N * (M * W))
            ≤ ∑ _i : ι, (M * W) / (N * (M * W)) :=
                Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hβ_le i) (by positivity)
          _ = (Fintype.card ι : ℝ) * ((M * W) / (N * (M * W))) := by simp
          _ ≤ N * ((M * W) / (N * (M * W))) :=
                mul_le_mul_of_nonneg_right (by rw [hN]; linarith) (by positivity)
          _ = 1 := by field_simp
      dsimp [lam]; linarith
    | some i => exact div_nonneg (hβ_nonneg i) (by positivity)
  have hlam_sum : ∑ o : Option ι, lam o = 1 := by rw [Fintype.sum_option]; dsimp [lam]; ring
  have hcomb : ∑ o : Option ι, lam o • pts o = ∑ i : ι, β i • w i := by
    rw [Fintype.sum_option]; simp only [lam, hpts_none, hpts_some, smul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, div_mul_cancel₀ _ hNMW_ne]
  have hconv := concaveOn_le_finset_sum hv Finset.univ lam pts
    (fun o _ ↦ hlam_nonneg o) hlam_sum (fun o _ ↦ hpts o)
  rw [hcomb] at hconv
  let B := (Finset.univ : Finset (Option ι)).inf' ⟨none, Finset.mem_univ none⟩ (fun o ↦ v (pts o))
  calc B = (∑ o : Option ι, lam o) * B := by rw [hlam_sum, one_mul]
    _ = ∑ o : Option ι, lam o * B := Finset.sum_mul _ _ _
    _ ≤ ∑ o : Option ι, lam o * v (pts o) := Finset.sum_le_sum fun o _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ o)) (hlam_nonneg o)
    _ ≤ v (∑ i : ι, β i • w i) := hconv

/-- **Kummer's theorem (part (d), relative continuity):** the optimal value function
`quadConeVal D G` is continuous relative to its effective domain `quadConeDomain D G`
(including up to the boundary and when `quadConeDomain D G` has empty interior). -/
theorem continuousOn_quadConeVal [FiniteDimensional ℝ E] {D : PointedCone ℝ E} (hD : D.FG)
    {G : E →ₗ[ℝ] E} (hG : G.IsSymmetric) :
    ContinuousOn (quadConeVal D G) (quadConeDomain D G) := by
  by_cases hex_neg : ∃ x₀ ∈ D, ⟪x₀, G x₀⟫_ℝ < 0
  · rw [quadConeDomain_eq_empty_of_exists_neg hex_neg]; exact continuousOn_empty _
  · push Not at hex_neg
    obtain ⟨C, hC_fg, hC_eq⟩ := exists_fg_pointedCone_quadConeDomain_of_forall_nonneg hD hG hex_neg
    rw [← hC_eq, Metric.continuousOn_iff]
    intro c₀ hc₀ ε hε
    have hc₀_dom : c₀ ∈ quadConeDomain D G := by rwa [← hC_eq]
    obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_quad_cone_of_mem_quadConeDomain hD G hc₀_dom
    have hval₀ : quadConeVal D G c₀ = ⟪c₀, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, G xStar⟫_ℝ :=
      le_antisymm (csInf_le hc₀_dom ⟨xStar, hxStar, rfl⟩)
        (le_csInf ⟨_, ⟨0, D.zero_mem, rfl⟩⟩ fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hmin hx)
    let δ₁ : ℝ := ε / (‖xStar‖ + 1)
    have hδ₁_pos : 0 < δ₁ := div_pos hε (by positivity)
    obtain ⟨s, hs⟩ := hC_fg; classical
    let e := s.equivFin
    let g : Fin s.card → E := fun i ↦ (e.symm i).1
    have hC_hull : C = PointedCone.hull ℝ (Set.range g) := by
      rw [← hs]; congr 1; ext x; simp only [Finset.mem_coe, Set.mem_range, g]
      exact ⟨fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2⟩
    let C_sub : Finset (Fin s.card) → PointedCone ℝ E := fun I ↦
      PointedCone.hull ℝ (Set.range (fun i : I ↦ g i))
    have hC_sub_closed :
        ∀ I : Finset (Fin s.card), IsClosed ((C_sub I : PointedCone ℝ E) : Set E) :=
      fun I ↦ fg_isClosed ⟨Finset.univ.image (fun i : I ↦ g i), by simp [C_sub, Finset.coe_image]⟩
    have hconc : ConcaveOn ℝ (C : Set E) (quadConeVal D G) := by
      rw [hC_eq]; exact concaveOn_quadConeVal D G
    let LI_sets : Finset (Finset (Fin s.card)) :=
      Finset.univ.filter (fun I ↦ LinearIndependent ℝ (fun i : I ↦ g i))
    have hLI_nonempty : LI_sets.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
    have hpiece : ∀ I ∈ LI_sets, ∃ δ : ℝ, 0 < δ ∧
        ∀ c ∈ C_sub I, dist c c₀ < δ → quadConeVal D G c₀ - ε < quadConeVal D G c := by
      intro I hI
      have hLI : LinearIndependent ℝ (fun i : I ↦ g i) := (Finset.mem_filter.mp hI).2
      by_cases hc₀I : c₀ ∈ C_sub I
      · obtain ⟨M, hM_pos, hM⟩ := exists_norm_le_linearCombination_of_linearIndependent hLI
        obtain ⟨α₀, hα₀_nonneg, hα₀_sum⟩ := exists_nonneg_coords_of_mem_hull (fun i : I ↦ g i) hc₀I
        let I_pos : Finset I := Finset.univ.filter (fun i : I ↦ 0 < α₀ i)
        let α_min : ℝ := if h : I_pos.Nonempty then I_pos.inf' h α₀ else 1
        have hα_min_pos : 0 < α_min := by
          dsimp [α_min]; split_ifs with h
          · exact (Finset.lt_inf'_iff h).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
          · exact zero_lt_one
        let R : ℝ := α_min * ∑ i : I, ‖g i‖
        have hR_nonneg : 0 ≤ R :=
          mul_nonneg hα_min_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        let W : ℝ := ‖c₀‖ + R + 1
        have hW_pos : 0 < W := by positivity
        let N : ℝ := (Fintype.card I : ℝ) + 1
        let pts : Option I → E := fun o ↦ match o with
          | none => 0
          | some i => (N * (M * W)) • g i
        have hpts_mem : ∀ o : Option I, pts o ∈ C := fun o ↦ by
          cases o with
          | none => exact C.zero_mem
          | some i =>
            refine C.smul_mem
              (mul_nonneg (by dsimp [N]; positivity) (mul_nonneg hM_pos.le hW_pos.le)) ?_
            rw [hC_hull]; exact PointedCone.subset_hull ⟨i.1, rfl⟩
        have hcoeff_bound : ∀ (z : E) (γ : I → ℝ),
            ∑ i : I, γ i • g i = z → ‖z‖ ≤ ‖c₀‖ + R → ∀ i : I, γ i ≤ M * W := by
          intro z γ hγ_sum hz i
          have h1 : γ i ≤ ‖γ‖ := (Real.le_norm_self _).trans (norm_le_pi_norm γ i)
          have h2 : ‖γ‖ ≤ M * ‖z‖ := by have := hM γ; rwa [hγ_sum] at this
          have h3 : M * ‖z‖ ≤ M * W := mul_le_mul_of_nonneg_left (by dsimp [W]; linarith) hM_pos.le
          linarith
        let B : ℝ := (Finset.univ : Finset (Option I)).inf'
          ⟨none, Finset.mem_univ none⟩ (fun o ↦ quadConeVal D G (pts o))
        have hB_le_c₀ : B ≤ quadConeVal D G c₀ := by
          have h := concave_lower_bound_on_simplex hconc (fun i : I ↦ g i) hM_pos
            (rfl : N = (Fintype.card I : ℝ) + 1) hW_pos hα₀_nonneg
            (hcoeff_bound c₀ α₀ hα₀_sum (by linarith)) pts rfl (fun _ ↦ rfl) hpts_mem
          rwa [hα₀_sum] at h
        let θ : ℝ := min (1 / 2) (ε / (2 * (quadConeVal D G c₀ - B + 1)))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith))
        let δ : ℝ := (θ * α_min) / M
        refine ⟨δ, div_pos (mul_pos hθ_pos hα_min_pos) hM_pos, fun c hc dist_lt ↦ ?_⟩
        obtain ⟨α, hα_nonneg, hα_sum⟩ := exists_nonneg_coords_of_mem_hull (fun i : I ↦ g i) hc
        have hdiff_norm : ‖α - α₀‖ ≤ θ * α_min := by
          have h1 := hM (α - α₀)
          rw [show ∑ i : I, (α - α₀) i • g i = c - c₀ by
            simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hα_sum, hα₀_sum]] at h1
          rw [dist_eq_norm] at dist_lt
          have h2 : M * ‖c - c₀‖ ≤ M * δ := mul_le_mul_of_nonneg_left dist_lt.le hM_pos.le
          have h3 : M * δ = θ * α_min := mul_div_cancel₀ _ hM_pos.ne'
          linarith
        have hcoord_abs : ∀ i : I, |α i - α₀ i| ≤ θ * α_min := fun i ↦ by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (α - α₀) i).trans hdiff_norm
        let β : I → ℝ := fun i ↦ α₀ i + (α i - α₀ i) / θ
        have hβ_nonneg : ∀ i : I, 0 ≤ β i := fun i ↦ by
          dsimp [β]; by_cases hi : 0 < α₀ i
          · have hi_mem : i ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            have hα_min_le : α_min ≤ α₀ i := by
              have hne : I_pos.Nonempty := ⟨i, hi_mem⟩
              simp only [α_min, hne, ↓reduceDIte]; exact Finset.inf'_le _ hi_mem
            have hneg : -(θ * α_min) ≤ α i - α₀ i := (abs_le.mp (hcoord_abs i)).1
            have hdiv : -α₀ i ≤ (α i - α₀ i) / θ := by rw [le_div_iff₀ hθ_pos]; nlinarith
            linarith
          · push Not at hi; rw [le_antisymm hi (hα₀_nonneg i), sub_zero, zero_add]
            exact div_nonneg (hα_nonneg i) hθ_pos.le
        let y : E := ∑ i : I, β i • g i
        have hy_mem : y ∈ C := by
          rw [hC_hull]; refine Submodule.sum_mem _ fun i _ ↦ ?_
          exact (PointedCone.hull ℝ (Set.range g)).smul_mem (hβ_nonneg i)
            (PointedCone.subset_hull ⟨i.1, rfl⟩)
        have hy_norm : ‖y - c₀‖ ≤ R := by
          rw [show y - c₀ = ∑ i : I, ((α i - α₀ i) / θ) • g i by
            dsimp only [y]; rw [← hα₀_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by dsimp [β]; rw [add_smul, add_sub_cancel_left]]
          refine (norm_sum_le _ _).trans ?_
          dsimp only [R]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hθ_pos]
          exact mul_le_mul_of_nonneg_right
            ((div_le_iff₀ hθ_pos).mpr (by linarith [hcoord_abs i])) (norm_nonneg _)
        have hBy : B ≤ quadConeVal D G y := concave_lower_bound_on_simplex hconc
          (fun i : I ↦ g i) hM_pos (rfl : N = (Fintype.card I : ℝ) + 1) hW_pos hβ_nonneg
          (hcoeff_bound y β rfl (by linarith [norm_le_insert' y c₀])) pts rfl (fun _ ↦ rfl) hpts_mem
        have hc_comb : (1 - θ) • c₀ + θ • y = c := by
          rw [← hα₀_sum, ← hα_sum]; dsimp [y]
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [β]; rw [smul_smul, smul_smul, ← add_smul]; congr 1
          have hθ_ne : θ ≠ 0 := hθ_pos.ne'; field_simp; ring
        have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
        have hconc_c := hconc.2 hc₀ hy_mem (by linarith : 0 ≤ 1 - θ) hθ_pos.le (by ring)
        rw [hc_comb, smul_eq_mul, smul_eq_mul] at hconc_c
        have hθ_bound : θ * (quadConeVal D G c₀ - B + 1) ≤ ε / 2 := by
          have hmul : θ * (2 * (quadConeVal D G c₀ - B + 1)) ≤ ε :=
            (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
          linarith
        have : θ * B ≤ θ * quadConeVal D G y := mul_le_mul_of_nonneg_left hBy hθ_pos.le
        nlinarith
      · obtain ⟨δ, hδ_pos, hball⟩ :=
          Metric.isOpen_iff.mp (isOpen_compl_iff.mpr (hC_sub_closed I)) c₀ hc₀I
        exact ⟨δ, hδ_pos, fun c hc dist_lt ↦ absurd hc (hball (Metric.mem_ball.mpr dist_lt))⟩
    choose δ_piece hδ_piece_pos hδ_piece using hpiece
    let δ₂ : ℝ := LI_sets.inf' hLI_nonempty (fun I ↦ if h : I ∈ LI_sets then δ_piece I h else 1)
    have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff hLI_nonempty).mpr fun I hI ↦ by
      simp only [hI, ↓reduceDIte]; exact hδ_piece_pos I hI
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun c hc dist_lt ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hc_dom : c ∈ quadConeDomain D G := by rwa [← hC_eq]
    constructor
    · have hupper : quadConeVal D G c ≤ ⟪c, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, G xStar⟫_ℝ :=
        csInf_le hc_dom ⟨xStar, hxStar, rfl⟩
      have hdiff : (⟪c, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, G xStar⟫_ℝ) -
          (⟪c₀, xStar⟫_ℝ + (1 / 2 : ℝ) * ⟪xStar, G xStar⟫_ℝ) = ⟪c - c₀, xStar⟫_ℝ := by
        rw [inner_sub_left]; ring
      have hcs : ⟪c - c₀, xStar⟫_ℝ ≤ ‖c - c₀‖ * ‖xStar‖ := real_inner_le_norm _ _
      have hd1 : dist c c₀ < δ₁ := lt_of_lt_of_le dist_lt (min_le_left _ _)
      rw [dist_eq_norm] at hd1
      have hmul : ‖c - c₀‖ * (‖xStar‖ + 1) < ε := (lt_div_iff₀ (by positivity)).mp hd1
      have hnorm_nn : 0 ≤ ‖c - c₀‖ := norm_nonneg _
      linarith
    · have hc_hull : c ∈ PointedCone.hull ℝ (Set.range g) := by rwa [← hC_hull]
      obtain ⟨I, α, hLI, hα_nonneg, hα_sum⟩ := exists_linearIndependent_sub_hull g hc_hull
      have hI_mem : I ∈ LI_sets := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hLI⟩
      have hc_CI : c ∈ C_sub I := by
        rw [← hα_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
        exact (C_sub I).smul_mem (hα_nonneg i) (PointedCone.subset_hull ⟨i, rfl⟩)
      have hd2 : dist c c₀ < δ_piece I hI_mem := lt_of_lt_of_le
        (lt_of_lt_of_le dist_lt (min_le_right _ _))
        (le_trans (Finset.inf'_le _ hI_mem) (by simp [hI_mem]))
      have hlow := hδ_piece I hI_mem c hc_CI hd2; linarith

/-- **Attainment for quadratic functions on `K + D`:** if `K` is nonempty and compact, `D` is a
finitely generated pointed cone in a finite-dimensional real inner product space, and `f` is a
quadratic function bounded below on `K + (D : Set E)`, then `f` attains its global minimum on
`K + (D : Set E)`. -/
theorem exists_isMinOn_isQuadFun_of_isCompact_add_fg [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCompact K) (hK_ne : K.Nonempty) {D : PointedCone ℝ E} (hD : D.FG) {f : E → ℝ}
    (hf : IsQuadFun f) (hbdd : BddBelow (f '' (K + (D : Set E)))) :
    ∃ xStar ∈ K + (D : Set E), IsMinOn f (K + (D : Set E)) xStar := by
  obtain ⟨G, b, c₀, hG, hf_eq⟩ := isQuadFun_iff_exists_isSymmetric.mp hf
  have hdecomp : ∀ (k d : E),
      f (k + d) = f k + (⟪b + G k, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, G d⟫_ℝ) := fun k d ↦ by
    rw [hf_eq (k + d), hf_eq k, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_add_right, inner_add_left, (hG k d).symm, real_inner_comm d (G k)]; ring
  have hk_dom : ∀ k ∈ K, b + G k ∈ quadConeDomain D G := fun k hk ↦ by
    rcases hbdd with ⟨γ, hγ⟩; refine ⟨γ - f k, ?_⟩; rintro _ ⟨d, hd, rfl⟩
    have hle : γ ≤ f (k + d) := hγ ⟨k + d, Set.add_mem_add hk hd, rfl⟩
    rw [hdecomp k d] at hle; linarith
  let φ : E → ℝ := fun k ↦ f k + quadConeVal D G (b + G k)
  obtain ⟨kStar, hkStar, hk_min⟩ := hK.exists_isMinOn hK_ne (hf.continuous.continuousOn.add
    ((continuousOn_quadConeVal hD hG).comp
      (continuous_const.add G.toContinuousLinearMap.continuous).continuousOn hk_dom))
  obtain ⟨dStar, hdStar, hd_min⟩ :=
    exists_isMinOn_quad_cone_of_mem_quadConeDomain hD G (hk_dom kStar hkStar)
  have hd_val : ⟪b + G kStar, dStar⟫_ℝ + (1 / 2 : ℝ) * ⟪dStar, G dStar⟫_ℝ =
      quadConeVal D G (b + G kStar) :=
    le_antisymm (le_csInf ⟨_, ⟨0, D.zero_mem, rfl⟩⟩ fun _ ⟨d, hd, hd_eq⟩ ↦ hd_eq ▸ hd_min hd)
      (csInf_le (hk_dom kStar hkStar) ⟨dStar, hdStar, rfl⟩)
  refine ⟨kStar + dStar, Set.add_mem_add hkStar hdStar, ?_⟩
  rintro _ ⟨k, hk, d, hd, rfl⟩; change f (kStar + dStar) ≤ f (k + d)
  rw [hdecomp kStar dStar, hd_val, hdecomp k d]
  have h1 : φ kStar ≤ φ k := hk_min hk
  have h2 : quadConeVal D G (b + G k) ≤ ⟪b + G k, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, G d⟫_ℝ :=
    csInf_le (hk_dom k hk) ⟨d, hd, rfl⟩
  dsimp [φ] at h1; linarith

end RelativeContinuityAndAttainment

/-! ### 4. Motzkin Subspace Slice Lemma and stability of `K + D` sets -/

section MotzkinSliceAndStability

private lemma coe_prod_pointedCone {R E₁ E₂ : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [AddCommMonoid E₁] [Module R E₁] [AddCommMonoid E₂] [Module R E₂]
    (D₁ : PointedCone R E₁) (D₂ : PointedCone R E₂) :
    ((Submodule.prod D₁ D₂ : PointedCone R (E₁ × E₂)) : Set (E₁ × E₂)) =
      (D₁ : Set E₁) ×ˢ (D₂ : Set E₂) := by
  ext ⟨x, y⟩; exact Submodule.mem_prod

private lemma fg_prod {R E₁ E₂ : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddCommMonoid E₁] [Module R E₁] [AddCommMonoid E₂] [Module R E₂]
    {D₁ : PointedCone R E₁} (hD₁ : D₁.FG) {D₂ : PointedCone R E₂} (hD₂ : D₂.FG) :
    (Submodule.prod D₁ D₂ : PointedCone R (E₁ × E₂)).FG := by
  have h : Submodule.prod D₁ D₂ =
      Submodule.map (LinearMap.inl (Nonneg R) E₁ E₂) D₁ ⊔
        Submodule.map (LinearMap.inr (Nonneg R) E₁ E₂) D₂ := by
    ext ⟨x, y⟩; rw [Submodule.mem_sup]
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by ext <;> simp⟩, ?_⟩
    rintro ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, hxy⟩
    exact ⟨(by simpa using congrArg Prod.fst hxy : x' = x) ▸ hx',
      (by simpa using congrArg Prod.snd hxy : y' = y) ▸ hy'⟩
  change Submodule.FG (Submodule.prod D₁ D₂); rw [h]; exact (hD₁.map _).sup (hD₂.map _)

private lemma fst_image_add_pointedCone {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (K₀ : Set (E₁ × E₂)) (D : PointedCone ℝ (E₁ × E₂)) :
    (ContinuousLinearMap.fst ℝ E₁ E₂) '' (K₀ + (D : Set (E₁ × E₂))) =
      (ContinuousLinearMap.fst ℝ E₁ E₂) '' K₀ +
        ((D.map (LinearMap.fst ℝ E₁ E₂) : PointedCone ℝ E₁) : Set E₁) := by
  ext x; simp only [Set.mem_image, Set.mem_add, ContinuousLinearMap.coe_fst', PointedCone.coe_map]
  exact ⟨fun ⟨_, ⟨p, hp, q, hq, rfl⟩, hx⟩ ↦ ⟨p.1, ⟨p, hp, rfl⟩, q.1, ⟨q, hq, rfl⟩, hx⟩,
    fun ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hx⟩ ↦ ⟨p + q, ⟨p, hp, q, hq, rfl⟩, hx⟩⟩

private lemma isCompact_inter_preimage_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsClosed S) (e : E ≃L[ℝ] F) (R : ℝ) :
    IsCompact (S ∩ (e ⁻¹' Metric.closedBall 0 R)) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (hS.inter (Metric.isClosed_closedBall.preimage e.continuous)) ?_
  refine (Metric.isBounded_iff_subset_ball (0 : E)).mpr
    ⟨‖(e.symm : F →L[ℝ] E)‖ * max R 0 + 1, fun x hx ↦ ?_⟩
  have hx_ball : ‖e x‖ ≤ R := by simpa using hx.2
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖x‖ = ‖(e.symm : F →L[ℝ] E) (e x)‖ := by simp
  have h2 := (e.symm : F →L[ℝ] E).le_opNorm (e x)
  have h3 := mul_le_mul_of_nonneg_left (hx_ball.trans (le_max_left R 0))
    (norm_nonneg (e.symm : F →L[ℝ] E))
  linarith

/-- The intersection of a finitely generated pointed cone with a linear subspace in a
finite-dimensional real normed space is finitely generated. -/
theorem fg_inf_ofSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : PointedCone ℝ E} (hD : D.FG) (L : Submodule ℝ E) :
    (D ⊓ PointedCone.ofSubmodule L).FG :=
  isConvexPolyhedron_fg ((fg_isConvexPolyhedron hD).inter (submodule_isConvexPolyhedron L))

/-- **Motzkin Subspace Slice Lemma:** for any compact set `K`, finitely generated pointed cone
`D`, and linear subspace `L` in a finite-dimensional real normed space `E`, there exists a compact
subset `K₀ ⊆ (L : Set E)` such that
`(K + (D : Set E)) ∩ (L : Set E) = K₀ + ((D : Set E) ∩ (L : Set E))`. -/
theorem exists_isCompact_sub_inter_submodule_add_fg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {D : PointedCone ℝ E} (hD : D.FG) (L : Submodule ℝ E) :
    ∃ K₀ : Set E, IsCompact K₀ ∧ K₀ ⊆ (L : Set E) ∧
      (K + (D : Set E)) ∩ (L : Set E) = K₀ + ((D : Set E) ∩ (L : Set E)) := by
  rcases K.eq_empty_or_nonempty with rfl | _hK_ne
  · exact ⟨∅, isCompact_empty, Set.empty_subset _, by simp⟩
  · let m := Module.finrank ℝ E
    let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin m))
        finrank_euclideanSpace_fin.symm).toContinuousLinearEquiv
    have hbnd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ∈ K, ∀ d ∈ D, k + d ∈ L →
        ∃ d' ∈ D, ∃ d₀ ∈ (D : Set E) ∩ (L : Set E), d = d' + d₀ ∧ ‖e d'‖ ≤ R := by
      by_contra hno; push Not at hno
      have hex_seq : ∀ n : ℕ, ∃ (k : E) (d : E), k ∈ K ∧ d ∈ D ∧ k + d ∈ L ∧
          (n : ℝ) < ‖e d‖ ∧
          ∀ d' ∈ D, d - d' ∈ (D : Set E) ∩ (L : Set E) → ‖e d‖ ≤ ‖e d'‖ := fun n ↦ by
        obtain ⟨k, hk, d_raw, hd_raw, hkd_raw, hmin_raw⟩ := hno (n : ℝ) (Nat.cast_nonneg n)
        let S_n : Set E := {d ∈ D | d_raw - d ∈ (D : Set E) ∩ (L : Set E)}
        have hSn_closed : IsClosed S_n := (fg_isClosed hD).inter
          (IsClosed.preimage (continuous_const.sub continuous_id)
            ((fg_isClosed hD).inter L.isClosed_of_finiteDimensional))
        have hd_raw_Bn : d_raw ∈ S_n ∩ (e ⁻¹' Metric.closedBall 0 ‖e d_raw‖) :=
          ⟨⟨hd_raw, by simp [D.zero_mem, L.zero_mem]⟩, by simp⟩
        obtain ⟨d_n, hd_n_Bn, hd_n_min⟩ :=
          (isCompact_inter_preimage_closedBall hSn_closed e _).exists_isMinOn
            ⟨d_raw, hd_raw_Bn⟩ (continuous_norm.comp e.continuous).continuousOn
        have hd_n_min_all : ∀ d' ∈ S_n, ‖e d_n‖ ≤ ‖e d'‖ := fun d' hd' ↦ by
          by_cases hle : ‖e d'‖ ≤ ‖e d_raw‖
          · exact hd_n_min ⟨hd', by simpa using hle⟩
          · push Not at hle; exact le_trans (hd_n_min hd_raw_Bn) hle.le
        refine ⟨k, d_n, hk, hd_n_Bn.1.1, ?_,
          hmin_raw d_n hd_n_Bn.1.1 (d_raw - d_n) hd_n_Bn.1.2 (by abel), fun d' hd' hsub ↦ ?_⟩
        · rw [show k + d_n = (k + d_raw) - (d_raw - d_n) by abel]
          exact L.sub_mem hkd_raw hd_n_Bn.1.2.2
        · refine hd_n_min_all d' ⟨hd', ?_⟩
          rw [show d_raw - d' = (d_raw - d_n) + (d_n - d') by abel]
          exact ⟨D.add_mem hd_n_Bn.1.2.1 hsub.1, L.add_mem hd_n_Bn.1.2.2 hsub.2⟩
      choose k_seq d_seq hk_seq hd_seq hkd_seq hd_gt hd_min using hex_seq
      let u_seq : ℕ → EuclideanSpace ℝ (Fin m) :=
        fun n ↦ ‖e (d_seq (n + 1))‖⁻¹ • e (d_seq (n + 1))
      have hu_mem : ∀ n : ℕ, u_seq n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun n ↦ by
        have hpos : 0 < ‖e (d_seq (n + 1))‖ := lt_trans (by positivity) (hd_gt (n + 1))
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      obtain ⟨u, hu_sphere, φ, hφ_mono, hφ_tendsto⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).tendsto_subseq hu_mem
      let w : E := e.symm u
      have hw_tendsto :
          Tendsto (fun n ↦ ‖e (d_seq (φ n + 1))‖⁻¹ • d_seq (φ n + 1)) atTop (𝓝 w) := by
        rw [show (fun n ↦ ‖e (d_seq (φ n + 1))‖⁻¹ • d_seq (φ n + 1)) =
          fun n ↦ e.symm (u_seq (φ n)) by ext n; simp [u_seq, map_smul]]
        exact e.symm.continuous.tendsto u |>.comp hφ_tendsto
      have hw_D : w ∈ (D : Set E) := (fg_isClosed hD).mem_of_tendsto hw_tendsto
        (Eventually.of_forall fun n ↦ D.smul_mem (inv_nonneg.mpr (norm_nonneg _)) (hd_seq _))
      have hw_L : w ∈ (L : Set E) := by
        obtain ⟨C_K, hCK⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp hK.isBounded
        have hk_tendsto :
            Tendsto (fun n ↦ ‖e (d_seq (φ n + 1))‖⁻¹ • k_seq (φ n + 1)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (g := fun n ↦ ‖e (d_seq (φ n + 1))‖⁻¹ * C_K)
            (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
          · have hpos : 0 < ‖e (d_seq (φ n + 1))‖ := lt_trans (by positivity) (hd_gt _)
            have hkn : ‖k_seq (φ n + 1)‖ ≤ C_K :=
              (Metric.mem_ball.mp (hCK (hk_seq _))).le.trans_eq' (dist_zero_right _)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
            exact mul_le_mul_of_nonneg_left hkn (inv_nonneg.mpr hpos.le)
          · have h_inv : Tendsto (fun n : ℕ ↦ ‖e (d_seq (φ n + 1))‖⁻¹) atTop (𝓝 0) := by
              refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
                (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) (fun n ↦ ?_)
                tendsto_one_div_add_atTop_nhds_zero_nat
              have hgt := hd_gt (φ n + 1)
              have hphi : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le n)
              push_cast at hgt; rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
            simpa using h_inv.mul_const C_K
        have hsum_tendsto : Tendsto
            (fun n ↦ ‖e (d_seq (φ n + 1))‖⁻¹ • (k_seq (φ n + 1) + d_seq (φ n + 1)))
            atTop (𝓝 w) := by
          rw [show (fun n ↦ ‖e (d_seq (φ n + 1))‖⁻¹ • (k_seq (φ n + 1) + d_seq (φ n + 1))) =
            fun n ↦ ‖e (d_seq (φ n + 1))‖⁻¹ • k_seq (φ n + 1) +
              ‖e (d_seq (φ n + 1))‖⁻¹ • d_seq (φ n + 1) by ext n; rw [smul_add]]
          simpa using hk_tendsto.add hw_tendsto
        exact L.isClosed_of_finiteDimensional.mem_of_tendsto hsum_tendsto
          (Eventually.of_forall fun n ↦ L.smul_mem _ (hkd_seq _))
      obtain ⟨k_card, f, hD_iff⟩ := fg_exists_fin_dual hD
      have hev_norm : ∀ᶠ n in atTop, (2 : ℝ) < ‖e (d_seq (φ n + 1))‖ := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hgt := hd_gt (φ n + 1)
        have hphi : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le n)
        have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast at hgt; linarith
      have hev_in_D : ∀ᶠ n in atTop, d_seq (φ n + 1) - w ∈ D := by
        have hall_i : ∀ i : Fin k_card, ∀ᶠ n in atTop, 0 ≤ f i (d_seq (φ n + 1) - w) := fun i ↦ by
          rcases eq_or_lt_of_le ((hD_iff w).mp hw_D i) with h0 | hpos
          · exact Eventually.of_forall fun n ↦ by
              rw [map_sub, ← h0, sub_zero]; exact (hD_iff _).mp (hd_seq _) i
          · have hlim : Tendsto (fun n ↦ f i (‖e (d_seq (φ n + 1))‖⁻¹ • d_seq (φ n + 1)))
                atTop (𝓝 (f i w)) :=
              (f i).toContinuousLinearMap.continuous.tendsto w |>.comp hw_tendsto
            have hev1 : ∀ᶠ n in atTop, f i w / 2 ≤
                f i (‖e (d_seq (φ n + 1))‖⁻¹ • d_seq (φ n + 1)) :=
              ((tendsto_order.mp hlim).1 (f i w / 2) (by linarith)).mono fun _ h ↦ h.le
            filter_upwards [hev1, hev_norm] with n h1 h2
            have hnorm_pos : 0 < ‖e (d_seq (φ n + 1))‖ := by linarith
            rw [map_smul, smul_eq_mul] at h1
            have h1' : f i w / 2 * ‖e (d_seq (φ n + 1))‖ ≤ f i (d_seq (φ n + 1)) := by
              have hm := mul_le_mul_of_nonneg_right h1 hnorm_pos.le
              rwa [mul_comm (‖e _‖⁻¹), mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one] at hm
            simp only [map_sub]; nlinarith
        filter_upwards [eventually_all.mpr hall_i] with n hn; exact (hD_iff _).mpr hn
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sphere
      have hinner_tendsto : Tendsto (fun n ↦ ⟪u_seq (φ n), u⟫_ℝ) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n ↦ ⟪u_seq (φ n), u⟫_ℝ) atTop (𝓝 ⟪u, u⟫_ℝ) :=
          (continuous_id.inner continuous_const).tendsto u |>.comp hφ_tendsto
        rwa [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h1
      have hev_inner : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ ⟪u_seq (φ n), u⟫_ℝ :=
        ((tendsto_order.mp hinner_tendsto).1 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
      obtain ⟨N, hN_D, hN_in, hN_nm⟩ := (hev_in_D.and (hev_inner.and hev_norm)).exists
      let d_cand := d_seq (φ N + 1)
      have hmin_viol := hd_min (φ N + 1) (d_cand - w) hN_D (by simpa [d_cand] using ⟨hw_D, hw_L⟩)
      have he_sub : e (d_cand - w) = ‖e d_cand‖ • u_seq (φ N) - u := by
        rw [map_sub, e.apply_symm_apply u, show ‖e d_cand‖ • u_seq (φ N) = e d_cand by
          simp only [u_seq, d_cand, smul_smul]
          rw [mul_inv_cancel₀ (by linarith : ‖e (d_seq (φ N + 1))‖ ≠ 0), one_smul]]
      have huN_norm : ‖u_seq (φ N)‖ = 1 := mem_sphere_zero_iff_norm.mp (hu_mem (φ N))
      have hsq_lt : ‖e (d_cand - w)‖ ^ 2 < ‖e d_cand‖ ^ 2 := by
        rw [he_sub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < ‖e d_cand‖), huN_norm, hu_norm, inner_smul_left]
        simp only [conj_trivial]; nlinarith
      have hnorm_lt : ‖e (d_cand - w)‖ < ‖e d_cand‖ := by nlinarith [norm_nonneg (e (d_cand - w))]
      linarith
    obtain ⟨R, _, hR⟩ := hbnd
    let D_bdd : Set E := (D : Set E) ∩ (e ⁻¹' Metric.closedBall 0 R)
    let K₀ : Set E := (K + D_bdd) ∩ (L : Set E)
    refine ⟨K₀,
      (hK.add (isCompact_inter_preimage_closedBall (fg_isClosed hD) e R)).inter_right
        L.isClosed_of_finiteDimensional, Set.inter_subset_right, ?_⟩
    ext z; simp only [K₀, Set.mem_inter_iff, Set.mem_add, D_bdd]
    refine ⟨?_, fun ⟨x₀, ⟨⟨k, hk, d', ⟨hd', _⟩, hk_eq⟩, hx₀L⟩, d₀, hd₀, hz_eq⟩ ↦
      ⟨⟨k, hk, d' + d₀, D.add_mem hd' hd₀.1, by rw [← hz_eq, ← hk_eq]; abel⟩,
        by rw [← hz_eq]; exact L.add_mem hx₀L hd₀.2⟩⟩
    rintro ⟨⟨k, hk, d, hd, hz_eq⟩, hkdL⟩
    obtain ⟨d', hd', d₀, hd₀, hd_eq, hd'_norm⟩ := hR k hk d hd (hz_eq ▸ hkdL)
    refine ⟨k + d', ⟨⟨k, hk, d', ⟨hd', by simpa using hd'_norm⟩, rfl⟩, ?_⟩, d₀, hd₀,
      by rw [← hz_eq, hd_eq]; abel⟩
    rw [show k + d' = z - d₀ by rw [← hz_eq, hd_eq]; abel]; exact L.sub_mem hkdL hd₀.2

/-- A subset `F` of a real topological vector space is a *compact plus finitely generated pointed
cone set* if `F = K + (D : Set E)` for some compact set `K` and finitely generated pointed cone
`D`. -/
def IsCompactAddFGPointedCone (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : Set E) : Prop :=
  ∃ (K : Set E) (D : PointedCone ℝ E), IsCompact K ∧ D.FG ∧ F = K + (D : Set E)

/-- Definitional unfolding of `Optimization.IsCompactAddFGPointedCone`. -/
theorem isCompactAddFGPointedCone_def (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (F : Set E) :
    IsCompactAddFGPointedCone E F ↔
      ∃ (K : Set E) (D : PointedCone ℝ E), IsCompact K ∧ D.FG ∧ F = K + (D : Set E) := Iff.rfl

/-- Membership-style characterization of `Optimization.IsCompactAddFGPointedCone`. -/
@[simp, grind =]
theorem isCompactAddFGPointedCone_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {F : Set E} :
    IsCompactAddFGPointedCone E F ↔
      ∃ (K : Set E) (D : PointedCone ℝ E), IsCompact K ∧ D.FG ∧ F = K + (D : Set E) := Iff.rfl

private lemma fg_ofSubmodule_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (PointedCone.ofSubmodule (⊤ : Submodule ℝ E)).FG :=
  isConvexPolyhedron_fg (by simpa using submodule_isConvexPolyhedron (⊤ : Submodule ℝ E))

/-- The whole space `Set.univ` of a finite-dimensional real normed space is a compact plus finitely
generated pointed cone set. -/
theorem isCompactAddFGPointedCone_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsCompactAddFGPointedCone E Set.univ :=
  ⟨{0}, PointedCone.ofSubmodule (⊤ : Submodule ℝ E), isCompact_singleton,
    fg_ofSubmodule_top, by ext x; simp⟩

/-- **Stability under finite Cartesian products:** `F₁ ×ˢ F₂` is a compact plus finitely generated
pointed cone set whenever `F₁` and `F₂` are. -/
theorem IsCompactAddFGPointedCone.prod {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [TopologicalSpace E₁] [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    {F₁ : Set E₁} (h₁ : IsCompactAddFGPointedCone E₁ F₁)
    {F₂ : Set E₂} (h₂ : IsCompactAddFGPointedCone E₂ F₂) :
    IsCompactAddFGPointedCone (E₁ × E₂) (F₁ ×ˢ F₂) := by
  obtain ⟨K₁, D₁, hK₁, hD₁, rfl⟩ := h₁; obtain ⟨K₂, D₂, hK₂, hD₂, rfl⟩ := h₂
  refine ⟨K₁ ×ˢ K₂, Submodule.prod D₁ D₂, hK₁.prod hK₂, fg_prod hD₁ hD₂, ?_⟩
  ext ⟨x, y⟩; rw [coe_prod_pointedCone]
  simp only [Set.mem_prod, Set.mem_add, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
  exact ⟨fun ⟨⟨k₁, hk₁, d₁, hd₁, hx⟩, ⟨k₂, hk₂, d₂, hd₂, hy⟩⟩ ↦
      ⟨k₁, k₂, ⟨hk₁, hk₂⟩, d₁, d₂, ⟨hd₁, hd₂⟩, hx, hy⟩,
    fun ⟨k₁, k₂, ⟨hk₁, hk₂⟩, d₁, d₂, ⟨hd₁, hd₂⟩, hx, hy⟩ ↦
      ⟨⟨k₁, hk₁, d₁, hd₁, hx⟩, ⟨k₂, hk₂, d₂, hd₂, hy⟩⟩⟩

/-- **Stability under binary intersections:** `F₁ ∩ F₂` is a compact plus finitely generated
pointed cone set in a finite-dimensional real normed space whenever `F₁` and `F₂` are. -/
theorem IsCompactAddFGPointedCone.inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F₁ F₂ : Set E}
    (h₁ : IsCompactAddFGPointedCone E F₁) (h₂ : IsCompactAddFGPointedCone E F₂) :
    IsCompactAddFGPointedCone E (F₁ ∩ F₂) := by
  obtain ⟨K₁, D₁, hK₁, hD₁, rfl⟩ := h₁; obtain ⟨K₂, D₂, hK₂, hD₂, rfl⟩ := h₂
  let Δ : Submodule ℝ (E × E) := LinearMap.ker (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
  let D_prod : PointedCone ℝ (E × E) := Submodule.prod D₁ D₂
  obtain ⟨K₀, hK₀, _, hslice⟩ :=
    exists_isCompact_sub_inter_submodule_add_fg (hK₁.prod hK₂) (fg_prod hD₁ hD₂) Δ
  let fstC : (E × E) →L[ℝ] E := ContinuousLinearMap.fst ℝ E E
  refine ⟨fstC '' K₀, (D_prod ⊓ PointedCone.ofSubmodule Δ).map (LinearMap.fst ℝ E E),
    hK₀.image fstC.continuous, Submodule.FG.map _ (fg_inf_ofSubmodule (fg_prod hD₁ hD₂) Δ), ?_⟩
  have hinter_eq : (K₁ + (D₁ : Set E)) ∩ (K₂ + (D₂ : Set E)) =
      fstC '' (((K₁ ×ˢ K₂) + (D_prod : Set (E × E))) ∩ (Δ : Set (E × E))) := by
    ext x; rw [coe_prod_pointedCone]
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_add, Set.mem_prod, Prod.exists,
      Prod.mk_add_mk, Prod.mk.injEq, SetLike.mem_coe, Δ, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero, fstC, ContinuousLinearMap.coe_fst']
    refine ⟨fun ⟨⟨k₁, hk₁, d₁, hd₁, hx₁⟩, ⟨k₂, hk₂, d₂, hd₂, hx₂⟩⟩ ↦
      ⟨x, x, ⟨⟨k₁, k₂, ⟨hk₁, hk₂⟩, d₁, d₂, ⟨hd₁, hd₂⟩, hx₁, hx₂⟩, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨a, b, ⟨⟨k₁, k₂, ⟨hk₁, hk₂⟩, d₁, d₂, ⟨hd₁, hd₂⟩, ha, hb⟩, hab⟩, rfl⟩
    exact ⟨⟨k₁, hk₁, d₁, hd₁, ha⟩, ⟨k₂, hk₂, d₂, hd₂, hb.trans hab.symm⟩⟩
  rw [hinter_eq, hslice]; exact fst_image_add_pointedCone K₀ (D_prod ⊓ PointedCone.ofSubmodule Δ)

/-- **Stability under finite intersections:** `⋂ i ∈ s, F i` is a compact plus finitely generated
pointed cone set for every `Finset` `s`. -/
theorem IsCompactAddFGPointedCone.biInter {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset ι) {F : ι → Set E}
    (hF : ∀ i ∈ s, IsCompactAddFGPointedCone E (F i)) :
    IsCompactAddFGPointedCone E (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isCompactAddFGPointedCone_univ
  | @insert a s' _ha ih =>
    rw [show (⋂ i ∈ insert a s', F i) = F a ∩ (⋂ i ∈ s', F i) by ext x; simp]
    exact (hF a (Finset.mem_insert_self a s')).inter
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma affineMap_continuous_of_finiteDimensional {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (T : E₁ →ᵃ[ℝ] E₂) : Continuous T := by
  have heq : (T : E₁ → E₂) = fun x ↦ T.linear.toContinuousLinearMap x + T 0 := by
    ext x; have h := T.linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h; change T x = T.linear x + T 0; rw [h]; abel
  rw [heq]; exact T.linear.toContinuousLinearMap.continuous.add continuous_const

/-- **Stability under affine images:** `T '' F` is a compact plus finitely generated pointed cone
set for any affine map `T : E₁ →ᵃ[ℝ] E₂`. -/
theorem IsCompactAddFGPointedCone.image_affineMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : Set E₁} (hF : IsCompactAddFGPointedCone E₁ F) (T : E₁ →ᵃ[ℝ] E₂) :
    IsCompactAddFGPointedCone E₂ (T '' F) := by
  obtain ⟨K, D, hK, hD, rfl⟩ := hF
  refine ⟨T '' K, D.map T.linear, hK.image (affineMap_continuous_of_finiteDimensional T),
    Submodule.FG.map (T.linear.restrictScalars _) hD, ?_⟩
  ext y; simp only [Set.mem_image, Set.mem_add, PointedCone.coe_map]
  have hTkd : ∀ k d : E₁, T (k + d) = T k + T.linear d := fun k d ↦ by
    simpa [vadd_eq_add, add_comm] using T.map_vadd k d
  exact ⟨fun ⟨_, ⟨k, hk, d, hd, hkd⟩, hy⟩ ↦
      ⟨T k, ⟨k, hk, rfl⟩, T.linear d, ⟨d, hd, rfl⟩, by rw [← hy, ← hkd, hTkd]⟩,
    fun ⟨_, ⟨k, hk, rfl⟩, _, ⟨d, hd, rfl⟩, hy⟩ ↦ ⟨k + d, ⟨k, hk, d, hd, rfl⟩, by rw [hTkd, hy]⟩⟩

/-- **Stability under affine preimages:** `T ⁻¹' F` is a compact plus finitely generated pointed
cone set for any affine map `T : E₁ →ᵃ[ℝ] E₂` between finite-dimensional real normed spaces. -/
theorem IsCompactAddFGPointedCone.preimage_affineMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {F : Set E₂} (hF : IsCompactAddFGPointedCone E₂ F)
    (T : E₁ →ᵃ[ℝ] E₂) : IsCompactAddFGPointedCone E₁ (T ⁻¹' F) := by
  obtain ⟨K, D, hK, hD, rfl⟩ := hF
  let K₁ : Set E₂ := (id - fun _ : E₂ ↦ T 0) '' K
  let Γ : Submodule ℝ (E₁ × E₂) :=
    LinearMap.ker (T.linear.comp (LinearMap.fst ℝ E₁ E₂) - LinearMap.snd ℝ E₁ E₂)
  let D_prod : PointedCone ℝ (E₁ × E₂) :=
    Submodule.prod (PointedCone.ofSubmodule (⊤ : Submodule ℝ E₁)) D
  obtain ⟨K₀, hK₀, _, hslice⟩ := exists_isCompact_sub_inter_submodule_add_fg
    ((isCompact_singleton (x := (0 : E₁))).prod
      (hK.image (continuous_id.sub (continuous_const (y := T 0)))))
    (fg_prod fg_ofSubmodule_top hD) Γ
  let fstC : (E₁ × E₂) →L[ℝ] E₁ := ContinuousLinearMap.fst ℝ E₁ E₂
  refine ⟨fstC '' K₀, (D_prod ⊓ PointedCone.ofSubmodule Γ).map (LinearMap.fst ℝ E₁ E₂),
    hK₀.image fstC.continuous,
    Submodule.FG.map _ (fg_inf_ofSubmodule (fg_prod fg_ofSubmodule_top hD) Γ), ?_⟩
  have hpre_eq : T ⁻¹' (K + (D : Set E₂)) =
      fstC '' (((({0} : Set E₁) ×ˢ K₁) + (D_prod : Set (E₁ × E₂))) ∩ (Γ : Set (E₁ × E₂))) := by
    ext x; rw [coe_prod_pointedCone]
    have hTx : T x = T.linear x + T 0 := by
      have h := T.linear_apply_vsub x 0; simp only [vsub_eq_sub, sub_zero] at h; rw [h]; abel
    simp only [Set.mem_preimage, Set.mem_add, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_singleton_iff, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq, SetLike.mem_coe,
      Γ, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, sub_eq_zero, fstC, ContinuousLinearMap.coe_fst', K₁, Pi.sub_apply, id_eq]
    refine ⟨fun ⟨k, hk, d, hd, hTx_eq⟩ ↦ ⟨x, T.linear x, ⟨⟨0, k - T 0, ⟨rfl, ⟨k, hk, rfl⟩⟩, x, d,
        ⟨trivial, hd⟩, zero_add x, by rw [sub_add_eq_add_sub, hTx_eq, hTx, add_sub_cancel_right]⟩,
        rfl⟩, rfl⟩,
      fun ⟨_, _, ⟨⟨_, _, ⟨_, ⟨k, hk, rfl⟩⟩, _, d, ⟨_, hd⟩, _, hkv⟩, huv⟩, rfl⟩ ↦
        ⟨k, hk, d, hd, by rw [hTx, huv, ← hkv]; abel⟩⟩
  rw [hpre_eq, hslice]; exact fst_image_add_pointedCone K₀ (D_prod ⊓ PointedCone.ofSubmodule Γ)

end MotzkinSliceAndStability

/-! ### 5. Non-polyhedral Lorentz ice-cream cone sharpness witness -/

section NonpolyhedralSharpness

/-- **Sharpness witness for Kummer's theorem:** on the non-polyhedral $3$-dimensional Lorentz
ice-cream cone `PaperLib.Geometry.Convex.lorentzIceCreamCone`, the positive semidefinite operator
`G(x₀, x₁, x₂) = (0, -2(x₂ - x₁), 2(x₂ - x₁))` and linear vector `c = (-1, 0, 0)` satisfy
`0 ≤ ⟪x, G x⟫_ℝ` everywhere and `⟪x, G x⟫_ℝ = 0 → 0 ≤ ⟪c, x⟫_ℝ` on the cone, yet
`c ∉ quadConeDomain PaperLib.Geometry.Convex.lorentzIceCreamCone G` because `q_c` diverges to `-∞`
along `(t, t⁴, t⁴ + 1 / (2 t²))`. -/
theorem not_mem_quadConeDomain_lorentzIceCreamCone :
    let G : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun x ↦ WithLp.toLp 2 ![0, -2 * (x.ofLp 2 - x.ofLp 1), 2 * (x.ofLp 2 - x.ofLp 1)]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    G.IsSymmetric ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), 0 ≤ ⟪x, G x⟫_ℝ) ∧
      (∀ x ∈ PaperLib.Geometry.Convex.lorentzIceCreamCone, ⟪x, G x⟫_ℝ = 0 → 0 ≤ ⟪c, x⟫_ℝ) ∧
      c ∉ quadConeDomain PaperLib.Geometry.Convex.lorentzIceCreamCone G := by
  intro G c
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    change v.ofLp 0 * u.ofLp 0 + v.ofLp 1 * u.ofLp 1 + v.ofLp 2 * u.ofLp 2 = _; ring
  have hinner_G : ∀ x y : EuclideanSpace ℝ (Fin 3),
      ⟪x, G y⟫_ℝ = 2 * (x.ofLp 2 - x.ofLp 1) * (y.ofLp 2 - y.ofLp 1) :=
    fun x y ↦ by rw [hdot]; simp [G]; ring
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x hx hGx ↦ ?_, ?_⟩
  · change ⟪G x, y⟫_ℝ = ⟪x, G y⟫_ℝ
    rw [real_inner_comm y (G x), hinner_G y x, hinner_G x y]; ring
  · rw [hinner_G x x]; nlinarith [sq_nonneg (x.ofLp 2 - x.ofLp 1)]
  · rw [hinner_G x x] at hGx
    have hx12 : x.ofLp 2 = x.ofLp 1 := by nlinarith [sq_nonneg (x.ofLp 2 - x.ofLp 1)]
    have hx0 : x.ofLp 0 = 0 := by
      have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ x.ofLp 2 ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (PaperLib.Geometry.Convex.mem_lorentzIceCreamCone_iff.mp hx) 2)
      rw [hx12] at hsq; nlinarith [sq_nonneg (x.ofLp 0)]
    rw [hdot]; simp [c, hx0]
  · rintro ⟨γ, hγ⟩
    let t : ℝ := max 2 (|γ| + 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left 2 (|γ| + 2))
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![t, t ^ 4, t ^ 4 + 1 / (2 * t ^ 2)]
    have hx_mem :
        x ∈ (PaperLib.Geometry.Convex.lorentzIceCreamCone : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [SetLike.mem_coe, PaperLib.Geometry.Convex.mem_lorentzIceCreamCone_iff]
      have hsq_le : t ^ 2 + (t ^ 4) ^ 2 ≤ (t ^ 4 + 1 / (2 * t ^ 2)) ^ 2 := by
        have _ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_pos.ne'
        have hid : (t ^ 4 + 1 / (2 * t ^ 2)) ^ 2 = (t ^ 4) ^ 2 + t ^ 2 + 1 / (4 * t ^ 4) := by
          field_simp; ring
        linarith [show (0 : ℝ) ≤ 1 / (4 * t ^ 4) by positivity]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hbound : γ ≤ ⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, G x⟫_ℝ := hγ ⟨x, hx_mem, rfl⟩
    have hcx : ⟪c, x⟫_ℝ = -t := by rw [hdot]; simp [c, x]
    have hxGx : ⟪x, G x⟫_ℝ = 1 / (2 * t ^ 4) := by
      have hx1 : x.ofLp 1 = t ^ 4 := rfl
      have hx2 : x.ofLp 2 = t ^ 4 + 1 / (2 * t ^ 2) := rfl
      rw [hinner_G x x, hx1, hx2]
      have _ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_pos.ne'; field_simp; ring
    have hsmall : (1 / 2 : ℝ) * (1 / (2 * t ^ 4)) ≤ 1 := by
      have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ (le_trans (by norm_num) (le_max_left 2 (|γ| + 2)))
      have : 1 / (2 * t ^ 4) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    linarith [le_max_right (2 : ℝ) (|γ| + 2), neg_abs_le γ]

end NonpolyhedralSharpness

end Optimization

end
