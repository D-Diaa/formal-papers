module

public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import PaperLib.Optimization.IntegerProgramming.GraverEdges
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Active-Constraint Characterization of Polyhedral Cone Extreme Rays and Polyhedron Vertices

This module develops the active-constraint linear algebra of homogeneous polyhedral cones
$K(T) = \{v \in \mathbb{R}^X \mid T v \ge 0\}$, standard-form polyhedra
$\{x \in \mathbb{R}^n \mid A x = b,\; x \ge 0\}$, and positively weighted simplices
$\Delta(r) = \{w \in \mathbb{R}^n_{\ge 0} \mid \sum_i w_i r_i = 1\}$, following Dimitris Bertsimas
and John N. Tsitsiklis (1997), *Introduction to Linear Optimization* (Athena Scientific) and
R. Tyrrell Rockafellar (1970), *Convex Analysis* (Princeton University Press):

- **Homogeneous matrix cones (`PointedCone.ofMatrix`)**: kernel criterion for salience
  (`PointedCone.salient_ofMatrix_iff`), Minkowski–Weyl finite generation
  (`PointedCone.fg_ofMatrix`), Krein–Milman generation by a finite set of extremal ray generators
  (`PointedCone.exists_finset_extremalRayGens_ofMatrix`), finiteness of the set of extremal rays
  (`PointedCone.finite_extremalRays_ofMatrix`), and existence of extremal ray generators for
  nontrivial salient matrix cones (`PointedCone.exists_extremalRayGen_ofMatrix_of_ne_bot`).
- **Active constraints and extreme-ray kernel criterion**: `Matrix.activeConstraintSet`,
  `Matrix.activeSubmatrix`, `Matrix.activeKer`, and the rank-one active-kernel characterization
  `PointedCone.isExtremalRayGen_ofMatrix_iff_activeKer_eq_span` ($\ker(T_{I(v)}) = \mathbb{R} v$).
- **Standard-form polyhedron extreme points and weighted simplices**: column linear independence
  (`Matrix.linearIndependent_support_of_mem_extremePoints_standardPolyhedron`) and support
  cardinality bound (`Matrix.ncard_support_le_of_mem_extremePoints_standardPolyhedron`) on
  `Matrix.standardPolyhedron`, `Matrix.weightedSimplex`, extreme-point characterization
  `Matrix.mem_extremePoints_weightedSimplex_iff`, concave vertex attainment
  `Matrix.exists_min_weightedSimplex_of_concaveOn`, and two-dimensional witnesses.

## Main declarations

- `PointedCone.ofMatrix`, `PointedCone.salient_ofMatrix_iff`, `PointedCone.fg_ofMatrix`,
  `PointedCone.exists_finset_extremalRayGens_ofMatrix`, `PointedCone.finite_extremalRays_ofMatrix`,
  `PointedCone.exists_extremalRayGen_ofMatrix_of_ne_bot`.
- `Matrix.activeConstraintSet`, `Matrix.activeSubmatrix`, `Matrix.activeKer`,
  `PointedCone.isExtremalRayGen_ofMatrix_iff_activeKer_eq_span`.
- `Matrix.linearIndependent_support_of_mem_extremePoints_standardPolyhedron`,
  `Matrix.ncard_support_le_of_mem_extremePoints_standardPolyhedron`,
  `Matrix.weightedSimplex`, `Matrix.convex_weightedSimplex`,
  `Matrix.mem_extremePoints_weightedSimplex_iff`,
  `Matrix.exists_min_weightedSimplex_of_concaveOn`.
- `PointedCone.isExtremalRayGen_ofMatrix_one_fin_two`,
  `PointedCone.not_isExtremalRayGen_ofMatrix_one_fin_two_diag`,
  `Matrix.mem_extremePoints_weightedSimplex_fin_two`.

`\label{sec:polyhedral-cone-active-constraints}`; references: Dimitris Bertsimas and John N.
Tsitsiklis (1997), *Introduction to Linear Optimization*, Athena Scientific, Cor. 2.6, Prop. 2.16,
and Prop. 4.2; R. Tyrrell Rockafellar (1970), *Convex Analysis*, Princeton University Press,
Cor. 32.4.

- `\label{def:ac-h-polyhedral-cone}`: `PointedCone.ofMatrix`, `PointedCone.ofMatrix_def`,
  `PointedCone.mem_ofMatrix_iff`, `PointedCone.mem_ofMatrix_iff_forall`.
- `\label{prop:ac-salient-fg-extremal-rays}`: `PointedCone.salient_ofMatrix_iff`,
  `PointedCone.fg_ofMatrix`, `PointedCone.exists_finset_extremalRayGens_ofMatrix`,
  `PointedCone.finite_extremalRays_ofMatrix`,
  `PointedCone.exists_extremalRayGen_ofMatrix_of_ne_bot`.
- `\label{def:ac-active-constraints-kernel}`: `Matrix.activeConstraintSet`,
  `Matrix.activeConstraintSet_def`, `Matrix.mem_activeConstraintSet_iff`,
  `Matrix.activeSubmatrix`, `Matrix.activeSubmatrix_def`, `Matrix.activeSubmatrix_apply`,
  `Matrix.activeKer`, `Matrix.activeKer_def`, `Matrix.mem_activeKer_iff`,
  `Matrix.self_mem_activeKer`, `Matrix.span_singleton_le_activeKer`.
- `\label{thm:ac-extremal-ray-active-ker}`:
  `PointedCone.isExtremalRayGen_ofMatrix_iff_activeKer_eq_span`.
- `\label{thm:ac-standard-polyhedron-support-linindep}`:
  `Matrix.linearIndependent_support_of_mem_extremePoints_standardPolyhedron`,
  `Matrix.ncard_support_le_of_mem_extremePoints_standardPolyhedron`.
- `\label{def:ac-weighted-simplex}`: `Matrix.weightedSimplex`, `Matrix.weightedSimplex_def`,
  `Matrix.mem_weightedSimplex_iff`, `Matrix.convex_weightedSimplex`.
- `\label{thm:ac-weighted-simplex-extreme-concave}`:
  `Matrix.mem_extremePoints_weightedSimplex_iff`,
  `Matrix.exists_min_weightedSimplex_of_concaveOn`.
- `\label{prop:ac-fin-two-witnesses}`:
  `PointedCone.isExtremalRayGen_ofMatrix_one_fin_two`,
  `PointedCone.not_isExtremalRayGen_ofMatrix_one_fin_two_diag`,
  `Matrix.mem_extremePoints_weightedSimplex_fin_two`.
-/

public section

open scoped Matrix

/-! ### 1. Homogeneous matrix cones, salience, and finite extremal ray generation -/

namespace PointedCone

/-- The homogeneous polyhedral pointed cone `{v : X → ℝ | 0 ≤ T *ᵥ v}` cut out by a real matrix
`T : Matrix Y X ℝ`, realized as the preimage of `PointedCone.positive ℝ (Y → ℝ)` along
`T.mulVecLin`. -/
def ofMatrix {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) : PointedCone ℝ (X → ℝ) :=
  (PointedCone.positive ℝ (Y → ℝ)).comap T.mulVecLin

/-- Definitional unfolding of `PointedCone.ofMatrix`. -/
theorem ofMatrix_def {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) :
    ofMatrix T = (PointedCone.positive ℝ (Y → ℝ)).comap T.mulVecLin := by rfl

@[simp, grind =]
theorem mem_ofMatrix_iff {Y X : Type*} [Fintype X] {T : Matrix Y X ℝ} {v : X → ℝ} :
    v ∈ ofMatrix T ↔ 0 ≤ T *ᵥ v := by rfl

/-- Rowwise characterization of membership in `PointedCone.ofMatrix T`. -/
theorem mem_ofMatrix_iff_forall {Y X : Type*} [Fintype X] {T : Matrix Y X ℝ} {v : X → ℝ} :
    v ∈ ofMatrix T ↔ ∀ y : Y, 0 ≤ (T *ᵥ v) y := by
  rw [mem_ofMatrix_iff, Pi.le_def]
  rfl

/-- The homogeneous matrix cone `PointedCone.ofMatrix T` is salient if and only if `T` has trivial
kernel (`∀ v, T *ᵥ v = 0 → v = 0`); see Bertsimas and Tsitsiklis (1997),
*Introduction to Linear Optimization*. -/
theorem salient_ofMatrix_iff {Y X : Type*} [Fintype X] {T : Matrix Y X ℝ} :
    ((ofMatrix T : PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient ↔
      ∀ v : X → ℝ, T *ᵥ v = 0 → v = 0 := by
  refine ⟨fun hsal v hv0 ↦ ?_, fun hker v hv hne hnv ↦ ?_⟩
  · by_contra hv_ne
    have hv_mem : v ∈ ofMatrix T := mem_ofMatrix_iff.mpr hv0.symm.le
    have hnv_mem : -v ∈ ofMatrix T := by
      rw [mem_ofMatrix_iff, Matrix.mulVec_neg, hv0, neg_zero]
    exact hsal v hv_mem hv_ne hnv_mem
  · have hv' : 0 ≤ T *ᵥ v := mem_ofMatrix_iff.mp hv
    have hnv' : T *ᵥ v ≤ 0 := by
      have h1 : 0 ≤ T *ᵥ (-v) := mem_ofMatrix_iff.mp hnv
      rwa [Matrix.mulVec_neg, neg_nonneg] at h1
    exact hne (hker v (le_antisymm hnv' hv'))

/-- When both row and column index sets are finite, `PointedCone.ofMatrix T` is finitely generated
by Minkowski–Weyl duality (`PointedCone.fg_iff_dualFG`). -/
theorem fg_ofMatrix {Y X : Type*} [Finite Y] [Fintype X] (T : Matrix Y X ℝ) :
    (ofMatrix T).FG := by
  let p : Module.Dual ℝ (X → ℝ) →ₗ[ℝ] Module.Dual ℝ (X → ℝ) := LinearMap.id
  let s : Set (Module.Dual ℝ (X → ℝ)) :=
    Set.range fun y : Y ↦ (LinearMap.proj y).comp T.mulVecLin
  have hEq : ofMatrix T = PointedCone.dual p s := by
    ext v
    simp only [mem_ofMatrix_iff_forall, PointedCone.mem_dual, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, p, s, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.mulVecLin_apply]
  rw [hEq]
  exact PointedCone.fg_iff_dualFG.mpr (PointedCone.DualFG.dual_of_finite p (Set.finite_range _))

/-- Every salient homogeneous matrix cone with finite row and column index sets is the conic hull
of a finite set of its extremal ray generators. -/
theorem exists_finset_extremalRayGens_ofMatrix {Y X : Type*} [Finite Y] [Fintype X]
    {T : Matrix Y X ℝ}
    (hsal : ((ofMatrix T : PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient) :
    ∃ s : Finset (X → ℝ),
      (∀ v ∈ s, (ofMatrix T).IsExtremalRayGen v) ∧
        ofMatrix T = PointedCone.hull ℝ (s : Set (X → ℝ)) :=
  FG.eq_hull_extremalRayGens (fg_ofMatrix T) hsal

/-- A salient homogeneous matrix cone with finite row and column index sets has only finitely many
extremal rays. -/
theorem finite_extremalRays_ofMatrix {Y X : Type*} [Finite Y] [Fintype X] {T : Matrix Y X ℝ}
    (hsal : ((ofMatrix T : PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient) :
    {R : PointedCone ℝ (X → ℝ) | (ofMatrix T).IsExtremalRay R}.Finite := by
  obtain ⟨s, hgen, hC_eq⟩ := exists_finset_extremalRayGens_ofMatrix hsal
  refine (s.finite_toSet.image fun w : X → ℝ ↦ (ℝ ∙₊ w)).subset ?_
  rintro R ⟨v, rfl, hv⟩
  have hface_eq := hv.isFaceOf.eq_hull_inter_of_eq_hull hC_eq
  have hne : ((s : Set (X → ℝ)) ∩ (ℝ ∙₊ v)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hv_mem : v ∈ (ℝ ∙₊ v) := subset_hull (Set.mem_singleton v)
    rw [hface_eq, hemp] at hv_mem
    exact hv.ne_zero (by simpa using hv_mem)
  obtain ⟨w, hw_s, hw_ray⟩ := hne
  obtain ⟨c, hc_nn, rfl⟩ := mem_hull_singleton.mp hw_ray
  have hc_pos : 0 < c :=
    lt_of_le_of_ne hc_nn fun hc0 ↦ (hgen _ hw_s).ne_zero (by simp [← hc0])
  exact ⟨c • v, hw_s, hull_singleton_smul_of_pos hc_pos v⟩

/-- Every nonzero salient homogeneous matrix cone with finite row and column index sets admits at
least one extremal ray generator. -/
theorem exists_extremalRayGen_ofMatrix_of_ne_bot {Y X : Type*} [Finite Y] [Fintype X]
    {T : Matrix Y X ℝ}
    (hsal : ((ofMatrix T : PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient)
    (hne : ofMatrix T ≠ ⊥) :
    ∃ v : X → ℝ, (ofMatrix T).IsExtremalRayGen v := by
  obtain ⟨s, hgen, hC_eq⟩ := exists_finset_extremalRayGens_ofMatrix hsal
  have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hs0 ↦ by
    apply hne
    simpa [hs0] using hC_eq
  obtain ⟨v, hv⟩ := hs_ne
  exact ⟨v, hgen v hv⟩

end PointedCone

/-! ### 2. Active constraints and rank characterization of extreme directions -/

namespace Matrix

/-- The set `{y : Y | (T *ᵥ v) y = 0}` of row constraints of `T` that are active (tight) at `v`. -/
def activeConstraintSet {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) : Set Y :=
  {y : Y | (T *ᵥ v) y = 0}

/-- Definitional unfolding of `Matrix.activeConstraintSet`. -/
theorem activeConstraintSet_def {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) :
    T.activeConstraintSet v = {y : Y | (T *ᵥ v) y = 0} := by rfl

@[simp, grind =]
theorem mem_activeConstraintSet_iff {Y X : Type*} [Fintype X] {T : Matrix Y X ℝ} {v : X → ℝ}
    {y : Y} : y ∈ T.activeConstraintSet v ↔ (T *ᵥ v) y = 0 := by rfl

/-- The row submatrix of `T` restricted to `T.activeConstraintSet v`. -/
def activeSubmatrix {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) :
    Matrix (T.activeConstraintSet v) X ℝ :=
  T.submatrix Subtype.val id

/-- Definitional unfolding of `Matrix.activeSubmatrix`. -/
theorem activeSubmatrix_def {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) :
    T.activeSubmatrix v = T.submatrix Subtype.val id := by rfl

@[simp, grind =]
theorem activeSubmatrix_apply {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ)
    (y : T.activeConstraintSet v) (x : X) :
    T.activeSubmatrix v y x = T y.1 x := by rfl

/-- The kernel of `(T.activeSubmatrix v).mulVecLin`, consisting of vectors annihilated by every row
constraint of `T` active at `v`. -/
def activeKer {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) : Submodule ℝ (X → ℝ) :=
  LinearMap.ker (T.activeSubmatrix v).mulVecLin

/-- Definitional unfolding of `Matrix.activeKer`. -/
theorem activeKer_def {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) :
    T.activeKer v = LinearMap.ker (T.activeSubmatrix v).mulVecLin := by rfl

@[simp, grind =]
theorem mem_activeKer_iff {Y X : Type*} [Fintype X] {T : Matrix Y X ℝ} {v u : X → ℝ} :
    u ∈ T.activeKer v ↔ ∀ y ∈ T.activeConstraintSet v, (T *ᵥ u) y = 0 := by
  simp only [activeKer, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply,
    Subtype.forall, mulVec, dotProduct, activeSubmatrix_apply]

/-- Every vector `v` lies in its own active kernel `T.activeKer v`. -/
theorem self_mem_activeKer {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) :
    v ∈ T.activeKer v :=
  mem_activeKer_iff.mpr fun _ hy ↦ hy

/-- The line `ℝ ∙ v` spanned by `v` is contained in `T.activeKer v`. -/
theorem span_singleton_le_activeKer {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ) (v : X → ℝ) :
    (ℝ ∙ v) ≤ T.activeKer v :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (T.self_mem_activeKer v))

end Matrix

namespace PointedCone

private lemma exists_pos_step_mem_ofMatrix {Y X : Type*} [Finite Y] [Fintype X]
    {T : Matrix Y X ℝ} {v d : X → ℝ} (hv : v ∈ ofMatrix T) (hd : d ∈ T.activeKer v) :
    ∃ δ : ℝ, 0 < δ ∧ v + δ • d ∈ ofMatrix T ∧ v - δ • d ∈ ofMatrix T := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let I : Finset Y := Finset.univ.filter fun y : Y ↦ (T *ᵥ v) y ≠ 0
  have hI_pos : ∀ y ∈ I, 0 < (T *ᵥ v) y := fun y hy ↦
    lt_of_le_of_ne (mem_ofMatrix_iff_forall.mp hv y) ((Finset.mem_filter.mp hy).2).symm
  by_cases hI : I.Nonempty
  · let δ : ℝ := I.inf' hI (fun y ↦ (T *ᵥ v) y / (1 + |(T *ᵥ d) y|))
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff hI).mpr fun y hy ↦ div_pos (hI_pos y hy) (by positivity)
    have hδ_bound : ∀ y ∈ I, δ * |(T *ᵥ d) y| ≤ (T *ᵥ v) y := fun y hy ↦ by
      have hle : δ ≤ (T *ᵥ v) y / (1 + |(T *ᵥ d) y|) :=
        Finset.inf'_le (fun z ↦ (T *ᵥ v) z / (1 + |(T *ᵥ d) z|)) hy
      have hden : (0 : ℝ) < 1 + |(T *ᵥ d) y| := by positivity
      calc
        δ * |(T *ᵥ d) y| ≤ δ * (1 + |(T *ᵥ d) y|) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ ≤ (T *ᵥ v) y := (le_div_iff₀ hden).mp hle
    refine ⟨δ, hδ_pos, mem_ofMatrix_iff_forall.mpr fun y ↦ ?_,
      mem_ofMatrix_iff_forall.mpr fun y ↦ ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy0 : (T *ᵥ v) y = 0
      · rw [hy0, Matrix.mem_activeKer_iff.mp hd y hy0, mul_zero, add_zero]
      · have hb := hδ_bound y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩)
        have hneg : -|(T *ᵥ d) y| ≤ (T *ᵥ d) y := neg_abs_le _
        nlinarith
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy0 : (T *ᵥ v) y = 0
      · rw [hy0, Matrix.mem_activeKer_iff.mp hd y hy0, mul_zero, sub_zero]
      · have hb := hδ_bound y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩)
        have hle_abs : (T *ᵥ d) y ≤ |(T *ᵥ d) y| := le_abs_self _
        nlinarith
  · refine ⟨1, one_pos, mem_ofMatrix_iff_forall.mpr fun y ↦ ?_,
      mem_ofMatrix_iff_forall.mpr fun y ↦ ?_⟩
    · have hy0 : (T *ᵥ v) y = 0 := by
        by_contra hne
        exact hI ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
      rw [one_smul, Matrix.mulVec_add, Pi.add_apply, hy0, Matrix.mem_activeKer_iff.mp hd y hy0,
        add_zero]
    · have hy0 : (T *ᵥ v) y = 0 := by
        by_contra hne
        exact hI ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
      rw [one_smul, Matrix.mulVec_sub, Pi.sub_apply, hy0, Matrix.mem_activeKer_iff.mp hd y hy0,
        sub_zero]

/-- **Active-kernel characterization of extremal ray generators.** Let `T : Matrix Y X ℝ` define a
salient cone `PointedCone.ofMatrix T`, and let `v ∈ PointedCone.ofMatrix T` be nonzero. Then `v`
is an extremal ray generator of `PointedCone.ofMatrix T` if and only if `T.activeKer v = ℝ ∙ v`;
see Bertsimas and Tsitsiklis (1997), *Introduction to Linear Optimization*. -/
theorem isExtremalRayGen_ofMatrix_iff_activeKer_eq_span {Y X : Type*} [Finite Y] [Fintype X]
    {T : Matrix Y X ℝ}
    (hsal : ((ofMatrix T : PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient)
    {v : X → ℝ} (hv_mem : v ∈ ofMatrix T) (hv_ne : v ≠ 0) :
    (ofMatrix T).IsExtremalRayGen v ↔ T.activeKer v = (ℝ ∙ v) := by
  refine ⟨fun hv ↦ le_antisymm (fun d hd ↦ ?_) (T.span_singleton_le_activeKer v), fun hker ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, h_add, h_sub⟩ := exists_pos_step_mem_ofMatrix hv_mem hd
    have hsum_mem : (1 : ℝ) • (v + δ • d) + (v - δ • d) ∈ (ℝ ∙₊ v) := by
      rw [one_smul, show (v + δ • d) + (v - δ • d) = (2 : ℝ) • v by ext x; simp; ring]
      exact mem_hull_singleton.mpr ⟨2, by norm_num, rfl⟩
    have hmem_span : v + δ • d ∈ (ℝ ∙ v) :=
      hull_le_span ℝ {v} (hv.isFaceOf.mem_of_smul_add_mem h_add h_sub one_pos hsum_mem)
    have hδd : δ • d ∈ (ℝ ∙ v) := by
      simpa only [add_sub_cancel_left] using
        Submodule.sub_mem (ℝ ∙ v) hmem_span (Submodule.mem_span_singleton_self v)
    simpa [inv_smul_smul₀ hδ_pos.ne'] using Submodule.smul_mem (ℝ ∙ v) δ⁻¹ hδd
  · refine ⟨hv_ne, ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem),
      fun {x w a} hx hw ha hsum ↦ ?_⟩⟩
    obtain ⟨c, _, hc_eq⟩ := mem_hull_singleton.mp hsum
    have hx_ker : x ∈ T.activeKer v := Matrix.mem_activeKer_iff.mpr fun y hy ↦ by
      have hrow : a * (T *ᵥ x) y + (T *ᵥ w) y = 0 := by
        have hcongr := congrFun (congrArg (T *ᵥ ·) hc_eq) y
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mem_activeConstraintSet_iff.mp hy, mul_zero] at hcongr
        exact hcongr.symm
      have hx_nn := mem_ofMatrix_iff_forall.mp hx y
      have hw_nn := mem_ofMatrix_iff_forall.mp hw y
      have hax0 : a * (T *ᵥ x) y = 0 := by nlinarith
      exact (mul_eq_zero.mp hax0).resolve_left ha.ne'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hker ▸ hx_ker)
    have hr_nn : 0 ≤ r := by
      by_contra hr_neg
      push Not at hr_neg
      have hneg_pos : 0 < -r := neg_pos.mpr hr_neg
      have hnv : -v ∈ ofMatrix T := by
        have hsmul := (ofMatrix T).smul_mem (inv_nonneg.mpr hneg_pos.le) hx
        have heq : (-r)⁻¹ • (r • v) = -v := by
          rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hr_neg.ne, neg_one_smul]
        rwa [heq] at hsmul
      exact hsal v hv_mem hv_ne hnv
    exact mem_hull_singleton.mpr ⟨r, hr_nn, rfl⟩

end PointedCone

/-! ### 3. Standard-form polyhedron extreme points and positively weighted simplices -/

namespace Matrix

/-- At any extreme point `x` of `A.standardPolyhedron b = {z : n → ℝ | A *ᵥ z = b ∧ 0 ≤ z}`, the
columns of `A` indexed by `Function.support x` are `ℝ`-linearly independent; see Bertsimas and
Tsitsiklis (1997), *Introduction to Linear Optimization*. -/
theorem linearIndependent_support_of_mem_extremePoints_standardPolyhedron
    {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ (A.standardPolyhedron b).extremePoints ℝ) :
    LinearIndependent ℝ (fun j : Function.support x ↦ fun i : m ↦ A i j.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  obtain ⟨hx_eq, hx_nn⟩ := mem_standardPolyhedron_iff.mp hx.1
  let d : n → ℝ := fun k ↦ if hk : k ∈ Function.support x then c ⟨k, hk⟩ else 0
  have hd_sub : ∀ j : Function.support x, d j.1 = c j := fun j ↦ by
    dsimp only [d]; split_ifs with h
    · rfl
    · exact absurd j.2 h
  have hd_out : ∀ k : n, k ∉ Function.support x → d k = 0 := fun k hk ↦ by
    dsimp only [d]; split_ifs; rfl
  have hAd : A *ᵥ d = 0 := by
    ext i
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hsub_sum : ∑ j : Function.support x, A i j.1 * d j.1 =
        ∑ k ∈ Finset.univ.filter (· ∈ Function.support x), A i k * d k := by
      simpa using (Finset.sum_subtype (Finset.univ.filter (· ∈ Function.support x))
        (fun _ ↦ by simp) (fun k ↦ A i k * d k)).symm
    calc
      (A *ᵥ d) i = ∑ k : n, A i k * d k := rfl
      _ = ∑ k ∈ Finset.univ.filter (· ∈ Function.support x), A i k * d k := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        have hk_not : k ∉ Function.support x := fun hmem ↦
          hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩)
        rw [hd_out k hk_not, mul_zero]
      _ = ∑ j : Function.support x, A i j.1 * d j.1 := hsub_sum.symm
      _ = ∑ j : Function.support x, c j * A i j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hd_sub j, mul_comm]
      _ = 0 := hi
  have hx_pos : ∀ j : Function.support x, 0 < x j.1 := fun j ↦
    lt_of_le_of_ne (hx_nn j.1) (Function.mem_support.mp j.2).symm
  let δ : ℝ :=
    Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ (fun j : Function.support x ↦ x j.1 / (1 + |c j|))
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ div_pos (hx_pos j) (by positivity)
  have hδ_le : ∀ k : n, δ * |d k| ≤ x k := fun k ↦ by
    by_cases hk : k ∈ Function.support x
    · have hle : δ ≤ x k / (1 + |c ⟨k, hk⟩|) :=
        Finset.inf'_le (fun j : Function.support x ↦ x j.1 / (1 + |c j|))
          (Finset.mem_univ ⟨k, hk⟩)
      have hden : (0 : ℝ) < 1 + |c ⟨k, hk⟩| := by positivity
      rw [hd_sub ⟨k, hk⟩]
      calc
        δ * |c ⟨k, hk⟩| ≤ δ * (1 + |c ⟨k, hk⟩|) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ ≤ x k := (le_div_iff₀ hden).mp hle
    · rw [hd_out k hk, Function.notMem_support.mp hk, abs_zero, mul_zero]
  have hy₁ : x - δ • d ∈ A.standardPolyhedron b := mem_standardPolyhedron_iff.mpr
    ⟨by rw [mulVec_sub, mulVec_smul, hx_eq, hAd, smul_zero, sub_zero], fun k ↦ by
      have hb := hδ_le k; have h1 : d k ≤ |d k| := le_abs_self (d k)
      change 0 ≤ x k - δ * d k; nlinarith⟩
  have hy₂ : x + δ • d ∈ A.standardPolyhedron b := mem_standardPolyhedron_iff.mpr
    ⟨by rw [mulVec_add, mulVec_smul, hx_eq, hAd, smul_zero, add_zero], fun k ↦ by
      have hb := hδ_le k; have h1 : -|d k| ≤ d k := neg_abs_le (d k)
      change 0 ≤ x k + δ * d k; nlinarith⟩
  have hx_seg : x ∈ openSegment ℝ (x - δ • d) (x + δ • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext k; simp; ring⟩
  have heq := hx.2 hy₁ hy₂ hx_seg
  have hd0 : d j₀.1 = 0 := by
    have hcongr := congrFun heq j₀.1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcongr
    have hmul : δ * d j₀.1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hδ_pos.ne'
  rw [hd_sub j₀] at hd0
  exact hj₀ hd0

/-- At any extreme point `x` of `A.standardPolyhedron b` with finite row and column index sets, the
support cardinality `(Function.support x).ncard` is at most `Fintype.card m`. -/
theorem ncard_support_le_of_mem_extremePoints_standardPolyhedron
    {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ (A.standardPolyhedron b).extremePoints ℝ) :
    (Function.support x).ncard ≤ Fintype.card m := by
  classical
  have hli := linearIndependent_support_of_mem_extremePoints_standardPolyhedron hx
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hcard
  simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hcard

/-- The weighted simplex `{w : n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i : n, w i * r i = 1}`. -/
def weightedSimplex {n : Type*} [Fintype n] (r : n → ℝ) : Set (n → ℝ) :=
  {w : n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i : n, w i * r i = 1}

/-- Definitional unfolding of `Matrix.weightedSimplex`. -/
theorem weightedSimplex_def {n : Type*} [Fintype n] (r : n → ℝ) :
    weightedSimplex r = {w : n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i : n, w i * r i = 1} := by rfl

@[simp, grind =]
theorem mem_weightedSimplex_iff {n : Type*} [Fintype n] {r w : n → ℝ} :
    w ∈ weightedSimplex r ↔ (∀ i, 0 ≤ w i) ∧ ∑ i : n, w i * r i = 1 := by rfl

/-- Every weighted simplex `Matrix.weightedSimplex r` is convex over `ℝ`. -/
theorem convex_weightedSimplex {n : Type*} [Fintype n] (r : n → ℝ) :
    Convex ℝ (weightedSimplex r) := fun x hx y hy a b ha hb hab ↦ by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  have hlin : ∑ i : n, (a • x + b • y) i * r i =
      a * (∑ i : n, x i * r i) + b * (∑ i : n, y i * r i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [hlin, hx.2, hy.2, mul_one, mul_one, hab]

private lemma single_one_div_mem_weightedSimplex {n : Type*} [Fintype n] [DecidableEq n]
    {r : n → ℝ} (hr : ∀ i, 0 < r i) (i : n) :
    Pi.single i (1 / r i) ∈ weightedSimplex r := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; simp [(hr j).le]
    · simp [Pi.single_eq_of_ne hji]
  · rw [Fintype.sum_eq_single i (fun j hji ↦ by simp [Pi.single_eq_of_ne hji])]
    rw [Pi.single_eq_same, one_div_mul_cancel (hr i).ne']

/-- When `∀ i, 0 < r i`, the extreme points of `Matrix.weightedSimplex r` are precisely the scaled
coordinate basis vectors `Pi.single i (1 / r i)`. -/
theorem mem_extremePoints_weightedSimplex_iff {n : Type*} [Fintype n] [DecidableEq n]
    {r : n → ℝ} (hr : ∀ i, 0 < r i) {w : n → ℝ} :
    w ∈ (Matrix.weightedSimplex r).extremePoints ℝ ↔ ∃ i : n, w = Pi.single i (1 / r i) := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hEq : weightedSimplex r =
        (Matrix.of fun (_ : Unit) (j : n) ↦ r j).standardPolyhedron (fun _ ↦ 1) := by
      ext z
      simp only [mem_weightedSimplex_iff, mem_standardPolyhedron_iff, funext_iff, Unique.forall_iff,
        mulVec, dotProduct, of_apply, Pi.le_def, Pi.zero_apply, mul_comm (r _), and_comm]
    have hncard := ncard_support_le_of_mem_extremePoints_standardPolyhedron (hEq ▸ hw)
    rw [Fintype.card_unit] at hncard
    obtain ⟨hw_nn, hw_sum⟩ := mem_weightedSimplex_iff.mp hw.1
    obtain ⟨i, hi⟩ : ∃ i : n, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hw_sum
    have hzero : ∀ j : n, j ≠ i → w j = 0 := fun j hji ↦ by
      by_contra hj
      have hpair : ({i, j} : Set n) ⊆ Function.support w := by
        intro k hk
        rcases Set.mem_insert_iff.mp hk with rfl | hk'
        · exact hi
        · rw [Set.mem_singleton_iff.mp hk']; exact hj
      have h2 : 2 ≤ (Function.support w).ncard := by
        calc
          2 = ({i, j} : Set n).ncard := (Set.ncard_pair hji.symm).symm
          _ ≤ (Function.support w).ncard := Set.ncard_le_ncard hpair (Set.toFinite _)
      omega
    have hwi : w i = 1 / r i := by
      rw [Fintype.sum_eq_single i (fun j hji ↦ by simp [hzero j hji])] at hw_sum
      exact eq_one_div_of_mul_eq_one_left hw_sum
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hwi]
    · simp [hzero j hji, Pi.single_eq_of_ne hji]
  · rintro ⟨i, rfl⟩
    refine mem_extremePoints_iff_left.mpr ⟨single_one_div_mem_weightedSimplex hr i,
      fun x hx y hy hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, _, hab_eq⟩ := hseg
    have hx_zero : ∀ j : n, j ≠ i → x j = 0 := fun j hji ↦ by
      have hj := congrFun hab_eq j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hji] at hj
      have hx_nn := hx.1 j; have hy_nn := hy.1 j
      have hax0 : a * x j = 0 := by nlinarith
      exact (mul_eq_zero.mp hax0).resolve_left ha.ne'
    have hxi : x i = 1 / r i := by
      have hsum := hx.2
      rw [Fintype.sum_eq_single i (fun j hji ↦ by simp [hx_zero j hji])] at hsum
      exact eq_one_div_of_mul_eq_one_left hsum
    ext j
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp [hx_zero j hji, Pi.single_eq_of_ne hji]

/-- **Concave minimum attainment at a vertex of a positively weighted simplex.** Every function `f`
concave on `Matrix.weightedSimplex r` (with `n` nonempty and finite and `∀ i, 0 < r i`) attains its
minimum over `Matrix.weightedSimplex r` at one of the vertices `Pi.single i (1 / r i)`; compare
Rockafellar (1970), *Convex Analysis*. -/
theorem exists_min_weightedSimplex_of_concaveOn {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {r : n → ℝ} (hr : ∀ i, 0 < r i) {f : (n → ℝ) → ℝ}
    (hf : ConcaveOn ℝ (Matrix.weightedSimplex r) f) :
    ∃ i : n, Pi.single i (1 / r i) ∈ Matrix.weightedSimplex r ∧
      ∀ w ∈ Matrix.weightedSimplex r, f (Pi.single i (1 / r i)) ≤ f w := by
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : n ↦ f (Pi.single i (1 / r i))) Finset.univ_nonempty
  refine ⟨i₀, single_one_div_mem_weightedSimplex hr i₀, fun w hw ↦ ?_⟩
  have hw_decomp : ∑ i ∈ Finset.univ, (w i * r i) • Pi.single i (1 / r i) = w := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_assoc,
      mul_one_div_cancel (hr j).ne', mul_one]
  have hjensen := hf.le_map_sum
    (fun i _ ↦ mul_nonneg (hw.1 i) (hr i).le) hw.2
    (fun i _ ↦ single_one_div_mem_weightedSimplex hr i)
  rw [hw_decomp] at hjensen
  have hmin_le : f (Pi.single i₀ (1 / r i₀)) ≤
      ∑ i ∈ Finset.univ, (w i * r i) • f (Pi.single i (1 / r i)) := by
    calc
      f (Pi.single i₀ (1 / r i₀))
        = (∑ i ∈ Finset.univ, w i * r i) * f (Pi.single i₀ (1 / r i₀)) := by
            rw [hw.2, one_mul]
      _ = ∑ i ∈ Finset.univ, (w i * r i) * f (Pi.single i₀ (1 / r i₀)) := Finset.sum_mul ..
      _ ≤ ∑ i ∈ Finset.univ, (w i * r i) • f (Pi.single i (1 / r i)) :=
            Finset.sum_le_sum fun i hi ↦ by
              rw [smul_eq_mul]
              exact mul_le_mul_of_nonneg_left (hi₀_min i hi) (mul_nonneg (hw.1 i) (hr i).le)
  exact hmin_le.trans hjensen

end Matrix

/-! ### 4. Concrete two-dimensional witnesses -/

namespace PointedCone

/-- In `Fin 2 → ℝ`, the first coordinate vector `![1, 0]` is an extremal ray generator of the
nonnegative quadrant `PointedCone.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem isExtremalRayGen_ofMatrix_one_fin_two :
    (ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsExtremalRayGen ![1, 0] := by
  have hsal :
      ((ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) : PointedCone ℝ (Fin 2 → ℝ)) :
        ConvexCone ℝ (Fin 2 → ℝ)).Salient :=
    salient_ofMatrix_iff.mpr fun v hv ↦ by simpa using hv
  have hv_mem : (![1, 0] : Fin 2 → ℝ) ∈ ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mem_ofMatrix_iff_forall]
    intro i; fin_cases i <;> simp
  have hv_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  rw [isExtremalRayGen_ofMatrix_iff_activeKer_eq_span hsal hv_mem hv_ne]
  refine le_antisymm (fun u hu ↦ ?_) ((1 : Matrix (Fin 2) (Fin 2) ℝ).span_singleton_le_activeKer _)
  have hu1 : u 1 = 0 := by
    have h1 := Matrix.mem_activeKer_iff.mp hu 1 (by simp)
    simpa using h1
  refine Submodule.mem_span_singleton.mpr ⟨u 0, ?_⟩
  ext i; fin_cases i <;> simp [hu1]

/-- In `Fin 2 → ℝ`, the interior diagonal vector `![1, 1]` is not an extremal ray generator of
`PointedCone.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem not_isExtremalRayGen_ofMatrix_one_fin_two_diag :
    ¬ (ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsExtremalRayGen ![1, 1] := by
  have hsal :
      ((ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) : PointedCone ℝ (Fin 2 → ℝ)) :
        ConvexCone ℝ (Fin 2 → ℝ)).Salient :=
    salient_ofMatrix_iff.mpr fun v hv ↦ by simpa using hv
  have hv_mem : (![1, 1] : Fin 2 → ℝ) ∈ ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mem_ofMatrix_iff_forall]
    intro i; fin_cases i <;> simp
  have hv_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  rw [isExtremalRayGen_ofMatrix_iff_activeKer_eq_span hsal hv_mem hv_ne]
  intro hEq
  have he0_ker : (![1, 0] : Fin 2 → ℝ) ∈
      (1 : Matrix (Fin 2) (Fin 2) ℝ).activeKer ![1, 1] := by
    rw [Matrix.mem_activeKer_iff]
    intro i hi
    fin_cases i <;> simp at hi
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hEq ▸ he0_ker)
  have h0 := congrFun hr 0; have h1 := congrFun hr 1
  simp at h0 h1; linarith

end PointedCone

namespace Matrix

/-- Positive and negative extreme-point witnesses for `Matrix.weightedSimplex ![2, 3]` in
`Fin 2 → ℝ`: `![1 / 2, 0]` is an extreme point whereas `![1 / 4, 1 / 6]` is not. -/
theorem mem_extremePoints_weightedSimplex_fin_two :
    (![(1 / 2 : ℝ), 0] : Fin 2 → ℝ) ∈ (weightedSimplex (![2, 3] : Fin 2 → ℝ)).extremePoints ℝ ∧
      ¬ (![(1 / 4 : ℝ), 1 / 6] : Fin 2 → ℝ) ∈
        (weightedSimplex (![2, 3] : Fin 2 → ℝ)).extremePoints ℝ := by
  have hr : ∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  refine ⟨(mem_extremePoints_weightedSimplex_iff hr).mpr ⟨0, ?_⟩, fun hmem ↦ ?_⟩
  · ext i; fin_cases i <;> norm_num
  · obtain ⟨i, hi⟩ := (mem_extremePoints_weightedSimplex_iff hr).mp hmem
    fin_cases i
    · have h1 := congrFun hi 1; norm_num at h1
    · have h0 := congrFun hi 0; norm_num at h0

end Matrix
