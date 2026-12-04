module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian

import PaperLib.Analysis.ODE.Observability
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Polyhedral General Position and the Pontryagin–Fattorini Bang-Bang Theorem

Polyhedral edge characterization, Pontryagin's general position condition for compact convex
polyhedra and hyperrectangles, and the Pontryagin–Fattorini bang-bang and finite-switchings
theorem for linear time-optimal control in $\mathbb{R}^m$.

## Main declarations

- `PaperLib.Convex.isFace_isMaxOn_of_isCompactPolyhedron`,
  `PaperLib.Convex.IsFace.exists_isEdge_subset`,
  `PaperLib.Convex.existsUnique_extremePoint_isMaxOn_of_isCompactPolyhedron`: polyhedral edge
  existence in non-singleton faces and unique extreme-point maximization.
- `PaperLib.Convex.isCompactPolyhedron_box`, `PaperLib.Convex.mem_extremePoints_box_iff`,
  `PaperLib.Convex.exists_isEdge_mem_vectorSpan_box_iff`: hyperrectangle polyhedrality, extreme
  points, and coordinate-axis edge classification.
- `PaperLib.Matrix.IsInGeneralPosition`, `PaperLib.Matrix.isInGeneralPosition_def`,
  `PaperLib.Matrix.isInGeneralPosition_iff`, `PaperLib.Matrix.isInGeneralPosition_neg_left_iff`,
  `PaperLib.Matrix.isInGeneralPosition_box_iff`,
  `PaperLib.Matrix.isInGeneralPosition_box_of_diagonal_injective`,
  `PaperLib.Matrix.isInGeneralPosition_box_of_diagonal_strictMono`: general position and
  Vandermonde.
- `PaperLib.Matrix.HasFiniteVertexSwitchingsOn`,
  `PaperLib.Matrix.hasFiniteVertexSwitchingsOn_def`,
  `PaperLib.Matrix.hasFiniteVertexSwitchingsOn_iff`,
  `PaperLib.Matrix.HasFiniteVertexSwitchingsOn.ae_mem_extremePoints`,
  `PaperLib.Matrix.HasFiniteVertexSwitchingsOn.exists_strictMono`: piecewise-constant vertex
  controls.
- `PaperLib.Matrix.timeOptimal_hasFiniteVertexSwitchingsOn_of_isInGeneralPosition`,
  `PaperLib.Matrix.timeOptimal_neg_hasFiniteVertexSwitchingsOn_of_isInGeneralPosition`,
  `PaperLib.Matrix.timeOptimal_box_bang_bang_of_isInGeneralPosition`,
  `PaperLib.Matrix.timeOptimal_neg_box_bang_bang_of_isInGeneralPosition`: Pontryagin–Fattorini
  theorems.
- `PaperLib.Matrix.not_isInGeneralPosition_fin_two_diagonal_one`,
  `PaperLib.Matrix.exists_timeOptimal_not_bang_bang_of_not_isInGeneralPosition`: `Fin 2` witnesses.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator

/-! ### Polyhedral edges, vertex maximizers, and hyperrectangle edge classification -/

namespace PaperLib.Convex

open _root_.Convex

/-- For any `φ : StrongDual ℝ E` on a compact convex polyhedron `V`, `{u ∈ V | ∀ w ∈ V, φ w ≤ φ u}`
is a nonempty face of `V`. -/
theorem isFace_isMaxOn_of_isCompactPolyhedron {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} (hV : IsCompactPolyhedron V) (φ : StrongDual ℝ E) :
    IsFace V {u ∈ V | ∀ w ∈ V, φ w ≤ φ u} ∧ {u ∈ V | ∀ w ∈ V, φ w ≤ φ u}.Nonempty := by
  obtain ⟨u₀, hu₀V, hu₀max⟩ := hV.isCompact.exists_isMaxOn hV.nonempty φ.continuous.continuousOn
  exact ⟨isFace_iff.mpr fun _ ↦ ⟨φ, rfl⟩, ⟨u₀, hu₀V, fun w hw ↦ hu₀max hw⟩⟩

section PolyhedralEdges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every non-singleton face `F` of a compact convex polyhedron `V` contains an edge `G` of `V`.
-/
theorem IsFace.exists_isEdge_subset {V F : Set E} (hV : IsCompactPolyhedron V) (hF : IsFace V F)
    (hF_nontriv : ∃ x ∈ F, ∃ y ∈ F, x ≠ y) : ∃ G : Set E, G ⊆ F ∧ IsEdge V G := by
  have hVpoly := (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hV).2
  have hFpoly := hVpoly.of_isFace hF; obtain ⟨x, hxF, y, hyF, hxy⟩ := hF_nontriv
  obtain ⟨x₀, hx₀⟩ := (hF.isCompact hV.isCompact).extremePoints_nonempty ⟨x, hxF⟩
  have h0face : IsKFace F 0 {x₀} := by
    rw [isKFace_iff]; refine ⟨?_, singleton_nonempty x₀, affineDim_singleton x₀⟩
    rw [← (minimalFace_eq_singleton_iff hFpoly (extremePoints_subset hx₀)).mpr hx₀]
    exact isFace_minimalFace hFpoly (extremePoints_subset hx₀)
  have hdim_pos : 0 < affineDim F :=
    Nat.pos_of_ne_zero fun h0 ↦ hxy ((affineDim_eq_zero_iff_subsingleton.mp h0) hxF hyF)
  obtain ⟨G, -, hG⟩ := exists_isKFace_succ_of_isKFace hFpoly h0face hdim_pos
  rw [isKFace_iff] at hG; exact ⟨G, hG.1.subset, isEdge_iff.mpr ⟨hF.trans hVpoly hG.1, hG.2⟩⟩

/-- If `φ : StrongDual ℝ E` never vanishes on nonzero edge directions of a compact convex
polyhedron `V`, then `φ` attains its maximum on `V` at a unique point `vStar ∈ V.extremePoints ℝ`.
-/
theorem existsUnique_extremePoint_isMaxOn_of_isCompactPolyhedron {V : Set E}
    (hV : IsCompactPolyhedron V) (φ : StrongDual ℝ E)
    (hEdge : ∀ G : Set E, IsEdge V G → ∀ v ∈ vectorSpan ℝ G, v ≠ 0 → φ v ≠ 0) :
    ∃ vStar ∈ V.extremePoints ℝ, {u ∈ V | ∀ w ∈ V, φ w ≤ φ u} = {vStar} := by
  obtain ⟨hF, vStar, hvStar⟩ := isFace_isMaxOn_of_isCompactPolyhedron hV φ
  have hsub : {u ∈ V | ∀ w ∈ V, φ w ≤ φ u}.Subsingleton := by
    by_contra hnsub; rw [Set.not_subsingleton_iff] at hnsub
    obtain ⟨G, hGF, hG⟩ := IsFace.exists_isEdge_subset hV hF hnsub
    have hdimG : Module.finrank ℝ (vectorSpan ℝ G) = 1 := by
      rw [← affineDim_def]; exact (isEdge_iff.mp hG).2.2
    obtain ⟨v, hvG, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot : vectorSpan ℝ G = ⊥ ↦ by rw [hbot, finrank_bot] at hdimG; omega)
    have hker : vectorSpan ℝ G ≤ LinearMap.ker φ.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      change φ (a - b) = 0; rw [map_sub, sub_eq_zero]
      exact le_antisymm ((hGF hb).2 a (hGF ha).1) ((hGF ha).2 b (hGF hb).1)
    exact hEdge G hG v hvG hv0 (hker hvG)
  have hEq := hsub.eq_singleton_of_mem hvStar
  exact ⟨vStar, exposedPoints_subset_extremePoints
    (mem_exposedPoints_iff_exposed_singleton.mpr (hEq ▸ isFace_iff.mp hF)), hEq⟩

end PolyhedralEdges

section Hyperrectangle

private lemma eq_sum_smul_single {k : ℕ} (v : Fin k → ℝ) :
    v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]

private lemma linearIndependent_single_subset {k : ℕ} (p : Fin k → Prop) :
    LinearIndependent ℝ (fun j : {j : Fin k // p j} ↦ (Pi.single j.1 (1 : ℝ) : Fin k → ℝ)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hev := congrFun hc j.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single j] at hev
  · simpa using hev
  · intro i _ hij; simp [show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Every centered hyperrectangle `Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)` (`∀ j, 0 ≤ a j`)
is a compact convex polyhedron in `Fin k → ℝ`. -/
theorem isCompactPolyhedron_box {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, 0 ≤ a j) :
    IsCompactPolyhedron (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) := by
  refine ⟨⟨0, fun j _ ↦ ⟨neg_nonpos.mpr (ha j), ha j⟩⟩, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
  let g : Fin k ⊕ Fin k → ((Fin k → ℝ) →ᴬ[ℝ] ℝ) := Sum.elim
    (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin k → ℝ) (a j))
    (fun j ↦ -(ContinuousLinearMap.proj (R := ℝ) j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin k → ℝ) (a j))
  rw [show (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) = {x | ∀ i, g i x ≤ 0} by
    ext x; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, Set.mem_ofPred_eq,
      Sum.forall, g, Sum.elim_inl, Sum.elim_inr, ContinuousAffineMap.coe_sub,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply,
      ContinuousAffineMap.coe_const, Function.const_apply, Pi.sub_apply,
      ContinuousAffineMap.coe_neg, Pi.neg_apply, sub_nonpos]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).2, fun j ↦ by linarith [(h j).1]⟩,
      fun ⟨h1, h2⟩ j ↦ ⟨by linarith [h2 j], h1 j⟩⟩]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The extreme points of `Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)` (`∀ j, 0 ≤ a j`) are
precisely the vectors `u` with `|u j| = a j` for all `j : Fin k`. -/
theorem mem_extremePoints_box_iff {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, 0 ≤ a j) {u : Fin k → ℝ} :
    u ∈ (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)).extremePoints ℝ ↔
      ∀ j : Fin k, |u j| = a j := by
  rw [extremePoints_pi]; simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun j ↦ ?_; rw [Set.extremePoints_Icc (by linarith [ha j])]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, abs_eq (ha j), or_comm]

private lemma vectorSpan_face_box_eq {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, 0 < a j)
    {G : Set (Fin k → ℝ)} (hGface : IsFace (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) G)
    (hGne : G.Nonempty) :
    ∃ l : StrongDual ℝ (Fin k → ℝ), vectorSpan ℝ G =
      Submodule.span ℝ ((fun j ↦ Pi.single j (1 : ℝ)) ''
        {j : Fin k | l (Pi.single j 1) = 0}) := by
  let U : Set (Fin k → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)
  obtain ⟨l, hl⟩ := hGface hGne; let c : Fin k → ℝ := fun j ↦ l (Pi.single j 1)
  have hl_eq (x : Fin k → ℝ) : l x = ∑ j : Fin k, x j * c j := by
    conv_lhs => rw [eq_sum_smul_single x]; simp only [map_sum, map_smul, smul_eq_mul, c]
  have hle_abs (x : Fin k → ℝ) (hx : x ∈ U) (j : Fin k) : x j * c j ≤ a j * |c j| := by
    rcases le_total 0 (c j) with hc | hc
    · rw [abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_right (hx j (Set.mem_univ j)).2 hc
    · rw [abs_of_nonpos hc]; nlinarith [(hx j (Set.mem_univ j)).1]
  let uMax : Fin k → ℝ := fun j ↦ if 0 ≤ c j then a j else -a j
  have huMaxU : uMax ∈ U := fun j _ ↦ by by_cases hc : 0 ≤ c j <;> simp [uMax, hc, (ha j).le]
  have hluMax : l uMax = ∑ j : Fin k, a j * |c j| := by
    rw [hl_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hc : 0 ≤ c j <;> simp [uMax, hc, abs_of_nonneg, abs_of_nonpos, le_of_not_ge]
  have hG_coord : ∀ x ∈ G, ∀ j : Fin k, c j ≠ 0 → x j = uMax j := fun x hx j hcj ↦ by
    have hx' : x ∈ U ∧ ∀ y ∈ U, l y ≤ l x := by rwa [hl] at hx
    have hsum : ∑ i : Fin k, x i * c i = ∑ i : Fin k, a i * |c i| := le_antisymm
      (Finset.sum_le_sum fun i _ ↦ hle_abs x hx'.1 i)
      (by rw [← hl_eq, ← hluMax]; exact hx'.2 uMax huMaxU)
    have hterm := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_abs x hx'.1 i).mp hsum j
      (Finset.mem_univ j)
    by_cases hc : 0 ≤ c j
    · rw [abs_of_nonneg hc] at hterm; simp only [uMax, hc, ↓reduceIte]
      exact mul_right_cancel₀ hcj hterm
    · rw [abs_of_nonpos (le_of_not_ge hc)] at hterm; simp only [uMax, hc, ↓reduceIte]
      exact mul_right_cancel₀ hcj (by linarith)
  refine ⟨l, le_antisymm ?_ ?_⟩
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only; rw [SetLike.mem_coe, vsub_eq_sub, eq_sum_smul_single (x - y)]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hcj : c j = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hcj, rfl⟩)
    · simp [hG_coord x hx j hcj, hG_coord y hy j hcj]
  · rw [Submodule.span_le]; rintro _ ⟨j, hcj, rfl⟩; obtain ⟨u₀, hu₀⟩ := hGne
    have hu₀' : u₀ ∈ U ∧ ∀ y ∈ U, l y ≤ l u₀ := by rwa [hl] at hu₀
    have hu_mem (t : ℝ) (ht : t ∈ Set.Icc (-a j) (a j)) : Function.update u₀ j t ∈ G := by
      rw [hl]; refine ⟨fun i _ ↦ by rcases eq_or_ne i j with rfl | hij <;>
        [simpa using ht; simpa [hij] using hu₀'.1 i (Set.mem_univ i)], fun y hy ↦ ?_⟩
      have hleq : l (Function.update u₀ j t) = l u₀ := by
        rw [hl_eq, hl_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases eq_or_ne i j with rfl | hij <;> [simp [show c i = 0 from hcj]; simp [hij]]
      exact hleq ▸ hu₀'.2 y hy
    have hdiff : Function.update u₀ j (a j) - Function.update u₀ j (-a j) =
        (2 * a j) • Pi.single j (1 : ℝ) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [(simp; ring); simp [hij]]
    have hsub : (2 * a j) • Pi.single j (1 : ℝ) ∈ vectorSpan ℝ G := by
      simpa only [vsub_eq_sub, ← hdiff] using vsub_mem_vectorSpan ℝ
        (hu_mem (a j) ⟨by linarith [ha j], le_rfl⟩) (hu_mem (-a j) ⟨le_rfl, by linarith [ha j]⟩)
    rwa [(vectorSpan ℝ G).smul_mem_iff (by linarith [ha j] : 2 * a j ≠ 0)] at hsub

/-- Exact edge-direction classification for `Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)`
(`∀ j, 0 < a j`): a nonzero vector `v` lies in `vectorSpan ℝ G` for some edge `G` iff `v` is a
nonzero scalar multiple of a standard basis vector `Pi.single j 1`. -/
theorem exists_isEdge_mem_vectorSpan_box_iff {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, 0 < a j)
    {v : Fin k → ℝ} (hv : v ≠ 0) :
    (∃ G : Set (Fin k → ℝ),
      IsEdge (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) G ∧ v ∈ vectorSpan ℝ G) ↔
      ∃ (j : Fin k) (c : ℝ), c ≠ 0 ∧ v = c • Pi.single j 1 := by
  classical
  let U : Set (Fin k → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)
  constructor
  · rintro ⟨G, hG, hvG⟩; obtain ⟨hGface, hGne, hGdim⟩ := isEdge_iff.mp hG
    obtain ⟨l, hspan⟩ := vectorSpan_face_box_eq ha hGface hGne
    let p : Fin k → Prop := fun j ↦ l (Pi.single j 1) = 0
    have hcard : Fintype.card {j : Fin k // p j} = 1 := by
      have hrange : Set.range (fun j : {j : Fin k // p j} ↦ (Pi.single j.1 (1 : ℝ) : Fin k → ℝ)) =
          (fun j ↦ Pi.single j (1 : ℝ)) '' {j : Fin k | p j} := by ext w; simp
      rw [← hGdim, affineDim_def, hspan, ← hrange,
        finrank_span_eq_card (linearIndependent_single_subset p)]
    obtain ⟨⟨j₀, hj₀⟩⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.zero_lt_one)
    have hsub := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have huniq : {j : Fin k | p j} = {j₀} := by
      ext j; exact ⟨fun hj ↦ congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨j, hj⟩ ⟨j₀, hj₀⟩),
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hj₀⟩
    rw [hspan, huniq, Set.image_singleton] at hvG
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvG
    exact ⟨j₀, c, fun hc0 ↦ hv (by simp [hc0]), rfl⟩
  · rintro ⟨j, c, hc, rfl⟩
    let G : Set (Fin k → ℝ) := {x ∈ U | ∀ i, i ≠ j → x i = a i}
    let φ : StrongDual ℝ (Fin k → ℝ) := ∑ i ∈ Finset.univ.erase j, ContinuousLinearMap.proj i
    have hGface : IsFace U G := by
      refine isFace_iff.mpr fun _ ↦ ⟨φ, ?_⟩; ext x
      simp only [G, Set.mem_ofPred_eq, and_congr_right_iff, φ, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.proj_apply]
      intro hxU
      have hle : ∀ i ∈ Finset.univ.erase j, x i ≤ a i := fun i _ ↦ (hxU i (Set.mem_univ i)).2
      refine ⟨fun h y hyU ↦ ?_, fun h i hi ↦ ?_⟩
      · calc ∑ i ∈ Finset.univ.erase j, y i ≤ ∑ i ∈ Finset.univ.erase j, a i :=
              Finset.sum_le_sum fun i _ ↦ (hyU i (Set.mem_univ i)).2
          _ = ∑ i ∈ Finset.univ.erase j, x i :=
              Finset.sum_congr rfl fun i hi ↦ (h i (Finset.mem_erase.mp hi).1).symm
      · have hsum_eq := le_antisymm (Finset.sum_le_sum hle)
          (h a fun i _ ↦ ⟨by linarith [ha i], le_rfl⟩)
        exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have haG : a ∈ G := ⟨fun i _ ↦ ⟨by linarith [ha i], le_rfl⟩, fun _ _ ↦ rfl⟩
    have hbG : Function.update a j (-a j) ∈ G := by
      refine ⟨fun i _ ↦ ?_, fun _ hij ↦ by simp [hij]⟩
      by_cases hij : i = j
      · subst hij; simp [(ha i).le]
      · simp [hij, (ha i).le]
    have hdiff : a - Function.update a j (-a j) = (2 * a j) • Pi.single j (1 : ℝ) := by
      ext i; rcases eq_or_ne i j with rfl | hij <;> [(simp; ring); simp [hij]]
    have hsingle_mem : Pi.single j (1 : ℝ) ∈ vectorSpan ℝ G := by
      have hsub : (2 * a j) • Pi.single j (1 : ℝ) ∈ vectorSpan ℝ G := by
        simpa only [vsub_eq_sub, ← hdiff] using vsub_mem_vectorSpan ℝ haG hbG
      rwa [(vectorSpan ℝ G).smul_mem_iff (by linarith [ha j] : 2 * a j ≠ 0)] at hsub
    have hspan_G : vectorSpan ℝ G = Submodule.span ℝ {Pi.single j (1 : ℝ)} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hsingle_mem))
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
      dsimp only; rw [SetLike.mem_coe, vsub_eq_sub, Submodule.mem_span_singleton]
      refine ⟨x j - y j, ?_⟩; ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hx.2 i hij, hy.2 i hij]
    exact ⟨G, isEdge_iff.mpr ⟨hGface, ⟨a, haG⟩, by
      rw [affineDim_def, hspan_G]
      exact finrank_span_singleton fun h0 ↦ by simpa using congrFun h0 j⟩,
      Submodule.smul_mem _ c hsingle_mem⟩

end Hyperrectangle

end PaperLib.Convex

/-! ### Pontryagin's general position condition and Vandermonde criteria -/

namespace PaperLib.Matrix

open _root_.Matrix

section GeneralPosition

/-- **Pontryagin's general position condition**: for every edge `G` of `V ⊆ ℝ^k` and every nonzero
vector `v ∈ vectorSpan ℝ G`, the vectors `B v, A B v, ..., A^{m - 1} B v` are linearly independent
in `ℝ^m`. -/
def IsInGeneralPosition {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (V : Set (Fin k → ℝ)) : Prop :=
  ∀ G : Set (Fin k → ℝ), Convex.IsEdge V G → ∀ v ∈ vectorSpan ℝ G, v ≠ 0 →
    LinearIndependent ℝ (fun r : Fin m ↦ (A ^ (r : ℕ)) *ᵥ (B *ᵥ v))

/-- Definitional unfolding of `PaperLib.Matrix.IsInGeneralPosition`. -/
theorem isInGeneralPosition_def {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (V : Set (Fin k → ℝ)) :
    IsInGeneralPosition A B V =
      (∀ G : Set (Fin k → ℝ), Convex.IsEdge V G → ∀ v ∈ vectorSpan ℝ G, v ≠ 0 →
        LinearIndependent ℝ (fun r : Fin m ↦ (A ^ (r : ℕ)) *ᵥ (B *ᵥ v))) := by rfl

/-- Characterization of `PaperLib.Matrix.IsInGeneralPosition`. -/
@[grind =]
theorem isInGeneralPosition_iff {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin k) ℝ} {V : Set (Fin k → ℝ)} :
    IsInGeneralPosition A B V ↔
      ∀ G : Set (Fin k → ℝ), Convex.IsEdge V G → ∀ v ∈ vectorSpan ℝ G, v ≠ 0 →
        LinearIndependent ℝ (fun r : Fin m ↦ (A ^ (r : ℕ)) *ᵥ (B *ᵥ v)) := by rfl

private lemma linearIndependent_pow_neg_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ)
    (h : LinearIndependent ℝ (fun r : Fin m ↦ (A ^ (r : ℕ)) *ᵥ w)) :
    LinearIndependent ℝ (fun r : Fin m ↦ ((-A) ^ (r : ℕ)) *ᵥ w) := by
  rw [Fintype.linearIndependent_iff] at h ⊢; intro c hc r
  have hc' : ∑ s : Fin m, (c s * (-1 : ℝ) ^ (s : ℕ)) • ((A ^ (s : ℕ)) *ᵥ w) = 0 := by
    rw [← hc]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← neg_one_smul ℝ A, smul_pow, smul_mulVec, smul_smul, mul_comm]
  exact (mul_eq_zero.mp (h (fun s ↦ c s * (-1 : ℝ) ^ (s : ℕ)) hc' r)).resolve_right
    (pow_ne_zero _ (by norm_num))

/-- Replacing `A` by `-A` preserves Pontryagin's general position condition. -/
theorem isInGeneralPosition_neg_left_iff {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (V : Set (Fin k → ℝ)) :
    IsInGeneralPosition (-A) B V ↔ IsInGeneralPosition A B V := by
  simp only [isInGeneralPosition_iff]
  refine ⟨fun h G hG v hvG hv0 ↦ ?_, fun h G hG v hvG hv0 ↦ ?_⟩
  · simpa only [neg_neg] using linearIndependent_pow_neg_left (-A) (B *ᵥ v) (h G hG v hvG hv0)
  · exact linearIndependent_pow_neg_left A (B *ᵥ v) (h G hG v hvG hv0)

/-- A centered hyperrectangle `Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)` (`∀ j, 0 < a j`)
satisfies general position with respect to `(A, B)` iff `(A ^ r) *ᵥ (B *ᵥ Pi.single j 1)` are
linearly independent for every input coordinate `j : Fin k`. -/
theorem isInGeneralPosition_box_iff {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {a : Fin k → ℝ} (ha : ∀ j, 0 < a j) :
    IsInGeneralPosition A B (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) ↔
      ∀ j : Fin k,
        LinearIndependent ℝ (fun r : Fin m ↦ (A ^ (r : ℕ)) *ᵥ (B *ᵥ Pi.single j 1)) := by
  rw [isInGeneralPosition_iff]; refine ⟨fun h j ↦ ?_, fun h G hG v hvG hv0 ↦ ?_⟩
  · have hsingle_ne : (Pi.single j (1 : ℝ) : Fin k → ℝ) ≠ 0 :=
      fun h0 ↦ by simpa using congrFun h0 j
    obtain ⟨G, hG, hvG⟩ := (PaperLib.Convex.exists_isEdge_mem_vectorSpan_box_iff ha hsingle_ne).mpr
      ⟨j, 1, one_ne_zero, (one_smul _ _).symm⟩
    exact h G hG _ hvG hsingle_ne
  · obtain ⟨j, c, hc, rfl⟩ :=
      (PaperLib.Convex.exists_isEdge_mem_vectorSpan_box_iff ha hv0).mp ⟨G, hG, hvG⟩
    have hj := h j; rw [Fintype.linearIndependent_iff] at hj ⊢; intro α hα r
    have hα' : ∑ s : Fin m, (c * α s) • ((A ^ (s : ℕ)) *ᵥ (B *ᵥ Pi.single j 1)) = 0 := by
      rw [← hα]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mulVec_smul, mulVec_smul, smul_smul, mul_comm]
    exact (mul_eq_zero.mp (hj (fun s ↦ c * α s) hα' r)).resolve_left hc

/-- **Diagonal Vandermonde general-position criterion**: if `A = Matrix.diagonal d` has injective
diagonal entries `d : Fin m → ℝ` and every entry `B i j` is nonzero, then every centered
hyperrectangle is in general position with respect to `(A, B)`. -/
theorem isInGeneralPosition_box_of_diagonal_injective {m k : ℕ} {d : Fin m → ℝ}
    (hd : Function.Injective d) {B : Matrix (Fin m) (Fin k) ℝ}
    (hB : ∀ (i : Fin m) (j : Fin k), B i j ≠ 0) {a : Fin k → ℝ} (ha : ∀ j, 0 < a j) :
    IsInGeneralPosition (Matrix.diagonal d) B
      (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) := by
  rw [isInGeneralPosition_box_iff _ _ ha]; intro j
  let M : Matrix (Fin m) (Fin m) ℝ := scaledVandermonde (fun i ↦ B i j) d
  have hdet : (Mᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact det_scaledVandermonde_ne_zero hd fun i ↦ hB i j
  have hcols : LinearIndependent ℝ (Mᵀ).col := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  rwa [show (fun r : Fin m ↦ (Matrix.diagonal d ^ (r : ℕ)) *ᵥ (B *ᵥ Pi.single j 1)) = (Mᵀ).col by
    ext r i; simp [M, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Matrix.col_apply, mul_comm]]

/-- **Strict-monotone diagonal Vandermonde general-position criterion**: if `A = Matrix.diagonal d`
with `StrictMono d` and `∀ i j, B i j ≠ 0`, then every centered hyperrectangle is in general
position with respect to `(A, B)`. -/
theorem isInGeneralPosition_box_of_diagonal_strictMono {m k : ℕ} {d : Fin m → ℝ}
    (hd : StrictMono d) {B : Matrix (Fin m) (Fin k) ℝ}
    (hB : ∀ (i : Fin m) (j : Fin k), B i j ≠ 0) {a : Fin k → ℝ} (ha : ∀ j, 0 < a j) :
    IsInGeneralPosition (Matrix.diagonal d) B
      (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) :=
  isInGeneralPosition_box_of_diagonal_injective hd.injective hB ha

end GeneralPosition

/-! ### Piecewise-constant vertex controls with finitely many switchings -/

section Switchings

/-- A control `u : ℝ → Fin k → ℝ` has **finitely many vertex switchings** on `(0, tStar)` with
respect to `V` if `[0, tStar]` admits a finite monotone partition `0 = s 0 ≤ ... ≤ s N = tStar`
such that `u` agrees a.e. on each `(s r, s (r + 1))` with an extreme point
`v r ∈ V.extremePoints ℝ`. -/
def HasFiniteVertexSwitchingsOn {k : ℕ} (V : Set (Fin k → ℝ)) (tStar : ℝ)
    (u : ℝ → Fin k → ℝ) : Prop :=
  ∃ (N : ℕ) (s : Fin (N + 1) → ℝ) (v : Fin N → Fin k → ℝ),
    s 0 = 0 ∧ s (Fin.last N) = tStar ∧ Monotone s ∧ (∀ r : Fin N, v r ∈ V.extremePoints ℝ) ∧
      ∀ r : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioo (s r.castSucc) (s r.succ))), u t = v r

/-- Definitional unfolding of `PaperLib.Matrix.HasFiniteVertexSwitchingsOn`. -/
theorem hasFiniteVertexSwitchingsOn_def {k : ℕ} (V : Set (Fin k → ℝ)) (tStar : ℝ)
    (u : ℝ → Fin k → ℝ) :
    HasFiniteVertexSwitchingsOn V tStar u =
      (∃ (N : ℕ) (s : Fin (N + 1) → ℝ) (v : Fin N → Fin k → ℝ),
        s 0 = 0 ∧ s (Fin.last N) = tStar ∧ Monotone s ∧ (∀ r : Fin N, v r ∈ V.extremePoints ℝ) ∧
          ∀ r : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioo (s r.castSucc) (s r.succ))), u t = v r) :=
  by rfl

/-- Characterization of `PaperLib.Matrix.HasFiniteVertexSwitchingsOn`. -/
@[grind =]
theorem hasFiniteVertexSwitchingsOn_iff {k : ℕ} {V : Set (Fin k → ℝ)} {tStar : ℝ}
    {u : ℝ → Fin k → ℝ} :
    HasFiniteVertexSwitchingsOn V tStar u ↔
      ∃ (N : ℕ) (s : Fin (N + 1) → ℝ) (v : Fin N → Fin k → ℝ),
        s 0 = 0 ∧ s (Fin.last N) = tStar ∧ Monotone s ∧ (∀ r : Fin N, v r ∈ V.extremePoints ℝ) ∧
          ∀ r : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioo (s r.castSucc) (s r.succ))), u t = v r :=
  by rfl

private lemma mem_iUnion_Ioo_of_monotone {N : ℕ} {s : Fin (N + 1) → ℝ} (_hs : Monotone s)
    {t : ℝ} (ht0 : s 0 < t) (htN : t < s (Fin.last N)) (ht_not : t ∉ Set.range s) :
    ∃ r : Fin N, t ∈ Set.Ioo (s r.castSucc) (s r.succ) := by
  classical
  have hN : 0 < N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp only [Fin.last_zero] at htN; linarith
  let S : Finset (Fin N) := Finset.univ.filter (fun r : Fin N ↦ t < s r.succ)
  have hS : S.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hidx : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N :=
      Fin.ext (by simp [Nat.sub_add_cancel hN])
    rwa [hidx]⟩⟩
  obtain ⟨r, hr_eq⟩ : ∃ r : Fin N, r = S.min' hS := ⟨S.min' hS, rfl⟩
  have hle : s r.castSucc ≤ t := by
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · have : r.castSucc = 0 := Fin.ext hr0; rw [this]; exact ht0.le
    · have hrlt : r.1 < N := r.2; let r' : Fin N := ⟨r.1 - 1, by omega⟩
      have hnot_lt : ¬ t < s r'.succ := fun hlt ↦
        (hr_eq ▸ Finset.min'_le S r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).not_gt
          (Fin.mk_lt_mk.mpr (by omega))
      exact (Fin.ext (by simp [r', Nat.sub_add_cancel hrpos]) : r'.succ = r.castSucc) ▸
        not_lt.mp hnot_lt
  have htr : t < s r.succ := by rw [hr_eq]; exact (Finset.mem_filter.mp (S.min'_mem hS)).2
  exact ⟨r, lt_of_le_of_ne hle fun heq ↦ ht_not ⟨r.castSucc, heq⟩, htr⟩

private lemma finset_Icc_strictMono_partition {T : Finset ℝ} {tStar : ℝ} (ht : 0 < tStar)
    (h0T : (0 : ℝ) ∈ T) (htT : tStar ∈ T) (hT_sub : ∀ x ∈ T, x ∈ Set.Icc 0 tStar) :
    ∃ (N : ℕ) (s : Fin (N + 1) → ℝ),
      s 0 = 0 ∧ s (Fin.last N) = tStar ∧ StrictMono s ∧ Set.range s = (T : Set ℝ) ∧
      ∀ r : Fin N, Disjoint (Set.Ioo (s r.castSucc) (s r.succ)) (T : Set ℝ) := by
  have hcard2 : 2 ≤ T.card := by
    have hsub : ({0, tStar} : Finset ℝ) ⊆ T := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        [exact h0T; (rw [Finset.mem_singleton.mp hx]; exact htT)]
    simpa [Finset.card_pair ht.ne] using Finset.card_le_card hsub
  let N : ℕ := T.card - 1; have hN_eq : T.card = N + 1 := (Nat.sub_add_cancel (by omega)).symm
  let s : Fin (N + 1) → ℝ := T.orderEmbOfFin hN_eq
  have hs_strict : StrictMono s := (T.orderEmbOfFin hN_eq).strictMono
  have hs0 : s 0 = 0 := by
    change T.orderEmbOfFin hN_eq ⟨0, Nat.zero_lt_succ N⟩ = 0; rw [Finset.orderEmbOfFin_zero]
    refine le_antisymm (Finset.min'_le T 0 h0T) ?_
    rw [Finset.le_min'_iff]; exact fun x hx ↦ (hT_sub x hx).1
  have hsN : s (Fin.last N) = tStar := by
    change T.orderEmbOfFin hN_eq ⟨N, Nat.lt_succ_self N⟩ = tStar
    have hlast := Finset.orderEmbOfFin_last hN_eq (Nat.zero_lt_succ N)
    rw [show (⟨N + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ N) Nat.zero_lt_one⟩ : Fin (N + 1)) =
      ⟨N, Nat.lt_succ_self N⟩ from rfl] at hlast
    rw [hlast]; refine le_antisymm ?_ (Finset.le_max' T tStar htT)
    rw [Finset.max'_le_iff]; exact fun x hx ↦ (hT_sub x hx).2
  refine ⟨N, s, hs0, hsN, hs_strict, Finset.range_orderEmbOfFin T hN_eq, fun r ↦ ?_⟩
  rw [Set.disjoint_left]; intro t htIoo htT'
  rw [← Finset.range_orderEmbOfFin T hN_eq] at htT'; obtain ⟨j, rfl⟩ := htT'
  have hj1 := hs_strict.lt_iff_lt.mp htIoo.1; have hj2 := hs_strict.lt_iff_lt.mp htIoo.2
  rw [Fin.lt_def, Fin.val_castSucc] at hj1; rw [Fin.lt_def, Fin.val_succ] at hj2; omega

/-- Every control with finitely many vertex switchings on `(0, tStar)` (`0 < tStar`) takes values in
`V.extremePoints ℝ` almost everywhere on `(0, tStar)`. -/
theorem HasFiniteVertexSwitchingsOn.ae_mem_extremePoints {k : ℕ} {V : Set (Fin k → ℝ)}
    {tStar : ℝ} {u : ℝ → Fin k → ℝ} (_ht : 0 < tStar)
    (hu : HasFiniteVertexSwitchingsOn V tStar u) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tStar)), u t ∈ V.extremePoints ℝ := by
  obtain ⟨N, s, v, hs0, hsN, hsmono, hv, hae⟩ := hu
  have hsub : Set.Ioo 0 tStar \ Set.range s ⊆ ⋃ r : Fin N, Set.Ioo (s r.castSucc) (s r.succ) := by
    intro t ⟨htIoo, ht_not⟩; rw [← hs0] at htIoo; rw [← hsN] at htIoo
    exact Set.mem_iUnion.mpr (mem_iUnion_Ioo_of_monotone hsmono htIoo.1 htIoo.2 ht_not)
  have hdiff := ae_restrict_of_ae_restrict_of_subset hsub
    ((ae_restrict_iUnion_iff _ _).mpr fun r ↦ (hae r).mono fun _ ht ↦ ht ▸ hv r)
  rw [ae_restrict_iff' measurableSet_Ioo]
  rw [ae_restrict_iff' (measurableSet_Ioo.diff (Set.finite_range s).measurableSet)] at hdiff
  have hnot_mem : ∀ᵐ t ∂volume, t ∉ Set.range s := by
    rw [ae_iff]; exact measure_mono_null (fun _ h ↦ by simpa using h)
      ((Set.finite_range s).measure_zero volume)
  filter_upwards [hdiff, hnot_mem] with t ht_diff ht_not ht_Ioo
  exact ht_diff ⟨ht_Ioo, ht_not⟩

/-- Any `HasFiniteVertexSwitchingsOn` witness on `(0, tStar)` (`0 < tStar`) admits a refinement
with strictly increasing switching times `StrictMono s`. -/
theorem HasFiniteVertexSwitchingsOn.exists_strictMono {k : ℕ} {V : Set (Fin k → ℝ)}
    {tStar : ℝ} {u : ℝ → Fin k → ℝ} (ht : 0 < tStar)
    (hu : HasFiniteVertexSwitchingsOn V tStar u) :
    ∃ (N : ℕ) (s : Fin (N + 1) → ℝ) (v : Fin N → Fin k → ℝ),
      s 0 = 0 ∧ s (Fin.last N) = tStar ∧ StrictMono s ∧ (∀ r : Fin N, v r ∈ V.extremePoints ℝ) ∧
        ∀ r : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioo (s r.castSucc) (s r.succ))), u t = v r := by
  classical
  obtain ⟨N, s, v, hs0, hsN, hsmono, hv, hae⟩ := hu
  obtain ⟨N', s', hs'_0, hs'_last, hs'_strict, _, hdisj'⟩ := finset_Icc_strictMono_partition ht
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hs0⟩)
    (Finset.mem_image.mpr ⟨Fin.last N, Finset.mem_univ _, hsN⟩) fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨hs0 ▸ hsmono (Fin.zero_le i), hsN ▸ hsmono (Fin.le_last i)⟩
  have hmid : ∀ r' : Fin N', ∃ r : Fin N,
      Set.Ioo (s' r'.castSucc) (s' r'.succ) ⊆ Set.Ioo (s r.castSucc) (s r.succ) := fun r' ↦ by
    have hlt := hs'_strict r'.castSucc_lt_succ; let m : ℝ := (s' r'.castSucc + s' r'.succ) / 2
    have hm_mem : m ∈ Set.Ioo (s' r'.castSucc) (s' r'.succ) := by
      dsimp [m]; exact ⟨by linarith, by linarith⟩
    have hm_not : m ∉ Set.range s := fun ⟨i, hi⟩ ↦ Set.disjoint_left.mp (hdisj' r') hm_mem
      (hi ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem s (Finset.mem_univ i)))
    have h0' : (0 : ℝ) ≤ s' r'.castSucc := hs'_0 ▸ hs'_strict.monotone (Fin.zero_le _)
    have hN' : s' r'.succ ≤ tStar := hs'_last ▸ hs'_strict.monotone (Fin.le_last _)
    obtain ⟨r, hrm⟩ := mem_iUnion_Ioo_of_monotone hsmono (by linarith [hs0, hm_mem.1])
      (by linarith [hsN, hm_mem.2]) hm_not
    refine ⟨r, fun t htIoo ↦ ⟨?_, ?_⟩⟩
    · by_contra hle; push Not at hle
      exact Set.disjoint_left.mp (hdisj' r') ⟨lt_of_lt_of_le htIoo.1 hle, hrm.1.trans hm_mem.2⟩
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem s (Finset.mem_univ _)))
    · by_contra hle; push Not at hle
      exact Set.disjoint_left.mp (hdisj' r') ⟨hm_mem.1.trans hrm.2, lt_of_le_of_lt hle htIoo.2⟩
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem s (Finset.mem_univ _)))
  choose idx hidx using hmid
  exact ⟨N', s', fun r' ↦ v (idx r'), hs'_0, hs'_last, hs'_strict, fun r' ↦ hv (idx r'),
    fun r' ↦ ae_restrict_of_ae_restrict_of_subset (hidx r') (hae (idx r'))⟩

end Switchings

/-! ### Pontryagin–Fattorini bang-bang and finite-switchings theorem -/

section BangBangProofHelpers

private lemma exp_smul_add_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]; exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_mul_exp_neg_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_smul_add_mul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma exp_neg_smul_mul_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  rw [← exp_smul_add_mul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private noncomputable def mulVecCLM {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) := M.mulVecLin.toContinuousLinearMap

private noncomputable def dotCLM {m : ℕ} (η : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  { toFun := fun x ↦ η ⬝ᵥ x, map_add' := dotProduct_add η,
    map_smul' := fun c x ↦ dotProduct_smul c η x,
    cont := continuous_const.dotProduct continuous_id }

private def IsAdmissibleCtrl {k : ℕ} (V : Set (Fin k → ℝ)) (u : ℝ → Fin k → ℝ) : Prop :=
  (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ u t j))) ∧ ∀ t ≥ 0, u t ∈ V

private lemma intervalIntegrable_coord {k : ℕ} {V : Set (Fin k → ℝ)} (hVcomp : IsCompact V)
    {u : ℝ → Fin k → ℝ} (hu : IsAdmissibleCtrl V u) {t : ℝ} (ht : 0 ≤ t) (j : Fin k) :
    IntervalIntegrable (fun s ↦ u s j) volume 0 t := by
  obtain ⟨C₀, hC₀⟩ := hVcomp.isBounded.subset_closedBall (0 : Fin k → ℝ)
  have hae : AEMeasurable (fun s ↦ u s j) (volume.restrict (Set.Ioc 0 t)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Ici (hu.1 j)).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) le_rfl)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine ⟨hae.aestronglyMeasurable, HasFiniteIntegral.restrict_of_bounded (C := max C₀ 0)
    measure_Ioc_lt_top ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hmem := hC₀ (hu.2 s hs.1.le); rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact ((norm_le_pi_norm (u s) j).trans hmem).trans (le_max_left _ _)

private lemma intervalIntegrable_mulVec_of_continuousOn {m k : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin k) ℝ} {f : ℝ → Fin k → ℝ} {t : ℝ}
    (hM : ContinuousOn M (Set.uIcc 0 t))
    (hf : ∀ j : Fin k, IntervalIntegrable (fun s ↦ f s j) volume 0 t) :
    IntervalIntegrable (fun s ↦ M s *ᵥ f s) volume 0 t := by
  rw [show (fun s ↦ M s *ᵥ f s) =
      ∑ i : Fin m, ∑ j : Fin k, fun s ↦ M s i j • Pi.single i (f s j) by
    ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let L : ℝ →L[ℝ] (Fin m → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin m ↦ ℝ) i).toContinuousLinearMap
  exact IntervalIntegrable.continuousOn_smul
    ⟨L.integrable_comp (hf j).1, L.integrable_comp (hf j).2⟩
    ((continuous_id.matrix_elem i j).comp_continuousOn hM)

private lemma intervalIntegrable_admissible {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {V : Set (Fin k → ℝ)} (hVcomp : IsCompact V)
    {u : ℝ → Fin k → ℝ} (hu : IsAdmissibleCtrl V u) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) volume 0 t := by
  rw [show (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) =
      fun s ↦ (NormedSpace.exp ((-s) • A) * B) *ᵥ u s from
    funext fun s ↦ Matrix.mulVec_mulVec (u s) (NormedSpace.exp ((-s) • A)) B]
  exact intervalIntegrable_mulVec_of_continuousOn
    (((continuous_exp_smul A).comp continuous_neg).matrix_mul continuous_const).continuousOn
    (intervalIntegrable_coord hVcomp hu ht)

private lemma integrableOn_admissible {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {V : Set (Fin k → ℝ)} (hVcomp : IsCompact V)
    {u : ℝ → Fin k → ℝ} (hu : IsAdmissibleCtrl V u) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s) : Fin m → ℝ))
      (Set.Icc 0 t) volume := by
  let g : ℝ → Fin m → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp
    (intervalIntegrable_admissible A B hVcomp hu ht :
      IntervalIntegrable g volume 0 t)).congr_set_ae Ioc_ae_eq_Icc.symm

private lemma linearVariationOfConstants_zero_iff_integral {m k : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) {V : Set (Fin k → ℝ)}
    (hVcomp : IsCompact V) {u : ℝ → Fin k → ℝ} (hu : IsAdmissibleCtrl V u)
    (z₀ : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 ↔
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) = -z₀ := by
  have hg := intervalIntegrable_admissible A B hVcomp hu ht
  have heq : linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t =
      NormedSpace.exp (t • A) *ᵥ
        (z₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) := by
    have hcomm := (mulVecCLM (NormedSpace.exp (t • A))).intervalIntegral_comp_comm hg
    rw [linearVariationOfConstants_def, sub_zero, mulVec_add]; congr 1
    change _ = (mulVecCLM (NormedSpace.exp (t • A))) (∫ s in (0 : ℝ)..t, _); rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u s) =
      NormedSpace.exp (t • A) *ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s))
    rw [Matrix.mulVec_mulVec (B *ᵥ u s) (NormedSpace.exp (t • A)) (NormedSpace.exp ((-s) • A)),
      ← exp_smul_add_mul, ← sub_eq_add_neg]
  rw [heq]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_neg_cancel, mulVec_zero]⟩
  have hmul := congrArg (NormedSpace.exp ((-t) • A) *ᵥ ·) h
  rw [mulVec_zero, mulVec_mulVec, exp_neg_smul_mul_exp_smul, one_mulVec] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

private def reachableIntegral {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (V : Set (Fin k → ℝ)) (t : ℝ) : Set (Fin m → ℝ) :=
  {y | ∃ u : ℝ → Fin k → ℝ, IsAdmissibleCtrl V u ∧
    y = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)}

private lemma convex_reachableIntegral {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {V : Set (Fin k → ℝ)} (hV : Convex.IsCompactPolyhedron V)
    {t : ℝ} (ht : 0 ≤ t) : Convex ℝ (reachableIntegral A B V t) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ α β hα hβ hαβ
  let u : ℝ → Fin k → ℝ := fun s ↦ α • u₁ s + β • u₂ s
  refine ⟨u, ⟨fun j ↦ (measurable_const.mul (hu₁.1 j)).add (measurable_const.mul (hu₂.1 j)),
    fun s hs ↦ hV.convex (hu₁.2 s hs) (hu₂.2 s hs) hα hβ hαβ⟩, ?_⟩
  have hg₁ := (intervalIntegrable_admissible A B hV.isCompact hu₁ ht).smul α
  have hg₂ := (intervalIntegrable_admissible A B hV.isCompact hu₂ ht).smul β
  rw [show (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) =
      fun s ↦ α • (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₁ s)) +
        β • (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₂ s)) by
    ext s i; simp [u, mulVec_add, mulVec_smul]]
  have hadd := intervalIntegral.integral_add hg₁ hg₂
  simpa only [Pi.smul_apply, intervalIntegral.integral_smul] using hadd.symm

private lemma exists_time_lt_simplex_sol {m : ℕ} (z₀ p₀ : Fin m → ℝ)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hp₀ : -z₀ - p₀ = δ • fun _ : Fin m ↦ (1 : ℝ))
    (hc_eq : c = ((m : ℝ) + 1) * δ) {tStar : ℝ} (htStar : 0 < tStar)
    (y₀ : ℝ → Fin m → ℝ) (y : Fin m → ℝ → Fin m → ℝ)
    (hy₀_cont : ContinuousOn y₀ (Set.Icc 0 tStar))
    (hy_cont : ∀ r : Fin m, ContinuousOn (y r) (Set.Icc 0 tStar))
    (hy_star : ∀ i r : Fin m, (y r tStar - y₀ tStar) i = if i = r then c else 0)
    (hy₀_star : y₀ tStar = p₀) :
    ∃ (t : ℝ) (μ : Fin m → ℝ), t ∈ Set.Ioo 0 tStar ∧ (∀ r, 0 < μ r) ∧ (∑ r, μ r < 1) ∧
      (1 - ∑ r, μ r) • y₀ t + ∑ r, μ r • y r t = -z₀ := by
  let M : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ Matrix.of fun i r ↦ (y r t - y₀ t) i
  have hM_cont : ContinuousOn M (Set.Icc 0 tStar) := continuousOn_pi.mpr fun i ↦
    continuousOn_pi.mpr fun r ↦ ((continuous_apply i).comp_continuousOn (hy_cont r)).sub
      ((continuous_apply i).comp_continuousOn hy₀_cont)
  have hM_star : M tStar = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i r; change (y r tStar - y₀ tStar) i = _; rw [hy_star i r]
    rcases eq_or_ne i r with rfl | hir <;> simp [Matrix.one_apply_eq, Matrix.one_apply_ne, *]
  have hdet_pos : 0 < (M tStar).det := by simpa [hM_star, Matrix.det_smul] using pow_pos hc m
  let μ : ℝ → Fin m → ℝ := fun t ↦ (M t).det⁻¹ • ((M t).adjugate *ᵥ (-z₀ - y₀ t))
  have htMem : tStar ∈ Set.Icc (0 : ℝ) tStar := ⟨htStar.le, le_rfl⟩
  have hdet_cont := (continuous_id.matrix_det.comp_continuousOn hM_cont) tStar htMem
  have hμ_cont : ContinuousWithinAt μ (Set.Icc 0 tStar) tStar :=
    (hdet_cont.inv₀ hdet_pos.ne').smul
      (((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
        ((continuous_id.matrix_adjugate.comp_continuousOn hM_cont).prodMk
          (continuousOn_const.sub hy₀_cont))) tStar htMem)
  have hMμ_eq : ∀ t : ℝ, (M t).det ≠ 0 → M t *ᵥ μ t = -z₀ - y₀ t := fun t hdt ↦ by
    dsimp [μ]; rw [mulVec_smul, mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec,
      inv_smul_smul₀ hdt]
  have hμ_star : ∀ r : Fin m, μ tStar r = 1 / ((m : ℝ) + 1) := by
    have heq := hMμ_eq tStar hdet_pos.ne'
    rw [hM_star, smul_mulVec, one_mulVec, hy₀_star, hp₀] at heq
    intro r; have hr := congrFun heq r; simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hr
    rw [hc_eq] at hr; field_simp [hδ.ne'] at hr ⊢; linarith
  have hev_cond : ∀ᶠ t in 𝓝[Set.Icc 0 tStar] tStar,
      (M t).det ≠ 0 ∧ (∀ r : Fin m, 0 < μ t r) ∧ ∑ r : Fin m, μ t r < 1 := by
    refine (hdet_cont.eventually_ne hdet_pos.ne').and (Filter.Eventually.and ?_ ?_)
    · rw [Filter.eventually_all]; intro r
      exact ((continuous_apply r).continuousAt.comp_continuousWithinAt hμ_cont).eventually
        (Ioi_mem_nhds (by change 0 < μ tStar r; rw [hμ_star r]; positivity))
    · have hsum_cont : ContinuousWithinAt (fun t ↦ ∑ r : Fin m, μ t r) (Set.Icc 0 tStar) tStar :=
        (continuous_finsetSum _ fun r _ ↦
          continuous_apply r).continuousAt.comp_continuousWithinAt hμ_cont
      exact hsum_cont.eventually (Iio_mem_nhds (by
        change ∑ r : Fin m, μ tStar r < 1
        simp_rw [hμ_star, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
        rw [div_lt_one (by positivity)]; linarith))
  obtain ⟨U, hU_open, htStar_U, hU_sub⟩ := mem_nhdsWithin.mp hev_cond
  obtain ⟨rU, hrU_pos, hrU_ball⟩ :=
    Metric.isOpen_iff.mp (hU_open.inter isOpen_Ioi) tStar ⟨htStar_U, htStar⟩
  let t : ℝ := tStar - min (rU / 2) (tStar / 2)
  have ht_pos : 0 < t := by dsimp [t]; linarith [min_le_right (rU / 2) (tStar / 2)]
  have ht_lt : t < tStar := by dsimp [t]; linarith [lt_min (half_pos hrU_pos) (half_pos htStar)]
  have ht_ball : t ∈ Metric.ball tStar rU := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
    dsimp [t]; linarith [min_le_left (rU / 2) (tStar / 2)]
  have ht_cond := hU_sub ⟨(hrU_ball ht_ball).1, ht_pos.le, ht_lt.le⟩
  refine ⟨t, μ t, ⟨ht_pos, ht_lt⟩, ht_cond.2.1, ht_cond.2.2, ?_⟩
  have hlin : (1 - ∑ r : Fin m, μ t r) • y₀ t + ∑ r : Fin m, μ t r • y r t =
      y₀ t + ∑ r : Fin m, μ t r • (y r t - y₀ t) := by
    simp only [sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]; abel
  have hMμ_vec : (∑ r : Fin m, μ t r • (y r t - y₀ t)) = M t *ᵥ μ t := by
    ext i; simp [M, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hlin, hMμ_vec, hMμ_eq t ht_cond.1]; abel

private lemma not_mem_interior_reachableIntegral {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {V : Set (Fin k → ℝ)} (hV : Convex.IsCompactPolyhedron V)
    {z₀ : Fin m → ℝ} (hz₀ : z₀ ≠ 0) {tStar : ℝ} (htStar : 0 < tStar)
    (hopt : ∀ t ≥ 0, ∀ u : ℝ → Fin k → ℝ, IsAdmissibleCtrl V u →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t) :
    -z₀ ∉ interior (reachableIntegral A B V tStar) := by
  intro hint
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq; exact hz₀ (Subsingleton.elim z₀ 0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let δ : ℝ := ε / (2 * (m : ℝ)); have hδ : 0 < δ := div_pos hε (by positivity)
  let p₀ : Fin m → ℝ := -z₀ - δ • fun _ ↦ 1; let c : ℝ := ((m : ℝ) + 1) * δ
  let p : Fin m → Fin m → ℝ := fun r ↦ p₀ + c • Pi.single r 1
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
  have hδ_lt : δ < ε := by
    dsimp [δ]; calc ε / (2 * (m : ℝ)) ≤ ε / (2 * 1) := by gcongr
      _ < ε := by linarith
  have hp₀_mem : p₀ ∈ reachableIntegral A B V tStar := by
    refine hball ?_; rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hδ.le).mpr fun i ↦ ?_) hδ_lt
    rw [Real.norm_eq_abs, show (p₀ - -z₀) i = -δ by simp [p₀]; ring, abs_neg,
      abs_of_nonneg hδ.le]
  have hp_mem : ∀ r : Fin m, p r ∈ reachableIntegral A B V tStar := fun r ↦ by
    refine hball ?_; rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖p r - (-z₀)‖ ≤ (m : ℝ) * δ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      rcases eq_or_ne i r with rfl | hir
      · rw [Real.norm_eq_abs, show (p i - -z₀) i = (m : ℝ) * δ by simp [p, p₀, c]; ring,
          abs_of_nonneg (by positivity)]
      · rw [Real.norm_eq_abs, show (p r - -z₀) i = -δ by simp [p, p₀, hir]; ring, abs_neg,
          abs_of_nonneg hδ.le]
        exact le_mul_of_one_le_left hδ.le hm1
    calc ‖p r - (-z₀)‖ ≤ (m : ℝ) * δ := hnorm
      _ = ε / 2 := by dsimp [δ]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
      _ < ε := by linarith
  obtain ⟨u₀, hu₀, hy₀_eq⟩ := hp₀_mem; choose u hr_adm hyr_eq using hp_mem
  let y₀ : ℝ → Fin m → ℝ :=
    fun t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₀ s)
  let y : Fin m → ℝ → Fin m → ℝ :=
    fun r t ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u r s)
  have hy₀_cont : ContinuousOn y₀ (Set.Icc 0 tStar) := by
    rw [← Set.uIcc_of_le htStar.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le htStar.le]
          exact integrableOn_admissible A B hV.isCompact hu₀ htStar.le)
  have hy_cont : ∀ r : Fin m, ContinuousOn (y r) (Set.Icc 0 tStar) := fun r ↦ by
    rw [← Set.uIcc_of_le htStar.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le htStar.le]
          exact integrableOn_admissible A B hV.isCompact (hr_adm r) htStar.le)
  obtain ⟨t, μ, htIoo, hμ_pos, hμ_sum, hcomb_eq⟩ :=
    exists_time_lt_simplex_sol z₀ p₀ (c := c) (δ := δ) (tStar := tStar) (by positivity) hδ
      (by simp [p₀]) rfl htStar y₀ y hy₀_cont hy_cont (fun i r ↦ by
        dsimp only [y, y₀]; rw [← hyr_eq r, ← hy₀_eq]
        by_cases hir : i = r <;> [subst hir; skip] <;> simp [p, *]) hy₀_eq.symm
  let lam0 : ℝ := 1 - ∑ r : Fin m, μ r
  let u_comb : ℝ → Fin k → ℝ := fun s ↦ lam0 • u₀ s + ∑ r : Fin m, μ r • u r s
  have hu_comb : IsAdmissibleCtrl V u_comb := by
    refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
    · have hfn : (Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u_comb s j) =
          fun x : Set.Ici (0 : ℝ) ↦ lam0 * u₀ x.1 j + ∑ r : Fin m, μ r * u r x.1 j :=
        funext fun x ↦ by simp [u_comb]
      rw [hfn]; exact (measurable_const.mul (hu₀.1 j)).add
        (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul ((hr_adm r).1 j))
    · have hmem := hV.convex.sum_mem (t := (Finset.univ : Finset (Fin (m + 1))))
        (w := Fin.cons lam0 μ) (z := Fin.cons (u₀ s) (fun r ↦ u r s))
        (fun i _ ↦ Fin.cases (sub_nonneg.mpr hμ_sum.le) (fun r ↦ (hμ_pos r).le) i)
        (by simp [lam0, Fin.sum_univ_succ])
        (fun i _ ↦ Fin.cases (hu₀.2 s hs) (fun r ↦ (hr_adm r).2 s hs) i)
      simpa [u_comb, Fin.sum_univ_succ] using hmem
  have hint_comb : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u_comb s)) = -z₀ := by
    have hg₀ := (intervalIntegrable_admissible A B hV.isCompact hu₀ htIoo.1.le).smul lam0
    have hgr := fun r : Fin m ↦
      (intervalIntegrable_admissible A B hV.isCompact (hr_adm r) htIoo.1.le).smul (μ r)
    have hsum_int := IntervalIntegrable.sum Finset.univ fun r _ ↦ hgr r
    have heq : (fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u_comb s)) =
        fun s ↦ (lam0 • (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u₀ s))) +
          ∑ r : Fin m, μ r • (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u r s)) := by
      ext s i; simp [u_comb, mulVec_add, mulVec_smul, mulVec_sum, Finset.sum_apply]
    change (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u_comb s)) = -z₀; rw [heq]
    have hadd := intervalIntegral.integral_add hg₀ hsum_int
    have hsum_eq := intervalIntegral.integral_finsetSum (s := Finset.univ) fun r _ ↦ hgr r
    simp only [Pi.smul_apply, Finset.sum_apply, intervalIntegral.integral_smul] at hadd hsum_eq
    rw [hadd, hsum_eq]; exact hcomb_eq
  have hsteer := (linearVariationOfConstants_zero_iff_integral A B hV.isCompact hu_comb z₀
    htIoo.1.le).mpr hint_comb
  have := hopt t htIoo.1.le u_comb hu_comb hsteer; linarith [htIoo.2]

private lemma linearMap_eq_dotProduct {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) :
    ∃ η : Fin m → ℝ, (∀ y, f y = η ⬝ᵥ y) ∧ (η = 0 → f = 0) := by
  let η : Fin m → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq (y : Fin m → ℝ) : f y = η ⬝ᵥ y := by
    conv_lhs => rw [show y = ∑ i : Fin m, y i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [dotProduct, map_sum, map_smul, η, mul_comm]
  exact ⟨η, hf_eq, fun hη0 ↦ LinearMap.ext fun y ↦ by simp [hf_eq y, hη0]⟩

private lemma exists_separating_costate {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {V : Set (Fin k → ℝ)} (hV : Convex.IsCompactPolyhedron V)
    {z₀ : Fin m → ℝ} {tStar : ℝ} (htStar : 0 ≤ tStar)
    (hz₀_mem : -z₀ ∈ reachableIntegral A B V tStar)
    (hz₀_not_int : -z₀ ∉ interior (reachableIntegral A B V tStar)) :
    ∃ η : Fin m → ℝ, η ≠ 0 ∧ ∀ y ∈ reachableIntegral A B V tStar, η ⬝ᵥ y ≤ η ⬝ᵥ (-z₀) := by
  let R := reachableIntegral A B V tStar
  have hR_conv : Convex ℝ R := convex_reachableIntegral A B hV htStar
  by_cases hint : (interior R).Nonempty
  · obtain ⟨f, hf_ne, hf_max⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hR_conv hz₀_not_int hint
    obtain ⟨η, hf_eq, hη_zero⟩ := linearMap_eq_dotProduct f.toLinearMap
    exact ⟨η, fun h0 ↦ hf_ne (ContinuousLinearMap.ext fun y ↦ by
      have := LinearMap.congr_fun (hη_zero h0) y; simpa using this), fun y hy ↦ by
      have hle : f.toLinearMap y ≤ f.toLinearMap (-z₀) := hf_max y hy
      rwa [hf_eq, hf_eq] at hle⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hint
    have haff_ne_top : affineSpan ℝ R ≠ ⊤ := fun htop ↦ by
      have hne := (Convex.interior_nonempty_iff_affineSpan_eq_top hR_conv).mpr htop
      rw [hint] at hne; exact Set.not_nonempty_empty hne
    have hdir_lt_top : vectorSpan ℝ R < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ haff_ne_top <| by
      rw [← direction_affineSpan ℝ R] at htop; rw [eq_top_iff]; intro y _
      simpa using AffineSubspace.vadd_mem_of_mem_direction (v := y -ᵥ (-z₀))
        (htop ▸ Submodule.mem_top) (subset_affineSpan ℝ R hz₀_mem)
    obtain ⟨f, hf_ne, hf_ker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top hdir_lt_top inferInstance
    obtain ⟨η, hf_eq, hη_zero⟩ := linearMap_eq_dotProduct f
    refine ⟨η, fun h0 ↦ hf_ne (hη_zero h0), fun y hy ↦ ?_⟩
    have hzero : f (y - (-z₀)) = 0 := by
      have hmem : f (y - (-z₀)) ∈ Submodule.map f (vectorSpan ℝ R) :=
        Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hy hz₀_mem)
      rwa [hf_ker, Submodule.mem_bot] at hmem
    rw [map_sub, sub_eq_zero] at hzero; rw [← hf_eq y, ← hf_eq (-z₀), hzero]

private lemma dotProduct_exp_mulVec_eq {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (η : Fin m → ℝ) (s : ℝ) (w : Fin k → ℝ) :
    η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ w)) =
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)) ⬝ᵥ w := by
  calc η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ w))
      = ((NormedSpace.exp ((-s) • A))ᵀ *ᵥ η) ⬝ᵥ (B *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η) ⬝ᵥ (B *ᵥ w) := by
          rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    _ = (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)) ⬝ᵥ w := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma ae_isMaxOn_switching {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) {V : Set (Fin k → ℝ)} (hV : Convex.IsCompactPolyhedron V)
    {tStar : ℝ} (htStar : 0 < tStar) {uStar : ℝ → Fin k → ℝ} (huStar : IsAdmissibleCtrl V uStar)
    (η : Fin m → ℝ)
    (hmax_int : ∀ y ∈ reachableIntegral A B V tStar, η ⬝ᵥ y ≤ η ⬝ᵥ
      (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s))) :
    let ψ : ℝ → Fin k → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)
    ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 tStar)), ∀ w ∈ V, ψ s ⬝ᵥ w ≤ ψ s ⬝ᵥ uStar s := by
  classical
  intro ψ
  have hVpoly := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hV).2
  have hExt_fin := hVpoly.extremePoints_finite
  have hψ_cont : Continuous ψ := (mulVecCLM Bᵀ).continuous.comp
    ((continuous_fst.matrix_mulVec continuous_snd).comp
      (((continuous_exp_smul Aᵀ).comp continuous_neg).prodMk continuous_const))
  have hExt_pt : ∀ w ∈ V.extremePoints ℝ, ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 tStar)),
      ψ s ⬝ᵥ w ≤ ψ s ⬝ᵥ uStar s := by
    intro w hw_ext; have hwV : w ∈ V := extremePoints_subset hw_ext
    let T_Ici : Set (Set.Ici (0 : ℝ)) :=
      {x : Set.Ici (0 : ℝ) | ψ x.1 ⬝ᵥ uStar x.1 < ψ x.1 ⬝ᵥ w}
    have hT_Ici_meas : MeasurableSet T_Ici := measurableSet_lt
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (((continuous_apply j).comp hψ_cont).measurable.comp measurable_subtype_coe).mul
          (huStar.1 j))
      ((hψ_cont.dotProduct continuous_const).measurable.comp measurable_subtype_coe)
    let E_w : Set ℝ := (Subtype.val '' T_Ici) ∩ Set.Ioc 0 tStar
    have hEw_meas : MeasurableSet E_w :=
      (MeasurableSet.subtype_image measurableSet_Ici hT_Ici_meas).inter measurableSet_Ioc
    have hEw_eq : E_w = {s ∈ Set.Ioc 0 tStar | ψ s ⬝ᵥ uStar s < ψ s ⬝ᵥ w} := by
      ext s; simp only [E_w, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, T_Ici,
        Subtype.exists, Set.mem_Ici, exists_and_right, exists_eq_right, Set.mem_Ioc]
      exact ⟨fun ⟨⟨_, h⟩, hs⟩ ↦ ⟨hs, h⟩, fun ⟨hs, h⟩ ↦ ⟨⟨hs.1.le, h⟩, hs⟩⟩
    let u : ℝ → Fin k → ℝ := fun s ↦ if s ∈ E_w then w else uStar s
    have hu : IsAdmissibleCtrl V u := ⟨fun j ↦ by
      have hfn : (Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j) =
          fun x : Set.Ici (0 : ℝ) ↦ if x.1 ∈ E_w then w j else uStar x.1 j :=
        funext fun x ↦ by dsimp [u]; split_ifs <;> rfl
      rw [hfn]
      exact Measurable.ite (measurable_subtype_coe hEw_meas) measurable_const (huStar.1 j),
      fun s hs ↦ by by_cases hsE : s ∈ E_w <;> simp [u, hsE, hwV, huStar.2 s hs]⟩
    have hle_int := hmax_int _ ⟨u, hu, rfl⟩
    have hg_star := intervalIntegrable_admissible A B hV.isCompact huStar htStar.le
    have hg_u := intervalIntegrable_admissible A B hV.isCompact hu htStar.le
    have hset_nonpos : ∫ s in E_w, (ψ s ⬝ᵥ w - ψ s ⬝ᵥ uStar s) ≤ 0 := by
      change (dotCLM η) (∫ s in (0 : ℝ)..tStar, _) ≤
        (dotCLM η) (∫ s in (0 : ℝ)..tStar, _) at hle_int
      have hsub_le : (∫ s in (0 : ℝ)..tStar,
          (dotCLM η) (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) -
          (dotCLM η) (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s))) ≤ 0 := by
        rw [intervalIntegral.integral_sub
          ⟨(dotCLM η).integrable_comp hg_u.1, (dotCLM η).integrable_comp hg_u.2⟩
          ⟨(dotCLM η).integrable_comp hg_star.1, (dotCLM η).integrable_comp hg_star.2⟩,
          (dotCLM η).intervalIntegral_comp_comm hg_u,
          (dotCLM η).intervalIntegral_comp_comm hg_star]
        linarith
      rw [intervalIntegral.integral_of_le htStar.le] at hsub_le
      have hcongr : Set.EqOn
          (fun s ↦ (dotCLM η) (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) -
            (dotCLM η) (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s)))
          (Set.indicator E_w fun s ↦ ψ s ⬝ᵥ w - ψ s ⬝ᵥ uStar s) (Set.Ioc 0 tStar) :=
        fun s _ ↦ by
          change η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) -
            η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s)) = _
          rw [dotProduct_exp_mulVec_eq, dotProduct_exp_mulVec_eq]
          by_cases hsE : s ∈ E_w <;> simp [u, hsE, ψ]
      rwa [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator hEw_meas,
        Set.inter_eq_right.mpr fun s hs ↦ (hEw_eq ▸ hs).1] at hsub_le
    have hψu_int : IntervalIntegrable (fun s ↦ ψ s ⬝ᵥ uStar s) volume 0 tStar := by
      rw [show (fun s ↦ ψ s ⬝ᵥ uStar s) = ∑ j : Fin k, fun s ↦ ψ s j * uStar s j by
        ext s; simp [dotProduct]]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦
        (intervalIntegrable_coord hV.isCompact huStar htStar.le j).continuousOn_smul
          ((continuous_apply j).comp hψ_cont).continuousOn
    have hdiff_int : IntegrableOn (fun s ↦ ψ s ⬝ᵥ w - ψ s ⬝ᵥ uStar s) E_w volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htStar.le).mp
        (((hψ_cont.dotProduct continuous_const).intervalIntegrable 0 tStar).sub
          hψu_int)).mono_set fun s hs ↦ (hEw_eq ▸ hs).1
    have hvol0 : volume E_w = 0 := by
      by_contra hne0
      have hpos_int : 0 < ∫ s in E_w, (ψ s ⬝ᵥ w - ψ s ⬝ᵥ uStar s) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (by
          rw [EventuallyLE, ae_restrict_iff' hEw_meas]
          exact Eventually.of_forall fun s hs ↦ sub_nonneg.mpr (hEw_eq ▸ hs).2.le) hdiff_int]
        exact (pos_iff_ne_zero.mpr hne0).trans_le (measure_mono fun s hs ↦
          ⟨Function.mem_support.mpr (by linarith [(hEw_eq ▸ hs).2]), hs⟩)
      linarith
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hae_not : ∀ᵐ s ∂volume, s ∉ E_w := by rw [ae_iff]; simpa using hvol0
    filter_upwards [hae_not] with s hs_not hs_Ioc
    by_contra hlt; push Not at hlt; exact hs_not (hEw_eq ▸ ⟨hs_Ioc, hlt⟩)
  have hfin_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 tStar)),
      ∀ w ∈ V.extremePoints ℝ, ψ s ⬝ᵥ w ≤ ψ s ⬝ᵥ uStar s := by
    have hset := (Filter.eventually_all_finset hExt_fin.toFinset).mpr fun w hw ↦
      hExt_pt w (hExt_fin.mem_toFinset.mp hw)
    filter_upwards [hset] with s hs w hw; exact hs w (hExt_fin.mem_toFinset.mpr hw)
  refine ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self ?_
  filter_upwards [hfin_ae] with s hs w hwV
  rw [hVpoly.convexHull_extremePoints] at hwV
  exact convexHull_min (fun v hv ↦ hs v hv) ((convex_Iic _).linear_preimage
    { toFun := fun v ↦ ψ s ⬝ᵥ v, map_add' := dotProduct_add _,
      map_smul' := fun c x ↦ dotProduct_smul c (ψ s) x }) hwV

private lemma hasDerivAt_exp_neg_smul_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) *ᵥ u)
      (-(NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ u))) t := by
  have hd := HasDerivAt.scomp t (hasDerivAt_exp_smul_mulVec_right A u (-t)) (hasDerivAt_neg t)
  refine hd.congr_deriv ?_; simp [mulVec_mulVec]

private lemma iteratedDeriv_switching_eq {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (η : Fin m → ℝ) (v : Fin k → ℝ) (r : ℕ) :
    (iteratedDeriv r fun s : ℝ ↦ (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)) ⬝ᵥ v) =
      (fun s : ℝ ↦ (-1 : ℝ) ^ r *
        (η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ ((A ^ r) *ᵥ (B *ᵥ v))))) ∧
    Differentiable ℝ
      (iteratedDeriv r fun s : ℝ ↦ (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)) ⬝ᵥ v) := by
  let g : ℝ → ℝ := fun s ↦ (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)) ⬝ᵥ v
  have hg_eq : g = fun s ↦ η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ v)) :=
    funext fun s ↦ (dotProduct_exp_mulVec_eq A B η s v).symm
  have hstep : ∀ (n : ℕ) (w : Fin m → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ n * (η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ w)))
        ((-1 : ℝ) ^ (n + 1) * (η ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ w)))) t :=
    fun n w t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ w))
          (-(η ⬝ᵥ (NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ w)))) t := by
        have hd := (dotCLM η).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_neg_smul_mulVec A w t)
        refine hd.congr_deriv ?_
        change (dotCLM η) (-(NormedSpace.exp ((-t) • A) *ᵥ (A *ᵥ w))) = _
        simp [dotCLM]
      refine (hd1.const_mul ((-1 : ℝ) ^ n)).congr_deriv ?_; rw [pow_succ]; ring
  induction r with
  | zero =>
    have heq : iteratedDeriv 0 g = fun s ↦
        (-1 : ℝ) ^ 0 * (η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ ((A ^ 0) *ᵥ (B *ᵥ v)))) := by
      rw [iteratedDeriv_zero, hg_eq]; funext s; simp
    exact ⟨heq, fun t ↦ heq ▸ (hstep 0 ((A ^ 0) *ᵥ (B *ᵥ v)) t).differentiableAt⟩
  | succ r ih =>
    have heq : iteratedDeriv (r + 1) g = fun s ↦ (-1 : ℝ) ^ (r + 1) *
        (η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ ((A ^ (r + 1)) *ᵥ (B *ᵥ v)))) := by
      rw [iteratedDeriv_succ, ih.1]; funext t
      have hd := hstep r ((A ^ r) *ᵥ (B *ᵥ v)) t
      have hpow : A *ᵥ ((A ^ r) *ᵥ (B *ᵥ v)) = (A ^ (r + 1)) *ᵥ (B *ᵥ v) := by
        rw [mulVec_mulVec, ← pow_succ']
      rw [hpow] at hd; exact hd.deriv
    exact ⟨heq, fun t ↦ heq ▸ (hstep (r + 1) ((A ^ (r + 1)) *ᵥ (B *ᵥ v)) t).differentiableAt⟩

private lemma finite_zeros_of_iteratedDeriv {m : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hdiff : ∀ r : ℕ, Differentiable ℝ (iteratedDeriv r f))
    (hnonvanish : ∀ s ∈ Set.Icc a b, ∃ r : Fin m, iteratedDeriv (r : ℕ) f s ≠ 0) :
    {s ∈ Set.Icc a b | f s = 0}.Finite := by
  have hacc_step : ∀ (g : ℝ → ℝ) (c : ℝ), Differentiable ℝ g → AccPt c (𝓟 {s | g s = 0}) →
      g c = 0 ∧ AccPt c (𝓟 {s | deriv g s = 0}) := by
    intro g c hg hacc
    have hgc : g c = 0 := isClosed_iff_accPt.mp (isClosed_eq hg.continuous continuous_const) c hacc
    refine ⟨hgc, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, ⟨hy_ball, hy_zero⟩, hy_ne⟩ :=
      accPt_iff_nhds.mp hacc (Metric.ball c ε) (Metric.ball_mem_nhds c hε)
    change g y = 0 at hy_zero; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · obtain ⟨z, hz, hz_d⟩ :=
        exists_deriv_eq_zero hlt hg.continuous.continuousOn (by rw [hy_zero, hgc])
      exact ⟨z, ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1, hy_ball.1], by linarith [hz.2]⟩), hz_d⟩, hz.2.ne⟩
    · obtain ⟨z, hz, hz_d⟩ :=
        exists_deriv_eq_zero hgt hg.continuous.continuousOn (by rw [hy_zero, hgc])
      exact ⟨z, ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2, hy_ball.2]⟩), hz_d⟩, hz.1.ne'⟩
  by_contra hinf
  obtain ⟨c, hcIcc, hacc0⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc (fun _ h ↦ h.1)
  have hacc_base : AccPt c (𝓟 {s | iteratedDeriv 0 f s = 0}) :=
    hacc0.mono (Filter.principal_mono.mpr fun s hs ↦ by simpa [iteratedDeriv_zero] using hs.2)
  have hiter : ∀ r : ℕ, iteratedDeriv r f c = 0 ∧ AccPt c (𝓟 {s | iteratedDeriv r f s = 0}) := by
    intro r; induction r with
    | zero =>
      exact ⟨isClosed_iff_accPt.mp (isClosed_eq (hdiff 0).continuous continuous_const) c hacc_base,
        hacc_base⟩
    | succ r ih =>
      obtain ⟨_, hacc_next⟩ := hacc_step (iteratedDeriv r f) c (hdiff r) ih.2
      rw [← iteratedDeriv_succ] at hacc_next
      exact ⟨isClosed_iff_accPt.mp
        (isClosed_eq (hdiff (r + 1)).continuous continuous_const) c hacc_next, hacc_next⟩
  obtain ⟨r, hr⟩ := hnonvanish c hcIcc; exact hr (hiter r).1

private lemma switching_zeros_finite {m k : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin k) ℝ} {V : Set (Fin k → ℝ)} (hGP : IsInGeneralPosition A B V)
    (η : Fin m → ℝ) (hη : η ≠ 0) (tStar : ℝ) {G : Set (Fin k → ℝ)} (hG : Convex.IsEdge V G)
    {v : Fin k → ℝ} (hvG : v ∈ vectorSpan ℝ G) (hv0 : v ≠ 0) :
    {s ∈ Set.Icc 0 tStar | (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)) ⬝ᵥ v = 0}.Finite := by
  refine finite_zeros_of_iteratedDeriv (m := m) (fun r ↦ (iteratedDeriv_switching_eq A B η v r).2)
    fun s _ ↦ ?_
  let ξ : Fin m → ℝ := (NormedSpace.exp ((-s) • A))ᵀ *ᵥ η
  have hξ_ne : ξ ≠ 0 := fun hξ0 ↦ hη <| by
    have hexpT : (NormedSpace.exp ((-s) • A))ᵀ = NormedSpace.exp ((-s) • Aᵀ) := by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    have hmul := congrArg (NormedSpace.exp (s • Aᵀ) *ᵥ ·) hξ0; dsimp [ξ] at hmul
    rwa [hexpT, mulVec_zero, mulVec_mulVec, exp_smul_mul_exp_neg_smul, one_mulVec] at hmul
  obtain ⟨r, hr⟩ := (hGP G hG v hvG hv0).exists_dotProduct_ne_zero hξ_ne
  refine ⟨r, ?_⟩; rw [(iteratedDeriv_switching_eq A B η v r).1]; dsimp only
  have hdot : η ⬝ᵥ (NormedSpace.exp ((-s) • A) *ᵥ ((A ^ (r : ℕ)) *ᵥ (B *ᵥ v))) =
      ((A ^ (r : ℕ)) *ᵥ (B *ᵥ v)) ⬝ᵥ ξ := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
  rw [hdot]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hr

private lemma const_maximizer_on_Ioo {k : ℕ} {V : Set (Fin k → ℝ)}
    (hV : Convex.IsCompactPolyhedron V) (ψ : ℝ → Fin k → ℝ) (hψ : Continuous ψ)
    {a b : ℝ} (hab : a < b)
    (hEdge : ∀ t ∈ Set.Ioo a b, ∀ G : Set (Fin k → ℝ), Convex.IsEdge V G →
      ∀ v ∈ vectorSpan ℝ G, v ≠ 0 → ψ t ⬝ᵥ v ≠ 0) :
    ∃ v_r ∈ V.extremePoints ℝ, ∀ t ∈ Set.Ioo a b, ∀ w ∈ V,
      (∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ w) → w = v_r := by
  classical
  have hExt_fin :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hV).2.extremePoints_finite
  let Efin : Finset (Fin k → ℝ) := hExt_fin.toFinset
  have huniq : ∀ t ∈ Set.Ioo a b, ∃ vStar ∈ V.extremePoints ℝ,
      {u ∈ V | ∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ u} = {vStar} := fun t ht ↦
    PaperLib.Convex.existsUnique_extremePoint_isMaxOn_of_isCompactPolyhedron hV (dotCLM (ψ t))
      fun G hG v hvG hv0 ↦ hEdge t ht G hG v hvG hv0
  let U : (Fin k → ℝ) → Set ℝ := fun v ↦ ⋂ w ∈ Efin.erase v, {t : ℝ | ψ t ⬝ᵥ w < ψ t ⬝ᵥ v}
  have hU_open : ∀ v, IsOpen (U v) := fun v ↦ isOpen_biInter_finset fun w _ ↦
    isOpen_lt (hψ.dotProduct continuous_const) (hψ.dotProduct continuous_const)
  have hmem_U : ∀ {t : ℝ} {vStar : Fin k → ℝ}, vStar ∈ V.extremePoints ℝ →
      {u ∈ V | ∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ u} = {vStar} → t ∈ U vStar := by
    intro t vStar _ hEq; rw [Set.mem_iInter₂]; intro w hw
    have hwV := extremePoints_subset (hExt_fin.mem_toFinset.mp (Finset.mem_erase.mp hw).2)
    have hvStar_mem : vStar ∈ {u ∈ V | ∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ u} := hEq ▸ rfl
    refine lt_of_le_of_ne (hvStar_mem.2 w hwV) fun heq ↦ (Finset.mem_erase.mp hw).1 ?_
    have hw_max : w ∈ {u ∈ V | ∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ u} :=
      ⟨hwV, fun y hy ↦ (hvStar_mem.2 y hy).trans heq.symm.le⟩
    rwa [hEq, Set.mem_singleton_iff] at hw_max
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := by dsimp [t₀]; exact ⟨by linarith, by linarith⟩
  obtain ⟨v_r, hv_r_ext, hv_r_eq⟩ := huniq t₀ ht₀
  have hdisj : Disjoint (U v_r) (⋃ v ∈ Efin.erase v_r, U v) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; obtain ⟨v, hv_er, htv⟩ := Set.mem_iUnion₂.mp ht2
    have hlt1 : ψ t ⬝ᵥ v < ψ t ⬝ᵥ v_r := Set.mem_iInter₂.mp ht1 v hv_er
    have hlt2 : ψ t ⬝ᵥ v_r < ψ t ⬝ᵥ v := Set.mem_iInter₂.mp htv v_r (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hv_er).1.symm, hExt_fin.mem_toFinset.mpr hv_r_ext⟩)
    linarith
  have hsub_union : Set.Ioo a b ⊆ U v_r ∪ ⋃ v ∈ Efin.erase v_r, U v := by
    intro t ht; obtain ⟨v, hv_ext, hveq⟩ := huniq t ht
    by_cases hvv : v = v_r
    · subst hvv; exact Or.inl (hmem_U hv_ext hveq)
    · exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨v, Finset.mem_erase.mpr ⟨hvv, hExt_fin.mem_toFinset.mpr hv_ext⟩, hmem_U hv_ext hveq⟩)
  have hsub_S₁ := isPreconnected_Ioo.subset_left_of_subset_union (hU_open v_r)
    (isOpen_biUnion fun v _ ↦ hU_open v) hdisj hsub_union ⟨t₀, ht₀, hmem_U hv_r_ext hv_r_eq⟩
  refine ⟨v_r, hv_r_ext, fun t ht w hwV hw_max ↦ ?_⟩
  obtain ⟨v, hv_ext, hveq⟩ := huniq t ht
  have hv_eq : v = v_r := by
    by_contra hne_v
    have hlt : ψ t ⬝ᵥ v < ψ t ⬝ᵥ v_r := Set.mem_iInter₂.mp (hsub_S₁ ht) v
      (Finset.mem_erase.mpr ⟨hne_v, hExt_fin.mem_toFinset.mpr hv_ext⟩)
    have hv_mem : v ∈ {u ∈ V | ∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ u} := hveq ▸ rfl
    linarith [hv_mem.2 v_r (extremePoints_subset hv_r_ext)]
  have hw_mem : w ∈ {u ∈ V | ∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ u} := ⟨hwV, hw_max⟩
  rwa [hveq, hv_eq, Set.mem_singleton_iff] at hw_mem

end BangBangProofHelpers

section MainTheorem

/-- **Pontryagin–Fattorini bang-bang and finite-switchings theorem**: for `z' = A *ᵥ z + B *ᵥ u`
with compact convex polyhedral control set `V` in general position and `z₀ ≠ 0`, any time-optimal
measurable `V`-valued control `uStar` steering `z₀` to `0` at `tStar ≥ 0` satisfies `0 < tStar`,
`HasFiniteVertexSwitchingsOn V tStar uStar`, and `uStar t ∈ V.extremePoints ℝ` a.e. on
`(0, tStar)`. -/
theorem timeOptimal_hasFiniteVertexSwitchingsOn_of_isInGeneralPosition {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin k) ℝ} {V : Set (Fin k → ℝ)}
    (hV : Convex.IsCompactPolyhedron V) (hGP : IsInGeneralPosition A B V)
    {z₀ : Fin m → ℝ} (hz₀ : z₀ ≠ 0) {tStar : ℝ} (htStar : 0 ≤ tStar)
    {uStar : ℝ → Fin k → ℝ}
    (huStar_meas : ∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ uStar t j)))
    (huStar_mem : ∀ t ≥ 0, uStar t ∈ V)
    (huStar_steer : linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0)
    (huStar_opt : ∀ t ≥ 0, ∀ u : ℝ → Fin k → ℝ,
      (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j))) →
      (∀ s ≥ 0, u s ∈ V) →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t) :
    0 < tStar ∧ HasFiniteVertexSwitchingsOn V tStar uStar ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tStar)), uStar t ∈ V.extremePoints ℝ := by
  classical
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar fun h0 ↦ hz₀ <| by
    rwa [← h0, linearVariationOfConstants_self] at huStar_steer
  have huStar_adm : IsAdmissibleCtrl V uStar := ⟨huStar_meas, huStar_mem⟩
  have hint_star : (∫ s in (0 : ℝ)..tStar, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ uStar s)) = -z₀ :=
    (linearVariationOfConstants_zero_iff_integral A B hV.isCompact huStar_adm z₀
      htStar_pos.le).mp huStar_steer
  have hz₀_not_int := not_mem_interior_reachableIntegral A B hV hz₀ htStar_pos
    fun t ht u hu hsteer ↦ huStar_opt t ht u hu.1 hu.2 hsteer
  obtain ⟨η, hη, hsep⟩ :=
    exists_separating_costate A B hV htStar_pos.le ⟨uStar, huStar_adm, hint_star.symm⟩ hz₀_not_int
  let ψ : ℝ → Fin k → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ η)
  have hψ_cont : Continuous ψ := (mulVecCLM Bᵀ).continuous.comp
    ((continuous_fst.matrix_mulVec continuous_snd).comp
      (((continuous_exp_smul Aᵀ).comp continuous_neg).prodMk continuous_const))
  have hae_max := ae_isMaxOn_switching A B hV htStar_pos huStar_adm η
    (fun y hy ↦ by simpa only [hint_star] using hsep y hy)
  have hVpoly := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hV).2
  let Edges : Set (Set (Fin k → ℝ)) := {G : Set (Fin k → ℝ) | Convex.IsEdge V G}
  have hEdges_fin : Edges.Finite :=
    hVpoly.finite_faces.subset fun _ hG ↦ (Convex.isEdge_iff.mp hG).1
  have hEdge_vec : ∀ G ∈ Edges, ∃ v ∈ vectorSpan ℝ G, v ≠ 0 := fun G hG ↦ by
    have hdimG : Module.finrank ℝ (vectorSpan ℝ G) = 1 := by
      rw [← Convex.affineDim_def]; exact (Convex.isEdge_iff.mp hG).2.2
    exact Submodule.exists_mem_ne_zero_of_ne_bot
      fun hbot ↦ by rw [hbot, finrank_bot] at hdimG; omega
  choose v_edge hv_edge_mem hv_edge_ne using hEdge_vec
  let Z : Set ℝ :=
    {0, tStar} ∪ ⋃ G : Edges, {s ∈ Set.Icc 0 tStar | ψ s ⬝ᵥ v_edge G.1 G.2 = 0}
  have hZ_fin : Z.Finite := by
    have : Finite Edges := hEdges_fin.to_subtype
    exact (Set.Finite.insert 0 (Set.finite_singleton tStar)).union
      (Set.finite_iUnion fun G ↦ switching_zeros_finite hGP η hη tStar G.2
        (hv_edge_mem G.1 G.2) (hv_edge_ne G.1 G.2))
  obtain ⟨N, s, hs0, hsN, hs_strict, _, hdisj⟩ := finset_Icc_strictMono_partition htStar_pos
    (hZ_fin.mem_toFinset.mpr (Or.inl (Set.mem_insert _ _)))
    (hZ_fin.mem_toFinset.mpr (Or.inl (Or.inr rfl))) fun x hx ↦ by
      rw [hZ_fin.mem_toFinset] at hx
      rcases hx with (rfl | rfl) | hxU
      · exact ⟨le_rfl, htStar_pos.le⟩
      · exact ⟨htStar_pos.le, le_rfl⟩
      · obtain ⟨_, hxIcc, _⟩ := Set.mem_iUnion.mp hxU; exact hxIcc
  have hconst_on : ∀ r : Fin N, ∃ v_r ∈ V.extremePoints ℝ,
      ∀ t ∈ Set.Ioo (s r.castSucc) (s r.succ), ∀ w ∈ V,
        (∀ y ∈ V, ψ t ⬝ᵥ y ≤ ψ t ⬝ᵥ w) → w = v_r := fun r ↦ by
    refine const_maximizer_on_Ioo hV ψ hψ_cont (hs_strict r.castSucc_lt_succ)
      fun t htIoo G hG v hvG hv0 ↦ ?_
    have htIoo_full : t ∈ Set.Ioo 0 tStar :=
      ⟨lt_of_le_of_lt (hs0 ▸ hs_strict.monotone (Fin.zero_le _)) htIoo.1,
       lt_of_lt_of_le htIoo.2 (hsN ▸ hs_strict.monotone (Fin.le_last _))⟩
    have ht_not_Z : t ∉ Z := fun htZ ↦
      Set.disjoint_left.mp (hdisj r) htIoo (Finset.mem_coe.mpr (hZ_fin.mem_toFinset.mpr htZ))
    have hdimG : Module.finrank ℝ (vectorSpan ℝ G) = 1 := by
      rw [← Convex.affineDim_def]; exact (Convex.isEdge_iff.mp hG).2.2
    have hspan_G : vectorSpan ℝ G = Submodule.span ℝ {v_edge G hG} :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (hv_edge_mem G hG)))
        (by rw [hdimG, finrank_span_singleton (hv_edge_ne G hG)])).symm
    rw [hspan_G, Submodule.mem_span_singleton] at hvG; obtain ⟨c, rfl⟩ := hvG
    have hgv0 : ψ t ⬝ᵥ v_edge G hG ≠ 0 := fun h0 ↦ ht_not_Z <| Or.inr <|
      Set.mem_iUnion.mpr ⟨⟨G, hG⟩, ⟨htIoo_full.1.le, htIoo_full.2.le⟩, h0⟩
    rw [dotProduct_smul, smul_eq_mul]; exact mul_ne_zero (fun hc ↦ hv0 (by simp [hc])) hgv0
  choose v_r hv_r_ext hv_r_uniq using hconst_on
  have hsw : HasFiniteVertexSwitchingsOn V tStar uStar := by
    refine ⟨N, s, v_r, hs0, hsN, hs_strict.monotone, hv_r_ext, fun r ↦ ?_⟩
    have hsub_Ioo : Set.Ioo (s r.castSucc) (s r.succ) ⊆ Set.Ioo 0 tStar := fun t htIoo ↦
      ⟨lt_of_le_of_lt (hs0 ▸ hs_strict.monotone (Fin.zero_le _)) htIoo.1,
       lt_of_lt_of_le htIoo.2 (hsN ▸ hs_strict.monotone (Fin.le_last _))⟩
    have hae_r := ae_restrict_of_ae_restrict_of_subset hsub_Ioo hae_max
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_r ⊢
    filter_upwards [hae_r] with t ht_max htIoo
    exact hv_r_uniq r t htIoo (uStar t) (huStar_mem t (hsub_Ioo htIoo).1.le) (ht_max htIoo)
  exact ⟨htStar_pos, hsw, hsw.ae_mem_extremePoints htStar_pos⟩

/-- **Pontryagin–Fattorini bang-bang and finite-switchings theorem for `z' + A *ᵥ z = B *ᵥ u`**:
under `IsInGeneralPosition A B V`, any time-optimal measurable `V`-valued control for
`linearVariationOfConstants (-A)` satisfies `0 < tStar`,
`HasFiniteVertexSwitchingsOn V tStar uStar`, and `uStar t ∈ V.extremePoints ℝ` a.e. on
`(0, tStar)`. -/
theorem timeOptimal_neg_hasFiniteVertexSwitchingsOn_of_isInGeneralPosition {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin k) ℝ} {V : Set (Fin k → ℝ)}
    (hV : Convex.IsCompactPolyhedron V) (hGP : IsInGeneralPosition A B V)
    {z₀ : Fin m → ℝ} (hz₀ : z₀ ≠ 0) {tStar : ℝ} (htStar : 0 ≤ tStar)
    {uStar : ℝ → Fin k → ℝ}
    (huStar_meas : ∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ uStar t j)))
    (huStar_mem : ∀ t ≥ 0, uStar t ∈ V)
    (huStar_steer : linearVariationOfConstants (-A) (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0)
    (huStar_opt : ∀ t ≥ 0, ∀ u : ℝ → Fin k → ℝ,
      (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j))) →
      (∀ s ≥ 0, u s ∈ V) →
      linearVariationOfConstants (-A) (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t) :
    0 < tStar ∧ HasFiniteVertexSwitchingsOn V tStar uStar ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tStar)), uStar t ∈ V.extremePoints ℝ :=
  timeOptimal_hasFiniteVertexSwitchingsOn_of_isInGeneralPosition hV
    ((isInGeneralPosition_neg_left_iff A B V).mpr hGP) hz₀ htStar
    huStar_meas huStar_mem huStar_steer huStar_opt

/-- **Hyperrectangle Pontryagin–Fattorini bang-bang corollary**: for `U_a = ∏ j, [-a j, a j]`
(`∀ j, 0 < a j`) satisfying `LinearIndependent` on every column `B *ᵥ Pi.single j 1`, every
time-optimal control for `z' = A *ᵥ z + B *ᵥ u` has finitely many vertex switchings on `(0, tStar)`
and satisfies `|uStar t j| = a j` a.e. on `(0, tStar)` for every `j : Fin k`. -/
theorem timeOptimal_box_bang_bang_of_isInGeneralPosition {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin k) ℝ} {a : Fin k → ℝ}
    (ha : ∀ j, 0 < a j)
    (hGP : ∀ j : Fin k,
      LinearIndependent ℝ (fun r : Fin m ↦ (A ^ (r : ℕ)) *ᵥ (B *ᵥ Pi.single j 1)))
    {z₀ : Fin m → ℝ} (hz₀ : z₀ ≠ 0) {tStar : ℝ} (htStar : 0 ≤ tStar)
    {uStar : ℝ → Fin k → ℝ}
    (huStar_meas : ∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ uStar t j)))
    (huStar_mem : ∀ t ≥ 0, uStar t ∈ Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j))
    (huStar_steer : linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0)
    (huStar_opt : ∀ t ≥ 0, ∀ u : ℝ → Fin k → ℝ,
      (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j))) →
      (∀ s ≥ 0, u s ∈ Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t) :
    0 < tStar ∧
      HasFiniteVertexSwitchingsOn (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) tStar uStar ∧
      ∀ j : Fin k, ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tStar)), |uStar t j| = a j := by
  obtain ⟨ht_pos, hsw, hae⟩ := timeOptimal_hasFiniteVertexSwitchingsOn_of_isInGeneralPosition
    (PaperLib.Convex.isCompactPolyhedron_box fun j ↦ (ha j).le)
    ((isInGeneralPosition_box_iff A B ha).mpr hGP)
    hz₀ htStar huStar_meas huStar_mem huStar_steer huStar_opt
  exact ⟨ht_pos, hsw, fun j ↦ hae.mono fun _ ht ↦
    (PaperLib.Convex.mem_extremePoints_box_iff fun i ↦ (ha i).le).mp ht j⟩

/-- **Hyperrectangle Pontryagin–Fattorini bang-bang corollary for `z' + A *ᵥ z = B *ᵥ u`**. -/
theorem timeOptimal_neg_box_bang_bang_of_isInGeneralPosition {m k : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin k) ℝ} {a : Fin k → ℝ}
    (ha : ∀ j, 0 < a j)
    (hGP : ∀ j : Fin k,
      LinearIndependent ℝ (fun r : Fin m ↦ (A ^ (r : ℕ)) *ᵥ (B *ᵥ Pi.single j 1)))
    {z₀ : Fin m → ℝ} (hz₀ : z₀ ≠ 0) {tStar : ℝ} (htStar : 0 ≤ tStar)
    {uStar : ℝ → Fin k → ℝ}
    (huStar_meas : ∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ uStar t j)))
    (huStar_mem : ∀ t ≥ 0, uStar t ∈ Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j))
    (huStar_steer : linearVariationOfConstants (-A) (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0)
    (huStar_opt : ∀ t ≥ 0, ∀ u : ℝ → Fin k → ℝ,
      (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j))) →
      (∀ s ≥ 0, u s ∈ Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) →
      linearVariationOfConstants (-A) (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t) :
    0 < tStar ∧
      HasFiniteVertexSwitchingsOn (Set.pi Set.univ fun j ↦ Set.Icc (-a j) (a j)) tStar uStar ∧
      ∀ j : Fin k, ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tStar)), |uStar t j| = a j := by
  obtain ⟨ht_pos, hsw, hae⟩ := timeOptimal_neg_hasFiniteVertexSwitchingsOn_of_isInGeneralPosition
    (PaperLib.Convex.isCompactPolyhedron_box fun j ↦ (ha j).le)
    ((isInGeneralPosition_box_iff A B ha).mpr hGP)
    hz₀ htStar huStar_meas huStar_mem huStar_steer huStar_opt
  exact ⟨ht_pos, hsw, fun j ↦ hae.mono fun _ ht ↦
    (PaperLib.Convex.mem_extremePoints_box_iff fun i ↦ (ha i).le).mp ht j⟩

end MainTheorem

/-! ### Concrete `Fin 2` positive and sharpness witnesses -/

section Witnesses

private lemma exp_smul_diagonal_mulVec {m : ℕ} (d : Fin m → ℝ) (t : ℝ) (v : Fin m → ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) *ᵥ v = fun i ↦ Real.exp (t * d i) * v i := by
  ext i; rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mulVec_diagonal]
  rw [Pi.exp_def, Real.exp_eq_exp_ℝ]; rfl

private lemma linearVariationOfConstants_diagonal_coord {m : ℕ} (d : Fin m → ℝ) {f : ℝ → Fin m → ℝ}
    {t : ℝ} (hf : ∀ j, IntervalIntegrable (fun s ↦ f s j) volume 0 t) (x₀ : Fin m → ℝ)
    (i : Fin m) :
    linearVariationOfConstants (Matrix.diagonal d) f 0 x₀ t i =
      Real.exp (t * d i) * x₀ i + ∫ s in (0 : ℝ)..t, Real.exp ((t - s) * d i) * f s i := by
  rw [linearVariationOfConstants_def, sub_zero, Pi.add_apply, exp_smul_diagonal_mulVec]; congr 1
  let e_i : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hM : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • Matrix.diagonal d)) (Set.uIcc 0 t) :=
    ((continuous_exp_smul (Matrix.diagonal d)).comp
      ((continuous_const (y := t)).sub continuous_id)).continuousOn
  have hcomm := e_i.intervalIntegral_comp_comm (intervalIntegrable_mulVec_of_continuousOn hM hf)
  change e_i (∫ s in (0 : ℝ)..t, _) = _; rw [← hcomm]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    change (NormedSpace.exp ((t - s) • Matrix.diagonal d) *ᵥ f s) i = _
    rw [exp_smul_diagonal_mulVec]

/-- Positive witness on `Fin 2`: `A = Matrix.diagonal ![-1, -2]`, `B = Matrix.of ![![1], ![1]]`,
and `V = [-1, 1]` satisfy Pontryagin's general position condition. -/
private theorem isInGeneralPosition_fin_two_diagonal_witness :
    IsInGeneralPosition (Matrix.diagonal ![(-1 : ℝ), -2]) (Matrix.of ![![(1 : ℝ)], ![1]])
      (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
  refine isInGeneralPosition_box_of_diagonal_injective (d := ![(-1 : ℝ), -2]) ?_ ?_
    (fun _ ↦ zero_lt_one)
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Negative witness on `Fin 2`: `A = Matrix.diagonal ![-1, -2]`, `B = 1`, and
`V = [-1, 1] × [-1, 1]` fail Pontryagin's general position condition. -/
theorem not_isInGeneralPosition_fin_two_diagonal_one :
    ¬ IsInGeneralPosition (Matrix.diagonal ![(-1 : ℝ), -2]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
  rw [isInGeneralPosition_box_iff _ _ (fun _ ↦ zero_lt_one)]; push Not; refine ⟨0, ?_⟩
  rw [Fintype.linearIndependent_iff]; push Not; refine ⟨![1, 1], ?_, 0, one_ne_zero⟩
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single 0 (1 : ℝ) = ![1, 0] := by
    ext i; fin_cases i <;> simp
  rw [h1]; ext i
  fin_cases i <;> simp [Fin.sum_univ_two, Matrix.diagonal_pow, Matrix.mulVec_diagonal]

/-- Sharpness witness on `Fin 2`: when general position fails (`A = Matrix.diagonal ![-1, -2]`,
`B = 1`, `V = [-1, 1] × [-1, 1]`, `z₀ = ![1, 0]`), the time-optimal control `uStar t = ![-1, 0]`
on `[0, log 2]` steers `z₀` to `0` in minimal time `log 2 > 0`, yet takes values strictly outside
`V.extremePoints ℝ` on `(0, log 2)` and fails `HasFiniteVertexSwitchingsOn`. -/
theorem exists_timeOptimal_not_bang_bang_of_not_isInGeneralPosition :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (V : Set (Fin 2 → ℝ)) (z₀ : Fin 2 → ℝ) (tStar : ℝ) (uStar : ℝ → Fin 2 → ℝ),
      Convex.IsCompactPolyhedron V ∧ ¬ IsInGeneralPosition A B V ∧ z₀ ≠ 0 ∧ 0 < tStar ∧
      (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun t ↦ uStar t j))) ∧
      (∀ t ≥ 0, uStar t ∈ V) ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0 ∧
      (∀ t ≥ 0, ∀ u : ℝ → Fin 2 → ℝ,
        (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j))) →
        (∀ s ≥ 0, u s ∈ V) →
        linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t) ∧
      ¬ (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tStar)), uStar t ∈ V.extremePoints ℝ) ∧
      ¬ HasFiniteVertexSwitchingsOn V tStar uStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), -2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1
  let z₀ : Fin 2 → ℝ := ![1, 0]
  let tStar : ℝ := Real.log 2
  let uStar : ℝ → Fin 2 → ℝ := fun _ ↦ ![-1, 0]
  have htStar_pos : 0 < tStar := Real.log_pos (by norm_num)
  have hVbox :=
    PaperLib.Convex.isCompactPolyhedron_box (a := fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  have hexp_eval : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, -Real.exp (-(t - s))) = Real.exp (-t) - 1 :=
    fun t ↦ by
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun r : ℝ ↦ -Real.exp (r - t)) (-Real.exp (-(t - s))) s := fun s _ ↦ by
        have hd :=
          (HasDerivAt.scomp s (Real.hasDerivAt_exp (s - t)) ((hasDerivAt_id s).sub_const t)).neg
        refine hd.congr_deriv ?_; ring_nf
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable
          (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).neg 0 t)
      linarith [show -Real.exp (t - t) - -Real.exp (0 - t) = Real.exp (-t) - 1 by
        simp [sub_self, Real.exp_zero]; ring]
  have huStar_steer : linearVariationOfConstants A (fun s ↦ B *ᵥ uStar s) 0 z₀ tStar = 0 := by
    ext i
    rw [linearVariationOfConstants_diagonal_coord ![(-1 : ℝ), -2] (fun j ↦
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (B *ᵥ ![-1, 0]) j) volume 0 tStar))
      z₀ i]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, B, one_mulVec, z₀, mul_one, mul_neg_one,
        Pi.zero_apply]
      rw [hexp_eval tStar, show Real.exp (-tStar) = 1 / 2 by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]; ring
    · simp [z₀, B]
  have huStar_opt : ∀ t ≥ 0, ∀ u : ℝ → Fin 2 → ℝ,
      (∀ j, Measurable ((Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j))) →
      (∀ s ≥ 0, u s ∈ V) →
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 z₀ t = 0 → tStar ≤ t := by
    intro t ht u hu_meas hu_mem hsteer
    have hu_adm : IsAdmissibleCtrl V u := ⟨hu_meas, hu_mem⟩
    have h0_int := intervalIntegrable_coord hVbox.isCompact hu_adm ht 0
    have hbu_int : ∀ j : Fin 2, IntervalIntegrable (fun s ↦ (B *ᵥ u s) j) volume 0 t := by
      simpa [B] using intervalIntegrable_coord hVbox.isCompact hu_adm ht
    have h0 := congrFun hsteer 0
    rw [linearVariationOfConstants_diagonal_coord ![(-1 : ℝ), -2] hbu_int z₀ 0] at h0
    simp only [Matrix.cons_val_zero, z₀, mul_one, B, one_mulVec, Pi.zero_apply] at h0
    have hm : ContinuousOn (fun s ↦ Real.exp (-(t - s))) (Set.uIcc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
    have h1_int : IntervalIntegrable (fun s ↦ -Real.exp (-(t - s))) volume 0 t :=
      Continuous.intervalIntegrable
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).neg 0 t
    have h2_int : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * u s 0) volume 0 t :=
      (h0_int.continuousOn_smul hm).congr fun s _ ↦ by simp [smul_eq_mul]
    have hmono : (∫ s in (0 : ℝ)..t, -Real.exp (-(t - s))) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * u s 0 :=
      intervalIntegral.integral_mono_on ht h1_int h2_int fun s hs ↦ by
        have hpos : 0 ≤ Real.exp (-(t - s)) := (Real.exp_pos (-(t - s))).le
        have h1 := mul_le_mul_of_nonneg_left (hu_mem s hs.1 0 (Set.mem_univ 0)).1 hpos
        linarith
    have h0' : Real.exp (-t) + ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * u s 0 = 0 := by
      simpa [mul_neg_one, neg_mul] using h0
    have hle_exp : 2 * Real.exp (-t) ≤ 1 := by linarith [hexp_eval t]
    have hexp_le : 2 ≤ Real.exp t := by
      rw [Real.exp_neg] at hle_exp
      calc (2 : ℝ) = 2 * ((Real.exp t)⁻¹ * Real.exp t) := by
            rw [inv_mul_cancel₀ (Real.exp_pos t).ne', mul_one]
        _ ≤ 1 * Real.exp t := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos t).le
        _ = Real.exp t := one_mul _
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp_le
  have hnot_ext : ¬ (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 tStar)), uStar t ∈ V.extremePoints ℝ) := by
    intro hae
    have hne0 : volume (Set.Ioo 0 tStar) ≠ 0 := by rw [Real.volume_Ioo]; simp [htStar_pos]
    have hpos : (volume.restrict (Set.Ioo 0 tStar)) Set.univ ≠ 0 := by
      simpa [Measure.restrict_apply] using hne0
    have : NeZero (volume.restrict (Set.Ioo 0 tStar)) := ⟨fun h ↦ hpos (by simp [h])⟩
    obtain ⟨t, ht⟩ := hae.exists
    have h1 := (PaperLib.Convex.mem_extremePoints_box_iff (a := fun _ : Fin 2 ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one)).mp ht 1
    norm_num [uStar] at h1
  exact ⟨A, B, V, z₀, tStar, uStar, hVbox, not_isInGeneralPosition_fin_two_diagonal_one,
    fun h ↦ by have := congrFun h 0; norm_num [z₀] at this, htStar_pos,
    fun _ ↦ measurable_const, fun _ _ j _ ↦ by fin_cases j <;> norm_num [uStar],
    huStar_steer, huStar_opt, hnot_ext, fun hsw ↦ hnot_ext (hsw.ae_mem_extremePoints htStar_pos)⟩

end Witnesses

end PaperLib.Matrix
