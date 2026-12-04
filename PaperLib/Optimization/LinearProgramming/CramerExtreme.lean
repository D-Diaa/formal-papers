module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Order.PiLex
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Polyhedral Sensitivity, Extreme-Point Cramer Formulae, and Cut Polynomials

This module develops extreme-point foundations, representation-independent lexicographic LP tie
breaking, and multivariate Cramer sensitivity polynomials for bounded real polyhedral linear
programs under finite linear cut families `cuts : Fin K → (Fin n → ℝ) × ℝ`:

- Characterization of nonempty bounded half-space polyhedra `A.halfspacePolyhedron b`:
  trivial kernel of `A`, spanning of `Fin n → ℝ` by the rows of `A`, the minimal constraint
  count `1 ≤ n → n + 1 ≤ m` (`halfspacePolyhedron_nonempty_bounded_span`,
  `halfspacePolyhedron_nonempty_bounded_card_rows`), and sharpness `fin_two_two_rows_unbounded`.
- Cramer representation and cardinality bound `≤ m ^ n` for extreme points of any real half-space
  polyhedron via invertible `n × n` row submatrices
  (`exists_emb_cramer_of_mem_extremePoints_halfspacePolyhedron`,
  `ncard_extremePoints_halfspacePolyhedron_le`), building on upstream
  `Matrix.finite_extremePoints_halfspacePolyhedron` and
  `Matrix.convexHull_extremePoints_halfspacePolyhedron`.
- Representation-independent lexicographic LP tie-breaking selector `polytopeLexOpt` with key
  `polytopeLexKey c x = toLex (c ⬝ᵥ x, toLex x)`, achieving maximum objective and lexicographic
  key across the entire polytope.
- Explicit coordinate packing `packCutsEquiv` / `packCuts` / `unpackCuts` and multivariate
  polynomials (`augDetPoly`, `augCramerPoly`, `edgeFeasPoly`, `objDiffPoly`, `coordDiffPoly`,
  `cutSepPoly`, `optObjDiffPoly`, `optCoordDiffPoly`) with exact evaluation and `totalDegree`
  bounds.

## Main declarations

- `Optimization.halfspacePolyhedron_nonempty_bounded_span`,
  `Optimization.halfspacePolyhedron_nonempty_bounded_card_rows`,
  `Optimization.fin_two_two_rows_unbounded`,
  `Optimization.exists_emb_cramer_of_mem_extremePoints_halfspacePolyhedron`,
  `Optimization.ncard_extremePoints_halfspacePolyhedron_le`: boundedness, row-count sharpness,
  and extreme-point Cramer representations for real half-space polyhedra.
- `Optimization.polytopeLexKey`, `Optimization.polytopeLexOpt`,
  `Optimization.polytopeLexOpt_mem_extremePoints`,
  `Optimization.polytopeLexOpt_isMaxOn_objective`,
  `Optimization.polytopeLexOpt_isMaxOn_lex`, `Optimization.polytopeLexOpt_eq_of_eq`:
  representation-independent lexicographic optimal vertex selector.
- `Optimization.packCutsEquiv`, `Optimization.packCuts`, `Optimization.unpackCuts`,
  `Optimization.augMatrix`, `Optimization.augRhs`, `Optimization.augDetPoly`,
  `Optimization.augCramerPoly`, `Optimization.edgeFeasPoly`, `Optimization.objDiffPoly`,
  `Optimization.coordDiffPoly`, `Optimization.cutSepPoly`, `Optimization.optObjDiffPoly`,
  `Optimization.optCoordDiffPoly`: stacked Cramer polynomial API.
-/

@[expose] public section

open scoped Matrix

namespace Optimization

/-! ### Section 1: Bounded half-space polyhedra, extreme points, and `polytopeLexOpt` -/

section ExtremePolytopes

private lemma ray_eq_zero_of_isBounded {n : ℕ} {P : Set (Fin n → ℝ)}
    (hbdd : Bornology.IsBounded P) {x₀ v : Fin n → ℝ}
    (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ P) :
    v = 0 := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall x₀
  ext j
  by_contra hvj
  have hpos : 0 < |v j| := abs_pos.mpr hvj
  let t : ℝ := (max C 0 + 1) / |v j|
  have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have hmem : x₀ + t • v ∈ Metric.closedBall x₀ C := hC (hray t ht)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hmem
  have hcoord : ‖(t • v) j‖ ≤ ‖t • v‖ := norm_le_pi_norm (t • v) j
  have heval : ‖(t • v) j‖ = max C 0 + 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hpos.ne'
  have hle : max C 0 + 1 ≤ C := (heval ▸ hcoord).trans hmem
  linarith [le_max_left C 0]

private lemma span_eq_top_of_forall_dotProduct_eq_zero {ι : Type*} {n : ℕ}
    (v : ι → Fin n → ℝ) (hker : ∀ w : Fin n → ℝ, (∀ i, v i ⬝ᵥ w = 0) → w = 0) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  by_contra hlt
  obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
  let w : Fin n → ℝ := fun j ↦ φ (Pi.single j 1)
  have hdot (u : Fin n → ℝ) : u ⬝ᵥ w = φ u := by
    conv_rhs => rw [pi_eq_sum_univ' u]
    simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
  have hw_zero : w = 0 := hker w fun i ↦ by
    rw [hdot (v i)]
    have hmem : v i ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem hmem)
  refine hφ_ne (LinearMap.ext fun u ↦ ?_)
  rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]

private lemma det_ne_zero_of_linearIndependent_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hli : LinearIndependent ℝ (fun i : Fin n ↦ M i)) :
    M.det ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_apply (k : Fin n) : b k = M k := by
    simp [b]
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k ↦ b.repr (Pi.single r 1) k
  have hCM : C * M = 1 := by
    refine Matrix.ext fun r j ↦ ?_
    have hsum := congrFun (b.sum_repr (Pi.single r 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply, Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [C, Matrix.of_apply, eq_comm] using hsum
  intro hdet0
  have h1 : (1 : ℝ) = C.det * M.det := by
    rw [← Matrix.det_one (n := Fin n), ← hCM, Matrix.det_mul]
  rw [hdet0, mul_zero] at h1
  exact one_ne_zero h1

private lemma linearIndependent_rows_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : M.det ≠ 0) :
    LinearIndependent ℝ (fun i : Fin n ↦ M i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hMc : Mᵀ *ᵥ c = 0 := by
    ext j
    have hj := congrFun hc j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm] using hj
  have hadj := congrArg (Mᵀ.adjugate *ᵥ ·) hMc
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
  intro i
  exact (mul_eq_zero.mp (congrFun hadj i)).resolve_left hdet

private lemma cramer_eq_det_smul_of_mulVec_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {rhs x : Fin n → ℝ} (hdet : M.det ≠ 0) (hmul : M *ᵥ x = rhs) :
    x = M.det⁻¹ • M.cramer rhs := by
  have hc : M.adjugate *ᵥ rhs = M.det • x := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Matrix.cramer_eq_adjugate_mulVec] at hc
  ext r
  have hr := congrFun hc r
  simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
  rw [hr, inv_mul_cancel_left₀ hdet]

/-- If `P = A.halfspacePolyhedron b` is nonempty and bounded in `Fin n → ℝ`, then `A` has trivial
kernel, the rows of `A` span `Fin n → ℝ`, and `1 ≤ n → n + 1 ≤ m`. -/
theorem halfspacePolyhedron_nonempty_bounded_span {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    (∀ w : Fin n → ℝ, A *ᵥ w = 0 → w = 0) ∧
      Submodule.span ℝ (Set.range A) = ⊤ ∧
      (1 ≤ n → n + 1 ≤ m) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hker : ∀ w : Fin n → ℝ, A *ᵥ w = 0 → w = 0 := by
    intro w hw
    refine ray_eq_zero_of_isBounded hbdd (x₀ := x₀) fun t _ i ↦ ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, smul_zero, add_zero]
    exact hx₀ i
  have hspan : Submodule.span ℝ (Set.range A) = ⊤ :=
    span_eq_top_of_forall_dotProduct_eq_zero A fun w hw ↦ hker w (funext hw)
  have hlinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact hker
  have hle : n ≤ m := by
    have hfr := LinearMap.finrank_le_finrank_of_injective hlinj
    simpa [Module.finrank_fin_fun] using hfr
  refine ⟨hker, hspan, fun hn ↦ ?_⟩
  by_contra hlt
  have hm_eq : m = n := by omega
  subst hm_eq
  have hsurj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hlinj
  obtain ⟨v, hv⟩ := hsurj (fun _ : Fin m ↦ (-1 : ℝ))
  have hv0 : v = 0 := ray_eq_zero_of_isBounded hbdd (x₀ := x₀) fun t ht i ↦ by
    have hvi : (A *ᵥ v) i = -1 := congrFun hv i
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hvi]
    have hx₀i : (A *ᵥ x₀) i ≤ b i := hx₀ i
    linarith
  have hbad : (A *ᵥ (0 : Fin m → ℝ)) ⟨0, hn⟩ = -1 := by
    rw [← hv0]
    exact congrFun hv ⟨0, hn⟩
  rw [Matrix.mulVec_zero, Pi.zero_apply] at hbad
  linarith

/-- Minimal constraint count for a nonempty bounded real half-space polyhedron in positive
dimension `1 ≤ n`. -/
theorem halfspacePolyhedron_nonempty_bounded_card_rows {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) (hn : 1 ≤ n) :
    n + 1 ≤ m :=
  (halfspacePolyhedron_nonempty_bounded_span hne hbdd).2.2 hn

/-- Row-count sharpness: every nonempty 2-row half-space polyhedron in `Fin 2 → ℝ` is unbounded. -/
theorem fin_two_two_rows_unbounded (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty) : ¬ Bornology.IsBounded (A.halfspacePolyhedron b) :=
  fun hbdd ↦ by
    have hle := halfspacePolyhedron_nonempty_bounded_card_rows hne hbdd (by omega); omega

/-- Helper: given an index type `ι` with map `v : ι → Fin n → ℝ`, a subset `J ⊆ ι` on which `v` is
linearly independent, and a subset `I ⊆ ι` such that `v '' (I ∪ J)` spans `Fin n → ℝ`, we can
extract a complementary subset `I' ⊆ I` forming a basis of `Fin n → ℝ` together with `J`. -/
private lemma exists_linearIndepOn_complement_basis {ι : Type*} {n : ℕ} (v : ι → Fin n → ℝ)
    {J I : Set ι} (hJ : LinearIndepOn ℝ v J)
    (hspan : Submodule.span ℝ (v '' (I ∪ J)) = ⊤) :
    ∃ I' ⊆ I, Disjoint I' J ∧ LinearIndepOn ℝ v (I' ∪ J) ∧
      Submodule.span ℝ (v '' (I' ∪ J)) = ⊤ := by
  classical
  obtain ⟨B, hBsub, hJB, hBspan, hBli⟩ :=
    exists_linearIndepOn_extension hJ (Set.subset_union_right (s := I) (t := J))
  refine ⟨B \ J, fun x hx ↦ ((hBsub hx.1).resolve_right hx.2), disjoint_sdiff_self_left, ?_, ?_⟩
  · simpa [Set.sdiff_union_of_subset hJB] using hBli
  · rw [Set.sdiff_union_of_subset hJB, ← top_le_iff, ← hspan, Submodule.span_le]
    exact hBspan

/-- Every extreme point of a real half-space polyhedron `A.halfspacePolyhedron b` is uniquely
determined by Cramer's rule on an invertible `n × n` row submatrix `A.submatrix f id` for an
embedding `f : Fin n ↪ Fin m`. -/
theorem exists_emb_cramer_of_mem_extremePoints_halfspacePolyhedron {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)) :
    ∃ f : Fin n ↪ Fin m,
      (A.submatrix f id).det ≠ 0 ∧
      x = (A.submatrix f id).det⁻¹ • (A.submatrix f id).cramer (b ∘ f) := by
  classical
  obtain ⟨_, hker⟩ := Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hx
  let I : Set (Fin m) := {i | (A *ᵥ x) i = b i}
  have hspanI : Submodule.span ℝ (A '' (I ∪ ∅)) = ⊤ := by
    rw [Set.union_empty]
    have hsp := span_eq_top_of_forall_dotProduct_eq_zero (fun i : I ↦ A i.1) fun w hw ↦
      hker w fun i hi ↦ hw ⟨i, hi⟩
    have himg : Set.range (fun i : I ↦ A i.1) = A '' I := by
      ext y
      simp only [Set.mem_range, Subtype.exists, exists_prop]
      rfl
    rwa [← himg]
  obtain ⟨B, hBI, _, hBli, hBspan⟩ :=
    exists_linearIndepOn_complement_basis A (linearIndepOn_empty ℝ A) hspanI
  rw [Set.union_empty] at hBli hBspan
  let Bf : Finset (Fin m) := B.toFinset
  have hBli' : LinearIndependent ℝ (fun i : B ↦ A i.1) := hBli.linearIndependent
  have hBspan' : Submodule.span ℝ (Set.range (fun i : B ↦ A i.1)) = ⊤ := by
    have himg : Set.range (fun i : B ↦ A i.1) = A '' B := by
      ext y
      simp only [Set.mem_range, Subtype.exists, exists_prop]
      rfl
    rwa [himg]
  let basB : Module.Basis B ℝ (Fin n → ℝ) := Module.Basis.mk hBli' hBspan'.ge
  have hcard : Bf.card = n := by
    rw [Set.toFinset_card B, ← Module.finrank_eq_card_basis basB, Module.finrank_fin_fun]
  let f₀ : Fin n ↪o Fin m := Bf.orderEmbOfFin hcard
  let f : Fin n ↪ Fin m := f₀.toEmbedding
  have hfrange : ∀ k : Fin n, f k ∈ B := fun k ↦ by
    have hm : f₀ k ∈ Bf := Bf.orderEmbOfFin_mem hcard k
    simpa [f, Bf] using hm
  have hfinj : Function.Injective (fun k : Fin n ↦ (⟨f k, hfrange k⟩ : B)) := by
    intro k₁ k₂ hk
    exact f₀.injective (Subtype.mk.inj hk)
  have hfli : LinearIndependent ℝ (fun k : Fin n ↦ (A.submatrix f id) k) := by
    have heq : (fun k : Fin n ↦ (A.submatrix f id) k) =
        (fun i : B ↦ A i.1) ∘ (fun k : Fin n ↦ ⟨f k, hfrange k⟩) := by
      ext k r
      simp [Matrix.submatrix_apply]
    rw [heq]
    exact hBli'.comp (fun k : Fin n ↦ ⟨f k, hfrange k⟩) hfinj
  have hdet : (A.submatrix f id).det ≠ 0 :=
    det_ne_zero_of_linearIndependent_rows (A.submatrix f id) hfli
  have hmul : (A.submatrix f id) *ᵥ x = b ∘ f := by
    ext k
    have hfk : f k ∈ I := hBI (hfrange k)
    dsimp [I] at hfk
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hfk
  exact ⟨f, hdet, cramer_eq_det_smul_of_mulVec_eq hdet hmul⟩

/-- The number of extreme points of a real half-space polyhedron `A.halfspacePolyhedron b` in
`Fin n → ℝ` is at most `m ^ n`. -/
theorem ncard_extremePoints_halfspacePolyhedron_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).ncard ≤ m ^ n := by
  let evalF : (Fin n → Fin m) → (Fin n → ℝ) := fun f ↦
    (A.submatrix f id).det⁻¹ • (A.submatrix f id).cramer (b ∘ f)
  have hsub : Set.extremePoints ℝ (A.halfspacePolyhedron b) ⊆ Set.range evalF := by
    intro x hx
    obtain ⟨f, _, rfl⟩ := exists_emb_cramer_of_mem_extremePoints_halfspacePolyhedron hx
    exact ⟨f, rfl⟩
  calc
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).ncard ≤ (Set.range evalF).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range evalF)
    _ = (evalF '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin n → Fin m)).ncard := Set.ncard_image_le Set.finite_univ
    _ = m ^ n := by simp

/-- Lexicographic tie-breaking objective key `(c ⬝ᵥ x, toLex x)` on `Fin n → ℝ`. -/
def polytopeLexKey {n : ℕ} (c x : Fin n → ℝ) : ℝ ×ₗ Lex (Fin n → ℝ) :=
  toLex (c ⬝ᵥ x, toLex x)

/-- Definitional equality for `polytopeLexKey`. -/
lemma polytopeLexKey_def {n : ℕ} (c x : Fin n → ℝ) :
    polytopeLexKey c x = toLex (c ⬝ᵥ x, toLex x) :=
  rfl

@[simp]
lemma polytopeLexKey_fst {n : ℕ} (c x : Fin n → ℝ) :
    (ofLex (polytopeLexKey c x)).1 = c ⬝ᵥ x :=
  rfl

@[simp]
lemma polytopeLexKey_snd {n : ℕ} (c x : Fin n → ℝ) :
    ofLex (ofLex (polytopeLexKey c x)).2 = x :=
  rfl

/-- `polytopeLexKey c` is injective for every `c : Fin n → ℝ`. -/
theorem polytopeLexKey_injective {n : ℕ} (c : Fin n → ℝ) :
    Function.Injective (polytopeLexKey c) := by
  intro x y hxy
  have h := congrArg (fun k ↦ ofLex (ofLex k).2) hxy
  simpa using h

/-- Order characterization for `polytopeLexKey c`. -/
theorem polytopeLexKey_le_iff {n : ℕ} {c x y : Fin n → ℝ} :
    polytopeLexKey c x ≤ polytopeLexKey c y ↔
      c ⬝ᵥ x < c ⬝ᵥ y ∨ c ⬝ᵥ x = c ⬝ᵥ y ∧ toLex x ≤ toLex y :=
  Prod.Lex.toLex_le_toLex

/-- Strict order characterization for `polytopeLexKey c`. -/
theorem polytopeLexKey_lt_iff {n : ℕ} {c x y : Fin n → ℝ} :
    polytopeLexKey c x < polytopeLexKey c y ↔
      c ⬝ᵥ x < c ⬝ᵥ y ∨ c ⬝ᵥ x = c ⬝ᵥ y ∧ toLex x < toLex y :=
  Prod.Lex.toLex_lt_toLex

private lemma polytopeLexKey_convex_comb_le {n : ℕ} {c x₁ x₂ xStar : Fin n → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : polytopeLexKey c x₁ ≤ polytopeLexKey c xStar)
    (h₂ : polytopeLexKey c x₂ ≤ polytopeLexKey c xStar) :
    polytopeLexKey c (a • x₁ + b • x₂) ≤ polytopeLexKey c xStar := by
  rw [polytopeLexKey_le_iff] at h₁ h₂ ⊢
  have hobj₁ : c ⬝ᵥ x₁ ≤ c ⬝ᵥ xStar := h₁.elim le_of_lt fun h ↦ h.1.le
  have hobj₂ : c ⬝ᵥ x₂ ≤ c ⬝ᵥ xStar := h₂.elim le_of_lt fun h ↦ h.1.le
  have hsum_star : a * (c ⬝ᵥ xStar) + b * (c ⬝ᵥ xStar) = c ⬝ᵥ xStar := by
    rw [← add_mul, hab, one_mul]
  have ha_mul : a * (c ⬝ᵥ x₁) ≤ a * (c ⬝ᵥ xStar) := mul_le_mul_of_nonneg_left hobj₁ ha
  have hb_mul : b * (c ⬝ᵥ x₂) ≤ b * (c ⬝ᵥ xStar) := mul_le_mul_of_nonneg_left hobj₂ hb
  have hobj : c ⬝ᵥ (a • x₁ + b • x₂) ≤ c ⬝ᵥ xStar := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  rcases hobj.eq_or_lt with heq | hlt
  · right
    refine ⟨heq, ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_add] at heq ⊢
      exact h₂.elim (fun hlt' ↦ absurd heq hlt'.ne) fun h ↦ h.2
    · rcases hb.eq_or_lt with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp only [zero_smul, one_smul, add_zero] at heq ⊢
        exact h₁.elim (fun hlt' ↦ absurd heq hlt'.ne) fun h ↦ h.2
      · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at heq
        have heq₁ : c ⬝ᵥ x₁ = c ⬝ᵥ xStar := by
          by_contra hne₁
          have hlt₁ : a * (c ⬝ᵥ x₁) < a * (c ⬝ᵥ xStar) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_ne hobj₁ hne₁) ha_pos
          linarith
        have heq₂ : c ⬝ᵥ x₂ = c ⬝ᵥ xStar := by
          by_contra hne₂
          have hlt₂ : b * (c ⬝ᵥ x₂) < b * (c ⬝ᵥ xStar) :=
            mul_lt_mul_of_pos_left (lt_of_le_of_ne hobj₂ hne₂) hb_pos
          linarith
        have hl₁ : toLex x₁ ≤ toLex xStar := h₁.elim (fun hlt' ↦ by linarith) fun h ↦ h.2
        have hl₂ : toLex x₂ ≤ toLex xStar := h₂.elim (fun hlt' ↦ by linarith) fun h ↦ h.2
        by_cases hsame : x₁ = xStar ∧ x₂ = xStar
        · rcases hsame with ⟨rfl, rfl⟩
          rw [← add_smul, hab, one_smul]
        · push Not at hsame
          let S : Finset (Fin n) := Finset.univ.filter fun r ↦ x₁ r ≠ xStar r ∨ x₂ r ≠ xStar r
          have hSne : S.Nonempty := by
            by_contra hSe
            rw [Finset.not_nonempty_iff_eq_empty] at hSe
            have hx₁ : x₁ = xStar := funext fun r ↦ by
              by_contra hne
              have hr : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl hne⟩
              rw [hSe] at hr
              exact Finset.notMem_empty r hr
            exact hsame hx₁ (funext fun r ↦ by
              by_contra hne
              have hr : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inr hne⟩
              rw [hSe] at hr
              exact Finset.notMem_empty r hr)
          let r₀ := S.min' hSne
          have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hSne
          have hpref : ∀ j < r₀, x₁ j = xStar j ∧ x₂ j = xStar j := by
            intro j hj
            by_contra hnot
            rw [not_and_or] at hnot
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
            exact (Finset.min'_le S j hjS).not_gt hj
          have hle₁ : x₁ r₀ ≤ xStar r₀ := by
            rcases hl₁.eq_or_lt with heq_l | ⟨k, hk_pref, hk_lt⟩
            · exact (congrFun (congrArg ofLex heq_l) r₀).le
            · change x₁ k < xStar k at hk_lt
              rcases lt_trichotomy k r₀ with hkr | rfl | hrk
              · exact False.elim (hk_lt.ne (hpref k hkr).1)
              · exact hk_lt.le
              · exact (hk_pref r₀ hrk).le
          have hle₂ : x₂ r₀ ≤ xStar r₀ := by
            rcases hl₂.eq_or_lt with heq_l | ⟨k, hk_pref, hk_lt⟩
            · exact (congrFun (congrArg ofLex heq_l) r₀).le
            · change x₂ k < xStar k at hk_lt
              rcases lt_trichotomy k r₀ with hkr | rfl | hrk
              · exact False.elim (hk_lt.ne (hpref k hkr).2)
              · exact hk_lt.le
              · exact (hk_pref r₀ hrk).le
          have hlt_r₀ : (a • x₁ + b • x₂) r₀ < xStar r₀ := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hcomb : a * x₁ r₀ + b * x₂ r₀ < (a + b) * xStar r₀ := by
              rcases (Finset.mem_filter.mp hr₀_mem).2 with hne₁ | hne₂
              · have hlt₁ : x₁ r₀ < xStar r₀ := lt_of_le_of_ne hle₁ hne₁
                nlinarith
              · have hlt₂ : x₂ r₀ < xStar r₀ := lt_of_le_of_ne hle₂ hne₂
                nlinarith
            rwa [hab, one_mul] at hcomb
          exact le_of_lt ⟨r₀, fun j hj ↦ by
            simp only [Pi.toLex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              (hpref j hj).1, (hpref j hj).2]
            linear_combination xStar j * hab, hlt_r₀⟩
  · exact Or.inl hlt

private lemma polytopeLexKey_lt_convex_comb {n : ℕ} {c w xStar : Fin n → ℝ}
    {t : ℝ} (ht0 : 0 < t) (hne : w ≠ xStar)
    (hle : polytopeLexKey c w ≤ polytopeLexKey c xStar) :
    polytopeLexKey c w < polytopeLexKey c ((1 - t) • w + t • xStar) := by
  rw [polytopeLexKey_le_iff] at hle
  rw [polytopeLexKey_lt_iff]
  rcases hle with hobj | ⟨hobj, hlex⟩
  · left
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  · right
    refine ⟨?_, ?_⟩
    · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hobj]
      ring
    · have hlt_lex : toLex w < toLex xStar := lt_of_le_of_ne hlex fun heq ↦
        hne (congrArg ofLex heq)
      obtain ⟨r₀, hr₀_pref, hr₀_lt⟩ := hlt_lex
      refine ⟨r₀, fun j hj ↦ ?_, ?_⟩
      · simp only [Pi.toLex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hj' : w j = xStar j := hr₀_pref j hj
        rw [hj']
        ring
      · simp only [Pi.toLex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hr₀_lt' : w r₀ < xStar r₀ := hr₀_lt
        nlinarith

/-- Representation-independent lexicographic optimal vertex selector on `P : Set (Fin n → ℝ)`:
if `Set.extremePoints ℝ P` is finite and nonempty, picks the unique extreme point maximizing
`polytopeLexKey c`; otherwise returns `0`. -/
noncomputable def polytopeLexOpt {n : ℕ} (P : Set (Fin n → ℝ)) (c : Fin n → ℝ) : Fin n → ℝ :=
  @dite _ ((Set.extremePoints ℝ P).Finite ∧ (Set.extremePoints ℝ P).Nonempty)
    (Classical.propDecidable _)
    (fun h ↦
      let keys := h.1.toFinset.image (polytopeLexKey c)
      have hk : keys.Nonempty := (h.1.toFinset_nonempty.mpr h.2).image _
      ofLex (ofLex (keys.max' hk)).2)
    (fun _ ↦ 0)

/-- Definitional equality for `polytopeLexOpt`. -/
lemma polytopeLexOpt_def {n : ℕ} (P : Set (Fin n → ℝ)) (c : Fin n → ℝ) :
    polytopeLexOpt P c =
      @dite _ ((Set.extremePoints ℝ P).Finite ∧ (Set.extremePoints ℝ P).Nonempty)
        (Classical.propDecidable _)
        (fun h ↦
          let keys := h.1.toFinset.image (polytopeLexKey c)
          have hk : keys.Nonempty := (h.1.toFinset_nonempty.mpr h.2).image _
          ofLex (ofLex (keys.max' hk)).2)
        (fun _ ↦ 0) :=
  rfl

/-- `polytopeLexOpt P c` only depends on the set `P` (completely representation-independent). -/
theorem polytopeLexOpt_eq_of_eq {n : ℕ} {P Q : Set (Fin n → ℝ)} (c : Fin n → ℝ) (hPQ : P = Q) :
    polytopeLexOpt P c = polytopeLexOpt Q c := by
  subst hPQ
  rfl

/-- When `Set.extremePoints ℝ P` is finite and nonempty, `polytopeLexOpt P c` is an extreme
point of `P`. -/
theorem polytopeLexOpt_mem_extremePoints {n : ℕ} {P : Set (Fin n → ℝ)} (c : Fin n → ℝ)
    (hfin : (Set.extremePoints ℝ P).Finite) (hne : (Set.extremePoints ℝ P).Nonempty) :
    polytopeLexOpt P c ∈ Set.extremePoints ℝ P := by
  rw [polytopeLexOpt_def]
  split_ifs with h
  · dsimp only
    set keys := h.1.toFinset.image (polytopeLexKey c)
    have hk : keys.Nonempty := (h.1.toFinset_nonempty.mpr h.2).image _
    obtain ⟨x, hx, hkx⟩ := Finset.mem_image.mp (Finset.max'_mem keys hk)
    have hxeq : ofLex (ofLex (keys.max' hk)).2 = x := by
      rw [← hkx]
      rfl
    rw [hxeq]
    exact h.1.mem_toFinset.mp hx
  · exact absurd ⟨hfin, hne⟩ h

/-- When `Set.extremePoints ℝ P` is finite and nonempty, `polytopeLexOpt P c` belongs to `P`. -/
theorem polytopeLexOpt_mem {n : ℕ} {P : Set (Fin n → ℝ)} (c : Fin n → ℝ)
    (hfin : (Set.extremePoints ℝ P).Finite) (hne : (Set.extremePoints ℝ P).Nonempty) :
    polytopeLexOpt P c ∈ P :=
  extremePoints_subset (polytopeLexOpt_mem_extremePoints c hfin hne)

/-- `polytopeLexOpt P c` maximizes `polytopeLexKey c` over `Set.extremePoints ℝ P`. -/
theorem polytopeLexOpt_isMaxOn_extremePoints {n : ℕ} {P : Set (Fin n → ℝ)} (c : Fin n → ℝ)
    (hfin : (Set.extremePoints ℝ P).Finite) (hne : (Set.extremePoints ℝ P).Nonempty) :
    IsMaxOn (polytopeLexKey c) (Set.extremePoints ℝ P) (polytopeLexOpt P c) := by
  intro y hy
  rw [polytopeLexOpt_def]
  split_ifs with h
  · dsimp only
    set keys := h.1.toFinset.image (polytopeLexKey c)
    have hk : keys.Nonempty := (h.1.toFinset_nonempty.mpr h.2).image _
    obtain ⟨x, _, hkx⟩ := Finset.mem_image.mp (Finset.max'_mem keys hk)
    have hxeq : ofLex (ofLex (keys.max' hk)).2 = x := by
      rw [← hkx]
      rfl
    change polytopeLexKey c y ≤ polytopeLexKey c (ofLex (ofLex (keys.max' hk)).2)
    rw [hxeq, hkx]
    exact Finset.le_max' keys _ (Finset.mem_image_of_mem _ (h.1.mem_toFinset.mpr hy))
  · exact absurd ⟨hfin, hne⟩ h

/-- Whenever `P = convexHull ℝ (Set.extremePoints ℝ P)` and `Set.extremePoints ℝ P` is finite and
nonempty, `polytopeLexOpt P c` maximizes `polytopeLexKey c` over the entire set `P`. -/
theorem polytopeLexOpt_isMaxOn_lex_of_convexHull {n : ℕ} {P : Set (Fin n → ℝ)} (c : Fin n → ℝ)
    (hfin : (Set.extremePoints ℝ P).Finite) (hne : (Set.extremePoints ℝ P).Nonempty)
    (hconv : convexHull ℝ (Set.extremePoints ℝ P) = P) :
    IsMaxOn (polytopeLexKey c) P (polytopeLexOpt P c) := by
  have hmax_ext := polytopeLexOpt_isMaxOn_extremePoints c hfin hne
  have hconvex_sub :
      Convex ℝ {y : Fin n → ℝ | polytopeLexKey c y ≤ polytopeLexKey c (polytopeLexOpt P c)} :=
    fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ polytopeLexKey_convex_comb_le ha hb hab hy₁ hy₂
  have hsub :
      P ⊆ {y : Fin n → ℝ | polytopeLexKey c y ≤ polytopeLexKey c (polytopeLexOpt P c)} := by
    conv_lhs => rw [← hconv]
    exact convexHull_min (fun z hz ↦ hmax_ext hz) hconvex_sub
  exact fun y hy ↦ hsub hy

/-- For any nonempty bounded real half-space polyhedron `P = A.halfspacePolyhedron b`,
`polytopeLexOpt P c` maximizes `polytopeLexKey c` over all of `P`. -/
theorem polytopeLexOpt_isMaxOn_lex {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (c : Fin n → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    IsMaxOn (polytopeLexKey c) (A.halfspacePolyhedron b)
      (polytopeLexOpt (A.halfspacePolyhedron b) c) := by
  have hcomp : IsCompact (A.halfspacePolyhedron b) :=
    Metric.isCompact_of_isClosed_isBounded (A.isClosed_halfspacePolyhedron b) hbdd
  exact polytopeLexOpt_isMaxOn_lex_of_convexHull c
    (Matrix.finite_extremePoints_halfspacePolyhedron A b)
    (hcomp.extremePoints_nonempty hne)
    (Matrix.convexHull_extremePoints_halfspacePolyhedron hbdd)

/-- For any nonempty bounded real half-space polyhedron `P = A.halfspacePolyhedron b`,
`polytopeLexOpt P c` maximizes the linear objective `x ↦ c ⬝ᵥ x` over `P`. -/
theorem polytopeLexOpt_isMaxOn_objective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (c : Fin n → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    IsMaxOn (fun x ↦ c ⬝ᵥ x) (A.halfspacePolyhedron b)
      (polytopeLexOpt (A.halfspacePolyhedron b) c) := by
  intro y hy
  exact Prod.Lex.monotone_fst _ _ (polytopeLexOpt_isMaxOn_lex c hne hbdd hy)

/-- Uniqueness characterization of `polytopeLexOpt`: any point in `P` maximizing `polytopeLexKey c`
on `P` equals `polytopeLexOpt P c`. -/
theorem eq_polytopeLexOpt_of_isMaxOn_lex {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c x : Fin n → ℝ} (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (hx : x ∈ A.halfspacePolyhedron b)
    (hmax : IsMaxOn (polytopeLexKey c) (A.halfspacePolyhedron b) x) :
    x = polytopeLexOpt (A.halfspacePolyhedron b) c := by
  have hcomp : IsCompact (A.halfspacePolyhedron b) :=
    Metric.isCompact_of_isClosed_isBounded (A.isClosed_halfspacePolyhedron b) hbdd
  have hopt_mem : polytopeLexOpt (A.halfspacePolyhedron b) c ∈ A.halfspacePolyhedron b :=
    polytopeLexOpt_mem c (Matrix.finite_extremePoints_halfspacePolyhedron A b)
      (hcomp.extremePoints_nonempty hne)
  exact polytopeLexKey_injective c
    (le_antisymm (polytopeLexOpt_isMaxOn_lex c hne hbdd hx) (hmax hopt_mem))

end ExtremePolytopes

/-! ### Section 2: Cut coordinate packing, stacked Cramer systems, and sensitivity polynomials -/

section CramerPolynomials

/-- Variable index in `Fin (K * (n + 1))` corresponding to `(cuts j).1 r`. -/
def cutAlphaVar {K n : ℕ} (j : Fin K) (r : Fin n) : Fin (K * (n + 1)) :=
  finProdFinEquiv (j, r.castSucc)

/-- Variable index in `Fin (K * (n + 1))` corresponding to `(cuts j).2`. -/
def cutBetaVar {K n : ℕ} (j : Fin K) : Fin (K * (n + 1)) :=
  finProdFinEquiv (j, Fin.last n)

lemma cutAlphaVar_def {K n : ℕ} (j : Fin K) (r : Fin n) :
    cutAlphaVar j r = finProdFinEquiv (j, r.castSucc) :=
  rfl

lemma cutBetaVar_def {K n : ℕ} (j : Fin K) :
    cutBetaVar (n := n) j = finProdFinEquiv (j, Fin.last n) :=
  rfl

/-- Equivalence packing `K` affine cuts `Fin K → (Fin n → ℝ) × ℝ` into `Fin (K * (n + 1)) → ℝ`. -/
def packCutsEquiv (K n : ℕ) :
    (Fin K → (Fin n → ℝ) × ℝ) ≃ (Fin (K * (n + 1)) → ℝ) where
  toFun cuts idx :=
    let p := finProdFinEquiv.symm idx
    Fin.lastCases (cuts p.1).2 (cuts p.1).1 p.2
  invFun y j := (fun r : Fin n ↦ y (cutAlphaVar j r), y (cutBetaVar j))
  left_inv cuts := by
    ext j r
    · simp [cutAlphaVar]
    · simp [cutBetaVar]
  right_inv y := by
    ext idx
    obtain ⟨⟨j, q⟩, hq⟩ : ∃ p : Fin K × Fin (n + 1), finProdFinEquiv p = idx :=
      ⟨finProdFinEquiv.symm idx, finProdFinEquiv.apply_symm_apply idx⟩
    subst hq
    simp only [Equiv.symm_apply_apply]
    refine Fin.lastCases ?_ (fun r ↦ ?_) q
    · simp [cutBetaVar]
    · simp [cutAlphaVar]

/-- Pack `K` linear cuts `Fin K → (Fin n → ℝ) × ℝ` into `Fin (K * (n + 1)) → ℝ`. -/
def packCuts {K n : ℕ} (cuts : Fin K → (Fin n → ℝ) × ℝ) : Fin (K * (n + 1)) → ℝ :=
  packCutsEquiv K n cuts

/-- Unpack `y : Fin (K * (n + 1)) → ℝ` into `K` linear cuts `Fin K → (Fin n → ℝ) × ℝ`. -/
def unpackCuts {K n : ℕ} (y : Fin (K * (n + 1)) → ℝ) : Fin K → (Fin n → ℝ) × ℝ :=
  (packCutsEquiv K n).symm y

lemma packCuts_def {K n : ℕ} (cuts : Fin K → (Fin n → ℝ) × ℝ) :
    packCuts cuts = packCutsEquiv K n cuts :=
  rfl

lemma unpackCuts_def {K n : ℕ} (y : Fin (K * (n + 1)) → ℝ) :
    unpackCuts y = (packCutsEquiv K n).symm y :=
  rfl

@[simp]
lemma packCuts_unpackCuts {K n : ℕ} (y : Fin (K * (n + 1)) → ℝ) :
    packCuts (unpackCuts y) = y :=
  (packCutsEquiv K n).apply_symm_apply y

@[simp]
lemma unpackCuts_packCuts {K n : ℕ} (cuts : Fin K → (Fin n → ℝ) × ℝ) :
    unpackCuts (packCuts cuts) = cuts :=
  (packCutsEquiv K n).symm_apply_apply cuts

@[simp]
lemma unpackCuts_fst {K n : ℕ} (y : Fin (K * (n + 1)) → ℝ) (j : Fin K) (r : Fin n) :
    (unpackCuts y j).1 r = y (cutAlphaVar j r) :=
  rfl

@[simp]
lemma unpackCuts_snd {K n : ℕ} (y : Fin (K * (n + 1)) → ℝ) (j : Fin K) :
    (unpackCuts y j).2 = y (cutBetaVar j) :=
  rfl

@[simp]
lemma packCuts_cutAlphaVar {K n : ℕ} (cuts : Fin K → (Fin n → ℝ) × ℝ) (j : Fin K) (r : Fin n) :
    packCuts cuts (cutAlphaVar j r) = (cuts j).1 r := by
  rw [packCuts_def]
  dsimp [packCutsEquiv]
  rw [cutAlphaVar, Equiv.symm_apply_apply]
  simp

@[simp]
lemma packCuts_cutBetaVar {K n : ℕ} (cuts : Fin K → (Fin n → ℝ) × ℝ) (j : Fin K) :
    packCuts cuts (cutBetaVar j) = (cuts j).2 := by
  rw [packCuts_def]
  dsimp [packCutsEquiv]
  rw [cutBetaVar, Equiv.symm_apply_apply]
  simp

theorem continuous_packCuts {K n : ℕ} :
    Continuous (packCuts : (Fin K → (Fin n → ℝ) × ℝ) → (Fin (K * (n + 1)) → ℝ)) := by
  refine continuous_pi fun idx ↦ ?_
  dsimp [packCuts, packCutsEquiv]
  refine Fin.lastCases ?_ (fun r ↦ ?_) (finProdFinEquiv.symm idx).2
  · simp only [Fin.lastCases_last]
    exact (continuous_apply (finProdFinEquiv.symm idx).1).snd
  · simp only [Fin.lastCases_castSucc]
    exact (continuous_apply r).comp (continuous_apply (finProdFinEquiv.symm idx).1).fst

theorem continuous_unpackCuts {K n : ℕ} :
    Continuous (unpackCuts : (Fin (K * (n + 1)) → ℝ) → (Fin K → (Fin n → ℝ) × ℝ)) := by
  refine continuous_pi fun j ↦ ?_
  dsimp [unpackCuts, unpackCuts_def, packCutsEquiv]
  exact Continuous.prodMk (continuous_pi fun r ↦ continuous_apply (cutAlphaVar j r))
    (continuous_apply (cutBetaVar j))

/-- Stacked `n × n` matrix combining `n - k` rows from `A` (selected by `f : Fin (n - k) ↪o Fin m`)
with `k` cut-normal rows `α_sub : Fin k → Fin n → R`. -/
def augMatrix {R : Type*} {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) R)
    (f : Fin (n - k) ↪o Fin m) (α_sub : Fin k → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i ↦ Fin.append (fun a ↦ A (f a)) α_sub (i.cast (Nat.sub_add_cancel hk).symm)

lemma augMatrix_def {R : Type*} {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) R)
    (f : Fin (n - k) ↪o Fin m) (α_sub : Fin k → Fin n → R) :
    augMatrix hk A f α_sub =
      fun i ↦ Fin.append (fun a ↦ A (f a)) α_sub (i.cast (Nat.sub_add_cancel hk).symm) :=
  rfl

/-- Stacked `n`-vector combining `n - k` entries from `b` (selected by `f : Fin (n - k) ↪o Fin m`)
with `k` cut right-hand sides `β_sub : Fin k → R`. -/
def augRhs {R : Type*} {m n k : ℕ} (hk : k ≤ n) (b : Fin m → R)
    (f : Fin (n - k) ↪o Fin m) (β_sub : Fin k → R) : Fin n → R :=
  fun i ↦ Fin.append (fun a ↦ b (f a)) β_sub (i.cast (Nat.sub_add_cancel hk).symm)

lemma augRhs_def {R : Type*} {m n k : ℕ} (hk : k ≤ n) (b : Fin m → R)
    (f : Fin (n - k) ↪o Fin m) (β_sub : Fin k → R) :
    augRhs hk b f β_sub =
      fun i ↦ Fin.append (fun a ↦ b (f a)) β_sub (i.cast (Nat.sub_add_cancel hk).symm) :=
  rfl

@[simp]
lemma augMatrix_castAdd {R : Type*} {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) R)
    (f : Fin (n - k) ↪o Fin m) (α_sub : Fin k → Fin n → R) (a : Fin (n - k)) :
    augMatrix hk A f α_sub ((Fin.castAdd k a).cast (Nat.sub_add_cancel hk)) = A (f a) := by
  simp [augMatrix_def]

@[simp]
lemma augMatrix_natAdd {R : Type*} {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) R)
    (f : Fin (n - k) ↪o Fin m) (α_sub : Fin k → Fin n → R) (j : Fin k) :
    augMatrix hk A f α_sub ((Fin.natAdd (n - k) j).cast (Nat.sub_add_cancel hk)) = α_sub j := by
  simp [augMatrix_def]

@[simp]
lemma augRhs_castAdd {R : Type*} {m n k : ℕ} (hk : k ≤ n) (b : Fin m → R)
    (f : Fin (n - k) ↪o Fin m) (β_sub : Fin k → R) (a : Fin (n - k)) :
    augRhs hk b f β_sub ((Fin.castAdd k a).cast (Nat.sub_add_cancel hk)) = b (f a) := by
  simp [augRhs_def]

@[simp]
lemma augRhs_natAdd {R : Type*} {m n k : ℕ} (hk : k ≤ n) (b : Fin m → R)
    (f : Fin (n - k) ↪o Fin m) (β_sub : Fin k → R) (j : Fin k) :
    augRhs hk b f β_sub ((Fin.natAdd (n - k) j).cast (Nat.sub_add_cancel hk)) = β_sub j := by
  simp [augRhs_def]

theorem augMatrix_mulVec_eq_augRhs_iff {R : Type*} [CommSemiring R] {m n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) (f : Fin (n - k) ↪o Fin m)
    (α_sub : Fin k → Fin n → R) (β_sub : Fin k → R) (x : Fin n → R) :
    augMatrix hk A f α_sub *ᵥ x = augRhs hk b f β_sub ↔
      (∀ a : Fin (n - k), A (f a) ⬝ᵥ x = b (f a)) ∧ (∀ j : Fin k, α_sub j ⬝ᵥ x = β_sub j) := by
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun j ↦ ?_⟩
    · have ha := congrFun h ((Fin.castAdd k a).cast (Nat.sub_add_cancel hk))
      simpa [Matrix.mulVec] using ha
    · have hj := congrFun h ((Fin.natAdd (n - k) j).cast (Nat.sub_add_cancel hk))
      simpa [Matrix.mulVec] using hj
  · rintro ⟨hA, hα⟩
    ext i
    have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
      ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
    obtain ⟨q, rfl⟩ := hi
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q
    · simpa [Matrix.mulVec] using hA a
    · simpa [Matrix.mulVec] using hα j

private lemma mapMatrix_augMatrix {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {m n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) R) (f : Fin (n - k) ↪o Fin m)
    (α_sub : Fin k → Fin n → R) :
    φ.mapMatrix (augMatrix hk A f α_sub) =
      augMatrix hk (A.map φ) f (fun j r ↦ φ (α_sub j r)) := by
  ext i r
  change φ (augMatrix hk A f α_sub i r) = augMatrix hk (A.map φ) f (fun j s ↦ φ (α_sub j s)) i r
  have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
    ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
  obtain ⟨q, rfl⟩ := hi
  refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q <;> simp

private lemma totalDegree_sub_le' {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul R q]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le _ _))

private lemma totalDegree_det_le_sum {σ R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (d : Fin n → ℕ)
    (hd : ∀ i j, (M i j).totalDegree ≤ d i) :
    M.det.totalDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun p _ ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i : Fin n, (M (p i) i).totalDegree ≤ ∑ i : Fin n, d (p i) :=
      Finset.sum_le_sum fun i _ ↦ hd (p i) i
    _ = ∑ i : Fin n, d i := Equiv.sum_comp p d

private lemma totalDegree_cramer_le_sum {σ R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (rhs : Fin n → MvPolynomial σ R)
    (r : Fin n) (d : Fin n → ℕ)
    (hdM : ∀ i j, (M i j).totalDegree ≤ d i) (hdrhs : ∀ i, (rhs i).totalDegree ≤ d i) :
    (M.cramer rhs r).totalDegree ≤ ∑ i, d i := by
  rw [Matrix.cramer_apply]
  refine totalDegree_det_le_sum (M.updateCol r rhs) d fun i j ↦ ?_
  by_cases hj : j = r
  · subst hj
    simp [hdrhs i]
  · simp [Matrix.updateCol_ne hj, hdM i j]

private lemma sum_rowDeg_aug {n k : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, Fin.append (fun _ : Fin (n - k) ↦ 0) (fun _ : Fin k ↦ 1)
      (i.cast (Nat.sub_add_cancel hk).symm)) = k := by
  let e : Fin n ≃ Fin ((n - k) + k) := finCongr (Nat.sub_add_cancel hk).symm
  change (∑ i : Fin n, Fin.append (fun _ : Fin (n - k) ↦ 0) (fun _ : Fin k ↦ 1) (e i)) = k
  rw [Equiv.sum_comp e (Fin.append (fun _ : Fin (n - k) ↦ 0) (fun _ : Fin k ↦ 1)),
    Fin.sum_univ_add]
  simp

/-- Multivariate polynomial giving the determinant `(augMatrix ...).det` as a function of the
packed cut variables `Fin (K * (n + 1)) → ℝ`. -/
noncomputable def augDetPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  (augMatrix hk (A.map MvPolynomial.C) f
    (fun j r ↦ MvPolynomial.X (cutAlphaVar (ℓ j) r))).det

lemma augDetPoly_def {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    augDetPoly hk A f ℓ =
      (augMatrix hk (A.map MvPolynomial.C) f
        (fun j r ↦ MvPolynomial.X (cutAlphaVar (ℓ j) r))).det :=
  rfl

@[simp]
theorem eval_augDetPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (augDetPoly hk A f ℓ) =
      (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det := by
  rw [augDetPoly_def]
  have hdet := RingHom.map_det (MvPolynomial.eval y)
    (augMatrix hk (A.map MvPolynomial.C) f (fun j r ↦ MvPolynomial.X (cutAlphaVar (ℓ j) r)))
  rw [hdet, mapMatrix_augMatrix]
  congr 1
  ext i r
  have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
    ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
  obtain ⟨q, rfl⟩ := hi
  refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q <;> simp

theorem totalDegree_augDetPoly_le {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    (augDetPoly hk A f ℓ).totalDegree ≤ k := by
  rw [augDetPoly_def]
  let d : Fin n → ℕ := fun i ↦
    Fin.append (fun _ : Fin (n - k) ↦ 0) (fun _ : Fin k ↦ 1)
      (i.cast (Nat.sub_add_cancel hk).symm)
  refine (totalDegree_det_le_sum _ d fun i s ↦ ?_).trans_eq (sum_rowDeg_aug hk)
  have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
    ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
  obtain ⟨q, rfl⟩ := hi
  refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q
  · simp [d]
  · simp [d, MvPolynomial.totalDegree_X]

/-- Multivariate polynomial giving the `r`-th Cramer numerator `(M.cramer rhs) r`. -/
noncomputable def augCramerPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  (augMatrix hk (A.map MvPolynomial.C) f
    (fun j s ↦ MvPolynomial.X (cutAlphaVar (ℓ j) s))).cramer
    (augRhs hk (fun i ↦ MvPolynomial.C (b i)) f (fun j ↦ MvPolynomial.X (cutBetaVar (ℓ j)))) r

lemma augCramerPoly_def {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n) :
    augCramerPoly hk A b f ℓ r =
      (augMatrix hk (A.map MvPolynomial.C) f
        (fun j s ↦ MvPolynomial.X (cutAlphaVar (ℓ j) s))).cramer
        (augRhs hk (fun i ↦ MvPolynomial.C (b i)) f
          (fun j ↦ MvPolynomial.X (cutBetaVar (ℓ j)))) r :=
  rfl

@[simp]
theorem eval_augCramerPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n)
    (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (augCramerPoly hk A b f ℓ r) =
      (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
        (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2)) r := by
  rw [augCramerPoly_def, Matrix.cramer_apply, Matrix.cramer_apply]
  have hdet := RingHom.map_det (MvPolynomial.eval y)
    ((augMatrix hk (A.map MvPolynomial.C) f
      (fun j s ↦ MvPolynomial.X (cutAlphaVar (ℓ j) s))).updateCol r
      (augRhs hk (fun i ↦ MvPolynomial.C (b i)) f (fun j ↦ MvPolynomial.X (cutBetaVar (ℓ j)))))
  rw [hdet]
  congr 1
  ext i s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases hs : s = r
  · subst hs
    simp only [Matrix.updateCol_self]
    have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
      ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
    obtain ⟨q, rfl⟩ := hi
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q <;> simp
  · simp only [Matrix.updateCol_ne hs]
    have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
      ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
    obtain ⟨q, rfl⟩ := hi
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q <;> simp

theorem totalDegree_augCramerPoly_le {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n) :
    (augCramerPoly hk A b f ℓ r).totalDegree ≤ k := by
  rw [augCramerPoly_def]
  let d : Fin n → ℕ := fun i ↦
    Fin.append (fun _ : Fin (n - k) ↦ 0) (fun _ : Fin k ↦ 1)
      (i.cast (Nat.sub_add_cancel hk).symm)
  refine (totalDegree_cramer_le_sum _ _ r d (fun i s ↦ ?_) (fun i ↦ ?_)).trans_eq
    (sum_rowDeg_aug hk)
  · have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
      ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
    obtain ⟨q, rfl⟩ := hi
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q <;> simp [d, MvPolynomial.totalDegree_X]
  · have hi : ∃ q : Fin ((n - k) + k), q.cast (Nat.sub_add_cancel hk) = i :=
      ⟨i.cast (Nat.sub_add_cancel hk).symm, by ext; simp⟩
    obtain ⟨q, rfl⟩ := hi
    refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) q <;> simp [d, MvPolynomial.totalDegree_X]

/-- Feasibility polynomial for row `i` of `A *ᵥ x ≤ b` on the Cramer point of `(f, ℓ)`, equal
to `det * (A i ⬝ᵥ x_{f, ℓ} - b i)`. -/
noncomputable def edgeFeasPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (i : Fin m) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  (∑ r : Fin n, MvPolynomial.C (A i r) * augCramerPoly hk A b f ℓ r) -
    MvPolynomial.C (b i) * augDetPoly hk A f ℓ

lemma edgeFeasPoly_def {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (i : Fin m) :
    edgeFeasPoly hk A b f ℓ i =
      (∑ r : Fin n, MvPolynomial.C (A i r) * augCramerPoly hk A b f ℓ r) -
        MvPolynomial.C (b i) * augDetPoly hk A f ℓ :=
  rfl

@[simp]
theorem eval_edgeFeasPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (i : Fin m)
    (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (edgeFeasPoly hk A b f ℓ i) =
      A i ⬝ᵥ (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
          (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2)) -
        b i * (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det := by
  simp [edgeFeasPoly_def, dotProduct]

theorem totalDegree_edgeFeasPoly_le {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (i : Fin m) :
    (edgeFeasPoly hk A b f ℓ i).totalDegree ≤ k := by
  rw [edgeFeasPoly_def]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [MvPolynomial.totalDegree_C] using totalDegree_augCramerPoly_le hk A b f ℓ r
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [MvPolynomial.totalDegree_C] using totalDegree_augDetPoly_le hk A f ℓ

/-- Objective difference polynomial `det₂ * (c ⬝ᵥ cramer₁) - det₁ * (c ⬝ᵥ cramer₂)`. -/
noncomputable def objDiffPoly {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  augDetPoly hk₂ A f₂ ℓ₂ * (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk₁ A b f₁ ℓ₁ r) -
    augDetPoly hk₁ A f₁ ℓ₁ * (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk₂ A b f₂ ℓ₂ r)

lemma objDiffPoly_def {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K) :
    objDiffPoly hk₁ hk₂ A b c f₁ ℓ₁ f₂ ℓ₂ =
      augDetPoly hk₂ A f₂ ℓ₂ *
          (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk₁ A b f₁ ℓ₁ r) -
        augDetPoly hk₁ A f₁ ℓ₁ *
          (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk₂ A b f₂ ℓ₂ r) :=
  rfl

@[simp]
theorem eval_objDiffPoly {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K)
    (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (objDiffPoly hk₁ hk₂ A b c f₁ ℓ₁ f₂ ℓ₂) =
      (augMatrix hk₂ A f₂ (fun j ↦ (unpackCuts y (ℓ₂ j)).1)).det *
          (c ⬝ᵥ (augMatrix hk₁ A f₁ (fun j ↦ (unpackCuts y (ℓ₁ j)).1)).cramer
            (augRhs hk₁ b f₁ (fun j ↦ (unpackCuts y (ℓ₁ j)).2))) -
        (augMatrix hk₁ A f₁ (fun j ↦ (unpackCuts y (ℓ₁ j)).1)).det *
          (c ⬝ᵥ (augMatrix hk₂ A f₂ (fun j ↦ (unpackCuts y (ℓ₂ j)).1)).cramer
            (augRhs hk₂ b f₂ (fun j ↦ (unpackCuts y (ℓ₂ j)).2))) := by
  simp [objDiffPoly_def, dotProduct]

theorem totalDegree_objDiffPoly_le {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K) :
    (objDiffPoly hk₁ hk₂ A b c f₁ ℓ₁ f₂ ℓ₂).totalDegree ≤ k₁ + k₂ := by
  rw [objDiffPoly_def]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h₁ : (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk₁ A b f₁ ℓ₁ r).totalDegree ≤
        k₁ := MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        simpa [MvPolynomial.totalDegree_C] using totalDegree_augCramerPoly_le hk₁ A b f₁ ℓ₁ r
    have h₂ := totalDegree_augDetPoly_le hk₂ A f₂ ℓ₂
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h₂ : (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk₂ A b f₂ ℓ₂ r).totalDegree ≤
        k₂ := MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        simpa [MvPolynomial.totalDegree_C] using totalDegree_augCramerPoly_le hk₂ A b f₂ ℓ₂ r
    have h₁ := totalDegree_augDetPoly_le hk₁ A f₁ ℓ₁
    omega

/-- Coordinate difference polynomial `det₂ * (cramer₁ r) - det₁ * (cramer₂ r)`. -/
noncomputable def coordDiffPoly {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K) (r : Fin n) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  augDetPoly hk₂ A f₂ ℓ₂ * augCramerPoly hk₁ A b f₁ ℓ₁ r -
    augDetPoly hk₁ A f₁ ℓ₁ * augCramerPoly hk₂ A b f₂ ℓ₂ r

lemma coordDiffPoly_def {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K) (r : Fin n) :
    coordDiffPoly hk₁ hk₂ A b f₁ ℓ₁ f₂ ℓ₂ r =
      augDetPoly hk₂ A f₂ ℓ₂ * augCramerPoly hk₁ A b f₁ ℓ₁ r -
        augDetPoly hk₁ A f₁ ℓ₁ * augCramerPoly hk₂ A b f₂ ℓ₂ r :=
  rfl

@[simp]
theorem eval_coordDiffPoly {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K) (r : Fin n)
    (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (coordDiffPoly hk₁ hk₂ A b f₁ ℓ₁ f₂ ℓ₂ r) =
      (augMatrix hk₂ A f₂ (fun j ↦ (unpackCuts y (ℓ₂ j)).1)).det *
          (augMatrix hk₁ A f₁ (fun j ↦ (unpackCuts y (ℓ₁ j)).1)).cramer
            (augRhs hk₁ b f₁ (fun j ↦ (unpackCuts y (ℓ₁ j)).2)) r -
        (augMatrix hk₁ A f₁ (fun j ↦ (unpackCuts y (ℓ₁ j)).1)).det *
          (augMatrix hk₂ A f₂ (fun j ↦ (unpackCuts y (ℓ₂ j)).1)).cramer
            (augRhs hk₂ b f₂ (fun j ↦ (unpackCuts y (ℓ₂ j)).2)) r := by
  simp [coordDiffPoly_def]

theorem totalDegree_coordDiffPoly_le {m n K k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (f₁ : Fin (n - k₁) ↪o Fin m) (ℓ₁ : Fin k₁ ↪o Fin K)
    (f₂ : Fin (n - k₂) ↪o Fin m) (ℓ₂ : Fin k₂ ↪o Fin K) (r : Fin n) :
    (coordDiffPoly hk₁ hk₂ A b f₁ ℓ₁ f₂ ℓ₂ r).totalDegree ≤ k₁ + k₂ := by
  rw [coordDiffPoly_def]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h₁ := totalDegree_augCramerPoly_le hk₁ A b f₁ ℓ₁ r
    have h₂ := totalDegree_augDetPoly_le hk₂ A f₂ ℓ₂
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h₂ := totalDegree_augCramerPoly_le hk₂ A b f₂ ℓ₂ r
    have h₁ := totalDegree_augDetPoly_le hk₁ A f₁ ℓ₁
    omega

/-- Hyperplane polynomial `α_j ⬝ᵥ xStar - β_j` deciding whether cut `j` separates `xStar`. -/
noncomputable def cutSepPoly {K n : ℕ} (xStar : Fin n → ℝ) (j : Fin K) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  (∑ r : Fin n, MvPolynomial.C (xStar r) * MvPolynomial.X (cutAlphaVar j r)) -
    MvPolynomial.X (cutBetaVar j)

lemma cutSepPoly_def {K n : ℕ} (xStar : Fin n → ℝ) (j : Fin K) :
    cutSepPoly xStar j =
      (∑ r : Fin n, MvPolynomial.C (xStar r) * MvPolynomial.X (cutAlphaVar j r)) -
        MvPolynomial.X (cutBetaVar j) :=
  rfl

@[simp]
theorem eval_cutSepPoly {K n : ℕ} (xStar : Fin n → ℝ) (j : Fin K)
    (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (cutSepPoly xStar j) =
      (unpackCuts y j).1 ⬝ᵥ xStar - (unpackCuts y j).2 := by
  simp [cutSepPoly_def, dotProduct, mul_comm]

theorem totalDegree_cutSepPoly_le {K n : ℕ} (xStar : Fin n → ℝ) (j : Fin K) :
    (cutSepPoly xStar j).totalDegree ≤ 1 := by
  rw [cutSepPoly_def]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · simp [MvPolynomial.totalDegree_X]

/-- Objective comparison polynomial against reference vertex `xStar`:
`c ⬝ᵥ cramer - (c ⬝ᵥ xStar) * det`. -/
noncomputable def optObjDiffPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk A b f ℓ r) -
    MvPolynomial.C (c ⬝ᵥ xStar) * augDetPoly hk A f ℓ

lemma optObjDiffPoly_def {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    optObjDiffPoly hk A b c xStar f ℓ =
      (∑ r : Fin n, MvPolynomial.C (c r) * augCramerPoly hk A b f ℓ r) -
        MvPolynomial.C (c ⬝ᵥ xStar) * augDetPoly hk A f ℓ :=
  rfl

@[simp]
theorem eval_optObjDiffPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (optObjDiffPoly hk A b c xStar f ℓ) =
      c ⬝ᵥ (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
          (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2)) -
        (c ⬝ᵥ xStar) * (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det := by
  simp [optObjDiffPoly_def, dotProduct]

theorem totalDegree_optObjDiffPoly_le {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) :
    (optObjDiffPoly hk A b c xStar f ℓ).totalDegree ≤ k := by
  rw [optObjDiffPoly_def]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [MvPolynomial.totalDegree_C] using totalDegree_augCramerPoly_le hk A b f ℓ r
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [MvPolynomial.totalDegree_C] using totalDegree_augDetPoly_le hk A f ℓ

/-- Coordinate comparison polynomial against reference vertex `xStar`:
`cramer r - xStar r * det`. -/
noncomputable def optCoordDiffPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n) :
    MvPolynomial (Fin (K * (n + 1))) ℝ :=
  augCramerPoly hk A b f ℓ r - MvPolynomial.C (xStar r) * augDetPoly hk A f ℓ

lemma optCoordDiffPoly_def {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n) :
    optCoordDiffPoly hk A b xStar f ℓ r =
      augCramerPoly hk A b f ℓ r - MvPolynomial.C (xStar r) * augDetPoly hk A f ℓ :=
  rfl

@[simp]
theorem eval_optCoordDiffPoly {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n)
    (y : Fin (K * (n + 1)) → ℝ) :
    MvPolynomial.eval y (optCoordDiffPoly hk A b xStar f ℓ r) =
      (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).cramer
          (augRhs hk b f (fun j ↦ (unpackCuts y (ℓ j)).2)) r -
        xStar r * (augMatrix hk A f (fun j ↦ (unpackCuts y (ℓ j)).1)).det := by
  simp [optCoordDiffPoly_def]

theorem totalDegree_optCoordDiffPoly_le {m n K k : ℕ} (hk : k ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (xStar : Fin n → ℝ)
    (f : Fin (n - k) ↪o Fin m) (ℓ : Fin k ↪o Fin K) (r : Fin n) :
    (optCoordDiffPoly hk A b xStar f ℓ r).totalDegree ≤ k := by
  rw [optCoordDiffPoly_def]
  refine (totalDegree_sub_le' _ _).trans (max_le ?_ ?_)
  · exact totalDegree_augCramerPoly_le hk A b f ℓ r
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [MvPolynomial.totalDegree_C] using totalDegree_augDetPoly_le hk A f ℓ

end CramerPolynomials

end Optimization
