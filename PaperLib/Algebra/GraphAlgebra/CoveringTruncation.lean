module

public import PaperLib.Algebra.GraphAlgebra.AcyclicMatrix
public import PaperLib.Algebra.GraphAlgebra.Confluence
public import PaperLib.Algebra.GraphAlgebra.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Ideal
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Truncated Covering Quivers, Graded Matrix Embeddings, and Free Retracts

This module builds the finite acyclic covering-quiver approximations $\overline{Q}_N$ and graded
block-matrix embeddings needed to relate finite graded projective $L_k(V)$-modules to idempotent
matrices over acyclic Leavitt path algebras:

1. **Finite acyclic covering truncations (`namespace Quiver`)**: `Quiver.CoveringTrunc`, universal
   acyclicity `CoveringTrunc.isAcyclic`, regularity/sink characterization, level projection
   `CoveringTrunc.level`, `CoveringTrunc.toTalentedMonoid`, `CoveringTrunc.shift`, and
   `CoveringTrunc.ofVertexLevel`.
2. **Graded matrix embeddings (`namespace Quiver.LeavittPathAlgebra`)**: the $k$-algebra
   homomorphism `coveringTruncAlgHom` from `LeavittPathAlgebra k (CoveringTrunc V N)` into
   `(2 * N + 1) × (2 * N + 1)` matrices over `LeavittPathAlgebra k V`, degree compatibility
   `coveringTruncAlgHom_mem_grade`, injectivity `coveringTruncAlgHom_injective` over a field,
   matrix padding `padMat`, and uniform finite-level lifting
   `exists_pad_family_mem_range_coveringTruncAlgHom`.
3. **Vertex projectives & uniform graded free retracts (`namespace Algebra.GradedK0`,
   `namespace Quiver.LeavittPathAlgebra`)**: `Algebra.GradedK0.exists_fin_free_surjection`,
   `Algebra.GradedK0.gradedFiniteProjectiveModules_iff_exists_free_retract`, `vertexModule`,
   `gradedFiniteProjectiveModules_vertexModule`, `vertexProjective`, `uniformFree`,
   `homToBlockMat`, `blockMatToHom`, `uniformFreePadRetract`, `exists_uniformFree_retract`,
   `vertexSum_retract`, biproduct isomorphisms `directSumObjIsoBiproduct`,
   `finiteProjectiveBiproductIso`, `directSumObjFinAddIsoBiprod`, `fullSubcategoryBiprodIso`,
   `gradedFiniteProjectiveModules_directSumObj`, and `finrank_range_acyclicDiagonalVertexBlock`.

## Main declarations

* `Quiver.CoveringTrunc`, `Quiver.CoveringTrunc.equivProd`, `Quiver.CoveringTrunc.isAcyclic`,
  `Quiver.CoveringTrunc.starEquivOfLt`, `Quiver.CoveringTrunc.isSink_of_idx_eq`,
  `Quiver.CoveringTrunc.isRegularVertex_iff`, `Quiver.CoveringTrunc.level`,
  `Quiver.CoveringTrunc.toTalentedMonoid`, `Quiver.CoveringTrunc.shift`,
  `Quiver.CoveringTrunc.ofVertexLevel`.
* `Quiver.LeavittPathAlgebra.coveringTruncAlgHom`,
  `Quiver.LeavittPathAlgebra.coveringTruncAlgHom_vertex`,
  `Quiver.LeavittPathAlgebra.coveringTruncAlgHom_mem_grade`,
  `Quiver.LeavittPathAlgebra.coveringTruncAlgHom_injective`, `Quiver.LeavittPathAlgebra.padMat`,
  `Quiver.LeavittPathAlgebra.padMat_zero`,
  `Quiver.LeavittPathAlgebra.padMat_coveringTruncAlgHom_vertex`,
  `Quiver.LeavittPathAlgebra.exists_pad_family_mem_range_coveringTruncAlgHom`.
* `Algebra.GradedK0.exists_fin_free_surjection`,
  `Algebra.GradedK0.gradedFiniteProjectiveModules_iff_exists_free_retract`,
  `Quiver.LeavittPathAlgebra.vertexModule`,
  `Quiver.LeavittPathAlgebra.gradedFiniteProjectiveModules_vertexModule`,
  `Quiver.LeavittPathAlgebra.vertexProjective`, `Quiver.LeavittPathAlgebra.uniformFree`,
  `Quiver.LeavittPathAlgebra.homToBlockMat`, `Quiver.LeavittPathAlgebra.blockMatToHom`,
  `Quiver.LeavittPathAlgebra.uniformFreePadRetract`,
  `Quiver.LeavittPathAlgebra.exists_uniformFree_retract`,
  `Quiver.LeavittPathAlgebra.vertexSum_retract`,
  `Quiver.LeavittPathAlgebra.directSumObjIsoBiproduct`,
  `Quiver.LeavittPathAlgebra.finiteProjectiveBiproductIso`,
  `Quiver.LeavittPathAlgebra.gradedFiniteProjectiveModules_directSumObj`,
  `Quiver.LeavittPathAlgebra.directSumObjFinAddIsoBiprod`,
  `Quiver.LeavittPathAlgebra.fullSubcategoryBiprodIso`,
  `Quiver.LeavittPathAlgebra.finrank_range_acyclicDiagonalVertexBlock`.
-/

public section

open CategoryTheory

/-! ### 1. Finite acyclic covering truncations -/

namespace Quiver

section CoveringTrunc

universe u v

/-- The **finite acyclic truncated covering quiver** $\overline{Q}_N$ (`N : ℕ`) of a quiver `V`:
vertices are pairs `(v, i)` with `v : V` and `i : Fin (2 * N + 1)` (representing integer level
`(i.1 : ℤ) - N`), and arrows `(u, i) ⟶ (v, j)` lift arrows `u ⟶ v` with `j.1 = i.1 + 1`. -/
@[ext]
structure CoveringTrunc (V : Type u) (N : ℕ) where
  /-- Underlying base vertex in `V`. -/
  vertex : V
  /-- Truncated level index in `Fin (2 * N + 1)`. -/
  idx : Fin (2 * N + 1)

namespace CoveringTrunc

variable {V : Type u} {N M : ℕ}

/-- Canonical bijection `CoveringTrunc V N ≃ V × Fin (2 * N + 1)`. -/
@[expose] def equivProd : CoveringTrunc V N ≃ V × Fin (2 * N + 1) where
  toFun x := (x.vertex, x.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `CoveringTrunc V N` is finite whenever `V` is finite. -/
instance instFinite [Finite V] : Finite (CoveringTrunc V N) :=
  Finite.of_equiv (V × Fin (2 * N + 1)) equivProd.symm

/-- Integer level `(x.idx.1 : ℤ) - N` of a vertex `x` in `CoveringTrunc V N`. -/
def level (x : CoveringTrunc V N) : ℤ := (x.idx.1 : ℤ) - (N : ℤ)

/-- Shift an index in `Fin (2 * N + 1)` to `Fin (2 * M + 1)` along `N ≤ M`, preserving level. -/
private def shiftIdx (_h : N ≤ M) (i : Fin (2 * N + 1)) : Fin (2 * M + 1) :=
  ⟨i.1 + (M - N), by omega⟩

/-- Embed a vertex of `CoveringTrunc V N` into `CoveringTrunc V M` (`N ≤ M`), preserving both
the base vertex and the integer level. -/
def shift (h : N ≤ M) (x : CoveringTrunc V N) : CoveringTrunc V M :=
  ⟨x.vertex, shiftIdx h x.idx⟩

/-- Shifting preserves the underlying base vertex. -/
@[simp, grind =] theorem shift_vertex (h : N ≤ M) (x : CoveringTrunc V N) :
    (shift h x).vertex = x.vertex := by simp only [shift]

/-- Shifting preserves the integer level `(x.idx.1 : ℤ) - N`. -/
@[simp, grind =] theorem shift_level (h : N ≤ M) (x : CoveringTrunc V N) :
    (shift h x).level = x.level := by
  simp only [shift, level, shiftIdx]; omega

/-- Construct a vertex in `CoveringTrunc V N` representing `(v, n)` whenever `n.natAbs ≤ N`. -/
def ofVertexLevel (v : V) (n : ℤ) (hn : n.natAbs ≤ N) : CoveringTrunc V N :=
  ⟨v, ⟨(n + N).toNat, by omega⟩⟩

/-- The base vertex of `ofVertexLevel v n hn` is `v`. -/
@[simp, grind =] theorem ofVertexLevel_vertex (v : V) (n : ℤ) (hn : n.natAbs ≤ N) :
    (ofVertexLevel v n hn).vertex = v := by simp only [ofVertexLevel]

/-- The integer level of `ofVertexLevel v n hn` is `n`. -/
@[simp, grind =] theorem ofVertexLevel_level (v : V) (n : ℤ) (hn : n.natAbs ≤ N) :
    (ofVertexLevel v n hn).level = n := by
  simp only [ofVertexLevel, level]; omega

variable [Quiver.{v} V]

/-- Canonical quiver structure on `CoveringTrunc V N`: arrows `(u, i) ⟶ (v, j)` are base arrows
`u ⟶ v` witnessed by `j.1 = i.1 + 1`. -/
instance instQuiver : Quiver.{v} (CoveringTrunc V N) where
  Hom x y := Subtype fun (_ : x.vertex ⟶ y.vertex) ↦ y.idx.1 = x.idx.1 + 1

/-- Hom-types in `CoveringTrunc V N` are finite whenever hom-types in `V` are finite. -/
instance instFiniteHom [∀ a b : V, Finite (a ⟶ b)] (x y : CoveringTrunc V N) : Finite (x ⟶ y) :=
  Subtype.finite

/-- Every directed path in `CoveringTrunc V N` increases `idx.1` by its length. -/
theorem idx_path {x y : CoveringTrunc V N} (p : Path x y) :
    y.idx.1 = x.idx.1 + p.length := by
  induction p with
  | nil => simp
  | cons _ e ih => rw [e.2, ih, Path.length_cons]; omega

/-- **Universal acyclicity of truncated covering quivers**: `CoveringTrunc V N` is acyclic for
every quiver `V` and every truncation radius `N : ℕ`. -/
theorem isAcyclic : TauCeti.Quiver.IsAcyclic (CoveringTrunc V N) :=
  TauCeti.Quiver.isAcyclic_def.mpr fun _ p ↦
    (Path.length_eq_zero_iff p).mp (by have := idx_path p; omega)

/-- For an interior level `x.idx.1 < 2 * N`, `Star x` is in bijection with `Star x.vertex`. -/
def starEquivOfLt {x : CoveringTrunc V N} (hx : x.idx.1 < 2 * N) : Star x ≃ Star x.vertex where
  toFun s := ⟨s.1.vertex, s.2.1⟩
  invFun s := ⟨⟨s.1, ⟨x.idx.1 + 1, by omega⟩⟩, ⟨s.2, rfl⟩⟩
  left_inv := by rintro ⟨⟨v, ⟨j, hj⟩⟩, ⟨e, he⟩⟩; dsimp only at he; subst he; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Top-level vertices `x.idx.1 = 2 * N` are always sinks in `CoveringTrunc V N`. -/
theorem isSink_of_idx_eq {x : CoveringTrunc V N} (hx : x.idx.1 = 2 * N) :
    TauCeti.Quiver.IsSink x :=
  (TauCeti.Quiver.isSink_iff x).mpr fun y ↦ ⟨fun e ↦ by have := y.idx.2; have := e.2; omega⟩

/-- A vertex `x` of `CoveringTrunc V N` is regular iff `x.idx.1 < 2 * N` and `x.vertex` is
regular in `V`. -/
theorem isRegularVertex_iff {x : CoveringTrunc V N} :
    IsRegularVertex x ↔ x.idx.1 < 2 * N ∧ IsRegularVertex x.vertex := by
  refine ⟨fun hx ↦ ?_, fun ⟨hlt, hv⟩ ↦
    ⟨(starEquivOfLt hlt).nonempty_congr.mpr hv.1, (starEquivOfLt hlt).finite_iff.mpr hv.2⟩⟩
  have hlt : x.idx.1 < 2 * N := by
    by_contra hge; exact hx.not_isSink (isSink_of_idx_eq (by have := x.idx.2; omega))
  exact ⟨hlt, isRegularVertex_iff_nonempty_star.mpr
    ⟨(starEquivOfLt hlt).nonempty_congr.mp hx.1, (starEquivOfLt hlt).finite_iff.mp hx.2⟩⟩

/-- Canonical additive monoid homomorphism `GraphMonoid (CoveringTrunc V N) →+ TalentedMonoid V`
sending `GraphMonoid.of x` to `TalentedMonoid.of x.vertex x.level`. -/
noncomputable def toTalentedMonoid : GraphMonoid (CoveringTrunc V N) →+ TalentedMonoid V :=
  GraphMonoid.lift (fun x ↦ TalentedMonoid.of x.vertex x.level) fun x hx ↦ by
    obtain ⟨hlt, hreg⟩ := isRegularVertex_iff.mp hx
    rw [TalentedMonoid.of_eq_sum_star_succ hreg x.level, ← finsum_comp_equiv (starEquivOfLt hlt)]
    refine finsum_congr fun s ↦ congrArg (TalentedMonoid.of s.1.vertex) ?_
    simp only [level, s.2.2, Nat.cast_add, Nat.cast_one]; omega

/-- Evaluating `CoveringTrunc.toTalentedMonoid` on a vertex generator `GraphMonoid.of x`. -/
@[simp]
theorem toTalentedMonoid_of (x : CoveringTrunc V N) :
    toTalentedMonoid (GraphMonoid.of x) = TalentedMonoid.of x.vertex x.level :=
  GraphMonoid.lift_of _ _ x

/-- Evaluating `CoveringTrunc.toTalentedMonoid` is invariant under shifting `N ≤ M`. -/
theorem toTalentedMonoid_shift (h : N ≤ M) (x : CoveringTrunc V N) :
    toTalentedMonoid (GraphMonoid.of (shift h x)) = toTalentedMonoid (GraphMonoid.of x) := by
  rw [toTalentedMonoid_of, toTalentedMonoid_of, shift_vertex, shift_level]

end CoveringTrunc
end CoveringTrunc

/-! ### 2. Graded matrix embeddings and finite-level padding -/

namespace LeavittPathAlgebra

section GradedMatrixEmbedding

universe uk u v

section CommRingEmbed

variable (k : Type uk) [CommRing k] {V : Type u} [Quiver.{v} V] [Finite V]

private noncomputable def truncVertexMat (N : ℕ) (x : CoveringTrunc V N) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V) :=
  Matrix.single x.idx x.idx (vertex k x.vertex)

private noncomputable def truncArrowMat (N : ℕ) {x y : CoveringTrunc V N} (e : x ⟶ y) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V) :=
  Matrix.single y.idx x.idx (arrow k e.1)

private noncomputable def truncGhostMat (N : ℕ) {x y : CoveringTrunc V N} (e : x ⟶ y) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V) :=
  Matrix.single x.idx y.idx (ghostArrow k e.1)

private theorem isUnitalCuntzKriegerFamily_truncMat (N : ℕ) :
    IsUnitalCuntzKriegerFamily (V := CoveringTrunc V N)
      (truncVertexMat k N) (fun _ _ e ↦ truncArrowMat k N e) (fun _ _ e ↦ truncGhostMat k N e) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (CoveringTrunc V N) := Fintype.ofFinite (CoveringTrunc V N)
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨⟨fun x ↦ ?_, fun {x y} hxy ↦ ?_, fun {x y} e ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun {x y} e ↦ ?_, fun {x y₁ y₂} e f hne ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
  · simp [truncVertexMat, Matrix.single_mul_single_same]
  · simp only [truncVertexMat]
    by_cases hidx : x.idx = y.idx
    · have hv : x.vertex ≠ y.vertex := fun hv ↦ hxy (CoveringTrunc.ext hv hidx)
      rw [hidx, Matrix.single_mul_single_same, vertex_mul_of_ne k hv, Matrix.single_zero]
    · ext a b; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases h1 : x.idx = a ∧ x.idx = r
      · rw [ite_eq_right (fun h2 : y.idx = r ∧ y.idx = b ↦ hidx (h1.2.trans h2.1.symm)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  · simp [truncVertexMat, truncArrowMat, Matrix.single_mul_single_same]
  · simp [truncVertexMat, truncArrowMat, Matrix.single_mul_single_same]
  · simp [truncVertexMat, truncGhostMat, Matrix.single_mul_single_same]
  · simp [truncVertexMat, truncGhostMat, Matrix.single_mul_single_same]
  · simp [truncVertexMat, truncArrowMat, truncGhostMat, Matrix.single_mul_single_same]
  · have hstar : (⟨y₁.vertex, e.1⟩ : Star x.vertex) ≠ ⟨y₂.vertex, f.1⟩ := by
      intro heq; apply hne
      have hidx : y₁.idx = y₂.idx := Fin.ext (e.2.trans f.2.symm)
      rcases y₁ with ⟨v₁, i₁⟩; rcases y₂ with ⟨v₂, i₂⟩
      dsimp only at hidx heq; subst hidx
      obtain ⟨rfl, he⟩ := Sigma.mk.inj heq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq he)))
    simp only [truncArrowMat, truncGhostMat, Matrix.single_mul_single_same,
      arrow_mul_ghostArrow_of_star_ne k e.1 f.1 hstar, Matrix.single_zero]
  · obtain ⟨hlt, hreg⟩ := CoveringTrunc.isRegularVertex_iff.mp hx
    have _ : Finite (Star x) := hx.2; have _ : Finite (Star x.vertex) := hreg.2
    let _ : Fintype (Star x) := Fintype.ofFinite _
    let _ : Fintype (Star x.vertex) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    simp only [truncGhostMat, truncArrowMat, truncVertexMat, Matrix.single_mul_single_same]
    ext i j; simp only [Matrix.sum_apply, Matrix.single_apply]
    split_ifs with hij
    · rw [vertex_eq_sum_star k hreg,
        ← (CoveringTrunc.starEquivOfLt hlt).sum_comp fun s ↦ ghostArrow k s.2 * arrow k s.2]
      rfl
    · simp
  · ext i j; simp only [truncVertexMat, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ← (CoveringTrunc.equivProd (V := V) (N := N)).symm.sum_comp,
        Fintype.sum_prod_type, ← (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [CoveringTrunc.equivProd]
      · intro r _ hri; simp [CoveringTrunc.equivProd, hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)

/-- The canonical `k`-algebra homomorphism from `LeavittPathAlgebra k (CoveringTrunc V N)` into
`Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V)`. -/
noncomputable def coveringTruncAlgHom (N : ℕ) :
    LeavittPathAlgebra k (CoveringTrunc V N) →ₐ[k]
      Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V) :=
  liftAlgHom k (truncVertexMat k N) (fun _ _ e ↦ truncArrowMat k N e)
    (fun _ _ e ↦ truncGhostMat k N e) (isUnitalCuntzKriegerFamily_truncMat k N)

/-- Evaluation of `coveringTruncAlgHom k N` on a vertex idempotent `vertex k x`. -/
@[simp, grind =] theorem coveringTruncAlgHom_vertex (N : ℕ) (x : CoveringTrunc V N) :
    coveringTruncAlgHom k N (vertex k x) = Matrix.single x.idx x.idx (vertex k x.vertex) :=
  liftAlgHom_vertex k _ _ _ _ x

omit k V in
private def liftPathTrunc_aux_real {M : ℕ} {u w : V} (α : Path u w) (i₀ : ℕ)
    (hbd : i₀ + α.length ≤ 2 * M) :
    Path (⟨u, ⟨i₀, by omega⟩⟩ : CoveringTrunc V M) ⟨w, ⟨i₀ + α.length, by omega⟩⟩ :=
  match w, α with
  | _, .nil => .nil
  | _, .cons α' e =>
    have hbd' : i₀ + α'.length ≤ 2 * M := by rw [Path.length_cons] at hbd; omega
    (liftPathTrunc_aux_real α' i₀ hbd').cons
      (⟨e, by simp [Path.length_cons]; omega⟩ :
        (⟨_, ⟨i₀ + α'.length, by omega⟩⟩ : CoveringTrunc V M) ⟶
          ⟨_, ⟨i₀ + (α'.cons e).length, by omega⟩⟩)

private lemma coveringTruncAlgHom_realPath_lift {M : ℕ} {u w : V} (α : Path u w) (i₀ : ℕ)
    (hbd : i₀ + α.length ≤ 2 * M) :
    coveringTruncAlgHom k M (realPath k (liftPathTrunc_aux_real α i₀ hbd)) =
      Matrix.single ⟨i₀ + α.length, by omega⟩ ⟨i₀, by omega⟩ (realPath k α) := by
  induction α with
  | nil =>
    change coveringTruncAlgHom k M
        (realPath k (.nil : Path (⟨u, ⟨i₀, by omega⟩⟩ : CoveringTrunc V M) _)) =
      Matrix.single ⟨i₀ + 0, by omega⟩ ⟨i₀, by omega⟩ (realPath k (.nil : Path u u))
    rw [realPath_nil, realPath_nil, coveringTruncAlgHom_vertex]; rfl
  | cons α' e ih =>
    have hbd' : i₀ + α'.length ≤ 2 * M := by rw [Path.length_cons] at hbd; omega
    rw [liftPathTrunc_aux_real, realPath_cons, realPath_cons, map_mul, ih (hbd := hbd'),
      coveringTruncAlgHom, liftAlgHom_arrow, truncArrowMat, Matrix.single_mul_single_same]

private lemma coveringTruncAlgHom_ghostPath_lift {M : ℕ} {v w : V} (β : Path v w) (j₀ : ℕ)
    (hbd : j₀ + β.length ≤ 2 * M) :
    coveringTruncAlgHom k M (ghostPath k (liftPathTrunc_aux_real β j₀ hbd)) =
      Matrix.single ⟨j₀, by omega⟩ ⟨j₀ + β.length, by omega⟩ (ghostPath k β) := by
  induction β with
  | nil =>
    change coveringTruncAlgHom k M
        (ghostPath k (.nil : Path (⟨v, ⟨j₀, by omega⟩⟩ : CoveringTrunc V M) _)) =
      Matrix.single ⟨j₀, by omega⟩ ⟨j₀ + 0, by omega⟩ (ghostPath k (.nil : Path v v))
    rw [ghostPath_nil, ghostPath_nil, coveringTruncAlgHom_vertex]; rfl
  | cons β' e ih =>
    have hbd' : j₀ + β'.length ≤ 2 * M := by rw [Path.length_cons] at hbd; omega
    rw [liftPathTrunc_aux_real, ghostPath_cons, ghostPath_cons, map_mul, ih (hbd := hbd'),
      coveringTruncAlgHom, liftAlgHom_ghostArrow, truncGhostMat, Matrix.single_mul_single_same]

/-- Every `(i, j)` entry of `coveringTruncAlgHom k N z` is homogeneous of degree `i - j`. -/
theorem coveringTruncAlgHom_mem_grade (N : ℕ) (z : LeavittPathAlgebra k (CoveringTrunc V N))
    (i j : Fin (2 * N + 1)) :
    coveringTruncAlgHom k N z i j ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ)) := by
  have hz : z ∈ Submodule.span k (normalFormSet k (CoveringTrunc V N)) := by
    rw [span_normalFormSet_eq_top]; trivial
  have hreal : ∀ {a b : CoveringTrunc V N} (γ : Path a b) (i j : Fin (2 * N + 1)),
      coveringTruncAlgHom k N (realPath k γ) i j ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ)) := fun γ ↦ by
    induction γ with
    | nil =>
      intro i j; rw [realPath_nil, coveringTruncAlgHom_vertex, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; rw [sub_self]; exact vertex_mem_grade_zero k _
      · exact Submodule.zero_mem _
    | @cons x y γ' e ih =>
      intro i j; rw [realPath_cons, map_mul, Matrix.mul_apply]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      rw [coveringTruncAlgHom, liftAlgHom_arrow, truncArrowMat, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        exact (by have := e.2; omega : (1 : ℤ) + ((x.idx.1 : ℤ) - (j.1 : ℤ)) =
          (y.idx.1 : ℤ) - (j.1 : ℤ)) ▸ mul_mem_grade k V (arrow_mem_grade_one k e.1) (ih x.idx j)
      · rw [zero_mul]; exact Submodule.zero_mem _
  have hghost : ∀ {a b : CoveringTrunc V N} (γ : Path a b) (i j : Fin (2 * N + 1)),
      coveringTruncAlgHom k N (ghostPath k γ) i j ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ)) :=
      fun γ ↦ by
    induction γ with
    | nil =>
      intro i j; rw [ghostPath_nil, coveringTruncAlgHom_vertex, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; rw [sub_self]; exact vertex_mem_grade_zero k _
      · exact Submodule.zero_mem _
    | @cons x y γ' e ih =>
      intro i j; rw [ghostPath_cons, map_mul, Matrix.mul_apply]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      rw [coveringTruncAlgHom, liftAlgHom_ghostArrow, truncGhostMat, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        exact (by have := e.2; omega : ((i.1 : ℤ) - (x.idx.1 : ℤ)) + (-1 : ℤ) =
          (i.1 : ℤ) - (y.idx.1 : ℤ)) ▸
          mul_mem_grade k V (ih i x.idx) (ghostArrow_mem_grade_neg_one k e.1)
      · rw [mul_zero]; exact Submodule.zero_mem _
  induction hz using Submodule.span_induction generalizing i j with
  | mem y hy =>
    obtain ⟨u, v, w₀, α, β, rfl⟩ := (mem_normalFormSet_iff k).mp hy
    rw [normalFormMonomial_def, map_mul, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    exact (by omega : ((i.1 : ℤ) - (r.1 : ℤ)) + ((r.1 : ℤ) - (j.1 : ℤ)) =
        (i.1 : ℤ) - (j.1 : ℤ)) ▸
      mul_mem_grade k V (hghost β i r) (hreal α r j)
  | zero => rw [map_zero, Matrix.zero_apply]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ =>
    rw [map_add, Matrix.add_apply]; exact Submodule.add_mem _ (ih₁ i j) (ih₂ i j)
  | smul r _ _ ih => rw [map_smul, Matrix.smul_apply]; exact Submodule.smul_mem _ r (ih i j)

private def shiftMatIdx {N M : ℕ} (_h : N ≤ M) (i : Fin (2 * N + 1)) : Fin (2 * M + 1) :=
  ⟨i.1 + (M - N), by omega⟩

/-- Pad a `(2 * N + 1) × (2 * N + 1)` matrix centrally into a `(2 * M + 1) × (2 * M + 1)` matrix
for `N ≤ M`. -/
def padMat {R : Type*} [Zero R] {N M : ℕ} (_h : N ≤ M)
    (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) R) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) R :=
  Matrix.of fun i' j' ↦
    if hi : M - N ≤ i'.1 ∧ i'.1 < 2 * N + 1 + (M - N) then
      if hj : M - N ≤ j'.1 ∧ j'.1 < 2 * N + 1 + (M - N) then
        A ⟨i'.1 - (M - N), by omega⟩ ⟨j'.1 - (M - N), by omega⟩
      else 0
    else 0

private lemma padMat_single {R : Type*} [Zero R] {N M : ℕ} (h : N ≤ M)
    (i j : Fin (2 * N + 1)) (a : R) :
    padMat h (Matrix.single i j a) =
      Matrix.single (shiftMatIdx h i) (shiftMatIdx h j) a := by
  ext i' j'; simp only [padMat, Matrix.of_apply, Matrix.single_apply]
  by_cases hi : M - N ≤ i'.1 ∧ i'.1 < 2 * N + 1 + (M - N)
  · by_cases hj : M - N ≤ j'.1 ∧ j'.1 < 2 * N + 1 + (M - N)
    · rw [dite_eq_left hi, dite_eq_left hj]
      have hiff : (i = ⟨i'.1 - (M - N), by omega⟩ ∧ j = ⟨j'.1 - (M - N), by omega⟩) ↔
          (shiftMatIdx h i = i' ∧ shiftMatIdx h j = j') := by
        simp [Fin.ext_iff, shiftMatIdx]; omega
      by_cases hc : shiftMatIdx h i = i' ∧ shiftMatIdx h j = j'
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    · rw [dite_eq_left hi, dite_eq_right hj, ite_eq_right]
      rintro ⟨_, rfl⟩; exact hj ⟨by simp [shiftMatIdx], by simp [shiftMatIdx]; omega⟩
  · rw [dite_eq_right hi, ite_eq_right]
    rintro ⟨rfl, _⟩; exact hi ⟨by simp [shiftMatIdx], by simp [shiftMatIdx]; omega⟩

private lemma padMat_add {R : Type*} [AddZeroClass R] {N M : ℕ} (h : N ≤ M)
    (A₁ A₂ : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) R) :
    padMat h (A₁ + A₂) = padMat h A₁ + padMat h A₂ := by
  ext i' j'; simp only [padMat, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma padMat_smul {R S : Type*} [Monoid R] [AddMonoid S] [DistribMulAction R S]
    {N M : ℕ} (h : N ≤ M) (r : R) (A : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) S) :
    padMat h (r • A) = r • padMat h A := by
  ext i' j'; simp only [padMat, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

private lemma padMat_sum {R ι : Type*} [AddCommMonoid R] {N M : ℕ} (h : N ≤ M)
    (s : Finset ι) (f : ι → Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) R) :
    padMat h (∑ a ∈ s, f a) = ∑ a ∈ s, padMat h (f a) := by
  classical
  induction s using Finset.induction with
  | empty => ext i' j'; simp [padMat]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, padMat_add, ih]

/-- Central padding maps the zero matrix to the zero matrix. -/
@[simp]
theorem padMat_zero {R : Type*} [Zero R] {N M : ℕ} (h : N ≤ M) :
    padMat h (0 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) R) = 0 := by
  ext i' j'; simp only [padMat, Matrix.of_apply, Matrix.zero_apply]; split_ifs <;> rfl

/-- Padding `coveringTruncAlgHom k N (vertex k x)` yields
`coveringTruncAlgHom k M (vertex k (CoveringTrunc.shift h x))`. -/
theorem padMat_coveringTruncAlgHom_vertex {N M : ℕ} (h : N ≤ M) (x : CoveringTrunc V N) :
    padMat h (coveringTruncAlgHom k N (vertex k x)) =
      coveringTruncAlgHom k M (vertex k (CoveringTrunc.shift h x)) := by
  rw [coveringTruncAlgHom_vertex, padMat_single, coveringTruncAlgHom_vertex]
  rfl

private theorem exists_pad_single_mem_range_truncAlgHom (N : ℕ) (i j : Fin (2 * N + 1))
    {x : LeavittPathAlgebra k V} (hx : x ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ))) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) (h : N ≤ M), M₀ ≤ M →
      ∃ z : LeavittPathAlgebra k (CoveringTrunc V M),
        coveringTruncAlgHom k M z = padMat h (Matrix.single i j x) := by
  rw [grade_eq_span_normalForm] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, v, w, α, β, hdeg, rfl⟩ := hy
    refine ⟨N + β.length, fun M h hM ↦ ?_⟩
    have hbd_i : (shiftMatIdx h i).1 + β.length ≤ 2 * M := by simp only [shiftMatIdx]; omega
    have hbd_j : (shiftMatIdx h j).1 + α.length ≤ 2 * M := by simp only [shiftMatIdx]; omega
    have htop : (⟨w, ⟨(shiftMatIdx h j).1 + α.length, by omega⟩⟩ : CoveringTrunc V M) =
        ⟨w, ⟨(shiftMatIdx h i).1 + β.length, by omega⟩⟩ :=
      CoveringTrunc.ext rfl (Fin.ext (by simp only [shiftMatIdx]; omega))
    let α' := liftPathTrunc_aux_real α (shiftMatIdx h j).1 hbd_j
    let β' := liftPathTrunc_aux_real β (shiftMatIdx h i).1 hbd_i
    refine ⟨ghostPath k β' * realPath k (htop ▸ α'), ?_⟩
    rw [map_mul, coveringTruncAlgHom_ghostPath_lift, padMat_single]
    have hα : coveringTruncAlgHom k M (realPath k (htop ▸ α')) =
        Matrix.single ⟨(shiftMatIdx h i).1 + β.length, by omega⟩ (shiftMatIdx h j)
          (realPath k α) := by
      have hcast : ∀ {a b : CoveringTrunc V M} (eq : a = b)
          (p : Path (⟨u, shiftMatIdx h j⟩ : CoveringTrunc V M) a),
          coveringTruncAlgHom k M (realPath k (eq ▸ p)) =
            Matrix.single b.idx (shiftMatIdx h j) (realPath k α) ↔
          coveringTruncAlgHom k M (realPath k p) =
            Matrix.single a.idx (shiftMatIdx h j) (realPath k α) := by
        rintro a _ rfl p; exact Iff.rfl
      exact (hcast htop α').mpr (coveringTruncAlgHom_realPath_lift k α (shiftMatIdx h j).1 hbd_j)
    rw [hα, Matrix.single_mul_single_same, normalFormMonomial_def]
  | zero => exact ⟨N, fun M h _ ↦ ⟨0, by rw [map_zero, padMat_single, Matrix.single_zero]⟩⟩
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    obtain ⟨M₁, h₁⟩ := ih₁; obtain ⟨M₂, h₂⟩ := ih₂
    refine ⟨max M₁ M₂, fun M h hM ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := h₁ M h ((le_max_left M₁ M₂).trans hM)
    obtain ⟨z₂, hz₂⟩ := h₂ M h ((le_max_right M₁ M₂).trans hM)
    exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, ← padMat_add, ← Matrix.single_add]⟩
  | smul r y _ ih =>
    obtain ⟨M₁, h₁⟩ := ih
    refine ⟨M₁, fun M h hM ↦ ?_⟩
    obtain ⟨z, hz⟩ := h₁ M h hM
    exact ⟨r • z, by rw [map_smul, hz, ← padMat_smul, Matrix.smul_single]⟩

/-- Any finite family `F` of degree-compatible matrices over `LeavittPathAlgebra k V` lifts after
uniform padding `N ≤ M` into the image of `coveringTruncAlgHom k M`. -/
theorem exists_pad_family_mem_range_coveringTruncAlgHom {ι : Type*} [Finite ι] (N : ℕ)
    (F : ι → Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V))
    (hF : ∀ a i j, F a i j ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ))) :
    ∃ (M : ℕ) (h : N ≤ M) (Z : ι → LeavittPathAlgebra k (CoveringTrunc V M)),
      ∀ a : ι, coveringTruncAlgHom k M (Z a) = padMat h (F a) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose M₀ hM₀ using fun (a : ι) (p : Fin (2 * N + 1) × Fin (2 * N + 1)) ↦
    exists_pad_single_mem_range_truncAlgHom k N p.1 p.2 (hF a p.1 p.2)
  let M := N + ∑ a : ι, ∑ p : Fin (2 * N + 1) × Fin (2 * N + 1), M₀ a p
  have hNM : N ≤ M := Nat.le_add_right N _
  have hle : ∀ a p, M₀ a p ≤ M := fun a p ↦
    ((Finset.single_le_sum (f := M₀ a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun b ↦ ∑ q, M₀ b q) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ a))).trans (Nat.le_add_left _ N)
  choose z hz using fun a p ↦ hM₀ a p M hNM (hle a p)
  refine ⟨M, hNM, fun a ↦ ∑ p : Fin (2 * N + 1) × Fin (2 * N + 1), z a p, fun a ↦ ?_⟩
  rw [map_sum]; simp_rw [hz a]
  rw [← padMat_sum hNM Finset.univ (fun p : Fin (2 * N + 1) × Fin (2 * N + 1) ↦
    Matrix.single p.1 p.2 (F a p.1 p.2))]
  congr 1; ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hne; rw [Matrix.single_apply]
    exact ite_eq_right fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  · intro h; exact absurd (Finset.mem_univ (i, j)) h

end CommRingEmbed

section FieldEmbed

variable (k : Type uk) [Field k] {V : Type u} [Quiver.{v} V] [Finite V]

/-- Over a field `k` and finite quiver `V`, `coveringTruncAlgHom k N` is **injective**. -/
theorem coveringTruncAlgHom_injective [∀ a b : V, Finite (a ⟶ b)] (N : ℕ) :
    Function.Injective (coveringTruncAlgHom k (V := V) N) := by
  let hacyc := CoveringTrunc.isAcyclic (V := V) (N := N)
  let _ : DecidableEq {s : CoveringTrunc V N // TauCeti.Quiver.IsSink s} := Classical.decEq _
  let _ : ∀ s : {s : CoveringTrunc V N // TauCeti.Quiver.IsSink s},
      Fintype (SinkEndingPath s) := fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
  let _ : ∀ s : {s : CoveringTrunc V N // TauCeti.Quiver.IsSink s},
      DecidableEq (SinkEndingPath s) := fun s ↦ Classical.decEq _
  let Φ := acyclicMatrixAlgEquiv k (V := CoveringTrunc V N) hacyc
  intro z₁ z₂ hEq; rw [← sub_eq_zero] at hEq ⊢; rw [← map_sub] at hEq
  set z := z₁ - z₂
  suffices Φ z = 0 from Φ.injective (this.trans (map_zero Φ).symm)
  funext s; ext p q; by_contra hc; set c := Φ z s p q
  let e₀ : SinkEndingPath s := ⟨s.1, .nil⟩
  let A₁ := Φ.symm (Pi.single s (Matrix.single e₀ p (1 : k)))
  let A₂ := Φ.symm (Pi.single s (Matrix.single q e₀ (1 : k)))
  have hprod : Φ (A₁ * z * A₂) = Pi.single s (Matrix.single e₀ e₀ c) := by
    rw [map_mul, map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply]
    funext s'; simp only [Pi.mul_apply]
    by_cases hs : s' = s
    · subst hs; simp only [Pi.single_eq_same]; ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · by_cases ha : e₀ = a <;> by_cases hb : e₀ = b <;> simp [ha, hb, c]
        · intro r _ hrp; simp [hrp.symm]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · intro r _ hrq; simp [hrq.symm]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · simp [Pi.single_eq_of_ne hs]
  have hv_eq : Φ (vertex k s.1) = Pi.single s (Matrix.single e₀ e₀ (1 : k)) := by
    have h := acyclicMatrixAlgEquiv_symm_single k hacyc s
      (.nil : Path s.1 s.1) (.nil : Path s.1 s.1)
    rw [normalFormMonomial_def, ghostPath_nil, realPath_nil, vertex_mul_self] at h
    exact (Φ.symm_apply_eq.mp h).symm
  have hcz : A₁ * z * A₂ = c • vertex k s.1 := by
    apply Φ.injective; rw [hprod, map_smul, hv_eq]; funext s'
    by_cases hs : s' = s
    · subst hs; simp only [Pi.smul_apply, Pi.single_eq_same, Matrix.smul_single, smul_eq_mul,
        mul_one]
    · simp [Pi.smul_apply, Pi.single_eq_of_ne hs]
  have h0 : coveringTruncAlgHom k N (c • vertex k s.1) = 0 := by
    rw [← hcz, map_mul, map_mul, hEq, mul_zero, zero_mul]
  rw [map_smul, smul_eq_zero] at h0
  rcases h0 with hc0 | hv0
  · exact hc hc0
  · have hentry := congrArg (fun M ↦ M s.1.idx s.1.idx) hv0
    rw [coveringTruncAlgHom_vertex, Matrix.single_apply_same, Matrix.zero_apply] at hentry
    exact vertex_ne_zero k s.1.vertex hentry

end FieldEmbed

end GradedMatrixEmbedding

end LeavittPathAlgebra
end Quiver

/-! ### 3. Graded free retracts and uniform block-matrix coordinates -/

namespace Algebra.GradedK0

section FreeRetracts

open TauCeti

universe uk uA

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Every finitely generated graded `𝒜`-module admits a graded surjection from `free 𝒜 d`
indexed by `Fin n`. -/
theorem exists_fin_free_surjection (M : GradedModuleCat.{uA} 𝒜) [Module.Finite A M] :
    ∃ (n : ℕ) (d : Fin n → ℤ) (f : GradedModuleCat.free 𝒜 d ⟶ M), Function.Surjective f.hom := by
  obtain ⟨I, hI, dI, fI, hfI⟩ := GradedModuleCat.exists_finite_free_surjection M
  let _ : Finite I := hI; obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨n, dI ∘ e.symm, GradedModuleCat.freeLift fun i ↦
    ⟨fI.hom (GradedModuleCat.freeGenerator (e.symm i)),
      GradedModuleCat.map_mem fI (GradedModuleCat.freeGenerator_mem_free_piece (e.symm i))⟩, ?_⟩
  rw [GradedModuleCat.freeLift_surjective_iff]
  have hrange : (Set.range fun i : Fin n ↦ fI.hom (GradedModuleCat.freeGenerator (e.symm i))) =
      Set.range fun j : I ↦ fI.hom (GradedModuleCat.freeGenerator j) :=
    Set.ext fun y ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e j, by simpa using hj⟩⟩
  change Submodule.span A (Set.range fun i : Fin n ↦
    fI.hom (GradedModuleCat.freeGenerator (e.symm i))) = ⊤
  rw [hrange]
  have heq : GradedModuleCat.freeLift (d := dI)
      (fun j ↦ ⟨fI.hom (GradedModuleCat.freeGenerator j),
        GradedModuleCat.map_mem fI (GradedModuleCat.freeGenerator_mem_free_piece j)⟩) = fI :=
    GradedModuleCat.free_hom_ext fun j ↦ GradedModuleCat.freeLift_generator _ j
  exact (GradedModuleCat.freeLift_surjective_iff (d := dI) _).mp (heq.symm ▸ hfI)

/-- Over a `ℤ`-graded algebra, every object of `TauCeti.gradedFiniteProjectiveModules 𝒜` is a
graded direct summand (retract) of `free 𝒜 d` for some `n : ℕ` and `d : Fin n → ℤ`, and
conversely. -/
theorem gradedFiniteProjectiveModules_iff_exists_free_retract {M : GradedModuleCat.{uA} 𝒜} :
    gradedFiniteProjectiveModules 𝒜 M ↔
      ∃ (n : ℕ) (d : Fin n → ℤ), Nonempty (Retract M (GradedModuleCat.free 𝒜 d)) := by
  rw [gradedFiniteProjectiveModules_iff]
  refine ⟨fun ⟨hfin, hproj⟩ ↦ ?_, fun ⟨n, d, ⟨ret⟩⟩ ↦ ?_⟩
  · let _ : Module.Finite A M := hfin; let _ : Module.Projective A M := hproj
    have _ : CategoryTheory.Projective M := GradedModuleCat.projective_of_module_projective M
    obtain ⟨n, d, f, hf⟩ := exists_fin_free_surjection (𝒜 := 𝒜) M
    have _ : Epi f := (GradedModuleCat.epi_iff_surjective f).mpr hf
    exact ⟨n, d, ⟨⟨CategoryTheory.Projective.factorThru (𝟙 M) f, f,
      CategoryTheory.Projective.factorThru_comp (𝟙 M) f⟩⟩⟩
  · have hri : ret.r.hom ∘ₗ ret.i.hom = LinearMap.id := by
      rw [← GradedModuleCat.hom_comp, ret.retract, GradedModuleCat.hom_id]
    have _ : Module.Finite A (GradedModuleCat.free 𝒜 d) :=
      inferInstanceAs (Module.Finite A (DirectSum (Fin n) fun _ ↦ A))
    have _ : Module.Projective A (GradedModuleCat.free 𝒜 d) :=
      inferInstanceAs (Module.Projective A (DirectSum (Fin n) fun _ ↦ A))
    exact ⟨Module.Finite.of_surjective ret.r.hom fun x ↦ ⟨ret.i.hom x, LinearMap.congr_fun hri x⟩,
      Module.Projective.of_split ret.i.hom ret.r.hom hri⟩

end FreeRetracts
end Algebra.GradedK0

namespace Quiver.LeavittPathAlgebra

section VertexAndUniformFree

universe uk u v

variable (k : Type uk) [CommRing k] {V : Type u} [Quiver.{v} V] [Finite V]

private lemma mul_vertex_of_mem_span {u : V} {x : LeavittPathAlgebra k V}
    (hx : x ∈ (Ideal.span {vertex k u} : Ideal (LeavittPathAlgebra k V))) :
    x * vertex k u = x := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx; rw [mul_assoc, vertex_mul_self]

/-- The graded cyclic left module `L_k(V) p_u` attached to a vertex `u : V`. -/
noncomputable abbrev vertexModule (u : V) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    TauCeti.GradedModuleCat.{max uk u v} (grade k V) :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  TauCeti.GradedModuleCat.ofIdeal (grade k V) (Ideal.span {vertex k u})
    (Ideal.isHomogeneous_span_singleton (grade k V) ⟨0, vertex_mem_grade_zero k u⟩)

/-- `vertexModule k u` belongs to `TauCeti.gradedFiniteProjectiveModules (grade k V)`. -/
theorem gradedFiniteProjectiveModules_vertexModule (u : V) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    TauCeti.gradedFiniteProjectiveModules (grade k V) (vertexModule k u) := by
  intro _
  exact TauCeti.gradedFiniteProjectiveModules_ofIdeal_span_singleton (vertex_mul_self k u)
    (Ideal.isHomogeneous_span_singleton (grade k V) ⟨0, vertex_mem_grade_zero k u⟩)

/-- The graded cyclic projective left module `L_k(V) p_u` attached to a vertex `u : V`,
as an object of `(TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory`. -/
noncomputable abbrev vertexProjective (u : V) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  ⟨vertexModule k u, gradedFiniteProjectiveModules_vertexModule k u⟩

/-- The uniform graded free module `⨁_{Fin m} ⨁_{i : Fin (2*N+1)} L_k(V){i - N}`. -/
noncomputable abbrev uniformFree (m N : ℕ) :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  TauCeti.GradedModuleCat.free (grade k V)
    (fun p : Fin m × Fin (2 * N + 1) ↦ (p.2.1 : ℤ) - (N : ℤ))

/-- Extract the `(m₁ × m₂)` block matrix of `(2*N+1) × (2*N+1)` matrices representing a graded
morphism `uniformFree k m₁ N ⟶ uniformFree k m₂ N`. -/
noncomputable def homToBlockMat {m₁ m₂ N : ℕ}
    (f : uniformFree k (V := V) m₁ N ⟶ uniformFree k (V := V) m₂ N) :
    Matrix (Fin m₁) (Fin m₂)
      (Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V)) :=
  Matrix.of fun a b ↦ Matrix.of fun i j ↦
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    f.hom (TauCeti.GradedModuleCat.freeGenerator (a, i)) (b, j)

/-- Every entry `(i, j)` of `homToBlockMat k f a b` is homogeneous of degree `i - j`. -/
theorem homToBlockMat_mem_grade {m₁ m₂ N : ℕ}
    (f : uniformFree k (V := V) m₁ N ⟶ uniformFree k (V := V) m₂ N)
    (a : Fin m₁) (b : Fin m₂) (i j : Fin (2 * N + 1)) :
    homToBlockMat k f a b i j ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ)) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  have hmem := TauCeti.GradedModuleCat.map_mem f
    (TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (a, i))
  have hcoord := (TauCeti.GradedModuleCat.mem_free_piece_iff (grade k V)
    (fun p : Fin m₂ × Fin (2 * N + 1) ↦ (p.2.1 : ℤ) - (N : ℤ)) _ _).mp hmem (b, j)
  exact (by omega : ((i.1 : ℤ) - (N : ℤ)) - ((j.1 : ℤ) - (N : ℤ)) = (i.1 : ℤ) - (j.1 : ℤ)) ▸
    hcoord

private lemma free_eq_sum_freeGenerator {m N : ℕ} (x : uniformFree k (V := V) m N) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    x = ∑ p : Fin m × Fin (2 * N + 1), x p • TauCeti.GradedModuleCat.freeGenerator p := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  ext q
  change x q =
    (DirectSum.component (LeavittPathAlgebra k V) _ (fun _ ↦ LeavittPathAlgebra k V) q)
      (∑ p : Fin m × Fin (2 * N + 1), x p • TauCeti.GradedModuleCat.freeGenerator p)
  rw [map_sum, Finset.sum_eq_single q]
  · change x q = x q * TauCeti.GradedModuleCat.freeGenerator q q
    rw [TauCeti.GradedModuleCat.freeGenerator_apply, ite_eq_left rfl, mul_one]
  · intro p _ hpq; change x p * TauCeti.GradedModuleCat.freeGenerator p q = 0
    rw [TauCeti.GradedModuleCat.freeGenerator_apply, ite_eq_right hpq, mul_zero]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- Composition of graded morphisms corresponds to matrix multiplication under `homToBlockMat`. -/
@[simp]
theorem homToBlockMat_comp {m₁ m₂ m₃ N : ℕ}
    (f : uniformFree k (V := V) m₁ N ⟶ uniformFree k (V := V) m₂ N)
    (g : uniformFree k (V := V) m₂ N ⟶ uniformFree k (V := V) m₃ N) :
    homToBlockMat k (f ≫ g) = homToBlockMat k f * homToBlockMat k g := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  ext a c i l
  simp only [homToBlockMat, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
    TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply]
  conv_lhs => rw [free_eq_sum_freeGenerator k (f.hom _), map_sum]
  change (DirectSum.component (LeavittPathAlgebra k V) _ (fun _ ↦ LeavittPathAlgebra k V) (c, l))
    (∑ x : Fin m₂ × Fin (2 * N + 1),
      g.hom ((f.hom (TauCeti.GradedModuleCat.freeGenerator (a, i))) x •
        TauCeti.GradedModuleCat.freeGenerator x)) = _
  rw [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]; rfl

/-- Construct a graded morphism `uniformFree k m₁ N ⟶ uniformFree k m₂ N` from a
degree-compatible block matrix. -/
noncomputable def blockMatToHom {m₁ m₂ N : ℕ}
    (M : Matrix (Fin m₁) (Fin m₂)
      (Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V)))
    (hM : ∀ a b i j, M a b i j ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ))) :
    uniformFree k (V := V) m₁ N ⟶ uniformFree k (V := V) m₂ N :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  let A := LeavittPathAlgebra k V
  let eqv := DirectSum.linearEquivFunOnFintype A (Fin m₂ × Fin (2 * N + 1)) (fun _ ↦ A)
  TauCeti.GradedModuleCat.freeLift fun p : Fin m₁ × Fin (2 * N + 1) ↦
    ⟨eqv.symm (fun q ↦ M p.1 q.1 p.2 q.2),
      (TauCeti.GradedModuleCat.mem_free_piece_iff (grade k V)
        (fun q : Fin m₂ × Fin (2 * N + 1) ↦ (q.2.1 : ℤ) - (N : ℤ)) _ _).mpr fun q ↦ by
        have hval : (eqv.symm (fun q' ↦ M p.1 q'.1 p.2 q'.2)) q = M p.1 q.1 p.2 q.2 :=
          congrFun (eqv.apply_symm_apply (fun q' ↦ M p.1 q'.1 p.2 q'.2)) q
        rw [hval]
        exact (by omega : (p.2.1 : ℤ) - (q.2.1 : ℤ) =
          ((p.2.1 : ℤ) - (N : ℤ)) - ((q.2.1 : ℤ) - (N : ℤ))) ▸ hM p.1 q.1 p.2 q.2⟩

/-- `homToBlockMat` is a left inverse to `blockMatToHom`. -/
@[simp]
theorem homToBlockMat_blockMatToHom {m₁ m₂ N : ℕ}
    (M : Matrix (Fin m₁) (Fin m₂)
      (Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) (LeavittPathAlgebra k V)))
    (hM : ∀ a b i j, M a b i j ∈ grade k V ((i.1 : ℤ) - (j.1 : ℤ))) :
    homToBlockMat k (blockMatToHom k M hM) = M := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  let A := LeavittPathAlgebra k V
  let eqv := DirectSum.linearEquivFunOnFintype A (Fin m₂ × Fin (2 * N + 1)) (fun _ ↦ A)
  ext a b i j; simp only [homToBlockMat, blockMatToHom, Matrix.of_apply]
  rw [TauCeti.GradedModuleCat.freeLift_generator]
  exact congrFun (eqv.apply_symm_apply (fun q' ↦ M a q'.1 i q'.2)) (b, j)

/-- `homToBlockMat` is injective on morphisms `uniformFree k m₁ N ⟶ uniformFree k m₂ N`. -/
theorem homToBlockMat_injective {m₁ m₂ N : ℕ} :
    Function.Injective (homToBlockMat k (V := V) (m₁ := m₁) (m₂ := m₂) (N := N)) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  intro f g h; apply TauCeti.GradedModuleCat.free_hom_ext; intro ⟨a, i⟩; ext ⟨b, j⟩
  exact congrFun (congrFun (congrFun (congrFun h a) b) i) j

private noncomputable def uniformFreePadIncl (m : ℕ) {N M : ℕ} (h : N ≤ M) :
    uniformFree k (V := V) m N ⟶ uniformFree k (V := V) m M :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  TauCeti.GradedModuleCat.freeLift fun p : Fin m × Fin (2 * N + 1) ↦
    ⟨TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * M + 1) ↦ (r.2.1 : ℤ) - (M : ℤ))
        (p.1, shiftMatIdx h p.2),
      (by simp only [shiftMatIdx]; omega : ((shiftMatIdx h p.2).1 : ℤ) - (M : ℤ) =
        (p.2.1 : ℤ) - (N : ℤ)) ▸
      TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * M + 1) ↦ (r.2.1 : ℤ) - (M : ℤ))
        (p.1, shiftMatIdx h p.2)⟩

private lemma uniformFreePadIncl_generator (m : ℕ) {N M : ℕ} (h : N ≤ M)
    (a : Fin m) (i : Fin (2 * N + 1)) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (uniformFreePadIncl k m h).hom
      (TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * N + 1) ↦ (r.2.1 : ℤ) - (N : ℤ)) (a, i)) =
      TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * M + 1) ↦ (r.2.1 : ℤ) - (M : ℤ)) (a, shiftMatIdx h i) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  exact TauCeti.GradedModuleCat.freeLift_generator _ (a, i)

private noncomputable def uniformFreePadProj (m : ℕ) {N M : ℕ} (h : N ≤ M) :
    uniformFree k (V := V) m M ⟶ uniformFree k (V := V) m N :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  TauCeti.GradedModuleCat.freeLift fun p : Fin m × Fin (2 * M + 1) ↦
    if hp : M - N ≤ p.2.1 ∧ p.2.1 < 2 * N + 1 + (M - N) then
      let q : Fin m × Fin (2 * N + 1) := (p.1, ⟨p.2.1 - (M - N), by omega⟩)
      ⟨TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
          (d := fun r : Fin m × Fin (2 * N + 1) ↦ (r.2.1 : ℤ) - (N : ℤ)) q,
        (by dsimp only [q]; omega : ((q.2.1 : ℤ) - (N : ℤ)) = (p.2.1 : ℤ) - (M : ℤ)) ▸
        TauCeti.GradedModuleCat.freeGenerator_mem_free_piece
          (𝒜 := grade k V) (d := fun r : Fin m × Fin (2 * N + 1) ↦ (r.2.1 : ℤ) - (N : ℤ)) q⟩
    else ⟨0, Submodule.zero_mem _⟩

private lemma uniformFreePadProj_generator_mem (m : ℕ) {N M : ℕ} (h : N ≤ M)
    (a : Fin m) {i' : Fin (2 * M + 1)} (hi : M - N ≤ i'.1 ∧ i'.1 < 2 * N + 1 + (M - N)) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (uniformFreePadProj k m h).hom
      (TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * M + 1) ↦ (r.2.1 : ℤ) - (M : ℤ)) (a, i')) =
      TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * N + 1) ↦ (r.2.1 : ℤ) - (N : ℤ))
        (a, ⟨i'.1 - (M - N), by omega⟩) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  dsimp only [uniformFreePadProj]; rw [TauCeti.GradedModuleCat.freeLift_generator]
  exact congrArg Subtype.val (dite_eq_left hi)

private lemma uniformFreePadProj_generator_not_mem (m : ℕ) {N M : ℕ} (h : N ≤ M)
    (a : Fin m) {i' : Fin (2 * M + 1)} (hi : ¬ (M - N ≤ i'.1 ∧ i'.1 < 2 * N + 1 + (M - N))) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (uniformFreePadProj k m h).hom
      (TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * M + 1) ↦ (r.2.1 : ℤ) - (M : ℤ)) (a, i')) = 0 := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  dsimp only [uniformFreePadProj]; rw [TauCeti.GradedModuleCat.freeLift_generator]
  exact congrArg Subtype.val (dite_eq_right hi)

/-- Canonical graded retraction embedding `uniformFree k m N` into `uniformFree k m M` (`N ≤ M`). -/
noncomputable def uniformFreePadRetract (m : ℕ) {N M : ℕ} (h : N ≤ M) :
    Retract (uniformFree k (V := V) m N) (uniformFree k (V := V) m M) where
  i := uniformFreePadIncl k m h
  r := uniformFreePadProj k m h
  retract := by
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    apply TauCeti.GradedModuleCat.free_hom_ext; intro ⟨a, i⟩
    have hi : M - N ≤ (shiftMatIdx h i).1 ∧ (shiftMatIdx h i).1 < 2 * N + 1 + (M - N) := by
      simp [shiftMatIdx]; omega
    simp only [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.GradedModuleCat.hom_id, LinearMap.id_apply]
    rw [uniformFreePadIncl_generator, uniformFreePadProj_generator_mem k m h a hi]
    have hq : (⟨(shiftMatIdx h i).1 - (M - N), by omega⟩ : Fin (2 * N + 1)) = i :=
      Fin.ext (by simp [shiftMatIdx])
    exact congrArg (fun j : Fin (2 * N + 1) ↦
      TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
        (d := fun r : Fin m × Fin (2 * N + 1) ↦ (r.2.1 : ℤ) - (N : ℤ)) (a, j)) hq

/-- Padding a morphism via `uniformFreePadRetract` applies `padMat` entrywise to `homToBlockMat`. -/
@[simp]
theorem homToBlockMat_uniformFreePad {m₁ m₂ N M : ℕ} (h : N ≤ M)
    (f : uniformFree k (V := V) m₁ N ⟶ uniformFree k (V := V) m₂ N) :
    homToBlockMat k ((uniformFreePadRetract k m₁ h).r ≫ f ≫ (uniformFreePadRetract k m₂ h).i) =
      (homToBlockMat k f).map (padMat h) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  ext a b i' j'
  simp only [homToBlockMat, Matrix.of_apply, Matrix.map_apply, padMat,
    TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply]
  change (uniformFreePadIncl k m₂ h).hom
      (f.hom ((uniformFreePadProj k m₁ h).hom
        (TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V)
          (d := fun r : Fin m₁ × Fin (2 * M + 1) ↦ (r.2.1 : ℤ) - (M : ℤ)) (a, i')))) (b, j') = _
  by_cases hi : M - N ≤ i'.1 ∧ i'.1 < 2 * N + 1 + (M - N)
  · rw [uniformFreePadProj_generator_mem k m₁ h a hi, dite_eq_left hi]
    dsimp only
    set x : uniformFree k (V := V) m₂ N :=
      f.hom (TauCeti.GradedModuleCat.freeGenerator (a, ⟨i'.1 - (M - N), by omega⟩))
    have hx := free_eq_sum_freeGenerator k x
    conv_lhs => rw [hx, map_sum]
    change (DirectSum.component (LeavittPathAlgebra k V) (Fin m₂ × Fin (2 * M + 1))
        (fun _ ↦ LeavittPathAlgebra k V) (b, j'))
      (∑ p : Fin m₂ × Fin (2 * N + 1),
        (uniformFreePadIncl k m₂ h).hom (x p • TauCeti.GradedModuleCat.freeGenerator p)) = _
    rw [map_sum]
    by_cases hj : M - N ≤ j'.1 ∧ j'.1 < 2 * N + 1 + (M - N)
    · rw [dite_eq_left hj,
        Finset.sum_eq_single (b, (⟨j'.1 - (M - N), by omega⟩ : Fin (2 * N + 1)))]
      · rw [map_smul, uniformFreePadIncl_generator]
        change x (b, ⟨j'.1 - (M - N), by omega⟩) *
          TauCeti.GradedModuleCat.freeGenerator (b, shiftMatIdx h ⟨j'.1 - (M - N), by omega⟩)
            (b, j') = _
        have hpeq : (b, shiftMatIdx h ⟨j'.1 - (M - N), by omega⟩) = (b, j') :=
          Prod.ext rfl (Fin.ext (by dsimp only [shiftMatIdx]; omega))
        rw [TauCeti.GradedModuleCat.freeGenerator_apply, ite_eq_left hpeq, mul_one]
      · intro p _ hp; rw [map_smul, uniformFreePadIncl_generator]
        change x p * TauCeti.GradedModuleCat.freeGenerator (p.1, shiftMatIdx h p.2) (b, j') = 0
        rw [TauCeti.GradedModuleCat.freeGenerator_apply, ite_eq_right, mul_zero]
        intro heq; apply hp; rcases Prod.mk.inj heq with ⟨rfl, hj'⟩
        exact Prod.ext rfl (Fin.ext (by
          have := congrArg Fin.val hj'; simp only [shiftMatIdx] at this; dsimp only; omega))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right hj]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [map_smul, uniformFreePadIncl_generator]
      change x p * TauCeti.GradedModuleCat.freeGenerator (p.1, shiftMatIdx h p.2) (b, j') = 0
      rw [TauCeti.GradedModuleCat.freeGenerator_apply, ite_eq_right, mul_zero]
      intro heq; rcases Prod.mk.inj heq with ⟨_, hj'⟩
      have := congrArg Fin.val hj'; simp only [shiftMatIdx] at this; exact hj ⟨by omega, by omega⟩
  · rw [uniformFreePadProj_generator_not_mem k m₁ h a hi, dite_eq_right hi, map_zero, map_zero,
      DirectSum.zero_apply]

/-- Every finitely generated graded projective `L_k(V)`-module is a graded retract of
`uniformFree k m N` for some `m, N : ℕ`. -/
theorem exists_uniformFree_retract
    (P : (let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
      (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory)) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    ∃ (m N : ℕ), Nonempty (Retract P.obj (uniformFree k (V := V) m N)) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  obtain ⟨m, d, ⟨ret⟩⟩ :=
    Algebra.GradedK0.gradedFiniteProjectiveModules_iff_exists_free_retract.mp P.2
  let N := ∑ a : Fin m, (d a).natAbs
  have hle : ∀ a : Fin m, (d a).natAbs ≤ N := fun a ↦
    Finset.single_le_sum (f := fun b ↦ (d b).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  let idxOf : Fin m → Fin (2 * N + 1) := fun a ↦ ⟨(d a + N).toNat, by have := hle a; omega⟩
  have hdeg : ∀ a : Fin m, ((idxOf a).1 : ℤ) - (N : ℤ) = d a := fun a ↦ by
    have := hle a; simp only [idxOf]; omega
  refine ⟨m, N, ⟨ret.trans
    { i := TauCeti.GradedModuleCat.freeLift fun a : Fin m ↦
        ⟨TauCeti.GradedModuleCat.freeGenerator (a, idxOf a),
          (hdeg a) ▸ TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (a, idxOf a)⟩
      r := TauCeti.GradedModuleCat.freeLift fun p : Fin m × Fin (2 * N + 1) ↦
        if hp : p.2 = idxOf p.1 then
          ⟨TauCeti.GradedModuleCat.freeGenerator (𝒜 := grade k V) (d := d) p.1,
            (by rw [hp, hdeg] : d p.1 = (p.2.1 : ℤ) - (N : ℤ)) ▸
              TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (𝒜 := grade k V) (d := d) p.1⟩
        else ⟨0, Submodule.zero_mem _⟩
      retract := by
        apply TauCeti.GradedModuleCat.free_hom_ext; intro a
        simp only [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
          TauCeti.GradedModuleCat.hom_id, LinearMap.id_apply]
        rw [TauCeti.GradedModuleCat.freeLift_generator, TauCeti.GradedModuleCat.freeLift_generator]
        simp }⟩⟩

private noncomputable def vertexSumIncl {K M : ℕ} (xOf : Fin K → CoveringTrunc V M) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    TauCeti.GradedModuleCat.directSumObj
      (fun j : Fin K ↦ (vertexModule k (xOf j).vertex).shiftObj (xOf j).level) ⟶
      uniformFree k (V := V) K M :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  let A := LeavittPathAlgebra k V
  let Ms : Fin K → TauCeti.GradedModuleCat.{max uk u v} (grade k V) :=
    fun j ↦ (vertexModule k (xOf j).vertex).shiftObj (xOf j).level
  have hhom (w : V) : (Ideal.span {vertex k w} : Ideal A).IsHomogeneous (grade k V) :=
    Ideal.isHomogeneous_span_singleton (grade k V) ⟨0, vertex_mem_grade_zero k w⟩
  TauCeti.GradedModuleCat.ofHom
    (DirectSum.toModule A (Fin K) (uniformFree k (V := V) K M) fun j ↦
      ⟨⟨fun x ↦ x.1 • TauCeti.GradedModuleCat.freeGenerator (j, (xOf j).idx),
        fun x y ↦ add_smul x.1 y.1 _⟩, fun a x ↦ mul_smul a x.1 _⟩)
    (TauCeti.LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]
      have hy' : y ∈ TauCeti.InternalGrading.directSumPiece (fun j ↦ (Ms j).grading) p := by
        simpa [TauCeti.InternalGrading.directSum_piece] using hy
      refine TauCeti.InternalGrading.toModule_mem_of_mem_directSumPiece
        (fun j ↦ (Ms j).grading) (uniformFree k (V := V) K M).grading.piece _
        (fun j z hz ↦ ?_) hy'
      have hz' : z.1 ∈ grade k V (p - (xOf j).level) := by
        rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff,
          TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff (hhom _)] at hz; exact hz
      have hmem := (uniformFree k (V := V) K M).gradedSMul.smul_mem hz'
        (TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (j, (xOf j).idx))
      exact (by simp [CoveringTrunc.level] : p - (xOf j).level +
        (((xOf j).idx.1 : ℤ) - (M : ℤ)) = p) ▸ hmem)

private lemma vertexSumIncl_lof {K M : ℕ} (xOf : Fin K → CoveringTrunc V M) (j : Fin K)
    (x : ((vertexModule k (xOf j).vertex).shiftObj (xOf j).level).carrier) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (vertexSumIncl k xOf).hom
      (DirectSum.lof (LeavittPathAlgebra k V) (Fin K)
        (fun i ↦ ((vertexModule k (xOf i).vertex).shiftObj (xOf i).level).carrier) j x) =
      x.1 • TauCeti.GradedModuleCat.freeGenerator (j, (xOf j).idx) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  dsimp only [vertexSumIncl, TauCeti.GradedModuleCat.hom_ofHom]; rw [DirectSum.toModule_lof]; rfl

private noncomputable def vertexSumProj {K M : ℕ} (xOf : Fin K → CoveringTrunc V M) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    uniformFree k (V := V) K M ⟶
      TauCeti.GradedModuleCat.directSumObj
        (fun j : Fin K ↦ (vertexModule k (xOf j).vertex).shiftObj (xOf j).level) :=
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  let A := LeavittPathAlgebra k V
  let Ms : Fin K → TauCeti.GradedModuleCat.{max uk u v} (grade k V) :=
    fun j ↦ (vertexModule k (xOf j).vertex).shiftObj (xOf j).level
  have hhom (w : V) : (Ideal.span {vertex k w} : Ideal A).IsHomogeneous (grade k V) :=
    Ideal.isHomogeneous_span_singleton (grade k V) ⟨0, vertex_mem_grade_zero k w⟩
  TauCeti.GradedModuleCat.freeLift fun p : Fin K × Fin (2 * M + 1) ↦
    if hp : p.2 = (xOf p.1).idx then
      ⟨DirectSum.lof A (Fin K) (fun j ↦ Ms j) p.1
        (⟨vertex k (xOf p.1).vertex, Ideal.subset_span rfl⟩ : Ms p.1), by
        rw [TauCeti.InternalGrading.directSum_piece, DirectSum.lof_eq_of,
          ← DirectSum.lof_eq_of A (Fin K) (fun j ↦ Ms j) p.1 _]
        exact TauCeti.InternalGrading.lof_mem_directSumPiece
          (fun j ↦ (Ms j).grading) ((p.2.1 : ℤ) - (M : ℤ)) p.1
          ⟨⟨vertex k (xOf p.1).vertex, Ideal.subset_span rfl⟩, by
            rw [TauCeti.GradedModuleCat.mem_shiftObj_piece_iff,
              TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff (hhom _)]
            have h0 : ((p.2.1 : ℤ) - (M : ℤ)) - (xOf p.1).level = 0 := by
              rw [hp, CoveringTrunc.level]; omega
            rw [h0]; exact vertex_mem_grade_zero k _⟩⟩
    else ⟨0, Submodule.zero_mem _⟩

private lemma vertexSumProj_generator_eq {K M : ℕ} (xOf : Fin K → CoveringTrunc V M) (j : Fin K) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (vertexSumProj k xOf).hom (TauCeti.GradedModuleCat.freeGenerator (j, (xOf j).idx)) =
      DirectSum.lof (LeavittPathAlgebra k V) (Fin K)
        (fun i ↦ ((vertexModule k (xOf i).vertex).shiftObj (xOf i).level).carrier) j
        ⟨vertex k (xOf j).vertex, Ideal.subset_span rfl⟩ := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  dsimp only [vertexSumProj]; rw [TauCeti.GradedModuleCat.freeLift_generator]
  exact congrArg Subtype.val (dite_eq_left rfl)

private lemma vertexSumProj_generator_ne {K M : ℕ} (xOf : Fin K → CoveringTrunc V M) (j : Fin K)
    {i : Fin (2 * M + 1)} (hi : i ≠ (xOf j).idx) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (vertexSumProj k xOf).hom (TauCeti.GradedModuleCat.freeGenerator (j, i)) = 0 := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  dsimp only [vertexSumProj]; rw [TauCeti.GradedModuleCat.freeLift_generator]
  exact congrArg Subtype.val (dite_eq_right hi)

/-- Every direct sum `⨁_{j : Fin K} (L_k(V) p_{v_j}){n_j}` is a retract of `uniformFree k K M`
with block-matrix projection `diagonal (fun j ↦ coveringTruncAlgHom k M (vertex k (xOf j)))`. -/
theorem vertexSum_retract {K M : ℕ} (xOf : Fin K → CoveringTrunc V M) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    let Q := TauCeti.GradedModuleCat.directSumObj
      (fun j : Fin K ↦ (vertexModule k (xOf j).vertex).shiftObj (xOf j).level)
    ∃ ret : Retract Q (uniformFree k (V := V) K M),
      homToBlockMat k (ret.r ≫ ret.i) =
        (Matrix.diagonal fun j : Fin K ↦ vertex k (xOf j)).map (coveringTruncAlgHom k M) := by
  let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
  refine ⟨⟨vertexSumIncl k xOf, vertexSumProj k xOf, ?_⟩, ?_⟩
  · apply TauCeti.GradedModuleCat.hom_ext; apply DirectSum.linearMap_ext; intro j
    apply LinearMap.ext; rintro ⟨x, hx⟩
    simp only [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.GradedModuleCat.hom_id, LinearMap.id_apply]
    change (vertexSumProj k xOf).hom ((vertexSumIncl k xOf).hom (DirectSum.lof
      (LeavittPathAlgebra k V) (Fin K)
      (fun i ↦ ((vertexModule k (xOf i).vertex).shiftObj (xOf i).level).carrier) j ⟨x, hx⟩)) = _
    rw [vertexSumIncl_lof, LinearMap.map_smul, vertexSumProj_generator_eq, ← LinearMap.map_smul]
    congr 1; exact Subtype.ext (mul_vertex_of_mem_span k hx)
  · ext j₁ j₂ i₁ i₂
    simp only [homToBlockMat, Matrix.of_apply, Matrix.map_apply,
      TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply]
    by_cases hp : i₁ = (xOf j₁).idx
    · subst hp
      rw [vertexSumProj_generator_eq, vertexSumIncl_lof]
      change (vertex k (xOf j₁).vertex *
          TauCeti.GradedModuleCat.freeGenerator (j₁, (xOf j₁).idx) (j₂, i₂)) = _
      rw [TauCeti.GradedModuleCat.freeGenerator_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.diagonal_apply_eq, coveringTruncAlgHom_vertex, Matrix.single_apply]
        by_cases hi : (xOf j₁).idx = i₂
        · subst hi; simp
        · rw [ite_eq_right (fun h ↦ hi (Prod.mk.inj h).2), ite_eq_right (fun h ↦ hi h.2),
            mul_zero]
      · rw [Matrix.diagonal_apply_ne _ hj, map_zero, Matrix.zero_apply,
          ite_eq_right (fun h ↦ hj (Prod.mk.inj h).1), mul_zero]
    · rw [vertexSumProj_generator_ne k xOf j₁ hp, LinearMap.map_zero, DirectSum.zero_apply]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.diagonal_apply_eq, coveringTruncAlgHom_vertex, Matrix.single_apply,
          ite_eq_right (fun h ↦ hp h.1.symm)]
      · rw [Matrix.diagonal_apply_ne _ hj, map_zero, Matrix.zero_apply]

section BiproductIsos

open CategoryTheory.Limits ZeroObject

/-- Canonical isomorphism between `TauCeti.GradedModuleCat.directSumObj M` and the finite
categorical biproduct `⨁ M` over `Fin n`. -/
noncomputable def directSumObjIsoBiproduct {n : ℕ}
    {𝒜 : ℤ → Submodule k (LeavittPathAlgebra k V)}
    (M : Fin n → TauCeti.GradedModuleCat.{max uk u v} 𝒜) :
    let _ : HasFiniteBiproducts (TauCeti.GradedModuleCat.{max uk u v} 𝒜) :=
      TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
    TauCeti.GradedModuleCat.directSumObj M ≅ ⨁ M := by
  intro _
  exact IsLimit.conePointUniqueUpToIso (TauCeti.GradedModuleCat.productFanIsLimit M)
    (biproduct.isLimit M)

/-- Canonical isomorphism identifying the underlying graded module of a finite biproduct in
`(TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory` with the ambient biproduct. -/
noncomputable def finiteProjectiveBiproductIso {n : ℕ}
    {𝒜 : ℤ → Submodule k (LeavittPathAlgebra k V)}
    (f : Fin n → (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    let _ : HasFiniteBiproducts (TauCeti.gradedFiniteProjectiveModules 𝒜).FullSubcategory :=
      TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
    let _ : HasFiniteBiproducts (TauCeti.GradedModuleCat.{max uk u v} 𝒜) :=
      TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
    (⨁ f).obj ≅ ⨁ (fun j : Fin n ↦ (f j).obj) := by
  classical
  intro _ _
  let ι := (TauCeti.gradedFiniteProjectiveModules 𝒜).ι
  refine ⟨biproduct.lift fun j ↦ (biproduct.π f j).hom,
    biproduct.desc fun j ↦ (biproduct.ι f j).hom, ?_, ?_⟩
  · rw [biproduct.lift_desc]
    have h := congrArg (fun g : ⨁ f ⟶ ⨁ f ↦ ι.map g) (biproduct.total (f := f))
    rw [Functor.map_sum, CategoryTheory.Functor.map_id] at h; exact h
  · apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_π,
      Category.comp_id]
    have hij := congrArg (fun g : f i ⟶ f j ↦ ι.map g) (biproduct.ι_π f i j)
    rw [CategoryTheory.Functor.map_comp] at hij
    by_cases h : i = j
    · subst h; simp only [↓reduceDIte, eqToHom_refl, CategoryTheory.Functor.map_id] at hij ⊢
      exact hij
    · simp only [h, ↓reduceDIte, CategoryTheory.Functor.map_zero] at hij ⊢; exact hij

/-- Every finite direct sum of shifted vertex projectives `(vertexModule k (u j)).shiftObj (l j)`
belongs to `TauCeti.gradedFiniteProjectiveModules (grade k V)`. -/
theorem gradedFiniteProjectiveModules_directSumObj {n : ℕ} (u : Fin n → V) (l : Fin n → ℤ) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    TauCeti.gradedFiniteProjectiveModules (grade k V)
      (TauCeti.GradedModuleCat.directSumObj fun j ↦ (vertexModule k (u j)).shiftObj (l j)) := by
  intro _
  let f : Fin n → (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    fun j ↦ ⟨(vertexModule k (u j)).shiftObj (l j),
      TauCeti.gradedFiniteProjectiveModules_shiftObj
        (gradedFiniteProjectiveModules_vertexModule k (u j)) (l j)⟩
  let _ : HasFiniteBiproducts (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory :=
    TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
  exact (TauCeti.gradedFiniteProjectiveModules (grade k V)).prop_of_iso
    (directSumObjIsoBiproduct k (fun j ↦ (f j).obj) ≪≫ (finiteProjectiveBiproductIso k f).symm).symm
    (⨁ f).property

/-- Splitting isomorphism between a `Fin (K₁ + K₂)`-indexed direct sum of shifted vertex
projectives and the binary biproduct of the `Fin K₁` and `Fin K₂` direct sums. -/
noncomputable def directSumObjFinAddIsoBiprod {K₁ K₂ : ℕ} (u₁ : Fin K₁ → V) (l₁ : Fin K₁ → ℤ)
    (u₂ : Fin K₂ → V) (l₂ : Fin K₂ → ℤ) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    let u : Fin (K₁ + K₂) → V := Sum.elim u₁ u₂ ∘ finSumFinEquiv.symm
    let l : Fin (K₁ + K₂) → ℤ := Sum.elim l₁ l₂ ∘ finSumFinEquiv.symm
    TauCeti.GradedModuleCat.directSumObj (fun i ↦ (vertexModule k (u i)).shiftObj (l i)) ≅
      (TauCeti.GradedModuleCat.directSumObj (fun i ↦ (vertexModule k (u₁ i)).shiftObj (l₁ i))) ⊞
        (TauCeti.GradedModuleCat.directSumObj
          (fun j ↦ (vertexModule k (u₂ j)).shiftObj (l₂ j))) := by
  classical
  intro _ u l
  let _ : HasFiniteBiproducts (TauCeti.GradedModuleCat.{max uk u v} (grade k V)) :=
    TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts
  let M : Fin (K₁ + K₂) → TauCeti.GradedModuleCat.{max uk u v} (grade k V) :=
    fun i ↦ (vertexModule k (u i)).shiftObj (l i)
  let M₁ : Fin K₁ → TauCeti.GradedModuleCat.{max uk u v} (grade k V) :=
    fun i ↦ (vertexModule k (u₁ i)).shiftObj (l₁ i)
  let M₂ : Fin K₂ → TauCeti.GradedModuleCat.{max uk u v} (grade k V) :=
    fun j ↦ (vertexModule k (u₂ j)).shiftObj (l₂ j)
  have h1 (i : Fin K₁) : M (finSumFinEquiv (Sum.inl i)) = M₁ i := by simp [M, M₁, u, l]
  have h2 (j : Fin K₂) : M (finSumFinEquiv (Sum.inr j)) = M₂ j := by simp [M, M₂, u, l]
  let hom : (⨁ M) ⟶ (⨁ M₁) ⊞ (⨁ M₂) :=
    biprod.lift
      (biproduct.lift fun i ↦ biproduct.π M (finSumFinEquiv (Sum.inl i)) ≫ eqToHom (h1 i))
      (biproduct.lift fun j ↦ biproduct.π M (finSumFinEquiv (Sum.inr j)) ≫ eqToHom (h2 j))
  let inv : (⨁ M₁) ⊞ (⨁ M₂) ⟶ (⨁ M) :=
    biprod.desc
      (biproduct.desc fun i ↦ eqToHom (h1 i).symm ≫ biproduct.ι M (finSumFinEquiv (Sum.inl i)))
      (biproduct.desc fun j ↦ eqToHom (h2 j).symm ≫ biproduct.ι M (finSumFinEquiv (Sum.inr j)))
  have hι1 (i : Fin K₁) :
      biproduct.ι M (finSumFinEquiv (Sum.inl i)) ≫ hom =
        eqToHom (h1 i) ≫ biproduct.ι M₁ i ≫ biprod.inl := by
    apply biprod.hom_ext
    · apply biproduct.hom_ext; intro i'
      simp only [hom, Category.assoc, biprod.lift_fst, biproduct.lift_π, biproduct.ι_π_assoc,
        biprod.inl_fst_assoc, biproduct.ι_π]
      by_cases hi : i = i'
      · subst hi; simp only [↓reduceDIte, eqToHom_trans]
      · have hne : finSumFinEquiv (Sum.inl i : Fin K₁ ⊕ Fin K₂) ≠
            finSumFinEquiv (Sum.inl i') :=
          fun h ↦ hi (Sum.inl.inj (finSumFinEquiv.injective h))
        rw [dite_eq_right hne, dite_eq_right hi, zero_comp, comp_zero]
    · apply biproduct.hom_ext; intro j'
      simp only [hom, Category.assoc, biprod.lift_snd, biproduct.lift_π, biproduct.ι_π_assoc,
        biprod.inl_snd_assoc, zero_comp, comp_zero]
      have hne : finSumFinEquiv (Sum.inl i : Fin K₁ ⊕ Fin K₂) ≠ finSumFinEquiv (Sum.inr j') :=
        fun h ↦ by cases finSumFinEquiv.injective h
      rw [dite_eq_right hne, zero_comp]
  have hι2 (j : Fin K₂) :
      biproduct.ι M (finSumFinEquiv (Sum.inr j)) ≫ hom =
        eqToHom (h2 j) ≫ biproduct.ι M₂ j ≫ biprod.inr := by
    apply biprod.hom_ext
    · apply biproduct.hom_ext; intro i'
      simp only [hom, Category.assoc, biprod.lift_fst, biproduct.lift_π, biproduct.ι_π_assoc,
        biprod.inr_fst_assoc, zero_comp, comp_zero]
      have hne : finSumFinEquiv (Sum.inr j : Fin K₁ ⊕ Fin K₂) ≠ finSumFinEquiv (Sum.inl i') :=
        fun h ↦ by cases finSumFinEquiv.injective h
      rw [dite_eq_right hne, zero_comp]
    · apply biproduct.hom_ext; intro j'
      simp only [hom, Category.assoc, biprod.lift_snd, biproduct.lift_π, biproduct.ι_π_assoc,
        biprod.inr_snd_assoc, biproduct.ι_π]
      by_cases hj : j = j'
      · subst hj; simp only [↓reduceDIte, eqToHom_trans]
      · have hne : finSumFinEquiv (Sum.inr j : Fin K₁ ⊕ Fin K₂) ≠
            finSumFinEquiv (Sum.inr j') :=
          fun h ↦ hj (Sum.inr.inj (finSumFinEquiv.injective h))
        rw [dite_eq_right hne, dite_eq_right hj, zero_comp, comp_zero]
  let bIso : (⨁ M) ≅ (⨁ M₁) ⊞ (⨁ M₂) :=
    { hom := hom
      inv := inv
      hom_inv_id := by
        apply biproduct.hom_ext'; intro k'
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k'
        rcases s with i | j
        · rw [Category.comp_id, ← Category.assoc, hι1 i, Category.assoc, Category.assoc]
          dsimp only [inv]
          rw [biprod.inl_desc, biproduct.ι_desc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp]
        · rw [Category.comp_id, ← Category.assoc, hι2 j, Category.assoc, Category.assoc]
          dsimp only [inv]
          rw [biprod.inr_desc, biproduct.ι_desc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biproduct.hom_ext'; intro i
          rw [Category.comp_id, biprod.inl_desc_assoc, biproduct.ι_desc_assoc, Category.assoc,
            hι1 i, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp]
        · apply biproduct.hom_ext'; intro j
          rw [Category.comp_id, biprod.inr_desc_assoc, biproduct.ι_desc_assoc, Category.assoc,
            hι2 j, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp] }
  exact directSumObjIsoBiproduct k M ≪≫ bIso ≪≫
    (biprod.mapIso (directSumObjIsoBiproduct k M₁).symm (directSumObjIsoBiproduct k M₂).symm)

/-- Canonical isomorphism identifying `(P ⊞ Q).obj` in `TauCeti.GradedModuleCat (grade k V)`
with `P.obj ⊞ Q.obj`. -/
noncomputable def fullSubcategoryBiprodIso
    (P Q : (let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
      (TauCeti.gradedFiniteProjectiveModules (grade k V)).FullSubcategory)) :
    let _ : GradedAlgebra (grade k V) := gradedAlgebra k V
    (P ⊞ Q).obj ≅ P.obj ⊞ Q.obj := by
  intro _
  let ι := (TauCeti.gradedFiniteProjectiveModules (grade k V)).ι
  refine
    { hom := biprod.lift (ι.map biprod.fst) (ι.map biprod.snd)
      inv := biprod.desc (ι.map biprod.inl) (ι.map biprod.inr)
      hom_inv_id := by
        have htot := congrArg (fun g : P ⊞ Q ⟶ P ⊞ Q ↦ ι.map g) (biprod.total (X := P) (Y := Q))
        rw [Functor.map_add, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_id] at htot
        rw [biprod.lift_desc]; exact htot
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, Category.comp_id,
              biprod.inl_fst]
            exact (CategoryTheory.Functor.map_comp ι _ _).symm.trans <|
              (congrArg (fun g ↦ ι.map g) (biprod.inl_fst (X := P) (Y := Q))).trans
                (CategoryTheory.Functor.map_id ι P)
          · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, Category.comp_id,
              biprod.inl_snd]
            exact (CategoryTheory.Functor.map_comp ι _ _).symm.trans <|
              (congrArg (fun g ↦ ι.map g) (biprod.inl_snd (X := P) (Y := Q))).trans
                (CategoryTheory.Functor.map_zero ι _ _)
        · apply biprod.hom_ext
          · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, Category.comp_id,
              biprod.inr_fst]
            exact (CategoryTheory.Functor.map_comp ι _ _).symm.trans <|
              (congrArg (fun g ↦ ι.map g) (biprod.inr_fst (X := P) (Y := Q))).trans
                (CategoryTheory.Functor.map_zero ι _ _)
          · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.comp_id,
              biprod.inr_snd]
            exact (CategoryTheory.Functor.map_comp ι _ _).symm.trans <|
              (congrArg (fun g ↦ ι.map g) (biprod.inr_snd (X := P) (Y := Q))).trans
                (CategoryTheory.Functor.map_id ι Q) }

end BiproductIsos

end VertexAndUniformFree

section AcyclicDiagonalRank

universe uk u v

/-- In `CoveringTrunc V M`, the rank of the sink matrix `D` corresponding to a diagonal family of
vertex idempotents `vertex k (xOf i)` equals `∑ i, Nat.card (Path (xOf i) s.1)`. -/
theorem finrank_range_acyclicDiagonalVertexBlock (k : Type uk) [Field k]
    {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {M K : ℕ} (xOf : Fin K → CoveringTrunc V M)
    (s : {s : CoveringTrunc V M // TauCeti.Quiver.IsSink s}) :
    let hacyc := CoveringTrunc.isAcyclic (V := V) (N := M)
    let _ : Fintype (SinkEndingPath s) := @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
    let _ : DecidableEq (Fin K × SinkEndingPath s) := Classical.decEq _
    let D : Matrix (Fin K × SinkEndingPath s) (Fin K × SinkEndingPath s) k :=
      Matrix.of fun (i, p) (j, q) ↦
        acyclicMatrixAlgEquiv k hacyc (if i = j then vertex k (xOf i) else 0) s p q
    Module.finrank k (LinearMap.range (Matrix.toLin' D)) =
      ∑ i : Fin K, Nat.card (Path (xOf i) s.1) := by
  classical
  intro hacyc _ _ D
  let _ : ∀ s' : {s : CoveringTrunc V M // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : CoveringTrunc V M // TauCeti.Quiver.IsSink s},
      DecidableEq (SinkEndingPath s') := fun s' ↦ Classical.decEq _
  let S := {ip : Fin K × SinkEndingPath s // ip.2.1 = xOf ip.1}
  have hD_apply : ∀ (f : Fin K × SinkEndingPath s → k) (ip : Fin K × SinkEndingPath s),
      Matrix.toLin' D f ip = if ip.2.1 = xOf ip.1 then f ip else 0 := fun f ⟨i, p⟩ ↦ by
    change Matrix.mulVec D f (i, p) = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (i, p)]
    · dsimp only [D, Matrix.of_apply]; rw [ite_eq_left rfl, acyclicMatrixAlgEquiv_vertex_apply]
      by_cases hp : p.1 = xOf i <;> simp [hp]
    · intro ⟨j, q⟩ _ hne; dsimp only [D, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, acyclicMatrixAlgEquiv_vertex_apply]
        have hpq : p ≠ q := fun hpq ↦ hne (Prod.ext rfl hpq.symm)
        simp [hpq]
      · rw [ite_eq_right hij, map_zero, Pi.zero_apply, Matrix.zero_apply, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ (i, p)) hmem
  let e : LinearMap.range (Matrix.toLin' D) ≃ₗ[k] (S → k) :=
    { toFun := fun f ip ↦ f.1 ip.1
      invFun := fun g ↦
        ⟨fun ip ↦ if h : ip.2.1 = xOf ip.1 then g ⟨ip, h⟩ else 0,
          ⟨fun ip ↦ if h : ip.2.1 = xOf ip.1 then g ⟨ip, h⟩ else 0,
            funext fun ip ↦ by
              rw [hD_apply]; by_cases h : ip.2.1 = xOf ip.1 <;> simp [h]⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨f, ⟨w, hw⟩⟩ ↦ Subtype.ext <| funext fun ip ↦ by
        dsimp only
        have hfw : f ip = Matrix.toLin' D w ip := congrFun hw.symm ip
        rw [hD_apply] at hfw
        by_cases h : ip.2.1 = xOf ip.1
        · rw [dite_eq_left h, hfw, ite_eq_left h]
        · rw [dite_eq_right h, hfw, ite_eq_right h]
      right_inv := fun g ↦ funext fun ⟨ip, h⟩ ↦ dite_eq_left h }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun ip : Fin K × SinkEndingPath s ↦ ip.2.1 = xOf ip.1).card =
      ∑ i : Fin K, (Finset.univ.filter fun p : SinkEndingPath s ↦ p.1 = xOf i).card := by
    rw [← Fintype.card_subtype]
    have hEqv : {ip : Fin K × SinkEndingPath s // ip.2.1 = xOf ip.1} ≃
        Σ i : Fin K, {p : SinkEndingPath s // p.1 = xOf i} :=
      ⟨fun ⟨⟨i, p⟩, h⟩ ↦ ⟨i, ⟨p, h⟩⟩, fun ⟨i, ⟨p, h⟩⟩ ↦ ⟨⟨i, p⟩, h⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    rw [Fintype.card_congr hEqv, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Fintype.card_subtype _
  rw [hsplit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hP : {p : SinkEndingPath s // p.1 = xOf i} ≃ Path (xOf i) s.1 :=
    ⟨fun ⟨⟨u, p⟩, hu⟩ ↦ hu ▸ p, fun p ↦ ⟨⟨xOf i, p⟩, rfl⟩,
     by rintro ⟨⟨u, p⟩, hu⟩; dsimp only at hu; subst hu; rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr hP]

end AcyclicDiagonalRank

end Quiver.LeavittPathAlgebra
