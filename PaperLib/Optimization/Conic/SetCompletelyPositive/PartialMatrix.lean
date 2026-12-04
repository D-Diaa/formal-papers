module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SetCompletelyPositive.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Partial Symmetric Matrices, Clique Cones, and One-Step Completion

This module develops the Hilbert-space theory of `G`-partial symmetric real matrices, clique
membership predicates for positive semidefinite and general set-completely positive matrix cones,
and the one-step positive semidefinite block extension lemma:

1. **Partial symmetric matrix Hilbert space (`PaperLib.Matrix.PartialSymm`)**:
   real symmetric matrices `M` supported on the diagonal and edges of a simple graph `G`,
   equipped with entrywise extensionality `PaperLib.Matrix.PartialSymm.ext`, real Hilbert-space
   structure under the Frobenius inner product
   `inner ℝ M N = ∑ u, ∑ v, M.entry u v * N.entry u v`, the canonical isometric embedding
   `PaperLib.Matrix.PartialSymm.toSymmFrobenius`, the orthogonal sparsity projection
   `PaperLib.Matrix.SymmFrobenius.toPartialSymm G`, and completion agreement
   `PaperLib.Matrix.PartialSymm.AgreesWith`.
2. **Clique positive semidefiniteness and clique set-complete positivity**:
   `PaperLib.Matrix.PartialSymm.IsCliquePsd` (with principal-submatrix characterization
   `PaperLib.Matrix.PartialSymm.isCliquePsd_iff_forall_submatrix_posSemidef`), induced-subgraph
   restriction `PaperLib.Matrix.PartialSymm.induce`, and the general proper-cone clique membership
   predicate `PaperLib.Matrix.PartialSymm.IsCliqueSetCP` together with its specialization at the
   total cone `⊤` (`PaperLib.Matrix.PartialSymm.isCliqueSetCP_top_iff_isCliquePsd` and
   `PaperLib.Matrix.PartialSymm.exists_setCompletelyPositive_top_agreesWith_iff`).
3. **One-step positive semidefinite block completion**:
   `PaperLib.Matrix.SymmFrobenius.oneStepCompletion` on `Unit ⊕ C ⊕ R` and the Schur-complement /
   spectral square-root extension theorem `PaperLib.Matrix.PosSemidef.exists_oneStepCompletion`.

## Main definitions

- `PaperLib.Matrix.PartialSymm`, `PaperLib.Matrix.PartialSymm.toSymmFrobenius`,
  `PaperLib.Matrix.SymmFrobenius.toPartialSymmLinearMap`,
  `PaperLib.Matrix.SymmFrobenius.toPartialSymm`, `PaperLib.Matrix.PartialSymm.AgreesWith`.
- `PaperLib.Matrix.PartialSymm.IsCliquePsd`, `PaperLib.Matrix.PartialSymm.induce`,
  `PaperLib.Matrix.PartialSymm.IsCliqueSetCP`, `PaperLib.Matrix.PartialSymm.subtypeRestrictCLM`.
- `PaperLib.Matrix.SymmFrobenius.oneStepCompletion`.

## Main results

- `PaperLib.Matrix.PartialSymm.ext`, `PaperLib.Matrix.PartialSymm.entry_injective`,
  `PaperLib.Matrix.PartialSymm.agreesWith_iff_toPartialSymm_eq`,
  `PaperLib.Matrix.PartialSymm.inner_toSymmFrobenius_eq_inner_toPartialSymm`,
  `PaperLib.Matrix.PartialSymm.inner_toSymmFrobenius_eq_of_agreesWith`.
- `PaperLib.Matrix.PartialSymm.isCliquePsd_iff_forall_submatrix_posSemidef`,
  `PaperLib.Matrix.PartialSymm.isCliquePsd_of_exists_psd_agreesWith`,
  `PaperLib.Matrix.PartialSymm.IsCliquePsd.induce`.
- `PaperLib.Matrix.PartialSymm.isCliqueSetCP_of_exists_setCompletelyPositive_agreesWith`,
  `PaperLib.Matrix.PartialSymm.IsCliqueSetCP.induce`,
  `PaperLib.Matrix.PartialSymm.isCliqueSetCP_top_iff_isCliquePsd`,
  `PaperLib.Matrix.PartialSymm.exists_setCompletelyPositive_top_agreesWith_iff`.
- `PaperLib.Matrix.PosSemidef.exists_oneStepCompletion`.

## References

- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003.
  DOI: `10.1142/9789812795212`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139020411`.
- R. D. Grone, C. R. Johnson, E. M. de Sá, and H. Wolkowicz, *Positive definite completions of
  partial Hermitian matrices*, Linear Algebra Appl. 58 (1984), 109–124.
  DOI: `10.1016/0024-3795(84)90207-6`.
- J. H. Drew and C. R. Johnson, *The completely positive and doubly nonnegative completion
  problems*, Linear Multilinear Algebra 44 (1998), 85–92. DOI: `10.1080/03081089808818550`.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

/-! ### Partial symmetric matrices and Frobenius Hilbert-space structure -/

/-- A `G`-partial symmetric real matrix on vertex type `V`, recording symmetric entries on the
diagonal and along edges of `G` while vanishing on non-adjacent off-diagonal pairs. -/
structure PartialSymm {V : Type*} (G : SimpleGraph V) where
  /-- Entry function `V → V → ℝ`. -/
  entry : V → V → ℝ
  /-- Symmetry of entries `entry u v = entry v u`. -/
  symm : ∀ u v, entry u v = entry v u
  /-- Off-diagonal entries at non-adjacent vertex pairs vanish. -/
  zero_of_not_adj : ∀ u v, u ≠ v → ¬ G.Adj u v → entry u v = 0

end PaperLib.Matrix

namespace PaperLib.Matrix.PartialSymm

open _root_.Matrix (SymmFrobenius)

section Algebraic

variable {V : Type*} {G : SimpleGraph V}

/-- Entry symmetry `M.entry u v = M.entry v u`. -/
theorem entry_comm (M : PartialSymm G) (u v : V) : M.entry u v = M.entry v u := M.symm u v

/-- Two `G`-partial symmetric matrices are equal iff they agree on all diagonal and adjacent
entries. -/
@[ext] theorem ext {M N : PartialSymm G}
    (h : ∀ u v, (u = v ∨ G.Adj u v) → M.entry u v = N.entry u v) : M = N := by
  rcases M with ⟨eM, sM, zM⟩; rcases N with ⟨eN, sN, zN⟩
  congr 1; ext u v
  by_cases huv : u = v ∨ G.Adj u v
  · exact h u v huv
  · push Not at huv; rw [zM u v huv.1 huv.2, zN u v huv.1 huv.2]

/-- Entry evaluation map `PartialSymm G → V → V → ℝ` is injective. -/
theorem entry_injective : Function.Injective (entry (G := G)) :=
  fun _ _ h ↦ ext fun u v _ ↦ congrFun (congrFun h u) v

/-- Zero `G`-partial symmetric matrix. -/
instance instZero : Zero (PartialSymm G) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩⟩

/-- Entrywise addition of `G`-partial symmetric matrices. -/
instance instAdd : Add (PartialSymm G) :=
  ⟨fun M N ↦ ⟨fun u v ↦ M.entry u v + N.entry u v, fun u v ↦ by rw [M.symm, N.symm],
    fun u v h1 h2 ↦ by rw [M.zero_of_not_adj u v h1 h2, N.zero_of_not_adj u v h1 h2, add_zero]⟩⟩

/-- Entrywise negation of `G`-partial symmetric matrices. -/
instance instNeg : Neg (PartialSymm G) :=
  ⟨fun M ↦ ⟨fun u v ↦ -M.entry u v, fun u v ↦ by rw [M.symm],
    fun u v h1 h2 ↦ by rw [M.zero_of_not_adj u v h1 h2, neg_zero]⟩⟩

/-- Entrywise subtraction of `G`-partial symmetric matrices. -/
instance instSub : Sub (PartialSymm G) :=
  ⟨fun M N ↦ ⟨fun u v ↦ M.entry u v - N.entry u v, fun u v ↦ by rw [M.symm, N.symm],
    fun u v h1 h2 ↦ by rw [M.zero_of_not_adj u v h1 h2, N.zero_of_not_adj u v h1 h2, sub_zero]⟩⟩

/-- Natural-number scalar multiplication on `PaperLib.Matrix.PartialSymm G`. -/
instance instSMulNat : SMul ℕ (PartialSymm G) :=
  ⟨fun k M ↦ ⟨fun u v ↦ k • M.entry u v, fun u v ↦ by rw [M.symm],
    fun u v h1 h2 ↦ by rw [M.zero_of_not_adj u v h1 h2, smul_zero]⟩⟩

/-- Integer scalar multiplication on `PaperLib.Matrix.PartialSymm G`. -/
instance instSMulInt : SMul ℤ (PartialSymm G) :=
  ⟨fun k M ↦ ⟨fun u v ↦ k • M.entry u v, fun u v ↦ by rw [M.symm],
    fun u v h1 h2 ↦ by rw [M.zero_of_not_adj u v h1 h2, smul_zero]⟩⟩

/-- Real scalar multiplication on `PaperLib.Matrix.PartialSymm G`. -/
instance instSMulReal : SMul ℝ (PartialSymm G) :=
  ⟨fun r M ↦ ⟨fun u v ↦ r • M.entry u v, fun u v ↦ by rw [M.symm],
    fun u v h1 h2 ↦ by rw [M.zero_of_not_adj u v h1 h2, smul_zero]⟩⟩

/-- Entry of `0 : PartialSymm G` vanishes. -/
@[simp, grind =] lemma zero_entry (u v : V) : (0 : PartialSymm G).entry u v = 0 := by rfl

/-- Entry of `M + N` is the sum of entries. -/
@[simp, grind =] lemma add_entry (M N : PartialSymm G) (u v : V) :
    (M + N).entry u v = M.entry u v + N.entry u v := by rfl

/-- Entry of `-M` is the negated entry. -/
@[simp, grind =] lemma neg_entry (M : PartialSymm G) (u v : V) :
    (-M).entry u v = -M.entry u v := by rfl

/-- Entry of `M - N` is the difference of entries. -/
@[simp, grind =] lemma sub_entry (M N : PartialSymm G) (u v : V) :
    (M - N).entry u v = M.entry u v - N.entry u v := by rfl

/-- Entry of `r • M` is `r * M.entry u v`. -/
@[simp, grind =] lemma smul_entry (r : ℝ) (M : PartialSymm G) (u v : V) :
    (r • M).entry u v = r * M.entry u v := by rfl

/-- Additive commutative group structure on `PaperLib.Matrix.PartialSymm G`. -/
instance instAddCommGroup : AddCommGroup (PartialSymm G) :=
  Function.Injective.addCommGroup entry entry_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `PaperLib.Matrix.PartialSymm G`. -/
instance instModuleReal : Module ℝ (PartialSymm G) :=
  Function.Injective.module ℝ ⟨⟨entry, rfl⟩, fun _ _ ↦ rfl⟩ entry_injective fun _ _ ↦ rfl

/-- When the vertex type `V` is empty, `PaperLib.Matrix.PartialSymm G` is a subsingleton. -/
instance instSubsingleton [IsEmpty V] : Subsingleton (PartialSymm G) :=
  ⟨fun _ _ ↦ ext fun u ↦ isEmptyElim u⟩

/-- Canonical `ℝ`-linear embedding of `PaperLib.Matrix.PartialSymm G` into `Matrix.SymmFrobenius V`
extending non-adjacent off-diagonal entries by `0`. -/
def toSymmFrobenius : PartialSymm G →ₗ[ℝ] SymmFrobenius V where
  toFun M := SymmFrobenius.ofIsSymm (Matrix.of M.entry) (Matrix.ext fun u v ↦ M.symm v u)
  map_add' _ _ := by ext u v; rfl
  map_smul' _ _ := by ext u v; rfl

/-- Underlying matrix equality for `PaperLib.Matrix.PartialSymm.toSymmFrobenius`. -/
lemma toMatrix_toSymmFrobenius (M : PartialSymm G) :
    M.toSymmFrobenius.toMatrix = Matrix.of M.entry := by rfl

/-- Entry `(u, v)` of `M.toSymmFrobenius.toMatrix` equals `M.entry u v`. -/
@[simp, grind =] lemma toMatrix_toSymmFrobenius_apply (M : PartialSymm G) (u v : V) :
    M.toSymmFrobenius.toMatrix u v = M.entry u v := by rfl

/-- `PaperLib.Matrix.PartialSymm.toSymmFrobenius` is injective. -/
theorem toSymmFrobenius_injective : Function.Injective (toSymmFrobenius (G := G)) :=
  fun _ _ h ↦ ext fun u v _ ↦ congrFun (congrFun (congrArg SymmFrobenius.toMatrix h) u) v

/-- Two elements of `PaperLib.Matrix.PartialSymm G` are equal iff their `toSymmFrobenius` images
agree. -/
@[simp, grind =] lemma toSymmFrobenius_inj {M N : PartialSymm G} :
    M.toSymmFrobenius = N.toSymmFrobenius ↔ M = N := toSymmFrobenius_injective.eq_iff

/-- `M.toSymmFrobenius = 0` iff `M = 0`. -/
@[simp, grind =] lemma toSymmFrobenius_eq_zero_iff {M : PartialSymm G} :
    M.toSymmFrobenius = 0 ↔ M = 0 := map_eq_zero_iff toSymmFrobenius toSymmFrobenius_injective

/-- For finite `V`, `PaperLib.Matrix.PartialSymm G` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional [Finite V] : FiniteDimensional ℝ (PartialSymm G) :=
  FiniteDimensional.of_injective toSymmFrobenius toSymmFrobenius_injective

end Algebraic

section HilbertSpace

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Normed additive commutative group structure on `PaperLib.Matrix.PartialSymm G` induced by the
Frobenius norm on `Matrix.SymmFrobenius V`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PartialSymm G) :=
  NormedAddCommGroup.induced (PartialSymm G) (SymmFrobenius V) toSymmFrobenius
    toSymmFrobenius_injective

/-- Real inner product space structure on `PaperLib.Matrix.PartialSymm G` equipped with the
Frobenius inner product `inner ℝ M N = ∑ u, ∑ v, M.entry u v * N.entry u v`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (PartialSymm G) where
  norm_smul_le r M := by
    change ‖(r • M).toSymmFrobenius‖ ≤ ‖r‖ * ‖M.toSymmFrobenius‖
    rw [map_smul]
    exact norm_smul_le r M.toSymmFrobenius
  inner M N := inner ℝ M.toSymmFrobenius N.toSymmFrobenius
  norm_sq_eq_re_inner M := InnerProductSpace.norm_sq_eq_re_inner M.toSymmFrobenius
  conj_inner_symm M N := InnerProductSpace.conj_inner_symm M.toSymmFrobenius N.toSymmFrobenius
  add_left M N P := by
    rw [map_add]
    exact InnerProductSpace.add_left M.toSymmFrobenius N.toSymmFrobenius P.toSymmFrobenius
  smul_left M N r := by
    rw [map_smul]
    exact InnerProductSpace.smul_left M.toSymmFrobenius N.toSymmFrobenius r

/-- Completeness of `PaperLib.Matrix.PartialSymm G` for finite `V`. -/
instance instCompleteSpace : CompleteSpace (PartialSymm G) :=
  FiniteDimensional.completeSpace ℝ (PartialSymm G)

/-- The Frobenius inner product on `PaperLib.Matrix.PartialSymm G` equals
`∑ u, ∑ v, M.entry u v * N.entry u v`. -/
theorem inner_eq_sum (M N : PartialSymm G) :
    inner ℝ M N = ∑ u, ∑ v, M.entry u v * N.entry u v := by
  exact SymmFrobenius.inner_eq_sum M.toSymmFrobenius N.toSymmFrobenius

/-- Squared Frobenius norm on `PaperLib.Matrix.PartialSymm G` equals
`∑ u, ∑ v, M.entry u v ^ 2`. -/
theorem norm_sq_eq_sum_sq (M : PartialSymm G) : ‖M‖ ^ 2 = ∑ u, ∑ v, M.entry u v ^ 2 := by
  exact SymmFrobenius.norm_sq_eq_sum_sq M.toSymmFrobenius

/-- `PaperLib.Matrix.PartialSymm.toSymmFrobenius` preserves norms. -/
@[simp] theorem norm_toSymmFrobenius (M : PartialSymm G) : ‖M.toSymmFrobenius‖ = ‖M‖ := by rfl

/-- `PaperLib.Matrix.PartialSymm.toSymmFrobenius` is an isometry into `Matrix.SymmFrobenius V`. -/
theorem isometry_toSymmFrobenius : Isometry (toSymmFrobenius (G := G)) :=
  AddMonoidHomClass.isometry_of_norm toSymmFrobenius norm_toSymmFrobenius

/-- `PaperLib.Matrix.PartialSymm.toSymmFrobenius` preserves Frobenius inner products. -/
@[simp] theorem inner_toSymmFrobenius (M N : PartialSymm G) :
    inner ℝ M.toSymmFrobenius N.toSymmFrobenius = inner ℝ M N := by rfl

end HilbertSpace

end PaperLib.Matrix.PartialSymm

namespace PaperLib.Matrix.SymmFrobenius

open _root_.Matrix (SymmFrobenius)

/-- `ℝ`-linear projection from `Matrix.SymmFrobenius V` to `PaperLib.Matrix.PartialSymm G` zeroing
all non-adjacent off-diagonal entries. -/
noncomputable def toPartialSymmLinearMap {V : Type*} (G : SimpleGraph V) :
    SymmFrobenius V →ₗ[ℝ] PartialSymm G where
  toFun X := by
    classical
    exact
      { entry := fun u v ↦ if u = v ∨ G.Adj u v then X.toMatrix u v else 0
        symm := fun u v ↦ by
          have hiff : (u = v ∨ G.Adj u v) ↔ (v = u ∨ G.Adj v u) := by rw [eq_comm, G.adj_comm]
          rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl), X.toMatrix_apply_comm]
        zero_of_not_adj := fun u v huv hadj ↦ ite_eq_right fun h ↦ False.elim (h.elim huv hadj) }
  map_add' _ _ := by
    classical
    ext u v huv; simp [huv]
  map_smul' _ _ := by
    classical
    ext u v huv; simp [huv]

/-- Continuous `ℝ`-linear orthogonal projection from `Matrix.SymmFrobenius V` onto
`Matrix.PartialSymm G`, zeroing non-adjacent off-diagonal entries. -/
noncomputable def toPartialSymm {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SymmFrobenius V →L[ℝ] PartialSymm G where
  toLinearMap := toPartialSymmLinearMap G
  cont := LinearMap.continuous_of_finiteDimensional _

/-- On diagonal and adjacent entries, `SymmFrobenius.toPartialSymm G X` agrees with
`X.toMatrix`. -/
theorem toPartialSymm_entry_of_eq_or_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : SymmFrobenius V) {u v : V} (h : u = v ∨ G.Adj u v) :
    (toPartialSymm G X).entry u v = X.toMatrix u v := by
  classical
  exact ite_eq_left h

/-- On non-adjacent off-diagonal entries, `SymmFrobenius.toPartialSymm G X` vanishes. -/
theorem toPartialSymm_entry_of_not_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : SymmFrobenius V) {u v : V} (hne : u ≠ v) (hadj : ¬ G.Adj u v) :
    (toPartialSymm G X).entry u v = 0 := by
  classical
  exact ite_eq_right fun h ↦ h.elim hne hadj

/-- `SymmFrobenius.toPartialSymm G` is a left inverse to `PartialSymm.toSymmFrobenius`. -/
@[simp] theorem toPartialSymm_toSymmFrobenius {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : PartialSymm G) : toPartialSymm G M.toSymmFrobenius = M := by
  ext u v huv
  rw [toPartialSymm_entry_of_eq_or_adj G M.toSymmFrobenius huv,
    PartialSymm.toMatrix_toSymmFrobenius_apply]

/-- `SymmFrobenius.toPartialSymm G` is non-expansive in the Frobenius norm. -/
theorem norm_toPartialSymm_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : SymmFrobenius V) : ‖toPartialSymm G X‖ ≤ ‖X‖ := by
  have hsq : ‖toPartialSymm G X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [PartialSymm.norm_sq_eq_sum_sq, SymmFrobenius.norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : u = v ∨ G.Adj u v
    · rw [toPartialSymm_entry_of_eq_or_adj G X huv]
    · push Not at huv
      rw [toPartialSymm_entry_of_not_adj G X huv.1 huv.2, sq_eq_zero_iff.mpr rfl]
      exact sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end PaperLib.Matrix.SymmFrobenius

namespace PaperLib.Matrix.PartialSymm

open _root_.Matrix (SymmFrobenius)

section AgreementAndCliqueCones

variable {V : Type*} {G : SimpleGraph V}

/-- A full symmetric matrix `X : Matrix.SymmFrobenius V` agrees with (completes) a `G`-partial
symmetric matrix `M` if `X.toMatrix u v = M.entry u v` on every diagonal and `G`-adjacent pair. -/
def AgreesWith (M : PartialSymm G) (X : SymmFrobenius V) : Prop :=
  ∀ u v, (u = v ∨ G.Adj u v) → X.toMatrix u v = M.entry u v

/-- Definitional expansion of `PaperLib.Matrix.PartialSymm.AgreesWith`. -/
lemma agreesWith_def (M : PartialSymm G) (X : SymmFrobenius V) :
    M.AgreesWith X = ∀ u v, (u = v ∨ G.Adj u v) → X.toMatrix u v = M.entry u v := by rfl

/-- Logical characterization of `PaperLib.Matrix.PartialSymm.AgreesWith`. -/
@[grind =] theorem agreesWith_iff (M : PartialSymm G) (X : SymmFrobenius V) :
    M.AgreesWith X ↔ ∀ u v, (u = v ∨ G.Adj u v) → X.toMatrix u v = M.entry u v := by rfl

/-- `X : Matrix.SymmFrobenius V` agrees with `M : PaperLib.Matrix.PartialSymm G` iff the orthogonal
sparsity projection `PaperLib.Matrix.SymmFrobenius.toPartialSymm G X` equals `M`. -/
theorem agreesWith_iff_toPartialSymm_eq [Fintype V] (M : PartialSymm G) (X : SymmFrobenius V) :
    M.AgreesWith X ↔ SymmFrobenius.toPartialSymm G X = M := by
  rw [agreesWith_iff, PartialSymm.ext_iff]
  refine forall₂_congr fun u v ↦ imp_congr_right fun huv ↦ ?_
  rw [SymmFrobenius.toPartialSymm_entry_of_eq_or_adj G X huv]

/-- Adjointness of `PartialSymm.toSymmFrobenius` and `SymmFrobenius.toPartialSymm G` with respect
to the Frobenius inner product. -/
theorem inner_toSymmFrobenius_eq_inner_toPartialSymm [Fintype V]
    (M : PartialSymm G) (X : SymmFrobenius V) :
    inner ℝ M.toSymmFrobenius X = inner ℝ M (SymmFrobenius.toPartialSymm G X) := by
  rw [SymmFrobenius.inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [toMatrix_toSymmFrobenius_apply]
  by_cases huv : u = v ∨ G.Adj u v
  · rw [SymmFrobenius.toPartialSymm_entry_of_eq_or_adj G X huv]
  · push Not at huv
    rw [M.zero_of_not_adj u v huv.1 huv.2,
      SymmFrobenius.toPartialSymm_entry_of_not_adj G X huv.1 huv.2, zero_mul, zero_mul]

/-- Whenever `X : Matrix.SymmFrobenius V` completes `M : PaperLib.Matrix.PartialSymm G`, their
Frobenius inner product in `Matrix.SymmFrobenius V` equals `‖M‖ ^ 2`. -/
theorem inner_toSymmFrobenius_eq_of_agreesWith [Fintype V]
    {M : PartialSymm G} {X : SymmFrobenius V} (h : M.AgreesWith X) :
    inner ℝ M.toSymmFrobenius X = ‖M‖ ^ 2 := by
  rw [inner_toSymmFrobenius_eq_inner_toPartialSymm,
    (agreesWith_iff_toPartialSymm_eq M X).mp h, real_inner_self_eq_norm_sq]

/-- A `G`-partial symmetric matrix `M` is *clique positive semidefinite* (`IsCliquePsd`) if for
every finite clique `C` of `G`, there exists `X ∈ ProperCone.psdCone V` agreeing with `M` on
`C × C`. -/
def IsCliquePsd [Fintype V] (M : PartialSymm G) : Prop :=
  ∀ C : Finset V, G.IsClique (C : Set V) →
    ∃ X ∈ ProperCone.psdCone V, ∀ u ∈ C, ∀ v ∈ C, X.toMatrix u v = M.entry u v

/-- Definitional expansion of `PaperLib.Matrix.PartialSymm.IsCliquePsd`. -/
lemma isCliquePsd_def [Fintype V] (M : PartialSymm G) :
    M.IsCliquePsd =
      ∀ C : Finset V, G.IsClique (C : Set V) →
        ∃ X ∈ ProperCone.psdCone V, ∀ u ∈ C, ∀ v ∈ C, X.toMatrix u v = M.entry u v := by rfl

/-- Logical characterization of `PaperLib.Matrix.PartialSymm.IsCliquePsd`. -/
@[grind =] theorem isCliquePsd_iff [Fintype V] (M : PartialSymm G) :
    M.IsCliquePsd ↔
      ∀ C : Finset V, G.IsClique (C : Set V) →
        ∃ X ∈ ProperCone.psdCone V, ∀ u ∈ C, ∀ v ∈ C, X.toMatrix u v = M.entry u v := by rfl

/-- A `G`-partial symmetric matrix `M` is clique positive semidefinite if and only if for every
clique `C : Finset V` of `G`, its principal submatrix `M[C, C]` is positive semidefinite. -/
theorem isCliquePsd_iff_forall_submatrix_posSemidef [Fintype V] (M : PartialSymm G) :
    M.IsCliquePsd ↔
      ∀ C : Finset V, G.IsClique (C : Set V) →
        (M.toSymmFrobenius.toMatrix.submatrix ((↑) : C → V) ((↑) : C → V)).PosSemidef := by
  classical
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · obtain ⟨X, hX, hagree⟩ := h C hC
    have hsub :
        M.toSymmFrobenius.toMatrix.submatrix ((↑) : C → V) ((↑) : C → V) =
          X.toMatrix.submatrix ((↑) : C → V) ((↑) : C → V) := by
      ext u v; exact (hagree u.1 u.2 v.1 v.2).symm
    rw [hsub]; exact (ProperCone.mem_psdCone_iff.mp hX).submatrix ((↑) : C → V)
  · have hAC := h C hC
    let B : Matrix V V ℝ := Matrix.of fun u v ↦
      if u ∈ C then if v ∈ C then M.entry u v else 0 else 0
    have hB_symm : B.IsSymm := by
      ext u v; simp only [B, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp [hu, hv, M.symm]
    have hB_psd : B.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hB_symm) fun x ↦ ?_
      have hquad :
          star x ⬝ᵥ B *ᵥ x =
            star (fun u : C ↦ x u.1) ⬝ᵥ
              ((M.toSymmFrobenius.toMatrix.submatrix ((↑) : C → V) ((↑) : C → V)) *ᵥ
                (fun u : C ↦ x u.1)) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, B, Matrix.of_apply,
          Matrix.submatrix_apply, toMatrix_toSymmFrobenius_apply]
        have hrow : ∀ u : V,
            x u * ∑ v : V, (if u ∈ C then if v ∈ C then M.entry u v else 0 else 0) * x v =
              if u ∈ C then x u * ∑ v : C, M.entry u v.1 * x v.1 else 0 := fun u ↦ by
          by_cases hu : u ∈ C
          · simp only [hu, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
            rw [← Finset.sum_coe_sort C (fun v ↦ M.entry u v * x v)]
          · simp [hu]
        simp_rw [hrow, Finset.sum_ite_mem, Finset.univ_inter]
        exact (Finset.sum_coe_sort C (fun u ↦ x u * ∑ v : C, M.entry u v.1 * x v.1)).symm
      rw [hquad]; simpa only [star_trivial] using hAC.dotProduct_mulVec_nonneg (fun u : C ↦ x u.1)
    exact ⟨SymmFrobenius.ofIsSymm B hB_symm, ProperCone.mem_psdCone_iff.mpr hB_psd,
      fun u hu v hv ↦ by simp [B, hu, hv]⟩

/-- Every completable `G`-partial symmetric matrix is clique positive semidefinite. -/
theorem isCliquePsd_of_exists_psd_agreesWith [Fintype V] {M : PartialSymm G}
    (h : ∃ X ∈ ProperCone.psdCone V, M.AgreesWith X) : M.IsCliquePsd := by
  obtain ⟨X, hX, hagree⟩ := h
  refine fun C hC ↦ ⟨X, hX, fun u hu v hv ↦ hagree u v ?_⟩
  rcases eq_or_ne u v with rfl | huv <;> [exact .inl rfl; exact .inr (hC hu hv huv)]

/-- Restriction of a `G`-partial symmetric matrix `M` to an induced subgraph `G.induce S`. -/
def induce (M : PartialSymm G) (S : Set V) : PartialSymm (G.induce S) where
  entry u v := M.entry u.1 v.1
  symm u v := M.symm u.1 v.1
  zero_of_not_adj u v huv hadj := M.zero_of_not_adj u.1 v.1 (Subtype.coe_ne_coe.mpr huv) hadj

/-- Entry of `M.induce S` at `(u, v)` equals `M.entry u.1 v.1`. -/
@[simp] lemma induce_entry (M : PartialSymm G) (S : Set V) (u v : S) :
    (M.induce S).entry u v = M.entry u.1 v.1 := by rfl

/-- Clique positive semidefiniteness is hereditary on induced subgraphs. -/
theorem IsCliquePsd.induce [Fintype V] {M : PartialSymm G} (hM : M.IsCliquePsd)
    (S : Set V) [Fintype S] : (M.induce S).IsCliquePsd := by
  intro C' hC'
  let C : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hC : G.IsClique (C : Set V) := by
    rw [Finset.coe_map]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hC' hu hv (Subtype.coe_ne_coe.mp huv)
  obtain ⟨X, hX, hagree⟩ := hM C hC
  let B : Matrix S S ℝ := X.toMatrix.submatrix Subtype.val Subtype.val
  have hB_symm : B.IsSymm := by ext u v; exact X.toMatrix_apply_comm v.1 u.1
  exact ⟨SymmFrobenius.ofIsSymm B hB_symm,
    ProperCone.mem_psdCone_iff.mpr ((ProperCone.mem_psdCone_iff.mp hX).submatrix Subtype.val),
    fun u hu v hv ↦ hagree u.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩) v.1
      (Finset.mem_map.mpr ⟨v, hv, rfl⟩)⟩

/-- A `G`-partial symmetric matrix `M` is *clique set-completely positive* relative to a
proper cone `K : ProperCone ℝ (EuclideanSpace ℝ V)` if for every finite clique `C` of `G`, there
exists a full completion `X ∈ PaperLib.ProperCone.setCompletelyPositive K` agreeing with `M` on
`C × C`. -/
def IsCliqueSetCP {V : Type*} [Fintype V] {G : SimpleGraph V}
    (K : ProperCone ℝ (EuclideanSpace ℝ V)) (M : PartialSymm G) : Prop :=
  ∀ C : Finset V, G.IsClique (C : Set V) →
    ∃ X ∈ ProperCone.setCompletelyPositive K, ∀ u ∈ C, ∀ v ∈ C, X.toMatrix u v = M.entry u v

/-- Definitional expansion of `PaperLib.Matrix.PartialSymm.IsCliqueSetCP`. -/
lemma isCliqueSetCP_def [Fintype V] (K : ProperCone ℝ (EuclideanSpace ℝ V)) (M : PartialSymm G) :
    M.IsCliqueSetCP K =
      ∀ C : Finset V, G.IsClique (C : Set V) →
        ∃ X ∈ ProperCone.setCompletelyPositive K,
          ∀ u ∈ C, ∀ v ∈ C, X.toMatrix u v = M.entry u v := by rfl

/-- Logical characterization of `PaperLib.Matrix.PartialSymm.IsCliqueSetCP`. -/
@[grind =] theorem isCliqueSetCP_iff [Fintype V]
    (K : ProperCone ℝ (EuclideanSpace ℝ V)) (M : PartialSymm G) :
    M.IsCliqueSetCP K ↔
      ∀ C : Finset V, G.IsClique (C : Set V) →
        ∃ X ∈ ProperCone.setCompletelyPositive K,
          ∀ u ∈ C, ∀ v ∈ C, X.toMatrix u v = M.entry u v := by rfl

/-- Every `G`-partial symmetric matrix admitting a global completion in
`PaperLib.ProperCone.setCompletelyPositive K` satisfies
`PaperLib.Matrix.PartialSymm.IsCliqueSetCP K`. -/
theorem isCliqueSetCP_of_exists_setCompletelyPositive_agreesWith [Fintype V]
    {K : ProperCone ℝ (EuclideanSpace ℝ V)} {M : PartialSymm G}
    (h : ∃ X ∈ ProperCone.setCompletelyPositive K, M.AgreesWith X) : M.IsCliqueSetCP K := by
  obtain ⟨X, hX, hagree⟩ := h
  refine fun C hC ↦ ⟨X, hX, fun u hu v hv ↦ hagree u v ?_⟩
  rcases eq_or_ne u v with rfl | huv <;> [exact .inl rfl; exact .inr (hC hu hv huv)]

/-- Continuous `ℝ`-linear coordinate restriction `EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ S`
onto a vertex subset `S`. -/
noncomputable def subtypeRestrictCLM {V : Type*} (S : Set V) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ S where
  toFun v := WithLp.toLp 2 fun u : S ↦ v.ofLp u.1
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun u : S ↦ PiLp.continuous_apply 2 _ u.1)

/-- Definitional function equality for `PaperLib.Matrix.PartialSymm.subtypeRestrictCLM`. -/
lemma subtypeRestrictCLM_def {V : Type*} (S : Set V) :
    ⇑(subtypeRestrictCLM S) = fun v : EuclideanSpace ℝ V ↦
      WithLp.toLp 2 fun u : S ↦ v.ofLp u.1 := by rfl

/-- Coordinatewise evaluation of `PaperLib.Matrix.PartialSymm.subtypeRestrictCLM`. -/
@[simp, grind =] lemma subtypeRestrictCLM_apply {V : Type*} (S : Set V)
    (v : EuclideanSpace ℝ V) (u : S) :
    (subtypeRestrictCLM S v).ofLp u = v.ofLp u.1 := by rfl

/-- Clique set-complete positivity restricts along induced subgraphs to the coordinate
projection cone `K.map (subtypeRestrictCLM S)` on `EuclideanSpace ℝ S`. -/
theorem IsCliqueSetCP.induce [Fintype V] {K : ProperCone ℝ (EuclideanSpace ℝ V)}
    {M : PartialSymm G} (hM : M.IsCliqueSetCP K) (S : Set V) [Fintype S] :
    (M.induce S).IsCliqueSetCP (K.map (subtypeRestrictCLM S)) := by
  intro C' hC'
  let C : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hC : G.IsClique (C : Set V) := by
    rw [Finset.coe_map]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hC' hu hv (Subtype.coe_ne_coe.mp huv)
  obtain ⟨X, hX, hagree⟩ := hM C hC
  obtain ⟨r, v, hvK, rfl⟩ :=
    ProperCone.mem_setCompletelyPositive_iff_exists_fin_sum.mp hX
  let w : Fin r → EuclideanSpace ℝ S := fun i ↦ subtypeRestrictCLM S (v i)
  let B : SymmFrobenius S := ∑ i, SymmFrobenius.outerSelf (w i)
  have hw_mem : ∀ i, w i ∈ K.map (subtypeRestrictCLM S) := by
    intro i
    rw [ProperCone.mem_map]
    exact subset_closure ⟨v i, hvK i, rfl⟩
  refine ⟨B, ProperCone.mem_setCompletelyPositive_iff_exists_fin_sum.mpr ⟨r, w, hw_mem, rfl⟩,
    fun u hu v' hv' ↦ ?_⟩
  have hsub := hagree u.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    v'.1 (Finset.mem_map.mpr ⟨v', hv', rfl⟩)
  change (∑ i : Fin r, SymmFrobenius.outerSelf (w i)).toMatrix u v' = M.entry u.1 v'.1
  rw [← hsub]
  simp only [map_sum, Matrix.sum_apply, SymmFrobenius.toMatrix_outerSelf_apply, w,
    subtypeRestrictCLM_apply]

/-- For the total cone `⊤ : ProperCone ℝ (EuclideanSpace ℝ V)`, clique set-complete positivity
coincides with clique positive semidefiniteness. -/
theorem isCliqueSetCP_top_iff_isCliquePsd [Fintype V] (M : PartialSymm G) :
    M.IsCliqueSetCP (⊤ : ProperCone ℝ (EuclideanSpace ℝ V)) ↔ M.IsCliquePsd := by
  simp only [isCliqueSetCP_iff, isCliquePsd_iff, ProperCone.setCompletelyPositive_top_eq_psdCone]

/-- For the total cone `⊤ : ProperCone ℝ (EuclideanSpace ℝ V)`, existence of a completion in
`setCompletelyPositive ⊤` is equivalent to existence of a completion in `ProperCone.psdCone V`. -/
theorem exists_setCompletelyPositive_top_agreesWith_iff [Fintype V] (M : PartialSymm G) :
    (∃ X ∈ ProperCone.setCompletelyPositive (⊤ : ProperCone ℝ (EuclideanSpace ℝ V)),
      M.AgreesWith X) ↔
      ∃ X ∈ ProperCone.psdCone V, M.AgreesWith X := by
  simp only [ProperCone.setCompletelyPositive_top_eq_psdCone]

end AgreementAndCliqueCones

end PaperLib.Matrix.PartialSymm

/-! ### One-step positive semidefinite block completion -/

namespace PaperLib.Matrix.SymmFrobenius

open _root_.Matrix (SymmFrobenius)
open _root_.Matrix.SymmFrobenius

/-- Assembles a symmetric matrix on `Unit ⊕ C ⊕ R` from overlapping symmetric matrices
`A₁₂ : SymmFrobenius (Unit ⊕ C)`, `A₂₃ : SymmFrobenius (C ⊕ R)`, and off-diagonal vector
`z : R → ℝ` in the `(Unit, R)` block. -/
def oneStepCompletion {C R : Type*} (A₁₂ : SymmFrobenius (Unit ⊕ C))
    (A₂₃ : SymmFrobenius (C ⊕ R)) (z : R → ℝ) : SymmFrobenius (Unit ⊕ C ⊕ R) :=
  ofIsSymm
    (Matrix.of fun x y ↦ match x, y with
      | .inl (), .inl () => A₁₂.toMatrix (.inl ()) (.inl ())
      | .inl (), .inr (.inl c) => A₁₂.toMatrix (.inl ()) (.inr c)
      | .inl (), .inr (.inr r) => z r
      | .inr (.inl c), .inl () => A₁₂.toMatrix (.inr c) (.inl ())
      | .inr (.inr r), .inl () => z r
      | .inr x', .inr y' => A₂₃.toMatrix x' y')
    (by
      ext x y
      rcases x with ⟨⟨⟩⟩ | (c₁ | r₁) <;> rcases y with ⟨⟨⟩⟩ | (c₂ | r₂) <;>
        simp [A₁₂.toMatrix_apply_comm, A₂₃.toMatrix_apply_comm])

/-- Top-left diagonal entry of `PaperLib.Matrix.SymmFrobenius.oneStepCompletion`. -/
@[simp] lemma toMatrix_oneStepCompletion_inl_inl {C R : Type*}
    (A₁₂ : SymmFrobenius (Unit ⊕ C)) (A₂₃ : SymmFrobenius (C ⊕ R)) (z : R → ℝ) :
    (oneStepCompletion A₁₂ A₂₃ z).toMatrix (.inl ()) (.inl ()) =
      A₁₂.toMatrix (.inl ()) (.inl ()) := by rfl

/-- `(Unit, C)` entry of `PaperLib.Matrix.SymmFrobenius.oneStepCompletion`. -/
@[simp] lemma toMatrix_oneStepCompletion_inl_inr_inl {C R : Type*}
    (A₁₂ : SymmFrobenius (Unit ⊕ C)) (A₂₃ : SymmFrobenius (C ⊕ R)) (z : R → ℝ) (c : C) :
    (oneStepCompletion A₁₂ A₂₃ z).toMatrix (.inl ()) (.inr (.inl c)) =
      A₁₂.toMatrix (.inl ()) (.inr c) := by rfl

/-- `(Unit, R)` entry of `PaperLib.Matrix.SymmFrobenius.oneStepCompletion`. -/
@[simp] lemma toMatrix_oneStepCompletion_inl_inr_inr {C R : Type*}
    (A₁₂ : SymmFrobenius (Unit ⊕ C)) (A₂₃ : SymmFrobenius (C ⊕ R)) (z : R → ℝ) (r : R) :
    (oneStepCompletion A₁₂ A₂₃ z).toMatrix (.inl ()) (.inr (.inr r)) = z r := by rfl

/-- `(C, Unit)` entry of `PaperLib.Matrix.SymmFrobenius.oneStepCompletion`. -/
@[simp] lemma toMatrix_oneStepCompletion_inr_inl_inl {C R : Type*}
    (A₁₂ : SymmFrobenius (Unit ⊕ C)) (A₂₃ : SymmFrobenius (C ⊕ R)) (z : R → ℝ) (c : C) :
    (oneStepCompletion A₁₂ A₂₃ z).toMatrix (.inr (.inl c)) (.inl ()) =
      A₁₂.toMatrix (.inr c) (.inl ()) := by rfl

/-- `(R, Unit)` entry of `PaperLib.Matrix.SymmFrobenius.oneStepCompletion`. -/
@[simp] lemma toMatrix_oneStepCompletion_inr_inr_inl {C R : Type*}
    (A₁₂ : SymmFrobenius (Unit ⊕ C)) (A₂₃ : SymmFrobenius (C ⊕ R)) (z : R → ℝ) (r : R) :
    (oneStepCompletion A₁₂ A₂₃ z).toMatrix (.inr (.inr r)) (.inl ()) = z r := by rfl

/-- Bottom-right `(C ⊕ R) × (C ⊕ R)` block entry of
`PaperLib.Matrix.SymmFrobenius.oneStepCompletion`. -/
@[simp] lemma toMatrix_oneStepCompletion_inr_inr {C R : Type*}
    (A₁₂ : SymmFrobenius (Unit ⊕ C)) (A₂₃ : SymmFrobenius (C ⊕ R)) (z : R → ℝ) (x y : C ⊕ R) :
    (oneStepCompletion A₁₂ A₂₃ z).toMatrix (.inr x) (.inr y) = A₂₃.toMatrix x y := by
  rcases x with c | r <;> rcases y with c' | r' <;> rfl

end PaperLib.Matrix.SymmFrobenius

namespace PaperLib.Matrix

open _root_.Matrix (SymmFrobenius)

/-- **One-step positive semidefinite block completion**: if `A₁₂ : SymmFrobenius (Unit ⊕ C)` and
`A₂₃ : SymmFrobenius (C ⊕ R)` are positive semidefinite and their `C × C` principal blocks agree,
then there exists `z : R → ℝ` completing them to a positive semidefinite matrix on
`Unit ⊕ C ⊕ R`. -/
theorem PosSemidef.exists_oneStepCompletion {C R : Type*} [Finite C] [Finite R]
    {A₁₂ : SymmFrobenius (Unit ⊕ C)} {A₂₃ : SymmFrobenius (C ⊕ R)}
    (h₁₂ : A₁₂.toMatrix.PosSemidef) (h₂₃ : A₂₃.toMatrix.PosSemidef)
    (hagree : ∀ c₁ c₂ : C,
      A₁₂.toMatrix (.inr c₁) (.inr c₂) = A₂₃.toMatrix (.inl c₁) (.inl c₂)) :
    ∃ z : R → ℝ, (SymmFrobenius.oneStepCompletion A₁₂ A₂₃ z).toMatrix.PosSemidef := by
  classical
  cases nonempty_fintype C
  cases nonempty_fintype R
  open scoped MatrixOrder in
  let M : Matrix (C ⊕ R) (C ⊕ R) ℝ := CFC.sqrt A₂₃.toMatrix
  have hM_herm : M.IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A₂₃.toMatrix)).isHermitian
  have hMM : M * M = A₂₃.toMatrix := CFC.sqrt_mul_sqrt_self A₂₃.toMatrix h₂₃.nonneg
  have hM_symm : ∀ x y, M x y = M y x := fun x y ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hM_herm y) x
  let a : ℝ := A₁₂.toMatrix (.inl ()) (.inl ())
  let b : C → ℝ := fun c ↦ A₁₂.toMatrix (.inl ()) (.inr c)
  let DC : Matrix C C ℝ := Matrix.of fun c₁ c₂ ↦ A₁₂.toMatrix (.inr c₁) (.inr c₂)
  have hb_symm : ∀ c : C, A₁₂.toMatrix (.inr c) (.inl ()) = b c :=
    fun c ↦ A₁₂.toMatrix_apply_comm (.inr c) (.inl ())
  have ha_nonneg : 0 ≤ a := h₁₂.diag_nonneg (i := .inl ())
  have hunit : ∀ f : Unit → ℝ, (∑ x : Unit, f x) = f () := fun f ↦ Fintype.sum_unique f
  have hquad₁₂ : ∀ (t : ℝ) (u : C → ℝ),
      0 ≤ a * t ^ 2 + 2 * t * (∑ c : C, b c * u c) +
        ∑ c₁ : C, ∑ c₂ : C, u c₁ * DC c₁ c₂ * u c₂ := by
    intro t u
    have hw := h₁₂.dotProduct_mulVec_nonneg (Sum.elim (fun _ ↦ t) u)
    have hexp :
        star (Sum.elim (fun _ ↦ t) u) ⬝ᵥ A₁₂.toMatrix *ᵥ Sum.elim (fun _ ↦ t) u =
          a * t ^ 2 + 2 * t * (∑ c : C, b c * u c) +
            ∑ c₁ : C, ∑ c₂ : C, u c₁ * DC c₁ c₂ * u c₂ := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      rw [Fintype.sum_sum_type, hunit]; simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Fintype.sum_sum_type, hunit]; simp only [Sum.elim_inl, Sum.elim_inr]
      have h2 :
          ∑ x : C, u x * ∑ y : Unit ⊕ C, A₁₂.toMatrix (.inr x) y * Sum.elim (fun _ ↦ t) u y =
          ∑ c : C, u c * (b c * t + ∑ c₂ : C, DC c c₂ * u c₂) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fintype.sum_sum_type, hunit]; simp only [Sum.elim_inl, Sum.elim_inr]
        rw [hb_symm c]; rfl
      rw [h2]; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hcomm : ∑ c : C, u c * (b c * t) = ∑ c : C, t * (b c * u c) :=
        Finset.sum_congr rfl fun c _ ↦ by ring
      have hC : ∑ c₁ : C, ∑ c₂ : C, u c₁ * (DC c₁ c₂ * u c₂) =
          ∑ c₁ : C, ∑ c₂ : C, u c₁ * DC c₁ c₂ * u c₂ :=
        Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ by ring
      have hsum_t : ∑ c : C, t * (b c * u c) = t * ∑ c : C, b c * u c :=
        (Finset.mul_sum _ _ _).symm
      have h2t : ∑ c : C, 2 * t * (b c * u c) = 2 * t * ∑ c : C, b c * u c :=
        (Finset.mul_sum _ _ _).symm
      rw [hcomm, hC, hsum_t, h2t]
      change t * (a * t) + t * ∑ c : C, b c * u c +
          (t * ∑ c : C, b c * u c + ∑ c₁ : C, ∑ c₂ : C, u c₁ * DC c₁ c₂ * u c₂) =
        a * t ^ 2 + 2 * t * (∑ c : C, b c * u c) + ∑ c₁ : C, ∑ c₂ : C, u c₁ * DC c₁ c₂ * u c₂
      ring
    linarith
  have hDC_eq :
      ∀ c₁ c₂ : C, DC c₁ c₂ = ∑ k : C ⊕ R, M k (.inl c₁) * M k (.inl c₂) := fun c₁ c₂ ↦ by
    change A₁₂.toMatrix (.inr c₁) (.inr c₂) = _
    rw [hagree c₁ c₂, ← hMM, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hM_symm (.inl c₁) k]
  let L : EuclideanSpace ℝ C →ₗ[ℝ] EuclideanSpace ℝ C :=
    { toFun := fun u ↦ WithLp.toLp 2 (DC *ᵥ u.ofLp)
      map_add' := fun u v ↦ by congr 1; exact Matrix.mulVec_add DC u.ofLp v.ofLp
      map_smul' := fun r u ↦ by congr 1; exact Matrix.mulVec_smul DC r u.ofLp }
  let bVec : EuclideanSpace ℝ C := WithLp.toLp 2 b
  have hb_mem_orth : bVec ∈ (LinearMap.range L)ᗮᗮ := by
    intro u hu
    have huL : inner ℝ (L u) u = 0 := hu (L u) (LinearMap.mem_range_self L u)
    have hu_quad : ∑ c₁ : C, ∑ c₂ : C, u.ofLp c₁ * DC c₁ c₂ * u.ofLp c₂ = 0 := by
      have hinner : inner ℝ (L u) u = ∑ c₁ : C, ∑ c₂ : C, u.ofLp c₁ * DC c₁ c₂ * u.ofLp c₂ := by
        rw [PiLp.inner_apply]
        have hterm : ∀ c : C, inner ℝ ((L u).ofLp c) (u.ofLp c) =
            ∑ c₁ : C, u.ofLp c * (DC c c₁ * u.ofLp c₁) := fun c ↦ by
          rw [RCLike.inner_apply, conj_trivial]
          change u.ofLp c * ∑ c₁ : C, DC c c₁ * u.ofLp c₁ = _
          rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
        exact Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ by ring
      linarith
    let s : ℝ := ∑ c : C, b c * u.ofLp c
    have hs_eq : inner ℝ u bVec = s := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ by simp [bVec, mul_comm]
    have hpoly := hquad₁₂ (-s / (a + 1)) u.ofLp
    rw [hu_quad, add_zero] at hpoly
    have hid : a * (-s / (a + 1)) ^ 2 + 2 * (-s / (a + 1)) * s =
        -((a + 2) * s ^ 2 / (a + 1) ^ 2) := by
      have ha1 : a + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hid] at hpoly
    have hnonpos : (a + 2) * s ^ 2 / (a + 1) ^ 2 ≤ 0 := by linarith
    have hden : 0 < (a + 1) ^ 2 := by positivity
    have hnum : (a + 2) * s ^ 2 ≤ 0 :=
      (div_nonpos_iff.mp hnonpos).elim (fun h ↦ False.elim (by linarith)) (fun h ↦ h.1)
    have hsq_nonpos : s ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnum (by linarith)
    rw [hs_eq, sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg s))]
  have : CompleteSpace (LinearMap.range L) := FiniteDimensional.completeSpace ℝ (LinearMap.range L)
  obtain ⟨u₀, hu₀⟩ := (Submodule.orthogonal_orthogonal (LinearMap.range L)) ▸ hb_mem_orth
  have hDC_u₀ : ∀ c : C, ∑ c' : C, DC c c' * u₀.ofLp c' = b c := fun c ↦ by
    change (L u₀).ofLp c = bVec.ofLp c; rw [hu₀]
  let bHat : C ⊕ R → ℝ := fun k ↦ ∑ c : C, M k (.inl c) * u₀.ofLp c
  let z : R → ℝ := fun r ↦ ∑ k : C ⊕ R, M k (.inr r) * bHat k
  have hb_hat_eq : ∀ c : C, ∑ k : C ⊕ R, M k (.inl c) * bHat k = b c := fun c ↦ by
    simp_rw [bHat, Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 : ∀ c' : C, (∑ k : C ⊕ R, M k (.inl c) * (M k (.inl c') * u₀.ofLp c')) =
        DC c c' * u₀.ofLp c' := fun c' ↦ by
      rw [hDC_eq c c', Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [h1]; exact hDC_u₀ c
  have hbHat_sq : ∑ k : C ⊕ R, bHat k ^ 2 ≤ a := by
    have hnorm_bHat : ∑ k : C ⊕ R, bHat k ^ 2 = ∑ c : C, b c * u₀.ofLp c := by
      simp_rw [sq, bHat, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ by
        have h1 : (∑ k : C ⊕ R, M k (.inl c) * u₀.ofLp c * bHat k) =
            (∑ k : C ⊕ R, M k (.inl c) * bHat k) * u₀.ofLp c := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, hb_hat_eq c, mul_comm]
    have hDC_quad :
        ∑ c₁ : C, ∑ c₂ : C, (-u₀.ofLp c₁) * DC c₁ c₂ * (-u₀.ofLp c₂) =
          ∑ c : C, b c * u₀.ofLp c := by
      calc ∑ c₁ : C, ∑ c₂ : C, (-u₀.ofLp c₁) * DC c₁ c₂ * (-u₀.ofLp c₂)
        _ = ∑ c₁ : C, u₀.ofLp c₁ * ∑ c₂ : C, DC c₁ c₂ * u₀.ofLp c₂ :=
            Finset.sum_congr rfl fun c₁ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c₂ _ ↦ by ring
        _ = ∑ c : C, b c * u₀.ofLp c :=
            Finset.sum_congr rfl fun c _ ↦ by rw [hDC_u₀ c, mul_comm]
    have hq := hquad₁₂ 1 (-u₀.ofLp)
    simp only [Pi.neg_apply, one_pow, mul_one] at hq
    have hneg : ∑ c : C, b c * -u₀.ofLp c = -(∑ c : C, b c * u₀.ofLp c) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hneg, hDC_quad, ← hnorm_bHat] at hq; linarith
  refine ⟨z, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (SymmFrobenius.oneStepCompletion A₁₂ A₂₃ z).isSymm_toMatrix)
    fun w ↦ ?_⟩
  let t : ℝ := w (.inl ())
  let u : C → ℝ := fun c ↦ w (.inr (.inl c))
  let v : R → ℝ := fun r ↦ w (.inr (.inr r))
  let y : C ⊕ R → ℝ := fun k ↦ (∑ c : C, M k (.inl c) * u c) + (∑ r : R, M k (.inr r) * v r)
  have hcross : (∑ c : C, b c * u c) + (∑ r : R, z r * v r) = ∑ k : C ⊕ R, bHat k * y k := by
    have hbu : ∑ c : C, b c * u c = ∑ k : C ⊕ R, bHat k * (∑ c : C, M k (.inl c) * u c) := by
      have h1 : ∀ c : C, b c * u c = ∑ k : C ⊕ R, bHat k * (M k (.inl c) * u c) := fun c ↦ by
        rw [← hb_hat_eq c, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    have hzv : ∑ r : R, z r * v r = ∑ k : C ⊕ R, bHat k * (∑ r : R, M k (.inr r) * v r) := by
      have h1 : ∀ r : R, z r * v r = ∑ k : C ⊕ R, bHat k * (M k (.inr r) * v r) := fun r ↦ by
        simp only [z, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hbu, hzv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [y, mul_add]
  have hquad₂₃ :
      (∑ x : C ⊕ R, w (.inr x) * ∑ x' : C ⊕ R, A₂₃.toMatrix x x' * w (.inr x')) =
        ∑ k : C ⊕ R, y k ^ 2 := by
    have hy_eq : ∀ k : C ⊕ R, (∑ x : C ⊕ R, M k x * w (.inr x)) = y k := fun k ↦
      Fintype.sum_sum_type fun x ↦ M k x * w (.inr x)
    have hA : ∀ x x' : C ⊕ R, A₂₃.toMatrix x x' = ∑ k : C ⊕ R, M k x * M k x' := fun x x' ↦ by
      rw [← hMM, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hM_symm x k]
    have hlhs :
        (∑ x : C ⊕ R, w (.inr x) * ∑ x' : C ⊕ R, A₂₃.toMatrix x x' * w (.inr x')) =
          ∑ x : C ⊕ R, ∑ x' : C ⊕ R, ∑ k : C ⊕ R,
            w (.inr x) * M k x * M k x' * w (.inr x') := by
      simp_rw [hA, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs :
        (∑ k : C ⊕ R, y k ^ 2) =
          ∑ x : C ⊕ R, ∑ x' : C ⊕ R, ∑ k : C ⊕ R,
            w (.inr x) * M k x * M k x' * w (.inr x') := by
      have h1 : (∑ k : C ⊕ R, y k ^ 2) =
          ∑ k : C ⊕ R, ∑ x : C ⊕ R, ∑ x' : C ⊕ R,
            w (.inr x) * M k x * M k x' * w (.inr x') := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hy_eq k, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ by ring
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    exact hlhs.trans hrhs.symm
  have hfull :
      star w ⬝ᵥ (SymmFrobenius.oneStepCompletion A₁₂ A₂₃ z).toMatrix *ᵥ w =
        (a - ∑ k : C ⊕ R, bHat k ^ 2) * t ^ 2 + ∑ k : C ⊕ R, (t * bHat k + y k) ^ 2 := by
    have hsplit :
        star w ⬝ᵥ (SymmFrobenius.oneStepCompletion A₁₂ A₂₃ z).toMatrix *ᵥ w =
          a * t ^ 2 + 2 * t * ((∑ c : C, b c * u c) + (∑ r : R, z r * v r)) +
            ∑ x : C ⊕ R, w (.inr x) * ∑ x' : C ⊕ R, A₂₃.toMatrix x x' * w (.inr x') := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      rw [Fintype.sum_sum_type, hunit, Fintype.sum_sum_type, hunit,
        SymmFrobenius.toMatrix_oneStepCompletion_inl_inl]
      have h1r :
          (∑ x : C ⊕ R,
            (SymmFrobenius.oneStepCompletion A₁₂ A₂₃ z).toMatrix
              (.inl ()) (.inr x) * w (.inr x)) =
            (∑ c : C, b c * u c) + (∑ r : R, z r * v r) := by
        rw [Fintype.sum_sum_type]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun c _ ↦ by
            rw [SymmFrobenius.toMatrix_oneStepCompletion_inl_inr_inl])
          (Finset.sum_congr rfl fun r _ ↦ by
            rw [SymmFrobenius.toMatrix_oneStepCompletion_inl_inr_inr])
      rw [h1r]
      have h2 :
          (∑ x : C ⊕ R, w (.inr x) *
            ∑ y' : Unit ⊕ C ⊕ R,
              (SymmFrobenius.oneStepCompletion A₁₂ A₂₃ z).toMatrix (.inr x) y' * w y') =
            (∑ c : C,
                u c * (b c * t + ∑ x' : C ⊕ R, A₂₃.toMatrix (.inl c) x' * w (.inr x'))) +
              (∑ r : R,
                v r * (z r * t + ∑ x' : C ⊕ R, A₂₃.toMatrix (.inr r) x' * w (.inr x'))) := by
        rw [Fintype.sum_sum_type]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun c _ ↦ ?_) (Finset.sum_congr rfl fun r _ ↦ ?_)
        · rw [Fintype.sum_sum_type, hunit]
          simp only [SymmFrobenius.toMatrix_oneStepCompletion_inr_inl_inl,
            SymmFrobenius.toMatrix_oneStepCompletion_inr_inr, hb_symm]; rfl
        · rw [Fintype.sum_sum_type, hunit]
          simp only [SymmFrobenius.toMatrix_oneStepCompletion_inr_inr_inl,
            SymmFrobenius.toMatrix_oneStepCompletion_inr_inr]; rfl
      rw [h2]
      have h3 :
          (∑ x : C ⊕ R, w (.inr x) * ∑ x' : C ⊕ R, A₂₃.toMatrix x x' * w (.inr x')) =
            (∑ c : C, u c * ∑ x' : C ⊕ R, A₂₃.toMatrix (.inl c) x' * w (.inr x')) +
              (∑ r : R, v r * ∑ x' : C ⊕ R, A₂₃.toMatrix (.inr r) x' * w (.inr x')) :=
        Fintype.sum_sum_type fun x ↦ w (.inr x) * ∑ x' : C ⊕ R, A₂₃.toMatrix x x' * w (.inr x')
      rw [h3]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hcu : ∑ c : C, u c * (b c * t) = t * ∑ c : C, b c * u c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      have hrv : ∑ r : R, v r * (z r * t) = t * ∑ r : R, z r * v r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hbu_top : ∑ c : C, w (.inl ()) * (b c * u c) = t * ∑ c : C, b c * u c :=
        (Finset.mul_sum _ _ _).symm
      have hzv_top : ∑ r : R, w (.inl ()) * (z r * v r) = t * ∑ r : R, z r * v r :=
        (Finset.mul_sum _ _ _).symm
      have h2bu : ∑ c : C, 2 * t * (b c * u c) = 2 * t * ∑ c : C, b c * u c :=
        (Finset.mul_sum _ _ _).symm
      have h2zv : ∑ r : R, 2 * t * (z r * v r) = 2 * t * ∑ r : R, z r * v r :=
        (Finset.mul_sum _ _ _).symm
      rw [hcu, hrv, hbu_top, hzv_top, h2bu, h2zv]
      have hlhs_w :
          w (.inl ()) * (A₁₂.toMatrix (.inl ()) (.inl ()) * w (.inl ())) = a * t ^ 2 := by
        change t * (a * t) = a * t ^ 2; ring
      rw [hlhs_w]
      change a * t ^ 2 + (t * ∑ c : C, b c * u c + t * ∑ r : R, z r * v r) +
          ((t * ∑ c : C, b c * u c +
              ∑ x : C, ∑ x' : C ⊕ R, u x * (A₂₃.toMatrix (.inl x) x' * w (.inr x'))) +
            (t * ∑ r : R, z r * v r +
              ∑ x : R, ∑ x' : C ⊕ R, v x * (A₂₃.toMatrix (.inr x) x' * w (.inr x')))) =
        a * t ^ 2 + (2 * t * ∑ c : C, b c * u c + 2 * t * ∑ r : R, z r * v r) +
          ((∑ x : C, ∑ x' : C ⊕ R, u x * (A₂₃.toMatrix (.inl x) x' * w (.inr x'))) +
            (∑ x : R, ∑ x' : C ⊕ R, v x * (A₂₃.toMatrix (.inr x) x' * w (.inr x'))))
      ring
    rw [hsplit, hcross, hquad₂₃]
    have hsq_exp :
        ∑ k : C ⊕ R, (t * bHat k + y k) ^ 2 =
          (∑ k : C ⊕ R, bHat k ^ 2) * t ^ 2 +
            2 * t * (∑ k : C ⊕ R, bHat k * y k) + ∑ k : C ⊕ R, y k ^ 2 := by
      have hterm : ∀ k : C ⊕ R,
          (t * bHat k + y k) ^ 2 = bHat k ^ 2 * t ^ 2 + 2 * t * (bHat k * y k) + y k ^ 2 :=
        fun k ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    linarith
  rw [hfull]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hbHat_sq) (sq_nonneg t))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

end PaperLib.Matrix
