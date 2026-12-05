module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finiteness

/-!
# Foundations of the Rank and Sum-Rank Metrics

This module develops the foundational linear-algebraic, matricial, vectorial, and enumerative API
for rank-metric and sum-rank-metric coding theory: linear-map rank weights and distances with their
`MetricSpace` wrapper (`PaperLib.LinearMap.rankWeight`, `PaperLib.LinearMap.rankDist`,
`PaperLib.RankMetric.RankMetricHom`), matrix and vector rank supports, extension-field
coordinate-matrix equivalences, basis-independence and subspace-product dimension bounds, sum-rank
weights and distances with single-block and Hamming specializations
(`PaperLib.RankMetric.SumRankHom`, `PaperLib.Submodule.sumRankVecWeight`), and exact finite-field
rank-weight sphere enumeration with concrete $\mathbb{F}_2$ benchmarks.

## Main declarations

* `PaperLib.LinearMap.rankWeight`, `PaperLib.LinearMap.rankDist`,
  `PaperLib.RankMetric.RankMetricHom`, `PaperLib.RankMetric.RankMetricHom.instMetricSpace`,
  `PaperLib.RankMetric.RankMetricHom.dist_eq_rankDist`.
* `PaperLib.RankMetric.matrixSupport`, `PaperLib.RankMetric.matrixSupport_eq_span_col`,
  `PaperLib.RankMetric.finrank_matrixSupport`, `PaperLib.Matrix.mulVecLin_rankWeight`.
* `PaperLib.Module.Basis.coordMatrixEquiv`,
  `PaperLib.Module.Basis.coordMatrixSubmoduleOrderIso`,
  `PaperLib.Module.Basis.rank_coordMatrixEquiv`.
* `PaperLib.Submodule.vecRankSupport`, `PaperLib.Submodule.vecRankWeight`,
  `PaperLib.Submodule.vecRankDist`, `PaperLib.Submodule.linearCombination_rankWeight`.
* `PaperLib.Submodule.le_mul_of_one_mem_left`, `PaperLib.Submodule.le_mul_of_one_mem_right`,
  `PaperLib.Submodule.span_range_basis_mul_eq`, `PaperLib.Submodule.finrank_mul_le_mul`.
* `PaperLib.LinearMap.sumRankWeight`, `PaperLib.LinearMap.sumRankDist`,
  `PaperLib.RankMetric.SumRankHom`, `PaperLib.RankMetric.SumRankHom.instMetricSpace`,
  `PaperLib.Submodule.sumRankVecWeight`, `PaperLib.Submodule.sumRankVecDist`,
  `PaperLib.Submodule.sumRankVecWeight_unit_eq_hammingNorm`,
  `PaperLib.Submodule.sumRankVecDist_unit_eq_hammingDist`.
* `PaperLib.Submodule.natCard_linearIndependent_fin`,
  `PaperLib.Submodule.natCard_vecRankWeight_mul_eq`,
  `PaperLib.Submodule.natCard_vecRankWeight_eq_real`.
* `PaperLib.RankMetric.natCard_vecRankWeight_one_zmod_two`,
  `PaperLib.RankMetric.natCard_vecRankWeight_two_zmod_two`,
  `PaperLib.RankMetric.exists_forall_ne_zero_and_vecRankWeight_lt_zmod_two`,
  `PaperLib.RankMetric.not_exists_vecRankWeight_three_zmod_two`.
-/

public section

open scoped Matrix Pointwise

/-! ### 1. Linear-map rank weight, rank distance, and metric wrapper -/

namespace PaperLib.LinearMap

section DivisionRing
variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- The *rank weight* $w_{\mathrm{R}}(c) = \dim_F \mathrm{im}(c)$ of $c : V \to_F W$. -/
@[expose] noncomputable def rankWeight (c : V →ₗ[F] W) : ℕ := Module.finrank F (LinearMap.range c)

theorem rankWeight_def (c : V →ₗ[F] W) :
    rankWeight c = Module.finrank F (LinearMap.range c) := rfl

/-- The *rank distance* $d_{\mathrm{R}}(c, c') = w_{\mathrm{R}}(c - c')$ on $V \to_F W$. -/
@[expose] noncomputable def rankDist (c c' : V →ₗ[F] W) : ℕ := rankWeight (c - c')

theorem rankDist_def (c c' : V →ₗ[F] W) : rankDist c c' = rankWeight (c - c') := rfl

@[simp, grind =] theorem rankWeight_zero : rankWeight (0 : V →ₗ[F] W) = 0 := by
  rw [rankWeight_def, LinearMap.range_zero, finrank_bot]

@[simp, grind =] theorem rankWeight_neg (c : V →ₗ[F] W) : rankWeight (-c) = rankWeight c := by
  have hrng : LinearMap.range (-c) = LinearMap.range c := by
    ext y; simp only [LinearMap.mem_range, LinearMap.neg_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩
  rw [rankWeight_def, rankWeight_def, hrng]

@[simp, grind =] theorem rankDist_self (c : V →ₗ[F] W) : rankDist c c = 0 := by
  rw [rankDist_def, sub_self, rankWeight_zero]

/-- Symmetry of `PaperLib.LinearMap.rankDist`. -/
theorem rankDist_comm (c c' : V →ₗ[F] W) : rankDist c c' = rankDist c' c := by
  rw [rankDist_def, rankDist_def, ← neg_sub, rankWeight_neg]

@[simp, grind =] theorem rankDist_zero_right (c : V →ₗ[F] W) :
    rankDist c 0 = rankWeight c := by
  rw [rankDist_def, sub_zero]

@[simp, grind =] theorem rankDist_zero_left (c : V →ₗ[F] W) :
    rankDist (0 : V →ₗ[F] W) c = rankWeight c := by rw [rankDist_comm, rankDist_zero_right]

section FiniteDomain
variable [Module.Finite F V]

/-- Over a finite-dimensional domain $V$, an $F$-linear map has rank weight zero iff it is zero. -/
theorem rankWeight_eq_zero_iff {c : V →ₗ[F] W} : rankWeight c = 0 ↔ c = 0 := by
  rw [rankWeight_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

/-- Over a finite-dimensional domain $V$, `rankWeight c ≤ Module.finrank F V`. -/
theorem rankWeight_le_finrank_left (c : V →ₗ[F] W) : rankWeight c ≤ Module.finrank F V :=
  c.finrank_range_le

/-- Subadditivity of `PaperLib.LinearMap.rankWeight` over a finite-dimensional domain $V$. -/
theorem rankWeight_add_le (c c' : V →ₗ[F] W) :
    rankWeight (c + c') ≤ rankWeight c + rankWeight c' := by
  let U := LinearMap.range c
  let U' := LinearMap.range c'
  let S := LinearMap.range (U.subtype.coprod U'.subtype)
  have hle : LinearMap.range (c + c') ≤ S := fun _ ⟨x, hx⟩ ↦
    hx ▸ ⟨(⟨c x, LinearMap.mem_range_self c x⟩, ⟨c' x, LinearMap.mem_range_self c' x⟩), rfl⟩
  calc
    rankWeight (c + c') ≤ Module.finrank F S :=
      LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
    _ ≤ Module.finrank F (U × U') := (U.subtype.coprod U'.subtype).finrank_range_le
    _ = rankWeight c + rankWeight c' := Module.finrank_prod

/-- Over a finite-dimensional domain $V$, two linear maps have rank distance zero iff equal. -/
theorem rankDist_eq_zero_iff {c c' : V →ₗ[F] W} : rankDist c c' = 0 ↔ c = c' := by
  rw [rankDist_def, rankWeight_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `PaperLib.LinearMap.rankDist` over a finite-dimensional domain $V$. -/
theorem rankDist_triangle (c₁ c₂ c₃ : V →ₗ[F] W) :
    rankDist c₁ c₃ ≤ rankDist c₁ c₂ + rankDist c₂ c₃ := by
  have hsub : c₁ - c₃ = (c₁ - c₂) + (c₂ - c₃) := by abel
  rw [rankDist_def, rankDist_def, rankDist_def, hsub]
  exact rankWeight_add_le (c₁ - c₂) (c₂ - c₃)

end FiniteDomain

/-- Over a finite-dimensional codomain $W$, `rankWeight c ≤ Module.finrank F W`. -/
theorem rankWeight_le_finrank_right [Module.Finite F W] (c : V →ₗ[F] W) :
    rankWeight c ≤ Module.finrank F W := Submodule.finrank_le (LinearMap.range c)

end DivisionRing

/-- Scaling a linear map over a field $F$ by a nonzero scalar preserves its rank weight. -/
theorem rankWeight_smul_of_ne_zero {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {a : F} (ha : a ≠ 0) (c : V →ₗ[F] W) :
    rankWeight (a • c) = rankWeight c := by
  have hrng : LinearMap.range (a • c) = LinearMap.range c := by
    ext y; simp only [LinearMap.mem_range, LinearMap.smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨a • x, by simpa using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨a⁻¹ • x, by simp [smul_smul, mul_inv_cancel₀ ha, hx]⟩⟩
  rw [rankWeight_def, rankWeight_def, hrng]

end PaperLib.LinearMap

namespace PaperLib.RankMetric

/-- Type wrapper equipping the space of $F$-linear maps $V \to_F W$ with the rank metric. -/
@[ext] structure RankMetricHom (F V W : Type*) [DivisionRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] where
  /-- The underlying $F$-linear map of a `RankMetricHom`. -/
  toLinearMap : V →ₗ[F] W

namespace RankMetricHom
variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- Zero linear map in `RankMetricHom`. -/
instance instZero : Zero (RankMetricHom F V W) := ⟨⟨0⟩⟩

/-- Addition of linear maps in `RankMetricHom`. -/
instance instAdd : Add (RankMetricHom F V W) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap⟩⟩

/-- Negation of linear maps in `RankMetricHom`. -/
instance instNeg : Neg (RankMetricHom F V W) := ⟨fun f ↦ ⟨-f.toLinearMap⟩⟩

/-- Subtraction of linear maps in `RankMetricHom`. -/
instance instSub : Sub (RankMetricHom F V W) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap⟩⟩

@[simp, grind =] theorem toLinearMap_zero : (0 : RankMetricHom F V W).toLinearMap = 0 := rfl

@[simp, grind =] theorem toLinearMap_add (f g : RankMetricHom F V W) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_neg (f : RankMetricHom F V W) :
    (-f).toLinearMap = -f.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_sub (f g : RankMetricHom F V W) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

/-- Additive commutative group structure on `RankMetricHom F V W`. -/
instance instAddCommGroup : AddCommGroup (RankMetricHom F V W) :=
  { add_assoc := fun _ _ _ ↦ RankMetricHom.ext (add_assoc _ _ _)
    zero_add := fun _ ↦ RankMetricHom.ext (zero_add _)
    add_zero := fun _ ↦ RankMetricHom.ext (add_zero _)
    nsmul := fun n f ↦ ⟨n • f.toLinearMap⟩, nsmul_zero := fun _ ↦ RankMetricHom.ext (zero_smul ℕ _)
    nsmul_succ := fun _ _ ↦ RankMetricHom.ext (succ_nsmul _ _)
    zsmul := fun z f ↦ ⟨z • f.toLinearMap⟩, zsmul_zero' := fun _ ↦ RankMetricHom.ext (zero_smul ℤ _)
    zsmul_succ' := fun _ _ ↦ RankMetricHom.ext (SubNegMonoid.zsmul_succ' _ _)
    zsmul_neg' := fun _ _ ↦ RankMetricHom.ext (SubNegMonoid.zsmul_neg' _ _)
    neg_add_cancel := fun _ ↦ RankMetricHom.ext (neg_add_cancel _)
    sub_eq_add_neg := fun _ _ ↦ RankMetricHom.ext (sub_eq_add_neg _ _)
    add_comm := fun _ _ ↦ RankMetricHom.ext (add_comm _ _) }

/-- Canonical `MetricSpace` structure on `RankMetricHom F V W` induced by
`PaperLib.LinearMap.rankDist` when $V$ is finite-dimensional over $F$. -/
noncomputable instance instMetricSpace [Module.Finite F V] :
    MetricSpace (RankMetricHom F V W) where
  dist f g := (PaperLib.LinearMap.rankDist f.toLinearMap g.toLinearMap : ℝ)
  dist_self _ := by simp
  dist_comm _ _ := by simp [PaperLib.LinearMap.rankDist_comm]
  dist_triangle _ _ _ := by exact_mod_cast PaperLib.LinearMap.rankDist_triangle _ _ _
  eq_of_dist_eq_zero {f g} h := by
    have h0 : PaperLib.LinearMap.rankDist f.toLinearMap g.toLinearMap = 0 := by exact_mod_cast h
    exact RankMetricHom.ext (PaperLib.LinearMap.rankDist_eq_zero_iff.mp h0)

/-- The metric distance on `RankMetricHom F V W` is the real cast of
`PaperLib.LinearMap.rankDist`. -/
theorem dist_eq_rankDist [Module.Finite F V] (f g : RankMetricHom F V W) :
    dist f g = (PaperLib.LinearMap.rankDist f.toLinearMap g.toLinearMap : ℝ) := rfl

end RankMetricHom

/-! ### 2. Matrix support, coordinate matrices, vector rank support, and subspace products -/

section MatrixSupport
variable {μ ν F : Type*} [Field F] [Fintype ν]

/-- The *matrix support* (column space) $\mathrm{Supp}(M) = \mathrm{im}(M) \le F^\mu$ of a matrix
$M \in M_{\mu \times \nu}(F)$. -/
@[expose] def matrixSupport (M : Matrix μ ν F) : Submodule F (μ → F) := LinearMap.range M.mulVecLin

theorem matrixSupport_def (M : Matrix μ ν F) : matrixSupport M = LinearMap.range M.mulVecLin := rfl

/-- `PaperLib.RankMetric.matrixSupport M` equals the $F$-linear span of the columns of $M$. -/
theorem matrixSupport_eq_span_col (M : Matrix μ ν F) :
    matrixSupport M = Submodule.span F (Set.range M.col) := Matrix.range_mulVecLin M

/-- The $F$-dimension of `PaperLib.RankMetric.matrixSupport M` equals `M.rank`. -/
@[simp] theorem finrank_matrixSupport (M : Matrix μ ν F) :
    Module.finrank F (matrixSupport M) = M.rank := rfl

@[simp, grind =] theorem matrixSupport_zero : matrixSupport (0 : Matrix μ ν F) = ⊥ := by
  rw [matrixSupport_def, Matrix.mulVecLin_zero, LinearMap.range_zero]

@[simp, grind =] theorem matrixSupport_neg (M : Matrix μ ν F) :
    matrixSupport (-M) = matrixSupport M := by
  ext y
  simp only [matrixSupport_def, LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, hx]⟩,
    fun ⟨x, hx⟩ ↦ ⟨-x, by rw [Matrix.mulVec_neg, neg_neg, hx]⟩⟩

/-- Subadditivity of matrix support: $\mathrm{Supp}(M + N) \le \mathrm{Supp}(M) \sqcup
\mathrm{Supp}(N)$. -/
theorem matrixSupport_add_le (M N : Matrix μ ν F) :
    matrixSupport (M + N) ≤ matrixSupport M ⊔ matrixSupport N := by
  rw [matrixSupport_def, Matrix.mulVecLin_add]
  exact LinearMap.range_add_le M.mulVecLin N.mulVecLin

end MatrixSupport
end PaperLib.RankMetric

namespace PaperLib.Matrix

/-- The rank weight of `M.mulVecLin` coincides with `M.rank`. -/
@[simp, grind =] theorem mulVecLin_rankWeight {μ ν F : Type*} [Field F] [Fintype ν]
    (M : Matrix μ ν F) : PaperLib.LinearMap.rankWeight M.mulVecLin = M.rank := rfl

end PaperLib.Matrix

namespace PaperLib.Module.Basis

section CoordMatrix
variable {μ F K : Type*} [Semiring F] [AddCommMonoid K] [Module F K] [Finite μ]

/-- Given an $F$-basis $b$ of $K$ indexed by a finite type $\mu$, `coordMatrixEquiv b ν` is the
$F$-linear isomorphism $(\nu \to K) \simeq_F M_{\mu \times \nu}(F)$ expanding each entry $v_j$ as a
column vector in the basis $b$. -/
@[expose] noncomputable def coordMatrixEquiv (b : _root_.Module.Basis μ F K) (ν : Type*) :
    (ν → K) ≃ₗ[F] Matrix μ ν F where
  toFun v := Matrix.of fun r j ↦ b.repr (v j) r
  invFun M j := b.equivFun.symm fun r ↦ M r j
  left_inv v := funext fun j ↦ b.equivFun.symm_apply_apply (v j)
  right_inv M := Matrix.ext fun r j ↦ congr_fun (b.equivFun.apply_symm_apply fun r' ↦ M r' j) r
  map_add' _ _ := Matrix.ext fun _ _ ↦ by simp
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by simp

theorem coordMatrixEquiv_def (b : _root_.Module.Basis μ F K) (ν : Type*) (v : ν → K) :
    coordMatrixEquiv b ν v = Matrix.of fun r j ↦ b.repr (v j) r := rfl

@[simp, grind =] theorem coordMatrixEquiv_apply (b : _root_.Module.Basis μ F K) (ν : Type*)
    (v : ν → K) (r : μ) (j : ν) : coordMatrixEquiv b ν v r j = b.repr (v j) r := rfl

@[simp, grind =] theorem coordMatrixEquiv_symm_apply (b : _root_.Module.Basis μ F K) (ν : Type*)
    (M : Matrix μ ν F) (j : ν) :
    (coordMatrixEquiv b ν).symm M j = b.equivFun.symm (M.col j) := rfl

/-- Order isomorphism between $F$-linear codes in $\nu \to K$ and $F$-linear matrix codes in
$M_{\mu \times \nu}(F)$ induced by `PaperLib.Module.Basis.coordMatrixEquiv`. -/
@[expose] noncomputable def coordMatrixSubmoduleOrderIso (b : _root_.Module.Basis μ F K)
    (ν : Type*) : Submodule F (ν → K) ≃o Submodule F (Matrix μ ν F) :=
  Submodule.orderIsoMapComap (coordMatrixEquiv b ν)

@[simp, grind =] theorem coordMatrixSubmoduleOrderIso_apply (b : _root_.Module.Basis μ F K)
    (ν : Type*) (C : Submodule F (ν → K)) :
    coordMatrixSubmoduleOrderIso b ν C = C.map (coordMatrixEquiv b ν).toLinearMap := rfl

@[simp, grind =] theorem coordMatrixSubmoduleOrderIso_symm_apply (b : _root_.Module.Basis μ F K)
    (ν : Type*) (D : Submodule F (Matrix μ ν F)) :
    (coordMatrixSubmoduleOrderIso b ν).symm D = D.comap (coordMatrixEquiv b ν).toLinearMap := rfl

end CoordMatrix

/-- Explicit finite-sum formula for `(coordMatrixEquiv b ν).symm` when `[Fintype μ]`. -/
theorem coordMatrixEquiv_symm_apply_fintype {μ F K : Type*} [Semiring F] [AddCommMonoid K]
    [Module F K] [Fintype μ] (b : _root_.Module.Basis μ F K) (ν : Type*) (M : Matrix μ ν F)
    (j : ν) : (coordMatrixEquiv b ν).symm M j = ∑ r : μ, M r j • b r :=
  b.equivFun_symm_apply (M.col j)

end PaperLib.Module.Basis

namespace PaperLib.Submodule

section VecRankSupport
variable (F : Type*) {K ν : Type*} [Semiring F] [AddCommMonoid K] [Module F K]

/-- The *rank support* $\mathrm{Supp}_F(v) = \mathrm{span}_F \{v_j \mid j \in \nu\} \le K$ of a
vector $v : \nu \to K$ over $F$. -/
@[expose] def vecRankSupport (v : ν → K) : Submodule F K := Submodule.span F (Set.range v)

theorem vecRankSupport_def (v : ν → K) : vecRankSupport F v = Submodule.span F (Set.range v) := rfl

variable {F} in
/-- Every element in `Set.range v` belongs to `PaperLib.Submodule.vecRankSupport F v`. -/
theorem mem_vecRankSupport_of_mem_range {v : ν → K} {x : K} (hx : x ∈ Set.range v) :
    x ∈ vecRankSupport F v := Submodule.subset_span hx

/-- Every coordinate `v j` belongs to `PaperLib.Submodule.vecRankSupport F v`. -/
theorem apply_mem_vecRankSupport (v : ν → K) (j : ν) : v j ∈ vecRankSupport F v :=
  Submodule.subset_span ⟨j, rfl⟩

@[simp, grind =] theorem vecRankSupport_zero : vecRankSupport F (0 : ν → K) = ⊥ := by
  rcases isEmpty_or_nonempty ν with hν | hν
  · rw [vecRankSupport_def, Set.range_eq_empty, Submodule.span_empty]
  · rw [vecRankSupport_def, Set.range_zero, Submodule.span_zero_singleton]

variable {F} in
@[simp, grind =] theorem vecRankSupport_eq_bot_iff {v : ν → K} :
    vecRankSupport F v = ⊥ ↔ v = 0 := by
  rw [vecRankSupport_def, Submodule.span_eq_bot]
  exact ⟨fun h ↦ funext fun j ↦ h (v j) ⟨j, rfl⟩, by rintro rfl _ ⟨j, rfl⟩; rfl⟩

/-- Subadditivity of `PaperLib.Submodule.vecRankSupport`. -/
theorem vecRankSupport_add_le (u v : ν → K) :
    vecRankSupport F (u + v) ≤ vecRankSupport F u ⊔ vecRankSupport F v := by
  rw [vecRankSupport_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  exact Submodule.add_mem_sup (apply_mem_vecRankSupport F u j) (apply_mem_vecRankSupport F v j)

/-- Scaling a vector over $F$ shrinks or preserves its $F$-rank support. -/
theorem vecRankSupport_smul_le (a : F) (v : ν → K) :
    vecRankSupport F (a • v) ≤ vecRankSupport F v := by
  rw [vecRankSupport_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  exact Submodule.smul_mem _ a (apply_mem_vecRankSupport F v j)

end VecRankSupport

@[simp, grind =] theorem vecRankSupport_neg (F : Type*) {K ν : Type*} [Ring F] [AddCommGroup K]
    [Module F K] (v : ν → K) : vecRankSupport F (-v) = vecRankSupport F v := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; simpa using neg_mem (apply_mem_vecRankSupport F v j)
  · rintro _ ⟨j, rfl⟩; simpa using neg_mem (apply_mem_vecRankSupport F (-v) j)

/-- Scaling a vector by a nonzero scalar in a division ring $F$ preserves its $F$-rank support. -/
theorem vecRankSupport_smul_of_ne_zero {F K ν : Type*} [DivisionRing F] [AddCommGroup K]
    [Module F K] {a : F} (ha : a ≠ 0) (v : ν → K) :
    vecRankSupport F (a • v) = vecRankSupport F v :=
  le_antisymm (vecRankSupport_smul_le F a v) <| by
    simpa [smul_smul, inv_mul_cancel₀ ha] using vecRankSupport_smul_le F a⁻¹ (a • v)

section VecRankWeight
variable (F : Type*) {K ν : Type*} [DivisionRing F] [AddCommGroup K] [Module F K]

/-- The *vector rank weight* $w_{\mathrm{R}}(v) = \dim_F \mathrm{Supp}_F(v)$ of $v : \nu \to K$. -/
@[expose] noncomputable def vecRankWeight (v : ν → K) : ℕ := Module.finrank F (vecRankSupport F v)

theorem vecRankWeight_def (v : ν → K) :
    vecRankWeight F v = Module.finrank F (vecRankSupport F v) := rfl

/-- The *vector rank distance* $d_{\mathrm{R}}(v, w) = w_{\mathrm{R}}(v - w)$ over $F$. -/
@[expose] noncomputable def vecRankDist (v w : ν → K) : ℕ := vecRankWeight F (v - w)

theorem vecRankDist_def (v w : ν → K) : vecRankDist F v w = vecRankWeight F (v - w) := rfl

@[simp, grind =] theorem vecRankWeight_zero : vecRankWeight F (0 : ν → K) = 0 := by
  rw [vecRankWeight_def, vecRankSupport_zero, finrank_bot]

@[simp, grind =] theorem vecRankWeight_neg (v : ν → K) :
    vecRankWeight F (-v) = vecRankWeight F v := by
  rw [vecRankWeight_def, vecRankSupport_neg, ← vecRankWeight_def]

variable {F} in
/-- Scaling by a nonzero scalar in $F$ preserves `PaperLib.Submodule.vecRankWeight`. -/
theorem vecRankWeight_smul_of_ne_zero {a : F} (ha : a ≠ 0) (v : ν → K) :
    vecRankWeight F (a • v) = vecRankWeight F v := by
  rw [vecRankWeight_def, vecRankSupport_smul_of_ne_zero ha, ← vecRankWeight_def]

@[simp, grind =] theorem vecRankDist_self (v : ν → K) : vecRankDist F v v = 0 := by
  rw [vecRankDist_def, sub_self, vecRankWeight_zero]

/-- Symmetry of `PaperLib.Submodule.vecRankDist`. -/
theorem vecRankDist_comm (v w : ν → K) : vecRankDist F v w = vecRankDist F w v := by
  rw [vecRankDist_def, vecRankDist_def, ← neg_sub, vecRankWeight_neg]

@[simp, grind =] theorem linearCombination_rankWeight [Fintype ν] (v : ν → K) :
    PaperLib.LinearMap.rankWeight (Fintype.linearCombination F v) = vecRankWeight F v := by
  rw [PaperLib.LinearMap.rankWeight_def, Fintype.range_linearCombination, vecRankWeight_def,
    vecRankSupport_def]

/-- The $F$-rank weight of $v : \nu \to K$ is at most $|\nu|$. -/
theorem vecRankWeight_le_card [Fintype ν] (v : ν → K) : vecRankWeight F v ≤ Fintype.card ν := by
  rw [← linearCombination_rankWeight]
  exact (PaperLib.LinearMap.rankWeight_le_finrank_left _).trans_eq
    (Module.finrank_fintype_fun_eq_card F)

/-- When $K$ is finite-dimensional over $F$, `vecRankWeight F v ≤ Module.finrank F K`. -/
theorem vecRankWeight_le_finrank [Module.Finite F K] (v : ν → K) :
    vecRankWeight F v ≤ Module.finrank F K := Submodule.finrank_le (vecRankSupport F v)

variable {F} in
/-- For a finite index set $\nu$, `vecRankWeight F v = 0` holds if and only if `v = 0`. -/
theorem vecRankWeight_eq_zero_iff [Finite ν] {v : ν → K} : vecRankWeight F v = 0 ↔ v = 0 := by
  have : Module.Finite F (vecRankSupport F v) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  rw [vecRankWeight_def, Submodule.finrank_eq_zero, vecRankSupport_eq_bot_iff]

variable {F} in
/-- When `[Module.Finite F K]`, `vecRankWeight F v = 0` holds iff `v = 0` (for arbitrary $\nu$). -/
theorem vecRankWeight_eq_zero_iff_of_moduleFinite [Module.Finite F K] {v : ν → K} :
    vecRankWeight F v = 0 ↔ v = 0 := by
  rw [vecRankWeight_def, Submodule.finrank_eq_zero, vecRankSupport_eq_bot_iff]

/-- Subadditivity of `PaperLib.Submodule.vecRankWeight` over a finite coordinate index type $\nu$.
-/
theorem vecRankWeight_add_le [Finite ν] (u v : ν → K) :
    vecRankWeight F (u + v) ≤ vecRankWeight F u + vecRankWeight F v := by
  let _ := Fintype.ofFinite ν
  have hcomb : Fintype.linearCombination F (u + v) =
      Fintype.linearCombination F u + Fintype.linearCombination F v := by
    ext c; simp [Fintype.linearCombination, Finset.sum_add_distrib, smul_add]
  rw [← linearCombination_rankWeight, ← linearCombination_rankWeight F u,
    ← linearCombination_rankWeight F v, hcomb]
  exact PaperLib.LinearMap.rankWeight_add_le _ _

/-- Subadditivity of `PaperLib.Submodule.vecRankWeight` when `[Module.Finite F K]` (for arbitrary
$\nu$). -/
theorem vecRankWeight_add_le_of_moduleFinite [Module.Finite F K] (u v : ν → K) :
    vecRankWeight F (u + v) ≤ vecRankWeight F u + vecRankWeight F v := by
  have hle := Submodule.finrank_mono (vecRankSupport_add_le F u v)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (vecRankSupport F u) (vecRankSupport F v)
  rw [vecRankWeight_def, vecRankWeight_def, vecRankWeight_def]; omega

variable {F} in
/-- Identity of indiscernibles for `PaperLib.Submodule.vecRankDist` over a finite coordinate index
type. -/
theorem vecRankDist_eq_zero_iff [Finite ν] {u v : ν → K} : vecRankDist F u v = 0 ↔ u = v := by
  rw [vecRankDist_def, vecRankWeight_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `PaperLib.Submodule.vecRankDist` over a finite coordinate index type
$\nu$. -/
theorem vecRankDist_triangle [Finite ν] (u v w : ν → K) :
    vecRankDist F u w ≤ vecRankDist F u v + vecRankDist F v w := by
  have hsub : u - w = (u - v) + (v - w) := by abel
  rw [vecRankDist_def, vecRankDist_def, vecRankDist_def, hsub]
  exact vecRankWeight_add_le F (u - v) (v - w)

/-- Triangle inequality for `PaperLib.Submodule.vecRankDist` when `[Module.Finite F K]`. -/
theorem vecRankDist_triangle_of_moduleFinite [Module.Finite F K] (u v w : ν → K) :
    vecRankDist F u w ≤ vecRankDist F u v + vecRankDist F v w := by
  have hsub : u - w = (u - v) + (v - w) := by abel
  rw [vecRankDist_def, vecRankDist_def, vecRankDist_def, hsub]
  exact vecRankWeight_add_le_of_moduleFinite F (u - v) (v - w)

end VecRankWeight
end PaperLib.Submodule

namespace PaperLib.RankMetric

/-- Under an $F$-basis $b$ of $K$, the matrix support of
`PaperLib.Module.Basis.coordMatrixEquiv b ν v` is the image of
`PaperLib.Submodule.vecRankSupport F v` under `b.equivFun`. -/
theorem matrixSupport_coordMatrixEquiv {μ ν F K : Type*} [Field F] [AddCommGroup K] [Module F K]
    [Finite μ] [Fintype ν] (b : _root_.Module.Basis μ F K) (v : ν → K) :
    matrixSupport (PaperLib.Module.Basis.coordMatrixEquiv b ν v) =
      (PaperLib.Submodule.vecRankSupport F v).map b.equivFun.toLinearMap := by
  rw [matrixSupport_eq_span_col, PaperLib.Submodule.vecRankSupport_def, LinearMap.map_span]
  congr 1; ext y; simp only [Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨v j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩

end PaperLib.RankMetric

namespace PaperLib.Module.Basis

/-- **Basis-independence of coordinate-matrix rank**: for any $F$-basis $b$ of $K$ indexed by a
finite type $\mu$, `(coordMatrixEquiv b ν v).rank = PaperLib.Submodule.vecRankWeight F v`. -/
@[simp, grind =] theorem rank_coordMatrixEquiv {μ ν F K : Type*} [Field F] [AddCommGroup K]
    [Module F K] [Finite μ] [Fintype ν] (b : _root_.Module.Basis μ F K) (v : ν → K) :
    (coordMatrixEquiv b ν v).rank = PaperLib.Submodule.vecRankWeight F v := by
  rw [← PaperLib.RankMetric.finrank_matrixSupport,
    PaperLib.RankMetric.matrixSupport_coordMatrixEquiv,
    LinearEquiv.finrank_map_eq, PaperLib.Submodule.vecRankWeight_def]

end PaperLib.Module.Basis

namespace PaperLib.Submodule

section SubspaceProduct

/-- If $1 \in A$, then $B \le A * B$ for $F$-submodules $A, B$ of an $F$-algebra $K$. -/
theorem le_mul_of_one_mem_left {F K : Type*} [CommSemiring F] [Semiring K] [Algebra F K]
    {A B : Submodule F K} (h1 : (1 : K) ∈ A) : B ≤ A * B := fun _ hb ↦ by
  simpa using Submodule.mul_mem_mul h1 hb

/-- If $1 \in B$, then $A \le A * B$ for $F$-submodules $A, B$ of an $F$-algebra $K$. -/
theorem le_mul_of_one_mem_right {F K : Type*} [CommSemiring F] [Semiring K] [Algebra F K]
    {A B : Submodule F K} (h1 : (1 : K) ∈ B) : A ≤ A * B := fun _ ha ↦ by
  simpa using Submodule.mul_mem_mul ha h1

private lemma span_range_coe_eq_map {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {U : Submodule R M} (f : ι → U) :
    Submodule.span R (Set.range fun i : ι ↦ (f i : M)) =
      (Submodule.span R (Set.range f)).map U.subtype := by
  rw [LinearMap.map_span]; congr 1; ext; simp

/-- If $b_A$ is an $F$-basis of $A \le K$ and $b_B$ is an $F$-basis of $B \le K$, then the pairwise
products $(b_A i) (b_B j)$ span the submodule product $A * B$. -/
theorem span_range_basis_mul_eq {F K ιA ιB : Type*} [CommSemiring F] [Semiring K] [Algebra F K]
    {A B : Submodule F K} (bA : _root_.Module.Basis ιA F A) (bB : _root_.Module.Basis ιB F B) :
    Submodule.span F (Set.range fun p : ιA × ιB ↦ (bA p.1 : K) * (bB p.2 : K)) = A * B := by
  have hspanA : Submodule.span F (Set.range fun i : ιA ↦ (bA i : K)) = A := by
    rw [span_range_coe_eq_map, bA.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspanB : Submodule.span F (Set.range fun j : ιB ↦ (bB j : K)) = B := by
    rw [span_range_coe_eq_map, bB.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hset : (Set.range fun p : ιA × ιB ↦ (bA p.1 : K) * (bB p.2 : K)) =
      (Set.range fun i : ιA ↦ (bA i : K)) * (Set.range fun j : ιB ↦ (bB j : K)) := by
    ext x; simp only [Set.mem_range, Set.mem_mul, Prod.exists]
    exact ⟨fun ⟨i, j, h⟩ ↦ ⟨bA i, ⟨i, rfl⟩, bB j, ⟨j, rfl⟩, h⟩,
      fun ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ ↦ ⟨i, j, h⟩⟩
  rw [hset, ← Submodule.span_mul_span, hspanA, hspanB]

/-- **Submultiplicativity of subspace dimension**: for finite-dimensional $F$-subspaces $A, B$ of
an $F$-algebra $K$, $\dim_F(A * B) \le \dim_F A \cdot \dim_F B$. -/
theorem finrank_mul_le_mul {F K : Type*} [Field F] [Ring K] [Algebra F K]
    (A B : Submodule F K) [Module.Finite F A] [Module.Finite F B] :
    Module.finrank F ↥(A * B) ≤ Module.finrank F A * Module.finrank F B := by
  let bA := Module.finBasis F A
  let bB := Module.finBasis F B
  let f : Fin (Module.finrank F A) × Fin (Module.finrank F B) → K :=
    fun p ↦ (bA p.1 : K) * (bB p.2 : K)
  have hspan : A * B = LinearMap.range (Fintype.linearCombination F f) := by
    rw [Fintype.range_linearCombination, span_range_basis_mul_eq bA bB]
  rw [hspan]
  calc
    Module.finrank F (LinearMap.range (Fintype.linearCombination F f))
      ≤ Module.finrank F (Fin (Module.finrank F A) × Fin (Module.finrank F B) → F) :=
        (Fintype.linearCombination F f).finrank_range_le
    _ = Module.finrank F A * Module.finrank F B := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]

end SubspaceProduct
end PaperLib.Submodule

/-! ### 3. Sum-rank weight, sum-rank distance, and metric specializations -/

namespace PaperLib.LinearMap

section SumRank
variable {F α V : Type*} {W : α → Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

section Fintype
variable [Fintype α]

/-- The *sum-rank weight* $w_{\mathrm{SR}}(c) = \sum_{i \in \alpha} w_{\mathrm{R}}(c_i)$ of a
block family of $F$-linear maps $c : \prod_{i \in \alpha} (V \to_F W_i)$. -/
@[expose] noncomputable def sumRankWeight (c : ∀ i : α, V →ₗ[F] W i) : ℕ :=
  ∑ i : α, rankWeight (c i)

theorem sumRankWeight_def (c : ∀ i : α, V →ₗ[F] W i) :
    sumRankWeight c = ∑ i : α, rankWeight (c i) := rfl

/-- The *sum-rank distance* $d_{\mathrm{SR}}(c, c') = w_{\mathrm{SR}}(c - c')$ between block
families of $F$-linear maps. -/
@[expose] noncomputable def sumRankDist (c c' : ∀ i : α, V →ₗ[F] W i) : ℕ := sumRankWeight (c - c')

theorem sumRankDist_def (c c' : ∀ i : α, V →ₗ[F] W i) :
    sumRankDist c c' = sumRankWeight (c - c') := rfl

@[simp, grind =] theorem sumRankWeight_zero : sumRankWeight (0 : ∀ i : α, V →ₗ[F] W i) = 0 := by
  simp [sumRankWeight_def]

@[simp, grind =] theorem sumRankWeight_neg (c : ∀ i : α, V →ₗ[F] W i) :
    sumRankWeight (-c) = sumRankWeight c := by simp [sumRankWeight_def]

@[simp, grind =] theorem sumRankDist_self (c : ∀ i : α, V →ₗ[F] W i) : sumRankDist c c = 0 := by
  rw [sumRankDist_def, sub_self, sumRankWeight_zero]

/-- Symmetry of `PaperLib.LinearMap.sumRankDist`. -/
theorem sumRankDist_comm (c c' : ∀ i : α, V →ₗ[F] W i) :
    sumRankDist c c' = sumRankDist c' c := by
  rw [sumRankDist_def, sumRankDist_def, ← neg_sub, sumRankWeight_neg]

section FiniteDomain
variable [Module.Finite F V]

/-- Over a finite-dimensional domain $V$, `sumRankWeight c = 0` holds iff `c = 0`. -/
theorem sumRankWeight_eq_zero_iff {c : ∀ i : α, V →ₗ[F] W i} :
    sumRankWeight c = 0 ↔ c = 0 := by
  rw [sumRankWeight_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, rankWeight_eq_zero_iff, funext_iff, Pi.zero_apply]

/-- Subadditivity of `PaperLib.LinearMap.sumRankWeight` over a finite-dimensional domain $V$. -/
theorem sumRankWeight_add_le (c c' : ∀ i : α, V →ₗ[F] W i) :
    sumRankWeight (c + c') ≤ sumRankWeight c + sumRankWeight c' := by
  rw [sumRankWeight_def, sumRankWeight_def, sumRankWeight_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ rankWeight_add_le (c i) (c' i)

/-- Over a finite-dimensional domain $V$, `sumRankWeight c ≤ Fintype.card α * Module.finrank F V`.
-/
theorem sumRankWeight_le_card_mul_finrank (c : ∀ i : α, V →ₗ[F] W i) :
    sumRankWeight c ≤ Fintype.card α * Module.finrank F V := by
  calc
    sumRankWeight c ≤ ∑ _i : α, Module.finrank F V :=
      Finset.sum_le_sum fun i _ ↦ rankWeight_le_finrank_left (c i)
    _ = Fintype.card α * Module.finrank F V := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Identity of indiscernibles for `PaperLib.LinearMap.sumRankDist` over a finite-dimensional
domain $V$. -/
theorem sumRankDist_eq_zero_iff {c c' : ∀ i : α, V →ₗ[F] W i} :
    sumRankDist c c' = 0 ↔ c = c' := by
  rw [sumRankDist_def, sumRankWeight_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `PaperLib.LinearMap.sumRankDist` over a finite-dimensional domain $V$.
-/
theorem sumRankDist_triangle (c₁ c₂ c₃ : ∀ i : α, V →ₗ[F] W i) :
    sumRankDist c₁ c₃ ≤ sumRankDist c₁ c₂ + sumRankDist c₂ c₃ := by
  have hsub : c₁ - c₃ = (c₁ - c₂) + (c₂ - c₃) := by abel
  rw [sumRankDist_def, sumRankDist_def, sumRankDist_def, hsub]
  exact sumRankWeight_add_le (c₁ - c₂) (c₂ - c₃)

end FiniteDomain
end Fintype

/-- On a single block (`[Unique α]`), `PaperLib.LinearMap.sumRankWeight` reduces to
`PaperLib.LinearMap.rankWeight`. -/
@[simp, grind =] theorem sumRankWeight_unique [Unique α] (c : ∀ i : α, V →ₗ[F] W i) :
    sumRankWeight c = rankWeight (c default) := Fintype.sum_unique fun i ↦ rankWeight (c i)

/-- On a single block (`[Unique α]`), `PaperLib.LinearMap.sumRankDist` reduces to
`PaperLib.LinearMap.rankDist`. -/
@[simp, grind =] theorem sumRankDist_unique [Unique α] (c c' : ∀ i : α, V →ₗ[F] W i) :
    sumRankDist c c' = rankDist (c default) (c' default) := sumRankWeight_unique (c - c')

end SumRank

/-- Scaling a block family of linear maps over a field $F$ by a nonzero scalar preserves its
sum-rank weight. -/
theorem sumRankWeight_smul_of_ne_zero {F α V : Type*} {W : α → Type*} [Field F] [Fintype α]
    [AddCommGroup V] [Module F V] [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] {a : F}
    (ha : a ≠ 0) (c : ∀ i : α, V →ₗ[F] W i) :
    sumRankWeight (a • c) = sumRankWeight c := by
  simp only [sumRankWeight_def, Pi.smul_apply, rankWeight_smul_of_ne_zero ha]

end PaperLib.LinearMap

namespace PaperLib.RankMetric

/-- Type wrapper equipping block linear-map families $\prod_{i \in \alpha} (V \to_F W_i)$ with the
sum-rank metric. -/
@[ext] structure SumRankHom (F α V : Type*) (W : α → Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)] where
  /-- The underlying block family of $F$-linear maps. -/
  toBlock : ∀ i : α, V →ₗ[F] W i

namespace SumRankHom
variable {F α V : Type*} {W : α → Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- Zero block linear-map family in `SumRankHom`. -/
instance instZero : Zero (SumRankHom F α V W) := ⟨⟨0⟩⟩

/-- Addition in `SumRankHom`. -/
instance instAdd : Add (SumRankHom F α V W) := ⟨fun f g ↦ ⟨f.toBlock + g.toBlock⟩⟩

/-- Negation in `SumRankHom`. -/
instance instNeg : Neg (SumRankHom F α V W) := ⟨fun f ↦ ⟨-f.toBlock⟩⟩

/-- Subtraction in `SumRankHom`. -/
instance instSub : Sub (SumRankHom F α V W) := ⟨fun f g ↦ ⟨f.toBlock - g.toBlock⟩⟩

@[simp, grind =] theorem toBlock_zero : (0 : SumRankHom F α V W).toBlock = 0 := rfl

@[simp, grind =] theorem toBlock_add (f g : SumRankHom F α V W) :
    (f + g).toBlock = f.toBlock + g.toBlock := rfl

@[simp, grind =] theorem toBlock_neg (f : SumRankHom F α V W) : (-f).toBlock = -f.toBlock := rfl

@[simp, grind =] theorem toBlock_sub (f g : SumRankHom F α V W) :
    (f - g).toBlock = f.toBlock - g.toBlock := rfl

/-- Additive commutative group structure on `SumRankHom F α V W`. -/
instance instAddCommGroup : AddCommGroup (SumRankHom F α V W) :=
  { add_assoc := fun _ _ _ ↦ SumRankHom.ext (add_assoc _ _ _)
    zero_add := fun _ ↦ SumRankHom.ext (zero_add _)
    add_zero := fun _ ↦ SumRankHom.ext (add_zero _)
    nsmul := fun n f ↦ ⟨n • f.toBlock⟩, nsmul_zero := fun _ ↦ SumRankHom.ext (zero_smul ℕ _)
    nsmul_succ := fun _ _ ↦ SumRankHom.ext (succ_nsmul _ _)
    zsmul := fun z f ↦ ⟨z • f.toBlock⟩, zsmul_zero' := fun _ ↦ SumRankHom.ext (zero_smul ℤ _)
    zsmul_succ' := fun _ _ ↦ SumRankHom.ext (SubNegMonoid.zsmul_succ' _ _)
    zsmul_neg' := fun _ _ ↦ SumRankHom.ext (SubNegMonoid.zsmul_neg' _ _)
    neg_add_cancel := fun _ ↦ SumRankHom.ext (neg_add_cancel _)
    sub_eq_add_neg := fun _ _ ↦ SumRankHom.ext (sub_eq_add_neg _ _)
    add_comm := fun _ _ ↦ SumRankHom.ext (add_comm _ _) }

/-- Canonical `MetricSpace` structure on `SumRankHom F α V W` induced by
`PaperLib.LinearMap.sumRankDist` when $\alpha$ is finite and $V$ is finite-dimensional over $F$. -/
noncomputable instance instMetricSpace [Fintype α] [Module.Finite F V] :
    MetricSpace (SumRankHom F α V W) where
  dist f g := (PaperLib.LinearMap.sumRankDist f.toBlock g.toBlock : ℝ)
  dist_self _ := by simp
  dist_comm _ _ := by simp [PaperLib.LinearMap.sumRankDist_comm]
  dist_triangle _ _ _ := by exact_mod_cast PaperLib.LinearMap.sumRankDist_triangle _ _ _
  eq_of_dist_eq_zero {f g} h := by
    have h0 : PaperLib.LinearMap.sumRankDist f.toBlock g.toBlock = 0 := by exact_mod_cast h
    exact SumRankHom.ext (PaperLib.LinearMap.sumRankDist_eq_zero_iff.mp h0)

/-- The metric distance on `SumRankHom F α V W` is the real cast of
`PaperLib.LinearMap.sumRankDist`. -/
theorem dist_eq_sumRankDist [Fintype α] [Module.Finite F V] (f g : SumRankHom F α V W) :
    dist f g = (PaperLib.LinearMap.sumRankDist f.toBlock g.toBlock : ℝ) := rfl

end SumRankHom
end PaperLib.RankMetric

namespace PaperLib.Submodule

section SumRankVec
variable (F : Type*) {K α : Type*} {ν : α → Type*} [DivisionRing F] [AddCommGroup K] [Module F K]

section Fintype
variable [Fintype α]

/-- The *vectorial sum-rank weight* $w_{\mathrm{SR}}(c) = \sum_{i \in \alpha} w_{\mathrm{R}}(c_i)$
of a block vector $c : \prod_{i \in \alpha} (\nu_i \to K)$ over $F$. -/
@[expose] noncomputable def sumRankVecWeight (c : ∀ i : α, ν i → K) : ℕ :=
  ∑ i : α, vecRankWeight F (c i)

theorem sumRankVecWeight_def (c : ∀ i : α, ν i → K) :
    sumRankVecWeight F c = ∑ i : α, vecRankWeight F (c i) := rfl

/-- The *vectorial sum-rank distance* $d_{\mathrm{SR}}(c, c') = w_{\mathrm{SR}}(c - c')$ between
block vectors over $F$. -/
@[expose] noncomputable def sumRankVecDist (c c' : ∀ i : α, ν i → K) : ℕ :=
  sumRankVecWeight F (c - c')

theorem sumRankVecDist_def (c c' : ∀ i : α, ν i → K) :
    sumRankVecDist F c c' = sumRankVecWeight F (c - c') := rfl

@[simp, grind =] theorem sumRankVecWeight_zero :
    sumRankVecWeight F (0 : ∀ i : α, ν i → K) = 0 := by simp [sumRankVecWeight_def]

@[simp, grind =] theorem sumRankVecWeight_neg (c : ∀ i : α, ν i → K) :
    sumRankVecWeight F (-c) = sumRankVecWeight F c := by simp [sumRankVecWeight_def]

@[simp, grind =] theorem sumRankVecDist_self (c : ∀ i : α, ν i → K) : sumRankVecDist F c c = 0 := by
  rw [sumRankVecDist_def, sub_self, sumRankVecWeight_zero]

/-- Symmetry of `PaperLib.Submodule.sumRankVecDist`. -/
theorem sumRankVecDist_comm (c c' : ∀ i : α, ν i → K) :
    sumRankVecDist F c c' = sumRankVecDist F c' c := by
  rw [sumRankVecDist_def, sumRankVecDist_def, ← neg_sub, sumRankVecWeight_neg]

variable {F} in
/-- When every block index type $\nu_i$ is finite, `sumRankVecWeight F c = 0` holds iff `c = 0`. -/
theorem sumRankVecWeight_eq_zero_iff [∀ i, Finite (ν i)] {c : ∀ i : α, ν i → K} :
    sumRankVecWeight F c = 0 ↔ c = 0 := by
  rw [sumRankVecWeight_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, vecRankWeight_eq_zero_iff, funext_iff,
    Pi.zero_apply]

/-- Subadditivity of `PaperLib.Submodule.sumRankVecWeight` when every block index type $\nu_i$ is
finite. -/
theorem sumRankVecWeight_add_le [∀ i, Finite (ν i)] (c c' : ∀ i : α, ν i → K) :
    sumRankVecWeight F (c + c') ≤ sumRankVecWeight F c + sumRankVecWeight F c' := by
  rw [sumRankVecWeight_def, sumRankVecWeight_def, sumRankVecWeight_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ vecRankWeight_add_le F (c i) (c' i)

variable {F} in
/-- Identity of indiscernibles for `PaperLib.Submodule.sumRankVecDist` when every $\nu_i$ is
finite. -/
theorem sumRankVecDist_eq_zero_iff [∀ i, Finite (ν i)] {c c' : ∀ i : α, ν i → K} :
    sumRankVecDist F c c' = 0 ↔ c = c' := by
  rw [sumRankVecDist_def, sumRankVecWeight_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `PaperLib.Submodule.sumRankVecDist` when every $\nu_i$ is finite. -/
theorem sumRankVecDist_triangle [∀ i, Finite (ν i)] (c₁ c₂ c₃ : ∀ i : α, ν i → K) :
    sumRankVecDist F c₁ c₃ ≤ sumRankVecDist F c₁ c₂ + sumRankVecDist F c₂ c₃ := by
  have hsub : c₁ - c₃ = (c₁ - c₂) + (c₂ - c₃) := by abel
  rw [sumRankVecDist_def, sumRankVecDist_def, sumRankVecDist_def, hsub]
  exact sumRankVecWeight_add_le F (c₁ - c₂) (c₂ - c₃)

/-- Upper bound `sumRankVecWeight F c ≤ ∑ i, Fintype.card (ν i)` by total block length. -/
theorem sumRankVecWeight_le_sum_card [∀ i, Fintype (ν i)] (c : ∀ i : α, ν i → K) :
    sumRankVecWeight F c ≤ ∑ i : α, Fintype.card (ν i) :=
  Finset.sum_le_sum fun i _ ↦ vecRankWeight_le_card F (c i)

end Fintype

/-- On a single block (`[Unique α]`), `PaperLib.Submodule.sumRankVecWeight` reduces to
`vecRankWeight`. -/
@[simp, grind =] theorem sumRankVecWeight_unique [Unique α] (c : ∀ i : α, ν i → K) :
    sumRankVecWeight F c = vecRankWeight F (c default) :=
  Fintype.sum_unique fun i ↦ vecRankWeight F (c i)

/-- On a single block (`[Unique α]`), `PaperLib.Submodule.sumRankVecDist` reduces to
`vecRankDist`. -/
@[simp, grind =] theorem sumRankVecDist_unique [Unique α] (c c' : ∀ i : α, ν i → K) :
    sumRankVecDist F c c' = vecRankDist F (c default) (c' default) :=
  sumRankVecWeight_unique F (c - c')

private lemma vecRankWeight_const_unit_of_ne_zero {x : F} (hx : x ≠ 0) :
    vecRankWeight F (fun _ : Unit ↦ x) = 1 := by
  have htop : vecRankSupport F (fun _ : Unit ↦ x) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hxmem := apply_mem_vecRankSupport F (fun _ : Unit ↦ x) ()
    rw [← mul_one y, ← inv_mul_cancel₀ hx, ← mul_assoc, ← smul_eq_mul]
    exact Submodule.smul_mem _ (y * x⁻¹) hxmem
  rw [vecRankWeight_def, htop, finrank_top, Module.finrank_self]

/-- **Hamming-weight specialization**: when all blocks have length $1$ over $F$ itself,
`PaperLib.Submodule.sumRankVecWeight` coincides with `hammingNorm`. -/
theorem sumRankVecWeight_unit_eq_hammingNorm [Fintype α] [DecidableEq F] (w : α → F) :
    sumRankVecWeight F (fun i (_ : Unit) ↦ w i) = hammingNorm w := by
  rw [sumRankVecWeight_def, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : w i = 0
  · have hzero : (fun _ : Unit ↦ w i) = (0 : Unit → F) := funext fun _ ↦ hi
    rw [hzero, vecRankWeight_zero]; simp [hi]
  · rw [vecRankWeight_const_unit_of_ne_zero F hi]; simp [hi]

/-- **Hamming-distance specialization**: when all blocks have length $1$ over $F$ itself,
`PaperLib.Submodule.sumRankVecDist` coincides with `hammingDist`. -/
theorem sumRankVecDist_unit_eq_hammingDist [Fintype α] [DecidableEq F] (w w' : α → F) :
    sumRankVecDist F (fun i (_ : Unit) ↦ w i) (fun i (_ : Unit) ↦ w' i) = hammingDist w w' := by
  have hsub : (fun i (_ : Unit) ↦ w i) - (fun i (_ : Unit) ↦ w' i) =
      fun i (_ : Unit) ↦ (w - w') i := rfl
  rw [sumRankVecDist_def, hsub, sumRankVecWeight_unit_eq_hammingNorm]
  simp_rw [hammingNorm, hammingDist, Pi.sub_apply, ne_eq, sub_eq_zero]

end SumRankVec
end PaperLib.Submodule

/-! ### 4. Finite-field rank-weight sphere enumeration and concrete witnesses -/

section SphereEnumeration

namespace PaperLib.Submodule

/-- Over a finite field $F$ and a finite-dimensional $F$-vector space $V$, the exact number of
linearly independent $r$-tuples in $V$ is $\prod_{i = 0}^{r - 1} (|F|^{\dim_F V} - |F|^i)$ for
every $r \in \mathbb{N}$ (vanishing automatically when $r > \dim_F V$). -/
theorem natCard_linearIndependent_fin {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (r : ℕ) :
    Nat.card {b : Fin r → V // LinearIndependent F b} =
      ∏ i ∈ Finset.range r, (Nat.card F ^ Module.finrank F V - Nat.card F ^ i) := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  induction r with
  | zero =>
    have huniq : Unique {b : Fin 0 → V // LinearIndependent F b} :=
      ⟨⟨0, linearIndependent_empty_type⟩, fun ⟨b, _⟩ ↦ Subtype.ext (Subsingleton.elim b 0)⟩
    simp [Fintype.card_unique]
  | succ r ih =>
    have hfiber : ∀ s : {s : Fin r → V // LinearIndependent F s},
        Fintype.card (((Submodule.span F (Set.range (s : Fin r → V)))ᶜ : Set V)) =
          Fintype.card F ^ Module.finrank F V - Fintype.card F ^ r := fun s ↦ by
      rw [Fintype.card_compl_set]; simp only [SetLike.coe_sort_coe]
      rw [Module.card_eq_pow_finrank (K := F) (V := V),
        Module.card_eq_pow_finrank (K := F) (V := Submodule.span F (Set.range (s : Fin r → V))),
        finrank_span_eq_card s.2, Fintype.card_fin]
    rw [Fintype.card_congr (equiv_linearIndependent r), Fintype.card_sigma,
      Finset.sum_congr rfl (fun s _ ↦ hfiber s), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ih, Finset.prod_range_succ]

section RankSphere
variable {F K : Type*} [Field F] [Finite F] [AddCommGroup K] [Module F K] [Module.Finite F K]

private def framedRankSupportEquivByVec (n r : ℕ) :
    {p : (Fin r → K) × (Fin n → K) //
        LinearIndependent F p.1 ∧ vecRankSupport F p.2 = Submodule.span F (Set.range p.1)} ≃
      Σ v : {v : Fin n → K // vecRankWeight F v = r},
        {b' : Fin r → vecRankSupport F v.1 // LinearIndependent F b'} where
  toFun p :=
    ⟨⟨p.1.2, by rw [vecRankWeight_def, p.2.2, finrank_span_eq_card p.2.1, Fintype.card_fin]⟩,
      ⟨fun i ↦ ⟨p.1.1 i, p.2.2.ge (Submodule.subset_span ⟨i, rfl⟩)⟩,
        LinearIndependent.of_comp (vecRankSupport F p.1.2).subtype p.2.1⟩⟩
  invFun q :=
    ⟨((fun i ↦ (q.2.1 i : K)), q.1.1),
      q.2.2.map' (vecRankSupport F q.1.1).subtype (vecRankSupport F q.1.1).ker_subtype, by
        let U := vecRankSupport F q.1.1
        have htop : Submodule.span F (Set.range q.2.1) = (⊤ : Submodule F U) := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card q.2.2, Fintype.card_fin]; exact q.1.2.symm
        rw [span_range_coe_eq_map, htop, Submodule.map_top, Submodule.range_subtype]⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext rfl))

private noncomputable def vecWithSpanSupportEquivRowLI (n r : ℕ)
    (b : {b : Fin r → K // LinearIndependent F b}) :
    {v : Fin n → K // vecRankSupport F v = Submodule.span F (Set.range b.1)} ≃
      {M : Fin r → Fin n → F // LinearIndependent F M} :=
  let U := Submodule.span F (Set.range b.1)
  let bU : _root_.Module.Basis (Fin r) F U := _root_.Module.Basis.span b.2
  have hdimU : Module.finrank F U = r := by rw [finrank_span_eq_card b.2, Fintype.card_fin]
  { toFun := fun v ↦
      let v' : Fin n → U := fun j ↦ ⟨v.1 j, v.2.le (apply_mem_vecRankSupport F v.1 j)⟩
      let M : Matrix (Fin r) (Fin n) F := PaperLib.Module.Basis.coordMatrixEquiv bU (Fin n) v'
      ⟨M.row, by
        have hmap : (vecRankSupport F v').map U.subtype = (⊤ : Submodule F U).map U.subtype := by
          rw [vecRankSupport_def, ← span_range_coe_eq_map, ← vecRankSupport_def, v.2,
            Submodule.map_top, Submodule.range_subtype]
        have htop : vecRankSupport F v' = ⊤ :=
          Submodule.map_injective_of_injective U.injective_subtype hmap
        have hrankM : M.rank = r := by
          rw [PaperLib.Module.Basis.rank_coordMatrixEquiv bU, vecRankWeight_def, htop, finrank_top,
            hdimU]
        rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
          ← M.rank_eq_finrank_span_row, hrankM]⟩
    invFun := fun M ↦
      let v' : Fin n → U :=
        (PaperLib.Module.Basis.coordMatrixEquiv bU (Fin n)).symm (Matrix.of M.1)
      ⟨fun j ↦ (v' j : K), by
        have hrankM : (Matrix.of M.1).rank = r := by
          rw [Matrix.rank_eq_finrank_span_row]
          have hli := linearIndependent_iff_card_eq_finrank_span.mp M.2
          rw [Fintype.card_fin, Set.finrank] at hli; exact hli.symm
        have hwt : vecRankWeight F v' = r := by
          rw [← PaperLib.Module.Basis.rank_coordMatrixEquiv bU, LinearEquiv.apply_symm_apply,
            hrankM]
        have htop : vecRankSupport F v' = ⊤ :=
          Submodule.eq_top_of_finrank_eq (hwt.trans hdimU.symm)
        rw [vecRankSupport_def, span_range_coe_eq_map, ← vecRankSupport_def, htop,
          Submodule.map_top, Submodule.range_subtype]⟩
    left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by
      let v' : Fin n → U := fun j' ↦ ⟨v.1 j', v.2.le (apply_mem_vecRankSupport F v.1 j')⟩
      exact congrArg Subtype.val
        (congr_fun ((PaperLib.Module.Basis.coordMatrixEquiv bU (Fin n)).symm_apply_apply v') j)
    right_inv := fun M ↦ Subtype.ext <| funext fun i ↦ funext fun j ↦ by
      change (PaperLib.Module.Basis.coordMatrixEquiv bU (Fin n)
        ((PaperLib.Module.Basis.coordMatrixEquiv bU (Fin n)).symm (Matrix.of M.1))) i j = M.1 i j
      rw [LinearEquiv.apply_symm_apply, Matrix.of_apply] }

private noncomputable def framedRankSupportEquivByBasis (n r : ℕ) :
    {p : (Fin r → K) × (Fin n → K) //
        LinearIndependent F p.1 ∧ vecRankSupport F p.2 = Submodule.span F (Set.range p.1)} ≃
      {b : Fin r → K // LinearIndependent F b} ×
        {M : Fin r → Fin n → F // LinearIndependent F M} where
  toFun p := ⟨⟨p.1.1, p.2.1⟩, vecWithSpanSupportEquivRowLI n r ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩⟩
  invFun q := ⟨(q.1.1, ((vecWithSpanSupportEquivRowLI n r q.1).symm q.2).1),
    q.1.2, ((vecWithSpanSupportEquivRowLI n r q.1).symm q.2).2⟩
  left_inv p := Subtype.ext <| Prod.ext rfl <|
    congrArg Subtype.val ((vecWithSpanSupportEquivRowLI n r ⟨p.1.1, p.2.1⟩).symm_apply_apply
      ⟨p.1.2, p.2.2⟩)
  right_inv q := Prod.ext rfl <|
    (vecWithSpanSupportEquivRowLI n r q.1).apply_symm_apply q.2

/-- **Division-free rank-weight sphere enumeration**: over a finite field $F$ and a
finite-dimensional $F$-vector space $K$, for all $n, r \in \mathbb{N}$,
$$|\{v \in K^n \mid w_{\mathrm{R}}(v) = r\}| \cdot \prod_{i = 0}^{r - 1} (|F|^r - |F|^i)
  = \prod_{i = 0}^{r - 1} (|F|^n - |F|^i)(|F|^{\dim_F K} - |F|^i).$$ -/
theorem natCard_vecRankWeight_mul_eq (n r : ℕ) :
    Nat.card {v : Fin n → K // vecRankWeight F v = r} *
        (∏ i ∈ Finset.range r, (Nat.card F ^ r - Nat.card F ^ i)) =
      ∏ i ∈ Finset.range r, ((Nat.card F ^ n - Nat.card F ^ i) *
        (Nat.card F ^ Module.finrank F K - Nat.card F ^ i)) := by
  classical
  have : Finite K := Module.finite_of_finite F
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype K := Fintype.ofFinite K
  have h1 :
      Nat.card {p : (Fin r → K) × (Fin n → K) //
          LinearIndependent F p.1 ∧ vecRankSupport F p.2 = Submodule.span F (Set.range p.1)} =
        Nat.card {v : Fin n → K // vecRankWeight F v = r} *
          ∏ i ∈ Finset.range r, (Nat.card F ^ r - Nat.card F ^ i) := by
    rw [Nat.card_congr (framedRankSupportEquivByVec (F := F) (K := K) n r),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ v : {v : Fin n → K // vecRankWeight F v = r},
        Fintype.card {b' : Fin r → vecRankSupport F v.1 // LinearIndependent F b'} =
          ∏ i ∈ Finset.range r, (Nat.card F ^ r - Nat.card F ^ i) := fun v ↦ by
      rw [← Nat.card_eq_fintype_card, natCard_linearIndependent_fin r]
      have hdim : Module.finrank F (vecRankSupport F v.1) = r := v.2
      rw [hdim]
    rw [Finset.sum_congr rfl fun v _ ↦ hfib v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card (α := {v : Fin n → K // vecRankWeight F v = r})]
  have h2 :
      Nat.card {p : (Fin r → K) × (Fin n → K) //
          LinearIndependent F p.1 ∧ vecRankSupport F p.2 = Submodule.span F (Set.range p.1)} =
        ∏ i ∈ Finset.range r,
          ((Nat.card F ^ n - Nat.card F ^ i) *
            (Nat.card F ^ Module.finrank F K - Nat.card F ^ i)) := by
    rw [Nat.card_congr (framedRankSupportEquivByBasis (F := F) (K := K) n r), Nat.card_prod,
      natCard_linearIndependent_fin r, natCard_linearIndependent_fin r,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_comm, Finset.prod_mul_distrib]
  exact h1.symm.trans h2

/-- **Real-valued exact rank-weight sphere cardinality**: for $r \le \min(\dim_F K, n)$ over a
finite field $F$,
$$|\{v \in K^n \mid w_{\mathrm{R}}(v) = r\}|
  = \prod_{i = 0}^{r - 1} \frac{(|F|^n - |F|^i)(|F|^{\dim_F K} - |F|^i)}{|F|^r - |F|^i}.$$ -/
theorem natCard_vecRankWeight_eq_real {n r : ℕ} (hr : r ≤ min (Module.finrank F K) n) :
    (Nat.card {v : Fin n → K // vecRankWeight F v = r} : ℝ) =
      ∏ i ∈ Finset.range r,
        (((Nat.card F : ℝ) ^ n - (Nat.card F : ℝ) ^ i) *
          ((Nat.card F : ℝ) ^ Module.finrank F K - (Nat.card F : ℝ) ^ i) /
          ((Nat.card F : ℝ) ^ r - (Nat.card F : ℝ) ^ i)) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq_gt : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hq_pos : 0 < Nat.card F := Nat.zero_lt_of_lt hq_gt
  obtain ⟨hrm, hrn⟩ := le_min_iff.mp hr
  have hnat := congrArg (Nat.cast (R := ℝ)) (natCard_vecRankWeight_mul_eq (F := F) (K := K) n r)
  have hprod_r :
      ((∏ i ∈ Finset.range r, (Nat.card F ^ r - Nat.card F ^ i) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range r, ((Nat.card F : ℝ) ^ r - (Nat.card F : ℝ) ^ i) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq_pos (Finset.mem_range.mp hi).le), Nat.cast_pow,
      Nat.cast_pow]
  have hprod_rhs :
      ((∏ i ∈ Finset.range r, ((Nat.card F ^ n - Nat.card F ^ i) *
          (Nat.card F ^ Module.finrank F K - Nat.card F ^ i)) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range r,
          (((Nat.card F : ℝ) ^ n - (Nat.card F : ℝ) ^ i) *
            ((Nat.card F : ℝ) ^ Module.finrank F K - (Nat.card F : ℝ) ^ i)) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := (Finset.mem_range.mp hi).le
    rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_right hq_pos (hir.trans hrn)),
      Nat.cast_sub (Nat.pow_le_pow_right hq_pos (hir.trans hrm)), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow]
  rw [Nat.cast_mul, hprod_r, hprod_rhs] at hnat
  have hden_ne : (∏ i ∈ Finset.range r, ((Nat.card F : ℝ) ^ r - (Nat.card F : ℝ) ^ i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (ne_of_gt ?_)
    have hq_real : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast hq_gt
    exact pow_lt_pow_right₀ hq_real (Finset.mem_range.mp hi)
  rw [Finset.prod_div_distrib, eq_div_iff hden_ne]; exact hnat

end RankSphere
end PaperLib.Submodule

namespace PaperLib.RankMetric

/-- Positive benchmark over $\mathbb{F}_2$: in $(\mathbb{F}_2^2)^2$ ($m = n = 2$, $q = 2$), there
are exactly $9$ vectors of $\mathbb{F}_2$-rank weight $1$. -/
theorem natCard_vecRankWeight_one_zmod_two :
    Nat.card {v : Fin 2 → (Fin 2 → ZMod 2) //
      PaperLib.Submodule.vecRankWeight (ZMod 2) v = 1} = 9 := by
  have h := PaperLib.Submodule.natCard_vecRankWeight_mul_eq (F := ZMod 2) (K := Fin 2 → ZMod 2) 2 1
  rw [Nat.card_zmod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  simpa [Finset.prod_range_one] using h

/-- Positive benchmark over $\mathbb{F}_2$: in $(\mathbb{F}_2^2)^2$ ($m = n = 2$, $q = 2$), there
are exactly $6$ vectors of full $\mathbb{F}_2$-rank weight $2$ ($|\mathrm{GL}_2(\mathbb{F}_2)|$). -/
theorem natCard_vecRankWeight_two_zmod_two :
    Nat.card {v : Fin 2 → (Fin 2 → ZMod 2) //
      PaperLib.Submodule.vecRankWeight (ZMod 2) v = 2} = 6 := by
  have h := PaperLib.Submodule.natCard_vecRankWeight_mul_eq (F := ZMod 2) (K := Fin 2 → ZMod 2) 2 2
  rw [Nat.card_zmod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h; omega

/-- Negative benchmark over $\mathbb{F}_2$ separating `PaperLib.Submodule.vecRankWeight` from
coordinate Hamming weight: there exists $v : \mathrm{Fin}\, 2 \to (\mathrm{Fin}\, 2 \to
\mathbb{F}_2)$ whose two coordinates are both nonzero (`hammingNorm v = 2`) while
`vecRankWeight (ZMod 2) v = 1 < 2`. -/
theorem exists_forall_ne_zero_and_vecRankWeight_lt_zmod_two :
    ∃ v : Fin 2 → (Fin 2 → ZMod 2),
      (∀ j : Fin 2, v j ≠ 0) ∧ PaperLib.Submodule.vecRankWeight (ZMod 2) v = 1 := by
  let e₀ : Fin 2 → ZMod 2 := fun r ↦ if r = 0 then 1 else 0
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  refine ⟨fun _ ↦ e₀, fun _ ↦ he₀, ?_⟩
  have hrange : Set.range (fun _ : Fin 2 ↦ e₀) = {e₀} := Set.range_const
  rw [PaperLib.Submodule.vecRankWeight_def, PaperLib.Submodule.vecRankSupport_def, hrange,
    finrank_span_singleton he₀]

/-- Negative benchmark over $\mathbb{F}_2$ showing sphere emptiness above $\min(\dim_F K, n)$: no
vector in $(\mathbb{F}_2^2)^2$ has $\mathbb{F}_2$-rank weight $3$. -/
theorem not_exists_vecRankWeight_three_zmod_two :
    ¬ ∃ v : Fin 2 → (Fin 2 → ZMod 2), PaperLib.Submodule.vecRankWeight (ZMod 2) v = 3 := by
  rintro ⟨v, hv⟩
  have hle : PaperLib.Submodule.vecRankWeight (ZMod 2) v ≤ 2 := by
    simpa using PaperLib.Submodule.vecRankWeight_le_card (ZMod 2) v
  omega

end PaperLib.RankMetric
end SphereEnumeration
