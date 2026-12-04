module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Polyhedral Facet-Adjacency Bounds and Perfect-Cone Graphs Over Number Fields

Following C. Soulé (1999, *J. Reine Angew. Math.* 517, 209–237, Section 2) and J. L. Thunder
(1998, *Michigan Math. J.* 45, 301–314, Theorems 1–2), this module formalizes:
1. Division-free Hermitian cone dimensions over number fields, rank-one projectors `x x^T` and
   `x x^*`, Voronoi trace-quadratic duality, perfection, uniqueness, and modulo-`3` kissing caps.
2. Rank-nullity uniqueness of supporting hyperplanes, Soulé's Lemma 6 facet bound `C(|R|, d + 1)`,
   polynomial and face-lattice bounds, and McMullen's cyclic upper-bound sum.
3. Voronoi perfect-neighbor graphs on `Fin (k + 2)`, walk-ball stabilization at `k + 1`, geometric
   Moore ball bounds, and Soulé's Proposition 3 cell-count bounds.
4. Explicit `A_2` and `A_3` perfect families, simplicial and square-pyramid facet fans, connected
   neighbor graphs, and three sharpness obstructions for perfection, Lemma 6, and Proposition 3.
-/

@[expose] public section

namespace Algebra.KTheory.FacetNeighborCap

/-! ## 1. Ambient Hermitian Cone Dimension, Rank-One Projectors, and Voronoi Perfection -/

/-- Real dimension `C(n + 3, 2)` of `(n + 2) × (n + 2)` real symmetric matrices. -/
def symConeDim (n : ℕ) : ℕ := Nat.choose (n + 3) 2

/-- Division-free polynomial identity `2 * symConeDim n = (n + 2) * (n + 3)` and lower bound `3`. -/
theorem two_mul_and_three_le_symConeDim (n : ℕ) :
    2 * symConeDim n = (n + 2) * (n + 3) ∧ 3 ≤ symConeDim n := by
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => rfl
    | succ k ih =>
      have hstep : symConeDim (k + 1) = symConeDim k + (k + 3) := by
        simp [symConeDim, Nat.choose_succ_succ]
        omega
      calc
        2 * symConeDim (k + 1) = 2 * symConeDim k + 2 * (k + 3) := by rw [hstep, Nat.mul_add]
        _ = (k + 2) * (k + 3) + 2 * (k + 3) := by rw [ih]
        _ = (k + 3) * (k + 4) := by ring
  · have h : Nat.choose 3 2 ≤ Nat.choose (n + 3) 2 := Nat.choose_mono 2 (by omega)
    exact h

/-- Real ambient dimension `r₁ * C(n + 3, 2) + r₂ * (n + 2)^2` in rank `N = n + 2`. -/
def hermitianConeDim (n r₁ r₂ : ℕ) : ℕ := r₁ * Nat.choose (n + 3) 2 + r₂ * (n + 2) ^ 2

/-- Division-free doubling formula for `hermitianConeDim`. -/
theorem two_mul_hermitianConeDim (n r₁ r₂ : ℕ) :
    2 * hermitianConeDim n r₁ r₂ = r₁ * ((n + 2) * (n + 3)) + 2 * r₂ * (n + 2) ^ 2 := by
  have hsym : 2 * Nat.choose (n + 3) 2 = (n + 2) * (n + 3) := (two_mul_and_three_le_symConeDim n).1
  calc
    2 * hermitianConeDim n r₁ r₂ = r₁ * (2 * Nat.choose (n + 3) 2) + 2 * r₂ * (n + 2) ^ 2 := by
      unfold hermitianConeDim
      ring
    _ = r₁ * ((n + 2) * (n + 3)) + 2 * r₂ * (n + 2) ^ 2 := by rw [hsym]

/-- If `1 ≤ r₁ + r₂`, the ambient Hermitian cone in rank `n + 2` has dimension at least `3`. -/
theorem three_le_hermitianConeDim {n r₁ r₂ : ℕ} (hplaces : 1 ≤ r₁ + r₂) :
    3 ≤ hermitianConeDim n r₁ r₂ := by
  unfold hermitianConeDim
  have hsym : 3 ≤ Nat.choose (n + 3) 2 := (two_mul_and_three_le_symConeDim n).2
  have h2 : 2 ≤ n + 2 := by omega
  have hsq : 4 ≤ (n + 2) ^ 2 := by nlinarith
  rcases Nat.eq_zero_or_pos r₁ with hr₁ | hr₁
  · subst hr₁
    have hmul : 1 * 4 ≤ r₂ * (n + 2) ^ 2 := Nat.mul_le_mul (by omega) hsq
    omega
  · have hmul : 1 * 3 ≤ r₁ * Nat.choose (n + 3) 2 := Nat.mul_le_mul hr₁ hsym
    omega

/-- Positive codimension-two offset `d ≥ 1` with `d + 2 = hermitianConeDim n r₁ r₂`. -/
theorem exists_cone_codim_offset {n r₁ r₂ : ℕ} (hplaces : 1 ≤ r₁ + r₂) :
    ∃ d : ℕ, d + 2 = hermitianConeDim n r₁ r₂ ∧ 1 ≤ d := by
  have h3 : 3 ≤ hermitianConeDim n r₁ r₂ := three_le_hermitianConeDim hplaces
  exact ⟨hermitianConeDim n r₁ r₂ - 2, by omega, by omega⟩

/-- Real Euclidean rank `(r₁ + 2 * r₂) * (n + 2)` of the lattice `𝒪_F^{n + 2}`. -/
def realLatticeDim (n r₁ r₂ : ℕ) : ℕ := (r₁ + 2 * r₂) * (n + 2)

/-- Totally real identity and general bound relating `realLatticeDim` to `hermitianConeDim`. -/
theorem realLatticeDim_relations (n r₁ r₂ : ℕ) :
    2 * hermitianConeDim n r₁ 0 = realLatticeDim n r₁ 0 * (n + 3) ∧
      realLatticeDim n r₁ r₂ ≤ 2 * hermitianConeDim n r₁ r₂ := by
  rw [two_mul_hermitianConeDim, two_mul_hermitianConeDim]
  unfold realLatticeDim
  refine ⟨by ring, ?_⟩
  have h₁ : r₁ * (n + 2) * 1 ≤ r₁ * (n + 2) * (n + 3) := Nat.mul_le_mul_left _ (by omega)
  have h₂ : 2 * r₂ * (n + 2) * 1 ≤ 2 * r₂ * (n + 2) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  have hsq : 2 * r₂ * (n + 2) * (n + 2) = 2 * r₂ * (n + 2) ^ 2 := by ring
  have hassoc : r₁ * (n + 2) * (n + 3) = r₁ * ((n + 2) * (n + 3)) := by ring
  have hexpand : (r₁ + 2 * r₂) * (n + 2) = r₁ * (n + 2) * 1 + 2 * r₂ * (n + 2) * 1 := by ring
  omega

/-- Ambient Hermitian cone dimension attached to a Mathlib `NumberField F` in rank `N = n + 2`. -/
noncomputable def numberFieldConeDim (F : Type*) [Field F] [NumberField F] (n : ℕ) : ℕ :=
  hermitianConeDim n
    (NumberField.InfinitePlace.nrRealPlaces F) (NumberField.InfinitePlace.nrComplexPlaces F)

/-- Rational evaluation `numberFieldConeDim ℚ n = C(n + 3, 2)` and universal bound `3 ≤ D_amb`. -/
theorem numberFieldConeDim_rat_and_lower (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    numberFieldConeDim ℚ n = Nat.choose (n + 3) 2 ∧ 3 ≤ numberFieldConeDim F n := by
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hcard : 0 < Fintype.card (NumberField.InfinitePlace F) := Fintype.card_pos
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at hcard
  exact ⟨by simp [numberFieldConeDim, hermitianConeDim,
      NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hfin,
      NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hfin],
    three_le_hermitianConeDim hcard⟩

/-- Embedding of an integral lattice vector `x : Fin (n + 2) → 𝒪_F` along `σ : F →+* S`. -/
def embeddedIntRay {F S : Type*} [Field F] [CommRing S]
    (σ : F →+* S) {n : ℕ} (x : Fin (n + 2) → NumberField.RingOfIntegers F) :
    Fin (n + 2) → S := fun i => σ (x i : F)

/-- Symmetric rank-one outer-product projector `P_x = x x^T` (`Matrix.vecMulVec x x`). -/
def rankOneProj {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n + 2) → R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.vecMulVec x x

/-- Symmetry `(P_x)^T = P_x` and trace formula `tr(P_x) = ∑_i x_i^2` of `rankOneProj x`. -/
theorem rankOneProj_isSymm_and_trace {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n + 2) → R) :
    (rankOneProj x).IsSymm ∧ Matrix.trace (rankOneProj x) = ∑ i : Fin (n + 2), x i * x i := by
  refine ⟨?_, by simp [Matrix.trace, Matrix.diag, rankOneProj, Matrix.vecMulVec_apply]⟩
  ext i j
  simp [rankOneProj, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Antipodal invariance `P_{-x} = P_x` of symmetric rank-one projectors. -/
@[scoped simp]
theorem rankOneProj_neg {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n + 2) → R) :
    rankOneProj (-x) = rankOneProj x :=
  Matrix.ext fun _ _ => by simp [rankOneProj]

/-- Antipodal invariance for integral number-field lattice rays under `embeddedIntRay`. -/
theorem rankOneProj_embeddedIntRay_neg {F S : Type*} [Field F] [CommRing S]
    (σ : F →+* S) {n : ℕ} (x : Fin (n + 2) → NumberField.RingOfIntegers F) :
    rankOneProj (embeddedIntRay σ (-x)) = rankOneProj (embeddedIntRay σ x) :=
  Matrix.ext fun _ _ => by simp [rankOneProj, Matrix.vecMulVec_apply, embeddedIntRay]

/-- Hermitian rank-one outer-product projector `x x^*` over a commutative star-ring `R`. -/
def hermitianProj {R : Type*} [CommRing R] [StarRing R] {n : ℕ} (x : Fin (n + 2) → R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.vecMulVec x (star x)

/-- Every `hermitianProj x` is Hermitian (`Matrix.IsHermitian`) and antipodally invariant. -/
theorem hermitianProj_isHermitian_and_neg {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (x : Fin (n + 2) → R) :
    (hermitianProj x).IsHermitian ∧ hermitianProj (-x) = hermitianProj x :=
  ⟨Matrix.ext fun _ _ => by
      simp [Matrix.conjTranspose_apply, hermitianProj, Matrix.vecMulVec_apply, mul_comm],
    Matrix.ext fun _ _ => by simp [hermitianProj]⟩

/-- Homogeneous quadratic form evaluation `x^T A x = ∑_i ∑_j x_i A_{i, j} x_j`. -/
def quadEval {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (x : Fin (n + 2) → R) : R :=
  ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), x i * A i j * x j

/-- Dot-product form `x · (A x)` and quadratic homogeneity `q_A(c • x) = c^2 q_A(x)`. -/
theorem quadEval_mulVec_and_smul {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (c : R) (x : Fin (n + 2) → R) :
    quadEval A x = dotProduct x (A.mulVec x) ∧ quadEval A (c • x) = c ^ 2 * quadEval A x := by
  refine ⟨?_, ?_⟩
  · change (∑ i, ∑ j, x i * A i j * x j) = ∑ i, x i * ∑ j, A i j * x j
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · unfold quadEval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem quad_sub_left {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (x : Fin (n + 2) → R) :
    quadEval (A - B) x = quadEval A x - quadEval B x := by
  simp only [quadEval, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Voronoi trace-quadratic duality `tr(A P_x) = x^T A x`. -/
theorem trace_mul_rankOneProj {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (x : Fin (n + 2) → R) :
    Matrix.trace (A * rankOneProj x) = quadEval A x := by
  unfold Matrix.trace Matrix.diag quadEval
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rankOneProj, Matrix.vecMulVec_apply]
  ring

private theorem quad_proj_sq {R : Type*} [CommRing R] {n : ℕ} (x y : Fin (n + 2) → R) :
    quadEval (rankOneProj x) y = (dotProduct x y) ^ 2 := by
  unfold quadEval dotProduct
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rankOneProj, Matrix.vecMulVec_apply]
  ring

/-- Square identity `y^T P_x y = (x · y)^2` and positive semidefiniteness of `rankOneProj x`. -/
theorem quadEval_rankOneProj_sq_nonneg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (x y : Fin (n + 2) → R) :
    quadEval (rankOneProj x) y = (dotProduct x y) ^ 2 ∧ 0 ≤ quadEval (rankOneProj x) y :=
  ⟨quad_proj_sq x y, (quad_proj_sq x y) ▸ sq_nonneg (dotProduct x y)⟩

/-- Quadratic parallelogram identity `q_A(x - y) + q_A(x + y) = 2 * q_A(x) + 2 * q_A(y)`. -/
theorem quadEval_parallelogram {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (x y : Fin (n + 2) → R) :
    quadEval A (x - y) + quadEval A (x + y) = 2 * quadEval A x + 2 * quadEval A y := by
  unfold quadEval
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Weighted sum `∑_{x ∈ S} c(x) • P_x` of minimal-vector rank-one projectors. -/
def projConeSum {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin (n + 2) → R)) (c : (Fin (n + 2) → R) → R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R := ∑ x ∈ S, c x • rankOneProj x

/-- Symmetry and sum-of-squares evaluation of `projConeSum S c`. -/
theorem projConeSum_isSymm_and_quadEval {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin (n + 2) → R)) (c : (Fin (n + 2) → R) → R) (y : Fin (n + 2) → R) :
    (projConeSum S c).IsSymm ∧
      quadEval (projConeSum S c) y = ∑ x ∈ S, c x * (dotProduct x y) ^ 2 := by
  refine ⟨Matrix.ext fun _ _ => by simp [Matrix.transpose_apply, projConeSum, Matrix.sum_apply,
    rankOneProj, Matrix.vecMulVec_apply, mul_comm], ?_⟩
  classical
  induction S using Finset.induction_on with
  | empty => simp [projConeSum, quadEval]
  | @insert a s ha ih =>
    have hadd : ∀ P Q : Matrix (Fin (n + 2)) (Fin (n + 2)) R,
        quadEval (P + Q) y = quadEval P y + quadEval Q y := fun P Q => by
      simp only [quadEval, Matrix.add_apply, left_distrib, right_distrib, Finset.sum_add_distrib]
    have hsmul : ∀ (r : R) (P : Matrix (Fin (n + 2)) (Fin (n + 2)) R),
        quadEval (r • P) y = r * quadEval P y := fun r P => by
      unfold quadEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    unfold projConeSum at ih ⊢
    rw [Finset.sum_insert ha, hadd, hsmul, quad_proj_sq, ih, Finset.sum_insert ha]

/-- Membership of `Q` in Voronoi's polyhedral cone `σ(S) = {∑_{x ∈ S} c_x P_x : c_x ≥ 0}`. -/
def InProjCone {R : Type*} [CommRing R] [PartialOrder R] {n : ℕ}
    (S : Finset (Fin (n + 2) → R)) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) R) : Prop :=
  ∃ c : (Fin (n + 2) → R) → R, (∀ x ∈ S, 0 ≤ c x) ∧ Q = projConeSum S c

/-- Every generating ray projector `rankOneProj x` (`x ∈ S`) lies in `InProjCone S`. -/
theorem rankOneProj_mem_inProjCone {R : Type*} [CommRing R] [PartialOrder R] [ZeroLEOneClass R]
    {n : ℕ} {S : Finset (Fin (n + 2) → R)} {x : Fin (n + 2) → R} (hx : x ∈ S) :
    InProjCone S (rankOneProj x) := by
  classical
  refine ⟨fun y => if y = x then 1 else 0, fun y _ => ?_, by simp [projConeSum, ite_smul, hx]⟩
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Additive closure and positive semidefiniteness of `InProjCone S`. -/
theorem inProjCone_add_and_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {S : Finset (Fin (n + 2) → R)} {Q₁ Q₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) R}
    (h₁ : InProjCone S Q₁) (h₂ : InProjCone S Q₂) (y : Fin (n + 2) → R) :
    InProjCone S (Q₁ + Q₂) ∧ 0 ≤ quadEval Q₁ y := by
  rcases h₁ with ⟨c₁, hc₁, rfl⟩
  rcases h₂ with ⟨c₂, hc₂, rfl⟩
  refine ⟨⟨fun x => c₁ x + c₂ x, fun x hx => add_nonneg (hc₁ x hx) (hc₂ x hx), ?_⟩, ?_⟩
  · unfold projConeSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (add_smul (c₁ x) (c₂ x) (rankOneProj x)).symm
  · rw [(projConeSum_isSymm_and_quadEval S c₁ y).2]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hc₁ x hx) (sq_nonneg (dotProduct x y))

/-- Equivariance `g P_x g^T = P_{g x}` of rank-one projectors under `GL_{n + 2}` action. -/
theorem mul_rankOneProj_transpose {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (x : Fin (n + 2) → R) :
    g * rankOneProj x * g.transpose = rankOneProj (g.mulVec x) := by
  ext i j
  change (∑ b, (∑ a, g i a * (x a * x b)) * g j b) = (∑ a, g i a * x a) * (∑ b, g j b * x b)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Congruence action `g^T A g` of `GL_{n + 2}(R)` on quadratic forms. -/
def unimodularCongr {R : Type*} [CommRing R] {n : ℕ}
    (g A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R := g.transpose * A * g

/-- Congruence preserves matrix symmetry and unit-determinant forms (`IsUnit g.det`). -/
theorem unimodularCongr_isSymm_and_det {R : Type*} [CommRing R] {n : ℕ}
    {g A : Matrix (Fin (n + 2)) (Fin (n + 2)) R}
    (hA : A.IsSymm) (hg : IsUnit g.det) (hAdet : IsUnit A.det) :
    (unimodularCongr g A).IsSymm ∧ IsUnit (unimodularCongr g A).det := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm unimodularCongr
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  · have hdet : (unimodularCongr g A).det = g.det ^ 2 * A.det := by
      unfold unimodularCongr
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    exact hdet ▸ (hg.pow 2).mul hAdet

/-- Adjointness `x^T (g^T A g) x = (g x)^T A (g x)` between congruence and ray transport. -/
theorem quadEval_unimodularCongr {R : Type*} [CommRing R] {n : ℕ}
    (g A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (x : Fin (n + 2) → R) :
    quadEval (unimodularCongr g A) x = quadEval A (g.mulVec x) := by
  rw [← trace_mul_rankOneProj, ← trace_mul_rankOneProj]
  unfold unimodularCongr
  have h1 : g.transpose * A * g * rankOneProj x = g.transpose * (A * g * rankOneProj x) := by
    simp only [Matrix.mul_assoc]
  have h2 : A * g * rankOneProj x * g.transpose = A * (g * rankOneProj x * g.transpose) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, h2, mul_rankOneProj_transpose]

/-- Voronoi perfection of `M ⊆ R^{n + 2}`: symmetric matrices trace-orthogonal to all `P_x`
(`x ∈ M`) vanish identically. -/
def IsPerfectFamily {R : Type*} [CommRing R] {n : ℕ} (M : Finset (Fin (n + 2) → R)) : Prop :=
  ∀ H : Matrix (Fin (n + 2)) (Fin (n + 2)) R,
    H.IsSymm → (∀ x ∈ M, Matrix.trace (H * rankOneProj x) = 0) → H = 0

/-- **Voronoi's Uniqueness Theorem**: if `M` is perfect, any two symmetric matrices `A₁, A₂`
taking the same value `m` on all `x ∈ M` are equal. -/
theorem eq_of_isPerfectFamily {R : Type*} [CommRing R] {n : ℕ}
    {M : Finset (Fin (n + 2) → R)} (hM : IsPerfectFamily M)
    {A₁ A₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) R} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) (m : R)
    (h₁ : ∀ x ∈ M, quadEval A₁ x = m) (h₂ : ∀ x ∈ M, quadEval A₂ x = m) : A₁ = A₂ := by
  have horth : ∀ x ∈ M, Matrix.trace ((A₁ - A₂) * rankOneProj x) = 0 := fun x hx => by
    rw [trace_mul_rankOneProj, quad_sub_left, h₁ x hx, h₂ x hx, sub_self]
  exact sub_eq_zero.mp (hM (A₁ - A₂) (hA₁.sub hA₂) horth)

/-- Unimodular linear transformations (`IsUnit g.det`) preserve Voronoi perfection. -/
theorem isPerfectFamily_image_mulVec {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    {M : Finset (Fin (n + 2) → R)} (hM : IsPerfectFamily M)
    {g : Matrix (Fin (n + 2)) (Fin (n + 2)) R} (hg : IsUnit g.det) :
    IsPerfectFamily (M.image g.mulVec) := by
  intro H hH horth
  have hsym : (unimodularCongr g H).IsSymm := by
    unfold Matrix.IsSymm unimodularCongr
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
      Matrix.mul_assoc]
  have horth' : ∀ x ∈ M, Matrix.trace (unimodularCongr g H * rankOneProj x) = 0 := fun x hx => by
    rw [trace_mul_rankOneProj, quadEval_unimodularCongr, ← trace_mul_rankOneProj]
    exact horth (g.mulVec x) (Finset.mem_image_of_mem g.mulVec hx)
  have hzero : g.transpose * H * g = 0 := hM (unimodularCongr g H) hsym horth'
  have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have hgti : (g⁻¹).transpose * g.transpose = 1 := by
    have htr := congrArg Matrix.transpose hgi
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at htr
  have hstep : g.transpose * H = 0 := by
    calc
      g.transpose * H = g.transpose * H * g * g⁻¹ := by rw [Matrix.mul_assoc, hgi, Matrix.mul_one]
      _ = 0 := by rw [hzero, zero_mul]
  calc
    H = (g⁻¹).transpose * (g.transpose * H) := by rw [← Matrix.mul_assoc, hgti, one_mul]
    _ = 0 := by rw [hstep, mul_zero]

/-- Canonical cast of an integer lattice vector `v ∈ ℤ^{m + 2}` into `R^{m + 2}`. -/
def intRayCast {R : Type*} [CommRing R] {m : ℕ} (v : Fin (m + 2) → ℤ) : Fin (m + 2) → R :=
  fun i => (v i : R)

/-- Zero integer vector casts to zero. -/
@[scoped simp]
theorem intRayCast_zero {R : Type*} [CommRing R] (m : ℕ) :
    intRayCast (0 : Fin (m + 2) → ℤ) = (0 : Fin (m + 2) → R) :=
  funext fun _ => by simp [intRayCast]

/-- Reduction modulo `3` of `v ∈ ℤ^{m + 2}` into `(ZMod 3)^{m + 2}`. -/
def modThreeResidue {m : ℕ} (v : Fin (m + 2) → ℤ) : Fin (m + 2) → ZMod 3 := fun i => (v i : ZMod 3)

/-- Predicate that `S ⊆ ℤ^{m + 2} \ {0}` is a finite minimal-vector family of minimum `μ > 0`. -/
def IsMinimalIntFamily {m : ℕ} (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ)
    (μ : ℚ) (S : Finset (Fin (m + 2) → ℤ)) : Prop :=
  0 < μ ∧ (∀ y : Fin (m + 2) → ℚ, 0 ≤ quadEval Q y) ∧
    (∀ z : Fin (m + 2) → ℤ, z ≠ 0 → μ ≤ quadEval Q (intRayCast z)) ∧
    ∀ x ∈ S, x ≠ 0 ∧ quadEval Q (intRayCast x) = μ

private theorem three_dvd_sub {m : ℕ} {x y : Fin (m + 2) → ℤ}
    (hxy : modThreeResidue x = modThreeResidue y) :
    ∃ z : Fin (m + 2) → ℤ, x - y = (3 : ℤ) • z := by
  have hdvd : ∀ i : Fin (m + 2), (3 : ℤ) ∣ (x i - y i) := fun i => by
    have hi : ((x i : ZMod 3) - (y i : ZMod 3)) = 0 := sub_eq_zero.mpr (congr_fun hxy i)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) 3).mp (by simpa using hi)
  refine ⟨fun i => (x i - y i) / 3, funext fun i => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (hdvd i)).symm

/-- **Minkowski–Thunder Modulo-`3` Injectivity**: reduction modulo `3` is injective on `insert 0 S`
for every minimal-vector family `S` of a positive-definite rational form `Q`. -/
theorem modThreeResidue_injOn_minimal {m : ℕ} {Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ}
    {μ : ℚ} {S : Finset (Fin (m + 2) → ℤ)} (hmin : IsMinimalIntFamily Q μ S) :
    Set.InjOn modThreeResidue (↑(insert (0 : Fin (m + 2) → ℤ) S) : Set (Fin (m + 2) → ℤ)) := by
  rcases hmin with ⟨hμ, hpsd, hlat, hS⟩
  intro x hx y hy hmod
  rcases three_dvd_sub hmod with ⟨z, hz⟩
  by_contra hne
  have hz_ne : z ≠ 0 := fun hz0 => hne (sub_eq_zero.mp (by rwa [hz0, smul_zero] at hz))
  have hx_le : quadEval Q (intRayCast x) ≤ μ :=
    (Finset.mem_insert.mp hx).elim (fun h => by simp [h, quadEval, le_of_lt hμ])
      fun hxS => le_of_eq (hS x hxS).2
  have hy_le : quadEval Q (intRayCast y) ≤ μ :=
    (Finset.mem_insert.mp hy).elim (fun h => by simp [h, quadEval, le_of_lt hμ])
      fun hyS => le_of_eq (hS y hyS).2
  have hcast : intRayCast (R := ℚ) x - intRayCast (R := ℚ) y = (3 : ℚ) • intRayCast z :=
    funext fun i => by
      have hi := congr_fun hz i
      simp only [intRayCast, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      exact_mod_cast hi
  have hnine : 9 * μ ≤ quadEval Q (intRayCast x - intRayCast y) := by
    rw [hcast, (quadEval_mulVec_and_smul Q 3 (intRayCast z)).2]
    nlinarith [hlat z hz_ne]
  linarith [quadEval_parallelogram Q (intRayCast x) (intRayCast y),
    hpsd (intRayCast x + intRayCast y)]

/-- **Universal Kissing-Number Cap**: every minimal-vector family `S ⊆ ℤ^{m + 2}` of a
positive-definite rational form satisfies `S.card + 1 ≤ 3 ^ (m + 2)`. -/
theorem minimal_int_family_card_succ_le_three_pow {m : ℕ}
    {Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ} {μ : ℚ}
    {S : Finset (Fin (m + 2) → ℤ)} (hmin : IsMinimalIntFamily Q μ S) :
    S.card + 1 ≤ 3 ^ (m + 2) := by
  have h0 : (0 : Fin (m + 2) → ℤ) ∉ S := fun hmem => (hmin.2.2.2 0 hmem).1 rfl
  have hcard_le : (insert (0 : Fin (m + 2) → ℤ) S).card ≤
      (Finset.univ : Finset (Fin (m + 2) → ZMod 3)).card :=
    Finset.card_le_card_of_injOn modThreeResidue
      (fun _ _ => Finset.mem_univ _) (modThreeResidue_injOn_minimal hmin)
  rw [Finset.card_insert_of_notMem h0] at hcard_le
  have huniv : (Finset.univ : Finset (Fin (m + 2) → ZMod 3)).card = 3 ^ (m + 2) := by
    simp [ZMod.card]
  omega

/-! ## 2. Supporting Hyperplanes, Soulé's Facet Bound, and McMullen's Upper Bound -/

/-- Zero-locus `R ∩ ker(ℓ · -)` of a linear functional `ℓ` on a finite ray set `R ⊆ K^{d + 2}`. -/
def rayZeroLocus {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    (R : Finset (Fin (d + 2) → K)) (ℓ : Fin (d + 2) → K) : Finset (Fin (d + 2) → K) :=
  R.filter (fun r => dotProduct ℓ r = 0)

/-- Predicate that `B ⊆ R` is a `(d + 1)`-element linearly independent ray basis in `ker(ℓ · -)`. -/
def IsFacetBasis {K : Type*} [Field K] {d : ℕ}
    (R B : Finset (Fin (d + 2) → K)) (ℓ : Fin (d + 2) → K) : Prop :=
  B ∈ R.powersetCard (d + 1) ∧
    LinearIndependent K (fun x : B => (x : Fin (d + 2) → K)) ∧ ∀ x ∈ B, dotProduct ℓ x = 0

private def dotLinear {K : Type*} [Field K] {d : ℕ} (ℓ : Fin (d + 2) → K) :
    (Fin (d + 2) → K) →ₗ[K] K where
  toFun v := dotProduct ℓ v
  map_add' v w := dotProduct_add ℓ v w
  map_smul' c v := by simp [dotProduct_smul, smul_eq_mul]

/-- **Rank-Nullity Hyperplane Uniqueness**: in `K^{d + 2}`, if `ℓ₁ ≠ 0` and `ℓ₂` both vanish on a
`(d + 1)`-element linearly independent subset `B ⊆ R`, then `ℓ₂ = c • ℓ₁`. -/
theorem exists_smul_of_isFacetBasis {K : Type*} [Field K] {d : ℕ}
    {R B : Finset (Fin (d + 2) → K)} {ℓ₁ ℓ₂ : Fin (d + 2) → K}
    (hℓ₁ : ℓ₁ ≠ 0) (hB : IsFacetBasis R B ℓ₁) (hℓ₂ : ∀ x ∈ B, dotProduct ℓ₂ x = 0) :
    ∃ c : K, ℓ₂ = c • ℓ₁ := by
  classical
  rcases hB with ⟨hBpow, hli, hvan₁⟩
  rcases Function.ne_iff.mp hℓ₁ with ⟨j₀, hj₀⟩
  let e₀ : Fin (d + 2) → K := Pi.single j₀ 1
  have hsurj : LinearMap.range (dotLinear ℓ₁) = ⊤ := LinearMap.range_eq_top.mpr fun a =>
    ⟨(a * (ℓ₁ j₀)⁻¹) • e₀, by simp [dotLinear, e₀, map_smul, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hj₀]⟩
  have hker_dim : Module.finrank K (LinearMap.ker (dotLinear ℓ₁)) = d + 1 := by
    have hfr := LinearMap.finrank_range_add_finrank_ker (dotLinear ℓ₁)
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hfr
    omega
  let W : Submodule K (Fin (d + 2) → K) :=
    Submodule.span K (Set.range (fun x : B => (x : Fin (d + 2) → K)))
  have hW_dim : Module.finrank K W = d + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_coe, (Finset.mem_powersetCard.mp hBpow).2]
  have hW_eq : W = LinearMap.ker (dotLinear ℓ₁) := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr fun _ ⟨x, hx⟩ => hx ▸ hvan₁ x.1 x.2) (hW_dim.trans hker_dim.symm)
  have hker_sub : LinearMap.ker (dotLinear ℓ₁) ≤ LinearMap.ker (dotLinear ℓ₂) :=
    hW_eq ▸ Submodule.span_le.mpr fun _ ⟨x, hx⟩ => hx ▸ hℓ₂ x.1 x.2
  refine ⟨ℓ₂ j₀ * (ℓ₁ j₀)⁻¹, funext fun j => ?_⟩
  have hv_ker₁ : Pi.single j 1 - (ℓ₁ j * (ℓ₁ j₀)⁻¹) • e₀ ∈ LinearMap.ker (dotLinear ℓ₁) := by
    change dotLinear ℓ₁ (Pi.single j 1 - (ℓ₁ j * (ℓ₁ j₀)⁻¹) • e₀) = 0
    simp [dotLinear, e₀, mul_assoc, inv_mul_cancel₀ hj₀]
  have hv_ker₂ : dotLinear ℓ₂ (Pi.single j 1 - (ℓ₁ j * (ℓ₁ j₀)⁻¹) • e₀) = 0 := hker_sub hv_ker₁
  simp [dotLinear, e₀, sub_eq_zero] at hv_ker₂
  simp only [Pi.smul_apply, smul_eq_mul, hv_ker₂]
  ring

/-- Over an ordered field, two supporting functionals nonnegative on `R`, strictly positive on
exterior rays in `R`, and vanishing on a shared `(d + 1)`-basis `B ⊆ R` have identical
ray-zero-loci. -/
theorem rayZeroLocus_eq_of_shared_basis {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {R B : Finset (Fin (d + 2) → K)}
    {ℓ₁ ℓ₂ r₁ r₂ : Fin (d + 2) → K}
    (hr₁ : r₁ ∈ R) (hpos₁ : 0 < dotProduct ℓ₁ r₁) (hr₂ : r₂ ∈ R) (hpos₂ : 0 < dotProduct ℓ₂ r₂)
    (hnonneg₁ : ∀ r ∈ R, 0 ≤ dotProduct ℓ₁ r)
    (hB₁ : IsFacetBasis R B ℓ₁) (hvan₂ : ∀ x ∈ B, dotProduct ℓ₂ x = 0) :
    rayZeroLocus R ℓ₁ = rayZeroLocus R ℓ₂ := by
  have hℓ₁_ne : ℓ₁ ≠ 0 := fun h0 => by
    rw [h0, zero_dotProduct] at hpos₁
    exact lt_irrefl (0 : K) hpos₁
  have _ := hr₁
  rcases exists_smul_of_isFacetBasis hℓ₁_ne hB₁ hvan₂ with ⟨c, rfl⟩
  have hc_pos : 0 < c := by
    rw [smul_dotProduct, smul_eq_mul] at hpos₂
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (hnonneg₁ r₂ hr₂)]
  ext r
  simp [rayZeroLocus, smul_dotProduct, smul_eq_mul, ne_of_gt hc_pos]

/-- Pure-data chart of `f + 2` codimension-one facets of a polyhedral cone in `ℚ^{d + 2}`. -/
@[scoped ext]
structure PolyhedralFacetFan (d f : ℕ) where
  /-- Finite set of generating rays `R ⊆ ℚ^{d + 2}` of the cone. -/
  rays : Finset (Fin (d + 2) → ℚ)
  /-- Supporting inward linear functional `ℓ_i ∈ ℚ^{d + 2}` of facet `i`. -/
  normal : Fin (f + 2) → Fin (d + 2) → ℚ
  /-- Distinguished `(d + 1)`-element linearly independent ray basis spanning facet `i`. -/
  facetBasis : Fin (f + 2) → Finset (Fin (d + 2) → ℚ)
  /-- Exterior ray `r_i ∈ R` on which `ℓ_i` takes a strictly positive value. -/
  apexRay : Fin (f + 2) → Fin (d + 2) → ℚ

/-- Geometric validity of a `PolyhedralFacetFan` with distinct facet ray-zero-loci. -/
def IsFacetFan {d f : ℕ} (F : PolyhedralFacetFan d f) : Prop :=
  (∀ i : Fin (f + 2), F.apexRay i ∈ F.rays ∧
    0 < dotProduct (F.normal i) (F.apexRay i) ∧ ∀ r ∈ F.rays, 0 ≤ dotProduct (F.normal i) r) ∧
  (∀ i : Fin (f + 2), IsFacetBasis F.rays (F.facetBasis i) (F.normal i)) ∧
  Function.Injective (fun i : Fin (f + 2) => rayZeroLocus F.rays (F.normal i))

/-- **Soulé's Lemma 6 (Rational Facet-Fan Form)**: `F.facetBasis` is injective and any valid
`PolyhedralFacetFan` in `ℚ^{d + 2}` has at most `C(F.rays.card, d + 1)` codimension-one facets. -/
theorem soule_facet_card_le {d f : ℕ} {F : PolyhedralFacetFan d f} (hF : IsFacetFan F) :
    Function.Injective F.facetBasis ∧ f + 2 ≤ Nat.choose F.rays.card (d + 1) := by
  have hinj : Function.Injective F.facetBasis := fun i j hij =>
    hF.2.2 (rayZeroLocus_eq_of_shared_basis (hF.1 i).1 (hF.1 i).2.1 (hF.1 j).1 (hF.1 j).2.1
      (hF.1 i).2.2 (hF.2.1 i) (hij ▸ (hF.2.1 j).2.2))
  have hcard : (Finset.univ : Finset (Fin (f + 2))).card ≤ (F.rays.powersetCard (d + 1)).card :=
    Finset.card_le_card_of_injOn F.facetBasis (fun i _ => (hF.2.1 i).1) hinj.injOn
  exact ⟨hinj, by simpa [Finset.card_powersetCard] using hcard⟩

/-- Every valid `PolyhedralFacetFan` in `ℚ^{d + 2}` has at least `d + 2` generating rays. -/
theorem dim_le_rays_card_of_isFacetFan {d f : ℕ} {F : PolyhedralFacetFan d f}
    (hF : IsFacetFan F) : d + 2 ≤ F.rays.card := by
  have hsubB := (Finset.mem_powersetCard.mp (hF.2.1 0).1).1
  have hcardB := (Finset.mem_powersetCard.mp (hF.2.1 0).1).2
  have hnot : F.apexRay 0 ∉ F.facetBasis 0 := fun hm => by
    linarith [(hF.2.1 0).2.2 (F.apexRay 0) hm, (hF.1 0).2.1]
  have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨(hF.1 0).1, hsubB⟩)
  rwa [Finset.card_insert_of_notMem hnot, hcardB] at hcard

/-- Predicate over any ordered field `K` (including `ℚ` and `ℝ`) that `Z ⊆ R` in `K^{d + 2}` is
the ray-zero-locus of a supporting facet hyperplane. -/
def IsSupportingFacet {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (R Z : Finset (Fin (d + 2) → K)) : Prop :=
  ∃ ℓ : Fin (d + 2) → K, (∃ r₀ ∈ R, 0 < dotProduct ℓ r₀ ∧ ∀ r ∈ R, 0 ≤ dotProduct ℓ r) ∧
    Z = rayZeroLocus R ℓ ∧ ∃ B : Finset (Fin (d + 2) → K), IsFacetBasis R B ℓ

/-- **Soulé's Lemma 6 (Ordered-Field Finset Form, Covering `ℚ` and `ℝ`)**: for any finite ray set
`R ⊆ K^{d + 2}`, any family `ℱ` of supporting facet zero-loci obeys `ℱ.card ≤ C(R.card, d + 1)`. -/
theorem soule_supporting_facet_card_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (R : Finset (Fin (d + 2) → K))
    (ℱ : Finset (Finset (Fin (d + 2) → K))) (hℱ : ∀ Z ∈ ℱ, IsSupportingFacet R Z) :
    ℱ.card ≤ Nat.choose R.card (d + 1) := by
  classical
  have hex : ∀ Z : ℱ, ∃ B : Finset (Fin (d + 2) → K), B ∈ R.powersetCard (d + 1) ∧
      ∃ ℓ : Fin (d + 2) → K, (∃ r₀ ∈ R, 0 < dotProduct ℓ r₀ ∧ ∀ r ∈ R, 0 ≤ dotProduct ℓ r) ∧
      Z.1 = rayZeroLocus R ℓ ∧ IsFacetBasis R B ℓ := fun Z =>
    let ⟨ℓ, hs, hZ, B, hB⟩ := hℱ Z.1 Z.2
    ⟨B, hB.1, ℓ, hs, hZ, hB⟩
  choose pickBasis hpick using hex
  have hinj : Function.Injective pickBasis := fun Z₁ Z₂ hBeq => by
    rcases (hpick Z₁).2 with ⟨ℓ₁, ⟨r₁, hr₁, hpos₁, hnn₁⟩, hZ₁, hB₁⟩
    rcases (hpick Z₂).2 with ⟨ℓ₂, ⟨r₂, hr₂, hpos₂, _⟩, hZ₂, hB₂⟩
    exact Subtype.ext (hZ₁.trans ((rayZeroLocus_eq_of_shared_basis hr₁ hpos₁ hr₂ hpos₂ hnn₁ hB₁
      (hBeq ▸ hB₂.2.2)).trans hZ₂.symm))
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ)
    (fun Z : ℱ => pickBasis Z) (fun Z _ => (hpick Z).1) hinj.injOn
  simpa [Finset.card_powersetCard] using hcard

/-- Division-free polynomial bound `C(v, m) * m! ≤ v^m` on binomial facet counts. -/
theorem choose_mul_factorial_le_pow (v m : ℕ) : Nat.choose v m * Nat.factorial m ≤ v ^ m := by
  induction m generalizing v with
  | zero => simp
  | succ k ih =>
    cases v with
    | zero => simp
    | succ u =>
      have hrec : Nat.choose (u + 1) (k + 1) * Nat.factorial (k + 1) =
          (u + 1) * (Nat.choose u k * Nat.factorial k) := by
        rw [Nat.factorial_succ, ← mul_assoc, ← Nat.add_one_mul_choose_eq, mul_assoc]
      rw [hrec, pow_succ']
      exact Nat.mul_le_mul_left (u + 1) (le_trans (ih u) (Nat.pow_le_pow_left (Nat.le_succ u) k))

/-- Ray-count monotonicity and factorial-polynomial bound for `PolyhedralFacetFan`. -/
theorem soule_facet_mono_and_poly_bound {d f v : ℕ} {F : PolyhedralFacetFan d f}
    (hF : IsFacetFan F) (hv : F.rays.card ≤ v) :
    f + 2 ≤ Nat.choose v (d + 1) ∧ (f + 2) * Nat.factorial (d + 1) ≤ F.rays.card ^ (d + 1) :=
  ⟨le_trans (soule_facet_card_le hF).2 (Nat.choose_mono (d + 1) hv),
    le_trans (Nat.mul_le_mul_right _ (soule_facet_card_le hF).2)
      (choose_mul_factorial_le_pow F.rays.card (d + 1))⟩

/-- Total face-lattice bound: any family `ℒ` of subsets `Z ⊆ R` has `ℒ.card ≤ 2 ^ R.card`. -/
theorem total_face_card_le_two_pow {α : Type*}
    (R : Finset α) (ℒ : Finset (Finset α)) (hℒ : ∀ Z ∈ ℒ, Z ⊆ R) : ℒ.card ≤ 2 ^ R.card :=
  (Finset.card_le_card fun Z hZ => Finset.mem_powerset.mpr (hℒ Z hZ)).trans_eq
    (Finset.card_powerset R)

/-- `i`-th symmetric `h`-vector entry `C(e + min(i, i.rev), min(i, i.rev))` at ray excess `e`. -/
def mcmullenHVec (d e : ℕ) (i : Fin (d + 2)) : ℕ :=
  Nat.choose (e + min (i : ℕ) (i.rev : ℕ)) (min (i : ℕ) (i.rev : ℕ))

/-- McMullen's cyclic-polytope upper-bound sum `U(d, e)` for `v = d + 2 + e` rays in `ℝ^{d + 2}`. -/
def mcmullenUpperBound (d e : ℕ) : ℕ := ∑ i : Fin (d + 2), mcmullenHVec d e i

/-- Dehn–Sommerville palindromic symmetry `h_{i.rev} = h_i` of McMullen's `h`-vector. -/
theorem mcmullenHVec_rev (d e : ℕ) (i : Fin (d + 2)) :
    mcmullenHVec d e i.rev = mcmullenHVec d e i := by
  have hrev : (i.rev.rev : ℕ) = (i : ℕ) := by
    simp [Fin.rev]
    omega
  simp only [mcmullenHVec, hrev, min_comm]

/-- At ray excess `e = 0` (`v = d + 2` rays), McMullen's bound equals `d + 2` (simplicial cone). -/
@[scoped simp]
theorem mcmullenUpperBound_simplicial (d : ℕ) : mcmullenUpperBound d 0 = d + 2 := by
  simp [mcmullenUpperBound, mcmullenHVec]

/-- Closed forms `U(1, e) = e + 3`, `U(2, e) = 2 * e + 4`, and `U(3, 1) = 9 < C(6, 4) = 15`. -/
theorem mcmullenUpperBound_low_dims (e : ℕ) :
    mcmullenUpperBound 1 e = e + 3 ∧ mcmullenUpperBound 2 e = 2 * e + 4 ∧
      mcmullenUpperBound 3 1 = 9 ∧ mcmullenUpperBound 3 1 < Nat.choose 6 4 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp [mcmullenUpperBound, mcmullenHVec, Fin.sum_univ_three, Fin.rev]
    omega
  · simp [mcmullenUpperBound, mcmullenHVec, Fin.sum_univ_four, Fin.rev]
    omega

/-- Monotonicity of `mcmullenUpperBound d e` in the ray excess `e`. -/
theorem mcmullenUpperBound_mono_excess (d : ℕ) {e₁ e₂ : ℕ} (he : e₁ ≤ e₂) :
    mcmullenUpperBound d e₁ ≤ mcmullenUpperBound d e₂ :=
  Finset.sum_le_sum fun _ _ => Nat.choose_mono _ (Nat.add_le_add_right he _)

private theorem hockey_stick_fin (d e : ℕ) :
    (∑ i : Fin (d + 2), Nat.choose (e + (i : ℕ)) (i : ℕ)) = Nat.choose (d + 2 + e) (d + 1) := by
  have hr : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), Nat.choose (e + k) k) =
      Nat.choose (e + m + 1) m := fun m => by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show e + (n + 1) = e + n + 1 by omega]
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (Nat.choose_succ_succ (e + n + 1) n).symm
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose (e + k) k) (d + 2), hr (d + 1)]
  congr 1
  omega

private theorem choose_add_mono (e : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Nat.choose (e + a) a ≤ Nat.choose (e + b) b := by
  rw [← Nat.choose_symm_add (a := e) (b := a), ← Nat.choose_symm_add (a := e) (b := b)]
  exact Nat.choose_mono e (Nat.add_le_add_left hab e)

/-- **Universal McMullen-to-Soulé Comparison**: `mcmullenUpperBound d e ≤ C(d + 2 + e, d + 1)`. -/
theorem mcmullenUpperBound_le_soule_choose (d e : ℕ) :
    mcmullenUpperBound d e ≤ Nat.choose (d + 2 + e) (d + 1) := by
  rw [← hockey_stick_fin d e]
  exact Finset.sum_le_sum fun i _ => choose_add_mono e (min_le_left (i : ℕ) (i.rev : ℕ))

/-- **Strict Sub-Binomial Refinement**: for `1 ≤ e`, McMullen's bound is strictly smaller than
Soulé's binomial bound `C(d + 2 + e, d + 1)`. -/
theorem mcmullenUpperBound_lt_soule_choose (d : ℕ) {e : ℕ} (he : 1 ≤ e) :
    mcmullenUpperBound d e < Nat.choose (d + 2 + e) (d + 1) := by
  rw [← hockey_stick_fin d e]
  refine Finset.sum_lt_sum (fun i _ => choose_add_mono e (min_le_left (i : ℕ) (i.rev : ℕ))) ?_
  let ilast : Fin (d + 2) := ⟨d + 1, by omega⟩
  refine ⟨ilast, Finset.mem_univ ilast, ?_⟩
  have hmcm : mcmullenHVec d e ilast = 1 := by simp [mcmullenHVec, ilast, Fin.rev]
  have hge := choose_add_mono e (a := 1) (b := (ilast : ℕ)) (by simp [ilast])
  rw [hmcm]
  have he1 : Nat.choose (e + 1) 1 = e + 1 := Nat.choose_one_right (e + 1)
  omega

/-! ## 3. Voronoi Perfect-Neighbor Graph, Diameter, and Soulé's Proposition 3 -/

/-- Pure-data Voronoi perfect-neighbor graph on `Fin (k + 2)` classes of perfect cones. -/
@[scoped ext]
structure PerfectNeighborGraph (k : ℕ) where
  /-- Facet-adjacent neighbor classes `neighbors u ⊆ Fin (k + 2)` of perfect cone class `u`. -/
  neighbors : Fin (k + 2) → Finset (Fin (k + 2))
  /-- Number of codimension-one facets `#ℱ(σ_u)` of perfect cone class `u`. -/
  facetCount : Fin (k + 2) → ℕ
  /-- Number of minimal-vector rays `v(σ_u)` generating perfect cone class `u`. -/
  rayCount : Fin (k + 2) → ℕ

/-- Degree `|neighbors u|` of vertex `u` in `G`. -/
def vertexDeg {k : ℕ} (G : PerfectNeighborGraph k) (u : Fin (k + 2)) : ℕ :=
  (G.neighbors u).card

/-- Maximum vertex degree `Δ(G) = max_u deg(u)` across `Fin (k + 2)`. -/
def maxVertexDeg {k : ℕ} (G : PerfectNeighborGraph k) : ℕ := Finset.univ.sup (vertexDeg G)

/-- Maximum minimal-vector ray count `v_max(G) = max_u rayCount(u)` across `Fin (k + 2)`. -/
def maxRayCount {k : ℕ} (G : PerfectNeighborGraph k) : ℕ := Finset.univ.sup G.rayCount

/-- Voronoi neighbor-graph axioms in ambient cone dimension `d + 2`: loopless, symmetric,
facet-bounded degree, and Soulé Lemma 6 facet bound per vertex. -/
def IsVoronoiNeighborGraph {k : ℕ} (d : ℕ) (G : PerfectNeighborGraph k) : Prop :=
  (∀ u : Fin (k + 2), u ∉ G.neighbors u) ∧
  (∀ u v : Fin (k + 2), v ∈ G.neighbors u ↔ u ∈ G.neighbors v) ∧
  (∀ u : Fin (k + 2), vertexDeg G u ≤ G.facetCount u) ∧
  ∀ u : Fin (k + 2), G.facetCount u ≤ Nat.choose (G.rayCount u) (d + 1)

/-- Vertex and maximum degree bounds `deg(u) ≤ C(maxRayCount G, d + 1)` and
`maxVertexDeg G ≤ C(maxRayCount G, d + 1)`. -/
theorem vertexDeg_and_maxVertexDeg_le_choose {k : ℕ} {d : ℕ} {G : PerfectNeighborGraph k}
    (hG : IsVoronoiNeighborGraph d G) (u : Fin (k + 2)) :
    vertexDeg G u ≤ Nat.choose (maxRayCount G) (d + 1) ∧
      maxVertexDeg G ≤ Nat.choose (maxRayCount G) (d + 1) := by
  have hv : ∀ w : Fin (k + 2), vertexDeg G w ≤ Nat.choose (maxRayCount G) (d + 1) := fun w =>
    le_trans (hG.2.2.1 w)
      (le_trans (hG.2.2.2 w) (Nat.choose_mono (d + 1) (Finset.le_sup (Finset.mem_univ w))))
  exact ⟨hv u, Finset.sup_le fun w _ => hv w⟩

/-- Closed walk ball `B_G(u, r) ⊆ Fin (k + 2)` of radius `r` around `u`. -/
def graphBall {k : ℕ} (G : PerfectNeighborGraph k) (u : Fin (k + 2)) : ℕ → Finset (Fin (k + 2))
  | 0 => {u}
  | r + 1 => graphBall G u r ∪ (graphBall G u r).biUnion G.neighbors

/-- Radius-zero ball is `{u}`. -/
@[scoped simp]
theorem graphBall_zero {k : ℕ} (G : PerfectNeighborGraph k) (u : Fin (k + 2)) :
    graphBall G u 0 = {u} := rfl

private theorem mem_ball_self {k : ℕ} (G : PerfectNeighborGraph k) (u : Fin (k + 2)) (r : ℕ) :
    u ∈ graphBall G u r := by
  induction r with
  | zero => simp [graphBall]
  | succ _ ih => exact Finset.mem_union_left _ ih

private theorem ball_mono {k : ℕ} (G : PerfectNeighborGraph k) (u : Fin (k + 2))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : graphBall G u r₁ ⊆ graphBall G u r₂ := by
  induction hr with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact fun _ hx => Finset.mem_union_left _ (ih hx)

private theorem ball_succ_insert {k : ℕ} (G : PerfectNeighborGraph k)
    (u : Fin (k + 2)) (r : ℕ) :
    graphBall G u (r + 1) = insert u ((graphBall G u r).biUnion G.neighbors) := by
  induction r with
  | zero =>
    ext x
    simp [graphBall]
  | succ t ih =>
    ext x
    change x ∈ graphBall G u (t + 1) ∪ (graphBall G u (t + 1)).biUnion G.neighbors ↔
      x ∈ insert u ((graphBall G u (t + 1)).biUnion G.neighbors)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion]
    refine ⟨?_, fun h => h.elim (fun hxu => Or.inl (hxu ▸ mem_ball_self G u (t + 1))) Or.inr⟩
    rintro (hx | hw)
    · rw [ih] at hx
      exact (Finset.mem_insert.mp hx).elim Or.inl fun hbi =>
        let ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hbi
        Or.inr ⟨z, Finset.mem_union_left _ hz, hxz⟩
    · exact Or.inr hw

private theorem ball_stabilized {k : ℕ} {G : PerfectNeighborGraph k} {u : Fin (k + 2)}
    {t : ℕ} (hstab : graphBall G u (t + 1) = graphBall G u t) (s : ℕ) :
    graphBall G u (t + s) = graphBall G u t := by
  induction s with
  | zero => simp
  | succ m ih =>
    have hstep : graphBall G u (t + (m + 1)) =
        graphBall G u (t + m) ∪ (graphBall G u (t + m)).biUnion G.neighbors := by
      rw [← Nat.add_assoc]
      rfl
    rw [hstep, ih]
    exact hstab

private theorem strict_ball_growth {k : ℕ} (G : PerfectNeighborGraph k) (u : Fin (k + 2))
    (hstrict : ∀ t ≤ k + 1, graphBall G u t ≠ graphBall G u (t + 1)) : False := by
  have hcard : ∀ t ≤ k + 2, t + 1 ≤ (graphBall G u t).card := by
    intro t ht
    induction t with
    | zero => simp [graphBall]
    | succ m ih =>
      have hssub : graphBall G u m ⊂ graphBall G u (m + 1) :=
        ssubset_of_subset_of_ne (fun _ hx => Finset.mem_union_left _ hx) (hstrict m (by omega))
      have hlt := Finset.card_lt_card hssub
      have hprev := ih (by omega)
      omega
  have hbig : k + 3 ≤ (graphBall G u (k + 2)).card := hcard (k + 2) le_rfl
  have hsmall : (graphBall G u (k + 2)).card ≤ k + 2 := by
    simpa using (Finset.card_le_univ (graphBall G u (k + 2)))
  omega

/-- **Walk-Ball Stabilization at `k + 1 = |V| - 1`**: `graphBall G u m ⊆ graphBall G u (k + 1)`. -/
theorem graphBall_stabilizes_at_pred_card {k : ℕ} (G : PerfectNeighborGraph k)
    (u : Fin (k + 2)) (m : ℕ) : graphBall G u m ⊆ graphBall G u (k + 1) := by
  rcases le_or_gt m (k + 1) with hm | hm
  · exact ball_mono G u hm
  · have hex : ∃ t ≤ k + 1, graphBall G u (t + 1) = graphBall G u t := by
      by_contra hall
      push Not at hall
      exact strict_ball_growth G u fun t ht => (hall t ht).symm
    rcases hex with ⟨t, ht, hstab⟩
    have hsplit : m = t + (m - t) := by omega
    rw [hsplit, ball_stabilized hstab (m - t)]
    exact ball_mono G u ht

/-- Predicate that `G` has radius at most `r` around base vertex `u` (`B_G(u, r) = V`). -/
def IsBoundedRadius {k : ℕ} (G : PerfectNeighborGraph k) (u : Fin (k + 2)) (r : ℕ) : Prop :=
  graphBall G u r = Finset.univ

/-- Graph connectivity: every ordered pair of vertices `(u, v)` is joined by a finite walk. -/
def IsConnectedGraph {k : ℕ} (G : PerfectNeighborGraph k) : Prop :=
  ∀ u v : Fin (k + 2), ∃ m : ℕ, v ∈ graphBall G u m

/-- **Spanning-Tree Diameter Bound**: connected graphs on `Fin (k + 2)` have radius `≤ k + 1`. -/
theorem isBoundedRadius_pred_card_of_isConnectedGraph {k : ℕ} {G : PerfectNeighborGraph k}
    (hconn : IsConnectedGraph G) (u : Fin (k + 2)) : IsBoundedRadius G u (k + 1) := by
  unfold IsBoundedRadius
  ext v
  simp only [Finset.mem_univ, iff_true]
  exact let ⟨m, hm⟩ := hconn u v
    graphBall_stabilizes_at_pred_card G u m hm

/-- Geometric Moore sum `∑_{t = 0}^r Δ^t` for a radius-`r` ball of maximum degree `Δ`. -/
def mooreSum (Δ r : ℕ) : ℕ := ∑ t ∈ Finset.range (r + 1), Δ ^ t

/-- **Moore Ball-Growth Bound**: `(graphBall G u r).card ≤ mooreSum (maxVertexDeg G) r`. -/
theorem graphBall_card_le_mooreSum {k : ℕ} (G : PerfectNeighborGraph k)
    (u : Fin (k + 2)) (r : ℕ) : (graphBall G u r).card ≤ mooreSum (maxVertexDeg G) r := by
  induction r with
  | zero => simp [graphBall, mooreSum]
  | succ t ih =>
    have hrec : mooreSum (maxVertexDeg G) (t + 1) =
        1 + mooreSum (maxVertexDeg G) t * maxVertexDeg G := by
      unfold mooreSum
      rw [Finset.sum_range_succ' (fun s => maxVertexDeg G ^ s) (t + 1)]
      simp [pow_succ, Finset.sum_mul, Nat.add_comm]
    rw [ball_succ_insert, hrec]
    have hins := Finset.card_insert_le u ((graphBall G u t).biUnion G.neighbors)
    have hbi : ((graphBall G u t).biUnion G.neighbors).card ≤
        (graphBall G u t).card * maxVertexDeg G := by
      calc
        ((graphBall G u t).biUnion G.neighbors).card
            ≤ ∑ w ∈ graphBall G u t, (G.neighbors w).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ graphBall G u t, maxVertexDeg G :=
          Finset.sum_le_sum fun w _ => Finset.le_sup (f := vertexDeg G) (Finset.mem_univ w)
        _ = (graphBall G u t).card * maxVertexDeg G := by simp
    have hmul := Nat.mul_le_mul_right (maxVertexDeg G) ih
    omega

/-- **Global Moore Vertex Cap**: if `IsBoundedRadius G u r`, then
`k + 2 ≤ mooreSum (maxVertexDeg G) r`. -/
theorem vertex_card_le_mooreSum_of_isBoundedRadius {k : ℕ} {G : PerfectNeighborGraph k}
    {u : Fin (k + 2)} {r : ℕ} (hrad : IsBoundedRadius G u r) :
    k + 2 ≤ mooreSum (maxVertexDeg G) r := by
  have hball := graphBall_card_le_mooreSum G u r
  rw [hrad] at hball
  simpa using hball

/-- Total facet-incidence count `∑_u facetCount(u)` across all perfect cone classes. -/
def totalFacetIncidences {k : ℕ} (G : PerfectNeighborGraph k) : ℕ :=
  ∑ u : Fin (k + 2), G.facetCount u

/-- Total upper face-lattice load `∑_u 2^{rayCount(u)}` across all perfect cone classes. -/
def totalCellularFaces {k : ℕ} (G : PerfectNeighborGraph k) : ℕ :=
  ∑ u : Fin (k + 2), 2 ^ G.rayCount u

/-- **Soulé's Proposition 3(a) (Top-Dimensional Perfect Cell Bound)**: in ambient Hermitian cone
dimension `d + 2 = hermitianConeDim n r₁ r₂` at radius `r` and ray cap `vmax`,
`k + 2 ≤ ∑_{t = 0}^r C(vmax, d + 1)^t`. -/
theorem soule_prop3_perfect_cone_cap {n r₁ r₂ d k vmax r : ℕ}
    (hdim : d + 2 = hermitianConeDim n r₁ r₂) {G : PerfectNeighborGraph k}
    (hG : IsVoronoiNeighborGraph d G) {u₀ : Fin (k + 2)} (hrad : IsBoundedRadius G u₀ r)
    (hvmax : ∀ u : Fin (k + 2), G.rayCount u ≤ vmax) :
    k + 2 ≤ mooreSum (Nat.choose vmax (d + 1)) r ∧ d + 2 = hermitianConeDim n r₁ r₂ := by
  have hdeg : maxVertexDeg G ≤ Nat.choose vmax (d + 1) :=
    le_trans (vertexDeg_and_maxVertexDeg_le_choose hG 0).2
      (Nat.choose_mono (d + 1) (Finset.sup_le fun u _ => hvmax u))
  exact ⟨le_trans (vertex_card_le_mooreSum_of_isBoundedRadius hrad)
    (Finset.sum_le_sum fun t _ => Nat.pow_le_pow_left hdeg t), hdim⟩

/-- **Soulé's Proposition 3(b) (Facet Incidence and Total Cellular Face Caps)**: bounds both
`totalFacetIncidences G` and `totalCellularFaces G` via `vmax`, `d`, and `r`. -/
theorem soule_prop3_incidence_and_face_caps {n r₁ r₂ d k vmax r : ℕ}
    (hdim : d + 2 = hermitianConeDim n r₁ r₂) {G : PerfectNeighborGraph k}
    (hG : IsVoronoiNeighborGraph d G) {u₀ : Fin (k + 2)} (hrad : IsBoundedRadius G u₀ r)
    (hvmax : ∀ u : Fin (k + 2), G.rayCount u ≤ vmax) :
    totalFacetIncidences G ≤
        Nat.choose vmax (d + 1) * mooreSum (Nat.choose vmax (d + 1)) r ∧
      totalCellularFaces G ≤ 2 ^ vmax * mooreSum (Nat.choose vmax (d + 1)) r := by
  have hvert := (soule_prop3_perfect_cone_cap hdim hG hrad hvmax).1
  have hinc : totalFacetIncidences G ≤ (k + 2) * Nat.choose vmax (d + 1) :=
    (Finset.sum_le_sum fun u _ => le_trans (hG.2.2.2 u)
      (Nat.choose_mono (d + 1) (hvmax u))).trans_eq (by simp)
  have hface : totalCellularFaces G ≤ (k + 2) * 2 ^ vmax :=
    (Finset.sum_le_sum fun u _ => Nat.pow_le_pow_right (by decide) (hvmax u)).trans_eq (by simp)
  exact ⟨hinc.trans ((Nat.mul_le_mul_right _ hvert).trans_eq (Nat.mul_comm _ _)),
    hface.trans ((Nat.mul_le_mul_right _ hvert).trans_eq (Nat.mul_comm _ _))⟩

/-- **Connected Voronoi Spine Bound**: on any connected Voronoi neighbor graph `G`, total cellular
faces are bounded at spanning-tree diameter `r = k + 1`. -/
theorem soule_prop3_connected_diameter_cap {n r₁ r₂ d k vmax : ℕ}
    (hdim : d + 2 = hermitianConeDim n r₁ r₂) {G : PerfectNeighborGraph k}
    (hG : IsVoronoiNeighborGraph d G) (hconn : IsConnectedGraph G)
    (hvmax : ∀ u : Fin (k + 2), G.rayCount u ≤ vmax) :
    totalCellularFaces G ≤ 2 ^ vmax * mooreSum (Nat.choose vmax (d + 1)) (k + 1) :=
  (soule_prop3_incidence_and_face_caps hdim hG
    (isBoundedRadius_pred_card_of_isConnectedGraph hconn 0) hvmax).2

/-- **Combined Minkowski–Thunder–Soulé Explicit Cell Cap** under the kissing bound
`rayCount u ≤ 3 ^ realLatticeDim n r₁ r₂`. -/
theorem soule_thunder_combined_cell_cap {n r₁ r₂ d k r : ℕ}
    (hdim : d + 2 = hermitianConeDim n r₁ r₂) {G : PerfectNeighborGraph k}
    (hG : IsVoronoiNeighborGraph d G) {u₀ : Fin (k + 2)} (hrad : IsBoundedRadius G u₀ r)
    (hkiss : ∀ u : Fin (k + 2), G.rayCount u ≤ 3 ^ realLatticeDim n r₁ r₂) :
    k + 2 ≤ mooreSum (Nat.choose (3 ^ realLatticeDim n r₁ r₂) (d + 1)) r ∧
      totalCellularFaces G ≤
        2 ^ (3 ^ realLatticeDim n r₁ r₂) *
          mooreSum (Nat.choose (3 ^ realLatticeDim n r₁ r₂) (d + 1)) r :=
  ⟨(soule_prop3_perfect_cone_cap hdim hG hrad hkiss).1,
    (soule_prop3_incidence_and_face_caps hdim hG hrad hkiss).2⟩

/-! ## 4. Closed Ground Realizations and Three Sharpness Obstructions -/

private theorem sum_fin02 {R : Type*} [AddCommMonoid R] (f : Fin (0 + 2) → R) :
    (∑ i : Fin (0 + 2), f i) = f 0 + f 1 := Fin.sum_univ_two f

private theorem sum_fin12 {R : Type*} [AddCommMonoid R] (f : Fin (1 + 2) → R) :
    (∑ i : Fin (1 + 2), f i) = f 0 + f 1 + f 2 := Fin.sum_univ_three f

private theorem mem_sgl {α : Type*} {a : α} {P : α → Prop} :
    (∀ x ∈ ({a} : Finset α), P x) ↔ P a := by simp

private theorem mat2_ext {R : Type*} {A B : Matrix (Fin (0 + 2)) (Fin (0 + 2)) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem isSymm_mat2 {a b c : ℚ} : (Matrix.of ![![a, b], ![b, c]]).IsSymm :=
  mat2_ext rfl rfl rfl rfl

/-- Minimal-vector representatives `{(1, 0), (0, 1), (1, -1)}` of Voronoi's `A_2` lattice. -/
def a2RaySet : Finset (Fin 2 → ℚ) := {![1, 0], ![0, 1], ![1, -1]}

/-- Gram matrix `[[2, 1], [1, 2]]` of Voronoi's `A_2` perfect binary quadratic form. -/
def a2GramMatrix : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![1, 2]]

/-- `a2GramMatrix` is symmetric, achieves minimum `2` on `a2RaySet`, and `![1, 0]` generates a
ray in `InProjCone a2RaySet`. -/
theorem a2GramMatrix_isSymm_and_min :
    a2GramMatrix.IsSymm ∧ (∀ x ∈ a2RaySet, quadEval a2GramMatrix x = 2) ∧
      InProjCone a2RaySet (rankOneProj ![1, 0]) :=
  ⟨isSymm_mat2,
    by norm_num [a2RaySet, Finset.forall_mem_insert, mem_sgl,
      quadEval, a2GramMatrix, sum_fin02, Matrix.of_apply],
    rankOneProj_mem_inProjCone (by simp [a2RaySet])⟩

/-- Voronoi perfection of `a2RaySet` in `Sym_2(ℚ)`. -/
theorem a2RaySet_isPerfectFamily : IsPerfectFamily a2RaySet := by
  intro H hH horth
  have h1 := (trace_mul_rankOneProj H ![1, 0]).symm.trans (horth ![1, 0] (by simp [a2RaySet]))
  have h2 := (trace_mul_rankOneProj H ![0, 1]).symm.trans (horth ![0, 1] (by simp [a2RaySet]))
  have h3 := (trace_mul_rankOneProj H ![1, -1]).symm.trans (horth ![1, -1] (by simp [a2RaySet]))
  unfold quadEval at h1 h2 h3
  norm_num [sum_fin02] at h1 h2 h3
  have hsym : H 1 0 = H 0 1 := hH.apply 0 1
  have h01 : H 0 1 = 0 := by linarith
  exact mat2_ext h1 h01 (hsym.trans h01) h2

/-- Full `6`-element integer minimal shell `{±(1, 0), ±(0, 1), ±(1, -1)}` of `a2GramMatrix`. -/
def a2IntMinimalSet : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, -1], ![-1, 1]}

/-- `a2IntMinimalSet` forms a minimal integer lattice shell for `a2GramMatrix` with minimum `2`. -/
theorem a2IntMinimalSet_isMinimalIntFamily :
    IsMinimalIntFamily a2GramMatrix 2 a2IntMinimalSet := by
  refine ⟨by norm_num, fun y => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · have hval : quadEval a2GramMatrix y = (2 * y 0 + y 1) ^ 2 / 2 + 3 * (y 1) ^ 2 / 2 := by
      unfold quadEval a2GramMatrix
      simp only [sum_fin02, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hval]
    positivity
  · have hval_int : quadEval a2GramMatrix (intRayCast z) =
        (((z 0 + z 1) ^ 2 + z 0 ^ 2 + z 1 ^ 2 : ℤ) : ℚ) := by
      unfold quadEval a2GramMatrix intRayCast
      simp only [sum_fin02, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    rw [hval_int]
    let s : ℤ := (z 0 + z 1) ^ 2 + z 0 ^ 2 + z 1 ^ 2
    have heven : s = 2 * (z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2) := by ring
    have hpos : 1 ≤ s := by
      change 1 ≤ (z 0 + z 1) ^ 2 + z 0 ^ 2 + z 1 ^ 2
      rcases Function.ne_iff.mp hz with ⟨i, hi⟩
      fin_cases i
      · dsimp at hi
        nlinarith [Int.one_le_abs hi, sq_abs (z 0), sq_nonneg (z 1), sq_nonneg (z 0 + z 1)]
      · dsimp at hi
        nlinarith [Int.one_le_abs hi, sq_abs (z 1), sq_nonneg (z 0), sq_nonneg (z 0 + z 1)]
    have h2 : (2 : ℤ) ≤ s := by omega
    exact_mod_cast h2
  · have hall : ∀ w ∈ a2IntMinimalSet, quadEval a2GramMatrix (intRayCast w) = 2 := by
      norm_num [a2IntMinimalSet, Finset.forall_mem_insert, mem_sgl,
        quadEval, a2GramMatrix, intRayCast, sum_fin02, Matrix.of_apply]
    have hqx : quadEval a2GramMatrix (intRayCast x) = 2 := hall x hx
    refine ⟨fun h0 => ?_, hqx⟩
    rw [h0, intRayCast_zero] at hqx
    norm_num [quadEval] at hqx

/-- Six positive minimal-vector representatives of Voronoi's rank-`3` `A_3` root lattice. -/
def a3RaySet : Finset (Fin 3 → ℚ) :=
  {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, -1, 0], ![0, 1, -1], ![1, 0, -1]}

private theorem mat3_symm_zero {H : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℚ} (hH : H.IsSymm)
    (h00 : H 0 0 = 0) (h11 : H 1 1 = 0) (h22 : H 2 2 = 0)
    (h01 : H 0 1 = 0) (h12 : H 1 2 = 0) (h02 : H 0 2 = 0) : H = 0 := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact (hH.apply 0 1).trans h01
    · exact h11
    · exact h12
  · fin_cases j
    · exact (hH.apply 0 2).trans h02
    · exact (hH.apply 1 2).trans h12
    · exact h22

/-- Voronoi perfection of `a3RaySet` in `Sym_3(ℚ)` (`n = 1`, rank `3`). -/
theorem a3RaySet_isPerfectFamily : IsPerfectFamily a3RaySet := by
  intro H hH horth
  have hq : ∀ x ∈ a3RaySet, quadEval H x = 0 :=
    fun x hx => (trace_mul_rankOneProj H x).symm.trans (horth x hx)
  rw [a3RaySet, Finset.forall_mem_insert, Finset.forall_mem_insert, Finset.forall_mem_insert,
    Finset.forall_mem_insert, Finset.forall_mem_insert, mem_sgl] at hq
  rcases hq with ⟨he0, he1, he2, hr01, hr12, hr02⟩
  unfold quadEval at he0 he1 he2 hr01 hr12 hr02
  norm_num [sum_fin12] at he0 he1 he2 hr01 hr12 hr02
  exact mat3_symm_zero hH he0 he1 he2 (by linarith [hH.apply 0 1])
    (by linarith [hH.apply 1 2]) (by linarith [hH.apply 0 2])

private theorem finset_linIndep {K : Type*} [Field K] {d : ℕ} {B : Finset (Fin (d + 2) → K)}
    (h : ∀ g : (Fin (d + 2) → K) → K, (∑ x ∈ B, g x • x) = 0 → ∀ x ∈ B, g x = 0) :
    LinearIndependent K (fun x : B => (x : Fin (d + 2) → K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  let g : (Fin (d + 2) → K) → K := fun v => if hv : v ∈ B then f ⟨v, hv⟩ else 0
  have hsum : (∑ v ∈ B, g v • v) = 0 := by
    rw [← Finset.sum_attach B]
    have hattach : (∑ y ∈ B.attach, g y.1 • y.1) = ∑ y : B, f y • (y : Fin (d + 2) → K) := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun y _ => by simp [g, y.2]
    exact hattach.trans hf
  simpa [g, x.2] using h g hsum x.1 x.2

private theorem pair_facetBasis {K : Type*} [Field K] [DecidableEq K]
    {R : Finset (Fin (1 + 2) → K)} {u w ℓ : Fin (1 + 2) → K}
    (hu : u ∈ R) (hw : w ∈ R) (i j : Fin (1 + 2))
    (hd : u i * w j ≠ u j * w i ∧ dotProduct ℓ u = 0 ∧ dotProduct ℓ w = 0) :
    IsFacetBasis R {u, w} ℓ := by
  have hne : u ≠ w := fun heq => hd.1 (by rw [heq, mul_comm])
  refine ⟨Finset.mem_powersetCard.mpr ⟨fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hu) fun hx' =>
      Finset.mem_singleton.mp hx' ▸ hw, Finset.card_pair hne⟩, ?_, fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hd.2.1) fun hx' =>
      Finset.mem_singleton.mp hx' ▸ hd.2.2⟩
  apply finset_linIndep
  intro g hsum x hx
  rw [Finset.sum_pair hne] at hsum
  have hci := congr_fun hsum i
  have hcj := congr_fun hsum j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci hcj
  have hgu : g u * (u i * w j - u j * w i) = 0 := by linear_combination w j * hci - w i * hcj
  have hgw : g w * (u i * w j - u j * w i) = 0 := by linear_combination u i * hcj - u j * hci
  have hsub_ne : u i * w j - u j * w i ≠ 0 := sub_ne_zero.mpr hd.1
  exact (Finset.mem_insert.mp hx).elim
    (fun h => h ▸ (mul_eq_zero.mp hgu).resolve_right hsub_ne) fun hx' =>
    Finset.mem_singleton.mp hx' ▸ (mul_eq_zero.mp hgw).resolve_right hsub_ne

private theorem rayZero_ne {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    {R : Finset (Fin (d + 2) → K)} {ℓ₁ ℓ₂ r : Fin (d + 2) → K}
    (hr : r ∈ R) (hd : dotProduct ℓ₁ r = 0 ∧ dotProduct ℓ₂ r ≠ 0) :
    rayZeroLocus R ℓ₁ ≠ rayZeroLocus R ℓ₂ := by
  intro heq
  have hm : r ∈ rayZeroLocus R ℓ₁ := Finset.mem_filter.mpr ⟨hr, hd.1⟩
  rw [heq] at hm
  exact hd.2 (Finset.mem_filter.mp hm).2

private theorem inj_of_lt {n : ℕ} {α : Type*} {f : Fin n → α}
    (h : ∀ i j : Fin n, i < j → f i ≠ f j) : Function.Injective f := fun i j heq => by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (h i j hij)
  · rfl
  · exact absurd heq.symm (h j i hji)

/-- Ground Producer 1 for `PolyhedralFacetFan`: Voronoi's `3`-ray `A_2` cone (`d = 1`, `f = 1`). -/
def voronoiA2Cone : PolyhedralFacetFan 1 1 where
  rays := {![1, 0, 0], ![0, 0, 1], ![1, -1, 1]}
  normal := ![![1, 1, 0], ![0, 1, 1], ![0, -1, 0]]
  facetBasis := ![{![0, 0, 1], ![1, -1, 1]}, {![1, 0, 0], ![1, -1, 1]}, {![1, 0, 0], ![0, 0, 1]}]
  apexRay := ![![1, 0, 0], ![0, 0, 1], ![1, -1, 1]]

/-- Companion `0`-binder field audit for `voronoiA2Cone` exercising all four fields. -/
theorem voronoiA2Cone_fields :
    voronoiA2Cone.rays.card = 3 ∧ voronoiA2Cone.normal 0 0 = 1 ∧
      (voronoiA2Cone.facetBasis 0).card = 2 ∧ voronoiA2Cone.apexRay 2 1 = -1 := by decide

private theorem fan_sep_ok {f : ℕ} {F : PolyhedralFacetFan 1 f} {i : Fin (f + 2)}
    (ha : F.apexRay i ∈ F.rays)
    (hp : 0 < dotProduct (F.normal i) (F.apexRay i) ∧
      ∀ r ∈ F.rays, 0 ≤ dotProduct (F.normal i) r) :
    F.apexRay i ∈ F.rays ∧ 0 < dotProduct (F.normal i) (F.apexRay i) ∧
      ∀ r ∈ F.rays, 0 ≤ dotProduct (F.normal i) r := ⟨ha, hp.1, hp.2⟩

/-- `voronoiA2Cone` is a valid `IsFacetFan` in `ℚ^3`. -/
theorem voronoiA2Cone_isFacetFan : IsFacetFan voronoiA2Cone := by
  refine ⟨fun i => ?_, fun i => ?_, inj_of_lt fun i j hij => ?_⟩
  · fin_cases i
    · exact fan_sep_ok (by simp [voronoiA2Cone])
        (by norm_num [voronoiA2Cone, Finset.forall_mem_insert, mem_sgl, dotProduct, sum_fin12])
    · exact fan_sep_ok (by simp [voronoiA2Cone])
        (by norm_num [voronoiA2Cone, Finset.forall_mem_insert, mem_sgl, dotProduct, sum_fin12])
    · exact fan_sep_ok (by simp [voronoiA2Cone])
        (by norm_num [voronoiA2Cone, Finset.forall_mem_insert, mem_sgl, dotProduct, sum_fin12])
  · dsimp only [voronoiA2Cone]
    fin_cases i
    · exact pair_facetBasis (by simp) (by simp) 1 2 (by norm_num [dotProduct, sum_fin12])
    · exact pair_facetBasis (by simp) (by simp) 0 1 (by norm_num [dotProduct, sum_fin12])
    · exact pair_facetBasis (by simp) (by simp) 0 2 (by norm_num [dotProduct, sum_fin12])
  · dsimp only [voronoiA2Cone]
    fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact rayZero_ne (r := ![0, 0, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
      · exact rayZero_ne (r := ![1, -1, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
      · exact rayZero_ne (r := ![1, -1, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
    · exact absurd hij (Nat.not_lt_of_ge (Fin.le_last j))

/-- Concrete `0`-binder producers for `rayZeroLocus`, `IsFacetBasis`, and `IsSupportingFacet`. -/
theorem voronoiA2Cone_supporting_facet_zero :
    ![0, 0, 1] ∈ rayZeroLocus voronoiA2Cone.rays (voronoiA2Cone.normal 0) ∧
      IsFacetBasis voronoiA2Cone.rays (voronoiA2Cone.facetBasis 0) (voronoiA2Cone.normal 0) ∧
      IsSupportingFacet voronoiA2Cone.rays
        (rayZeroLocus voronoiA2Cone.rays (voronoiA2Cone.normal 0)) := by
  have hfan := voronoiA2Cone_isFacetFan
  exact ⟨Finset.mem_filter.mpr
    ⟨by simp [voronoiA2Cone], by norm_num [voronoiA2Cone, dotProduct, sum_fin12]⟩,
    hfan.2.1 0, voronoiA2Cone.normal 0, ⟨voronoiA2Cone.apexRay 0, (hfan.1 0).1,
      (hfan.1 0).2.1, (hfan.1 0).2.2⟩, rfl, voronoiA2Cone.facetBasis 0, hfan.2.1 0⟩

/-- Ground Producer 2 for `PolyhedralFacetFan`: `4`-ray square-pyramid cone (`d = 1`, `f = 2`). -/
def squarePyramidCone : PolyhedralFacetFan 1 2 where
  rays := {![2, 0, 1], ![0, 2, 1], ![-2, 0, 1], ![0, -2, 1]}
  normal := ![![-1, -1, 2], ![1, -1, 2], ![1, 1, 2], ![-1, 1, 2]]
  facetBasis := ![{![2, 0, 1], ![0, 2, 1]}, {![0, 2, 1], ![-2, 0, 1]},
    {![-2, 0, 1], ![0, -2, 1]}, {![0, -2, 1], ![2, 0, 1]}]
  apexRay := ![![-2, 0, 1], ![0, -2, 1], ![2, 0, 1], ![0, 2, 1]]

/-- Companion `0`-binder field audit for `squarePyramidCone` exercising all four fields. -/
theorem squarePyramidCone_fields :
    squarePyramidCone.rays.card = 4 ∧ squarePyramidCone.normal 2 0 = 1 ∧
      (squarePyramidCone.facetBasis 1).card = 2 ∧ squarePyramidCone.apexRay 0 0 = -2 := by decide

/-- `squarePyramidCone` is a valid `IsFacetFan` in `ℚ^3`. -/
theorem squarePyramidCone_isFacetFan : IsFacetFan squarePyramidCone := by
  refine ⟨fun i => ?_, fun i => ?_, inj_of_lt fun i j hij => ?_⟩
  · fin_cases i
    · exact fan_sep_ok (by simp [squarePyramidCone])
        (by norm_num [squarePyramidCone, Finset.forall_mem_insert, mem_sgl, dotProduct, sum_fin12])
    · exact fan_sep_ok (by simp [squarePyramidCone])
        (by norm_num [squarePyramidCone, Finset.forall_mem_insert, mem_sgl, dotProduct, sum_fin12])
    · exact fan_sep_ok (by simp [squarePyramidCone])
        (by norm_num [squarePyramidCone, Finset.forall_mem_insert, mem_sgl, dotProduct, sum_fin12])
    · exact fan_sep_ok (by simp [squarePyramidCone])
        (by norm_num [squarePyramidCone, Finset.forall_mem_insert, mem_sgl, dotProduct, sum_fin12])
  · dsimp only [squarePyramidCone]
    fin_cases i
    · exact pair_facetBasis (by simp) (by simp) 0 1 (by norm_num [dotProduct, sum_fin12])
    · exact pair_facetBasis (by simp) (by simp) 0 1 (by norm_num [dotProduct, sum_fin12])
    · exact pair_facetBasis (by simp) (by simp) 0 1 (by norm_num [dotProduct, sum_fin12])
    · exact pair_facetBasis (by simp) (by simp) 0 1 (by norm_num [dotProduct, sum_fin12])
  · dsimp only [squarePyramidCone]
    fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact rayZero_ne (r := ![2, 0, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
      · exact rayZero_ne (r := ![2, 0, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
      · exact rayZero_ne (r := ![0, 2, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
      · exact rayZero_ne (r := ![0, 2, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
      · exact rayZero_ne (r := ![0, 2, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
      · exact rayZero_ne (r := ![-2, 0, 1]) (by simp) (by norm_num [dotProduct, sum_fin12])
    · exact absurd hij (Nat.not_lt_of_ge (Fin.le_last j))

/-- Ground Producer 1 for `PerfectNeighborGraph`: connected `2`-vertex graph (`k = 0`, `d = 2`). -/
def binaryNeighborGraph : PerfectNeighborGraph 0 where
  neighbors := ![{1}, {0}]
  facetCount := ![4, 6]
  rayCount := ![4, 5]

/-- Companion `0`-binder field audit for `binaryNeighborGraph` exercising all three fields. -/
theorem binaryNeighborGraph_fields :
    binaryNeighborGraph.neighbors 0 = {1} ∧ binaryNeighborGraph.facetCount 1 = 6 ∧
      binaryNeighborGraph.rayCount 1 = 5 ∧ totalFacetIncidences binaryNeighborGraph = 10 := by
  decide

/-- `binaryNeighborGraph` satisfies `IsVoronoiNeighborGraph 2`, `IsBoundedRadius`, and
`IsConnectedGraph`. -/
theorem binaryNeighborGraph_valid_connected :
    IsVoronoiNeighborGraph 2 binaryNeighborGraph ∧
      IsBoundedRadius binaryNeighborGraph 0 1 ∧ IsConnectedGraph binaryNeighborGraph := by
  have hall : ∀ u v : Fin (0 + 2), v ∈ graphBall binaryNeighborGraph u 1 := by decide
  refine ⟨?_, ?_, fun u v => ⟨1, hall u v⟩⟩
  · unfold IsVoronoiNeighborGraph vertexDeg
    decide
  · unfold IsBoundedRadius
    decide

/-- Ground Producer 2 for `PerfectNeighborGraph`: connected `3`-vertex chain (`k = 1`, `d = 2`). -/
def ternaryChainGraph : PerfectNeighborGraph 1 where
  neighbors := ![{1}, {0, 2}, {1}]
  facetCount := ![4, 6, 8]
  rayCount := ![4, 5, 6]

/-- Companion `0`-binder field audit for `ternaryChainGraph` exercising all three fields. -/
theorem ternaryChainGraph_fields :
    ternaryChainGraph.neighbors 1 = {0, 2} ∧ maxVertexDeg ternaryChainGraph = 2 ∧
      maxRayCount ternaryChainGraph = 6 ∧ totalCellularFaces ternaryChainGraph = 112 := by decide

/-- `ternaryChainGraph` obeys `IsVoronoiNeighborGraph 2`, `IsBoundedRadius`, and connectivity. -/
theorem ternaryChainGraph_valid_connected :
    IsVoronoiNeighborGraph 2 ternaryChainGraph ∧
      IsBoundedRadius ternaryChainGraph 1 1 ∧ IsConnectedGraph ternaryChainGraph := by
  have hall : ∀ u v : Fin (1 + 2), v ∈ graphBall ternaryChainGraph u 2 := by decide
  refine ⟨?_, ?_, fun u v => ⟨2, hall u v⟩⟩
  · unfold IsVoronoiNeighborGraph vertexDeg
    decide
  · unfold IsBoundedRadius
    decide

/-- **Sharpness Obstruction 1**: coordinate rays `{(1, 0), (0, 1)}` failing Voronoi perfection. -/
def deficientCoordRays : Finset (Fin 2 → ℚ) := {![1, 0], ![0, 1]}

/-- Nonzero symmetric off-diagonal matrix `[[0, 1], [1, 0]]` orthogonal to `deficientCoordRays`. -/
def offDiagSymmMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 0]]

/-- Diagonal symmetric form `[[2, 0], [0, 2]]` taking value `2` on `deficientCoordRays`. -/
def diagTwoForm : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 0], ![0, 2]]

/-- Perturbed symmetric form `[[2, 1], [1, 2]]` also taking value `2` on `deficientCoordRays`. -/
def perturbedTwoForm : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![1, 2]]

/-- `offDiagSymmMat` is symmetric, nonzero at `(0, 1)`, and orthogonal to `deficientCoordRays`. -/
theorem offDiagSymmMat_isSymm_and_orthogonal :
    offDiagSymmMat.IsSymm ∧ offDiagSymmMat 0 1 = 1 ∧
      (∀ x ∈ deficientCoordRays, Matrix.trace (offDiagSymmMat * rankOneProj x) = 0) := by
  have hq : ∀ x ∈ deficientCoordRays, quadEval offDiagSymmMat x = 0 := by
    norm_num [deficientCoordRays, Finset.forall_mem_insert, mem_sgl,
      quadEval, offDiagSymmMat, sum_fin02, Matrix.of_apply]
  exact ⟨isSymm_mat2, rfl, fun x hx => (trace_mul_rankOneProj offDiagSymmMat x).trans (hq x hx)⟩

/-- `deficientCoordRays` fails Voronoi perfection (`¬ IsPerfectFamily deficientCoordRays`). -/
theorem not_isPerfectFamily_deficientCoordRays : ¬ IsPerfectFamily deficientCoordRays := by
  intro hperf
  rcases offDiagSymmMat_isSymm_and_orthogonal with ⟨hsym, h01, horth⟩
  rw [hperf offDiagSymmMat hsym horth] at h01
  norm_num at h01

/-- Voronoi uniqueness fails without perfection: `diagTwoForm ≠ perturbedTwoForm` agree on rays. -/
theorem deficientCoordRays_nonunique_forms :
    diagTwoForm.IsSymm ∧ perturbedTwoForm.IsSymm ∧
      (∀ x ∈ deficientCoordRays, quadEval diagTwoForm x = 2 ∧ quadEval perturbedTwoForm x = 2) ∧
      diagTwoForm ≠ perturbedTwoForm :=
  ⟨isSymm_mat2, isSymm_mat2,
    by norm_num [deficientCoordRays, Finset.forall_mem_insert, mem_sgl,
      quadEval, diagTwoForm, perturbedTwoForm, sum_fin02, Matrix.of_apply],
    fun heq => by
      have h01 := congr_fun (congr_fun heq 0) 1
      norm_num [diagTwoForm, perturbedTwoForm, Matrix.of_apply] at h01⟩

/-- **Sharpness Obstruction 2a (Simplicial Tightness)**: `voronoiA2Cone` achieves `3 = C(3, 2)`. -/
theorem soule_lemma6_tight_voronoiA2Cone :
    IsFacetFan voronoiA2Cone ∧ voronoiA2Cone.rays.card = 3 ∧
      1 + 2 = Nat.choose voronoiA2Cone.rays.card (1 + 1) := by
  refine ⟨voronoiA2Cone_isFacetFan, voronoiA2Cone_fields.1, ?_⟩
  rw [voronoiA2Cone_fields.1]
  decide

/-- **Sharpness Obstruction 2b (Non-Simplicial Slack)**: `squarePyramidCone` has `4 < C(4, 2) = 6`
while saturating McMullen's `U(1, 1) = 4`. -/
theorem soule_lemma6_strict_squarePyramidCone :
    IsFacetFan squarePyramidCone ∧ 2 + 2 < Nat.choose squarePyramidCone.rays.card (1 + 1) ∧
      2 + 2 = mcmullenUpperBound 1 1 := by
  refine ⟨squarePyramidCone_isFacetFan, ?_, by decide⟩
  rw [squarePyramidCone_fields.1]
  decide

/-- Ground Producer 3 for `PerfectNeighborGraph` and **Sharpness Obstruction 3**: disconnected
`3`-vertex Voronoi graph (`k = 1`) with edge `{0, 1}` and isolated vertex `2`. -/
def disconnectedThreeGraph : PerfectNeighborGraph 1 where
  neighbors := ![{1}, {0}, ∅]
  facetCount := ![4, 6, 8]
  rayCount := ![4, 5, 6]

/-- `disconnectedThreeGraph` obeys `IsVoronoiNeighborGraph 2` with maximum degree `1`. -/
theorem disconnectedThreeGraph_isVoronoi :
    IsVoronoiNeighborGraph 2 disconnectedThreeGraph ∧
      maxVertexDeg disconnectedThreeGraph = 1 ∧ disconnectedThreeGraph.neighbors 2 = ∅ := by
  refine ⟨?_, by decide, by decide⟩
  unfold IsVoronoiNeighborGraph vertexDeg
  decide

/-- Connectivity fails on `disconnectedThreeGraph`, and no finite radius around `0` covers `2`. -/
theorem not_connected_and_unbounded_radius_disconnectedThreeGraph :
    ¬ IsConnectedGraph disconnectedThreeGraph ∧
      ∀ r : ℕ, ¬ IsBoundedRadius disconnectedThreeGraph 0 r := by
  have hstab : graphBall disconnectedThreeGraph 0 2 = graphBall disconnectedThreeGraph 0 1 := by
    decide
  have h2_not : ∀ r : ℕ, (2 : Fin 3) ∉ graphBall disconnectedThreeGraph 0 r := fun r => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · decide
    · have hsplit : r = 1 + (r - 1) := by omega
      rw [hsplit, ball_stabilized hstab (r - 1)]
      decide
  exact ⟨fun hconn => let ⟨m, hm⟩ := hconn 0 2
    h2_not m hm, fun r hrad => h2_not r (hrad ▸ Finset.mem_univ 2)⟩

/-- **Disconnected Neighbor-Graph Obstruction**: on `disconnectedThreeGraph`, the ball around `0`
stabilizes at radius `1` with `Δ = 1`, violating the Moore bound `1 + Δ = 2 < |V| = 3`. -/
theorem disconnectedThreeGraph_moore_obstruction :
    graphBall disconnectedThreeGraph 0 2 = graphBall disconnectedThreeGraph 0 1 ∧
      mooreSum (maxVertexDeg disconnectedThreeGraph) 1 = 2 ∧
      mooreSum (maxVertexDeg disconnectedThreeGraph) 1 <
        (Finset.univ : Finset (Fin (1 + 2))).card := by decide

end Algebra.KTheory.FacetNeighborCap
