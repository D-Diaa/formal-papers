module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Affine Lines on Real Algebraic Curves and Surfaces

Establishes the basic algebra and geometry of affine lines in `ℝ^d`, linear and affine coordinate
changes on multivariate real polynomials, a 2D line-counting bound for real algebraic curves, a 3D
line-counting Bézout theorem via the Sylvester resultant, and an open-patch divisibility criterion
for irreducible polynomials in `ℝ[X₀, X₁, X₂]`.

## Main definitions

- `PaperLib.Configuration.IsAffineLine`: predicate asserting that a subset of `Fin d → ℝ` is a
  1-dimensional affine line `{p + t • v | t : ℝ}` with `v ≠ 0`.
- `PaperLib.Configuration.affineCompAlgEquiv`: invertible affine change of coordinates on
  `MvPolynomial (Fin d) ℝ`.

## Main results

- `PaperLib.Configuration.IsAffineLine.card_inter_le_one`: two distinct affine lines intersect in
  at most one point.
- `PaperLib.Configuration.IsAffineLine.card_filter_zeroSet_le_totalDegree`: an affine line not
  contained in the zero set of a polynomial `F` meets `Z(F)` in at most `F.totalDegree` points.
- `PaperLib.Configuration.card_lines_in_zeroSet_2d_le_totalDegree`: a nonzero polynomial in
  `ℝ[X₀, X₁]` contains at most `F.totalDegree` affine lines in its zero set.
- `PaperLib.Configuration.card_common_lines_le_mul_totalDegree`: two coprime nonzero polynomials
  `F, G ∈ ℝ[X₀, X₁, X₂]` share at most `F.totalDegree * G.totalDegree` affine lines in their common
  zero set.
- `PaperLib.Configuration.dvd_of_vanish_on_graph_ball`: an irreducible polynomial
  `f ∈ ℝ[X₀, X₁, X₂]` with `∂₂ f ≠ 0` divides any `Q` vanishing together with `f` on a graph
  `z = φ(x, y)` over a nonempty open ball in `ℝ²`.

## References

- L. Guth, N. H. Katz, *On the Erdős distinct distances problem in the plane*, Annals of
  Mathematics 181 (2015), 155–190.
- D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Springer (2015), Chapter 3.
-/

public section

namespace PaperLib.Configuration

open scoped Polynomial

/-! ### Affine Lines -/

/-- A subset `ℓ ⊆ ℝ^d` is an affine line if it has the form `{p + t • v | t : ℝ}` with `v ≠ 0`. -/
@[expose] def IsAffineLine {d : ℕ} (ℓ : Set (Fin d → ℝ)) : Prop :=
  ∃ p v : Fin d → ℝ, v ≠ 0 ∧ ℓ = {x | ∃ t : ℝ, x = p + t • v}

private lemma IsAffineLine.eq_of_two_mem {d : ℕ} {ℓ : Set (Fin d → ℝ)} (hℓ : IsAffineLine ℓ)
    {x y : Fin d → ℝ} (hx : x ∈ ℓ) (hy : y ∈ ℓ) (hxy : x ≠ y) :
    ℓ = {z | ∃ t : ℝ, z = x + t • (y - x)} := by
  rcases hℓ with ⟨p, v, _, rfl⟩
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : ty - tx ≠ 0 := fun h0 ↦ hxy (by rw [sub_eq_zero.mp h0])
  have hdiff : (p + ty • v) - (p + tx • v) = (ty - tx) • v := by ext i; simp; ring
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - tx) / (ty - tx), ?_⟩
    rw [hdiff, smul_smul, div_mul_cancel₀ _ htxy]
    ext i; simp; ring
  · rintro ⟨t, rfl⟩
    refine ⟨tx + t * (ty - tx), ?_⟩
    rw [hdiff, smul_smul]
    ext i; simp; ring

/-- Two distinct affine lines in `ℝ^d` intersect in at most one point. -/
theorem IsAffineLine.card_inter_le_one {d : ℕ} {ℓ₁ ℓ₂ : Set (Fin d → ℝ)}
    (h₁ : IsAffineLine ℓ₁) (h₂ : IsAffineLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    ∀ x y, x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y := by
  intro x y hx₁ hx₂ hy₁ hy₂
  by_contra hxy
  exact hne ((h₁.eq_of_two_mem hx₁ hy₁ hxy).trans (h₂.eq_of_two_mem hx₂ hy₂ hxy).symm)

/-! ### Restriction of a Multivariate Polynomial to a Line -/

/-- Restricting `F : MvPolynomial (Fin d) ℝ` to the affine line `t ↦ p + t • v`. -/
private noncomputable def linePoly {d : ℕ} (F : MvPolynomial (Fin d) ℝ) (p v : Fin d → ℝ) :
    ℝ[X] :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) F

private lemma eval_linePoly {d : ℕ} (F : MvPolynomial (Fin d) ℝ) (p v : Fin d → ℝ) (t : ℝ) :
    (linePoly F p v).eval t = MvPolynomial.eval (p + t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add f g hf hg =>
    simp only [linePoly, map_add, Polynomial.eval_add] at hf hg ⊢
    rw [hf, hg]
  | mul_X f i hf =>
    simp only [linePoly, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hf ⊢
    rw [hf]; ring

private lemma natDegree_linePoly_le {d : ℕ} (F : MvPolynomial (Fin d) ℝ) (p v : Fin d → ℝ) :
    (linePoly F p v).natDegree ≤ F.totalDegree := by
  unfold linePoly
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  have hprod : (∏ i : Fin d,
      (Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) ^ s i).natDegree ≤
      ∑ i : Fin d, s i := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le.trans ?_
    have hlin : (Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    simpa using Nat.mul_le_mul_left (s i) hlin
  have hsum : ∑ i : Fin d, s i = s.sum fun _ e ↦ e :=
    (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  exact (hprod.trans_eq hsum).trans (MvPolynomial.le_totalDegree hs)

/-- An affine line `ℓ` not contained in the zero set of `F` intersects `Z(F)` in at most
`F.totalDegree` points from any finite set `S`. -/
theorem IsAffineLine.card_filter_zeroSet_le_totalDegree {d : ℕ}
    {F : MvPolynomial (Fin d) ℝ} {ℓ : Set (Fin d → ℝ)} (hℓ : IsAffineLine ℓ)
    (hnot : ¬ (∀ x ∈ ℓ, MvPolynomial.eval x F = 0)) (S : Finset (Fin d → ℝ))
    [DecidablePred fun x ↦ x ∈ ℓ ∧ MvPolynomial.eval x F = 0] :
    (S.filter fun x ↦ x ∈ ℓ ∧ MvPolynomial.eval x F = 0).card ≤ F.totalDegree := by
  classical
  rcases hℓ with ⟨p, v, _, rfl⟩
  set P := linePoly F p v
  have hP0 : P ≠ 0 := by
    intro h0
    apply hnot
    rintro x ⟨t, rfl⟩
    have h1 := eval_linePoly F p v t
    rw [show linePoly F p v = 0 from h0, Polynomial.eval_zero] at h1
    exact h1.symm
  set T := S.filter fun x ↦ x ∈ {x | ∃ t : ℝ, x = p + t • v} ∧ MvPolynomial.eval x F = 0
  have hmem : ∀ x ∈ T, ∃ t : ℝ, x = p + t • v ∧ t ∈ P.roots := by
    intro x hx
    simp only [T, Finset.mem_filter, Set.mem_ofPred_eq] at hx
    rcases hx.2.1 with ⟨t, rfl⟩
    refine ⟨t, rfl, ?_⟩
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, eval_linePoly]
    exact hx.2.2
  choose f hf using hmem
  have hinj : Set.InjOn (fun x ↦ if hx : x ∈ T then f x hx else 0) (T : Set (Fin d → ℝ)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    dsimp only at hxy
    rw [dite_eq_left hx, dite_eq_left hy] at hxy
    rw [(hf x hx).1, (hf y hy).1, hxy]
  have hsub : T.image (fun x ↦ if hx : x ∈ T then f x hx else 0) ⊆ P.roots.toFinset := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
    rw [dite_eq_left hx, Multiset.mem_toFinset]
    exact (hf x hx).2
  calc T.card
      = (T.image (fun x ↦ if hx : x ∈ T then f x hx else 0)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ F.totalDegree := natDegree_linePoly_le F p v

/-! ### Non-vanishing of Multivariate Polynomials on Open Balls -/

/-- A nonzero multivariate real polynomial does not vanish identically on any open ball. -/
theorem exists_eval_ne_zero_on_ball {d : ℕ} {F : MvPolynomial (Fin d) ℝ} (hF : F ≠ 0)
    (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball x₀ r, MvPolynomial.eval x F ≠ 0 := by
  induction d with
  | zero =>
    refine ⟨x₀, Metric.mem_ball_self hr, ?_⟩
    have hC : F = MvPolynomial.C (F.coeff 0) := by
      apply MvPolynomial.ext; intro m
      have hm : m = 0 := Subsingleton.elim m 0; subst hm
      rw [MvPolynomial.coeff_C, ite_eq_left rfl]
    intro h0; apply hF; rw [hC] at h0 ⊢; rw [MvPolynomial.eval_C] at h0; rw [h0, map_zero]
  | succ n ih =>
    set P := MvPolynomial.finSuccEquiv ℝ n F
    have hP : P ≠ 0 := fun h0 ↦
      hF ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [P] using h0))
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    obtain ⟨y, hy, hylc⟩ := ih hlc (fun i ↦ x₀ i.succ)
    set Q : ℝ[X] := P.map (MvPolynomial.eval y)
    have hQ : Q ≠ 0 := by
      intro h0; apply hylc
      have h1 := congr_arg (fun q : ℝ[X] ↦ q.coeff P.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
      exact h1
    have hinf : (Set.Ioo (x₀ 0 - r) (x₀ 0 + r)).Infinite := Set.Ioo_infinite (by linarith)
    have hfin : ({t : ℝ | Q.eval t = 0}).Finite :=
      Q.roots.toFinset.finite_toSet.subset fun t ht ↦ by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
          Polynomial.IsRoot.def]; exact ht
    obtain ⟨t, ht_Ioo, ht_ne⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨Fin.cons t y, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
      · intro j; simp only [Fin.cons_succ]
        exact (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hy) j
    · have hev : MvPolynomial.eval (Fin.cons t y) F = Q.eval t := by
        simpa [Q, P, Polynomial.eval_map] using (MvPolynomial.eval_eq_eval_mv_eval' y t F)
      rw [hev]; exact ht_ne

/-- A multivariate real polynomial vanishing on a nonempty open ball is identically zero. -/
theorem eq_zero_of_eval_eq_zero_on_ball {d : ℕ} {F : MvPolynomial (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ Metric.ball x₀ r, MvPolynomial.eval x F = 0) :
    F = 0 := by
  by_contra hF
  obtain ⟨x, hx, hne⟩ := exists_eval_ne_zero_on_ball hF x₀ hr
  exact hne (h x hx)

/-- Every nonzero multivariate real polynomial has a point where it does not vanish. -/
theorem exists_eval_ne_zero {d : ℕ} {F : MvPolynomial (Fin d) ℝ} (hF : F ≠ 0) :
    ∃ x : Fin d → ℝ, MvPolynomial.eval x F ≠ 0 := by
  obtain ⟨x, _, hx⟩ := exists_eval_ne_zero_on_ball hF 0 zero_lt_one
  exact ⟨x, hx⟩

/-! ### Invertible Affine Coordinate Changes -/

private noncomputable def affineCompHom {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (fun i ↦ ∑ j : Fin d, MvPolynomial.C (A i j) * MvPolynomial.X j +
    MvPolynomial.C (b i))

private lemma eval_affineCompHom {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (F : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (affineCompHom A b F) = MvPolynomial.eval (A.mulVec x + b) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [affineCompHom]
  | add f g hf hg => simp only [affineCompHom, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [affineCompHom, map_mul, MvPolynomial.aeval_X, map_add, map_sum,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply, Matrix.mulVec, dotProduct] at hf ⊢
    rw [hf]

private lemma totalDegree_affineCompHom_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (F : MvPolynomial (Fin d) ℝ) :
    (affineCompHom A b F).totalDegree ≤ F.totalDegree := by
  unfold affineCompHom
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  have hlin : ∀ i : Fin d,
      (∑ j : Fin d, MvPolynomial.C (A i j) * MvPolynomial.X j + MvPolynomial.C (b i)).totalDegree
      ≤ 1 := fun i ↦ (MvPolynomial.totalDegree_add _ _).trans <| max_le
        ((MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun j _ ↦
          (MvPolynomial.totalDegree_mul _ _).trans (by simp)) (by simp)
  have hprod : (∏ i : Fin d,
      (∑ j : Fin d, MvPolynomial.C (A i j) * MvPolynomial.X j +
        MvPolynomial.C (b i)) ^ s i).totalDegree ≤ ∑ i : Fin d, s i :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hlin i))
  have hsum : ∑ i : Fin d, s i = s.sum fun _ e ↦ e :=
    (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  exact (hprod.trans_eq hsum).trans (MvPolynomial.le_totalDegree hs)

private lemma affineCompHom_comp {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    (affineCompHom B b).comp (affineCompHom A a) =
      affineCompHom (A * B) (A.mulVec b + a) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, affineCompHom, MvPolynomial.aeval_X, map_add, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← mul_assoc, ← map_mul]
  rw [add_assoc]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum]
    rfl
  · rw [← map_sum, ← map_add]
    rfl

private lemma affineCompHom_one_zero {d : ℕ} :
    affineCompHom (1 : Matrix (Fin d) (Fin d) ℝ) 0 = AlgHom.id ℝ (MvPolynomial (Fin d) ℝ) := by
  apply MvPolynomial.algHom_ext
  intro i; simp [affineCompHom, Matrix.one_apply]

/-- Invertible affine change of coordinates on `MvPolynomial (Fin d) ℝ`, corresponding to
`(A, b) ↦ (x ↦ A x + b)`. -/
noncomputable def affineCompAlgEquiv {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (b : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ ≃ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  AlgEquiv.ofAlgHom
    (affineCompHom A.1 b)
    (affineCompHom (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).1 (-(A⁻¹.1.mulVec b)))
    (by
      rw [affineCompHom_comp]
      have hmul : (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).1 * A.1 = 1 :=
        congr_arg Units.val (inv_mul_cancel A)
      have hvec : (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).1.mulVec b +
          -(A⁻¹.1.mulVec b) = 0 := add_neg_cancel _
      rw [hmul, hvec, affineCompHom_one_zero])
    (by
      rw [affineCompHom_comp]
      have hmul : A.1 * (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).1 = 1 :=
        congr_arg Units.val (mul_inv_cancel A)
      have hvec : A.1.mulVec (-(A⁻¹.1.mulVec b)) + b = 0 := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, neg_add_cancel]
      rw [hmul, hvec, affineCompHom_one_zero])

@[simp]
theorem eval_affineCompAlgEquiv {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (b : Fin d → ℝ) (F : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (affineCompAlgEquiv A b F) = MvPolynomial.eval (A.1.mulVec x + b) F :=
  eval_affineCompHom A.1 b F x

@[simp]
theorem eval_affineCompAlgEquiv_symm {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (b : Fin d → ℝ) (F : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x ((affineCompAlgEquiv A b).symm F) =
      MvPolynomial.eval (A⁻¹.1.mulVec (x - b)) F := by
  change MvPolynomial.eval x (affineCompHom A⁻¹.1 (-(A⁻¹.1.mulVec b)) F) = _
  rw [eval_affineCompHom, Matrix.mulVec_sub, sub_eq_add_neg]

@[simp]
theorem totalDegree_affineCompAlgEquiv {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (b : Fin d → ℝ) (F : MvPolynomial (Fin d) ℝ) :
    (affineCompAlgEquiv A b F).totalDegree = F.totalDegree := by
  apply le_antisymm (totalDegree_affineCompHom_le A.1 b F)
  have h := totalDegree_affineCompHom_le A⁻¹.1 (-(A⁻¹.1.mulVec b)) (affineCompAlgEquiv A b F)
  have hinv : affineCompHom A⁻¹.1 (-(A⁻¹.1.mulVec b)) (affineCompAlgEquiv A b F) = F :=
    (affineCompAlgEquiv A b).symm_apply_apply F
  rwa [hinv] at h

/-- Pulling back an affine line along an invertible affine map `x ↦ A x + b` yields an affine
line. -/
theorem isAffineLine_preimage_affine {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (b : Fin d → ℝ) {ℓ : Set (Fin d → ℝ)} (hℓ : IsAffineLine ℓ) :
    IsAffineLine ((fun x ↦ A.1.mulVec x + b) ⁻¹' ℓ) := by
  rcases hℓ with ⟨p, v, hv, rfl⟩
  have hmul : A.1 * A⁻¹.1 = 1 := congr_arg Units.val (mul_inv_cancel A)
  have hmul' : A⁻¹.1 * A.1 = 1 := congr_arg Units.val (inv_mul_cancel A)
  refine ⟨A⁻¹.1.mulVec (p - b), A⁻¹.1.mulVec v, ?_, ?_⟩
  · intro h0; apply hv
    have := congr_arg A.1.mulVec h0
    rwa [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : A.1.mulVec x = (p - b) + t • v := by
        ext i; have hi := congr_fun ht i; simp at hi ⊢; linarith
      have h2 := congr_arg A⁻¹.1.mulVec h1
      rwa [Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul] at h2
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hmul, Matrix.one_mulVec, Matrix.one_mulVec]
      ext i; simp; ring

/-! ### 2D Line-Count Bound -/

private lemma irreducible_of_totalDegree_eq_one {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree = 1) : Irreducible P := by
  have hP0 : P ≠ 0 := by intro h; rw [h, MvPolynomial.totalDegree_zero] at hP; omega
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hQ; exact zero_ne_one hQ
    have hd := MvPolynomial.totalDegree_mul_of_isDomain hP0 hQ0
    rw [hQ, MvPolynomial.totalDegree_one] at hd; omega
  · have ha0 : a ≠ 0 := fun h ↦ hP0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hP0 (by rw [hab, h, mul_zero])
    have hd := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
    rw [← hab, hP] at hd
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · left
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha]
      have hc : a.coeff 0 ≠ 0 := fun h0 ↦ ha0 (by
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha, h0, map_zero])
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    · right
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb]
      have hc : b.coeff 0 ≠ 0 := fun h0 ↦ hb0 (by
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb, h0, map_zero])
      exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private lemma X_one_dvd_of_vanish_axis {G : MvPolynomial (Fin 2) ℝ}
    (hG : ∀ t : ℝ, MvPolynomial.eval ![t, 0] G = 0) :
    MvPolynomial.X (1 : Fin 2) ∣ G := by
  let S₀ := G.support.filter fun s : Fin 2 →₀ ℕ ↦ s 1 = 0
  let S₁ := G.support.filter fun s : Fin 2 →₀ ℕ ↦ s 1 ≠ 0
  have hsplit : G = (∑ s ∈ S₀, MvPolynomial.monomial s (G.coeff s)) +
      MvPolynomial.X 1 * (∑ s ∈ S₁, MvPolynomial.monomial (s - Finsupp.single 1 1)
        (G.coeff s)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ s ∈ S₁, MvPolynomial.X (1 : Fin 2) *
        MvPolynomial.monomial (s - Finsupp.single 1 1) (G.coeff s) =
        MvPolynomial.monomial s (G.coeff s) := by
      intro s hs
      have hs1 : 1 ≤ s 1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hs).2
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congr_arg (fun m ↦ MvPolynomial.monomial m (G.coeff s)) ?_
      ext i; fin_cases i
      · simp
      · simp; omega
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h1 h0
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_union hdisj]
    have hunion : S₀ ∪ S₁ = G.support := by
      ext s; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hunion]; exact G.as_sum
  have hS₀_zero : ∀ s ∈ S₀, G.coeff s = 0 := by
    let Q : ℝ[X] := ∑ s ∈ S₀, Polynomial.C (G.coeff s) * Polynomial.X ^ (s 0)
    have hQ_eval : ∀ t : ℝ, Q.eval t = 0 := by
      intro t
      have h1 := hG t
      rw [hsplit, map_add, map_mul, MvPolynomial.eval_X] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero] at h1
      rw [map_sum] at h1
      change (Polynomial.evalRingHom t) Q = 0
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : s 1 = 0 := (Finset.mem_filter.mp hs).2
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp [Fin.prod_univ_two, hs1]
    have hQ0 : Q = 0 := by
      by_contra hne
      have hfin : ({t : ℝ | Q.eval t = 0}).Finite :=
        Q.roots.toFinset.finite_toSet.subset fun t ht ↦ by
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot.def]; exact ht
      obtain ⟨t, _, ht⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      exact ht (hQ_eval t)
    intro s hs
    have hcoeff : (Polynomial.lcoeff ℝ (s 0)) Q = 0 := by
      simp [Polynomial.lcoeff_apply, hQ0]
    rw [map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    have huniq : ∀ s' ∈ S₀, s' 0 = s 0 ↔ s' = s := by
      intro s' hs'
      constructor
      · intro h0
        ext i; fin_cases i
        · exact h0
        · exact ((Finset.mem_filter.mp hs').2).trans (Finset.mem_filter.mp hs).2.symm
      · rintro rfl; rfl
    rw [Finset.sum_eq_single s] at hcoeff
    · simpa using hcoeff
    · intro s' hs' hne
      exact ite_eq_right fun h0 ↦ absurd ((huniq s' hs').mp h0.symm) hne
    · intro hns; exact absurd hs hns
  have hfirst : ∑ s ∈ S₀, MvPolynomial.monomial s (G.coeff s) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by rw [hS₀_zero s hs, map_zero]
  rw [hsplit, hfirst, zero_add]
  exact dvd_mul_right _ _

private lemma exists_linear_factor_of_line_2d {F : MvPolynomial (Fin 2) ℝ}
    {ℓ : Set (Fin 2 → ℝ)} (hℓ : IsAffineLine ℓ)
    (hFℓ : ∀ x ∈ ℓ, MvPolynomial.eval x F = 0) :
    ∃ L : MvPolynomial (Fin 2) ℝ, L.totalDegree = 1 ∧ Irreducible L ∧ L ∣ F ∧
      ∀ x : Fin 2 → ℝ, MvPolynomial.eval x L = 0 ↔ x ∈ ℓ := by
  rcases hℓ with ⟨p, v, hv, rfl⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, -v 1; v 1, v 0]
  have hdet : M.det ≠ 0 := by
    have hpos : 0 < v 0 * v 0 + v 1 * v 1 := by
      by_contra hle; push Not at hle
      apply hv; ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    simp only [M, Matrix.det_fin_two_of]; linarith
  let A : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  let φ := affineCompAlgEquiv A p
  have hvan : ∀ t : ℝ, MvPolynomial.eval ![t, 0] (φ F) = 0 := fun t ↦ by
    rw [eval_affineCompAlgEquiv]; apply hFℓ; refine ⟨t, ?_⟩
    ext i; fin_cases i <;> simp [A, M] <;> ring
  have hdvd : MvPolynomial.X (1 : Fin 2) ∣ φ F := X_one_dvd_of_vanish_axis hvan
  have hdegL : (φ.symm (MvPolynomial.X 1)).totalDegree = 1 := by
    have htd := totalDegree_affineCompAlgEquiv A p (φ.symm (MvPolynomial.X 1))
    rw [φ.apply_symm_apply] at htd; rw [← htd, MvPolynomial.totalDegree_X]
  refine ⟨φ.symm (MvPolynomial.X 1), hdegL, irreducible_of_totalDegree_eq_one hdegL, ?_, ?_⟩
  · rcases hdvd with ⟨Q, hQ⟩
    refine ⟨φ.symm Q, ?_⟩
    simpa [map_mul] using congr_arg φ.symm hQ
  · intro x
    have hmul : A.1 * A⁻¹.1 = 1 := congr_arg Units.val (mul_inv_cancel A)
    have hmul' : A⁻¹.1 * A.1 = 1 := congr_arg Units.val (inv_mul_cancel A)
    rw [eval_affineCompAlgEquiv_symm, MvPolynomial.eval_X]
    set u := A⁻¹.1.mulVec (x - p)
    have hux : x = p + u 0 • v + u 1 • ![-v 1, v 0] := by
      have hx : A.1.mulVec u = x - p := by
        simp only [u, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      ext i; have hi := congr_fun hx i
      fin_cases i <;> simp [A, M, Matrix.mulVec, dotProduct] at hi ⊢ <;> linarith
    constructor
    · intro hu1; refine ⟨u 0, ?_⟩; rw [hux, hu1, zero_smul, add_zero]
    · rintro ⟨t, rfl⟩
      have h1 : A.1.mulVec ![t, 0] = t • v := by
        ext i; fin_cases i <;> simp [A, M, Matrix.mulVec, dotProduct] <;> ring
      have h2 : u = ![t, 0] := by
        simp only [u, add_sub_cancel_left]
        rw [← h1, Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
      simp [h2]

private lemma prod_dvd_of_pairwise_not_associated {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {ι : Type*} {s : Finset ι} {p : ι → R} {F : R}
    (hirr : ∀ i ∈ s, Irreducible (p i)) (hdvd : ∀ i ∈ s, p i ∣ F)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (p i) (p j)) :
    (∏ i ∈ s, p i) ∣ F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨R', hR'⟩ := ih (fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦
        hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hpa_prime : Prime (p a) := (hirr a (Finset.mem_insert_self a t)).prime
    rcases hpa_prime.dvd_or_dvd (hR' ▸ hdvd a (Finset.mem_insert_self a t)) with hleft | ⟨Q, hQ⟩
    · exfalso
      have hmem_dvd : ∀ u : Finset ι, p a ∣ ∏ i ∈ u, p i → ∃ j ∈ u, p a ∣ p j := by
        intro u hu
        induction u using Finset.induction_on with
        | empty => exact absurd (isUnit_of_dvd_one (by simpa using hu)) hpa_prime.not_isUnit
        | @insert b u' hb ihu =>
          rw [Finset.prod_insert hb] at hu
          rcases hpa_prime.dvd_or_dvd hu with h1 | h2
          · exact ⟨b, Finset.mem_insert_self b u', h1⟩
          · obtain ⟨j, hj, hjd⟩ := ihu h2
            exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩
      obtain ⟨j, hj, hjdvd⟩ := hmem_dvd t hleft
      have hassoc : Associated (p a) (p j) :=
        (hirr a (Finset.mem_insert_self a t)).associated_of_dvd
          (hirr j (Finset.mem_insert_of_mem hj)) hjdvd
      exact hpair a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj)) hassoc
    · exact ⟨Q, by rw [hR', hQ]; ring⟩

/-- Any finite collection of affine lines contained in the zero set of a nonzero bivariate real
polynomial `F` has cardinality at most `F.totalDegree`. -/
theorem card_lines_in_zeroSet_2d_le_totalDegree {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    {L : Finset (Set (Fin 2 → ℝ))}
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ)
    (hLF : ∀ ℓ ∈ L, ∀ x ∈ ℓ, MvPolynomial.eval x F = 0) :
    L.card ≤ F.totalDegree := by
  classical
  choose P hPdeg hPirr hPdvd hPzero using
    fun ℓ : L ↦ exists_linear_factor_of_line_2d (hL ℓ ℓ.2) (hLF ℓ ℓ.2)
  have hpair : ∀ i ∈ (Finset.univ : Finset L), ∀ j ∈ (Finset.univ : Finset L),
      i ≠ j → ¬ Associated (P i) (P j) := by
    intro i _ j _ hij ⟨u, hu⟩
    apply hij; apply Subtype.ext; ext x
    rw [← hPzero i x, ← hPzero j x, ← hu, map_mul]
    have hu0 : MvPolynomial.eval x (u : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      have h1 : MvPolynomial.eval x ((u : MvPolynomial (Fin 2) ℝ) *
          ((u⁻¹ : (MvPolynomial (Fin 2) ℝ)ˣ) : MvPolynomial (Fin 2) ℝ)) = 1 := by simp
      rw [map_mul] at h1; exact left_ne_zero_of_mul_eq_one h1
    simp [hu0]
  obtain ⟨Q, hQ⟩ :=
    prod_dvd_of_pairwise_not_associated (fun i _ ↦ hPirr i) (fun i _ ↦ hPdvd i) hpair
  have hprod_ne : (∏ i : L, P i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hPirr i).ne_zero
  have hQ_ne : Q ≠ 0 := fun h ↦ hF (by rw [hQ, h, mul_zero])
  have htd_prod : (∏ i : L, P i).totalDegree = L.card := by
    have hsum : ∀ s : Finset L, (∏ i ∈ s, P i).totalDegree = s.card := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          MvPolynomial.totalDegree_mul_of_isDomain (hPirr a).ne_zero
            (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hPirr i).ne_zero), hPdeg a, ih]
        omega
    simpa using hsum Finset.univ
  have htd := MvPolynomial.totalDegree_mul_of_isDomain hprod_ne hQ_ne
  rw [← hQ, htd_prod] at htd
  omega

/-! ### Resultant Non-vanishing and Weighted Degree Bound -/

/-- Weighted degree bound on the Sylvester resultant in `(MvPolynomial (Fin 2) ℝ)[X]`. -/
private lemma totalDegree_resultant_le {f g : (MvPolynomial (Fin 2) ℝ)[X]} {m n : ℕ}
    (hf : ∀ k ≤ m, (f.coeff k).totalDegree ≤ m - k)
    (hg : ∀ k ≤ n, (g.coeff k).totalDegree ≤ n - k) :
    (f.resultant g m n).totalDegree ≤ m * n := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  have hsign : ((Equiv.Perm.sign σ : ℤ) •
      ∏ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j).totalDegree ≤
      (∏ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j).totalDegree := by
    rw [zsmul_eq_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
    rw [hC, MvPolynomial.totalDegree_C, zero_add]
  refine hsign.trans ?_
  by_cases hzero : ∃ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j = 0
  · rcases hzero with ⟨j₀, hj₀⟩
    have hprod0 : (∏ j : Fin (m + n), Polynomial.sylvester f g m n (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
    rw [hprod0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  push Not at hzero
  have hentry : ∀ j : Fin (m + n),
      (Polynomial.sylvester f g m n (σ j) j).totalDegree + (σ j : ℕ) ≤
        (if (j : ℕ) < m then n + (j : ℕ) else (j : ℕ)) := by
    intro j
    by_cases hj : (j : ℕ) < m
    · rw [ite_eq_left hj]
      have hval := Polynomial.sylvester_apply_of_lt f g (σ j) j hj
      rw [hval]
      split_ifs with hcond
      · have hdeg := hg ((σ j : ℕ) - (j : ℕ)) (by omega); omega
      · exfalso; exact hzero j (by rw [hval, ite_eq_right hcond])
    · rw [ite_eq_right hj]
      have hval := Polynomial.sylvester_apply_of_le f g (σ j) j (Nat.le_of_not_lt hj)
      rw [hval]
      split_ifs with hcond
      · have hdeg := hf ((σ j : ℕ) + m - (j : ℕ)) (by omega); omega
      · exfalso; exact hzero j (by rw [hval, ite_eq_right hcond])
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hentry j
  rw [Finset.sum_add_distrib] at hsum
  have hperm : ∑ j : Fin (m + n), (σ j : ℕ) = ∑ j : Fin (m + n), (j : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin (m + n) ↦ (i : ℕ))
  have hrhs : ∑ j : Fin (m + n), (if (j : ℕ) < m then n + (j : ℕ) else (j : ℕ)) =
      m * n + ∑ j : Fin (m + n), (j : ℕ) := by
    have hsplit : ∀ j : Fin (m + n),
        (if (j : ℕ) < m then n + (j : ℕ) else (j : ℕ)) =
          (if (j : ℕ) < m then n else 0) + (j : ℕ) := fun j ↦ by split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    exact (Finset.card_bij (fun (j : Fin (m + n)) hj ↦
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin m → ℕ) h))
      (fun k _ ↦ ⟨Fin.castAdd n k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)).trans
      (by simp)
  rw [hperm, hrhs] at hsum
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by omega)

private lemma coeff_finSuccEquiv_totalDegree_le (F : MvPolynomial (Fin 3) ℝ) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ 2 F).coeff k).totalDegree ≤ F.totalDegree - k := by
  by_cases hk : (MvPolynomial.finSuccEquiv ℝ 2 F).coeff k = 0
  · simp [hk]
  · have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F k hk; omega

private lemma natDegree_finSuccEquiv_le {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ n F).natDegree ≤ F.totalDegree := by
  by_cases hF : F = 0
  · simp [hF]
  · set P := MvPolynomial.finSuccEquiv ℝ n F
    have hP : P ≠ 0 := fun h0 ↦
      hF ((MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [P] using h0))
    have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F P.natDegree
      (Polynomial.leadingCoeff_ne_zero.mpr hP)
    omega

/-- If two nonzero polynomials `F, G ∈ ℝ[X₀, X₁, X₂]` have no common irreducible factor, then
their Sylvester resultant with respect to `X₀` is nonzero in `ℝ[X₁, X₂]`. -/
private lemma resultant_finSuccEquiv_ne_zero {F G : MvPolynomial (Fin 3) ℝ}
    (hF : F ≠ 0)
    (hcop : ∀ h : MvPolynomial (Fin 3) ℝ, Irreducible h → ¬ (h ∣ F ∧ h ∣ G)) :
    (MvPolynomial.finSuccEquiv ℝ 2 F).resultant (MvPolynomial.finSuccEquiv ℝ 2 G) ≠ 0 := by
  classical
  let R := MvPolynomial (Fin 2) ℝ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  set F' : R[X] := MvPolynomial.finSuccEquiv ℝ 2 F
  set G' : R[X] := MvPolynomial.finSuccEquiv ℝ 2 G
  have hF' : F' ≠ 0 := fun h ↦
    hF ((MvPolynomial.finSuccEquiv ℝ 2).injective (by simpa [F'] using h))
  intro hres
  have hresK : (F'.map ι).resultant (G'.map ι) = 0 := by
    rw [Polynomial.resultant_map_of_natDegree_eq ι (Polynomial.natDegree_map_eq_of_injective hι F')
      (Polynomial.natDegree_map_eq_of_injective hι G'), hres, map_zero]
  have hnotcop : ¬ IsCoprime (F'.map ι) (G'.map ι) :=
    ((Polynomial.resultant_eq_zero_iff).mp hresK).2
  have hF'K : F'.map ι ≠ 0 := fun h0 ↦ hF' (Polynomial.map_injective ι hι (by simpa using h0))
  have hgcd_ne : EuclideanDomain.gcd (F'.map ι) (G'.map ι) ≠ 0 := fun h0 ↦
    hF'K (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left (F'.map ι) (G'.map ι)))
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd (F'.map ι) (G'.map ι)) := by
    intro hu; apply hnotcop
    rcases isUnit_iff_exists_inv.mp hu with ⟨u, hu_eq⟩
    refine ⟨EuclideanDomain.gcdA (F'.map ι) (G'.map ι) * u,
      EuclideanDomain.gcdB (F'.map ι) (G'.map ι) * u, ?_⟩
    calc EuclideanDomain.gcdA (F'.map ι) (G'.map ι) * u * F'.map ι +
            EuclideanDomain.gcdB (F'.map ι) (G'.map ι) * u * G'.map ι
        = (F'.map ι * EuclideanDomain.gcdA (F'.map ι) (G'.map ι) +
            G'.map ι * EuclideanDomain.gcdB (F'.map ι) (G'.map ι)) * u := by ring
      _ = EuclideanDomain.gcd (F'.map ι) (G'.map ι) * u := by
            rw [← EuclideanDomain.gcd_eq_gcd_ab]
      _ = 1 := hu_eq
  obtain ⟨pK, hpK_irr, hpK_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne
  have hpK_F : pK ∣ F'.map ι := hpK_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hpK_G : pK ∣ G'.map ι := hpK_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  let : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
  set p_int : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) pK
  obtain ⟨c, hc_mem, hc_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) pK
  set p : R[X] := p_int.primPart
  have hp_prim : p.IsPrimitive := p_int.isPrimitive_primPart
  have hcK : ι c ≠ 0 := fun hc0 ↦ nonZeroDivisors.ne_zero hc_mem (hι (by simpa [ι] using hc0))
  have hmap_eq : p_int.map ι = Polynomial.C (ι c) * pK := by
    simpa [Algebra.smul_def, ι] using hc_eq
  have hp_int_ne : p_int ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.map_zero] at hmap_eq
    exact hpK_irr.ne_zero (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcK)
      (by rw [← hmap_eq, mul_zero]))
  have hcontent_ne : p_int.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hp_int_ne
  have hmap_assoc : Associated (p.map ι) pK := by
    have h1 : p_int.map ι = Polynomial.C (ι p_int.content) * p.map ι := by
      conv_lhs => rw [p_int.eq_C_content_mul_primPart]
      simp [p, Polynomial.map_mul, Polynomial.map_C]
    have hctK : ι p_int.content ≠ 0 := fun h0 ↦ hcontent_ne (hι (by simpa [ι] using h0))
    have hu : IsUnit (Polynomial.C (ι p_int.content * (ι c)⁻¹)) :=
      (isUnit_iff_ne_zero.mpr (mul_ne_zero hctK (inv_ne_zero hcK))).map Polynomial.C
    refine ⟨hu.unit, ?_⟩
    have h3 : Polynomial.C (ι c) * pK = Polynomial.C (ι p_int.content) * p.map ι :=
      hmap_eq.symm.trans h1
    calc p.map ι * (hu.unit : K[X])
        = Polynomial.C (ι c)⁻¹ * (Polynomial.C (ι p_int.content) * p.map ι) := by
          simp only [IsUnit.unit_spec, map_mul]; ring
      _ = Polynomial.C (ι c)⁻¹ * (Polynomial.C (ι c) * pK) := by rw [← h3]
      _ = pK := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcK, map_one, one_mul]
  have hp_irr : Irreducible p :=
    (hp_prim.irreducible_iff_irreducible_map_fraction_map (K := K)).mpr
      ((hmap_assoc.irreducible_iff).mpr hpK_irr)
  have hp_dvd_F' : p ∣ F' :=
    (hp_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr (hmap_assoc.dvd_iff_dvd_left.mpr hpK_F)
  have hp_dvd_G' : p ∣ G' :=
    (hp_prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr (hmap_assoc.dvd_iff_dvd_left.mpr hpK_G)
  let e := (MvPolynomial.finSuccEquiv ℝ 2).symm
  have he_irr : Irreducible (e p) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hp_irr
  have he_F : e p ∣ F := by
    rcases hp_dvd_F' with ⟨Q, hQ⟩; exact ⟨e Q, by simpa [e, F', map_mul] using congr_arg e hQ⟩
  have he_G : e p ∣ G := by
    rcases hp_dvd_G' with ⟨Q, hQ⟩; exact ⟨e Q, by simpa [e, G', map_mul] using congr_arg e hQ⟩
  exact hcop (e p) he_irr ⟨he_F, he_G⟩

/-- If `(t, y)` is a common root of `F, G ∈ ℝ[X₀, X₁, X₂]` and at least one of `F, G` has positive
degree in `X₀`, then the resultant `Res_{X₀}(F, G)` vanishes at `y`. -/
private lemma eval_resultant_eq_zero_of_common_root {F G : MvPolynomial (Fin 3) ℝ}
    (hdeg : (MvPolynomial.finSuccEquiv ℝ 2 F).natDegree ≠ 0 ∨
      (MvPolynomial.finSuccEquiv ℝ 2 G).natDegree ≠ 0)
    {t : ℝ} {y : Fin 2 → ℝ}
    (hF : MvPolynomial.eval (Fin.cons t y) F = 0)
    (hG : MvPolynomial.eval (Fin.cons t y) G = 0) :
    MvPolynomial.eval y
      ((MvPolynomial.finSuccEquiv ℝ 2 F).resultant (MvPolynomial.finSuccEquiv ℝ 2 G)) = 0 := by
  set F' := MvPolynomial.finSuccEquiv ℝ 2 F
  set G' := MvPolynomial.finSuccEquiv ℝ 2 G
  obtain ⟨p, q, _, _, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant F' G' le_rfl le_rfl hdeg
  have hev := congr_arg (fun P : (MvPolynomial (Fin 2) ℝ)[X] ↦
    (P.map (MvPolynomial.eval y)).eval t) hpq
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at hev
  have hF' : (F'.map (MvPolynomial.eval y)).eval t = 0 := by
    simpa [F', Polynomial.eval_map] using (MvPolynomial.eval_eq_eval_mv_eval' y t F).symm.trans hF
  have hG' : (G'.map (MvPolynomial.eval y)).eval t = 0 := by
    simpa [G', Polynomial.eval_map] using (MvPolynomial.eval_eq_eval_mv_eval' y t G).symm.trans hG
  rw [hF', hG', zero_mul, zero_mul, add_zero] at hev
  exact hev.symm

/-! ### 3D Line-Count Bézout Theorem via Resultant -/

private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma cross3_eq_zero_iff_collinear {a b : Fin 3 → ℝ} (ha : a ≠ 0) :
    cross3 a b = 0 ↔ ∃ t : ℝ, b = t • a := by
  constructor
  · intro h
    have h0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cross3] using congr_fun h 0
    have h1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cross3] using congr_fun h 1
    have h2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cross3] using congr_fun h 2
    by_cases ha0 : a 0 ≠ 0
    · refine ⟨b 0 / a 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ ha0]
      · simp; field_simp [ha0]; linarith
      · simp; field_simp [ha0]; linarith
    · push Not at ha0
      by_cases ha1 : a 1 ≠ 0
      · refine ⟨b 1 / a 1, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, ha0, mul_zero]
          rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h2
          exact (mul_eq_zero.mp h2).resolve_left ha1
        · simp [div_mul_cancel₀ _ ha1]
        · simp; field_simp [ha1]; linarith
      · push Not at ha1
        have ha2 : a 2 ≠ 0 := fun h2' ↦ ha (by ext i; fin_cases i <;> assumption)
        refine ⟨b 2 / a 2, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, ha0, mul_zero]
          rw [ha0, zero_mul, sub_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_left ha2
        · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, ha1, mul_zero]
          rw [ha1, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left ha2
        · simp [div_mul_cancel₀ _ ha2]
  · rintro ⟨t, rfl⟩
    ext i; fin_cases i <;> simp [cross3] <;> ring

private noncomputable def linForm3 (w : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (w 0) * MvPolynomial.X 0 + MvPolynomial.C (w 1) * MvPolynomial.X 1 +
    MvPolynomial.C (w 2) * MvPolynomial.X 2

private lemma eval_linForm3 (w x : Fin 3 → ℝ) :
    MvPolynomial.eval x (linForm3 w) = dotProduct w x := by
  simp [linForm3, dotProduct, Fin.sum_univ_three]

private lemma linForm3_ne_zero {w : Fin 3 → ℝ} (hw : w ≠ 0) : linForm3 w ≠ 0 := by
  intro h0
  have hev := congr_arg (MvPolynomial.eval w) h0
  rw [eval_linForm3, map_zero] at hev
  simp only [dotProduct, Fin.sum_univ_three] at hev
  apply hw; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.zero_apply]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private noncomputable def perpVec3 (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if v 0 ≠ 0 then ![-v 1, v 0, 0]
  else if v 1 ≠ 0 then ![0, -v 2, v 1]
  else ![1, 0, 0]

private lemma perpVec3_ne_zero (v : Fin 3 → ℝ) : perpVec3 v ≠ 0 := by
  unfold perpVec3
  split_ifs with h0 h1
  · intro h; exact h0 (by simpa using congr_fun h (1 : Fin 3))
  · intro h; exact h1 (by simpa using congr_fun h (2 : Fin 3))
  · intro h
    have h0' : (1 : ℝ) = 0 := by simpa using congr_fun h (0 : Fin 3)
    exact one_ne_zero h0'

private lemma dotProduct_perpVec3 (v : Fin 3 → ℝ) : dotProduct (perpVec3 v) v = 0 := by
  unfold perpVec3
  split_ifs with h0 h1
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · push Not at h0 h1; simp [dotProduct, Fin.sum_univ_three, h0]

private lemma coeff_linePoly_zero_eq_eval_homogeneousComponent {d : ℕ}
    (F : MvPolynomial (Fin d) ℝ) (c : Fin d → ℝ) (k : ℕ) :
    (linePoly F 0 c).coeff k = MvPolynomial.eval c (MvPolynomial.homogeneousComponent k F) := by
  unfold linePoly
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have hterm : ∀ s : Fin d →₀ ℕ,
      (algebraMap ℝ ℝ[X]) (F.coeff s) *
        ∏ i : Fin d, (Polynomial.C ((0 : Fin d → ℝ) i) +
          Polynomial.C (c i) * Polynomial.X) ^ s i =
        Polynomial.C (F.coeff s * ∏ i : Fin d, c i ^ s i) *
          Polynomial.X ^ (∑ i : Fin d, s i) := fun s ↦ by
    simp only [Pi.zero_apply, map_zero, zero_add, mul_pow, ← Polynomial.C_pow,
      Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq,
      ← mul_assoc, ← map_mul]
  simp_rw [hterm]
  change (Polynomial.lcoeff ℝ k) (∑ s ∈ F.support,
    Polynomial.C (F.coeff s * ∏ i : Fin d, c i ^ s i) * Polynomial.X ^ (∑ i : Fin d, s i)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsum : (∑ i : Fin d, s i) = s.degree :=
    (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  rw [hsum]
  by_cases h : s.degree = k
  · rw [ite_eq_left h.symm, ite_eq_left h, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (by simp)]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

private lemma homogeneousComponent_totalDegree_ne_zero {d : ℕ}
    {F : MvPolynomial (Fin d) ℝ} (hF : F ≠ 0) :
    MvPolynomial.homogeneousComponent F.totalDegree F ≠ 0 := by
  obtain ⟨s, hs, hdeg⟩ := Finset.exists_mem_eq_sup F.support (MvPolynomial.support_nonempty.mpr hF)
    (fun m ↦ m.sum fun _ e ↦ e)
  intro h0
  have hc := congr_arg (fun P : MvPolynomial (Fin d) ℝ ↦ P.coeff s) h0
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hc
  have hsd : s.degree = F.totalDegree := hdeg.symm
  rw [ite_eq_left hsd] at hc
  exact (MvPolynomial.mem_support_iff.mp hs) hc

private lemma exists_gl3_with_col0 {c₀ : Fin 3 → ℝ} (hc₀ : c₀ ≠ 0) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) ℝ, ∀ i : Fin 3, A.1 i 0 = c₀ i := by
  by_cases h0 : c₀ 0 ≠ 0
  · let M : Matrix (Fin 3) (Fin 3) ℝ := !![c₀ 0, 0, 0; c₀ 1, 1, 0; c₀ 2, 0, 1]
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simp [M, Matrix.det_fin_three, h0]),
      fun i ↦ by fin_cases i <;> simp [M]⟩
  · push Not at h0
    by_cases h1 : c₀ 1 ≠ 0
    · let M : Matrix (Fin 3) (Fin 3) ℝ := !![c₀ 0, 1, 0; c₀ 1, 0, 0; c₀ 2, 0, 1]
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simp [M, Matrix.det_fin_three, h1]),
        fun i ↦ by fin_cases i <;> simp [M]⟩
    · push Not at h1
      have h2 : c₀ 2 ≠ 0 := fun h2' ↦ hc₀ (by ext i; fin_cases i <;> assumption)
      let M : Matrix (Fin 3) (Fin 3) ℝ := !![c₀ 0, 1, 0; c₀ 1, 0, 1; c₀ 2, 0, 0]
      exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simp [M, Matrix.det_fin_three, h2]),
        fun i ↦ by fin_cases i <;> simp [M]⟩

/-- **3D Line-Count Bézout Theorem.** Two nonzero real polynomials `F, G ∈ ℝ[X₀, X₁, X₂]` with no
common irreducible factor contain at most `F.totalDegree * G.totalDegree` common affine lines in
their zero sets. -/
theorem card_common_lines_le_mul_totalDegree
    {F G : MvPolynomial (Fin 3) ℝ} (hF : F ≠ 0) (hG : G ≠ 0)
    (hcop : ∀ h : MvPolynomial (Fin 3) ℝ, Irreducible h → ¬ (h ∣ F ∧ h ∣ G))
    {L : Finset (Set (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ)
    (hLF : ∀ ℓ ∈ L, ∀ x ∈ ℓ, MvPolynomial.eval x F = 0)
    (hLG : ∀ ℓ ∈ L, ∀ x ∈ ℓ, MvPolynomial.eval x G = 0) :
    L.card ≤ F.totalDegree * G.totalDegree := by
  classical
  by_cases hLempty : L = ∅
  · simp [hLempty]
  have hd_pos : ∀ H : MvPolynomial (Fin 3) ℝ, H ≠ 0 →
      (∀ ℓ ∈ L, ∀ x ∈ ℓ, MvPolynomial.eval x H = 0) → 1 ≤ H.totalDegree := by
    intro H hH hLH
    by_contra h0
    have hdeg0 : H.totalDegree = 0 := by omega
    obtain ⟨ℓ, hℓ⟩ := Finset.nonempty_iff_ne_empty.mpr hLempty
    rcases hL ℓ hℓ with ⟨p, v, _, hℓ_eq⟩
    have hHp := hLH ℓ hℓ p (by rw [hℓ_eq]; exact ⟨0, by simp⟩)
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, MvPolynomial.eval_C] at hHp
    exact hH (by rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, hHp, map_zero])
  have hdF_pos : 1 ≤ F.totalDegree := hd_pos F hF hLF
  -- Choose base point and direction for each line in `L`
  have hline_data : ∀ ℓ : L, ∃ pv : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      pv.2 ≠ 0 ∧ (ℓ : Set (Fin 3 → ℝ)) = {x | ∃ t : ℝ, x = pv.1 + t • pv.2} := fun ℓ ↦ by
    rcases hL ℓ ℓ.2 with ⟨p, v, hv, heq⟩; exact ⟨(p, v), hv, heq⟩
  choose pv hpv_ne hpv_eq using hline_data
  let pL (ℓ : L) := (pv ℓ).1
  let vL (ℓ : L) := (pv ℓ).2
  -- Pair normal for distinct lines in `L`
  let pairNormal (ℓ₁ ℓ₂ : L) : Fin 3 → ℝ :=
    if cross3 (vL ℓ₁) (vL ℓ₂) ≠ 0 then cross3 (vL ℓ₁) (vL ℓ₂)
    else cross3 (vL ℓ₁) (pL ℓ₂ - pL ℓ₁)
  have hpairNormal_ne : ∀ ℓ₁ ℓ₂ : L, ℓ₁ ≠ ℓ₂ → pairNormal ℓ₁ ℓ₂ ≠ 0 := by
    intro ℓ₁ ℓ₂ hne; unfold pairNormal; split_ifs with hcr
    · exact hcr
    · push Not at hcr; intro hcr2
      obtain ⟨a, ha⟩ := (cross3_eq_zero_iff_collinear (hpv_ne ℓ₁)).mp hcr
      obtain ⟨b, hb⟩ := (cross3_eq_zero_iff_collinear (hpv_ne ℓ₁)).mp hcr2
      have ha0 : a ≠ 0 := fun h0 ↦ hpv_ne ℓ₂ (by simp [vL, ha, h0])
      have hp2 : pL ℓ₂ = pL ℓ₁ + b • vL ℓ₁ := by
        ext i; have hi := congr_fun hb i; simp at hi ⊢; linarith
      apply hne; apply Subtype.ext; rw [hpv_eq ℓ₁, hpv_eq ℓ₂]; ext x; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩; refine ⟨(t - b) / a, ?_⟩
        change pL ℓ₁ + t • vL ℓ₁ = pL ℓ₂ + ((t - b) / a) • vL ℓ₂
        rw [ha, smul_smul, div_mul_cancel₀ _ ha0, hp2]; ext i; simp; ring
      · rintro ⟨t, rfl⟩; refine ⟨b + t * a, ?_⟩
        change pL ℓ₂ + t • vL ℓ₂ = pL ℓ₁ + (b + t * a) • vL ℓ₁
        rw [hp2, ha, smul_smul]; ext i; simp; ring
  -- Generic direction `c₀` avoiding bad polynomials
  let offDiag : Finset (L × L) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  let P_bad : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.homogeneousComponent F.totalDegree F *
    MvPolynomial.homogeneousComponent G.totalDegree G *
    (∏ ℓ : L, linForm3 (perpVec3 (vL ℓ))) *
    (∏ q ∈ offDiag, linForm3 (pairNormal q.1 q.2))
  have hP_bad : P_bad ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (homogeneousComponent_totalDegree_ne_zero hF) (homogeneousComponent_totalDegree_ne_zero hG))
    (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ linForm3_ne_zero (perpVec3_ne_zero (vL ℓ))))
    (Finset.prod_ne_zero_iff.mpr fun q hq ↦
      linForm3_ne_zero (hpairNormal_ne q.1 q.2 (Finset.mem_filter.mp hq).2))
  obtain ⟨c₀, hc₀_bad⟩ := exists_eval_ne_zero hP_bad
  simp only [P_bad, map_mul, map_prod] at hc₀_bad
  have hc₀_F : MvPolynomial.eval c₀ (MvPolynomial.homogeneousComponent F.totalDegree F) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hc₀_bad))
  have hc₀_G : MvPolynomial.eval c₀ (MvPolynomial.homogeneousComponent G.totalDegree G) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hc₀_bad))
  have hc₀_perp : ∀ ℓ : L, dotProduct (perpVec3 (vL ℓ)) c₀ ≠ 0 := fun ℓ ↦ by
    have hmem := Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul (left_ne_zero_of_mul hc₀_bad)) ℓ (Finset.mem_univ ℓ)
    rwa [eval_linForm3] at hmem
  have hc₀_pair : ∀ ℓ₁ ℓ₂ : L, ℓ₁ ≠ ℓ₂ → dotProduct (pairNormal ℓ₁ ℓ₂) c₀ ≠ 0 := fun ℓ₁ ℓ₂ hne ↦ by
    have hmem := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hc₀_bad) (ℓ₁, ℓ₂)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rwa [eval_linForm3] at hmem
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; apply hc₀_F
    rw [h0, MvPolynomial.homogeneousComponent_apply, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_deg : s.degree = F.totalDegree := (Finset.mem_filter.mp hs).2
    rw [MvPolynomial.eval_monomial]
    have hex : ∃ i ∈ s.support, 0 < s i := by
      by_contra hno; push Not at hno
      have hdeg0 : s.degree = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hno i hi)
      omega
    obtain ⟨i, hi, hsi⟩ := hex
    change F.coeff s * (∏ j ∈ s.support, (0 : ℝ) ^ s j) = 0
    rw [Finset.prod_eq_zero hi (zero_pow (Nat.ne_of_gt hsi)), mul_zero]
  -- Complete `c₀` to `A₀ ∈ GL(3, ℝ)` and apply a shear `S` in `(X₁, X₂)`
  obtain ⟨A₀, hA₀_col0⟩ := exists_gl3_with_col0 hc₀_ne
  let w0 (ℓ : L) : Fin 3 → ℝ := A₀⁻¹.1.mulVec (vL ℓ)
  have hw0_proj : ∀ ℓ : L, w0 ℓ 1 ≠ 0 ∨ w0 ℓ 2 ≠ 0 := by
    intro ℓ; by_contra h; push Not at h
    have hv_eq : vL ℓ = (w0 ℓ 0) • c₀ := by
      have hmul : A₀.1 * A₀⁻¹.1 = 1 := congr_arg Units.val (mul_inv_cancel A₀)
      have h1 : A₀.1.mulVec (w0 ℓ) = vL ℓ := by
        simp only [w0, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rw [← h1]; ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h.1, h.2, hA₀_col0 i]; ring
    have hdot : dotProduct (perpVec3 (vL ℓ)) (w0 ℓ 0 • c₀) = 0 :=
      hv_eq ▸ dotProduct_perpVec3 (vL ℓ)
    rw [dotProduct_smul, smul_eq_mul] at hdot
    rcases mul_eq_zero.mp hdot with hw0 | hc0
    · exact hpv_ne ℓ (by change vL ℓ = 0; rw [hv_eq, hw0, zero_smul])
    · exact hc₀_perp ℓ hc0
  let badLam : Finset ℝ :=
    Finset.univ.image fun ℓ : L ↦ if w0 ℓ 1 ≠ 0 then w0 ℓ 2 / w0 ℓ 1 else 0
  obtain ⟨lam, hlam⟩ := (Set.infinite_univ.sdiff badLam.finite_toSet).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hlam
  let Smat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, lam, 1]
  let S : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Smat (by simp [Smat, Matrix.det_fin_three])
  let A : Matrix.GeneralLinearGroup (Fin 3) ℝ := A₀ * S
  have hA_col0 : ∀ i : Fin 3, A.1 i 0 = c₀ i := fun i ↦ by
    change (A₀.1 * Smat) i 0 = c₀ i
    simp [Matrix.mul_apply, Fin.sum_univ_three, Smat, hA₀_col0 i]
  have hA_mul : A.1 * A⁻¹.1 = 1 := congr_arg Units.val (mul_inv_cancel A)
  -- Transformed polynomials and resultant
  let φ := affineCompAlgEquiv A 0
  let F₂ := φ F
  let G₂ := φ G
  have hF₂ : F₂ ≠ 0 := fun h0 ↦ hF (φ.injective (by simpa [F₂] using h0))
  have hG₂ : G₂ ≠ 0 := fun h0 ↦ hG (φ.injective (by simpa [G₂] using h0))
  have hcop₂ : ∀ h : MvPolynomial (Fin 3) ℝ, Irreducible h → ¬ (h ∣ F₂ ∧ h ∣ G₂) := by
    intro h hirr ⟨⟨QF, hQF⟩, ⟨QG, hQG⟩⟩
    exact hcop (φ.symm h) ((MulEquiv.irreducible_iff φ.symm.toMulEquiv).mpr hirr)
      ⟨⟨φ.symm QF, by simpa [F₂, map_mul] using congr_arg φ.symm hQF⟩,
       ⟨φ.symm QG, by simpa [G₂, map_mul] using congr_arg φ.symm hQG⟩⟩
  set F' := MvPolynomial.finSuccEquiv ℝ 2 F₂
  set G' := MvPolynomial.finSuccEquiv ℝ 2 G₂
  have hnatDeg_eq : ∀ H : MvPolynomial (Fin 3) ℝ,
      MvPolynomial.eval c₀ (MvPolynomial.homogeneousComponent H.totalDegree H) ≠ 0 →
      (MvPolynomial.finSuccEquiv ℝ 2 (φ H)).natDegree = H.totalDegree := by
    intro H hHc₀
    have hle : (MvPolynomial.finSuccEquiv ℝ 2 (φ H)).natDegree ≤ H.totalDegree := by
      have h1 := natDegree_finSuccEquiv_le (φ H); rwa [totalDegree_affineCompAlgEquiv] at h1
    apply le_antisymm hle
    have hline_eq : (MvPolynomial.finSuccEquiv ℝ 2 (φ H)).map (MvPolynomial.eval ![0, 0]) =
        linePoly H 0 c₀ := by
      apply Polynomial.funext; intro t
      have h1 : ((MvPolynomial.finSuccEquiv ℝ 2 (φ H)).map (MvPolynomial.eval ![0, 0])).eval t =
          MvPolynomial.eval (Fin.cons t ![0, 0]) (φ H) := by
        simpa [Polynomial.eval_map] using
          (MvPolynomial.eval_eq_eval_mv_eval' ![0, 0] t (φ H)).symm
      rw [h1, eval_affineCompAlgEquiv, eval_linePoly]
      have harg : A.1.mulVec (Fin.cons t ![0, 0]) + 0 = 0 + t • c₀ := by
        ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA_col0 i]; ring
      rw [harg]
    have hcoeff_ne : (MvPolynomial.finSuccEquiv ℝ 2 (φ H)).coeff H.totalDegree ≠ 0 := fun h0 ↦
      hHc₀ (by rw [← coeff_linePoly_zero_eq_eval_homogeneousComponent, ← hline_eq,
        Polynomial.coeff_map, h0, map_zero])
    exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  have hF'deg : F'.natDegree = F.totalDegree := hnatDeg_eq F hc₀_F
  have hG'deg : G'.natDegree = G.totalDegree := hnatDeg_eq G hc₀_G
  set R : MvPolynomial (Fin 2) ℝ := F'.resultant G'
  have hR_ne : R ≠ 0 := resultant_finSuccEquiv_ne_zero hF₂ hcop₂
  have hR_deg : R.totalDegree ≤ F.totalDegree * G.totalDegree := by
    have h1 := totalDegree_resultant_le (f := F') (g := G') (m := F'.natDegree) (n := G'.natDegree)
      (fun k _ ↦ by
        have h : (F'.coeff k).totalDegree ≤ F₂.totalDegree - k :=
          coeff_finSuccEquiv_totalDegree_le F₂ k
        have htd : F₂.totalDegree = F.totalDegree := totalDegree_affineCompAlgEquiv A 0 F
        omega)
      (fun k _ ↦ by
        have h : (G'.coeff k).totalDegree ≤ G₂.totalDegree - k :=
          coeff_finSuccEquiv_totalDegree_le G₂ k
        have htd : G₂.totalDegree = G.totalDegree := totalDegree_affineCompAlgEquiv A 0 G
        omega)
    exact h1.trans_eq (by rw [hF'deg, hG'deg])
  -- Properties of transformed lines
  let p' (ℓ : L) : Fin 3 → ℝ := A⁻¹.1.mulVec (pL ℓ)
  let v' (ℓ : L) : Fin 3 → ℝ := A⁻¹.1.mulVec (vL ℓ)
  have hv'2_ne : ∀ ℓ : L, v' ℓ 2 ≠ 0 := by
    intro ℓ
    have hSinv : (S⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ).1 =
        !![1, 0, 0; 0, 1, 0; 0, -lam, 1] := by
      have hmul : Smat * !![1, 0, 0; 0, 1, 0; 0, -lam, 1] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_three]
      have h1 : (S⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ).1 =
          (S⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ).1 *
            (Smat * !![1, 0, 0; 0, 1, 0; 0, -lam, 1]) := by rw [hmul, Matrix.mul_one]
      have h2 : (S⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ).1 * Smat = 1 :=
        congr_arg Units.val (inv_mul_cancel S)
      rw [← Matrix.mul_assoc, h2, Matrix.one_mul] at h1
      exact h1
    have hv'_eq : v' ℓ = (S⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ).1.mulVec (w0 ℓ) := by
      have hinv : (A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ).1 = S⁻¹.1 * A₀⁻¹.1 :=
        congr_arg Units.val (mul_inv_rev A₀ S)
      simp only [v', w0, hinv, Matrix.mulVec_mulVec]
    have hv'2 : v' ℓ 2 = -lam * w0 ℓ 1 + w0 ℓ 2 := by
      rw [hv'_eq, hSinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hv'2]; intro h0
    rcases hw0_proj ℓ with h1 | h2
    · apply hlam; refine Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left h1]; field_simp [h1]; linarith
    · by_cases h1 : w0 ℓ 1 = 0
      · rw [h1, mul_zero, zero_add] at h0; exact h2 h0
      · apply hlam; refine Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, ?_⟩
        rw [ite_eq_left h1]; field_simp [h1]; linarith
  -- Leading coeff of `R` as polynomial in `X₀` over `ℝ[X₁]`
  set R_poly := MvPolynomial.finSuccEquiv ℝ 1 R
  have hR_poly_ne : R_poly ≠ 0 := fun h0 ↦
    hR_ne ((MvPolynomial.finSuccEquiv ℝ 1).injective (by simpa [R_poly] using h0))
  set R_lc : MvPolynomial (Fin 1) ℝ := R_poly.leadingCoeff
  have hR_lc_ne : R_lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR_poly_ne
  let R_lc_uni : ℝ[X] := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) R_lc
  have hR_lc_uni_eval : ∀ c : ℝ, R_lc_uni.eval c = MvPolynomial.eval ![c] R_lc := fun c ↦ by
    have h1 : ∀ P : MvPolynomial (Fin 1) ℝ,
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℝ[X])) P).eval c =
          MvPolynomial.eval ![c] P := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => simp only [map_add, Polynomial.eval_add] at hf hg ⊢; rw [hf, hg]
      | mul_X f i hf =>
        fin_cases i
        simp only [map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, Polynomial.eval_X,
          MvPolynomial.eval_X]
        rw [hf]; rfl
    exact h1 R_lc
  have hR_lc_uni_ne : R_lc_uni ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := exists_eval_ne_zero hR_lc_ne
    have hy1 : y = ![y 0] := by ext i; fin_cases i; rfl
    rw [hy1, ← hR_lc_uni_eval, h0, Polynomial.eval_zero] at hy; exact hy rfl
  -- Projected 2D lines `π(ℓ)` in `(X₁, X₂)` are pairwise distinct
  let projLine (ℓ : L) : Set (Fin 2 → ℝ) :=
    {u | ∃ t : ℝ, u = ![p' ℓ 1, p' ℓ 2] + t • ![v' ℓ 1, v' ℓ 2]}
  have hproj_isLine : ∀ ℓ : L, IsAffineLine (projLine ℓ) := fun ℓ ↦
    ⟨![p' ℓ 1, p' ℓ 2], ![v' ℓ 1, v' ℓ 2],
      fun h0 ↦ hv'2_ne ℓ (by simpa using congr_fun h0 (1 : Fin 2)), rfl⟩
  have hproj_inj : Function.Injective projLine := by
    intro ℓ₁ ℓ₂ heq; by_contra hne
    have hm1 : ![p' ℓ₂ 1, p' ℓ₂ 2] ∈ projLine ℓ₁ := by rw [heq]; exact ⟨0, by simp⟩
    have hm2 : ![p' ℓ₂ 1 + v' ℓ₂ 1, p' ℓ₂ 2 + v' ℓ₂ 2] ∈ projLine ℓ₁ := by
      rw [heq]; refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp
    rcases hm1 with ⟨t₁, ht₁⟩; rcases hm2 with ⟨t₂, ht₂⟩
    have hAe0 : A.1.mulVec ![1, 0, 0] = c₀ := by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA_col0 i]
    have hp_diff : pL ℓ₂ - pL ℓ₁ =
        t₁ • vL ℓ₁ + (p' ℓ₂ 0 - p' ℓ₁ 0 - t₁ * v' ℓ₁ 0) • c₀ := by
      have hvec : p' ℓ₂ - p' ℓ₁ =
          t₁ • v' ℓ₁ + (p' ℓ₂ 0 - p' ℓ₁ 0 - t₁ * v' ℓ₁ 0) • ![1, 0, 0] := by
        ext i; fin_cases i
        · simp
        · have := congr_fun ht₁ 0; simp at this ⊢; linarith
        · have := congr_fun ht₁ 1; simp at this ⊢; linarith
      have happly := congr_arg A.1.mulVec hvec
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, p', v',
        Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec, hAe0] at happly
      exact happly
    have hv_eq : vL ℓ₂ =
        (t₂ - t₁) • vL ℓ₁ + (v' ℓ₂ 0 - (t₂ - t₁) * v' ℓ₁ 0) • c₀ := by
      have hvec : v' ℓ₂ =
          (t₂ - t₁) • v' ℓ₁ + (v' ℓ₂ 0 - (t₂ - t₁) * v' ℓ₁ 0) • ![1, 0, 0] := by
        ext i; fin_cases i
        · simp
        · have h1 := congr_fun ht₁ 0; have h2 := congr_fun ht₂ 0; simp at h1 h2 ⊢; linarith
        · have h1 := congr_fun ht₁ 1; have h2 := congr_fun ht₂ 1; simp at h1 h2 ⊢; linarith
      have happly := congr_arg A.1.mulVec hvec
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, v', Matrix.mulVec_mulVec, hA_mul,
        Matrix.one_mulVec, hAe0] at happly
      exact happly
    apply hc₀_pair ℓ₁ ℓ₂ hne; unfold pairNormal; split_ifs
    · rw [hv_eq]; simp [cross3, dotProduct, Fin.sum_univ_three]; ring
    · rw [hp_diff]; simp [cross3, dotProduct, Fin.sum_univ_three]; ring
  -- Choose `c` avoiding roots of `R_lc_uni` and intersection heights
  let interHeight (q : L × L) : ℝ :=
    if h : ∃ u : Fin 2 → ℝ, u ∈ projLine q.1 ∧ u ∈ projLine q.2 then (Classical.choose h) 1 else 0
  let badC : Finset ℝ := R_lc_uni.roots.toFinset ∪ offDiag.image interHeight
  obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff badC.finite_toSet).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and, badC, Finset.mem_union,
    Multiset.mem_toFinset, not_or] at hc
  let R_c : ℝ[X] := R_poly.map (MvPolynomial.eval ![c])
  have hR_c_ne : R_c ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : ℝ[X] ↦ q.coeff R_poly.natDegree) h0
    simp only [R_c, Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
    change MvPolynomial.eval ![c] R_lc = 0 at hcoeff
    rw [← hR_lc_uni_eval] at hcoeff
    exact hc.1 ((Polynomial.mem_roots hR_lc_uni_ne).mpr hcoeff)
  have hR_c_deg : R_c.natDegree ≤ F.totalDegree * G.totalDegree :=
    Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv_le R).trans hR_deg)
  -- Slice each line with `{X₂ = c}`
  let tSlice (ℓ : L) : ℝ := (c - p' ℓ 2) / v' ℓ 2
  let qSlice (ℓ : L) : Fin 3 → ℝ := p' ℓ + tSlice ℓ • v' ℓ
  have hqSlice_2 : ∀ ℓ : L, qSlice ℓ 2 = c := fun ℓ ↦ by
    simp only [qSlice, tSlice, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ (hv'2_ne ℓ)]; ring
  have hqSlice_mem : ∀ ℓ : L, A.1.mulVec (qSlice ℓ) ∈ (ℓ : Set (Fin 3 → ℝ)) := fun ℓ ↦ by
    rw [hpv_eq ℓ]; refine ⟨tSlice ℓ, ?_⟩
    simp only [qSlice, Matrix.mulVec_add, Matrix.mulVec_smul, p', v', Matrix.mulVec_mulVec,
      hA_mul, Matrix.one_mulVec]; rfl
  have hroot : ∀ ℓ : L, qSlice ℓ 1 ∈ R_c.roots.toFinset := fun ℓ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_c_ne, Polynomial.IsRoot.def]
    have hcons : qSlice ℓ = Fin.cons (qSlice ℓ 0) ![qSlice ℓ 1, c] := by
      ext i; fin_cases i <;> [rfl; rfl; exact hqSlice_2 ℓ]
    have hF_ev : MvPolynomial.eval (Fin.cons (qSlice ℓ 0) ![qSlice ℓ 1, c]) F₂ = 0 := by
      rw [← hcons, eval_affineCompAlgEquiv, add_zero]; exact hLF ℓ ℓ.2 _ (hqSlice_mem ℓ)
    have hG_ev : MvPolynomial.eval (Fin.cons (qSlice ℓ 0) ![qSlice ℓ 1, c]) G₂ = 0 := by
      rw [← hcons, eval_affineCompAlgEquiv, add_zero]; exact hLG ℓ ℓ.2 _ (hqSlice_mem ℓ)
    have hF'pos : F'.natDegree ≠ 0 := by omega
    have hR_ev : MvPolynomial.eval ![qSlice ℓ 1, c] R = 0 :=
      eval_resultant_eq_zero_of_common_root (Or.inl hF'pos) hF_ev hG_ev
    have hRc_ev : R_c.eval (qSlice ℓ 1) = MvPolynomial.eval ![qSlice ℓ 1, c] R := by
      have hcons2 : Fin.cons (qSlice ℓ 1) ![c] = ![qSlice ℓ 1, c] := by
        ext i; fin_cases i <;> rfl
      rw [← hcons2]
      simpa [R_c, R_poly, Polynomial.eval_map] using
        (MvPolynomial.eval_eq_eval_mv_eval' ![c] (qSlice ℓ 1) R).symm
    rw [hRc_ev, hR_ev]
  have hinj_slice : Function.Injective (fun ℓ : L ↦ qSlice ℓ 1) := by
    intro ℓ₁ ℓ₂ heq; by_contra hne
    let u : Fin 2 → ℝ := ![qSlice ℓ₁ 1, c]
    have hu1 : u ∈ projLine ℓ₁ := ⟨tSlice ℓ₁, by
      ext i; fin_cases i <;> simp [u, ← hqSlice_2 ℓ₁, qSlice]⟩
    have hu2 : u ∈ projLine ℓ₂ := ⟨tSlice ℓ₂, by
      ext i; fin_cases i <;> simp [u, heq, ← hqSlice_2 ℓ₂, qSlice]⟩
    have hex : ∃ w : Fin 2 → ℝ, w ∈ projLine ℓ₁ ∧ w ∈ projLine ℓ₂ := ⟨u, hu1, hu2⟩
    have hchoose := Classical.choose_spec hex
    have hu_eq : Classical.choose hex = u :=
      (hproj_isLine ℓ₁).card_inter_le_one (hproj_isLine ℓ₂)
        (fun h ↦ hne (hproj_inj h)) _ _ hchoose.1 hchoose.2 hu1 hu2
    apply hc.2
    refine Finset.mem_image.mpr ⟨(ℓ₁, ℓ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
    simp only [interHeight, dite_eq_left hex, hu_eq, u, Matrix.cons_val_one, Matrix.cons_val_zero]
  calc L.card
      = (Finset.univ : Finset L).card := by simp
    _ = ((Finset.univ : Finset L).image fun ℓ : L ↦ qSlice ℓ 1).card :=
        (Finset.card_image_of_injective _ hinj_slice).symm
    _ ≤ R_c.roots.toFinset.card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨ℓ, _, rfl⟩; exact hroot ℓ
    _ ≤ R_c.roots.card := Multiset.toFinset_card_le _
    _ ≤ R_c.natDegree := Polynomial.card_roots' R_c
    _ ≤ F.totalDegree * G.totalDegree := hR_c_deg

/-! ### Open-Patch Divisibility via Resultant -/

/-- **Open-Patch Divisibility via Resultant.** If `f ∈ ℝ[X₀, X₁, X₂]` is irreducible with
`∂₂ f ≠ 0`, and `Q ∈ ℝ[X₀, X₁, X₂]` vanishes together with `f` on a graph `z = φ(x, y)` over a
nonempty open ball `Metric.ball w₀ r ⊆ ℝ²`, then `f ∣ Q`. -/
theorem dvd_of_vanish_on_graph_ball {f Q : MvPolynomial (Fin 3) ℝ}
    (hf : Irreducible f) (hpderiv : MvPolynomial.pderiv 2 f ≠ 0)
    {w₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {φ : (Fin 2 → ℝ) → ℝ}
    (hfφ : ∀ w ∈ Metric.ball w₀ r, MvPolynomial.eval ![w 0, w 1, φ w] f = 0)
    (hQφ : ∀ w ∈ Metric.ball w₀ r, MvPolynomial.eval ![w 0, w 1, φ w] Q = 0) :
    f ∣ Q := by
  by_contra hndvd
  have hQ0 : Q ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero f)
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let re : MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 3) ℝ := MvPolynomial.renameEquiv ℝ e
  set f₁ := re f
  set Q₁ := re Q
  have hf₁0 : f₁ ≠ 0 := fun h0 ↦ hf.ne_zero (re.injective (by simpa [f₁] using h0))
  have hQ₁0 : Q₁ ≠ 0 := fun h0 ↦ hQ0 (re.injective (by simpa [Q₁] using h0))
  have hcop₁ : ∀ h : MvPolynomial (Fin 3) ℝ, Irreducible h → ¬ (h ∣ f₁ ∧ h ∣ Q₁) := by
    intro h hirr ⟨⟨Pf, hPf⟩, ⟨PQ, hPQ⟩⟩
    have hirr' : Irreducible (re.symm h) := (MulEquiv.irreducible_iff re.symm.toMulEquiv).mpr hirr
    have hdf' : re.symm h ∣ f := ⟨re.symm Pf, by simpa [f₁, map_mul] using congr_arg re.symm hPf⟩
    have hdQ' : re.symm h ∣ Q := ⟨re.symm PQ, by simpa [Q₁, map_mul] using congr_arg re.symm hPQ⟩
    exact hndvd ((hirr'.associated_of_dvd hf hdf').dvd_iff_dvd_left.mp hdQ')
  set f' := MvPolynomial.finSuccEquiv ℝ 2 f₁
  set Q' := MvPolynomial.finSuccEquiv ℝ 2 Q₁
  have hf'_deg : f'.natDegree ≠ 0 := by
    intro hdeg0; apply hpderiv
    have hf'_C : f' = Polynomial.C (f'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcoeff0 : ∀ s : Fin 3 →₀ ℕ, s 2 ≠ 0 → f.coeff s = 0 := by
      intro s hs2
      let s' : Fin 3 →₀ ℕ := s.mapDomain e
      have hs'0 : s' 0 = s 2 := by
        have h := Finsupp.mapDomain_apply_of_injective e.injective s 2
        simpa [s', e] using h
      have hcf : f₁.coeff s' = f.coeff s := MvPolynomial.coeff_rename_mapDomain e e.injective f s
      rw [← hcf]
      have hcons : Finsupp.cons (s' 0) (Finsupp.tail s') = s' := by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      have h1 := MvPolynomial.finSuccEquiv_coeff_coeff (Finsupp.tail s') f₁ (s' 0)
      rw [hcons] at h1
      rw [← h1]
      change (f'.coeff (s' 0)).coeff (Finsupp.tail s') = 0
      rw [hf'_C, Polynomial.coeff_C, ite_eq_right (by omega), AddMonoidAlgebra.coeff_zero]
      rfl
    apply MvPolynomial.ext
    intro s
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    have hne0 : (s + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 ≠ 0 := by simp
    rw [hcoeff0 _ hne0, zero_mul]; rfl
  have hres_ne : f'.resultant Q' ≠ 0 := resultant_finSuccEquiv_ne_zero hf₁0 hcop₁
  have hres_van : ∀ w ∈ Metric.ball w₀ r, MvPolynomial.eval w (f'.resultant Q') = 0 := by
    intro w hw
    have hcomp : (Fin.cons (φ w) w) ∘ e = ![w 0, w 1, φ w] := by ext i; fin_cases i <;> rfl
    have hf₁_ev : MvPolynomial.eval (Fin.cons (φ w) w) f₁ = 0 := by
      change MvPolynomial.eval (Fin.cons (φ w) w) (MvPolynomial.rename e f) = 0
      rw [MvPolynomial.eval_rename, hcomp]; exact hfφ w hw
    have hQ₁_ev : MvPolynomial.eval (Fin.cons (φ w) w) Q₁ = 0 := by
      change MvPolynomial.eval (Fin.cons (φ w) w) (MvPolynomial.rename e Q) = 0
      rw [MvPolynomial.eval_rename, hcomp]; exact hQφ w hw
    exact eval_resultant_eq_zero_of_common_root (Or.inl hf'_deg) hf₁_ev hQ₁_ev
  exact hres_ne (eq_zero_of_eval_eq_zero_on_ball hr hres_van)

end PaperLib.Configuration
