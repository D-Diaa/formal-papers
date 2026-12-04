module

public import PaperLib.LinearAlgebra.Matrix.CircuitImbalance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev

/-!
# Cycle-Free Vectors and Circuit-Imbalance Hoffman Proximity Bounds

Cycle-free vectors, generalized path-circuit decompositions on `extendedSubspace A`, quantitative
proximity bounds in terms of `circuitImbalance (extendedSubspace A)`, the nonzero matrix lower
bound, and box-constrained Hoffman proximity bounds (including Euclidean fiber bounds), proved
entirely under standard Lean axioms.

## Main definitions

* `PaperLib.CircuitImbalance.IsCycleFree`: cycle-freeness predicate with respect to `A` (no nonzero
  vector in `ker A` conforms to `z`).
* `PaperLib.CircuitImbalance.extendedVec`: the graph vector `(z, A *ᵥ z) : n ⊕ m → R`.

## Main results

* `PaperLib.CircuitImbalance.isCycleFree_zero`, `PaperLib.CircuitImbalance.isCycleFree_neg_iff`,
  `PaperLib.CircuitImbalance.isCycleFree_smul_iff`,
  `PaperLib.CircuitImbalance.isCycleFree_of_conformsTo_of_isCycleFree`,
  `PaperLib.CircuitImbalance.isCycleFree_of_dotProduct_eq_zero`,
  `PaperLib.CircuitImbalance.isCycleFree_of_eq_of_dotProduct_eq_zero`: algebraic closure and
  orthogonality criteria for cycle-freeness.
* `PaperLib.CircuitImbalance.extendedVec_mem_extendedSubspace`,
  `PaperLib.CircuitImbalance.eq_extendedVec_of_mem_extendedSubspace`,
  `PaperLib.CircuitImbalance.conformsTo_extendedVec_iff`: correspondence between `extendedVec A`
  and `extendedSubspace A`.
* `PaperLib.CircuitImbalance.linearIndepOn_col_of_elementary_extendedSubspace`,
  `PaperLib.CircuitImbalance.card_support_le_of_elementary_extendedSubspace`,
  `PaperLib.CircuitImbalance.exists_conformal_elementaryVector_sum_extendedSubspace_of_isCycleFree`:
  column linear independence, support-size bound `≤ Fintype.card m`, and conformal decomposition of
  cycle-free vectors into outer elementary vectors of `extendedSubspace A`.
* `PaperLib.CircuitImbalance.abs_le_extendedSubspace_circuitImbalance_mul_l1Norm`,
  `PaperLib.CircuitImbalance.l2Norm_le_sqrt_card_mul_extendedSubspace_circuitImbalance_mul_l1Norm`,
  `PaperLib.CircuitImbalance.l2Norm_le_card_mul_extendedSubspace_circuitImbalance_mul_l2Norm`:
  `ℓ_∞`, `(ℓ_2, ℓ_1)`, and `(ℓ_2, ℓ_2)` proximity bounds controlled by
  `circuitImbalance (extendedSubspace A)`.
* `PaperLib.CircuitImbalance.one_le_card_mul_extendedSubspace_circuitImbalance_mul_l1Norm`: nonzero
  matrix lower bound `1 ≤ n * κ(ker (A | -Iₘ)) * ‖A‖₁`.
* `PaperLib.CircuitImbalance.exists_cycleFree_sub_mem_box`,
  `PaperLib.CircuitImbalance.exists_cycleFree_sub_mem_nonneg_box`,
  `PaperLib.CircuitImbalance.exists_euclidean_fiber_hoffman_bound`: box-constrained Hoffman
  proximity bounds via Euclidean projection onto `{y ∈ [ℓ, u] | A *ᵥ y = b}`.

## References

* J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011.
  doi:10.1093/acprof:oso/9780198566946.001.0001
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  doi:10.1017/cbo9781139020411
* F. Ekbatani, B. Natura, and L. A. Végh, *Circuit imbalance measures and linear programming*, in
  *Surveys in Combinatorics 2022*, London Math. Soc. Lecture Note Ser. 481, Cambridge University
  Press, 2022, pp. 64–114. doi:10.1017/9781009093927.004
* A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, J. Res. Nat. Bur.
  Standards 49 (1952), 263–265. doi:10.6028/jres.049.027
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace PaperLib.CircuitImbalance

/-! ### Cycle-free vectors and extended subspace vectors -/

section CycleFree

/-- A vector `z : n → R` is *cycle-free with respect to `A`* if no nonzero vector in `ker A`
conforms to `z`. -/
def IsCycleFree {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]
    (A : Matrix m n R) (z : n → R) : Prop :=
  ∀ y ∈ LinearMap.ker A.mulVecLin, y ≠ 0 → ¬ ConformsTo y z

theorem isCycleFree_def {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]
    (A : Matrix m n R) (z : n → R) :
    IsCycleFree A z ↔ ∀ y ∈ LinearMap.ker A.mulVecLin, y ≠ 0 → ¬ ConformsTo y z := Iff.rfl

@[grind =]
theorem isCycleFree_iff {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]
    {A : Matrix m n R} {z : n → R} :
    IsCycleFree A z ↔ ∀ y ∈ LinearMap.ker A.mulVecLin, y ≠ 0 → ¬ ConformsTo y z := Iff.rfl

/-- The zero vector is cycle-free with respect to any matrix `A`. -/
theorem isCycleFree_zero {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]
    (A : Matrix m n R) : IsCycleFree A (0 : n → R) := by
  intro y _ hy0 hyz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
  have hlt := hyz.mul_pos hi
  simp only [Pi.zero_apply, zero_mul] at hlt
  exact lt_irrefl 0 hlt

/-- Negation preserves cycle-freeness with respect to `A`. -/
theorem isCycleFree_neg_iff {m n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    (A : Matrix m n R) (z : n → R) : IsCycleFree A (-z) ↔ IsCycleFree A z := by
  have hneg : ∀ y z' : n → R, ConformsTo (-y) (-z') ↔ ConformsTo y z' := fun y z' ↦ by
    simp only [conformsTo_iff, Pi.neg_apply, neg_ne_zero, neg_mul_neg]
  refine ⟨fun hz y hy hy0 hyz ↦ hz (-y) ((LinearMap.ker A.mulVecLin).neg_mem hy)
    (neg_ne_zero.mpr hy0) ((hneg y z).mpr hyz),
    fun hz y hy hy0 hyz ↦ hz (-y) ((LinearMap.ker A.mulVecLin).neg_mem hy)
    (neg_ne_zero.mpr hy0) ?_⟩
  exact (hneg (-y) z).mp (by simpa only [neg_neg] using hyz)

/-- Nonzero scalar multiplication preserves cycle-freeness over a strict ordered ring. -/
theorem isCycleFree_smul_iff {m n R : Type*} [Fintype n] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : Matrix m n R) (z : n → R) {c : R} (hc : c ≠ 0) :
    IsCycleFree A (c • z) ↔ IsCycleFree A z := by
  have hpos : ∀ {d : R}, 0 < d → ∀ w : n → R,
      IsCycleFree A (d • w) ↔ IsCycleFree A w := by
    intro d hd w
    have hconf : ∀ y : n → R, ConformsTo y (d • w) ↔ ConformsTo y w := fun y ↦ by
      simp only [conformsTo_iff, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact forall₂_congr fun i _ ↦ mul_pos_iff_of_pos_left hd
    exact ⟨fun hw y hy hy0 hyw ↦ hw y hy hy0 ((hconf y).mpr hyw),
      fun hw y hy hy0 hyw ↦ hw y hy hy0 ((hconf y).mp hyw)⟩
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · have heq : c • z = (-c) • (-z) := by simp [smul_neg, neg_smul]
    rw [heq, hpos (neg_pos.mpr hlt), isCycleFree_neg_iff]
  · exact absurd rfl hc
  · exact hpos hgt z

/-- Any vector conforming to a cycle-free vector is also cycle-free. -/
theorem isCycleFree_of_conformsTo_of_isCycleFree {m n R : Type*} [Fintype n] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix m n R} {w z : n → R}
    (hwz : ConformsTo w z) (hz : IsCycleFree A z) : IsCycleFree A w :=
  fun y hy hy0 hyw ↦ hz y hy hy0 (hyw.trans hwz)

/-- Any vector orthogonal to `ker A` is cycle-free with respect to `A`. -/
theorem isCycleFree_of_dotProduct_eq_zero {m n R : Type*} [Fintype n] [CommSemiring R]
    [PartialOrder R] [IsOrderedAddMonoid R] {A : Matrix m n R} {z : n → R}
    (hz : ∀ y ∈ LinearMap.ker A.mulVecLin, dotProduct z y = 0) : IsCycleFree A z := by
  intro y hy hy0 hyz
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
  have hpos : 0 < z i₀ * y i₀ := hyz.mul_pos hi₀
  have hsum : z i₀ * y i₀ ≤ dotProduct z y :=
    Finset.single_le_sum (fun i _ ↦ hyz.mul_nonneg i) (Finset.mem_univ i₀)
  exact lt_irrefl (0 : R) (hpos.trans_le (hsum.trans_eq (hz y hy)))

/-- Any vector equal to a vector orthogonal to `ker A` is cycle-free with respect to `A`. -/
theorem isCycleFree_of_eq_of_dotProduct_eq_zero {m n R : Type*} [Fintype n] [CommSemiring R]
    [PartialOrder R] [IsOrderedAddMonoid R] {A : Matrix m n R} {z v : n → R}
    (hzv : z = v) (hv : ∀ y ∈ LinearMap.ker A.mulVecLin, dotProduct v y = 0) :
    IsCycleFree A z :=
  hzv ▸ isCycleFree_of_dotProduct_eq_zero hv

end CycleFree

section ExtendedVec

/-- The extended vector `(z, A *ᵥ z) : n ⊕ m → R` in the graph of `A`. -/
def extendedVec {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (z : n → R) : n ⊕ m → R :=
  Sum.elim z (A *ᵥ z)

theorem extendedVec_def {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (z : n → R) :
    extendedVec A z = Sum.elim z (A *ᵥ z) := by
  rw [extendedVec]

@[simp, grind =]
theorem extendedVec_inl {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (z : n → R) (j : n) :
    extendedVec A z (Sum.inl j) = z j := by
  rw [extendedVec_def, Sum.elim_inl]

@[simp, grind =]
theorem extendedVec_inr {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (z : n → R) (i : m) :
    extendedVec A z (Sum.inr i) = (A *ᵥ z) i := by
  rw [extendedVec_def, Sum.elim_inr]

@[simp, grind =]
theorem extendedVec_comp_inl {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (z : n → R) :
    extendedVec A z ∘ Sum.inl = z := by
  ext j
  rw [Function.comp_apply, extendedVec_inl]

@[simp, grind =]
theorem extendedVec_comp_inr {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) (z : n → R) :
    extendedVec A z ∘ Sum.inr = A *ᵥ z := by
  ext i
  rw [Function.comp_apply, extendedVec_inr]

@[simp]
theorem extendedVec_zero {m n R : Type*} [Fintype n] [Semiring R]
    (A : Matrix m n R) : extendedVec A (0 : n → R) = 0 := by
  ext (j | i) <;> simp

/-- Every extended vector `(z, A *ᵥ z)` belongs to `extendedSubspace A`. -/
theorem extendedVec_mem_extendedSubspace {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (z : n → ℝ) : extendedVec A z ∈ extendedSubspace A := by
  rw [mem_extendedSubspace_iff]; rfl

/-- Any vector `w ∈ extendedSubspace A` equals `extendedVec A (w ∘ Sum.inl)`. -/
theorem eq_extendedVec_of_mem_extendedSubspace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {A : Matrix m n ℝ} {w : n ⊕ m → ℝ} (hw : w ∈ extendedSubspace A) :
    w = extendedVec A (w ∘ Sum.inl) := by
  have h := mem_extendedSubspace_iff.mp hw
  ext (j | i)
  · rfl
  · exact (congrFun h i).symm

/-- Conformity of extended vectors splits into conformity on `z` and on `A *ᵥ z`. -/
theorem conformsTo_extendedVec_iff {m n R : Type*} [Fintype n] [Semiring R] [LT R]
    (A : Matrix m n R) (y z : n → R) :
    ConformsTo (extendedVec A y) (extendedVec A z) ↔
      ConformsTo y z ∧ ConformsTo (A *ᵥ y) (A *ᵥ z) := by
  simp only [conformsTo_iff, Sum.forall, extendedVec_inl, extendedVec_inr]

/-- For any outer elementary vector `w` of `extendedSubspace A` (`w ∘ Sum.inr ≠ 0`), the columns
of `A` indexed by `Function.support (w ∘ Sum.inl)` are linearly independent. -/
theorem linearIndepOn_col_of_elementary_extendedSubspace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {A : Matrix m n ℝ} {w : n ⊕ m → ℝ}
    (hw : IsElementaryVector (extendedSubspace A) w) (hwr : w ∘ Sum.inr ≠ 0) :
    LinearIndepOn ℝ A.col (Function.support (w ∘ Sum.inl)) := by
  classical
  rw [linearIndepOn_iff]
  intro c hc hsum
  let u : n → ℝ := fun j ↦ c j
  have hu_sub : Function.support u ⊆ Function.support (w ∘ Sum.inl) := fun j hj ↦
    hc (Finsupp.mem_support_iff.mpr hj)
  have hu_ker : A *ᵥ u = 0 := by
    have hmul : A *ᵥ u = ∑ j ∈ Finset.univ, u j • A.col j := by
      ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
    have hfin : (∑ j ∈ Finset.univ, u j • A.col j) = ∑ j ∈ c.support, c j • A.col j := by
      rw [← Finset.sum_subset (Finset.subset_univ c.support)]
      intro j _ hjc
      simp [u, Finsupp.notMem_support_iff.mp hjc]
    rw [hmul, hfin]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hsum
  let v : n ⊕ m → ℝ := extendedVec A u
  have hv_mem : v ∈ extendedSubspace A := extendedVec_mem_extendedSubspace A u
  have hv_sub : Function.support v ⊆ Function.support w := by
    rintro (j | i) hj
    · exact hu_sub (by simpa [v] using hj)
    · exfalso; apply hj; simp [v, hu_ker]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hwr
  have hv0 : v = 0 := by
    by_contra hvne
    have hsupp := hw.support_minimal hv_mem hvne hv_sub
    have hi₀_mem : Sum.inr i₀ ∈ Function.support w := hi₀
    rw [← hsupp] at hi₀_mem
    exact hi₀_mem (by simp [v, hu_ker])
  ext j
  exact congrFun hv0 (Sum.inl j)

/-- For any outer elementary vector `w` of `extendedSubspace A` (`w ∘ Sum.inr ≠ 0`), the support
of its `n`-component has cardinality at most `Fintype.card m`. -/
theorem card_support_le_of_elementary_extendedSubspace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {A : Matrix m n ℝ} {w : n ⊕ m → ℝ}
    (hw : IsElementaryVector (extendedSubspace A) w) (hwr : w ∘ Sum.inr ≠ 0) :
    (Function.support (w ∘ Sum.inl)).ncard ≤ Fintype.card m := by
  classical
  have hcard : Fintype.card (↥(Function.support (w ∘ Sum.inl))) ≤
      Module.finrank ℝ (m → ℝ) :=
    (linearIndepOn_col_of_elementary_extendedSubspace hw hwr).linearIndependent
      |>.fintype_card_le_finrank
  rw [Module.finrank_pi] at hcard
  simpa [Set.ncard_eq_toFinset_card'] using hcard

/-- **Generalized path-circuit decomposition of cycle-free vectors**: any cycle-free vector `z`
admits a conformal decomposition `z = ∑ k, g k` into `h ≤ Fintype.card n + Fintype.card m` outer
elementary vectors `extendedVec A (g k)` of `extendedSubspace A`, each satisfying
`A *ᵥ g k ≠ 0`. -/
theorem exists_conformal_elementaryVector_sum_extendedSubspace_of_isCycleFree
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℝ} {z : n → ℝ} (hz : IsCycleFree A z) :
    ∃ (h : ℕ) (g : Fin h → (n → ℝ)),
      h ≤ Fintype.card n + Fintype.card m ∧
      z = ∑ k, g k ∧
      (∀ k, IsElementaryVector (extendedSubspace A) (extendedVec A (g k))) ∧
      (∀ k, ConformsTo (g k) z) ∧
      (∀ k, ConformsTo (A *ᵥ g k) (A *ᵥ z)) ∧
      (∀ k, A *ᵥ g k ≠ 0) := by
  obtain ⟨h, w, hh, hw_sum, hw_elem, hw_conf, -⟩ :=
    exists_conformal_elementaryVector_sum (extendedSubspace A)
      (extendedVec_mem_extendedSubspace A z)
  let g : Fin h → (n → ℝ) := fun k ↦ w k ∘ Sum.inl
  have hw_eq : ∀ k, w k = extendedVec A (g k) := fun k ↦
    eq_extendedVec_of_mem_extendedSubspace (hw_elem k).mem
  have hg_sum : z = ∑ k, g k := by
    ext j
    have hj := congrFun hw_sum (Sum.inl j)
    simpa [g] using hj
  have hg_elem : ∀ k, IsElementaryVector (extendedSubspace A) (extendedVec A (g k)) :=
    fun k ↦ hw_eq k ▸ hw_elem k
  have hg_conf : ∀ k, ConformsTo (g k) z ∧ ConformsTo (A *ᵥ g k) (A *ᵥ z) := fun k ↦
    (conformsTo_extendedVec_iff A (g k) z).mp (hw_eq k ▸ hw_conf k)
  have hg_outer : ∀ k, A *ᵥ g k ≠ 0 := fun k h0 ↦ by
    have hgker : g k ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, h0]
    have hg0 : g k ≠ 0 := fun h0' ↦ (hg_elem k).ne_zero (by
      ext (j | i)
      · simp [h0']
      · simp [h0])
    exact hz (g k) hgker hg0 (hg_conf k).1
  exact ⟨h, g, by simpa [Fintype.card_sum] using hh, hg_sum, hg_elem,
    fun k ↦ (hg_conf k).1, fun k ↦ (hg_conf k).2, hg_outer⟩

end ExtendedVec

/-! ### Cycle-free proximity bounds -/

section ProximityBounds

private lemma abs_sum_mulVec_eq_sum_abs {m n h : Type*} [Fintype n] [Fintype h]
    (A : Matrix m n ℝ) {z : n → ℝ} {g : h → (n → ℝ)}
    (hz : z = ∑ k, g k) (hconf : ∀ k, ConformsTo (A *ᵥ g k) (A *ᵥ z)) (i : m) :
    |(A *ᵥ z) i| = ∑ k, |(A *ᵥ g k) i| := by
  have hmul : A *ᵥ z = ∑ k, A *ᵥ g k := by
    rw [hz, ← Matrix.mulVecLin_apply, map_sum]
    rfl
  exact ConformsTo.abs_sum_eq hmul (fun k _ ↦ hconf k) i

/-- **Cycle-free `ℓ_∞` proximity bound**: for any cycle-free vector `z` with respect to `A`,
every coordinate satisfies `|z j| ≤ κ(ker (A | -Iₘ)) * ∑ i, |(A *ᵥ z) i|`. -/
theorem abs_le_extendedSubspace_circuitImbalance_mul_l1Norm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) {z : n → ℝ} (hz : IsCycleFree A z) (j : n) :
    |z j| ≤ circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ z) i| := by
  obtain ⟨h, g, -, hz_sum, hg_elem, hg_conf, hAz_conf, hAz_ne⟩ :=
    exists_conformal_elementaryVector_sum_extendedSubspace_of_isCycleFree hz
  have hterm : ∀ k : Fin h,
      |g k j| ≤ circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i| := fun k ↦ by
    obtain ⟨i_k, hi_k⟩ := Function.ne_iff.mp (hAz_ne k)
    have hle := (hg_elem k).abs_le_circuitImbalance_mul
      (i := Sum.inr i_k) (by simpa using hi_k) (Sum.inl j)
    simp only [extendedVec_inl, extendedVec_inr] at hle
    have hsum_le : |(A *ᵥ g k) i_k| ≤ ∑ i, |(A *ᵥ g k) i| :=
      Finset.single_le_sum (f := fun i ↦ |(A *ᵥ g k) i|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i_k)
    have hκ : 0 ≤ circuitImbalance (extendedSubspace A) :=
      (circuitImbalance_pos (extendedSubspace A)).le
    exact hle.trans (mul_le_mul_of_nonneg_left hsum_le hκ)
  calc
    |z j| = ∑ k, |g k j| := ConformsTo.abs_sum_eq hz_sum (fun k _ ↦ hg_conf k) j
    _ ≤ ∑ k, circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i| :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = circuitImbalance (extendedSubspace A) * ∑ k, ∑ i, |(A *ᵥ g k) i| := by
        rw [← Finset.mul_sum]
    _ = circuitImbalance (extendedSubspace A) * ∑ i, ∑ k, |(A *ᵥ g k) i| := by
        rw [Finset.sum_comm]
    _ = circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ z) i| := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦
          (abs_sum_mulVec_eq_sum_abs A hz_sum hAz_conf i).symm

/-- **Cycle-free `(ℓ_2, ℓ_1)` proximity bound**: for any cycle-free vector `z` with respect to
`A`, `‖z‖₂ ≤ √m * κ(ker (A | -Iₘ)) * ‖A *ᵥ z‖₁`. -/
theorem l2Norm_le_sqrt_card_mul_extendedSubspace_circuitImbalance_mul_l1Norm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) {z : n → ℝ} (hz : IsCycleFree A z) :
    Real.sqrt (∑ j, z j ^ 2) ≤
      Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
        ∑ i, |(A *ᵥ z) i| := by
  classical
  obtain ⟨h, g, -, hz_sum, hg_elem, _, hAz_conf, hAz_ne⟩ :=
    exists_conformal_elementaryVector_sum_extendedSubspace_of_isCycleFree hz
  have hκ : 0 ≤ circuitImbalance (extendedSubspace A) :=
    (circuitImbalance_pos (extendedSubspace A)).le
  have hterm_l2 : ∀ k : Fin h,
      Real.sqrt (∑ j, g k j ^ 2) ≤
        Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          ∑ i, |(A *ᵥ g k) i| := fun k ↦ by
    obtain ⟨i_k, hi_k⟩ := Function.ne_iff.mp (hAz_ne k)
    let S : Finset n := (Function.support (g k)).toFinset
    have hS_card : S.card ≤ Fintype.card m := by
      have hnc := card_support_le_of_elementary_extendedSubspace (hg_elem k)
        (by simpa [extendedVec_comp_inr] using hAz_ne k)
      simpa [S, Set.ncard_eq_toFinset_card'] using hnc
    have hbound : ∀ j, |g k j| ≤
        circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i| := fun j ↦ by
      have hle := (hg_elem k).abs_le_circuitImbalance_mul
        (i := Sum.inr i_k) (by simpa using hi_k) (Sum.inl j)
      simp only [extendedVec_inl, extendedVec_inr] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i ↦ |(A *ᵥ g k) i|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i_k)) hκ)
    have hsum_sq : ∑ j, g k j ^ 2 ≤
        (Fintype.card m : ℝ) *
          (circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i|) ^ 2 := by
      have hsumS : ∑ j, g k j ^ 2 = ∑ j ∈ S, g k j ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        have hj0 : g k j = 0 := by simpa [S, Function.mem_support] using hjS
        simp [hj0]
      rw [hsumS]
      calc
        ∑ j ∈ S, g k j ^ 2 ≤
            ∑ _j ∈ S, (circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i|) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← sq_abs (g k j)]
          exact sq_le_sq' (by linarith [abs_nonneg (g k j), hbound j]) (hbound j)
        _ = (S.card : ℝ) *
            (circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i|) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card m : ℝ) *
            (circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i|) ^ 2 := by
          gcongr
    have hnn : 0 ≤ circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i| :=
      mul_nonneg hκ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc
      Real.sqrt (∑ j, g k j ^ 2)
          ≤ Real.sqrt ((Fintype.card m : ℝ) *
              (circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i|) ^ 2) :=
        Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt (Fintype.card m) *
            (circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ g k) i|) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hnn]
      _ = Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
            ∑ i, |(A *ᵥ g k) i| := by ring
  have htri : Real.sqrt (∑ j, z j ^ 2) ≤ ∑ k, Real.sqrt (∑ j, g k j ^ 2) := by
    have hz_lp : WithLp.toLp 2 z = ∑ k, WithLp.toLp 2 (g k) := by
      ext j
      simpa using congrFun hz_sum j
    have hnorm := norm_sum_le (Finset.univ : Finset (Fin h)) (fun k ↦ WithLp.toLp 2 (g k))
    rw [← hz_lp] at hnorm
    simpa [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs] using hnorm
  calc
    Real.sqrt (∑ j, z j ^ 2)
        ≤ ∑ k, Real.sqrt (∑ j, g k j ^ 2) := htri
    _ ≤ ∑ k, Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          ∑ i, |(A *ᵥ g k) i| := Finset.sum_le_sum fun k _ ↦ hterm_l2 k
    _ = Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          ∑ k, ∑ i, |(A *ᵥ g k) i| := by rw [← Finset.mul_sum]
    _ = Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          ∑ i, ∑ k, |(A *ᵥ g k) i| := by rw [Finset.sum_comm]
    _ = Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          ∑ i, |(A *ᵥ z) i| := by
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦
        (abs_sum_mulVec_eq_sum_abs A hz_sum hAz_conf i).symm

/-- **Cycle-free `(ℓ_2, ℓ_2)` proximity bound**: for any cycle-free vector `z` with respect to
`A`, `‖z‖₂ ≤ m * κ(ker (A | -Iₘ)) * ‖A *ᵥ z‖₂`. -/
theorem l2Norm_le_card_mul_extendedSubspace_circuitImbalance_mul_l2Norm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) {z : n → ℝ} (hz : IsCycleFree A z) :
    Real.sqrt (∑ j, z j ^ 2) ≤
      (Fintype.card m : ℝ) * circuitImbalance (extendedSubspace A) *
        Real.sqrt (∑ i, (A *ᵥ z) i ^ 2) := by
  have hl1 : ∑ i, |(A *ᵥ z) i| ≤
      Real.sqrt (Fintype.card m) * Real.sqrt (∑ i, (A *ᵥ z) i ^ 2) := by
    have hsq : (∑ i : m, |(A *ᵥ z) i|) ^ 2 ≤
        (Fintype.card m : ℝ) * ∑ i : m, (A *ᵥ z) i ^ 2 := by
      simpa [sq_abs] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset m))
        (f := fun i ↦ |(A *ᵥ z) i|)
    calc
      ∑ i, |(A *ᵥ z) i| = Real.sqrt ((∑ i : m, |(A *ᵥ z) i|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
      _ ≤ Real.sqrt ((Fintype.card m : ℝ) * ∑ i : m, (A *ᵥ z) i ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (Fintype.card m) * Real.sqrt (∑ i, (A *ᵥ z) i ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
  have hcoef : 0 ≤ Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) :=
    mul_nonneg (Real.sqrt_nonneg _) (circuitImbalance_pos (extendedSubspace A)).le
  calc
    Real.sqrt (∑ j, z j ^ 2)
        ≤ Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
            ∑ i, |(A *ᵥ z) i| :=
      l2Norm_le_sqrt_card_mul_extendedSubspace_circuitImbalance_mul_l1Norm A hz
    _ ≤ Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          (Real.sqrt (Fintype.card m) * Real.sqrt (∑ i, (A *ᵥ z) i ^ 2)) :=
      mul_le_mul_of_nonneg_left hl1 hcoef
    _ = (Real.sqrt (Fintype.card m) * Real.sqrt (Fintype.card m)) *
          circuitImbalance (extendedSubspace A) * Real.sqrt (∑ i, (A *ᵥ z) i ^ 2) := by ring
    _ = (Fintype.card m : ℝ) * circuitImbalance (extendedSubspace A) *
          Real.sqrt (∑ i, (A *ᵥ z) i ^ 2) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

end ProximityBounds

/-! ### Nonzero matrix lower bound -/

section NonzeroLowerBound

/-- **Nonzero matrix circuit-imbalance lower bound**: if `A : Matrix m n ℝ` is nonzero, then
`1 ≤ n * κ(ker (A | -Iₘ)) * ‖A‖₁`. -/
theorem one_le_card_mul_extendedSubspace_circuitImbalance_mul_l1Norm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (hA : A ≠ 0) (hne : (Finset.univ : Finset n).Nonempty) :
    1 ≤ (Fintype.card n : ℝ) * circuitImbalance (extendedSubspace A) *
      Finset.univ.sup' hne (fun j ↦ ∑ i, |A i j|) := by
  classical
  have hne_entry : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext fun i j ↦ h i j)
  obtain ⟨i₀, j₀, hij⟩ := hne_entry
  let z : n → ℝ := Pi.single j₀ 1
  have hAz : A *ᵥ z ≠ 0 := fun h0 ↦ hij <| by
    have hi := congrFun h0 i₀
    simpa [z, Matrix.mulVec_single] using hi
  let K : Submodule ℝ (EuclideanSpace ℝ n) :=
    (LinearMap.ker A.mulVecLin).map (EuclideanSpace.equiv n ℝ).symm.toLinearMap
  have hK_complete : IsComplete (K : Set (EuclideanSpace ℝ n)) :=
    (Submodule.isClosed_of_finiteDimensional K).isComplete
  let zE : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm z
  obtain ⟨yE, hyE, hmin⟩ := K.exists_norm_eq_iInf_of_complete_subspace hK_complete zE
  have horth : ∀ wE ∈ K, ⟪zE - yE, wE⟫_ℝ = 0 :=
    (K.norm_eq_iInf_iff_real_inner_eq_zero hyE).mp hmin
  let v : n → ℝ := (zE - yE).ofLp
  have hv_cf : IsCycleFree A v := by
    refine isCycleFree_of_dotProduct_eq_zero fun w hw ↦ ?_
    have hwE : (EuclideanSpace.equiv n ℝ).symm w ∈ K := ⟨w, hw, rfl⟩
    have h0 := horth _ hwE
    simpa [v, PiLp.inner_apply, dotProduct, mul_comm] using h0
  have hy_ker : yE.ofLp ∈ LinearMap.ker A.mulVecLin := by
    obtain ⟨y, hy, rfl⟩ := hyE
    exact hy
  have hAv : A *ᵥ v = A *ᵥ z := by
    have hv_eq : v = z - yE.ofLp := rfl
    rw [hv_eq, Matrix.mulVec_sub]
    have hy0 : A *ᵥ yE.ofLp = 0 := by simpa [LinearMap.mem_ker] using hy_ker
    rw [hy0, sub_zero]
  have hv_ne : v ≠ 0 := fun h0 ↦ hAz (by rw [← hAv, h0, Matrix.mulVec_zero])
  obtain ⟨j₁, -, hj₁_max⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |v j|) hne
  have hvj₁_pos : 0 < |v j₁| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact (abs_pos.mpr hj).trans_le (hj₁_max j (Finset.mem_univ j))
  have hprox := abs_le_extendedSubspace_circuitImbalance_mul_l1Norm A hv_cf j₁
  set normA1 : ℝ := Finset.univ.sup' hne (fun j ↦ ∑ i, |A i j|)
  have hAv_l1 : ∑ i, |(A *ᵥ v) i| ≤ (Fintype.card n : ℝ) * normA1 * |v j₁| := by
    calc
      ∑ i, |(A *ᵥ v) i| = ∑ i, |∑ j, A i j * v j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i, ∑ j, |A i j * v j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, ∑ i, |A i j| * |v j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ = ∑ j, (∑ i, |A i j|) * |v j| := by
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
      _ ≤ ∑ _j : n, normA1 * |v j₁| := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul ?_ (hj₁_max j hj) (abs_nonneg _) ?_
        · exact Finset.le_sup' (fun k ↦ ∑ i, |A i k|) hj
        · exact (Finset.sum_nonneg fun i _ ↦ abs_nonneg (A i j)).trans
            (Finset.le_sup' (fun k ↦ ∑ i, |A i k|) hj)
      _ = (Fintype.card n : ℝ) * (normA1 * |v j₁|) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card n : ℝ) * normA1 * |v j₁| := by ring
  have hcombined : 1 * |v j₁| ≤
      ((Fintype.card n : ℝ) * circuitImbalance (extendedSubspace A) * normA1) * |v j₁| := by
    calc
      1 * |v j₁| = |v j₁| := one_mul _
      _ ≤ circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ v) i| := hprox
      _ ≤ circuitImbalance (extendedSubspace A) * ((Fintype.card n : ℝ) * normA1 * |v j₁|) :=
        mul_le_mul_of_nonneg_left hAv_l1 (circuitImbalance_pos (extendedSubspace A)).le
      _ = ((Fintype.card n : ℝ) * circuitImbalance (extendedSubspace A) * normA1) *
            |v j₁| := by ring
  exact le_of_mul_le_mul_right hcombined hvj₁_pos

end NonzeroLowerBound

/-! ### Box Hoffman proximity bounds -/

section HoffmanBounds

private lemma isCycleFree_sub_of_forall_sum_sq_le {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {b : m → ℝ} {ℓ u x xBar : n → ℝ}
    (hx : ∀ j, ℓ j ≤ x j ∧ x j ≤ u j)
    (hxBarA : A *ᵥ xBar = b)
    (hxBarB : ∀ j, ℓ j ≤ xBar j ∧ xBar j ≤ u j)
    (hmin_sq : ∀ w : n → ℝ, A *ᵥ w = b → (∀ j, ℓ j ≤ w j ∧ w j ≤ u j) →
      ∑ j, (x j - xBar j) ^ 2 ≤ ∑ j, (x j - w j) ^ 2) :
    IsCycleFree A (x - xBar) := by
  classical
  intro y hy hy0 hyconf
  let T : Finset n := Finset.univ.filter (fun j ↦ y j ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀T, hj₀_min⟩ := Finset.exists_min_image T (fun j ↦ (x j - xBar j) / y j) hT
  have hj₀y : y j₀ ≠ 0 := (Finset.mem_filter.mp hj₀T).2
  let t : ℝ := (x j₀ - xBar j₀) / y j₀
  have ht_pos : 0 < t := by
    have hprod : 0 < (x j₀ - xBar j₀) * y j₀ := hyconf.mul_pos hj₀y
    exact pos_of_mul_pos_left
      (by calc 0 < (x j₀ - xBar j₀) * y j₀ := hprod
            _ = t * (y j₀) ^ 2 := by dsimp [t]; field_simp [hj₀y]) (sq_nonneg _)
  let xBar' : n → ℝ := xBar + t • y
  have hxBar'A : A *ᵥ xBar' = b := by
    have hyA : A *ᵥ y = 0 := by simpa [LinearMap.mem_ker] using hy
    simp [xBar', Matrix.mulVec_add, Matrix.mulVec_smul, hxBarA, hyA]
  have hstep : ∀ {j : n}, y j ≠ 0 →
      ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
        xBar' j = (1 - θ) * xBar j + θ * x j ∧
        x j - xBar' j = (1 - θ) * (x j - xBar j) := by
    intro j hyj
    have hprod : 0 < (x j - xBar j) * y j := hyconf.mul_pos hyj
    have hxj_ne : x j - xBar j ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    have htle : t ≤ (x j - xBar j) / y j :=
      hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩)
    let θ : ℝ := t * y j / (x j - xBar j)
    have hθ_pos : 0 < θ := by
      have hsq : 0 < θ * (x j - xBar j) ^ 2 := by
        calc 0 < t * ((x j - xBar j) * y j) := mul_pos ht_pos hprod
          _ = θ * (x j - xBar j) ^ 2 := by dsimp [θ]; field_simp [hxj_ne]
      exact pos_of_mul_pos_left hsq (sq_nonneg _)
    have hθ_le : θ ≤ 1 := by
      have h1 : 0 ≤ ((x j - xBar j) / y j - t) * (y j * (x j - xBar j)) :=
        mul_nonneg (sub_nonneg.mpr htle) (by linarith)
      have h2 : ((x j - xBar j) / y j - t) * (y j * (x j - xBar j)) =
          (1 - θ) * (x j - xBar j) ^ 2 := by
        dsimp [θ]; field_simp [hyj, hxj_ne]
      have hsq : 0 ≤ (1 - θ) * (x j - xBar j) ^ 2 := h2 ▸ h1
      linarith [nonneg_of_mul_nonneg_left hsq (sq_pos_of_ne_zero hxj_ne)]
    refine ⟨θ, hθ_pos, hθ_le, ?_, ?_⟩
    · simp only [xBar', Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
      field_simp [hxj_ne]; ring
    · simp only [xBar', Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
      field_simp [hxj_ne]; ring
  have hxBar'B : ∀ j, ℓ j ≤ xBar' j ∧ xBar' j ≤ u j := fun j ↦ by
    by_cases hyj : y j = 0
    · simpa [xBar', hyj] using hxBarB j
    · obtain ⟨θ, hθ_pos, hθ_le, hconv, -⟩ := hstep hyj
      rw [hconv]
      exact ⟨by nlinarith [(hx j).1, (hxBarB j).1], by nlinarith [(hx j).2, (hxBarB j).2]⟩
  have hle_coord : ∀ j : n, (x j - xBar' j) ^ 2 ≤ (x j - xBar j) ^ 2 := fun j ↦ by
    by_cases hyj : y j = 0
    · simp [xBar', hyj]
    · obtain ⟨θ, hθ_pos, hθ_le, -, hdiff⟩ := hstep hyj
      rw [hdiff, mul_pow]
      have h1θ : (1 - θ) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) h1θ
  have hlt_j₀ : (x j₀ - xBar' j₀) ^ 2 < (x j₀ - xBar j₀) ^ 2 := by
    have hj₀_eq : x j₀ - xBar' j₀ = 0 := by simp [xBar', t, div_mul_cancel₀ _ hj₀y]
    have hxj₀_ne : x j₀ - xBar j₀ ≠ 0 := fun h0 ↦ by
      have hp := hyconf.mul_pos hj₀y
      simp [h0] at hp
    rw [hj₀_eq, zero_pow two_ne_zero]
    exact sq_pos_of_ne_zero hxj₀_ne
  have hsum_lt : ∑ j, (x j - xBar' j) ^ 2 < ∑ j, (x j - xBar j) ^ 2 :=
    Finset.sum_lt_sum (fun j _ ↦ hle_coord j) ⟨j₀, Finset.mem_univ j₀, hlt_j₀⟩
  exact not_le_of_gt hsum_lt (hmin_sq xBar' hxBar'A hxBar'B)

/-- **Box Hoffman proximity theorem**: for any closed box `[ℓ, u]` and feasible fiber
`S = {y ∈ [ℓ, u] | A *ᵥ y = b}`, the Euclidean projection `xBar ∈ S` of any `x ∈ [ℓ, u]`
satisfies `IsCycleFree A (x - xBar)` as well as the `ℓ_∞`, `(ℓ_2, ℓ_1)`, and `(ℓ_2, ℓ_2)`
Hoffman proximity bounds governed by `κ(ker (A | -Iₘ))`. -/
theorem exists_cycleFree_sub_mem_box {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (b : m → ℝ) (ℓ u x : n → ℝ)
    (hx : ∀ j, ℓ j ≤ x j ∧ x j ≤ u j)
    (hne : ({y : n → ℝ | A *ᵥ y = b ∧ ∀ j, ℓ j ≤ y j ∧ y j ≤ u j}).Nonempty) :
    ∃ xBar : n → ℝ, A *ᵥ xBar = b ∧ (∀ j, ℓ j ≤ xBar j ∧ xBar j ≤ u j) ∧
      IsCycleFree A (x - xBar) ∧
      (∀ j, |x j - xBar j| ≤
        circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ x - b) i|) ∧
      Real.sqrt (∑ j, (x j - xBar j) ^ 2) ≤
        Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          ∑ i, |(A *ᵥ x - b) i| ∧
      Real.sqrt (∑ j, (x j - xBar j) ^ 2) ≤
        (Fintype.card m : ℝ) * circuitImbalance (extendedSubspace A) *
          Real.sqrt (∑ i, (A *ᵥ x - b) i ^ 2) := by
  let f : EuclideanSpace ℝ n →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun y ↦ A *ᵥ y.ofLp
      map_add' := fun y₁ y₂ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c y ↦ by simp [Matrix.mulVec_smul] }
  let SE : Set (EuclideanSpace ℝ n) :=
    (f ⁻¹' {b}) ∩ (⋂ j : n, (EuclideanSpace.proj j) ⁻¹' Set.Icc (ℓ j) (u j))
  have hSE_iff : ∀ y : EuclideanSpace ℝ n,
      y ∈ SE ↔ A *ᵥ y.ofLp = b ∧ ∀ j, ℓ j ≤ y j ∧ y j ≤ u j := fun y ↦ by
    simp [SE, f]
  have hSE_ne : SE.Nonempty := by
    obtain ⟨y₀, hy₀A, hy₀B⟩ := hne
    exact ⟨(EuclideanSpace.equiv n ℝ).symm y₀, (hSE_iff _).mpr ⟨hy₀A, hy₀B⟩⟩
  have hSE_closed : IsClosed SE :=
    (isClosed_singleton.preimage f.continuous_of_finiteDimensional).inter
      (isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous)
  have hSE_conv : Convex ℝ SE :=
    ((convex_singleton b).linear_preimage f).inter
      (convex_iInter fun j ↦ (convex_Icc (ℓ j) (u j)).linear_preimage
        (EuclideanSpace.proj j).toLinearMap)
  let xE : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm x
  obtain ⟨xBarE, hxBarE_mem, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hSE_ne hSE_closed.isComplete hSE_conv xE
  obtain ⟨hxBarA, hxBarB⟩ := (hSE_iff xBarE).mp hxBarE_mem
  let xBar : n → ℝ := xBarE.ofLp
  have hvi := (norm_eq_iInf_iff_real_inner_le_zero hSE_conv hxBarE_mem).mp hmin
  have hmin_sq : ∀ w : n → ℝ, A *ᵥ w = b → (∀ j, ℓ j ≤ w j ∧ w j ≤ u j) →
      ∑ j, (x j - xBar j) ^ 2 ≤ ∑ j, (x j - w j) ^ 2 := by
    intro w hwA hwB
    let wE : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm w
    have hinner : ⟪xE - xBarE, wE - xBarE⟫_ℝ ≤ 0 := hvi wE ((hSE_iff wE).mpr ⟨hwA, hwB⟩)
    have hsub_eq : xE - wE = (xE - xBarE) - (wE - xBarE) := (sub_sub_sub_cancel_right _ _ _).symm
    have hnorm_sq : ‖xE - xBarE‖ ^ 2 ≤ ‖xE - wE‖ ^ 2 := by
      rw [hsub_eq, norm_sub_sq_real (xE - xBarE) (wE - xBarE)]
      nlinarith [sq_nonneg ‖wE - xBarE‖]
    have h1 : ‖xE - xBarE‖ ^ 2 = ∑ j, (x j - xBar j) ^ 2 := by
      rw [PiLp.norm_eq_of_L2]
      simp [xE, xBar, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have h2 : ‖xE - wE‖ ^ 2 = ∑ j, (x j - w j) ^ 2 := by
      rw [PiLp.norm_eq_of_L2]
      simp [xE, wE, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith
  have hcf : IsCycleFree A (x - xBar) :=
    isCycleFree_sub_of_forall_sum_sq_le A hx hxBarA hxBarB hmin_sq
  have hmul_sub : A *ᵥ (x - xBar) = A *ᵥ x - b := by
    rw [Matrix.mulVec_sub, hxBarA]
  refine ⟨xBar, hxBarA, hxBarB, hcf, ?_, ?_, ?_⟩
  · intro j
    simpa [hmul_sub] using abs_le_extendedSubspace_circuitImbalance_mul_l1Norm A hcf j
  · simpa [hmul_sub] using
      l2Norm_le_sqrt_card_mul_extendedSubspace_circuitImbalance_mul_l1Norm A hcf
  · simpa [hmul_sub] using
      l2Norm_le_card_mul_extendedSubspace_circuitImbalance_mul_l2Norm A hcf

/-- Nonnegative box `[0, u]` specialization of
`PaperLib.CircuitImbalance.exists_cycleFree_sub_mem_box`. -/
theorem exists_cycleFree_sub_mem_nonneg_box {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℝ) (b : m → ℝ) (u x : n → ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ u j)
    (hne : ({y : n → ℝ | A *ᵥ y = b ∧ ∀ j, 0 ≤ y j ∧ y j ≤ u j}).Nonempty) :
    ∃ xBar : n → ℝ, A *ᵥ xBar = b ∧ (∀ j, 0 ≤ xBar j ∧ xBar j ≤ u j) ∧
      IsCycleFree A (x - xBar) ∧
      (∀ j, |x j - xBar j| ≤
        circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ x - b) i|) ∧
      Real.sqrt (∑ j, (x j - xBar j) ^ 2) ≤
        Real.sqrt (Fintype.card m) * circuitImbalance (extendedSubspace A) *
          ∑ i, |(A *ᵥ x - b) i| ∧
      Real.sqrt (∑ j, (x j - xBar j) ^ 2) ≤
        (Fintype.card m : ℝ) * circuitImbalance (extendedSubspace A) *
          Real.sqrt (∑ i, (A *ᵥ x - b) i ^ 2) :=
  exists_cycleFree_sub_mem_box A b 0 u x hx hne

/-- **Euclidean fiber Hoffman bound on `[0, u]`**: for any `x, xStar` in the Euclidean box
`B = {y : EuclideanSpace ℝ n | ∀ j, 0 ≤ y j ∧ y j ≤ u j}`, there exists `yStar ∈ B` with
`A.toEuclideanLin yStar = A.toEuclideanLin xStar` and
`‖x - yStar‖ ≤ max 1 (Fintype.card m : ℝ) * κ(ker (A | -Iₘ)) * ‖A x - A xStar‖₂`.
The factor `max 1 (Fintype.card m : ℝ)` guarantees a strictly positive Hoffman constant even when
`Fintype.card m = 0`. -/
theorem exists_euclidean_fiber_hoffman_bound {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (u : n → ℝ) {x xStar : EuclideanSpace ℝ n}
    (hx : x ∈ {y : EuclideanSpace ℝ n | ∀ j, 0 ≤ y j ∧ y j ≤ u j})
    (hxStar : xStar ∈ {y : EuclideanSpace ℝ n | ∀ j, 0 ≤ y j ∧ y j ≤ u j}) :
    ∃ yStar ∈ {y : EuclideanSpace ℝ n | ∀ j, 0 ≤ y j ∧ y j ≤ u j},
      A.toEuclideanLin yStar = A.toEuclideanLin xStar ∧
      ‖x - yStar‖ ≤
        max 1 (Fintype.card m : ℝ) * circuitImbalance (extendedSubspace A) *
          ‖A.toEuclideanLin x - A.toEuclideanLin xStar‖ := by
  obtain ⟨yBar, hyBarA, hyBarB, -, -, -, hl2⟩ :=
    exists_cycleFree_sub_mem_nonneg_box A (A *ᵥ xStar.ofLp) u x.ofLp hx
      ⟨xStar.ofLp, rfl, hxStar⟩
  let yStar : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm yBar
  refine ⟨yStar, hyBarB, ?_, ?_⟩
  · ext i
    exact congrFun hyBarA i
  · have hnorm_lhs : ‖x - yStar‖ = Real.sqrt (∑ j, (x.ofLp j - yBar j) ^ 2) := by
      simp [PiLp.norm_eq_of_L2, yStar, Real.norm_eq_abs, sq_abs]
    have hnorm_rhs : ‖A.toEuclideanLin x - A.toEuclideanLin xStar‖ =
        Real.sqrt (∑ i, (A *ᵥ x.ofLp - A *ᵥ xStar.ofLp) i ^ 2) := by
      simp [PiLp.norm_eq_of_L2, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_lhs, hnorm_rhs]
    refine hl2.trans ?_
    have hκ : 0 ≤ circuitImbalance (extendedSubspace A) :=
      (circuitImbalance_pos (extendedSubspace A)).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 (Fintype.card m : ℝ)) hκ)
      (Real.sqrt_nonneg _)

end HoffmanBounds

/-! ### Nontrivial tight and separation witnesses -/

section Witnesses

private lemma extendedSubspace_circuitImbalance_finOne_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    circuitImbalance (extendedSubspace (Matrix.of ![![α]] : Matrix (Fin 1) (Fin 1) ℝ)) =
      max |α| |α|⁻¹ := by
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![α]]
  have hmem : ∀ w : Fin 1 ⊕ Fin 1 → ℝ,
      w ∈ extendedSubspace A ↔ w (Sum.inr 0) = α * w (Sum.inl 0) := fun w ↦ by
    rw [mem_extendedSubspace_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · simpa [A, Matrix.mulVec, dotProduct] using (congrFun h 0).symm
    · fin_cases i; simpa [A, Matrix.mulVec, dotProduct] using h.symm
  have h1_le : 1 ≤ max |α| |α|⁻¹ := by
    rcases le_or_gt 1 |α| with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ (abs_pos.mpr hα)).mpr h.le).trans (le_max_right _ _)
  have hle : circuitImbalance (extendedSubspace A) ≤ max |α| |α|⁻¹ := by
    refine circuitImbalance_le_of_forall h1_le fun w hw i hi j hj ↦ ?_
    have hw_eq : w (Sum.inr 0) = α * w (Sum.inl 0) := (hmem w).mp hw.mem
    have hwinl : w (Sum.inl 0) ≠ 0 := fun h0 ↦ hw.ne_zero (by
      ext (k | k) <;> fin_cases k
      · exact h0
      · simp [hw_eq, h0])
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
    · simp [div_self hwinl, h1_le]
    · simp [hw_eq, mul_div_cancel_right₀ _ hwinl]
    · simp [hw_eq, div_mul_cancel_right₀ hwinl α, abs_inv]
    · have hwinr : w (Sum.inr 0) ≠ 0 := by simp [hw_eq, hα, hwinl]
      simp [div_self hwinr, h1_le]
  have hge : max |α| |α|⁻¹ ≤ circuitImbalance (extendedSubspace A) := by
    let w₀ : Fin 1 ⊕ Fin 1 → ℝ := extendedVec A ![1]
    have hw₀_elem : IsElementaryVector (extendedSubspace A) w₀ := by
      refine isElementaryVector_iff.mpr ⟨extendedVec_mem_extendedSubspace A ![1], fun h0 ↦ by
        have := congrFun h0 (Sum.inl 0); norm_num [w₀] at this, fun u hu hu0 _ ↦ ?_⟩
      have hu_eq := (hmem u).mp hu
      have huinl : u (Sum.inl 0) ≠ 0 := fun h0 ↦ hu0 (by
        ext (k | k) <;> fin_cases k <;> simp [hu_eq, h0])
      ext (k | k) <;> fin_cases k
      · simp [w₀, huinl]
      · simp [w₀, hu_eq, hα, huinl, Matrix.mulVec, dotProduct, A]
    have hinl : Sum.inl (0 : Fin 1) ∈ Function.support w₀ := by simp [w₀]
    have hinr : Sum.inr (0 : Fin 1) ∈ Function.support w₀ := by
      simp [w₀, Matrix.mulVec, dotProduct, A, hα]
    have h1 := hw₀_elem.abs_div_le_circuitImbalance hinl hinr
    have h2 := hw₀_elem.abs_div_le_circuitImbalance hinr hinl
    have hw0_inl : w₀ (Sum.inl 0) = 1 := by simp [w₀]
    have hw0_inr : w₀ (Sum.inr 0) = α := by simp [w₀, Matrix.mulVec, dotProduct, A]
    rw [hw0_inl, hw0_inr, div_one] at h1
    rw [hw0_inl, hw0_inr, one_div, abs_inv] at h2
    exact max_le h1 h2
  exact le_antisymm hle hge

private theorem one_eq_card_mul_extendedSubspace_circuitImbalance_mul_l1Norm_finOne
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (Fintype.card (Fin 1) : ℝ) *
        circuitImbalance (extendedSubspace (Matrix.of ![![α]] : Matrix (Fin 1) (Fin 1) ℝ)) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ∑ i, |(Matrix.of ![![α]] : Matrix (Fin 1) (Fin 1) ℝ) i j|) = 1 := by
  rw [extendedSubspace_circuitImbalance_finOne_of_ne_zero hα0.ne']
  have hmax : max |α| |α|⁻¹ = α⁻¹ := by
    rw [abs_of_pos hα0]
    exact max_eq_right (hα1.trans ((one_le_inv₀ hα0).mpr hα1))
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 1 ↦ ∑ i : Fin 1, |(Matrix.of ![![α]] : Matrix (Fin 1) (Fin 1) ℝ) i j|) =
      α := by
    simp [abs_of_pos hα0]
  rw [hmax, hsup, Fintype.card_fin]
  simp [inv_mul_cancel₀ hα0.ne']

private theorem hoffman_bound_eq_finOne {α : ℝ} (hα1 : 1 ≤ α) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![α⁻¹]]
    let x : Fin 1 → ℝ := ![1]
    circuitImbalance (extendedSubspace A) = α ∧
      IsCycleFree A (x - 0) ∧
      |x 0 - (0 : Fin 1 → ℝ) 0| =
        circuitImbalance (extendedSubspace A) * ∑ i, |(A *ᵥ x - 0) i| ∧
      Real.sqrt (∑ j, (x j - (0 : Fin 1 → ℝ) j) ^ 2) =
        (Fintype.card (Fin 1) : ℝ) * circuitImbalance (extendedSubspace A) *
          Real.sqrt (∑ i, (A *ᵥ x - 0) i ^ 2) := by
  intro A x
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have himb : circuitImbalance (extendedSubspace A) = α := by
    rw [extendedSubspace_circuitImbalance_finOne_of_ne_zero (inv_ne_zero hα0.ne')]
    rw [abs_inv, inv_inv, abs_of_pos hα0]
    exact max_eq_right ((inv_le_one_of_one_le₀ hα1).trans hα1)
  have hcf : IsCycleFree A (x - 0) := by
    intro y hy hy0 _
    have hyA := congrFun (by simpa [LinearMap.mem_ker] using hy : A *ᵥ y = 0) 0
    have hy_mul : α⁻¹ * y 0 = 0 := by simpa [A, Matrix.mulVec, dotProduct] using hyA
    have hy0' : y 0 = 0 := (mul_eq_zero.mp hy_mul).resolve_left (inv_ne_zero hα0.ne')
    exact hy0 (funext fun j ↦ by fin_cases j; exact hy0')
  have hsum : ∑ i, |(A *ᵥ x - 0) i| = α⁻¹ := by
    simp [A, x, abs_of_pos hα0]
  have hsum2 : Real.sqrt (∑ i, (A *ᵥ x - 0) i ^ 2) = α⁻¹ := by
    have hsq : ∑ i, (A *ᵥ x - 0) i ^ 2 = α⁻¹ ^ 2 := by simp [A, x]
    rw [hsq, Real.sqrt_sq (inv_pos.mpr hα0).le]
  refine ⟨himb, hcf, ?_, ?_⟩
  · rw [himb, hsum, mul_inv_cancel₀ hα0.ne']
    simp [x]
  · rw [himb, hsum2, Fintype.card_fin]
    simp [x, mul_inv_cancel₀ hα0.ne']

private theorem isCycleFree_fin_two_witness :
    IsCycleFree (Matrix.of ![![(1 : ℝ), 1]] : Matrix (Fin 1) (Fin 2) ℝ) ![(1 : ℝ), 1] := by
  refine isCycleFree_of_dotProduct_eq_zero fun y hy ↦ ?_
  have hyA : (Matrix.of ![![(1 : ℝ), 1]] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ y = 0 := by
    simpa [LinearMap.mem_ker] using hy
  have hy0 : y 0 + y 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hyA 0
  simpa [dotProduct, Fin.sum_univ_two] using hy0

private theorem not_isCycleFree_fin_two_witness :
    ¬ IsCycleFree (Matrix.of ![![(1 : ℝ), 1]] : Matrix (Fin 1) (Fin 2) ℝ) ![(1 : ℝ), -1] := by
  intro h
  have hker : (![(1 : ℝ), -1] : Fin 2 → ℝ) ∈
      LinearMap.ker (Matrix.of ![![(1 : ℝ), 1]] : Matrix (Fin 1) (Fin 2) ℝ).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  exact h _ hker hne (ConformsTo.refl _)

end Witnesses

end PaperLib.CircuitImbalance
