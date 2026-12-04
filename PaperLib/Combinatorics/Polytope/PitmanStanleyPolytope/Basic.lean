module

public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity

/-!
# Dominance Order, Pitman–Stanley Polytopes, Balanced Sequences, and Volume Polynomials

This module develops the foundational objects of the Pitman–Stanley theory:

1. **Prefix-sum dominance order (`DominanceLe`)**: preorder on `Fin n → M` for any preordered
   commutative additive monoid `M`, and antisymmetry when `M` is a partially ordered cancellative
   commutative additive monoid.
2. **Pitman–Stanley polytopes (`pitmanStanleyPolytope`)**: the polytope
   $\Pi_n(\mathbf{x}) = \{y \in \mathbb{R}^n : y_i \ge 0 \text{ and } y \preceq x\}$, together
   with convexity, closedness, Borel measurability, compactness, finite Lebesgue measure,
   nonemptiness criterion, injectivity on $\mathbb{R}_{\ge 0}^n$, and normalized volume
   `normalizedVolume`.
3. **Balanced sequences (`IsBalancedSeq`, `balancedSequences`)**: characterization via
   `Combinatorics.IsParkingCount`, explicit bijection `balancedSeqEquivLukasiewiczPath` with
   `LukasiewiczPath n`, and Catalan enumeration `card_balancedSequences`.
4. **Volume and parking polynomials (`psVolumePoly`, `psParkingPoly`)**: multivariate polynomials
   $V_n \in \mathbb{Q}[X_0, \dots, X_{n-1}]$ and $P_n \in \mathbb{N}[X_0, \dots, X_{n-1}]$ and
   their evaluation formulas.

## Main definitions

* `PaperLib.PitmanStanleyPolytope.DominanceLe`: prefix-sum dominance order on `Fin n → M`.
* `PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope`: Pitman–Stanley polytope.
* `PaperLib.PitmanStanleyPolytope.normalizedVolume`: affine-dimension normalized Lebesgue volume.
* `PaperLib.PitmanStanleyPolytope.IsBalancedSeq`,
  `PaperLib.PitmanStanleyPolytope.balancedSequences`,
  `PaperLib.PitmanStanleyPolytope.balancedSeqEquivLukasiewiczPath`:
  balanced sequences and Łukasiewicz lattice path bijection.
* `PaperLib.PitmanStanleyPolytope.psVolumePoly`, `PaperLib.PitmanStanleyPolytope.psParkingPoly`:
  Pitman–Stanley volume and parking polynomials.

## Main results

* `PaperLib.PitmanStanleyPolytope.dominanceLe_refl`,
  `PaperLib.PitmanStanleyPolytope.dominanceLe_trans`,
  `PaperLib.PitmanStanleyPolytope.dominanceLe_antisymm`: preorder and antisymmetry.
* `PaperLib.PitmanStanleyPolytope.convex_pitmanStanleyPolytope`,
  `PaperLib.PitmanStanleyPolytope.isClosed_pitmanStanleyPolytope`,
  `PaperLib.PitmanStanleyPolytope.measurableSet_pitmanStanleyPolytope`,
  `PaperLib.PitmanStanleyPolytope.isCompact_pitmanStanleyPolytope`,
  `PaperLib.PitmanStanleyPolytope.volume_pitmanStanleyPolytope_ne_top`,
  `PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope_nonempty_iff`,
  `PaperLib.PitmanStanleyPolytope.zero_mem_pitmanStanleyPolytope`,
  `PaperLib.PitmanStanleyPolytope.self_mem_pitmanStanleyPolytope`,
  `PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope_injective_on_nonneg`:
  geometric/measure-theoretic properties, nonemptiness, and injectivity on nonnegative vectors.
* `PaperLib.PitmanStanleyPolytope.finrank_direction_affineSpan_pitmanStanleyPolytope_fin3`,
  `PaperLib.PitmanStanleyPolytope.volume_real_pitmanStanleyPolytope_fin3`,
  `PaperLib.PitmanStanleyPolytope.normalizedVolume_pitmanStanleyPolytope_fin3`:
  normalized volume witness on `Fin 3`.
* `PaperLib.PitmanStanleyPolytope.isBalancedSeq_iff_isParkingCount`,
  `PaperLib.PitmanStanleyPolytope.card_balancedSequences`,
  `PaperLib.PitmanStanleyPolytope.balancedSequences_one_card`,
  `PaperLib.PitmanStanleyPolytope.balancedSequences_two_card`,
  `PaperLib.PitmanStanleyPolytope.balancedSequences_three_card`:
  bridge to `Combinatorics.IsParkingCount` and Catalan enumeration.
* `PaperLib.PitmanStanleyPolytope.eval_psVolumePoly`,
  `PaperLib.PitmanStanleyPolytope.eval_psParkingPoly`,
  `PaperLib.PitmanStanleyPolytope.aeval_psVolumePoly`,
  `PaperLib.PitmanStanleyPolytope.aeval_psParkingPoly`:
  evaluations of the volume and parking polynomials.
## References

* J. Pitman and R. P. Stanley, *A polytope related to empirical distributions, plane trees,
  parking functions, and the associahedron*, Discrete Comput. Geom. 27 (2002), 603–640.
  DOI: 10.1007/s00454-002-2776-6.
* R. P. Stanley, *Parking functions and noncrossing partitions*, Electron. J. Combin. 4 (1997),
  no. 2, Research Paper 20. DOI: 10.37236/1335.
* A. Postnikov, *Permutohedra, associahedra, and beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106. DOI: 10.1093/imrn/rnn153.
* A. G. Konheim and B. Weiss, *An occupancy discipline and applications*, SIAM J. Appl. Math. 14
  (1966), 1266–1274. DOI: 10.1137/0114101.
-/

public section

namespace PaperLib.PitmanStanleyPolytope

open Combinatorics

/-! ### Prefix-sum dominance order -/

section DominanceLe

/-- Prefix-sum dominance order on `Fin n → M`: `DominanceLe y x` means
`∑ i ≤ j, y i ≤ ∑ i ≤ j, x i` for every `j : Fin n`. -/
@[expose] def DominanceLe {M : Type*} [AddCommMonoid M] [Preorder M] {n : ℕ}
    (y x : Fin n → M) : Prop :=
  ∀ j : Fin n,
    ∑ i ∈ Finset.univ.filter (· ≤ j), y i ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i

/-- Definitional unfolding of `PaperLib.PitmanStanleyPolytope.DominanceLe`. -/
theorem dominanceLe_def {M : Type*} [AddCommMonoid M] [Preorder M] {n : ℕ}
    (y x : Fin n → M) :
    DominanceLe y x =
      ∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (· ≤ j), y i ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i :=
  rfl

/-- Characterization of `PaperLib.PitmanStanleyPolytope.DominanceLe` by prefix-sum inequalities. -/
@[grind =]
theorem dominanceLe_iff {M : Type*} [AddCommMonoid M] [Preorder M] {n : ℕ}
    {y x : Fin n → M} :
    DominanceLe y x ↔
      ∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (· ≤ j), y i ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i :=
  Iff.rfl

/-- Reflexivity of prefix-sum dominance order `PaperLib.PitmanStanleyPolytope.DominanceLe`. -/
theorem dominanceLe_refl {M : Type*} [AddCommMonoid M] [Preorder M] {n : ℕ}
    (x : Fin n → M) : DominanceLe x x :=
  fun _ ↦ le_rfl

/-- Transitivity of prefix-sum dominance order `PaperLib.PitmanStanleyPolytope.DominanceLe`. -/
theorem dominanceLe_trans {M : Type*} [AddCommMonoid M] [Preorder M] {n : ℕ}
    {z y x : Fin n → M} (hzy : DominanceLe z y) (hyx : DominanceLe y x) : DominanceLe z x :=
  fun j ↦ (hzy j).trans (hyx j)

private theorem filter_le_eq_singleton_of_val_eq_zero {n : ℕ} {j : Fin n} (hj : j.1 = 0) :
    Finset.univ.filter (· ≤ j) = {j} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.le_def]
  omega

private theorem filter_le_eq_insert_pred {n : ℕ} {j : Fin n} (hj : 0 < j.1) :
    Finset.univ.filter (· ≤ j) =
      insert j (Finset.univ.filter (· ≤ (⟨j.1 - 1, by omega⟩ : Fin n))) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.le_def]
  omega

/-- Antisymmetry of prefix-sum dominance order `DominanceLe` for a partially
ordered cancellative commutative additive monoid. -/
theorem dominanceLe_antisymm {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsCancelAdd M]
    {n : ℕ} {y x : Fin n → M} (hyx : DominanceLe y x) (hxy : DominanceLe x y) : y = x := by
  funext j
  have hsum : ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (· ≤ k), y i = ∑ i ∈ Finset.univ.filter (· ≤ k), x i :=
    fun k ↦ le_antisymm (hyx k) (hxy k)
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have h := hsum j
    rwa [filter_le_eq_singleton_of_val_eq_zero hj0, Finset.sum_singleton,
      Finset.sum_singleton] at h
  · let j' : Fin n := ⟨j.1 - 1, by omega⟩
    have hjnot : j ∉ Finset.univ.filter (· ≤ j') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def, j']
      omega
    have h := hsum j
    rw [filter_le_eq_insert_pred hjpos, Finset.sum_insert hjnot, Finset.sum_insert hjnot] at h
    change y j + ∑ i ∈ Finset.univ.filter (· ≤ j'), y i =
      x j + ∑ i ∈ Finset.univ.filter (· ≤ j'), x i at h
    rw [hsum j'] at h
    exact add_right_cancel h

end DominanceLe

/-! ### Pitman–Stanley polytopes and normalized volume -/

section PitmanStanleyPolytope

/-- The **Pitman–Stanley polytope** associated with `x : Fin n → ℝ`, consisting of all
nonnegative vectors `y : Fin n → ℝ` dominated by `x` in prefix-sum order. -/
@[expose] def pitmanStanleyPolytope {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ DominanceLe y x}

/-- Definitional unfolding of `PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope`. -/
theorem pitmanStanleyPolytope_def {n : ℕ} (x : Fin n → ℝ) :
    pitmanStanleyPolytope x = {y | (∀ i, 0 ≤ y i) ∧ DominanceLe y x} :=
  rfl

/-- Membership characterization for `PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope`. -/
@[simp, grind =]
theorem mem_pitmanStanleyPolytope {n : ℕ} {x y : Fin n → ℝ} :
    y ∈ pitmanStanleyPolytope x ↔ (∀ i, 0 ≤ y i) ∧ DominanceLe y x :=
  Iff.rfl

/-- Every Pitman–Stanley polytope `pitmanStanleyPolytope x` is convex in
`Fin n → ℝ`. -/
theorem convex_pitmanStanleyPolytope {n : ℕ} (x : Fin n → ℝ) :
    Convex ℝ (pitmanStanleyPolytope x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)), fun j ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ i ∈ Finset.univ.filter (· ≤ j), y₁ i +
        b * ∑ i ∈ Finset.univ.filter (· ≤ j), y₂ i
      ≤ a * ∑ i ∈ Finset.univ.filter (· ≤ j), x i +
          b * ∑ i ∈ Finset.univ.filter (· ≤ j), x i :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁.2 j) ha)
          (mul_le_mul_of_nonneg_left (hy₂.2 j) hb)
    _ = (a + b) * ∑ i ∈ Finset.univ.filter (· ≤ j), x i := by ring
    _ = ∑ i ∈ Finset.univ.filter (· ≤ j), x i := by rw [hab, one_mul]

/-- Every Pitman–Stanley polytope `pitmanStanleyPolytope x` is closed in
`Fin n → ℝ`. -/
theorem isClosed_pitmanStanleyPolytope {n : ℕ} (x : Fin n → ℝ) :
    IsClosed (pitmanStanleyPolytope x) := by
  rw [pitmanStanleyPolytope_def, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter ?_
  have hdom : {y : Fin n → ℝ | DominanceLe y x} =
      ⋂ j : Fin n, {y : Fin n → ℝ |
        ∑ i ∈ Finset.univ.filter (· ≤ j), y i ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i} := by
    ext y
    simp [dominanceLe_iff]
  rw [hdom]
  refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  fun_prop

/-- Every Pitman–Stanley polytope `PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope x` is Borel
measurable. -/
theorem measurableSet_pitmanStanleyPolytope {n : ℕ} (x : Fin n → ℝ) :
    MeasurableSet (pitmanStanleyPolytope x) :=
  (isClosed_pitmanStanleyPolytope x).measurableSet

/-- Every Pitman–Stanley polytope `pitmanStanleyPolytope x` is compact in
`Fin n → ℝ`. -/
theorem isCompact_pitmanStanleyPolytope {n : ℕ} (x : Fin n → ℝ) :
    IsCompact (pitmanStanleyPolytope x) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ ↦ ∑ k : Fin n, |x k|)).of_isClosed_subset
    (isClosed_pitmanStanleyPolytope x) fun y hy ↦ ⟨hy.1, fun i ↦ ?_⟩
  have h1 : y i ≤ ∑ k ∈ Finset.univ.filter (· ≤ i), y k :=
    Finset.single_le_sum (fun k _ ↦ hy.1 k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  have h2 : ∑ k ∈ Finset.univ.filter (· ≤ i), y k ≤ ∑ k ∈ Finset.univ.filter (· ≤ i), x k :=
    hy.2 i
  have h3 : ∑ k ∈ Finset.univ.filter (· ≤ i), x k ≤ ∑ k ∈ Finset.univ.filter (· ≤ i), |x k| :=
    Finset.sum_le_sum fun k _ ↦ le_abs_self (x k)
  have h4 : ∑ k ∈ Finset.univ.filter (· ≤ i), |x k| ≤ ∑ k : Fin n, |x k| :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (x k)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Every Pitman–Stanley polytope has finite Lebesgue measure. -/
theorem volume_pitmanStanleyPolytope_ne_top {n : ℕ} (x : Fin n → ℝ) :
    MeasureTheory.volume (pitmanStanleyPolytope x) ≠ ⊤ :=
  (isCompact_pitmanStanleyPolytope x).measure_lt_top.ne

/-- The Pitman–Stanley polytope `pitmanStanleyPolytope x` is nonempty if and only
if every prefix sum of `x` is nonnegative. -/
theorem pitmanStanleyPolytope_nonempty_iff {n : ℕ} {x : Fin n → ℝ} :
    (pitmanStanleyPolytope x).Nonempty ↔
      ∀ j : Fin n, 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i := by
  constructor
  · rintro ⟨y, hy⟩ j
    exact (Finset.sum_nonneg fun i _ ↦ hy.1 i).trans (hy.2 j)
  · intro hx
    refine ⟨0, fun _ ↦ le_rfl, fun j ↦ ?_⟩
    simpa using hx j

/-- If `x` has all coordinates nonnegative, then `0` lies in
`PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope x`. -/
theorem zero_mem_pitmanStanleyPolytope {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (0 : Fin n → ℝ) ∈ pitmanStanleyPolytope x := by
  refine ⟨fun _ ↦ le_rfl, fun j ↦ ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  exact Finset.sum_nonneg fun i _ ↦ hx i

/-- If `x` has all coordinates nonnegative, then `x` lies in
`PaperLib.PitmanStanleyPolytope.pitmanStanleyPolytope x`. -/
theorem self_mem_pitmanStanleyPolytope {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    x ∈ pitmanStanleyPolytope x :=
  ⟨hx, dominanceLe_refl x⟩

/-- The map `x ↦ pitmanStanleyPolytope x` is injective on vectors with nonnegative
coordinates. -/
theorem pitmanStanleyPolytope_injective_on_nonneg {n : ℕ} {x x' : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i)
    (heq : pitmanStanleyPolytope x = pitmanStanleyPolytope x') : x = x' := by
  have hx_mem : x ∈ pitmanStanleyPolytope x' := heq ▸ self_mem_pitmanStanleyPolytope hx
  have hx'_mem : x' ∈ pitmanStanleyPolytope x := heq.symm ▸ self_mem_pitmanStanleyPolytope hx'
  exact dominanceLe_antisymm hx_mem.2 hx'_mem.2

/-- The normalized volume `(Module.finrank ℝ (affineSpan ℝ P).direction)! * volume.real P` of a
subset `P : Set E` (equal to `n! * volume.real P` when `P` is full-dimensional in `ℝⁿ`). -/
@[expose] noncomputable def normalizedVolume {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasureTheory.MeasureSpace E] (P : Set E) : ℝ :=
  (Nat.factorial (Module.finrank ℝ (affineSpan ℝ P).direction) : ℝ) *
    MeasureTheory.volume.real P

/-- Definitional unfolding of `PaperLib.PitmanStanleyPolytope.normalizedVolume`. -/
theorem normalizedVolume_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasureTheory.MeasureSpace E] (P : Set E) :
    normalizedVolume P =
      (Nat.factorial (Module.finrank ℝ (affineSpan ℝ P).direction) : ℝ) *
        MeasureTheory.volume.real P :=
  rfl

private theorem pitmanStanleyPolytope_fin3_unit_eq_orthantSimplex :
    pitmanStanleyPolytope (![1, 0, 0] : Fin 3 → ℝ) = MeasureTheory.orthantSimplex 3 1 := by
  ext y
  rw [mem_pitmanStanleyPolytope, MeasureTheory.mem_orthantSimplex_iff, dominanceLe_iff]
  constructor
  · rintro ⟨hy0, hydom⟩
    refine ⟨hy0, ?_⟩
    have h2 := hydom 2
    have huniv : Finset.univ.filter (· ≤ (2 : Fin 3)) = (Finset.univ : Finset (Fin 3)) := by
      decide
    rw [huniv] at h2
    have hsum : ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) i = 1 := by
      simp [Fin.sum_univ_three]
    rwa [hsum] at h2
  · rintro ⟨hy0, hysum⟩
    refine ⟨hy0, fun j ↦ ?_⟩
    have hle : ∑ i ∈ Finset.univ.filter (· ≤ j), y i ≤ ∑ i : Fin 3, y i :=
      Finset.sum_le_univ_sum_of_nonneg hy0
    have hrhs : ∑ i ∈ Finset.univ.filter (· ≤ j), (![1, 0, 0] : Fin 3 → ℝ) i = 1 := by
      fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_three]
    rw [hrhs]
    exact hle.trans hysum

/-- Concrete affine-dimension witness on `Fin 3`: `pitmanStanleyPolytope ![1, 0, 0]` is
full-dimensional (`finrank = 3`). -/
theorem finrank_direction_affineSpan_pitmanStanleyPolytope_fin3 :
    Module.finrank ℝ
      (affineSpan ℝ (pitmanStanleyPolytope (![1, 0, 0] : Fin 3 → ℝ))).direction = 3 := by
  let P := pitmanStanleyPolytope (![1, 0, 0] : Fin 3 → ℝ)
  have h0 : (0 : Fin 3 → ℝ) ∈ P := zero_mem_pitmanStanleyPolytope (by
    intro i; fin_cases i <;> norm_num)
  have he : ∀ i : Fin 3, Pi.single i (1 : ℝ) ∈ P := by
    intro i
    rw [show P = MeasureTheory.orthantSimplex 3 1 from
        pitmanStanleyPolytope_fin3_unit_eq_orthantSimplex,
      MeasureTheory.mem_orthantSimplex_iff]
    refine ⟨fun k ↦ ?_, by simp⟩
    by_cases hk : k = i <;> simp [hk]
  have htop : (affineSpan ℝ P).direction = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) ?_
    rw [direction_affineSpan]
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (he i) h0
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Concrete Euclidean volume witness on `Fin 3`:
`volume.real (pitmanStanleyPolytope ![1, 0, 0]) = 1 / 6`. -/
theorem volume_real_pitmanStanleyPolytope_fin3 :
    MeasureTheory.volume.real (pitmanStanleyPolytope (![1, 0, 0] : Fin 3 → ℝ)) = 1 / 6 := by
  rw [pitmanStanleyPolytope_fin3_unit_eq_orthantSimplex, MeasureTheory.Measure.real,
    MeasureTheory.volume_orthantSimplex 3 zero_le_one, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Concrete normalized volume witness on `Fin 3`:
`normalizedVolume (pitmanStanleyPolytope ![1, 0, 0]) = 1`. -/
theorem normalizedVolume_pitmanStanleyPolytope_fin3 :
    normalizedVolume (pitmanStanleyPolytope (![1, 0, 0] : Fin 3 → ℝ)) = 1 := by
  rw [normalizedVolume_def, finrank_direction_affineSpan_pitmanStanleyPolytope_fin3,
    volume_real_pitmanStanleyPolytope_fin3]
  norm_num

example :
    (![1, 2] : Fin 2 → ℝ) ∈ pitmanStanleyPolytope (![1, 2] : Fin 2 → ℝ) :=
  self_mem_pitmanStanleyPolytope fun i ↦ by fin_cases i <;> norm_num

example :
    (![2, 1] : Fin 2 → ℝ) ∉ pitmanStanleyPolytope (![1, 2] : Fin 2 → ℝ) := by
  intro h
  have h0 := h.2 0
  have hf : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by decide
  rw [hf, Finset.sum_singleton, Finset.sum_singleton] at h0
  norm_num at h0

end PitmanStanleyPolytope

/-! ### Balanced sequences and Catalan enumeration -/

section BalancedSequences

/-- A sequence `k : Fin n → ℕ` is a **balanced sequence** of length `n` if every prefix sum
`∑ i ≤ j, k i` is at least `j.1 + 1` and the total sum `∑ i, k i` equals `n`. -/
@[expose] def IsBalancedSeq {n : ℕ} (k : Fin n → ℕ) : Prop :=
  (∀ j : Fin n, j.1 + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), k i) ∧ ∑ i : Fin n, k i = n

/-- Definitional unfolding of `PaperLib.PitmanStanleyPolytope.IsBalancedSeq`. -/
theorem isBalancedSeq_def {n : ℕ} (k : Fin n → ℕ) :
    IsBalancedSeq k =
      ((∀ j : Fin n, j.1 + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), k i) ∧
        ∑ i : Fin n, k i = n) :=
  rfl

/-- Characterization of `PaperLib.PitmanStanleyPolytope.IsBalancedSeq`. -/
theorem isBalancedSeq_iff {n : ℕ} {k : Fin n → ℕ} :
    IsBalancedSeq k ↔
      (∀ j : Fin n, j.1 + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), k i) ∧
        ∑ i : Fin n, k i = n :=
  Iff.rfl

/-- Decidability instance for `PaperLib.PitmanStanleyPolytope.IsBalancedSeq`. -/
instance instDecidablePredIsBalancedSeq {n : ℕ} : DecidablePred (@IsBalancedSeq n) :=
  fun k ↦
    decidable_of_iff
      ((∀ j : Fin n, j.1 + 1 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), k i) ∧ ∑ i : Fin n, k i = n)
      isBalancedSeq_iff.symm

/-- Every coordinate of a balanced sequence of length `n` is at most `n`. -/
theorem isBalancedSeq_le_self {n : ℕ} {k : Fin n → ℕ} (hk : IsBalancedSeq k) (i : Fin n) :
    k i ≤ n :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hk.2

/-- The finset of all balanced sequences of length `n`. -/
@[expose] def balancedSequences (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic n).filter IsBalancedSeq

/-- Definitional unfolding of `PaperLib.PitmanStanleyPolytope.balancedSequences`. -/
theorem balancedSequences_def (n : ℕ) :
    balancedSequences n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic n).filter IsBalancedSeq :=
  rfl

/-- Membership characterization for `PaperLib.PitmanStanleyPolytope.balancedSequences`. -/
@[simp, grind =]
theorem mem_balancedSequences {n : ℕ} {k : Fin n → ℕ} :
    k ∈ balancedSequences n ↔ IsBalancedSeq k := by
  simp only [balancedSequences_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ isBalancedSeq_le_self h i, h⟩⟩

/-- A sequence `k : Fin n → ℕ` is balanced if and only if its corresponding finitely supported
function `Finsupp.equivFunOnFinite.symm k : Fin n →₀ ℕ` is a parking count vector in the
sense of `Combinatorics.IsParkingCount`. -/
theorem isBalancedSeq_iff_isParkingCount {n : ℕ} (k : Fin n → ℕ) :
    IsBalancedSeq k ↔ IsParkingCount (Finsupp.equivFunOnFinite.symm k) := by
  rw [isBalancedSeq_iff, isParkingCount_iff, Finsupp.degree_eq_sum]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact and_comm

private theorem filter_lt_succ_eq_filter_le {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < j.1 + 1) =
      Finset.univ.filter (· ≤ j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

private theorem card_filter_lt_eq {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

private theorem sum_ite_lt_eq_sum_filter {n m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) :
    (∑ i : Fin n, if (i : ℕ) < m then f i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), f i := by
  rw [Finset.sum_filter]

/-- Explicit bijection between balanced sequences of length `n` and Łukasiewicz lattice paths
of length `n`, given by shifting each entry by `s_i = k_i - 1`. -/
@[expose] def balancedSeqEquivLukasiewiczPath (n : ℕ) :
    {k : Fin n → ℕ // IsBalancedSeq k} ≃ LukasiewiczPath n where
  toFun k :=
    { steps := fun i ↦ (k.1 i : ℤ) - 1
      step_ge := fun i ↦ by omega
      prefix_nonneg := fun m hm ↦ by
        rw [sum_ite_lt_eq_sum_filter]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp
        · let j : Fin n := ⟨m - 1, by omega⟩
          have hj : j.1 + 1 = m := Nat.sub_add_cancel hmpos
          have hflt : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m) =
              Finset.univ.filter (· ≤ j) := by
            simpa [hj] using filter_lt_succ_eq_filter_le j
          rw [hflt]
          have hcard : (Finset.univ.filter (· ≤ j)).card = m := by
            rw [← hflt, card_filter_lt_eq hm]
          have hbal : (m : ℤ) ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), (k.1 i : ℤ) := by
            exact_mod_cast hj ▸ k.2.1 j
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
          omega
      final_zero := by
        have hsum : (∑ i : Fin n, (k.1 i : ℤ)) = (n : ℤ) := by
          exact_mod_cast k.2.2
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_one, sub_self] }
  invFun p :=
    ⟨fun i ↦ (p.steps i + 1).toNat, by
      have hstep : ∀ i : Fin n, ((p.steps i + 1).toNat : ℤ) = p.steps i + 1 := fun i ↦ by
        have := p.step_ge i
        omega
      refine ⟨fun j ↦ ?_, ?_⟩
      · suffices ((j.1 + 1 : ℕ) : ℤ) ≤
            ∑ i ∈ Finset.univ.filter (· ≤ j), ((p.steps i + 1).toNat : ℤ) by
          exact_mod_cast this
        have hflt := filter_lt_succ_eq_filter_le j
        have hcard : (Finset.univ.filter (· ≤ j)).card = j.1 + 1 := by
          rw [← hflt, card_filter_lt_eq j.2]
        have hp : 0 ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), p.steps i := by
          have hp0 := p.prefix_nonneg (j.1 + 1) j.2
          rwa [sum_ite_lt_eq_sum_filter, hflt] at hp0
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        omega
      · suffices (∑ i : Fin n, ((p.steps i + 1).toNat : ℤ)) = (n : ℤ) by
          exact_mod_cast this
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, p.final_zero, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one, zero_add]⟩
  left_inv k := Subtype.ext <| funext fun i ↦ by
    dsimp only
    omega
  right_inv p := LukasiewiczPath.ext <| funext fun i ↦ by
    have := p.step_ge i
    dsimp only
    omega

/-- Step formula for `PaperLib.PitmanStanleyPolytope.balancedSeqEquivLukasiewiczPath`. -/
@[simp]
theorem balancedSeqEquivLukasiewiczPath_apply_steps (n : ℕ)
    (k : {k : Fin n → ℕ // IsBalancedSeq k}) (i : Fin n) :
    (balancedSeqEquivLukasiewiczPath n k).steps i = (k.1 i : ℤ) - 1 :=
  rfl

/-- Inverse evaluation formula for `balancedSeqEquivLukasiewiczPath`. -/
@[simp]
theorem balancedSeqEquivLukasiewiczPath_symm_apply_coe (n : ℕ)
    (p : LukasiewiczPath n) (i : Fin n) :
    ((balancedSeqEquivLukasiewiczPath n).symm p : Fin n → ℕ) i = (p.steps i + 1).toNat :=
  rfl

/-- **Catalan enumeration of balanced sequences**: the number of balanced sequences of length `n`
equals the Catalan number `catalan n`. -/
theorem card_balancedSequences (n : ℕ) : (balancedSequences n).card = catalan n := by
  let e : {k : Fin n → ℕ // k ∈ balancedSequences n} ≃ LukasiewiczPath n :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_balancedSequences).trans
      (balancedSeqEquivLukasiewiczPath n)
  rw [← Fintype.card_coe, Fintype.card_congr e, _root_.card_lukasiewiczPath]

/-- Concrete balanced-sequence count for `n = 1`: `(balancedSequences 1).card = 1`. -/
theorem balancedSequences_one_card : (balancedSequences 1).card = 1 := by
  rw [card_balancedSequences, catalan_one]

/-- Concrete balanced-sequence count for `n = 2`: `(balancedSequences 2).card = 2`. -/
theorem balancedSequences_two_card : (balancedSequences 2).card = 2 := by
  rw [card_balancedSequences, catalan_two]

/-- Concrete balanced-sequence count for `n = 3`: `(balancedSequences 3).card = 5`. -/
theorem balancedSequences_three_card : (balancedSequences 3).card = 5 := by
  rw [card_balancedSequences, catalan_three]

example : IsBalancedSeq (![2, 0] : Fin 2 → ℕ) := by
  decide

example : ¬ IsBalancedSeq (![0, 2] : Fin 2 → ℕ) := by
  decide

end BalancedSequences

/-! ### Pitman–Stanley volume and parking polynomials -/

section VolumeAndParkingPolynomials

/-- The **Pitman–Stanley volume polynomial**
$V_n(X_0, \dots, X_{n-1}) = \sum_{k \in K_n} \prod_{i=0}^{n-1} \frac{X_i^{k_i}}{k_i!}$
in `MvPolynomial (Fin n) ℚ`. -/
@[expose] noncomputable def psVolumePoly (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∑ k ∈ balancedSequences n,
    ∏ i : Fin n, MvPolynomial.C (((k i).factorial : ℚ)⁻¹) * (MvPolynomial.X i) ^ (k i)

/-- Definitional unfolding of `PaperLib.PitmanStanleyPolytope.psVolumePoly`. -/
theorem psVolumePoly_def (n : ℕ) :
    psVolumePoly n =
      ∑ k ∈ balancedSequences n,
        ∏ i : Fin n, MvPolynomial.C (((k i).factorial : ℚ)⁻¹) * (MvPolynomial.X i) ^ (k i) :=
  rfl

/-- The **parking occupation polynomial**
$P_n(X_0, \dots, X_{n-1}) = \sum_{a \in \mathrm{PF}_n} \prod_{r=0}^{n-1} X_{a_r}$
in `MvPolynomial (Fin n) ℕ`. -/
@[expose] noncomputable def psParkingPoly (n : ℕ) : MvPolynomial (Fin n) ℕ :=
  ∑ a ∈ parkingFunctions n, ∏ r : Fin n, MvPolynomial.X (a r)

/-- Definitional unfolding of `PaperLib.PitmanStanleyPolytope.psParkingPoly`. -/
theorem psParkingPoly_def (n : ℕ) :
    psParkingPoly n = ∑ a ∈ parkingFunctions n, ∏ r : Fin n, MvPolynomial.X (a r) :=
  rfl

/-- Evaluation of `PaperLib.PitmanStanleyPolytope.psVolumePoly n` at a point `x : Fin n → ℚ`. -/
@[simp]
theorem eval_psVolumePoly (n : ℕ) (x : Fin n → ℚ) :
    MvPolynomial.eval x (psVolumePoly n) =
      ∑ k ∈ balancedSequences n, ∏ i : Fin n, ((k i).factorial : ℚ)⁻¹ * x i ^ k i := by
  simp [psVolumePoly_def]

/-- Evaluation of `PaperLib.PitmanStanleyPolytope.psParkingPoly n` at a point `x : Fin n → ℕ`. -/
@[simp]
theorem eval_psParkingPoly (n : ℕ) (x : Fin n → ℕ) :
    MvPolynomial.eval x (psParkingPoly n) =
      ∑ a ∈ parkingFunctions n, ∏ r : Fin n, x (a r) := by
  simp [psParkingPoly_def]

/-- Algebra-homomorphism evaluation of `psVolumePoly n` at `x : Fin n → R`
over any `ℚ`-semifield `R`. -/
theorem aeval_psVolumePoly {R : Type*} [Semifield R] [Algebra ℚ R] (n : ℕ) (x : Fin n → R) :
    MvPolynomial.aeval x (psVolumePoly n) =
      ∑ k ∈ balancedSequences n, ∏ i : Fin n, ((k i).factorial : R)⁻¹ * x i ^ k i := by
  simp [psVolumePoly_def]

/-- Algebra-homomorphism evaluation of `psParkingPoly n` at `x : Fin n → R`
over any commutative semiring `R`. -/
theorem aeval_psParkingPoly {R : Type*} [CommSemiring R] (n : ℕ) (x : Fin n → R) :
    MvPolynomial.aeval x (psParkingPoly n) =
      ∑ a ∈ parkingFunctions n, ∏ r : Fin n, x (a r) := by
  simp [psParkingPoly_def]

end VolumeAndParkingPolynomials

end PaperLib.PitmanStanleyPolytope
