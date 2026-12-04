module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# Dominant Partitions, Alternant Determinants, and Gelfand–Tsetlin Schur Polynomials

This module establishes the algebraic and analytic theory of dominant polynomial weights,
alternant determinants, and complex Schur polynomials in arbitrary rank `m`, serving as the
symmetric-function core for the unramified Cauchy–Littlewood and mirabolic adjoint identities:

1. **Dominant weights, staircase bijections, and mirabolic shift decompositions**:
   Length-`≤ m` partitions (`DominantWeight m`), total weight, zero-padded extension `padZero`,
   uniform column shift `shift`, the mirabolic shift equivalence
   `DominantWeight n × ℕ ≃ DominantWeight (n + 1)`, and the ascending staircase equivalence
   `DominantWeight m ≃ { k : Fin m → ℕ // StrictMono k }`.
2. **Alternant matrices, Vandermonde determinants, and Gelfand–Tsetlin Schur polynomials**:
   Recursive Gelfand–Tsetlin branching definition of `schurPoly` valid and continuous at all tuples
   in `Fin m → ℂ` (including colliding Satake parameters), degree-`|μ|` homogeneity, scalar-shift
   covariance, zero-extension stability, and explicit polynomial-geometric norm bounds.
3. **Bialternant factorization, dense injective perturbations, and permutation symmetry**:
   Weyl–Jacobi–Trudi bialternant identity `det (alternantMat μ.ascExp x) = s_μ(x) * V(x)` proved
   for all `x : Fin m → ℂ`, bialternant ratio formulas on the regular locus, explicit deterministic
   regularization sequences, full `Equiv.Perm (Fin m)` symmetry, and concrete rank-`2` evaluations.

## Main declarations

- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.DominantWeight`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.mirabolicDecompEquiv`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.ascExpEquiv`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.alternantMat`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.vandermondeDet`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.interlacingFinset`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.schurPoly`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.det_alternantMat_ascExp`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.schurPoly_comp_perm`

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Ch. I, §3–§5.
- A. Ichino and T. Ikeda, *On the central critical values of triple product L-functions*, 2010, §2.
- R. N. Harris, *The refined Gross–Prasad conjecture for unitary groups*, 2014, §3.
-/

@[expose] public section
noncomputable section

open Filter Finset Matrix
open scoped BigOperators Topology

namespace UnitaryShimura.MacdonaldBesselIntegral.CauchySchur

/-! ### 1. Dominant Partitions, Staircase Exponents, and Mirabolic Shift Decomposition -/

/-- A dominant polynomial weight (partition of length at most `m`), represented as a weakly
decreasing tuple `μ 0 ≥ μ 1 ≥ ⋯ ≥ μ (m - 1) ≥ 0` in `Fin m → ℕ`. -/
@[ext]
structure DominantWeight (m : ℕ) where
  /-- Underlying part-indexing function `Fin m → ℕ`. -/
  toFun : Fin m → ℕ
  /-- Dominance condition `i ≤ j → toFun j ≤ toFun i`. -/
  antitone' : Antitone toFun

namespace DominantWeight

instance instCoeFun {m : ℕ} : CoeFun (DominantWeight m) (fun _ ↦ Fin m → ℕ) :=
  ⟨DominantWeight.toFun⟩

/-- The zero partition `(0, …, 0)` of length `m`. -/
instance instZero {m : ℕ} : Zero (DominantWeight m) :=
  ⟨⟨fun _ ↦ 0, antitone_const⟩⟩

instance instInhabited {m : ℕ} : Inhabited (DominantWeight m) :=
  ⟨0⟩

instance instDecidableEq {m : ℕ} : DecidableEq (DominantWeight m) :=
  fun μ ν ↦ decidable_of_iff (∀ i : Fin m, μ i = ν i) (by
    rw [DominantWeight.ext_iff, funext_iff])

instance instCountable {m : ℕ} : Countable (DominantWeight m) :=
  Function.Injective.countable (f := DominantWeight.toFun) (fun _ _ h ↦ DominantWeight.ext h)

@[scoped simp]
theorem coe_mk {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f) :
    ((⟨f, hf⟩ : DominantWeight m) : Fin m → ℕ) = f :=
  rfl

@[scoped simp]
theorem zero_apply {m : ℕ} (i : Fin m) : (0 : DominantWeight m) i = 0 :=
  rfl

theorem antitone {m : ℕ} (μ : DominantWeight m) : Antitone μ :=
  μ.antitone'

theorem toFun_injective (m : ℕ) :
    Function.Injective (DominantWeight.toFun : DominantWeight m → (Fin m → ℕ)) :=
  fun _ _ h ↦ DominantWeight.ext h

/-- Total weight `|μ| = ∑ i : Fin m, μ i` of a dominant partition. -/
def weight {m : ℕ} (μ : DominantWeight m) : ℕ :=
  ∑ i : Fin m, μ i

/-- Definitional expansion of `DominantWeight.weight`. -/
theorem weight_def {m : ℕ} (μ : DominantWeight m) : μ.weight = ∑ i : Fin m, μ i :=
  rfl

@[simp]
theorem weight_zero (m : ℕ) : (0 : DominantWeight m).weight = 0 := by
  simp [weight]

/-- Constant rectangular partition `(c, c, …, c)` of length `m`. -/
def const (m c : ℕ) : DominantWeight m :=
  ⟨fun _ ↦ c, antitone_const⟩

@[simp]
theorem const_apply (m c : ℕ) (i : Fin m) : const m c i = c :=
  rfl

@[simp]
theorem const_zero (m : ℕ) : const m 0 = 0 := by
  ext i
  rfl

@[simp]
theorem weight_const (m c : ℕ) : (const m c).weight = m * c := by
  simp [weight]

/-- Single-row symmetric-power partition `(k, 0, …, 0)` in `DominantWeight (m + 1)`. -/
def singleRow (m k : ℕ) : DominantWeight (m + 1) where
  toFun := Fin.cons k (fun _ ↦ 0)
  antitone' := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ le_refl k) (fun _ _ ↦ Nat.zero_le k) j
    · refine Fin.cases ?_ (fun _ _ ↦ le_refl 0) j
      exact fun hij ↦ absurd hij (not_le_of_gt (Fin.succ_pos i'))

@[simp]
theorem singleRow_zero (m k : ℕ) : singleRow m k 0 = k :=
  rfl

@[simp]
theorem singleRow_succ (m k : ℕ) (i : Fin m) : singleRow m k i.succ = 0 :=
  rfl

@[simp]
theorem weight_singleRow (m k : ℕ) : (singleRow m k).weight = k := by
  simp [weight, Fin.sum_univ_succ]

/-- Zero-padded extension appending `0` at the last coordinate `Fin.last n`. -/
def padZero {n : ℕ} (μ : DominantWeight n) : DominantWeight (n + 1) where
  toFun := Fin.snoc μ 0
  antitone' := by
    intro i j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro _
      simp [Fin.snoc_last]
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · exact fun hij ↦ absurd hij (not_le_of_gt (Fin.castSucc_lt_last j'))
      · intro hij
        simp only [Fin.snoc_castSucc]
        exact μ.antitone (Fin.castSucc_le_castSucc_iff.mp hij)

@[simp]
theorem padZero_castSucc {n : ℕ} (μ : DominantWeight n) (i : Fin n) :
    μ.padZero i.castSucc = μ i := by
  simp [padZero]

@[simp]
theorem padZero_last {n : ℕ} (μ : DominantWeight n) :
    μ.padZero (Fin.last n) = 0 := by
  simp [padZero]

@[simp]
theorem padZero_zero (n : ℕ) : (0 : DominantWeight n).padZero = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · simp
  · simp

@[simp]
theorem weight_padZero {n : ℕ} (μ : DominantWeight n) : μ.padZero.weight = μ.weight := by
  simp [weight, Fin.sum_univ_castSucc]

theorem padZero_injective (n : ℕ) :
    Function.Injective (padZero : DominantWeight n → DominantWeight (n + 1)) := by
  intro μ ν h
  ext i
  simpa using congrArg (fun w : DominantWeight (n + 1) ↦ w i.castSucc) h

theorem padZero_const_one (k : ℕ) : (const 1 k).padZero = singleRow 1 k := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Uniform column shift adding `c` to every part of `μ`. -/
def shift {m : ℕ} (μ : DominantWeight m) (c : ℕ) : DominantWeight m where
  toFun i := μ i + c
  antitone' _ _ hij := Nat.add_le_add_right (μ.antitone hij) c

@[simp]
theorem shift_apply {m : ℕ} (μ : DominantWeight m) (c : ℕ) (i : Fin m) :
    μ.shift c i = μ i + c :=
  rfl

@[simp]
theorem shift_zero {m : ℕ} (μ : DominantWeight m) : μ.shift 0 = μ := by
  ext i
  simp

theorem shift_add {m : ℕ} (μ : DominantWeight m) (c d : ℕ) :
    (μ.shift c).shift d = μ.shift (c + d) := by
  ext i
  simp [Nat.add_assoc]

@[simp]
theorem weight_shift {m : ℕ} (μ : DominantWeight m) (c : ℕ) :
    (μ.shift c).weight = μ.weight + m * c := by
  simp [weight, Finset.sum_add_distrib]

/-- Truncated difference `i ↦ ν i.castSucc - ν (Fin.last n)` stripping the minimal part. -/
def unpadMin {n : ℕ} (ν : DominantWeight (n + 1)) : DominantWeight n where
  toFun i := ν i.castSucc - ν (Fin.last n)
  antitone' _ _ hij :=
    Nat.sub_le_sub_right (ν.antitone (Fin.castSucc_le_castSucc_iff.mpr hij)) _

@[simp]
theorem unpadMin_apply {n : ℕ} (ν : DominantWeight (n + 1)) (i : Fin n) :
    ν.unpadMin i = ν i.castSucc - ν (Fin.last n) :=
  rfl

@[simp]
theorem unpadMin_zero (n : ℕ) : (0 : DominantWeight (n + 1)).unpadMin = 0 := by
  ext i
  simp

/-- Ascending staircase exponent `j ↦ μ j.rev + j.val`, matching `Matrix.vandermonde` at `μ = 0`. -/
def ascExp {m : ℕ} (μ : DominantWeight m) : Fin m → ℕ :=
  fun j ↦ μ j.rev + j.val

@[simp]
theorem ascExp_apply {m : ℕ} (μ : DominantWeight m) (j : Fin m) :
    μ.ascExp j = μ j.rev + j.val :=
  rfl

theorem ascExp_zero {m : ℕ} (j : Fin m) : (0 : DominantWeight m).ascExp j = j.val := by
  simp

theorem strictMono_ascExp {m : ℕ} (μ : DominantWeight m) : StrictMono μ.ascExp :=
  fun _ _ hij ↦ Nat.add_lt_add_of_le_of_lt (μ.antitone (le_of_lt (Fin.rev_lt_rev.mpr hij))) hij

/-- Classical descending staircase exponent `j ↦ μ j + j.rev.val`. -/
def staircase {m : ℕ} (μ : DominantWeight m) : Fin m → ℕ :=
  fun j ↦ μ j + j.rev.val

@[simp]
theorem staircase_apply {m : ℕ} (μ : DominantWeight m) (j : Fin m) :
  μ.staircase j = μ j + j.rev.val :=
  rfl

theorem staircase_zero {m : ℕ} (j : Fin m) : (0 : DominantWeight m).staircase j = j.rev.val := by
  simp

theorem staircase_rev {m : ℕ} (μ : DominantWeight m) (j : Fin m) :
    μ.staircase j.rev = μ.ascExp j := by
  simp [staircase, ascExp]

theorem strictAnti_staircase {m : ℕ} (μ : DominantWeight m) : StrictAnti μ.staircase :=
  fun _ _ hij ↦ Nat.add_lt_add_of_le_of_lt (μ.antitone (le_of_lt hij)) (Fin.rev_lt_rev.mpr hij)

end DominantWeight

open scoped DominantWeight

/-- Exact mirabolic shift bijection `DominantWeight n × ℕ ≃ DominantWeight (n + 1)` sending
`(μ, c)` to `(μ.padZero).shift c`. -/
def mirabolicDecompEquiv (n : ℕ) : DominantWeight n × ℕ ≃ DominantWeight (n + 1) where
  toFun p := p.1.padZero.shift p.2
  invFun ν := (ν.unpadMin, ν (Fin.last n))
  left_inv p := by
    rcases p with ⟨μ, c⟩
    ext i
    · simp
    · simp
  right_inv ν := by
    ext i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp
    · simp only [DominantWeight.shift_apply, DominantWeight.padZero_castSucc,
        DominantWeight.unpadMin_apply]
      exact Nat.sub_add_cancel (ν.antitone (Fin.le_last i'.castSucc))

@[scoped simp]
theorem mirabolicDecompEquiv_apply (n : ℕ) (μ : DominantWeight n) (c : ℕ) :
    mirabolicDecompEquiv n (μ, c) = μ.padZero.shift c :=
  rfl

@[scoped simp]
theorem mirabolicDecompEquiv_symm_apply (n : ℕ) (ν : DominantWeight (n + 1)) :
    (mirabolicDecompEquiv n).symm ν = (ν.unpadMin, ν (Fin.last n)) :=
  rfl

theorem mirabolicDecompEquiv_zero (n : ℕ) :
    mirabolicDecompEquiv n (0, 0) = 0 := by
  simp

theorem weight_mirabolicDecompEquiv (n : ℕ) (μ : DominantWeight n) (c : ℕ) :
    (mirabolicDecompEquiv n (μ, c)).weight = μ.weight + (n + 1) * c := by
  simp

private lemma strictMono_fin_add_step {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f) (i : Fin m) :
    ∀ (d : ℕ) (j : Fin m), j.val = i.val + d → f i + d ≤ f j := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have heq : i = j := Fin.ext (by omega)
    rw [heq, Nat.add_zero]
  | succ d ih =>
    intro j hj
    let j' : Fin m := ⟨i.val + d, by omega⟩
    have hlt : j' < j := Fin.lt_def.mpr (by
      change i.val + d < j.val
      omega)
    have step1 : f i + d ≤ f j' := ih j' rfl
    have step2 : f j' + 1 ≤ f j := hf hlt
    omega

lemma strictMono_fin_add_le {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    {i j : Fin m} (hij : i ≤ j) :
    f i + (j.val - i.val) ≤ f j :=
  strictMono_fin_add_step hf i (j.val - i.val) j (by
    have hle : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
    omega)

lemma strictMono_fin_val_le {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f) (j : Fin m) :
    j.val ≤ f j := by
  rcases m with _ | m
  · exact j.elim0
  · have h := strictMono_fin_add_step hf 0 j.val j (by simp)
    omega

/-- Equivalence between `DominantWeight m` and strictly increasing exponent tuples
`{ k : Fin m → ℕ // StrictMono k }` via `DominantWeight.ascExp`. -/
def ascExpEquiv (m : ℕ) : DominantWeight m ≃ { k : Fin m → ℕ // StrictMono k } where
  toFun μ := ⟨μ.ascExp, μ.strictMono_ascExp⟩
  invFun k :=
    { toFun := fun i ↦ k.1 i.rev - i.rev.val
      antitone' := fun i j hij ↦ by
        change k.1 j.rev - j.rev.val ≤ k.1 i.rev - i.rev.val
        have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
        have hadd := strictMono_fin_add_le k.2 hrev
        have hle1 := strictMono_fin_val_le k.2 j.rev
        have hle2 := strictMono_fin_val_le k.2 i.rev
        have hrle : j.rev.val ≤ i.rev.val := Fin.le_iff_val_le_val.mp hrev
        omega }
  left_inv μ := by
    ext i
    change (μ i.rev.rev + i.rev.val) - i.rev.val = μ i
    rw [Fin.rev_rev, Nat.add_sub_cancel]
  right_inv := by
    intro k
    apply Subtype.ext
    funext j
    change (k.1 j.rev.rev - j.rev.rev.val) + j.val = k.1 j
    rw [Fin.rev_rev]
    exact Nat.sub_add_cancel (strictMono_fin_val_le k.2 j)

@[scoped simp]
theorem ascExpEquiv_apply_coe (m : ℕ) (μ : DominantWeight m) :
    (ascExpEquiv m μ).1 = μ.ascExp :=
  rfl

theorem ascExpEquiv_zero_val (m : ℕ) (j : Fin m) :
    (ascExpEquiv m 0).1 j = j.val := by
  simp

/-! ### 2. Alternant Matrices, Vandermonde Determinants, and Gelfand–Tsetlin Schur Polynomials -/

/-- The `m × m` alternant matrix `(x i) ^ (k j)` attached to an exponent tuple `k : Fin m → ℕ`
and complex parameters `x : Fin m → ℂ`. -/
def alternantMat {m : ℕ} (k : Fin m → ℕ) (x : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ (x i) ^ (k j)

@[simp]
theorem alternantMat_apply {m : ℕ} (k : Fin m → ℕ) (x : Fin m → ℂ) (i j : Fin m) :
    alternantMat k x i j = (x i) ^ (k j) :=
  rfl

@[simp]
theorem alternantMat_ascExp_zero {m : ℕ} (x : Fin m → ℂ) :
    alternantMat (0 : DominantWeight m).ascExp x = Matrix.vandermonde x := by
  ext i j
  simp

theorem alternantMat_fin_one (k : Fin 1 → ℕ) (x : Fin 1 → ℂ) :
    (alternantMat k x).det = (x 0) ^ (k 0) := by
  rw [Matrix.det_fin_one, alternantMat_apply]

/-- Ascending Vandermonde determinant `det (Matrix.vandermonde x) = ∏_{i < j} (x j - x i)`. -/
def vandermondeDet {m : ℕ} (x : Fin m → ℂ) : ℂ :=
  (Matrix.vandermonde x).det

theorem vandermondeDet_eq_prod {m : ℕ} (x : Fin m → ℂ) :
    vandermondeDet x = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

@[simp]
theorem vandermondeDet_fin_zero (x : Fin 0 → ℂ) : vandermondeDet x = 1 := by
  simp [vandermondeDet]

@[simp]
theorem vandermondeDet_fin_one (x : Fin 1 → ℂ) : vandermondeDet x = 1 := by
  simp [vandermondeDet]

theorem vandermondeDet_fin_two (x : Fin 2 → ℂ) : vandermondeDet x = x 1 - x 0 := by
  rw [vandermondeDet_eq_prod, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by
    ext j
    fin_cases j
    · simp
    · simp
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by
    ext j
    fin_cases j
    · simp
    · simp
  rw [h0, h1]
  simp

theorem vandermondeDet_ne_zero_iff {m : ℕ} {x : Fin m → ℂ} :
    vandermondeDet x ≠ 0 ↔ Function.Injective x :=
  Matrix.det_vandermonde_ne_zero_iff

@[simp]
theorem vandermondeDet_const_fin_two (a : ℂ) :
    vandermondeDet (fun _ : Fin 2 ↦ a) = 0 := by
  rw [vandermondeDet_fin_two, sub_self]

theorem vandermondeDet_snoc {m : ℕ} (x : Fin m → ℂ) (a : ℂ) :
    vandermondeDet (Fin.snoc x a) = vandermondeDet x * ∏ i : Fin m, (a - x i) := by
  rw [vandermondeDet_eq_prod, vandermondeDet_eq_prod, Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last m) = ∅ := by
    ext j
    simp [Fin.le_last]
  rw [hlast, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsplit : Finset.Ioi i.castSucc =
       insert (Fin.last m) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    ext j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Finset.mem_Ioi, Finset.mem_insert, true_or, iff_true]
      exact Fin.castSucc_lt_last i
    · simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb,
        Fin.castSucc_inj, exists_eq_right, Fin.castSucc_lt_castSucc_iff]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (Fin.castSucc_ne_last j')⟩
  have hnotmem : Fin.last m ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
    simp
  rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_map]
  simp [Fin.snoc_last, Fin.snoc_castSucc, mul_comm]

theorem vandermondeDet_succ {n : ℕ} (x : Fin (n + 1) → ℂ) :
    vandermondeDet x =
      (∏ i : Fin n, (x i.succ - x 0)) * vandermondeDet (x ∘ Fin.succ) := by
  rw [vandermondeDet_eq_prod, vandermondeDet_eq_prod, Fin.prod_univ_succ]
  congr 1
  · have hIoi0 : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
      ext j
      refine Fin.cases ?_ (fun _ ↦ ?_) j
      · simp
      · simp
    rw [hIoi0, Finset.prod_map]
    rfl
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hIoi : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
      ext j
      refine Fin.cases ?_ (fun _ ↦ ?_) j
      · simp
      · simp
    rw [hIoi, Finset.prod_map]
    rfl

lemma antitone_of_mem_interlacingBox {m : ℕ} {ν : DominantWeight (m + 1)} {f : Fin m → ℕ}
    (hf : f ∈ Fintype.piFinset fun i : Fin m ↦ Finset.Icc (ν i.succ) (ν i.castSucc)) :
    Antitone f := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)
    have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf j)
    exact le_trans hj.2 (le_trans (ν.antitone (Fin.succ_le_castSucc_iff.mpr hlt)) hi.1)

/-- Finite set of dominant weights `μ : DominantWeight m` Gelfand–Tsetlin interlacing `ν`,
meaning `ν (i.succ) ≤ μ i ≤ ν (i.castSucc)` for all `i : Fin m`. -/
def interlacingFinset {m : ℕ} (ν : DominantWeight (m + 1)) : Finset (DominantWeight m) :=
  (Fintype.piFinset fun i : Fin m ↦ Finset.Icc (ν i.succ) (ν i.castSucc)).attach.map
    ⟨fun f ↦ ⟨f.1, antitone_of_mem_interlacingBox f.2⟩, fun f g h ↦ by
      ext i
      exact congrArg (fun w : DominantWeight m ↦ w i) h⟩

@[scoped simp]
theorem mem_interlacingFinset_iff {m : ℕ} {ν : DominantWeight (m + 1)} {μ : DominantWeight m} :
    μ ∈ interlacingFinset ν ↔ ∀ i : Fin m, ν i.succ ≤ μ i ∧ μ i ≤ ν i.castSucc := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨⟨f, hf⟩, _, rfl⟩
    exact fun i ↦ Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)
  · intro h
    refine Finset.mem_map.mpr ?_
    have hf : μ.toFun ∈ Fintype.piFinset fun i : Fin m ↦ Finset.Icc (ν i.succ) (ν i.castSucc) :=
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (h i)
    refine ⟨⟨μ.toFun, hf⟩, Finset.mem_attach _ _, ?_⟩
    ext i
    rfl

@[simp]
theorem interlacingFinset_zero (m : ℕ) :
    interlacingFinset (0 : DominantWeight (m + 1)) = {0} := by
  ext μ
  simp only [mem_interlacingFinset_iff, DominantWeight.zero_apply, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i
    change μ i = 0
    have hi := h i
    omega
  · rintro rfl _
    exact ⟨le_refl 0, le_refl 0⟩

@[simp]
theorem interlacingFinset_fin_one (ν : DominantWeight 1) :
    interlacingFinset ν = {0} := by
  ext w
  simp only [mem_interlacingFinset_iff, IsEmpty.forall_iff, true_iff, Finset.mem_singleton]
  ext i
  exact i.elim0

theorem weight_add_last_le_of_mem_interlacingFinset {m : ℕ} {ν : DominantWeight (m + 1)}
    {μ : DominantWeight m} (hμ : μ ∈ interlacingFinset ν) :
    μ.weight + ν (Fin.last m) ≤ ν.weight := by
  have hle : ∑ i : Fin m, μ i ≤ ∑ i : Fin m, ν i.castSucc :=
    Finset.sum_le_sum fun i _ ↦ (mem_interlacingFinset_iff.mp hμ i).2
  rw [DominantWeight.weight, DominantWeight.weight, Fin.sum_univ_castSucc]
  exact Nat.add_le_add_right hle _

theorem weight_le_of_mem_interlacingFinset {m : ℕ} {ν : DominantWeight (m + 1)}
    {μ : DominantWeight m} (hμ : μ ∈ interlacingFinset ν) :
    μ.weight ≤ ν.weight :=
  le_trans (Nat.le_add_right _ _) (weight_add_last_le_of_mem_interlacingFinset hμ)

theorem card_interlacingFinset_le {m : ℕ} (ν : DominantWeight (m + 1)) :
    (interlacingFinset ν).card ≤ (ν.weight + 1) ^ m := by
  rw [interlacingFinset, Finset.card_map, Finset.card_attach, Fintype.card_piFinset]
  have hle : (∏ i : Fin m, (Finset.Icc (ν i.succ) (ν i.castSucc)).card) ≤
      ∏ _i : Fin m, (ν.weight + 1) := by
    gcongr with i
    have hsub : Finset.Icc (ν i.succ) (ν i.castSucc) ⊆ Finset.range (ν.weight + 1) := by
      intro a ha
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact le_trans (Finset.mem_Icc.mp ha).2
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i.castSucc))
    exact le_trans (Finset.card_le_card hsub) (by simp)
  simpa using hle

/-- Schur polynomial `s_μ(x)` in `m` complex variables, defined everywhere on `Fin m → ℂ` via
recursive Gelfand–Tsetlin branching along `Fin.init x` and `x (Fin.last _)`. -/
def schurPoly : {m : ℕ} → DominantWeight m → (Fin m → ℂ) → ℂ
  | 0, _, _ => 1
  | m + 1, ν, x =>
      ∑ μ ∈ interlacingFinset ν,
        schurPoly μ (Fin.init x) * (x (Fin.last m)) ^ (ν.weight - μ.weight)

@[simp]
theorem schurPoly_fin_zero (μ : DominantWeight 0) (x : Fin 0 → ℂ) :
    schurPoly μ x = 1 :=
  rfl

theorem schurPoly_succ {m : ℕ} (ν : DominantWeight (m + 1)) (x : Fin (m + 1) → ℂ) :
    schurPoly ν x =
      ∑ μ ∈ interlacingFinset ν,
        schurPoly μ (Fin.init x) * (x (Fin.last m)) ^ (ν.weight - μ.weight) :=
  rfl

@[simp]
theorem schurPoly_zero_weight {m : ℕ} (x : Fin m → ℂ) :
    schurPoly (0 : DominantWeight m) x = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [schurPoly_succ, interlacingFinset_zero, Finset.sum_singleton, ih]
    simp

theorem schurPoly_fin_one (μ : DominantWeight 1) (x : Fin 1 → ℂ) :
    schurPoly μ x = (x 0) ^ (μ 0) := by
  have hw : μ.weight = μ 0 := by
    simp [DominantWeight.weight]
  rw [schurPoly_succ, interlacingFinset_fin_one, Finset.sum_singleton, schurPoly_fin_zero,
    one_mul, hw, DominantWeight.weight_zero, Nat.sub_zero]
  rfl

theorem schurPoly_smul {m : ℕ} (μ : DominantWeight m) (c : ℂ) (x : Fin m → ℂ) :
    schurPoly μ (c • x) = c ^ μ.weight * schurPoly μ x := by
  induction m with
  | zero =>
    simp [DominantWeight.weight]
  | succ m ih =>
    rw [schurPoly_succ, schurPoly_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hinit : Fin.init (c • x) = c • Fin.init x := rfl
    have hlast : (c • x) (Fin.last m) = c * x (Fin.last m) := rfl
    have hle : w.weight ≤ μ.weight := weight_le_of_mem_interlacingFinset hw
    rw [hinit, hlast, ih w, mul_pow]
    calc
      c ^ w.weight * schurPoly w (Fin.init x) * (c ^ (μ.weight - w.weight) *
          x (Fin.last m) ^ (μ.weight - w.weight))
        = (c ^ w.weight * c ^ (μ.weight - w.weight)) *
            (schurPoly w (Fin.init x) * x (Fin.last m) ^ (μ.weight - w.weight)) := by ring
      _ = c ^ μ.weight *
            (schurPoly w (Fin.init x) * x (Fin.last m) ^ (μ.weight - w.weight)) := by
          rw [← pow_add, Nat.add_sub_of_le hle]

theorem schurPoly_shift {m : ℕ} (μ : DominantWeight m) (c : ℕ) (x : Fin m → ℂ) :
    schurPoly (μ.shift c) x = (∏ i : Fin m, x i) ^ c * schurPoly μ x := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [schurPoly_succ, schurPoly_succ, Fin.prod_univ_castSucc, mul_pow, Finset.mul_sum]
    symm
    refine Finset.sum_bij (M := ℂ) (fun (w : DominantWeight m) _ ↦ w.shift c) ?_ ?_ ?_ ?_
    · intro w hw
      rw [mem_interlacingFinset_iff]
      intro i
      have hi := mem_interlacingFinset_iff.mp hw i
      change μ i.succ + c ≤ w i + c ∧ w i + c ≤ μ i.castSucc + c
      omega
    · intro w₁ _ w₂ _ h
      ext i
      have hi : w₁ i + c = w₂ i + c := congrArg (fun u : DominantWeight m ↦ u i) h
      omega
    · intro u hu
      have hu_mem : ∀ i : Fin m, μ i.succ ≤ u i - c ∧ u i - c ≤ μ i.castSucc := by
        intro i
        have hi := mem_interlacingFinset_iff.mp hu i
        change μ i.succ + c ≤ u i ∧ u i ≤ μ i.castSucc + c at hi
        omega
      refine ⟨⟨fun i ↦ u i - c, fun i j hij ↦ Nat.sub_le_sub_right (u.antitone hij) c⟩,
        mem_interlacingFinset_iff.mpr hu_mem, ?_⟩
      ext i
      have hi := mem_interlacingFinset_iff.mp hu i
      change μ i.succ + c ≤ u i ∧ u i ≤ μ i.castSucc + c at hi
      change (u i - c) + c = u i
      omega
    · intro w hw
      symm
      have hle : w.weight ≤ μ.weight := weight_le_of_mem_interlacingFinset hw
      have hexp : (μ.shift c).weight - (w.shift c).weight = (μ.weight - w.weight) + c := by
        simp only [DominantWeight.weight_shift, Nat.add_mul, one_mul]
        omega
      have hinit_prod : (∏ i : Fin m, x i.castSucc) = ∏ i : Fin m, (Fin.init x) i := rfl
      rw [ih w, hexp, pow_add, hinit_prod]
      ring

theorem schurPoly_snoc_zero_of_last_pos {n : ℕ} (ν : DominantWeight (n + 1)) (y : Fin n → ℂ)
    (hpos : 0 < ν (Fin.last n)) :
    schurPoly ν (Fin.snoc y 0) = 0 := by
  rw [schurPoly_succ]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  have hle := weight_add_last_le_of_mem_interlacingFinset hμ
  have hne : ν.weight - μ.weight ≠ 0 := by omega
  simp [Fin.snoc_last, zero_pow hne]

@[simp]
theorem schurPoly_padZero_snoc_zero {n : ℕ} (μ : DominantWeight n) (y : Fin n → ℂ) :
    schurPoly μ.padZero (Fin.snoc y 0) = schurPoly μ y := by
  rw [schurPoly_succ]
  have hmem : μ ∈ interlacingFinset μ.padZero :=
    mem_interlacingFinset_iff.mpr fun i ↦
      ⟨le_trans (μ.padZero.antitone (Fin.castSucc_le_succ i)) (by simp), by simp⟩
  rw [Finset.sum_eq_single μ]
  · rw [DominantWeight.weight_padZero, Nat.sub_self, pow_zero, mul_one, Fin.init_snoc]
  · intro w hw hne
    have hle : ∀ i : Fin n, w i ≤ μ i := fun i ↦ by
      simpa using (mem_interlacingFinset_iff.mp hw i).2
    have hex : ∃ i : Fin n, w i < μ i := by
      by_contra hnot
      apply hne
      ext i
      exact le_antisymm (hle i) (not_lt.mp fun hlt ↦ hnot ⟨i, hlt⟩)
    rcases hex with ⟨i₀, hi₀⟩
    have hlt : w.weight < μ.weight := by
      rw [DominantWeight.weight, DominantWeight.weight]
      exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    have hsub : μ.padZero.weight - w.weight ≠ 0 := by
      rw [DominantWeight.weight_padZero]
      omega
    rw [Fin.snoc_last, zero_pow hsub, mul_zero]
  · exact fun hnot ↦ absurd hmem hnot

private lemma continuous_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℂ))
  | insert j s hj ih =>
    have heq : (fun a ↦ ∑ i ∈ insert j s, f i a) = fun a ↦ f j a + ∑ i ∈ s, f i a :=
      funext fun _ ↦ Finset.sum_insert hj
    rw [heq]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem continuous_schurPoly {m : ℕ} (μ : DominantWeight m) : Continuous (schurPoly μ) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have hfun : schurPoly μ = fun x : Fin (m + 1) → ℂ ↦
        ∑ w ∈ interlacingFinset μ,
          schurPoly w (Fin.init x) * (x (Fin.last m)) ^ (μ.weight - w.weight) :=
      funext (schurPoly_succ μ)
    rw [hfun]
    refine continuous_sum_finset (interlacingFinset μ) fun w _ ↦ ?_
    have hinit : Continuous (Fin.init : (Fin (m + 1) → ℂ) → (Fin m → ℂ)) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    exact ((ih w).comp hinit).mul ((continuous_apply (Fin.last m)).pow _)

theorem norm_schurPoly_le {m : ℕ} (μ : DominantWeight m) (x : Fin m → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hx : ∀ i : Fin m, ‖x i‖ ≤ R) :
    ‖schurPoly μ x‖ ≤ ((μ.weight + 1 : ℝ) ^ (m * m)) * R ^ μ.weight := by
  induction m with
  | zero =>
    simp [DominantWeight.weight]
  | succ m ih =>
    rw [schurPoly_succ]
    have hbase1 : (1 : ℝ) ≤ (μ.weight + 1 : ℝ) := by
      norm_cast
      omega
    have hsum : ‖∑ w ∈ interlacingFinset μ,
          schurPoly w (Fin.init x) * (x (Fin.last m)) ^ (μ.weight - w.weight)‖ ≤
        ∑ _w ∈ interlacingFinset μ, ((μ.weight + 1 : ℝ) ^ (m * m)) * R ^ μ.weight := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w hw ↦ ?_)
      rw [norm_mul, norm_pow]
      have hw_le : w.weight ≤ μ.weight := weight_le_of_mem_interlacingFinset hw
      have h1 := ih w (Fin.init x) (fun i ↦ hx i.castSucc)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hx (Fin.last m)) (μ.weight - w.weight)
      have hw_base : (w.weight + 1 : ℝ) ^ (m * m) ≤ (μ.weight + 1 : ℝ) ^ (m * m) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hw_le 1) _
      calc
        ‖schurPoly w (Fin.init x)‖ * ‖x (Fin.last m)‖ ^ (μ.weight - w.weight)
          ≤ (((w.weight + 1 : ℝ) ^ (m * m)) * R ^ w.weight) * R ^ (μ.weight - w.weight) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ (((μ.weight + 1 : ℝ) ^ (m * m)) * R ^ w.weight) * R ^ (μ.weight - w.weight) := by
            gcongr
        _ = ((μ.weight + 1 : ℝ) ^ (m * m)) * R ^ μ.weight := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hw_le]
    refine le_trans hsum ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((interlacingFinset μ).card : ℝ) ≤ (μ.weight + 1 : ℝ) ^ m := by
      exact_mod_cast card_interlacingFinset_le μ
    calc
      ((interlacingFinset μ).card : ℝ) * (((μ.weight + 1 : ℝ) ^ (m * m)) * R ^ μ.weight)
        ≤ ((μ.weight + 1 : ℝ) ^ m) * (((μ.weight + 1 : ℝ) ^ (m * m)) * R ^ μ.weight) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((μ.weight + 1 : ℝ) ^ (m + m * m)) * R ^ μ.weight := by
          rw [← mul_assoc, ← pow_add]
      _ ≤ ((μ.weight + 1 : ℝ) ^ ((m + 1) * (m + 1))) * R ^ μ.weight :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase1 (by nlinarith)) (pow_nonneg hR _)

/-! ### 3. The Weyl / Jacobi–Trudi Bialternant Identity, Regularization, and Symmetry -/

private lemma sub_pow_eq_sub_mul_geomSum (u v : ℂ) (d : ℕ) :
    u ^ d - v ^ d = (u - v) * ∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have hsum : (∑ k ∈ Finset.range d, u ^ (k + 1) * v ^ (d - (k + 1))) =
        u * ∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : d - (k + 1) = d - 1 - k := by omega
      rw [hexp, pow_succ']
      ring
    rw [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, hsum]
    calc
      u ^ (d + 1) - v ^ (d + 1) = u * (u ^ d - v ^ d) + (u - v) * v ^ d := by ring
      _ = u * ((u - v) * ∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k)) + (u - v) * v ^ d := by
          rw [ih]
      _ = (u - v) * (u * ∑ k ∈ Finset.range d, u ^ k * v ^ (d - 1 - k) + v ^ d) := by ring

private lemma column_diff_eq_interlacing_sum {m : ℕ} (ν : DominantWeight (m + 1))
    (u xm : ℂ) (j : Fin m) :
    u ^ (ν.ascExp j.succ) - xm ^ (ν.ascExp j.succ - ν.ascExp j.castSucc) *
        u ^ (ν.ascExp j.castSucc) =
      (u - xm) * ∑ q ∈ Finset.Icc (ν j.rev.succ) (ν j.rev.castSucc),
        xm ^ (ν j.rev.castSucc - q) * u ^ (q + j.val) := by
  have hlt : ν.ascExp j.castSucc < ν.ascExp j.succ := ν.strictMono_ascExp j.castSucc_lt_succ
  have ha_cs : ν.ascExp j.castSucc = ν j.rev.succ + j.val := by
    simp [DominantWeight.ascExp_apply, Fin.rev_castSucc]
  have ha_sc : ν.ascExp j.succ = ν j.rev.castSucc + (j.val + 1) := by
    simp [DominantWeight.ascExp_apply, Fin.rev_succ]
  have hle_ν : ν j.rev.succ ≤ ν j.rev.castSucc := ν.antitone (Fin.castSucc_le_succ j.rev)
  let d := ν.ascExp j.succ - ν.ascExp j.castSucc
  have hd_def : d = ν.ascExp j.succ - ν.ascExp j.castSucc := rfl
  have ha_succ : ν.ascExp j.succ = ν.ascExp j.castSucc + d := by omega
  have hd_eq : d = (ν j.rev.castSucc - ν j.rev.succ) + 1 := by omega
  have h1 : u ^ (ν.ascExp j.succ) - xm ^ d * u ^ (ν.ascExp j.castSucc) =
      u ^ (ν.ascExp j.castSucc) * (u ^ d - xm ^ d) := by
    rw [ha_succ, pow_add]
    ring
  rw [← hd_def, h1, sub_pow_eq_sub_mul_geomSum u xm d]
  have h2 :
      u ^ (ν.ascExp j.castSucc) * ((u - xm) * ∑ k ∈ Finset.range d, u ^ k * xm ^ (d - 1 - k)) =
        (u - xm) * ∑ k ∈ Finset.range d, u ^ (ν.ascExp j.castSucc + k) * xm ^ (d - 1 - k) := by
    calc
      u ^ (ν.ascExp j.castSucc) * ((u - xm) * ∑ k ∈ Finset.range d, u ^ k * xm ^ (d - 1 - k))
        = (u - xm) *
            (u ^ (ν.ascExp j.castSucc) * ∑ k ∈ Finset.range d, u ^ k * xm ^ (d - 1 - k)) := by
            ring
      _ = (u - xm) * ∑ k ∈ Finset.range d, u ^ (ν.ascExp j.castSucc + k) * xm ^ (d - 1 - k) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_add]
            ring
  rw [h2]
  congr 1
  have hmap : Finset.Icc (ν j.rev.succ) (ν j.rev.castSucc) =
      (Finset.range d).map ⟨fun k ↦ ν j.rev.succ + k, fun _ _ h ↦ Nat.add_left_cancel h⟩ := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    refine ⟨fun ⟨hq1, hq2⟩ ↦ ⟨q - ν j.rev.succ, by omega, ?_⟩, ?_⟩
    · change ν j.rev.succ + (q - ν j.rev.succ) = q
      omega
    · rintro ⟨k, hk, hkq⟩
      change ν j.rev.succ + k = q at hkq
      omega
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hexp1 : ν.ascExp j.castSucc + k = (ν j.rev.succ + k) + j.val := by omega
  have hexp2 : d - 1 - k = ν j.rev.castSucc - (ν j.rev.succ + k) := by omega
  change u ^ (ν.ascExp j.castSucc + k) * xm ^ (d - 1 - k) =
    xm ^ (ν j.rev.castSucc - (ν j.rev.succ + k)) * u ^ ((ν j.rev.succ + k) + j.val)
  rw [hexp1, hexp2, mul_comm]

/-- **Bialternant Identity (Weyl–Jacobi–Trudi)**: for every dominant weight `μ : DominantWeight m`
and every parameter tuple `x : Fin m → ℂ`, the ascending alternant determinant factors as
`schurPoly μ x * vandermondeDet x`. -/
theorem det_alternantMat_ascExp {m : ℕ} (μ : DominantWeight m) (x : Fin m → ℂ) :
    (alternantMat μ.ascExp x).det = schurPoly μ x * vandermondeDet x := by
  induction m with
  | zero => simp [alternantMat, schurPoly_fin_zero, vandermondeDet_fin_zero]
  | succ m ih =>
    let xm := x (Fin.last m)
    let c : Fin m → ℂ := fun j ↦ xm ^ (μ.ascExp j.succ - μ.ascExp j.castSucc)
    have hB_ex : ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
        (∀ i : Fin (m + 1), B i 0 = alternantMat μ.ascExp x i 0) ∧
        (∀ (i : Fin (m + 1)) (j : Fin m),
          B i j.succ =
            alternantMat μ.ascExp x i j.succ - c j * alternantMat μ.ascExp x i j.castSucc) :=
      ⟨Matrix.of fun i j ↦ Fin.cases (alternantMat μ.ascExp x i 0)
        (fun k ↦ alternantMat μ.ascExp x i k.succ - c k * alternantMat μ.ascExp x i k.castSucc) j,
        fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    rcases hB_ex with ⟨B, hB_zero, hB_succ⟩
    have hdetB : (alternantMat μ.ascExp x).det = B.det := by
      refine Matrix.det_eq_of_forall_col_eq_smul_add_pred c (fun i ↦ (hB_zero i).symm) ?_
      intro i j
      rw [hB_succ, sub_add_cancel]
    rw [hdetB, Matrix.det_succ_row B (Fin.last m)]
    have hrow_zero : ∀ j : Fin m, B (Fin.last m) j.succ = 0 := by
      intro j
      rw [hB_succ, alternantMat_apply, alternantMat_apply]
      have hle := le_of_lt (μ.strictMono_ascExp j.castSucc_lt_succ)
      change xm ^ (μ.ascExp j.succ) - xm ^ (μ.ascExp j.succ - μ.ascExp j.castSucc) *
        xm ^ (μ.ascExp j.castSucc) = 0
      rw [← pow_add, Nat.sub_add_cancel hle, sub_self]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · have hB0 : B (Fin.last m) 0 = xm ^ (μ (Fin.last m)) := by
        rw [hB_zero, alternantMat_apply]
        simp [DominantWeight.ascExp_apply, xm]
      have hsign : ((-1 : ℂ) ^ ((Fin.last m : ℕ) + ((0 : Fin (m + 1)) : ℕ))) = (-1 : ℂ) ^ m := by
        simp
      have hsub_eq : B.submatrix (Fin.last m).succAbove (Fin.succAbove (0 : Fin (m + 1))) =
          B.submatrix Fin.castSucc Fin.succ := by
        rw [Fin.succAbove_last, Fin.succAbove_zero]
      rw [hsign, hB0, hsub_eq]
      have hS_ex : ∃ S : Matrix (Fin m) (Fin m) ℂ, ∀ i j : Fin m, S i j =
          ∑ q ∈ Finset.Icc (μ j.rev.succ) (μ j.rev.castSucc),
            xm ^ (μ j.rev.castSucc - q) * (x i.castSucc) ^ (q + j.val) :=
        ⟨Matrix.of fun i j ↦ ∑ q ∈ Finset.Icc (μ j.rev.succ) (μ j.rev.castSucc),
          xm ^ (μ j.rev.castSucc - q) * (x i.castSucc) ^ (q + j.val), fun _ _ ↦ rfl⟩
      rcases hS_ex with ⟨S, hS_apply⟩
      let box := fun j : Fin m ↦ Finset.Icc (μ j.rev.succ) (μ j.rev.castSucc)
      have hsub : B.submatrix Fin.castSucc Fin.succ =
          Matrix.of fun i j ↦ (x i.castSucc - xm) * S i j := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.of_apply, hB_succ, alternantMat_apply,
          alternantMat_apply, hS_apply]
        exact column_diff_eq_interlacing_sum μ (x i.castSucc) xm j
      rw [hsub, Matrix.det_mul_column]
      have hprod_sign : ((-1 : ℂ) ^ m) * (∏ i : Fin m, (x i.castSucc - xm)) =
          ∏ i : Fin m, (xm - x i.castSucc) := by
        have hneg : (∏ i : Fin m, (x i.castSucc - xm)) =
            ∏ i : Fin m, ((-1 : ℂ) * (xm - x i.castSucc)) :=
          Finset.prod_congr rfl fun _ _ ↦ by ring
        rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← mul_assoc, ← mul_pow]
        norm_num
      have hST : S.det = ∑ p ∈ Fintype.piFinset box,
          (∏ j : Fin m, xm ^ (μ j.rev.castSucc - p j)) *
            (Matrix.of fun i j : Fin m ↦ (x i.castSucc) ^ (p j + j.val)).det := by
        rw [← Matrix.det_transpose]
        have hT_eq : Sᵀ.det = Matrix.detRowAlternating.toMultilinearMap
            (fun j : Fin m ↦ ∑ q ∈ box j,
              fun i : Fin m ↦ xm ^ (μ j.rev.castSucc - q) * (x i.castSucc) ^ (q + j.val)) := by
          change Sᵀ.det = (Matrix.of fun j i : Fin m ↦
            (∑ q ∈ box j, fun k : Fin m ↦
              xm ^ (μ j.rev.castSucc - q) * (x k.castSucc) ^ (q + j.val)) i).det
          congr 1
          ext j i
          simp [Matrix.transpose_apply, hS_apply, box, Finset.sum_apply]
        rw [hT_eq, MultilinearMap.map_sum_finset]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hrow : Matrix.detRowAlternating.toMultilinearMap
            (fun j i : Fin m ↦ xm ^ (μ j.rev.castSucc - p j) * (x i.castSucc) ^ (p j + j.val)) =
            (Matrix.of fun j i : Fin m ↦ xm ^ (μ j.rev.castSucc - p j) *
              ((Matrix.of fun k l : Fin m ↦ (x k.castSucc) ^ (p l + l.val))ᵀ j i)).det := rfl
        rw [hrow, Matrix.det_mul_column, Matrix.det_transpose]
      have hsum_interlace :
          (xm ^ (μ (Fin.last m))) * S.det = schurPoly μ x * vandermondeDet (Fin.init x) := by
        rw [hST, Finset.mul_sum, schurPoly_succ, Finset.sum_mul]
        symm
        refine Finset.sum_bij (M := ℂ)
          (fun (w : DominantWeight m) _ ↦ fun j : Fin m ↦ w j.rev) ?_ ?_ ?_ ?_
        · intro w hw
          rw [Fintype.mem_piFinset]
          exact fun j ↦ Finset.mem_Icc.mpr (mem_interlacingFinset_iff.mp hw j.rev)
        · intro w₁ _ w₂ _ h
          ext r
          simpa [Fin.rev_rev] using congrArg (fun f : Fin m → ℕ ↦ f r.rev) h
        · intro p hp
          have hp_box : ∀ r : Fin m, μ r.succ ≤ p r.rev ∧ p r.rev ≤ μ r.castSucc := fun r ↦ by
            simpa [Fin.rev_rev] using Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp r.rev)
          have hp_anti : Antitone (fun r : Fin m ↦ p r.rev) := by
            refine antitone_of_mem_interlacingBox (ν := μ) ?_
            rw [Fintype.mem_piFinset]
            exact fun r ↦ Finset.mem_Icc.mpr (hp_box r)
          refine ⟨⟨fun r ↦ p r.rev, hp_anti⟩, mem_interlacingFinset_iff.mpr hp_box, ?_⟩
          funext j
          change p j.rev.rev = p j
          rw [Fin.rev_rev]
        · intro w hw
          symm
          have halt : (Matrix.of fun i j : Fin m ↦ (x i.castSucc) ^ (w j.rev + j.val)) =
              alternantMat w.ascExp (Fin.init x) := rfl
          rw [halt, ih w (Fin.init x)]
          have hprod_xm : (∏ j : Fin m, xm ^ (μ j.rev.castSucc - w j.rev)) =
              xm ^ (∑ r : Fin m, (μ r.castSucc - w r)) := by
            rw [Finset.prod_pow_eq_pow_sum]
            congr 1
            exact Equiv.sum_comp Fin.revPerm (fun r : Fin m ↦ μ r.castSucc - w r)
          have hsum_sub : μ (Fin.last m) + ∑ r : Fin m, (μ r.castSucc - w r) =
              μ.weight - w.weight := by
            have hadd : (∑ r : Fin m, (μ r.castSucc - w r)) + ∑ r : Fin m, w r =
                ∑ r : Fin m, μ r.castSucc := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ ↦
                Nat.sub_add_cancel (mem_interlacingFinset_iff.mp hw r).2
            have hw_sum : w.weight = ∑ r : Fin m, w r := rfl
            have hμ_sum : μ.weight = (∑ r : Fin m, μ r.castSucc) + μ (Fin.last m) := by
              rw [DominantWeight.weight, Fin.sum_univ_castSucc]
            omega
          rw [hprod_xm]
          calc
            xm ^ μ (Fin.last m) * (xm ^ (∑ r : Fin m, (μ r.castSucc - w r)) *
                (schurPoly w (Fin.init x) * vandermondeDet (Fin.init x)))
              = (xm ^ μ (Fin.last m) * xm ^ (∑ r : Fin m, (μ r.castSucc - w r))) *
                  schurPoly w (Fin.init x) * vandermondeDet (Fin.init x) := by ring
            _ = schurPoly w (Fin.init x) * xm ^ (μ.weight - w.weight) *
                  vandermondeDet (Fin.init x) := by
                rw [← pow_add, hsum_sub]
                ring
      have hvand : vandermondeDet x =
          vandermondeDet (Fin.init x) * ∏ i : Fin m, (xm - x i.castSucc) := by
        conv_lhs => rw [(Fin.snoc_init_self x).symm]
        exact vandermondeDet_snoc (Fin.init x) xm
      calc
        (-1 : ℂ) ^ m * xm ^ μ (Fin.last m) * ((∏ i : Fin m, (x i.castSucc - xm)) * S.det)
          = ((xm ^ μ (Fin.last m)) * S.det) *
              (((-1 : ℂ) ^ m) * ∏ i : Fin m, (x i.castSucc - xm)) := by ring
        _ = (schurPoly μ x * vandermondeDet (Fin.init x)) *
              ∏ i : Fin m, (xm - x i.castSucc) := by rw [hsum_interlace, hprod_sign]
        _ = schurPoly μ x * vandermondeDet x := by
            rw [hvand]
            ring
    · intro j _ hj0
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      rw [hrow_zero k, mul_zero, zero_mul]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0

/-- **Bialternant Ratio Formula**: when `x : Fin m → ℂ` has pairwise distinct coordinates,
`schurPoly μ x` equals the ratio `(alternantMat μ.ascExp x).det / vandermondeDet x`. -/
theorem schurPoly_eq_det_alternantMat_div_vandermondeDet {m : ℕ}
    (μ : DominantWeight m) {x : Fin m → ℂ} (hx : Function.Injective x) :
    schurPoly μ x = (alternantMat μ.ascExp x).det / vandermondeDet x := by
  have hv : vandermondeDet x ≠ 0 := vandermondeDet_ne_zero_iff.mpr hx
  rw [det_alternantMat_ascExp, mul_div_cancel_right₀ _ hv]

/-- Descending-staircase bialternant ratio formula matching classical `(λ_j + m - 1 - j)`
conventions whenever `Function.Injective x`. -/
theorem schurPoly_eq_det_staircase_div {m : ℕ}
    (μ : DominantWeight m) {x : Fin m → ℂ} (hx : Function.Injective x) :
    schurPoly μ x =
      (alternantMat μ.staircase x).det /
        (alternantMat (0 : DominantWeight m).staircase x).det := by
  have hcol : ∀ w : DominantWeight m,
      alternantMat w.staircase x = (alternantMat w.ascExp x).submatrix id Fin.revPerm := by
    intro w
    ext i j
    simp [alternantMat_apply, DominantWeight.staircase_apply, DominantWeight.ascExp_apply]
  rw [hcol μ, hcol 0, Matrix.det_permute', Matrix.det_permute', alternantMat_ascExp_zero]
  have hs : ((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := m))) with h | h
    · simp [h]
    · simp [h]
  change schurPoly μ x =
    (((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : ℂ) * (alternantMat μ.ascExp x).det) /
      (((Equiv.Perm.sign (Fin.revPerm (n := m)) : ℤ) : ℂ) * vandermondeDet x)
  rw [mul_div_mul_left _ _ hs]
  exact schurPoly_eq_det_alternantMat_div_vandermondeDet μ hx

private lemma exists_pos_sepGap {m : ℕ} (x : Fin m → ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, x i ≠ x j → δ ≤ ‖x i - x j‖ := by
  suffices ∀ s : Finset (Fin m × Fin m),
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ s, x p.1 ≠ x p.2 → δ ≤ ‖x p.1 - x p.2‖ by
    obtain ⟨δ, hδ_pos, hδ⟩ := this Finset.univ
    exact ⟨δ, hδ_pos, fun i j hij ↦ hδ (i, j) (Finset.mem_univ _) hij⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ hp ↦ absurd hp (Finset.notMem_empty _)⟩
  | insert p s _ ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih
    by_cases hp : x p.1 = x p.2
    · refine ⟨δ₁, hδ₁_pos, fun q hq hneq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact absurd hp hneq
      · exact hδ₁ q hqs hneq
    · refine ⟨min δ₁ ‖x p.1 - x p.2‖, lt_min hδ₁_pos (norm_sub_pos_iff.mpr hp), fun q hq hneq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hδ₁ q hqs hneq)

/-- Deterministic injective perturbation sequence converging to any `x : Fin m → ℂ` within a
prescribed uniform coordinate radius `η > 0`. -/
theorem exists_injective_perturb_seq {m : ℕ} (x : Fin m → ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ zSeq : ℕ → (Fin m → ℂ),
      (∀ r : ℕ, Function.Injective (zSeq r)) ∧
      (∀ (r : ℕ) (i : Fin m), ‖zSeq r i - x i‖ ≤ η) ∧
      Tendsto zSeq atTop (nhds x) := by
  obtain ⟨gap, hgap_pos, hgap⟩ := exists_pos_sepGap x
  let δ := min (gap / (2 * ((m : ℝ) + 1))) (η / ((m : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (div_pos hgap_pos (by positivity)) (div_pos hη (by positivity))
  let zSeq : ℕ → (Fin m → ℂ) :=
    fun r i ↦ x i + (((δ / ((r : ℝ) + 1)) : ℝ) : ℂ) * (i.val : ℂ)
  refine ⟨zSeq, ?_, ?_, ?_⟩
  · intro r
    let ε := δ / ((r : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    have hε_le_δ : ε ≤ δ := div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hε_lt : ε * (m : ℝ) < gap := by
      have h1 : ε * (m : ℝ) ≤ (gap / (2 * ((m : ℝ) + 1))) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (le_trans hε_le_δ (min_le_left _ _)) (Nat.cast_nonneg m)
      have h2 : (gap / (2 * ((m : ℝ) + 1))) * (m : ℝ) < gap := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact lt_of_le_of_lt h1 h2
    intro i j heq
    change x i + (ε : ℂ) * (i.val : ℂ) = x j + (ε : ℂ) * (j.val : ℂ) at heq
    by_cases hxeq : x i = x j
    · rw [hxeq, add_right_inj] at heq
      have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      exact Fin.ext (Nat.cast_injective (R := ℂ) (mul_left_cancel₀ hε0 heq))
    · have hgap_ij : gap ≤ ‖x i - x j‖ := hgap i j hxeq
      have hdiff : x i - x j = (ε : ℂ) * ((j.val : ℂ) - (i.val : ℂ)) := by linear_combination heq
      have hnorm : ‖x i - x j‖ ≤ ε * (m : ℝ) := by
        rw [hdiff, norm_mul, Complex.norm_of_nonneg hε_pos.le]
        have hsub_real : ((j.val : ℂ) - (i.val : ℂ)) =
            (((j.val : ℝ) - (i.val : ℝ) : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hsub_real, Complex.norm_real, Real.norm_eq_abs]
        have hi : (i.val : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
        have hj : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast j.isLt
        have habs : |(j.val : ℝ) - (i.val : ℝ)| ≤ (m : ℝ) :=
          abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.val],
            by linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩
        exact mul_le_mul_of_nonneg_left habs hε_pos.le
      linarith
  · intro r i
    let ε := δ / ((r : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
    have hε_le_δ : ε ≤ δ := div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) r])
    change ‖(x i + (ε : ℂ) * (i.val : ℂ)) - x i‖ ≤ η
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hε_pos.le, Complex.norm_natCast]
    have hi : (i.val : ℝ) ≤ (m : ℝ) := le_of_lt (by exact_mod_cast i.isLt)
    have hδ_le : δ * (m : ℝ) ≤ η := by
      calc
        δ * (m : ℝ) ≤ (η / ((m : ℝ) + 1)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)
        _ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact le_trans (mul_le_mul hε_le_δ hi (Nat.cast_nonneg _) hδ_pos.le) hδ_le
  · rw [tendsto_pi_nhds]
    intro i
    have hreal : Tendsto (fun r : ℕ ↦ δ / ((r : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp : Tendsto (fun r : ℕ ↦ (((δ / ((r : ℝ) + 1)) : ℝ) : ℂ) * (i.val : ℂ))
        atTop (nhds 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hreal).mul_const (i.val : ℂ)
    simpa [zSeq] using (tendsto_const_nhds (x := x i)).add hcomp

/-- **Full Permutation Symmetry of Schur Polynomials**: `schurPoly μ` is invariant under
`Equiv.Perm (Fin m)` at all tuples `x : Fin m → ℂ` (including colliding coordinates). -/
theorem schurPoly_comp_perm {m : ℕ} (μ : DominantWeight m) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℂ) :
    schurPoly μ (x ∘ σ) = schurPoly μ x := by
  have hinj_case : ∀ {z : Fin m → ℂ}, Function.Injective z →
      schurPoly μ (z ∘ σ) = schurPoly μ z := by
    intro z hz
    rw [schurPoly_eq_det_alternantMat_div_vandermondeDet μ (hz.comp σ.injective),
      schurPoly_eq_det_alternantMat_div_vandermondeDet μ hz]
    have halt : alternantMat μ.ascExp (z ∘ σ) = (alternantMat μ.ascExp z).submatrix σ id := rfl
    have hvand : Matrix.vandermonde (z ∘ σ) = (Matrix.vandermonde z).submatrix σ id := rfl
    have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · simp [h]
    rw [vandermondeDet, vandermondeDet, halt, hvand, Matrix.det_permute, Matrix.det_permute]
    change (((Equiv.Perm.sign σ : ℤ) : ℂ) * (alternantMat μ.ascExp z).det) /
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (Matrix.vandermonde z).det) = _
    exact mul_div_mul_left _ _ hs
  obtain ⟨zSeq, hz_inj, _, htend_z⟩ := exists_injective_perturb_seq x zero_lt_one
  have htend_zσ : Tendsto (fun r ↦ zSeq r ∘ σ) atTop (nhds (x ∘ σ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mp htend_z (σ i)
  have h1 : Tendsto (fun r ↦ schurPoly μ (zSeq r ∘ σ)) atTop (nhds (schurPoly μ (x ∘ σ))) :=
    ((continuous_schurPoly μ).tendsto (x ∘ σ)).comp htend_zσ
  have h2 : Tendsto (fun r ↦ schurPoly μ (zSeq r ∘ σ)) atTop (nhds (schurPoly μ x)) := by
    have heq : (fun r ↦ schurPoly μ (zSeq r ∘ σ)) = fun r ↦ schurPoly μ (zSeq r) :=
      funext fun r ↦ hinj_case (hz_inj r)
    rw [heq]
    exact ((continuous_schurPoly μ).tendsto x).comp htend_z
  exact tendsto_nhds_unique h1 h2

/-- Canonical equivalence `ℕ ≃ DominantWeight 1` sending `k` to `(k)`. -/
def finOneDomEquiv : ℕ ≃ DominantWeight 1 where
  toFun k := DominantWeight.const 1 k
  invFun μ := μ 0
  left_inv _ := rfl
  right_inv μ := by
    ext i
    rw [Fin.eq_zero i]
    rfl

@[scoped simp]
theorem finOneDomEquiv_apply (k : ℕ) : finOneDomEquiv k = DominantWeight.const 1 k :=
  rfl

theorem finOneDomEquiv_zero : finOneDomEquiv 0 = 0 := by
  rw [finOneDomEquiv_apply, DominantWeight.const_zero]

/-- Explicit `m = 2` (`n = 1`) symmetric-power evaluation
`s_{(k, 0)}(α₀, α₁) = ∑_{a = 0}^k α₀^a α₁^{k - a}`. -/
theorem schurPoly_padZero_fin_two (k : ℕ) (α : Fin 2 → ℂ) :
    schurPoly (DominantWeight.const 1 k).padZero α =
      ∑ a ∈ Finset.Icc 0 k, (α 0) ^ a * (α 1) ^ (k - a) := by
  rw [schurPoly_succ]
  have hw : (DominantWeight.const 1 k).padZero.weight = k := by simp
  rw [hw]
  symm
  refine Finset.sum_bij (M := ℂ) (fun (a : ℕ) _ ↦ DominantWeight.const 1 a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_interlacingFinset_iff]
    intro i
    rw [Fin.eq_zero i]
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h1, DominantWeight.padZero_last, DominantWeight.padZero_castSucc]
    exact Finset.mem_Icc.mp ha
  · exact fun _ _ _ _ h ↦ congrArg (fun w : DominantWeight 1 ↦ w 0) h
  · intro w hw
    have hw0 := mem_interlacingFinset_iff.mp hw 0
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h1, DominantWeight.padZero_last, DominantWeight.padZero_castSucc,
      DominantWeight.const_apply] at hw0
    refine ⟨w 0, Finset.mem_Icc.mpr hw0, ?_⟩
    ext i
    rw [Fin.eq_zero i]
    rfl
  · intro a _
    rw [schurPoly_fin_one, DominantWeight.const_apply, DominantWeight.weight_const, one_mul]
    rfl

/-- At `α = (1, 1)`, the symmetric-power Schur polynomial `s_{(k, 0)}(1, 1)` equals `k + 1`,
demonstrating smooth polynomial continuation across the singular hyperplane `V(1, 1) = 0` where the
naive bialternant denominator vanishes. -/
theorem schurPoly_padZero_ones_fin_two (k : ℕ) :
    schurPoly (DominantWeight.const 1 k).padZero (fun _ : Fin 2 ↦ (1 : ℂ)) = (k + 1 : ℂ) := by
  rw [schurPoly_padZero_fin_two]
  simp

/-- Sharpness witness for the bialternant denominator: at colliding parameters `α = (1, 1)`,
`vandermondeDet α = 0` while `schurPoly (const 1 k).padZero α = k + 1 ≠ 0`, so `Function.Injective`
cannot be omitted in the division formula `schurPoly_eq_det_alternantMat_div_vandermondeDet`. -/
theorem vandermondeDet_zero_and_schurPoly_ne_zero_at_collision (k : ℕ) :
    vandermondeDet (fun _ : Fin 2 ↦ (1 : ℂ)) = 0 ∧
      schurPoly (DominantWeight.const 1 k).padZero (fun _ : Fin 2 ↦ (1 : ℂ)) ≠ 0 := by
  refine ⟨vandermondeDet_const_fin_two 1, ?_⟩
  rw [schurPoly_padZero_ones_fin_two]
  exact_mod_cast Nat.succ_ne_zero k

end UnitaryShimura.MacdonaldBesselIntegral.CauchySchur
