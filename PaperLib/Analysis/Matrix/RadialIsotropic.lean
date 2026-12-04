/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Algebra.Monoid

/-!
# Forster's Radial Isotropic Scaling Theorem and General-Position Perturbation

This module develops general position for finite families of vectors in `ℝᵈ`,
general-position perturbation reductions preserving strict coordinate bounds or bilinear sign
conditions, Barthe–Forster exact isotropic leverage weights via log-determinant minimization,
and Forster's exact radial isotropic scaling theorem in `Matrix.GeneralLinearGroup (Fin d) ℝ`.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.IsGeneralPosition`: a family `u : X → Fin d → ℝ` is in general position
  when every `d`-element subfamily indexed by an embedding `Fin d ↪ X` is linearly independent.

## Main results

* `PaperLib.Matrix.isGeneralPosition_iff_det_ne_zero`: determinant characterization on `d × d`
  row submatrices.
* `PaperLib.Matrix.IsGeneralPosition.ne_zero`,
  `PaperLib.Matrix.IsGeneralPosition.dotProduct_self_pos`,
  `PaperLib.Matrix.IsGeneralPosition.mulVec_gl`,
  `PaperLib.Matrix.IsGeneralPosition.smul_ne_zero`,
  `PaperLib.Matrix.IsGeneralPosition.comp_embedding`: nonvanishing and invariance under
  `GL_d(ℝ)`, nonzero rescaling, and embeddings.
* `PaperLib.Matrix.exists_generalPosition_perturbation`: arbitrarily small entrywise
  perturbation into general position.
* `PaperLib.Matrix.exists_generalPosition_preserving_dotProduct_pos`: general-position
  perturbation preserving finitely many strict signed dot-product inequalities.
* `PaperLib.Matrix.exists_exact_isotropic_weights`: existence of strictly positive weights
  `p : X → ℝ` with equalized leverage scores `p x * (u x ⬝ᵥ M⁻¹ *ᵥ u x) = d / |X|`.
* `PaperLib.Matrix.exists_gl_radialIsotropic`,
  `PaperLib.Matrix.exists_gl_radialIsotropic_euclidean`,
  `PaperLib.Matrix.exists_unit_radialIsotropic`: Forster's radial isotropic scaling theorem.

## References

* J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*, Journal of Computer and System Sciences 65(4) (2002), 612–625,
  DOI `10.1016/S0022-0000(02)00019-3`.
* F. Barthe, *On a reverse form of the Brascamp-Lieb inequality*, Inventiones Mathematicae 134
  (1998), 335–361.
* A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, ISBN `978-1-108-49798-5`.
-/

public section

open Finset Filter Topology
open scoped Matrix

namespace PaperLib

namespace Matrix

section GeneralPosition

/-- A family of vectors `u : X → Fin d → ℝ` is in **general position** if every `d`-element
subfamily indexed by an injection `e : Fin d ↪ X` is linearly independent over `ℝ`. -/
def IsGeneralPosition {X : Type*} {d : ℕ} (u : X → Fin d → ℝ) : Prop :=
  ∀ e : Fin d ↪ X, LinearIndependent ℝ (fun i => u (e i))

/-- Definitional characterization of `PaperLib.Matrix.IsGeneralPosition`. -/
theorem isGeneralPosition_def {X : Type*} {d : ℕ} (u : X → Fin d → ℝ) :
    IsGeneralPosition u ↔ ∀ e : Fin d ↪ X, LinearIndependent ℝ (fun i => u (e i)) :=
  Iff.rfl

private theorem linearIndependent_rows_iff_det_ne_zero {d : ℕ}
    (A : _root_.Matrix (Fin d) (Fin d) ℝ) :
    LinearIndependent ℝ A.row ↔ A.det ≠ 0 := by
  constructor
  · intro hli hdet
    obtain ⟨v, hv_ne, hv_mul⟩ := _root_.Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hsum : ∑ i : Fin d, v i • A.row i = 0 := by
      ext j
      simpa [_root_.Matrix.vecMul, dotProduct, mul_comm] using congrFun hv_mul j
    have hv0 := Fintype.linearIndependent_iff.mp hli v hsum
    exact hv_ne (funext hv0)
  · exact _root_.Matrix.linearIndependent_rows_of_det_ne_zero

/-- A family `u : X → Fin d → ℝ` is in general position if and only if every `d × d` row
submatrix `(_root_.Matrix.of u).submatrix e id` has nonzero determinant. -/
theorem isGeneralPosition_iff_det_ne_zero {X : Type*} {d : ℕ} (u : X → Fin d → ℝ) :
    IsGeneralPosition u ↔ ∀ e : Fin d ↪ X, ((_root_.Matrix.of u).submatrix e id).det ≠ 0 := by
  refine forall_congr' fun e => ?_
  have hrow : ((_root_.Matrix.of u).submatrix e id).row = fun i => u (e i) := rfl
  rw [← hrow]
  exact linearIndependent_rows_iff_det_ne_zero ((_root_.Matrix.of u).submatrix e id)

/-- Every vector in a general-position family on a finite type with `0 < d ≤ |X|` is nonzero. -/
theorem IsGeneralPosition.ne_zero {X : Type*} [Fintype X] {d : ℕ} {u : X → Fin d → ℝ}
    (hu : IsGeneralPosition u) (hd0 : 0 < d) (hd : d ≤ Fintype.card X) (x : X) :
    u x ≠ 0 := by
  classical
  have hcard : d - 1 ≤ Fintype.card {y : X // y ≠ x} := by
    have h1 : Fintype.card {y : X // y = x} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, fun ⟨_, hy⟩ => Subtype.ext hy⟩
    have hcx : Fintype.card {y : X // y ≠ x} = Fintype.card X - 1 := by
      rw [Fintype.card_subtype_compl, h1]
    omega
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (d - 1))
    (β := {y : X // y ≠ x}) (by simpa using hcard)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  let f : Fin (k + 1) → X := Fin.cases x (fun j => (e' j).val)
  have hf : Function.Injective f := by
    intro a b hab
    refine Fin.cases (fun b => ?_) (fun a' b => ?_) a b hab
    · refine Fin.cases (fun _ => rfl) (fun j h => ?_) b
      exact absurd h.symm (e' j).property
    · refine Fin.cases (fun h => ?_) (fun b' h => ?_) b
      · exact absurd h (e' a').property
      · simp only [f, Fin.cases_succ] at h
        exact congrArg Fin.succ (e'.injective (Subtype.ext h))
  exact (hu ⟨f, hf⟩).ne_zero 0

/-- Every vector in a general-position family on a finite type with `0 < d ≤ |X|` has strictly
positive Euclidean self-dot-product. -/
theorem IsGeneralPosition.dotProduct_self_pos {X : Type*} [Fintype X] {d : ℕ}
    {u : X → Fin d → ℝ} (hu : IsGeneralPosition u) (hd0 : 0 < d)
    (hd : d ≤ Fintype.card X) (x : X) :
    0 < u x ⬝ᵥ u x := by
  have hne : u x ≠ 0 := hu.ne_zero hd0 hd x
  have hnn : 0 ≤ u x ⬝ᵥ u x := Finset.sum_nonneg fun i _ => mul_self_nonneg (u x i)
  exact lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp hne))

/-- General position is preserved by left multiplication by an invertible matrix
`A ∈ Matrix.GeneralLinearGroup (Fin d) ℝ`. -/
theorem IsGeneralPosition.mulVec_gl {X : Type*} {d : ℕ} {u : X → Fin d → ℝ}
    (hu : IsGeneralPosition u) (A : _root_.Matrix.GeneralLinearGroup (Fin d) ℝ) :
    IsGeneralPosition (fun x => A.val *ᵥ u x) := by
  intro e
  have hinj : Function.Injective (A.val.mulVecLin) := by
    intro v w hvw
    have h := congrArg (A⁻¹.val *ᵥ ·) hvw
    simp only [_root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec_mulVec] at h
    simpa using h
  exact (hu e).map' A.val.mulVecLin (LinearMap.ker_eq_bot.mpr hinj)

/-- General position is preserved by entrywise scaling with nonzero scalars `c x ≠ 0`. -/
theorem IsGeneralPosition.smul_ne_zero {X : Type*} {d : ℕ} {u : X → Fin d → ℝ}
    (hu : IsGeneralPosition u) {c : X → ℝ} (hc : ∀ x, c x ≠ 0) :
    IsGeneralPosition (fun x => c x • u x) := by
  intro e
  have heq : (fun i => c (e i) • u (e i)) =
      (fun i => Units.mk0 (c (e i)) (hc (e i))) • (fun i => u (e i)) :=
    funext fun i => (Units.smul_def (Units.mk0 (c (e i)) (hc (e i))) (u (e i))).symm
  rw [heq]
  exact (hu e).units_smul (fun i => Units.mk0 (c (e i)) (hc (e i)))

/-- General position is preserved under composition with an embedding `f : Y ↪ X`. -/
theorem IsGeneralPosition.comp_embedding {X Y : Type*} {d : ℕ} {u : X → Fin d → ℝ}
    (hu : IsGeneralPosition u) (f : Y ↪ X) :
    IsGeneralPosition (u ∘ f) :=
  fun e => hu (e.trans f)

end GeneralPosition

section Perturbation

/-- Any finite family `u : X → Fin d → ℝ` admits an arbitrarily small entrywise perturbation
into general position. -/
theorem exists_generalPosition_perturbation {X : Type*} [Finite X] {d : ℕ}
    (u : X → Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u' : X → Fin d → ℝ, IsGeneralPosition u' ∧ ∀ x i, |u' x i - u x i| < ε := by
  classical
  have := Fintype.ofFinite X
  let U : _root_.Matrix X (Fin d) ℝ := _root_.Matrix.of u
  obtain ⟨W, hW⟩ := _root_.Matrix.eventually_det_submatrix_add_smul_ne_zero U
  have hclose : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ x : X, ∀ i : Fin d, |δ * W x i| < ε := by
    refine eventually_all.2 fun x => eventually_all.2 fun i => ?_
    have hcont : Continuous (fun δ : ℝ => |δ * W x i|) :=
      continuous_abs.comp (continuous_id.mul continuous_const)
    have h0 : |((0 : ℝ) * W x i)| < ε := by simpa using hε
    exact (hcont.continuousAt.eventually_lt continuousAt_const h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hdet, hδ⟩ := (hW.and hclose).exists
  refine ⟨fun x i => u x i + δ * W x i, ?_, ?_⟩
  · rw [isGeneralPosition_iff_det_ne_zero]
    intro e
    have heq : (_root_.Matrix.of fun x i => u x i + δ * W x i) = U + δ • W := by
      ext x i
      simp [U, _root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact hdet e
  · intro x i
    simpa [add_sub_cancel_left] using hδ x i

/-- Any finite family `u : X → Fin d → ℝ` satisfying strict signed dot-product inequalities
`0 < s x y * (u x ⬝ᵥ v y)` can be perturbed into general position while preserving all
such strict inequalities. -/
theorem exists_generalPosition_preserving_dotProduct_pos {X Y : Type*} [Finite X] [Finite Y]
    {d : ℕ} (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) (s : X → Y → ℝ)
    (hs : ∀ x y, 0 < s x y * (u x ⬝ᵥ v y)) :
    ∃ u' : X → Fin d → ℝ, IsGeneralPosition u' ∧ ∀ x y, 0 < s x y * (u' x ⬝ᵥ v y) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let U : _root_.Matrix X (Fin d) ℝ := _root_.Matrix.of u
  obtain ⟨W, hW⟩ := _root_.Matrix.eventually_det_submatrix_add_smul_ne_zero U
  have hpos : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ x : X, ∀ y : Y,
      0 < s x y * ((fun i => u x i + δ * W x i) ⬝ᵥ v y) := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    have hcont : Continuous (fun δ : ℝ => s x y * ((fun i => u x i + δ * W x i) ⬝ᵥ v y)) := by
      refine continuous_const.mul ?_
      refine continuous_finsetSum Finset.univ fun i _ => ?_
      exact (continuous_const.add (continuous_id.mul continuous_const)).mul continuous_const
    have h0 : 0 < s x y * ((fun i => u x i + (0 : ℝ) * W x i) ⬝ᵥ v y) := by
      simpa using hs x y
    exact (continuousAt_const.eventually_lt hcont.continuousAt h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hdet, hδ⟩ := (hW.and hpos).exists
  refine ⟨fun x i => u x i + δ * W x i, ?_, hδ⟩
  rw [isGeneralPosition_iff_det_ne_zero]
  intro e
  have heq : (_root_.Matrix.of fun x i => u x i + δ * W x i) = U + δ • W := by
    ext x i
    simp [U, _root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hdet e

end Perturbation

section IsotropicWeights

/-- Sorted top-`d` sum coercivity: if `a : Fin m → ℝ` is antitone with zero sum and `0 < d < m`,
then `(m - 1) * ∑ i < d, a i ≥ max (a 0) (-a (m - 1))`. -/
private theorem sorted_top_sum_coercivity {m d : ℕ} (hd0 : 0 < d) (hdm : d < m)
    (a : Fin m → ℝ) (ha : Antitone a) (hsum : ∑ i, a i = 0) :
    max (a ⟨0, hd0.trans hdm⟩) (-a ⟨m - 1, Nat.sub_lt (hd0.trans hdm) one_pos⟩) ≤
      ((m : ℝ) - 1) * ∑ i : Fin d, a (Fin.castLE hdm.le i) := by
  let b : ℕ → ℝ := fun i => if hi : i < m then a ⟨i, hi⟩ else 0
  have hb_sum : ∑ i ∈ Finset.range m, b i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [b] using hsum
  have hb_anti : ∀ i j, i < m → j < m → i ≤ j → b j ≤ b i := by
    intro i j hi hj hij
    simp only [b, hi, hj, ↓reduceDIte]
    exact ha (Fin.mk_le_mk.mpr hij)
  have htop_eq : ∑ i : Fin d, a (Fin.castLE hdm.le i) = ∑ i ∈ Finset.Ico 0 d, b i := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b, i.isLt.trans hdm, Fin.castLE]
  have hm0 : 0 < m := hd0.trans hdm
  have ha0_nonneg : 0 ≤ b 0 := by
    by_contra! hlt
    have hpos : 0 < ∑ i ∈ Finset.range m, (-b i) := by
      refine Finset.sum_pos ?_ ⟨0, Finset.mem_range.mpr hm0⟩
      intro i hi
      have hle : b i ≤ b 0 := hb_anti 0 i hm0 (Finset.mem_range.mp hi) (Nat.zero_le i)
      linarith
    rw [Finset.sum_neg_distrib, hb_sum, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  have ham_nonneg : 0 ≤ -b (m - 1) := by
    by_contra! hlt
    have hpos : 0 < b (m - 1) := by linarith
    have hgt : 0 < ∑ i ∈ Finset.range m, b i := by
      refine Finset.sum_pos ?_ ⟨0, Finset.mem_range.mpr hm0⟩
      intro i hi
      exact hpos.trans_le (hb_anti i (m - 1) (Finset.mem_range.mp hi)
        (Nat.sub_lt hm0 one_pos) (Nat.le_pred_of_lt (Finset.mem_range.mp hi)))
    linarith
  have h1 : b 0 ≤ ((m : ℝ) - 1) * ∑ i ∈ Finset.Ico 0 d, b i := by
    have hsplit_top : ∑ i ∈ Finset.Ico 0 d, b i = b 0 + ∑ i ∈ Finset.Ico 1 d, b i := by
      rw [← Finset.sum_Ico_consecutive b (Nat.zero_le 1) hd0]
      have h01 : Finset.Ico 0 1 = {0} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [h01, Finset.sum_singleton]
    have hsplit_all : ∑ i ∈ Finset.range m, b i =
        b 0 + ∑ i ∈ Finset.Ico 1 d, b i + ∑ j ∈ Finset.Ico d m, b j := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive b (Nat.zero_le d) hdm.le,
        hsplit_top]
    have hb0 : b 0 = -∑ i ∈ Finset.Ico 1 d, b i - ∑ j ∈ Finset.Ico d m, b j := by linarith
    have hdiff_nonneg : 0 ≤ ∑ i ∈ Finset.Ico 1 d, ∑ j ∈ Finset.Ico d m, (b i - b j) := by
      refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Ico] at hi hj
      exact sub_nonneg.mpr (hb_anti i j (hi.2.trans hdm) hj.2 (hi.2.le.trans hj.1))
    have hcard1 : (Finset.Ico 1 d).card = d - 1 := by simp
    have hcard2 : (Finset.Ico d m).card = m - d := by simp
    have hid : ∑ i ∈ Finset.Ico 1 d, ∑ j ∈ Finset.Ico d m, (b i - b j) =
        ((m : ℝ) - d) * ∑ i ∈ Finset.Ico 1 d, b i -
          ((d : ℝ) - 1) * ∑ j ∈ Finset.Ico d m, b j := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hcard1, hcard2]
      rw [Nat.cast_sub hd0, Nat.cast_sub hdm.le, Nat.cast_one]
    have hmd : (1 : ℝ) ≤ (m : ℝ) - d := by
      have : 1 ≤ m - d := by omega
      have hcast : (1 : ℝ) ≤ ((m - d : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub hdm.le] at hcast
    nlinarith
  have h2 : -b (m - 1) ≤ ((m : ℝ) - 1) * ∑ i ∈ Finset.Ico 0 d, b i := by
    have hm1 : d ≤ m - 1 := Nat.le_sub_one_of_lt hdm
    have hsplit_all : ∑ i ∈ Finset.range m, b i =
        ∑ i ∈ Finset.Ico 0 d, b i + ∑ j ∈ Finset.Ico d (m - 1), b j + b (m - 1) := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive b (Nat.zero_le (m - 1))
        (Nat.sub_le m 1)]
      rw [← Finset.sum_Ico_consecutive b (Nat.zero_le d) hm1]
      have hlast : Finset.Ico (m - 1) m = {m - 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hlast, Finset.sum_singleton]
    have hbm : -b (m - 1) = ∑ i ∈ Finset.Ico 0 d, b i + ∑ j ∈ Finset.Ico d (m - 1), b j := by
      linarith
    have hdiff_nonneg : 0 ≤ ∑ i ∈ Finset.Ico 0 d, ∑ j ∈ Finset.Ico d (m - 1), (b i - b j) := by
      refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Ico] at hi hj
      exact sub_nonneg.mpr (hb_anti i j (hi.2.trans hdm) (hj.2.trans_le (Nat.sub_le m 1))
        (hi.2.le.trans hj.1))
    have hcard1 : (Finset.Ico 0 d).card = d := by simp
    have hcard2 : (Finset.Ico d (m - 1)).card = m - 1 - d := by simp
    have hid : ∑ i ∈ Finset.Ico 0 d, ∑ j ∈ Finset.Ico d (m - 1), (b i - b j) =
        ((m : ℝ) - 1 - d) * ∑ i ∈ Finset.Ico 0 d, b i -
          (d : ℝ) * ∑ j ∈ Finset.Ico d (m - 1), b j := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hcard1, hcard2]
      rw [Nat.cast_sub (by omega : d ≤ m - 1), Nat.cast_sub hm0, Nat.cast_one]
    have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    nlinarith
  rw [htop_eq]
  have hb0_eq : a ⟨0, hd0.trans hdm⟩ = b 0 := by simp [b, hm0]
  have hbm_eq : a ⟨m - 1, Nat.sub_lt hm0 one_pos⟩ = b (m - 1) := by
    simp [b, Nat.sub_lt hm0 one_pos]
  rw [hb0_eq, hbm_eq]
  exact max_le h1 h2

/-- Determinant identity for `∑ i, Real.exp (s i) • vecMulVec (W i) (W i)`. -/
private theorem det_sum_exp_smul_vecMulVec {d : ℕ} (s : Fin d → ℝ)
    (W : _root_.Matrix (Fin d) (Fin d) ℝ) :
    (∑ i, Real.exp (s i) • _root_.Matrix.vecMulVec (W i) (W i)).det =
      W.det ^ 2 * Real.exp (∑ i, s i) := by
  rw [_root_.Matrix.sum_smul_vecMulVec_eq_transpose_mul_diagonal_mul, _root_.Matrix.det_mul,
    _root_.Matrix.det_mul, _root_.Matrix.det_transpose, _root_.Matrix.det_diagonal, Real.exp_sum]
  ring

/-- **Exact isotropic leverage weights** (Barthe 1998; Forster 2002): if `X` is finite with
`0 < d ≤ |X|` and `u : X → Fin d → ℝ` is in general position, then there exist strictly positive
weights `p : X → ℝ` such that `M = ∑ x, p x • vecMulVec (u x) (u x)` is positive definite and
every leverage score satisfies `p x * (u x ⬝ᵥ M⁻¹ *ᵥ u x) = d / |X|`. -/
theorem exists_exact_isotropic_weights {X : Type*} [Fintype X] {d : ℕ}
    (u : X → Fin d → ℝ) (hd0 : 0 < d) (hd : d ≤ Fintype.card X) (hu : IsGeneralPosition u) :
    ∃ p : X → ℝ, (∀ x, 0 < p x) ∧
      (∑ x, p x • _root_.Matrix.vecMulVec (u x) (u x)).PosDef ∧
      ∀ x, p x * (u x ⬝ᵥ ((∑ z, p z • _root_.Matrix.vecMulVec (u z) (u z))⁻¹ *ᵥ u x)) =
        (d : ℝ) / Fintype.card X := by
  classical
  set m : ℕ := Fintype.card X
  have hm0 : 0 < m := hd0.trans_le hd
  have hUdet : ∀ e : Fin d ↪ X, ((_root_.Matrix.of u).submatrix e id).det ≠ 0 :=
    (isGeneralPosition_iff_det_ne_zero u).mp hu
  have hspan : ∀ w : Fin d → ℝ, (∀ x ∈ (univ : Finset X), u x ⬝ᵥ w = 0) → w = 0 := by
    intro w hw
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := X) (by simpa using hd)
    exact _root_.Matrix.eq_zero_of_mulVec_eq_zero (hUdet e) (funext fun i => hw (e i) (mem_univ _))
  -- Case 1: `d = m`, where unit weights `p x = 1` already give exact leverage `1 = d / m`.
  rcases eq_or_lt_of_le hd with hdm | hdm
  · let e : Fin d ≃ X := (Fintype.equivFinOfCardEq hdm.symm).symm
    let W : _root_.Matrix (Fin d) (Fin d) ℝ := (_root_.Matrix.of u).submatrix e.toEmbedding id
    have hWdet : W.det ≠ 0 := hUdet e.toEmbedding
    have hWrow : ∀ i : Fin d, W i = u (e i) := fun i => rfl
    have hM : (∑ x : X, (1 : ℝ) • _root_.Matrix.vecMulVec (u x) (u x)) = Wᵀ * W := by
      rw [← e.sum_comp]
      have h1 : (∑ i : Fin d, (1 : ℝ) • _root_.Matrix.vecMulVec (u (e i)) (u (e i))) =
          ∑ i : Fin d, (1 : ℝ) • _root_.Matrix.vecMulVec (W i) (W i) :=
        Finset.sum_congr rfl fun i _ => by rw [hWrow i]
      rw [h1, _root_.Matrix.sum_smul_vecMulVec_eq_transpose_mul_diagonal_mul]
      simp [_root_.Matrix.diagonal_one]
    have hMpd : (∑ x : X, (1 : ℝ) • _root_.Matrix.vecMulVec (u x) (u x)).PosDef :=
      _root_.Matrix.posDef_sum_smul_vecMulVec univ (fun _ => 1) (fun _ _ => one_pos) u hspan
    have hWM : W * (Wᵀ * W)⁻¹ * Wᵀ = 1 := by
      have hWinv : IsUnit W.det := hWdet.isUnit
      have hWTinv : IsUnit Wᵀ.det := by simpa [_root_.Matrix.det_transpose] using hWinv
      have hinv : (Wᵀ * W)⁻¹ = W⁻¹ * (Wᵀ)⁻¹ := by
        refine _root_.Matrix.inv_eq_right_inv ?_
        calc (Wᵀ * W) * (W⁻¹ * (Wᵀ)⁻¹)
            = Wᵀ * (W * W⁻¹) * (Wᵀ)⁻¹ := by simp only [_root_.Matrix.mul_assoc]
          _ = Wᵀ * 1 * (Wᵀ)⁻¹ := by rw [_root_.Matrix.mul_nonsing_inv W hWinv]
          _ = Wᵀ * (Wᵀ)⁻¹ := by rw [_root_.Matrix.mul_one]
          _ = 1 := _root_.Matrix.mul_nonsing_inv Wᵀ hWTinv
      calc W * (Wᵀ * W)⁻¹ * Wᵀ
          = (W * W⁻¹) * ((Wᵀ)⁻¹ * Wᵀ) := by
            rw [hinv]; simp only [_root_.Matrix.mul_assoc]
        _ = 1 * 1 := by
          rw [_root_.Matrix.mul_nonsing_inv W hWinv, _root_.Matrix.nonsing_inv_mul Wᵀ hWTinv]
        _ = 1 := by rw [_root_.Matrix.mul_one]
    refine ⟨fun _ => 1, fun _ => one_pos, hMpd, fun x => ?_⟩
    have hdm_real : (d : ℝ) / (m : ℝ) = 1 := by
      rw [hdm, div_self (by exact_mod_cast hm0.ne')]
    rw [hdm_real, one_mul, hM]
    let i := e.symm x
    have hxi : u x = W i := by
      rw [hWrow i]
      simp [i]
    have hquad : W i ⬝ᵥ ((Wᵀ * W)⁻¹ *ᵥ W i) = (W * (Wᵀ * W)⁻¹ * Wᵀ) i i := by
      simp only [dotProduct, _root_.Matrix.mulVec, _root_.Matrix.mul_apply,
        _root_.Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hxi, hquad, hWM, _root_.Matrix.one_apply_eq]
  -- Case 2: `0 < d < m`, by coercive log-determinant minimization on the zero-sum hyperplane.
  let M : (X → ℝ) → _root_.Matrix (Fin d) (Fin d) ℝ :=
    fun t => ∑ x, Real.exp (t x) • _root_.Matrix.vecMulVec (u x) (u x)
  have hMpd : ∀ t, (M t).PosDef := fun t =>
    _root_.Matrix.posDef_sum_smul_vecMulVec univ _ (fun _ _ => Real.exp_pos _) u hspan
  let r : ℝ := (d : ℝ) / m
  let φ : (X → ℝ) → ℝ := fun t => Real.log (M t).det - r * ∑ x, t x
  have hM_cont : Continuous M := by
    refine continuous_finsetSum Finset.univ fun x _ => ?_
    exact (Real.continuous_exp.comp (continuous_apply x)).smul continuous_const
  have hφ_cont : Continuous φ := by
    refine (Continuous.log (Continuous.matrix_det hM_cont) fun t => (hMpd t).det_pos.ne').sub ?_
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun x _ => continuous_apply x)
  have hφ_shift : ∀ (t : X → ℝ) (c : ℝ), φ (fun x => t x + c) = φ t := by
    intro t c
    have hMc : M (fun x => t x + c) = Real.exp c • M t := by
      simp only [M, Real.exp_add, smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm (Real.exp c)]
    have hdet : (M (fun x => t x + c)).det = Real.exp c ^ d * (M t).det := by
      rw [hMc, _root_.Matrix.det_smul, Fintype.card_fin]
    have hsum_c : ∑ x : X, (t x + c) = (∑ x, t x) + m * c := by
      simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, m]
    have hpos_det : 0 < (M t).det := (hMpd t).det_pos
    have hpos_exp : 0 < Real.exp c ^ d := pow_pos (Real.exp_pos c) d
    simp only [φ, hdet, Real.log_mul hpos_exp.ne' hpos_det.ne', Real.log_pow, Real.log_exp,
      hsum_c]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    simp only [r]
    field_simp [hm_ne]
    ring
  have hwindow : ∀ (t : X → ℝ) (e : Fin d ↪ X),
      Real.log (((_root_.Matrix.of u).submatrix e id).det ^ 2) + ∑ i, t (e i) ≤
        Real.log (M t).det := by
    intro t e
    let W := (_root_.Matrix.of u).submatrix e id
    have hsplit : M t =
        ∑ i, Real.exp (t (e i)) • _root_.Matrix.vecMulVec (W i) (W i) +
          ∑ x ∈ (univ.map e)ᶜ, Real.exp (t x) • _root_.Matrix.vecMulVec (u x) (u x) := by
      simp only [M]
      rw [← Finset.sum_add_sum_compl (univ.map e), Finset.sum_map]
      rfl
    have hWpd : (∑ i, Real.exp (t (e i)) • _root_.Matrix.vecMulVec (W i) (W i)).PosDef :=
      _root_.Matrix.posDef_sum_smul_vecMulVec univ _ (fun _ _ => Real.exp_pos _) W fun w hw =>
        _root_.Matrix.eq_zero_of_mulVec_eq_zero (hUdet e) (funext fun i => hw i (mem_univ _))
    have hdet := _root_.Matrix.det_le_det_add_sum_smul_vecMulVec (univ.map e)ᶜ hWpd
      (fun x => Real.exp (t x)) (fun _ _ => (Real.exp_pos _).le) u
    rw [← hsplit, det_sum_exp_smul_vecMulVec] at hdet
    have hW2 : 0 < W.det ^ 2 := sq_pos_of_ne_zero (hUdet e)
    calc Real.log (W.det ^ 2) + ∑ i, t (e i)
        = Real.log (W.det ^ 2 * Real.exp (∑ i, t (e i))) := by
          rw [Real.log_mul hW2.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log (M t).det := Real.log_le_log (by positivity) hdet
  obtain ⟨e₀⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := X) (by simpa using hd)
  let C₀ : ℝ := Finset.univ.inf' ⟨e₀, Finset.mem_univ e₀⟩
    (fun e : Fin d ↪ X => Real.log (((_root_.Matrix.of u).submatrix e id).det ^ 2))
  have hC₀ : ∀ e : Fin d ↪ X,
      C₀ ≤ Real.log (((_root_.Matrix.of u).submatrix e id).det ^ 2) :=
    fun e => Finset.inf'_le _ (Finset.mem_univ e)
  have hcoercive : ∀ t : X → ℝ, ∑ x, t x = 0 → ∀ x, |t x| ≤ ((m : ℝ) - 1) * (φ t - C₀) := by
    intro t ht_sum x
    let τ : Fin m ≃ X := (Fintype.equivFin X).symm
    let π := Tuple.sort (fun i : Fin m => -t (τ i))
    let σ : Fin m ≃ X := π.trans τ
    have ha_anti : Antitone (fun i : Fin m => t (σ i)) := by
      intro i j hij
      have hle := Tuple.monotone_sort (fun k : Fin m => -t (τ k)) hij
      simp only [Function.comp_apply] at hle
      simpa [σ, π] using hle
    have hsum_σ : ∑ i : Fin m, t (σ i) = 0 := by
      rw [σ.sum_comp]
      exact ht_sum
    let e : Fin d ↪ X := ⟨fun i => σ (Fin.castLE hdm.le i),
      fun i j hij => Fin.castLE_injective hdm.le (σ.injective hij)⟩
    have hco := sorted_top_sum_coercivity hd0 hdm (fun i => t (σ i)) ha_anti hsum_σ
    have hwin := hwindow t e
    have hφt : φ t = Real.log (M t).det := by simp [φ, ht_sum]
    have hsum_le : ∑ i : Fin d, t (e i) ≤ φ t - C₀ := by linarith [hC₀ e]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      linarith
    have hmul : ((m : ℝ) - 1) * ∑ i : Fin d, t (e i) ≤ ((m : ℝ) - 1) * (φ t - C₀) :=
      mul_le_mul_of_nonneg_left hsum_le hm1
    have hbound_x : |t x| ≤
        max (t (σ ⟨0, hm0⟩)) (-t (σ ⟨m - 1, Nat.sub_lt hm0 one_pos⟩)) := by
      let ix := σ.symm x
      have hx_eq : t x = t (σ ix) := by simp [ix]
      rw [hx_eq, abs_le]
      have hhi : t (σ ix) ≤ t (σ ⟨0, hm0⟩) :=
        ha_anti (Fin.mk_le_mk.mpr (Nat.zero_le ix.val))
      have hlo : t (σ ⟨m - 1, Nat.sub_lt hm0 one_pos⟩) ≤ t (σ ix) :=
        ha_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt ix.isLt))
      have hmax1 := le_max_left (t (σ ⟨0, hm0⟩)) (-t (σ ⟨m - 1, Nat.sub_lt hm0 one_pos⟩))
      have hmax2 := le_max_right (t (σ ⟨0, hm0⟩)) (-t (σ ⟨m - 1, Nat.sub_lt hm0 one_pos⟩))
      exact ⟨by linarith, by linarith⟩
    exact hbound_x.trans (hco.trans hmul)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm_gt : 1 < m := lt_of_le_of_lt hd0 hdm
    have hm_cast : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt
    linarith
  have hC₀_le_φ0 : C₀ ≤ φ 0 := by
    have h := hcoercive 0 (by simp) (e₀ ⟨0, hd0⟩)
    simp only [Pi.zero_apply, abs_zero] at h
    nlinarith
  let R : ℝ := ((m : ℝ) - 1) * (φ 0 - C₀ + 1)
  have hR_pos : 0 < R := mul_pos hm1_pos (by linarith)
  let K : Set (X → ℝ) := {t | ∑ x, t x = 0} ∩ Set.pi Set.univ (fun _ : X => Set.Icc (-R) R)
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_left ?_
    exact isClosed_eq (continuous_finsetSum Finset.univ fun x _ => continuous_apply x)
      continuous_const
  have h0K : (0 : X → ℝ) ∈ K := by
    refine ⟨Finset.sum_const_zero, fun _ _ => ?_⟩
    simp only [Pi.zero_apply, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hK_nonempty : K.Nonempty := ⟨0, h0K⟩
  obtain ⟨t_star, ht_star_mem, ht_star_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty hφ_cont.continuousOn
  have ht_star_global : ∀ t : X → ℝ, φ t_star ≤ φ t := by
    intro t
    let c : ℝ := (∑ z, t z) / m
    let t₀ : X → ℝ := fun x => t x - c
    have ht₀_sum : ∑ x, t₀ x = 0 := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [t₀, c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (∑ x : X, t x) - (m : ℝ) * ((∑ z : X, t z) / (m : ℝ)) = 0
      field_simp [hm_ne]
      ring
    have hφ_t₀ : φ t₀ = φ t := by
      have := hφ_shift t (-c)
      simpa [t₀, sub_eq_add_neg] using this
    rw [← hφ_t₀]
    by_cases ht₀K : t₀ ∈ K
    · exact ht_star_min ht₀K
    · have hex : ∃ x, R < |t₀ x| := by
        by_contra! hle
        apply ht₀K
        refine ⟨ht₀_sum, fun x _ => abs_le.mp (hle x)⟩
      obtain ⟨x, hx⟩ := hex
      have hco := hcoercive t₀ ht₀_sum x
      have hmin0 : φ t_star ≤ φ 0 := ht_star_min h0K
      have hφ0_lt : φ 0 + 1 < φ t₀ := by
        nlinarith [show R < ((m : ℝ) - 1) * (φ t₀ - C₀) from hx.trans_le hco]
      linarith
  -- Step 3: Apply Fermat's theorem to single-coordinate perturbations of `t_star`.
  refine ⟨fun x => Real.exp (t_star x), fun _ => Real.exp_pos _, hMpd t_star, fun x => ?_⟩
  let q : ℝ := Real.exp (t_star x) * (u x ⬝ᵥ ((M t_star)⁻¹ *ᵥ u x))
  let g : ℝ → ℝ := fun δ => φ (Function.update t_star x (t_star x + δ))
  have hg_min : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall fun δ => ?_
    simpa [g] using ht_star_global (Function.update t_star x (t_star x + δ))
  have hdet_upd : ∀ δ : ℝ,
      (M (Function.update t_star x (t_star x + δ))).det =
        (M t_star).det * (1 + (Real.exp δ - 1) * q) := by
    intro δ
    have hupd : M (Function.update t_star x (t_star x + δ)) =
        M t_star + (Real.exp (t_star x + δ) - Real.exp (t_star x)) •
          _root_.Matrix.vecMulVec (u x) (u x) := by
      simp only [M]
      rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
        Function.update_self]
      have hrest : ∑ z ∈ univ.erase x,
            Real.exp (Function.update t_star x (t_star x + δ) z) •
              _root_.Matrix.vecMulVec (u z) (u z) =
          ∑ z ∈ univ.erase x, Real.exp (t_star z) • _root_.Matrix.vecMulVec (u z) (u z) :=
        Finset.sum_congr rfl fun z hz => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
      rw [hrest]
      simp only [sub_smul]
      abel
    rw [hupd, _root_.Matrix.det_add_smul_vecMulVec (hMpd t_star).det_pos.ne'.isUnit,
      Real.exp_add]
    simp only [q]
    ring
  have hsum_upd : ∀ δ : ℝ,
      ∑ z : X, Function.update t_star x (t_star x + δ) z = (∑ z, t_star z) + δ := by
    intro δ
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
      Function.update_self]
    have hrest : ∑ z ∈ univ.erase x, Function.update t_star x (t_star x + δ) z =
        ∑ z ∈ univ.erase x, t_star z :=
      Finset.sum_congr rfl fun z hz =>
        Function.update_of_ne (Finset.ne_of_mem_erase hz) (t_star x + δ) t_star
    rw [hrest]
    ring
  have hg_eq : ∀ δ : ℝ, g δ = φ t_star + Real.log (1 + (Real.exp δ - 1) * q) - r * δ := by
    intro δ
    have hpos_upd : 0 < (M (Function.update t_star x (t_star x + δ))).det :=
      (hMpd (Function.update t_star x (t_star x + δ))).det_pos
    have hy : 0 < 1 + (Real.exp δ - 1) * q :=
      pos_of_mul_pos_right (by rw [← hdet_upd δ]; exact hpos_upd) (hMpd t_star).det_pos.le
    simp only [g, φ, hdet_upd δ, Real.log_mul (hMpd t_star).det_pos.ne' hy.ne', hsum_upd δ]
    ring
  have hderiv : HasDerivAt (fun δ : ℝ => φ t_star + Real.log (1 + (Real.exp δ - 1) * q) - r * δ)
      (q - r) 0 := by
    have hexp : HasDerivAt (fun δ : ℝ => 1 + (Real.exp δ - 1) * q) q 0 :=
      ((((Real.hasDerivAt_exp 0).sub_const 1).mul_const q).const_add 1).congr_deriv (by simp)
    have hlog : HasDerivAt (fun δ : ℝ => Real.log (1 + (Real.exp δ - 1) * q)) q 0 := by
      have hne : 1 + (Real.exp 0 - 1) * q ≠ 0 := by simp
      simpa using hexp.log hne
    have hr : HasDerivAt (fun δ : ℝ => r * δ) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    exact (hlog.const_add (φ t_star)).sub hr
  have hg_deriv : HasDerivAt g (q - r) 0 :=
    hderiv.congr_of_eventuallyEq (Eventually.of_forall hg_eq)
  have hzero : q - r = 0 := hg_min.hasDerivAt_eq_zero hg_deriv
  exact sub_eq_zero.mp hzero

end IsotropicWeights

section RadialIsotropic

/-- Conjugation of a rank-one outer product `vecMulVec v v` by a matrix `A` is
`vecMulVec (A *ᵥ v) (A *ᵥ v)`. -/
private theorem mul_vecMulVec_mul_transpose {d : ℕ} (A : _root_.Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    A * _root_.Matrix.vecMulVec v v * Aᵀ = _root_.Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) := by
  ext i j
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.vecMulVec_apply, _root_.Matrix.transpose_apply,
    _root_.Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Forster's radial isotropic scaling theorem**: for any finite general-position family
`u : X → Fin d → ℝ` with `0 < d ≤ |X|`, there exists `A ∈ Matrix.GeneralLinearGroup (Fin d) ℝ`
such that `A *ᵥ u x ≠ 0` for all `x` and
`∑ x, (1 / ((A *ᵥ u x) ⬝ᵥ (A *ᵥ u x))) • vecMulVec (A *ᵥ u x) (A *ᵥ u x) = (|X| / d) • 1`. -/
theorem exists_gl_radialIsotropic {X : Type*} [Fintype X] {d : ℕ}
    (u : X → Fin d → ℝ) (hd0 : 0 < d) (hd : d ≤ Fintype.card X) (hu : IsGeneralPosition u) :
    ∃ A : _root_.Matrix.GeneralLinearGroup (Fin d) ℝ,
      (∀ x, A.val *ᵥ u x ≠ 0) ∧
      ∑ x : X, (1 / ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) •
        _root_.Matrix.vecMulVec (A.val *ᵥ u x) (A.val *ᵥ u x) =
        ((Fintype.card X : ℝ) / d) • (1 : _root_.Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨p, hp, hMpd, hlev⟩ := exists_exact_isotropic_weights u hd0 hd hu
  let M : _root_.Matrix (Fin d) (Fin d) ℝ :=
    ∑ x : X, p x • _root_.Matrix.vecMulVec (u x) (u x)
  have hM : M.IsHermitian := hMpd.isHermitian
  let μ : Fin d → ℝ := hM.eigenvalues
  let Q : _root_.Matrix (Fin d) (Fin d) ℝ := hM.eigenvectorUnitary
  have hQ_left : Qᵀ * Q = 1 := by
    have h := _root_.Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
    simpa [Q, _root_.Matrix.star_eq_conjTranspose,
      _root_.Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ_right : Q * Qᵀ = 1 := by
    have h := _root_.Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.property
    simpa [Q, _root_.Matrix.star_eq_conjTranspose,
      _root_.Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = Q * _root_.Matrix.diagonal μ * Qᵀ := by
    simpa [Q, μ, _root_.Matrix.star_eq_conjTranspose,
      _root_.Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_id] using hM.spectral_theorem
  have hμ_pos : ∀ i, 0 < μ i := by
    have hQunit : IsUnit Q := ⟨⟨Q, Qᵀ, hQ_right, hQ_left⟩, rfl⟩
    have hMpd' : (Q * _root_.Matrix.diagonal μ * star Q).PosDef := by
      simpa [Q, _root_.Matrix.star_eq_conjTranspose,
        _root_.Matrix.conjTranspose_eq_transpose_of_trivial, ← hspec] using hMpd
    exact _root_.Matrix.posDef_diagonal_iff.mp
      ((_root_.Matrix.IsUnit.posDef_star_right_conjugate_iff hQunit).mp hMpd')
  let Dinv : _root_.Matrix (Fin d) (Fin d) ℝ :=
    _root_.Matrix.diagonal (fun i => (Real.sqrt (μ i))⁻¹)
  let D : _root_.Matrix (Fin d) (Fin d) ℝ :=
    _root_.Matrix.diagonal (fun i => Real.sqrt (μ i))
  have hD_mul : Dinv * D = 1 := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [_root_.Matrix.diagonal_apply, _root_.Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne'
    · rfl
  have hD_mul' : D * Dinv = 1 := by
    rw [_root_.Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [_root_.Matrix.diagonal_apply, _root_.Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ_pos i)).ne'
    · rfl
  let A_mat : _root_.Matrix (Fin d) (Fin d) ℝ := Dinv * Qᵀ
  let B_mat : _root_.Matrix (Fin d) (Fin d) ℝ := Q * D
  have hAB : A_mat * B_mat = 1 := by
    calc (Dinv * Qᵀ) * (Q * D)
        = Dinv * (Qᵀ * Q) * D := by simp only [_root_.Matrix.mul_assoc]
      _ = Dinv * 1 * D := by rw [hQ_left]
      _ = Dinv * D := by rw [_root_.Matrix.mul_one]
      _ = 1 := hD_mul
  have hBA : B_mat * A_mat = 1 := by
    calc (Q * D) * (Dinv * Qᵀ)
        = Q * (D * Dinv) * Qᵀ := by simp only [_root_.Matrix.mul_assoc]
      _ = Q * 1 * Qᵀ := by rw [hD_mul']
      _ = Q * Qᵀ := by rw [_root_.Matrix.mul_one]
      _ = 1 := hQ_right
  let A : _root_.Matrix.GeneralLinearGroup (Fin d) ℝ := ⟨A_mat, B_mat, hAB, hBA⟩
  have hAT : A_matᵀ = Q * Dinv := by
    simp [A_mat, _root_.Matrix.transpose_mul, _root_.Matrix.transpose_transpose, Dinv,
      _root_.Matrix.diagonal_transpose]
  have hDinv_sq : Dinv * _root_.Matrix.diagonal μ * Dinv = 1 := by
    rw [_root_.Matrix.diagonal_mul_diagonal, _root_.Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [_root_.Matrix.diagonal_apply, _root_.Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hsq : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ_pos i).le
      have hne : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
      field_simp [hne]
      linarith
    · rfl
  have hAMA : A_mat * M * A_matᵀ = 1 := by
    calc A_mat * M * A_matᵀ
        = (Dinv * Qᵀ) * (Q * _root_.Matrix.diagonal μ * Qᵀ) * (Q * Dinv) := by
          rw [hspec, hAT]
      _ = Dinv * (Qᵀ * Q) * _root_.Matrix.diagonal μ * (Qᵀ * Q) * Dinv := by
          simp only [_root_.Matrix.mul_assoc]
      _ = Dinv * _root_.Matrix.diagonal μ * Dinv := by
          rw [hQ_left, _root_.Matrix.mul_one, _root_.Matrix.mul_one]
      _ = 1 := hDinv_sq
  have hMinv : M⁻¹ = A_matᵀ * A_mat := by
    refine _root_.Matrix.inv_eq_right_inv ?_
    have hdiag_inv : _root_.Matrix.diagonal μ * (Dinv * Dinv) = 1 := by
      rw [_root_.Matrix.diagonal_mul_diagonal, _root_.Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [_root_.Matrix.diagonal_apply, _root_.Matrix.one_apply]
      split_ifs with hij
      · subst hij
        have hsq : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ_pos i).le
        have hne : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos i)).ne'
        field_simp [hne]
        linarith
      · rfl
    calc M * (A_matᵀ * A_mat)
        = (Q * _root_.Matrix.diagonal μ * Qᵀ) * ((Q * Dinv) * (Dinv * Qᵀ)) := by
          rw [hspec, hAT]
      _ = Q * _root_.Matrix.diagonal μ * (Qᵀ * Q) * (Dinv * Dinv) * Qᵀ := by
          simp only [_root_.Matrix.mul_assoc]
      _ = Q * (_root_.Matrix.diagonal μ * (Dinv * Dinv)) * Qᵀ := by
          rw [hQ_left, _root_.Matrix.mul_one]
          simp only [_root_.Matrix.mul_assoc]
      _ = Q * 1 * Qᵀ := by rw [hdiag_inv]
      _ = 1 := by rw [_root_.Matrix.mul_one, hQ_right]
  have hnorm : ∀ x : X,
      (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) = ((d : ℝ) / Fintype.card X) / p x := by
    intro x
    have h1 : (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) = u x ⬝ᵥ ((A_matᵀ * A_mat) *ᵥ u x) := by
      calc (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)
          = (A_mat *ᵥ u x) ⬝ᵥ (A_mat *ᵥ u x) := rfl
        _ = (A_mat *ᵥ u x) ᵥ* A_mat ⬝ᵥ u x := _root_.Matrix.dotProduct_mulVec _ _ _
        _ = (A_matᵀ *ᵥ (A_mat *ᵥ u x)) ⬝ᵥ u x := by rw [← _root_.Matrix.mulVec_transpose]
        _ = u x ⬝ᵥ (A_matᵀ *ᵥ (A_mat *ᵥ u x)) := dotProduct_comm _ _
        _ = u x ⬝ᵥ ((A_matᵀ * A_mat) *ᵥ u x) := by rw [_root_.Matrix.mulVec_mulVec]
    rw [h1, ← hMinv]
    have hpx := hlev x
    have hp_ne : p x ≠ 0 := (hp x).ne'
    change p x * (u x ⬝ᵥ (M⁻¹ *ᵥ u x)) = (d : ℝ) / Fintype.card X at hpx
    field_simp [hp_ne]
    linarith
  have hm_pos : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (hd0.trans_le hd)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd0
  refine ⟨A, ?_, ?_⟩
  · intro x hzero
    have hpos : 0 < (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) := by
      rw [hnorm x]
      exact div_pos (div_pos hd_pos hm_pos) (hp x)
    simp [hzero] at hpos
  · have hcoef : ∀ x : X,
        1 / ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) = ((Fintype.card X : ℝ) / d) * p x := by
      intro x
      rw [hnorm x]
      have hp_ne : p x ≠ 0 := (hp x).ne'
      have hm_ne : (Fintype.card X : ℝ) ≠ 0 := hm_pos.ne'
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp [hp_ne, hm_ne, hd_ne]
    calc ∑ x : X, (1 / ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) •
            _root_.Matrix.vecMulVec (A.val *ᵥ u x) (A.val *ᵥ u x)
        = ∑ x : X, (((Fintype.card X : ℝ) / d) * p x) •
            (A_mat * _root_.Matrix.vecMulVec (u x) (u x) * A_matᵀ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hcoef x, ← mul_vecMulVec_mul_transpose A_mat (u x)]
      _ = ((Fintype.card X : ℝ) / d) •
            (A_mat * (∑ x : X, p x • _root_.Matrix.vecMulVec (u x) (u x)) * A_matᵀ) := by
          simp only [_root_.Matrix.sum_mul, _root_.Matrix.mul_sum, _root_.Matrix.smul_mul,
            _root_.Matrix.mul_smul, Finset.smul_sum, smul_smul]
      _ = ((Fintype.card X : ℝ) / d) • (A_mat * M * A_matᵀ) := rfl
      _ = ((Fintype.card X : ℝ) / d) • (1 : _root_.Matrix (Fin d) (Fin d) ℝ) := by rw [hAMA]

/-- **Forster's radial isotropic scaling theorem** stated with the squared Euclidean `L²` norm
`‖WithLp.toLp 2 (A.val *ᵥ u x)‖ ^ 2`. -/
theorem exists_gl_radialIsotropic_euclidean {X : Type*} [Fintype X] {d : ℕ}
    (u : X → Fin d → ℝ) (hd0 : 0 < d) (hd : d ≤ Fintype.card X) (hu : IsGeneralPosition u) :
    ∃ A : _root_.Matrix.GeneralLinearGroup (Fin d) ℝ,
      (∀ x, A.val *ᵥ u x ≠ 0) ∧
      ∑ x : X, (1 / ‖WithLp.toLp 2 (A.val *ᵥ u x)‖ ^ 2) •
        _root_.Matrix.vecMulVec (A.val *ᵥ u x) (A.val *ᵥ u x) =
        ((Fintype.card X : ℝ) / d) • (1 : _root_.Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨A, hne, hsum⟩ := exists_gl_radialIsotropic u hd0 hd hu
  refine ⟨A, hne, ?_⟩
  have hnorm_sq : ∀ v : Fin d → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  simpa only [hnorm_sq] using hsum

/-- **Forster's radial isotropic scaling theorem** in unit-vector and quadratic-form
presentation: normalizing `w x = (A.val *ᵥ u x) / ‖A.val *ᵥ u x‖₂` yields unit vectors satisfying
`∑ x, vecMulVec (w x) (w x) = (|X| / d) • 1` and `∑ x, (w x ⬝ᵥ z) ^ 2 = (|X| / d) * (z ⬝ᵥ z)`. -/
theorem exists_unit_radialIsotropic {X : Type*} [Fintype X] {d : ℕ}
    (u : X → Fin d → ℝ) (hd0 : 0 < d) (hd : d ≤ Fintype.card X) (hu : IsGeneralPosition u) :
    ∃ (A : _root_.Matrix.GeneralLinearGroup (Fin d) ℝ) (w : X → Fin d → ℝ),
      (∀ x, A.val *ᵥ u x ≠ 0) ∧
      (∀ x, w x = (1 / Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) • (A.val *ᵥ u x)) ∧
      (∀ x, w x ⬝ᵥ w x = 1) ∧
      (∑ x : X, _root_.Matrix.vecMulVec (w x) (w x) =
        ((Fintype.card X : ℝ) / d) • (1 : _root_.Matrix (Fin d) (Fin d) ℝ)) ∧
      (∀ z : Fin d → ℝ, ∑ x : X, (w x ⬝ᵥ z) ^ 2 = ((Fintype.card X : ℝ) / d) * (z ⬝ᵥ z)) := by
  obtain ⟨A, hne, hsum⟩ := exists_gl_radialIsotropic u hd0 hd hu
  let w : X → Fin d → ℝ :=
    fun x => (1 / Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) • (A.val *ᵥ u x)
  have hdot_pos : ∀ x, 0 < (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) := by
    intro x
    have hnn : 0 ≤ (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg ((A.val *ᵥ u x) i)
    exact lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp (hne x)))
  have hw_unit : ∀ x, w x ⬝ᵥ w x = 1 := by
    intro x
    have hp := hdot_pos x
    have hsq : Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) *
        Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) = (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) :=
      Real.mul_self_sqrt hp.le
    simp only [w, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hne_d : (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) ≠ 0 := hp.ne'
    calc (1 / Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) *
          ((1 / Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) *
            ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)))
        = ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) /
            (Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) *
              Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) := by ring
      _ = 1 := by rw [hsq, div_self hne_d]
  have hw_outer : ∀ x, _root_.Matrix.vecMulVec (w x) (w x) =
      (1 / ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x))) •
        _root_.Matrix.vecMulVec (A.val *ᵥ u x) (A.val *ᵥ u x) := by
    intro x
    have hp := hdot_pos x
    ext i j
    simp only [w, _root_.Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      _root_.Matrix.smul_apply]
    have hsq : Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) *
        Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) = (A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x) :=
      Real.mul_self_sqrt hp.le
    calc (1 / Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) * (A.val *ᵥ u x) i) *
          (1 / Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) * (A.val *ᵥ u x) j)
        = (1 / (Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)) *
            Real.sqrt ((A.val *ᵥ u x) ⬝ᵥ (A.val *ᵥ u x)))) *
            ((A.val *ᵥ u x) i * (A.val *ᵥ u x) j) := by ring
      _ = _ := by rw [hsq]
  have hw_sum : ∑ x : X, _root_.Matrix.vecMulVec (w x) (w x) =
      ((Fintype.card X : ℝ) / d) • (1 : _root_.Matrix (Fin d) (Fin d) ℝ) := by
    simpa only [hw_outer] using hsum
  refine ⟨A, w, hne, fun _ => rfl, hw_unit, hw_sum, fun z => ?_⟩
  calc ∑ x : X, (w x ⬝ᵥ z) ^ 2
      = ∑ x : X, (1 : ℝ) * (w x ⬝ᵥ z) * (w x ⬝ᵥ z) := by
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = z ⬝ᵥ ((∑ x : X, (1 : ℝ) • _root_.Matrix.vecMulVec (w x) (w x)) *ᵥ z) :=
        (_root_.Matrix.dotProduct_sum_smul_vecMulVec_mulVec Finset.univ 1 w z z).symm
    _ = z ⬝ᵥ ((((Fintype.card X : ℝ) / d) • (1 : _root_.Matrix (Fin d) (Fin d) ℝ)) *ᵥ z) := by
        simp only [one_smul, hw_sum]
    _ = ((Fintype.card X : ℝ) / d) * (z ⬝ᵥ z) := by
        simp [_root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

end RadialIsotropic

section Witnesses

private def generalPositionTriangle : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]

private theorem isGeneralPosition_triangle : IsGeneralPosition generalPositionTriangle := by
  rw [isGeneralPosition_iff_det_ne_zero]
  intro e
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  obtain ⟨a, ha⟩ : ∃ a, e 0 = a := ⟨e 0, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, e 1 = b := ⟨e 1, rfl⟩
  rw [ha, hb] at h01
  rw [_root_.Matrix.det_fin_two]
  simp only [_root_.Matrix.submatrix_apply, _root_.Matrix.of_apply, id_eq]
  rw [ha, hb]
  fin_cases a <;> fin_cases b <;> simp_all [generalPositionTriangle]

example : ∃ A : _root_.Matrix.GeneralLinearGroup (Fin 2) ℝ,
    (∀ x, A.val *ᵥ generalPositionTriangle x ≠ 0) ∧
    ∑ x : Fin 3, (1 / ((A.val *ᵥ generalPositionTriangle x) ⬝ᵥ
      (A.val *ᵥ generalPositionTriangle x))) •
      _root_.Matrix.vecMulVec (A.val *ᵥ generalPositionTriangle x)
        (A.val *ᵥ generalPositionTriangle x) =
      ((3 : ℝ) / 2) • (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa using exists_gl_radialIsotropic generalPositionTriangle (by decide) (by decide)
    isGeneralPosition_triangle

private def collinearTriangle : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![2, 0]
  | 2 => ![0, 1]

example : ¬ IsGeneralPosition collinearTriangle := by
  rw [isGeneralPosition_iff_det_ne_zero]
  push Not
  refine ⟨⟨Fin.castLE (by decide), Fin.castLE_injective (by decide)⟩, ?_⟩
  simp [collinearTriangle, _root_.Matrix.det_fin_two]

end Witnesses

end Matrix

end PaperLib
