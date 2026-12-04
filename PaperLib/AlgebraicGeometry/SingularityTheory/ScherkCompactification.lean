/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.GrothendieckResidue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Scherk Compactification Prolongation and Jacobian Stabilization

Given an isolated complex hypersurface singularity germ `f` at `0 ∈ ℂ^{n + 1}`, Scherk's high-degree
diagonal prolongation adds `∑_{i=0}^n z_i^d` to `f`. For sufficiently large `d ≥ d₀`, the Jacobian
ideal stabilizes (`J(f + ∑_{i=0}^n z_i^d) = J(f)`), the prolonged germ remains an isolated
hypersurface singularity germ, and the module of top relative differentials `Ω_f` is canonically
`ℂ`-linearly isomorphic to `Ω_{f + ∑_{i=0}^n z_i^d}`.

## Main declarations

- `SingularityTheory.scherkProlongationGerm`,
  `SingularityTheory.scherkProlongationGerm_def`,
  `SingularityTheory.partialDeriv_scherkProlongationGerm`.
- `SingularityTheory.exists_jacobianIdeal_scherkProlongationGerm_eq`,
  `SingularityTheory.scherkProlongationRelDiffEquiv`,
  `SingularityTheory.scherkProlongationRelDiffEquiv_mk`,
  `SingularityTheory.scherkProlongationRelDiffEquiv_mk_volForm`.
- `SingularityTheory.exists_scherkProlongation_trace_eq`.
- `SingularityTheory.scherkProlongationGerm_quadric_sharpness`.
-/

public section

open Function Set
open scoped BigOperators Brieskorn

namespace SingularityTheory

open TauCeti TauCeti.analyticGerms

/-- The Scherk diagonal prolongation `f + ∑_{i=0}^n z_i^d` of an analytic germ `f` at
`0 ∈ ℂ^{n + 1}` of degree `d : ℕ`. -/
noncomputable def scherkProlongationGerm {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) (d : ℕ) :
    analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) :=
  f + brieskornPhamGerm (fun _ : Fin (n + 1) ↦ d)

/-- Definitional unfolding of `scherkProlongationGerm`. -/
theorem scherkProlongationGerm_def {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) (d : ℕ) :
    scherkProlongationGerm f d = f + brieskornPhamGerm (fun _ : Fin (n + 1) ↦ d) := by
  rfl

/-- Coordinate partial derivatives of `scherkProlongationGerm f d`. -/
@[simp, grind =] theorem partialDeriv_scherkProlongationGerm {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) (d : ℕ) (i : Fin (n + 1)) :
    partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) i (scherkProlongationGerm f d) =
      partialDeriv 0 i f +
        algebraMap ℂ _ (d : ℂ) *
          euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ (d - 1) := by
  rw [scherkProlongationGerm_def, map_add, partialDeriv_brieskornPhamGerm]

private lemma eval_brieskornPhamGerm_of_pos {n : ℕ} {a : Fin (n + 1) → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (brieskornPhamGerm a) = 0 := by
  rw [brieskornPhamGerm_def, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_pow, eval_euclideanCoord, zero_pow (by have := ha i; omega)]

private lemma isIsolatedHypersurfaceGerm_of_jacobianIdeal_eq {n : ℕ}
    {f g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : IsIsolatedHypersurfaceGerm f)
    (hg0 : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) g = 0)
    (hJ : RingTheory.jacobianIdeal (partialDeriv 0) g =
      RingTheory.jacobianIdeal (partialDeriv 0) f) :
    IsIsolatedHypersurfaceGerm g := by
  rw [isIsolatedHypersurfaceGerm_def]
  refine ⟨hg0, fun i ↦ ?_, ?_⟩
  · have hmem : partialDeriv 0 i g ∈ RingTheory.jacobianIdeal (partialDeriv 0) f :=
      hJ ▸ RingTheory.derivation_mem_jacobianIdeal (partialDeriv 0) g i
    exact mem_maximalIdeal_iff.mp (hf.jacobianIdeal_le_maximalIdeal hmem)
  · have hlen : RingTheory.milnorNumber (partialDeriv 0) g =
        RingTheory.milnorNumber (partialDeriv 0) f := by
      rw [RingTheory.milnorNumber_def, RingTheory.milnorNumber_def,
        (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) g).toLinearEquiv.length_eq,
        (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toLinearEquiv.length_eq]
      exact ((Submodule.quotEquivOfEq _ _ hJ).restrictScalars ℂ).length_eq
    rw [hlen]
    exact hf.milnorNumber_lt_top

private lemma mapMatrix_one_add_eq_one {O R : Type*} [CommRing O] [CommRing R] {n : ℕ}
    (φ : O →+* R) (B : Matrix (Fin n) (Fin n) O) (hB : ∀ i j, φ (B i j) = 0) :
    φ.mapMatrix (1 + B) = 1 := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.one_apply, map_add, hB i j, add_zero]
  split_ifs <;> simp

private lemma jacobianIdeal_eq_of_matrix_mul {k O : Type*} [CommRing k] [CommRing O] [Algebra k O]
    {n : ℕ} (δ : Fin (n + 1) → Derivation k O O) {f g : O}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) O) (hunit : IsUnit M.det)
    (hderiv : ∀ i : Fin (n + 1), δ i g = ∑ j : Fin (n + 1), M i j * δ j f) :
    RingTheory.jacobianIdeal δ g = RingTheory.jacobianIdeal δ f := by
  rw [RingTheory.jacobianIdeal_def, RingTheory.jacobianIdeal_def]
  refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ ?_))
  · rw [hderiv i]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
    have hfk : δ k f = ∑ i : Fin (n + 1), M⁻¹ k i * δ i g := by
      calc δ k f
          = ∑ j : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) O) k j * δ j f := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [Ne.symm hjk]
            · intro hk; exact absurd (Finset.mem_univ k) hk
        _ = ∑ j : Fin (n + 1), (M⁻¹ * M) k j * δ j f := by rw [hinv]
        _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), (M⁻¹ k i * M i j) * δ j f := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
        _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), M⁻¹ k i * (M i j * δ j f) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
        _ = ∑ i : Fin (n + 1), M⁻¹ k i * δ i g := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum, ← hderiv i]
    rw [hfk]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma one_add_matrix_det_sub_one_mem {O : Type*} [CommRing O] {n : ℕ}
    (I : Ideal O) (B : Matrix (Fin n) (Fin n) O) (hB : ∀ i j, B i j ∈ I) :
    (1 + B).det - 1 ∈ I := by
  let π := Ideal.Quotient.mk I
  have hπM : π.mapMatrix (1 + B) = 1 :=
    mapMatrix_one_add_eq_one π B fun i j ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hB i j)
  have hπdet : π (1 + B).det = 1 := by
    rw [RingHom.map_det, hπM, Matrix.det_one]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hπdet, map_one, sub_self]

private lemma one_add_matrix_isUnit_det_of_eval_zero {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1))
      (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))))
    (hB : ∀ i j, analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (B i j) = 0) :
    IsUnit (1 + B).det := by
  let ev0 : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) →+* ℂ :=
    (analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1)))).toRingHom
  have hmap : ev0.mapMatrix (1 + B) = 1 := mapMatrix_one_add_eq_one ev0 B hB
  have hdet : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (1 + B).det = 1 := by
    change ev0 (1 + B).det = 1
    rw [RingHom.map_det, hmap, Matrix.det_one]
  exact isUnit_iff.mpr (by rw [hdet]; exact one_ne_zero)

private lemma exists_scherkProlongation_matrix {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : IsIsolatedHypersurfaceGerm f) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1))
          (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))),
        (∀ i : Fin (n + 1),
          partialDeriv 0 i (scherkProlongationGerm f d) = ∑ j, M i j * partialDeriv 0 j f) ∧
        IsUnit M.det ∧
        M.det - 1 ∈ RingTheory.jacobianIdeal (partialDeriv 0) f := by
  let O := analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let z : Fin (n + 1) → O := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  have hlen : Module.length ℂ (O ⧸ RingTheory.jacobianIdeal (partialDeriv 0) f) < ⊤ := by
    rw [← (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toLinearEquiv.length_eq,
      ← RingTheory.milnorNumber_def]
    exact hf.milnorNumber_lt_top
  obtain ⟨N, -, hN⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top hlen
  refine ⟨2 * N + 2, by omega, fun d hd ↦ ?_⟩
  have hzN_mem : ∀ i : Fin (n + 1),
      z i ^ N ∈ RingTheory.jacobianIdeal (partialDeriv 0) f := fun i ↦
    hN (Ideal.pow_mem_pow (euclideanCoord_mem_maximalIdeal 0 i) N)
  have hzrem_mem : ∀ i : Fin (n + 1),
      z i ^ (d - 1 - N) ∈ RingTheory.jacobianIdeal (partialDeriv 0) f := fun i ↦
    hN (Ideal.pow_le_pow_right (by omega)
      (Ideal.pow_mem_pow (euclideanCoord_mem_maximalIdeal 0 i) (d - 1 - N)))
  have hzN_span : ∀ i : Fin (n + 1),
      z i ^ N ∈ Ideal.span (Set.range fun j : Fin (n + 1) ↦ partialDeriv 0 j f) := by
    intro i
    rw [← RingTheory.jacobianIdeal_def]
    exact hzN_mem i
  choose c hc using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hzN_span i)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) O :=
    Matrix.of fun i j ↦ (algebraMap ℂ O (d : ℂ) * z i ^ (d - 1 - N)) * c i j
  have hB_mem : ∀ i j : Fin (n + 1), B i j ∈ RingTheory.jacobianIdeal (partialDeriv 0) f :=
    fun i j ↦ Ideal.mul_mem_right (c i j) _ (Ideal.mul_mem_left _ _ (hzrem_mem i))
  have hderiv : ∀ i : Fin (n + 1),
      partialDeriv 0 i (scherkProlongationGerm f d) = ∑ j, (1 + B) i j * partialDeriv 0 j f := by
    intro i
    rw [partialDeriv_scherkProlongationGerm]
    have hexp : d - 1 = (d - 1 - N) + N := by omega
    have hzd : z i ^ (d - 1) = z i ^ (d - 1 - N) * z i ^ N := by rw [← pow_add, ← hexp]
    change partialDeriv 0 i f + algebraMap ℂ O (d : ℂ) * z i ^ (d - 1) = _
    rw [hzd, ← hc i, Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ j : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) O) i j *
        partialDeriv 0 j f = partialDeriv 0 i f := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, hsum1, B, Matrix.of_apply,
      mul_assoc]
  have hev_B : ∀ i j : Fin (n + 1),
      analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (B i j) = 0 := fun i j ↦
    mem_maximalIdeal_iff.mp (hf.jacobianIdeal_le_maximalIdeal (hB_mem i j))
  exact ⟨1 + B, hderiv, one_add_matrix_isUnit_det_of_eval_zero B hev_B,
    one_add_matrix_det_sub_one_mem (RingTheory.jacobianIdeal (partialDeriv 0) f) B hB_mem⟩

/-- **Scherk prolongation Jacobian stabilization**: for every isolated hypersurface singularity
germ `f` at `0 ∈ ℂ^{n + 1}`, there exists `d₀ ≥ 2` such that for all `d ≥ d₀`,
`J(f + ∑_{i=0}^n z_i^d) = J(f)` and `f + ∑_{i=0}^n z_i^d` is an isolated hypersurface germ. -/
theorem exists_jacobianIdeal_scherkProlongationGerm_eq {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : IsIsolatedHypersurfaceGerm f) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
        RingTheory.jacobianIdeal (partialDeriv 0) f ∧
      IsIsolatedHypersurfaceGerm (scherkProlongationGerm f d) := by
  let O := analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let z : Fin (n + 1) → O := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  have hlen : Module.length ℂ (O ⧸ RingTheory.jacobianIdeal (partialDeriv 0) f) < ⊤ := by
    rw [← (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toLinearEquiv.length_eq,
      ← RingTheory.milnorNumber_def]
    exact hf.milnorNumber_lt_top
  obtain ⟨N, -, hN⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top hlen
  refine ⟨N + 2, Nat.le_add_left 2 N, fun d hd ↦ ?_⟩
  have hpow_mem : ∀ i : Fin (n + 1),
      z i ^ (d - 2) ∈ RingTheory.jacobianIdeal (partialDeriv 0) f := by
    intro i
    have hm : z i ^ (d - 2) ∈ IsLocalRing.maximalIdeal O ^ (d - 2) :=
      Ideal.pow_mem_pow (euclideanCoord_mem_maximalIdeal 0 i) (d - 2)
    exact hN (Ideal.pow_le_pow_right (by omega) hm)
  have hpow_span : ∀ i : Fin (n + 1),
      z i ^ (d - 2) ∈ Ideal.span (Set.range fun j : Fin (n + 1) ↦ partialDeriv 0 j f) := by
    intro i
    rw [← RingTheory.jacobianIdeal_def]
    exact hpow_mem i
  choose c hc using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hpow_span i)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) O :=
    Matrix.of fun i j ↦ (algebraMap ℂ O (d : ℂ) * z i) * c i j
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) O := 1 + B
  have hderiv : ∀ i : Fin (n + 1),
      partialDeriv 0 i (scherkProlongationGerm f d) = ∑ j, M i j * partialDeriv 0 j f := by
    intro i
    rw [partialDeriv_scherkProlongationGerm]
    have hexp : d - 1 = 1 + (d - 2) := by omega
    have hzd : z i ^ (d - 1) = z i * z i ^ (d - 2) := by rw [hexp, pow_add, pow_one]
    change partialDeriv 0 i f + algebraMap ℂ O (d : ℂ) * z i ^ (d - 1) = _
    rw [hzd, ← hc i, Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ j : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) O) i j *
        partialDeriv 0 j f = partialDeriv 0 i f := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [M, Matrix.add_apply, add_mul, Finset.sum_add_distrib, hsum1, B, Matrix.of_apply,
      mul_assoc]
  let ev0 : O →+* ℂ := (analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1)))).toRingHom
  have hmap : ev0.mapMatrix M = 1 := by
    ext i j
    dsimp only [M, B]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.one_apply, Matrix.of_apply]
    have hev_z : ev0 (z i) = 0 := eval_euclideanCoord 0 i
    rw [map_add, map_mul, map_mul, hev_z, mul_zero, zero_mul, add_zero]
    split_ifs <;> simp
  have hdet : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) M.det = 1 := by
    change ev0 M.det = 1
    rw [RingHom.map_det, hmap, Matrix.det_one]
  have hunit : IsUnit M.det := isUnit_iff.mpr (by rw [hdet]; exact one_ne_zero)
  have hJ : RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
      RingTheory.jacobianIdeal (partialDeriv 0) f := by
    rw [RingTheory.jacobianIdeal_def, RingTheory.jacobianIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ ?_))
    · rw [hderiv i]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
      have hfk : partialDeriv 0 k f =
          ∑ i : Fin (n + 1), M⁻¹ k i * partialDeriv 0 i (scherkProlongationGerm f d) := by
        calc partialDeriv 0 k f
            = ∑ j : Fin (n + 1), (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) O) k j *
                partialDeriv 0 j f := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk]
              · intro hk; exact absurd (Finset.mem_univ k) hk
          _ = ∑ j : Fin (n + 1), (M⁻¹ * M) k j * partialDeriv 0 j f := by rw [hinv]
          _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
                (M⁻¹ k i * M i j) * partialDeriv 0 j f := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
          _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                M⁻¹ k i * (M i j * partialDeriv 0 j f) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
          _ = ∑ i : Fin (n + 1), M⁻¹ k i * partialDeriv 0 i (scherkProlongationGerm f d) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.mul_sum, ← hderiv i]
      rw [hfk]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨hJ, isIsolatedHypersurfaceGerm_of_jacobianIdeal_eq hf ?_ hJ⟩
  have hf0 : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) f = 0 :=
    ((isIsolatedHypersurfaceGerm_def f).mp hf).1
  rw [scherkProlongationGerm_def, map_add, hf0,
    eval_brieskornPhamGerm_of_pos (fun _ ↦ by omega), add_zero]

private lemma mem_range_dfWedge_of_jacobianIdeal_eq {k O : Type*} [CommRing k] [CommRing O]
    [Algebra k O] {n : ℕ} (δ : Fin (n + 1) → Derivation k O O) {f g : O}
    (hJ : RingTheory.jacobianIdeal δ g = RingTheory.jacobianIdeal δ f)
    {ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)}
    (hω : ω ∈ LinearMap.range (Brieskorn.dfWedge (k := k) δ f n)) :
    ω ∈ LinearMap.range (Brieskorn.dfWedge (k := k) δ g n) := by
  rw [← Brieskorn.map_topFormEquiv_jacobian (k := k) δ f,
    ← RingTheory.jacobianIdeal_def δ f, ← hJ, RingTheory.jacobianIdeal_def δ g,
    Brieskorn.map_topFormEquiv_jacobian (k := k) δ g] at hω
  exact hω

private noncomputable def relDiffEquivOfJacobianEq {k O : Type*} [CommRing k] [CommRing O]
    [Algebra k O] {n : ℕ} (δ : Fin (n + 1) → Derivation k O O) {f g : O}
    (hJ : RingTheory.jacobianIdeal δ g = RingTheory.jacobianIdeal δ f) :
    Brieskorn.RelativeDifferentials (k := k) δ f ≃ₗ[k]
      Brieskorn.RelativeDifferentials (k := k) δ g where
  toFun q := Quotient.liftOn' q (Brieskorn.mkRelativeDifferentials (k := k) δ g) fun a b hab ↦
    sub_eq_zero.mp <| by
      rw [← map_sub, Brieskorn.mkRelativeDifferentials_eq_zero_iff (k := k) δ g]
      exact mem_range_dfWedge_of_jacobianIdeal_eq δ hJ
        ((Submodule.quotientRel_def _).mp hab)
  invFun q := Quotient.liftOn' q (Brieskorn.mkRelativeDifferentials (k := k) δ f) fun a b hab ↦
    sub_eq_zero.mp <| by
      rw [← map_sub, Brieskorn.mkRelativeDifferentials_eq_zero_iff (k := k) δ f]
      exact mem_range_dfWedge_of_jacobianIdeal_eq δ hJ.symm
        ((Submodule.quotientRel_def _).mp hab)
  left_inv q := by
    obtain ⟨ω, rfl⟩ := Brieskorn.mkRelativeDifferentials_surjective (k := k) δ f q; rfl
  right_inv q := by
    obtain ⟨ω, rfl⟩ := Brieskorn.mkRelativeDifferentials_surjective (k := k) δ g q; rfl
  map_add' q₁ q₂ := by
    obtain ⟨ω₁, rfl⟩ := Brieskorn.mkRelativeDifferentials_surjective (k := k) δ f q₁
    obtain ⟨ω₂, rfl⟩ := Brieskorn.mkRelativeDifferentials_surjective (k := k) δ f q₂
    exact map_add (Brieskorn.mkRelativeDifferentials (k := k) δ g) ω₁ ω₂
  map_smul' c q := by
    obtain ⟨ω, rfl⟩ := Brieskorn.mkRelativeDifferentials_surjective (k := k) δ f q
    exact ((Brieskorn.mkRelativeDifferentials (k := k) δ g).restrictScalars k).map_smul c ω

private lemma relDiffEquivOfJacobianEq_mk {k O : Type*} [CommRing k] [CommRing O]
    [Algebra k O] {n : ℕ} (δ : Fin (n + 1) → Derivation k O O) {f g : O}
    (hJ : RingTheory.jacobianIdeal δ g = RingTheory.jacobianIdeal δ f)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    relDiffEquivOfJacobianEq δ hJ (Brieskorn.mkRelativeDifferentials (k := k) δ f ω) =
      Brieskorn.mkRelativeDifferentials (k := k) δ g ω := rfl

/-- Canonical `ℂ`-linear isomorphism between the top relative differentials of `f` and
`scherkProlongationGerm f d` whenever their Jacobian ideals coincide. -/
noncomputable def scherkProlongationRelDiffEquiv {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))} {d : ℕ}
    (hJ : RingTheory.jacobianIdeal
        (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) (scherkProlongationGerm f d) =
      RingTheory.jacobianIdeal (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f) :
    Brieskorn.RelativeDifferentials (k := ℂ)
        (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f ≃ₗ[ℂ]
      Brieskorn.RelativeDifferentials (k := ℂ)
        (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) (scherkProlongationGerm f d) :=
  relDiffEquivOfJacobianEq (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) hJ

/-- Action of `scherkProlongationRelDiffEquiv hJ` on relative differential classes. -/
@[simp] theorem scherkProlongationRelDiffEquiv_mk {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))} {d : ℕ}
    (hJ : RingTheory.jacobianIdeal
        (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) (scherkProlongationGerm f d) =
      RingTheory.jacobianIdeal (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f)
    (ω : ⋀[analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))]^(n + 1)
      (Fin (n + 1) → analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))) :
    scherkProlongationRelDiffEquiv hJ
        (Brieskorn.mkRelativeDifferentials
          (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f ω) =
      Brieskorn.mkRelativeDifferentials
        (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) (scherkProlongationGerm f d) ω :=
  relDiffEquivOfJacobianEq_mk (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) hJ ω

/-- Compatibility of `scherkProlongationRelDiffEquiv hJ` with volume trivialization on
Milnor algebra elements. -/
theorem scherkProlongationRelDiffEquiv_mk_volForm {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))} {d : ℕ}
    (hJ : RingTheory.jacobianIdeal
        (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) (scherkProlongationGerm f d) =
      RingTheory.jacobianIdeal (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f)
    (g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    scherkProlongationRelDiffEquiv hJ
        ((Brieskorn.relativeDifferentialsEquivMilnor (k := ℂ) (partialDeriv 0) f).symm
          (RingTheory.mkMilnor (partialDeriv 0) f g)) =
      (Brieskorn.relativeDifferentialsEquivMilnor (k := ℂ) (partialDeriv 0)
        (scherkProlongationGerm f d)).symm
        (RingTheory.mkMilnor (partialDeriv 0) (scherkProlongationGerm f d) g) := by
  have h1 := Brieskorn.relativeDifferentialsEquivMilnor_symm_mkMilnor
    (k := ℂ) (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f g
  have h2 := Brieskorn.relativeDifferentialsEquivMilnor_symm_mkMilnor
    (k := ℂ) (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) (scherkProlongationGerm f d) g
  exact (congrArg (scherkProlongationRelDiffEquiv hJ) h1).trans
    ((scherkProlongationRelDiffEquiv_mk hJ _).trans h2.symm)

/-- **Trace invariance under high-degree Scherk prolongation**: for every isolated
hypersurface singularity germ `f`, there exists `d₀ ≥ 2` such that for all `d ≥ d₀`, the
prolonged germ `scherkProlongationGerm f d` has `J(f_d) = J(f)` and is isolated, and every
trace family `τ` satisfying the Jacobian transformation law gives identical values on
`M(f_d)` and `M(f)`. -/
theorem exists_scherkProlongation_trace_eq {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : IsIsolatedHypersurfaceGerm f) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (_hJ : RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
          RingTheory.jacobianIdeal (partialDeriv 0) f)
        (hf_d : IsIsolatedHypersurfaceGerm (scherkProlongationGerm f d)),
        ∀ (τ : ∀ {g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
          IsIsolatedHypersurfaceGerm g →
          (RingTheory.MilnorAlgebra (partialDeriv 0) g →ₗ[ℂ] ℂ)),
          (∀ {f' g} (hf' : IsIsolatedHypersurfaceGerm f') (hg : IsIsolatedHypersurfaceGerm g)
            (A : Matrix (Fin (n + 1)) (Fin (n + 1))
              (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))),
            (∀ i, partialDeriv 0 i g = ∑ j, A i j * partialDeriv 0 j f') →
            ∀ h, τ hg (RingTheory.mkMilnor (partialDeriv 0) g (Matrix.det A * h)) =
              τ hf' (RingTheory.mkMilnor (partialDeriv 0) f' h)) →
          ∀ h, τ hf_d (RingTheory.mkMilnor (partialDeriv 0) (scherkProlongationGerm f d) h) =
            τ hf (RingTheory.mkMilnor (partialDeriv 0) f h) := by
  obtain ⟨d₀, hd₀, hM⟩ := exists_scherkProlongation_matrix hf
  refine ⟨d₀, hd₀, fun d hd ↦ ?_⟩
  obtain ⟨M, hderiv, hunit, hdet_sub_mem⟩ := hM d hd
  have hJ : RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
      RingTheory.jacobianIdeal (partialDeriv 0) f :=
    jacobianIdeal_eq_of_matrix_mul (partialDeriv 0) M hunit hderiv
  have hf_d : IsIsolatedHypersurfaceGerm (scherkProlongationGerm f d) := by
    refine isIsolatedHypersurfaceGerm_of_jacobianIdeal_eq hf ?_ hJ
    have hf0 : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) f = 0 :=
      ((isIsolatedHypersurfaceGerm_def f).mp hf).1
    rw [scherkProlongationGerm_def, map_add, hf0,
      eval_brieskornPhamGerm_of_pos (fun _ ↦ by omega), add_zero]
  refine ⟨hJ, hf_d, fun τ hτ h ↦ ?_⟩
  have hmil : RingTheory.mkMilnor (partialDeriv 0) (scherkProlongationGerm f d) (M.det * h) =
      RingTheory.mkMilnor (partialDeriv 0) (scherkProlongationGerm f d) h := by
    rw [RingTheory.mkMilnor_eq_iff, hJ, show M.det * h - h = (M.det - 1) * h by ring]
    exact Ideal.mul_mem_right h _ hdet_sub_mem
  rw [← hmil]
  exact hτ hf hf_d M hderiv h

private lemma partialDeriv_pow_coord_pow_self {n : ℕ} (i : Fin (n + 1)) :
    ∀ k : ℕ, ((partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) i).toLinearMap ^ k)
      (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ k) =
      algebraMap ℂ _ (k.factorial : ℂ)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ]
    change ((partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) i).toLinearMap ^ k)
      (partialDeriv 0 i (euclideanCoord 0 i ^ (k + 1))) = _
    have hcast : ((k + 1 : ℕ) : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) =
        algebraMap ℂ _ ((k + 1 : ℕ) : ℂ) :=
      (map_natCast (algebraMap ℂ _) (k + 1)).symm
    rw [Derivation.leibniz_pow, partialDeriv_euclideanCoord, ite_eq_left rfl, smul_eq_mul,
      mul_one, Nat.add_sub_cancel, map_nsmul, partialDeriv_pow_coord_pow_self i k,
      nsmul_eq_mul, hcast, ← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma not_isIsolatedHypersurfaceGerm_zero (n : ℕ) :
    ¬ IsIsolatedHypersurfaceGerm
      (0 : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) := by
  intro h0
  have hrad : (⊥ : Ideal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))).radical =
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) := by
    have hJ0 := RingTheory.jacobianIdeal_zero
      (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))))
    have hr := h0.radical_jacobianIdeal_eq_maximalIdeal
    rwa [hJ0] at hr
  have hz : euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) 0 ∈
      (⊥ : Ideal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))).radical :=
    hrad ▸ euclideanCoord_mem_maximalIdeal 0 0
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hz
  rw [Submodule.mem_bot] at hk
  have hpow0 : ((partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) 0).toLinearMap ^ k)
      (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) 0 ^ k) = 0 := by
    rw [hk, map_zero]
  rw [partialDeriv_pow_coord_pow_self] at hpow0
  have hev := congrArg (analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1)))) hpow0
  rw [eval_algebraMap, map_zero] at hev
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) hev

/-- **Sharpness of Scherk prolongation on the standard quadric**: for
`f(z) = -∑_{i=0}^n z_i^2`, `f` is an isolated hypersurface germ, the degree-`2` prolongation
vanishes (`scherkProlongationGerm f 2 = 0`) and fails to be isolated, while for every `d ≥ 3`,
`scherkProlongationGerm f d` is an isolated hypersurface germ with Jacobian ideal equal to the
maximal ideal. -/
theorem scherkProlongationGerm_quadric_sharpness (n : ℕ) :
    let f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) :=
      -brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2)
    IsIsolatedHypersurfaceGerm f ∧
      scherkProlongationGerm f 2 = 0 ∧
      ¬ IsIsolatedHypersurfaceGerm (scherkProlongationGerm f 2) ∧
      ∀ d : ℕ, 3 ≤ d →
        IsIsolatedHypersurfaceGerm (scherkProlongationGerm f d) ∧
        RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
          IsLocalRing.maximalIdeal _ := by
  intro f
  let O := analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let z : Fin (n + 1) → O := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let q : O := brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2)
  have hq : IsIsolatedHypersurfaceGerm q :=
    isIsolatedHypersurfaceGerm_brieskornPhamGerm (fun _ ↦ 2) (fun _ ↦ le_rfl)
  have hJq : RingTheory.jacobianIdeal (partialDeriv 0) q = IsLocalRing.maximalIdeal O := by
    rw [jacobianIdeal_brieskornPhamGerm (fun _ ↦ by decide), maximalIdeal_eq_span_euclideanCoord]
    simp
  have hJf : RingTheory.jacobianIdeal (partialDeriv 0) f =
      RingTheory.jacobianIdeal (partialDeriv 0) q := by
    rw [RingTheory.jacobianIdeal_def, RingTheory.jacobianIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
    · change partialDeriv 0 i (-q) ∈ _
      rw [map_neg]
      exact neg_mem (Ideal.subset_span ⟨i, rfl⟩)
    · change partialDeriv 0 i q ∈ _
      rw [← neg_neg (partialDeriv 0 i q), ← map_neg]
      exact neg_mem (Ideal.subset_span ⟨i, rfl⟩)
  have hq0 : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) q = 0 :=
    ((isIsolatedHypersurfaceGerm_def q).mp hq).1
  have hf0 : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) f = 0 := by
    change analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (-q) = 0
    rw [map_neg, hq0, neg_zero]
  have hf_iso : IsIsolatedHypersurfaceGerm f :=
    isIsolatedHypersurfaceGerm_of_jacobianIdeal_eq hq hf0 hJf
  have hf2 : scherkProlongationGerm f 2 = 0 := by
    rw [scherkProlongationGerm_def]
    exact neg_add_cancel q
  refine ⟨hf_iso, hf2, ?_, fun d hd ↦ ?_⟩
  · rw [hf2]
    exact not_isIsolatedHypersurfaceGerm_zero n
  · have hJd : RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
        IsLocalRing.maximalIdeal O := by
      rw [RingTheory.jacobianIdeal_def, maximalIdeal_eq_span_euclideanCoord]
      let u : Fin (n + 1) → O := fun i ↦
        algebraMap ℂ O (d : ℂ) * z i ^ (d - 2) - algebraMap ℂ O (2 : ℂ)
      have hderiv : ∀ i : Fin (n + 1),
          partialDeriv 0 i (scherkProlongationGerm f d) = u i * z i := by
        intro i
        rw [partialDeriv_scherkProlongationGerm]
        change partialDeriv 0 i (-q) + algebraMap ℂ O (d : ℂ) * z i ^ (d - 1) = _
        rw [map_neg, partialDeriv_brieskornPhamGerm]
        have hexp : d - 1 = (d - 2) + 1 := by omega
        have hzd : z i ^ (d - 1) = z i ^ (d - 2) * z i := by rw [hexp, pow_add, pow_one]
        rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat, hzd]
        dsimp only [u]
        ring
      have hu : ∀ i : Fin (n + 1), IsUnit (u i) := by
        intro i
        refine isUnit_iff.mpr ?_
        have hev : analyticGerms.eval (0 : EuclideanSpace ℂ (Fin (n + 1))) (u i) = -(2 : ℂ) := by
          dsimp only [u]
          rw [map_sub, map_mul, eval_algebraMap, eval_algebraMap, map_pow,
            show analyticGerms.eval 0 (z i) = 0 from eval_euclideanCoord 0 i,
            zero_pow (by omega), mul_zero, zero_sub]
        rw [hev]
        norm_num
      refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
        (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
      · rw [hderiv i]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · obtain ⟨v, hv⟩ := hu i
        have hzi : z i = ↑v⁻¹ * partialDeriv 0 i (scherkProlongationGerm f d) := by
          rw [hderiv i, ← mul_assoc, ← hv, Units.inv_mul, one_mul]
        change z i ∈ _
        rw [hzi]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    refine ⟨isIsolatedHypersurfaceGerm_of_jacobianIdeal_eq hf_iso ?_
        (hJd.trans (hJf.trans hJq).symm), hJd⟩
    rw [scherkProlongationGerm_def, map_add, hf0,
      eval_brieskornPhamGerm_of_pos (fun _ ↦ by omega), add_zero]

end SingularityTheory

end
