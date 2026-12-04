module

public import PaperLib.Algebra.LieSuperalgebra.IrreducibleQuotient

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Concrete Representation Theory of $\mathfrak{gl}(1\mid 1)$

Constructs the $4$-dimensional matrix Lie superalgebra $\mathfrak{gl}(1\mid 1)$ on $2 \times 2$
matrices over any commutative ring `K` (and studies its highest-weight representations over a
characteristic-zero field `K`), equips it with its canonical `SuperTriangularDecomposition`, and
proves:

1. Every super Verma module `M(lam, p₀)` of $\mathfrak{gl}(1\mid 1)$ has `K`-dimension `2` with
   explicit basis `{v₀, E₁₀ v₀}`.
2. Whenever `lam(I) = 0`, `M(lam, p₀)` is strictly reducible (`superMaximalSubmodule ≠ ⊥`), and at
   `lam = 0` its irreducible quotient `L(0, p₀)` is `1`-dimensional with supercharacter `(-1)^p₀`.
3. Whenever `lam(I) ≠ 0`, `M(lam, p₀)` is already irreducible (`superMaximalSubmodule = ⊥`),
   establishing the full Kac typicality dichotomy on $\mathfrak{gl}(1\mid 1)$.

## Main declarations

- `LieSuperalgebra.glOneOneGrading`, `LieSuperalgebra.glOneOne`,
  `LieSuperalgebra.glOneOneTriangular`, `LieSuperalgebra.glOneOne_one_mem_H`
- `LieSuperalgebra.glOneOne_verma_finrank`,
  `LieSuperalgebra.glOneOne_superMaximalSubmodule_ne_bot_of_eq_zero`,
  `LieSuperalgebra.glOneOne_superMaximalSubmodule_zero_ne_bot`,
  `LieSuperalgebra.glOneOne_superMaximalSubmodule_eq_bot_of_ne_zero`,
  `LieSuperalgebra.glOneOne_superMaximalSubmodule_eq_bot_iff`,
  `LieSuperalgebra.glOneOneUnitWeight`,
  `LieSuperalgebra.glOneOne_superIrreducible_zero_finrank`,
  `LieSuperalgebra.glOneOne_weightDims_zero`,
  `LieSuperalgebra.glOneOne_superCharacter_zero`
-/

public section

noncomputable section

namespace LieSuperalgebra

open Superalgebra
open scoped DirectSum

section GlOneOneAlgebra

variable (K : Type*) [CommRing K]

/-- The `ZMod 2`-grading on `Matrix (Fin 2) (Fin 2) K` placing diagonal matrices in degree `0`
and off-diagonal matrices in degree `1`. -/
def glOneOneGrading (d : ZMod 2) : Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | ∀ i j : Fin 2, (i : ZMod 2) + (j : ZMod 2) ≠ d → M i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c {A} hA i j hij := by simp [hA i j hij]

theorem glOneOneGrading_def (d : ZMod 2) :
    (glOneOneGrading K d : Set (Matrix (Fin 2) (Fin 2) K)) =
      {M | ∀ i j : Fin 2, (i : ZMod 2) + (j : ZMod 2) ≠ d → M i j = 0} := (rfl)

theorem mem_glOneOneGrading_iff {d : ZMod 2}
    {M : Matrix (Fin 2) (Fin 2) K} :
    M ∈ glOneOneGrading K d ↔
      ∀ i j : Fin 2, (i : ZMod 2) + (j : ZMod 2) ≠ d → M i j = 0 := Iff.rfl

private def glOneOneProj (d : ZMod 2) :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K := by
  classical
  exact
    { toFun := fun M ↦ Matrix.of fun i j ↦ if (i : ZMod 2) + (j : ZMod 2) = d then M i j else 0
      map_add' := fun A B ↦ by
        ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
      map_smul' := fun c A ↦ by
        ext i j
        simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }

private lemma glOneOneProj_mem' (d : ZMod 2) (M : Matrix (Fin 2) (Fin 2) K) :
    glOneOneProj K d M ∈ glOneOneGrading K d := by
  classical
  rw [mem_glOneOneGrading_iff]
  intro i j hij
  dsimp [glOneOneProj]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hij

private lemma glOneOneProj_eq_self_of_mem {d : ZMod 2} {M : Matrix (Fin 2) (Fin 2) K}
    (hM : M ∈ glOneOneGrading K d) : glOneOneProj K d M = M := by
  classical
  ext i j
  simp only [glOneOneProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact (mem_glOneOneGrading_iff K |>.mp hM i j h).symm

private lemma glOneOneProj_eq_zero_of_mem_ne {d₁ d₂ : ZMod 2} (hne : d₁ ≠ d₂)
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M ∈ glOneOneGrading K d₁) :
    glOneOneProj K d₂ M = 0 := by
  classical
  ext i j
  simp only [glOneOneProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h
  · exact mem_glOneOneGrading_iff K |>.mp hM i j (h ▸ hne.symm)
  · rfl

/-- `ZMod 2`-graded associative algebra structure on `Matrix (Fin 2) (Fin 2) K` for `𝔤𝔩(1|1)`. -/
@[instance_reducible]
def mkGradedAlgebraGlOneOneGrading : GradedAlgebra (glOneOneGrading K) where
  __ :=
    let mkP (d : ZMod 2) : Matrix (Fin 2) (Fin 2) K →ₗ[K] ↥(glOneOneGrading K d) :=
      (glOneOneProj K d).codRestrict (glOneOneGrading K d) (glOneOneProj_mem' K d)
    DirectSum.Decomposition.ofLinearMap (glOneOneGrading K)
      ((DirectSum.lof K (ZMod 2) (fun d ↦ ↥(glOneOneGrading K d)) 0).comp (mkP 0) +
        (DirectSum.lof K (ZMod 2) (fun d ↦ ↥(glOneOneGrading K d)) 1).comp (mkP 1))
      (LinearMap.ext fun M ↦ Matrix.ext fun i j ↦ by
        classical
        simp only [mkP, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply,
          Matrix.add_apply]
        dsimp [glOneOneProj]
        fin_cases i <;> fin_cases j <;> simp)
      (DirectSum.linearMap_ext K fun d ↦ LinearMap.ext fun M ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
          LinearMap.id_apply]
        rcases eq_zero_or_eq_one d with rfl | rfl
        · have h0 : mkP 0 (M : Matrix (Fin 2) (Fin 2) K) = M :=
            Subtype.ext (glOneOneProj_eq_self_of_mem K M.2)
          have h1 : mkP 1 (M : Matrix (Fin 2) (Fin 2) K) = 0 :=
            Subtype.ext (glOneOneProj_eq_zero_of_mem_ne K (by decide : (0 : ZMod 2) ≠ 1) M.2)
          rw [h0, h1, map_zero, add_zero]
        · have h0 : mkP 0 (M : Matrix (Fin 2) (Fin 2) K) = 0 :=
            Subtype.ext (glOneOneProj_eq_zero_of_mem_ne K (by decide : (1 : ZMod 2) ≠ 0) M.2)
          have h1 : mkP 1 (M : Matrix (Fin 2) (Fin 2) K) = M :=
            Subtype.ext (glOneOneProj_eq_self_of_mem K M.2)
          rw [h0, h1, map_zero, zero_add])
  one_mem := by
    rw [mem_glOneOneGrading_iff]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  mul_mem := fun {d₁ d₂ A B} hA hB ↦ by
    rw [mem_glOneOneGrading_iff] at hA hB ⊢
    intro i j hij
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> rcases eq_zero_or_eq_one d₁ with rfl | rfl <;>
      rcases eq_zero_or_eq_one d₂ with rfl | rfl <;>
      first | exact absurd (by decide) hij | simp_all

instance instGradedAlgebraGlOneOneGrading : GradedAlgebra (glOneOneGrading K) :=
  mkGradedAlgebraGlOneOneGrading K

/-- The Lie superalgebra `𝔤𝔩(1|1)` on `2 × 2` matrices over `K`. -/
@[instance_reducible]
def glOneOne : LieSuperalgebra K (glOneOneGrading K) :=
  ofGradedAlgebra (glOneOneGrading K)

instance instLieSuperalgebraGlOneOne : LieSuperalgebra K (glOneOneGrading K) :=
  glOneOne K

private def glE10 : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def glE01 : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def glE00 : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def glOneOneH : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
  glOneOneGrading K 0

private def glOneOneNNeg : Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0}
  add_mem' {A B} hA hB := by simp [hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2]
  zero_mem' := by simp
  smul_mem' c {A} hA := by simp [hA.1, hA.2.1, hA.2.2]

private def glOneOneNPos : Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0}
  add_mem' {A B} hA hB := by simp [hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2]
  zero_mem' := by simp
  smul_mem' c {A} hA := by simp [hA.1, hA.2.1, hA.2.2]

private lemma glE10_mem_one : glE10 K ∈ glOneOneGrading K 1 := by
  rw [mem_glOneOneGrading_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [glE10]

private lemma glE01_mem_one : glE01 K ∈ glOneOneGrading K 1 := by
  rw [mem_glOneOneGrading_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [glE01]

private lemma glE00_mem_H : glE00 K ∈ glOneOneH K := by
  change glE00 K ∈ glOneOneGrading K 0
  rw [mem_glOneOneGrading_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [glE00]

private lemma glOneOneNNeg_mem_one {x : Matrix (Fin 2) (Fin 2) K} (hx : x ∈ glOneOneNNeg K) :
    x ∈ glOneOneGrading K 1 := by
  rw [mem_glOneOneGrading_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [glOneOneNNeg, hx.1, hx.2.1, hx.2.2]

private lemma glOneOneNPos_mem_one {x : Matrix (Fin 2) (Fin 2) K} (hx : x ∈ glOneOneNPos K) :
    x ∈ glOneOneGrading K 1 := by
  rw [mem_glOneOneGrading_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [glOneOneNPos, hx.1, hx.2.1, hx.2.2]

private lemma glOneOne_bracket_eq {i j : ZMod 2} {x y : Matrix (Fin 2) (Fin 2) K}
    (hx : x ∈ glOneOneGrading K i) (hy : y ∈ glOneOneGrading K j) :
    bracket (glOneOneGrading K) x y = supercommutator i j x y :=
  ofGradedAlgebra_bracket_apply_of_mem (glOneOneGrading K) hx hy

/-- Canonical triangular decomposition of `𝔤𝔩(1|1)` with diagonal Cartan subalgebra,
lower-left `E₁₀` negative nilradical, upper-right `E₀₁` positive nilradical, and grading element
`diag(1, 0)`. -/
def glOneOneTriangular :
    SuperTriangularDecomposition K (Matrix (Fin 2) (Fin 2) K) (glOneOneGrading K) where
  H := glOneOneH K
  nNeg := glOneOneNNeg K
  nPos := glOneOneNPos K
  H_even := le_rfl
  H_abelian := fun x hx y hy ↦ by
    rw [glOneOne_bracket_eq K hx hy, supercommutator_zero_left]
    have hx' := (mem_glOneOneGrading_iff K).mp hx
    have hy' := (mem_glOneOneGrading_iff K).mp hy
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,
        hx' 0 1 (by decide), hx' 1 0 (by decide), hy' 0 1 (by decide), hy' 1 0 (by decide),
        mul_comm]
  nNeg_graded := fun i x hx ↦ by
    have hx1 := glOneOneNNeg_mem_one K hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_ne (glOneOneGrading K) hx1 (by decide : (1 : ZMod 2) ≠ 0)]
      exact zero_mem _
    · rw [proj_of_mem_same (glOneOneGrading K) hx1]; exact hx
  nNeg_sub := fun x hx y hy ↦ by
    rw [glOneOne_bracket_eq K (glOneOneNNeg_mem_one K hx) (glOneOneNNeg_mem_one K hy),
      supercommutator_one_one]
    have hmul : ∀ a b : Matrix (Fin 2) (Fin 2) K, a ∈ glOneOneNNeg K → b ∈ glOneOneNNeg K →
        a * b = 0 := fun a b ha hb ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    rw [hmul x y hx hy, hmul y x hy hx, add_zero]
    exact zero_mem _
  nPos_graded := fun i x hx ↦ by
    have hx1 := glOneOneNPos_mem_one K hx
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_ne (glOneOneGrading K) hx1 (by decide : (1 : ZMod 2) ≠ 0)]
      exact zero_mem _
    · rw [proj_of_mem_same (glOneOneGrading K) hx1]; exact hx
  nPos_sub := fun x hx y hy ↦ by
    rw [glOneOne_bracket_eq K (glOneOneNPos_mem_one K hx) (glOneOneNPos_mem_one K hy),
      supercommutator_one_one]
    have hmul : ∀ a b : Matrix (Fin 2) (Fin 2) K, a ∈ glOneOneNPos K → b ∈ glOneOneNPos K →
        a * b = 0 := fun a b ha hb ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    rw [hmul x y hx hy, hmul y x hy hx, add_zero]
    exact zero_mem _
  borel_mul := fun h hh n hn ↦ by
    rw [glOneOne_bracket_eq K hh (glOneOneNPos_mem_one K hn), supercommutator_zero_left]
    have hh' := (mem_glOneOneGrading_iff K).mp hh
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hh' 0 1 (by decide), hh' 1 0 (by decide),
        hn.1, hn.2.1, hn.2.2]
  H_inf_nPos := eq_bot_iff.mpr fun M ⟨hH, hN⟩ ↦ by
    rw [Submodule.mem_bot]
    have hH' := (mem_glOneOneGrading_iff K).mp hH
    ext i j
    fin_cases i <;> fin_cases j
    · exact hN.1
    · exact hH' 0 1 (by decide)
    · exact hN.2.1
    · exact hN.2.2
  isCompl := by
    refine ⟨disjoint_iff_inf_le.mpr fun M ⟨hNeg, hB⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun M _ ↦ ?_⟩
    · rw [Submodule.mem_bot]
      obtain ⟨h, hh, n, hn, rfl⟩ := Submodule.mem_sup.mp hB
      have hh' := (mem_glOneOneGrading_iff K).mp hh
      ext i j; fin_cases i <;> fin_cases j
      · exact hNeg.1
      · exact hNeg.2.1
      · simp [hh' 1 0 (by decide), hn.2.1]
      · exact hNeg.2.2
    · let negPart : Matrix (Fin 2) (Fin 2) K := M 1 0 • glE10 K
      let hPart : Matrix (Fin 2) (Fin 2) K :=
        Matrix.of fun i j ↦ if i = j then M i j else 0
      let posPart : Matrix (Fin 2) (Fin 2) K := M 0 1 • glE01 K
      have hneg : negPart ∈ glOneOneNNeg K := ⟨by simp [negPart, glE10],
        by simp [negPart, glE10], by simp [negPart, glE10]⟩
      have hh : hPart ∈ glOneOneH K := by
        change hPart ∈ glOneOneGrading K 0
        rw [mem_glOneOneGrading_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hPart]
      have hpos : posPart ∈ glOneOneNPos K := ⟨by simp [posPart, glE01],
        by simp [posPart, glE01], by simp [posPart, glE01]⟩
      have hsum : M = negPart + (hPart + posPart) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [negPart, hPart, posPart, glE10, glE01]
      rw [hsum]
      exact Submodule.add_mem_sup hneg (Submodule.add_mem_sup hh hpos)
  gradingElem := ⟨glE00 K, glE00_mem_H K⟩
  nNeg_graded_by_elem := fun x hx ↦ by
    refine Submodule.mem_iSup_of_mem (1 : ℕ+) ?_
    rw [Module.End.mem_eigenspace_iff]
    rw [glOneOne_bracket_eq K (glE00_mem_H K) (glOneOneNNeg_mem_one K hx),
      supercommutator_zero_left]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, glE00, hx.1, hx.2.1, hx.2.2]

private lemma glOneOneTriangular_H : (glOneOneTriangular K).H = glOneOneGrading K 0 := rfl
private lemma glOneOneTriangular_nNeg : (glOneOneTriangular K).nNeg = glOneOneNNeg K := rfl
private lemma glOneOneTriangular_nPos : (glOneOneTriangular K).nPos = glOneOneNPos K := rfl
private lemma glOneOneTriangular_gradingElem :
    ((glOneOneTriangular K).gradingElem : Matrix (Fin 2) (Fin 2) K) = glE00 K := rfl

/-- The `2 × 2` identity matrix lies in the Cartan subalgebra of `glOneOneTriangular K`. -/
theorem glOneOne_one_mem_H : (1 : Matrix (Fin 2) (Fin 2) K) ∈ (glOneOneTriangular K).H := by
  rw [glOneOneTriangular_H, mem_glOneOneGrading_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

end GlOneOneAlgebra

section GlOneOneRepresentations

variable (K : Type*) [Field K] [CharZero K]

omit [CharZero K] in
private lemma glE10_mem_nNeg : glE10 K ∈ (glOneOneTriangular K).nNeg :=
  ⟨by simp [glE10], by simp [glE10], by simp [glE10]⟩

omit [CharZero K] in
private lemma glE01_mem_nPos : glE01 K ∈ (glOneOneTriangular K).nPos :=
  ⟨by simp [glE01], by simp [glE01], by simp [glE01]⟩

private lemma glE10_sq_enveloping :
    envelopingι K (glOneOneGrading K) (glE10 K) *
      envelopingι K (glOneOneGrading K) (glE10 K) = 0 := by
  have hbr :=
    envelopingι_supercommutator K (glOneOneGrading K) (glE10_mem_one K) (glE10_mem_one K)
  have hbb : bracket (glOneOneGrading K) (glE10 K) (glE10 K) = 0 := by
    rw [glOneOne_bracket_eq K (glE10_mem_one K) (glE10_mem_one K), supercommutator_one_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, glE10]
  rw [hbb, map_zero, koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
    ← two_smul K] at hbr
  exact (smul_eq_zero.mp hbr).resolve_left (by norm_num)

omit [CharZero K] in
private lemma glE01_bracket_glE10 :
    bracket (glOneOneGrading K) (glE01 K) (glE10 K) = (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [glOneOne_bracket_eq K (glE01_mem_one K) (glE10_mem_one K), supercommutator_one_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, glE01, glE10]

omit [CharZero K] in
private lemma glE10_mem_eigenspace_gradingElem :
    glE10 K ∈ Module.End.eigenspace
      (bracket (glOneOneGrading K)
        ((glOneOneTriangular K).gradingElem : Matrix (Fin 2) (Fin 2) K))
      (-(((1 : ℕ+) : ℕ) : K)) := by
  rw [Module.End.mem_eigenspace_iff, glOneOneTriangular_gradingElem,
    glOneOne_bracket_eq K (glE00_mem_H K) (glE10_mem_one K), supercommutator_zero_left]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, glE00, glE10]

private lemma glOneOne_verma_basis (lam : ↥(glOneOneTriangular K).H →ₗ[K] K) (p₀ : ZMod 2) :
    LinearIndependent K
      ![superVermaGenerator (glOneOneTriangular K) lam p₀,
        LieSupermodule.act (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K)
          (superVermaGenerator (glOneOneTriangular K) lam p₀)] ∧
    Submodule.span K
      {superVermaGenerator (glOneOneTriangular K) lam p₀,
        LieSupermodule.act (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K)
          (superVermaGenerator (glOneOneTriangular K) lam p₀)} = ⊤ := by
  set v₀ := superVermaGenerator (glOneOneTriangular K) lam p₀
  set v₁ := LieSupermodule.act (glOneOneGrading K)
    (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K) v₀
  have hv₀ : IsHighestWeightSuperVector (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) lam p₀ v₀ :=
    isHighestWeightSuperVector_superVermaGenerator (glOneOneTriangular K) lam p₀
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
    have h0' : superVermaMk (glOneOneTriangular K) lam p₀
        (envelopingι K (glOneOneGrading K) (glE10 K)) = 0 := by
      rw [← superVerma_envelopingAct_generator, envelopingAct_ι]; exact h0
    have ha0 := superVermaMk_injective_on_envelopingSubalgebra_nNeg (glOneOneTriangular K) lam p₀
      (a := ⟨envelopingι K (glOneOneGrading K) (glE10 K),
        envelopingι_mem_envelopingSubalgebra K (glOneOneGrading K) (glE10_mem_nNeg K)⟩) h0'
    have hι0 : envelopingι K (glOneOneGrading K) (glE10 K) = 0 := congrArg Subtype.val ha0
    have hmat0 : glE10 K = 0 :=
      (map_eq_zero_iff _ (envelopingι_injective (glOneOneGrading K))).mp hι0
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0) hmat0
    simp [glE10] at hentry
  have hv₀_eig : v₀ ∈ shiftedEigenspace (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) lam 0 := by
    rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
    exact hv₀.act_H (glOneOneTriangular K).gradingElem
  have hv₁_eig : v₁ ∈ shiftedEigenspace (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) lam 1 :=
    act_shiftedEigenspace_mem_of_mem_eigenspace (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) (k := 1)
      (glE10_mem_eigenspace_gradingElem K) hv₀_eig
  have hli : LinearIndependent K ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomb : g 0 • v₀ + g 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg0_mem : g 0 • v₀ ∈ strictLowerSpan (glOneOneTriangular K)
        (superVermaGrading (glOneOneTriangular K) lam p₀) lam := by
      rw [show g 0 • v₀ = -(g 1 • v₁) from eq_neg_of_add_eq_zero_left hcomb]
      refine (strictLowerSpan _ _ lam).neg_mem ((strictLowerSpan _ _ lam).smul_mem _ ?_)
      rw [strictLowerSpan_def]
      exact Submodule.mem_iSup_of_mem (1 : ℕ+) hv₁_eig
    have hg0_eig : g 0 • v₀ ∈ shiftedEigenspace (glOneOneTriangular K)
        (superVermaGrading (glOneOneTriangular K) lam p₀) lam 0 :=
      (shiftedEigenspace _ _ lam 0).smul_mem _ hv₀_eig
    have hg0_eq : g 0 • v₀ = 0 :=
      (disjoint_shiftedEigenspace_zero_strictLowerSpan (glOneOneTriangular K)
        (superVermaGrading (glOneOneTriangular K) lam p₀) lam).le_bot ⟨hg0_eig, hg0_mem⟩
    have hc0 : g 0 = 0 := (smul_eq_zero.mp hg0_eq).resolve_right hv₀.ne_zero
    rw [hc0, zero_smul, zero_add] at hcomb
    have hc1 : g 1 = 0 := (smul_eq_zero.mp hcomb).resolve_right hv₁_ne
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span K {v₀, v₁} = ⊤ := by
    set S := Submodule.span K ({v₀, v₁} : Set (SuperVermaModule (glOneOneTriangular K) lam p₀))
    have hv₀S : v₀ ∈ S := Submodule.subset_span (by simp)
    have hv₁S : v₁ ∈ S := Submodule.subset_span (by simp)
    have hnNeg_act : ∀ x ∈ (glOneOneTriangular K).nNeg, ∀ m ∈ S,
        LieSupermodule.act (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) x m ∈ S := fun x hx m hm ↦ by
      have hx' : x ∈ glOneOneNNeg K := hx
      have hx_eq : x = x 1 0 • glE10 K := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hx'.1, hx'.2.1, hx'.2.2, glE10]
      have hact_v₀ : LieSupermodule.act (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) x v₀ = x 1 0 • v₁ := by
        conv_lhs => rw [hx_eq]
        rw [map_smul, LinearMap.smul_apply]
      have hact_v₁ : LieSupermodule.act (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) x v₁ = 0 := by
        rw [hx_eq, map_smul, LinearMap.smul_apply]
        have heq : LieSupermodule.act (glOneOneGrading K)
            (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K) v₁ = 0 := by
          dsimp only [v₁]
          rw [← envelopingAct_ι, ← envelopingAct_ι, ← mul_apply_eq_comp, ← map_mul,
            glE10_sq_enveloping K, map_zero, LinearMap.zero_apply]
        rw [heq, smul_zero]
      induction hm using Submodule.span_induction with
      | mem u hu =>
        rcases hu with rfl | rfl
        · rw [hact_v₀]; exact S.smul_mem _ hv₁S
        · rw [hact_v₁]; exact zero_mem _
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact S.smul_mem c ha
    have hnNeg_env :
        ∀ a ∈ envelopingSubalgebra K (glOneOneGrading K) (glOneOneTriangular K).nNeg, ∀ m ∈ S,
        envelopingAct (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) a m ∈ S := fun a ha ↦ by
      rw [envelopingSubalgebra_def] at ha
      induction ha using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨x, hx, rfl⟩ := hu
        intro m hm; rw [envelopingAct_ι]; exact hnNeg_act x hx m hm
      | algebraMap r =>
        intro m hm; rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact S.smul_mem r hm
      | add _ _ _ _ ha hb =>
        intro m hm; rw [map_add, LinearMap.add_apply]; exact add_mem (ha m hm) (hb m hm)
      | mul _ _ _ _ ha hb =>
        intro m hm; rw [map_mul, mul_apply_eq_comp]; exact ha _ (hb m hm)
    refine eq_top_iff.mpr fun q _ ↦ ?_
    have hq_orb : q ∈ envelopingOrbit (glOneOneGrading K)
        (superVermaGrading (glOneOneTriangular K) lam p₀) v₀ :=
      (envelopingOrbit_superVermaGenerator (glOneOneTriangular K) lam p₀).symm ▸ Submodule.mem_top
    rw [mem_envelopingOrbit_iff] at hq_orb
    obtain ⟨u, rfl⟩ := hq_orb
    have hmul := envelopingSubalgebra_mul_eq_top (glOneOneGrading K)
      (glOneOneTriangular K).nNeg_graded (glOneOneTriangular K).nNeg_sub
      (glOneOneTriangular K).borel_graded (glOneOneTriangular K).borel_sub
      ((glOneOneTriangular K).borelSubmodule_def ▸ (glOneOneTriangular K).isCompl)
    have hu : u ∈ (envelopingSubalgebra K (glOneOneGrading K)
          (glOneOneTriangular K).nNeg).toSubmodule *
        (envelopingSubalgebra K (glOneOneGrading K)
          (glOneOneTriangular K).borelSubmodule).toSubmodule :=
      hmul.symm ▸ Submodule.mem_top
    refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [map_mul, mul_apply_eq_comp]
      have hb_span : envelopingAct (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) b v₀ ∈ Submodule.span K {v₀} :=
        envelopingAct_borel_mem_span (glOneOneTriangular K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) hv₀ hb
      rw [Submodule.mem_span_singleton] at hb_span
      obtain ⟨c, hc⟩ := hb_span
      rw [← hc]
      exact hnNeg_env a ha _ (S.smul_mem c hv₀S)
    · rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  exact ⟨hli, hspan⟩

/-- Every Verma module of `𝔤𝔩(1|1)` has `K`-dimension `2`. -/
theorem glOneOne_verma_finrank (lam : ↥(glOneOneTriangular K).H →ₗ[K] K) (p₀ : ZMod 2) :
    Module.finrank K (SuperVermaModule (glOneOneTriangular K) lam p₀) = 2 := by
  obtain ⟨hli, hspan⟩ := glOneOne_verma_basis K lam p₀
  have hsp : Submodule.span K (Set.range
      ![superVermaGenerator (glOneOneTriangular K) lam p₀,
        LieSupermodule.act (glOneOneGrading K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K)
          (superVermaGenerator (glOneOneTriangular K) lam p₀)]) = ⊤ := by
    have hset : Set.range
        ![superVermaGenerator (glOneOneTriangular K) lam p₀,
          LieSupermodule.act (glOneOneGrading K)
            (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K)
            (superVermaGenerator (glOneOneTriangular K) lam p₀)] =
        {superVermaGenerator (glOneOneTriangular K) lam p₀,
          LieSupermodule.act (glOneOneGrading K)
            (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K)
            (superVermaGenerator (glOneOneTriangular K) lam p₀)} := by
      ext u; simp [or_comm]
    rw [hset]; exact hspan
  exact (Module.Basis.mk hli (le_of_eq hsp.symm)).equivFun.finrank_eq.trans
    (Module.finrank_fin_fun K)

private lemma glOneOne_act_glE01_v1 (lam : ↥(glOneOneTriangular K).H →ₗ[K] K) (p₀ : ZMod 2) :
    LieSupermodule.act (glOneOneGrading K) (superVermaGrading (glOneOneTriangular K) lam p₀)
      (glE01 K)
      (LieSupermodule.act (glOneOneGrading K) (superVermaGrading (glOneOneTriangular K) lam p₀)
        (glE10 K) (superVermaGenerator (glOneOneTriangular K) lam p₀)) =
      lam ⟨1, glOneOne_one_mem_H K⟩ • superVermaGenerator (glOneOneTriangular K) lam p₀ := by
  have hv₀ := isHighestWeightSuperVector_superVermaGenerator (glOneOneTriangular K) lam p₀
  have hbr := LieSupermodule.act_bracket (ℒ := glOneOneGrading K)
    (ℳ := superVermaGrading (glOneOneTriangular K) lam p₀)
    (superVermaGenerator (glOneOneTriangular K) lam p₀) (glE01_mem_one K) (glE10_mem_one K)
  rw [glE01_bracket_glE10 K, hv₀.act_H ⟨1, glOneOne_one_mem_H K⟩, koszulSign_one_one,
    Units.neg_smul, one_smul, sub_neg_eq_add, hv₀.act_nPos (glE01 K) (glE01_mem_nPos K), map_zero,
    add_zero] at hbr
  exact hbr.symm

/-- At weight `lam = 0`, the Verma module of `𝔤𝔩(1|1)` is strictly reducible (`J(0, p₀) ≠ ⊥`). -/
theorem glOneOne_superMaximalSubmodule_zero_ne_bot (p₀ : ZMod 2) :
    superMaximalSubmodule (glOneOneTriangular K) 0 p₀ ≠ ⊥ := by
  set v₀ := superVermaGenerator (glOneOneTriangular K) 0 p₀
  set v₁ := LieSupermodule.act (glOneOneGrading K)
    (superVermaGrading (glOneOneTriangular K) 0 p₀) (glE10 K) v₀
  have hv₀ := isHighestWeightSuperVector_superVermaGenerator (glOneOneTriangular K) 0 p₀
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
    obtain ⟨hli, _⟩ := glOneOne_verma_basis K 0 p₀
    exact hli.ne_zero (1 : Fin 2) h0
  set N : Submodule K (SuperVermaModule (glOneOneTriangular K) 0 p₀) := Submodule.span K {v₁}
  have hv₁_mem : v₁ ∈ superVermaGrading (glOneOneTriangular K) 0 p₀ (1 + p₀) :=
    LieSupermodule.act_mem_grading (glE10_mem_one K) hv₀.mem_grading
  have hN_sub : IsLieSuperSubmodule (glOneOneGrading K)
      (superVermaGrading (glOneOneTriangular K) 0 p₀) N := by
    refine ⟨fun i m hm ↦ ?_, fun x m hm ↦ ?_⟩
    · have hm0 := hm
      rw [Submodule.mem_span_singleton] at hm
      obtain ⟨c, rfl⟩ := hm
      rw [map_smul]
      by_cases hi : i = 1 + p₀
      · subst hi
        rw [proj_of_mem_same (superVermaGrading (glOneOneTriangular K) 0 p₀) hv₁_mem]
        exact hm0
      · rw [proj_of_mem_ne (superVermaGrading (glOneOneTriangular K) 0 p₀) hv₁_mem (Ne.symm hi),
          smul_zero]
        exact zero_mem _
    · induction hm using Submodule.span_induction with
      | mem u hu =>
        rcases hu with rfl
        have hxdecomp : x = x 1 0 • glE10 K +
            Matrix.of (fun i j : Fin 2 ↦ if i = j then x i j else 0) +
            x 0 1 • glE01 K := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [glE10, glE01]
        have hact1 : LieSupermodule.act (glOneOneGrading K)
            (superVermaGrading (glOneOneTriangular K) 0 p₀) (glE10 K) v₁ = 0 := by
          dsimp only [v₁]
          rw [← envelopingAct_ι, ← envelopingAct_ι, ← mul_apply_eq_comp, ← map_mul,
            glE10_sq_enveloping K, map_zero, LinearMap.zero_apply]
        have hactH : ∀ h ∈ (glOneOneTriangular K).H, LieSupermodule.act (glOneOneGrading K)
            (superVermaGrading (glOneOneTriangular K) 0 p₀) h v₁ ∈ N := by
          intro h hh
          have hh' : h ∈ glOneOneGrading K 0 := hh
          have hbr := act_bracket_of_mem_zero_left (glOneOneGrading K)
            (superVermaGrading (glOneOneTriangular K) 0 p₀) hh' v₀ (y := glE10 K)
          have hhv0 : LieSupermodule.act (glOneOneGrading K)
              (superVermaGrading (glOneOneTriangular K) 0 p₀) h v₀ = 0 := by
            simpa using hv₀.act_H ⟨h, hh⟩
          have hhe10 : bracket (glOneOneGrading K) h (glE10 K) =
              (h 1 1 - h 0 0) • glE10 K := by
            rw [glOneOne_bracket_eq K hh' (glE10_mem_one K), supercommutator_zero_left]
            have hh0 := (mem_glOneOneGrading_iff K).mp hh'
            ext i j; fin_cases i <;> fin_cases j
            · simp [Matrix.mul_apply, glE10, hh0 0 1 (by decide)]
            · simp [Matrix.mul_apply, glE10]
            · simp [Matrix.mul_apply, glE10, sub_eq_add_neg, add_comm]
            · simp [Matrix.mul_apply, glE10, hh0 0 1 (by decide)]
          rw [hhv0, map_zero, sub_zero] at hbr
          rw [← hbr, hhe10, map_smul, LinearMap.smul_apply]
          exact N.smul_mem _ (Submodule.subset_span (Set.mem_singleton v₁))
        have hact2 : LieSupermodule.act (glOneOneGrading K)
            (superVermaGrading (glOneOneTriangular K) 0 p₀) (glE01 K) v₁ = 0 := by
          simpa [v₁, v₀] using glOneOne_act_glE01_v1 K 0 p₀
        have hdiag :
            Matrix.of (fun i j : Fin 2 ↦ if i = j then x i j else 0) ∈
              (glOneOneTriangular K).H := by
          change _ ∈ glOneOneGrading K 0
          rw [mem_glOneOneGrading_iff]
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · simp
          · simp
          · exact absurd rfl hij
        rw [hxdecomp]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hact1, hact2,
          smul_zero, add_zero, zero_add]
        exact hactH _ hdiag
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact N.smul_mem c ha
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ by
    have hv₀_mem : v₀ ∈ N := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hv₀_mem
    obtain ⟨c, hc⟩ := hv₀_mem
    obtain ⟨hli, _⟩ := glOneOne_verma_basis K 0 p₀
    have hsum : (1 : K) • v₀ + (-c) • v₁ = 0 := by
      rw [one_smul, neg_smul, ← hc, add_neg_cancel]
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![1, -c] (by
      simpa [Fin.sum_univ_two] using hsum) 0
    exact one_ne_zero hcoeff
  have hN_le : N ≤ superMaximalSubmodule (glOneOneTriangular K) 0 p₀ :=
    le_superMaximalSubmodule_of_act_mem (glOneOneTriangular K) hN_sub.act_mem hN_ne_top
  intro hbot
  have hv₁_bot : v₁ ∈ (⊥ : Submodule K (SuperVermaModule (glOneOneTriangular K) 0 p₀)) :=
    hbot ▸ hN_le (Submodule.subset_span (Set.mem_singleton v₁))
  exact hv₁_ne ((Submodule.mem_bot K).mp hv₁_bot)

/-- Sharpness for `𝔤𝔩(1|1)`: whenever `lam(I) ≠ 0`, `M(lam, p₀)` is already irreducible
(`superMaximalSubmodule = ⊥`). -/
theorem glOneOne_superMaximalSubmodule_eq_bot_of_ne_zero
    (lam : ↥(glOneOneTriangular K).H →ₗ[K] K) (p₀ : ZMod 2)
    (hlam : lam ⟨1, glOneOne_one_mem_H K⟩ ≠ 0) :
    superMaximalSubmodule (glOneOneTriangular K) lam p₀ = ⊥ := by
  set v₀ := superVermaGenerator (glOneOneTriangular K) lam p₀
  set v₁ := LieSupermodule.act (glOneOneGrading K)
    (superVermaGrading (glOneOneTriangular K) lam p₀) (glE10 K) v₀
  obtain ⟨_, hspan⟩ := glOneOne_verma_basis K lam p₀
  refine eq_bot_iff.mpr fun m hm ↦ ?_
  have hm_top :
      m ∈ Submodule.span K ({v₀, v₁} : Set (SuperVermaModule (glOneOneTriangular K) lam p₀)) :=
    hspan.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_pair] at hm_top
  obtain ⟨a, b, rfl⟩ := hm_top
  have hm_low : a • v₀ + b • v₁ ∈ strictLowerSpan (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) lam :=
    superMaximalSubmodule_le_strictLowerSpan (glOneOneTriangular K) lam p₀ hm
  have hv₀_0 : v₀ ∈ shiftedEigenspace (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) lam 0 := by
    rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
    exact (isHighestWeightSuperVector_superVermaGenerator
      (glOneOneTriangular K) lam p₀).act_H (glOneOneTriangular K).gradingElem
  have hv₁_1 : v₁ ∈ shiftedEigenspace (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) lam 1 :=
    act_shiftedEigenspace_mem_of_mem_eigenspace (glOneOneTriangular K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) (k := 1)
      (glE10_mem_eigenspace_gradingElem K) hv₀_0
  have ha0 : a = 0 := by
    have ha_low : a • v₀ ∈ strictLowerSpan (glOneOneTriangular K)
        (superVermaGrading (glOneOneTriangular K) lam p₀) lam := by
      have hv₁_low : v₁ ∈ strictLowerSpan (glOneOneTriangular K)
          (superVermaGrading (glOneOneTriangular K) lam p₀) lam := by
        rw [strictLowerSpan_def]
        exact Submodule.mem_iSup_of_mem (1 : ℕ+) hv₁_1
      have hsub := sub_mem hm_low ((strictLowerSpan _ _ lam).smul_mem b hv₁_low)
      simpa only [add_sub_cancel_right] using hsub
    have ha_0 : a • v₀ ∈ shiftedEigenspace (glOneOneTriangular K)
        (superVermaGrading (glOneOneTriangular K) lam p₀) lam 0 :=
      (shiftedEigenspace _ _ lam 0).smul_mem a hv₀_0
    have hzero : a • v₀ = 0 :=
      (disjoint_shiftedEigenspace_zero_strictLowerSpan (glOneOneTriangular K)
        (superVermaGrading (glOneOneTriangular K) lam p₀) lam).le_bot ⟨ha_0, ha_low⟩
    exact (smul_eq_zero.mp hzero).resolve_right
      (superVermaGenerator_ne_zero (glOneOneTriangular K) lam p₀)
  subst ha0
  rw [zero_smul, zero_add] at hm ⊢
  have hact_m : LieSupermodule.act (glOneOneGrading K)
      (superVermaGrading (glOneOneTriangular K) lam p₀) (glE01 K) (b • v₁) ∈
      superMaximalSubmodule (glOneOneTriangular K) lam p₀ :=
    (isLieSuperSubmodule_superMaximalSubmodule (glOneOneTriangular K) lam p₀).act_mem
      (glE01 K) (b • v₁) hm
  rw [map_smul, glOneOne_act_glE01_v1 K lam p₀, smul_smul] at hact_m
  have hb0 : b = 0 := by
    by_contra hb
    have hprod : b * lam ⟨1, glOneOne_one_mem_H K⟩ ≠ 0 := mul_ne_zero hb hlam
    have hv₀_mem : v₀ ∈ superMaximalSubmodule (glOneOneTriangular K) lam p₀ := by
      have hs := (superMaximalSubmodule (glOneOneTriangular K) lam p₀).smul_mem
        (b * lam ⟨1, glOneOne_one_mem_H K⟩)⁻¹ hact_m
      rwa [smul_smul, inv_mul_cancel₀ hprod, one_smul] at hs
    exact superVermaGenerator_notMem_superMaximalSubmodule (glOneOneTriangular K) lam p₀ hv₀_mem
  rw [hb0, zero_smul, Submodule.mem_bot]

/-- Concrete diagonal weight functional `h ↦ h 0 0` on `glOneOne` satisfying `lam(I) = 1 ≠ 0`,
demonstrating non-vacuity of the irreducibility sharpness theorem. -/
def glOneOneUnitWeight : ↥(glOneOneTriangular K).H →ₗ[K] K where
  toFun h := h.1 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero K] in
theorem glOneOneUnitWeight_apply_one :
    glOneOneUnitWeight K ⟨1, glOneOne_one_mem_H K⟩ = 1 := by
  dsimp [glOneOneUnitWeight]
  exact Matrix.one_apply_eq 0

/-- At weight `lam = 0`, the irreducible quotient `L(0, p₀)` of `𝔤𝔩(1|1)` is `1`-dimensional. -/
theorem glOneOne_superIrreducible_zero_finrank (p₀ : ZMod 2) :
    Module.finrank K (SuperIrreducibleQuotient (glOneOneTriangular K) 0 p₀) = 1 :=
  (superIrreducibleZeroEquivTrivial (glOneOneTriangular K) p₀).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self K)

/-- Explicit weight-space dimensions of `L(0, p₀)` for `𝔤𝔩(1|1)`. -/
theorem glOneOne_weightDims_zero (p₀ : ZMod 2) (mu : ↥(glOneOneTriangular K).H →ₗ[K] K) :
    (mu = 0 →
      weightEvenDim (glOneOneTriangular K)
        (superIrreducibleGrading (glOneOneTriangular K) 0 p₀) mu =
        (if p₀ = 0 then 1 else 0) ∧
      weightOddDim (glOneOneTriangular K)
        (superIrreducibleGrading (glOneOneTriangular K) 0 p₀) mu =
        (if p₀ = 1 then 1 else 0)) ∧
    (mu ≠ 0 →
      weightEvenDim (glOneOneTriangular K)
        (superIrreducibleGrading (glOneOneTriangular K) 0 p₀) mu = 0 ∧
      weightOddDim (glOneOneTriangular K)
        (superIrreducibleGrading (glOneOneTriangular K) 0 p₀) mu = 0) :=
  weightDims_superIrreducible_zero (glOneOneTriangular K) p₀ mu

/-- Supercharacter of the `1`-dimensional irreducible `𝔤𝔩(1|1)`-module `L(0, p₀)`. -/
theorem glOneOne_superCharacter_zero (p₀ : ZMod 2)
    (weightVal : (↥(glOneOneTriangular K).H →ₗ[K] K) → ℂ) :
    superCharacter (glOneOneTriangular K)
        (superIrreducibleGrading (glOneOneTriangular K) 0 p₀) weightVal =
      (if p₀ = 0 then (1 : ℂ) else -1) * weightVal 0 := by
  simpa using signedCharacter_superIrreducible_zero (glOneOneTriangular K) p₀ false weightVal

end GlOneOneRepresentations

end LieSuperalgebra
