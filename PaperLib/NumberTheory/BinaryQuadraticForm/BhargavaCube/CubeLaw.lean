module

public import PaperLib.NumberTheory.BinaryQuadraticForm.BhargavaCube.Action
public import PaperLib.NumberTheory.QuadraticForm.GaussComposition

import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Reduction of Primitive Integral Bhargava Cubes and Bhargava's Cube Law

This module proves that positive definiteness of two slice forms of an integral `2 × 2 × 2`
Bhargava cube forces positive definiteness of the third (`sliceForm_two_mem_posDef`), reduces any
integral positive definite Bhargava cube with a primitive slice form under `SL(2, ℤ)³` to a
canonical Dirichlet united cube via `SL(2, ℤ)` Smith normal form (`exists_smul_eq_unitedCube`),
establishes both soundness and strong representative-level completeness of Bhargava's cube law
`[Q^{(0)}_A] * [Q^{(1)}_A] * [Q^{(2)}_A] = 1` in `PosDefProperClass D`, and provides concrete
nontrivial primitive and non-primitive integral cube witnesses.

## Main declarations

* `TauCeti.BhargavaCube.sliceForm_two_mem_posDef`: automatic positive definiteness of the third
  slice form from the first two.
* `TauCeti.BhargavaCube.exists_smul_eq_unitedCube`: `SL(2, ℤ)³`-reduction of primitive positive
  definite integral cubes to canonical Dirichlet united shape `unitedCube a₁ a₂ B C`.
* `TauCeti.BhargavaCube.cube_law_mul_eq_one`,
  `TauCeti.BhargavaCube.exists_bhargavaCube_eq_sliceForm_of_mul_eq_one`,
  `TauCeti.BhargavaCube.exists_bhargavaCube_of_mul_eq_one`: soundness and completeness of
  Bhargava's cube law in the proper form class group `PosDefProperClass D`.
* `TauCeti.BhargavaCube.instFactModFourNegTwentyThree`,
  `TauCeti.BhargavaCube.unitedCube_twenty_three_witness`,
  `TauCeti.BhargavaCube.exists_coprime_entries_not_isPrimitive_sliceForm`: concrete nontrivial
  witness at discriminant `-23` and coprime-entries non-primitive cube witness at discriminant
  `-32`.
-/

public section

open Matrix MulAction
open scoped MatrixGroups

namespace TauCeti

namespace BhargavaCube

/-! ### Reduction of primitive integral cubes and Bhargava's cube law -/

section Int

open BinaryQuadraticForm

/-- If `A.sliceForm 0` and `A.sliceForm 1` are positive definite of discriminant `-D`, then
`A.sliceForm 2` is automatically positive definite of discriminant `-D`. -/
theorem sliceForm_two_mem_posDef {D : ℕ} [NeZero D] {A : BhargavaCube ℤ}
    (h0 : A.sliceForm 0 ∈ posDef D) (h1 : A.sliceForm 1 ∈ posDef D) :
    A.sliceForm 2 ∈ posDef D := by
  obtain ⟨hD0, ha0⟩ := mem_posDef.mp h0
  obtain ⟨-, ha1⟩ := mem_posDef.mp h1
  have hD2 : (A.sliceForm 2).discrim = -D :=
    (discrim_sliceForm_eq_discrim_sliceForm 2 0 A).trans hD0
  refine mem_posDef.mpr ⟨hD2, ?_⟩
  have heval_pos :
      0 < (A.sliceForm 2).eval (A.contract01 (1, 0) (1, 0)).2
            (-(A.contract01 (1, 0) (1, 0)).1) := by
    rw [← eval_sliceForm_zero_mul_one]
    simpa only [eval_one_zero] using mul_pos ha0 ha1
  set f := A.sliceForm 2
  set x := (A.contract01 (1, 0) (1, 0)).2
  set y := -(A.contract01 (1, 0) (1, 0)).1
  have hD_pos : (0 : ℤ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hdisc_eq : f.b ^ 2 - 4 * f.a * f.c = -(D : ℤ) := by
    rw [← hD2, f.discrim_def]
    rfl
  have hident : 4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 + D * y ^ 2 := by
    rw [eval_def]
    linear_combination -y ^ 2 * hdisc_eq
  have hnonneg : 0 ≤ 4 * f.a * f.eval x y := by
    rw [hident]
    positivity
  by_contra! ha2_le
  rcases ha2_le.eq_or_lt with ha2_zero | ha2_neg
  · rw [ha2_zero] at hdisc_eq
    nlinarith [sq_nonneg f.b]
  · nlinarith

private lemma slicePair_zero_fst_actDir_one_two (γ₁ γ₂ : SL(2, ℤ)) (A : BhargavaCube ℤ) :
    (((A.actDir 2 γ₂).actDir 1 γ₁).slicePair 0).1 =
      (γ₁⁻¹.transpose : Matrix (Fin 2) (Fin 2) ℤ) * (A.slicePair 0).1 *
        ((γ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext j k
  rw [SpecialLinearGroup.coe_transpose]
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, slicePair_zero, of_apply, actDir_one_apply,
      actDir_two_apply, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      transpose_apply, Fin.sum_univ_two, cons_val_zero, cons_val_one, ↓reduceIte,
      one_ne_zero] <;>
    ring

/-- Reduction of primitive integral Bhargava cubes to canonical Dirichlet united shape: if
`A.sliceForm 0` and `A.sliceForm 1` lie in `posDef D` (so `A.sliceForm 2 ∈ posDef D` as well) and
`A.sliceForm 1` is primitive, then some `g ∈ SL(2, ℤ)³` transforms `A` into
`unitedCube a₁ a₂ B C` with `0 < a₁` and `0 < a₂`. -/
theorem exists_smul_eq_unitedCube {D : ℕ} [NeZero D] {A : BhargavaCube ℤ}
    (h0 : A.sliceForm 0 ∈ posDef D) (h1 : A.sliceForm 1 ∈ posDef D)
    (hp1 : (A.sliceForm 1).IsPrimitive) :
    ∃ (g : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ)) (a₁ a₂ B C : ℤ),
      0 < a₁ ∧ 0 < a₂ ∧ g • A = unitedCube a₁ a₂ B C := by
  have h2 : A.sliceForm 2 ∈ posDef D := sliceForm_two_mem_posDef h0 h1
  let U : Matrix (Fin 2) (Fin 2) ℤ := (A.slicePair 0).1
  let W : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
  have hW_det : W.det = -1 := by decide
  have ha0_pos : 0 < (A.sliceForm 0).a := (mem_posDef.mp h0).2
  have hU_det : -U.det = (A.sliceForm 0).a := by simp [U, sliceForm_def]
  have hUW_pos : 0 < (U * W).det := by
    rw [det_mul, hW_det]
    linarith
  obtain ⟨L, R', d, hd_pos, hd_dvd, hsnf⟩ := (U * W).exists_smith_normal_form_of_det_pos hUW_pos
  have hc_pos : 0 < d 0 := hd_pos 0
  have ha₁_pos : 0 < d 1 := hd_pos 1
  have hc_dvd_a₁ : d 0 ∣ d 1 := hd_dvd (Fin.zero_le 1)
  let WRW : SL(2, ℤ) :=
    ⟨W * (R' : Matrix (Fin 2) (Fin 2) ℤ) * W, by
      rw [det_mul, det_mul, hW_det, R'.prop]
      norm_num⟩
  let L₁ : SL(2, ℤ) := ModularGroup.S * L
  let R₁ : SL(2, ℤ) := WRW * ModularGroup.S
  have hL₁_U_R₁ :
      (L₁ : Matrix (Fin 2) (Fin 2) ℤ) * U * (R₁ : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.of ![![0, d 1], ![d 0, 0]] := by
    have hUWRW :
        (L : Matrix (Fin 2) (Fin 2) ℤ) * U * (WRW : Matrix (Fin 2) (Fin 2) ℤ) =
          Matrix.diagonal d * W := by
      calc
        (L : Matrix (Fin 2) (Fin 2) ℤ) * U * (W * (R' : Matrix (Fin 2) (Fin 2) ℤ) * W)
            = ((L : Matrix (Fin 2) (Fin 2) ℤ) * (U * W) * (R' : Matrix (Fin 2) (Fin 2) ℤ)) * W := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d * W := by rw [hsnf]
    have hL₁R₁ :
        (L₁ : Matrix (Fin 2) (Fin 2) ℤ) * U * (R₁ : Matrix (Fin 2) (Fin 2) ℤ) =
          (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (Matrix.diagonal d * W) *
            (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) := by
      simp only [L₁, R₁, SpecialLinearGroup.coe_mul]
      calc
        (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (L : Matrix (Fin 2) (Fin 2) ℤ) * U *
            ((WRW : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ))
            = (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *
                ((L : Matrix (Fin 2) (Fin 2) ℤ) * U * (WRW : Matrix (Fin 2) (Fin 2) ℤ)) *
                (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) := by
                  simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUWRW]
    rw [hL₁R₁]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_S, W, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  let γ₁ : SL(2, ℤ) := L₁⁻¹.transpose
  let γ₂ : SL(2, ℤ) := R₁⁻¹
  let A' : BhargavaCube ℤ := ((1 : SL(2, ℤ)), γ₁, γ₂) • A
  have hγ₁_inv_trans : (γ₁⁻¹.transpose : Matrix (Fin 2) (Fin 2) ℤ) = L₁ := by
    have hcoe : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) =
        ((L₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ :=
      SpecialLinearGroup.coe_transpose L₁⁻¹
    ext i j
    rw [SpecialLinearGroup.coe_transpose, transpose_apply, SpecialLinearGroup.SL2_inv_expl]
    fin_cases i <;> fin_cases j <;>
      simp [hcoe, SpecialLinearGroup.SL2_inv_expl, Matrix.transpose]
  have hA'_U : (A'.slicePair 0).1 = Matrix.of ![![0, d 1], ![d 0, 0]] := by
    have hstep : A' = (A.actDir 2 γ₂).actDir 1 γ₁ := by simp [A', smul_eq_actDir]
    rw [hstep, slicePair_zero_fst_actDir_one_two, hγ₁_inv_trans]
    simp only [γ₂, inv_inv]
    exact hL₁_U_R₁
  have hA'000 : A' 0 0 0 = 0 := by simpa using congrFun (congrFun hA'_U 0) 0
  have hA'001 : A' 0 0 1 = d 1 := by simpa using congrFun (congrFun hA'_U 0) 1
  have hA'010 : A' 0 1 0 = d 0 := by simpa using congrFun (congrFun hA'_U 1) 0
  have hA'011 : A' 0 1 1 = 0 := by simpa using congrFun (congrFun hA'_U 1) 1
  have hpA'1 : (A'.sliceForm 1).IsPrimitive := by
    simpa [A'] using (isPrimitive_smul_iff (A.sliceForm 1) γ₁).mpr hp1
  have hd0_one : d 0 = 1 := by
    obtain ⟨m, hm⟩ := hc_dvd_a₁
    have hdvd_a : (d 0).natAbs ∣ (A'.sliceForm 1).content := by
      rw [dvd_content_iff, Int.natCast_natAbs, abs_of_pos hc_pos]
      refine ⟨⟨m * A' 1 0 0, ?_⟩, ⟨m * A' 1 1 0 - A' 1 0 1, ?_⟩, ⟨-A' 1 1 1, ?_⟩⟩
      · simp [sliceForm_def, det_fin_two, hA'000, hA'001, hm]; ring
      · simp [sliceForm_def, hA'000, hA'001, hA'010, hA'011, hm]; ring
      · simp [sliceForm_def, det_fin_two, hA'010, hA'011]
    rw [(isPrimitive_iff _).mp hpA'1] at hdvd_a
    have hnat : (d 0).natAbs = 1 := Nat.dvd_one.mp hdvd_a
    omega
  rw [hd0_one] at hA'010
  let γ₀ : SL(2, ℤ) := ⟨Matrix.of ![![1, A' 1 1 0], ![0, 1]], by simp [det_fin_two]⟩
  let g_tot : SL(2, ℤ) × SL(2, ℤ) × SL(2, ℤ) := (γ₀, 1, 1) * (1, γ₁, γ₂)
  have hg_eq :
      g_tot • A = unitedCube (d 1) (A' 1 0 0) (A' 1 0 1 - d 1 * A' 1 1 0) (-A' 1 1 1) := by
    change ((γ₀, (1 : SL(2, ℤ)), (1 : SL(2, ℤ))) * (1, γ₁, γ₂)) • A = _
    rw [mul_smul]
    change (γ₀, (1 : SL(2, ℤ)), (1 : SL(2, ℤ))) • A' = _
    rw [smul_eq_actDir, actDir_one, actDir_one]
    refine BhargavaCube.ext fun i j k ↦ ?_
    rw [actDir_zero_apply, unitedCube_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [γ₀, hA'000, hA'001, hA'010, hA'011, sub_eq_add_neg, add_comm, mul_comm]
  have ha₂_pos : 0 < A' 1 0 0 := by
    have hmem2 : (g_tot • A).sliceForm 2 ∈ posDef D := by
      rw [sliceForm_two_smul]
      exact (posDef D).smul_mem g_tot.2.2 h2
    have ha_eq : ((g_tot • A).sliceForm 2).a = A' 1 0 0 := by
      rw [hg_eq, sliceForm_two_unitedCube]
    exact ha_eq ▸ (mem_posDef.mp hmem2).2
  exact ⟨g_tot, d 1, A' 1 0 0, A' 1 0 1 - d 1 * A' 1 1 0, -A' 1 1 1, ha₁_pos, ha₂_pos, hg_eq⟩

section CubeLaw

variable {D : ℕ} [NeZero D] [Fact ((-D : ℤ) % 4 = 0 ∨ (-D : ℤ) % 4 = 1)]

/-- Soundness of Bhargava's cube law: if all three slice forms of an integral cube `A` are
primitive positive definite of discriminant `-D`, then the product of their proper equivalence
classes in `PosDefProperClass D` equals `1`. -/
theorem cube_law_mul_eq_one {A : BhargavaCube ℤ}
    (h₀ : A.sliceForm 0 ∈ posDef D ⊓ primitiveForms (-D))
    (h₁ : A.sliceForm 1 ∈ posDef D ⊓ primitiveForms (-D))
    (h₂ : A.sliceForm 2 ∈ posDef D ⊓ primitiveForms (-D)) :
    (Quotient.mk _ ⟨A.sliceForm 0, h₀⟩ : PosDefProperClass D) *
        Quotient.mk _ ⟨A.sliceForm 1, h₁⟩ *
        Quotient.mk _ ⟨A.sliceForm 2, h₂⟩ = 1 := by
  obtain ⟨g, a₁, a₂, B, C, -, -, hg⟩ :=
    exists_smul_eq_unitedCube h₀.1 h₁.1 ((mem_posDef_inf_primitiveForms D).mp h₁).2.2
  let f₀ : ↥(posDef D ⊓ primitiveForms (-D)) := ⟨A.sliceForm 0, h₀⟩
  let f₁ : ↥(posDef D ⊓ primitiveForms (-D)) := ⟨A.sliceForm 1, h₁⟩
  let f₂ : ↥(posDef D ⊓ primitiveForms (-D)) := ⟨A.sliceForm 2, h₂⟩
  have hf₀' : ((g.1 • f₀ : ↥(posDef D ⊓ primitiveForms (-D))) : BinaryQuadraticForm ℤ) =
      ⟨a₁, B, a₂ * C⟩ := by
    change g.1 • A.sliceForm 0 = _
    rw [← sliceForm_zero_smul, hg, sliceForm_zero_unitedCube]
  have hf₁' : ((g.2.1 • f₁ : ↥(posDef D ⊓ primitiveForms (-D))) : BinaryQuadraticForm ℤ) =
      ⟨a₁ * a₂, -B, C⟩ := by
    change g.2.1 • A.sliceForm 1 = _
    rw [← sliceForm_one_smul, hg, sliceForm_one_unitedCube]
  have hf₂' : ((g.2.2 • f₂ : ↥(posDef D ⊓ primitiveForms (-D))) : BinaryQuadraticForm ℤ) =
      ⟨a₂, B, a₁ * C⟩ := by
    change g.2.2 • A.sliceForm 2 = _
    rw [← sliceForm_two_smul, hg, sliceForm_two_unitedCube]
  let h_comp : ↥(posDef D ⊓ primitiveForms (-D)) :=
    ⟨((g.2.1 • f₁ : ↥(posDef D ⊓ primitiveForms (-D))) : BinaryQuadraticForm ℤ).reflected,
      reflected_mem_posDef_inf_primitiveForms_iff.mpr (g.2.1 • f₁).2⟩
  have hh_comp : (h_comp : BinaryQuadraticForm ℤ) = ⟨a₁ * a₂, B, C⟩ := by
    change ((g.2.1 • f₁ : ↥(posDef D ⊓ primitiveForms (-D))) : BinaryQuadraticForm ℤ).reflected = _
    rw [hf₁']
    ext <;> simp
  have hq₀ : (Quotient.mk _ f₀ : PosDefProperClass D) = Quotient.mk _ (g.1 • f₀) :=
    orbitRel.Quotient.quotient_smul_eq.symm
  have hq₁ : (Quotient.mk _ f₁ : PosDefProperClass D) = Quotient.mk _ (g.2.1 • f₁) :=
    orbitRel.Quotient.quotient_smul_eq.symm
  have hq₂ : (Quotient.mk _ f₂ : PosDefProperClass D) = Quotient.mk _ (g.2.2 • f₂) :=
    orbitRel.Quotient.quotient_smul_eq.symm
  have hmul₀₂ :
      (Quotient.mk _ (g.1 • f₀) : PosDefProperClass D) * Quotient.mk _ (g.2.2 • f₂) =
        Quotient.mk _ h_comp := by
    apply (posDefProperClassMulEquivPic D).injective
    rw [map_mul, posDefProperClassMulEquivPic_apply, posDefProperClassMulEquivPic_apply,
      posDefProperClassMulEquivPic_apply]
    exact posDefProperClassToPic_mk_mul_of_united D Fact.out hf₀' hf₂' hh_comp
  have hinv₁ :
      (Quotient.mk _ h_comp : PosDefProperClass D)⁻¹ = Quotient.mk _ (g.2.1 • f₁) := by
    rw [inv_posDefProperClass_eq, reflectedClass_mk]
    congr 1
    exact Subtype.ext (reflected_reflected _)
  rw [hq₀, hq₁, hq₂, mul_right_comm, hmul₀₂, ← hinv₁, mul_inv_cancel]

/-- Strong representative-level completeness of Bhargava's cube law: for any three primitive
positive definite forms `f₀, f₁, f₂` of discriminant `-D` whose proper classes multiply to `1` in
`PosDefProperClass D`, there exists an integral Bhargava cube `A` of hyperdeterminant `-D` whose
three slice forms equal `f₀`, `f₁`, and `f₂` on the nose. -/
theorem exists_bhargavaCube_eq_sliceForm_of_mul_eq_one
    (f₀ f₁ f₂ : ↥(posDef D ⊓ primitiveForms (-D)))
    (hmul : (Quotient.mk _ f₀ : PosDefProperClass D) *
        Quotient.mk _ f₁ * Quotient.mk _ f₂ = 1) :
    ∃ A : BhargavaCube ℤ, A.hyperdet = -D ∧
      A.sliceForm 0 = f₀.1 ∧ A.sliceForm 1 = f₁.1 ∧ A.sliceForm 2 = f₂.1 := by
  obtain ⟨a₁, a₂, B, C, f₀', f₂', h_comp, hq₀, hq₂, hf₀', hf₂', hh_comp, hpic⟩ :=
    exists_posDefProperClassToPic_mul_posDefProperClassToPic_eq D Fact.out
      (Quotient.mk _ f₀) (Quotient.mk _ f₂)
  have hmul₀₂ :
      (Quotient.mk _ f₀ : PosDefProperClass D) * Quotient.mk _ f₂ = Quotient.mk _ h_comp := by
    apply (posDefProperClassMulEquivPic D).injective
    rw [map_mul, posDefProperClassMulEquivPic_apply, posDefProperClassMulEquivPic_apply,
      posDefProperClassMulEquivPic_apply]
    exact hpic
  let h_ref : ↥(posDef D ⊓ primitiveForms (-D)) :=
    ⟨(h_comp : BinaryQuadraticForm ℤ).reflected,
      reflected_mem_posDef_inf_primitiveForms_iff.mpr h_comp.2⟩
  have hh_ref : (h_ref : BinaryQuadraticForm ℤ) = ⟨a₁ * a₂, -B, C⟩ := by
    change (h_comp : BinaryQuadraticForm ℤ).reflected = _
    rw [hh_comp]
    ext <;> simp
  have hq₁ : (Quotient.mk _ h_ref : PosDefProperClass D) = Quotient.mk _ f₁ := by
    have hinv : (Quotient.mk _ h_comp : PosDefProperClass D)⁻¹ = Quotient.mk _ h_ref := by
      rw [inv_posDefProperClass_eq, reflectedClass_mk]
    have h₁_eq : (Quotient.mk _ f₁ : PosDefProperClass D) =
        (Quotient.mk _ f₀ * Quotient.mk _ f₂)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← mul_assoc, mul_comm (Quotient.mk _ f₁) (Quotient.mk _ f₀)]
      exact hmul
    rw [h₁_eq, hmul₀₂, hinv]
  obtain ⟨γ₀, hγ₀⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hq₀))
  obtain ⟨γ₁, hγ₁⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hq₁))
  obtain ⟨γ₂, hγ₂⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hq₂))
  let A₀ : BhargavaCube ℤ := unitedCube a₁ a₂ B C
  let A : BhargavaCube ℤ := (γ₀⁻¹, γ₁⁻¹, γ₂⁻¹) • A₀
  have hγ₀_val : γ₀ • f₀.1 = ⟨a₁, B, a₂ * C⟩ :=
    (SubMulAction.val_smul γ₀ f₀).symm.trans ((congrArg Subtype.val hγ₀).trans hf₀')
  have hγ₁_val : γ₁ • f₁.1 = ⟨a₁ * a₂, -B, C⟩ :=
    (SubMulAction.val_smul γ₁ f₁).symm.trans ((congrArg Subtype.val hγ₁).trans hh_ref)
  have hγ₂_val : γ₂ • f₂.1 = ⟨a₂, B, a₁ * C⟩ :=
    (SubMulAction.val_smul γ₂ f₂).symm.trans ((congrArg Subtype.val hγ₂).trans hf₂')
  have hs0 : A.sliceForm 0 = f₀.1 := by simp [A, A₀, ← hγ₀_val]
  have hs1 : A.sliceForm 1 = f₁.1 := by simp [A, A₀, ← hγ₁_val]
  have hs2 : A.sliceForm 2 = f₂.1 := by simp [A, A₀, ← hγ₂_val]
  refine ⟨A, ?_, hs0, hs1, hs2⟩
  rw [← discrim_sliceForm_eq_hyperdet 0, hs0]
  exact ((mem_posDef_inf_primitiveForms D).mp f₀.2).1

/-- Completeness of Bhargava's cube law on proper form classes: for any `c₀, c₁, c₂` in
`PosDefProperClass D` satisfying `c₀ * c₁ * c₂ = 1`, there exists an integral Bhargava cube `A` of
hyperdeterminant `-D` whose three slice forms lie in `posDef D ⊓ primitiveForms (-D)` and represent
`c₀`, `c₁`, and `c₂`. -/
theorem exists_bhargavaCube_of_mul_eq_one {c₀ c₁ c₂ : PosDefProperClass D}
    (hmul : c₀ * c₁ * c₂ = 1) :
    ∃ (A : BhargavaCube ℤ)
      (h₀ : A.sliceForm 0 ∈ posDef D ⊓ primitiveForms (-D))
      (h₁ : A.sliceForm 1 ∈ posDef D ⊓ primitiveForms (-D))
      (h₂ : A.sliceForm 2 ∈ posDef D ⊓ primitiveForms (-D)),
      A.hyperdet = -D ∧
        Quotient.mk _ ⟨A.sliceForm 0, h₀⟩ = c₀ ∧
        Quotient.mk _ ⟨A.sliceForm 1, h₁⟩ = c₁ ∧
        Quotient.mk _ ⟨A.sliceForm 2, h₂⟩ = c₂ := by
  induction c₀ using Quotient.inductionOn with | h f₀ => ?_
  induction c₁ using Quotient.inductionOn with | h f₁ => ?_
  induction c₂ using Quotient.inductionOn with | h f₂ => ?_
  obtain ⟨A, hdet, hs0, hs1, hs2⟩ := exists_bhargavaCube_eq_sliceForm_of_mul_eq_one f₀ f₁ f₂ hmul
  refine ⟨A, hs0 ▸ f₀.2, hs1 ▸ f₁.2, hs2 ▸ f₂.2, hdet, ?_, ?_, ?_⟩
  · exact congrArg (Quotient.mk _) (Subtype.ext hs0)
  · exact congrArg (Quotient.mk _) (Subtype.ext hs1)
  · exact congrArg (Quotient.mk _) (Subtype.ext hs2)

end CubeLaw

/-! ### Concrete `[Nontrivial]` witnesses -/

/-- `-(23 : ℤ) ≡ 1 (mod 4)` as a `Fact` instance for `PosDefProperClass 23`. -/
scoped instance instFactModFourNegTwentyThree :
    Fact ((-(23 : ℕ) : ℤ) % 4 = 0 ∨ (-(23 : ℕ) : ℤ) % 4 = 1) :=
  ⟨Or.inr (by decide)⟩

/-- Concrete nontrivial primitive cube witness at discriminant `-23`: the cube
`unitedCube 2 3 1 1` has hyperdeterminant `-23`, all three slice forms primitive positive definite
(`⟨2, 1, 3⟩`, `⟨6, -1, 1⟩`, `⟨3, 1, 2⟩`), and proper classes multiplying to `1` in the nontrivial
order-`3` class group `PosDefProperClass 23`. -/
theorem unitedCube_twenty_three_witness :
    let A : BhargavaCube ℤ := unitedCube 2 3 1 1
    A.hyperdet = -23 ∧
      (∃ h₀ : A.sliceForm 0 ∈ posDef 23 ⊓ primitiveForms (-(23 : ℕ)),
       ∃ h₁ : A.sliceForm 1 ∈ posDef 23 ⊓ primitiveForms (-(23 : ℕ)),
       ∃ h₂ : A.sliceForm 2 ∈ posDef 23 ⊓ primitiveForms (-(23 : ℕ)),
        (Quotient.mk _ ⟨A.sliceForm 0, h₀⟩ : PosDefProperClass 23) ≠ 1 ∧
        (Quotient.mk _ ⟨A.sliceForm 0, h₀⟩ : PosDefProperClass 23) *
          Quotient.mk _ ⟨A.sliceForm 1, h₁⟩ *
          Quotient.mk _ ⟨A.sliceForm 2, h₂⟩ = 1) := by
  intro A
  have hdet : A.hyperdet = -23 := by simp [A]
  have h₀ : A.sliceForm 0 ∈ posDef 23 ⊓ primitiveForms (-(23 : ℕ)) := by
    rw [mem_posDef_inf_primitiveForms, discrim_sliceForm_eq_hyperdet, hdet]
    refine ⟨by norm_num, by simp [A], ?_⟩
    simpa [A] using isPrimitive_of_linearCombination_eq_one ⟨2, 1, 3⟩ 1 (-1) 0 (by norm_num)
  have h₁ : A.sliceForm 1 ∈ posDef 23 ⊓ primitiveForms (-(23 : ℕ)) := by
    rw [mem_posDef_inf_primitiveForms, discrim_sliceForm_eq_hyperdet, hdet]
    refine ⟨by norm_num, by simp [A], ?_⟩
    simpa [A] using isPrimitive_of_linearCombination_eq_one ⟨6, -1, 1⟩ 0 0 1 (by norm_num)
  have h₂ : A.sliceForm 2 ∈ posDef 23 ⊓ primitiveForms (-(23 : ℕ)) := by
    rw [mem_posDef_inf_primitiveForms, discrim_sliceForm_eq_hyperdet, hdet]
    refine ⟨by norm_num, by simp [A], ?_⟩
    simpa [A] using isPrimitive_of_linearCombination_eq_one ⟨3, 1, 2⟩ 0 (-1) 1 (by norm_num)
  refine ⟨hdet, h₀, h₁, h₂, ?_, cube_law_mul_eq_one h₀ h₁ h₂⟩
  rw [one_posDefProperClass_eq]
  intro heq
  have hred₀ : IsReducedForm (A.sliceForm 0) := by
    simp [A, isReducedForm_iff]
  have hred_prin : IsReducedForm (principalForm (-(23 : ℕ))) := by
    have hp : principalForm (-(23 : ℕ)) = ⟨1, 1, 6⟩ := by ext <;> simp
    rw [hp]
    simp [isReducedForm_iff]
  have hquot :
      (Quotient.mk'' ⟨A.sliceForm 0, h₀.1⟩ : orbitRel.Quotient SL(2, ℤ) (posDef 23)) =
        Quotient.mk'' ⟨principalForm (-(23 : ℕ)), (principalForm_mem_posDef_inf_primitiveForms 23
          instFactModFourNegTwentyThree.out).1⟩ := by
    obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact heq))
    have hval : γ • principalForm (-(23 : ℕ)) = A.sliceForm 0 :=
      (SubMulAction.val_smul γ
        (⟨principalForm (-(23 : ℕ)),
          principalForm_mem_posDef_inf_primitiveForms 23 instFactModFourNegTwentyThree.out⟩ :
          ↥(posDef 23 ⊓ primitiveForms (-(23 : ℕ))))).symm.trans (congrArg Subtype.val hγ)
    exact Quotient.sound' ⟨γ, Subtype.ext hval⟩
  have hinj := congrArg (fun x : posDef 23 ↦ x.1.a)
    (orbit_mk_injOn_isReducedForm hred₀ hred_prin hquot)
  simp [A] at hinj

/-- Concrete non-primitive integral cube witness: `ofOctuple 0 2 2 0 1 0 0 (-2)` has entry `1`
(so its eight entries are coprime) and positive definite slice forms of discriminant `-32`, yet
none of its three slice forms is primitive. -/
theorem exists_coprime_entries_not_isPrimitive_sliceForm :
    ∃ A : BhargavaCube ℤ, A 1 0 0 = 1 ∧ A.hyperdet = -32 ∧
      (∀ d : Fin 3, A.sliceForm d ∈ posDef 32) ∧
      (∀ d : Fin 3, ¬ (A.sliceForm d).IsPrimitive) := by
  refine ⟨ofOctuple 0 2 2 0 1 0 0 (-2), by simp, ?_, ?_, ?_⟩
  · simp [hyperdet_def]
  · intro d
    fin_cases d <;>
      (rw [mem_posDef, discrim_sliceForm_eq_hyperdet]
       simp [hyperdet_def, sliceForm_def, det_fin_two])
  · intro d
    fin_cases d <;>
      (rw [isPrimitive_iff, content_def]
       simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sliceForm_def,
         slicePair_zero, slicePair_one, slicePair_two, ofMatrixPair_a, ofMatrixPair_b,
         ofMatrixPair_c, det_fin_two, of_apply, ofOctuple_zero_zero_zero,
         ofOctuple_zero_zero_one, ofOctuple_zero_one_zero, ofOctuple_zero_one_one,
         ofOctuple_one_zero_zero, ofOctuple_one_zero_one, ofOctuple_one_one_zero,
         ofOctuple_one_one_one]
       decide)

end Int

end BhargavaCube

end TauCeti
