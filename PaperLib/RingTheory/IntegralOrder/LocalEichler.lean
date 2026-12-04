module

public import PaperLib.RingTheory.IntegralOrder.Matrix
public import Mathlib.Data.Sym.Sym2
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Local Eichler Orders in `M₂(ℚ_[p])`

Local classification of Eichler `ℤ_[p]`-orders in `M₂(ℚ_[p])` (`[Fact p.Prime]`):
`localUpperEichlerOrder p n` (`B_0(p^n ℤ_[p])`), maximal `ℤ_[p]`-orders via stabilized lattices
(`isMaximalOrder_iff_exists_eq_conj_matrixOrder`), Theorem Eo (`[Voi21, p.372]`), and witnesses.
All results in this module are proved under standard Lean axioms.

## Main declarations

- `IntegralOrder.localUpperEichlerOrder`, `IntegralOrder.localUpperEichlerOrder_def`,
  `IntegralOrder.mem_localUpperEichlerOrder_iff`,
  `IntegralOrder.mem_localUpperEichlerOrder_iff_norm`, `IntegralOrder.localUpperEichlerOrder_zero`,
  `IntegralOrder.localUpperEichlerOrder_eq_inf`,
  `IntegralOrder.isEichlerOrder_localUpperEichlerOrder`,
  `IntegralOrder.localUpperEichlerOrder_isOrder`,
  `IntegralOrder.localUpperEichlerOrder_zero_isMaximalOrder`,
  `IntegralOrder.not_isMaximalOrder_localUpperEichlerOrder_of_pos`: local upper congruence
  Eichler orders `B_0(p^n ℤ_[p])`, norm characterization, and maximality at level `n = 0`.
- `IntegralOrder.traceZeroSubmodule`, `IntegralOrder.mem_traceZeroSubmodule_iff`,
  `IntegralOrder.localUpperEichlerOrderTraceZero`,
  `IntegralOrder.mem_localUpperEichlerOrderTraceZero_iff`,
  `IntegralOrder.localUpperEichlerOrderTraceZeroBasis`,
  `IntegralOrder.coe_localUpperEichlerOrderTraceZeroBasis_zero`,
  `IntegralOrder.coe_localUpperEichlerOrderTraceZeroBasis_one`,
  `IntegralOrder.coe_localUpperEichlerOrderTraceZeroBasis_two`,
  `IntegralOrder.det_localUpperEichlerOrderTraceZero_eq`: trace-zero quadratic lattice of
  `B_0(p^n ℤ_[p])` and its ternary determinant form.
- `IntegralOrder.standardPadicLattice`, `IntegralOrder.mem_standardPadicLattice_iff`,
  `IntegralOrder.isLattice_standardPadicLattice`, `IntegralOrder.standardPadicLatticeEquiv`,
  `IntegralOrder.standardPadicLatticeEquiv_apply`,
  `IntegralOrder.standardPadicLatticeEquiv_symm_apply`,
  `IntegralOrder.exists_isLattice_stabilized_of_isOrder`,
  `IntegralOrder.isLattice_eq_map_standardPadicLattice`,
  `IntegralOrder.exists_le_conj_matrixOrder_of_isOrder`,
  `IntegralOrder.isMaximalOrder_iff_exists_eq_conj_matrixOrder`: standard lattice `ℤ_[p]^2`,
  canonical `ℤ_[p]`-linear equivalence to `Fin 2 → ℤ_[p]`, and classification of maximal orders.
- `IntegralOrder.stepMaximalOrder`, `IntegralOrder.stepMaximalOrder_def`,
  `IntegralOrder.stepMaximalOrder_isMaximalOrder`, `IntegralOrder.stepMaximalOrder_zero`,
  `IntegralOrder.localUpperEichlerOrder_eq_inf_stepMaximalOrder`,
  `IntegralOrder.stepMaximalOrder_injective`,
  `IntegralOrder.localUpperEichlerOrder_le_stepMaximalOrder_iff`,
  `IntegralOrder.isMaximalOrder_and_localUpperEichlerOrder_le_iff`,
  `IntegralOrder.localUpperEichlerOrder_eq_inf_maximal_iff`,
  `IntegralOrder.eq_of_map_conjAlgEquiv_localUpperEichlerOrder_eq`,
  `IntegralOrder.tfae_isEichlerOrder_matrix_two_padicInt`: maximal overorders of
  `localUpperEichlerOrder p n`, endpoint rigidity, and Theorem Eo.
- `IntegralOrder.scalarPlusPrimeMatrixOrder`, `IntegralOrder.mem_scalarPlusPrimeMatrixOrder_iff`,
  `IntegralOrder.scalarPlusPrimeMatrixOrder_isOrder`,
  `IntegralOrder.not_isEichlerOrder_scalarPlusPrimeMatrixOrder`,
  `IntegralOrder.localUpperEichlerOrder_two_zero_isMaximalOrder`,
  `IntegralOrder.localUpperEichlerOrder_two_one_isEichlerOrder_and_not_isMaximalOrder`,
  `IntegralOrder.scalarPlusPrimeMatrixOrder_two_isOrder_and_not_isEichlerOrder`: concrete `2`-adic
  separation witnesses.

## Source correspondence

- J. Voight, *Quaternion Algebras*, GTM 288, Springer, 2021 (`[Voi21]`), p. 372 (Theorem Eo).
-/

public section

open Module Submodule

open scoped Matrix Pointwise

namespace IntegralOrder

open TauCeti.IntegralOrder
open PaperLib.IntegralOrder

local notation "M₂(" R ")" => Matrix (Fin 2) (Fin 2) R

private lemma p_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

private lemma p_padic_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

private lemma padicInt_smul_padic {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) (x : ℚ_[p]) :
    z • x = (z : ℚ_[p]) * x := rfl

private lemma mem_range_padicInt_iff_norm_le_one {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    x ∈ (algebraMap ℤ_[p] ℚ_[p]).range ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.norm_le_one,
   fun hx ↦ ⟨Padic.lift x hx, PadicInt.coe_lift hx⟩⟩

private lemma map_conj_inf {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (u : Aˣ)
    (O₁ O₂ : Subalgebra R A) : (O₁ ⊓ O₂).map (PaperLib.Units.conjAlgEquiv R u).toAlgHom =
      O₁.map (PaperLib.Units.conjAlgEquiv R u).toAlgHom ⊓
        O₂.map (PaperLib.Units.conjAlgEquiv R u).toAlgHom := by
  refine le_antisymm (le_inf (Subalgebra.map_mono inf_le_left)
    (Subalgebra.map_mono inf_le_right)) fun y ⟨⟨x₁, hx₁, h1⟩, ⟨_, hx₂, h2⟩⟩ ↦
      ⟨x₁, ⟨hx₁, ((PaperLib.Units.conjAlgEquiv R u).injective (h1.trans h2.symm)) ▸ hx₂⟩, h1⟩

private lemma map_conj_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (u v : Aˣ)
    (O : Subalgebra R A) : O.map (PaperLib.Units.conjAlgEquiv R (u * v)).toAlgHom =
      (O.map (PaperLib.Units.conjAlgEquiv R v).toAlgHom).map
        (PaperLib.Units.conjAlgEquiv R u).toAlgHom := by
  ext x
  exact ⟨fun ⟨y, hy, h⟩ ↦
      ⟨_, ⟨y, hy, rfl⟩, by simpa [PaperLib.Units.conjAlgEquiv_mul] using h⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, by simpa [PaperLib.Units.conjAlgEquiv_mul] using h⟩⟩

private lemma map_conj_inv_self {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (u : Aˣ)
    (O : Subalgebra R A) :
    (O.map (PaperLib.Units.conjAlgEquiv R u).toAlgHom).map
      (PaperLib.Units.conjAlgEquiv R u⁻¹).toAlgHom = O := by
  rw [← map_conj_mul, inv_mul_cancel, PaperLib.Units.conjAlgEquiv_one]; simp

private lemma map_conj_self_inv {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (u : Aˣ)
    (O : Subalgebra R A) :
    (O.map (PaperLib.Units.conjAlgEquiv R u⁻¹).toAlgHom).map
      (PaperLib.Units.conjAlgEquiv R u).toAlgHom = O := by
  rw [← map_conj_mul, mul_inv_cancel, PaperLib.Units.conjAlgEquiv_one]; simp

private lemma map_conj_restrictScalars {p : ℕ} [Fact p.Prime] (u : M₂(ℚ_[p])ˣ)
    (O : Subalgebra ℤ_[p] M₂(ℚ_[p])) :
    O.map (((PaperLib.Units.conjAlgEquiv ℚ_[p] u).restrictScalars ℤ_[p]).toAlgHom) =
      O.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom := by
  ext x
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by simpa [PaperLib.Units.conjAlgEquiv_apply] using h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by simpa [PaperLib.Units.conjAlgEquiv_apply] using h⟩⟩

private noncomputable def mulVecLinearEquiv {p : ℕ} [Fact p.Prime] (u : M₂(ℚ_[p])ˣ) :
    (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) where
  toLinearMap := Matrix.mulVecLin (u : M₂(ℚ_[p]))
  invFun x := (↑u⁻¹ : M₂(ℚ_[p])) *ᵥ x
  left_inv x := by simp [Matrix.mulVec_mulVec]
  right_inv x := by simp [Matrix.mulVec_mulVec]

private lemma isLattice_map_mulVec {p : ℕ} [Fact p.Prime] (u : M₂(ℚ_[p])ˣ)
    (L : Submodule ℤ_[p] (Fin 2 → ℚ_[p])) [L.IsFullLattice ℚ_[p]] :
    (L.map ((Matrix.mulVecLin (u : M₂(ℚ_[p]))).restrictScalars ℤ_[p])).IsFullLattice ℚ_[p] :=
  (show L.map ((Matrix.mulVecLin (u : M₂(ℚ_[p]))).restrictScalars ℤ_[p]) =
      L.map ((mulVecLinearEquiv u).toLinearMap.restrictScalars ℤ_[p]) by
    ext x; simp [mulVecLinearEquiv]) ▸
    Submodule.isFullLattice_map L (mulVecLinearEquiv u).toLinearMap (mulVecLinearEquiv u).surjective

private lemma mem_conj_diag_iff {p : ℕ} [Fact p.Prime] {u : M₂(ℚ_[p])ˣ}
    {O : Subalgebra ℤ_[p] M₂(ℚ_[p])} {A : M₂(ℚ_[p])} :
    A ∈ O.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom ↔
      ((↑u⁻¹ : M₂(ℚ_[p])) * A * (u : M₂(ℚ_[p]))) ∈ O :=
  ⟨fun ⟨B, hB, hBA⟩ ↦
      by rw [← hBA]; simpa [PaperLib.Units.conjAlgEquiv_apply, mul_assoc] using hB,
   fun h ↦ ⟨_, h, by simp [PaperLib.Units.conjAlgEquiv_apply, mul_assoc]⟩⟩

/-! ### 1. Local upper Eichler orders and their trace-zero quadratic lattices -/

section LocalUpperEichler

variable (p : ℕ) [Fact p.Prime]

/-- The local upper congruence Eichler order `B_0(p^n ℤ_[p]) ⊆ M₂(ℚ_[p])` of level `p^n`. -/
noncomputable def localUpperEichlerOrder (n : ℕ) : Subalgebra ℤ_[p] M₂(ℚ_[p]) :=
  eichlerUpperOrder ℤ_[p] ℚ_[p] (Ideal.span {(p : ℤ_[p]) ^ n})

/-- Explicit definition of `IntegralOrder.localUpperEichlerOrder`. -/
theorem localUpperEichlerOrder_def (n : ℕ) :
    localUpperEichlerOrder p n =
      eichlerUpperOrder ℤ_[p] ℚ_[p] (Ideal.span {(p : ℤ_[p]) ^ n}) := by
  ext A
  simp [localUpperEichlerOrder]

variable {p}

/-- Entrywise membership in `localUpperEichlerOrder p n`. -/
@[simp, grind =]
theorem mem_localUpperEichlerOrder_iff {n : ℕ} {A : M₂(ℚ_[p])} :
    A ∈ localUpperEichlerOrder p n ↔
      A 0 0 ∈ (algebraMap ℤ_[p] ℚ_[p]).range ∧ A 0 1 ∈ (algebraMap ℤ_[p] ℚ_[p]).range ∧
      A 1 1 ∈ (algebraMap ℤ_[p] ℚ_[p]).range ∧
      ∃ z : ℤ_[p], A 1 0 = (p : ℚ_[p]) ^ n * algebraMap ℤ_[p] ℚ_[p] z := by
  rw [localUpperEichlerOrder_def, mem_eichlerUpperOrder_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, ha_eq⟩; obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 ha
    exact ⟨z, by simpa [PadicInt.algebraMap_apply, mul_comm] using ha_eq.symm⟩
  · rintro ⟨z, hz⟩; exact ⟨(p : ℤ_[p]) ^ n * z, Ideal.mem_span_singleton.2 ⟨z, rfl⟩,
      by simpa [PadicInt.algebraMap_apply] using hz.symm⟩

/-- Norm characterization of `localUpperEichlerOrder p n`. -/
theorem mem_localUpperEichlerOrder_iff_norm {n : ℕ} {A : M₂(ℚ_[p])} :
    A ∈ localUpperEichlerOrder p n ↔ ‖A 0 0‖ ≤ 1 ∧ ‖A 0 1‖ ≤ 1 ∧
      ‖A 1 1‖ ≤ 1 ∧ ‖A 1 0‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [mem_localUpperEichlerOrder_iff, mem_range_padicInt_iff_norm_le_one,
    mem_range_padicInt_iff_norm_le_one, mem_range_padicInt_iff_norm_le_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hnorm : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [norm_pow, Padic.norm_p, ← zpow_natCast, inv_zpow, zpow_neg]
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ hnorm ▸ (norm_mul _ _).trans_le
      (mul_le_of_le_one_right (by positivity) z.norm_le_one), fun h ↦ ?_⟩
  have hdiv : ‖A 1 0 / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
    rw [norm_div, hnorm]; exact (div_le_one (zpow_pos hpR _)).2 h
  exact ⟨Padic.lift _ hdiv, by
    rw [PadicInt.algebraMap_apply, PadicInt.coe_lift,
      mul_div_cancel₀ _ (pow_ne_zero n (p_padic_ne_zero p))]⟩

variable (p)

/-- At level `n = 0`, `localUpperEichlerOrder p 0 = matrixOrder ℤ_[p] ℚ_[p] (Fin 2)`. -/
@[simp] theorem localUpperEichlerOrder_zero :
    localUpperEichlerOrder p 0 = matrixOrder ℤ_[p] ℚ_[p] (Fin 2) := by
  simp [localUpperEichlerOrder_def]

/-- `localUpperEichlerOrder p n` as `matrixOrder ⊓ conj_{diag(1, p^n)}(matrixOrder)`. -/
theorem localUpperEichlerOrder_eq_inf (n : ℕ) :
    localUpperEichlerOrder p n = matrixOrder ℤ_[p] ℚ_[p] (Fin 2) ⊓
      (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] (diagOneElemUnit ℤ_[p] ℚ_[p]
          (pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))).toAlgHom := by
  rw [localUpperEichlerOrder_def, eichlerUpperOrder_span_singleton_eq_inf ℤ_[p] ℚ_[p]
    (pow_ne_zero n (p_ne_zero p)), map_conj_restrictScalars]

/-- Every `localUpperEichlerOrder p n` is an Eichler `ℤ_[p]`-order in `M₂(ℚ_[p])`. -/
theorem isEichlerOrder_localUpperEichlerOrder (n : ℕ) :
    IsEichlerOrder ℚ_[p] (localUpperEichlerOrder p n) :=
  isEichlerOrder_eichlerUpperOrder_span_singleton ℤ_[p] ℚ_[p] (pow_ne_zero n (p_ne_zero p))

/-- Every `localUpperEichlerOrder p n` is a `ℤ_[p]`-order in `M₂(ℚ_[p])`. -/
theorem localUpperEichlerOrder_isOrder (n : ℕ) : IsOrder ℚ_[p] (localUpperEichlerOrder p n) :=
  (isEichlerOrder_localUpperEichlerOrder p n).isOrder

/-- `localUpperEichlerOrder p 0` is a maximal `ℤ_[p]`-order in `M₂(ℚ_[p])`. -/
theorem localUpperEichlerOrder_zero_isMaximalOrder :
    IsMaximalOrder ℚ_[p] (localUpperEichlerOrder p 0) := by
  rw [localUpperEichlerOrder_zero]; exact matrixOrder_isMaximalOrder ℤ_[p] ℚ_[p] (Fin 2)

/-- For `n > 0`, `localUpperEichlerOrder p n` is not maximal in `M₂(ℚ_[p])`. -/
theorem not_isMaximalOrder_localUpperEichlerOrder_of_pos {n : ℕ} (hn : 0 < n) :
    ¬IsMaximalOrder ℚ_[p] (localUpperEichlerOrder p n) := by
  refine not_isMaximalOrder_eichlerUpperOrder_span_singleton ℤ_[p] ℚ_[p] fun hu ↦ ?_
  obtain ⟨c, hc⟩ := hu.dvd
  exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one ⟨(p : ℤ_[p]) ^ (n - 1) * c, by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, ← hc]⟩)

/-- The `ℤ_[p]`-submodule of trace-zero matrices in `M₂(ℚ_[p])`. -/
noncomputable def traceZeroSubmodule : Submodule ℤ_[p] M₂(ℚ_[p]) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℤ_[p] ℚ_[p])

/-- Underlying set characterization of `traceZeroSubmodule p`. -/
@[simp, grind =] theorem mem_traceZeroSubmodule_iff {A : M₂(ℚ_[p])} :
    A ∈ traceZeroSubmodule p ↔ A.trace = 0 := Iff.rfl

/-- The trace-zero `ℤ_[p]`-submodule `(localUpperEichlerOrder p n) ∩ traceZero`. -/
noncomputable def localUpperEichlerOrderTraceZero (n : ℕ) : Submodule ℤ_[p] M₂(ℚ_[p]) :=
  (localUpperEichlerOrder p n).toSubmodule ⊓ traceZeroSubmodule p

/-- Membership in `localUpperEichlerOrderTraceZero p n`. -/
@[simp, grind =] theorem mem_localUpperEichlerOrderTraceZero_iff {n : ℕ} {A : M₂(ℚ_[p])} :
    A ∈ localUpperEichlerOrderTraceZero p n ↔
      A ∈ localUpperEichlerOrder p n ∧ A.trace = 0 := Iff.rfl

/-- The canonical `ℤ_[p]`-basis `{diag(1, -1), e₀₁, p^n e₁₀}` of
`localUpperEichlerOrderTraceZero p n`. -/
noncomputable def localUpperEichlerOrderTraceZeroBasis (n : ℕ) :
    Module.Basis (Fin 3) ℤ_[p] (localUpperEichlerOrderTraceZero p n) := by
  let gen : Fin 3 → M₂(ℚ_[p]) :=
    ![Matrix.diagonal ![1, -1], Matrix.single 0 1 1, Matrix.single 1 0 ((p : ℚ_[p]) ^ n)]
  have hsmul (z : ℤ_[p]) (x : ℚ_[p]) : z • x = (z : ℚ_[p]) * x := rfl
  have hgen (i : Fin 3) : gen i ∈ localUpperEichlerOrderTraceZero p n := by
    fin_cases i <;> refine ⟨mem_localUpperEichlerOrder_iff.2 ?_, by simp [gen, Matrix.trace]⟩
    · exact ⟨⟨1, by simp [gen]⟩, ⟨0, by simp [gen]⟩, ⟨-1, by simp [gen]⟩, ⟨0, by simp [gen]⟩⟩
    · exact ⟨⟨0, by simp [gen]⟩, ⟨1, by simp [gen]⟩, ⟨0, by simp [gen]⟩, ⟨0, by simp [gen]⟩⟩
    · exact ⟨⟨0, by simp [gen]⟩, ⟨0, by simp [gen]⟩, ⟨0, by simp [gen]⟩, ⟨1, by simp [gen]⟩⟩
  refine Module.Basis.mk (v := fun i ↦ ⟨gen i, hgen i⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg i
    have hmat : (g 0 • gen 0 + g 1 • gen 1 + g 2 • gen 2 : M₂(ℚ_[p])) = 0 := by
      simpa [Fin.sum_univ_three] using congrArg Subtype.val hg
    have hp0 : (p : ℚ_[p]) ^ n ≠ 0 :=
      pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    fin_cases i
    · exact PadicInt.coe_inj.1 (by simpa [gen, hsmul] using congrArg (· 0 0) hmat)
    · exact PadicInt.coe_inj.1 (by simpa [gen, hsmul] using congrArg (· 0 1) hmat)
    · exact PadicInt.coe_inj.1
        ((mul_eq_zero.1 (by simpa [gen, hsmul] using congrArg (· 1 0) hmat)).resolve_right hp0)
  · rintro ⟨A, hA, htr⟩ -
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, _, ⟨c, hc⟩⟩ := mem_localUpperEichlerOrder_iff.1 hA
    have htr' : A 1 1 = -A 0 0 :=
      eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using htr)
    rw [show (⟨A, hA, htr⟩ : localUpperEichlerOrderTraceZero p n) =
        a • ⟨gen 0, hgen 0⟩ + b • ⟨gen 1, hgen 1⟩ + c • ⟨gen 2, hgen 2⟩ from Subtype.ext
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [gen, hsmul, ← ha, ← hb, hc, htr', mul_comm])]
    exact add_mem (add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
      (smul_mem _ _ (subset_span ⟨1, rfl⟩))) (smul_mem _ _ (subset_span ⟨2, rfl⟩))

@[simp, grind =] theorem coe_localUpperEichlerOrderTraceZeroBasis_zero (n : ℕ) :
    (localUpperEichlerOrderTraceZeroBasis p n 0 : M₂(ℚ_[p])) = Matrix.diagonal ![1, -1] := by
  simp [localUpperEichlerOrderTraceZeroBasis]

@[simp, grind =] theorem coe_localUpperEichlerOrderTraceZeroBasis_one (n : ℕ) :
    (localUpperEichlerOrderTraceZeroBasis p n 1 : M₂(ℚ_[p])) = Matrix.single 0 1 1 := by
  simp [localUpperEichlerOrderTraceZeroBasis]

@[simp, grind =] theorem coe_localUpperEichlerOrderTraceZeroBasis_two (n : ℕ) :
    (localUpperEichlerOrderTraceZeroBasis p n 2 : M₂(ℚ_[p])) =
      Matrix.single 1 0 ((p : ℚ_[p]) ^ n) := by simp [localUpperEichlerOrderTraceZeroBasis]

/-- Determinant quadratic form on `localUpperEichlerOrderTraceZero p n`:
`A.det = -(c 0)^2 - p^n * c 1 * c 2`. -/
theorem det_localUpperEichlerOrderTraceZero_eq (n : ℕ) {A : M₂(ℚ_[p])}
    (hA : A ∈ localUpperEichlerOrderTraceZero p n) :
    let c := (localUpperEichlerOrderTraceZeroBasis p n).repr ⟨A, hA⟩
    A.det = -((c 0 : ℚ_[p]) ^ 2) - (p : ℚ_[p]) ^ n * (c 1 : ℚ_[p]) * (c 2 : ℚ_[p]) := by
  dsimp only; set b := localUpperEichlerOrderTraceZeroBasis p n; set c := b.repr ⟨A, hA⟩
  have hsum : A = c 0 • (b 0 : M₂(ℚ_[p])) + c 1 • (b 1 : M₂(ℚ_[p])) +
      c 2 • (b 2 : M₂(ℚ_[p])) := by
    have h := (congrArg Subtype.val (b.sum_repr ⟨A, hA⟩)).symm
    rw [Submodule.coe_sum, Fin.sum_univ_three] at h; exact h
  rw [hsum, coe_localUpperEichlerOrderTraceZeroBasis_zero,
    coe_localUpperEichlerOrderTraceZeroBasis_one,
    coe_localUpperEichlerOrderTraceZeroBasis_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.single_apply,
    Fin.isValue, padicInt_smul_padic, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring

end LocalUpperEichler

/-! ### 2. Stabilized lattices and classification of maximal orders in `M₂(ℚ_[p])` -/

section MaximalClassification

variable (p : ℕ) [Fact p.Prime]

/-- The standard `ℤ_[p]`-lattice `ℤ_[p]^2` inside `Fin 2 → ℚ_[p]`. -/
noncomputable def standardPadicLattice : Submodule ℤ_[p] (Fin 2 → ℚ_[p]) :=
  Submodule.span ℤ_[p] (Set.range (Pi.basisFun ℚ_[p] (Fin 2)))

variable {p}

private lemma eq_linComb_basisFun {v : Fin 2 → ℚ_[p]} (c : Fin 2 → ℤ_[p])
    (hc : ∀ i : Fin 2, algebraMap ℤ_[p] ℚ_[p] (c i) = v i) :
    v = c 0 • Pi.basisFun ℚ_[p] (Fin 2) 0 + c 1 • Pi.basisFun ℚ_[p] (Fin 2) 1 := by
  ext i; fin_cases i <;> simp [padicInt_smul_padic, ← PadicInt.algebraMap_apply, hc 0, hc 1]

/-- A vector `v : Fin 2 → ℚ_[p]` lies in `standardPadicLattice p` iff its entries lie in
`ℤ_[p]`. -/
@[simp, grind =]
theorem mem_standardPadicLattice_iff {v : Fin 2 → ℚ_[p]} :
    v ∈ standardPadicLattice p ↔ ∀ i : Fin 2, v i ∈ (algebraMap ℤ_[p] ℚ_[p]).range := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · induction hv using Submodule.span_induction with
    | mem _ hx => obtain ⟨j, rfl⟩ := hx; intro i; by_cases hij : i = j <;> simp [hij]
    | zero => exact fun _ ↦ ⟨0, by simp⟩
    | add _ _ _ _ hx hy => exact fun i ↦ Subring.add_mem _ (hx i) (hy i)
    | smul c _ _ hx =>
      intro i; obtain ⟨z, hz⟩ := hx i
      exact ⟨c * z, by rw [PadicInt.algebraMap_apply, PadicInt.coe_mul, Pi.smul_apply,
        padicInt_smul_padic, ← hz]; rfl⟩
  · choose c hc using hv; rw [eq_linComb_basisFun c hc]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

variable (p) in
/-- `standardPadicLattice p` is a full `ℤ_[p]`-lattice in `Fin 2 → ℚ_[p]`. -/
instance isLattice_standardPadicLattice : (standardPadicLattice p).IsFullLattice ℚ_[p] :=
  Submodule.isFullLattice_span (Set.finite_range _) (Pi.basisFun ℚ_[p] (Fin 2)).span_eq

variable (p) in
/-- Canonical `ℤ_[p]`-linear equivalence between `standardPadicLattice p` and `Fin 2 → ℤ_[p]`. -/
noncomputable def standardPadicLatticeEquiv : standardPadicLattice p ≃ₗ[ℤ_[p]] (Fin 2 → ℤ_[p]) where
  toFun v i := Padic.lift (v.1 i)
    ((mem_range_padicInt_iff_norm_le_one (v.1 i)).1 (mem_standardPadicLattice_iff.1 v.2 i))
  invFun c := ⟨fun i ↦ (c i : ℚ_[p]),
    mem_standardPadicLattice_iff.2 fun i ↦ ⟨c i, PadicInt.algebraMap_apply (c i)⟩⟩
  left_inv v := Subtype.ext (funext fun i ↦ by dsimp [PadicInt.coe_lift])
  right_inv c := funext fun i ↦ PadicInt.coe_inj.1 (PadicInt.coe_lift _)
  map_add' v w := funext fun i ↦ PadicInt.coe_inj.1 (by simp [PadicInt.coe_lift])
  map_smul' r v := funext fun i ↦ PadicInt.coe_inj.1 (by
    rw [PadicInt.coe_lift, SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, Pi.smul_apply,
      smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_lift, padicInt_smul_padic])

/-- Coordinate evaluation of `IntegralOrder.standardPadicLatticeEquiv`. -/
@[simp, grind =]
theorem standardPadicLatticeEquiv_apply (v : standardPadicLattice p) (i : Fin 2) :
    ((standardPadicLatticeEquiv p v i : ℤ_[p]) : ℚ_[p]) = (v : Fin 2 → ℚ_[p]) i := by
  dsimp [standardPadicLatticeEquiv, PadicInt.coe_lift]

/-- Coordinate evaluation of `(IntegralOrder.standardPadicLatticeEquiv p).symm`. -/
@[simp, grind =]
theorem standardPadicLatticeEquiv_symm_apply (c : Fin 2 → ℤ_[p]) (i : Fin 2) :
    (((standardPadicLatticeEquiv p).symm c : standardPadicLattice p) : Fin 2 → ℚ_[p]) i = c i := by
  dsimp [standardPadicLatticeEquiv]

private noncomputable def latticeBasis (M : Submodule ℤ_[p] (Fin 2 → ℚ_[p]))
    [M.IsFullLattice ℚ_[p]] : Module.Basis (Fin 2) ℤ_[p] M :=
  let _ : Module.Free ℤ_[p] M := Submodule.IsLattice.free ℚ_[p] M
  let _ : Module.Finite ℤ_[p] M := Submodule.IsLattice.finite ℚ_[p] M
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ_[p] M) := Fintype.ofFinite _
  let b₀ := Module.Free.chooseBasis ℤ_[p] M
  b₀.reindex (Fintype.equivFinOfCardEq (by
    have h := Module.finrank_eq_card_basis b₀
    rw [Submodule.IsFullLattice.finrank_eq ℚ_[p] M, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h; omega))

private lemma mem_matrixOrder_iff_mulVec_mem (A : M₂(ℚ_[p])) :
    A ∈ matrixOrder ℤ_[p] ℚ_[p] (Fin 2) ↔
      ∀ v ∈ standardPadicLattice p, A *ᵥ v ∈ standardPadicLattice p := by
  rw [mem_matrixOrder_iff]
  refine ⟨fun hA v hv ↦ mem_standardPadicLattice_iff.2 fun i ↦ ?_, fun hA i j ↦ ?_⟩
  · have hv' := mem_standardPadicLattice_iff.1 hv
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact Subring.add_mem _ (Subring.mul_mem _ (hA i 0) (hv' 0))
      (Subring.mul_mem _ (hA i 1) (hv' 1))
  · have hej : Pi.single j (1 : ℚ_[p]) ∈ standardPadicLattice p :=
      mem_standardPadicLattice_iff.2 fun k ↦ by by_cases h : k = j <;> simp [h]
    simpa [Matrix.mulVec_single, mul_one] using mem_standardPadicLattice_iff.1 (hA _ hej) i

private lemma mem_conj_matrixOrder_iff_mulVec_mem (u : M₂(ℚ_[p])ˣ) (A : M₂(ℚ_[p])) :
    A ∈ (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom ↔
      ∀ w ∈ (standardPadicLattice p).map
        ((Matrix.mulVecLin (u : M₂(ℚ_[p]))).restrictScalars ℤ_[p]),
        A *ᵥ w ∈ (standardPadicLattice p).map
          ((Matrix.mulVecLin (u : M₂(ℚ_[p]))).restrictScalars ℤ_[p]) := by
  rw [mem_conj_diag_iff, mem_matrixOrder_iff_mulVec_mem]
  refine ⟨fun h w ⟨v, hv, hw⟩ ↦ ⟨_, h v hv, ?_⟩, fun h v hv ↦ ?_⟩
  · simp only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply] at hw ⊢
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,
      Units.mul_inv, one_mul]
  · obtain ⟨w, hw, hw_eq⟩ := h ((u : M₂(ℚ_[p])) *ᵥ v) ⟨v, hv, rfl⟩
    exact (by simpa [Matrix.mulVec_mulVec, mul_assoc] using
      congrArg ((↑u⁻¹ : M₂(ℚ_[p])) *ᵥ ·) hw_eq :
        w = ((↑u⁻¹ : M₂(ℚ_[p])) * A * (u : M₂(ℚ_[p]))) *ᵥ v) ▸ hw

private lemma unit_of_isBasis_extend {b : Module.Basis (Fin 2) ℚ_[p] (Fin 2 → ℚ_[p])} :
    ∃ u : M₂(ℚ_[p])ˣ,
      ∀ j : Fin 2, (u : M₂(ℚ_[p])) *ᵥ Pi.basisFun ℚ_[p] (Fin 2) j = b j := by
  let B₀ := Pi.basisFun ℚ_[p] (Fin 2); let φ := B₀.equiv b (Equiv.refl (Fin 2))
  refine ⟨⟨LinearMap.toMatrix B₀ B₀ φ.toLinearMap,
      LinearMap.toMatrix B₀ B₀ φ.symm.toLinearMap, ?_, ?_⟩, fun j ↦ ?_⟩
  · rw [← LinearMap.toMatrix_mul, show φ.toLinearMap * φ.symm.toLinearMap = 1 by ext x; simp,
      LinearMap.toMatrix_one]
  · rw [← LinearMap.toMatrix_mul, show φ.symm.toLinearMap * φ.toLinearMap = 1 by ext x; simp,
      LinearMap.toMatrix_one]
  · have h := LinearMap.toMatrix_mulVec_repr B₀ B₀ φ.toLinearMap (B₀ j)
    have hrepr : (⇑(B₀.repr (B₀ j)) : Fin 2 → ℚ_[p]) = B₀ j := by
      ext k; dsimp [B₀]; simp [Pi.single_apply, eq_comm]
    ext i; have hi := congrArg (fun f : Fin 2 → ℚ_[p] ↦ f i) h; rw [hrepr] at hi
    change ((LinearMap.toMatrix B₀ B₀ φ.toLinearMap) *ᵥ B₀ j) i = (B₀.repr (φ (B₀ j))) i at hi
    rw [hi, B₀.equiv_apply]; simp [B₀, Pi.basisFun_repr]

variable (p) in
/-- Every `ℤ_[p]`-order `O` in `M₂(ℚ_[p])` stabilizes a full `ℤ_[p]`-lattice
`M ≤ (Fin 2 → ℚ_[p])`. -/
theorem exists_isLattice_stabilized_of_isOrder {O : Subalgebra ℤ_[p] M₂(ℚ_[p])}
    (hO : IsOrder ℚ_[p] O) :
    ∃ M : Submodule ℤ_[p] (Fin 2 → ℚ_[p]),
      M.IsFullLattice ℚ_[p] ∧ ∀ A ∈ O, ∀ w ∈ M, A *ᵥ w ∈ M := by
  have : Module.Finite ℤ_[p] O := hO.finite
  obtain ⟨sO, hsO⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := O)
  let M : Submodule ℤ_[p] (Fin 2 → ℚ_[p]) := Submodule.span ℤ_[p]
    (Set.range fun q : sO × Fin 2 ↦ q.1.1.1 *ᵥ Pi.basisFun ℚ_[p] (Fin 2) q.2)
  have hO_mem : ∀ x ∈ O, ∀ j : Fin 2, x *ᵥ Pi.basisFun ℚ_[p] (Fin 2) j ∈ M := by
    have hstep : ∀ y : O, y ∈ Submodule.span ℤ_[p] (sO : Set O) → ∀ j : Fin 2,
        y.1 *ᵥ Pi.basisFun ℚ_[p] (Fin 2) j ∈ M := fun y hy j ↦ by
      induction hy using Submodule.span_induction with
      | mem B hB => exact Submodule.subset_span ⟨(⟨B, hB⟩, j), rfl⟩
      | zero => rw [ZeroMemClass.coe_zero, Matrix.zero_mulVec]; exact M.zero_mem
      | add _ _ _ _ hx hy => rw [Subalgebra.coe_add, Matrix.add_mulVec]; exact M.add_mem hx hy
      | smul r _ _ hx =>
        rw [SetLike.val_smul, ← algebraMap_smul ℚ_[p], Matrix.smul_mulVec, algebraMap_smul]
        exact M.smul_mem r hx
    exact fun x hx j ↦ hstep ⟨x, hx⟩ (hsO.symm ▸ Submodule.mem_top) j
  refine ⟨M,
    { toIsLattice := Submodule.IsLattice.of_fg ℚ_[p] (Submodule.fg_span (Set.finite_range _))
      span_eq_top := eq_top_iff.2 ?_ },
    fun A hA w hw ↦ ?_⟩
  · rw [← (Pi.basisFun ℚ_[p] (Fin 2)).span_eq]
    refine Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ?_
    rw [← hj, ← Matrix.one_mulVec (Pi.basisFun ℚ_[p] (Fin 2) j)]
    exact hO_mem 1 O.one_mem j
  · induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨B, j⟩, rfl⟩ := hx; rw [Matrix.mulVec_mulVec]
      exact hO_mem (A * B.1.1) (O.mul_mem hA B.1.2) j
    | zero => simp
    | add _ _ _ _ hx hy => rw [Matrix.mulVec_add]; exact M.add_mem hx hy
    | smul r _ _ hx =>
      rw [← algebraMap_smul ℚ_[p], Matrix.mulVec_smul, algebraMap_smul]; exact M.smul_mem r hx

/-- Every full `ℤ_[p]`-lattice `M ≤ (Fin 2 → ℚ_[p])` is `u • standardPadicLattice p` for
some `u ∈ GL₂(ℚ_[p])`. -/
theorem isLattice_eq_map_standardPadicLattice (M : Submodule ℤ_[p] (Fin 2 → ℚ_[p]))
    [M.IsFullLattice ℚ_[p]] :
    ∃ u : M₂(ℚ_[p])ˣ, M = (standardPadicLattice p).map
      ((Matrix.mulVecLin (u : M₂(ℚ_[p]))).restrictScalars ℤ_[p]) := by
  let b := latticeBasis M
  obtain ⟨u, hu⟩ := unit_of_isBasis_extend (p := p) (b := b.extendOfIsFullLattice ℚ_[p])
  refine ⟨u, ?_⟩
  rw [← b.span_range_extendOfIsFullLattice (K := ℚ_[p]), standardPadicLattice, Submodule.map_span,
    ← Set.range_comp]
  congr 1; exact congrArg Set.range (funext fun j ↦ (hu j).symm)

/-- Every `ℤ_[p]`-order `O` in `M₂(ℚ_[p])` is contained in a `GL₂(ℚ_[p])`-conjugate of
`matrixOrder ℤ_[p] ℚ_[p] (Fin 2)`. -/
theorem exists_le_conj_matrixOrder_of_isOrder {O : Subalgebra ℤ_[p] M₂(ℚ_[p])}
    (hO : IsOrder ℚ_[p] O) :
    ∃ u : M₂(ℚ_[p])ˣ,
      O ≤ (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom := by
  obtain ⟨M, _, hM_stab⟩ := exists_isLattice_stabilized_of_isOrder p hO
  obtain ⟨u, rfl⟩ := isLattice_eq_map_standardPadicLattice M
  exact ⟨u, fun A hA ↦ (mem_conj_matrixOrder_iff_mulVec_mem u A).2 (hM_stab A hA)⟩

/-- A `ℤ_[p]`-subalgebra `O` of `M₂(ℚ_[p])` is a maximal `ℤ_[p]`-order iff it is a
`GL₂(ℚ_[p])`-conjugate of `matrixOrder ℤ_[p] ℚ_[p] (Fin 2)`. -/
theorem isMaximalOrder_iff_exists_eq_conj_matrixOrder {O : Subalgebra ℤ_[p] M₂(ℚ_[p])} :
    IsMaximalOrder ℚ_[p] O ↔ ∃ u : M₂(ℚ_[p])ˣ,
      O = (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom := by
  refine ⟨fun hO ↦ ?_, fun ⟨u, h⟩ ↦ ?_⟩
  · obtain ⟨u, hle⟩ := exists_le_conj_matrixOrder_of_isOrder hO.isOrder
    have hmax : IsOrder ℚ_[p]
        ((matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
          (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom) :=
      map_conj_restrictScalars u _ ▸
        PaperLib.IntegralOrder.IsOrder.map_algEquiv
          (matrixOrder_isOrder ℤ_[p] ℚ_[p] (Fin 2)) (PaperLib.Units.conjAlgEquiv ℚ_[p] u)
    exact ⟨u, (isMaximalOrder_iff_maximal.1 hO).eq_of_le hmax hle⟩
  · rw [h, ← map_conj_restrictScalars]
    exact PaperLib.IntegralOrder.IsMaximalOrder.map_algEquiv
      (matrixOrder_isMaximalOrder ℤ_[p] ℚ_[p] (Fin 2)) (PaperLib.Units.conjAlgEquiv ℚ_[p] u)

end MaximalClassification

/-! ### 3. Maximal overorders of `localUpperEichlerOrder p n` and Theorem Eo (`[Voi21, p.372]`) -/

section TheoremEo

variable (p : ℕ) [Fact p.Prime]

/-- The `k`-th maximal order `conj_{diag(1, p^k)}(M₂(ℤ_[p]))`. -/
noncomputable def stepMaximalOrder (k : ℕ) : Subalgebra ℤ_[p] M₂(ℚ_[p]) :=
  (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
    (PaperLib.Units.conjAlgEquiv ℤ_[p] (diagOneElemUnit ℤ_[p] ℚ_[p]
      (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))).toAlgHom

/-- Explicit definition of `IntegralOrder.stepMaximalOrder`. -/
theorem stepMaximalOrder_def (k : ℕ) :
    stepMaximalOrder p k = (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
      (PaperLib.Units.conjAlgEquiv ℤ_[p] (diagOneElemUnit ℤ_[p] ℚ_[p]
        (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))).toAlgHom := by
  simp [stepMaximalOrder]

/-- Each `stepMaximalOrder p k` is a maximal `ℤ_[p]`-order in `M₂(ℚ_[p])`. -/
theorem stepMaximalOrder_isMaximalOrder (k : ℕ) :
    IsMaximalOrder ℚ_[p] (stepMaximalOrder p k) := by
  rw [stepMaximalOrder_def, ← map_conj_restrictScalars]
  exact PaperLib.IntegralOrder.IsMaximalOrder.map_algEquiv
    (matrixOrder_isMaximalOrder ℤ_[p] ℚ_[p] (Fin 2))
    (PaperLib.Units.conjAlgEquiv ℚ_[p]
      (diagOneElemUnit ℤ_[p] ℚ_[p] (pow_ne_zero k (p_ne_zero p))))

/-- At `k = 0`, `stepMaximalOrder p 0 = matrixOrder ℤ_[p] ℚ_[p] (Fin 2)`. -/
@[simp] theorem stepMaximalOrder_zero :
    stepMaximalOrder p 0 = matrixOrder ℤ_[p] ℚ_[p] (Fin 2) := by
  have hu : diagOneElemUnit ℤ_[p] ℚ_[p]
      (pow_ne_zero 0 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) = 1 := by
    ext i j; rw [coe_diagOneElemUnit_apply]; fin_cases i <;> fin_cases j <;> simp
  rw [stepMaximalOrder_def, hu, PaperLib.Units.conjAlgEquiv_one]; simp

/-- `localUpperEichlerOrder p n` equals `stepMaximalOrder p 0 ⊓ stepMaximalOrder p n`. -/
theorem localUpperEichlerOrder_eq_inf_stepMaximalOrder (n : ℕ) :
    localUpperEichlerOrder p n = stepMaximalOrder p 0 ⊓ stepMaximalOrder p n := by
  rw [stepMaximalOrder_zero, stepMaximalOrder_def, localUpperEichlerOrder_eq_inf]

private lemma mem_stepMaximalOrder_iff_norm {k : ℕ} {A : M₂(ℚ_[p])} :
    A ∈ stepMaximalOrder p k ↔ ‖A 0 0‖ ≤ 1 ∧ ‖A 0 1‖ ≤ (p : ℝ) ^ (k : ℤ) ∧
      ‖A 1 0‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ ‖A 1 1‖ ≤ 1 := by
  let u := diagOneElemUnit ℤ_[p] ℚ_[p] (pow_ne_zero k (p_ne_zero p))
  rw [stepMaximalOrder_def, mem_conj_diag_iff (u := u), mem_matrixOrder_iff]
  simp only [mem_range_padicInt_iff_norm_le_one, Fin.forall_fin_two, Fin.isValue]
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (p_padic_ne_zero p)
  have hpk : algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ k) = (p : ℚ_[p]) ^ k := by simp
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
  have hnp : ‖(p : ℚ_[p]) ^ k‖ = ((p : ℝ) ^ k)⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  have hent : ((↑u⁻¹ : M₂(ℚ_[p])) * A * (u : M₂(ℚ_[p]))) 0 0 = A 0 0 ∧
      ((↑u⁻¹ : M₂(ℚ_[p])) * A * (u : M₂(ℚ_[p]))) 1 1 = A 1 1 ∧
      ((↑u⁻¹ : M₂(ℚ_[p])) * A * (u : M₂(ℚ_[p]))) 0 1 = A 0 1 * (p : ℚ_[p]) ^ k ∧
      ((↑u⁻¹ : M₂(ℚ_[p])) * A * (u : M₂(ℚ_[p]))) 1 0 = ((p : ℚ_[p]) ^ k)⁻¹ * A 1 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [u, Matrix.mul_apply, Matrix.coe_units_inv, hpk,
      mul_comm ((p : ℚ_[p]) ^ k)⁻¹, inv_mul_cancel_right₀ hp0]
  have h01 : ‖A 0 1 * (p : ℚ_[p]) ^ k‖ ≤ 1 ↔ ‖A 0 1‖ ≤ (p : ℝ) ^ (k : ℤ) := by
    rw [norm_mul, hnp, ← div_eq_mul_inv, div_le_one hpos, zpow_natCast]
  have h10 : ‖((p : ℚ_[p]) ^ k)⁻¹ * A 1 0‖ ≤ 1 ↔ ‖A 1 0‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_mul, norm_inv, hnp, inv_inv, ← le_div_iff₀' hpos, one_div, ← zpow_natCast, ← zpow_neg]
  rw [hent.1, hent.2.1, hent.2.2.1, hent.2.2.2, h01, h10]; tauto

private lemma single_one_zero_mem_stepMaximalOrder_iff (m l : ℕ) :
    Matrix.single 1 0 ((p : ℚ_[p]) ^ m) ∈ stepMaximalOrder p l ↔ l ≤ m := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnorm : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-(m : ℤ)) := by
    rw [norm_pow, Padic.norm_p, ← zpow_natCast, inv_zpow, zpow_neg]
  rw [mem_stepMaximalOrder_iff_norm]
  simp only [Matrix.single_apply, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false,
    ↓reduceIte, norm_zero, zero_le_one, true_and, and_true, hnorm, zpow_le_zpow_iff_right₀ hp1]
  exact ⟨fun ⟨_, h⟩ ↦ by omega,
    fun h ↦ ⟨zpow_nonneg (Nat.cast_nonneg p) _, by omega⟩⟩

/-- The maximal orders `stepMaximalOrder p k` (`k : ℕ`) are pairwise distinct. -/
theorem stepMaximalOrder_injective : Function.Injective (stepMaximalOrder p) := fun j k hjk ↦ by
  have h1 := (single_one_zero_mem_stepMaximalOrder_iff p j k).1
    (hjk ▸ (single_one_zero_mem_stepMaximalOrder_iff p j j).2 le_rfl)
  have h2 := (single_one_zero_mem_stepMaximalOrder_iff p k j).1
    (hjk.symm ▸ (single_one_zero_mem_stepMaximalOrder_iff p k k).2 le_rfl)
  omega

/-- `localUpperEichlerOrder p n ≤ stepMaximalOrder p k` if and only if `k ≤ n`. -/
theorem localUpperEichlerOrder_le_stepMaximalOrder_iff (n k : ℕ) :
    localUpperEichlerOrder p n ≤ stepMaximalOrder p k ↔ k ≤ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun hle ↦ (single_one_zero_mem_stepMaximalOrder_iff p n k).1 (hle
    (mem_localUpperEichlerOrder_iff.2 ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩,
      ⟨1, by simp⟩⟩)), fun hkn A hA ↦ ?_⟩
  rw [mem_localUpperEichlerOrder_iff_norm] at hA; rw [mem_stepMaximalOrder_iff_norm]
  exact ⟨hA.1, hA.2.1.trans (le_trans (by simp) (one_le_zpow₀ hp1.le (Int.natCast_nonneg k))),
    hA.2.2.2.trans ((zpow_le_zpow_iff_right₀ hp1).2 (by omega)), hA.2.2.1⟩

private lemma fg_padicRat_submodule_eq (I : Submodule ℤ_[p] ℚ_[p])
    (hfg : I.FG) (hne : I ≠ ⊥) :
    ∃ a : ℤ, ∀ x : ℚ_[p], x ∈ I ↔ ∃ z : ℤ_[p], x = (p : ℚ_[p]) ^ a * z := by
  obtain ⟨s, hs⟩ := hfg; have hp0 := p_padic_ne_zero p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpR0 : (p : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < p).ne'
  choose rx hrx using fun x : s ↦ show ∃ rx : ℕ, ‖(p : ℚ_[p]) ^ rx * x.1‖ ≤ 1 by
    by_cases hx0 : x.1 = 0
    · exact ⟨0, by simp [hx0]⟩
    · refine ⟨(-x.1.valuation).toNat, ?_⟩
      rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx0,
        ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ hpR0]
      exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
  let r : ℕ := Finset.univ.sup rx
  have hr : ∀ x ∈ I, (p : ℚ_[p]) ^ r * x ∈ (algebraMap ℤ_[p] ℚ_[p]).range := fun x hx ↦ by
    rw [← hs] at hx; induction hx using Submodule.span_induction with
    | mem y hy =>
      rw [mem_range_padicInt_iff_norm_le_one, norm_mul, norm_pow, Padic.norm_p]
      have hsub : ((p : ℝ)⁻¹) ^ r ≤ ((p : ℝ)⁻¹) ^ rx ⟨y, hy⟩ := pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ hp1.le) (Finset.le_sup (Finset.mem_univ _))
      have hy_le := hrx ⟨y, hy⟩; rw [norm_mul, norm_pow, Padic.norm_p] at hy_le
      exact (mul_le_mul_of_nonneg_right hsub (norm_nonneg _)).trans hy_le
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ hy₁ hy₂ => rw [mul_add]; exact Subring.add_mem _ hy₁ hy₂
    | smul c _ _ hx =>
      obtain ⟨z, hz⟩ := hx; exact ⟨c * z, by rw [padicInt_smul_padic, mul_left_comm, ← hz,
        PadicInt.algebraMap_apply, PadicInt.algebraMap_apply, PadicInt.coe_mul]⟩
  let J : Ideal ℤ_[p] := ((p : ℤ_[p]) ^ r • I).comap (Algebra.linearMap ℤ_[p] ℚ_[p])
  have hJ_mem (z : ℤ_[p]) : z ∈ J ↔ ∃ x ∈ I, (p : ℚ_[p]) ^ r * x = z := by
    simp only [J, Submodule.mem_comap, Algebra.linearMap_apply, PadicInt.algebraMap_apply,
      Submodule.mem_smul_pointwise_iff_exists]; rfl
  have hJne : J ≠ ⊥ := fun hJ ↦ hne ((Submodule.eq_bot_iff I).2 fun x hx ↦ by
    obtain ⟨z, hz⟩ := hr x hx; have hzJ : z ∈ J := (hJ_mem z).2 ⟨x, hx, hz.symm⟩
    rw [hJ, Submodule.mem_bot] at hzJ; subst hzJ
    exact (mul_eq_zero.1 (hz.symm.trans (by simp))).resolve_left (pow_ne_zero r hp0))
  obtain ⟨m, hm⟩ := PadicInt.ideal_eq_span_pow_p hJne
  have hcancel (y : ℚ_[p]) (w : ℤ_[p]) (h : (p : ℚ_[p]) ^ r * y = (p : ℚ_[p]) ^ m * w) :
      y = (p : ℚ_[p]) ^ ((m : ℤ) - r) * w := by
    rw [← one_mul y, ← inv_mul_cancel₀ (pow_ne_zero r hp0), mul_assoc, h, mul_left_comm,
      ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hp0, ← sub_eq_add_neg]
  refine ⟨(m : ℤ) - r, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := hr x hx
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 (hm ▸ (hJ_mem z).2 ⟨x, hx, hz.symm⟩)
    exact ⟨w, hcancel x w (by simpa using hz.symm)⟩
  · obtain ⟨y, hyI, hy_eq⟩ := (hJ_mem _).1 (hm ▸ Ideal.mem_span_singleton.2 ⟨w, rfl⟩)
    exact (hw.trans (hcancel y w (by simpa using hy_eq)).symm) ▸ hyI

private lemma stabilizer_iff_of_zpow_smul (M M' : Submodule ℤ_[p] (Fin 2 → ℚ_[p]))
    (a : ℤ) (h : ∀ w : Fin 2 → ℚ_[p], w ∈ M ↔ (p : ℚ_[p]) ^ a • w ∈ M')
    (A : M₂(ℚ_[p])) : (∀ w ∈ M, A *ᵥ w ∈ M) ↔ (∀ w ∈ M', A *ᵥ w ∈ M') := by
  have hp0 := p_padic_ne_zero p
  refine ⟨fun hM w hw ↦ ?_, fun hM' w hw ↦ by
    rw [h, ← Matrix.mulVec_smul]; exact hM' _ ((h w).1 hw)⟩
  have hAmw := hM _ (by
    rwa [h, smul_smul, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_smul] :
      (p : ℚ_[p]) ^ (-a) • w ∈ M)
  rwa [h, Matrix.mulVec_smul, smul_smul, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero,
    one_smul] at hAmw

/-- Every maximal `ℤ_[p]`-order `Γ` containing `localUpperEichlerOrder p n` equals
`stepMaximalOrder p k` for some `k ≤ n`. -/
theorem isMaximalOrder_and_localUpperEichlerOrder_le_iff {n : ℕ}
    {Γ : Subalgebra ℤ_[p] M₂(ℚ_[p])} :
    IsMaximalOrder ℚ_[p] Γ ∧ localUpperEichlerOrder p n ≤ Γ ↔
      ∃ k ≤ n, Γ = stepMaximalOrder p k := by
  refine ⟨?_, fun ⟨k, hkn, h⟩ ↦ h ▸ ⟨stepMaximalOrder_isMaximalOrder p k,
    (localUpperEichlerOrder_le_stepMaximalOrder_iff p n k).2 hkn⟩⟩
  rintro ⟨hmax, hle⟩; obtain ⟨u, rfl⟩ := isMaximalOrder_iff_exists_eq_conj_matrixOrder.1 hmax
  set M := (standardPadicLattice p).map
    ((Matrix.mulVecLin (u : M₂(ℚ_[p]))).restrictScalars ℤ_[p])
  have hM_lat : M.IsFullLattice ℚ_[p] := isLattice_map_mulVec u (standardPadicLattice p)
  have hM_stab : ∀ A ∈ localUpperEichlerOrder p n, ∀ w ∈ M, A *ᵥ w ∈ M :=
    fun A hA ↦ (mem_conj_matrixOrder_iff_mulVec_mem u A).1 (hle hA)
  let φ (j : Fin 2) : ℚ_[p] →ₗ[ℤ_[p]] (Fin 2 → ℚ_[p]) :=
    { toFun x := Pi.single j x, map_add' _ _ := Pi.single_add _ _ _,
      map_smul' r x := by ext i; by_cases hij : i = j <;> simp [hij] }
  let coord (j : Fin 2) : Submodule ℤ_[p] ℚ_[p] := M.comap (φ j)
  have hM_mem (w : Fin 2 → ℚ_[p]) : w ∈ M ↔ w 0 ∈ coord 0 ∧ w 1 ∈ coord 1 := by
    have step (j : Fin 2) : Matrix.single j j (1 : ℚ_[p]) *ᵥ w = φ j (w j) := by
      ext i; fin_cases j <;> fin_cases i <;> simp [φ, Matrix.mulVec, dotProduct]
    refine ⟨fun hw ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦
      (show w = φ 0 (w 0) + φ 1 (w 1) by ext i; fin_cases i <;> simp [φ]) ▸ M.add_mem h0 h1⟩
    · rw [Submodule.mem_comap, ← step 0]
      exact hM_stab _ (mem_localUpperEichlerOrder_iff.2 (by simp)) w hw
    · rw [Submodule.mem_comap, ← step 1]
      exact hM_stab _ (mem_localUpperEichlerOrder_iff.2 (by simp)) w hw
  have hcoord_fg (j : Fin 2) : (coord j).FG := by
    let π : M →ₗ[ℤ_[p]] ℚ_[p] := ⟨⟨fun w ↦ w.1 j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have : Module.Finite ℤ_[p] M := Submodule.IsLattice.finite ℚ_[p] M
    rw [show coord j = (⊤ : Submodule ℤ_[p] M).map π from by
      ext x; simp only [Submodule.mem_map, Submodule.mem_top, true_and, Subtype.exists,
        coord, Submodule.mem_comap, φ, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hx ↦ ⟨Pi.single j x, hx, by simp [π]⟩, fun ⟨w, hw, hx⟩ ↦ by
        fin_cases j <;> [exact hx ▸ ((hM_mem w).1 hw).1; exact hx ▸ ((hM_mem w).1 hw).2]⟩]
    exact (Module.Finite.fg_top (R := ℤ_[p]) (M := M)).map π
  have hcoord_ne (j : Fin 2) : coord j ≠ ⊥ := fun hC ↦ by
    have hz : ∀ w ∈ Submodule.span ℚ_[p] (M : Set (Fin 2 → ℚ_[p])), w j = 0 := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem y hy =>
        have hwj : y j ∈ coord j := by
          fin_cases j <;> [exact ((hM_mem y).1 hy).1; exact ((hM_mem y).1 hy).2]
        rwa [hC, Submodule.mem_bot] at hwj
      | zero => rfl | add _ _ _ _ hx hy => simp [hx, hy] | smul _ _ _ hx => simp [hx]
    have h1 := hz (Pi.single j 1) (hM_lat.span_eq_top.symm ▸ Submodule.mem_top); simp at h1
  obtain ⟨a, ha⟩ := fg_padicRat_submodule_eq p (coord 0) (hcoord_fg 0) (hcoord_ne 0)
  obtain ⟨b, hb⟩ := fg_padicRat_submodule_eq p (coord 1) (hcoord_fg 1) (hcoord_ne 1)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 := p_padic_ne_zero p
  have hpow_le (x y : ℤ) (z : ℤ_[p]) (hz : (p : ℚ_[p]) ^ x = (p : ℚ_[p]) ^ y * z) : y ≤ x := by
    have h := (hz ▸ norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) z.norm_le_one)
    rw [norm_zpow, norm_zpow, Padic.norm_p, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
      zpow_le_zpow_iff_right₀ hp1] at h; omega
  have hab : a ≤ b := hpow_le b a _ ((ha ((p : ℚ_[p]) ^ b)).1 (by
    rw [Submodule.mem_comap, ← show Matrix.single 0 1 (1 : ℚ_[p]) *ᵥ φ 1 ((p : ℚ_[p]) ^ b) =
        φ 0 ((p : ℚ_[p]) ^ b) by ext i; fin_cases i <;> simp [φ, Matrix.mulVec, dotProduct]]
    exact hM_stab _ (mem_localUpperEichlerOrder_iff.2
      ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩) _
        ((hb _).2 ⟨1, by simp⟩))).choose_spec
  have hba : b ≤ a + n := hpow_le (a + n) b _ ((hb ((p : ℚ_[p]) ^ (a + n : ℤ))).1 (by
    rw [Submodule.mem_comap, ← show Matrix.single 1 0 ((p : ℚ_[p]) ^ n) *ᵥ φ 0 ((p : ℚ_[p]) ^ a) =
        φ 1 ((p : ℚ_[p]) ^ (a + n : ℤ)) by
      ext i; fin_cases i <;>
        simp [φ, Matrix.mulVec, dotProduct, zpow_add₀ hp0, zpow_natCast, mul_comm]]
    exact hM_stab _ (mem_localUpperEichlerOrder_iff.2
      ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩) _
        ((ha _).2 ⟨1, by simp⟩))).choose_spec
  let k : ℕ := (b - a).toNat; have hbk : b = a + k := by omega
  refine ⟨k, by omega, ?_⟩
  set dk := diagOneElemUnit ℤ_[p] ℚ_[p] (pow_ne_zero k (p_ne_zero p))
  set Mk := (standardPadicLattice p).map
    ((Matrix.mulVecLin (dk : M₂(ℚ_[p]))).restrictScalars ℤ_[p])
  have hdk (v : Fin 2 → ℚ_[p]) :
      ((dk : M₂(ℚ_[p])) *ᵥ v) = ![v 0, (p : ℚ_[p]) ^ k * v 1] := by
    rw [diagOneElemUnit_def]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hM_eq (w : Fin 2 → ℚ_[p]) : w ∈ M ↔ (p : ℚ_[p]) ^ (-a) • w ∈ Mk := by
    refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hv_eq⟩ ↦ ?_⟩
    · obtain ⟨z0, hz0⟩ := (ha _).1 ((hM_mem w).1 hw).1
      obtain ⟨z1, hz1⟩ := (hb _).1 ((hM_mem w).1 hw).2
      refine ⟨![(z0 : ℚ_[p]), (z1 : ℚ_[p])],
        mem_standardPadicLattice_iff.2 (fun i ↦ by fin_cases i <;> simp), ?_⟩
      simp only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply, hdk]; ext i; fin_cases i
      · dsimp; rw [hz0, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]
      · dsimp; rw [hz1, hbk, zpow_add₀ hp0, zpow_natCast, ← mul_assoc, ← mul_assoc,
          ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]
    · obtain ⟨z0, hz0⟩ := mem_standardPadicLattice_iff.1 hv 0
      obtain ⟨z1, hz1⟩ := mem_standardPadicLattice_iff.1 hv 1
      simp only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply, hdk] at hv_eq
      have hv0 := congrArg ((p : ℚ_[p]) ^ a * ·) (congrFun hv_eq 0)
      have hv1 := congrArg ((p : ℚ_[p]) ^ a * ·) (congrFun hv_eq 1)
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hp0, add_neg_cancel,
        zpow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, ← hz0, ← hz1,
        PadicInt.algebraMap_apply] at hv0 hv1
      refine (hM_mem w).2 ⟨(ha _).2 ⟨z0, hv0.symm⟩, (hb _).2 ⟨z1, ?_⟩⟩
      rw [← hv1, hbk, zpow_add₀ hp0, zpow_natCast]
  ext A; rw [mem_conj_matrixOrder_iff_mulVec_mem, stepMaximalOrder_def,
    mem_conj_matrixOrder_iff_mulVec_mem]
  exact stabilizer_iff_of_zpow_smul p M Mk (-a) hM_eq A

/-- Uniqueness of the maximal-order pair for `localUpperEichlerOrder p n`. -/
theorem localUpperEichlerOrder_eq_inf_maximal_iff (n : ℕ)
    {O₁ O₂ : Subalgebra ℤ_[p] M₂(ℚ_[p])}
    (hO₁ : IsMaximalOrder ℚ_[p] O₁) (hO₂ : IsMaximalOrder ℚ_[p] O₂) :
    localUpperEichlerOrder p n = O₁ ⊓ O₂ ↔
      s(O₁, O₂) = s(stepMaximalOrder p 0, stepMaximalOrder p n) := by
  refine ⟨fun heq ↦ ?_, fun hsym ↦ ?_⟩
  · obtain ⟨j, hjn, rfl⟩ :=
      (isMaximalOrder_and_localUpperEichlerOrder_le_iff p).1 ⟨hO₁, heq ▸ inf_le_left⟩
    obtain ⟨k, hkn, rfl⟩ :=
      (isMaximalOrder_and_localUpperEichlerOrder_le_iff p).1 ⟨hO₂, heq ▸ inf_le_right⟩
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hmin : min j k = 0 := by
      have hn : ‖(p : ℚ_[p]) ^ (-((min j k : ℕ) : ℤ))‖ = (p : ℝ) ^ ((min j k : ℕ) : ℤ) := by
        rw [norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg, neg_neg]
      have hm : Matrix.single 0 1 ((p : ℚ_[p]) ^ (-((min j k : ℕ) : ℤ))) ∈
          stepMaximalOrder p j ⊓ stepMaximalOrder p k := by
        rw [Algebra.mem_inf, mem_stepMaximalOrder_iff_norm, mem_stepMaximalOrder_iff_norm]
        simp only [Matrix.single_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
          and_false, ↓reduceIte, norm_zero, zero_le_one, true_and, and_true, hn,
          zpow_le_zpow_iff_right₀ hp1]
        exact ⟨⟨Nat.cast_le.2 (min_le_left j k), zpow_nonneg (Nat.cast_nonneg p) _⟩,
          ⟨Nat.cast_le.2 (min_le_right j k), zpow_nonneg (Nat.cast_nonneg p) _⟩⟩
      have h01 := ((mem_localUpperEichlerOrder_iff_norm).1 (heq.symm ▸ hm)).2.1
      rw [Matrix.single_apply_same, hn, ← zpow_zero (p : ℝ), zpow_le_zpow_iff_right₀ hp1] at h01
      omega
    have hmax : max j k = n := by
      have hn : ‖(p : ℚ_[p]) ^ (max j k)‖ = (p : ℝ) ^ (-((max j k : ℕ) : ℤ)) := by
        rw [norm_pow, Padic.norm_p, ← zpow_natCast, inv_zpow, zpow_neg]
      have hm : Matrix.single 1 0 ((p : ℚ_[p]) ^ (max j k)) ∈
          stepMaximalOrder p j ⊓ stepMaximalOrder p k := by
        rw [Algebra.mem_inf, mem_stepMaximalOrder_iff_norm, mem_stepMaximalOrder_iff_norm]
        simp only [Matrix.single_apply, Fin.isValue, one_ne_zero, zero_ne_one, and_self,
          and_false, ↓reduceIte, norm_zero, zero_le_one, true_and, and_true, hn,
          zpow_le_zpow_iff_right₀ hp1]
        exact ⟨⟨zpow_nonneg (Nat.cast_nonneg p) _, by omega⟩,
          ⟨zpow_nonneg (Nat.cast_nonneg p) _, by omega⟩⟩
      have h10 := ((mem_localUpperEichlerOrder_iff_norm).1 (heq.symm ▸ hm)).2.2.2
      rw [Matrix.single_apply_same, hn, zpow_le_zpow_iff_right₀ hp1] at h10; omega
    rcases le_total j k with h | h <;>
      [obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = n := ⟨by omega, by omega⟩;
       obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = n := ⟨by omega, by omega⟩] <;> simp [Sym2.eq_swap]
  · rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [localUpperEichlerOrder_eq_inf_stepMaximalOrder, inf_comm]

private lemma conj_matrixOrder_eq_self_of_basis
    {c : Module.Basis (Fin 2) ℤ_[p] (standardPadicLattice p)} {k : M₂(ℚ_[p])ˣ}
    (hk : ∀ j : Fin 2,
      (k : M₂(ℚ_[p])) *ᵥ Pi.basisFun ℚ_[p] (Fin 2) j = (c j : Fin 2 → ℚ_[p])) :
    (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] k).toAlgHom =
      matrixOrder ℤ_[p] ℚ_[p] (Fin 2) := by
  have hmap : (standardPadicLattice p).map
      ((Matrix.mulVecLin (k : M₂(ℚ_[p]))).restrictScalars ℤ_[p]) = standardPadicLattice p := by
    conv_lhs => rw [standardPadicLattice]
    rw [Submodule.map_span, ← Set.range_comp,
      show ⇑((Matrix.mulVecLin (k : M₂(ℚ_[p]))).restrictScalars ℤ_[p]) ∘
          ⇑(Pi.basisFun ℚ_[p] (Fin 2)) = ⇑(standardPadicLattice p).subtype ∘ c from funext hk,
      Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top, Submodule.range_subtype]
  ext A; rw [mem_conj_matrixOrder_iff_mulVec_mem, hmap, mem_matrixOrder_iff_mulVec_mem]

private lemma map_zpow_span_eq {a : ℤ} (v : Fin 2 → Fin 2 → ℚ_[p]) :
    (Submodule.span ℤ_[p] (Set.range v)).map (((DistribSMul.toLinearMap ℚ_[p]
        (Fin 2 → ℚ_[p]) ((p : ℚ_[p]) ^ a))).restrictScalars ℤ_[p]) =
      Submodule.span ℤ_[p] (Set.range fun i : Fin 2 ↦ (p : ℚ_[p]) ^ a • v i) := by
  rw [Submodule.map_span, ← Set.range_comp]; rfl

private lemma exists_eq_conj_localUpperEichlerOrder_of_inf_conj (w : M₂(ℚ_[p])ˣ) :
    ∃ (n : ℕ) (k : M₂(ℚ_[p])ˣ), matrixOrder ℤ_[p] ℚ_[p] (Fin 2) ⊓
      (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] w).toAlgHom =
      (localUpperEichlerOrder p n).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] k).toAlgHom := by
  let L₀ := standardPadicLattice p
  let M := L₀.map ((Matrix.mulVecLin (w : M₂(ℚ_[p]))).restrictScalars ℤ_[p])
  have hM_lat : M.IsFullLattice ℚ_[p] := isLattice_map_mulVec w L₀
  obtain ⟨d, hd0, hd_le⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem ℚ_[p] L₀
    (Submodule.IsFullLattice.span_eq_top (A := ℚ_[p]) (M := L₀)) (hM_lat.toIsLattice.fg)
  let r : ℕ := d.valuation
  have hpr_le : (p : ℤ_[p]) ^ r • M ≤ L₀ := fun _ ⟨y, hy, hyx⟩ ↦ by
    have hsmul : (p : ℤ_[p]) ^ r • y = (PadicInt.unitCoeff hd0)⁻¹ • (d • y) := by
      rw [Units.smul_def, smul_smul]; congr 1
      change (p : ℤ_[p]) ^ d.valuation = ↑(PadicInt.unitCoeff hd0)⁻¹ * d
      conv_rhs => rhs; rw [PadicInt.unitCoeff_spec hd0]
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [← hyx]; change (p : ℤ_[p]) ^ r • y ∈ L₀; rw [hsmul]
    exact L₀.smul_mem _ (hd_le y hy)
  let N : Submodule ℤ_[p] L₀ := ((p : ℤ_[p]) ^ r • M).comap L₀.subtype
  have hN_lat : ((p : ℤ_[p]) ^ r • M).IsFullLattice ℚ_[p] := by
    let u := (IsUnit.pow r (Ne.isUnit (p_padic_ne_zero p))).unit
    have heq : (p : ℤ_[p]) ^ r • M = u • M := by
      ext x
      simp only [Submodule.mem_smul_pointwise_iff_exists, Units.smul_def, IsUnit.unit_spec, u]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by simpa [← algebraMap_smul ℚ_[p]] using h⟩,
        fun ⟨y, hy, h⟩ ↦ ⟨y, hy, by simpa [← algebraMap_smul ℚ_[p]] using h⟩⟩
    exact heq ▸ Submodule.IsFullLattice.smul ℚ_[p] M u
  have hrank : Module.finrank ℤ_[p] N = Module.finrank ℤ_[p] L₀ := by
    rw [(Submodule.comapSubtypeEquivOfLe hpr_le).finrank_eq,
      Submodule.IsFullLattice.finrank_eq ℚ_[p] _,
      Submodule.IsFullLattice.finrank_eq ℚ_[p] L₀]
  obtain ⟨b', a, ab', hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq (latticeBasis L₀) hrank
  have ha_ne (i : Fin 2) : a i ≠ 0 :=
    fun hi ↦ ab'.ne_zero i (Subtype.coe_injective (by simp [hsnf i, hi]))
  let σ : Fin 2 ≃ Fin 2 :=
    if (a 0).valuation ≤ (a 1).valuation then Equiv.refl _ else Equiv.swap 0 1
  let c : Module.Basis (Fin 2) ℤ_[p] L₀ :=
    (b'.reindex σ.symm).unitsSMul (fun i ↦ PadicInt.unitCoeff (ha_ne (σ i)))
  have hval_le : (a (σ 0)).valuation ≤ (a (σ 1)).valuation := by
    dsimp [σ]; split_ifs with h <;> simp_all; omega
  let m₀ : ℕ := (a (σ 0)).valuation; let n : ℕ := (a (σ 1)).valuation - m₀
  have hp0 := p_padic_ne_zero p
  have hprM : (p : ℤ_[p]) ^ r • M = Submodule.span ℤ_[p] (Set.range fun i : Fin 2 ↦
      (p : ℚ_[p]) ^ (m₀ : ℤ) •
        ((if i = 0 then (1 : ℚ_[p]) else (p : ℚ_[p]) ^ n) • (c i : Fin 2 → ℚ_[p]))) := by
    have hmap := congrArg (Submodule.map (L₀.subtype.comp N.subtype))
      ((ab'.reindex σ.symm).span_eq.symm :
        (⊤ : Submodule ℤ_[p] N) = Submodule.span ℤ_[p] (Set.range (ab'.reindex σ.symm)))
    rw [Submodule.map_comp, Submodule.map_top, Submodule.range_subtype, Submodule.map_comap_subtype,
      inf_eq_right.2 hpr_le, Submodule.map_span, ← Set.range_comp] at hmap
    rw [hmap]; congr 1; refine congrArg Set.range (funext fun i ↦ ?_)
    have hci : ((L₀.subtype.comp N.subtype) (ab'.reindex σ.symm i) : Fin 2 → ℚ_[p]) =
        ((p : ℚ_[p]) ^ (a (σ i)).valuation) • (c i : Fin 2 → ℚ_[p]) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, Basis.coe_reindex,
        Equiv.symm_symm, hsnf (σ i), c, Module.Basis.unitsSMul_apply, SetLike.val_smul,
        Units.smul_def]
      conv_lhs => rw [PadicInt.unitCoeff_spec (ha_ne (σ i)), mul_comm, mul_smul]
      rfl
    rw [Function.comp_apply, hci]; fin_cases i
    · simp [m₀]
    · simp [m₀, n, smul_smul, zpow_natCast, ← pow_add, Nat.add_sub_of_le hval_le]
  obtain ⟨k, hk⟩ := unit_of_isBasis_extend (p := p) (b := c.extendOfIsFullLattice ℚ_[p])
  have hk' (j : Fin 2) :
      (k : M₂(ℚ_[p])) *ᵥ Pi.basisFun ℚ_[p] (Fin 2) j = (c j : Fin 2 → ℚ_[p]) := by
    simpa [Module.Basis.extendOfIsFullLattice_apply] using hk j
  let dn := diagOneElemUnit ℤ_[p] ℚ_[p] (pow_ne_zero n (p_ne_zero p))
  have hw_conj :
      (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] w).toAlgHom =
      (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] (k * dn)).toAlgHom := by
    ext A; rw [mem_conj_matrixOrder_iff_mulVec_mem, mem_conj_matrixOrder_iff_mulVec_mem]
    set M' := L₀.map
      ((Matrix.mulVecLin ((k * dn : M₂(ℚ_[p])ˣ) : M₂(ℚ_[p]))).restrictScalars ℤ_[p])
    have hM'_span : M' = Submodule.span ℤ_[p] (Set.range fun i : Fin 2 ↦
        (if i = 0 then (1 : ℚ_[p]) else (p : ℚ_[p]) ^ n) • (c i : Fin 2 → ℚ_[p])) := by
      simp only [M', L₀, standardPadicLattice, Submodule.map_span, ← Set.range_comp]
      congr 1; refine congrArg Set.range (funext fun i ↦ ?_)
      have hdn : (dn : M₂(ℚ_[p])) *ᵥ Pi.basisFun ℚ_[p] (Fin 2) i =
          (if i = 0 then (1 : ℚ_[p]) else (p : ℚ_[p]) ^ n) • Pi.basisFun ℚ_[p] (Fin 2) i := by
        ext j; fin_cases i <;> fin_cases j <;>
          simp [dn, Matrix.mulVec_single, coe_diagOneElemUnit_apply]
      dsimp only [Function.comp_def]
      rw [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply, Units.val_mul,
        ← Matrix.mulVec_mulVec, hdn, Matrix.mulVec_smul, hk' i]; rfl
    have hscale (v : Fin 2 → ℚ_[p]) : v ∈ M ↔ (p : ℚ_[p]) ^ (r - (m₀ : ℤ)) • v ∈ M' := by
      have hm₀M' : M'.map (((DistribSMul.toLinearMap ℚ_[p] (Fin 2 → ℚ_[p])
          ((p : ℚ_[p]) ^ (m₀ : ℤ)))).restrictScalars ℤ_[p]) = (p : ℤ_[p]) ^ r • M := by
        rw [hM'_span, map_zpow_span_eq, hprM]
      have hv_r : v ∈ M ↔ ((p : ℚ_[p]) ^ (r : ℤ)) • v ∈ (p : ℤ_[p]) ^ r • M := by
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨fun hv ↦ ⟨v, hv, by rw [zpow_natCast]; rfl⟩, fun ⟨y, hy, hy_eq⟩ ↦ ?_⟩
        have h0 := congrArg ((p : ℚ_[p]) ^ (-(r : ℤ)) • ·) hy_eq.symm
        rw [show (p : ℤ_[p]) ^ r • y = ((p : ℚ_[p]) ^ (r : ℤ)) • y from by
          rw [zpow_natCast]; rfl] at h0
        simp only [smul_smul, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_smul] at h0
        exact h0 ▸ hy
      rw [hv_r, ← hm₀M', Submodule.mem_map]
      simp only [LinearMap.coe_restrictScalars, DistribSMul.toLinearMap_apply]
      refine ⟨fun ⟨y, hy, hy_eq⟩ ↦ ?_, fun hv ↦ ⟨(p : ℚ_[p]) ^ (r - (m₀ : ℤ)) • v, hv, ?_⟩⟩
      · have hsmul := congrArg ((p : ℚ_[p]) ^ (-(m₀ : ℤ)) • ·) hy_eq
        simp only [smul_smul, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_smul] at hsmul
        rw [show -(m₀ : ℤ) + r = r - m₀ by omega] at hsmul; exact hsmul ▸ hy
      · rw [smul_smul, ← zpow_add₀ hp0, show (m₀ : ℤ) + (r - m₀) = r by omega]
    exact stabilizer_iff_of_zpow_smul p M M' (r - m₀) hscale A
  refine ⟨n, k, ?_⟩
  rw [hw_conj, map_conj_mul, localUpperEichlerOrder_eq_inf p n, map_conj_inf,
    conj_matrixOrder_eq_self_of_basis p hk']

private lemma isMaximalOrder_map_conj (u : M₂(ℚ_[p])ˣ)
    {O : Subalgebra ℤ_[p] M₂(ℚ_[p])} (hO : IsMaximalOrder ℚ_[p] O) :
    IsMaximalOrder ℚ_[p] (O.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom) :=
  map_conj_restrictScalars u O ▸ (isMaximalOrder_map_conjAlgEquiv_iff u).2 hO

/-- Uniqueness of the level `n` in Theorem Eo. -/
theorem eq_of_map_conjAlgEquiv_localUpperEichlerOrder_eq {n m : ℕ} {u v : M₂(ℚ_[p])ˣ}
    (h : (localUpperEichlerOrder p n).map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom =
      (localUpperEichlerOrder p m).map
        (PaperLib.Units.conjAlgEquiv ℤ_[p] v).toAlgHom) : n = m := by
  let w := u⁻¹ * v
  have hconj : localUpperEichlerOrder p n =
      (localUpperEichlerOrder p m).map (PaperLib.Units.conjAlgEquiv ℤ_[p] w).toAlgHom := by
    have h1 := congrArg (Subalgebra.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u⁻¹).toAlgHom) h
    rwa [map_conj_inv_self, ← map_conj_mul] at h1
  let equivOver (k : ℕ) : Fin (k + 1) ≃ {Γ : Subalgebra ℤ_[p] M₂(ℚ_[p]) //
      IsMaximalOrder ℚ_[p] Γ ∧ localUpperEichlerOrder p k ≤ Γ} :=
    Equiv.ofBijective (fun j ↦ ⟨stepMaximalOrder p j.1, stepMaximalOrder_isMaximalOrder p j.1,
        (localUpperEichlerOrder_le_stepMaximalOrder_iff p k j.1).2 (Nat.lt_succ_iff.1 j.2)⟩)
      ⟨fun _ _ hab ↦ Fin.ext (stepMaximalOrder_injective p (congrArg Subtype.val hab)),
       fun ⟨_, hmax, hle⟩ ↦ by
         obtain ⟨j, hjk, rfl⟩ :=
           (isMaximalOrder_and_localUpperEichlerOrder_le_iff p).1 ⟨hmax, hle⟩
         exact ⟨⟨j, Nat.lt_succ_of_le hjk⟩, rfl⟩⟩
  let conjOver : {Γ : Subalgebra ℤ_[p] M₂(ℚ_[p]) //
      IsMaximalOrder ℚ_[p] Γ ∧ localUpperEichlerOrder p m ≤ Γ} ≃
      {Γ : Subalgebra ℤ_[p] M₂(ℚ_[p]) //
      IsMaximalOrder ℚ_[p] Γ ∧ localUpperEichlerOrder p n ≤ Γ} :=
    { toFun Γ := ⟨Γ.1.map (PaperLib.Units.conjAlgEquiv ℤ_[p] w).toAlgHom,
        isMaximalOrder_map_conj p w Γ.2.1, hconj ▸ Subalgebra.map_mono Γ.2.2⟩
      invFun Γ := ⟨Γ.1.map (PaperLib.Units.conjAlgEquiv ℤ_[p] w⁻¹).toAlgHom,
        isMaximalOrder_map_conj p w⁻¹ Γ.2.1,
        by have hle := Subalgebra.map_mono
             (f := (PaperLib.Units.conjAlgEquiv ℤ_[p] w⁻¹).toAlgHom) Γ.2.2
           conv_lhs at hle => rw [hconj]
           rwa [map_conj_inv_self] at hle⟩
      left_inv Γ := by ext1; exact map_conj_inv_self w Γ.1
      right_inv Γ := by ext1; exact map_conj_self_inv w Γ.1 }
  have hcard := Fintype.card_congr (((equivOver m).trans conjOver).trans (equivOver n).symm)
  simp only [Fintype.card_fin] at hcard; omega

/-- **Theorem Eo (`[Voi21, p.372]`)**: for any `ℤ_[p]`-subalgebra `O` of `M₂(ℚ_[p])`, TFAE:
1. `IsEichlerOrder ℚ_[p] O`.
2. `∃! n : ℕ, ∃ u : M₂(ℚ_[p])ˣ, O = conj_u(localUpperEichlerOrder p n)`.
3. `∃! P : Sym2 ..., (∀ Γ ∈ P, IsMaximalOrder ℚ_[p] Γ) ∧`
   `O = Sym2.lift ⟨(· ⊓ ·), inf_comm⟩ P`. -/
theorem tfae_isEichlerOrder_matrix_two_padicInt (O : Subalgebra ℤ_[p] M₂(ℚ_[p])) :
    List.TFAE [IsEichlerOrder ℚ_[p] O,
      ∃! n : ℕ, ∃ u : M₂(ℚ_[p])ˣ,
        O = (localUpperEichlerOrder p n).map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom,
      ∃! P : Sym2 (Subalgebra ℤ_[p] M₂(ℚ_[p])), (∀ Γ ∈ P, IsMaximalOrder ℚ_[p] Γ) ∧
        O = Sym2.lift ⟨(· ⊓ ·), inf_comm⟩ P] := by
  tfae_have 1 → 2 := by
    intro hO; obtain ⟨O₁, O₂, hO₁, hO₂, rfl⟩ := isEichlerOrder_iff.1 hO
    obtain ⟨u₁, rfl⟩ := isMaximalOrder_iff_exists_eq_conj_matrixOrder.1 hO₁
    obtain ⟨u₂, rfl⟩ := isMaximalOrder_iff_exists_eq_conj_matrixOrder.1 hO₂
    have hw : (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
          (PaperLib.Units.conjAlgEquiv ℤ_[p] u₂).toAlgHom =
        ((matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).map
          (PaperLib.Units.conjAlgEquiv ℤ_[p] (u₁⁻¹ * u₂)).toAlgHom).map
            (PaperLib.Units.conjAlgEquiv ℤ_[p] u₁).toAlgHom := by
      rw [← map_conj_mul]; simp
    rw [hw, ← map_conj_inf u₁]
    obtain ⟨n, k, hnk⟩ := exists_eq_conj_localUpperEichlerOrder_of_inf_conj p (u₁⁻¹ * u₂)
    rw [hnk, ← map_conj_mul]
    exact ⟨n, ⟨u₁ * k, rfl⟩,
      fun m ⟨v, hv⟩ ↦ (eq_of_map_conjAlgEquiv_localUpperEichlerOrder_eq p hv).symm⟩
  tfae_have 2 → 3 := by
    rintro ⟨n, ⟨u, rfl⟩, _⟩
    let M₁ := (stepMaximalOrder p 0).map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom
    let M₂ := (stepMaximalOrder p n).map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom
    refine ⟨s(M₁, M₂), ⟨fun Γ hΓ ↦ ?_, ?_⟩, fun P' ⟨hP'max, hP'eq⟩ ↦ ?_⟩
    · rw [Sym2.mem_iff] at hΓ; rcases hΓ with rfl | rfl
      · exact isMaximalOrder_map_conj p u (stepMaximalOrder_isMaximalOrder p 0)
      · exact isMaximalOrder_map_conj p u (stepMaximalOrder_isMaximalOrder p n)
    · rw [Sym2.lift_mk]; dsimp only [M₁, M₂]
      rw [← map_conj_inf u, ← localUpperEichlerOrder_eq_inf_stepMaximalOrder]
    · induction P' using Sym2.ind with
      | _ O₁ O₂ =>
        rw [Sym2.lift_mk] at hP'eq
        let O₁' := O₁.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u⁻¹).toAlgHom
        let O₂' := O₂.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u⁻¹).toAlgHom
        have hO₁' : IsMaximalOrder ℚ_[p] O₁' :=
          isMaximalOrder_map_conj p u⁻¹ (hP'max O₁ (Sym2.mem_mk_left _ _))
        have hO₂' : IsMaximalOrder ℚ_[p] O₂' :=
          isMaximalOrder_map_conj p u⁻¹ (hP'max O₂ (Sym2.mem_mk_right _ _))
        have heq_loc : localUpperEichlerOrder p n = O₁' ⊓ O₂' := by
          have hmap := congrArg
            (Subalgebra.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u⁻¹).toAlgHom) hP'eq
          rwa [map_conj_inv_self, map_conj_inf] at hmap
        simpa [Sym2.map_mk, M₁, M₂, O₁', O₂', map_conj_self_inv] using
          congrArg (Sym2.map (Subalgebra.map (PaperLib.Units.conjAlgEquiv ℤ_[p] u).toAlgHom))
            ((localUpperEichlerOrder_eq_inf_maximal_iff p n hO₁' hO₂').1 heq_loc)
  tfae_have 3 → 1 := by
    rintro ⟨P, ⟨hmax, heq⟩, _⟩; induction P using Sym2.ind with
    | _ O₁ O₂ => rw [Sym2.lift_mk] at heq; exact isEichlerOrder_iff.2 ⟨O₁, O₂,
        hmax O₁ (Sym2.mem_mk_left _ _), hmax O₂ (Sym2.mem_mk_right _ _), heq⟩
  tfae_finish

end TheoremEo

/-! ### 4. Concrete `2`-adic witnesses separating maximal, Eichler, and non-Eichler orders -/

section ConcreteWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- The `ℤ_[p]`-order `ℤ_[p] + p M₂(ℤ_[p]) ⊆ M₂(ℚ_[p])`. -/
noncomputable def scalarPlusPrimeMatrixOrder : Subalgebra ℤ_[p] M₂(ℚ_[p]) where
  carrier := {A : M₂(ℚ_[p]) | ∃ r : ℤ_[p], ∃ B ∈ matrixOrder ℤ_[p] ℚ_[p] (Fin 2),
    A = algebraMap ℤ_[p] M₂(ℚ_[p]) r + (p : ℤ_[p]) • B}
  mul_mem' := by
    rintro _ _ ⟨r₁, B₁, hB₁, rfl⟩ ⟨r₂, B₂, hB₂, rfl⟩
    let M₀ := matrixOrder ℤ_[p] ℚ_[p] (Fin 2)
    refine ⟨r₁ * r₂, r₁ • B₂ + r₂ • B₁ + (p : ℤ_[p]) • (B₁ * B₂), M₀.add_mem
      (M₀.add_mem (M₀.smul_mem hB₂ r₁) (M₀.smul_mem hB₁ r₂))
      (M₀.smul_mem (M₀.mul_mem hB₁ hB₂) (p : ℤ_[p])), ?_⟩
    simp only [map_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      Algebra.algebraMap_eq_smul_one, one_mul, mul_one]; module
  add_mem' := by
    rintro _ _ ⟨r₁, B₁, hB₁, rfl⟩ ⟨r₂, B₂, hB₂, rfl⟩
    refine ⟨r₁ + r₂, B₁ + B₂, (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).add_mem hB₁ hB₂, ?_⟩
    rw [map_add, smul_add]; abel
  algebraMap_mem' r := ⟨r, 0, (matrixOrder ℤ_[p] ℚ_[p] (Fin 2)).zero_mem, by simp⟩

/-- Explicit membership characterization of `scalarPlusPrimeMatrixOrder p`. -/
theorem mem_scalarPlusPrimeMatrixOrder_iff {A : M₂(ℚ_[p])} :
    A ∈ scalarPlusPrimeMatrixOrder p ↔ ∃ r : ℤ_[p], ∃ B ∈ matrixOrder ℤ_[p] ℚ_[p] (Fin 2),
      A = algebraMap ℤ_[p] M₂(ℚ_[p]) r + (p : ℤ_[p]) • B := Iff.rfl

/-- `scalarPlusPrimeMatrixOrder p` is a `ℤ_[p]`-order in `M₂(ℚ_[p])`. -/
theorem scalarPlusPrimeMatrixOrder_isOrder : IsOrder ℚ_[p] (scalarPlusPrimeMatrixOrder p) := by
  let M₀ := matrixOrder ℤ_[p] ℚ_[p] (Fin 2)
  have hle : (scalarPlusPrimeMatrixOrder p).toSubmodule ≤ M₀.toSubmodule :=
    fun _ ⟨r, B, hB, hr⟩ ↦ hr ▸ M₀.add_mem (M₀.algebraMap_mem r) (M₀.smul_mem hB (p : ℤ_[p]))
  refine isOrder_iff.2 ⟨Module.Finite.iff_fg.2
    ((Module.Finite.iff_fg.1 (matrixOrder_isOrder ℤ_[p] ℚ_[p] (Fin 2)).finite).of_le hle),
    eq_top_iff.2 fun A hA ↦ by
      clear hA
      have hmem : A ∈ Submodule.span ℚ_[p] (M₀ : Set M₂(ℚ_[p])) :=
        (matrixOrder_isOrder ℤ_[p] ℚ_[p] (Fin 2)).span_eq_top.symm ▸ Submodule.mem_top
      induction hmem using Submodule.span_induction with
      | mem B hB =>
        have hsmul : ((p : ℚ_[p])⁻¹) • ((p : ℤ_[p]) • B) = B := by
          ext i j; rw [Matrix.smul_apply, Matrix.smul_apply, padicInt_smul_padic, smul_eq_mul,
            PadicInt.coe_natCast, ← mul_assoc, inv_mul_cancel₀ (p_padic_ne_zero p), one_mul]
        exact hsmul ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, B, hB, by simp⟩)
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c _ _ hx => exact Submodule.smul_mem _ c hx⟩

/-- `scalarPlusPrimeMatrixOrder p` is not an Eichler `ℤ_[p]`-order in `M₂(ℚ_[p])`. -/
theorem not_isEichlerOrder_scalarPlusPrimeMatrixOrder :
    ¬IsEichlerOrder ℚ_[p] (scalarPlusPrimeMatrixOrder p) := by
  intro hE
  obtain ⟨n, ⟨u, hu⟩, -⟩ := ((tfae_isEichlerOrder_matrix_two_padicInt p _).out 1 2).1 hE
  let e00 : M₂(ℚ_[p]) := Matrix.single 0 0 1
  let E : M₂(ℚ_[p]) := (PaperLib.Units.conjAlgEquiv ℤ_[p] u) e00
  have he00 : e00 ∈ localUpperEichlerOrder p n := mem_localUpperEichlerOrder_iff.2
    ⟨⟨1, by simp [e00]⟩, ⟨0, by simp [e00]⟩, ⟨0, by simp [e00]⟩, ⟨0, by simp [e00]⟩⟩
  have hE_det : E.det = 0 := by
    simp [E, PaperLib.Units.conjAlgEquiv_apply, Matrix.det_mul, e00, Matrix.det_fin_two]
  have hE_tr : E.trace = 1 := by
    simp [E, PaperLib.Units.conjAlgEquiv_apply,
      Matrix.trace_mul_comm ((u : M₂(ℚ_[p])) * e00), ← mul_assoc, e00]
  have hE_mem : E ∈ scalarPlusPrimeMatrixOrder p := hu ▸ ⟨e00, he00, rfl⟩
  obtain ⟨r, B, hB, hE_eq⟩ := (mem_scalarPlusPrimeMatrixOrder_iff p).1 hE_mem
  rw [mem_matrixOrder_iff] at hB
  obtain ⟨b00, hb00⟩ := hB 0 0; obtain ⟨b01, hb01⟩ := hB 0 1
  obtain ⟨b10, hb10⟩ := hB 1 0; obtain ⟨b11, hb11⟩ := hB 1 1
  have entry (i j : Fin 2) (b : ℤ_[p]) (hb : algebraMap ℤ_[p] ℚ_[p] b = B i j) :
      (E i j : ℚ_[p]) = ((if i = j then r else 0) + (p : ℤ_[p]) * b : ℤ_[p]) := by
    rw [hE_eq, Matrix.add_apply, Matrix.smul_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply, padicInt_smul_padic, padicInt_smul_padic, ← hb,
      PadicInt.algebraMap_apply]; by_cases hij : i = j <;> simp [hij]
  have hdetZ : (r + (p : ℤ_[p]) * b00) * (r + (p : ℤ_[p]) * b11) -
      ((p : ℤ_[p]) * b01) * ((p : ℤ_[p]) * b10) = 0 := by
    apply PadicInt.coe_inj.1; rw [Matrix.det_fin_two] at hE_det
    simpa [entry 0 0 b00 hb00, entry 0 1 b01 hb01, entry 1 0 b10 hb10, entry 1 1 b11 hb11]
      using hE_det
  have hp_dvd_r : (p : ℤ_[p]) ∣ r := (PadicInt.irreducible_p.prime.dvd_or_dvd
    ⟨b01 * ((p : ℤ_[p]) * b10) - r * b11 - b00 * r - (p : ℤ_[p]) * b00 * b11,
      by linear_combination hdetZ⟩).elim id id
  have htrZ : (r + (p : ℤ_[p]) * b00) + (r + (p : ℤ_[p]) * b11) = 1 := by
    apply PadicInt.coe_inj.1; rw [Matrix.trace_fin_two] at hE_tr
    simpa [entry 0 0 b00 hb00, entry 1 1 b11 hb11] using hE_tr
  exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one (htrZ ▸
    dvd_add (dvd_add hp_dvd_r (dvd_mul_right _ _)) (dvd_add hp_dvd_r (dvd_mul_right _ _))))

/-- At `p = 2` and `n = 0`, `localUpperEichlerOrder 2 0` is maximal in `M₂(ℚ_[2])`. -/
theorem localUpperEichlerOrder_two_zero_isMaximalOrder :
    IsMaximalOrder ℚ_[2] (localUpperEichlerOrder 2 0) :=
  localUpperEichlerOrder_zero_isMaximalOrder 2

/-- At `p = 2` and `n = 1`, `localUpperEichlerOrder 2 1` is nontrivial, Eichler, not maximal. -/
theorem localUpperEichlerOrder_two_one_isEichlerOrder_and_not_isMaximalOrder :
    Nontrivial (localUpperEichlerOrder 2 1) ∧ IsEichlerOrder ℚ_[2] (localUpperEichlerOrder 2 1) ∧
    ¬IsMaximalOrder ℚ_[2] (localUpperEichlerOrder 2 1) :=
  ⟨inferInstance, isEichlerOrder_localUpperEichlerOrder 2 1,
    not_isMaximalOrder_localUpperEichlerOrder_of_pos 2 one_pos⟩

/-- At `p = 2`, `scalarPlusPrimeMatrixOrder 2` (`ℤ_[2] + 2 M₂(ℤ_[2])`) is nontrivial, an order,
and not Eichler. -/
theorem scalarPlusPrimeMatrixOrder_two_isOrder_and_not_isEichlerOrder :
    Nontrivial (scalarPlusPrimeMatrixOrder 2) ∧ IsOrder ℚ_[2] (scalarPlusPrimeMatrixOrder 2) ∧
    ¬IsEichlerOrder ℚ_[2] (scalarPlusPrimeMatrixOrder 2) :=
  ⟨inferInstance, scalarPlusPrimeMatrixOrder_isOrder 2,
    not_isEichlerOrder_scalarPlusPrimeMatrixOrder 2⟩

end ConcreteWitnesses

end IntegralOrder
