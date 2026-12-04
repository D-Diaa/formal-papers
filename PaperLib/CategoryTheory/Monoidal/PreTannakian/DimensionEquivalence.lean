/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.PreTannakian.SchurFunctor
public import PaperLib.CategoryTheory.PreTannakian.SuperVec
import PaperLib.CategoryTheory.Monoidal.YangBaxterDimension
import PaperLib.CategoryTheory.PreTannakian.TraceAdditivity
import Mathlib.CategoryTheory.Simple

/-!
# Exterior-Power Vanishing and Non-Negative Integer Categorical Dimension

Over a characteristic-zero field `k`, let `C` be an abelian, `k`-linear, rigid symmetric monoidal
category with `k`-bilinear tensor product and bijective unit homomorphism
`algebraMap k (End (𝟙_ C))` (in particular, any pre-Tannakian category over `k`, or over an
algebraically closed field `k` of characteristic zero). Following Deligne (1990 §7) and
Deligne (2002 §1), this file proves unconditionally under standard Lean axioms the equivalence
between vanishing of categorical exterior powers and non-negative integer categorical dimensions:

1. **Unconditional integer dimensions from exterior- or symmetric-power vanishing**:
   * `existsUnique_nat_scalarDim_eq_of_isZero_exteriorPowerObj`: if `Λ^n X = 0`, then there is a
     unique `m < n` with `scalarDim X = m`.
   * `scalarDim_eq_nat_of_isZero_exteriorPowerObj_succ`: if `Λ^{d + 1} X = 0` and `Λ^d X ≠ 0`, then
     `scalarDim X = d` and `Λ^m X ≠ 0` for all `m ≤ d`.
   * Dual statements `existsUnique_nat_scalarDim_eq_neg_of_isZero_symmetricPowerObj` and
     `scalarDim_eq_neg_nat_of_isZero_symmetricPowerObj_succ` for categorical symmetric powers.
2. **Deligne's dimension-`(-2)` subquotient obstruction**:
   * `exists_subquotient_scalarDim_eq_neg_two_of_scalarDim_eq_zero`: any nonzero object `X` with
     `scalarDim X = 0` gives rise to a subquotient `Q` of `X ⊗ Xᘁ` with `scalarDim Q = -2`.
   * `isZero_of_scalarDim_eq_zero_of_forall_scalarDim_ne_neg_two`: if no object of `C` has scalar
     dimension `-2` (in particular, if every object has dimension in `ℕ`), then every object of
     scalar dimension `0` is a zero object.
3. **Deligne's global equivalence, sharp Schur vanishing, and top exterior power invertibility**:
   * `forall_exists_isZero_exteriorPowerObj_iff_forall_exists_nat_scalarDim`:
     `(∀ X, ∃ n, IsZero (Λ^n X)) ↔ (∀ X, ∃ d : ℕ, scalarDim X = d)`.
   * `isZero_exteriorPowerObj_iff_lt_of_forall_nat_scalarDim`: under the global condition,
     `IsZero (Λ^n X) ↔ d < n` whenever `scalarDim X = d`.
   * `isZero_schurObj_iff_colLen_gt_of_forall_nat_scalarDim`: under the global condition, for every
     partition `μ ⊢ n`, `IsZero (S_μ X) ↔ d < (YoungDiagram.ofPartition μ).colLen 0`.
   * `topExteriorPowerObjTensorRightDualIso`: the top exterior power `L = Λ^d X` is
     tensor-invertible, `L ⊗ Lᘁ ≅ 𝟙_ C`.
4. **Sharpness in super-vector spaces and canonical Tannakian witnesses**:
   * `superVec_evenOddLine_scalarDim_zero_not_isZero_exteriorPower`: in `SuperVecCat k`, the
     object `𝟙_ (SuperVecCat k) ⊞ SuperVecCat.oddLine k` (`k^{1|1}`) has scalar dimension `0 ∈ ℕ`
     yet is nonzero and has nonvanishing exterior powers in every degree, while
     `Sym^n (oddLine k) = 0` for all `2 ≤ n`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open scoped BigOperators ZeroObject

namespace PaperLib.CategoryTheory.Monoidal.PreTannakian

universe u v w

/-! ### 1. Unconditional Integer Dimension from Exterior-Power or Symmetric-Power Vanishing -/

section UnconditionalForward

variable (k : Type u) [Field k] [CharZero k]
variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [SymmetricCategory C] [RigidCategory C]

/-- If `Λ^n X` is zero, then there exists a unique natural number `m < n` such that
`scalarDim hbij X = (m : k)`. -/
theorem existsUnique_nat_scalarDim_eq_of_isZero_exteriorPowerObj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} {n : ℕ}
    (h : IsZero (CategoryTheory.exteriorPowerObj k X n)) :
    ∃! m : ℕ, m < n ∧ scalarDim hbij X = (m : k) := by
  have hdim : scalarDim hbij (CategoryTheory.exteriorPowerObj k X n) = 0 :=
    scalarDim_zero_obj hbij h
  rw [scalarDim_exteriorPowerObj k hbij X n] at hdim
  have hfac : (n.factorial : k)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hprod : ∏ i ∈ Finset.range n, (scalarDim hbij X - (i : k)) = 0 :=
    (mul_eq_zero.mp hdim).resolve_left hfac
  obtain ⟨m, hm_mem, hm_zero⟩ := Finset.prod_eq_zero_iff.mp hprod
  refine ⟨m, ⟨Finset.mem_range.mp hm_mem, sub_eq_zero.mp hm_zero⟩, ?_⟩
  rintro m' ⟨_, hm'⟩
  exact Nat.cast_injective (hm'.symm.trans (sub_eq_zero.mp hm_zero))

/-- If `Λ^{d + 1} X = 0` and `Λ^d X ≠ 0`, then `scalarDim hbij X = (d : k)` and
`Λ^m X ≠ 0` for every `m ≤ d`. -/
theorem scalarDim_eq_nat_of_isZero_exteriorPowerObj_succ
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} {d : ℕ}
    (hsucc : IsZero (CategoryTheory.exteriorPowerObj k X (d + 1)))
    (hd : ¬ IsZero (CategoryTheory.exteriorPowerObj k X d)) :
    scalarDim hbij X = (d : k) ∧
      ∀ m ≤ d, ¬ IsZero (CategoryTheory.exteriorPowerObj k X m) := by
  have ha_succ : CategoryTheory.antisymmetrizerLinear k X (d + 1) = 0 :=
    (CategoryTheory.isZero_exteriorPowerObj_iff k X (d + 1)).mp hsucc
  have ha_d : CategoryTheory.antisymmetrizerLinear k X d ≠ 0 := fun hz ↦
    hd ((CategoryTheory.isZero_exteriorPowerObj_iff k X d).mpr hz)
  have htr : leftPartialTrace X (CategoryTheory.antisymmetrizerLinear k X (d + 1)) = 0 := by
    rw [ha_succ, leftPartialTrace_zero]
  rw [leftPartialTrace_antisymmetrizerLinear hbij] at htr
  have hcoeff : (scalarDim hbij X - (d : k)) / ((d + 1 : ℕ) : k) = 0 :=
    (smul_eq_zero.mp htr).resolve_right ha_d
  have hden : ((d + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hdim : scalarDim hbij X = (d : k) :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hcoeff).resolve_right hden)
  refine ⟨hdim, fun m hm hzm ↦ ?_⟩
  have hzm_dim : scalarDim hbij (CategoryTheory.exteriorPowerObj k X m) = 0 :=
    scalarDim_zero_obj hbij hzm
  rw [scalarDim_exteriorPowerObj k hbij X m, hdim] at hzm_dim
  have hfac : (m.factorial : k)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  obtain ⟨i, hi_mem, hi_zero⟩ :=
    Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hzm_dim).resolve_left hfac)
  have hi_lt : i < d := lt_of_lt_of_le (Finset.mem_range.mp hi_mem) hm
  have hi_eq : d = i := Nat.cast_injective (sub_eq_zero.mp hi_zero)
  omega

/-- Dually, if `Sym^n X = 0`, then there exists a unique natural number `m < n` such that
`scalarDim hbij X = -(m : k)`. -/
theorem existsUnique_nat_scalarDim_eq_neg_of_isZero_symmetricPowerObj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} {n : ℕ}
    (h : IsZero (symmetricPowerObj k X n)) :
    ∃! m : ℕ, m < n ∧ scalarDim hbij X = -(m : k) := by
  have hdim : scalarDim hbij (symmetricPowerObj k X n) = 0 := scalarDim_zero_obj hbij h
  rw [scalarDim_symmetricPowerObj k hbij X n] at hdim
  have hfac : (n.factorial : k)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hprod : ∏ i ∈ Finset.range n, (scalarDim hbij X + (i : k)) = 0 :=
    (mul_eq_zero.mp hdim).resolve_left hfac
  obtain ⟨m, hm_mem, hm_zero⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hmeq : scalarDim hbij X = -(m : k) := eq_neg_of_add_eq_zero_left hm_zero
  refine ⟨m, ⟨Finset.mem_range.mp hm_mem, hmeq⟩, ?_⟩
  rintro m' ⟨_, hm'⟩
  have hneg : (-(m' : k)) = -(m : k) := hm'.symm.trans hmeq
  exact Nat.cast_injective (neg_inj.mp hneg)

/-- Dually, if `Sym^{d + 1} X = 0` and `Sym^d X ≠ 0`, then `scalarDim hbij X = -(d : k)` and
`Sym^m X ≠ 0` for every `m ≤ d`. -/
theorem scalarDim_eq_neg_nat_of_isZero_symmetricPowerObj_succ
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C} {d : ℕ}
    (hsucc : IsZero (symmetricPowerObj k X (d + 1)))
    (hd : ¬ IsZero (symmetricPowerObj k X d)) :
    scalarDim hbij X = -(d : k) ∧
      ∀ m ≤ d, ¬ IsZero (symmetricPowerObj k X m) := by
  have hs_succ : symmetrizerLinear k X (d + 1) = 0 :=
    (isZero_symmetricPowerObj_iff k X (d + 1)).mp hsucc
  have hs_d : symmetrizerLinear k X d ≠ 0 := fun hz ↦
    hd ((isZero_symmetricPowerObj_iff k X d).mpr hz)
  have htr : leftPartialTrace X (symmetrizerLinear k X (d + 1)) = 0 := by
    rw [hs_succ, leftPartialTrace_zero]
  rw [leftPartialTrace_symmetrizerLinear k hbij] at htr
  have hcoeff : (scalarDim hbij X + (d : k)) / ((d + 1 : ℕ) : k) = 0 :=
    (smul_eq_zero.mp htr).resolve_right hs_d
  have hden : ((d + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hdim : scalarDim hbij X = -(d : k) :=
    eq_neg_of_add_eq_zero_left ((div_eq_zero_iff.mp hcoeff).resolve_right hden)
  refine ⟨hdim, fun m hm hzm ↦ ?_⟩
  have hzm_dim : scalarDim hbij (symmetricPowerObj k X m) = 0 := scalarDim_zero_obj hbij hzm
  rw [scalarDim_symmetricPowerObj k hbij X m, hdim] at hzm_dim
  have hfac : (m.factorial : k)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  obtain ⟨i, hi_mem, hi_zero⟩ :=
    Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hzm_dim).resolve_left hfac)
  have hi_lt : i < d := lt_of_lt_of_le (Finset.mem_range.mp hi_mem) hm
  have hi_eq : (d : k) = (i : k) := by
    have : -(d : k) + (i : k) = 0 := hi_zero
    exact (eq_of_sub_eq_zero (by simpa [sub_eq_neg_add, add_comm] using this)).symm
  have := Nat.cast_injective hi_eq
  omega

end UnconditionalForward

/-! ### 2. Deligne's Dimension-`(-2)` Subquotient Obstruction -/

section DimensionNegTwoObstruction

variable {k : Type u} [Field k]
variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [RigidCategory C]

omit [SymmetricCategory C] in
private theorem isZero_of_coevaluation_eq_zero {X : C} (h : η_ X Xᘁ = 0) : IsZero X := by
  have hid : 𝟙 X = 0 := by
    have htri := ExactPairing.evaluation_coevaluation (X := X) (Y := Xᘁ)
    rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at htri
    calc
      𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
      _ = (λ_ X).inv ≫ 0 ≫ (ρ_ X).hom := by rw [← htri]
      _ = 0 := by simp
  exact ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.id_comp f, hid, zero_comp]⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.comp_id f, hid, comp_zero]⟩⟩⟩

private theorem isZero_of_braidedEvaluation_eq_zero {X : C}
    (h : (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = 0) : IsZero X := by
  have hev : ε_ X Xᘁ = 0 := by
    rw [← Category.id_comp (ε_ X Xᘁ), ← Iso.inv_hom_id (β_ X Xᘁ), Category.assoc, h, comp_zero]
  have hid : 𝟙 X = 0 := by
    have htri := ExactPairing.evaluation_coevaluation (X := X) (Y := Xᘁ)
    rw [hev, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at htri
    calc
      𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
      _ = (λ_ X).inv ≫ 0 ≫ (ρ_ X).hom := by rw [← htri]
      _ = 0 := by simp
  exact ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.id_comp f, hid, zero_comp]⟩⟩,
    fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.comp_id f, hid, comp_zero]⟩⟩⟩

omit [Abelian C] [MonoidalPreadditive C] in
private theorem coevaluation_comp_braidedEvaluation (X : C) :
    η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = TauCeti.quantumDim X :=
  (PaperLib.CategoryTheory.Braided.RigidTrace.symmetricDualQuantumDim_def X).symm.trans
    (PaperLib.CategoryTheory.Braided.RigidTrace.symmetricDualQuantumDim_eq_tauCeti_quantumDim X)

/-- **Deligne's dimension-`(-2)` subquotient lemma** (Deligne 1990 §7; Deligne 2002 §1.5): in an
abelian `k`-linear rigid symmetric monoidal category with `End (𝟙_ C) ≅ k`, if `X` is a nonzero
object with `scalarDim hbij X = 0`, then `X ⊗ Xᘁ` admits a subquotient `Q` (with `K ↪ X ⊗ Xᘁ`
and `K ↠ Q`) whose scalar categorical dimension is `-2`. -/
theorem exists_subquotient_scalarDim_eq_neg_two_of_scalarDim_eq_zero
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X : C}
    (hX : ¬ IsZero X) (hdim : scalarDim hbij X = 0) :
    ∃ (K Q : C) (ι : K ⟶ X ⊗ Xᘁ) (π : K ⟶ Q),
      Mono ι ∧ Epi π ∧ scalarDim hbij Q = -2 := by
  have _ : Simple (𝟙_ C) := CategoryTheory.simple_tensorUnit_of_bijective_algebraMap hbij
  let e : X ⊗ Xᘁ ⟶ 𝟙_ C := (β_ X Xᘁ).hom ≫ ε_ X Xᘁ
  have hη_ne : η_ X Xᘁ ≠ 0 := fun hz ↦ hX (isZero_of_coevaluation_eq_zero hz)
  have he_ne : e ≠ 0 := fun hz ↦ hX (isZero_of_braidedEvaluation_eq_zero hz)
  have _ : Mono (η_ X Xᘁ) := mono_of_ne_zero_from_simple hη_ne
  have _ : Epi e := epi_of_ne_zero_to_simple he_ne
  have hcomp : η_ X Xᘁ ≫ e = 0 := by
    change η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = 0
    rw [coevaluation_comp_braidedEvaluation, quantumDim_eq_scalarDim_smul hbij, hdim, zero_smul]
  let K : C := kernel e
  let j : 𝟙_ C ⟶ K := kernel.lift e (η_ X Xᘁ) hcomp
  have _ : Mono j := mono_of_mono_fac (kernel.lift_ι e (η_ X Xᘁ) hcomp)
  let Q : C := cokernel j
  have hS1 : (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e))
      inferInstance inferInstance
  have hS2 : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j))
      inferInstance inferInstance
  have h1 : scalarDim hbij (X ⊗ Xᘁ) = scalarDim hbij K + scalarDim hbij (𝟙_ C) :=
    scalarDim_shortExact hbij hS1
  have h2 : scalarDim hbij K = scalarDim hbij (𝟙_ C) + scalarDim hbij Q :=
    scalarDim_shortExact hbij hS2
  have hXX : scalarDim hbij (X ⊗ Xᘁ) = 0 := by
    rw [scalarDim_tensor, hdim, zero_mul]
  rw [hXX, scalarDim_unit] at h1
  rw [scalarDim_unit] at h2
  refine ⟨K, Q, kernel.ι e, cokernel.π j, inferInstance, inferInstance, ?_⟩
  linear_combination -h1 - h2

/-- If no object of `C` has scalar dimension `-2`, then every object of scalar dimension `0` is a
zero object. -/
theorem isZero_of_scalarDim_eq_zero_of_forall_scalarDim_ne_neg_two
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hno : ∀ Y : C, scalarDim hbij Y ≠ -2) {X : C} (hdim : scalarDim hbij X = 0) :
    IsZero X := by
  by_contra hX
  obtain ⟨_, Q, _, _, _, _, hQ⟩ :=
    exists_subquotient_scalarDim_eq_neg_two_of_scalarDim_eq_zero hbij hX hdim
  exact hno Q hQ

/-- Over a characteristic-zero field `k`, if every object of `C` has scalar dimension in `ℕ`, then
every object of scalar dimension `0` is a zero object. -/
theorem isZero_of_scalarDim_eq_zero_of_forall_nat_scalarDim [CharZero k]
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hnat : ∀ Y : C, ∃ d : ℕ, scalarDim hbij Y = (d : k)) {X : C} (hdim : scalarDim hbij X = 0) :
    IsZero X := by
  refine isZero_of_scalarDim_eq_zero_of_forall_scalarDim_ne_neg_two hbij ?_ hdim
  intro Y hY
  obtain ⟨d, hd⟩ := hnat Y
  have hsum : ((d + 2 : ℕ) : k) = 0 := by
    push_cast
    rw [← hd, hY]
    ring
  exact Nat.cast_ne_zero.mpr (by omega) hsum

end DimensionNegTwoObstruction

/-! ### 3. Deligne's Main Equivalence, Schur Vanishing, and Top Exterior Power Invertibility -/

section MainEquivalence

variable (k : Type u) [Field k] [CharZero k]
variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [SymmetricCategory C] [RigidCategory C]

/-- **Deligne's equivalence between exterior-power vanishing and non-negative integer categorical
dimensions** (Deligne 1990 §7; Deligne 2002 §1.7): in an abelian `k`-linear rigid symmetric
monoidal category over a characteristic-zero field `k` with `End (𝟙_ C) ≅ k`, every object has a
vanishing exterior power if and only if every object has scalar categorical dimension in `ℕ`. -/
theorem forall_exists_isZero_exteriorPowerObj_iff_forall_exists_nat_scalarDim
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    (∀ X : C, ∃ n : ℕ, IsZero (CategoryTheory.exteriorPowerObj k X n)) ↔
      (∀ X : C, ∃ d : ℕ, scalarDim hbij X = (d : k)) := by
  constructor
  · intro h X
    obtain ⟨n, hn⟩ := h X
    obtain ⟨d, ⟨_, hd⟩, _⟩ := existsUnique_nat_scalarDim_eq_of_isZero_exteriorPowerObj k hbij hn
    exact ⟨d, hd⟩
  · intro h X
    obtain ⟨d, hd⟩ := h X
    refine ⟨d + 1, isZero_of_scalarDim_eq_zero_of_forall_nat_scalarDim hbij h ?_⟩
    rw [scalarDim_exteriorPowerObj k hbij X (d + 1), hd]
    have hzero : ∏ i ∈ Finset.range (d + 1), ((d : k) - (i : k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self d)) (sub_self (d : k))
    rw [hzero, mul_zero]

/-- Exact exterior-power vanishing criterion: if every object of `C` has dimension in `ℕ` and
`scalarDim hbij X = (d : k)`, then `Λ^n X = 0 ↔ d < n`. -/
theorem isZero_exteriorPowerObj_iff_lt_of_forall_nat_scalarDim
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hnat : ∀ Y : C, ∃ m : ℕ, scalarDim hbij Y = (m : k))
    {X : C} {d : ℕ} (hX : scalarDim hbij X = (d : k)) (n : ℕ) :
    IsZero (CategoryTheory.exteriorPowerObj k X n) ↔ d < n := by
  constructor
  · intro hz
    obtain ⟨m, ⟨hmn, hm⟩, _⟩ := existsUnique_nat_scalarDim_eq_of_isZero_exteriorPowerObj k hbij hz
    have hdm : d = m := Nat.cast_injective (hX.symm.trans hm)
    rwa [hdm]
  · intro hdn
    refine isZero_of_scalarDim_eq_zero_of_forall_nat_scalarDim hbij hnat ?_
    rw [scalarDim_exteriorPowerObj k hbij X n, hX]
    have hzero : ∏ i ∈ Finset.range n, ((d : k) - (i : k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hdn) (sub_self (d : k))
    rw [hzero, mul_zero]

/-- Exact Schur-functor vanishing criterion: if every object of `C` has dimension in `ℕ` and
`scalarDim hbij X = (d : k)`, then for every partition `μ ⊢ n`,
`S_μ(X) = 0 ↔ d < (YoungDiagram.ofPartition μ).colLen 0`. -/
theorem isZero_schurObj_iff_colLen_gt_of_forall_nat_scalarDim
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hnat : ∀ Y : C, ∃ m : ℕ, scalarDim hbij Y = (m : k))
    {X : C} {d : ℕ} (hX : scalarDim hbij X = (d : k)) {n : ℕ} (μ : n.Partition) :
    IsZero (schurObj k X μ) ↔ d < (YoungDiagram.ofPartition μ).colLen 0 := by
  let D : YoungDiagram := YoungDiagram.ofPartition μ
  constructor
  · intro hz
    have hdim : scalarDim hbij (schurObj k X μ) = 0 := scalarDim_zero_obj hbij hz
    rw [scalarDim_schurObj k hbij X μ, hX] at hdim
    obtain ⟨c, hc_mem, hc_zero⟩ := Finset.prod_eq_zero_iff.mp hdim
    have hhook_ne : ((D.hookLength c : ℕ) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (YoungDiagram.hookLength_pos D c).ne'
    have hnum : (d : k) + (c.2 : k) - (c.1 : k) = 0 :=
      (div_eq_zero_iff.mp hc_zero).resolve_right hhook_ne
    have hnat_eq : d + c.2 = c.1 := by
      apply Nat.cast_injective (R := k)
      push_cast
      exact sub_eq_zero.mp hnum
    have hcD : c ∈ D := by simpa [D] using hc_mem
    have hd0 : (d, 0) ∈ D := D.isLowerSet (show (d, 0) ≤ c from ⟨by omega, Nat.zero_le _⟩) hcD
    exact D.mem_iff_lt_colLen.mp hd0
  · intro hlt
    have hzero : IsZero (CategoryTheory.exteriorPowerObj k X (d + 1)) :=
      (isZero_exteriorPowerObj_iff_lt_of_forall_nat_scalarDim k hbij hnat hX (d + 1)).mpr
        (Nat.lt_succ_self d)
    exact isZero_schurObj_of_isZero_exteriorPowerObj k hzero (Nat.succ_le_of_lt hlt)

/-- **Invertibility of the top exterior power** (Deligne 1990 §7; Deligne 2002 §1.7): if every
object of `C` has dimension in `ℕ` and `scalarDim hbij X = (d : k)`, then the top exterior power
`L = Λ^d X` satisfies `L ⊗ Lᘁ ≅ 𝟙_ C` via the braided evaluation morphism. -/
noncomputable def topExteriorPowerObjTensorRightDualIso
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hnat : ∀ Y : C, ∃ m : ℕ, scalarDim hbij Y = (m : k))
    {X : C} {d : ℕ} (hX : scalarDim hbij X = (d : k)) :
    CategoryTheory.exteriorPowerObj k X d ⊗ (CategoryTheory.exteriorPowerObj k X d)ᘁ ≅ 𝟙_ C := by
  let L : C := CategoryTheory.exteriorPowerObj k X d
  have hL : scalarDim hbij L = 1 := by
    rw [scalarDim_exteriorPowerObj k hbij X d, hX]
    have hprod : ∏ i ∈ Finset.range d, ((d : k) - (i : k)) = (d.factorial : k) := by
      have hnat_prod : ∀ m : ℕ, ∏ i ∈ Finset.range m, (m - i) = m.factorial := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
          simp_rw [Nat.succ_sub_succ]
          rw [ih, mul_comm]
      rw [← hnat_prod d, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hi))]
    rw [hprod, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]
  let e : L ⊗ Lᘁ ⟶ 𝟙_ C := (β_ L Lᘁ).hom ≫ ε_ L Lᘁ
  have hcomp : η_ L Lᘁ ≫ e = 𝟙 (𝟙_ C) := by
    change η_ L Lᘁ ≫ (β_ L Lᘁ).hom ≫ ε_ L Lᘁ = 𝟙 (𝟙_ C)
    rw [coevaluation_comp_braidedEvaluation, quantumDim_eq_scalarDim_smul hbij, hL, one_smul]
  have hse : SplitEpi e := ⟨η_ L Lᘁ, hcomp⟩
  have _ : Epi e := hse.epi
  have hS : (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel e))
      inferInstance inferInstance
  have hKdim : scalarDim hbij (kernel e) = 0 := by
    have hadd := scalarDim_shortExact hbij hS
    rw [scalarDim_tensor, scalarDim_rightDual, hL, scalarDim_unit, mul_one] at hadd
    linear_combination -hadd
  have hKzero : IsZero (kernel e) :=
    isZero_of_scalarDim_eq_zero_of_forall_nat_scalarDim hbij hnat hKdim
  have hι : kernel.ι e = 0 := hKzero.eq_of_src (kernel.ι e) 0
  have _ : Mono e := Preadditive.mono_of_kernel_zero hι
  have _ : IsIso e := isIso_of_mono_of_epi e
  exact asIso e

/-- `IsPreTannakian` specialization of Deligne's global equivalence between exterior-power vanishing
and non-negative integer scalar categorical dimensions (in particular applicable over any
algebraically closed field `k` of characteristic zero). -/
theorem IsPreTannakian.forall_exists_isZero_exteriorPowerObj_iff_forall_exists_nat_scalarDim
    [IsPreTannakian k C] :
    (∀ X : C, ∃ n : ℕ, IsZero (CategoryTheory.exteriorPowerObj k X n)) ↔
      (∀ X : C, ∃ d : ℕ, IsPreTannakian.scalarDim k C X = (d : k)) := by
  have h :=
    PreTannakian.forall_exists_isZero_exteriorPowerObj_iff_forall_exists_nat_scalarDim k
      (IsPreTannakian.bijective_algebraMap_end_unit (k := k) (C := C))
  simpa only [scalarDim_eq_isPreTannakian_scalarDim] using h

end MainEquivalence

/-! ### 4. Sharpness in Super-Vector Spaces and Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

variable (k : Type u) [Field k] [CharZero k]

/-- On `SuperVecCat.oddLine k` over a characteristic-zero field `k`, every symmetric power of
degree `n ≥ 2` vanishes (dual to `Λ^n (𝟙_ C) = 0` for `n ≥ 2`). -/
theorem isZero_symmetricPowerObj_oddLine {n : ℕ} (hn : 2 ≤ n) :
    IsZero (symmetricPowerObj k (SuperVecCat.oddLine k) n) := by
  rw [isZero_symmetricPowerObj_iff, symmetrizerLinear_def]
  have hsum : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k) = 0 := by
    let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hs_sign : Equiv.Perm.sign s = -1 :=
      Equiv.Perm.sign_swap (by intro h; simp [Fin.ext_iff] at h)
    have hshift :
        (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k)) =
          -(∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k)) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft s)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [hs_sign]
    have h2 : (2 : k) * ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hterms :
      (∑ σ : Equiv.Perm (Fin n), TauCeti.tensorPowPerm (SuperVecCat.oddLine k) n σ) =
        (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : k)) •
          𝟙 (TauCeti.tensorPow (SuperVecCat.oddLine k) n) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [SuperVecCat.tensorPowPerm_oddLine, Int.cast_smul_eq_zsmul]
  rw [hterms, hsum, zero_smul, smul_zero]

/-- **Sharpness of Deligne's global hypothesis in super-vector spaces**: in the pre-Tannakian
category `SuperVecCat k` over a characteristic-zero field `k`, the super-vector space
`X = 𝟙_ (SuperVecCat k) ⊞ SuperVecCat.oddLine k` (`k^{1|1}`) has scalar categorical dimension
`0 ∈ ℕ`, yet is nonzero and satisfies `¬ IsZero (Λ^n X)` for every `n : ℕ`. Thus the global
non-negativity assumption (or absence of objects of dimension `-2`) in
`forall_exists_isZero_exteriorPowerObj_iff_forall_exists_nat_scalarDim` cannot be dropped in favor
of checking `scalarDim X ∈ ℕ` for the single object `X`. -/
theorem superVec_evenOddLine_scalarDim_zero_not_isZero_exteriorPower :
    let X : SuperVecCat k := 𝟙_ (SuperVecCat k) ⊞ SuperVecCat.oddLine k
    IsPreTannakian.scalarDim k (SuperVecCat k) X = 0 ∧
      ¬ IsZero X ∧
      (∀ n : ℕ, ¬ IsZero (CategoryTheory.exteriorPowerObj k X n)) ∧
      IsZero (symmetricPowerObj k (SuperVecCat.oddLine k) 2) := by
  let X : SuperVecCat k := 𝟙_ (SuperVecCat k) ⊞ SuperVecCat.oddLine k
  have hdim : IsPreTannakian.scalarDim k (SuperVecCat k) X = 0 := by
    rw [← scalarDim_eq_isPreTannakian_scalarDim, scalarDim_biprod, scalarDim_unit,
      scalarDim_eq_isPreTannakian_scalarDim, SuperVecCat.scalarDim_oddLine]
    ring
  have hret : Retract (SuperVecCat.oddLine k) X :=
    { i := biprod.inr
      r := biprod.snd
      retract := biprod.inr_snd }
  have hne : ¬ IsZero X := fun hX ↦
    SuperVecCat.not_isZero_exteriorPowerObj_oddLine k 1
      ((CategoryTheory.isZero_exteriorPowerObj_iff k _ 1).mpr
        (hret.antisymmetrizerLinear_eq_zero k
          ((CategoryTheory.isZero_exteriorPowerObj_iff k X 1).mp
            (IsZero.of_iso hX (CategoryTheory.exteriorPowerObjOneIso k X)))))
  have hext : ∀ n : ℕ, ¬ IsZero (CategoryTheory.exteriorPowerObj k X n) := fun n hXn ↦
    SuperVecCat.not_isZero_exteriorPowerObj_oddLine k n
      ((CategoryTheory.isZero_exteriorPowerObj_iff k _ n).mpr
        (hret.antisymmetrizerLinear_eq_zero k
          ((CategoryTheory.isZero_exteriorPowerObj_iff k X n).mp hXn)))
  exact ⟨hdim, hne, hext, isZero_symmetricPowerObj_oddLine k le_rfl⟩

/-- Non-degenerate positive witness in `FGModuleCat k`: every object has a vanishing exterior power
and a natural-number scalar dimension, and the main equivalence holds unconditionally. -/
example :
    (∀ X : FGModuleCat.{u} k, ∃ n : ℕ, IsZero (CategoryTheory.exteriorPowerObj k X n)) ∧
      (∀ X : FGModuleCat.{u} k,
        ∃ d : ℕ, IsPreTannakian.scalarDim k (FGModuleCat.{u} k) X = (d : k)) := by
  have hnat : ∀ X : FGModuleCat.{u} k,
      ∃ d : ℕ, IsPreTannakian.scalarDim k (FGModuleCat.{u} k) X = (d : k) := fun X ↦
    ⟨Module.finrank k X, FGModuleCat.scalarDim_eq_finrank X⟩
  exact ⟨(IsPreTannakian.forall_exists_isZero_exteriorPowerObj_iff_forall_exists_nat_scalarDim
    k).mpr hnat, hnat⟩

/-- Non-degenerate positive witness in `FDRep k G` for any group `G`: every finite-dimensional
representation has a vanishing exterior power and natural-number scalar dimension. -/
example (G : Type u) [Group G] :
    (∀ X : FDRep.{u} k G, ∃ n : ℕ, IsZero (CategoryTheory.exteriorPowerObj k X n)) ∧
      (∀ X : FDRep.{u} k G,
        ∃ d : ℕ, IsPreTannakian.scalarDim k (FDRep.{u} k G) X = (d : k)) := by
  have hnat : ∀ X : FDRep.{u} k G,
      ∃ d : ℕ, IsPreTannakian.scalarDim k (FDRep.{u} k G) X = (d : k) := fun X ↦
    ⟨Module.finrank k X, FDRep.scalarDim_eq_finrank X⟩
  exact ⟨(IsPreTannakian.forall_exists_isZero_exteriorPowerObj_iff_forall_exists_nat_scalarDim
    k).mpr hnat, hnat⟩

end ConcreteWitnesses

end PaperLib.CategoryTheory.Monoidal.PreTannakian
