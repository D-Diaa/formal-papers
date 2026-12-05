module

public import PaperLib.RingTheory.CyclicCohomology.HochschildHomology
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.Algebra.CyclicQuotient

import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Low-Degree Hochschild and Cyclic Homology and First Cyclic Homology `HC_1(S)`

This module establishes the low-degree identifications of Hochschild and cyclic homology built on
`PaperLib.RingTheory.CyclicCohomology.HochschildHomology`:

* **Degree `0`**: canonical `R`-linear equivalences `HH_0(A) ≃ₗ[R] A / [A, A]`,
  `HH_0(A) ≃ₗ[R] HC_0(A)`, and `HC_0(A) ≃ₗ[R] A / [A, A]` with `TauCeti.cyclicQuotient`.
* **Binary tensor models**: `C_1(A) ≃ₗ[R] A ⊗[R] A`, `C_2(A) ≃ₗ[R] (A ⊗[R] A) ⊗[R] A`, and the
  transported operators `tensorHochschildB1`, `tensorHochschildB2`, and `tensorCyclicT1`.
* **Commutative degree `1`**: for any commutative `R`-algebra `S`, the binary-tensor quotient
  `HC_1(S) ≃ₗ[R] (S ⊗[R] S) / (im b_2 + im(id - t_1))`, the Hochschild–Kostant–Rosenberg
  identification `HH_1(S) ≃ₗ[R] Ω[S⁄R]`, and the canonical identification
  `HC_1(S) ≃ₗ[R] Ω[S⁄R] / dS`.
* **Symbol & universal property for `HC_1(S)`**: the bilinear symbol `⟨a, b⟩`, skew-symmetry,
  cyclic Leibniz rule, unit vanishing, extensionality, and universal lift `cyclicHomologyOneLift`.
* **Concrete witnesses**: `HC_1(R[X]) = 0` over any `ℚ`-algebra `R` and `HC_1(R[X_0, X_1]) ≠ 0`
  over any nontrivial commutative ring `R`.

## Main declarations

* `TauCeti.hochschildHomologyZeroEquivCyclicQuotient`,
  `TauCeti.hochschildHomologyZeroEquivCyclic`, `TauCeti.cyclicHomologyZeroEquivCyclicQuotient`.
* `TauCeti.hochschildChainsOneEquiv`, `TauCeti.hochschildChainsTwoEquiv`,
  `TauCeti.tensorHochschildB1`, `TauCeti.tensorHochschildB2`, `TauCeti.tensorCyclicT1`.
* `TauCeti.cyclicHomologyOneTensorQuotient`, `TauCeti.cyclicHomologyOneEquivTensorQuotient`,
  `TauCeti.hochschildHomologyOneEquivKaehler`, `TauCeti.cyclicHomologyOneEquivKaehlerQuotient`.
* `TauCeti.cyclicHomologyOneSymbol`, `TauCeti.cyclicHomologyOneSymbol_add_swap`,
  `TauCeti.cyclicHomologyOneSymbol_leibniz`, `TauCeti.cyclicHomologyOne_hom_ext`,
  `TauCeti.cyclicHomologyOneLift`, `TauCeti.cyclicHomologyOneLift_symbol`.
* `TauCeti.subsingleton_cyclicHomology_one_polynomial`,
  `TauCeti.cyclicHomologyOneSymbol_mvPolynomial_X_ne_zero`,
  `TauCeti.nontrivial_cyclicHomology_one_mvPolynomial`.
-/

public section

noncomputable section

open PiTensorProduct TensorProduct

namespace TauCeti

/-! ### Section 1: Degree-0 identifications (`HH_0`, `HC_0`, and `A / [A, A]`) -/

section DegreeZero

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

private theorem subsingletonEquiv_hochschildBoundary_zero_tprod (a : Fin 2 → A) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (hochschildBoundary R A 0 (tprod R a)) =
      a 0 * a 1 - a 1 * a 0 := by
  have h0 : PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (tprod R (hochschildFace (0 : Fin 2) a)) = a 0 * a 1 := by
    change PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (tprod R (hochschildFace (0 : Fin 1).castSucc a)) = a 0 * a 1
    rw [hochschildFace_castSucc, PiTensorProduct.subsingletonEquiv_apply_tprod]
    simp [Fin.contractNth]
  have h1 : PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (tprod R (hochschildFace (1 : Fin 2) a)) = a 1 * a 0 := by
    change PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (tprod R (hochschildFace (Fin.last 1) a)) = a 1 * a 0
    rw [hochschildFace_last, PiTensorProduct.subsingletonEquiv_apply_tprod]
    simp
  rw [hochschildBoundary_tprod, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_add, map_neg]
  rw [h0, h1, ← sub_eq_add_neg]

/-- Identification `HH_0(A) ≃ₗ[R] A / [A, A]` with `TauCeti.cyclicQuotient`. -/
def hochschildHomologyZeroEquivCyclicQuotient :
    hochschildHomology R A 0 ≃ₗ[R] cyclicQuotient R A := by
  let e0 : hochschildChains R A 0 ≃ₗ[R] A := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  let S : Submodule R A := (LinearMap.range (hochschildBoundary R A 0)).map e0.toLinearMap
  have hrange : S = commutatorSubmodule R A := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine PiTensorProduct.induction_on y (fun r a ↦ ?_) (fun _ _ h₁ h₂ ↦ by
        rw [map_add, map_add]; exact add_mem h₁ h₂)
      rw [map_smul, map_smul]
      exact Submodule.smul_mem _ r <| by
        change e0 (hochschildBoundary R A 0 (tprod R a)) ∈ commutatorSubmodule R A
        rw [subsingletonEquiv_hochschildBoundary_zero_tprod]
        exact mul_sub_mul_mem_commutatorSubmodule R A (a 0) (a 1)
    · rw [← S.ker_mkQ, commutatorSubmodule_le_ker_iff]
      intro a b
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨hochschildBoundary R A 0 (tprod R ![a, b]), ⟨tprod R ![a, b], rfl⟩, ?_⟩
      change e0 (hochschildBoundary R A 0 (tprod R ![a, b])) = a * b - b * a
      rw [subsingletonEquiv_hochschildBoundary_zero_tprod]; rfl
  refine Submodule.Quotient.equiv (hochschildBoundaries R A 0) (commutatorSubmodule R A)
    ((LinearEquiv.ofTop (hochschildCycles R A 0) (hochschildCycles_zero R A)).trans e0) ?_
  ext a
  simp only [Submodule.mem_map, LinearEquiv.trans_apply, ← hrange, S, LinearMap.mem_range,
    LinearEquiv.coe_coe, mem_hochschildBoundaries_iff]
  exact ⟨fun ⟨z, ⟨y, hy⟩, hz⟩ ↦ ⟨z.1, ⟨y, hy⟩, hz⟩,
    fun ⟨x, ⟨y, hy⟩, hx⟩ ↦ ⟨⟨x, by rw [hochschildCycles_zero]; trivial⟩, ⟨y, hy⟩, hx⟩⟩

/-- Evaluation of `hochschildHomologyZeroEquivCyclicQuotient` on a pure degree-`0` tensor. -/
@[simp]
theorem hochschildHomologyZeroEquivCyclicQuotient_mk_tprod (a : A) :
    hochschildHomologyZeroEquivCyclicQuotient R A
        (hochschildHomology.mk ⟨tprod R ![a], by rw [hochschildCycles_zero]; trivial⟩) =
      Submodule.Quotient.mk a := by
  rw [hochschildHomology.mk_def, hochschildHomologyZeroEquivCyclicQuotient,
    Submodule.Quotient.equiv_apply]
  simp

/-- Inverse evaluation of `hochschildHomologyZeroEquivCyclicQuotient` on a quotient class. -/
@[simp]
theorem hochschildHomologyZeroEquivCyclicQuotient_symm_mk (a : A) :
    (hochschildHomologyZeroEquivCyclicQuotient R A).symm (Submodule.Quotient.mk a) =
      hochschildHomology.mk ⟨tprod R ![a], by rw [hochschildCycles_zero]; trivial⟩ := by
  apply (hochschildHomologyZeroEquivCyclicQuotient R A).injective
  rw [LinearEquiv.apply_symm_apply, hochschildHomologyZeroEquivCyclicQuotient_mk_tprod]

/-- In degree `0`, `I_0 : HH_0(A) → HC_0(A)` is a linear equivalence. -/
def hochschildHomologyZeroEquivCyclic :
    hochschildHomology R A 0 ≃ₗ[R] cyclicHomology R A 0 :=
  LinearEquiv.ofBijective (hochschildHomology.toCyclic R A 0) <| by
    constructor
    · intro h₁ h₂ heq
      obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := hochschildHomology.mk_surjective 0 h₁
      obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := hochschildHomology.mk_surjective 0 h₂
      rw [← sub_eq_zero] at heq ⊢
      rw [← map_sub, ← hochschildHomology.mk_sub, hochschildHomology.toCyclic_mk,
        cyclicHomology.mk_eq_zero_iff] at heq
      obtain ⟨q, hq⟩ := heq
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A 1) q
      rw [cyclicBoundary_mk, Submodule.Quotient.eq, cyclicRelSubmodule_zero, Submodule.mem_bot,
        sub_eq_zero] at hq
      rw [← hochschildHomology.mk_sub, hochschildHomology.mk_eq_zero_iff]
      exact ⟨y, hq⟩
    · intro c
      obtain ⟨⟨q, hq⟩, rfl⟩ := cyclicHomology.mk_surjective 0 c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A 0) q
      refine ⟨hochschildHomology.mk ⟨x, by rw [hochschildCycles_zero]; trivial⟩, ?_⟩
      rw [hochschildHomology.toCyclic_mk]

/-- `hochschildHomologyZeroEquivCyclic` has underlying linear map `hochschildHomology.toCyclic`. -/
@[simp]
theorem hochschildHomologyZeroEquivCyclic_toLinearMap :
    (hochschildHomologyZeroEquivCyclic R A).toLinearMap = hochschildHomology.toCyclic R A 0 :=
  (rfl)

/-- Forward evaluation of `hochschildHomologyZeroEquivCyclic`. -/
@[simp]
theorem hochschildHomologyZeroEquivCyclic_apply (h : hochschildHomology R A 0) :
    hochschildHomologyZeroEquivCyclic R A h = hochschildHomology.toCyclic R A 0 h :=
  (rfl)

/-- Left cancellation of `(hochschildHomologyZeroEquivCyclic R A).symm` with
`hochschildHomology.toCyclic R A 0`. -/
@[simp]
theorem hochschildHomologyZeroEquivCyclic_symm_toCyclic (h : hochschildHomology R A 0) :
    (hochschildHomologyZeroEquivCyclic R A).symm (hochschildHomology.toCyclic R A 0 h) = h :=
  (hochschildHomologyZeroEquivCyclic R A).symm_apply_apply h

/-- Right cancellation of `hochschildHomology.toCyclic R A 0` with
`(hochschildHomologyZeroEquivCyclic R A).symm`. -/
@[simp]
theorem toCyclic_hochschildHomologyZeroEquivCyclic_symm (c : cyclicHomology R A 0) :
    hochschildHomology.toCyclic R A 0 ((hochschildHomologyZeroEquivCyclic R A).symm c) = c :=
  (hochschildHomologyZeroEquivCyclic R A).apply_symm_apply c

/-- Inverse evaluation of `hochschildHomologyZeroEquivCyclic` on a represented `0`-cycle. -/
@[simp]
theorem hochschildHomologyZeroEquivCyclic_symm_mk (x : hochschildChains R A 0) :
    (hochschildHomologyZeroEquivCyclic R A).symm
        (cyclicHomology.mk ⟨Submodule.Quotient.mk x, by rw [cyclicCycles_zero]; trivial⟩) =
      hochschildHomology.mk ⟨x, by rw [hochschildCycles_zero]; trivial⟩ := by
  apply (hochschildHomologyZeroEquivCyclic R A).injective
  rw [LinearEquiv.apply_symm_apply, hochschildHomologyZeroEquivCyclic_apply,
    hochschildHomology.toCyclic_mk]

/-- Identification `HC_0(A) ≃ₗ[R] A / [A, A]` with `TauCeti.cyclicQuotient`. -/
def cyclicHomologyZeroEquivCyclicQuotient :
    cyclicHomology R A 0 ≃ₗ[R] cyclicQuotient R A :=
  (hochschildHomologyZeroEquivCyclic R A).symm.trans
    (hochschildHomologyZeroEquivCyclicQuotient R A)

/-- Forward evaluation of `cyclicHomologyZeroEquivCyclicQuotient` on a pure degree-`0` tensor. -/
@[simp]
theorem cyclicHomologyZeroEquivCyclicQuotient_mk_tprod (a : A) :
    cyclicHomologyZeroEquivCyclicQuotient R A
        (cyclicHomology.mk
          ⟨Submodule.Quotient.mk (tprod R ![a]), by rw [cyclicCycles_zero]; trivial⟩) =
      Submodule.Quotient.mk a := by
  rw [cyclicHomologyZeroEquivCyclicQuotient, LinearEquiv.trans_apply,
    hochschildHomologyZeroEquivCyclic_symm_mk, hochschildHomologyZeroEquivCyclicQuotient_mk_tprod]

/-- Inverse evaluation of `cyclicHomologyZeroEquivCyclicQuotient` on a quotient class. -/
@[simp]
theorem cyclicHomologyZeroEquivCyclicQuotient_symm_mk (a : A) :
    (cyclicHomologyZeroEquivCyclicQuotient R A).symm (Submodule.Quotient.mk a) =
      cyclicHomology.mk
        ⟨Submodule.Quotient.mk (tprod R ![a]), by rw [cyclicCycles_zero]; trivial⟩ := by
  apply (cyclicHomologyZeroEquivCyclicQuotient R A).injective
  rw [LinearEquiv.apply_symm_apply, cyclicHomologyZeroEquivCyclicQuotient_mk_tprod]

end DegreeZero

/-! ### Section 2: Binary and ternary tensor models for degrees `1` and `2` -/

section BinaryTensors

private theorem update_vec2_0 {α : Type*} (a b x : α) :
    Function.update ![a, b] 0 x = ![x, b] := by ext i; fin_cases i <;> rfl

private theorem update_vec2_1 {α : Type*} (a b x : α) :
    Function.update ![a, b] 1 x = ![a, x] := by ext i; fin_cases i <;> rfl

private theorem update_vec3_0 {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 0 x = ![x, b, c] := by ext i; fin_cases i <;> rfl

private theorem update_vec3_1 {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 1 x = ![a, x, c] := by ext i; fin_cases i <;> rfl

private theorem update_vec3_2 {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 2 x = ![a, b, x] := by ext i; fin_cases i <;> rfl

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Canonical identification `C_1(A) = ⨂[R] (_ : Fin 2), A ≃ₗ[R] A ⊗[R] A`. -/
def hochschildChainsOneEquiv : hochschildChains R A 1 ≃ₗ[R] A ⊗[R] A :=
  let t : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) (hochschildChains R A 1) := tprod R
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift
      { toFun a := a 0 ⊗ₜ[R] a 1
        map_update_add' := by
          intro inst a i x y; cases Subsingleton.elim inst (instDecidableEqFin 2)
          match i with
          | 0 => simp [TensorProduct.add_tmul]
          | 1 => simp [TensorProduct.tmul_add]
        map_update_smul' := by
          intro inst a i c x; cases Subsingleton.elim inst (instDecidableEqFin 2)
          match i with
          | 0 => simp [TensorProduct.smul_tmul']
          | 1 => simp [TensorProduct.tmul_smul] })
    (TensorProduct.lift <| LinearMap.mk₂ R (fun a b ↦ t ![a, b])
      (fun a₁ a₂ b ↦ by simpa [update_vec2_0] using t.map_update_add ![a₁, b] 0 a₁ a₂)
      (fun c a b ↦ by simpa [update_vec2_0] using t.map_update_smul ![a, b] 0 c a)
      (fun a b₁ b₂ ↦ by simpa [update_vec2_1] using t.map_update_add ![a, b₁] 1 b₁ b₂)
      (fun c a b ↦ by simpa [update_vec2_1] using t.map_update_smul ![a, b] 1 c b))
    (by ext a b; simp [t])
    (by
      apply PiTensorProduct.ext; ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, t]
      congr 1; ext i; fin_cases i <;> rfl)

/-- Evaluation of `hochschildChainsOneEquiv` on a pure tensor. -/
@[simp]
theorem hochschildChainsOneEquiv_tprod (a : Fin 2 → A) :
    hochschildChainsOneEquiv R A (tprod R a) = a 0 ⊗ₜ[R] a 1 :=
  PiTensorProduct.lift.tprod a

/-- Evaluation of `hochschildChainsOneEquiv.symm` on a pure binary tensor. -/
@[simp]
theorem hochschildChainsOneEquiv_symm_tmul (a b : A) :
    (hochschildChainsOneEquiv R A).symm (a ⊗ₜ[R] b) = tprod R ![a, b] :=
  (rfl)

/-- Canonical identification `C_2(A) = ⨂[R] (_ : Fin 3), A ≃ₗ[R] (A ⊗[R] A) ⊗[R] A`. -/
def hochschildChainsTwoEquiv : hochschildChains R A 2 ≃ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  let t : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) (hochschildChains R A 2) := tprod R
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift
      { toFun a := (a 0 ⊗ₜ[R] a 1) ⊗ₜ[R] a 2
        map_update_add' := by
          intro inst a i x y; cases Subsingleton.elim inst (instDecidableEqFin 3)
          match i with
          | 0 => simp [TensorProduct.add_tmul]
          | 1 => simp [TensorProduct.tmul_add, TensorProduct.add_tmul]
          | 2 => simp [TensorProduct.tmul_add]
        map_update_smul' := by
          intro inst a i c x; cases Subsingleton.elim inst (instDecidableEqFin 3)
          match i with
          | 0 => simp [TensorProduct.smul_tmul']
          | 1 => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          | 2 => simp [TensorProduct.tmul_smul] })
    (TensorProduct.lift <| TensorProduct.lift <| LinearMap.mk₂ R
      (fun a b ↦
        { toFun c := t ![a, b, c]
          map_add' c₁ c₂ := by simpa [update_vec3_2] using t.map_update_add ![a, b, c₁] 2 c₁ c₂
          map_smul' r c := by simpa [update_vec3_2] using t.map_update_smul ![a, b, c] 2 r c })
      (fun a₁ a₂ b ↦ by ext c; simpa [update_vec3_0] using t.map_update_add ![a₁, b, c] 0 a₁ a₂)
      (fun r a b ↦ by ext c; simpa [update_vec3_0] using t.map_update_smul ![a, b, c] 0 r a)
      (fun a b₁ b₂ ↦ by ext c; simpa [update_vec3_1] using t.map_update_add ![a, b₁, c] 1 b₁ b₂)
      (fun r a b ↦ by ext c; simpa [update_vec3_1] using t.map_update_smul ![a, b, c] 1 r b))
    (by ext a b c; simp [t])
    (by
      apply PiTensorProduct.ext; ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, t]
      congr 1; ext i; fin_cases i <;> rfl)

/-- Evaluation of `hochschildChainsTwoEquiv` on a pure tensor. -/
@[simp]
theorem hochschildChainsTwoEquiv_tprod (a : Fin 3 → A) :
    hochschildChainsTwoEquiv R A (tprod R a) = (a 0 ⊗ₜ[R] a 1) ⊗ₜ[R] a 2 :=
  PiTensorProduct.lift.tprod a

/-- Evaluation of `hochschildChainsTwoEquiv.symm` on a pure triple tensor. -/
@[simp]
theorem hochschildChainsTwoEquiv_symm_tmul (a b c : A) :
    (hochschildChainsTwoEquiv R A).symm ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = tprod R ![a, b, c] :=
  (rfl)

/-- Binary-tensor Hochschild boundary `b₁ : A ⊗ A → A`, `a ⊗ b ↦ ab - ba`. -/
def tensorHochschildB1 : A ⊗[R] A →ₗ[R] A :=
  (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap ∘ₗ
    hochschildBoundary R A 0 ∘ₗ (hochschildChainsOneEquiv R A).symm.toLinearMap

/-- Evaluation of `tensorHochschildB1` on a pure tensor. -/
@[simp]
theorem tensorHochschildB1_tmul (a b : A) :
    tensorHochschildB1 R A (a ⊗ₜ[R] b) = a * b - b * a := by
  simp only [tensorHochschildB1, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hochschildChainsOneEquiv_symm_tmul]
  exact subsingletonEquiv_hochschildBoundary_zero_tprod R A ![a, b]

/-- Binary-tensor Hochschild boundary `b₂ : (A ⊗ A) ⊗ A → A ⊗ A`,
`(a ⊗ b) ⊗ c ↦ ab ⊗ c - a ⊗ bc + ca ⊗ b`. -/
def tensorHochschildB2 : (A ⊗[R] A) ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (hochschildChainsOneEquiv R A).toLinearMap ∘ₗ
    hochschildBoundary R A 1 ∘ₗ (hochschildChainsTwoEquiv R A).symm.toLinearMap

/-- Evaluation of `tensorHochschildB2` on a pure tensor. -/
@[simp]
theorem tensorHochschildB2_tmul (a b c : A) :
    tensorHochschildB2 R A ((a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      (a * b) ⊗ₜ[R] c - a ⊗ₜ[R] (b * c) + (c * a) ⊗ₜ[R] b := by
  simp only [tensorHochschildB2, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hochschildChainsTwoEquiv_symm_tmul]
  rw [hochschildBoundary_tprod, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow, map_add, map_neg, hochschildChainsOneEquiv_tprod]
  have h0 : hochschildFace (0 : Fin 3) ![a, b, c] = ![a * b, c] := by
    ext i; change hochschildFace (0 : Fin 2).castSucc ![a, b, c] i = _
    rw [hochschildFace_castSucc]; fin_cases i <;> simp [Fin.contractNth]
  have h1 : hochschildFace (1 : Fin 3) ![a, b, c] = ![a, b * c] := by
    ext i; change hochschildFace (1 : Fin 2).castSucc ![a, b, c] i = _
    rw [hochschildFace_castSucc]; fin_cases i <;> simp [Fin.contractNth]
  have h2 : hochschildFace (2 : Fin 3) ![a, b, c] = ![c * a, b] := by
    ext i; change hochschildFace (Fin.last 2) ![a, b, c] i = _
    rw [hochschildFace_last]; fin_cases i <;> simp
  rw [h0, h1, h2]
  simp [sub_eq_add_neg]

/-- Binary-tensor cyclic operator `t₁ : A ⊗ A → A ⊗ A`, `a ⊗ b ↦ -(b ⊗ a)`. -/
def tensorCyclicT1 : A ⊗[R] A →ₗ[R] A ⊗[R] A :=
  (hochschildChainsOneEquiv R A).toLinearMap ∘ₗ
    cyclicChainOperator R A 1 ∘ₗ (hochschildChainsOneEquiv R A).symm.toLinearMap

/-- Evaluation of `tensorCyclicT1` on a pure tensor. -/
@[simp]
theorem tensorCyclicT1_tmul (a b : A) :
    tensorCyclicT1 R A (a ⊗ₜ[R] b) = -(b ⊗ₜ[R] a) := by
  simp only [tensorCyclicT1, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hochschildChainsOneEquiv_symm_tmul, cyclicChainOperator_tprod, pow_one, neg_smul, one_smul,
    map_neg, hochschildChainsOneEquiv_tprod]
  rfl

end BinaryTensors

/-! ### Section 3: Commutative degree-1 theory (`HH_1 ≃ Ω¹` and `HC_1 ≃ Ω¹ / dS`) -/

section CommutativeDegreeOne

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- For a commutative algebra `S`, the degree-`0` Hochschild boundary `b_0 : C_1(S) → C_0(S)`
vanishes identically. -/
@[simp]
theorem hochschildBoundary_zero_eq_zero : hochschildBoundary R S 0 = 0 := by
  apply PiTensorProduct.ext; ext a
  apply (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).injective
  rw [LinearMap.compMultilinearMap_apply, subsingletonEquiv_hochschildBoundary_zero_tprod,
    mul_comm (a 1), sub_self, LinearMap.compMultilinearMap_apply, LinearMap.zero_apply, map_zero]

/-- For a commutative algebra `S`, every `1`-chain is a Hochschild `1`-cycle. -/
theorem hochschildCycles_one_eq_top : hochschildCycles R S 1 = ⊤ := by
  simp [hochschildCycles_succ]

/-- For a commutative algebra `S`, every cyclic `1`-chain is a cyclic `1`-cycle. -/
theorem cyclicCycles_one_eq_top : cyclicCycles R S 1 = ⊤ := by
  rw [cyclicCycles_succ, eq_top_iff]
  intro q _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp [LinearMap.mem_ker]

private theorem mem_hochschildCycles_one (x : hochschildChains R S 1) :
    x ∈ hochschildCycles R S 1 := by
  rw [hochschildCycles_one_eq_top]; trivial

private theorem mem_cyclicCycles_one (q : cyclicChains R S 1) :
    q ∈ cyclicCycles R S 1 := by
  rw [cyclicCycles_one_eq_top]; trivial

/-- The binary-tensor quotient model `(S ⊗_R S) / (im b₂ + im(id - t₁))` of `HC_1(S)`. -/
abbrev cyclicHomologyOneTensorQuotient :=
  (S ⊗[R] S) ⧸
    (LinearMap.range (tensorHochschildB2 R S) ⊔ LinearMap.range (LinearMap.id - tensorCyclicT1 R S))

/-- Canonical isomorphism `HC_1(S) ≃ₗ[R] (S ⊗_R S) / (im b₂ + im(id - t₁))` for a commutative
`R`-algebra `S`. -/
def cyclicHomologyOneEquivTensorQuotient :
    cyclicHomology R S 1 ≃ₗ[R] cyclicHomologyOneTensorQuotient R S := by
  let Q := LinearMap.range (tensorHochschildB2 R S) ⊔
    LinearMap.range (LinearMap.id - tensorCyclicT1 R S)
  let e1 := hochschildChainsOneEquiv R S
  let e2 := hochschildChainsTwoEquiv R S
  have him : (LinearMap.range (hochschildBoundary R S 1) ⊔ cyclicRelSubmodule R S 1).map
      e1.toLinearMap = Q := by
    rw [Submodule.map_sup]; congr 1
    · ext x
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, tensorHochschildB2,
        LinearMap.comp_apply]
      exact ⟨fun ⟨_, ⟨y, hy⟩, hx⟩ ↦ ⟨e2 y, by simp [e1, e2, hy, hx]⟩,
        fun ⟨y, hy⟩ ↦ ⟨hochschildBoundary R S 1 (e2.symm y), ⟨e2.symm y, rfl⟩, hy⟩⟩
    · ext x
      simp only [Submodule.mem_map, cyclicRelSubmodule_def, LinearMap.mem_range,
        LinearEquiv.coe_coe, tensorCyclicT1, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, one_apply_eq_self]
      exact ⟨fun ⟨_, ⟨y, hy⟩, hx⟩ ↦ ⟨e1 y, by simp [e1, ← hy, ← hx, map_sub]⟩,
        fun ⟨y, hy⟩ ↦ ⟨e1.symm y - cyclicChainOperator R S 1 (e1.symm y), ⟨e1.symm y, rfl⟩,
          by simp [e1, ← hy, map_sub]⟩⟩
  let toFun : cyclicHomology R S 1 →ₗ[R] cyclicHomologyOneTensorQuotient R S :=
    cyclicHomology.desc
      ((cyclicRelSubmodule R S 1).liftQ (Q.mkQ ∘ₗ e1.toLinearMap) (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, ← him]
        exact ⟨x, Submodule.mem_sup_right hx, rfl⟩) ∘ₗ (cyclicCycles R S 1).subtype)
      fun y ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, cyclicBoundary_mk,
          Submodule.liftQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← him]
        exact ⟨hochschildBoundary R S 1 x, Submodule.mem_sup_left ⟨x, rfl⟩, rfl⟩
  let invFun : cyclicHomologyOneTensorQuotient R S →ₗ[R] cyclicHomology R S 1 :=
    Q.liftQ
      (cyclicHomology.mkLinearMap R S 1 ∘ₗ
        (((cyclicRelSubmodule R S 1).mkQ ∘ₗ e1.symm.toLinearMap).codRestrict
          (cyclicCycles R S 1) fun _ ↦ mem_cyclicCycles_one R S _))
      (fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, cyclicHomology.mkLinearMap_apply,
          cyclicHomology.mk_eq_zero_iff]
        have hmem : e1.symm x ∈ LinearMap.range (hochschildBoundary R S 1) ⊔
            cyclicRelSubmodule R S 1 := by
          rw [← him] at hx; obtain ⟨y, hy, rfl⟩ := hx
          rw [LinearEquiv.coe_coe, e1.symm_apply_apply]; exact hy
        rcases Submodule.mem_sup.1 hmem with ⟨_, ⟨w, rfl⟩, v, hv, huv⟩
        refine ⟨Submodule.Quotient.mk w, ?_⟩
        change cyclicBoundary R S 1 (Submodule.Quotient.mk w) = Submodule.Quotient.mk (e1.symm x)
        rw [cyclicBoundary_mk, ← huv, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero _).2 hv, add_zero])
  exact LinearEquiv.ofLinearMap toFun invFun
    (by
      apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Q q
      simp [toFun, invFun, e1])
    (by
      apply LinearMap.ext; intro c
      obtain ⟨⟨q, _⟩, rfl⟩ := cyclicHomology.mk_surjective 1 c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R S 1) q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, cyclicHomology.desc_mk,
        Submodule.coe_subtype, Submodule.liftQ_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe,
        cyclicHomology.mkLinearMap_apply]
      congr 1; apply Subtype.ext
      change Submodule.Quotient.mk (e1.symm (e1 x)) = Submodule.Quotient.mk x
      rw [e1.symm_apply_apply])

private def toKaehlerChain : hochschildChains R S 1 →ₗ[R] Ω[S⁄R] :=
  (KaehlerDifferential.D R S).tensorProductTo.restrictScalars R ∘ₗ
    (hochschildChainsOneEquiv R S).toLinearMap

private theorem toKaehlerChain_hochschildBoundary (y : hochschildChains R S 2) :
    toKaehlerChain R S (hochschildBoundary R S 1 y) = 0 := by
  refine PiTensorProduct.induction_on y ?_ (fun x₁ x₂ h₁ h₂ ↦ by
    rw [map_add, map_add, h₁, h₂, add_zero])
  intro r a
  simp only [map_smul]
  suffices toKaehlerChain R S (hochschildBoundary R S 1 (tprod R a)) = 0 by rw [this, smul_zero]
  have hy : tprod R a = (hochschildChainsTwoEquiv R S).symm ((a 0 ⊗ₜ[R] a 1) ⊗ₜ[R] a 2) := by
    simp only [hochschildChainsTwoEquiv_symm_tmul]
    congr 1; ext i; fin_cases i <;> rfl
  have hb : hochschildChainsOneEquiv R S (hochschildBoundary R S 1 (tprod R a)) =
      (a 0 * a 1) ⊗ₜ[R] a 2 - a 0 ⊗ₜ[R] (a 1 * a 2) + (a 2 * a 0) ⊗ₜ[R] a 1 := by
    rw [hy]
    exact tensorHochschildB2_tmul R S (a 0) (a 1) (a 2)
  change (KaehlerDifferential.D R S).tensorProductTo
    (hochschildChainsOneEquiv R S (hochschildBoundary R S 1 (tprod R a))) = 0
  rw [hb, map_add, map_sub, Derivation.tensorProductTo_tmul, Derivation.tensorProductTo_tmul,
    Derivation.tensorProductTo_tmul, Derivation.leibniz, smul_add, smul_smul, smul_smul,
    mul_comm (a 2) (a 0), mul_comm (a 0) (a 2), mul_comm (a 2) (a 0)]
  abel

private def toKaehlerOne : hochschildHomology R S 1 →ₗ[R] Ω[S⁄R] :=
  hochschildHomology.desc (toKaehlerChain R S ∘ₗ (hochschildCycles R S 1).subtype)
    fun y ↦ by
      rw [LinearMap.comp_apply, Submodule.coe_subtype]
      exact toKaehlerChain_hochschildBoundary R S y

private theorem toKaehlerOne_mk_tprod (a b : S) :
    toKaehlerOne R S (hochschildHomology.mk ⟨tprod R ![a, b], mem_hochschildCycles_one R S _⟩) =
      a • KaehlerDifferential.D R S b := by
  rw [toKaehlerOne, hochschildHomology.desc_mk]
  change (KaehlerDifferential.D R S).tensorProductTo
      (hochschildChainsOneEquiv R S (tprod R ![a, b])) = _
  rw [hochschildChainsOneEquiv_tprod]
  exact Derivation.tensorProductTo_tmul _ a b

private def hochschildChainsOneMulLeft (s : S) :
    hochschildChains R S 1 →ₗ[R] hochschildChains R S 1 :=
  (hochschildChainsOneEquiv R S).symm.toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mulLeft R s) LinearMap.id ∘ₗ
    (hochschildChainsOneEquiv R S).toLinearMap

private theorem hochschildChainsOneMulLeft_boundary (s : S) (y : hochschildChains R S 2) :
    ∃ y', hochschildBoundary R S 1 y' =
      hochschildChainsOneMulLeft R S s (hochschildBoundary R S 1 y) := by
  let lmul2 : hochschildChains R S 2 →ₗ[R] hochschildChains R S 2 :=
    (hochschildChainsTwoEquiv R S).symm.toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.map (LinearMap.mulLeft R s) LinearMap.id) LinearMap.id ∘ₗ
      (hochschildChainsTwoEquiv R S).toLinearMap
  refine ⟨lmul2 y, ?_⟩
  refine PiTensorProduct.induction_on y ?_ (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  intro r a; simp only [map_smul]; congr 1
  apply (hochschildChainsOneEquiv R S).injective
  have ha : tprod R a = (hochschildChainsTwoEquiv R S).symm ((a 0 ⊗ₜ[R] a 1) ⊗ₜ[R] a 2) := by
    simp only [hochschildChainsTwoEquiv_symm_tmul]; congr 1; ext i; fin_cases i <;> rfl
  have hL : hochschildChainsOneEquiv R S (hochschildBoundary R S 1 (lmul2 (tprod R a))) =
      tensorHochschildB2 R S (((s * a 0) ⊗ₜ[R] a 1) ⊗ₜ[R] a 2) := by
    simp [lmul2, tensorHochschildB2]
  have hR : hochschildChainsOneEquiv R S
      (hochschildChainsOneMulLeft R S s (hochschildBoundary R S 1 (tprod R a))) =
      TensorProduct.map (LinearMap.mulLeft R s) LinearMap.id
        (tensorHochschildB2 R S ((a 0 ⊗ₜ[R] a 1) ⊗ₜ[R] a 2)) := by
    rw [ha]; simp only [hochschildChainsOneMulLeft, tensorHochschildB2, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [hL, hR, tensorHochschildB2_tmul, tensorHochschildB2_tmul]
  simp [map_add, map_sub, mul_assoc, mul_left_comm]

private def hochschildHomologyOneSMul (s : S) :
    hochschildHomology R S 1 →ₗ[R] hochschildHomology R S 1 :=
  hochschildHomology.desc
    (hochschildHomology.mkLinearMap R S 1 ∘ₗ
      ((hochschildChainsOneMulLeft R S s ∘ₗ (hochschildCycles R S 1).subtype).codRestrict
        (hochschildCycles R S 1) fun _ ↦ mem_hochschildCycles_one R S _))
    fun y ↦ by
      rw [LinearMap.comp_apply, hochschildHomology.mkLinearMap_apply,
        hochschildHomology.mk_eq_zero_iff]
      exact hochschildChainsOneMulLeft_boundary R S s y

private theorem hochschildHomologyOneSMul_apply (s : S) (z : hochschildCycles R S 1) :
    hochschildHomologyOneSMul R S s (hochschildHomology.mk z) =
      hochschildHomology.mk
        ⟨hochschildChainsOneMulLeft R S s z.1, mem_hochschildCycles_one R S _⟩ := by
  rw [hochschildHomologyOneSMul, hochschildHomology.desc_mk, LinearMap.comp_apply,
    hochschildHomology.mkLinearMap_apply]; rfl

private theorem hochschildHomologyOneSMul_mk (s a b : S) :
    hochschildHomologyOneSMul R S s
        (hochschildHomology.mk ⟨tprod R ![a, b], mem_hochschildCycles_one R S _⟩) =
      hochschildHomology.mk ⟨tprod R ![s * a, b], mem_hochschildCycles_one R S _⟩ := by
  rw [hochschildHomologyOneSMul_apply]; congr 1; apply Subtype.ext
  simp [hochschildChainsOneMulLeft]

private theorem hochschildChainsOne_apply_eq
    {f g : hochschildChains R S 1 →ₗ[R] hochschildChains R S 1}
    (h : ∀ a b : S, f (tprod R ![a, b]) = g (tprod R ![a, b])) (z : hochschildChains R S 1) :
    f z = g z := by
  have heq : (hochschildChainsOneEquiv R S).toLinearMap ∘ₗ f ∘ₗ
        (hochschildChainsOneEquiv R S).symm.toLinearMap =
      (hochschildChainsOneEquiv R S).toLinearMap ∘ₗ g ∘ₗ
        (hochschildChainsOneEquiv R S).symm.toLinearMap := by
    ext a b; simpa using congrArg (hochschildChainsOneEquiv R S) (h a b)
  apply (hochschildChainsOneEquiv R S).injective
  simpa using LinearMap.congr_fun heq (hochschildChainsOneEquiv R S z)

private def hochschildHomologyOneInv :
    { f : Ω[S⁄R] →ₗ[R] hochschildHomology R S 1 //
      ∀ a b : S, f (a • KaehlerDifferential.D R S b) =
        hochschildHomology.mk ⟨tprod R ![a, b], mem_hochschildCycles_one R S _⟩ } := by
  let _ : SMul S (hochschildHomology R S 1) := ⟨fun s x ↦ hochschildHomologyOneSMul R S s x⟩
  let _ : Module S (hochschildHomology R S 1) :=
    { smul_add s := map_add (hochschildHomologyOneSMul R S s)
      smul_zero s := map_zero (hochschildHomologyOneSMul R S s)
      one_smul x := by
        obtain ⟨⟨z, _⟩, rfl⟩ := hochschildHomology.mk_surjective 1 x
        change hochschildHomologyOneSMul R S 1 _ = _
        rw [hochschildHomologyOneSMul_apply]; congr 1; apply Subtype.ext
        exact hochschildChainsOne_apply_eq R S (f := hochschildChainsOneMulLeft R S 1)
          (g := LinearMap.id) (fun a b ↦ by simp [hochschildChainsOneMulLeft]) z
      mul_smul s t x := by
        obtain ⟨⟨z, _⟩, rfl⟩ := hochschildHomology.mk_surjective 1 x
        change hochschildHomologyOneSMul R S (s * t) _ =
          hochschildHomologyOneSMul R S s (hochschildHomologyOneSMul R S t _)
        simp only [hochschildHomologyOneSMul_apply]; congr 1; apply Subtype.ext
        exact hochschildChainsOne_apply_eq R S (f := hochschildChainsOneMulLeft R S (s * t))
          (g := hochschildChainsOneMulLeft R S s ∘ₗ hochschildChainsOneMulLeft R S t)
          (fun a b ↦ by simp [hochschildChainsOneMulLeft]) z
      add_smul s t x := by
        obtain ⟨⟨z, _⟩, rfl⟩ := hochschildHomology.mk_surjective 1 x
        change hochschildHomologyOneSMul R S (s + t) _ =
          hochschildHomologyOneSMul R S s _ + hochschildHomologyOneSMul R S t _
        simp only [hochschildHomologyOneSMul_apply, ← hochschildHomology.mk_add]
        congr 1; apply Subtype.ext
        exact hochschildChainsOne_apply_eq R S (f := hochschildChainsOneMulLeft R S (s + t))
          (g := hochschildChainsOneMulLeft R S s + hochschildChainsOneMulLeft R S t)
          (fun a b ↦ by
            simp [hochschildChainsOneMulLeft, add_mul, TensorProduct.add_tmul, map_add]) z
      zero_smul x := by
        obtain ⟨⟨z, _⟩, rfl⟩ := hochschildHomology.mk_surjective 1 x
        change hochschildHomologyOneSMul R S 0 _ = 0
        rw [hochschildHomologyOneSMul_apply]
        have hz0 : hochschildChainsOneMulLeft R S 0 z = 0 :=
          hochschildChainsOne_apply_eq R S (f := hochschildChainsOneMulLeft R S 0) (g := 0)
            (fun a b ↦ by simp [hochschildChainsOneMulLeft]) z
        rw [hz0]; exact (hochschildHomology.mk_eq_zero_iff _).2 ⟨0, map_zero _⟩ }
  let _ : IsScalarTower R S (hochschildHomology R S 1) :=
    ⟨fun r s x ↦ by
      obtain ⟨⟨z, _⟩, rfl⟩ := hochschildHomology.mk_surjective 1 x
      change hochschildHomologyOneSMul R S (r • s) _ = r • hochschildHomologyOneSMul R S s _
      rw [hochschildHomologyOneSMul_apply, hochschildHomologyOneSMul_apply,
        ← hochschildHomology.mk_smul]; congr 1; apply Subtype.ext
      exact hochschildChainsOne_apply_eq R S (f := hochschildChainsOneMulLeft R S (r • s))
        (g := r • hochschildChainsOneMulLeft R S s)
        (fun a b ↦ by
          apply (hochschildChainsOneEquiv R S).injective
          simp [hochschildChainsOneMulLeft, TensorProduct.smul_tmul']) z⟩
  let dH : Derivation R S (hochschildHomology R S 1) :=
    { toFun b := hochschildHomology.mk ⟨tprod R ![1, b], mem_hochschildCycles_one R S _⟩
      map_add' b₁ b₂ := by
        rw [← hochschildHomology.mk_add]; congr 1; apply Subtype.ext
        change tprod R ![1, b₁ + b₂] = tprod R ![1, b₁] + tprod R ![1, b₂]
        rw [← hochschildChainsOneEquiv_symm_tmul, TensorProduct.tmul_add, map_add,
          hochschildChainsOneEquiv_symm_tmul, hochschildChainsOneEquiv_symm_tmul]
      map_smul' r b := by
        rw [← hochschildHomology.mk_smul]; congr 1; apply Subtype.ext
        change tprod R ![1, r • b] = r • tprod R ![1, b]
        rw [← hochschildChainsOneEquiv_symm_tmul, TensorProduct.tmul_smul, map_smul,
          hochschildChainsOneEquiv_symm_tmul]
      map_one_eq_zero' := by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hochschildHomology.mk_eq_zero_iff]; refine ⟨tprod R ![1, 1, 1], ?_⟩
        apply (hochschildChainsOneEquiv R S).injective
        have h := tensorHochschildB2_tmul R S (1 : S) 1 1
        simp only [mul_one, sub_self, zero_add] at h; simpa [tensorHochschildB2] using h
      leibniz' a b := by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change hochschildHomology.mk _ =
          hochschildHomologyOneSMul R S a _ + hochschildHomologyOneSMul R S b _
        rw [hochschildHomologyOneSMul_mk, hochschildHomologyOneSMul_mk, mul_one, mul_one,
          ← sub_eq_zero, ← hochschildHomology.mk_add, ← hochschildHomology.mk_sub,
          hochschildHomology.mk_eq_zero_iff]; refine ⟨-tprod R ![1, a, b], ?_⟩
        apply (hochschildChainsOneEquiv R S).injective
        have h := tensorHochschildB2_tmul R S (1 : S) a b
        simp only [one_mul, mul_one] at h
        have h' : hochschildChainsOneEquiv R S (hochschildBoundary R S 1 (tprod R ![1, a, b])) =
            a ⊗ₜ[R] b - 1 ⊗ₜ[R] (a * b) + b ⊗ₜ[R] a := by simpa [tensorHochschildB2] using h
        simp only [Submodule.coe_sub, Submodule.coe_add, map_neg, map_sub, map_add, h',
          hochschildChainsOneEquiv_tprod, Matrix.cons_val_zero, Matrix.cons_val_one]; abel }
  refine ⟨dH.liftKaehlerDifferential.restrictScalars R, fun a b ↦ ?_⟩
  change dH.liftKaehlerDifferential (a • KaehlerDifferential.D R S b) = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change hochschildHomologyOneSMul R S a (dH b) = _
  dsimp only [dH]; simpa [mul_one] using hochschildHomologyOneSMul_mk R S a 1 b

/-- Hochschild–Kostant–Rosenberg identification `HH_1(S) ≃ₗ[R] Ω[S⁄R]` for any commutative
`R`-algebra `S`, sending `[a ⊗ b]` to `a • d b`. -/
def hochschildHomologyOneEquivKaehler :
    hochschildHomology R S 1 ≃ₗ[R] Ω[S⁄R] :=
  LinearEquiv.ofLinearMap (toKaehlerOne R S) (hochschildHomologyOneInv R S).1
    (by
      apply LinearMap.ext; intro ω
      obtain ⟨t, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective R S ω
      refine TensorProduct.inductionOn t ?_ (fun _ _ hx hy ↦ by
        simp only [map_add] at hx hy ⊢; rw [hx, hy])
      intro a b
      rw [Derivation.tensorProductTo_tmul, LinearMap.comp_apply, LinearMap.id_apply,
        (hochschildHomologyOneInv R S).2, toKaehlerOne_mk_tprod])
    (by
      apply LinearMap.ext; intro h
      obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildHomology.mk_surjective 1 h
      obtain ⟨t, rfl⟩ := (hochschildChainsOneEquiv R S).symm.surjective z
      have hsub : (⟨(hochschildChainsOneEquiv R S).symm t, hz⟩ : hochschildCycles R S 1) =
          ⟨(hochschildChainsOneEquiv R S).symm t, mem_hochschildCycles_one R S _⟩ := rfl
      rw [hsub]
      refine TensorProduct.inductionOn t (fun a b ↦ ?_) fun x y hx hy ↦ ?_
      · rw [hochschildChainsOneEquiv_symm_tmul, LinearMap.comp_apply, LinearMap.id_apply,
          toKaehlerOne_mk_tprod, (hochschildHomologyOneInv R S).2]
      · have hadd : hochschildHomology.mk
              ⟨(hochschildChainsOneEquiv R S).symm (x + y), mem_hochschildCycles_one R S _⟩ =
            hochschildHomology.mk
              ⟨(hochschildChainsOneEquiv R S).symm x, mem_hochschildCycles_one R S _⟩ +
            hochschildHomology.mk
              ⟨(hochschildChainsOneEquiv R S).symm y, mem_hochschildCycles_one R S _⟩ := by
          rw [map_add]; exact hochschildHomology.mk_add (n := 1) ⟨_, _⟩ ⟨_, _⟩
        rw [hadd, map_add, map_add, hx, hy])

/-- Evaluation of `hochschildHomologyOneEquivKaehler` on a pure degree-`1` tensor. -/
@[simp]
theorem hochschildHomologyOneEquivKaehler_mk_tprod (a b : S) :
    hochschildHomologyOneEquivKaehler R S
        (hochschildHomology.mk ⟨tprod R ![a, b], by rw [hochschildCycles_one_eq_top]; trivial⟩) =
      a • KaehlerDifferential.D R S b :=
  toKaehlerOne_mk_tprod R S a b

/-- Inverse evaluation of `hochschildHomologyOneEquivKaehler` on `a • d b`. -/
@[simp]
theorem hochschildHomologyOneEquivKaehler_symm_smul_D (a b : S) :
    (hochschildHomologyOneEquivKaehler R S).symm (a • KaehlerDifferential.D R S b) =
      hochschildHomology.mk ⟨tprod R ![a, b], by rw [hochschildCycles_one_eq_top]; trivial⟩ := by
  apply (hochschildHomologyOneEquivKaehler R S).injective
  rw [LinearEquiv.apply_symm_apply, hochschildHomologyOneEquivKaehler_mk_tprod]

/-- Inverse evaluation of `hochschildHomologyOneEquivKaehler` on `d b`. -/
@[simp]
theorem hochschildHomologyOneEquivKaehler_symm_D (b : S) :
    (hochschildHomologyOneEquivKaehler R S).symm (KaehlerDifferential.D R S b) =
      hochschildHomology.mk ⟨tprod R ![1, b], by rw [hochschildCycles_one_eq_top]; trivial⟩ := by
  simpa only [one_smul] using hochschildHomologyOneEquivKaehler_symm_smul_D R S 1 b

/-- Canonical isomorphism `HC_1(S) ≃ₗ[R] Ω[S⁄R] / dS` for any commutative `R`-algebra `S`. -/
def cyclicHomologyOneEquivKaehlerQuotient :
    cyclicHomology R S 1 ≃ₗ[R]
      (Ω[S⁄R] ⧸ LinearMap.range (KaehlerDifferential.D R S).toLinearMap) := by
  let Dmap := (KaehlerDifferential.D R S).toLinearMap
  let eH := hochschildHomologyOneEquivKaehler R S
  let toFun : cyclicHomology R S 1 →ₗ[R] (Ω[S⁄R] ⧸ LinearMap.range Dmap) :=
    cyclicHomology.desc
      ((cyclicRelSubmodule R S 1).liftQ
        ((LinearMap.range Dmap).mkQ ∘ₗ toKaehlerChain R S)
        (fun x hx ↦ by
          obtain ⟨u, rfl⟩ := (mem_cyclicRelSubmodule_iff R S).1 hx
          rw [LinearMap.mem_ker]
          refine PiTensorProduct.induction_on u ?_ (fun _ _ h₁ h₂ ↦ by
            simp only [map_add, h₁, h₂, add_zero])
          intro r a
          simp only [map_smul, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.sub_apply,
            one_apply_eq_self, cyclicChainOperator_tprod, pow_one, neg_smul, one_smul,
            sub_neg_eq_add, map_add, toKaehlerChain, LinearEquiv.coe_coe,
            LinearMap.restrictScalars_apply, hochschildChainsOneEquiv_tprod,
            Derivation.tensorProductTo_tmul]
          have hrot : (a ∘ (finRotate 2).symm) 0 = a 1 ∧ (a ∘ (finRotate 2).symm) 1 = a 0 :=
            ⟨rfl, rfl⟩
          rw [← Submodule.Quotient.mk_add, hrot.1, hrot.2, ← Derivation.leibniz]
          change r • (Submodule.Quotient.mk (Dmap (a 0 * a 1)) :
            Ω[S⁄R] ⧸ LinearMap.range Dmap) = 0
          rw [(Submodule.Quotient.mk_eq_zero (LinearMap.range Dmap)).2
            (LinearMap.mem_range.2 ⟨a 0 * a 1, rfl⟩), smul_zero]) ∘ₗ
        (cyclicCycles R S 1).subtype)
      fun y ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, cyclicBoundary_mk,
          Submodule.liftQ_apply, Submodule.mkQ_apply, toKaehlerChain_hochschildBoundary,
          Submodule.Quotient.mk_zero]
  let invFun : (Ω[S⁄R] ⧸ LinearMap.range Dmap) →ₗ[R] cyclicHomology R S 1 :=
    (LinearMap.range Dmap).liftQ
      (hochschildHomology.toCyclic R S 1 ∘ₗ eH.symm.toLinearMap) <| by
      rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
      change hochschildHomology.toCyclic R S 1 (eH.symm (KaehlerDifferential.D R S a)) = 0
      rw [hochschildHomologyOneEquivKaehler_symm_D, hochschildHomology.toCyclic_mk,
        cyclicHomology.mk_eq_zero_iff]
      refine ⟨Submodule.Quotient.mk (-tprod R ![1, a, 1]), ?_⟩
      rw [cyclicBoundary_mk, Submodule.Quotient.eq, map_neg]
      have hb : hochschildBoundary R S 1 (tprod R ![1, a, 1]) = tprod R ![a, 1] := by
        apply (hochschildChainsOneEquiv R S).injective
        have h : hochschildChainsOneEquiv R S (hochschildBoundary R S 1 (tprod R ![1, a, 1])) =
            a ⊗ₜ[R] 1 - 1 ⊗ₜ[R] a + 1 ⊗ₜ[R] a := by
          simpa [tensorHochschildB2, one_mul, mul_one] using tensorHochschildB2_tmul R S (1 : S) a 1
        rw [h, sub_add_cancel]; simp
      rw [hb]; refine (mem_cyclicRelSubmodule_iff R S).2 ⟨-tprod R ![1, a], ?_⟩
      simp only [LinearMap.sub_apply, one_apply_eq_self, map_neg, cyclicChainOperator_tprod,
        pow_one, neg_smul, one_smul]
      rw [show tprod R (![1, a] ∘ (finRotate 2).symm) = tprod R ![a, 1] by
        congr 1; ext i; fin_cases i <;> rfl]; abel
  have hto : ∀ h : hochschildHomology R S 1,
      toFun (hochschildHomology.toCyclic R S 1 h) = Submodule.Quotient.mk (eH h) := fun h ↦ by
    obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildHomology.mk_surjective 1 h
    simp [toFun, eH, hochschildHomologyOneEquivKaehler, toKaehlerOne]
  exact LinearEquiv.ofLinearMap toFun invFun
    (by apply LinearMap.ext; intro q; obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp [invFun, hto])
    (by apply LinearMap.ext; intro c
        obtain ⟨h, rfl⟩ := hochschildHomology.toCyclic_one_surjective R S c
        simp [invFun, hto])

/-- The canonical bilinear symbol `⟨a, b⟩ ∈ HC_1(S)` representing `a ⊗ b` (or `a d b mod dS`). -/
def cyclicHomologyOneSymbol : S →ₗ[R] S →ₗ[R] cyclicHomology R S 1 :=
  (TensorProduct.mk R S S).compr₂
    ((cyclicHomologyOneEquivTensorQuotient R S).symm.toLinearMap ∘ₗ
      (LinearMap.range (tensorHochschildB2 R S) ⊔
        LinearMap.range (LinearMap.id - tensorCyclicT1 R S)).mkQ)

/-- Under `HC_1(S) ≃ₗ[R] (S ⊗ S) / (im b₂ + im(id - t₁))`, `⟨a, b⟩` maps to `[a ⊗ b]`. -/
@[simp]
theorem cyclicHomologyOneEquivTensorQuotient_symbol (a b : S) :
    cyclicHomologyOneEquivTensorQuotient R S (cyclicHomologyOneSymbol R S a b) =
      Submodule.Quotient.mk (a ⊗ₜ[R] b) := by
  simp [cyclicHomologyOneSymbol]

/-- Inverse evaluation of `cyclicHomologyOneEquivTensorQuotient` on `[a ⊗ b]`. -/
@[simp]
theorem cyclicHomologyOneEquivTensorQuotient_symm_mk_tmul (a b : S) :
    (cyclicHomologyOneEquivTensorQuotient R S).symm (Submodule.Quotient.mk (a ⊗ₜ[R] b)) =
      cyclicHomologyOneSymbol R S a b := by
  apply (cyclicHomologyOneEquivTensorQuotient R S).injective
  rw [LinearEquiv.apply_symm_apply, cyclicHomologyOneEquivTensorQuotient_symbol]

/-- Explicit cycle formula for `cyclicHomologyOneSymbol R S a b`. -/
theorem cyclicHomologyOneSymbol_def (a b : S) :
    cyclicHomologyOneSymbol R S a b =
      cyclicHomology.mk
        ⟨Submodule.Quotient.mk (tprod R ![a, b]), by rw [cyclicCycles_one_eq_top]; trivial⟩ := by
  apply (cyclicHomologyOneEquivTensorQuotient R S).injective
  rw [cyclicHomologyOneEquivTensorQuotient_symbol, cyclicHomologyOneEquivTensorQuotient,
    LinearEquiv.coe_ofLinearMap]
  simp only [cyclicHomology.desc_mk, LinearMap.comp_apply, Submodule.coe_subtype,
    Submodule.liftQ_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe, hochschildChainsOneEquiv_tprod,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Under `HC_1(S) ≃ₗ[R] Ω[S⁄R] / dS`, the symbol `⟨a, b⟩` maps to `[a • d b]`. -/
@[simp]
theorem cyclicHomologyOneEquivKaehlerQuotient_symbol (a b : S) :
    cyclicHomologyOneEquivKaehlerQuotient R S (cyclicHomologyOneSymbol R S a b) =
      Submodule.Quotient.mk (a • KaehlerDifferential.D R S b) := by
  rw [cyclicHomologyOneSymbol_def, cyclicHomologyOneEquivKaehlerQuotient,
    LinearEquiv.coe_ofLinearMap]
  simp only [cyclicHomology.desc_mk, LinearMap.comp_apply, Submodule.coe_subtype,
    Submodule.liftQ_apply, Submodule.mkQ_apply, toKaehlerChain, LinearEquiv.coe_coe,
    LinearMap.restrictScalars_apply, hochschildChainsOneEquiv_tprod, Matrix.cons_val_zero,
    Matrix.cons_val_one, Derivation.tensorProductTo_tmul]

/-- Inverse evaluation of `cyclicHomologyOneEquivKaehlerQuotient` on `[a • d b]`. -/
@[simp]
theorem cyclicHomologyOneEquivKaehlerQuotient_symm_mk_smul_D (a b : S) :
    (cyclicHomologyOneEquivKaehlerQuotient R S).symm
        (Submodule.Quotient.mk (a • KaehlerDifferential.D R S b)) =
      cyclicHomologyOneSymbol R S a b := by
  apply (cyclicHomologyOneEquivKaehlerQuotient R S).injective
  rw [LinearEquiv.apply_symm_apply, cyclicHomologyOneEquivKaehlerQuotient_symbol]

/-- Skew-symmetry of the `HC_1(S)` symbol: `⟨a, b⟩ + ⟨b, a⟩ = 0`. -/
theorem cyclicHomologyOneSymbol_add_swap (a b : S) :
    cyclicHomologyOneSymbol R S a b + cyclicHomologyOneSymbol R S b a = 0 := by
  apply (cyclicHomologyOneEquivKaehlerQuotient R S).injective
  rw [map_add, map_zero, cyclicHomologyOneEquivKaehlerQuotient_symbol,
    cyclicHomologyOneEquivKaehlerQuotient_symbol, ← Submodule.Quotient.mk_add,
    ← Derivation.leibniz, Submodule.Quotient.mk_eq_zero]
  exact ⟨a * b, rfl⟩

/-- Cyclic Leibniz identity for the `HC_1(S)` symbol: `⟨a b, c⟩ - ⟨a, b c⟩ + ⟨c a, b⟩ = 0`. -/
theorem cyclicHomologyOneSymbol_leibniz (a b c : S) :
    cyclicHomologyOneSymbol R S (a * b) c - cyclicHomologyOneSymbol R S a (b * c) +
      cyclicHomologyOneSymbol R S (c * a) b = 0 := by
  apply (cyclicHomologyOneEquivKaehlerQuotient R S).injective
  rw [map_add, map_sub, map_zero, cyclicHomologyOneEquivKaehlerQuotient_symbol,
    cyclicHomologyOneEquivKaehlerQuotient_symbol, cyclicHomologyOneEquivKaehlerQuotient_symbol,
    ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add, Derivation.leibniz, smul_add,
    smul_smul, smul_smul, mul_comm c a]
  have h0 : (a * b) • KaehlerDifferential.D R S c -
      ((a * b) • KaehlerDifferential.D R S c + (a * c) • KaehlerDifferential.D R S b) +
      (a * c) • KaehlerDifferential.D R S b = 0 := by abel
  rw [h0, Submodule.Quotient.mk_zero]

/-- Unit vanishing on the right: `⟨a, 1⟩ = 0`. -/
@[simp]
theorem cyclicHomologyOneSymbol_one_right (a : S) :
    cyclicHomologyOneSymbol R S a 1 = 0 := by
  apply (cyclicHomologyOneEquivKaehlerQuotient R S).injective
  rw [cyclicHomologyOneEquivKaehlerQuotient_symbol, Derivation.map_one_eq_zero, smul_zero,
    Submodule.Quotient.mk_zero, map_zero]

/-- Unit vanishing on the left: `⟨1, a⟩ = 0`. -/
@[simp]
theorem cyclicHomologyOneSymbol_one_left (a : S) :
    cyclicHomologyOneSymbol R S 1 a = 0 := by
  have h := cyclicHomologyOneSymbol_add_swap R S 1 a
  rw [cyclicHomologyOneSymbol_one_right, add_zero] at h
  exact h

/-- Two `R`-linear maps out of `HC_1(S)` agree if they agree on all symbols `⟨a, b⟩`. -/
theorem cyclicHomologyOne_hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : cyclicHomology R S 1 →ₗ[R] M}
    (h : ∀ a b : S, f (cyclicHomologyOneSymbol R S a b) = g (cyclicHomologyOneSymbol R S a b)) :
    f = g := by
  have hcomp : f ∘ₗ (cyclicHomologyOneEquivTensorQuotient R S).symm.toLinearMap =
      g ∘ₗ (cyclicHomologyOneEquivTensorQuotient R S).symm.toLinearMap := by
    apply LinearMap.ext; intro q; obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine TensorProduct.inductionOn t (fun a b ↦ ?_) fun _ _ hx hy ↦ by
      simp only [Submodule.Quotient.mk_add, map_add] at hx hy ⊢; rw [hx, hy]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      cyclicHomologyOneEquivTensorQuotient_symm_mk_tmul, h]
  apply LinearMap.ext; intro x
  simpa using LinearMap.congr_fun hcomp (cyclicHomologyOneEquivTensorQuotient R S x)

/-- Universal property of `HC_1(S)`: any `R`-bilinear map `f : S →ₗ[R] S →ₗ[R] M` satisfying
skew-symmetry `f a b + f b a = 0` and cyclic Leibniz `f (a * b) c - f a (b * c) + f (c * a) b = 0`
descends uniquely to an `R`-linear map `HC_1(S) →ₗ[R] M`. -/
def cyclicHomologyOneLift {M : Type*} [AddCommGroup M] [Module R M]
    (f : S →ₗ[R] S →ₗ[R] M) (hswap : ∀ a b : S, f a b + f b a = 0)
    (hleibniz : ∀ a b c : S, f (a * b) c - f a (b * c) + f (c * a) b = 0) :
    cyclicHomology R S 1 →ₗ[R] M :=
  (Submodule.liftQ _ (TensorProduct.lift f) <| sup_le
    (by
      rintro _ ⟨t, rfl⟩; rw [LinearMap.mem_ker]
      refine TensorProduct.inductionOn t (fun p c ↦ ?_) fun _ _ hx hy ↦ by
        simp only [map_add] at hx hy ⊢; rw [hx, hy, add_zero]
      refine TensorProduct.inductionOn p (fun a b ↦ ?_) fun _ _ hx hy ↦ by
        simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy, add_zero]
      simpa [tensorHochschildB2_tmul] using hleibniz a b c)
    (by
      rintro _ ⟨t, rfl⟩; rw [LinearMap.mem_ker]
      refine TensorProduct.inductionOn t (fun a b ↦ ?_) fun _ _ hx hy ↦ by
        simp only [map_add] at hx hy ⊢; rw [hx, hy, add_zero]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, tensorCyclicT1_tmul, sub_neg_eq_add,
        map_add, TensorProduct.lift.tmul]; exact hswap a b)) ∘ₗ
    (cyclicHomologyOneEquivTensorQuotient R S).toLinearMap

/-- Evaluation of `cyclicHomologyOneLift` on a symbol `⟨a, b⟩`. -/
@[simp]
theorem cyclicHomologyOneLift_symbol {M : Type*} [AddCommGroup M] [Module R M]
    (f : S →ₗ[R] S →ₗ[R] M) (hswap : ∀ a b : S, f a b + f b a = 0)
    (hleibniz : ∀ a b c : S, f (a * b) c - f a (b * c) + f (c * a) b = 0) (a b : S) :
    cyclicHomologyOneLift R S f hswap hleibniz (cyclicHomologyOneSymbol R S a b) = f a b := by
  rw [cyclicHomologyOneLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    cyclicHomologyOneEquivTensorQuotient_symbol, Submodule.liftQ_apply, TensorProduct.lift.tmul]

end CommutativeDegreeOne

/-! ### Section 4: Concrete polynomial witnesses -/

section Witnesses

/-- Over any `ℚ`-algebra `R`, `HC_1(R[X]) = 0` since every `1`-form `p(X) dX` is exact. -/
theorem subsingleton_cyclicHomology_one_polynomial (R : Type*) [CommRing R] [Algebra ℚ R] :
    Subsingleton (cyclicHomology R (Polynomial R) 1) := by
  refine (cyclicHomologyOneEquivKaehlerQuotient R (Polynomial R)).toEquiv.subsingleton_congr.2 ?_
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨ω₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨ω₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  suffices hsurj : ∀ ω : Ω[Polynomial R⁄R],
      ω ∈ LinearMap.range (KaehlerDifferential.D R (Polynomial R)).toLinearMap by
    rw [Submodule.Quotient.eq]; exact sub_mem (hsurj ω₁) (hsurj ω₂)
  intro ω
  let p : Polynomial R := KaehlerDifferential.polynomialEquiv R ω
  let q : Polynomial R :=
    ∑ k ∈ p.support, Polynomial.monomial (k + 1) (algebraMap ℚ R ((k + 1 : ℚ)⁻¹) * p.coeff k)
  refine ⟨q, (KaehlerDifferential.polynomialEquiv R).injective ?_⟩
  change KaehlerDifferential.polynomialEquiv R (KaehlerDifferential.D R (Polynomial R) q) = p
  rw [KaehlerDifferential.polynomialEquiv_D]
  simp only [q, map_sum, Polynomial.derivative_monomial, Nat.add_sub_cancel]
  have hterm : ∀ k ∈ p.support,
      Polynomial.monomial k (algebraMap ℚ R ((k + 1 : ℚ)⁻¹) * p.coeff k * ((k + 1 : ℕ) : R)) =
        Polynomial.monomial k (p.coeff k) := fun k _ ↦ by
    congr 1
    have hcast : ((k + 1 : ℕ) : R) = algebraMap ℚ R (k + 1 : ℚ) := by simp
    rw [mul_right_comm, hcast, ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero k),
      map_one, one_mul]
  rw [Finset.sum_congr rfl hterm]
  exact (Polynomial.as_sum_support p).symm

/-- In the bivariate polynomial algebra `R[X₀, X₁]` over any nontrivial commutative ring `R`,
the class `⟨X₀, X₁⟩ ∈ HC_1(R[X₀, X₁])` is nonzero. -/
theorem cyclicHomologyOneSymbol_mvPolynomial_X_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    cyclicHomologyOneSymbol R (MvPolynomial (Fin 2) R)
      (MvPolynomial.X 0) (MvPolynomial.X 1) ≠ 0 := by
  intro hzero
  have hq := congrArg (cyclicHomologyOneEquivKaehlerQuotient R (MvPolynomial (Fin 2) R)) hzero
  rw [cyclicHomologyOneEquivKaehlerQuotient_symbol, map_zero, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨P, hP⟩ := hq
  have hrepr := congrArg (KaehlerDifferential.mvPolynomialBasis R (Fin 2)).repr hP
  have hcoord : ∀ i : Fin 2, MvPolynomial.pderiv i P =
      if (1 : Fin 2) = i then MvPolynomial.X 0 else 0 := fun i ↦ by
    have h := DFunLike.congr_fun hrepr i
    change (KaehlerDifferential.mvPolynomialBasis R (Fin 2)).repr
        (KaehlerDifferential.D R (MvPolynomial (Fin 2) R) P) i = _ at h
    rw [KaehlerDifferential.mvPolynomialBasis_repr_apply, map_smul,
      KaehlerDifferential.mvPolynomialBasis_repr_D_X] at h
    simpa [Finsupp.smul_apply, Finsupp.single_apply] using h
  have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv 0 P) = 0 := by
    rw [hcoord 0]; simp
  have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv 1 P) = 1 := by
    rw [hcoord 1]; simp
  rw [MvPolynomial.pderiv_comm] at h10
  exact zero_ne_one (h10.symm.trans h01)

/-- For every nontrivial commutative ring `R`, `HC_1(R[X₀, X₁])` is nontrivial. -/
theorem nontrivial_cyclicHomology_one_mvPolynomial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (cyclicHomology R (MvPolynomial (Fin 2) R) 1) :=
  ⟨⟨cyclicHomologyOneSymbol R (MvPolynomial (Fin 2) R) (MvPolynomial.X 0) (MvPolynomial.X 1), 0,
    cyclicHomologyOneSymbol_mvPolynomial_X_ne_zero R⟩⟩

end Witnesses

end TauCeti
