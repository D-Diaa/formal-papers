module

public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.DomCoprod

import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Alternating Unshuffle Contraction, Block-Swap Signs, and Associativity

This module develops combinatorial unshuffle contraction for curried alternating maps over any
commutative ring `R`:

1. **Unshuffle evaluation of curried alternating maps** (`AlternatingMap.unshuffleAlternating`):
   sums `Perm.sign σ • Φ (v ∘ σ ∘ Sum.inl) (v ∘ σ ∘ Sum.inr)` over left cosets
   `σ : Equiv.Perm.ModSumCongr ιa ιb`, packaged with linear-map functoriality
   (`AlternatingMap.unshuffleAlternatingLM`,
   `AlternatingMap.compAlternatingMap_unshuffleAlternating`,
   `AlternatingMap.unshuffleAlternating_compLinearMap`).
2. **Block-swap symmetry and signs** (`AlternatingMap.flipAlternating`,
   `AlternatingMap.unshuffleAlternating_domDomCongr_sumComm`, `AlternatingMap.blockSwapEquiv`,
   `AlternatingMap.sign_blockSwap`): identifies `Equiv.sumComm` with `flipAlternating` and proves
   that `blockSwapEquiv a b` has sign `(-1) ^ (a * b)`.
3. **Three-fold associativity** (`AlternatingMap.sumCongr₃Hom`, `AlternatingMap.ModSumCongr₃`,
   `AlternatingMap.unshuffleAlternating_assoc`): establishes associativity of
   `unshuffleAlternating` across `Equiv.sumAssoc ιa ιb ιc` via three-block coset quotients.

## Main declarations

- `AlternatingMap.uncurrySumEval`, `AlternatingMap.unshuffleSummand`,
  `AlternatingMap.unshuffleAlternating`, `AlternatingMap.unshuffleAlternatingLM`,
  `AlternatingMap.compAlternatingMap_unshuffleAlternating`,
  `AlternatingMap.unshuffleAlternating_compLinearMap`.
- `AlternatingMap.flipAlternating`, `AlternatingMap.unshuffleAlternating_domDomCongr_sumComm`,
  `AlternatingMap.blockSwapEquiv`, `AlternatingMap.sign_blockSwap`.
- `AlternatingMap.sumCongr₃Hom`, `AlternatingMap.ModSumCongr₃`,
  `AlternatingMap.unshuffleAlternating_assoc`.
-/

@[expose] public section

universe u v w

/-! ### 1. Unshuffle Evaluation, Block-Swap Signs, and Three-Fold Associativity -/

namespace AlternatingMap

open Equiv

section Unshuffle

variable {R : Type u} {M : Type v} {N : Type w}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Evaluate a curried alternating map `Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)` as a multilinear
map on `ιa ⊕ ιb → M`. -/
def uncurrySumEval {ιa ιb : Type*}
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) : (ιa ⊕ ιb → M) →ₘₗ[R] N where
  toFun v := Φ (v ∘ Sum.inl) (v ∘ Sum.inr)
  map_update_add' {_} v i x y := by
    classical
    cases i with
    | inl ia =>
      have h1 : Function.update v (Sum.inl ia) (x + y) ∘ Sum.inl =
          Function.update (v ∘ Sum.inl) ia (x + y) := by
        ext j; simp [Function.update]
      have h2 : Function.update v (Sum.inl ia) (x + y) ∘ Sum.inr = v ∘ Sum.inr := by
        ext j; simp [Function.update]
      have hx1 : Function.update v (Sum.inl ia) x ∘ Sum.inl =
          Function.update (v ∘ Sum.inl) ia x := by
        ext j; simp [Function.update]
      have hx2 : Function.update v (Sum.inl ia) x ∘ Sum.inr = v ∘ Sum.inr := by
        ext j; simp [Function.update]
      have hy1 : Function.update v (Sum.inl ia) y ∘ Sum.inl =
          Function.update (v ∘ Sum.inl) ia y := by
        ext j; simp [Function.update]
      have hy2 : Function.update v (Sum.inl ia) y ∘ Sum.inr = v ∘ Sum.inr := by
        ext j; simp [Function.update]
      rw [h1, h2, hx1, hx2, hy1, hy2, Φ.map_update_add, add_apply]
    | inr ib =>
      have h1 : Function.update v (Sum.inr ib) (x + y) ∘ Sum.inl = v ∘ Sum.inl := by
        ext j; simp [Function.update]
      have h2 : Function.update v (Sum.inr ib) (x + y) ∘ Sum.inr =
          Function.update (v ∘ Sum.inr) ib (x + y) := by
        ext j; simp [Function.update]
      have hx1 : Function.update v (Sum.inr ib) x ∘ Sum.inl = v ∘ Sum.inl := by
        ext j; simp [Function.update]
      have hx2 : Function.update v (Sum.inr ib) x ∘ Sum.inr =
          Function.update (v ∘ Sum.inr) ib x := by
        ext j; simp [Function.update]
      have hy1 : Function.update v (Sum.inr ib) y ∘ Sum.inl = v ∘ Sum.inl := by
        ext j; simp [Function.update]
      have hy2 : Function.update v (Sum.inr ib) y ∘ Sum.inr =
          Function.update (v ∘ Sum.inr) ib y := by
        ext j; simp [Function.update]
      rw [h1, h2, hx1, hx2, hy1, hy2, (Φ (v ∘ Sum.inl)).map_update_add]
  map_update_smul' {_} v i c x := by
    classical
    cases i with
    | inl ia =>
      have h1 : Function.update v (Sum.inl ia) (c • x) ∘ Sum.inl =
          Function.update (v ∘ Sum.inl) ia (c • x) := by
        ext j; simp [Function.update]
      have h2 : Function.update v (Sum.inl ia) (c • x) ∘ Sum.inr = v ∘ Sum.inr := by
        ext j; simp [Function.update]
      have hx1 : Function.update v (Sum.inl ia) x ∘ Sum.inl =
          Function.update (v ∘ Sum.inl) ia x := by
        ext j; simp [Function.update]
      have hx2 : Function.update v (Sum.inl ia) x ∘ Sum.inr = v ∘ Sum.inr := by
        ext j; simp [Function.update]
      rw [h1, h2, hx1, hx2, Φ.map_update_smul, smul_apply, RingHom.id_apply]
    | inr ib =>
      have h1 : Function.update v (Sum.inr ib) (c • x) ∘ Sum.inl = v ∘ Sum.inl := by
        ext j; simp [Function.update]
      have h2 : Function.update v (Sum.inr ib) (c • x) ∘ Sum.inr =
          Function.update (v ∘ Sum.inr) ib (c • x) := by
        ext j; simp [Function.update]
      have hx1 : Function.update v (Sum.inr ib) x ∘ Sum.inl = v ∘ Sum.inl := by
        ext j; simp [Function.update]
      have hx2 : Function.update v (Sum.inr ib) x ∘ Sum.inr =
          Function.update (v ∘ Sum.inr) ib x := by
        ext j; simp [Function.update]
      rw [h1, h2, hx1, hx2, (Φ (v ∘ Sum.inl)).map_update_smul, RingHom.id_apply]

@[simp]
theorem uncurrySumEval_apply {ιa ιb : Type*}
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) (v : ιa ⊕ ιb → M) :
    uncurrySumEval Φ v = Φ (v ∘ Sum.inl) (v ∘ Sum.inr) := rfl

/-- Summand used in `AlternatingMap.unshuffleAlternating`. -/
def unshuffleSummand {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N))
    (σ : Perm.ModSumCongr ιa ιb) : (ιa ⊕ ιb → M) →ₘₗ[R] N :=
  Quotient.liftOn' σ
    (fun σ ↦ Perm.sign σ • (uncurrySumEval Φ).domDomCongr σ)
    (fun σ₁ σ₂ H ↦ by
      rw [QuotientGroup.leftRel_apply] at H
      obtain ⟨⟨sl, sr⟩, h⟩ := H
      replace h := inv_mul_eq_iff_eq_mul.mp h.symm
      ext v
      simp only [_root_.smul_apply, MultilinearMap.domDomCongr_apply,
        uncurrySumEval_apply, Function.comp_def]
      have hsgn : Perm.sign (σ₁ * Perm.sumCongrHom ιa ιb (sl, sr)) =
          Perm.sign σ₁ * (Perm.sign sl * Perm.sign sr) := by simp
      rw [h, hsgn, mul_smul, mul_smul, smul_left_cancel_iff]
      have hargL : (fun x ↦ v ((σ₁ * Perm.sumCongrHom ιa ιb (sl, sr)) (Sum.inl x))) =
          (fun x ↦ v (σ₁ (Sum.inl x))) ∘ sl := rfl
      have hargR : (fun x ↦ v ((σ₁ * Perm.sumCongrHom ιa ιb (sl, sr)) (Sum.inr x))) =
          (fun x ↦ v (σ₁ (Sum.inr x))) ∘ sr := rfl
      rw [hargL, hargR, Φ.map_congr_perm (fun x ↦ v (σ₁ (Sum.inl x))) sl,
        _root_.smul_apply,
        (Φ ((fun x ↦ v (σ₁ (Sum.inl x))) ∘ sl)).map_congr_perm
          (fun x ↦ v (σ₁ (Sum.inr x))) sr,
        smul_comm (Perm.sign sl) (Perm.sign sr), ← _root_.smul_apply,
        ← Φ.map_congr_perm (fun x ↦ v (σ₁ (Sum.inl x))) sl])

theorem unshuffleSummand_mk {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) (σ : Perm (ιa ⊕ ιb)) (v : ιa ⊕ ιb → M) :
    unshuffleSummand Φ (Quotient.mk'' σ) v =
      Perm.sign σ • Φ (v ∘ σ ∘ Sum.inl) (v ∘ σ ∘ Sum.inr) := rfl

private lemma unshuffleSummand_add_swap {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) (σ : Perm.ModSumCongr ιa ιb)
    {v : ιa ⊕ ιb → M} {i j : ιa ⊕ ιb} (hv : v i = v j) (hij : i ≠ j) :
    unshuffleSummand Φ σ v + unshuffleSummand Φ (Equiv.swap i j • σ) v = 0 := by
  induction σ using Quotient.inductionOn' with | _ σ
  dsimp only [MulAction.Quotient.smul_mk]
  rw [unshuffleSummand_mk, unshuffleSummand_mk, smul_eq_mul, Perm.sign_mul,
    Perm.sign_swap hij, neg_mul, one_mul, Units.neg_smul]
  have hL : v ∘ ⇑(Equiv.swap i j * σ) ∘ Sum.inl = v ∘ ⇑σ ∘ Sum.inl := by
    ext k; simp only [Function.comp_apply, Perm.coe_mul]; exact Equiv.apply_swap_eq_self hv _
  have hR : v ∘ ⇑(Equiv.swap i j * σ) ∘ Sum.inr = v ∘ ⇑σ ∘ Sum.inr := by
    ext k; simp only [Function.comp_apply, Perm.coe_mul]; exact Equiv.apply_swap_eq_self hv _
  rw [hL, hR, add_neg_cancel]

private lemma unshuffleSummand_eq_zero_of_invariant {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) (σ : Perm.ModSumCongr ιa ιb)
    {v : ιa ⊕ ιb → M} {i j : ιa ⊕ ιb} (hv : v i = v j) (hij : i ≠ j)
    (hσ : Equiv.swap i j • σ = σ) : unshuffleSummand Φ σ v = 0 := by
  induction σ using Quotient.inductionOn' with | _ σ
  obtain ⟨⟨sl, sr⟩, hσ⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' hσ)
  rw [unshuffleSummand_mk]
  rcases hi : σ⁻¹ i with i' | i' <;> rcases hj : σ⁻¹ j with j' | j' <;>
    rw [Perm.inv_eq_iff_eq] at hi hj <;> subst hi hj
  · have hz : Φ (v ∘ σ ∘ Sum.inl) = 0 :=
      Φ.map_eq_zero_of_eq _ hv fun hij' ↦ hij (hij' ▸ rfl)
    rw [hz, zero_apply, smul_zero]
  · simpa using congr($hσ (Sum.inl i'))
  · simpa using congr($hσ (Sum.inr i'))
  · have hz : (Φ (v ∘ σ ∘ Sum.inl)) (v ∘ σ ∘ Sum.inr) = 0 :=
      (Φ (v ∘ σ ∘ Sum.inl)).map_eq_zero_of_eq _ hv fun hij' ↦ hij (hij' ▸ rfl)
    rw [hz, smul_zero]

/-- Given a bilinearly-curried alternating map `Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)`,
`unshuffleAlternating Φ : M [⋀^ιa ⊕ ιb]→ₗ[R] N` sums `sign(σ) • Φ (v ∘ σ ∘ inl) (v ∘ σ ∘ inr)`
over all `(ιa, ιb)`-unshuffle cosets `σ : Perm.ModSumCongr ιa ιb`. -/
noncomputable def unshuffleAlternating {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) : M [⋀^ιa ⊕ ιb]→ₗ[R] N :=
  { ∑ σ : Perm.ModSumCongr ιa ιb, unshuffleSummand Φ σ with
    toFun := fun v ↦ (⇑(∑ σ : Perm.ModSumCongr ιa ιb, unshuffleSummand Φ σ)) v
    map_eq_zero_of_eq' := fun v i j hv hij ↦ by
      rw [_root_.sum_apply]
      exact Finset.sum_involution (fun σ _ ↦ Equiv.swap i j • σ)
        (fun σ _ ↦ unshuffleSummand_add_swap Φ σ hv hij)
        (fun σ _ ↦ mt <| unshuffleSummand_eq_zero_of_invariant Φ σ hv hij)
        (fun σ _ ↦ Finset.mem_univ _) (fun σ _ ↦ Equiv.swap_smul_involutive i j σ) }

@[simp]
theorem unshuffleAlternating_apply {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) (v : ιa ⊕ ιb → M) :
    unshuffleAlternating Φ v =
      ∑ σ : Perm.ModSumCongr ιa ιb, unshuffleSummand Φ σ v := by
  simp [unshuffleAlternating]

@[simp]
theorem unshuffleAlternating_zero {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb] :
    unshuffleAlternating (0 : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) = 0 := by
  ext v
  simp only [unshuffleAlternating_apply, zero_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  simp [unshuffleSummand_mk]

@[simp]
theorem unshuffleAlternating_add {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ₁ Φ₂ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) :
    unshuffleAlternating (Φ₁ + Φ₂) = unshuffleAlternating Φ₁ + unshuffleAlternating Φ₂ := by
  ext v
  simp only [unshuffleAlternating_apply, add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  simp [unshuffleSummand_mk, smul_add]

@[simp]
theorem unshuffleAlternating_smul {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (c : R) (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) :
    unshuffleAlternating (c • Φ) = c • unshuffleAlternating Φ := by
  ext v
  simp only [unshuffleAlternating_apply, smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  simp [unshuffleSummand_mk, smul_comm c]

/-- Linear map packaging `AlternatingMap.unshuffleAlternating`. -/
noncomputable def unshuffleAlternatingLM (ιa ιb : Type*) [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb] :
    (M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) →ₗ[R] (M [⋀^ιa ⊕ ιb]→ₗ[R] N) where
  toFun := unshuffleAlternating
  map_add' := unshuffleAlternating_add
  map_smul' := unshuffleAlternating_smul

@[simp]
theorem unshuffleAlternatingLM_apply {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) :
    unshuffleAlternatingLM (R := R) (M := M) (N := N) ιa ιb Φ = unshuffleAlternating Φ := rfl

/-- Postcomposing the codomain of `Φ` by a linear map `g` commutes with `unshuffleAlternating`. -/
theorem compAlternatingMap_unshuffleAlternating {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb] {N₂ : Type*} [AddCommGroup N₂] [Module R N₂]
    (g : N →ₗ[R] N₂) (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) :
    g.compAlternatingMap (unshuffleAlternating Φ) =
      unshuffleAlternating ((LinearMap.compAlternatingMapₗ R g).compAlternatingMap Φ) := by
  ext v
  simp only [LinearMap.compAlternatingMap_apply, unshuffleAlternating_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  simp [unshuffleSummand_mk, Units.smul_def]

/-- Precomposing all arguments of `Φ` with a linear map `h : M₂ →ₗ[R] M` commutes with
`unshuffleAlternating`. -/
theorem unshuffleAlternating_compLinearMap {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb] {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    (h : M₂ →ₗ[R] M) (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) :
    (unshuffleAlternating Φ).compLinearMap h =
      unshuffleAlternating
        (((AlternatingMap.mk
          (toMultilinearMap :=
            { toFun := fun v ↦ (Φ (h ∘ v)).compLinearMap h
              map_update_add' := fun {_} v i x y ↦ by
                ext w
                have hv : h ∘ Function.update v i (x + y) =
                    Function.update (h ∘ v) i (h x + h y) := by
                  ext j; by_cases hj : j = i <;> simp [Function.update, hj]
                have hx : h ∘ Function.update v i x = Function.update (h ∘ v) i (h x) := by
                  ext j; by_cases hj : j = i <;> simp [Function.update, hj]
                have hy : h ∘ Function.update v i y = Function.update (h ∘ v) i (h y) := by
                  ext j; by_cases hj : j = i <;> simp [Function.update, hj]
                simp [hv, hx, hy]
              map_update_smul' := fun {_} v i c x ↦ by
                ext w
                have hv : h ∘ Function.update v i (c • x) =
                    Function.update (h ∘ v) i (c • h x) := by
                  ext j; by_cases hj : j = i <;> simp [Function.update, hj]
                have hx : h ∘ Function.update v i x = Function.update (h ∘ v) i (h x) := by
                  ext j; by_cases hj : j = i <;> simp [Function.update, hj]
                simp [hv, hx] })
          (fun v i j hv hij ↦ by
            ext w
            exact congrArg (fun f : M [⋀^ιb]→ₗ[R] N ↦ f (h ∘ w))
              (Φ.map_eq_zero_of_eq (h ∘ v) (by simp [hv]) hij))) :
          M₂ [⋀^ιa]→ₗ[R] (M₂ [⋀^ιb]→ₗ[R] N))) := by
  ext v
  simp only [compLinearMap_apply, unshuffleAlternating_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  rfl

/-- Flipping the two curried alternating blocks of `Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)`. -/
def flipAlternating {ιa ιb : Type*}
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) : M [⋀^ιb]→ₗ[R] (M [⋀^ιa]→ₗ[R] N) where
  toFun v :=
    { toFun := fun u ↦ Φ u v
      map_update_add' := fun {_} u i x y ↦ by simp
      map_update_smul' := fun {_} u i c x ↦ by simp
      map_eq_zero_of_eq' := fun u i j hu hij ↦ by
        rw [Φ.map_eq_zero_of_eq u hu hij, zero_apply] }
  map_update_add' {_} v i x y := by
    ext u
    simp
  map_update_smul' {_} v i c x := by
    ext u
    simp
  map_eq_zero_of_eq' v i j hv hij := by
    ext u
    exact (Φ u).map_eq_zero_of_eq v hv hij

@[simp]
theorem flipAlternating_apply {ιa ιb : Type*}
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) (v : ιb → M) (u : ιa → M) :
    flipAlternating Φ v u = Φ u v := rfl

/-- Swapping the two sum blocks via `Equiv.sumComm` matches `flipAlternating` with no sign
change on the sum type `ιb ⊕ ιa`. -/
theorem unshuffleAlternating_domDomCongr_sumComm {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] N)) :
    (unshuffleAlternating Φ).domDomCongr (Equiv.sumComm ιa ιb) =
      unshuffleAlternating (flipAlternating Φ) := by
  let e : ιa ⊕ ιb ≃ ιb ⊕ ιa := Equiv.sumComm ιa ιb
  let qEquiv : Perm.ModSumCongr ιa ιb ≃ Perm.ModSumCongr ιb ιa :=
    { toFun := Quotient.map' (fun σ ↦ e.permCongr σ) fun σ₁ σ₂ H ↦ by
        rw [QuotientGroup.leftRel_apply] at H ⊢
        obtain ⟨⟨sl, sr⟩, h⟩ := H
        refine ⟨(sr, sl), ?_⟩
        ext x
        have hmul : (e.permCongr σ₁)⁻¹ (e.permCongr σ₂ x) = e ((σ₁⁻¹ * σ₂) (e.symm x)) := by
          change (e.permCongr σ₁).symm (e.permCongr σ₂ x) = _
          rw [Equiv.symm_apply_eq]
          simp [e, Equiv.permCongr_apply, Perm.coe_mul, Perm.inv_def]
        rw [Perm.mul_apply, hmul, ← h]
        rcases x with x | x <;> rfl
      invFun := Quotient.map' (fun τ ↦ e.symm.permCongr τ) fun τ₁ τ₂ H ↦ by
        rw [QuotientGroup.leftRel_apply] at H ⊢
        obtain ⟨⟨sr, sl⟩, h⟩ := H
        refine ⟨(sl, sr), ?_⟩
        ext x
        have hmul : (e.symm.permCongr τ₁)⁻¹ (e.symm.permCongr τ₂ x) =
            e.symm ((τ₁⁻¹ * τ₂) (e x)) := by
          change (e.symm.permCongr τ₁).symm (e.symm.permCongr τ₂ x) = _
          rw [Equiv.symm_apply_eq]
          simp [e, Equiv.permCongr_apply, Perm.coe_mul, Perm.inv_def]
        rw [Perm.mul_apply, hmul, ← h]
        rcases x with x | x <;> rfl
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ σ
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        refine ⟨(1, 1), ?_⟩
        rw [Perm.sumCongrHom_apply, Perm.sumCongr_one, eq_comm, inv_mul_eq_one]
        ext x; simp [Equiv.permCongr_apply]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ τ
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        refine ⟨(1, 1), ?_⟩
        rw [Perm.sumCongrHom_apply, Perm.sumCongr_one, eq_comm, inv_mul_eq_one]
        ext x; simp [Equiv.permCongr_apply] }
  ext v
  simp only [domDomCongr_apply, unshuffleAlternating_apply]
  refine Fintype.sum_equiv qEquiv _ _ fun σ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  have hq : qEquiv (Quotient.mk'' σ) = Quotient.mk'' (e.permCongr σ) := rfl
  rw [hq, unshuffleSummand_mk, unshuffleSummand_mk, Perm.sign_permCongr, flipAlternating_apply]
  have hL : v ∘ ⇑(e.permCongr σ) ∘ Sum.inr = v ∘ ⇑e ∘ ⇑σ ∘ Sum.inl := by
    ext x; simp [e, Equiv.permCongr_apply]
  have hR : v ∘ ⇑(e.permCongr σ) ∘ Sum.inl = v ∘ ⇑e ∘ ⇑σ ∘ Sum.inr := by
    ext x; simp [e, Equiv.permCongr_apply]
  dsimp only [e] at hL hR ⊢
  rw [hL, hR]
  rfl

/-- Block-swap permutation on `Fin (a + b)` swapping the first `a` coordinates past the last `b`
coordinates (viewed as an element of `Perm (Fin (a + b))` via `finCongr (Nat.add_comm b a)`). -/
def blockSwapEquiv (a b : ℕ) : Fin (b + a) ≃ Fin (a + b) :=
  (finSumFinEquiv (m := b) (n := a)).symm.trans
    ((Equiv.sumComm (Fin b) (Fin a)).trans (finSumFinEquiv (m := a) (n := b)))

@[simp]
theorem blockSwapEquiv_symm (a b : ℕ) :
    (blockSwapEquiv a b).symm = blockSwapEquiv b a := by
  ext x
  simp [blockSwapEquiv, Equiv.trans_assoc]

/-- The permutation `(finCongr (Nat.add_comm a b)).trans (blockSwapEquiv a b)` on `Fin (a + b)`
has sign `(-1) ^ (a * b)`. -/
theorem sign_blockSwap (a b : ℕ) :
    Perm.sign ((finCongr (Nat.add_comm a b)).trans (blockSwapEquiv a b)) =
      (-1 : ℤˣ) ^ (a * b) := by
  induction a with
  | zero =>
    have hid : (finCongr (Nat.add_comm 0 b)).trans (blockSwapEquiv 0 b) = 1 := by
      ext i
      have hsymm : (finSumFinEquiv (m := b) (n := 0)).symm (finCongr (Nat.add_comm 0 b) i) =
          Sum.inl ⟨i, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        rw [finSumFinEquiv_apply_left]
        simp
      simp only [Equiv.trans_apply, blockSwapEquiv, hsymm, Equiv.sumComm_apply, Sum.swap_inl,
        finSumFinEquiv_apply_right, Fin.val_natAdd, zero_add, Perm.coe_one, id_eq]
    rw [hid, Perm.sign_one, zero_mul, pow_zero]
  | succ a ih =>
    let π : Perm (Fin (a + 1 + b)) :=
      (finCongr (Nat.add_comm (a + 1) b)).trans (blockSwapEquiv (a + 1) b)
    let π₀ : Perm (Fin (a + b)) :=
      (finCongr (Nat.add_comm a b)).trans (blockSwapEquiv a b)
    let eCast : Fin (a + 1 + b) ≃ Fin (a + b + 1) := finCongr (by omega)
    let embL : Fin (a + b) ↪ Fin (a + b + 1) := Fin.castSuccEmb
    let embR : Fin (b + 1) ↪ Fin (a + b + 1) :=
      (Fin.natAddEmb a).trans (finCongr (by omega : a + (b + 1) = a + b + 1)).toEmbedding
    let σL : Perm (Fin (a + b + 1)) := Perm.viaFintypeEmbedding π₀ embL
    let σR : Perm (Fin (a + b + 1)) :=
      Perm.viaFintypeEmbedding (Fin.cycleRange (Fin.last b)) embR
    have hπ_val : ∀ i : Fin (a + 1 + b),
        (π i : ℕ) = if (i : ℕ) < b then a + 1 + (i : ℕ) else (i : ℕ) - b := by
      intro i
      dsimp only [π, Equiv.trans_apply, blockSwapEquiv]
      have hsymm : (finSumFinEquiv (m := b) (n := a + 1)).symm
          (finCongr (Nat.add_comm (a + 1) b) i) =
          if h : (i : ℕ) < b then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i - b, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        split_ifs with h <;> ext <;> simp [Fin.val_cast]; omega
      rw [hsymm]
      split_ifs
      · simp
      · simp
    have hπ0_val : ∀ i : Fin (a + b),
        (π₀ i : ℕ) = if (i : ℕ) < b then a + (i : ℕ) else (i : ℕ) - b := by
      intro i
      dsimp only [π₀, Equiv.trans_apply, blockSwapEquiv]
      have hsymm : (finSumFinEquiv (m := b) (n := a)).symm
          (finCongr (Nat.add_comm a b) i) =
          if h : (i : ℕ) < b then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i - b, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        split_ifs with h <;> ext <;> simp [Fin.val_cast]; omega
      rw [hsymm]
      split_ifs
      · simp
      · simp
    have hEq : eCast.permCongr π = σR * σL := by
      ext i
      rw [Perm.mul_apply]
      have hlhs : ((eCast.permCongr π) i : ℕ) =
          if (i : ℕ) < b then a + 1 + (i : ℕ) else (i : ℕ) - b := by
        simpa [eCast, Equiv.permCongr_apply] using hπ_val (eCast.symm i)
      rw [hlhs]
      by_cases hi : (i : ℕ) < a + b
      · have hi' : i = embL ⟨i, hi⟩ := by ext; simp [embL]
        have hσL : (σL i : ℕ) = (π₀ ⟨i, hi⟩ : ℕ) := by
          conv_lhs => rw [hi']
          dsimp only [σL]
          rw [Perm.viaFintypeEmbedding_apply_image]
          rfl
        rw [hπ0_val] at hσL
        by_cases hib : (i : ℕ) < b
        · simp only [hib, ↓reduceIte] at hσL ⊢
          have hj : σL i = embR ⟨(i : ℕ), by omega⟩ := by
            ext
            simp only [embR, Function.Embedding.trans_apply, Fin.natAddEmb_apply,
              Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            omega
          rw [hj]
          dsimp only [σR]
          have hlt : (⟨(i : ℕ), by omega⟩ : Fin (b + 1)) < Fin.last b := Fin.mk_lt_mk.mpr hib
          rw [Perm.viaFintypeEmbedding_apply_image, Fin.cycleRange_of_lt hlt]
          simp only [embR, Function.Embedding.trans_apply, Fin.natAddEmb_apply,
            Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
          change a + 1 + (i : ℕ) = a + (((⟨(i : ℕ), _⟩ : Fin (b + 1)) + 1 : Fin (b + 1)) : ℕ)
          rw [Fin.val_add_one_of_lt hlt, Fin.val_mk]
          omega
        · simp only [hib, ↓reduceIte] at hσL ⊢
          have hnot : σL i ∉ Set.range embR := by
            rintro ⟨j, hj⟩
            have hjv := congrArg Fin.val hj
            simp only [embR, Function.Embedding.trans_apply, Fin.natAddEmb_apply,
              Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at hjv
            omega
          dsimp only [σR]
          rw [Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot]
          exact hσL.symm
      · have hi_last : i = Fin.last (a + b) := by ext; simp; omega
        have hnotL : i ∉ Set.range embL := by
          rintro ⟨j, hj⟩
          have hjv := congrArg Fin.val hj
          simp [embL, hi_last] at hjv
          omega
        have hσL : σL i = Fin.last (a + b) := by
          dsimp only [σL]
          rw [Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnotL, hi_last]
        have hj : σL i = embR (Fin.last b) := by
          ext; simp [hσL, embR]
        rw [hj]
        dsimp only [σR]
        rw [Perm.viaFintypeEmbedding_apply_image, Fin.cycleRange_self]
        simp only [embR, Function.Embedding.trans_apply, Fin.natAddEmb_apply,
          Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_zero,
          add_zero]
        split_ifs with hb <;> omega
    have hsgn : Perm.sign π = Perm.sign σR * Perm.sign σL := by
      rw [← Perm.sign_permCongr eCast π, hEq, Perm.sign_mul]
    rw [hsgn, show Perm.sign σR = (-1 : ℤˣ) ^ b by
        dsimp only [σR]; rw [Perm.viaFintypeEmbedding_sign, Fin.sign_cycleRange]; rfl,
      show Perm.sign σL = Perm.sign π₀ by simp [σL], ih, ← pow_add,
      show b + a * b = (a + 1) * b by ring]

/-- Three-block subgroup `(sa, sb, sc) ↦ sumCongr sa (sumCongr sb sc)` in
`Perm (ιa ⊕ (ιb ⊕ ιc))`. -/
def sumCongr₃Hom (ιa ιb ιc : Type*) :
    Perm ιa × Perm ιb × Perm ιc →* Perm (ιa ⊕ (ιb ⊕ ιc)) where
  toFun p := Perm.sumCongr p.1 (Perm.sumCongr p.2.1 p.2.2)
  map_one' := by ext x; rcases x with x | x | x <;> rfl
  map_mul' p q := by ext x; rcases x with x | x | x <;> rfl

/-- Three-block quotient `Perm (ιa ⊕ (ιb ⊕ ιc)) ⧸ (sumCongr₃Hom ιa ιb ιc).range`. -/
abbrev ModSumCongr₃ (ιa ιb ιc : Type*) :=
  Perm (ιa ⊕ (ιb ⊕ ιc)) ⧸ (sumCongr₃Hom ιa ιb ιc).range

private lemma sumCongr₃_le_right (ιa ιb ιc : Type*) :
    (sumCongr₃Hom ιa ιb ιc).range ≤ (Perm.sumCongrHom ιa (ιb ⊕ ιc)).range := by
  rintro _ ⟨⟨sa, sb, sc⟩, rfl⟩
  exact ⟨(sa, Perm.sumCongr sb sc), rfl⟩

private noncomputable def modSumCongr₃RightEquiv (ιa ιb ιc : Type*) :
    ModSumCongr₃ ιa ιb ιc ≃ Perm.ModSumCongr ιa (ιb ⊕ ιc) × Perm.ModSumCongr ιb ιc :=
  let H₁ := (sumCongr₃Hom ιa ιb ιc).range
  let H₂ := (Perm.sumCongrHom ιa (ιb ⊕ ιc)).range
  let e₂ := (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa) (β := ιb ⊕ ιc))).symm
  let eSub : H₂ ⧸ H₁.subgroupOf H₂ ≃ Perm.ModSumCongr ιb ιc :=
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun h ↦ Quotient.mk'' (e₂ h).2)
        (fun h₁ h₂ H ↦ by
          rw [QuotientGroup.leftRel_apply] at H
          obtain ⟨⟨sa, sb, sc⟩, hmem⟩ := H
          have h3 : Perm.sumCongrHom ιa (ιb ⊕ ιc) (e₂ (h₁⁻¹ * h₂)) =
              Perm.sumCongrHom ιa (ιb ⊕ ιc) (sa, Perm.sumCongr sb sc) := by
            have h2 := congrArg Subtype.val <| MulEquiv.apply_symm_apply
              (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa) (β := ιb ⊕ ιc)))
              (h₁⁻¹ * h₂)
            exact h2.trans hmem.symm
          have heq : (e₂ (h₁⁻¹ * h₂)).2 = Perm.sumCongr sb sc :=
            congrArg Prod.snd (Perm.sumCongrHom_injective h3)
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          refine ⟨(sb, sc), ?_⟩
          rw [Perm.sumCongrHom_apply, ← heq, map_mul, map_inv, Prod.snd_mul, Prod.snd_inv])
      invFun := fun q ↦ Quotient.liftOn' q
        (fun τ ↦ Quotient.mk'' ⟨Perm.sumCongr 1 τ, ⟨(1, τ), rfl⟩⟩)
        (fun τ₁ τ₂ H ↦ by
          rw [QuotientGroup.leftRel_apply] at H
          obtain ⟨⟨sb, sc⟩, h⟩ := H
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          refine ⟨(1, sb, sc), ?_⟩
          ext x
          rw [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply]
          have hτ : Perm.sumCongr sb sc = τ₁⁻¹ * τ₂ := h
          rcases x with x | x
          · simp [sumCongr₃Hom]
          · have hx := congrArg (fun p : Perm (ιb ⊕ ιc) ↦ p x) hτ
            simpa [sumCongr₃Hom] using hx)
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ h
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        refine ⟨((e₂ h).1, 1, 1), ?_⟩
        have h2 := congrArg Subtype.val (MulEquiv.apply_symm_apply
          (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa) (β := ιb ⊕ ιc))) h)
        have hval : (h : Perm (ιa ⊕ (ιb ⊕ ιc))) = Perm.sumCongr (e₂ h).1 (e₂ h).2 :=
          h2.symm
        ext x
        rw [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, hval, Perm.mul_apply]
        rcases x with x | x <;> simp [sumCongr₃Hom]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ τ
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have heq : (e₂ ⟨Perm.sumCongr 1 τ, ⟨(1, τ), rfl⟩⟩).2 = τ := by
          have h2 := MulEquiv.symm_apply_apply
            (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa) (β := ιb ⊕ ιc)))
            (1, τ)
          exact congrArg Prod.snd h2
        refine ⟨(1, 1), ?_⟩
        simp [heq] }
  (Subgroup.quotientEquivProdOfLE (sumCongr₃_le_right ιa ιb ιc)).trans
    (Equiv.prodCongr (Equiv.refl _) eSub)

/-- Three-block subgroup `(sa, sb, sc) ↦ sumCongr (sumCongr sa sb) sc` in
`Perm ((ιa ⊕ ιb) ⊕ ιc)`. -/
def sumCongr₃LeftHom (ιa ιb ιc : Type*) :
    Perm ιa × Perm ιb × Perm ιc →* Perm ((ιa ⊕ ιb) ⊕ ιc) where
  toFun p := Perm.sumCongr (Perm.sumCongr p.1 p.2.1) p.2.2
  map_one' := by ext x; rcases x with (x | x) | x <;> rfl
  map_mul' p q := by ext x; rcases x with (x | x) | x <;> rfl

/-- Left three-block quotient `Perm ((ιa ⊕ ιb) ⊕ ιc) ⧸ (sumCongr₃LeftHom ιa ιb ιc).range`. -/
abbrev ModSumCongr₃Left (ιa ιb ιc : Type*) :=
  Perm ((ιa ⊕ ιb) ⊕ ιc) ⧸ (sumCongr₃LeftHom ιa ιb ιc).range

private lemma sumCongr₃Left_le_left (ιa ιb ιc : Type*) :
    (sumCongr₃LeftHom ιa ιb ιc).range ≤ (Perm.sumCongrHom (ιa ⊕ ιb) ιc).range := by
  rintro _ ⟨⟨sa, sb, sc⟩, rfl⟩
  exact ⟨(Perm.sumCongr sa sb, sc), rfl⟩

private noncomputable def modSumCongr₃LeftEquiv (ιa ιb ιc : Type*) :
    ModSumCongr₃Left ιa ιb ιc ≃ Perm.ModSumCongr (ιa ⊕ ιb) ιc × Perm.ModSumCongr ιa ιb :=
  let H₁ := (sumCongr₃LeftHom ιa ιb ιc).range
  let H₂ := (Perm.sumCongrHom (ιa ⊕ ιb) ιc).range
  let e₂ := (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa ⊕ ιb) (β := ιc))).symm
  let eSub : H₂ ⧸ H₁.subgroupOf H₂ ≃ Perm.ModSumCongr ιa ιb :=
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun h ↦ Quotient.mk'' (e₂ h).1)
        (fun h₁ h₂ H ↦ by
          rw [QuotientGroup.leftRel_apply] at H
          obtain ⟨⟨sa, sb, sc⟩, hmem⟩ := H
          have h3 : Perm.sumCongrHom (ιa ⊕ ιb) ιc (e₂ (h₁⁻¹ * h₂)) =
              Perm.sumCongrHom (ιa ⊕ ιb) ιc (Perm.sumCongr sa sb, sc) := by
            have h2 := congrArg Subtype.val <| MulEquiv.apply_symm_apply
              (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa ⊕ ιb) (β := ιc)))
              (h₁⁻¹ * h₂)
            exact h2.trans hmem.symm
          have heq : (e₂ (h₁⁻¹ * h₂)).1 = Perm.sumCongr sa sb :=
            congrArg Prod.fst (Perm.sumCongrHom_injective h3)
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          refine ⟨(sa, sb), ?_⟩
          rw [Perm.sumCongrHom_apply, ← heq, map_mul, map_inv, Prod.fst_mul, Prod.fst_inv])
      invFun := fun q ↦ Quotient.liftOn' q
        (fun τ ↦ Quotient.mk'' ⟨Perm.sumCongr τ 1, ⟨(τ, 1), rfl⟩⟩)
        (fun τ₁ τ₂ H ↦ by
          rw [QuotientGroup.leftRel_apply] at H
          obtain ⟨⟨sa, sb⟩, h⟩ := H
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          refine ⟨(sa, sb, 1), ?_⟩
          ext x
          rw [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply]
          have hτ : Perm.sumCongr sa sb = τ₁⁻¹ * τ₂ := h
          rcases x with x | x
          · have hx := congrArg (fun p : Perm (ιa ⊕ ιb) ↦ p x) hτ
            simpa [sumCongr₃LeftHom] using hx
          · simp [sumCongr₃LeftHom])
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ h
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        refine ⟨(1, 1, (e₂ h).2), ?_⟩
        have h2 := congrArg Subtype.val (MulEquiv.apply_symm_apply
          (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa ⊕ ιb) (β := ιc))) h)
        have hval : (h : Perm ((ιa ⊕ ιb) ⊕ ιc)) = Perm.sumCongr (e₂ h).1 (e₂ h).2 :=
          h2.symm
        ext x
        rw [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, hval, Perm.mul_apply]
        rcases x with x | x <;> simp [sumCongr₃LeftHom]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with | _ τ
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have heq : (e₂ ⟨Perm.sumCongr τ 1, ⟨(τ, 1), rfl⟩⟩).1 = τ := by
          have h2 := MulEquiv.symm_apply_apply
            (MonoidHom.ofInjective (Perm.sumCongrHom_injective (α := ιa ⊕ ιb) (β := ιc)))
            (τ, 1)
          exact congrArg Prod.fst h2
        refine ⟨(1, 1), ?_⟩
        simp [heq] }
  (Subgroup.quotientEquivProdOfLE (sumCongr₃Left_le_left ιa ιb ιc)).trans
    (Equiv.prodCongr (Equiv.refl _) eSub)

/-- Three-fold associativity of `AlternatingMap.unshuffleAlternating` across `Equiv.sumAssoc`. -/
theorem unshuffleAlternating_assoc {ιa ιb ιc : Type*}
    [Fintype ιa] [Fintype ιb] [Fintype ιc]
    [DecidableEq ιa] [DecidableEq ιb] [DecidableEq ιc]
    (Φ : M [⋀^ιa]→ₗ[R] (M [⋀^ιb]→ₗ[R] (M [⋀^ιc]→ₗ[R] N))) :
    (unshuffleAlternating (unshuffleAlternating Φ)).domDomCongr (Equiv.sumAssoc ιa ιb ιc) =
      unshuffleAlternating ((unshuffleAlternatingLM ιb ιc).compAlternatingMap Φ) := by
  ext v
  classical
  simp only [domDomCongr_apply, unshuffleAlternating_apply]
  let e := Equiv.sumAssoc ιa ιb ιc
  let summand₃ : ModSumCongr₃ ιa ιb ιc → N := fun q ↦
    Quotient.liftOn' q
      (fun σ ↦ Perm.sign σ •
        Φ (v ∘ σ ∘ Sum.inl) (v ∘ σ ∘ Sum.inr ∘ Sum.inl) (v ∘ σ ∘ Sum.inr ∘ Sum.inr))
      (fun σ₁ σ₂ H ↦ by
        rw [QuotientGroup.leftRel_apply] at H
        obtain ⟨⟨sa, sb, sc⟩, h⟩ := H
        replace h := inv_mul_eq_iff_eq_mul.mp h.symm
        have hsgn : Perm.sign (σ₁ * sumCongr₃Hom ιa ιb ιc (sa, sb, sc)) =
            Perm.sign σ₁ * (Perm.sign sa * (Perm.sign sb * Perm.sign sc)) := by
          simp [sumCongr₃Hom]
        rw [h, hsgn, mul_smul, mul_smul, mul_smul, smul_left_cancel_iff]
        have ha : v ∘ ⇑(σ₁ * sumCongr₃Hom ιa ιb ιc (sa, sb, sc)) ∘ Sum.inl =
            (v ∘ σ₁ ∘ Sum.inl) ∘ sa := by
          ext x; simp [sumCongr₃Hom]
        have hb : v ∘ ⇑(σ₁ * sumCongr₃Hom ιa ιb ιc (sa, sb, sc)) ∘ Sum.inr ∘ Sum.inl =
            (v ∘ σ₁ ∘ Sum.inr ∘ Sum.inl) ∘ sb := by
          ext x; simp [sumCongr₃Hom]
        have hc : v ∘ ⇑(σ₁ * sumCongr₃Hom ιa ιb ιc (sa, sb, sc)) ∘ Sum.inr ∘ Sum.inr =
            (v ∘ σ₁ ∘ Sum.inr ∘ Sum.inr) ∘ sc := by
          ext x; simp [sumCongr₃Hom]
        rw [ha, hb, hc, Φ.map_congr_perm (v ∘ σ₁ ∘ Sum.inl) sa, _root_.smul_apply,
          (Φ ((v ∘ σ₁ ∘ Sum.inl) ∘ sa)).map_congr_perm (v ∘ σ₁ ∘ Sum.inr ∘ Sum.inl) sb,
          _root_.smul_apply, _root_.smul_apply,
          ((Φ ((v ∘ σ₁ ∘ Sum.inl) ∘ sa)) ((v ∘ σ₁ ∘ Sum.inr ∘ Sum.inl) ∘ sb)).map_congr_perm
            (v ∘ σ₁ ∘ Sum.inr ∘ Sum.inr) sc,
          smul_comm (Perm.sign sa), smul_comm (Perm.sign sb)])
  have hR : (∑ σ : Perm.ModSumCongr ιa (ιb ⊕ ιc),
        unshuffleSummand ((unshuffleAlternatingLM ιb ιc).compAlternatingMap Φ) σ v) =
      ∑ q : ModSumCongr₃ ιa ιb ιc, summand₃ q := by
    rw [← Fintype.sum_equiv (modSumCongr₃RightEquiv ιa ιb ιc).symm _ summand₃ fun _ ↦ rfl]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hσ : unshuffleSummand ((unshuffleAlternatingLM ιb ιc).compAlternatingMap Φ) σ v =
        unshuffleSummand ((unshuffleAlternatingLM ιb ιc).compAlternatingMap Φ)
          (Quotient.mk'' σ.out) v := by
      rw [Quotient.out_eq']
    rw [hσ, unshuffleSummand_mk, LinearMap.compAlternatingMap_apply,
      unshuffleAlternatingLM_apply, unshuffleAlternating_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    induction τ using Quotient.inductionOn' with | _ τ
    rw [unshuffleSummand_mk, smul_smul]
    let prod : Perm (ιa ⊕ (ιb ⊕ ιc)) := σ.out * Perm.sumCongr (1 : Perm ιa) τ
    have hprod : (modSumCongr₃RightEquiv ιa ιb ιc).symm (σ, Quotient.mk'' τ) =
        Quotient.mk'' prod := rfl
    have heval : summand₃ ((modSumCongr₃RightEquiv ιa ιb ιc).symm (σ, Quotient.mk'' τ)) =
        (Perm.sign σ.out * Perm.sign τ) •
          Φ (v ∘ ⇑prod ∘ Sum.inl) (v ∘ ⇑prod ∘ Sum.inr ∘ Sum.inl)
            (v ∘ ⇑prod ∘ Sum.inr ∘ Sum.inr) := by
      rw [hprod]
      dsimp only [summand₃]
      simp [prod, Perm.sign_mul]
    rw [heval]
    have h1 : v ∘ ⇑prod ∘ Sum.inl = v ∘ σ.out ∘ Sum.inl := by
      ext x; simp [prod]
    have h2 : v ∘ ⇑prod ∘ Sum.inr ∘ Sum.inl = (v ∘ σ.out ∘ Sum.inr) ∘ τ ∘ Sum.inl := by
      ext x; simp [prod]
    have h3 : v ∘ ⇑prod ∘ Sum.inr ∘ Sum.inr = (v ∘ σ.out ∘ Sum.inr) ∘ τ ∘ Sum.inr := by
      ext x; simp [prod]
    rw [h1, h2, h3]
  have hL : (∑ σ : Perm.ModSumCongr (ιa ⊕ ιb) ιc,
        unshuffleSummand (unshuffleAlternating Φ) σ (v ∘ ⇑e)) =
      ∑ q : ModSumCongr₃ ιa ιb ιc, summand₃ q := by
    let eQ : ModSumCongr₃Left ιa ιb ιc ≃ ModSumCongr₃ ιa ιb ιc :=
      { toFun := Quotient.map' (fun σ ↦ e.permCongr σ) fun σ₁ σ₂ H ↦ by
          rw [QuotientGroup.leftRel_apply] at H ⊢
          obtain ⟨⟨sa, sb, sc⟩, h⟩ := H
          refine ⟨(sa, sb, sc), ?_⟩
          ext x
          have hmul : (e.permCongr σ₁)⁻¹ (e.permCongr σ₂ x) = e ((σ₁⁻¹ * σ₂) (e.symm x)) := by
            change (e.permCongr σ₁).symm (e.permCongr σ₂ x) = _
            rw [Equiv.symm_apply_eq]
            simp [e, Equiv.permCongr_apply, Perm.coe_mul, Perm.inv_def]
          rw [Perm.mul_apply, hmul, ← h]
          rcases x with x | x | x <;> rfl
        invFun := Quotient.map' (fun σ ↦ e.symm.permCongr σ) fun σ₁ σ₂ H ↦ by
          rw [QuotientGroup.leftRel_apply] at H ⊢
          obtain ⟨⟨sa, sb, sc⟩, h⟩ := H
          refine ⟨(sa, sb, sc), ?_⟩
          ext x
          have hmul : (e.symm.permCongr σ₁)⁻¹ (e.symm.permCongr σ₂ x) =
              e.symm ((σ₁⁻¹ * σ₂) (e x)) := by
            change (e.symm.permCongr σ₁).symm (e.symm.permCongr σ₂ x) = _
            rw [Equiv.symm_apply_eq]
            simp [e, Equiv.permCongr_apply, Perm.coe_mul, Perm.inv_def]
          rw [Perm.mul_apply, hmul, ← h]
          rcases x with (x | x) | x <;> rfl
        left_inv := fun q ↦ by
          induction q using Quotient.inductionOn' with | _ σ
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          refine ⟨(1, 1, 1), ?_⟩
          rw [show sumCongr₃LeftHom ιa ιb ιc (1, 1, 1) = 1 from map_one _,
            eq_comm, inv_mul_eq_one]
          ext x; simp [Equiv.permCongr_apply]
        right_inv := fun q ↦ by
          induction q using Quotient.inductionOn' with | _ σ
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          refine ⟨(1, 1, 1), ?_⟩
          rw [show sumCongr₃Hom ιa ιb ιc (1, 1, 1) = 1 from map_one _,
            eq_comm, inv_mul_eq_one]
          ext x; simp [Equiv.permCongr_apply] }
    rw [← Fintype.sum_equiv ((modSumCongr₃LeftEquiv ιa ιb ιc).symm.trans eQ)
      _ summand₃ fun _ ↦ rfl]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hσ : unshuffleSummand (unshuffleAlternating Φ) σ (v ∘ ⇑e) =
        unshuffleSummand (unshuffleAlternating Φ) (Quotient.mk'' σ.out) (v ∘ ⇑e) := by
      rw [Quotient.out_eq']
    rw [hσ, unshuffleSummand_mk, unshuffleAlternating_apply]
    have hsm : Perm.sign σ.out •
        (∑ τ : Perm.ModSumCongr ιa ιb,
          unshuffleSummand Φ τ ((v ∘ ⇑e) ∘ ⇑σ.out ∘ Sum.inl))
        ((v ∘ ⇑e) ∘ ⇑σ.out ∘ Sum.inr) =
        ∑ τ : Perm.ModSumCongr ιa ιb,
          Perm.sign σ.out •
            unshuffleSummand Φ τ ((v ∘ ⇑e) ∘ ⇑σ.out ∘ Sum.inl)
              ((v ∘ ⇑e) ∘ ⇑σ.out ∘ Sum.inr) := by
      rw [_root_.sum_apply, Finset.smul_sum]
    rw [hsm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    induction τ using Quotient.inductionOn' with | _ τ
    rw [unshuffleSummand_mk, _root_.smul_apply, smul_smul]
    let prodL : Perm (ιa ⊕ (ιb ⊕ ιc)) := e.permCongr (σ.out * Perm.sumCongr τ (1 : Perm ιc))
    have hprod : ((modSumCongr₃LeftEquiv ιa ιb ιc).symm.trans eQ) (σ, Quotient.mk'' τ) =
        Quotient.mk'' prodL := rfl
    rw [hprod]
    dsimp only [summand₃]
    simp only [Quotient.liftOn'_mk'', prodL, Perm.sign_permCongr, Perm.sign_mul,
      Perm.sign_sumCongr, Perm.sign_one, mul_one]
    have ha : v ∘ ⇑prodL ∘ Sum.inl = ((v ∘ ⇑e) ∘ ⇑σ.out ∘ Sum.inl) ∘ ⇑τ ∘ Sum.inl := by
      ext x; simp [prodL, e, Equiv.permCongr_apply]
    have hb : v ∘ ⇑prodL ∘ Sum.inr ∘ Sum.inl =
        ((v ∘ ⇑e) ∘ ⇑σ.out ∘ Sum.inl) ∘ ⇑τ ∘ Sum.inr := by
      ext x; simp [prodL, e, Equiv.permCongr_apply]
    have hc : v ∘ ⇑prodL ∘ Sum.inr ∘ Sum.inr = (v ∘ ⇑e) ∘ ⇑σ.out ∘ Sum.inr := by
      ext x; simp [prodL, e, Equiv.permCongr_apply]
    rw [ha, hb, hc]
  dsimp only [e] at hL
  rw [hL, hR]

end Unshuffle

end AlternatingMap

