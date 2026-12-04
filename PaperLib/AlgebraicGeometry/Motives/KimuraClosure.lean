module

public import PaperLib.AlgebraicGeometry.Motives.KimuraNilpotence

import TauCeti.CategoryTheory.Action.TensorPow
import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Kimura Tensor and Biproduct Closure

This module establishes the categorical closure of Kimura–O'Sullivan finite-dimensional objects
under tensor products (via central Specht idempotents in `ℚ[S_n]`) and finite biproducts (Kimura
Proposition 5.10), together with the tensor-power vanishing theorem for morphisms between even and
odd objects (Kimura Proposition 6.1).

## Main declarations

- `TauCeti.tensorPowMapTuple`, `TauCeti.tensorPowMap_add_eq_sum_tensorPowMapTuple`,
  `TauCeti.tensorPowMapTuple_eq_zero_of_card_eq`, `TauCeti.tensorPowTensorIso`,
  `TauCeti.tensorPowPermAlgHom`, `TauCeti.tensorPowMap_comp_tensorPowPermAlgHom`
- `TauCeti.antisymmetrizer_eq_zero_of_le`, `TauCeti.symmetrizer_eq_zero_of_le`
- `TauCeti.antisymmetrizer_tensor_eq_zero_of_antisymmetrizer`,
  `TauCeti.symmetrizer_tensor_eq_zero_of_antisymmetrizer_symmetrizer`,
  `TauCeti.antisymmetrizer_tensor_eq_zero_of_symmetrizer`
- `TauCeti.IsEvenlyFiniteDim.tensor_even`, `TauCeti.IsEvenlyFiniteDim.tensor_odd`,
  `TauCeti.IsOddlyFiniteDim.tensor_even`, `TauCeti.IsOddlyFiniteDim.tensor_odd`
- `TauCeti.antisymmetrizer_biprod_eq_zero`, `TauCeti.symmetrizer_biprod_eq_zero`
- `TauCeti.tensorPowMap_eq_zero_of_antisymmetrizer_symmetrizer`,
  `TauCeti.tensorPowMap_eq_zero_of_symmetrizer_antisymmetrizer`
-/

public section

open scoped BigOperators TensorProduct ZeroObject
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory TauCeti.BraidGroup

namespace TauCeti

universe v u

private lemma asHom_sum {C : Type u} [Category.{v} C] [Preadditive C] {X : C} {ι : Type*}
    (s : Finset ι) (f : ι → End X) : (∑ i ∈ s, f i).asHom = ∑ i ∈ s, (f i).asHom := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_finset_sum {ι G : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℚ G)
    (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

/-! ### 1. Tensor Power Interchanges and Tuple Maps -/

section TensorPowerInterchange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Right-nested tensor product of an `n`-tuple of morphisms `f : Fin n → (X ⟶ Y)`. -/
@[expose] def tensorPowMapTuple {X Y : C} :
    ∀ {n : ℕ}, (Fin n → (X ⟶ Y)) → (tensorPow X n ⟶ tensorPow Y n)
  | 0, _ => 𝟙 (𝟙_ C)
  | _ + 1, f => f 0 ⊗ₘ tensorPowMapTuple (fun i ↦ f i.succ)

/-- On the empty tuple, `tensorPowMapTuple` is the identity on the monoidal unit. -/
@[simp] theorem tensorPowMapTuple_zero {X Y : C} (f : Fin 0 → (X ⟶ Y)) :
    tensorPowMapTuple f = 𝟙 (𝟙_ C) := rfl

/-- Inductive unfolding of `tensorPowMapTuple` on `n + 1` morphisms. -/
theorem tensorPowMapTuple_succ {X Y : C} {n : ℕ} (f : Fin (n + 1) → (X ⟶ Y)) :
    tensorPowMapTuple f = f 0 ⊗ₘ tensorPowMapTuple (fun i ↦ f i.succ) := rfl

/-- Constant tuple gives `tensorPowMap`. -/
@[simp] theorem tensorPowMapTuple_const {X Y : C} (f : X ⟶ Y) :
    ∀ n : ℕ, tensorPowMapTuple (fun _ : Fin n ↦ f) = tensorPowMap f n
  | 0 => by rw [tensorPowMapTuple_zero, tensorPowMap_zero]
  | n + 1 => by rw [tensorPowMapTuple_succ, tensorPowMap_succ, tensorPowMapTuple_const f n]

/-- Block factorization of `tensorPowMapTuple` across `tensorPowAddIso`. -/
@[reassoc] theorem tensorPowMapTuple_add_comp_tensorPowAddIso_hom {X Y : C} :
    ∀ (m n : ℕ) (f : Fin m → (X ⟶ Y)) (g : Fin n → (X ⟶ Y)),
      (tensorPowMapTuple f ⊗ₘ tensorPowMapTuple g) ≫ (tensorPowAddIso Y m n).hom =
        (tensorPowAddIso X m n).hom ≫
          tensorPowMapTuple (fun i : Fin (n + m) ↦
            if h : (i : ℕ) < m then f ⟨i, h⟩ else g ⟨(i : ℕ) - m, by omega⟩)
  | 0, n, _, g => by
    rw [tensorPowMapTuple_zero, tensorPowAddIso_zero, tensorPowAddIso_zero]
    change (𝟙 (𝟙_ C) ⊗ₘ tensorPowMapTuple g) ≫ (λ_ (tensorPow Y n)).hom = _
    rw [id_tensorHom, leftUnitor_naturality]
    exact congrArg ((λ_ (tensorPow X n)).hom ≫ tensorPowMapTuple ·) (funext fun i ↦ by simp)
  | m + 1, n, f, g => by
    rw [tensorPowAddIso_succ_hom, tensorPowAddIso_succ_hom, tensorPowMapTuple_succ,
      show tensorPowMapTuple (fun i : Fin (n + (m + 1)) ↦
          if h : (i : ℕ) < m + 1 then f ⟨i, h⟩ else g ⟨(i : ℕ) - (m + 1), by omega⟩) =
        f 0 ⊗ₘ tensorPowMapTuple (fun i : Fin (n + m) ↦
          if h : (i : ℕ) < m then f ⟨(i : ℕ) + 1, by omega⟩
            else g ⟨(i : ℕ) - m, by omega⟩) by
        rw [tensorPowMapTuple_succ]; congr 1; congr 1; ext i
        by_cases hi : (i : ℕ) < m <;> simp [hi]]
    calc
      _ = (α_ X (tensorPow X m) (tensorPow X n)).hom ≫
            (f 0 ⊗ₘ ((tensorPowMapTuple (fun i ↦ f i.succ) ⊗ₘ tensorPowMapTuple g) ≫
              (tensorPowAddIso Y m n).hom)) := by monoidal
      _ = _ := by
        rw [tensorPowMapTuple_add_comp_tensorPowAddIso_hom m n (fun i ↦ f i.succ) g,
          tensorHom_def' (f 0), tensorHom_def' (f 0)]
        monoidal

/-- Binomial expansion of `tensorPowMap (f + g) n` as a sum over Boolean words `Fin n → Bool`. -/
theorem tensorPowMap_add_eq_sum_tensorPowMapTuple [Preadditive C] [MonoidalPreadditive C]
    {X Y : C} (f g : X ⟶ Y) : ∀ n : ℕ,
      tensorPowMap (f + g) n =
        ∑ w : Fin n → Bool, tensorPowMapTuple (fun i ↦ cond (w i) f g)
  | 0 => by rw [tensorPowMap_zero, Fintype.sum_subsingleton _ (fun i ↦ i.elim0)]; rfl
  | n + 1 => by
    rw [tensorPowMap_succ, tensorPowMap_add_eq_sum_tensorPowMapTuple f g n,
      MonoidalPreadditive.add_tensor, tensor_sum, tensor_sum]
    rw [show (∑ w : Fin (n + 1) → Bool, tensorPowMapTuple (fun i ↦ cond (w i) f g)) =
        ∑ p : Bool × (Fin n → Bool),
          cond p.1 f g ⊗ₘ tensorPowMapTuple (fun i ↦ cond (p.2 i) f g) from
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm _ _ fun _ ↦ rfl]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]; rfl

section Symmetric

variable [SymmetricCategory C]

/-- Canonical symmetric monoidal isomorphism separating the `X`-factors and `Y`-factors of
`(X ⊗ Y)^{⊗ n}`: `tensorPow (X ⊗ Y) n ≅ tensorPow X n ⊗ tensorPow Y n`. -/
@[expose] def tensorPowTensorIso (X Y : C) :
    ∀ n : ℕ, tensorPow (X ⊗ Y) n ≅ tensorPow X n ⊗ tensorPow Y n
  | 0 => (λ_ (𝟙_ C)).symm
  | n + 1 =>
    whiskerLeftIso (X ⊗ Y) (tensorPowTensorIso X Y n) ≪≫
      ⟨tensorμ X Y (tensorPow X n) (tensorPow Y n), tensorδ X Y (tensorPow X n) (tensorPow Y n),
        tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩

/-- Base case (`n = 0`) of `tensorPowTensorIso`. -/
@[simp] theorem tensorPowTensorIso_zero (X Y : C) :
    tensorPowTensorIso X Y 0 = (λ_ (𝟙_ C)).symm := rfl

/-- Step case (`n + 1`) of `tensorPowTensorIso`. -/
theorem tensorPowTensorIso_succ_hom (X Y : C) (n : ℕ) :
    (tensorPowTensorIso X Y (n + 1)).hom =
      (X ⊗ Y) ◁ (tensorPowTensorIso X Y n).hom ≫
        tensorμ X Y (tensorPow X n) (tensorPow Y n) := rfl

/-- Naturality of `tensorPowTensorIso` with respect to `tensorPowMap (f ⊗ₘ g) n`. -/
@[reassoc] theorem tensorPowMap_tensorHom_comp_tensorPowTensorIso_hom {X₁ X₂ Y₁ Y₂ : C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : ∀ n : ℕ,
      tensorPowMap (f ⊗ₘ g) n ≫ (tensorPowTensorIso Y₁ Y₂ n).hom =
        (tensorPowTensorIso X₁ X₂ n).hom ≫ (tensorPowMap f n ⊗ₘ tensorPowMap g n)
  | 0 => by simp [tensorPowMap_zero, tensorPowTensorIso_zero]
  | n + 1 => by
    rw [tensorPowMap_succ, tensorPowTensorIso_succ_hom, tensorPowTensorIso_succ_hom,
      tensorPowMap_succ, tensorPowMap_succ, tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      tensorPowMap_tensorHom_comp_tensorPowTensorIso_hom f g n,
      MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      ← tensorHom_def_assoc, tensorμ_natural, Category.assoc]

/-- Conjugation of `adjBraidingSwapHom (X ⊗ Y) n i` across `tensorPowTensorIso X Y n`. -/
@[reassoc] theorem adjBraidingSwapHom_tensorObj_comp_tensorPowTensorIso_hom (X Y : C) :
    ∀ (n : ℕ) (i : Fin (n - 1)),
      adjBraidingSwapHom (X ⊗ Y) n i ≫ (tensorPowTensorIso X Y n).hom =
        (tensorPowTensorIso X Y n).hom ≫
          (adjBraidingSwapHom X n i ⊗ₘ adjBraidingSwapHom Y n i)
  | 0, i => i.elim0
  | 1, i => i.elim0
  | m + 2, i => Fin.cases (by
      rw [adjBraidingSwapHom_zero, adjBraidingSwapHom_zero, adjBraidingSwapHom_zero,
        tensorPowTensorIso_succ_hom, tensorPowTensorIso_succ_hom]
      have hstep1 : (X ⊗ Y) ◁ tensorμ X Y (tensorPow X m) (tensorPow Y m) ≫
          tensorμ X Y (tensorPow X (m + 1)) (tensorPow Y (m + 1)) =
          (α_ (X ⊗ Y) (X ⊗ Y) (tensorPow X m ⊗ tensorPow Y m)).inv ≫
            tensorμ X Y X Y ▷ (tensorPow X m ⊗ tensorPow Y m) ≫
            tensorμ (X ⊗ X) (Y ⊗ Y) (tensorPow X m) (tensorPow Y m) ≫
            ((α_ X X (tensorPow X m)).hom ⊗ₘ (α_ Y Y (tensorPow Y m)).hom) := by
        rw [← cancel_epi (α_ (X ⊗ Y) (X ⊗ Y) (tensorPow X m ⊗ tensorPow Y m)).hom,
          Iso.hom_inv_id_assoc]
        exact (MonoidalCategory.tensor_associativity X Y X Y (tensorPow X m) (tensorPow Y m)).symm
      have hswap : (β_ (X ⊗ Y) (X ⊗ Y)).hom ≫ tensorμ X Y X Y =
          tensorμ X Y X Y ≫ ((β_ X X).hom ⊗ₘ (β_ Y Y).hom) := by
        have h := SymmetricCategory.tensorμ_braid_swap X Y
        have : IsIso (tensorμ X X Y Y) :=
          ⟨tensorδ X X Y Y, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
        have hinv : tensorδ X X Y Y = tensorμ X Y X Y := by
          simp [tensorδ, tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding]
        rw [← hinv, ← cancel_epi (tensorμ X X Y Y), tensorμ_tensorδ_assoc,
          ← Category.assoc, h, Category.assoc, tensorμ_tensorδ, Category.comp_id]
      have hcomm : (α_ (X ⊗ Y) (X ⊗ Y) (tensorPow X m ⊗ tensorPow Y m)).inv ≫
          (β_ (X ⊗ Y) (X ⊗ Y)).hom ▷ (tensorPow X m ⊗ tensorPow Y m) ≫
          (α_ (X ⊗ Y) (X ⊗ Y) (tensorPow X m ⊗ tensorPow Y m)).hom ≫
          (X ⊗ Y) ◁ tensorμ X Y (tensorPow X m) (tensorPow Y m) ≫
          tensorμ X Y (tensorPow X (m + 1)) (tensorPow Y (m + 1)) =
          ((X ⊗ Y) ◁ tensorμ X Y (tensorPow X m) (tensorPow Y m) ≫
            tensorμ X Y (tensorPow X (m + 1)) (tensorPow Y (m + 1))) ≫
            (((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
              (α_ X X (tensorPow X m)).hom) ⊗ₘ
              ((α_ Y Y (tensorPow Y m)).inv ≫ (β_ Y Y).hom ▷ tensorPow Y m ≫
                (α_ Y Y (tensorPow Y m)).hom)) := by
        rw [hstep1]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight_assoc, hswap, comp_whiskerRight_assoc,
          tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        simp only [Iso.hom_inv_id_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
        ← associator_inv_naturality_right_assoc, hcomm, Category.assoc])
    (fun j ↦ by
      rw [adjBraidingSwapHom_succ, adjBraidingSwapHom_succ, adjBraidingSwapHom_succ,
        tensorPowTensorIso_succ_hom, ← MonoidalCategory.whiskerLeft_comp_assoc,
        adjBraidingSwapHom_tensorObj_comp_tensorPowTensorIso_hom X Y (m + 1) j,
        MonoidalCategory.whiskerLeft_comp_assoc, tensorμ_natural_right, Category.assoc]) i

/-- Conjugation of `tensorPowPerm (X ⊗ Y) n σ` across `tensorPowTensorIso X Y n`. -/
@[reassoc] theorem tensorPowPerm_tensorObj_comp_tensorPowTensorIso_hom (X Y : C) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    tensorPowPerm (X ⊗ Y) n σ ≫ (tensorPowTensorIso X Y n).hom =
      (tensorPowTensorIso X Y n).hom ≫ (tensorPowPerm X n σ ⊗ₘ tensorPowPerm Y n σ) :=
  (permCoxeterSystem n).simple_induction (p := fun σ ↦
    tensorPowPerm (X ⊗ Y) n σ ≫ (tensorPowTensorIso X Y n).hom =
      (tensorPowTensorIso X Y n).hom ≫ (tensorPowPerm X n σ ⊗ₘ tensorPowPerm Y n σ)) σ
    (fun i ↦ by simpa using adjBraidingSwapHom_tensorObj_comp_tensorPowTensorIso_hom X Y n i)
    (by simp) (fun _ _ h₁ h₂ ↦ by
      rw [tensorPowPerm_mul, tensorPowPerm_mul, tensorPowPerm_mul, Category.assoc, h₁,
        ← Category.assoc, h₂, Category.assoc, tensorHom_comp_tensorHom])

/-- Naturality of `tensorPowMapTuple` with respect to adjacent braided swaps. -/
@[reassoc] theorem tensorPowMapTuple_comp_adjBraidingSwapHom {X Y : C} :
    ∀ {n : ℕ} (f : Fin n → (X ⟶ Y)) (i : Fin (n - 1)),
      tensorPowMapTuple f ≫ adjBraidingSwapHom Y n i =
        adjBraidingSwapHom X n i ≫ tensorPowMapTuple (f ∘ transposition i)
  | 0, _, i => i.elim0
  | 1, _, i => i.elim0
  | m + 2, f, i => Fin.cases (by
      rw [adjBraidingSwapHom_zero, adjBraidingSwapHom_zero, tensorPowMapTuple_succ,
        tensorPowMapTuple_succ, tensorPowMapTuple_succ, tensorPowMapTuple_succ]
      have h0 : (f ∘ transposition (n := m + 2) (0 : Fin (m + 1))) 0 = f (Fin.succ 0) := by
        simp [transposition_eq_swap_castSucc_succ]
      have h1 : (f ∘ transposition (n := m + 2) (0 : Fin (m + 1))) (Fin.succ 0) = f 0 := by
        simp [transposition_eq_swap_castSucc_succ]
      have hrest : (fun j : Fin m ↦
          (f ∘ transposition (n := m + 2) (0 : Fin (m + 1))) j.succ.succ) =
          (fun j : Fin m ↦ f j.succ.succ) := funext fun j ↦ by
        simp only [Function.comp_apply, transposition_eq_swap_castSucc_succ]
        exact congrArg f (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          ((Fin.succ_injective _).ne (Fin.succ_ne_zero j)))
      rw [h0, h1, hrest]
      conv_lhs => rw [tensorHom_def (f 0)]
      rw [Category.assoc, whiskerLeft_tensorHom_comp_associator_inv_braiding_associator_hom,
        whiskerRight_comp_associator_inv_braiding_associator_hom_assoc]
      conv_rhs => rw [tensorHom_def (f (Fin.succ 0)), tensorHom_def (f 0),
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]; rw [← whisker_exchange_assoc])
    (fun j ↦ by
      rw [adjBraidingSwapHom_succ, adjBraidingSwapHom_succ, tensorPowMapTuple_succ]
      conv_rhs => rw [tensorPowMapTuple_succ]
      have h0 : (f ∘ transposition (n := m + 2) j.succ) 0 = f 0 := by
        rw [← permShiftSucc_transposition, Function.comp_apply, permShiftSucc_apply_zero]
      have hsucc : (fun k : Fin (m + 1) ↦ (f ∘ transposition (n := m + 2) j.succ) k.succ) =
          (fun k : Fin (m + 1) ↦ f k.succ) ∘ transposition (n := m + 1) j := funext fun k ↦ by
        rw [← permShiftSucc_transposition, Function.comp_apply, Function.comp_apply,
          permShiftSucc_apply_succ]
      rw [h0, hsucc, tensorHom_def (f 0), Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        tensorPowMapTuple_comp_adjBraidingSwapHom (fun k ↦ f k.succ) j,
        MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, ← tensorHom_def (f 0)]) i

/-- Equivariance of `tensorPowMapTuple` under `tensorPowPerm`. -/
@[reassoc] theorem tensorPowMapTuple_comp_tensorPowPerm {X Y : C} {n : ℕ}
    (f : Fin n → (X ⟶ Y)) (σ : Equiv.Perm (Fin n)) :
    tensorPowMapTuple f ≫ tensorPowPerm Y n σ =
      tensorPowPerm X n σ ≫ tensorPowMapTuple (f ∘ ⇑(σ⁻¹)) :=
  (permCoxeterSystem n).simple_induction (p := fun σ ↦ ∀ g : Fin n → (X ⟶ Y),
    tensorPowMapTuple g ≫ tensorPowPerm Y n σ =
      tensorPowPerm X n σ ≫ tensorPowMapTuple (g ∘ ⇑(σ⁻¹))) σ
    (fun i g ↦ by
      rw [permCoxeterSystem_simple, tensorPowPerm_transposition, tensorPowPerm_transposition,
        inv_eq_of_mul_eq_one_right (transposition_mul_self i)]
      exact tensorPowMapTuple_comp_adjBraidingSwapHom g i)
    (fun g ↦ by simp)
    (fun _ _ h₁ h₂ g ↦ by
      rw [tensorPowPerm_mul, tensorPowPerm_mul, ← Category.assoc, h₂, Category.assoc, h₁,
        ← Category.assoc, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_assoc]) f

/-- Any injection `f : Fin k ↪ Fin n` extends to a permutation sending `⟨i, _⟩ ↦ f i`. -/
private lemma exists_perm_prefix_eq {k n : ℕ} (hkn : k ≤ n) (f : Fin k ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin k, π ⟨(i : ℕ), by omega⟩ = f i := by
  classical
  let g : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨(i : ℕ), by omega⟩,
      fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  let A : Finset (Fin n) := Finset.univ.image g
  let B : Finset (Fin n) := Finset.univ.image f
  have hAcard : A.card = k := by
    dsimp only [A]; rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ,
      Fintype.card_fin]
  have hBcard : B.card = k := by
    dsimp only [B]; rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ,
      Fintype.card_fin]
  have hcompl : Fintype.card {x : Fin n // x ∉ A} = Fintype.card {x : Fin n // x ∉ B} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hAcard, hBcard]
  obtain ⟨eC⟩ := Fintype.card_eq.mp hcompl
  let e1 : Fin k ≃ {x : Fin n // x ∈ A} := Equiv.ofBijective
    (fun i ↦ ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ g.injective (congrArg Subtype.val h),
     fun ⟨_, h⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp h; ⟨i, Subtype.ext hi⟩⟩
  let e2 : Fin k ≃ {x : Fin n // x ∈ B} := Equiv.ofBijective
    (fun i ↦ ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h),
     fun ⟨_, h⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp h; ⟨i, Subtype.ext hi⟩⟩
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans
      ((Equiv.sumCongr (e1.symm.trans e2) eC).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨π, fun i ↦ ?_⟩
  have hmem : g i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hsymm : (Equiv.sumCompl (· ∈ A)).symm (g i) = Sum.inl ⟨g i, hmem⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  have he1 : e1.symm ⟨g i, hmem⟩ = i := e1.symm_apply_apply i
  change (Equiv.sumCompl (· ∈ B))
    ((Equiv.sumCongr (e1.symm.trans e2) eC) ((Equiv.sumCompl (· ∈ A)).symm (g i))) = f i
  rw [hsymm]; simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, he1,
    Equiv.sumCompl_apply_inl]; rfl

/-- If a tuple `f : Fin n → (X ⟶ Y)` equals `u` on a subset `S ⊆ Fin n` of size `≥ k` and
`tensorPowMap u k = 0`, then `tensorPowMapTuple f = 0`. -/
theorem tensorPowMapTuple_eq_zero_of_card_eq [Preadditive C] [MonoidalPreadditive C]
    {X Y : C} {k n : ℕ} {f : Fin n → (X ⟶ Y)} {u : X ⟶ Y} (S : Finset (Fin n))
    (hcard : k ≤ S.card) (huS : ∀ i ∈ S, f i = u) (hu : tensorPowMap u k = 0) :
    tensorPowMapTuple f = 0 := by
  classical
  have hkn : k ≤ n := hcard.trans (by simpa using S.card_le_univ)
  let eS : Fin S.card ≃ {i : Fin n // i ∈ S} := S.equivFin.symm
  let inj : Fin k ↪ Fin n :=
    ⟨fun i ↦ (eS ⟨(i : ℕ), by omega⟩).1, fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) (eS.injective (Subtype.ext h)))⟩
  obtain ⟨π, hπ⟩ := exists_perm_prefix_eq hkn inj
  have hpref : ∀ i : Fin n, (i : ℕ) < k → f (π i) = u := fun i hi ↦ by
    have := hπ ⟨(i : ℕ), hi⟩
    rw [show (⟨(i : ℕ), by omega⟩ : Fin n) = i from Fin.ext rfl] at this
    rw [this]; exact huS _ (eS ⟨(i : ℕ), by omega⟩).2
  have hcomp := tensorPowMapTuple_comp_tensorPowPerm f π⁻¹
  rw [inv_inv] at hcomp
  suffices h0 : tensorPowMapTuple (f ∘ ⇑π) = 0 by
    have h1 := congrArg (fun m ↦ m ≫ tensorPowPerm Y n π) hcomp
    simp only [Category.assoc, ← tensorPowPerm_mul, mul_inv_cancel, tensorPowPerm_one,
      Category.comp_id, h0, comp_zero, zero_comp] at h1
    exact h1
  let eX : tensorPow X k ⊗ tensorPow X (n - k) ≅ tensorPow X n :=
    tensorPowAddIso X k (n - k) ≪≫ eqToIso (congrArg (tensorPow X) (by omega))
  let eY : tensorPow Y k ⊗ tensorPow Y (n - k) ≅ tensorPow Y n :=
    tensorPowAddIso Y k (n - k) ≪≫ eqToIso (congrArg (tensorPow Y) (by omega))
  let gtail : Fin (n - k) → (X ⟶ Y) := fun j ↦ f (π ⟨(j : ℕ) + k, by omega⟩)
  have hblock :=
    tensorPowMapTuple_add_comp_tensorPowAddIso_hom k (n - k) (fun _ : Fin k ↦ u) gtail
  have hcast : ∀ {a b : ℕ} (hab : a = b) (h : Fin a → (X ⟶ Y)),
      tensorPowMapTuple h ≫ eqToHom (congrArg (tensorPow Y) hab) =
        eqToHom (congrArg (tensorPow X) hab) ≫ tensorPowMapTuple (h ∘ (finCongr hab).symm) := by
    rintro a _ rfl h; simp
  have hfac : (tensorPowMap u k ⊗ₘ tensorPowMapTuple gtail) ≫ eY.hom =
      eX.hom ≫ tensorPowMapTuple (f ∘ ⇑π) := by
    dsimp only [eX, eY, Iso.trans_hom, eqToIso.hom]
    rw [← tensorPowMapTuple_const u k, reassoc_of% hblock, hcast (show (n - k) + k = n by omega),
      Category.assoc]
    congr 2; exact congrArg tensorPowMapTuple <| funext fun i ↦ by
      dsimp [finCongr, gtail]
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceDIte]; exact (hpref i hi).symm
      · simp only [hi, ↓reduceDIte]
        exact congrArg (fun x : Fin n ↦ f (π x)) (Fin.ext (by dsimp; omega))
  rw [hu, MonoidalPreadditive.zero_tensor, zero_comp] at hfac
  simpa [Category.assoc] using congrArg (fun m ↦ eX.inv ≫ m) hfac.symm

end Symmetric

end TensorPowerInterchange

/-! ### 2. Central Specht Idempotents and Symmetric-Group Action -/

section SpechtAlgebraAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- Prefix embedding `Equiv.Perm (Fin k) →* Equiv.Perm (Fin n)` for `k ≤ n`. -/
private def permEmbedPrefix {k n : ℕ} (hkn : k ≤ n) :
    Equiv.Perm (Fin k) →* Equiv.Perm (Fin n) where
  toFun σ :=
    { toFun := fun i ↦ if hi : (i : ℕ) < k then ⟨(σ ⟨i, hi⟩ : ℕ), by omega⟩ else i
      invFun := fun i ↦
        if hi : (i : ℕ) < k then ⟨(σ⁻¹ ⟨i, hi⟩ : ℕ), by omega⟩ else i
      left_inv := fun i ↦ by by_cases hi : (i : ℕ) < k <;> simp [hi]
      right_inv := fun i ↦ by by_cases hi : (i : ℕ) < k <;> simp [hi] }
  map_one' := by ext i; by_cases hi : (i : ℕ) < k <;> simp
  map_mul' σ τ := by ext i; by_cases hi : (i : ℕ) < k <;> simp [hi]

private lemma permEmbedPrefix_transposition {k n : ℕ} (hkn : k ≤ n) (i : Fin (k - 1)) :
    permEmbedPrefix hkn (transposition i) = transposition (n := n) ⟨(i : ℕ), by omega⟩ := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by have := i.isLt; omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  ext x
  change ((permEmbedPrefix hkn (transposition (n := k' + 2) i)) x : ℕ) =
    (transposition (n := n' + 2) ⟨(i : ℕ), by omega⟩ x : ℕ)
  rw [transposition_eq_swap_castSucc_succ, transposition_eq_swap_castSucc_succ]
  dsimp only [permEmbedPrefix, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
  by_cases hx : (x : ℕ) < k' + 2
  · simp only [hx, ↓reduceDIte]
    rcases eq_or_ne (x : ℕ) (i : ℕ) with h | h
    · have h1 : (⟨(x : ℕ), hx⟩ : Fin (k' + 2)) = i.castSucc := Fin.ext h
      have h2 : x = (⟨(i : ℕ), by omega⟩ : Fin (n' + 1)).castSucc := Fin.ext h
      rw [h1, h2, Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
    · rcases eq_or_ne (x : ℕ) ((i : ℕ) + 1) with h1 | h1
      · have ha : (⟨(x : ℕ), hx⟩ : Fin (k' + 2)) = i.succ := Fin.ext h1
        have hb : x = (⟨(i : ℕ), by omega⟩ : Fin (n' + 1)).succ := Fin.ext h1
        rw [ha, hb, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ h (congrArg Fin.val e))
            (fun e ↦ h1 (congrArg Fin.val e)),
          Equiv.swap_apply_of_ne_of_ne (fun e ↦ h (congrArg Fin.val e))
            (fun e ↦ h1 (congrArg Fin.val e))]
  · simp only [hx, ↓reduceDIte]
    rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
      (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)]

private lemma sign_permEmbedPrefix {k n : ℕ} (hkn : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (permEmbedPrefix hkn σ) = Equiv.Perm.sign σ :=
  (permCoxeterSystem k).simple_induction
    (p := fun σ ↦ Equiv.Perm.sign (permEmbedPrefix hkn σ) = Equiv.Perm.sign σ) σ
    (fun i ↦ by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by have := i.isLt; omega⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      rw [permCoxeterSystem_simple, permEmbedPrefix_transposition]
      change Equiv.Perm.sign (transposition (n := n' + 2) ⟨(i : ℕ), by omega⟩) =
        Equiv.Perm.sign (transposition (n := k' + 2) i)
      rw [transposition_eq_swap_castSucc_succ, transposition_eq_swap_castSucc_succ,
        Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), Equiv.Perm.sign_swap (by simp [Fin.ext_iff])])
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_mul, map_mul, map_mul, h₁, h₂])

/-- Canonical `ℚ`-algebra homomorphism extending `tensorPowPermEnd` to the group algebra
`MonoidAlgebra ℚ (Equiv.Perm (Fin n)) →ₐ[ℚ] End (tensorPow X n)`. -/
noncomputable def tensorPowPermAlgHom (X : C) (n : ℕ) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) →ₐ[ℚ] End (tensorPow X n) :=
  MonoidAlgebra.lift ℚ (End (tensorPow X n)) (Equiv.Perm (Fin n)) (tensorPowPermEnd X n)

/-- Evaluation of `tensorPowPermAlgHom` on a single group-algebra generator. -/
@[simp] theorem tensorPowPermAlgHom_single (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) (q : ℚ) :
    (tensorPowPermAlgHom X n (MonoidAlgebra.single σ q)).asHom = q • tensorPowPerm X n σ := by
  rw [tensorPowPermAlgHom, MonoidAlgebra.lift_single, End.smul_asHom, tensorPowPerm_def]

/-- Evaluation of `tensorPowPermAlgHom` on the canonical permutation embedding. -/
theorem tensorPowPermAlgHom_of (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (tensorPowPermAlgHom X n (MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) σ)).asHom =
      tensorPowPerm X n σ := by
  simp

/-- Naturality of `tensorPowPermAlgHom` with respect to `tensorPowMap f n`. -/
theorem tensorPowMap_comp_tensorPowPermAlgHom {X Y : C} (f : X ⟶ Y) (n : ℕ)
    (a : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
    tensorPowMap f n ≫ (tensorPowPermAlgHom Y n a).asHom =
      (tensorPowPermAlgHom X n a).asHom ≫ tensorPowMap f n := by
  induction a using MonoidAlgebra.induction_on with
  | of σ => simp [tensorPowMap_comp_tensorPowPerm]
  | add a b ha hb =>
    rw [map_add, map_add, End.add_asHom, End.add_asHom, Preadditive.comp_add, Preadditive.add_comp,
      ha, hb]
  | smul q a ha =>
    rw [map_smul, map_smul, End.smul_asHom, End.smul_asHom, Linear.comp_smul, Linear.smul_comp, ha]

omit [Preadditive C] [Linear ℚ C] in
private lemma adjBraidingSwapHom_prefix_comp_tensorPowAddIso_hom (X : C) :
    ∀ (k r : ℕ) (i : Fin (k - 1)),
      adjBraidingSwapHom X k i ▷ tensorPow X r ≫ (tensorPowAddIso X k r).hom =
        (tensorPowAddIso X k r).hom ≫ adjBraidingSwapHom X (r + k) ⟨(i : ℕ), by omega⟩
  | 0, _, i => i.elim0
  | 1, _, i => i.elim0
  | m + 2, r, i => Fin.cases (by
      have hidx0 : (⟨((0 : Fin (m + 1)) : ℕ), by omega⟩ : Fin (r + (m + 2) - 1)) =
          (0 : Fin ((r + m) + 1)) := Fin.ext rfl
      rw [hidx0, adjBraidingSwapHom_zero]
      change _ = (tensorPowAddIso X (m + 2) r).hom ≫
        adjBraidingSwapHom X ((r + m) + 2) (0 : Fin ((r + m) + 1))
      rw [adjBraidingSwapHom_zero, tensorPowAddIso_succ_hom, tensorPowAddIso_succ_hom]
      have h : (α_ X X (tensorPow X m)).inv ▷ tensorPow X r ≫
          ((β_ X X).hom ▷ tensorPow X m) ▷ tensorPow X r ≫
          (α_ X X (tensorPow X m)).hom ▷ tensorPow X r ≫
          (α_ X (X ⊗ tensorPow X m) (tensorPow X r)).hom ≫
          X ◁ (α_ X (tensorPow X m) (tensorPow X r)).hom =
          (α_ X (X ⊗ tensorPow X m) (tensorPow X r)).hom ≫
            X ◁ (α_ X (tensorPow X m) (tensorPow X r)).hom ≫
            (α_ X X (tensorPow X m ⊗ tensorPow X r)).inv ≫
            (β_ X X).hom ▷ (tensorPow X m ⊗ tensorPow X r) ≫
            (α_ X X (tensorPow X m ⊗ tensorPow X r)).hom := by
        simp only [← comp_whiskerRight_assoc]; monoidal
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% h, ← associator_naturality_right, ← whisker_exchange_assoc,
        associator_inv_naturality_right_assoc])
    (fun j ↦ by
      rw [adjBraidingSwapHom_succ, tensorPowAddIso_succ_hom]
      have hlt : (j : ℕ) < r + m := by have := j.isLt; omega
      have hidx : (⟨((j.succ : Fin (m + 1)) : ℕ), by have := j.isLt; omega⟩ :
          Fin (r + (m + 2) - 1)) = Fin.succ (⟨(j : ℕ), hlt⟩ : Fin (r + m)) := Fin.ext rfl
      rw [hidx]
      change _ = ((α_ X (tensorPow X (m + 1)) (tensorPow X r)).hom ≫
        X ◁ (tensorPowAddIso X (m + 1) r).hom) ≫
        adjBraidingSwapHom X ((r + m) + 2) (Fin.succ ⟨(j : ℕ), hlt⟩)
      rw [Category.assoc, adjBraidingSwapHom_succ, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp,
        adjBraidingSwapHom_prefix_comp_tensorPowAddIso_hom X (m + 1) r j,
        MonoidalCategory.whiskerLeft_comp]; rfl) i

omit [Preadditive C] [Linear ℚ C] in
private lemma tensorPowPerm_permEmbedPrefix (X : C) {k n : ℕ} (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin k)) :
    let e : tensorPow X k ⊗ tensorPow X (n - k) ≅ tensorPow X n :=
      tensorPowAddIso X k (n - k) ≪≫ eqToIso (congrArg (tensorPow X) (by omega))
    tensorPowPerm X k σ ▷ tensorPow X (n - k) ≫ e.hom = e.hom ≫
      tensorPowPerm X n (permEmbedPrefix hkn σ) := by
  intro e
  have h1 : ∀ τ : Equiv.Perm (Fin k),
      tensorPowPerm X k τ ▷ tensorPow X (n - k) ≫ (tensorPowAddIso X k (n - k)).hom =
        (tensorPowAddIso X k (n - k)).hom ≫
          tensorPowPerm X ((n - k) + k) (permEmbedPrefix (by omega) τ) := fun τ ↦
    (permCoxeterSystem k).simple_induction (p := fun τ ↦
      tensorPowPerm X k τ ▷ tensorPow X (n - k) ≫ (tensorPowAddIso X k (n - k)).hom =
        (tensorPowAddIso X k (n - k)).hom ≫
          tensorPowPerm X ((n - k) + k) (permEmbedPrefix (by omega) τ)) τ
      (fun i ↦ by
        rw [permCoxeterSystem_simple, permEmbedPrefix_transposition, tensorPowPerm_transposition,
          tensorPowPerm_transposition]
        exact adjBraidingSwapHom_prefix_comp_tensorPowAddIso_hom X k (n - k) i)
      (by simp) (fun _ _ hτ₁ hτ₂ ↦ by
        rw [tensorPowPerm_mul, map_mul, tensorPowPerm_mul, comp_whiskerRight_assoc, hτ₁,
          ← Category.assoc, hτ₂, Category.assoc])
  have heq : (n - k) + k = n := by omega
  have hcast : ∀ {a b : ℕ} (hab : a = b) (τ : Equiv.Perm (Fin a)),
      tensorPowPerm X a τ ≫ eqToHom (congrArg (tensorPow X) hab) =
        eqToHom (congrArg (tensorPow X) hab) ≫
          tensorPowPerm X b ((finCongr hab).permCongr τ) := by
    rintro a _ rfl τ
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, finCongr_refl]
    exact congrArg (tensorPowPerm X a) (Equiv.ext fun _ ↦ rfl)
  have hperm :
      (finCongr heq).permCongr (permEmbedPrefix (by omega) σ) = permEmbedPrefix hkn σ := by
    ext x; dsimp [permEmbedPrefix, finCongr]; by_cases hx : (x : ℕ) < k <;> simp [hx]
  dsimp only [e, Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc, h1 σ, Category.assoc, hcast heq, hperm, ← Category.assoc]

private lemma subgroupCharSum_factor_of_le {G : Type*} [Group G]
    (χ : G →* ℚ) {K H : Subgroup G} [Fintype K] [Fintype H] (hKH : K ≤ H) :
    ∃ r : MonoidAlgebra ℚ G, subgroupCharSum χ H = r * subgroupCharSum χ K := by
  classical
  let K' : Subgroup H := K.subgroupOf H
  let e : H ≃ (H ⧸ K') × K' :=
    { toFun := fun h ↦
        (QuotientGroup.mk h, ⟨(Quotient.out (QuotientGroup.mk h : H ⧸ K'))⁻¹ * h,
          QuotientGroup.leftRel_apply.mp
            (Quotient.exact (Quotient.out_eq (QuotientGroup.mk h : H ⧸ K')))⟩)
      invFun := fun p ↦ Quotient.out p.1 * (p.2 : H)
      left_inv := fun h ↦ mul_inv_cancel_left _ _
      right_inv := fun ⟨q, k⟩ ↦ by
        have hq : (QuotientGroup.mk (Quotient.out q * (k : H)) : H ⧸ K') = q := by
          rw [show (QuotientGroup.mk (Quotient.out q * (k : H)) : H ⧸ K') =
              QuotientGroup.mk (Quotient.out q) from
            QuotientGroup.eq.mpr (by simp [mul_inv_rev, mul_assoc])]
          exact Quotient.out_eq q
        exact Prod.ext hq (Subtype.ext (by simp [hq])) }
  refine ⟨∑ q : H ⧸ K', χ (Quotient.out q : H) •
    MonoidAlgebra.single ((Quotient.out q : H) : G) 1, ?_⟩
  rw [subgroupCharSum_def, subgroupCharSum_def, Finset.sum_mul]
  have hterm : ∀ q : H ⧸ K',
      (χ (Quotient.out q : H) • MonoidAlgebra.single ((Quotient.out q : H) : G) 1) *
        ∑ k : K, χ k • MonoidAlgebra.of ℚ G k =
      ∑ k : K', χ (((Quotient.out q : H) * (k : H) : H) : G) •
        MonoidAlgebra.single (((Quotient.out q : H) * (k : H) : H) : G) 1 := fun q ↦ by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.ofBijective
      (fun k : K ↦ (⟨⟨(k : G), hKH k.2⟩, k.2⟩ : K'))
      ⟨fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun x : K' ↦ ((x : H) : G)) h),
       fun y ↦ ⟨⟨((y : H) : G), y.2⟩, Subtype.ext (Subtype.ext rfl)⟩⟩) _ _ fun k ↦ ?_
    simp only [MonoidAlgebra.of_apply, smul_mul_assoc, mul_smul_comm,
      MonoidAlgebra.single_mul_single, mul_one, smul_smul, map_mul, Subgroup.coe_mul]
    rw [mul_comm (χ (k : G))]; rfl
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type (fun p : (H ⧸ K') × K' ↦
    χ (((Quotient.out p.1 : H) * (p.2 : H) : H) : G) •
      MonoidAlgebra.single (((Quotient.out p.1 : H) * (p.2 : H) : H) : G) (1 : ℚ))]
  refine Fintype.sum_equiv e (fun h : H ↦ χ h • MonoidAlgebra.of ℚ G h)
    (fun p : (H ⧸ K') × K' ↦ χ (((Quotient.out p.1 : H) * (p.2 : H) : H) : G) •
      MonoidAlgebra.single (((Quotient.out p.1 : H) * (p.2 : H) : H) : G) (1 : ℚ)) fun h ↦ ?_
  have hprod : ((Quotient.out (e h).1 : H) * ((e h).2 : H) : H) = h := e.symm_apply_apply h
  rw [MonoidAlgebra.of_apply, hprod]

/-- Evaluates `subgroupCharSum χ (permEmbedPrefix hkn).range` via `tensorPowAddIso`. -/
private lemma tensorPowPermAlgHom_prefixRange_asHom [MonoidalPreadditive C] [MonoidalLinear ℚ C]
    (X : C) {k n : ℕ} (hkn : k ≤ n) (χ : Equiv.Perm (Fin n) →* ℚ)
    [Fintype (permEmbedPrefix hkn).range] :
    let e : tensorPow X k ⊗ tensorPow X (n - k) ≅ tensorPow X n :=
      tensorPowAddIso X k (n - k) ≪≫ eqToIso (congrArg (tensorPow X) (by omega))
    (tensorPowPermAlgHom X n (subgroupCharSum χ (permEmbedPrefix hkn).range)).asHom =
      e.inv ≫ ((∑ τ : Equiv.Perm (Fin k),
        χ (permEmbedPrefix hkn τ) • tensorPowPerm X k τ) ▷
          tensorPow X (n - k)) ≫ e.hom := by
  classical
  intro e
  rw [subgroupCharSum_def, map_sum, asHom_sum]
  have hinj : Function.Injective (permEmbedPrefix hkn) := fun _ _ h ↦ by
    ext i; simpa [permEmbedPrefix, i.isLt] using
      congrArg (fun ρ : Equiv.Perm (Fin n) ↦ (ρ ⟨i, by omega⟩ : ℕ)) h
  let eK : Equiv.Perm (Fin k) ≃ (permEmbedPrefix hkn).range :=
    Equiv.ofBijective (fun τ ↦ ⟨permEmbedPrefix hkn τ, ⟨τ, rfl⟩⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨_, τ, hτ⟩ ↦ ⟨τ, Subtype.ext hτ⟩⟩
  have hsum : ∑ a : (permEmbedPrefix hkn).range,
      (tensorPowPermAlgHom X n (χ a • MonoidAlgebra.of ℚ (Equiv.Perm (Fin n)) a)).asHom =
      ∑ τ : Equiv.Perm (Fin k),
        χ (permEmbedPrefix hkn τ) • tensorPowPerm X n (permEmbedPrefix hkn τ) :=
    (Fintype.sum_equiv eK _ _ fun τ ↦ by
      have hv : ((eK τ : (permEmbedPrefix hkn).range) : Equiv.Perm (Fin n)) =
          permEmbedPrefix hkn τ := rfl
      rw [map_smul, End.smul_asHom, tensorPowPermAlgHom_of, hv]).symm
  rw [hsum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    tensorPowPerm_permEmbedPrefix X hkn τ, Iso.inv_hom_id_assoc]

/-- Unified vanishing of `subgroupCharSum χ H` on `tensorPow X n` when `H` contains a conjugate of
`permEmbedPrefix hkn` on which the `χ`-sum vanishes. -/
private lemma tensorPowPermAlgHom_subgroupCharSum_eq_zero_of_embed
    [MonoidalPreadditive C] [MonoidalLinear ℚ C]
    {X : C} {k n : ℕ} (hkn : k ≤ n) (χ : Equiv.Perm (Fin n) →* ℚ)
    (hconj : ∀ σ τ, χ (τ * σ * τ⁻¹) = χ σ)
    (hpref : ∑ σ : Equiv.Perm (Fin k), χ (permEmbedPrefix hkn σ) • tensorPowPerm X k σ = 0)
    (π : Equiv.Perm (Fin n)) (H : Subgroup (Equiv.Perm (Fin n))) [Fintype H]
    (hH : (permEmbedPrefix hkn).range.map (MulAut.conj π).toMonoidHom ≤ H) :
    tensorPowPermAlgHom X n (subgroupCharSum χ H) = 0 := by
  classical
  let K : Subgroup (Equiv.Perm (Fin n)) := (permEmbedPrefix hkn).range
  let Kπ : Subgroup (Equiv.Perm (Fin n)) := K.map (MulAut.conj π).toMonoidHom
  have hK0 : tensorPowPermAlgHom X n (subgroupCharSum χ K) = 0 := by
    apply End.ext
    rw [End.zero_asHom, tensorPowPermAlgHom_prefixRange_asHom X hkn χ, hpref,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  have hKπ : subgroupCharSum χ Kπ =
      MonoidAlgebra.single π 1 * subgroupCharSum χ K * MonoidAlgebra.single π⁻¹ 1 := by
    rw [subgroupCharSum_def, subgroupCharSum_def, Finset.mul_sum, Finset.sum_mul]
    let eKπ : K ≃ Kπ := Equiv.ofBijective
      (fun g : K ↦ ⟨π * (g : Equiv.Perm (Fin n)) * π⁻¹, ⟨g, g.2, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h))),
       fun ⟨_, g, hg, hy⟩ ↦ ⟨⟨g, hg⟩, Subtype.ext hy⟩⟩
    refine (Fintype.sum_equiv eKπ _ _ fun g ↦ ?_).symm
    have hv : ((eKπ g : Kπ) : Equiv.Perm (Fin n)) = π * (g : Equiv.Perm (Fin n)) * π⁻¹ := rfl
    simp only [MonoidAlgebra.of_apply, smul_mul_assoc, mul_smul_comm,
      MonoidAlgebra.single_mul_single, mul_one, hv, hconj]
  have hKπ0 : tensorPowPermAlgHom X n (subgroupCharSum χ Kπ) = 0 := by
    rw [hKπ, map_mul, map_mul, hK0, mul_zero, zero_mul]
  obtain ⟨r, hr⟩ := subgroupCharSum_factor_of_le χ hH
  rw [hr, map_mul, hKπ0, mul_zero]

/-- Monotonicity of vanishing of `antisymmetrizer`: if `antisymmetrizer X k = 0` and `k ≤ n`, then
`antisymmetrizer X n = 0`. -/
theorem antisymmetrizer_eq_zero_of_le [MonoidalPreadditive C] [MonoidalLinear ℚ C]
    {X : C} {k n : ℕ} (hkn : k ≤ n) (hk : antisymmetrizer X k = 0) :
    antisymmetrizer X n = 0 := by
  classical
  let χ : Equiv.Perm (Fin n) →* ℚ := (Units.coeHom ℚ).comp (signLinearCharacter ℚ (Fin n))
  have hsumk :
      ∑ σ : Equiv.Perm (Fin k), χ (permEmbedPrefix hkn σ) • tensorPowPerm X k σ = 0 := by
    have h := congrArg ((k.factorial : ℚ) • ·) hk
    rw [antisymmetrizer_def, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr k.factorial_ne_zero),
      one_smul, smul_zero] at h
    simpa [χ, sign_permEmbedPrefix, Int.cast_smul_eq_zsmul] using h
  have htop0 := tensorPowPermAlgHom_subgroupCharSum_eq_zero_of_embed (X := X) hkn χ
    (fun _ _ ↦ by simp [χ]) hsumk 1 ⊤ le_top
  rw [antisymmetrizer_def]
  have heq : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) • tensorPowPerm X n σ) =
      (tensorPowPermAlgHom X n (subgroupCharSum χ ⊤)).asHom := by
    rw [subgroupCharSum_eq_sum_of_eq_top _ _ rfl, map_sum, asHom_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by
      rw [map_smul, End.smul_asHom, tensorPowPermAlgHom_of]; simp [χ, Int.cast_smul_eq_zsmul]
  rw [heq, htop0, End.zero_asHom, smul_zero]

/-- Monotonicity of vanishing of `symmetrizer`: if `symmetrizer X k = 0` and `k ≤ n`, then
`symmetrizer X n = 0`. -/
theorem symmetrizer_eq_zero_of_le [MonoidalPreadditive C] [MonoidalLinear ℚ C]
    {X : C} {k n : ℕ} (hkn : k ≤ n) (hk : symmetrizer X k = 0) :
    symmetrizer X n = 0 := by
  classical
  have hsumk : ∑ σ : Equiv.Perm (Fin k),
      (1 : Equiv.Perm (Fin n) →* ℚ) (permEmbedPrefix hkn σ) • tensorPowPerm X k σ = 0 := by
    have h := congrArg ((k.factorial : ℚ) • ·) hk
    rw [symmetrizer_def, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr k.factorial_ne_zero),
      one_smul, smul_zero] at h
    simpa using h
  have htop0 := tensorPowPermAlgHom_subgroupCharSum_eq_zero_of_embed (X := X) hkn
    (1 : Equiv.Perm (Fin n) →* ℚ) (fun _ _ ↦ rfl) hsumk 1 ⊤ le_top
  rw [symmetrizer_def]
  have heq : ∑ σ : Equiv.Perm (Fin n), tensorPowPerm X n σ =
      (tensorPowPermAlgHom X n (subgroupCharSum (1 : Equiv.Perm (Fin n) →* ℚ) ⊤)).asHom := by
    rw [subgroupCharSum_eq_sum_of_eq_top _ _ rfl, map_sum, asHom_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [heq, htop0, End.zero_asHom, smul_zero]

/-- Central Specht idempotent `e_μ = (f^μ / n!) ∑_σ χ^μ(σ) σ` in `ℚ[S_n]`. -/
private noncomputable def spechtCentralIdem {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra ℚ (Equiv.Perm (Fin n)) :=
  ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) •
    ∑ σ : Equiv.Perm (Fin n), (spechtChar μ σ : ℚ) • MonoidAlgebra.single σ 1

private lemma sum_spechtCentralIdem_eq_one (n : ℕ) :
    ∑ μ : n.Partition, spechtCentralIdem μ = (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) := by
  ext σ
  simp only [spechtCentralIdem, coeff_finset_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
  have hcol : ∑ μ : n.Partition,
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) * (spechtChar μ σ : ℚ) =
      if σ = 1 then (n.factorial : ℚ) else 0 := by
    have h := congrArg (Int.cast : ℤ → ℚ) (sum_finrank_spechtModule_mul_spechtChar σ)
    push_cast at h; simpa [apply_ite (Int.cast : ℤ → ℚ)] using h
  rw [hcol, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hσ : σ = 1
  · simp [hσ, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr n.factorial_ne_zero)]
  · simp [hσ, Ne.symm hσ]

private lemma spechtCentralIdem_eq_sum_conj_youngSymmetrizer {n : ℕ} (μ : n.Partition) :
    spechtCentralIdem μ =
      (((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) ^ 2) •
        ∑ τ : Equiv.Perm (Fin n),
          MonoidAlgebra.single τ 1 * μ.youngSymmetrizer ℚ * MonoidAlgebra.single τ⁻¹ 1 := by
  let D := YoungDiagram.ofPartition μ
  let t := (StandardYoungTableau.rowSuperstandard D).toTableau
  let eD : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
  have hcard : D.card = n := YoungDiagram.card_ofPartition μ
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  ext g
  simp only [spechtCentralIdem, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
    coeff_finset_sum, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply,
    one_mul, inv_inv, mul_assoc]
  have hinv : ∑ τ : Equiv.Perm (Fin n), (μ.youngSymmetrizer ℚ).coeff (τ⁻¹ * (g * τ)) =
      ∑ τ : Equiv.Perm (Fin n), (μ.youngSymmetrizer ℚ).coeff (τ * (g * τ⁻¹)) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun _ ↦ by simp
  rw [hinv]
  have htrans : ∑ τ : Equiv.Perm (Fin n), (μ.youngSymmetrizer ℚ).coeff (τ * (g * τ⁻¹)) =
      ∑ σ : Equiv.Perm (Fin D.card),
        (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff
          (σ * eD.symm.permCongr g * σ⁻¹) := by
    refine Fintype.sum_equiv eD.symm.permCongr _ _ fun τ ↦ ?_
    rw [Nat.Partition.youngSymmetrizer_def, MonoidAlgebra.coeff_domCongr,
      YoungTableau.youngSymmetrizerOver_coeff]
    change (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff _ = _
    simp [eD, Equiv.permCongrHom_symm, map_mul, map_inv, mul_assoc]
  rw [htrans]
  have hchar := YoungTableau.factorial_mul_char_spechtSubrepresentation t (eD.symm.permCongr g)
  have hfac_eq : (D.card.factorial : ℚ) = (n.factorial : ℚ) := by rw [hcard]
  have hchar_eq : (spechtSubrepresentation (R := ℚ) D).toRepresentation.character
      (eD.symm.permCongr g) = (spechtChar μ g : ℚ) := by
    rw [spechtChar_cast, character_spechtModule_apply]; rfl
  have hdim_eq : Module.finrank ℚ (spechtSubrepresentation (R := ℚ) D).toSubmodule =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := rfl
  rw [hfac_eq, hchar_eq, hdim_eq] at hchar
  calc
    (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ) *
        (spechtChar μ g : ℚ)
        = (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) / ((n.factorial : ℚ) ^ 2) *
            ((n.factorial : ℚ) * (spechtChar μ g : ℚ)) := by field_simp
    _ = _ := by rw [hchar]; ring

/-- Unified vanishing of `tensorPowPermAlgHom X n (spechtCentralIdem μ)` from vanishing of
`antisymmetrizer X k` (when `k ≤ colLen 0`) or `symmetrizer X k` (when `k ≤ rowLen 0`). -/
private lemma tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line
    [MonoidalPreadditive C] [MonoidalLinear ℚ C]
    {X : C} {k n : ℕ} {μ : n.Partition} (isCol : Bool)
    (hbound : k ≤ if isCol then (YoungDiagram.ofPartition μ).colLen 0
      else (YoungDiagram.ofPartition μ).rowLen 0)
    (hk : (if isCol then antisymmetrizer X k else symmetrizer X k) = 0) :
    tensorPowPermAlgHom X n (spechtCentralIdem μ) = 0 := by
  classical
  let D := YoungDiagram.ofPartition μ
  let t := (StandardYoungTableau.rowSuperstandard D).toTableau
  let eD : Fin D.card ≃ Fin n := finCongr (YoungDiagram.card_ofPartition μ)
  let cellOf : Fin k → ℕ × ℕ := fun i ↦ if isCol then ((i : ℕ), 0) else (0, (i : ℕ))
  have hcellMem : ∀ i : Fin k, cellOf i ∈ D := fun i ↦ by
    cases isCol <;> simp only [cellOf, Bool.false_eq_true, ↓reduceIte] at hbound ⊢
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp only [D]; have := i.isLt; omega)
    · exact YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp only [D]; have := i.isLt; omega)
  have hcellInj : Function.Injective cellOf := fun _ _ h ↦ by
    cases isCol <;> simp only [cellOf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    · exact Fin.ext h.2
    · exact Fin.ext h.1
  have hkn : k ≤ n := by
    have hsub : Finset.univ.image cellOf ⊆ D.cells := fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (YoungDiagram.mem_cells _).mpr (hcellMem i)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hcellInj, Finset.card_univ, Fintype.card_fin,
      show D.cells.card = D.card from rfl, YoungDiagram.card_ofPartition] at hc
    exact hc
  let f : Fin k ↪ Fin n :=
    ⟨fun i ↦ eD (t ⟨cellOf i, (YoungDiagram.mem_cells _).mpr (hcellMem i)⟩),
      fun _ _ h ↦ hcellInj (congrArg Subtype.val (t.injective (eD.injective h)))⟩
  obtain ⟨π, hπ⟩ := exists_perm_prefix_eq hkn f
  let S : Subgroup (Equiv.Perm (Fin D.card)) :=
    if isCol then YoungTableau.colSubgroup t else YoungTableau.rowSubgroup t
  let H : Subgroup (Equiv.Perm (Fin n)) := S.map eD.permCongrHom.toMonoidHom
  have hH : (permEmbedPrefix hkn).range.map (MulAut.conj π).toMonoidHom ≤ H := by
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    let ρ : Equiv.Perm (Fin D.card) := eD.symm.permCongr (π * permEmbedPrefix hkn σ * π⁻¹)
    refine ⟨ρ, ?_, by
      change eD.permCongr (eD.symm.permCongr _) = MulAut.conj π (permEmbedPrefix hkn σ)
      rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply, MulAut.conj_apply]⟩
    have hact : ∀ x : Fin D.card,
        (∃ i : Fin k,
          (t.symm x : ℕ × ℕ) = cellOf i ∧ (t.symm (ρ x) : ℕ × ℕ) = cellOf (σ i)) ∨
        ρ x = x := fun x ↦ by
      by_cases hx : (π.symm (eD x) : ℕ) < k
      · left; let i : Fin k := ⟨(π.symm (eD x) : ℕ), hx⟩
        refine ⟨i, ?_, ?_⟩
        · have hx1 : eD x = f i := by rw [← hπ i]; exact (Equiv.apply_symm_apply π (eD x)).symm
          have htx : x = t ⟨cellOf i, (YoungDiagram.mem_cells _).mpr (hcellMem i)⟩ :=
            eD.injective hx1
          rw [htx]; simp
        · have hx2 : eD (ρ x) = f (σ i) := by
            change eD (eD.symm (π ((permEmbedPrefix hkn σ) (π.symm (eD x))))) = f (σ i)
            rw [Equiv.apply_symm_apply]
            have hstep :
                (permEmbedPrefix hkn σ) (π.symm (eD x)) = ⟨(σ i : ℕ), by omega⟩ := by
              dsimp only [permEmbedPrefix, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
              simp only [hx, ↓reduceDIte]; rfl
            rw [hstep, hπ (σ i)]
          have htx :
              ρ x = t ⟨cellOf (σ i), (YoungDiagram.mem_cells _).mpr (hcellMem (σ i))⟩ :=
            eD.injective hx2
          rw [htx]; simp
      · right
        change eD.symm (π ((permEmbedPrefix hkn σ) (π.symm (eD x)))) = x
        have hstep : (permEmbedPrefix hkn σ) (π.symm (eD x)) = π.symm (eD x) := by
          dsimp only [permEmbedPrefix, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
          simp [hx]
        rw [hstep, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    cases isCol
    · change ρ ∈ YoungTableau.rowSubgroup t; rw [YoungTableau.mem_rowSubgroup]; intro x
      rcases hact x with ⟨i, h1, h2⟩ | hfix
      · rw [YoungTableau.rowIndex_def, YoungTableau.rowIndex_def, h1, h2]; rfl
      · rw [hfix]
    · change ρ ∈ YoungTableau.colSubgroup t; rw [YoungTableau.mem_colSubgroup]; intro x
      rcases hact x with ⟨i, h1, h2⟩ | hfix
      · rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def, h1, h2]; rfl
      · rw [hfix]
  let χ : Equiv.Perm (Fin n) →* ℚ :=
    if isCol then (Units.coeHom ℚ).comp (signLinearCharacter ℚ (Fin n)) else 1
  have hH0 : tensorPowPermAlgHom X n (subgroupCharSum χ H) = 0 := by
    refine tensorPowPermAlgHom_subgroupCharSum_eq_zero_of_embed hkn χ ?_ ?_ π H hH
    · intro σ τ; cases isCol <;> simp [χ]
    · cases isCol
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk
        have h := congrArg ((k.factorial : ℚ) • ·) hk
        rw [symmetrizer_def, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr k.factorial_ne_zero),
          one_smul, smul_zero] at h
        simpa [χ] using h
      · simp only [↓reduceIte] at hk
        have h := congrArg ((k.factorial : ℚ) • ·) hk
        rw [antisymmetrizer_def, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr k.factorial_ne_zero),
          one_smul, smul_zero] at h
        simpa [χ, sign_permEmbedPrefix, Int.cast_smul_eq_zsmul] using h
  have hy0 : tensorPowPermAlgHom X n (μ.youngSymmetrizer ℚ) = 0 := by
    rw [Nat.Partition.youngSymmetrizer_def, YoungTableau.youngSymmetrizerOver_def]
    have hmap : MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin D.card)) (Algebra.ofId ℚ ℚ)
        (YoungTableau.youngSymmetrizer (R := ℚ) t) =
        YoungTableau.youngSymmetrizer (R := ℚ) t := by
      ext g; simp
    rw [hmap, YoungTableau.youngSymmetrizer_def, map_mul, map_mul]
    have hdom : ∀ (fS : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))),
        (if isCol then fS = YoungTableau.columnAntisymmetrizer (R := ℚ) t
          else fS = YoungTableau.rowSymmetrizer (R := ℚ) t) →
        MonoidAlgebra.domCongr ℚ ℚ eD.permCongrHom fS = subgroupCharSum χ H := by
      intro fS hfS
      cases isCol
      · simp only [Bool.false_eq_true, ↓reduceIte] at hfS
        rw [hfS, YoungTableau.rowSymmetrizer_eq_subgroupCharSum, subgroupCharSum_def,
          subgroupCharSum_def, map_sum]
        let eP : YoungTableau.rowSubgroup t ≃ H := Equiv.ofBijective
          (fun p ↦ ⟨eD.permCongr p.1, ⟨p.1, p.2, rfl⟩⟩)
          ⟨fun _ _ h ↦ Subtype.ext (eD.permCongr.injective (congrArg Subtype.val h)),
           fun ⟨_, p, hp, hy⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hy⟩⟩
        refine Fintype.sum_equiv eP _ _ fun p ↦ ?_
        have hv : ((eP p : H) : Equiv.Perm (Fin n)) = eD.permCongr p.1 := rfl
        simp [χ, MonoidAlgebra.of_apply, MonoidAlgebra.domCongr_single, Equiv.permCongrHom_coe, hv]
      · simp only [↓reduceIte] at hfS
        rw [hfS, YoungTableau.columnAntisymmetrizer_eq_subgroupCharSum, subgroupCharSum_def,
          subgroupCharSum_def, map_sum]
        let eQ : YoungTableau.colSubgroup t ≃ H := Equiv.ofBijective
          (fun q ↦ ⟨eD.permCongr q.1, ⟨q.1, q.2, rfl⟩⟩)
          ⟨fun _ _ h ↦ Subtype.ext (eD.permCongr.injective (congrArg Subtype.val h)),
           fun ⟨_, q, hq, hy⟩ ↦ ⟨⟨q, hq⟩, Subtype.ext hy⟩⟩
        refine Fintype.sum_equiv eQ _ _ fun q ↦ ?_
        have hv : ((eQ q : H) : Equiv.Perm (Fin n)) = eD.permCongr q.1 := rfl
        simp only [map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.domCongr_single,
          Equiv.permCongrHom_coe, hv]
        congr 1; simp [χ]
    cases isCol
    · rw [hdom _ rfl, hH0, zero_mul]
    · rw [hdom _ rfl, hH0, mul_zero]
  rw [spechtCentralIdem_eq_sum_conj_youngSymmetrizer, map_smul, map_sum,
    Finset.sum_eq_zero fun _ _ ↦ by rw [map_mul, map_mul, hy0, mul_zero, zero_mul], smul_zero]

/-- Pigeonhole on Young diagrams: any partition of `d₁ * d₂ + 1` has `colLen 0 ≥ d₁ + 1`
or `rowLen 0 ≥ d₂ + 1`. -/
private lemma partition_colLen_or_rowLen_ge {d₁ d₂ : ℕ} (μ : (d₁ * d₂ + 1).Partition) :
    d₁ + 1 ≤ (YoungDiagram.ofPartition μ).colLen 0 ∨
      d₂ + 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
  by_contra h; push Not at h; obtain ⟨hc, hr⟩ := h
  let D := YoungDiagram.ofPartition μ
  have hsub : D.cells ⊆ Finset.range d₁ ×ˢ Finset.range d₂ := fun p hp ↦ by
    have hmem : p ∈ D := (YoungDiagram.mem_cells _).mp hp
    have h1 := (YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le
      (D.colLen_anti 0 p.2 (Nat.zero_le _))
    have h2 := (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le
      (D.rowLen_anti 0 p.1 (Nat.zero_le _))
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp only [D] at h1; omega),
       Finset.mem_range.mpr (by dsimp only [D] at h2; omega)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, Finset.card_range,
    show D.cells.card = D.card from rfl, YoungDiagram.card_ofPartition] at hcard
  omega

/-- Unified diagonal intertwiner on `tensorPow X n ⊗ tensorPow Y n` for both the trivial
character (`ν = μ`) and the sign character (`ν = μ.conjugate`). -/
private lemma diag_comp_spechtCentralIdem [MonoidalPreadditive C] [MonoidalLinear ℚ C]
    (X Y : C) (n : ℕ) (μ ν : n.Partition) (ε : Equiv.Perm (Fin n) →* ℤ)
    (hchar : ∀ σ, spechtChar ν σ = ε σ * spechtChar μ σ) :
    (∑ τ : Equiv.Perm (Fin n), ε τ • (tensorPowPerm X n τ ⊗ₘ tensorPowPerm Y n τ)) ≫
      ((tensorPowPermAlgHom X n (spechtCentralIdem μ)).asHom ▷ tensorPow Y n) =
    (∑ τ : Equiv.Perm (Fin n), ε τ • (tensorPowPerm X n τ ⊗ₘ tensorPowPerm Y n τ)) ≫
      (tensorPow X n ◁ (tensorPowPermAlgHom Y n (spechtCentralIdem ν)).asHom) := by
  have heval : ∀ (Z : C) (ν' : n.Partition),
      (tensorPowPermAlgHom Z n (spechtCentralIdem ν')).asHom =
      ((Module.finrank ℚ (spechtModule (R := ℚ) ν') : ℚ) / (n.factorial : ℚ)) •
        ∑ σ : Equiv.Perm (Fin n),
          (spechtChar ν' σ : ℚ) • tensorPowPerm Z n σ := fun Z ν' ↦ by
    simp only [spechtCentralIdem, map_smul, End.smul_asHom, map_sum, asHom_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [tensorPowPermAlgHom_single, one_smul]
  have hdim : Module.finrank ℚ (spechtModule (R := ℚ) ν) =
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
    have h := hchar 1; rw [spechtChar_one, spechtChar_one, map_one, one_mul] at h
    exact Int.ofNat.inj h
  rw [heval X μ, heval Y ν, hdim, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]
  congr 1
  rw [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp, Preadditive.comp_sum, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.comp_id, ← tensorPowPerm_mul, Finset.smul_sum,
    ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  calc
    ∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        ((ε τ : ℚ) * (spechtChar μ σ : ℚ)) •
          (tensorPowPerm X n (σ * τ) ⊗ₘ tensorPowPerm Y n τ)
      = ∑ τ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
          ((ε τ : ℚ) * (spechtChar μ (ρ * τ⁻¹) : ℚ)) •
            (tensorPowPerm X n ρ ⊗ₘ tensorPowPerm Y n τ) :=
        Finset.sum_congr rfl fun τ _ ↦
          Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ by simp
    _ = ∑ ρ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ((ε ρ : ℚ) * (spechtChar ν (τ * ρ⁻¹) : ℚ)) •
            (tensorPowPerm X n ρ ⊗ₘ tensorPowPerm Y n τ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        congr 1
        have hinv : spechtChar μ (ρ * τ⁻¹) = spechtChar μ (τ * ρ⁻¹) := by
          have := spechtChar_eq_of_isConj μ
            (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv (ρ * τ⁻¹)))
          rw [mul_inv_rev, inv_inv] at this; exact this.symm
        rw [hchar, Int.cast_mul, hinv, ← mul_assoc]
        have hs : (ε ρ : ℚ) * (ε (τ * ρ⁻¹) : ℚ) = (ε τ : ℚ) := by
          exact_mod_cast (by
            rw [← map_mul,
              show ρ * (τ * ρ⁻¹) = ρ * τ * ρ⁻¹ from (mul_assoc _ _ _).symm,
              map_mul, map_mul, mul_comm (ε ρ) (ε τ), mul_assoc, ← map_mul, mul_inv_cancel,
              map_one, mul_one] : ε ρ * ε (τ * ρ⁻¹) = ε τ)
        rw [hs]
    _ = ∑ ρ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
          ((ε ρ : ℚ) * (spechtChar ν σ : ℚ)) •
            (tensorPowPerm X n ρ ⊗ₘ tensorPowPerm Y n (σ * ρ)) :=
        Finset.sum_congr rfl fun ρ _ ↦
          (Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun _ ↦ by simp).symm

end SpechtAlgebraAction

/-! ### 3. Kimura Tensor Closure, Biproduct Closure, and Parity Morphism Vanishing -/

section KimuraClosure

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C] [SymmetricCategory C]

/-- Unified Specht-idempotent vanishing criterion for `antisymmetrizer`/`symmetrizer` on
`X ⊗ Y`. -/
private lemma projector_tensor_eq_zero_of_specht {X Y : C} (N : ℕ) (isAlt : Bool)
    (hkill : ∀ μ : N.Partition,
      tensorPowPermAlgHom X N (spechtCentralIdem μ) = 0 ∨
        tensorPowPermAlgHom Y N (spechtCentralIdem (if isAlt then μ.conjugate else μ)) = 0) :
    (if isAlt then antisymmetrizer (X ⊗ Y) N else symmetrizer (X ⊗ Y) N) = 0 := by
  let e := tensorPowTensorIso X Y N
  let ε : Equiv.Perm (Fin N) →* ℤ :=
    if isAlt then (Units.coeHom ℤ).comp Equiv.Perm.sign else 1
  let S := ∑ σ : Equiv.Perm (Fin N), ε σ • (tensorPowPerm X N σ ⊗ₘ tensorPowPerm Y N σ)
  suffices h :
      e.inv ≫ (if isAlt then antisymmetrizer (X ⊗ Y) N else symmetrizer (X ⊗ Y) N) ≫
        e.hom = 0 by
    simpa [Category.assoc] using congrArg (fun u ↦ e.hom ≫ u ≫ e.inv) h
  have h1 : (∑ μ : N.Partition, (tensorPowPermAlgHom X N (spechtCentralIdem μ)).asHom) =
      𝟙 (tensorPow X N) := by
    rw [← asHom_sum, ← map_sum, sum_spechtCentralIdem_eq_one, map_one]; rfl
  have hS : S = 0 := by
    calc
      S = S ≫ (𝟙 (tensorPow X N) ▷ tensorPow Y N) := by
          rw [id_whiskerRight, Category.comp_id]
      _ = ∑ μ : N.Partition,
            S ≫ ((tensorPowPermAlgHom X N (spechtCentralIdem μ)).asHom ▷ tensorPow Y N) := by
          rw [← h1, sum_whiskerRight, Preadditive.comp_sum]
      _ = 0 := Finset.sum_eq_zero fun μ _ ↦ by
          rcases hkill μ with hX0 | hY0
          · rw [hX0, End.zero_asHom, MonoidalPreadditive.zero_whiskerRight, comp_zero]
          · rw [diag_comp_spechtCentralIdem X Y N μ (if isAlt then μ.conjugate else μ) ε
              (fun σ ↦ by cases isAlt <;> simp [ε, spechtChar_conjugate]),
              hY0, End.zero_asHom, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  cases isAlt
  · simp only [Bool.false_eq_true, ↓reduceIte, symmetrizer_def]
    rw [Linear.smul_comp, Linear.comp_smul, Preadditive.sum_comp, Preadditive.comp_sum]
    have hsum : ∑ σ : Equiv.Perm (Fin N), e.inv ≫ tensorPowPerm (X ⊗ Y) N σ ≫ e.hom = S :=
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [tensorPowPerm_tensorObj_comp_tensorPowTensorIso_hom, Iso.inv_hom_id_assoc]
        simp [ε]
    rw [hsum, hS, smul_zero]
  · simp only [↓reduceIte, antisymmetrizer_def]
    rw [Linear.smul_comp, Linear.comp_smul, Preadditive.sum_comp, Preadditive.comp_sum]
    have hsum : ∑ σ : Equiv.Perm (Fin N),
        e.inv ≫ ((Equiv.Perm.sign σ : ℤ) • tensorPowPerm (X ⊗ Y) N σ) ≫ e.hom = S :=
      Finset.sum_congr rfl fun σ _ ↦ by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          tensorPowPerm_tensorObj_comp_tensorPowTensorIso_hom, Iso.inv_hom_id_assoc]; rfl
    rw [hsum, hS, smul_zero]

/-- **Kimura Prop. 5.10 (even ⊗ even)**: if `antisymmetrizer X (d₁ + 1) = 0` and
`antisymmetrizer Y (d₂ + 1) = 0`, then `antisymmetrizer (X ⊗ Y) (d₁ * d₂ + 1) = 0`. -/
theorem antisymmetrizer_tensor_eq_zero_of_antisymmetrizer {X Y : C} {d₁ d₂ : ℕ}
    (hX : antisymmetrizer X (d₁ + 1) = 0) (hY : antisymmetrizer Y (d₂ + 1) = 0) :
    antisymmetrizer (X ⊗ Y) (d₁ * d₂ + 1) = 0 :=
  projector_tensor_eq_zero_of_specht (d₁ * d₂ + 1) true fun μ ↦
    (partition_colLen_or_rowLen_ge μ).imp
      (fun hc ↦ tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line true hc hX)
      (fun hr ↦ tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line true
        (by simpa [YoungDiagram.ofPartition_conjugate] using hr) hY)

/-- **Kimura Prop. 5.10 (even ⊗ odd)**: if `antisymmetrizer X (d₁ + 1) = 0` and
`symmetrizer Y (d₂ + 1) = 0`, then `symmetrizer (X ⊗ Y) (d₁ * d₂ + 1) = 0`. -/
theorem symmetrizer_tensor_eq_zero_of_antisymmetrizer_symmetrizer {X Y : C} {d₁ d₂ : ℕ}
    (hX : antisymmetrizer X (d₁ + 1) = 0) (hY : symmetrizer Y (d₂ + 1) = 0) :
    symmetrizer (X ⊗ Y) (d₁ * d₂ + 1) = 0 :=
  projector_tensor_eq_zero_of_specht (d₁ * d₂ + 1) false fun μ ↦
    (partition_colLen_or_rowLen_ge μ).imp
      (fun hc ↦ tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line true hc hX)
      (fun hr ↦ tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line false hr hY)

/-- **Kimura Prop. 5.10 (odd ⊗ odd)**: if `symmetrizer X (d₁ + 1) = 0` and
`symmetrizer Y (d₂ + 1) = 0`, then `antisymmetrizer (X ⊗ Y) (d₁ * d₂ + 1) = 0`. -/
theorem antisymmetrizer_tensor_eq_zero_of_symmetrizer {X Y : C} {d₁ d₂ : ℕ}
    (hX : symmetrizer X (d₁ + 1) = 0) (hY : symmetrizer Y (d₂ + 1) = 0) :
    antisymmetrizer (X ⊗ Y) (d₁ * d₂ + 1) = 0 :=
  projector_tensor_eq_zero_of_specht (d₁ * d₂ + 1) true fun μ ↦ by
    have hμt := partition_colLen_or_rowLen_ge μ.conjugate
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose,
      YoungDiagram.rowLen_transpose] at hμt
    exact hμt.imp
      (fun hr ↦ tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line false hr hX)
      (fun hc ↦ tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line false
        (by simpa [YoungDiagram.ofPartition_conjugate] using hc) hY)

/-- Even ⊗ even is evenly finite-dimensional. -/
theorem IsEvenlyFiniteDim.tensor_even {X Y : C} (hX : IsEvenlyFiniteDim X)
    (hY : IsEvenlyFiniteDim Y) : IsEvenlyFiniteDim (X ⊗ Y) := by
  obtain ⟨d₁, hd₁⟩ := isEvenlyFiniteDim_iff.mp hX
  obtain ⟨d₂, hd₂⟩ := isEvenlyFiniteDim_iff.mp hY
  exact isEvenlyFiniteDim_iff.mpr
    ⟨d₁ * d₂, antisymmetrizer_tensor_eq_zero_of_antisymmetrizer hd₁ hd₂⟩

/-- Even ⊗ odd is oddly finite-dimensional. -/
theorem IsEvenlyFiniteDim.tensor_odd {X Y : C} (hX : IsEvenlyFiniteDim X)
    (hY : IsOddlyFiniteDim Y) : IsOddlyFiniteDim (X ⊗ Y) := by
  obtain ⟨d₁, hd₁⟩ := isEvenlyFiniteDim_iff.mp hX
  obtain ⟨d₂, hd₂⟩ := isOddlyFiniteDim_iff.mp hY
  exact isOddlyFiniteDim_iff.mpr
    ⟨d₁ * d₂, symmetrizer_tensor_eq_zero_of_antisymmetrizer_symmetrizer hd₁ hd₂⟩

/-- Odd ⊗ even is oddly finite-dimensional. -/
theorem IsOddlyFiniteDim.tensor_even {X Y : C} (hX : IsOddlyFiniteDim X)
    (hY : IsEvenlyFiniteDim Y) : IsOddlyFiniteDim (X ⊗ Y) := (hY.tensor_odd hX).of_iso (β_ Y X)

/-- Odd ⊗ odd is evenly finite-dimensional. -/
theorem IsOddlyFiniteDim.tensor_odd {X Y : C} (hX : IsOddlyFiniteDim X)
    (hY : IsOddlyFiniteDim Y) : IsEvenlyFiniteDim (X ⊗ Y) := by
  obtain ⟨d₁, hd₁⟩ := isOddlyFiniteDim_iff.mp hX
  obtain ⟨d₂, hd₂⟩ := isOddlyFiniteDim_iff.mp hY
  exact isEvenlyFiniteDim_iff.mpr
    ⟨d₁ * d₂, antisymmetrizer_tensor_eq_zero_of_symmetrizer hd₁ hd₂⟩

/-- **Kimura Prop. 6.1 (even → odd)**: if `antisymmetrizer X (d₁ + 1) = 0` and
`symmetrizer Y (d₂ + 1) = 0`, then `tensorPowMap f (d₁ * d₂ + 1) = 0` for all
`f : X ⟶ Y`. -/
theorem tensorPowMap_eq_zero_of_antisymmetrizer_symmetrizer {X Y : C} {d₁ d₂ : ℕ}
    (hX : antisymmetrizer X (d₁ + 1) = 0) (hY : symmetrizer Y (d₂ + 1) = 0) (f : X ⟶ Y) :
    tensorPowMap f (d₁ * d₂ + 1) = 0 := by
  let N := d₁ * d₂ + 1
  have h1 : (∑ μ : N.Partition, (tensorPowPermAlgHom Y N (spechtCentralIdem μ)).asHom) =
      𝟙 (tensorPow Y N) := by
    rw [← asHom_sum, ← map_sum, sum_spechtCentralIdem_eq_one, map_one]; rfl
  calc
    tensorPowMap f N = tensorPowMap f N ≫ 𝟙 (tensorPow Y N) := (Category.comp_id _).symm
    _ = ∑ μ : N.Partition,
          tensorPowMap f N ≫ (tensorPowPermAlgHom Y N (spechtCentralIdem μ)).asHom := by
        rw [← h1, Preadditive.comp_sum]
    _ = 0 := Finset.sum_eq_zero fun μ _ ↦ by
        rcases partition_colLen_or_rowLen_ge μ with hcol | hrow
        · rw [tensorPowMap_comp_tensorPowPermAlgHom,
            tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line true hcol hX,
            End.zero_asHom, zero_comp]
        · rw [tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line false hrow hY,
            End.zero_asHom, comp_zero]

/-- **Kimura Prop. 6.1 (odd → even)**: if `symmetrizer X (d₁ + 1) = 0` and
`antisymmetrizer Y (d₂ + 1) = 0`, then `tensorPowMap f (d₁ * d₂ + 1) = 0` for all
`f : X ⟶ Y`. -/
theorem tensorPowMap_eq_zero_of_symmetrizer_antisymmetrizer {X Y : C} {d₁ d₂ : ℕ}
    (hX : symmetrizer X (d₁ + 1) = 0) (hY : antisymmetrizer Y (d₂ + 1) = 0) (f : X ⟶ Y) :
    tensorPowMap f (d₁ * d₂ + 1) = 0 := by
  let N := d₁ * d₂ + 1
  have h1 : (∑ μ : N.Partition, (tensorPowPermAlgHom Y N (spechtCentralIdem μ)).asHom) =
      𝟙 (tensorPow Y N) := by
    rw [← asHom_sum, ← map_sum, sum_spechtCentralIdem_eq_one, map_one]; rfl
  calc
    tensorPowMap f N = tensorPowMap f N ≫ 𝟙 (tensorPow Y N) := (Category.comp_id _).symm
    _ = ∑ μ : N.Partition,
          tensorPowMap f N ≫ (tensorPowPermAlgHom Y N (spechtCentralIdem μ)).asHom := by
        rw [← h1, Preadditive.comp_sum]
    _ = 0 := Finset.sum_eq_zero fun μ _ ↦ by
        have hμt := partition_colLen_or_rowLen_ge μ.conjugate
        rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose,
          YoungDiagram.rowLen_transpose] at hμt
        rcases hμt with hrow | hcol
        · rw [tensorPowMap_comp_tensorPowPermAlgHom,
            tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line false hrow hX,
            End.zero_asHom, zero_comp]
        · rw [tensorPowPermAlgHom_spechtCentralIdem_eq_zero_of_line true hcol hY,
            End.zero_asHom, comp_zero]

section BiproductClosure

/-- Unified biproduct vanishing helper for `antisymmetrizer` (`isAlt = true`) and
`symmetrizer` (`isAlt = false`). -/
private lemma projector_biprod_eq_zero [HasBinaryBiproducts C] {X Y : C} {d₁ d₂ : ℕ}
    (isAlt : Bool)
    (hX : (if isAlt then antisymmetrizer X (d₁ + 1) else symmetrizer X (d₁ + 1)) = 0)
    (hY : (if isAlt then antisymmetrizer Y (d₂ + 1) else symmetrizer Y (d₂ + 1)) = 0) :
    (if isAlt then antisymmetrizer (X ⊞ Y) (d₁ + d₂ + 1)
      else symmetrizer (X ⊞ Y) (d₁ + d₂ + 1)) = 0 := by
  classical
  let N := d₁ + d₂ + 1
  let Z := X ⊞ Y
  let p₁ : Z ⟶ Z := biprod.fst ≫ biprod.inl
  let p₂ : Z ⟶ Z := biprod.snd ≫ biprod.inr
  let P : tensorPow Z N ⟶ tensorPow Z N :=
    if isAlt then antisymmetrizer Z N else symmetrizer Z N
  have hp : p₁ + p₂ = 𝟙 Z := biprod.total
  have h1 : 𝟙 (tensorPow Z N) =
      ∑ w : Fin N → Bool, tensorPowMapTuple (fun i ↦ cond (w i) p₁ p₂) := by
    rw [← tensorPowMap_id, ← hp, tensorPowMap_add_eq_sum_tensorPowMapTuple]
  have hterm : ∀ {W : C} {k : ℕ} (hk : k ≤ N) (ι : W ⟶ Z) (π : Z ⟶ W)
      (hW : (if isAlt then antisymmetrizer W k else symmetrizer W k) = 0)
      (g : Fin N → (Z ⟶ Z)) (S : Finset (Fin N)) (hcard : k ≤ S.card)
      (hgS : ∀ i ∈ S, g i = π ≫ ι), tensorPowMapTuple g ≫ P = 0 := by
    intro W k hk ι π hW g S hcard hgS
    let eS : Fin S.card ≃ {i : Fin N // i ∈ S} := S.equivFin.symm
    let inj : Fin k ↪ Fin N :=
      ⟨fun i ↦ (eS ⟨(i : ℕ), by omega⟩).1, fun _ _ h ↦
        Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) (eS.injective (Subtype.ext h)))⟩
    obtain ⟨σ, hσ⟩ := exists_perm_prefix_eq hk inj
    have hpref : ∀ i : Fin N, (i : ℕ) < k → g (σ i) = π ≫ ι := fun i hi ↦ by
      have := hσ ⟨(i : ℕ), hi⟩
      rw [show (⟨(i : ℕ), by omega⟩ : Fin N) = i from Fin.ext rfl] at this
      rw [this]; exact hgS _ (eS ⟨(i : ℕ), by omega⟩).2
    let χ : Equiv.Perm (Fin N) →* ℚ :=
      if isAlt then (Units.coeHom ℚ).comp (signLinearCharacter ℚ (Fin N)) else 1
    let K : Subgroup (Equiv.Perm (Fin N)) := (permEmbedPrefix hk).range
    obtain ⟨r, hr⟩ := subgroupCharSum_factor_of_le χ (K := K) (H := ⊤) le_top
    have hPeq : P = ((N.factorial : ℚ)⁻¹) •
        ((tensorPowPermAlgHom Z N (subgroupCharSum χ K)).asHom ≫
          (tensorPowPermAlgHom Z N r).asHom) := by
      have htop : (tensorPowPermAlgHom Z N (subgroupCharSum χ ⊤)).asHom =
          (tensorPowPermAlgHom Z N (subgroupCharSum χ K)).asHom ≫
            (tensorPowPermAlgHom Z N r).asHom := by
        rw [hr, map_mul, End.mul_asHom]
      cases isAlt
      · simp only [P, Bool.false_eq_true, ↓reduceIte, symmetrizer_def]; rw [← htop]
        congr 1; rw [subgroupCharSum_eq_sum_of_eq_top _ _ rfl, map_sum, asHom_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [χ]
      · simp only [P, ↓reduceIte, antisymmetrizer_def]; rw [← htop]
        congr 1; rw [subgroupCharSum_eq_sum_of_eq_top _ _ rfl, map_sum, asHom_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ by
          rw [map_smul, End.smul_asHom, tensorPowPermAlgHom_of]; simp [χ, Int.cast_smul_eq_zsmul]
    have hpermP : tensorPowPerm Z N σ⁻¹ ≫ P = (χ σ⁻¹) • P := by
      cases isAlt
      · simp [P, χ, tensorPowPerm_comp_symmetrizer]
      · simp only [P, χ, ↓reduceIte, tensorPowPerm_comp_antisymmetrizer,
          MonoidHom.comp_apply, Units.coeHom_apply, coe_signLinearCharacter_apply,
          Equiv.Perm.sign_inv, Int.cast_smul_eq_zsmul]
    have hconj : tensorPowMapTuple g ≫ P =
        (χ σ⁻¹)⁻¹ •
          (tensorPowPerm Z N σ⁻¹ ≫ tensorPowMapTuple (g ∘ ⇑σ) ≫ P) := by
      have hχne : χ σ⁻¹ ≠ 0 := by
        cases isAlt
        · simp [χ]
        · simp only [χ, ↓reduceIte, MonoidHom.comp_apply, Units.coeHom_apply]
          exact Units.ne_zero _
      have hswap := tensorPowMapTuple_comp_tensorPowPerm g σ⁻¹
      rw [inv_inv] at hswap
      rw [← Category.assoc, ← hswap, Category.assoc, hpermP, Linear.comp_smul, smul_smul,
        inv_mul_cancel₀ hχne, one_smul]
    rw [hconj]
    suffices hkill : tensorPowMapTuple (g ∘ ⇑σ) ≫
        (tensorPowPermAlgHom Z N (subgroupCharSum χ K)).asHom = 0 by
      rw [hPeq, Linear.comp_smul, reassoc_of% hkill, zero_comp, smul_zero, comp_zero, smul_zero]
    let eZ : tensorPow Z k ⊗ tensorPow Z (N - k) ≅ tensorPow Z N :=
      tensorPowAddIso Z k (N - k) ≪≫ eqToIso (congrArg (tensorPow Z) (by omega))
    let gtail : Fin (N - k) → (Z ⟶ Z) := fun j ↦ g (σ ⟨(j : ℕ) + k, by omega⟩)
    have hblock := tensorPowMapTuple_add_comp_tensorPowAddIso_hom k (N - k)
      (fun _ : Fin k ↦ π ≫ ι) gtail
    have hcast : ∀ {a b : ℕ} (hab : a = b) (h : Fin a → (Z ⟶ Z)),
        tensorPowMapTuple h ≫ eqToHom (congrArg (tensorPow Z) hab) =
          eqToHom (congrArg (tensorPow Z) hab) ≫
            tensorPowMapTuple (h ∘ (finCongr hab).symm) := by
      rintro a _ rfl h; simp
    have hfac : tensorPowMapTuple (g ∘ ⇑σ) =
        eZ.inv ≫ ((tensorPowMap π k ≫ tensorPowMap ι k) ⊗ₘ
          tensorPowMapTuple gtail) ≫ eZ.hom := by
      have h1' : (tensorPowMap (π ≫ ι) k ⊗ₘ tensorPowMapTuple gtail) ≫ eZ.hom =
          eZ.hom ≫ tensorPowMapTuple (g ∘ ⇑σ) := by
        dsimp only [eZ, Iso.trans_hom, eqToIso.hom]
        rw [← tensorPowMapTuple_const (π ≫ ι) k, reassoc_of% hblock,
          hcast (show (N - k) + k = N by omega), Category.assoc]
        congr 2; exact congrArg tensorPowMapTuple <| funext fun i ↦ by
          dsimp [finCongr, gtail]
          by_cases hi : (i : ℕ) < k
          · simp only [hi, ↓reduceDIte]; exact (hpref i hi).symm
          · simp only [hi, ↓reduceDIte]
            exact congrArg (fun x : Fin N ↦ g (σ x)) (Fin.ext (by dsimp; omega))
      rw [← tensorPowMap_comp]
      simpa [Category.assoc] using congrArg (fun m ↦ eZ.inv ≫ m) h1'.symm
    have hιK : tensorPowMap ι k ≫
        (∑ τ : Equiv.Perm (Fin k), χ (permEmbedPrefix hk τ) • tensorPowPerm Z k τ) = 0 := by
      rw [Preadditive.comp_sum]
      have hnat : ∑ τ : Equiv.Perm (Fin k),
          tensorPowMap ι k ≫ (χ (permEmbedPrefix hk τ) • tensorPowPerm Z k τ) =
          (∑ τ : Equiv.Perm (Fin k), χ (permEmbedPrefix hk τ) • tensorPowPerm W k τ) ≫
            tensorPowMap ι k := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun τ _ ↦ by
          rw [Linear.comp_smul, Linear.smul_comp, tensorPowMap_comp_tensorPowPerm]
      rw [hnat]
      have hW0 :
          ∑ τ : Equiv.Perm (Fin k), χ (permEmbedPrefix hk τ) • tensorPowPerm W k τ = 0 := by
        cases isAlt
        · simp only [Bool.false_eq_true, ↓reduceIte] at hW
          have h := congrArg ((k.factorial : ℚ) • ·) hW
          rw [symmetrizer_def, smul_smul,
            mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr k.factorial_ne_zero),
            one_smul, smul_zero] at h
          simpa [χ] using h
        · simp only [↓reduceIte] at hW
          have h := congrArg ((k.factorial : ℚ) • ·) hW
          rw [antisymmetrizer_def, smul_smul,
            mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr k.factorial_ne_zero),
            one_smul, smul_zero] at h
          simpa [χ, sign_permEmbedPrefix, Int.cast_smul_eq_zsmul] using h
      rw [hW0, zero_comp]
    rw [hfac, tensorPowPermAlgHom_prefixRange_asHom Z hk χ, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc, hιK,
      comp_zero, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
  change P = 0
  rw [← Category.id_comp P, h1, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hsumcard : (Finset.univ.filter (fun i : Fin N ↦ w i = true)).card +
      (Finset.univ.filter (fun i : Fin N ↦ w i = false)).card = N := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2)]
    rw [show Finset.univ.filter (fun i : Fin N ↦ w i = true) ∪
        Finset.univ.filter (fun i : Fin N ↦ w i = false) = Finset.univ from
      by ext i; cases w i <;> simp, Finset.card_univ, Fintype.card_fin]
  by_cases h1c : d₁ + 1 ≤ (Finset.univ.filter (fun i : Fin N ↦ w i = true)).card
  · exact hterm (by omega) biprod.inl biprod.fst hX (fun i ↦ cond (w i) p₁ p₂)
      (Finset.univ.filter (fun i : Fin N ↦ w i = true)) h1c fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2, p₁]
  · exact hterm (by omega) biprod.inr biprod.snd hY (fun i ↦ cond (w i) p₁ p₂)
      (Finset.univ.filter (fun i : Fin N ↦ w i = false)) (by omega) fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2, p₂]

/-- **Kimura Prop. 5.10 (biproduct, even)**: if `antisymmetrizer X (d₁ + 1) = 0` and
`antisymmetrizer Y (d₂ + 1) = 0`, then `antisymmetrizer (X ⊞ Y) (d₁ + d₂ + 1) = 0`. -/
theorem antisymmetrizer_biprod_eq_zero [HasBinaryBiproducts C] {X Y : C} {d₁ d₂ : ℕ}
    (hX : antisymmetrizer X (d₁ + 1) = 0) (hY : antisymmetrizer Y (d₂ + 1) = 0) :
    antisymmetrizer (X ⊞ Y) (d₁ + d₂ + 1) = 0 :=
  projector_biprod_eq_zero true hX hY

/-- **Kimura Prop. 5.10 (biproduct, odd)**: if `symmetrizer X (d₁ + 1) = 0` and
`symmetrizer Y (d₂ + 1) = 0`, then `symmetrizer (X ⊞ Y) (d₁ + d₂ + 1) = 0`. -/
theorem symmetrizer_biprod_eq_zero [HasBinaryBiproducts C] {X Y : C} {d₁ d₂ : ℕ}
    (hX : symmetrizer X (d₁ + 1) = 0) (hY : symmetrizer Y (d₂ + 1) = 0) :
    symmetrizer (X ⊞ Y) (d₁ + d₂ + 1) = 0 :=
  projector_biprod_eq_zero false hX hY

end BiproductClosure

end KimuraClosure

end TauCeti
