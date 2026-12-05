module

public import PaperLib.AlgebraicGeometry.Motives.NegligibleIdeal
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Symmetric Tensor Projectors, Kimura Finite-Dimensionality, and André–Kahn Partial Traces

Symmetric-group action on `TauCeti.tensorPow` via `TauCeti.permCoxeterSystem`, rational
symmetrizers and antisymmetrizers, symmetric and exterior powers in `Karoubi C`, Kimura–O'Sullivan
finite-dimensionality predicates, and right partial trace power identities on `negligibleIdeal`.

## Main declarations
- `TauCeti.adjBraidingSwapHom`, `TauCeti.adjBraidingSwap`, `TauCeti.tensorPowPermEnd`,
  `TauCeti.tensorPowPerm`, `TauCeti.permShiftSucc`: Coxeter `S_n`-action and `0`-fixing shift.
- `TauCeti.symmetrizer`, `TauCeti.antisymmetrizer`: rational symmetrizer and antisymmetrizer.
- `CategoryTheory.Idempotents.Karoubi.symPower`, `CategoryTheory.Idempotents.Karoubi.extPower`:
  symmetric and exterior powers in `Karoubi C`.
- `TauCeti.IsEvenlyFiniteDim`, `TauCeti.IsOddlyFiniteDim`, `TauCeti.IsKimuraFiniteDim`:
  Kimura–O'Sullivan finite-dimensionality predicates, permanence, and `[Nontrivial]` witnesses.
- `TauCeti.rightPartialTrace`: `ℚ`-linear right partial trace, tower/tensor/cyclicity/Fubini/swap
  identities, André–Kahn–Kimura power identities, and pure-parity vanishing corollaries.
-/

public section
open scoped BigOperators TensorProduct ZeroObject
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory
  BraidedCategory ExactPairing TauCeti.BraidGroup PaperLib.CategoryTheory
namespace TauCeti
universe v u
section PermShift
/-- Group embedding `Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1))` fixing `0`. -/
def permShiftSucc {n : ℕ} : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
  { toFun := fun τ ↦ Equiv.Perm.decomposeFin.symm (0, τ)
    map_one' := (Equiv.Perm.decomposeFin_symm_of_one 0).trans (Equiv.swap_self 0)
    map_mul' := fun _ _ ↦ by ext x; refine Fin.cases ?_ (fun _ ↦ ?_) x <;> simp }

/-- Definitional equation for `permShiftSucc`. -/
theorem permShiftSucc_def {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permShiftSucc τ = Equiv.Perm.decomposeFin.symm (0, τ) := (rfl)

/-- `permShiftSucc τ` fixes `0`. -/
@[simp, grind =] theorem permShiftSucc_apply_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permShiftSucc τ 0 = 0 := by simp [permShiftSucc_def]

/-- `permShiftSucc τ` sends `i.succ` to `(τ i).succ`. -/
@[simp, grind =] theorem permShiftSucc_apply_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    permShiftSucc τ i.succ = (τ i).succ := by simp [permShiftSucc_def]

/-- Shifting a permutation of `Fin n` to fix `0` in `Fin (n + 1)` preserves its sign. -/
@[simp, grind =] theorem sign_permShiftSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permShiftSucc τ) = Equiv.Perm.sign τ := by simp [permShiftSucc_def]

/-- `permShiftSucc` is injective. -/
theorem permShiftSucc_injective (n : ℕ) : Function.Injective (permShiftSucc (n := n)) :=
  fun _ _ h ↦ Equiv.ext fun i ↦ Fin.succ_injective _ (by simpa using congrArg (· i.succ) h)

/-- `permShiftSucc` maps the `j`-th adjacent transposition to the `(j + 1)`-st one. -/
theorem permShiftSucc_transposition {m : ℕ} (j : Fin m) :
    permShiftSucc (transposition (n := m + 1) j) =
      transposition (n := m + 2) (j.succ : Fin (m + 1)) := by
  ext x; rw [transposition_eq_swap_castSucc_succ, transposition_eq_swap_castSucc_succ,
    Fin.castSucc_succ]; exact Fin.cases (by rw [permShiftSucc_apply_zero,
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]) (fun k ↦ by
    rw [permShiftSucc_apply_succ, (Fin.succ_injective _).map_swap j.castSucc j.succ k]) x

private theorem decomposeFin_symm_succ_eq {m : ℕ} (j : Fin (m + 1)) (τ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm.decomposeFin.symm (j.succ, τ) = permShiftSucc (Equiv.swap 0 j) *
      transposition (n := m + 2) (0 : Fin (m + 1)) *
      permShiftSucc (Equiv.swap 0 j * τ * Equiv.swap 0 j) * permShiftSucc (Equiv.swap 0 j) := by
  have hswap : Equiv.swap (0 : Fin (m + 2)) j.succ = permShiftSucc (Equiv.swap 0 j) *
      transposition (n := m + 2) (0 : Fin (m + 1)) * permShiftSucc (Equiv.swap 0 j) := by
    rw [show transposition (n := m + 2) (0 : Fin (m + 1)) = Equiv.swap 0 (Fin.succ 0) by
      rw [transposition_eq_swap_castSucc_succ]; rfl]
    refine Equiv.ext fun x ↦ Fin.cases (by rw [Equiv.swap_apply_left, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, permShiftSucc_apply_zero, Equiv.swap_apply_left,
      permShiftSucc_apply_succ, Equiv.swap_apply_left]) (fun k ↦ ?_) x
    simp only [Equiv.Perm.mul_apply, permShiftSucc_apply_succ]; rcases eq_or_ne k 0 with rfl | hk0
    · rcases eq_or_ne j 0 with rfl | hj0; · simp
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0)
          ((Fin.succ_injective _).ne hj0.symm), Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
          ((Fin.succ_injective _).ne hj0), permShiftSucc_apply_succ, Equiv.swap_apply_right]
    · rcases eq_or_ne k j with rfl | hkj
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
          permShiftSucc_apply_zero]
      · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkj, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
          ((Fin.succ_injective _).ne hk0), permShiftSucc_apply_succ,
          Equiv.swap_apply_of_ne_of_ne hk0 hkj, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
          ((Fin.succ_injective _).ne hkj)]
  rw [show Equiv.Perm.decomposeFin.symm (j.succ, τ) = Equiv.swap 0 j.succ * permShiftSucc τ by
    ext x; refine Fin.cases ?_ (fun _ ↦ ?_) x <;> simp, hswap]
  simp only [mul_assoc, ← map_mul, Equiv.swap_mul_self, mul_one]
end PermShift
section SymmetricAction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
/-- Adjacent braided swap morphism on `tensorPow X n` swapping factors `i` and `i + 1`. -/
def adjBraidingSwapHom (X : C) : ∀ (n : ℕ), Fin (n - 1) → (tensorPow X n ⟶ tensorPow X n)
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => Fin.cases ((α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫
      (α_ X X (tensorPow X m)).hom) (fun j ↦ X ◁ adjBraidingSwapHom X (m + 1) j) i

/-- Base case (`i = 0`) of `adjBraidingSwapHom`, swapping the first two tensor factors. -/
@[simp, grind =] theorem adjBraidingSwapHom_zero (X : C) (m : ℕ) :
    adjBraidingSwapHom X (m + 2) (0 : Fin (m + 1)) = (α_ X X (tensorPow X m)).inv ≫
      (β_ X X).hom ▷ tensorPow X m ≫ (α_ X X (tensorPow X m)).hom := (rfl)

/-- Step case (`i = j.succ`) of `adjBraidingSwapHom`, whiskering on the left by `X`. -/
@[simp, grind =] theorem adjBraidingSwapHom_succ (X : C) (m : ℕ) (j : Fin m) :
    adjBraidingSwapHom X (m + 2) (j.succ : Fin (m + 1)) =
      X ◁ adjBraidingSwapHom X (m + 1) j := (rfl)

/-- Adjacent braided swap on `tensorPow X n` bundled in `End (tensorPow X n)`. -/
def adjBraidingSwap (X : C) (n : ℕ) (i : Fin (n - 1)) : End (tensorPow X n) :=
  End.of (adjBraidingSwapHom X n i)

/-- Definitional equation for `adjBraidingSwap`. -/
theorem adjBraidingSwap_def (X : C) (n : ℕ) (i : Fin (n - 1)) :
    adjBraidingSwap X n i = End.of (adjBraidingSwapHom X n i) := (rfl)

/-- Underlying morphism of `adjBraidingSwap X n i` is `adjBraidingSwapHom X n i`. -/
@[simp, grind =] theorem adjBraidingSwap_asHom (X : C) (n : ℕ) (i : Fin (n - 1)) :
    (adjBraidingSwap X n i).asHom = adjBraidingSwapHom X n i := (rfl)

/-- Every adjacent braided swap on `tensorPow X n` is an involution. -/
@[reassoc (attr := simp)] theorem adjBraidingSwapHom_sq (X : C) : ∀ (n : ℕ) (i : Fin (n - 1)),
    adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n i = 𝟙 (tensorPow X n)
  | 0, i => i.elim0 | 1, i => i.elim0
  | m + 2, i => Fin.cases (by rw [adjBraidingSwapHom_zero]; simp [← comp_whiskerRight_assoc,
        SymmetricCategory.symmetry X X]) (fun j ↦ by rw [adjBraidingSwapHom_succ,
        ← MonoidalCategory.whiskerLeft_comp, adjBraidingSwapHom_sq X (m + 1) j,
        MonoidalCategory.whiskerLeft_id]) i

/-- Every adjacent braided swap is an involution in `End (tensorPow X n)`. -/
@[simp] theorem adjBraidingSwap_mul_self (X : C) (n : ℕ) (i : Fin (n - 1)) :
    adjBraidingSwap X n i * adjBraidingSwap X n i = 1 := End.ext (adjBraidingSwapHom_sq X n i)

private theorem adjBraidingSwapHom_yb (X : C) (m : ℕ) :
    let s₀ : Fin (m + 2) := 0; let s₁ : Fin (m + 2) := Fin.succ (0 : Fin (m + 1))
    adjBraidingSwapHom X (m + 3) s₀ ≫ adjBraidingSwapHom X (m + 3) s₁ ≫
      adjBraidingSwapHom X (m + 3) s₀ = adjBraidingSwapHom X (m + 3) s₁ ≫
      adjBraidingSwapHom X (m + 3) s₀ ≫ adjBraidingSwapHom X (m + 3) s₁ := by
  intro s₀ s₁; rw [adjBraidingSwapHom_zero, adjBraidingSwapHom_succ, adjBraidingSwapHom_zero]
  calc _ = 𝟙 _ ⊗≫ (((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
          (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ tensorPow X m) ⊗≫ 𝟙 _ := by
          simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
          X ◁ (β_ X X).hom) ▷ tensorPow X m) ⊗≫ 𝟙 _ := by rw [yang_baxter X X X]
    _ = _ := by simp only [comp_whiskerRight]; monoidal

private theorem adjBraidingSwapHom_comm_lt (X : C) : ∀ {n : ℕ} {i j : Fin (n - 1)},
    (i : ℕ) + 2 ≤ j → adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j =
      adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i
  | 0, i, _, _ => i.elim0 | 1, i, _, _ => i.elim0 | m + 2, i, j, h => by
    revert h; refine Fin.cases (Fin.cases (fun h ↦ by change 0 + 2 ≤ 0 at h; omega) (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases (fun h ↦ by change (i' : ℕ) + 1 + 2 ≤ 0 at h; omega) (fun j' h ↦ ?_) j) i
    · cases m with | zero => exact j'.elim0 | succ _ =>
        refine Fin.cases (fun h ↦ by change 0 + 2 ≤ 1 at h; omega) (fun _ _ ↦ ?_) j'
        rw [adjBraidingSwapHom_zero, adjBraidingSwapHom_succ, adjBraidingSwapHom_succ]
        simp only [Category.assoc]; rw [← associator_naturality_right, ← whisker_exchange_assoc,
          associator_inv_naturality_right_assoc]
    · change (i' : ℕ) + 1 + 2 ≤ (j' : ℕ) + 1 at h
      rw [adjBraidingSwapHom_succ, adjBraidingSwapHom_succ, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (X ◁ ·) (adjBraidingSwapHom_comm_lt X (by omega))

/-- Far-apart adjacent braided swaps commute (`|i - j| ≥ 2`). -/
theorem adjBraidingSwapHom_comm (X : C) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j =
      adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i :=
  h.elim (adjBraidingSwapHom_comm_lt X) fun hji ↦ (adjBraidingSwapHom_comm_lt X hji).symm

private theorem adjBraidingSwapHom_braid_lt (X : C) : ∀ {n : ℕ} {i j : Fin (n - 1)},
    (i : ℕ) + 1 = j →
      adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i =
        adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j
  | 0, i, _, _ => i.elim0 | 1, i, _, _ => i.elim0 | m + 2, i, j, h => by
    revert h; refine Fin.cases (Fin.cases (fun h ↦ by change 0 + 1 = 0 at h; omega) (fun j' ↦ ?_) j)
      (fun i' ↦ Fin.cases (fun h ↦ by change (i' : ℕ) + 1 + 1 = 0 at h; omega) (fun j' h ↦ ?_) j) i
    · cases m with | zero => exact j'.elim0 | succ m' =>
        refine Fin.cases (fun _ ↦ adjBraidingSwapHom_yb X m') (fun j'' h ↦ ?_) j'
        change 0 + 1 = (j'' : ℕ) + 2 at h; omega
    · change (i' : ℕ) + 1 + 1 = (j' : ℕ) + 1 at h
      rw [adjBraidingSwapHom_succ, adjBraidingSwapHom_succ]
      simp only [← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (X ◁ ·) (adjBraidingSwapHom_braid_lt X (by omega))

/-- Neighboring adjacent braided swaps satisfy the Yang–Baxter braid relation (`|i - j| = 1`). -/
theorem adjBraidingSwapHom_braid (X : C) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i =
      adjBraidingSwapHom X n j ≫ adjBraidingSwapHom X n i ≫ adjBraidingSwapHom X n j :=
  h.elim (adjBraidingSwapHom_braid_lt X) fun hji ↦ (adjBraidingSwapHom_braid_lt X hji).symm

/-- Adjacent braided swaps satisfy all Coxeter relations of type `A_{n - 1}`. -/
theorem isLiftable_adjBraidingSwap (X : C) (n : ℕ) :
    (CoxeterMatrix.A (n - 1)).IsLiftable (adjBraidingSwap X n) := fun i j ↦ by
  rcases eq_or_ne i j with rfl | hij
  · rw [CoxeterMatrix.diagonal, pow_one]; exact adjBraidingSwap_mul_self X n i
  have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [coxeterMatrixA_eq_three hadj]; apply End.ext
    let si := adjBraidingSwapHom X n i; let sj := adjBraidingSwapHom X n j
    simp only [pow_succ, pow_zero, one_mul, End.mul_asHom, adjBraidingSwap_asHom, End.one_asHom]
    rw [show (sj ≫ si) ≫ (sj ≫ si) ≫ sj ≫ si = (sj ≫ si ≫ sj) ≫ (si ≫ sj ≫ si) by
      simp only [Category.assoc], show sj ≫ si ≫ sj = si ≫ sj ≫ si from
      adjBraidingSwapHom_braid X hadj.symm]; simp [si, sj]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [coxeterMatrixA_eq_two h2, pow_two]; apply End.ext
    simp only [End.mul_asHom, adjBraidingSwap_asHom, End.one_asHom, Category.assoc]
    rw [← Category.assoc (adjBraidingSwapHom X n i), adjBraidingSwapHom_comm X h2]; simp

/-- Canonical monoid homomorphism `Equiv.Perm (Fin n) →* End (tensorPow X n)`. -/
noncomputable def tensorPowPermEnd (X : C) (n : ℕ) : Equiv.Perm (Fin n) →* End (tensorPow X n) :=
  (permCoxeterSystem n).lift ⟨adjBraidingSwap X n, isLiftable_adjBraidingSwap X n⟩

/-- Definitional equation for `tensorPowPermEnd`. -/
theorem tensorPowPermEnd_def (X : C) (n : ℕ) : tensorPowPermEnd X n =
    (permCoxeterSystem n).lift ⟨adjBraidingSwap X n, isLiftable_adjBraidingSwap X n⟩ := (rfl)

/-- `tensorPowPermEnd` sends the `i`-th adjacent transposition to `adjBraidingSwap X n i`. -/
@[simp, grind =] theorem tensorPowPermEnd_transposition (X : C) (n : ℕ) (i : Fin (n - 1)) :
    tensorPowPermEnd X n (transposition i) = adjBraidingSwap X n i := by
  rw [tensorPowPermEnd_def, ← permCoxeterSystem_simple]; exact CoxeterSystem.lift_apply_simple _ _ i

/-- Permutation braiding endomorphism `(tensorPowPermEnd X n σ).asHom` on `tensorPow X n`. -/
noncomputable def tensorPowPerm (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    tensorPow X n ⟶ tensorPow X n := (tensorPowPermEnd X n σ).asHom

/-- Definitional equation for `tensorPowPerm`. -/
theorem tensorPowPerm_def (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    tensorPowPerm X n σ = (tensorPowPermEnd X n σ).asHom := (rfl)

/-- The identity permutation acts as `𝟙 (tensorPow X n)`. -/
@[simp, grind =] theorem tensorPowPerm_one (X : C) (n : ℕ) :
    tensorPowPerm X n 1 = 𝟙 (tensorPow X n) := by simp [tensorPowPerm_def]

/-- Categorical composition law for `tensorPowPerm`. -/
@[reassoc] theorem tensorPowPerm_mul (X : C) (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    tensorPowPerm X n (σ * τ) = tensorPowPerm X n τ ≫ tensorPowPerm X n σ := by
  simp [tensorPowPerm_def]

/-- `tensorPowPerm` sends the `i`-th adjacent transposition to `adjBraidingSwapHom X n i`. -/
@[simp, grind =] theorem tensorPowPerm_transposition (X : C) (n : ℕ) (i : Fin (n - 1)) :
    tensorPowPerm X n (transposition i) = adjBraidingSwapHom X n i := by simp [tensorPowPerm_def]

/-- Left inverse law `tensorPowPerm X n σ⁻¹ ≫ tensorPowPerm X n σ = 𝟙 (tensorPow X n)`. -/
@[reassoc (attr := simp)] theorem tensorPowPerm_inv_comp_self (X : C) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : tensorPowPerm X n σ⁻¹ ≫ tensorPowPerm X n σ = 𝟙 (tensorPow X n) := by
  rw [← tensorPowPerm_mul, mul_inv_cancel, tensorPowPerm_one]

/-- Right inverse law `tensorPowPerm X n σ ≫ tensorPowPerm X n σ⁻¹ = 𝟙 (tensorPow X n)`. -/
@[reassoc (attr := simp)] theorem tensorPowPerm_comp_inv (X : C) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : tensorPowPerm X n σ ≫ tensorPowPerm X n σ⁻¹ = 𝟙 (tensorPow X n) := by
  rw [← tensorPowPerm_mul, inv_mul_cancel, tensorPowPerm_one]

/-- Naturality of adjacent braided swaps along `f : X ⟶ Y`. -/
@[reassoc] theorem tensorPowMap_comp_adjBraidingSwapHom {X Y : C} (f : X ⟶ Y) :
    ∀ (n : ℕ) (i : Fin (n - 1)),
      tensorPowMap f n ≫ adjBraidingSwapHom Y n i = adjBraidingSwapHom X n i ≫ tensorPowMap f n
  | 0, i => i.elim0 | 1, i => i.elim0 | m + 2, i => Fin.cases
      (by rw [adjBraidingSwapHom_zero, adjBraidingSwapHom_zero, tensorPowMap_succ,
            tensorPowMap_succ]; conv_lhs => rw [tensorHom_def f]
          rw [Category.assoc, whiskerLeft_tensorHom_comp_associator_inv_braiding_associator_hom,
            whiskerRight_comp_associator_inv_braiding_associator_hom_assoc]
          conv_rhs => rw [tensorHom_def f, tensorHom_def f, MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]; rw [← whisker_exchange_assoc])
      (fun j ↦ by rw [adjBraidingSwapHom_succ, adjBraidingSwapHom_succ, tensorPowMap_succ,
          tensorHom_def f, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          tensorPowMap_comp_adjBraidingSwapHom f (m + 1) j, MonoidalCategory.whiskerLeft_comp,
          ← whisker_exchange_assoc, ← tensorHom_def f]) i

/-- Naturality of `tensorPowPerm` with respect to `tensorPowMap f n`. -/
@[reassoc] theorem tensorPowMap_comp_tensorPowPerm {X Y : C} (f : X ⟶ Y) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    tensorPowMap f n ≫ tensorPowPerm Y n σ = tensorPowPerm X n σ ≫ tensorPowMap f n :=
  (permCoxeterSystem n).simple_induction (p := fun σ ↦
    tensorPowMap f n ≫ tensorPowPerm Y n σ = tensorPowPerm X n σ ≫ tensorPowMap f n) σ
    (fun i ↦ by simpa using tensorPowMap_comp_adjBraidingSwapHom f n i) (by simp)
    (fun _ _ h₁ h₂ ↦ by rw [tensorPowPerm_mul, tensorPowPerm_mul, ← Category.assoc, h₂,
      Category.assoc, h₁, Category.assoc])

/-- Compatibility of `tensorPowPerm` with `permShiftSucc` (`X ◁ ·`). -/
@[simp, grind =] theorem tensorPowPerm_permShiftSucc (X : C) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    tensorPowPerm X (n + 1) (permShiftSucc τ) = X ◁ tensorPowPerm X n τ :=
  (permCoxeterSystem n).simple_induction (p := fun τ ↦
    tensorPowPerm X (n + 1) (permShiftSucc τ) = X ◁ tensorPowPerm X n τ) τ
    (fun i ↦ by cases n with | zero => exact i.elim0 | succ _ =>
      rw [permCoxeterSystem_simple, permShiftSucc_transposition, tensorPowPerm_transposition,
        tensorPowPerm_transposition, adjBraidingSwapHom_succ])
    (by simp [MonoidalCategory.whiskerLeft_id]) (fun _ _ h₁ h₂ ↦ by
      rw [map_mul, tensorPowPerm_mul, tensorPowPerm_mul, h₁, h₂, MonoidalCategory.whiskerLeft_comp])

/-- Every permutation acts as the identity on tensor powers of the monoidal unit `𝟙_ C`. -/
@[simp] theorem tensorPowPerm_tensorUnit (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    tensorPowPerm (𝟙_ C) n σ = 𝟙 (tensorPow (𝟙_ C) n) := by
  have hswap : ∀ (k : ℕ) (i : Fin (k - 1)),
      adjBraidingSwapHom (𝟙_ C) k i = 𝟙 (tensorPow (𝟙_ C) k) := fun k ↦ by
    induction k with | zero => intro i; exact i.elim0 | succ k ih => cases k with
      | zero => intro i; exact i.elim0 | succ _ =>
        intro i; refine Fin.cases (by rw [adjBraidingSwapHom_zero, braiding_tensorUnit_left,
          ← unitors_inv_equal, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id])
          (fun j ↦ by rw [adjBraidingSwapHom_succ, ih j, MonoidalCategory.whiskerLeft_id]) i
  exact (permCoxeterSystem n).simple_induction
    (p := fun σ ↦ tensorPowPerm (𝟙_ C) n σ = 𝟙 (tensorPow (𝟙_ C) n)) σ
    (fun i ↦ by rw [permCoxeterSystem_simple, tensorPowPerm_transposition, hswap])
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [tensorPowPerm_mul, h₁, h₂, Category.comp_id])
end SymmetricAction
private theorem eq_zero_of_eq_neg {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
    {X Y : C} {g : X ⟶ Y} (hg : g = -g) : g = 0 := by
  simpa using congrArg ((2 : ℚ)⁻¹ • ·) (show (2 : ℚ) • g = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hg)

private theorem inv_factorial_smul_card_perm {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (n : ℕ) (x : M) : ((n.factorial : ℚ)⁻¹) • (Fintype.card (Equiv.Perm (Fin n)) • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, Fintype.card_perm, Fintype.card_fin, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]
section ProjectorDefs
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C]
/-- Rational symmetrizer projector `symmetrizer X n = (n!)⁻¹ • ∑ σ, tensorPowPerm X n σ`. -/
noncomputable def symmetrizer (X : C) (n : ℕ) : tensorPow X n ⟶ tensorPow X n :=
  ((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), tensorPowPerm X n σ

/-- Definitional equation for `symmetrizer`. -/
theorem symmetrizer_def (X : C) (n : ℕ) :
    symmetrizer X n = ((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), tensorPowPerm X n σ := (rfl)

/-- Rational antisymmetrizer `(n!)⁻¹ • ∑ σ, (sign σ : ℤ) • tensorPowPerm X n σ`. -/
noncomputable def antisymmetrizer (X : C) (n : ℕ) : tensorPow X n ⟶ tensorPow X n :=
  ((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) • tensorPowPerm X n σ)

/-- Definitional equation for `antisymmetrizer`. -/
theorem antisymmetrizer_def (X : C) (n : ℕ) : antisymmetrizer X n = ((n.factorial : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) • tensorPowPerm X n σ) := (rfl)

/-- In degree `0`, `symmetrizer X 0` is `𝟙 (𝟙_ C)`. -/
@[simp, grind =] theorem symmetrizer_zero (X : C) : symmetrizer X 0 = 𝟙 (𝟙_ C) := by
  rw [symmetrizer_def, Fintype.sum_subsingleton _ 1]; simp

/-- In degree `0`, `antisymmetrizer X 0` is `𝟙 (𝟙_ C)`. -/
@[simp, grind =] theorem antisymmetrizer_zero (X : C) : antisymmetrizer X 0 = 𝟙 (𝟙_ C) := by
  rw [antisymmetrizer_def, Fintype.sum_subsingleton _ 1]; simp

/-- In degree `1`, `symmetrizer X 1` is `𝟙 (tensorPow X 1)`. -/
@[simp, grind =] theorem symmetrizer_one (X : C) : symmetrizer X 1 = 𝟙 (tensorPow X 1) := by
  rw [symmetrizer_def, Fintype.sum_subsingleton _ 1]; simp

/-- In degree `1`, `antisymmetrizer X 1` is `𝟙 (tensorPow X 1)`. -/
@[simp, grind =] theorem antisymmetrizer_one (X : C) : antisymmetrizer X 1 = 𝟙 (tensorPow X 1) := by
  rw [antisymmetrizer_def, Fintype.sum_subsingleton _ 1]; simp

/-- Left permutation absorption for `symmetrizer`. -/
@[reassoc (attr := simp)] theorem tensorPowPerm_comp_symmetrizer (X : C) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) : tensorPowPerm X n τ ≫ symmetrizer X n = symmetrizer X n := by
  rw [symmetrizer_def, Linear.comp_smul, Preadditive.comp_sum]; congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ by simp [tensorPowPerm_mul]

/-- Right permutation absorption for `symmetrizer`. -/
@[reassoc (attr := simp)] theorem symmetrizer_comp_tensorPowPerm (X : C) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) : symmetrizer X n ≫ tensorPowPerm X n τ = symmetrizer X n := by
  rw [symmetrizer_def, Linear.smul_comp, Preadditive.sum_comp]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by simp [tensorPowPerm_mul]

/-- Left signed permutation absorption for `antisymmetrizer`. -/
@[reassoc (attr := simp)] theorem tensorPowPerm_comp_antisymmetrizer (X : C) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) : tensorPowPerm X n τ ≫ antisymmetrizer X n =
      (Equiv.Perm.sign τ : ℤ) • antisymmetrizer X n := by
  rw [antisymmetrizer_def, Linear.comp_smul, smul_comm, Preadditive.comp_sum,
    Finset.smul_sum (r := (Equiv.Perm.sign τ : ℤ))]; congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
  dsimp only [Equiv.coe_mulRight]; rw [Preadditive.comp_zsmul, ← tensorPowPerm_mul,
    show (Equiv.Perm.sign σ : ℤ) = (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign (σ * τ) : ℤ) by
      rw [Equiv.Perm.sign_mul, ← Units.val_mul, mul_comm (Equiv.Perm.sign τ), mul_assoc,
        Int.units_mul_self, mul_one], mul_smul]

/-- Right signed permutation absorption for `antisymmetrizer`. -/
@[reassoc (attr := simp)] theorem antisymmetrizer_comp_tensorPowPerm (X : C) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) : antisymmetrizer X n ≫ tensorPowPerm X n τ =
      (Equiv.Perm.sign τ : ℤ) • antisymmetrizer X n := by
  rw [antisymmetrizer_def, Linear.smul_comp, smul_comm, Preadditive.sum_comp,
    Finset.smul_sum (r := (Equiv.Perm.sign τ : ℤ))]; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  dsimp only [Equiv.coe_mulLeft]; rw [Preadditive.zsmul_comp, ← tensorPowPerm_mul,
    show (Equiv.Perm.sign σ : ℤ) = (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign (τ * σ) : ℤ) by
      rw [Equiv.Perm.sign_mul, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul], mul_smul]

/-- Rational symmetrizer idempotence: `symmetrizer X n ≫ symmetrizer X n = symmetrizer X n`. -/
@[reassoc (attr := simp)] theorem symmetrizer_idem (X : C) (n : ℕ) :
    symmetrizer X n ≫ symmetrizer X n = symmetrizer X n := by
  nth_rw 1 [symmetrizer_def]; rw [Linear.smul_comp, Preadditive.sum_comp,
    Finset.sum_congr rfl (fun σ _ ↦ tensorPowPerm_comp_symmetrizer X n σ),
    Finset.sum_const, Finset.card_univ, inv_factorial_smul_card_perm]

/-- Rational antisymmetrizer idempotence: `antisymmetrizer X n` is idempotent. -/
@[reassoc (attr := simp)] theorem antisymmetrizer_idem (X : C) (n : ℕ) :
    antisymmetrizer X n ≫ antisymmetrizer X n = antisymmetrizer X n := by
  nth_rw 1 [antisymmetrizer_def]; rw [Linear.smul_comp, Preadditive.sum_comp,
    Finset.sum_congr rfl (fun σ _ ↦ by
      rw [Preadditive.zsmul_comp, tensorPowPerm_comp_antisymmetrizer, smul_smul,
        show (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 by
          rw [← Units.val_mul, Int.units_mul_self, Units.val_one], one_smul]),
    Finset.sum_const, Finset.card_univ, inv_factorial_smul_card_perm]

/-- Orthogonality `symmetrizer X n ≫ antisymmetrizer X n = 0` for `2 ≤ n`. -/
@[reassoc] theorem symmetrizer_comp_antisymmetrizer (X : C) {n : ℕ} (hn : 2 ≤ n) :
    symmetrizer X n ≫ antisymmetrizer X n = 0 := by
  let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩
  exact eq_zero_of_eq_neg (calc symmetrizer X n ≫ antisymmetrizer X n
    _ = (symmetrizer X n ≫ tensorPowPerm X n (Equiv.swap a b)) ≫ antisymmetrizer X n := by simp
    _ = -(symmetrizer X n ≫ antisymmetrizer X n) := by
        rw [Category.assoc, tensorPowPerm_comp_antisymmetrizer,
          Equiv.Perm.sign_swap (by simp [a, b, Fin.ext_iff])]; simp)

/-- Orthogonality `antisymmetrizer X n ≫ symmetrizer X n = 0` for `2 ≤ n`. -/
@[reassoc] theorem antisymmetrizer_comp_symmetrizer (X : C) {n : ℕ} (hn : 2 ≤ n) :
    antisymmetrizer X n ≫ symmetrizer X n = 0 := by
  let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩
  exact eq_zero_of_eq_neg (calc antisymmetrizer X n ≫ symmetrizer X n
    _ = antisymmetrizer X n ≫ (tensorPowPerm X n (Equiv.swap a b) ≫ symmetrizer X n) := by simp
    _ = -(antisymmetrizer X n ≫ symmetrizer X n) := by
        rw [← Category.assoc, antisymmetrizer_comp_tensorPowPerm,
          Equiv.Perm.sign_swap (by simp [a, b, Fin.ext_iff])]; simp)

/-- Naturality of `symmetrizer` along any morphism `f : X ⟶ Y`. -/
@[reassoc] theorem tensorPowMap_comp_symmetrizer {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f n ≫ symmetrizer Y n = symmetrizer X n ≫ tensorPowMap f n := by
  rw [symmetrizer_def, symmetrizer_def, Linear.comp_smul, Linear.smul_comp,
    Preadditive.comp_sum, Preadditive.sum_comp]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ tensorPowMap_comp_tensorPowPerm f n σ)

/-- Naturality of `antisymmetrizer` along any morphism `f : X ⟶ Y`. -/
@[reassoc] theorem tensorPowMap_comp_antisymmetrizer {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f n ≫ antisymmetrizer Y n = antisymmetrizer X n ≫ tensorPowMap f n := by
  rw [antisymmetrizer_def, antisymmetrizer_def, Linear.comp_smul, Linear.smul_comp,
    Preadditive.comp_sum, Preadditive.sum_comp]; exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ by
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, tensorPowMap_comp_tensorPowPerm])

/-- On the monoidal unit `𝟙_ C`, `symmetrizer (𝟙_ C) n` is the identity in every degree `n`. -/
@[simp] theorem symmetrizer_tensorUnit (n : ℕ) : symmetrizer (𝟙_ C) n = 𝟙 (tensorPow (𝟙_ C) n) := by
  rw [symmetrizer_def]; simp [inv_factorial_smul_card_perm]

/-- On the monoidal unit `𝟙_ C`, `antisymmetrizer (𝟙_ C) n` vanishes for `2 ≤ n`. -/
@[simp] theorem antisymmetrizer_tensorUnit {n : ℕ} (hn : 2 ≤ n) :
    antisymmetrizer (𝟙_ C) n = 0 := by simpa using symmetrizer_comp_antisymmetrizer (𝟙_ C) hn
end ProjectorDefs
end TauCeti

@[expose] section KaroubiPowers
namespace CategoryTheory.Idempotents.Karoubi
open TauCeti
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C]
/-- The `n`-th symmetric power `Sym^n(X) = (tensorPow X n, symmetrizer X n)` in `Karoubi C`. -/
noncomputable def symPower (X : C) (n : ℕ) : Karoubi C :=
  ⟨tensorPow X n, symmetrizer X n, symmetrizer_idem X n⟩

/-- Definitional equation for `Karoubi.symPower`. -/
theorem symPower_def (X : C) (n : ℕ) : symPower X n = ⟨_, _, symmetrizer_idem X n⟩ := rfl

/-- Underlying object of `symPower X n` is `tensorPow X n`. -/
@[simp, grind =] theorem symPower_X (X : C) (n : ℕ) : (symPower X n).X = tensorPow X n := rfl

/-- Idempotent of `symPower X n` is `symmetrizer X n`. -/
@[simp, grind =] theorem symPower_p (X : C) (n : ℕ) : (symPower X n).p = symmetrizer X n := rfl

/-- The `n`-th exterior power `Λ^n(X) = (tensorPow X n, antisymmetrizer X n)` in `Karoubi C`. -/
noncomputable def extPower (X : C) (n : ℕ) : Karoubi C :=
  ⟨tensorPow X n, antisymmetrizer X n, antisymmetrizer_idem X n⟩

/-- Definitional equation for `Karoubi.extPower`. -/
theorem extPower_def (X : C) (n : ℕ) : extPower X n = ⟨_, _, antisymmetrizer_idem X n⟩ := rfl

/-- Underlying object of `extPower X n` is `tensorPow X n`. -/
@[simp, grind =] theorem extPower_X (X : C) (n : ℕ) : (extPower X n).X = tensorPow X n := rfl

/-- Idempotent of `extPower X n` is `antisymmetrizer X n`. -/
@[simp, grind =] theorem extPower_p (X : C) (n : ℕ) : (extPower X n).p = antisymmetrizer X n := rfl
end CategoryTheory.Idempotents.Karoubi
end KaroubiPowers

namespace TauCeti
universe v u
section KimuraFiniteDim
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C]
/-- An object `X` is evenly finite-dimensional if `antisymmetrizer X (d + 1) = 0` for some `d`. -/
def IsEvenlyFiniteDim (X : C) : Prop := ∃ d : ℕ, antisymmetrizer X (d + 1) = 0

/-- Definitional characterization of `IsEvenlyFiniteDim`. -/
theorem isEvenlyFiniteDim_def (X : C) :
    IsEvenlyFiniteDim X ↔ ∃ d : ℕ, antisymmetrizer X (d + 1) = 0 := Iff.rfl

/-- Implicit-argument equivalence characterizing `IsEvenlyFiniteDim`. -/
@[grind =] theorem isEvenlyFiniteDim_iff {X : C} :
    IsEvenlyFiniteDim X ↔ ∃ d : ℕ, antisymmetrizer X (d + 1) = 0 := Iff.rfl

/-- An object `X` is oddly finite-dimensional if `symmetrizer X (d + 1) = 0` for some `d`. -/
def IsOddlyFiniteDim (X : C) : Prop := ∃ d : ℕ, symmetrizer X (d + 1) = 0

/-- Definitional characterization of `IsOddlyFiniteDim`. -/
theorem isOddlyFiniteDim_def (X : C) :
    IsOddlyFiniteDim X ↔ ∃ d : ℕ, symmetrizer X (d + 1) = 0 := Iff.rfl

/-- Implicit-argument equivalence characterizing `IsOddlyFiniteDim`. -/
@[grind =] theorem isOddlyFiniteDim_iff {X : C} :
    IsOddlyFiniteDim X ↔ ∃ d : ℕ, symmetrizer X (d + 1) = 0 := Iff.rfl

/-- An object `X` is Kimura–O'Sullivan finite-dimensional if `X ≅ X₊ ⊞ X₋` for pure-parity `X±`. -/
def IsKimuraFiniteDim [HasBinaryBiproducts C] (X : C) : Prop :=
  ∃ (Xpos Xneg : C), IsEvenlyFiniteDim Xpos ∧ IsOddlyFiniteDim Xneg ∧ Nonempty (X ≅ Xpos ⊞ Xneg)

/-- Definitional characterization of `IsKimuraFiniteDim`. -/
theorem isKimuraFiniteDim_def [HasBinaryBiproducts C] (X : C) : IsKimuraFiniteDim X ↔
    ∃ (Xpos Xneg : C), IsEvenlyFiniteDim Xpos ∧ IsOddlyFiniteDim Xneg ∧
      Nonempty (X ≅ Xpos ⊞ Xneg) := Iff.rfl

/-- Implicit-argument equivalence characterizing `IsKimuraFiniteDim`. -/
@[grind =] theorem isKimuraFiniteDim_iff [HasBinaryBiproducts C] {X : C} :
    IsKimuraFiniteDim X ↔ ∃ (Xpos Xneg : C),
      IsEvenlyFiniteDim Xpos ∧ IsOddlyFiniteDim Xneg ∧ Nonempty (X ≅ Xpos ⊞ Xneg) := Iff.rfl

/-- Vanishing of `antisymmetrizer` transfers to retracts. -/
theorem Retract.antisymmetrizer_eq_zero {Y X : C} (r : Retract Y X) {n : ℕ}
    (h : antisymmetrizer X n = 0) : antisymmetrizer Y n = 0 := by
  rw [← Category.id_comp (antisymmetrizer Y n), ← tensorPowMap_id, ← r.retract, tensorPowMap_comp,
    Category.assoc, tensorPowMap_comp_antisymmetrizer, h, zero_comp, comp_zero]

/-- Vanishing of `symmetrizer` transfers to retracts. -/
theorem Retract.symmetrizer_eq_zero {Y X : C} (r : Retract Y X) {n : ℕ}
    (h : symmetrizer X n = 0) : symmetrizer Y n = 0 := by
  rw [← Category.id_comp (symmetrizer Y n), ← tensorPowMap_id, ← r.retract, tensorPowMap_comp,
    Category.assoc, tensorPowMap_comp_symmetrizer, h, zero_comp, comp_zero]

/-- Even finite-dimensionality transfers to retracts. -/
theorem Retract.isEvenlyFiniteDim {Y X : C} (r : Retract Y X) (hX : IsEvenlyFiniteDim X) :
    IsEvenlyFiniteDim Y := let ⟨d, hd⟩ := hX; ⟨d, Retract.antisymmetrizer_eq_zero r hd⟩

/-- Odd finite-dimensionality transfers to retracts. -/
theorem Retract.isOddlyFiniteDim {Y X : C} (r : Retract Y X) (hX : IsOddlyFiniteDim X) :
    IsOddlyFiniteDim Y := let ⟨d, hd⟩ := hX; ⟨d, Retract.symmetrizer_eq_zero r hd⟩

/-- Even finite-dimensionality is invariant under isomorphism. -/
theorem IsEvenlyFiniteDim.of_iso {X Y : C} (hX : IsEvenlyFiniteDim X) (e : X ≅ Y) :
    IsEvenlyFiniteDim Y := Retract.isEvenlyFiniteDim ⟨e.inv, e.hom, e.inv_hom_id⟩ hX

/-- Isomorphic objects have equivalent even finite-dimensionality. -/
theorem isEvenlyFiniteDim_congr {X Y : C} (e : X ≅ Y) :
    IsEvenlyFiniteDim X ↔ IsEvenlyFiniteDim Y := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Odd finite-dimensionality is invariant under isomorphism. -/
theorem IsOddlyFiniteDim.of_iso {X Y : C} (hX : IsOddlyFiniteDim X) (e : X ≅ Y) :
    IsOddlyFiniteDim Y := Retract.isOddlyFiniteDim ⟨e.inv, e.hom, e.inv_hom_id⟩ hX

/-- Isomorphic objects have equivalent odd finite-dimensionality. -/
theorem isOddlyFiniteDim_congr {X Y : C} (e : X ≅ Y) :
    IsOddlyFiniteDim X ↔ IsOddlyFiniteDim Y := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Kimura–O'Sullivan finite-dimensionality is invariant under isomorphism. -/
theorem IsKimuraFiniteDim.of_iso [HasBinaryBiproducts C] {X Y : C}
    (hX : IsKimuraFiniteDim X) (e : X ≅ Y) : IsKimuraFiniteDim Y :=
  let ⟨Xpos, Xneg, hpos, hneg, ⟨eX⟩⟩ := hX; ⟨Xpos, Xneg, hpos, hneg, ⟨e.symm ≪≫ eX⟩⟩

/-- Isomorphic objects have equivalent Kimura–O'Sullivan finite-dimensionality. -/
theorem isKimuraFiniteDim_congr [HasBinaryBiproducts C] {X Y : C} (e : X ≅ Y) :
    IsKimuraFiniteDim X ↔ IsKimuraFiniteDim Y := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Binary biproduct of pure-parity summands is Kimura–O'Sullivan finite-dimensional. -/
theorem IsKimuraFiniteDim.biprod_of_parity [HasBinaryBiproducts C] {Xpos Xneg : C}
    (hpos : IsEvenlyFiniteDim Xpos) (hneg : IsOddlyFiniteDim Xneg) :
    IsKimuraFiniteDim (Xpos ⊞ Xneg) := ⟨Xpos, Xneg, hpos, hneg, ⟨Iso.refl _⟩⟩

/-- The monoidal unit `𝟙_ C` is evenly finite-dimensional (`antisymmetrizer (𝟙_ C) 2 = 0`). -/
theorem isEvenlyFiniteDim_tensorUnit : IsEvenlyFiniteDim (𝟙_ C) :=
  ⟨1, antisymmetrizer_tensorUnit (by decide)⟩
section MonoidalPreadditiveZero
variable [MonoidalPreadditive C]
/-- Any zero object is evenly finite-dimensional (with `d = 0`). -/
theorem isEvenlyFiniteDim_of_isZero {Z : C} (hZ : IsZero Z) : IsEvenlyFiniteDim Z :=
  ⟨0, by rw [antisymmetrizer_one, show 𝟙 (tensorPow Z 1) = 𝟙 (Z ⊗ 𝟙_ C) from rfl,
    ← id_whiskerRight, hZ.eq_of_src (𝟙 Z) 0, MonoidalPreadditive.zero_whiskerRight]⟩

/-- Any zero object is oddly finite-dimensional (with `d = 0`). -/
theorem isOddlyFiniteDim_of_isZero {Z : C} (hZ : IsZero Z) : IsOddlyFiniteDim Z :=
  ⟨0, by rw [symmetrizer_one, show 𝟙 (tensorPow Z 1) = 𝟙 (Z ⊗ 𝟙_ C) from rfl,
    ← id_whiskerRight, hZ.eq_of_src (𝟙 Z) 0, MonoidalPreadditive.zero_whiskerRight]⟩

private noncomputable def biprodRightZeroIso [HasBinaryBiproducts C] (X : C) {Z : C}
    (hZ : IsZero Z) : X ≅ X ⊞ Z :=
  { hom := biprod.inl, inv := biprod.fst, inv_hom_id := by
      have hb := biprod.total (X := X) (Y := Z)
      rwa [hZ.eq_of_tgt (biprod.snd : X ⊞ Z ⟶ Z) 0, zero_comp, add_zero] at hb }

/-- Every evenly finite-dimensional object is Kimura–O'Sullivan finite-dimensional. -/
theorem IsEvenlyFiniteDim.isKimuraFiniteDim [HasZeroObject C] [HasBinaryBiproducts C] {X : C}
    (hX : IsEvenlyFiniteDim X) : IsKimuraFiniteDim X :=
  ⟨X, 0, hX, isOddlyFiniteDim_of_isZero (Limits.isZero_zero C),
    ⟨biprodRightZeroIso X (Limits.isZero_zero C)⟩⟩

/-- Every oddly finite-dimensional object is Kimura–O'Sullivan finite-dimensional. -/
theorem IsOddlyFiniteDim.isKimuraFiniteDim [HasZeroObject C] [HasBinaryBiproducts C] {X : C}
    (hX : IsOddlyFiniteDim X) : IsKimuraFiniteDim X :=
  ⟨0, X, isEvenlyFiniteDim_of_isZero (Limits.isZero_zero C), hX,
    ⟨biprodRightZeroIso X (Limits.isZero_zero C) ≪≫ biprod.braiding X 0⟩⟩
end MonoidalPreadditiveZero
end KimuraFiniteDim
section RightPartialTrace
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C]
  [SymmetricCategory C] [RigidCategory C]
/-- `ℚ`-linear right partial trace `(X ⊗ Z ⟶ X ⊗ Z) →ₗ[ℚ] (X ⟶ X)` contracting `Z`. -/
noncomputable def rightPartialTrace (X Z : C) : (X ⊗ Z ⟶ X ⊗ Z) →ₗ[ℚ] (X ⟶ X) :=
  { toFun := fun h ↦ (ρ_ X).inv ≫ X ◁ η_ Z Zᘁ ≫ (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫
      (α_ X Z Zᘁ).hom ≫ X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) ≫ (ρ_ X).hom
    map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

/-- Definitional equation for `rightPartialTrace`. -/
theorem rightPartialTrace_def (X Z : C) (h : X ⊗ Z ⟶ X ⊗ Z) :
    rightPartialTrace X Z h = (ρ_ X).inv ≫ X ◁ η_ Z Zᘁ ≫ (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫
      (α_ X Z Zᘁ).hom ≫ X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) ≫ (ρ_ X).hom := (rfl)

/-- Tower identity: `trace (rightPartialTrace X Z h) = trace h`. -/
@[simp, grind =] theorem trace_rightPartialTrace (X Z : C) (h : X ⊗ Z ⟶ X ⊗ Z) :
    trace (rightPartialTrace X Z h) = trace h := by
  rw [trace_eq_rightTrace, trace_eq_rightTrace, rightTrace_tensorObj h,
    pivotalExactPairing_evaluation_eq_braiding, rightPartialTrace_def]

/-- Left-factor precomposition commutes with `rightPartialTrace`. -/
theorem rightPartialTrace_whiskerRight_comp (X Z : C) (a : X ⟶ X) (h : X ⊗ Z ⟶ X ⊗ Z) :
    rightPartialTrace X Z (a ▷ Z ≫ h) = a ≫ rightPartialTrace X Z h := by
  rw [rightPartialTrace_def, rightPartialTrace_def, comp_whiskerRight]
  simpa only [Category.assoc] using
    congrArg (· ≫ h ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom ≫ X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) ≫ (ρ_ X).hom)
      (show (ρ_ X).inv ≫ X ◁ η_ Z Zᘁ ≫ (α_ X Z Zᘁ).inv ≫ (a ▷ Z) ▷ Zᘁ =
        a ≫ (ρ_ X).inv ≫ X ◁ η_ Z Zᘁ ≫ (α_ X Z Zᘁ).inv by
        rw [← associator_inv_naturality_left, whisker_exchange_assoc,
          rightUnitor_inv_naturality_assoc])

/-- Left-factor postcomposition commutes with `rightPartialTrace`. -/
theorem rightPartialTrace_comp_whiskerRight (X Z : C) (h : X ⊗ Z ⟶ X ⊗ Z) (a : X ⟶ X) :
    rightPartialTrace X Z (h ≫ a ▷ Z) = rightPartialTrace X Z h ≫ a := by
  rw [rightPartialTrace_def, rightPartialTrace_def, comp_whiskerRight]
  simpa only [Category.assoc] using
    congrArg ((ρ_ X).inv ≫ X ◁ η_ Z Zᘁ ≫ (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫ ·)
      (show (a ▷ Z) ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom ≫ X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) ≫ (ρ_ X).hom =
        (α_ X Z Zᘁ).hom ≫ X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) ≫ (ρ_ X).hom ≫ a by
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality])

/-- Right partial trace of a tensor product `a ⊗ₘ g`. -/
theorem rightPartialTrace_tensorHom (X Z : C) (a : X ⟶ X) (g : Z ⟶ Z) :
    rightPartialTrace X Z (a ⊗ₘ g) = a ≫ (ρ_ X).inv ≫ X ◁ trace g ≫ (ρ_ X).hom := by
  rw [tensorHom_def, rightPartialTrace_whiskerRight_comp]; congr 1
  rw [rightPartialTrace_def, trace_eq_braiding]
  calc _ = (ρ_ X).inv ≫ X ◁ η_ Z Zᘁ ≫ X ◁ (g ▷ Zᘁ) ≫ X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) ≫
          (ρ_ X).hom := by monoidal
    _ = _ := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Right-factor cyclicity of `rightPartialTrace`. -/
theorem rightPartialTrace_comp_whiskerLeft (X Z : C) (h : X ⊗ Z ⟶ X ⊗ Z) (φ : Z ⟶ Z) :
    rightPartialTrace X Z (h ≫ X ◁ φ) = rightPartialTrace X Z (X ◁ φ ≫ h) := by
  rw [rightPartialTrace_def, rightPartialTrace_def,
    reassoc_of% (show (α_ X Z Zᘁ).inv ≫ (h ≫ X ◁ φ) ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom ≫
      X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) =
      (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom ≫ X ◁ ((β_ Z Zᘁ).hom ≫ φᘁ ▷ Z ≫ ε_ Z Zᘁ) by
      rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc X φ Zᘁ,
        ← MonoidalCategory.whiskerLeft_comp, braiding_naturality_left_assoc,
        rightAdjointMate_comp_evaluation]),
    reassoc_of% (show X ◁ η_ Z Zᘁ ≫ (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom ≫
      X ◁ ((β_ Z Zᘁ).hom ≫ φᘁ ▷ Z ≫ ε_ Z Zᘁ) =
      X ◁ (η_ Z Zᘁ ≫ Z ◁ φᘁ) ≫ (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom ≫
        X ◁ ((β_ Z Zᘁ).hom ≫ ε_ Z Zᘁ) by
      rw [← braiding_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp,
        reassoc_of% (show (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom ≫ X ◁ (Z ◁ φᘁ) =
          X ◁ (Z ◁ φᘁ) ≫ (α_ X Z Zᘁ).inv ≫ h ▷ Zᘁ ≫ (α_ X Z Zᘁ).hom by
          rw [← associator_naturality_right, ← whisker_exchange_assoc,
            associator_inv_naturality_right_assoc]), MonoidalCategory.whiskerLeft_comp_assoc]),
    coevaluation_comp_rightAdjointMate, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]

/-- Fubini factorization of `rightPartialTrace` across `Y ⊗ W`. -/
theorem rightPartialTrace_tensorObj (X Y W : C) (h : X ⊗ (Y ⊗ W) ⟶ X ⊗ (Y ⊗ W)) :
    rightPartialTrace X (Y ⊗ W) h = rightPartialTrace X Y
      (rightPartialTrace (X ⊗ Y) W ((α_ X Y W).hom ≫ h ≫ (α_ X Y W).inv)) := by
  simp only [rightPartialTrace_def]; rw [show (β_ (Y ⊗ W) (Y ⊗ W)ᘁ).hom ≫ ε_ (Y ⊗ W) (Y ⊗ W)ᘁ =
      (Y ⊗ W) ◁ (rightDualTensorIso Y W).hom ≫
        (𝟙 _ ⊗≫ Y ◁ (((β_ W Wᘁ).hom ≫ ε_ W Wᘁ) ▷ Yᘁ) ⊗≫ (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ) by
      rw [← rightDualTensorIso_hom_whiskerRight_evaluation, ← braiding_naturality_right_assoc,
        braiding_comp_tensor_evaluation, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
        ← SymmetricCategory.braiding_swap_eq_inv_braiding, SymmetricCategory.symmetry,
        MonoidalCategory.whiskerLeft_id], MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% (show (α_ X (Y ⊗ W) (Y ⊗ W)ᘁ).inv ≫ h ▷ (Y ⊗ W)ᘁ ≫
        (α_ X (Y ⊗ W) (Y ⊗ W)ᘁ).hom ≫ X ◁ ((Y ⊗ W) ◁ (rightDualTensorIso Y W).hom) =
        X ◁ ((Y ⊗ W) ◁ (rightDualTensorIso Y W).hom) ≫ (α_ X (Y ⊗ W) (Wᘁ ⊗ Yᘁ)).inv ≫
          h ▷ (Wᘁ ⊗ Yᘁ) ≫ (α_ X (Y ⊗ W) (Wᘁ ⊗ Yᘁ)).hom by
      rw [← associator_naturality_right, ← whisker_exchange_assoc,
        associator_inv_naturality_right_assoc]),
    ← MonoidalCategory.whiskerLeft_comp_assoc, coevaluation_comp_whiskerLeft_rightDualTensorIso_hom,
    ExactPairing.tensor_coevaluation]; monoidal

/-- Compatibility of `rightPartialTrace` with whiskering by an untouched left factor `A`. -/
theorem rightPartialTrace_whiskerLeft (A Y W : C) (K : Y ⊗ W ⟶ Y ⊗ W) :
    rightPartialTrace (A ⊗ Y) W ((α_ A Y W).hom ≫ A ◁ K ≫ (α_ A Y W).inv) =
      A ◁ rightPartialTrace Y W K := by simp only [rightPartialTrace_def]; monoidal

/-- Contracting the right factor of the symmetric braiding `(β_ X X).hom` yields `𝟙 X`. -/
@[simp, grind =] theorem rightPartialTrace_braiding (X : C) :
    rightPartialTrace X X (β_ X X).hom = 𝟙 X := by
  rw [rightPartialTrace_def, MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% (show (α_ X X Xᘁ).inv ≫ (β_ X X).hom ▷ Xᘁ ≫ (α_ X X Xᘁ).hom ≫ X ◁ (β_ X Xᘁ).hom =
      (β_ X (X ⊗ Xᘁ)).hom ≫ (α_ X Xᘁ X).hom by
      rw [← cancel_epi (α_ X X Xᘁ).hom, Iso.hom_inv_id_assoc]; exact (hexagon_forward X X Xᘁ).symm),
    braiding_naturality_right_assoc, braiding_tensorUnit_right_assoc, Iso.inv_hom_id_assoc,
    reassoc_of% (ExactPairing.evaluation_coevaluation (X := X) (Y := Xᘁ))]; simp

/-- Swap contraction: `rightPartialTrace X X ((a ⊗ₘ b) ≫ (β_ X X).hom) = a ≫ b`. -/
theorem rightPartialTrace_tensorHom_comp_braiding (X : C) (a b : X ⟶ X) :
    rightPartialTrace X X ((a ⊗ₘ b) ≫ (β_ X X).hom) = a ≫ b := by
  rw [tensorHom_def, Category.assoc, braiding_naturality_right,
    rightPartialTrace_whiskerRight_comp, rightPartialTrace_comp_whiskerRight,
    rightPartialTrace_braiding, Category.id_comp]

/-- Contracting the right monoidal unit factor of `𝟙 (X ⊗ 𝟙_ C)` yields `𝟙 X`. -/
@[simp, grind =] theorem rightPartialTrace_tensorUnit_id (X : C) :
    rightPartialTrace X (𝟙_ C) (𝟙 (X ⊗ 𝟙_ C)) = 𝟙 X := by
  rw [← id_tensorHom_id, rightPartialTrace_tensorHom, trace_id, quantumDim_unit,
    MonoidalCategory.whiskerLeft_id]; simp

private theorem rightPartialTrace_zero_slice {X : C} {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) :
    rightPartialTrace X (tensorPow X (m + 1)) (X ◁ tensorPowMap u (m + 1) ≫
      tensorPowPerm X (m + 2) (Equiv.Perm.decomposeFin.symm (0, τ))) = 0 := by
  rw [← permShiftSucc_def, tensorPowPerm_permShiftSucc, ← MonoidalCategory.whiskerLeft_comp,
    ← id_tensorHom, rightPartialTrace_tensorHom,
    show trace (tensorPowMap u (m + 1) ≫ tensorPowPerm X (m + 1) τ) = 0 by
      rw [tensorPowMap_succ, tensorHom_def, Category.assoc,
        ← trace_rightPartialTrace X (tensorPow X m), rightPartialTrace_whiskerRight_comp]
      exact mem_negligibleIdeal_iff.mp hu _, MonoidalPreadditive.whiskerLeft_zero]; simp

private def swapZeroConjEquiv {m : ℕ} (j : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
  { toFun := fun τ ↦ Equiv.swap 0 j * τ * Equiv.swap 0 j
    invFun := fun τ ↦ Equiv.swap 0 j * τ * Equiv.swap 0 j
    left_inv := fun _ ↦ by simp [← mul_assoc], right_inv := fun _ ↦ by simp [← mul_assoc] }

private theorem rightPartialTrace_succ_slice (X : C) (u : X ⟶ X) (m : ℕ) (j : Fin (m + 1))
    (τ : Equiv.Perm (Fin (m + 1))) :
    rightPartialTrace X (tensorPow X (m + 1)) (X ◁ tensorPowMap u (m + 1) ≫
      tensorPowPerm X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, τ))) =
      u ≫ rightPartialTrace X (tensorPow X m)
        (X ◁ tensorPowMap u m ≫ tensorPowPerm X (m + 1) (swapZeroConjEquiv j τ)) := by
  set φ := tensorPowPerm X (m + 1) (Equiv.swap 0 j)
  set ψ := tensorPowPerm X (m + 1) (swapZeroConjEquiv j τ)
  rw [show tensorPowPerm X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, τ)) =
      X ◁ φ ≫ X ◁ ψ ≫ adjBraidingSwapHom X (m + 2) (0 : Fin (m + 1)) ≫ X ◁ φ by
      rw [decomposeFin_symm_succ_eq]; change tensorPowPerm X (m + 2)
        (permShiftSucc (Equiv.swap 0 j) * transposition (0 : Fin (m + 1)) *
          permShiftSucc (swapZeroConjEquiv j τ) * permShiftSucc (Equiv.swap 0 j)) = _
      simp only [tensorPowPerm_mul, tensorPowPerm_permShiftSucc, tensorPowPerm_transposition, φ, ψ],
    show X ◁ tensorPowMap u (m + 1) ≫ (X ◁ φ ≫ X ◁ ψ ≫
      adjBraidingSwapHom X (m + 2) (0 : Fin (m + 1)) ≫ X ◁ φ) = (X ◁ φ ≫
      X ◁ (tensorPowMap u (m + 1) ≫ ψ) ≫ adjBraidingSwapHom X (m + 2) (0 : Fin (m + 1))) ≫ X ◁ φ by
      simp only [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
        tensorPowMap_comp_tensorPowPerm u (m + 1) (Equiv.swap 0 j), φ],
    rightPartialTrace_comp_whiskerLeft, show X ◁ φ ≫ (X ◁ φ ≫ X ◁ (tensorPowMap u (m + 1) ≫ ψ) ≫
      adjBraidingSwapHom X (m + 2) (0 : Fin (m + 1))) =
      X ◁ (tensorPowMap u (m + 1) ≫ ψ) ≫ adjBraidingSwapHom X (m + 2) (0 : Fin (m + 1)) by
      rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        show φ ≫ φ = 𝟙 _ by simp [φ, ← tensorPowPerm_mul], MonoidalCategory.whiskerLeft_id,
        Category.id_comp], adjBraidingSwapHom_zero, rightPartialTrace_tensorObj X X (tensorPow X m),
    show (α_ X X (tensorPow X m)).hom ≫ (X ◁ (tensorPowMap u (m + 1) ≫ ψ) ≫
      (α_ X X (tensorPow X m)).inv ≫ (β_ X X).hom ▷ tensorPow X m ≫ (α_ X X (tensorPow X m)).hom) ≫
      (α_ X X (tensorPow X m)).inv = ((α_ X X (tensorPow X m)).hom ≫
      X ◁ (tensorPowMap u (m + 1) ≫ ψ) ≫ (α_ X X (tensorPow X m)).inv) ≫
      (β_ X X).hom ▷ tensorPow X m by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id],
    rightPartialTrace_comp_whiskerRight, rightPartialTrace_whiskerLeft,
    show tensorPowMap u (m + 1) ≫ ψ = u ▷ tensorPow X m ≫ (X ◁ tensorPowMap u m ≫ ψ) by
      rw [tensorPowMap_succ, tensorHom_def, Category.assoc],
    rightPartialTrace_whiskerRight_comp, ← id_tensorHom, rightPartialTrace_tensorHom_comp_braiding,
    Category.id_comp]

private theorem weighted_partial_trace_power {X : C} {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (w : ∀ n, Equiv.Perm (Fin n) → ℤ) (hw1 : ∀ τ : Equiv.Perm (Fin 1), w 1 τ = 1)
    (hw_succ : ∀ m (j : Fin (m + 1)) (τ : Equiv.Perm (Fin (m + 1))),
      w (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, τ)) = ε * w (m + 1) (swapZeroConjEquiv j τ))
    (d : ℕ) : ((d + 1).factorial : ℚ)⁻¹ • ∑ σ : Equiv.Perm (Fin (d + 1)), w (d + 1) σ •
      rightPartialTrace X (tensorPow X d) (X ◁ tensorPowMap u d ≫ tensorPowPerm X (d + 1) σ) =
      (((ε : ℚ) ^ d) / (d + 1 : ℚ)) • (End.of u ^ d).asHom := by
  induction d with
  | zero => rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin 1))
              (fun σ hσ ↦ (hσ (Subsingleton.elim σ 1)).elim), hw1 1, one_smul, tensorPowMap_zero,
              tensorPowPerm_one, MonoidalCategory.whiskerLeft_id, Category.id_comp]
            change (1 : ℚ)⁻¹ • rightPartialTrace X (𝟙_ C) (𝟙 (X ⊗ 𝟙_ C)) = _
            rw [rightPartialTrace_tensorUnit_id]; simp
  | succ m ih =>
    have hih : (∑ τ' : Equiv.Perm (Fin (m + 1)), w (m + 1) τ' • rightPartialTrace X (tensorPow X m)
        (X ◁ tensorPowMap u m ≫ tensorPowPerm X (m + 1) τ')) =
        ((m + 1).factorial : ℚ) • ((((ε : ℚ) ^ m) / (m + 1 : ℚ)) • (End.of u ^ m).asHom) := by
      have h1 := congrArg (((m + 1).factorial : ℚ) • ·) ih
      rwa [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero),
        one_smul] at h1
    have hslice : ∀ j : Fin (m + 1), (∑ τ : Equiv.Perm (Fin (m + 1)),
        w (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, τ)) •
          rightPartialTrace X (tensorPow X (m + 1)) (X ◁ tensorPowMap u (m + 1) ≫
            tensorPowPerm X (m + 2) (Equiv.Perm.decomposeFin.symm (j.succ, τ)))) =
        (ε : ℚ) • (((m + 1).factorial : ℚ) •
          ((((ε : ℚ) ^ m) / (m + 1 : ℚ)) • (End.of u ^ (m + 1)).asHom)) := fun j ↦ by
      simp_rw [hw_succ m j, rightPartialTrace_succ_slice X u m j, mul_smul, ← Finset.smul_sum,
        ← Preadditive.comp_zsmul]
      rw [← Preadditive.comp_sum, Fintype.sum_equiv (swapZeroConjEquiv j) _
        (fun τ' ↦ w (m + 1) τ' • rightPartialTrace X (tensorPow X m)
          (X ◁ tensorPowMap u m ≫ tensorPowPerm X (m + 1) τ')) (fun _ ↦ rfl),
        hih, Linear.comp_smul, Linear.comp_smul,
        show u ≫ (End.of u ^ m).asHom = (End.of u ^ (m + 1)).asHom by rw [pow_succ]; rfl,
        ← Int.cast_smul_eq_zsmul ℚ]
    rw [show (∑ σ : Equiv.Perm (Fin (m + 2)), w (m + 2) σ •
          rightPartialTrace X (tensorPow X (m + 1))
            (X ◁ tensorPowMap u (m + 1) ≫ tensorPowPerm X (m + 2) σ)) =
        ∑ p : Fin (m + 2), ∑ τ : Equiv.Perm (Fin (m + 1)),
          w (m + 2) (Equiv.Perm.decomposeFin.symm (p, τ)) •
            rightPartialTrace X (tensorPow X (m + 1)) (X ◁ tensorPowMap u (m + 1) ≫
              tensorPowPerm X (m + 2) (Equiv.Perm.decomposeFin.symm (p, τ))) by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ (by simp),
      Fin.sum_univ_succ, Finset.sum_eq_zero fun τ _ ↦ by
        rw [rightPartialTrace_zero_slice hu m τ, smul_zero], zero_add]; simp_rw [hslice]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]
    have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    simp only [smul_smul]; congr 1
    rcases hε with rfl | rfl <;> (rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp)

/-- **André–Kahn–Kimura symmetric power-trace identity** on `negligibleIdeal`. -/
theorem rightPartialTrace_whiskerLeft_tensorPowMap_comp_symmetrizer {X : C} {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) (d : ℕ) :
    rightPartialTrace X (tensorPow X d) (X ◁ tensorPowMap u d ≫ symmetrizer X (d + 1)) =
      ((d + 1 : ℚ)⁻¹) • (End.of u ^ d).asHom := by
  simpa [symmetrizer_def, Linear.comp_smul, Preadditive.comp_sum, one_div] using
    weighted_partial_trace_power hu (ε := 1) (Or.inl rfl) (fun _ _ ↦ 1) (fun _ ↦ rfl)
      (fun _ _ _ ↦ by simp) d

/-- **André–Kahn–Kimura alternating power-trace identity** on `negligibleIdeal`. -/
theorem rightPartialTrace_whiskerLeft_tensorPowMap_comp_antisymmetrizer {X : C} {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) (d : ℕ) :
    rightPartialTrace X (tensorPow X d) (X ◁ tensorPowMap u d ≫ antisymmetrizer X (d + 1)) =
      ((-1 : ℚ) ^ d / (d + 1 : ℚ)) • (End.of u ^ d).asHom := by
  have h := weighted_partial_trace_power hu (ε := -1) (Or.inr rfl)
    (fun _ σ ↦ (Equiv.Perm.sign σ : ℤ)) (fun τ ↦ by rw [Subsingleton.elim τ 1]; simp)
    (fun m j τ ↦ by rw [Equiv.Perm.decomposeFin.symm_sign, ite_eq_right_iff.mpr fun h0 ↦
        (Fin.succ_ne_zero j h0).elim, show Equiv.Perm.sign (swapZeroConjEquiv j τ) =
          Equiv.Perm.sign τ by
          change Equiv.Perm.sign (Equiv.swap 0 j * τ * Equiv.swap 0 j) = Equiv.Perm.sign τ
          rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, mul_comm _ (Equiv.Perm.sign τ),
            mul_assoc, Int.units_mul_self, mul_one], Units.val_mul, Units.val_neg, Units.val_one]) d
  simpa [antisymmetrizer_def, Linear.comp_smul, Preadditive.comp_sum, Preadditive.comp_zsmul]
    using h

/-- If `antisymmetrizer X (d + 1) = 0`, then `u ∈ (negligibleIdeal C).hom X X` has `u ^ d = 0`. -/
theorem pow_asHom_eq_zero_of_antisymmetrizer_eq_zero {X : C} {d : ℕ}
    (halt : antisymmetrizer X (d + 1) = 0) {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) : (End.of u ^ d).asHom = 0 := by
  have hid := rightPartialTrace_whiskerLeft_tensorPowMap_comp_antisymmetrizer hu d
  rw [halt, comp_zero, map_zero] at hid; have hc : (-1 : ℚ) ^ d / (d + 1 : ℚ) ≠ 0 :=
    div_ne_zero (pow_ne_zero d (by norm_num)) (by positivity)
  have hmul := congrArg (((-1 : ℚ) ^ d / (d + 1 : ℚ))⁻¹ • ·) hid.symm
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at hmul

/-- Endomorphism-ring form of `pow_asHom_eq_zero_of_antisymmetrizer_eq_zero`. -/
theorem pow_eq_zero_of_antisymmetrizer_eq_zero {X : C} {d : ℕ}
    (halt : antisymmetrizer X (d + 1) = 0) {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) : End.of u ^ d = 0 :=
  End.ext (pow_asHom_eq_zero_of_antisymmetrizer_eq_zero halt hu)

/-- If `symmetrizer X (d + 1) = 0`, then `u ∈ (negligibleIdeal C).hom X X` has `u ^ d = 0`. -/
theorem pow_asHom_eq_zero_of_symmetrizer_eq_zero {X : C} {d : ℕ}
    (hsym : symmetrizer X (d + 1) = 0) {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) : (End.of u ^ d).asHom = 0 := by
  have hid := rightPartialTrace_whiskerLeft_tensorPowMap_comp_symmetrizer hu d
  rw [hsym, comp_zero, map_zero] at hid; have hmul := congrArg ((d + 1 : ℚ) • ·) hid.symm
  rwa [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, smul_zero] at hmul

/-- Endomorphism-ring form of `pow_asHom_eq_zero_of_symmetrizer_eq_zero`. -/
theorem pow_eq_zero_of_symmetrizer_eq_zero {X : C} {d : ℕ}
    (hsym : symmetrizer X (d + 1) = 0) {u : X ⟶ X}
    (hu : u ∈ (negligibleIdeal C).hom X X) : End.of u ^ d = 0 :=
  End.ext (pow_asHom_eq_zero_of_symmetrizer_eq_zero hsym hu)
end RightPartialTrace
section ConcreteWitnesses
/-- `ModuleCat.{0} ℚ` is a nontrivial category (`0 ≠ 𝟙_ (ModuleCat.{0} ℚ)`). -/
scoped instance instNontrivialModuleCatRat : Nontrivial (ModuleCat.{0} ℚ) :=
  ⟨ModuleCat.of ℚ PUnit.{1}, 𝟙_ (ModuleCat.{0} ℚ), fun h ↦ one_ne_zero (α := ℚ) <|
    congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) ↦ f.hom (1 : ℚ))
      ((h ▸ ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit.{1})).eq_of_src
        (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) 0)⟩

private def pureTensorMod {M : Type} [AddCommGroup M] [Module ℚ M] :
    ∀ (n : ℕ), (Fin n → M) → (tensorPow (ModuleCat.of ℚ M) n : ModuleCat.{0} ℚ)
  | 0, _ => (1 : ℚ) | n + 1, v => v 0 ⊗ₜ[ℚ] pureTensorMod n (fun i ↦ v i.succ)

private noncomputable def evalTensorMod {M : Type} [AddCommGroup M] [Module ℚ M] :
    ∀ (n : ℕ), (Fin n → (M →ₗ[ℚ] ℚ)) → ((tensorPow (ModuleCat.of ℚ M) n : ModuleCat.{0} ℚ) →ₗ[ℚ] ℚ)
  | 0, _ => LinearMap.id
  | n + 1, φ => TensorProduct.lift ((φ 0).smulRight (evalTensorMod n (fun i ↦ φ i.succ)))

private theorem evalTensorMod_pureTensorMod {M : Type} [AddCommGroup M] [Module ℚ M] :
    ∀ (n : ℕ) (φ : Fin n → (M →ₗ[ℚ] ℚ)) (v : Fin n → M),
      evalTensorMod n φ (pureTensorMod n v) = ∏ i : Fin n, φ i (v i)
  | 0, _, _ => by simp [evalTensorMod, pureTensorMod]
  | n + 1, φ, v => by rw [evalTensorMod, pureTensorMod, TensorProduct.lift.tmul,
      LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, evalTensorMod_pureTensorMod n,
      Fin.prod_univ_succ]

private theorem adjBraidingSwapHom_pureTensorMod {M : Type} [AddCommGroup M] [Module ℚ M] :
    ∀ (n : ℕ) (i : Fin (n - 1)) (v : Fin n → M),
      (adjBraidingSwapHom (ModuleCat.of ℚ M) n i).hom (pureTensorMod n v) =
        pureTensorMod n (v ∘ transposition i)
  | 0, i, _ => i.elim0 | 1, i, _ => i.elim0 | m + 2, i, v => Fin.cases
      (by rw [adjBraidingSwapHom_zero, ModuleCat.hom_comp, ModuleCat.hom_comp,
            LinearMap.comp_apply, LinearMap.comp_apply]; dsimp only [pureTensorMod, Function.comp]
          rw [show transposition (n := m + 2) (0 : Fin (m + 1)) = Equiv.swap 0 (Fin.succ 0) by
            rw [transposition_eq_swap_castSucc_succ]; rfl, Equiv.swap_apply_left,
            Equiv.swap_apply_right, show (fun k : Fin m ↦
              v (Equiv.swap (0 : Fin (m + 2)) (Fin.succ 0) k.succ.succ)) =
              (fun k : Fin m ↦ v k.succ.succ) from funext fun k ↦
                congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
                  ((Fin.succ_injective _).ne (Fin.succ_ne_zero k)))]; rfl)
      (fun j ↦ by rw [adjBraidingSwapHom_succ, ← permShiftSucc_transposition]
                  change v 0 ⊗ₜ[ℚ] (adjBraidingSwapHom (ModuleCat.of ℚ M) (m + 1) j).hom
                      (pureTensorMod (m + 1) (fun k ↦ v k.succ)) =
                    v (permShiftSucc (transposition (n := m + 1) j) 0) ⊗ₜ[ℚ] pureTensorMod (m + 1)
                      (fun k ↦ v (permShiftSucc (transposition (n := m + 1) j) k.succ))
                  rw [adjBraidingSwapHom_pureTensorMod (m + 1) j (fun k ↦ v k.succ)]; simp; rfl) i

private theorem tensorPowPerm_pureTensorMod {M : Type} [AddCommGroup M] [Module ℚ M]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → M) :
    (tensorPowPerm (ModuleCat.of ℚ M) n σ).hom (pureTensorMod n v) = pureTensorMod n (v ∘ ⇑(σ⁻¹)) :=
  (permCoxeterSystem n).simple_induction (p := fun σ ↦ ∀ w : Fin n → M,
    (tensorPowPerm (ModuleCat.of ℚ M) n σ).hom (pureTensorMod n w) = pureTensorMod n (w ∘ ⇑(σ⁻¹)))
    σ (fun i w ↦ by rw [permCoxeterSystem_simple, tensorPowPerm_transposition,
      inv_eq_of_mul_eq_one_right (transposition_mul_self i)]
                    exact adjBraidingSwapHom_pureTensorMod n i w)
    (fun _ ↦ by rw [tensorPowPerm_one, inv_one]; rfl) (fun _ _ h₁ h₂ _ ↦ by
      rw [tensorPowPerm_mul, ModuleCat.hom_comp, LinearMap.comp_apply, h₂, h₁, mul_inv_rev,
        Equiv.Perm.coe_mul, Function.comp_assoc]) v

/-- In `ModuleCat.{0} ℚ`, any nontrivial `ℚ`-vector space `M` has `symmetrizer ≠ 0` in all `n`. -/
theorem symmetrizer_moduleCatRat_ne_zero_of_nontrivial {M : Type} [AddCommGroup M] [Module ℚ M]
    [Nontrivial M] (n : ℕ) : symmetrizer (ModuleCat.of ℚ M) n ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hv; intro hzero
  have heval := congrArg (fun f : tensorPow (ModuleCat.of ℚ M) n ⟶ tensorPow (ModuleCat.of ℚ M) n ↦
      evalTensorMod n (fun _ ↦ φ) (f.hom (pureTensorMod n (fun _ ↦ v)))) hzero
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at heval
  rw [symmetrizer_def, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul,
    ModuleCat.hom_sum, LinearMap.sum_apply, map_sum] at heval
  simp only [tensorPowPerm_pureTensorMod, evalTensorMod_pureTensorMod, Function.comp_def, hφ,
    Finset.prod_const_one, Finset.sum_const, Finset.card_univ, inv_factorial_smul_card_perm]
    at heval; exact one_ne_zero heval

/-- On `FGModuleCat.{0} ℚ`, the unit object `ℚ` is evenly and not oddly finite-dimensional. -/
theorem isEvenlyFiniteDim_and_not_isOddlyFiniteDim_fgModuleCatRat_unit :
    IsEvenlyFiniteDim (𝟙_ (FGModuleCat.{0} ℚ)) ∧ ¬ IsOddlyFiniteDim (𝟙_ (FGModuleCat.{0} ℚ)) := by
  refine ⟨isEvenlyFiniteDim_tensorUnit, fun ⟨d, hd⟩ ↦ ?_⟩; rw [symmetrizer_tensorUnit] at hd
  let U : FGModuleCat.{0} ℚ := 𝟙_ (FGModuleCat.{0} ℚ)
  have htr := congrArg (fun (f : tensorPow U (d + 1) ⟶ tensorPow U (d + 1)) ↦
    (trace f).hom.hom (1 : ℚ)) hd
  have hqd : ∀ k : ℕ, quantumDim (tensorPow U k) = 𝟙 U := fun k ↦ by induction k with
    | zero => exact quantumDim_unit
    | succ k ih => rw [tensorPow_succ, quantumDim_tensor, quantumDim_unit, Category.id_comp, ih]
  rw [trace_id, trace_zero, hqd] at htr; exact one_ne_zero (α := ℚ) htr

/-- On `ModuleCat.{0} ℚ`, `ℕ →₀ ℚ` has `antisymmetrizer ≠ 0` in every degree `n`. -/
theorem antisymmetrizer_finsupp_nat_rat_ne_zero (n : ℕ) :
    antisymmetrizer (ModuleCat.of ℚ (ℕ →₀ ℚ)) n ≠ 0 := by
  intro hzero; let v : Fin n → (ℕ →₀ ℚ) := fun i ↦ Finsupp.single (i : ℕ) 1
  let φ : Fin n → ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) := fun i ↦ Finsupp.lapply (i : ℕ)
  have heval := congrArg (fun f : tensorPow (ModuleCat.of ℚ (ℕ →₀ ℚ)) n ⟶
      tensorPow (ModuleCat.of ℚ (ℕ →₀ ℚ)) n ↦ evalTensorMod n φ (f.hom (pureTensorMod n v))) hzero
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at heval
  rw [antisymmetrizer_def, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul,
    ModuleCat.hom_sum, LinearMap.sum_apply, map_sum] at heval
  have hterm : ∀ σ : Equiv.Perm (Fin n), evalTensorMod n φ
      (((Equiv.Perm.sign σ : ℤ) • tensorPowPerm (ModuleCat.of ℚ (ℕ →₀ ℚ)) n σ).hom
        (pureTensorMod n v)) = if σ = 1 then 1 else 0 := fun σ ↦ by
    rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, tensorPowPerm_pureTensorMod,
      evalTensorMod_pureTensorMod]; by_cases hσ : σ = 1
    · subst hσ; simp [v, φ]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hσ h).elim]; obtain ⟨i, hi⟩ : ∃ i : Fin n, σ⁻¹ i ≠ i := by
        by_contra hall; push Not at hall; exact hσ (inv_eq_one.mp (Equiv.ext hall))
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (Finsupp.single_eq_of_ne (a := ((σ⁻¹ i : Fin n) : ℕ)) (a' := (i : ℕ))
          (Ne.symm fun hv ↦ hi (Fin.ext hv))), smul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul, mul_one,
    inv_eq_zero] at heval; exact Nat.cast_ne_zero.mpr n.factorial_ne_zero heval

/-- Positive and negative `[Nontrivial]` witnesses for `IsEvenlyFiniteDim` in `ModuleCat.{0} ℚ`. -/
theorem exists_isEvenlyFiniteDim_and_not_moduleCatRat :
    (∃ X : ModuleCat.{0} ℚ, IsEvenlyFiniteDim X) ∧ (∃ X : ModuleCat.{0} ℚ, ¬ IsEvenlyFiniteDim X) :=
  ⟨⟨𝟙_ (ModuleCat.{0} ℚ), isEvenlyFiniteDim_tensorUnit⟩,
   ⟨ModuleCat.of ℚ (ℕ →₀ ℚ), fun ⟨d, hd⟩ ↦ antisymmetrizer_finsupp_nat_rat_ne_zero (d + 1) hd⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsOddlyFiniteDim` in `ModuleCat.{0} ℚ`. -/
theorem exists_isOddlyFiniteDim_and_not_moduleCatRat :
    (∃ X : ModuleCat.{0} ℚ, IsOddlyFiniteDim X) ∧ (∃ X : ModuleCat.{0} ℚ, ¬ IsOddlyFiniteDim X) :=
  ⟨⟨0, isOddlyFiniteDim_of_isZero (Limits.isZero_zero (ModuleCat.{0} ℚ))⟩,
   ⟨ModuleCat.of ℚ ℚ, fun ⟨d, hd⟩ ↦ symmetrizer_moduleCatRat_ne_zero_of_nontrivial (d + 1) hd⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsKimuraFiniteDim` in `ModuleCat.{0} ℚ`. -/
theorem exists_isKimuraFiniteDim_and_not_moduleCatRat :
    (∃ X : ModuleCat.{0} ℚ, IsKimuraFiniteDim X) ∧
      (∃ X : ModuleCat.{0} ℚ, ¬ IsKimuraFiniteDim X) := by
  refine ⟨⟨𝟙_ (ModuleCat.{0} ℚ), isEvenlyFiniteDim_tensorUnit.isKimuraFiniteDim⟩,
    ⟨ModuleCat.of ℚ (ℕ →₀ ℚ), fun ⟨Xpos, Xneg, hpos, ⟨d, hd⟩, ⟨e⟩⟩ ↦ ?_⟩⟩
  have hsub : Subsingleton Xneg := by
    by_contra hns; rw [not_subsingleton_iff_nontrivial] at hns
    exact symmetrizer_moduleCatRat_ne_zero_of_nontrivial (M := Xneg) (d + 1) hd
  have htot : (biprod.fst : Xpos ⊞ Xneg ⟶ Xpos) ≫ biprod.inl = 𝟙 (Xpos ⊞ Xneg) :=
    (biprodRightZeroIso Xpos (ModuleCat.isZero_of_subsingleton Xneg)).inv_hom_id
  obtain ⟨d', hd'⟩ := Retract.isEvenlyFiniteDim ⟨e.hom ≫ biprod.fst, biprod.inl ≫ e.inv, by
    rw [Category.assoc, ← Category.assoc biprod.fst, htot, Category.id_comp, e.hom_inv_id]⟩ hpos
  exact antisymmetrizer_finsupp_nat_rat_ne_zero (d' + 1) hd'
end ConcreteWitnesses
end TauCeti
end
