module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

/-!
# Additive Group Orthomorphisms, Multi-Transversal Prolongation, and Binary-Prime Templates

This module constructs the prolonged abelian-group template Latin squares underlying sparse
restricted completion on arbitrary large finite orders:

1. **Additive group orthomorphisms (`LatinSquare.IsAddOrthomorphism`)**: permutations `φ : G → G`
   of an additive group `G` for which `g ↦ g + φ g` is also bijective, closed under direct products
   and `AddEquiv` conjugation, instantiated by `id : ZMod m → ZMod m` for odd `m` and inductively on
   elementary abelian `2`-groups `Fin D → ZMod 2` for all `D ≥ 2`.
2. **Multi-transversal prolongation (`LatinSquare.prolongTransversalSet`,
   `LatinSquare.prolongAddLatinSquare`)**: given `hφ : IsAddOrthomorphism φ` on `G`, an injective
   shift family `b : Fin t → G`, and a corner square `K : LatinSquare (Fin t)`, replacing the `t`
   pairwise disjoint transversals `{(r, φ r + b l)}` of `LatinSquare.add G` with border symbols
   `Sum.inr l`, projecting displaced symbols to the right and bottom borders, and placing `K` on the
   `Fin t × Fin t` corner yields a bundled `LatinSquare (G ⊕ Fin t)`.
3. **Coset-balanced shifts, uniform second-coordinate projection, and binary-prime decomposition
   (`LatinSquare.cosetBalancedShift`, `LatinSquare.cosetShiftSndSet`,
   `LatinSquare.exists_binaryPrime_order_decomp`)**: cycling `t` shifts evenly across `ZMod m`
   confines all shift second coordinates to a subset `cosetShiftSndSet` of cardinality at most
   `t / m + 1` uniformly across all `ZMod m`-cosets, and decomposing every `n ≥ 262144` as
   `m * 2 ^ D + t` with `m = 1` or an odd prime `m ∈ [521, 1021]` guarantees
   `24 * (t / m + 1) ≤ 2 ^ D`.

## Main declarations

- `LatinSquare.IsAddOrthomorphism`, `LatinSquare.IsAddOrthomorphism.prodMap`,
  `LatinSquare.IsAddOrthomorphism.conj_addEquiv`, `LatinSquare.isAddOrthomorphism_id_zmod`,
  `LatinSquare.exists_isAddOrthomorphism_elemAbelianTwo`,
  `LatinSquare.exists_isAddOrthomorphism_zmod_prod_elemAbelianTwo`.
- `LatinSquare.finCanonicalLatinSquare`, `LatinSquare.prolongTransversalSet`,
  `LatinSquare.prolongAddLatinSquare`, `LatinSquare.prolongAddLatinSquare_inl_inl_of_not_mem`,
  `LatinSquare.prolongAddLatinSquare_inl_inl_transversal`,
  `LatinSquare.prolongAddLatinSquare_inl_inr`,
  `LatinSquare.prolongAddLatinSquare_inr_inl_transversal`,
  `LatinSquare.prolongAddLatinSquare_inr_inr`.
- `LatinSquare.cosetBalancedShift`, `LatinSquare.cosetShiftSndSet`,
  `LatinSquare.injective_cosetBalancedShift`, `LatinSquare.card_cosetShiftSndSet_le`,
  `LatinSquare.not_mem_prolongTransversalSet_of_sub_notMem`,
  `LatinSquare.card_prolongTransversal_coset_row_le`,
  `LatinSquare.card_prolongTransversal_coset_col_le`,
  `LatinSquare.exists_binaryPrime_order_decomp`.
-/

public section

namespace LatinSquare

/-! ### Additive group orthomorphisms and elementary abelian `2`-group constructions -/

section Orthomorphism

/-- A map `φ : G → G` on an additive group `G` is an additive orthomorphism (equivalent up to sign
to a complete mapping) when both `φ` and `g ↦ g + φ g` are bijections on `G`. -/
@[expose]
def IsAddOrthomorphism {G : Type*} [AddGroup G] (φ : G → G) : Prop :=
  Function.Bijective φ ∧ Function.Bijective (fun g ↦ g + φ g)

/-- Definitional unfolding of `LatinSquare.IsAddOrthomorphism`. -/
lemma isAddOrthomorphism_def {G : Type*} [AddGroup G] (φ : G → G) :
    IsAddOrthomorphism φ = (Function.Bijective φ ∧ Function.Bijective (fun g ↦ g + φ g)) := rfl

@[simp, grind =]
lemma isAddOrthomorphism_iff {G : Type*} [AddGroup G] {φ : G → G} :
    IsAddOrthomorphism φ ↔ Function.Bijective φ ∧ Function.Bijective (fun g ↦ g + φ g) := Iff.rfl

/-- An additive orthomorphism is bijective. -/
theorem IsAddOrthomorphism.bijective {G : Type*} [AddGroup G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) : Function.Bijective φ :=
  hφ.1

/-- For an additive orthomorphism `φ`, the map `g ↦ g + φ g` is bijective. -/
theorem IsAddOrthomorphism.add_bijective {G : Type*} [AddGroup G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) : Function.Bijective (fun g ↦ g + φ g) :=
  hφ.2

/-- Componentwise product of two additive orthomorphisms is an additive orthomorphism. -/
theorem IsAddOrthomorphism.prodMap {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {φ₁ : G₁ → G₁} {φ₂ : G₂ → G₂} (h₁ : IsAddOrthomorphism φ₁) (h₂ : IsAddOrthomorphism φ₂) :
    IsAddOrthomorphism (Prod.map φ₁ φ₂) :=
  ⟨h₁.1.prodMap h₂.1, h₁.2.prodMap h₂.2⟩

/-- Conjugating an additive orthomorphism across an additive equivalence `e : G₁ ≃+ G₂` yields an
additive orthomorphism on `G₂`. -/
theorem IsAddOrthomorphism.conj_addEquiv {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (e : G₁ ≃+ G₂) {φ : G₁ → G₁} (hφ : IsAddOrthomorphism φ) :
    IsAddOrthomorphism (fun x ↦ e (φ (e.symm x))) := by
  refine ⟨e.bijective.comp (hφ.1.comp e.symm.bijective), ?_⟩
  have hfun : (fun x : G₂ ↦ x + e (φ (e.symm x))) =
      fun x : G₂ ↦ e (e.symm x + φ (e.symm x)) := by
    ext x
    rw [map_add, e.apply_symm_apply]
  rw [hfun]
  exact e.bijective.comp (hφ.2.comp e.symm.bijective)

/-- For every odd natural number `m`, the identity map `id : ZMod m → ZMod m` is an additive
orthomorphism. -/
theorem isAddOrthomorphism_id_zmod {m : ℕ} (hm : Odd m) :
    IsAddOrthomorphism (id : ZMod m → ZMod m) := by
  rcases hm with ⟨q, rfl⟩
  refine ⟨Function.bijective_id, Function.bijective_iff_has_inverse.mpr ?_⟩
  let c : ZMod (2 * q + 1) := ((q + 1 : ℕ) : ZMod (2 * q + 1))
  have hc2 : c * 2 = 1 := by
    have h1 : (((2 * q + 1) + 1 : ℕ) : ZMod (2 * q + 1)) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have h2 : (2 * q + 1) + 1 = (q + 1) * 2 := by omega
    rw [h2, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1
  refine ⟨fun y ↦ c * y, fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only [id]
    rw [← two_mul, ← mul_assoc, hc2, one_mul]
  · dsimp only [id]
    rw [← two_mul, ← mul_assoc, mul_comm 2 c, hc2, one_mul]

private lemma zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private def orthoFinTwo (v : Fin 2 → ZMod 2) : Fin 2 → ZMod 2
  | ⟨0, _⟩ => v 1
  | ⟨1, _⟩ => v 0 + v 1

private lemma isAddOrthomorphism_orthoFinTwo : IsAddOrthomorphism orthoFinTwo := by
  refine ⟨Function.bijective_iff_has_inverse.mpr
      ⟨fun w i ↦ match i with
        | ⟨0, _⟩ => w 0 + w 1
        | ⟨1, _⟩ => w 0, fun v ↦ ?_, fun w ↦ ?_⟩,
    Function.bijective_iff_has_inverse.mpr
      ⟨fun w i ↦ match i with
        | ⟨0, _⟩ => w 1
        | ⟨1, _⟩ => w 0 + w 1, fun v ↦ ?_, fun w ↦ ?_⟩⟩
  · ext ⟨i, hi⟩
    match i with
    | 0 =>
      change v 1 + (v 0 + v 1) = v 0
      rw [add_comm (v 0) (v 1), ← add_assoc, zmodTwo_add_self, zero_add]
    | 1 => rfl
    | _ + 2 => omega
  · ext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 =>
      change (w 0 + w 1) + w 0 = w 1
      rw [add_comm (w 0) (w 1), add_assoc, zmodTwo_add_self, add_zero]
    | _ + 2 => omega
  · ext ⟨i, hi⟩
    have h1 : v 1 + (v 0 + v 1) = v 0 := by
      rw [add_comm (v 0) (v 1), ← add_assoc, zmodTwo_add_self, zero_add]
    match i with
    | 0 => exact h1
    | 1 =>
      change (v 0 + v 1) + (v 1 + (v 0 + v 1)) = v 1
      rw [h1, add_comm (v 0) (v 1), add_assoc, zmodTwo_add_self, add_zero]
    | _ + 2 => omega
  · ext ⟨i, hi⟩
    have h0 : w 1 + (w 0 + w 1) = w 0 := by
      rw [add_comm (w 0) (w 1), ← add_assoc, zmodTwo_add_self, zero_add]
    match i with
    | 0 => exact h0
    | 1 =>
      change (w 0 + w 1) + (w 1 + (w 0 + w 1)) = w 1
      rw [h0, add_comm (w 0) (w 1), add_assoc, zmodTwo_add_self, add_zero]
    | _ + 2 => omega

private def orthoFinThree (v : Fin 3 → ZMod 2) : Fin 3 → ZMod 2
  | ⟨0, _⟩ => v 1
  | ⟨1, _⟩ => v 2
  | ⟨2, _⟩ => v 0 + v 2

private lemma isAddOrthomorphism_orthoFinThree : IsAddOrthomorphism orthoFinThree := by
  refine ⟨Function.bijective_iff_has_inverse.mpr
      ⟨fun w i ↦ match i with
        | ⟨0, _⟩ => w 1 + w 2
        | ⟨1, _⟩ => w 0
        | ⟨2, _⟩ => w 1, fun v ↦ ?_, fun w ↦ ?_⟩,
    Function.bijective_iff_has_inverse.mpr
      ⟨fun w i ↦ match i with
        | ⟨0, _⟩ => w 2
        | ⟨1, _⟩ => w 0 + w 2
        | ⟨2, _⟩ => w 1 + (w 0 + w 2), fun v ↦ ?_, fun w ↦ ?_⟩⟩
  · ext ⟨i, hi⟩
    match i with
    | 0 =>
      change v 2 + (v 0 + v 2) = v 0
      rw [add_comm (v 0) (v 2), ← add_assoc, zmodTwo_add_self, zero_add]
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega
  · ext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      change (w 1 + w 2) + w 1 = w 2
      rw [add_comm (w 1) (w 2), add_assoc, zmodTwo_add_self, add_zero]
    | _ + 3 => omega
  · ext ⟨i, hi⟩
    have h2 : v 2 + (v 0 + v 2) = v 0 := by
      rw [add_comm (v 0) (v 2), ← add_assoc, zmodTwo_add_self, zero_add]
    match i with
    | 0 => exact h2
    | 1 =>
      change (v 0 + v 1) + (v 2 + (v 0 + v 2)) = v 1
      rw [h2, add_comm (v 0) (v 1), add_assoc, zmodTwo_add_self, add_zero]
    | 2 =>
      change (v 1 + v 2) + ((v 0 + v 1) + (v 2 + (v 0 + v 2))) = v 2
      have h1 : (v 0 + v 1) + (v 2 + (v 0 + v 2)) = v 1 := by
        rw [h2, add_comm (v 0) (v 1), add_assoc, zmodTwo_add_self, add_zero]
      rw [h1, add_comm (v 1) (v 2), add_assoc, zmodTwo_add_self, add_zero]
    | _ + 3 => omega
  · ext ⟨i, hi⟩
    match i with
    | 0 =>
      change w 2 + (w 0 + w 2) = w 0
      rw [add_comm (w 0) (w 2), ← add_assoc, zmodTwo_add_self, zero_add]
    | 1 =>
      change (w 0 + w 2) + (w 1 + (w 0 + w 2)) = w 1
      rw [add_comm (w 1) (w 0 + w 2), ← add_assoc, zmodTwo_add_self, zero_add]
    | 2 =>
      change (w 1 + (w 0 + w 2)) + (w 2 + (w 1 + (w 0 + w 2))) = w 2
      rw [add_comm (w 2) (w 1 + (w 0 + w 2)), ← add_assoc, zmodTwo_add_self, zero_add]
    | _ + 3 => omega

private def splitFinAddEquiv (D : ℕ) :
    ((Fin D → ZMod 2) × (Fin 2 → ZMod 2)) ≃+ (Fin (D + 2) → ZMod 2) where
  toFun p := Fin.addCases p.1 p.2
  invFun v := (fun i ↦ v (Fin.castAdd 2 i), fun j ↦ v (Fin.natAdd D j))
  left_inv p := by
    ext i <;> simp
  right_inv v := by
    ext i
    exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  map_add' p q := by
    ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp

/-- Every elementary abelian `2`-group `Fin D → ZMod 2` of rank `D ≥ 2` admits an additive
orthomorphism. -/
theorem exists_isAddOrthomorphism_elemAbelianTwo :
    ∀ {D : ℕ}, 2 ≤ D → ∃ φ : (Fin D → ZMod 2) → (Fin D → ZMod 2), IsAddOrthomorphism φ
  | 0, hD | 1, hD => by omega
  | 2, _ => ⟨orthoFinTwo, isAddOrthomorphism_orthoFinTwo⟩
  | 3, _ => ⟨orthoFinThree, isAddOrthomorphism_orthoFinThree⟩
  | D + 4, _ => by
    obtain ⟨φD, hφD⟩ := exists_isAddOrthomorphism_elemAbelianTwo (D := D + 2) (by omega)
    exact ⟨_, (hφD.prodMap isAddOrthomorphism_orthoFinTwo).conj_addEquiv (splitFinAddEquiv (D + 2))⟩

/-- For every odd `m : ℕ` and every `D ≥ 2`, the product group `ZMod m × (Fin D → ZMod 2)` admits
an additive orthomorphism of product form `Prod.map id φ₂`. -/
theorem exists_isAddOrthomorphism_zmod_prod_elemAbelianTwo {m D : ℕ} (hm : Odd m) (hD : 2 ≤ D) :
    ∃ φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2),
      IsAddOrthomorphism φ₂ ∧ IsAddOrthomorphism (Prod.map (id : ZMod m → ZMod m) φ₂) := by
  obtain ⟨φ₂, hφ₂⟩ := exists_isAddOrthomorphism_elemAbelianTwo hD
  exact ⟨φ₂, hφ₂, (isAddOrthomorphism_id_zmod hm).prodMap hφ₂⟩

end Orthomorphism

/-! ### Multi-transversal prolongation of `LatinSquare.add G` -/

section Prolongation

/-- Canonical Latin square on `Fin t` for every `t : ℕ` (empty on `Fin 0`, cyclic addition on
`Fin (t + 1)`). -/
def finCanonicalLatinSquare : (t : ℕ) → LatinSquare (Fin t)
  | 0 => ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | t + 1 => LatinSquare.add (Fin (t + 1))

/-- Set of transversal cells `{(r, c) : G × G | ∃ l : Fin t, c = φ r + b l}` selected for
prolongation. -/
@[expose]
def prolongTransversalSet {G : Type*} [AddGroup G] (φ : G → G) {t : ℕ} (b : Fin t → G) :
    Set (G × G) :=
  {rc | ∃ l : Fin t, rc.2 = φ rc.1 + b l}

/-- Definitional unfolding of `LatinSquare.prolongTransversalSet`. -/
lemma prolongTransversalSet_def {G : Type*} [AddGroup G] (φ : G → G) {t : ℕ} (b : Fin t → G) :
    prolongTransversalSet φ b = {rc | ∃ l : Fin t, rc.2 = φ rc.1 + b l} := rfl

@[simp, grind =]
lemma mem_prolongTransversalSet_iff {G : Type*} [AddGroup G] {φ : G → G} {t : ℕ} {b : Fin t → G}
    {rc : G × G} :
    rc ∈ prolongTransversalSet φ b ↔ ∃ l : Fin t, rc.2 = φ rc.1 + b l := Iff.rfl

private noncomputable def prolongFun {G : Type*} [AddCommGroup G] [DecidableEq G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) {t : ℕ} (b : Fin t → G) (K : LatinSquare (Fin t)) :
    G ⊕ Fin t → G ⊕ Fin t → G ⊕ Fin t
  | Sum.inl r, Sum.inl c =>
    if h : ∃ l : Fin t, c = φ r + b l then Sum.inr h.choose else Sum.inl (r + c)
  | Sum.inl r, Sum.inr l => Sum.inl (r + (φ r + b l))
  | Sum.inr l, Sum.inl c => Sum.inl ((Equiv.ofBijective φ hφ.1).symm (c - b l) + c)
  | Sum.inr l₁, Sum.inr l₂ => Sum.inr (K l₁ l₂)

private lemma prolongFun_row_bijective {G : Type*} [AddCommGroup G] [DecidableEq G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) (x : G ⊕ Fin t) :
    Function.Bijective (prolongFun hφ b K x) := by
  let φe : G ≃ G := Equiv.ofBijective φ hφ.1
  let ψe : G ≃ G := Equiv.ofBijective (fun g ↦ g + φ g) hφ.2
  cases x with
  | inl r =>
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun z ↦ ?_⟩
    · cases y₁ with
      | inl c₁ =>
        cases y₂ with
        | inl c₂ =>
          dsimp only [prolongFun] at heq
          split_ifs at heq with h₁ h₂
          · have hl : h₁.choose = h₂.choose := Sum.inr.inj heq
            exact congrArg Sum.inl (h₁.choose_spec.trans (hl ▸ h₂.choose_spec.symm))
          · exact congrArg Sum.inl (add_left_cancel (Sum.inl.inj heq))
        | inr l₂ =>
          dsimp only [prolongFun] at heq
          split_ifs at heq with h₁
          exfalso
          exact h₁ ⟨l₂, add_left_cancel (Sum.inl.inj heq)⟩
      | inr l₁ =>
        cases y₂ with
        | inl c₂ =>
          dsimp only [prolongFun] at heq
          split_ifs at heq with h₂
          exfalso
          exact h₂ ⟨l₁, (add_left_cancel (Sum.inl.inj heq)).symm⟩
        | inr l₂ =>
          dsimp only [prolongFun] at heq
          exact congrArg Sum.inr (hb (add_left_cancel (add_left_cancel (Sum.inl.inj heq))))
    · cases z with
      | inl s =>
        by_cases h : ∃ l : Fin t, s - r = φ r + b l
        · rcases h with ⟨l, hl⟩
          refine ⟨Sum.inr l, ?_⟩
          dsimp only [prolongFun]
          rw [← hl, add_sub_cancel]
        · refine ⟨Sum.inl (s - r), ?_⟩
          dsimp only [prolongFun]
          simp only [h, ↓reduceDIte, add_sub_cancel]
      | inr l =>
        refine ⟨Sum.inl (φ r + b l), ?_⟩
        dsimp only [prolongFun]
        have hex : ∃ l' : Fin t, φ r + b l = φ r + b l' := ⟨l, rfl⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg Sum.inr (hb (add_left_cancel hex.choose_spec.symm))
  | inr l₁ =>
    have hG : Function.Bijective (fun c : G ↦ φe.symm (c - b l₁) + c) := by
      have hfun : (fun c : G ↦ φe.symm (c - b l₁) + c) =
          fun c : G ↦ ψe (φe.symm (c - b l₁)) + b l₁ := by
        ext c
        have hc : φ (φe.symm (c - b l₁)) = c - b l₁ := φe.apply_symm_apply (c - b l₁)
        change φe.symm (c - b l₁) + c = (φe.symm (c - b l₁) + φ (φe.symm (c - b l₁))) + b l₁
        rw [hc, add_assoc, sub_add_cancel]
      rw [hfun]
      exact (Equiv.addRight (b l₁)).bijective.comp
        (ψe.bijective.comp (φe.symm.bijective.comp (Equiv.subRight (b l₁)).bijective))
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun z ↦ ?_⟩
    · cases y₁ <;> cases y₂ <;> dsimp only [prolongFun] at heq
      · exact congrArg Sum.inl (hG.injective (Sum.inl.inj heq))
      · exact (Sum.inl_ne_inr heq).elim
      · exact (Sum.inr_ne_inl heq).elim
      · exact congrArg Sum.inr ((K.row_bijective l₁).injective (Sum.inr.inj heq))
    · cases z with
      | inl s =>
        obtain ⟨c, hc⟩ := hG.surjective s
        exact ⟨Sum.inl c, congrArg Sum.inl hc⟩
      | inr l' =>
        obtain ⟨l₂, hl₂⟩ := (K.row_bijective l₁).surjective l'
        exact ⟨Sum.inr l₂, congrArg Sum.inr hl₂⟩

private lemma prolongFun_col_bijective {G : Type*} [AddCommGroup G] [DecidableEq G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) (y : G ⊕ Fin t) :
    Function.Bijective (fun x ↦ prolongFun hφ b K x y) := by
  let φe : G ≃ G := Equiv.ofBijective φ hφ.1
  let ψe : G ≃ G := Equiv.ofBijective (fun g ↦ g + φ g) hφ.2
  cases y with
  | inl c =>
    refine ⟨fun x₁ x₂ heq ↦ ?_, fun z ↦ ?_⟩
    · cases x₁ with
      | inl r₁ =>
        cases x₂ with
        | inl r₂ =>
          dsimp only [prolongFun] at heq
          split_ifs at heq with h₁ h₂
          · have heql : h₁.choose = h₂.choose := Sum.inr.inj heq
            have hφeq : φ r₁ = φ r₂ := add_right_cancel
              (h₁.choose_spec.symm.trans (heql ▸ h₂.choose_spec))
            exact congrArg Sum.inl (hφ.1.injective hφeq)
          · exact congrArg Sum.inl (add_right_cancel (Sum.inl.inj heq))
        | inr l₂ =>
          dsimp only [prolongFun] at heq
          split_ifs at heq with h₁
          exfalso
          have hr : r₁ = φe.symm (c - b l₂) := add_right_cancel (Sum.inl.inj heq)
          have hc : c = φ r₁ + b l₂ := by
            rw [hr]
            have happ : φ (φe.symm (c - b l₂)) = c - b l₂ := φe.apply_symm_apply _
            rw [happ, sub_add_cancel]
          exact h₁ ⟨l₂, hc⟩
      | inr l₁ =>
        cases x₂ with
        | inl r₂ =>
          dsimp only [prolongFun] at heq
          split_ifs at heq with h₂
          exfalso
          have hr : φe.symm (c - b l₁) = r₂ := add_right_cancel (Sum.inl.inj heq)
          have hc : c = φ r₂ + b l₁ := by
            rw [← hr]
            have happ : φ (φe.symm (c - b l₁)) = c - b l₁ := φe.apply_symm_apply _
            rw [happ, sub_add_cancel]
          exact h₂ ⟨l₁, hc⟩
        | inr l₂ =>
          dsimp only [prolongFun] at heq
          have hsym := add_right_cancel (Sum.inl.inj heq)
          have hsub := φe.symm.injective hsym
          have hbl : b l₁ = b l₂ := by
            rw [← sub_sub_self c (b l₁), hsub, sub_sub_self]
          exact congrArg Sum.inr (hb hbl)
    · cases z with
      | inl s =>
        by_cases h : ∃ l : Fin t, c = φ (s - c) + b l
        · rcases h with ⟨l, hl⟩
          refine ⟨Sum.inr l, ?_⟩
          dsimp only [prolongFun]
          have hsym : φe.symm (c - b l) = s - c := by
            apply φe.injective
            have happ : φ (φe.symm (c - b l)) = c - b l := φe.apply_symm_apply (c - b l)
            have hcsub : c - b l = φ (s - c) := sub_eq_of_eq_add hl
            change φ (φe.symm (c - b l)) = φ (s - c)
            rw [happ, hcsub]
          change Sum.inl (φe.symm (c - b l) + c) = Sum.inl s
          rw [hsym, sub_add_cancel]
        · refine ⟨Sum.inl (s - c), ?_⟩
          dsimp only [prolongFun]
          simp only [h, ↓reduceDIte, sub_add_cancel]
      | inr l =>
        let r := φe.symm (c - b l)
        have hc : c = φ r + b l := by
          have happ : φ r = c - b l := φe.apply_symm_apply (c - b l)
          rw [happ, sub_add_cancel]
        refine ⟨Sum.inl r, ?_⟩
        dsimp only [prolongFun]
        have hex : ∃ l' : Fin t, c = φ r + b l' := ⟨l, hc⟩
        simp only [hex, ↓reduceDIte]
        exact congrArg Sum.inr (hb (add_left_cancel (hex.choose_spec.symm.trans hc)))
  | inr l₂ =>
    have hG : Function.Bijective (fun r : G ↦ r + (φ r + b l₂)) := by
      have hfun : (fun r : G ↦ r + (φ r + b l₂)) = fun r : G ↦ ψe r + b l₂ := by
        ext r; exact (add_assoc r (φ r) (b l₂)).symm
      rw [hfun]
      exact (Equiv.addRight (b l₂)).bijective.comp ψe.bijective
    refine ⟨fun x₁ x₂ heq ↦ ?_, fun z ↦ ?_⟩
    · cases x₁ <;> cases x₂ <;> dsimp only [prolongFun] at heq
      · exact congrArg Sum.inl (hG.injective (Sum.inl.inj heq))
      · exact (Sum.inl_ne_inr heq).elim
      · exact (Sum.inr_ne_inl heq).elim
      · exact congrArg Sum.inr ((K.col_bijective l₂).injective (Sum.inr.inj heq))
    · cases z with
      | inl s =>
        obtain ⟨r, hr⟩ := hG.surjective s
        exact ⟨Sum.inl r, congrArg Sum.inl hr⟩
      | inr l' =>
        obtain ⟨l₁, hl₁⟩ := (K.col_bijective l₂).surjective l'
        exact ⟨Sum.inr l₁, congrArg Sum.inr hl₁⟩

/-- **Multi-Transversal Prolonged Latin Square**: prolonging `LatinSquare.add G` along `t` pairwise
disjoint shift transversals `{(r, φ r + b l)}` (`l : Fin t`) with corner square `K` produces a
bundled `LatinSquare (G ⊕ Fin t)`. -/
noncomputable def prolongAddLatinSquare {G : Type*} [AddCommGroup G] [DecidableEq G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) : LatinSquare (G ⊕ Fin t) where
  toFun := prolongFun hφ b K
  row_bijective := prolongFun_row_bijective hφ hb K
  col_bijective := prolongFun_col_bijective hφ hb K

/-- Outside `prolongTransversalSet φ b`, `prolongAddLatinSquare` evaluates on `G × G` to group
addition `Sum.inl (r + c)`. -/
theorem prolongAddLatinSquare_inl_inl_of_not_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {φ : G → G} (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) {r c : G} (hnot : (r, c) ∉ prolongTransversalSet φ b) :
    prolongAddLatinSquare hφ hb K (Sum.inl r) (Sum.inl c) = Sum.inl (r + c) := by
  change prolongFun hφ b K (Sum.inl r) (Sum.inl c) = Sum.inl (r + c)
  dsimp only [prolongFun]
  have hnot' : ¬ ∃ l : Fin t, c = φ r + b l := hnot
  simp only [hnot', ↓reduceDIte]

/-- On the `l`-th transversal `(r, φ r + b l)`, `prolongAddLatinSquare` evaluates to `Sum.inr l`. -/
@[simp]
theorem prolongAddLatinSquare_inl_inl_transversal {G : Type*} [AddCommGroup G] [DecidableEq G]
    {φ : G → G} (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) (r : G) (l : Fin t) :
    prolongAddLatinSquare hφ hb K (Sum.inl r) (Sum.inl (φ r + b l)) = Sum.inr l := by
  change prolongFun hφ b K (Sum.inl r) (Sum.inl (φ r + b l)) = Sum.inr l
  dsimp only [prolongFun]
  have hex : ∃ l' : Fin t, φ r + b l = φ r + b l' := ⟨l, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg Sum.inr (hb (add_left_cancel hex.choose_spec.symm))

/-- On the right border `(Sum.inl r, Sum.inr l)`, `prolongAddLatinSquare` evaluates to
`Sum.inl (r + (φ r + b l))`. -/
@[simp]
theorem prolongAddLatinSquare_inl_inr {G : Type*} [AddCommGroup G] [DecidableEq G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) (r : G) (l : Fin t) :
    prolongAddLatinSquare hφ hb K (Sum.inl r) (Sum.inr l) = Sum.inl (r + (φ r + b l)) := by
  change prolongFun hφ b K (Sum.inl r) (Sum.inr l) = Sum.inl (r + (φ r + b l))
  rfl

/-- On the bottom border `(Sum.inr l, Sum.inl (φ r + b l))`, `prolongAddLatinSquare` evaluates to
`Sum.inl (r + (φ r + b l))`. -/
@[simp]
theorem prolongAddLatinSquare_inr_inl_transversal {G : Type*} [AddCommGroup G] [DecidableEq G]
    {φ : G → G} (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) (r : G) (l : Fin t) :
    prolongAddLatinSquare hφ hb K (Sum.inr l) (Sum.inl (φ r + b l)) =
      Sum.inl (r + (φ r + b l)) := by
  change Sum.inl ((Equiv.ofBijective φ hφ.1).symm ((φ r + b l) - b l) + (φ r + b l)) =
    Sum.inl (r + (φ r + b l))
  rw [add_sub_cancel_right]
  have hsym : (Equiv.ofBijective φ hφ.1).symm (φ r) = r :=
    (Equiv.ofBijective φ hφ.1).symm_apply_apply r
  rw [hsym]

/-- On the `Fin t × Fin t` corner, `prolongAddLatinSquare` agrees with `Sum.inr (K l₁ l₂)`. -/
@[simp]
theorem prolongAddLatinSquare_inr_inr {G : Type*} [AddCommGroup G] [DecidableEq G] {φ : G → G}
    (hφ : IsAddOrthomorphism φ) {t : ℕ} {b : Fin t → G} (hb : Function.Injective b)
    (K : LatinSquare (Fin t)) (l₁ l₂ : Fin t) :
    prolongAddLatinSquare hφ hb K (Sum.inr l₁) (Sum.inr l₂) = Sum.inr (K l₁ l₂) := by
  change prolongFun hφ b K (Sum.inr l₁) (Sum.inr l₂) = Sum.inr (K l₁ l₂)
  rfl

/-- Every row `r : G` meets `prolongTransversalSet φ b` in at most `t` columns. -/
theorem card_prolongTransversal_row_le {G : Type*} [AddGroup G] [Fintype G]
    (φ : G → G) {t : ℕ} (b : Fin t → G) (r : G)
    [DecidablePred (fun c ↦ (r, c) ∈ prolongTransversalSet φ b)] :
    (Finset.univ.filter (fun c : G ↦ (r, c) ∈ prolongTransversalSet φ b)).card ≤ t := by
  classical
  have hsub : Finset.univ.filter (fun c : G ↦ (r, c) ∈ prolongTransversalSet φ b) ⊆
      Finset.univ.image (fun l : Fin t ↦ φ r + b l) := fun c hc ↦ by
    rcases (Finset.mem_filter.mp hc).2 with ⟨l, hl⟩
    dsimp only at hl
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Every column `c : G` meets `prolongTransversalSet φ b` in at most `t` rows when `φ` is
bijective. -/
theorem card_prolongTransversal_col_le {G : Type*} [AddCommGroup G] [Fintype G]
    {φ : G → G} (hφ : Function.Bijective φ) {t : ℕ} (b : Fin t → G) (c : G)
    [DecidablePred (fun r ↦ (r, c) ∈ prolongTransversalSet φ b)] :
    (Finset.univ.filter (fun r : G ↦ (r, c) ∈ prolongTransversalSet φ b)).card ≤ t := by
  classical
  let φe : G ≃ G := Equiv.ofBijective φ hφ
  have hsub : Finset.univ.filter (fun r : G ↦ (r, c) ∈ prolongTransversalSet φ b) ⊆
      Finset.univ.image (fun l : Fin t ↦ φe.symm (c - b l)) := fun r hr ↦ by
    rcases (Finset.mem_filter.mp hr).2 with ⟨l, hc⟩
    dsimp only at hc
    refine Finset.mem_image.mpr ⟨l, Finset.mem_univ l, ?_⟩
    apply φe.injective
    have happ : φ (φe.symm (c - b l)) = c - b l := φe.apply_symm_apply (c - b l)
    have hcsub : c - b l = φ r := sub_eq_of_eq_add hc
    change φ (φe.symm (c - b l)) = φ r
    rw [happ, hcsub]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end Prolongation

/-! ### Coset-balanced shifts and binary-prime order decomposition -/

section CosetBalancedAndDecomp

/-- Coset-balanced shift `Fin t → ZMod m × (Fin D → ZMod 2)` cycling `l.val % m` across `ZMod m`
and encoding `l.val / m` into `Fin D → ZMod 2` whenever `t ≤ m * 2 ^ D`. -/
noncomputable def cosetBalancedShift (m D : ℕ) {t : ℕ} (ht : t ≤ m * 2 ^ D) :
    Fin t → ZMod m × (Fin D → ZMod 2) :=
  let eQ : Fin (2 ^ D) ≃ (Fin D → ZMod 2) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  fun l ↦ ((l.val : ZMod m), eQ ⟨l.val / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_le l.isLt ht)⟩)

/-- Finite set of `(Fin D → ZMod 2)`-coordinates occurring among the `t` shifts of
`cosetBalancedShift m D ht`. -/
noncomputable def cosetShiftSndSet (m D : ℕ) {t : ℕ} (ht : t ≤ m * 2 ^ D) :
    Finset (Fin D → ZMod 2) :=
  Finset.univ.image (fun l : Fin t ↦ (cosetBalancedShift m D ht l).2)

/-- `cosetBalancedShift` is injective whenever `0 < m` and `t ≤ m * 2 ^ D`. -/
theorem injective_cosetBalancedShift {m D t : ℕ} (hm : 0 < m) (ht : t ≤ m * 2 ^ D) :
    Function.Injective (cosetBalancedShift m D ht) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro l₁ l₂ heq
  dsimp only [cosetBalancedShift] at heq
  have hfst : (l₁.val : ZMod m) = (l₂.val : ZMod m) := (Prod.mk.inj heq).1
  have hsnd := ((Fintype.equivFinOfCardEq
    (α := Fin D → ZMod 2) (by simp [ZMod.card])).symm).injective (Prod.mk.inj heq).2
  have hdiv : l₁.val / m = l₂.val / m := congrArg Fin.val hsnd
  have hmod : l₁.val % m = l₂.val % m := by
    have := congrArg ZMod.val hfst
    simpa only [ZMod.val_natCast] using this
  ext
  rw [← Nat.div_add_mod l₁.val m, ← Nat.div_add_mod l₂.val m, hdiv, hmod]

/-- All `t` shifts of `cosetBalancedShift m D ht` take at most `t / m + 1` distinct second
coordinates in `Fin D → ZMod 2` across all `ZMod m`-cosets combined. -/
theorem card_cosetShiftSndSet_le {m D t : ℕ} (ht : t ≤ m * 2 ^ D) :
    (cosetShiftSndSet m D ht).card ≤ t / m + 1 := by
  let eQ : Fin (2 ^ D) ≃ (Fin D → ZMod 2) :=
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  let S : Finset (Fin (t / m + 1)) :=
    Finset.univ.image (fun l : Fin t ↦
      ⟨l.val / m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt l.isLt))⟩)
  have hcardS : S.card ≤ t / m + 1 := (Finset.card_le_univ S).trans (by simp)
  let g : Fin (t / m + 1) → Fin D → ZMod 2 := fun q ↦
    if hq : q.val < 2 ^ D then eQ ⟨q.val, hq⟩ else 0
  have hsub : cosetShiftSndSet m D ht ⊆ S.image g := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
    have hlt : l.val / m < 2 ^ D := Nat.div_lt_of_lt_mul (lt_of_lt_of_le l.isLt ht)
    let q : Fin (t / m + 1) :=
      ⟨l.val / m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt l.isLt))⟩
    have hqS : q ∈ S := Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
    refine Finset.mem_image.mpr ⟨q, hqS, ?_⟩
    dsimp only [g, cosetBalancedShift, q]
    simp only [hlt, ↓reduceDIte]
    exact congrArg eQ (Fin.ext rfl)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcardS)

/-- Uniform coset-independent non-membership criterion: for `φ = Prod.map id φ₂`, if
`c.2 - φ₂ r.2 ∉ cosetShiftSndSet m D ht`, then `(r, c) ∉ prolongTransversalSet φ ...` regardless
of the `ZMod m`-coordinates `r.1` and `c.1`. -/
theorem not_mem_prolongTransversalSet_of_sub_notMem {m D t : ℕ} (ht : t ≤ m * 2 ^ D)
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)) {r c : ZMod m × (Fin D → ZMod 2)}
    (hnot : c.2 - φ₂ r.2 ∉ cosetShiftSndSet m D ht) :
    (r, c) ∉ prolongTransversalSet (Prod.map (id : ZMod m → ZMod m) φ₂)
      (cosetBalancedShift m D ht) := by
  rintro ⟨l, hl⟩
  apply hnot
  have hsnd : c.2 = φ₂ r.2 + (cosetBalancedShift m D ht l).2 := congrArg Prod.snd hl
  have hcsub : c.2 - φ₂ r.2 = (cosetBalancedShift m D ht l).2 := sub_eq_of_eq_add' hsnd
  rw [hcsub]
  exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩

private lemma card_fin_mod_eq_le {t m rem : ℕ} :
    (Finset.univ.filter (fun l : Fin t ↦ l.val % m = rem)).card ≤ t / m + 1 := by
  let f : Fin t → Fin (t / m + 1) := fun l ↦
    ⟨l.val / m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt l.isLt))⟩
  have hinj : Set.InjOn f {l : Fin t | l.val % m = rem} := by
    intro l₁ hl₁ l₂ hl₂ hf
    have hdiv : l₁.val / m = l₂.val / m := congrArg Fin.val hf
    ext
    rw [← Nat.div_add_mod l₁.val m, ← Nat.div_add_mod l₂.val m, hdiv, hl₁, hl₂]
  have hcard := Finset.card_image_of_injOn
    (s := Finset.univ.filter (fun l : Fin t ↦ l.val % m = rem)) (f := f)
    (fun l₁ hl₁ l₂ hl₂ hf ↦ hinj (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2 hf)
  rw [← hcard]
  exact (Finset.card_le_univ _).trans (by simp)

/-- In any row `r` and column coset `j : ZMod m`, `prolongTransversalSet φ (cosetBalancedShift ...)`
hits at most `t / m + 1` columns in `{j} × (Fin D → ZMod 2)` whenever `0 < m` and
`(φ g).1 = g.1`. -/
theorem card_prolongTransversal_coset_row_le {m D t : ℕ} (hm : 0 < m) (ht : t ≤ m * 2 ^ D)
    {φ : ZMod m × (Fin D → ZMod 2) → ZMod m × (Fin D → ZMod 2)}
    (hφ1 : ∀ g, (φ g).1 = g.1) (r : ZMod m × (Fin D → ZMod 2)) (j : ZMod m)
    [DecidablePred (fun x : Fin D → ZMod 2 ↦
      (r, (j, x)) ∈ prolongTransversalSet φ (cosetBalancedShift m D ht))] :
    (Finset.univ.filter (fun x : Fin D → ZMod 2 ↦
      (r, (j, x)) ∈ prolongTransversalSet φ (cosetBalancedShift m D ht))).card ≤
        t / m + 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let b := cosetBalancedShift m D ht
  let S := Finset.univ.filter (fun l : Fin t ↦ l.val % m = (j - r.1).val)
  have hsub : Finset.univ.filter (fun x : Fin D → ZMod 2 ↦
      (r, (j, x)) ∈ prolongTransversalSet φ b) ⊆
        S.image (fun l : Fin t ↦ (φ r + b l).2) := fun x hx ↦ by
    rcases (Finset.mem_filter.mp hx).2 with ⟨l, hl⟩
    have hfst : j = r.1 + (l.val : ZMod m) := by
      have := congrArg Prod.fst hl
      simpa [hφ1 r, b, cosetBalancedShift] using this
    have hlval : (l.val : ZMod m) = j - r.1 := eq_sub_of_add_eq' hfst.symm
    have hmod : l.val % m = (j - r.1).val := by
      have := congrArg ZMod.val hlval
      simpa only [ZMod.val_natCast] using this
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hmod⟩,
      (congrArg Prod.snd hl).symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans card_fin_mod_eq_le)

/-- In any column `c` and row coset `i : ZMod m`, `prolongTransversalSet φ (cosetBalancedShift ...)`
hits at most `t / m + 1` rows in `{i} × (Fin D → ZMod 2)` whenever `0 < m`, `φ` is bijective, and
`(φ g).1 = g.1`. -/
theorem card_prolongTransversal_coset_col_le {m D t : ℕ} (hm : 0 < m) (ht : t ≤ m * 2 ^ D)
    {φ : ZMod m × (Fin D → ZMod 2) → ZMod m × (Fin D → ZMod 2)}
    (hφ : Function.Bijective φ) (hφ1 : ∀ g, (φ g).1 = g.1)
    (c : ZMod m × (Fin D → ZMod 2)) (i : ZMod m)
    [DecidablePred (fun x : Fin D → ZMod 2 ↦
      ((i, x), c) ∈ prolongTransversalSet φ (cosetBalancedShift m D ht))] :
    (Finset.univ.filter (fun x : Fin D → ZMod 2 ↦
      ((i, x), c) ∈ prolongTransversalSet φ (cosetBalancedShift m D ht))).card ≤
        t / m + 1 := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let φe := Equiv.ofBijective φ hφ
  let b := cosetBalancedShift m D ht
  let S := Finset.univ.filter (fun l : Fin t ↦ l.val % m = (c.1 - i).val)
  have hsub : Finset.univ.filter (fun x : Fin D → ZMod 2 ↦
      ((i, x), c) ∈ prolongTransversalSet φ b) ⊆
        S.image (fun l : Fin t ↦ (φe.symm (c - b l)).2) := fun x hx ↦ by
    rcases (Finset.mem_filter.mp hx).2 with ⟨l, hl⟩
    have hfst : c.1 = i + (l.val : ZMod m) := by
      have := congrArg Prod.fst hl
      simpa [hφ1 (i, x), b, cosetBalancedShift] using this
    have hlval : (l.val : ZMod m) = c.1 - i := eq_sub_of_add_eq' hfst.symm
    have hmod : l.val % m = (c.1 - i).val := by
      have := congrArg ZMod.val hlval
      simpa only [ZMod.val_natCast] using this
    have hsym : φe.symm (c - b l) = (i, x) := by
      apply φe.injective
      have happ : φ (φe.symm (c - b l)) = c - b l := φe.apply_symm_apply (c - b l)
      have hcsub : c - b l = φ (i, x) := sub_eq_of_eq_add hl
      change φ (φe.symm (c - b l)) = φ (i, x)
      rw [happ, hcsub]
    exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hmod⟩,
      by rw [hsym]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans card_fin_mod_eq_le)

private lemma prime_ladder_521_1024 {B : ℕ} (h521 : 521 ≤ B) (h1024 : B < 1024) :
    ∃ m : ℕ, Nat.Prime m ∧ Odd m ∧ 521 ≤ m ∧ m ≤ 1021 ∧ m ≤ B ∧ B < m + 20 := by
  if _h : B < 541 then exact ⟨521, by norm_num, ⟨260, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 557 then
    exact ⟨541, by norm_num, ⟨270, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 577 then
    exact ⟨557, by norm_num, ⟨278, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 593 then
    exact ⟨577, by norm_num, ⟨288, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 613 then
    exact ⟨593, by norm_num, ⟨296, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 631 then
    exact ⟨613, by norm_num, ⟨306, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 647 then
    exact ⟨631, by norm_num, ⟨315, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 661 then
    exact ⟨647, by norm_num, ⟨323, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 677 then
    exact ⟨661, by norm_num, ⟨330, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 691 then
    exact ⟨677, by norm_num, ⟨338, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 709 then
    exact ⟨691, by norm_num, ⟨345, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 727 then
    exact ⟨709, by norm_num, ⟨354, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 743 then
    exact ⟨727, by norm_num, ⟨363, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 761 then
    exact ⟨743, by norm_num, ⟨371, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 773 then
    exact ⟨761, by norm_num, ⟨380, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 787 then
    exact ⟨773, by norm_num, ⟨386, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 797 then
    exact ⟨787, by norm_num, ⟨393, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 809 then
    exact ⟨797, by norm_num, ⟨398, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 829 then
    exact ⟨809, by norm_num, ⟨404, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 839 then
    exact ⟨829, by norm_num, ⟨414, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 859 then
    exact ⟨839, by norm_num, ⟨419, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 877 then
    exact ⟨859, by norm_num, ⟨429, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 887 then
    exact ⟨877, by norm_num, ⟨438, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 907 then
    exact ⟨887, by norm_num, ⟨443, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 919 then
    exact ⟨907, by norm_num, ⟨453, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 937 then
    exact ⟨919, by norm_num, ⟨459, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 953 then
    exact ⟨937, by norm_num, ⟨468, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 971 then
    exact ⟨953, by norm_num, ⟨476, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 991 then
    exact ⟨971, by norm_num, ⟨485, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 1009 then
    exact ⟨991, by norm_num, ⟨495, rfl⟩, by omega, by omega, by omega, by omega⟩
  else if _h : B < 1021 then
    exact ⟨1009, by norm_num, ⟨504, rfl⟩, by omega, by omega, by omega, by omega⟩
  else exact ⟨1021, by norm_num, ⟨510, rfl⟩, by omega, by omega, by omega, by omega⟩

/-- **Binary-Prime Order Decomposition**: every integer `n ≥ 262144` decomposes as
`n = m * 2 ^ D + t` with `0 < m`, `Odd m`, `m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021)`, `9 ≤ D`,
`n ≤ 2048 * 2 ^ D`, `t ≤ m * 2 ^ D`, and per-coset transversal density
`24 * (t / m + 1) ≤ 2 ^ D`. -/
theorem exists_binaryPrime_order_decomp {n : ℕ} (hn : 262144 ≤ n) :
    ∃ m D t : ℕ,
      0 < m ∧ Odd m ∧ (m = 1 ∨ (Nat.Prime m ∧ 521 ≤ m ∧ m ≤ 1021)) ∧
      9 ≤ D ∧ n = m * 2 ^ D + t ∧ n ≤ 2048 * 2 ^ D ∧ t ≤ m * 2 ^ D ∧
      24 * (t / m + 1) ≤ 2 ^ D := by
  let L := Nat.log 2 n
  have hL : 18 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
  have hn_low : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_high : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) n
  let d := L - 9
  have hd : 9 ≤ d := by omega
  have hL_eq : L = d + 9 := by omega
  have hq_pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpow9 : 2 ^ (d + 9) = 512 * 2 ^ d := by
    rw [Nat.pow_add, mul_comm]
  have hpow10 : 2 ^ (L + 1) = 1024 * 2 ^ d := by
    rw [show L + 1 = d + 10 by omega, Nat.pow_add, mul_comm]
  have h512 : 512 * 2 ^ d ≤ n := by omega
  have h1024 : n < 1024 * 2 ^ d := by omega
  have h2d : 512 ≤ 2 ^ d := Nat.pow_le_pow_right (n := 2) (by omega) hd
  by_cases h521 : n < 521 * 2 ^ d
  · refine ⟨1, d + 9, n - 2 ^ (d + 9), by omega, odd_one, Or.inl rfl, by omega,
      by omega, by omega, by omega, by omega⟩
  · push Not at h521
    let B := n / 2 ^ d
    have hB521 : 521 ≤ B := (Nat.le_div_iff_mul_le hq_pos).mpr h521
    have hB1024 : B < 1024 := (Nat.div_lt_iff_lt_mul hq_pos).mpr h1024
    obtain ⟨m, hprime, hodd, hm521, hm1021, hmB, hBm20⟩ := prime_ladder_521_1024 hB521 hB1024
    have hmq_le : m * 2 ^ d ≤ n :=
      (Nat.mul_le_mul_right _ hmB).trans (Nat.div_mul_le_self n (2 ^ d))
    have hn_lt_m20 : n < (m + 20) * 2 ^ d := by
      have hdiv_mod := Nat.div_add_mod n (2 ^ d)
      have hmod_lt := Nat.mod_lt n hq_pos
      have hB_le : B ≤ m + 19 := by omega
      have hmul_le : 2 ^ d * (n / 2 ^ d) ≤ 2 ^ d * (m + 19) := Nat.mul_le_mul_left _ hB_le
      have hmul_eq : 2 ^ d * (m + 19) + 2 ^ d = (m + 20) * 2 ^ d := by
        rw [mul_comm (2 ^ d), ← Nat.succ_mul]
      omega
    let t := n - m * 2 ^ d
    have ht_lt : t < 20 * 2 ^ d := by
      have hdist : (m + 20) * 2 ^ d = m * 2 ^ d + 20 * 2 ^ d := Nat.add_mul m 20 (2 ^ d)
      omega
    have ht_le_mq : t ≤ m * 2 ^ d := by
      have h20m : 20 * 2 ^ d ≤ m * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      omega
    have ht_div : t / m < 2 ^ d / 24 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      have h521_le : (2 ^ d / 24) * 521 ≤ (2 ^ d / 24) * m := Nat.mul_le_mul_left _ hm521
      omega
    have h24_le : 24 * (t / m + 1) ≤ 2 ^ d :=
      (Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt ht_div)).trans (Nat.mul_div_le (2 ^ d) 24)
    exact ⟨m, d, t, by omega, hodd, Or.inr ⟨hprime, hm521, hm1021⟩, hd, by omega,
      by omega, ht_le_mq, h24_le⟩

end CosetBalancedAndDecomp

end LatinSquare
