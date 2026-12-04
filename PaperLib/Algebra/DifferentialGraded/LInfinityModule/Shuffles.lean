/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Defs
public import TauCeti.GroupTheory.Perm.Inversion

import Mathlib.Algebra.BigOperators.Fin

/-!
# Unshuffle and Chevalley–Eilenberg Permutation Bijections

Develops the finite permutation bijections and sign identities relating alternatized tree
contractions to the unshuffle and Chevalley–Eilenberg terms of an $L_\infty$-module:

1. **Block permutations and unshuffle decomposition** (`DifferentialGraded.blockPerm`,
   `DifferentialGraded.unshuffleDecompEquiv`): bijective factorization of
   `Equiv.Perm (Fin (n + 2))` into a sorted subset `I` of cardinality `r + 1` and block
   permutations `Perm (Fin (r + 1)) × Perm (Fin (n - r + 1))`.
2. **Uniform element insertion** (`DifferentialGraded.insertAtPerm`,
   `DifferentialGraded.insertAtEquiv`): valid for all `m : ℕ` (including `m = 0`), with sign
   `(-1)^i • sign σ`.
3. **Adjacent-pair unshuffles and Chevalley pair bijection**
   (`DifferentialGraded.pairAdjUnshuffle`, `DifferentialGraded.pairFrontPerm`,
   `DifferentialGraded.chevalleyCoreEquiv`, `DifferentialGraded.chevalleyPairEquiv`): exact
   sign-preserving bijection matching adjacent transpositions on `Fin (n + 2)` to ordered pairs
   `a < b` and `Perm (Fin (n + 1))`.

## Main declarations

* `DifferentialGraded.blockPerm`, `DifferentialGraded.unshuffleDecompEquiv`.
* `DifferentialGraded.insertAtPerm`, `DifferentialGraded.insertAtEquiv`.
* `DifferentialGraded.pairAdjUnshuffle`, `DifferentialGraded.pairFrontPerm`,
  `DifferentialGraded.chevalleyCoreEquiv`, `DifferentialGraded.chevalleyPairEquiv`.
-/

@[expose] public section

namespace DifferentialGraded

open TauCeti

section UnshuffleBijections

/-- Block permutation on `Fin (n + 2)` acting by `σ₁` on the first `r + 1` indices and `σ₂` on
the remaining `n - r + 1` indices. -/
def blockPerm {n : ℕ} (r : Fin (n + 1)) (σ₁ : Equiv.Perm (Fin (r.val + 1)))
    (σ₂ : Equiv.Perm (Fin (n - r.val + 1))) : Equiv.Perm (Fin (n + 2)) :=
  (finCongr (show r.val + 1 + (n - r.val + 1) = n + 2 by omega)).permCongr
    (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ₁ σ₂))

/-- Definitional formula for `blockPerm`. -/
theorem blockPerm_def {n : ℕ} (r : Fin (n + 1)) (σ₁ : Equiv.Perm (Fin (r.val + 1)))
    (σ₂ : Equiv.Perm (Fin (n - r.val + 1))) :
    blockPerm r σ₁ σ₂ =
      (finCongr (show r.val + 1 + (n - r.val + 1) = n + 2 by omega)).permCongr
        (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ₁ σ₂)) := rfl

/-- Sign of `blockPerm r σ₁ σ₂` is `sign σ₁ * sign σ₂`. -/
@[simp, grind =]
theorem sign_blockPerm {n : ℕ} (r : Fin (n + 1)) (σ₁ : Equiv.Perm (Fin (r.val + 1)))
    (σ₂ : Equiv.Perm (Fin (n - r.val + 1))) :
    Equiv.Perm.sign (blockPerm r σ₁ σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ := by
  simp [blockPerm_def]

/-- Action of `blockPerm` on prefix indices `k < r + 1`. -/
@[simp, grind =]
theorem blockPerm_castLE {n : ℕ} (r : Fin (n + 1)) (σ₁ : Equiv.Perm (Fin (r.val + 1)))
    (σ₂ : Equiv.Perm (Fin (n - r.val + 1))) (k : Fin (r.val + 1)) :
    blockPerm r σ₁ σ₂ (Fin.castLE (by omega) k) = Fin.castLE (by omega) (σ₁ k) := by
  have hcast : (finCongr (show r.val + 1 + (n - r.val + 1) = n + 2 by omega)).symm
      (Fin.castLE (by omega) k) = finSumFinEquiv (Sum.inl k) := by
    ext
    simp
  ext
  rw [blockPerm_def, Equiv.permCongr_apply, Equiv.permCongr_apply, hcast, Equiv.symm_apply_apply]
  simp

/-- Action of `blockPerm` on suffix indices `r + 1 + k`. -/
@[simp, grind =]
theorem blockPerm_add_right {n : ℕ} (r : Fin (n + 1)) (σ₁ : Equiv.Perm (Fin (r.val + 1)))
    (σ₂ : Equiv.Perm (Fin (n - r.val + 1))) (k : Fin (n - r.val + 1)) :
    blockPerm r σ₁ σ₂ ⟨r.val + 1 + k.val, by omega⟩ =
      ⟨r.val + 1 + (σ₂ k).val, by omega⟩ := by
  have hcast : (finCongr (show r.val + 1 + (n - r.val + 1) = n + 2 by omega)).symm
      ⟨r.val + 1 + k.val, by omega⟩ = finSumFinEquiv (Sum.inr k) := by
    ext
    simp
  ext
  rw [blockPerm_def, Equiv.permCongr_apply, Equiv.permCongr_apply, hcast, Equiv.symm_apply_apply]
  simp

/-- Canonical bijection decomposing `Equiv.Perm (Fin (n + 2))` into an `(r + 1)`-subset
`I ⊆ Fin (n + 2)` together with inner block permutations `(σ₁, σ₂)`. -/
noncomputable def unshuffleDecompEquiv {n : ℕ} (r : Fin (n + 1)) :
    ((_ : {S : Finset (Fin (n + 2)) // S.card = r.val + 1}) ×
      Equiv.Perm (Fin (r.val + 1)) × Equiv.Perm (Fin (n - r.val + 1))) ≃
      Equiv.Perm (Fin (n + 2)) where
  toFun p := unshufflePerm p.1.1 p.1.2 * blockPerm r p.2.1 p.2.2
  invFun σ :=
    let I : Finset (Fin (n + 2)) :=
      Finset.image (fun k : Fin (r.val + 1) ↦ σ (Fin.castLE (by omega) k)) Finset.univ
    have hI : I.card = r.val + 1 := by
      change (Finset.image (⇑σ ∘ Fin.castLE (by omega)) Finset.univ).card = r.val + 1
      rw [Finset.card_image_of_injective _ (σ.injective.comp (Fin.castLE_injective _)),
        Finset.card_fin]
    let τ := (unshufflePerm I hI)⁻¹ * σ
    have hlt : ∀ k : Fin (r.val + 1), (τ (Fin.castLE (by omega) k)).val < r.val + 1 := by
      intro k
      have hk : σ (Fin.castLE (by omega) k) ∈ I := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      have hpos : unshufflePerm I hI (τ (Fin.castLE (by omega) k)) ∈ I := by simpa [τ] using hk
      by_contra hge
      rw [not_lt] at hge
      have hnot : unshufflePerm I hI (τ (Fin.castLE (by omega) k)) ∈ Iᶜ := by
        let k' : Fin (n + 2 - (r.val + 1)) :=
          ⟨(τ (Fin.castLE (by omega) k)).val - (r.val + 1), by omega⟩
        have hidx : τ (Fin.castLE (by omega) k) = ⟨r.val + 1 + k'.val, by omega⟩ := by
          ext; dsimp only [k']; omega
        rw [hidx, unshufflePerm_add_right]
        exact Finset.orderEmbOfFin_mem Iᶜ _ _
      exact (Finset.mem_compl.mp hnot) hpos
    have hge : ∀ k : Fin (n - r.val + 1), r.val + 1 ≤ (τ ⟨r.val + 1 + k.val, by omega⟩).val := by
      intro k
      by_contra hlt'
      rw [not_le] at hlt'
      have hmemI : unshufflePerm I hI (τ ⟨r.val + 1 + k.val, by omega⟩) ∈ I := by
        have hidx : τ ⟨r.val + 1 + k.val, by omega⟩ =
            Fin.castLE (by omega) ⟨(τ ⟨r.val + 1 + k.val, by omega⟩).val, hlt'⟩ := rfl
        rw [hidx, unshufflePerm_castLE]
        exact Finset.orderEmbOfFin_mem I hI _
      have hmemeq : unshufflePerm I hI (τ ⟨r.val + 1 + k.val, by omega⟩) =
          σ ⟨r.val + 1 + k.val, by omega⟩ := by simp [τ]
      rw [hmemeq] at hmemI
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemI
      have hval := congrArg Fin.val (σ.injective hj)
      simp only [Fin.val_castLE] at hval
      omega
    let f₁ : Fin (r.val + 1) → Fin (r.val + 1) := fun k ↦
      ⟨(τ (Fin.castLE (by omega) k)).val, hlt k⟩
    let σ₁ : Equiv.Perm (Fin (r.val + 1)) :=
      Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).mpr
        ⟨fun a b hab ↦ Fin.ext (by
          dsimp only [f₁] at hab
          have hval := congrArg Fin.val hab
          dsimp only at hval
          have hinj := congrArg Fin.val (τ.injective (Fin.ext hval))
          simpa using hinj), rfl⟩)
    let f₂ : Fin (n - r.val + 1) → Fin (n - r.val + 1) := fun k ↦
      ⟨(τ ⟨r.val + 1 + k.val, by omega⟩).val - (r.val + 1), by omega⟩
    let σ₂ : Equiv.Perm (Fin (n - r.val + 1)) :=
      Equiv.ofBijective f₂ ((Fintype.bijective_iff_injective_and_card f₂).mpr
        ⟨fun a b hab ↦ Fin.ext (by
          dsimp only [f₂] at hab
          have h1 := hge a
          have h2 := hge b
          have hsub := congrArg Fin.val hab
          dsimp only at hsub
          have heq : (τ ⟨r.val + 1 + a.val, by omega⟩).val =
              (τ ⟨r.val + 1 + b.val, by omega⟩).val := by omega
          have hval := congrArg Fin.val (τ.injective (Fin.ext heq))
          dsimp only at hval
          omega), rfl⟩)
    ⟨⟨I, hI⟩, σ₁, σ₂⟩
  left_inv p := by
    rcases p with ⟨⟨I, hI⟩, σ₁, σ₂⟩
    have hI' : Finset.image (fun k : Fin (r.val + 1) ↦
        (unshufflePerm I hI * blockPerm r σ₁ σ₂) (Fin.castLE (by omega) k)) Finset.univ = I := by
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
        blockPerm_castLE, unshufflePerm_castLE]
      constructor
      · rintro ⟨k, rfl⟩
        exact Finset.orderEmbOfFin_mem I hI _
      · intro hm
        have hm' : m ∈ Set.range (I.orderEmbOfFin hI) := by
          rw [Finset.range_orderEmbOfFin]; exact hm
        obtain ⟨k, hk⟩ := hm'
        exact ⟨σ₁⁻¹ k, by simp [hk]⟩
    have hcongr : ∀ (J : Finset (Fin (n + 2))) (hJ : J.card = r.val + 1), J = I →
        unshufflePerm J hJ = unshufflePerm I hI := by
      intro J hJ rfl; rfl
    refine Sigma.ext (Subtype.ext hI') ?_
    rw [heq_iff_eq]
    dsimp only
    let J : Finset (Fin (n + 2)) := Finset.image (fun m : Fin (r.val + 1) ↦
      (unshufflePerm I hI * blockPerm r σ₁ σ₂) (Fin.castLE (by omega) m)) Finset.univ
    have hJ : J.card = r.val + 1 := by
      change (Finset.image (⇑(unshufflePerm I hI * blockPerm r σ₁ σ₂) ∘
        Fin.castLE (by omega)) Finset.univ).card = r.val + 1
      rw [Finset.card_image_of_injective _ ((unshufflePerm I hI * blockPerm r σ₁ σ₂).injective.comp
        (Fin.castLE_injective _)), Finset.card_fin]
    have hperm : (unshufflePerm J hJ)⁻¹ * (unshufflePerm I hI * blockPerm r σ₁ σ₂) =
        blockPerm r σ₁ σ₂ := by
      rw [hcongr J hJ hI', inv_mul_cancel_left]
    ext k
    · simp only [Equiv.ofBijective_apply]
      change (((unshufflePerm J hJ)⁻¹ * (unshufflePerm I hI * blockPerm r σ₁ σ₂))
        (Fin.castLE (by omega) k)).val = (σ₁ k).val
      rw [hperm, blockPerm_castLE]
      rfl
    · simp only [Equiv.ofBijective_apply]
      change (((unshufflePerm J hJ)⁻¹ * (unshufflePerm I hI * blockPerm r σ₁ σ₂))
        ⟨r.val + 1 + k.val, by omega⟩).val - (r.val + 1) = (σ₂ k).val
      rw [hperm, blockPerm_add_right]
      dsimp only
      omega
  right_inv σ := by
    ext k
    dsimp only
    let J : Finset (Fin (n + 2)) :=
      Finset.image (fun m : Fin (r.val + 1) ↦ σ (Fin.castLE (by omega) m)) Finset.univ
    have hJ : J.card = r.val + 1 := by
      change (Finset.image (⇑σ ∘ Fin.castLE (by omega)) Finset.univ).card = r.val + 1
      rw [Finset.card_image_of_injective _ (σ.injective.comp (Fin.castLE_injective _)),
        Finset.card_fin]
    rw [Equiv.Perm.mul_apply]
    by_cases hk : k.val < r.val + 1
    · have hk' : k = Fin.castLE (by omega) ⟨k.val, hk⟩ := rfl
      conv_lhs => rhs; rw [hk', blockPerm_castLE]
      simp only [Equiv.ofBijective_apply, Fin.castLE_mk, Fin.eta]
      refine congrArg Fin.val ?_
      change unshufflePerm J hJ (((unshufflePerm J hJ)⁻¹ * σ) k) = σ k
      simp
    · let k' : Fin (n - r.val + 1) := ⟨k.val - (r.val + 1), by omega⟩
      have hk' : k = ⟨r.val + 1 + k'.val, by omega⟩ := by ext; dsimp only [k']; omega
      conv_lhs => rhs; rw [hk', blockPerm_add_right]
      simp only [Equiv.ofBijective_apply]
      let y : Fin (n + 2) := ((unshufflePerm J hJ)⁻¹ * σ) ⟨r.val + 1 + k'.val, by omega⟩
      have hge : r.val + 1 ≤ y.val := by
        by_contra hlt'
        rw [not_le] at hlt'
        have hmemI : unshufflePerm J hJ y ∈ J := by
          have hidx : y = Fin.castLE (by omega) ⟨y.val, hlt'⟩ := rfl
          rw [hidx, unshufflePerm_castLE]
          exact Finset.orderEmbOfFin_mem J hJ _
        have hmemeq : unshufflePerm J hJ y = σ ⟨r.val + 1 + k'.val, by omega⟩ := by simp [y]
        rw [hmemeq] at hmemI
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmemI
        have hval := congrArg Fin.val (σ.injective hj)
        simp only [Fin.val_castLE] at hval
        omega
      have hback : (⟨r.val + 1 + (y.val - (r.val + 1)), by omega⟩ : Fin (n + 2)) = y := by
        ext; dsimp only; omega
      refine congrArg Fin.val ?_
      change unshufflePerm J hJ ⟨r.val + 1 + (y.val - (r.val + 1)), by omega⟩ = σ k
      rw [hback]
      simp [y, ← hk']

/-- Forward evaluation of `unshuffleDecompEquiv`. -/
@[simp, grind =]
theorem unshuffleDecompEquiv_apply {n : ℕ} (r : Fin (n + 1))
    (p : (_ : {S : Finset (Fin (n + 2)) // S.card = r.val + 1}) ×
      Equiv.Perm (Fin (r.val + 1)) × Equiv.Perm (Fin (n - r.val + 1))) :
    unshuffleDecompEquiv r p = unshufflePerm p.1.1 p.1.2 * blockPerm r p.2.1 p.2.2 := rfl

end UnshuffleBijections

section ChevalleyBijections

/-- Permutation of `Fin (m + 1)` inserting `0 ↦ i` and shifting the remaining positions by
`k.succ ↦ i.succAbove (σ k)`, valid uniformly for all `m : ℕ` (including `m = 0`). -/
noncomputable def insertAtPerm {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  let f : Fin (m + 1) → Fin (m + 1) := Fin.cases i (i.succAbove ∘ σ)
  Equiv.ofBijective f (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ ?_, rfl⟩
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        simp only [f, Fin.cases_zero, Fin.cases_succ, Function.comp_apply] at hab
        exact False.elim (Fin.succAbove_ne i (σ b') hab.symm)
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [f, Fin.cases_zero, Fin.cases_succ, Function.comp_apply] at hab
        exact False.elim (Fin.succAbove_ne i (σ a') hab)
      | succ b' =>
        simp only [f, Fin.cases_succ, Function.comp_apply] at hab
        exact congrArg Fin.succ (σ.injective (i.succAbove_right_injective hab)))

@[simp, grind =]
theorem insertAtPerm_zero {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    insertAtPerm i σ 0 = i := by
  simp [insertAtPerm]

@[simp, grind =]
theorem insertAtPerm_succ {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    insertAtPerm i σ k.succ = i.succAbove (σ k) := by
  simp [insertAtPerm]

/-- Sign of `insertAtPerm i σ` is `(-1)^i * sign σ`. -/
@[simp, grind =]
theorem sign_insertAtPerm : ∀ {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)),
    Equiv.Perm.sign (insertAtPerm i σ) = (-1 : ℤˣ) ^ (i : ℕ) * Equiv.Perm.sign σ
  | 0, i, σ => by
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    have hp : insertAtPerm i σ = 1 := by
      ext k; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    have hs : σ = 1 := by ext k; exact Fin.elim0 k
    subst hi
    rw [hp, hs, Fin.val_zero, pow_zero, one_mul, Equiv.Perm.sign_one, Equiv.Perm.sign_one]
  | m + 1, i, σ => by
    have heq : insertAtPerm i σ = Equiv.Perm.decomposeFin'Symm i σ := by
      ext k
      cases k using Fin.cases with
      | zero => simp
      | succ k' => simp
    rw [heq, Equiv.Perm.sign_decomposeFin'Symm]

/-- Uniform equivalence `Perm (Fin (m + 1)) ≃ Fin (m + 1) × Perm (Fin m)` for all `m : ℕ`. -/
noncomputable def insertAtEquiv : ∀ {m : ℕ},
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m)
  | 0 =>
    { toFun := fun _ ↦ (0, 1)
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ by
        ext k; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      right_inv := fun ⟨i, _⟩ ↦
        Prod.ext (Subsingleton.elim (α := Fin 1) 0 i) (by ext k; exact Fin.elim0 k) }
  | _ + 1 => Equiv.Perm.decomposeFin'

/-- The inverse of `insertAtEquiv` is `insertAtPerm`. -/
@[simp, grind =]
theorem insertAtEquiv_symm_apply : ∀ {m : ℕ} (i : Fin (m + 1)) (σ : Equiv.Perm (Fin m)),
    insertAtEquiv.symm (i, σ) = insertAtPerm i σ
  | 0, _, _ => by
    ext k; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  | _ + 1, i, σ => by
    ext k
    rw [insertAtEquiv, Equiv.Perm.decomposeFin'_symm]
    cases k using Fin.cases <;> simp

/-- First projection `(insertAtEquiv σ).1` equals `σ 0`. -/
@[simp, grind =]
theorem insertAtEquiv_fst {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (insertAtEquiv σ).1 = σ 0 := by
  have h := insertAtEquiv.symm_apply_apply σ
  have hev := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π 0) h
  rw [insertAtEquiv_symm_apply, insertAtPerm_zero] at hev
  exact hev

/-- Action of `insertAtEquiv` on successor indices. -/
@[grind =]
theorem insertAtEquiv_succAbove_snd {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    (insertAtEquiv σ).1.succAbove ((insertAtEquiv σ).2 k) = σ k.succ := by
  have h := insertAtEquiv.symm_apply_apply σ
  have hev := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π k.succ) h
  rw [insertAtEquiv_symm_apply, insertAtPerm_succ] at hev
  exact hev

private lemma pair_min' {n : ℕ} (a b : Fin (n + 2)) (hab : a < b) :
    ({a, b} : Finset (Fin (n + 2))).min' ⟨a, Finset.mem_insert_self _ _⟩ = a := by
  refine le_antisymm (Finset.min'_le {a, b} a (Finset.mem_insert_self _ _)) ?_
  refine Finset.le_min' {a, b} ⟨a, Finset.mem_insert_self _ _⟩ a fun y hy ↦ ?_
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact le_rfl
  · rw [Finset.mem_singleton.mp hy]; exact hab.le

private lemma pair_max' {n : ℕ} (a b : Fin (n + 2)) (hab : a < b) :
    ({a, b} : Finset (Fin (n + 2))).max'
        ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ = b := by
  refine le_antisymm ?_
    (Finset.le_max' {a, b} b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine Finset.max'_le {a, b}
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ b fun y hy ↦ ?_
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hab.le
  · rw [Finset.mem_singleton.mp hy]

/-- Helper permutation for moving `{j.castSucc, j.succ}` to `{0, 1}`. -/
noncomputable def pairAdjUnshuffle {n : ℕ} (j : Fin (n + 1)) : Equiv.Perm (Fin (n + 2)) :=
  unshufflePerm {j.castSucc, j.succ} (Finset.card_pair (Fin.ne_of_lt j.castSucc_lt_succ))

/-- Sign of `pairAdjUnshuffle j` is always `1`. -/
@[simp, grind =]
theorem sign_pairAdjUnshuffle {n : ℕ} (j : Fin (n + 1)) :
    Equiv.Perm.sign (pairAdjUnshuffle j) = 1 := by
  let I : Finset (Fin (n + 2)) := {j.castSucc, j.succ}
  have hI : I.card = 2 := Finset.card_pair (Fin.ne_of_lt j.castSucc_lt_succ)
  have hIc : Iᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
  let e : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans
      ((finSumFinEquiv.trans (finCongr (by omega))).trans (unshufflePerm I hI))
  have hl : StrictMono (e ∘ Sum.inl) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact False.elim (lt_irrefl _ hab)
    · change e (Sum.inl 0) < e (Sum.inl 1)
      have h0 : e (.inl 0) = unshufflePerm I hI (Fin.castLE (by omega) (0 : Fin 2)) := rfl
      have h1 : e (.inl 1) = unshufflePerm I hI (Fin.castLE (by omega) (1 : Fin 2)) := rfl
      rw [h0, h1, unshufflePerm_castLE, unshufflePerm_castLE]
      exact (I.orderEmbOfFin hI).strictMono (by decide)
    · exact False.elim (lt_irrefl _ (lt_trans hab (by decide)))
    · exact False.elim (lt_irrefl _ hab)
  have hr : StrictMono (e ∘ Sum.inr) := by
    intro a b hab
    change e (Sum.inr a) < e (Sum.inr b)
    have ha : e (.inr a) = unshufflePerm I hI ⟨2 + a.val, by omega⟩ := rfl
    have hb : e (.inr b) = unshufflePerm I hI ⟨2 + b.val, by omega⟩ := rfl
    rw [ha, hb]
    have ha' : (⟨2 + a.val, by omega⟩ : Fin (n + 2)) =
        ⟨2 + (Fin.cast (by omega : n = n + 2 - 2) a).val, by omega⟩ := rfl
    have hb' : (⟨2 + b.val, by omega⟩ : Fin (n + 2)) =
        ⟨2 + (Fin.cast (by omega : n = n + 2 - 2) b).val, by omega⟩ := rfl
    rw [ha', hb', unshufflePerm_add_right, unshufflePerm_add_right]
    exact (Iᶜ.orderEmbOfFin _).strictMono hab
  have hperm : ((finSumFinEquiv.trans (finCongr (by omega : 2 + n = n + 2))).symm.trans e) =
      pairAdjUnshuffle j := by
    ext k
    simp [e, pairAdjUnshuffle, I]
  have hs := sign_shuffle (n := n + 2) (k := 2) (m := n) (by omega) e hl hr
  rw [hperm] at hs
  have hsum : ∑ a : Fin 2, ((e (.inl a) : Fin (n + 2)) : ℕ) + ∑ a : Fin 2, (a : ℕ) =
      2 * j.val + 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : e (.inl 0) = j.castSucc := by
      have : e (.inl 0) = I.orderEmbOfFin hI 0 := rfl
      rw [this]
      exact (Finset.orderEmbOfFin_zero hI (by decide)).trans (pair_min' _ _ j.castSucc_lt_succ)
    have h1 : e (.inl 1) = j.succ := by
      have : e (.inl 1) = I.orderEmbOfFin hI 1 := rfl
      rw [this]
      have hl1 : (1 : Fin 2) = ⟨2 - 1, by omega⟩ := rfl
      rw [hl1]
      exact (Finset.orderEmbOfFin_last hI (by decide)).trans (pair_max' _ _ j.castSucc_lt_succ)
    rw [h0, h1]
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one]
    omega
  rw [hs, hsum, show 2 * j.val + 2 = 2 * (j.val + 1) by omega, pow_mul]
  simp

@[simp, grind =]
theorem pairAdjUnshuffle_zero {n : ℕ} (j : Fin (n + 1)) :
    pairAdjUnshuffle j 0 = j.castSucc := by
  let I : Finset (Fin (n + 2)) := {j.castSucc, j.succ}
  have hI : I.card = 2 := Finset.card_pair (Fin.ne_of_lt j.castSucc_lt_succ)
  have h0 : (0 : Fin (n + 2)) = Fin.castLE (by omega) (0 : Fin 2) := rfl
  rw [pairAdjUnshuffle]
  change unshufflePerm I (Finset.card_pair (Fin.ne_of_lt j.castSucc_lt_succ)) 0 = j.castSucc
  rw [h0, unshufflePerm_castLE]
  exact (Finset.orderEmbOfFin_zero hI (by decide)).trans (pair_min' _ _ j.castSucc_lt_succ)

@[simp, grind =]
theorem pairAdjUnshuffle_one {n : ℕ} (j : Fin (n + 1)) :
    pairAdjUnshuffle j 1 = j.succ := by
  let I : Finset (Fin (n + 2)) := {j.castSucc, j.succ}
  have hI : I.card = 2 := Finset.card_pair (Fin.ne_of_lt j.castSucc_lt_succ)
  have h1 : (1 : Fin (n + 2)) = Fin.castLE (by omega) (1 : Fin 2) := Fin.ext rfl
  rw [pairAdjUnshuffle]
  change unshufflePerm I (Finset.card_pair (Fin.ne_of_lt j.castSucc_lt_succ)) 1 = j.succ
  rw [h1, unshufflePerm_castLE]
  exact (Finset.orderEmbOfFin_last hI (by decide)).trans (pair_max' _ _ j.castSucc_lt_succ)

@[simp, grind =]
theorem pairAdjUnshuffle_tail {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    pairAdjUnshuffle j ⟨2 + k.val, by omega⟩ =
      j.succ.succAbove ((⟨j.val, j.isLt⟩ : Fin (n + 1)).succAbove k) := by
  let I : Finset (Fin (n + 2)) := {j.castSucc, j.succ}
  have hI : I.card = 2 := Finset.card_pair (Fin.ne_of_lt j.castSucc_lt_succ)
  have hIc : Iᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
  let f : Fin n ↪o Fin (n + 2) :=
    OrderEmbedding.ofStrictMono
      (fun m ↦ j.succ.succAbove ((⟨j.val, j.isLt⟩ : Fin (n + 1)).succAbove m))
      ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))
  have hmem : ∀ m, f m ∈ Iᶜ := fun m ↦ by
    simp only [f, OrderEmbedding.coe_ofStrictMono, Finset.mem_compl, I, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨?_, Fin.succAbove_ne j.succ _⟩
    intro heq
    have hcs : j.succ.succAbove (⟨j.val, j.isLt⟩ : Fin (n + 1)) = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
    rw [← hcs] at heq
    exact Fin.succAbove_ne ⟨j.val, j.isLt⟩ m (Fin.succAbove_right_injective heq)
  have heq_emb : Iᶜ.orderEmbOfFin hIc = f :=
    (Finset.orderEmbOfFin_unique' hIc hmem).symm
  have h2 : (⟨2 + k.val, by omega⟩ : Fin (n + 2)) =
      ⟨2 + (Fin.cast (by omega : n = n + 2 - 2) k).val, by omega⟩ := rfl
  rw [pairAdjUnshuffle]
  change unshufflePerm I _ ⟨2 + k.val, by omega⟩ = _
  rw [h2, unshufflePerm_add_right, heq_emb]
  rfl

/-- Given `a < b : Fin (n + 2)` and `τ' : Perm (Fin n)`, builds the permutation of `Fin (n + 2)`
sending `0 ↦ a`, `1 ↦ b`, and the remaining `n` indices via `τ'` to `{a, b}ᶜ`. -/
noncomputable def pairFrontPerm {n : ℕ} (a b : Fin (n + 2)) (_hab : a < b)
    (τ' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  insertAtPerm a (insertAtPerm ⟨b.val - 1, by omega⟩ τ')

@[simp, grind =]
theorem pairFrontPerm_zero {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (τ' : Equiv.Perm (Fin n)) :
    pairFrontPerm a b hab τ' 0 = a := by
  simp [pairFrontPerm]

@[simp, grind =]
theorem pairFrontPerm_one {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (τ' : Equiv.Perm (Fin n)) :
    pairFrontPerm a b hab τ' 1 = b := by
  simp only [pairFrontPerm]
  rw [show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl,
    insertAtPerm_succ, insertAtPerm_zero]
  rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
  ext; simp; omega

private lemma succAbove_pred_comm {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (m : Fin n) :
    a.succAbove ((⟨b.val - 1, by omega⟩ : Fin (n + 1)).succAbove m) =
      b.succAbove ((⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩ :
        Fin (n + 1)).succAbove m) := by
  let a' : Fin (n + 1) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
  let b' : Fin (n + 1) := ⟨b.val - 1, by omega⟩
  change a.succAbove (b'.succAbove m) = b.succAbove (a'.succAbove m)
  by_cases hm : m.castSucc < a'
  · have hm1 : m.castSucc < b' := lt_of_lt_of_le hm (by simp [a', b', Fin.le_def]; omega)
    have hma : m.castSucc.castSucc < a := by simpa [Fin.lt_def, a'] using hm
    have hmb : m.castSucc.castSucc < b := lt_trans hma hab
    rw [Fin.succAbove_of_castSucc_lt _ _ hm1, Fin.succAbove_of_castSucc_lt _ _ hma,
      Fin.succAbove_of_castSucc_lt _ _ hm, Fin.succAbove_of_castSucc_lt _ _ hmb]
  · rw [not_lt] at hm
    rw [Fin.succAbove_of_le_castSucc _ _ hm]
    by_cases hmb : m.castSucc < b'
    · rw [Fin.succAbove_of_castSucc_lt _ _ hmb]
      have hlb : (m.succ).castSucc < b := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, b'] at hmb ⊢; omega
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] at hm ⊢; omega),
        Fin.succAbove_of_castSucc_lt _ _ hlb]
      rfl
    · rw [not_lt] at hmb
      rw [Fin.succAbove_of_le_castSucc _ _ hmb]
      have hla : a ≤ (m.succ).castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, a'] at hm ⊢; omega
      have hlb : b ≤ (m.succ).castSucc := by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, b'] at hmb ⊢; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hla, Fin.succAbove_of_le_castSucc _ _ hlb]

@[simp, grind =]
theorem pairFrontPerm_tail {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (τ' : Equiv.Perm (Fin n))
    (k : Fin n) :
    pairFrontPerm a b hab τ' ⟨2 + k.val, by omega⟩ =
      b.succAbove ((⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩ :
        Fin (n + 1)).succAbove (τ' k)) := by
  have hk : (⟨2 + k.val, by omega⟩ : Fin (n + 2)) = k.succ.succ := Fin.ext (by simp; omega)
  rw [pairFrontPerm, hk, insertAtPerm_succ, insertAtPerm_succ]
  exact succAbove_pred_comm hab (τ' k)

@[simp, grind =]
theorem sign_pairFrontPerm {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (τ' : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (pairFrontPerm a b hab τ') =
      (-1 : ℤˣ) ^ ((a : ℕ) + (b : ℕ) - 1) * Equiv.Perm.sign τ' := by
  simp only [pairFrontPerm, sign_insertAtPerm, ← mul_assoc, ← pow_add]
  congr 2
  omega

private lemma pairFront_insertAtEquiv {n : ℕ} (σ' : Equiv.Perm (Fin (n + 2)))
    {a b : Fin (n + 2)} (hab : a < b) (h0 : σ' 0 = a) (h1 : σ' 1 = b) :
    pairFrontPerm a b hab (insertAtEquiv (insertAtEquiv σ').2).2 = σ' := by
  have hfst1 : (insertAtEquiv σ').1 = a := by rw [insertAtEquiv_fst, h0]
  have hfst2 : (insertAtEquiv (insertAtEquiv σ').2).1 = ⟨b.val - 1, by omega⟩ := by
    have hs1 : a.succAbove ((insertAtEquiv σ').2 0) = b := by
      have heq := insertAtEquiv_succAbove_snd σ' (0 : Fin (n + 1))
      rwa [hfst1, Fin.succ_zero_eq_one, h1] at heq
    rw [insertAtEquiv_fst]
    apply a.succAbove_right_injective
    rw [hs1, Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
    ext; simp; omega
  rw [pairFrontPerm, ← hfst2]
  rw [← insertAtEquiv_symm_apply ((insertAtEquiv (insertAtEquiv σ').2).1)
    (insertAtEquiv (insertAtEquiv σ').2).2]
  have hinner : insertAtEquiv.symm
      ((insertAtEquiv (insertAtEquiv σ').2).1, (insertAtEquiv (insertAtEquiv σ').2).2) =
      (insertAtEquiv σ').2 := by
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  rw [hinner, ← hfst1, ← insertAtEquiv_symm_apply]
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]

/-- Core Chevalley–Eilenberg bijection matching adjacent-pair-ordered permutations `(j, σ)` to
ordered pairs `a < b`, index `j`, and residual permutation `τ' : Perm (Fin n)`. -/
noncomputable def chevalleyCoreEquiv (n : ℕ) :
    { p : Fin (n + 1) × Equiv.Perm (Fin (n + 2)) // p.2 p.1.castSucc < p.2 p.1.succ } ≃
      (_ : { ab : Fin (n + 2) × Fin (n + 2) // ab.1 < ab.2 }) ×
        Fin (n + 1) × Equiv.Perm (Fin n) where
  toFun s :=
    let j := s.1.1
    let σ := s.1.2
    let σ' := σ * pairAdjUnshuffle j
    let d1 := insertAtEquiv σ'
    let d2 := insertAtEquiv d1.2
    ⟨⟨(σ j.castSucc, σ j.succ), s.2⟩, j, d2.2⟩
  invFun q :=
    let a := q.1.1.1
    let b := q.1.1.2
    let hab : a < b := q.1.2
    let j := q.2.1
    let τ' := q.2.2
    let σ := pairFrontPerm a b hab τ' * (pairAdjUnshuffle j)⁻¹
    have hlt : σ j.castSucc < σ j.succ := by
      have hcj : (pairAdjUnshuffle j)⁻¹ j.castSucc = 0 := by
        rw [Equiv.Perm.inv_eq_iff_eq, pairAdjUnshuffle_zero]
      have hsj : (pairAdjUnshuffle j)⁻¹ j.succ = 1 := by
        rw [Equiv.Perm.inv_eq_iff_eq, pairAdjUnshuffle_one]
      simpa [σ, Equiv.Perm.mul_apply, hcj, hsj] using hab
    ⟨(j, σ), hlt⟩
  left_inv s := by
    rcases s with ⟨⟨j, σ⟩, hlt⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    dsimp only
    have h0 : (σ * pairAdjUnshuffle j) 0 = σ j.castSucc := by simp
    have h1 : (σ * pairAdjUnshuffle j) 1 = σ j.succ := by simp
    rw [pairFront_insertAtEquiv (σ * pairAdjUnshuffle j) hlt h0 h1, mul_inv_cancel_right]
  right_inv q := by
    rcases q with ⟨⟨⟨a, b⟩, hab⟩, j, τ'⟩
    have hfst : ((pairFrontPerm a b hab τ' * (pairAdjUnshuffle j)⁻¹) j.castSucc,
        (pairFrontPerm a b hab τ' * (pairAdjUnshuffle j)⁻¹) j.succ) = (a, b) := by
      have hcj : (pairAdjUnshuffle j)⁻¹ j.castSucc = 0 := by
        rw [Equiv.Perm.inv_eq_iff_eq, pairAdjUnshuffle_zero]
      have hsj : (pairAdjUnshuffle j)⁻¹ j.succ = 1 := by
        rw [Equiv.Perm.inv_eq_iff_eq, pairAdjUnshuffle_one]
      simp [Equiv.Perm.mul_apply, hcj, hsj]
    have hcancel : pairFrontPerm a b hab τ' * (pairAdjUnshuffle j)⁻¹ * pairAdjUnshuffle j =
        pairFrontPerm a b hab τ' := inv_mul_cancel_right _ _
    have hsnd : (insertAtEquiv (insertAtEquiv
        (pairFrontPerm a b hab τ' * (pairAdjUnshuffle j)⁻¹ * pairAdjUnshuffle j)).2).2 = τ' := by
      rw [hcancel]
      simp only [pairFrontPerm, ← insertAtEquiv_symm_apply, Equiv.apply_symm_apply]
    refine Sigma.ext (Subtype.ext hfst) ?_
    rw [heq_iff_eq]
    exact Prod.ext rfl hsnd

/-- Bijection between adjacent-pair-ordered permutations `(j, σ)` (`σ j.castSucc < σ j.succ`) and
ordered pairs `a < b` paired with `τ : Equiv.Perm (Fin (n + 1))`. -/
noncomputable def chevalleyPairEquiv (n : ℕ) :
    { p : Fin (n + 1) × Equiv.Perm (Fin (n + 2)) // p.2 p.1.castSucc < p.2 p.1.succ } ≃
      (_ : { ab : Fin (n + 2) × Fin (n + 2) // ab.1 < ab.2 }) × Equiv.Perm (Fin (n + 1)) :=
  (chevalleyCoreEquiv n).trans
    (Equiv.sigmaCongrRight fun _ ↦
      (Equiv.prodCongr (Equiv.refl _) (Equiv.inv (Equiv.Perm (Fin n)))).trans
        (insertAtEquiv.symm.trans (Equiv.inv (Equiv.Perm (Fin (n + 1))))))

/-- Explicit formula for the inverse of `chevalleyPairEquiv n`. -/
@[simp, grind =]
theorem chevalleyPairEquiv_symm_apply (n : ℕ)
    (ab : { ab : Fin (n + 2) × Fin (n + 2) // ab.1 < ab.2 })
    (τ : Equiv.Perm (Fin (n + 1))) :
    ((chevalleyPairEquiv n).symm ⟨ab, τ⟩).1 =
      ((insertAtEquiv τ⁻¹).1,
        pairFrontPerm ab.1.1 ab.1.2 ab.2 (insertAtEquiv τ⁻¹).2⁻¹ *
          (pairAdjUnshuffle (insertAtEquiv τ⁻¹).1)⁻¹) := by
  rfl

end ChevalleyBijections

end DifferentialGraded
