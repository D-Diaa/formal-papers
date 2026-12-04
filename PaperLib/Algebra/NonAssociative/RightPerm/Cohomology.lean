module

public import PaperLib.Algebra.NonAssociative.RightPerm.Hochschild
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.GroupTheory.Perm.Fin

/-!
# Right Perm Cochain Subcomplex and Cohomology

This module embeds the right Perm cochain complex into the non-unital Hochschild cochain complex:

- **Right Perm cochain subcomplex (`RightPermBimodule.permCochains`,
  `RightPermBimodule.permCochainComplex`, `RightPermBimodule.permCohomology`)**:
  for a right Perm `R`-algebra `A` and right Perm `A`-bimodule `M`, we define the submodule
  `B.permCochains n` cut out by the five Perm cochain compatibility identities, prove that the
  Hochschild coboundary preserves `B.permCochains`, construct the subcomplex `B.permCochainComplex`,
  cohomology `B.permCohomology`, and canonical chain inclusion `B.permToHochschildChainMap`, and
  exhibit a nontriviality witness in degree `1`.

## Main declarations

- `RightPermBimodule.IsPermCochain`, `RightPermBimodule.permCochains`:
  the right Perm cochain predicate and submodule inside Hochschild cochains.
- `RightPermBimodule.nonUnitalHochschildCoboundary_mem_permCochains`,
  `RightPermBimodule.permCoboundary`, `RightPermBimodule.permCochainComplex`,
  `RightPermBimodule.permCohomology`, `RightPermBimodule.permCohomology.mk`,
  `RightPermBimodule.permToHochschildChainMap`, `RightPermBimodule.permToHochschildCohomology`,
  `RightPermBimodule.exists_nontrivial_permCohomology_one`:
  the right Perm cochain subcomplex, cohomology API, Hochschild inclusion, and nontriviality.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

/-! ### Right Perm cochain subcomplex and cohomology -/

namespace RightPermBimodule

section ContractNthHelpers

variable {A : Type v}

private lemma swap_comp_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ι : α → β} (hι : Function.Injective ι) (a b : α) :
    Equiv.swap (ι a) (ι b) ∘ ι = ι ∘ Equiv.swap a b := by
  ext x
  simp only [Function.comp_apply, Equiv.swap_apply_def, hι.eq_iff]
  split_ifs <;> rfl

private lemma tail_update_zero {m : ℕ} (v : Fin (m + 1) → A) (z : A) :
    Fin.tail (Function.update v 0 z) = Fin.tail v := by
  ext q; simp only [Fin.tail]; update_simp [show q.succ ≠ 0 by fin_index]

private lemma tail_update_succ {m : ℕ} (v : Fin (m + 1) → A) (k : Fin m) (z : A) :
    Fin.tail (Function.update v k.succ z) = Function.update (Fin.tail v) k z := by
  ext q; simp [Fin.tail, Function.update_apply]

private lemma init_update_zero {m : ℕ} (v : Fin (m + 2) → A) (z : A) :
    Fin.init (Function.update v 0 z) = Function.update (Fin.init v) 0 z := by
  ext q
  cases q using Fin.cases with
  | zero => rfl
  | succ q' =>
    simp only [Fin.init]
    update_simp [show q'.succ.castSucc ≠ 0 by fin_index, show q'.succ ≠ 0 by fin_index]

private lemma init_update_last {m : ℕ} (v : Fin (m + 1) → A) (z : A) :
    Fin.init (Function.update v (Fin.last m) z) = Fin.init v := by
  ext q; simp only [Fin.init]; update_simp [show q.castSucc ≠ Fin.last m by fin_index]

private lemma init_update_of_lt {m : ℕ} (v : Fin (m + 1) → A) (i : Fin (m + 1)) (z : A)
    (hi : i.val < m) :
    Fin.init (Function.update v i z) = Function.update (Fin.init v) ⟨i.val, hi⟩ z := by
  ext q; simp [Fin.init, Function.update_apply, Fin.ext_iff]

private lemma update_removeNth_succ {m : ℕ} (v : Fin (m + 2) → A) (k : Fin (m + 1)) :
    Function.update (k.succ.removeNth v) k (v k.succ) = k.castSucc.removeNth v := by
  ext q
  rcases lt_trichotomy q k with hq | rfl | hq
  · update_simp [hq.ne]
    simp only [Fin.removeNth_apply,
      Fin.succAbove_of_castSucc_lt _ _ (by fin_index : q.castSucc < k.castSucc),
      Fin.succAbove_of_castSucc_lt _ _ (by fin_index : q.castSucc < k.succ)]
  · update_simp
    simp only [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc _ _ le_rfl]
  · update_simp [hq.ne']
    simp only [Fin.removeNth_apply,
      Fin.succAbove_of_le_castSucc _ _ (by fin_index : k.castSucc ≤ q.castSucc),
      Fin.succAbove_of_le_castSucc _ _ (by fin_index : k.succ ≤ q.castSucc)]

private lemma contractNth_eq_update_succAbove {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j : Fin (m + 1)) (idx : Fin (m + 2)) (hidx : idx = j.castSucc ∨ idx = j.succ) :
    Fin.contractNth j.castSucc op v =
      Function.update (v ∘ idx.succAbove) j (op (v j.castSucc) (v j.succ)) := by
  ext k
  rcases lt_trichotomy k.val j.val with hk | hk | hk
  · rw [Fin.contractNth_apply_of_lt j.castSucc _ _ k hk]
    update_simp
    exact congrArg v
      (Fin.succAbove_of_castSucc_lt _ _ (by rcases hidx with rfl | rfl <;> fin_index)).symm
  · rw [Fin.contractNth_apply_of_eq j.castSucc _ _ k hk, show k = j by fin_index]
    update_simp
  · rw [Fin.contractNth_apply_of_gt j.castSucc _ _ k hk]
    update_simp
    exact congrArg v
      (Fin.succAbove_of_le_castSucc _ _ (by rcases hidx with rfl | rfl <;> fin_index)).symm

private lemma contractNth_update_of_lt {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j : Fin (m + 1)) (i : Fin (m + 2)) (z : A) (hij : i.val < j.val) :
    Fin.contractNth j.castSucc op (Function.update v i z) =
      Function.update (Fin.contractNth j.castSucc op v) ⟨i.val, Nat.lt_trans hij j.isLt⟩ z := by
  let i' : Fin (m + 1) := ⟨i.val, Nat.lt_trans hij j.isLt⟩
  ext q
  rcases lt_trichotomy q.val j.val with hq | hq | hq
  · rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
    rcases eq_or_ne q i' with rfl | hqi
    · rw [show i'.castSucc = i by fin_index [i']]; update_simp
    · update_simp [show q.castSucc ≠ i by fin_index [i']]
      rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
  · rw [Fin.contractNth_apply_of_eq j.castSucc _ _ q hq]
    update_simp [show q.castSucc ≠ i by fin_index, show q.succ ≠ i by fin_index,
      show q ≠ i' by fin_index [i']]
    rw [Fin.contractNth_apply_of_eq j.castSucc _ _ q hq]
  · rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]
    update_simp [show q.succ ≠ i by fin_index, show q ≠ i' by fin_index [i']]
    rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]

private lemma contractNth_update_of_gt {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j k : Fin (m + 1)) (z : A) (hjk : j.val < k.val) :
    Fin.contractNth j.castSucc op (Function.update v k.succ z) =
      Function.update (Fin.contractNth j.castSucc op v) k z := by
  ext q
  rcases lt_trichotomy q.val j.val with hq | hq | hq
  · rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
    update_simp [show q.castSucc ≠ k.succ by fin_index]
    rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
  · rw [Fin.contractNth_apply_of_eq j.castSucc _ _ q hq]
    update_simp [show q.castSucc ≠ k.succ by fin_index, show q.succ ≠ k.succ by fin_index]
    rw [Fin.contractNth_apply_of_eq j.castSucc _ _ q hq]
  · rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]
    rcases eq_or_ne q k with rfl | hqk
    · update_simp
    · update_simp [show q.succ ≠ k.succ by fin_index]
      rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]

private lemma contractNth_update_of_eq {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j : Fin (m + 1)) (z : A) :
    Fin.contractNth j.castSucc op (Function.update v j.castSucc z) =
      Function.update (Fin.contractNth j.castSucc op v) j (op z (v j.succ)) := by
  ext q
  rcases lt_trichotomy q.val j.val with hq | hq | hq
  · rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
    update_simp [show q.castSucc ≠ j.castSucc by fin_index]
    rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
  · rw [Fin.contractNth_apply_of_eq j.castSucc _ _ q hq, show q = j by fin_index]
    update_simp [show j.succ ≠ j.castSucc by fin_index]
  · rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]
    update_simp [show q.succ ≠ j.castSucc by fin_index]
    rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]

private lemma contractNth_update_of_succ_eq {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j : Fin (m + 1)) (z : A) :
    Fin.contractNth j.castSucc op (Function.update v j.succ z) =
      Function.update (Fin.contractNth j.castSucc op v) j (op (v j.castSucc) z) := by
  ext q
  rcases lt_trichotomy q.val j.val with hq | hq | hq
  · rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
    update_simp [show q.castSucc ≠ j.succ by fin_index]
    rw [Fin.contractNth_apply_of_lt j.castSucc _ _ q hq]
  · rw [Fin.contractNth_apply_of_eq j.castSucc _ _ q hq, show q = j by fin_index]
    update_simp [show j.castSucc ≠ j.succ by fin_index]
  · rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]
    update_simp [show q.succ ≠ j.succ by fin_index]
    rw [Fin.contractNth_apply_of_gt j.castSucc _ _ q hq]

private lemma contractNth_comp_swap_of_lt_pred {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j p : Fin (m + 1)) (hjp : j.val + 1 < p.val) :
    Fin.contractNth j.castSucc op (v ∘ Equiv.swap p.castSucc p.succ) =
      Fin.contractNth j.castSucc op v ∘
        Equiv.swap ⟨p.val - 1, by omega⟩ p := by
  let p₀ : Fin (m + 1) := ⟨p.val - 1, by omega⟩
  have hp₀_cs : p₀.succ = p.castSucc := by fin_index [p₀]
  ext k
  rcases lt_trichotomy k.val j.val with hk | hk | hk
  · rw [Fin.contractNth_apply_of_lt j.castSucc _ _ k hk, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index), Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index [p₀]) (by fin_index),
      Fin.contractNth_apply_of_lt j.castSucc _ _ k hk]
  · rw [Fin.contractNth_apply_of_eq j.castSucc _ _ k hk, Function.comp_apply, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index),
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index), Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index [p₀]) (by fin_index),
      Fin.contractNth_apply_of_eq j.castSucc _ _ k hk]
  · rcases eq_or_ne k p₀ with hkp₀ | h1
    · rw [hkp₀, Fin.contractNth_apply_of_gt j.castSucc _ _ p₀ (by fin_index [p₀]),
        Function.comp_apply, hp₀_cs, Equiv.swap_apply_left, Function.comp_apply,
        Equiv.swap_apply_left, Fin.contractNth_apply_of_gt j.castSucc _ _ p (by fin_index)]
    · rcases eq_or_ne k p with hkp | h2
      · rw [hkp, Fin.contractNth_apply_of_gt j.castSucc _ _ p (by fin_index), Function.comp_apply,
          Equiv.swap_apply_right, Function.comp_apply, Equiv.swap_apply_right,
          Fin.contractNth_apply_of_gt j.castSucc _ _ p₀ (by fin_index [p₀]), hp₀_cs]
      · rw [Fin.contractNth_apply_of_gt j.castSucc _ _ k hk, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (by fin_index [p₀]) (by fin_index), Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.contractNth_apply_of_gt j.castSucc _ _ k hk]

private lemma contractNth_comp_swap_of_gt_succ {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j p : Fin (m + 1)) (hpj : p.val + 1 < j.val) :
    Fin.contractNth j.castSucc op (v ∘ Equiv.swap p.castSucc p.succ) =
      Fin.contractNth j.castSucc op v ∘
        Equiv.swap p ⟨p.val + 1, Nat.lt_trans hpj j.isLt⟩ := by
  let p₁ : Fin (m + 1) := ⟨p.val + 1, Nat.lt_trans hpj j.isLt⟩
  have hp₁_cs : p₁.castSucc = p.succ := by fin_index [p₁]
  ext k
  rcases lt_trichotomy k.val j.val with hk | hk | hk
  · rcases eq_or_ne k p with hkp | h1
    · rw [hkp, Fin.contractNth_apply_of_lt j.castSucc _ _ p (by fin_index), Function.comp_apply,
        Equiv.swap_apply_left, Function.comp_apply, Equiv.swap_apply_left,
        Fin.contractNth_apply_of_lt j.castSucc _ _ p₁ (by fin_index [p₁]), hp₁_cs]
    · rcases eq_or_ne k p₁ with hkp₁ | h2
      · rw [hkp₁, Fin.contractNth_apply_of_lt j.castSucc _ _ p₁ (by fin_index [p₁]),
          Function.comp_apply, hp₁_cs, Equiv.swap_apply_right, Function.comp_apply,
          Equiv.swap_apply_right, Fin.contractNth_apply_of_lt j.castSucc _ _ p (by fin_index)]
      · rw [Fin.contractNth_apply_of_lt j.castSucc _ _ k hk, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index [p₁]), Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.contractNth_apply_of_lt j.castSucc _ _ k hk]
  · rw [Fin.contractNth_apply_of_eq j.castSucc _ _ k hk, Function.comp_apply, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index),
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index), Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index [p₁]),
      Fin.contractNth_apply_of_eq j.castSucc _ _ k hk]
  · rw [Fin.contractNth_apply_of_gt j.castSucc _ _ k hk, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index), Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index [p₁]),
      Fin.contractNth_apply_of_gt j.castSucc _ _ k hk]

private lemma contractNth_comp_swap_of_eq_pred {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j p : Fin (m + 1)) (hjp : j.val + 1 = p.val) :
    Fin.contractNth j.castSucc op (v ∘ Equiv.swap p.castSucc p.succ) =
      Function.update ((v ∘ j.castSucc.succAbove) ∘ Equiv.swap p j) j
        (op (v j.castSucc) (((v ∘ j.castSucc.succAbove) ∘ Equiv.swap p j) j)) := by
  have hsp : j.castSucc.succAbove p = p.succ := Fin.succAbove_of_le_castSucc _ _ (by fin_index)
  have hsj : j.castSucc.succAbove j = p.castSucc :=
    (Fin.succAbove_of_le_castSucc _ _ le_rfl).trans (by fin_index)
  have hsw_sa : Equiv.swap p.castSucc p.succ ∘ j.castSucc.succAbove =
      j.castSucc.succAbove ∘ Equiv.swap p j := by
    rw [← hsj, ← hsp, Equiv.swap_comm,
      swap_comp_of_injective (Fin.succAbove_right_injective (p := j.castSucc))]
  rw [contractNth_eq_update_succAbove _ _ j j.castSucc (Or.inl rfl),
    Function.comp_assoc, hsw_sa, ← Function.comp_assoc]
  have hcs : Equiv.swap p.castSucc p.succ j.castSucc = j.castSucc :=
    Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)
  have hs : Equiv.swap p.castSucc p.succ j.succ = p.succ := by
    rw [show j.succ = p.castSucc by fin_index, Equiv.swap_apply_left]
  simp only [Function.comp_apply, hcs, hs, Equiv.swap_apply_right, hsp]

private lemma contractNth_comp_swap_of_eq {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j : Fin (m + 1)) :
    Fin.contractNth j.castSucc op (v ∘ Equiv.swap j.castSucc j.succ) =
      Function.update (v ∘ j.succ.succAbove) j (op (v j.succ) ((v ∘ j.succ.succAbove) j)) := by
  have hwj : (v ∘ j.succ.succAbove) j = v j.castSucc :=
    congrArg v (Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ)
  rw [contractNth_eq_update_succAbove _ _ j j.succ (Or.inr rfl), hwj]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ext k
  rcases eq_or_ne k j with rfl | hkj
  · update_simp
  · update_simp
    have h1' : j.succ.succAbove k ≠ j.castSucc := by
      rw [show j.castSucc = j.succ.succAbove j from
        (Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ).symm]
      exact (Fin.succAbove_right_injective (p := j.succ)).ne hkj
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1' (Fin.succAbove_ne j.succ k)]

private lemma contractNth_comp_swap_of_eq_succ {m : ℕ} (op : A → A → A) (v : Fin (m + 2) → A)
    (j p : Fin (m + 1)) (hpj : p.val + 1 = j.val) :
    Fin.contractNth j.castSucc op (v ∘ Equiv.swap p.castSucc p.succ) =
      Function.update ((v ∘ j.succ.succAbove) ∘ Equiv.swap p j) j
        (op (((v ∘ j.succ.succAbove) ∘ Equiv.swap p j) j) (v j.succ)) := by
  have hsp : j.succ.succAbove p = p.castSucc := Fin.succAbove_of_castSucc_lt _ _ (by fin_index)
  have hsj : j.succ.succAbove j = p.succ :=
    (Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ).trans (by fin_index)
  have hsw_sa : Equiv.swap p.castSucc p.succ ∘ j.succ.succAbove =
      j.succ.succAbove ∘ Equiv.swap p j := by
    rw [← hsp, ← hsj, swap_comp_of_injective (Fin.succAbove_right_injective (p := j.succ))]
  rw [contractNth_eq_update_succAbove _ _ j j.succ (Or.inr rfl),
    Function.comp_assoc, hsw_sa, ← Function.comp_assoc]
  have hcs : Equiv.swap p.castSucc p.succ j.castSucc = p.castSucc := by
    rw [show j.castSucc = p.succ by fin_index, Equiv.swap_apply_right]
  have hs : Equiv.swap p.castSucc p.succ j.succ = j.succ :=
    Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)
  simp only [Function.comp_apply, hcs, hs, Equiv.swap_apply_right, hsp]

private lemma tail_comp_swap_zero_one {m : ℕ} (v : Fin (m + 2) → A) :
    Function.update (Fin.tail (v ∘ Equiv.swap (0 : Fin (m + 2)) 1))
      ⟨0, Nat.succ_pos m⟩ (v 1) = Fin.tail v := by
  ext q
  cases q using Fin.cases with
  | zero => rfl
  | succ q' => update_simp [show q'.succ ≠ ⟨0, Nat.succ_pos m⟩ by fin_index]

private lemma init_comp_swap_last {m : ℕ} (v : Fin (m + 2) → A) :
    Fin.init (v ∘ Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) =
      Function.update (Fin.init v) (Fin.last m) (v (Fin.last (m + 1))) := by
  ext k
  rcases eq_or_ne k (Fin.last m) with rfl | hk
  · simp [Fin.init]
  · update_simp
    simp only [Fin.init, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)]

private lemma swap_last_of_ne_last {m : ℕ} (p : Fin (m + 1)) (hpl : p ≠ Fin.last m) :
    Equiv.swap p.castSucc p.succ (Fin.last (m + 1)) = Fin.last (m + 1) :=
  Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)

end ContractNthHelpers

section PermComplex

variable {R : Type u} {A : Type v} {M : Type w} [CommRing R] [RightPermRing A]
  [RightPermModule R A] [AddCommGroup M] [Module R M]

/-- Predicate on an `n`-multilinear map `f : Aⁿ → M` cut out by the five right Perm cochain
identities. -/
def IsPermCochain (B : RightPermBimodule R A M) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) : Prop :=
  (∀ (a : A) (γ : Equiv.Perm (Fin n)) (v : Fin n → A),
    B.lact a (f (v ∘ γ)) = B.lact a (f v)) ∧
  (∀ (v : Fin n → A) (i : Fin n), i.val ≠ 0 → ∀ b : A,
    f (Function.update v i (b * v i)) = f (Function.update v i (v i * b))) ∧
  (∀ (a b : A) (v : Fin n → A) (hn : 0 < n),
    B.lact a (f (Function.update v ⟨0, hn⟩ (v ⟨0, hn⟩ * b))) =
      B.lact a (f (Function.update v ⟨0, hn⟩ (b * v ⟨0, hn⟩)))) ∧
  (∀ (a b : A) (v : Fin n → A) (j : Fin n),
    B.lact (a * b) (f v) = B.lact (a * v j) (f (Function.update v j b))) ∧
  (∀ (a b : A) (v : Fin n → A) (j : Fin n) (hn : 0 < n),
    B.lact a (f (Function.update v j (v j * b))) =
      B.lact a (f (Function.update v ⟨0, hn⟩ (v ⟨0, hn⟩ * b))))

/-- The `R`-submodule `Cⁿ_{\mathrm{perm}}(A, M)` of right Perm `n`-cochains inside
`MultilinearMap R (fun _ : Fin n ↦ A) M`. -/
def permCochains (B : RightPermBimodule R A M) (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) where
  carrier := { f | B.IsPermCochain f }
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp,
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun a γ v ↦ ?_, fun v i hi b ↦ ?_, fun a b v hn ↦ ?_, fun a b v j ↦ ?_,
      fun a b v j hn ↦ ?_⟩
    · simp [hf.1 a γ v, hg.1 a γ v]
    · simp [hf.2.1 v i hi b, hg.2.1 v i hi b]
    · simp [hf.2.2.1 a b v hn, hg.2.2.1 a b v hn]
    · simp [hf.2.2.2.1 a b v j, hg.2.2.2.1 a b v j]
    · simp [hf.2.2.2.2 a b v j hn, hg.2.2.2.2 a b v j hn]
  smul_mem' r {f} hf := by
    refine ⟨fun a γ v ↦ ?_, fun v i hi b ↦ ?_, fun a b v hn ↦ ?_, fun a b v j ↦ ?_,
      fun a b v j hn ↦ ?_⟩
    · simp [hf.1 a γ v]
    · simp [hf.2.1 v i hi b]
    · simp [hf.2.2.1 a b v hn]
    · simp [hf.2.2.2.1 a b v j]
    · simp [hf.2.2.2.2 a b v j hn]

@[simp]
theorem mem_permCochains_iff (B : RightPermBimodule R A M) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) :
    f ∈ B.permCochains n ↔ B.IsPermCochain f := Iff.rfl

private lemma lact_coboundary_zero (B : RightPermBimodule R A M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M) (a : A) (v : Fin 1 → A) :
    B.lact a (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule 0 f v) = 0 := by
  rw [nonUnitalHochschildCoboundary_apply_eq]
  simp only [Fin.sum_univ_zero, add_zero, zero_add, Fin.last_zero, pow_one, neg_one_zsmul,
    toNonUnitalBimodule_lact, toNonUnitalBimodule_ract, map_add, map_neg,
    ← B.mul_lact, B.lact_ract_eq_mul_lact]
  have h0 : Fin.tail v = Fin.init v := by ext i; exact i.elim0
  rw [h0, add_neg_cancel]

private lemma permCochains_zero_coboundary (B : RightPermBimodule R A M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) M) :
    B.IsPermCochain (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule 0 f) := by
  refine ⟨fun a γ v ↦ ?_, fun v i hi _ ↦ ?_, fun a b v _ ↦ ?_, fun a b v j ↦ ?_,
    fun a b v j _ ↦ ?_⟩
  · rw [lact_coboundary_zero, lact_coboundary_zero]
  · exfalso; exact hi (Fin.val_eq_of_eq (Fin.eq_zero i))
  · rw [lact_coboundary_zero, lact_coboundary_zero]
  · rw [lact_coboundary_zero, lact_coboundary_zero]
  · rw [lact_coboundary_zero, lact_coboundary_zero]

private lemma perm_lact_swap_mul_right (B : RightPermBimodule R A M) {m : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (c z : A) (w : Fin (m + 1) → A) (p q : Fin (m + 1)) (hpq : p ≠ q) :
    B.lact c (f (Function.update w q (w q * z))) =
      B.lact c (f (Function.update (w ∘ Equiv.swap p q) q ((w ∘ Equiv.swap p q) q * z))) := by
  obtain ⟨h1, _, _, _, h5⟩ := hf
  have hupd : Function.update w p (w p * z) ∘ Equiv.swap p q =
      Function.update (w ∘ Equiv.swap p q) q ((w ∘ Equiv.swap p q) q * z) := by
    ext i
    simp only [Function.comp_apply, Function.update_apply, Equiv.swap_apply_def]
    split_ifs <;> grind
  rw [h5 c z w q (Nat.succ_pos m), ← h5 c z w p (Nat.succ_pos m),
    ← h1 c (Equiv.swap p q) (Function.update w p (w p * z)), hupd]

private lemma permCochains_succ_cond2 (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (v : Fin (m + 2) → A) (i : Fin (m + 2)) (hi : i.val ≠ 0) (b : A) :
    nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (Function.update v i (b * v i)) =
      nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (Function.update v i (v i * b)) := by
  obtain ⟨_, h2, h3, _, _⟩ := hf
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ k =>
    rw [nonUnitalHochschildCoboundary_apply_eq, nonUnitalHochschildCoboundary_apply_eq]
    simp only [toNonUnitalBimodule_lact, toNonUnitalBimodule_ract,
      Function.update_of_ne (Fin.succ_ne_zero k).symm]
    have hhead : B.lact (v 0) (f (Fin.tail (Function.update v k.succ (b * v k.succ)))) =
        B.lact (v 0) (f (Fin.tail (Function.update v k.succ (v k.succ * b)))) := by
      rw [tail_update_succ, tail_update_succ]
      cases k using Fin.cases with
      | zero => exact (h3 (v 0) b (Fin.tail v) (Nat.succ_pos m)).symm
      | succ k' => exact congrArg (B.lact (v 0)) (h2 (Fin.tail v) k'.succ (Nat.succ_ne_zero _) b)
    have htail :
        B.ract (f (Fin.init (Function.update v k.succ (b * v k.succ))))
          (Function.update v k.succ (b * v k.succ) (Fin.last (m + 1))) =
        B.ract (f (Fin.init (Function.update v k.succ (v k.succ * b))))
          (Function.update v k.succ (v k.succ * b) (Fin.last (m + 1))) := by
      by_cases hkl : k.succ = Fin.last (m + 1)
      · rw [hkl, init_update_last, init_update_last]
        update_simp
        exact B.ract_mul_comm _ b (v (Fin.last (m + 1)))
      · have hlt : k.succ.val < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp k.succ.isLt) (Fin.val_ne_of_ne hkl)
        have hk0 : Fin.init v ⟨k.succ.val, hlt⟩ = v k.succ := rfl
        rw [init_update_of_lt _ _ _ hlt, init_update_of_lt _ _ _ hlt]
        update_simp [Ne.symm hkl]
        rw [← hk0, h2 (Fin.init v) ⟨k.succ.val, hlt⟩ (Nat.succ_ne_zero _) b]
    have hmid : ∀ j : Fin (m + 1),
        f (Fin.contractNth j.castSucc (· * ·) (Function.update v k.succ (b * v k.succ))) =
          f (Fin.contractNth j.castSucc (· * ·) (Function.update v k.succ (v k.succ * b))) := by
      intro j
      rcases lt_trichotomy j k with hj | rfl | hj
      · have hwk : Fin.contractNth j.castSucc (· * ·) v k = v k.succ :=
          Fin.contractNth_apply_of_gt j.castSucc _ _ k hj
        rw [contractNth_update_of_gt _ v j k _ hj, contractNth_update_of_gt _ v j k _ hj, ← hwk]
        exact h2 _ k (lt_of_le_of_lt (Nat.zero_le _) hj).ne' b
      · rw [contractNth_update_of_succ_eq, contractNth_update_of_succ_eq,
          RightPermRing.mul_right_comm' (v j.castSucc) b (v j.succ)]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hj' | hj'
        · have hjcs : j.castSucc = k.succ := Fin.ext hj'.symm
          have hbase : (Fin.contractNth j.castSucc (· * ·) v) j = v j.castSucc * v j.succ :=
            Fin.contractNth_apply_of_eq j.castSucc _ _ j rfl
          rw [← hjcs, contractNth_update_of_eq, contractNth_update_of_eq,
            mul_assoc b (v j.castSucc) (v j.succ),
            RightPermRing.mul_right_comm (v j.castSucc) b (v j.succ), ← hbase]
          exact h2 _ j (by omega) b
        · have hkj : k.succ.val < j.val := hj'
          have hwk : Fin.contractNth j.castSucc (· * ·) v ⟨k.val + 1, Nat.lt_trans hkj j.isLt⟩ =
              v k.succ :=
            Fin.contractNth_apply_of_lt j.castSucc _ _ ⟨k.val + 1, Nat.lt_trans hkj j.isLt⟩ hkj
          rw [contractNth_update_of_lt _ v j k.succ _ hkj,
            contractNth_update_of_lt _ v j k.succ _ hkj, ← hwk]
          exact h2 _ ⟨k.val + 1, Nat.lt_trans hkj j.isLt⟩ (Nat.succ_ne_zero _) b
    rw [hhead, htail]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hmid j)

private lemma lact_coboundary_succ_eq (B : RightPermBimodule R A M) (m : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M) (c : A) (v : Fin (m + 2) → A) :
    B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f v) =
      B.lact (c * v 0) (f (Fin.tail v)) +
        (∑ j : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
          B.lact c (f (Fin.contractNth j.castSucc (· * ·) v))) +
        (-1 : ℤ) ^ (m + 2) • B.lact (c * v (Fin.last (m + 1))) (f (Fin.init v)) := by
  rw [nonUnitalHochschildCoboundary_apply_eq]
  simp only [toNonUnitalBimodule_lact, toNonUnitalBimodule_ract, map_add, map_sum, map_zsmul,
    ← B.mul_lact, B.lact_ract_eq_mul_lact]

private lemma perm_lact_update_swap_mul (B : RightPermBimodule R A M) {m : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (c z : A) (w : Fin (m + 1) → A) (i : Fin (m + 1)) :
    B.lact c (f (Function.update w i (z * w i))) =
      B.lact c (f (Function.update w i (w i * z))) := by
  obtain ⟨_, h2, h3, _, _⟩ := hf
  cases i using Fin.cases with
  | zero => exact (h3 c z w (Nat.succ_pos m)).symm
  | succ i' => exact congrArg (B.lact c) (h2 w i'.succ (Nat.succ_ne_zero _) z)

private lemma perm_lact_contractNth_swap_mid (B : RightPermBimodule R A M) {m : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (c : A) (p j : Fin (m + 1)) (v : Fin (m + 2) → A) :
    B.lact c (f (Fin.contractNth j.castSucc (· * ·) (v ∘ Equiv.swap p.castSucc p.succ))) =
      B.lact c (f (Fin.contractNth j.castSucc (· * ·) v)) := by
  have ⟨h1, _, _, _, _⟩ := hf
  by_cases hjp1 : j.val + 1 < p.val
  · rw [contractNth_comp_swap_of_lt_pred _ v j p hjp1, h1]
  · by_cases hjp_eq1 : j.val + 1 = p.val
    · have hw0 : Fin.contractNth j.castSucc (· * ·) v =
          Function.update (v ∘ j.castSucc.succAbove) j
            (v j.castSucc * (v ∘ j.castSucc.succAbove) j) := by
        rw [show (v ∘ j.castSucc.succAbove) j = v j.succ from
          congrArg v (Fin.succAbove_of_le_castSucc _ _ le_rfl)]
        exact contractNth_eq_update_succAbove _ v j j.castSucc (Or.inl rfl)
      rw [hw0, contractNth_comp_swap_of_eq_pred _ v j p hjp_eq1,
        perm_lact_update_swap_mul B hf c (v j.castSucc) (v ∘ j.castSucc.succAbove) j,
        perm_lact_update_swap_mul B hf c (v j.castSucc)
          ((v ∘ j.castSucc.succAbove) ∘ Equiv.swap p j) j]
      exact (perm_lact_swap_mul_right B hf c (v j.castSucc) _ p j
        (Fin.ext_iff.not.mpr (by omega))).symm
    · by_cases hjp_eq : j = p
      · subst hjp_eq
        have hw0 : Fin.contractNth j.castSucc (· * ·) v =
            Function.update (v ∘ j.succ.succAbove) j
              ((v ∘ j.succ.succAbove) j * v j.succ) := by
          rw [show (v ∘ j.succ.succAbove) j = v j.castSucc from
            congrArg v (Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ)]
          exact contractNth_eq_update_succAbove _ v j j.succ (Or.inr rfl)
        rw [hw0, contractNth_comp_swap_of_eq _ v j]
        exact perm_lact_update_swap_mul B hf c (v j.succ) (v ∘ j.succ.succAbove) j
      · by_cases hpj_eq1 : p.val + 1 = j.val
        · have hw0 : Fin.contractNth j.castSucc (· * ·) v =
              Function.update (v ∘ j.succ.succAbove) j
                ((v ∘ j.succ.succAbove) j * v j.succ) := by
            rw [show (v ∘ j.succ.succAbove) j = v j.castSucc from
              congrArg v (Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ)]
            exact contractNth_eq_update_succAbove _ v j j.succ (Or.inr rfl)
          rw [hw0, contractNth_comp_swap_of_eq_succ _ v j p hpj_eq1]
          exact (perm_lact_swap_mul_right B hf c (v j.succ) _ p j
            (Fin.ext_iff.not.mpr (by omega))).symm
        · have hpj_lt : p.val + 1 < j.val := by have := Fin.val_ne_of_ne hjp_eq; omega
          rw [contractNth_comp_swap_of_gt_succ _ v j p hpj_lt, h1]

private lemma permCochains_succ_swap (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (c : A) (p : Fin (m + 1)) (v : Fin (m + 2) → A) :
    B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (v ∘ Equiv.swap p.castSucc p.succ)) =
      B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f v) := by
  have ⟨h1, _, _, h4, _⟩ := hf
  rw [lact_coboundary_succ_eq, lact_coboundary_succ_eq]
  have hhead :
      B.lact (c * (v ∘ Equiv.swap p.castSucc p.succ) 0)
          (f (Fin.tail (v ∘ Equiv.swap p.castSucc p.succ))) =
        B.lact (c * v 0) (f (Fin.tail v)) := by
    cases p using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      have h := h4 c (v 1) (Fin.tail (v ∘ Equiv.swap (0 : Fin (m + 2)) 1)) ⟨0, Nat.succ_pos m⟩
      rwa [show Fin.tail (v ∘ Equiv.swap (0 : Fin (m + 2)) 1) ⟨0, Nat.succ_pos m⟩ = v 0 from rfl,
        tail_comp_swap_zero_one] at h
    | succ q =>
      have h0 : (v ∘ Equiv.swap q.succ.castSucc q.succ.succ) 0 = v 0 := by
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      have ht : Fin.tail (v ∘ Equiv.swap q.succ.castSucc q.succ.succ) =
          Fin.tail v ∘ Equiv.swap q.castSucc q.succ := by
        change (v ∘ Equiv.swap q.castSucc.succ q.succ.succ) ∘ Fin.succ =
          (v ∘ Fin.succ) ∘ Equiv.swap q.castSucc q.succ
        rw [Function.comp_assoc, swap_comp_of_injective (Fin.succ_injective _), Function.comp_assoc]
      rw [h0, ht, h1]
  have htail :
      B.lact (c * (v ∘ Equiv.swap p.castSucc p.succ) (Fin.last (m + 1)))
          (f (Fin.init (v ∘ Equiv.swap p.castSucc p.succ))) =
        B.lact (c * v (Fin.last (m + 1))) (f (Fin.init v)) := by
    by_cases hpl : p = Fin.last m
    · subst hpl
      rw [Fin.succ_last, Function.comp_apply, Equiv.swap_apply_right, init_comp_swap_last]
      exact (h4 c (v (Fin.last (m + 1))) (Fin.init v) (Fin.last m)).symm
    · have hlt : p.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) (Fin.val_ne_of_ne hpl)
      let p₀ : Fin (m + 1) := ⟨p.val, Nat.lt_succ_of_lt hlt⟩
      let p₁ : Fin (m + 1) := ⟨p.val + 1, Nat.succ_lt_succ hlt⟩
      have hi : Fin.init (v ∘ Equiv.swap p.castSucc p.succ) = Fin.init v ∘ Equiv.swap p₀ p₁ := by
        change (v ∘ Equiv.swap p₀.castSucc p₁.castSucc) ∘ Fin.castSucc =
          (v ∘ Fin.castSucc) ∘ Equiv.swap p₀ p₁
        rw [Function.comp_assoc, swap_comp_of_injective (Fin.castSucc_injective _),
          Function.comp_assoc]
      rw [Function.comp_apply, swap_last_of_ne_last p hpl, hi, h1]
  rw [hhead, htail]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (perm_lact_contractNth_swap_mid B hf c p j v)

private lemma permCochains_succ_swap_lt (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (c : A) (d : ℕ) :
    ∀ (p q : Fin (m + 2)), p < q → q.val - p.val ≤ d → ∀ v : Fin (m + 2) → A,
      B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
          (v ∘ Equiv.swap p q)) =
        B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f v) := by
  induction d with
  | zero => intro p q hpq hd; exfalso; have : p.val < q.val := hpq; omega
  | succ d ih =>
    intro p q hpq hd v
    have hpq' : p.val < q.val := hpq
    by_cases h1 : q.val = p.val + 1
    · let p' : Fin (m + 1) := ⟨p.val, by omega⟩
      rw [show p = p'.castSucc from rfl, show q = p'.succ from Fin.ext h1]
      exact permCochains_succ_swap B m hf c p' v
    · let p₁ : Fin (m + 2) := ⟨p.val + 1, by omega⟩
      have hp_lt : p < p₁ := Nat.lt_succ_self p.val
      have hp₁_lt : p₁ < q := by change p.val + 1 < q.val; omega
      have hsw : Equiv.swap p q = Equiv.swap p p₁ * Equiv.swap p₁ q * Equiv.swap p p₁ := by
        refine Equiv.Perm.ext fun x ↦ ?_
        have hpp₁ : p ≠ p₁ := hp_lt.ne
        have hp₁q : p₁ ≠ q := hp₁_lt.ne
        have hpq_ne : p ≠ q := hpq.ne
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        split_ifs <;> grind
      have hcomp : v ∘ Equiv.swap p q =
          (((v ∘ Equiv.swap p p₁) ∘ Equiv.swap p₁ q) ∘ Equiv.swap p p₁) := by
        rw [hsw]; rfl
      rw [hcomp, ih p p₁ hp_lt (by omega), ih p₁ q hp₁_lt (by omega), ih p p₁ hp_lt (by omega)]

private lemma permCochains_succ_cond1 (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (c : A) (γ : Equiv.Perm (Fin (m + 2))) :
    ∀ v : Fin (m + 2) → A,
      B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f (v ∘ γ)) =
        B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f v) := by
  have hswap : ∀ (a b : Fin (m + 2)) (v : Fin (m + 2) → A),
      B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
          (v ∘ Equiv.swap a b)) =
        B.lact c (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f v) := by
    intro a b v
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact permCochains_succ_swap_lt B m hf c (b.val - a.val) a b hab le_rfl v
    · simp
    · rw [Equiv.swap_comm]
      exact permCochains_succ_swap_lt B m hf c (a.val - b.val) b a hab le_rfl v
  induction γ using Equiv.Perm.swap_induction_on with
  | one => intro v; rfl
  | swap_mul τ a b _ ih =>
    intro v
    have hcomp : v ∘ (Equiv.swap a b * τ) = (v ∘ Equiv.swap a b) ∘ τ := rfl
    rw [hcomp, ih (v ∘ Equiv.swap a b), hswap a b v]

private lemma permCochains_succ_cond3 (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (a b : A) (v : Fin (m + 2) → A) :
    B.lact a (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (Function.update v 0 (v 0 * b))) =
      B.lact a (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (Function.update v 0 (b * v 0))) := by
  obtain ⟨_, _, h3, _, _⟩ := hf
  rw [lact_coboundary_succ_eq, lact_coboundary_succ_eq]
  have hhead :
      B.lact (a * (Function.update v 0 (v 0 * b)) 0)
          (f (Fin.tail (Function.update v 0 (v 0 * b)))) =
        B.lact (a * (Function.update v 0 (b * v 0)) 0)
          (f (Fin.tail (Function.update v 0 (b * v 0)))) := by
    simp only [Function.update_self, tail_update_zero, RightPermRing.mul_right_comm' a (v 0) b]
  have htail :
      B.lact (a * (Function.update v 0 (v 0 * b)) (Fin.last (m + 1)))
          (f (Fin.init (Function.update v 0 (v 0 * b)))) =
        B.lact (a * (Function.update v 0 (b * v 0)) (Fin.last (m + 1)))
          (f (Fin.init (Function.update v 0 (b * v 0)))) := by
    rw [init_update_zero, init_update_zero]
    update_simp [Fin.last_pos.ne']
    exact h3 (a * v (Fin.last (m + 1))) b (Fin.init v) (Nat.succ_pos m)
  have hmid : ∀ j : Fin (m + 1),
      B.lact a (f (Fin.contractNth j.castSucc (· * ·) (Function.update v 0 (v 0 * b)))) =
        B.lact a (f (Fin.contractNth j.castSucc (· * ·) (Function.update v 0 (b * v 0)))) := by
    intro j
    let w := Fin.contractNth j.castSucc (· * ·) v
    cases j using Fin.cases with
    | zero =>
      have hw0 : w 0 = v 0 * v 1 := Fin.contractNth_apply_of_eq (0 : Fin (m + 2)) _ _ 0 rfl
      have hmul1 : (v 0 * b) * v 1 = w 0 * b := by
        rw [hw0, RightPermRing.mul_right_comm (v 0) b (v 1)]
      have hmul2 : (b * v 0) * v 1 = b * w 0 := by
        rw [hw0, mul_assoc, RightPermRing.mul_right_comm' b (v 0) (v 1)]
      change B.lact a (f (Fin.contractNth (0 : Fin (m + 1)).castSucc (· * ·)
          (Function.update v (0 : Fin (m + 1)).castSucc (v 0 * b)))) =
        B.lact a (f (Fin.contractNth (0 : Fin (m + 1)).castSucc (· * ·)
          (Function.update v (0 : Fin (m + 1)).castSucc (b * v 0))))
      rw [contractNth_update_of_eq, contractNth_update_of_eq]
      simp only [Fin.succ_zero_eq_one, hmul1, hmul2]
      exact h3 a b w (Nat.succ_pos m)
    | succ j' =>
      have hw0 : w 0 = v 0 := Fin.contractNth_apply_of_lt j'.succ.castSucc _ _ 0 (Nat.succ_pos _)
      rw [contractNth_update_of_lt _ v j'.succ 0 _ (Nat.succ_pos _),
        contractNth_update_of_lt _ v j'.succ 0 _ (Nat.succ_pos _)]
      change B.lact a (f (Function.update w 0 (v 0 * b))) =
        B.lact a (f (Function.update w 0 (b * v 0)))
      rw [← hw0]
      exact h3 a b w (Nat.succ_pos m)
  rw [hhead, htail]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hmid j)

private lemma perm_lact_mul_update_mul (B : RightPermBimodule R A M) {m : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (x y u z : A) (w : Fin (m + 1) → A) (j : Fin (m + 1)) :
    B.lact (x * y) (f (Function.update w j (u * z))) =
      B.lact ((x * y) * u) (f (Function.update w j z)) := by
  obtain ⟨_, _, _, h4, _⟩ := hf
  have h1 := h4 x y (Function.update w j (u * z)) j
  have h2 := h4 (x * u) z (Function.update w j y) j
  simp only [Function.update_self, Function.update_idem] at h1 h2
  rw [h1, ← mul_assoc x u z, h2, RightPermRing.mul_right_comm x u y]

private lemma perm_lact_mul_removeNth_eq_zero (B : RightPermBimodule R A M) {m : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (c : A) (v : Fin (m + 2) → A) (k : Fin (m + 2)) :
    B.lact (c * v k) (f (k.removeNth v)) = B.lact (c * v 0) (f (Fin.tail v)) := by
  obtain ⟨_, _, _, h4, _⟩ := hf
  induction k using Fin.induction with
  | zero => rfl
  | succ k' ih =>
    have hk_val : (k'.succ.removeNth v) k' = v k'.castSucc := by simp [Fin.removeNth_apply]
    have h := h4 c (v k'.succ) (k'.succ.removeNth v) k'
    rw [hk_val, update_removeNth_succ] at h
    exact h.trans ih

private lemma lact_mul_coboundary_succ (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (x y : A) (v : Fin (m + 2) → A) :
    B.lact (x * y) (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f v) =
      (1 + (∑ j : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + 1)) + (-1 : ℤ) ^ (m + 2)) •
        B.lact ((x * y) * v 0) (f (Fin.tail v)) := by
  rw [lact_coboundary_succ_eq]
  have hlast : B.lact ((x * y) * v (Fin.last (m + 1))) (f (Fin.init v)) =
      B.lact ((x * y) * v 0) (f (Fin.tail v)) := by
    simpa [Fin.init] using
      perm_lact_mul_removeNth_eq_zero B hf (x * y) v (Fin.last (m + 1))
  have hmid : ∀ j : Fin (m + 1),
      B.lact (x * y) (f (Fin.contractNth j.castSucc (· * ·) v)) =
        B.lact ((x * y) * v 0) (f (Fin.tail v)) := by
    intro j
    rw [contractNth_eq_update_succAbove _ v j j.succ (Or.inr rfl)]
    change B.lact (x * y) (f (Function.update (j.succ.removeNth v) j
      (v j.castSucc * v j.succ))) = _
    rw [perm_lact_mul_update_mul B hf x y (v j.castSucc) (v j.succ) (j.succ.removeNth v) j,
      update_removeNth_succ]
    exact perm_lact_mul_removeNth_eq_zero B hf (x * y) v j.castSucc
  rw [hlast]
  simp only [hmid, ← Finset.sum_smul, add_smul, one_smul]

private lemma permCochains_succ_cond4 (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (a b : A) (v : Fin (m + 2) → A) (j : Fin (m + 2)) :
    B.lact (a * b) (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f v) =
      B.lact (a * v j) (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (Function.update v j b)) := by
  have ⟨_, _, _, h4, _⟩ := hf
  rw [lact_mul_coboundary_succ B m hf a b v,
    lact_mul_coboundary_succ B m hf a (v j) (Function.update v j b)]
  congr 1
  cases j using Fin.cases with
  | zero => simp [RightPermRing.mul_right_comm a b (v 0)]
  | succ k =>
    rw [tail_update_succ]
    update_simp [(Fin.succ_ne_zero k).symm]
    have htv : Fin.tail v k = v k.succ := rfl
    rw [RightPermRing.mul_right_comm a (v k.succ) (v 0), ← htv,
      ← h4 (a * v 0) b (Fin.tail v) k, RightPermRing.mul_right_comm a b (v 0)]

private lemma permCochains_succ_cond5 (B : RightPermBimodule R A M) (m : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) M} (hf : B.IsPermCochain f)
    (a b : A) (v : Fin (m + 2) → A) (j : Fin (m + 2)) :
    B.lact a (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (Function.update v j (v j * b))) =
      B.lact a (nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule (m + 1) f
        (Function.update v 0 (v 0 * b))) := by
  have ⟨_, _, _, h4, h5⟩ := hf
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    rw [lact_coboundary_succ_eq, lact_coboundary_succ_eq]
    have hhead :
        B.lact (a * (Function.update v k.succ (v k.succ * b)) 0)
            (f (Fin.tail (Function.update v k.succ (v k.succ * b)))) =
          B.lact (a * (Function.update v 0 (v 0 * b)) 0)
            (f (Fin.tail (Function.update v 0 (v 0 * b)))) := by
      have htvk : Fin.tail v k = v k.succ := rfl
      rw [tail_update_succ, tail_update_zero]
      update_simp [(Fin.succ_ne_zero k).symm]
      rw [← htvk, perm_lact_mul_update_mul B hf a (v 0) (Fin.tail v k) b (Fin.tail v) k,
        ← h4 (a * v 0) b (Fin.tail v) k, mul_assoc]
    have htail :
        B.lact (a * (Function.update v k.succ (v k.succ * b)) (Fin.last (m + 1)))
            (f (Fin.init (Function.update v k.succ (v k.succ * b)))) =
          B.lact (a * (Function.update v 0 (v 0 * b)) (Fin.last (m + 1)))
            (f (Fin.init (Function.update v 0 (v 0 * b)))) := by
      rw [init_update_zero]
      update_simp [Fin.last_pos.ne']
      by_cases hkl : k.succ = Fin.last (m + 1)
      · have hiv0 : Fin.init v 0 = v 0 := rfl
        rw [hkl, init_update_last]
        update_simp
        rw [← hiv0, ← mul_assoc, h4 (a * v (Fin.last (m + 1))) b (Fin.init v) 0,
          ← perm_lact_mul_update_mul B hf a (v (Fin.last (m + 1))) (Fin.init v 0) b (Fin.init v) 0]
      · have hlt : k.succ.val < m + 1 :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp k.succ.isLt) (Fin.val_ne_of_ne hkl)
        have hivk : Fin.init v ⟨k.succ.val, hlt⟩ = v k.succ := rfl
        have hiv0 : Fin.init v 0 = v 0 := rfl
        rw [init_update_of_lt _ _ _ hlt]
        update_simp [Ne.symm hkl]
        rw [← hivk, ← hiv0]
        exact h5 (a * v (Fin.last (m + 1))) b (Fin.init v) ⟨k.succ.val, hlt⟩ (Nat.succ_pos m)
    have hmid : ∀ i : Fin (m + 1),
        B.lact a (f (Fin.contractNth i.castSucc (· * ·)
            (Function.update v k.succ (v k.succ * b)))) =
          B.lact a (f (Fin.contractNth i.castSucc (· * ·)
            (Function.update v 0 (v 0 * b)))) := by
      intro i
      let w := Fin.contractNth i.castSucc (· * ·) v
      have hwR : Fin.contractNth i.castSucc (· * ·) (Function.update v 0 (v 0 * b)) =
          Function.update w 0 (w 0 * b) := by
        cases i using Fin.cases with
        | zero =>
          have hw0 : w 0 = v 0 * v 1 := Fin.contractNth_apply_of_eq (0 : Fin (m + 2)) _ _ 0 rfl
          change Fin.contractNth (0 : Fin (m + 1)).castSucc (· * ·)
              (Function.update v (0 : Fin (m + 1)).castSucc (v 0 * b)) =
            Function.update w 0 (w 0 * b)
          rw [contractNth_update_of_eq]
          simp only [Fin.succ_zero_eq_one, hw0, RightPermRing.mul_right_comm (v 0) b (v 1)]
          rfl
        | succ i' =>
          have hw0 : w 0 = v 0 :=
            Fin.contractNth_apply_of_lt i'.succ.castSucc _ _ 0 (Nat.succ_pos _)
          rw [contractNth_update_of_lt _ v i'.succ 0 _ (Nat.succ_pos _)]
          change Function.update w 0 (v 0 * b) = Function.update w 0 (w 0 * b)
          rw [hw0]
      rw [hwR]
      rcases lt_trichotomy i k with hi | rfl | hi
      · have hwk : w k = v k.succ := Fin.contractNth_apply_of_gt i.castSucc _ _ k hi
        rw [contractNth_update_of_gt _ v i k _ hi, ← hwk]
        exact h5 a b w k (Nat.succ_pos m)
      · have hwi : w i = v i.castSucc * v i.succ := Fin.contractNth_apply_of_eq i.castSucc _ _ i rfl
        rw [contractNth_update_of_succ_eq, ← mul_assoc (v i.castSucc) (v i.succ) b, ← hwi]
        exact h5 a b w i (Nat.succ_pos m)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hi' | hi'
        · have hics : i.castSucc = k.succ := Fin.ext hi'.symm
          have hwi : w i = v i.castSucc * v i.succ :=
            Fin.contractNth_apply_of_eq i.castSucc _ _ i rfl
          rw [← hics, contractNth_update_of_eq,
            RightPermRing.mul_right_comm (v i.castSucc) b (v i.succ), ← hwi]
          exact h5 a b w i (Nat.succ_pos m)
        · have hki : k.succ.val < i.val := hi'
          let k1 : Fin (m + 1) := ⟨k.val + 1, Nat.lt_trans hki i.isLt⟩
          have hwk : w k1 = v k.succ := Fin.contractNth_apply_of_lt i.castSucc _ _ k1 hki
          rw [contractNth_update_of_lt _ v i k.succ _ hki, ← hwk]
          exact h5 a b w k1 (Nat.succ_pos m)
    rw [hhead, htail]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hmid j)

/-- The non-unital Hochschild coboundary preserves the submodule `B.permCochains` of right Perm
cochains in every degree. -/
theorem nonUnitalHochschildCoboundary_mem_permCochains (B : RightPermBimodule R A M) (n : ℕ)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M} (hf : f ∈ B.permCochains n) :
    nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule n f ∈ B.permCochains (n + 1) := by
  cases n with
  | zero => exact permCochains_zero_coboundary B f
  | succ m =>
    refine ⟨fun a γ v ↦ permCochains_succ_cond1 B m hf a γ v,
      fun v i hi b ↦ permCochains_succ_cond2 B m hf v i hi b,
      fun a b v _ ↦ permCochains_succ_cond3 B m hf a b v,
      fun a b v j ↦ permCochains_succ_cond4 B m hf a b v j,
      fun a b v j _ ↦ permCochains_succ_cond5 B m hf a b v j⟩

/-- The degree-`n` right Perm coboundary `δ^n_{\mathrm{perm}} : C^n_{\mathrm{perm}}(A, M) →ₗ[R]
C^{n+1}_{\mathrm{perm}}(A, M)` obtained by restricting `nonUnitalHochschildCoboundary`. -/
def permCoboundary (B : RightPermBimodule R A M) (n : ℕ) :
    B.permCochains n →ₗ[R] B.permCochains (n + 1) :=
  ((nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule n).domRestrict
    (B.permCochains n)).codRestrict
    (B.permCochains (n + 1))
    (fun f ↦ B.nonUnitalHochschildCoboundary_mem_permCochains n f.property)

@[simp, grind =]
theorem coe_permCoboundary_apply (B : RightPermBimodule R A M) {n : ℕ} (f : B.permCochains n) :
    ((B.permCoboundary n f : B.permCochains (n + 1)) :
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) =
      nonUnitalHochschildCoboundary R A M B.toNonUnitalBimodule n f := rfl

@[simp]
theorem permCoboundary_permCoboundary (B : RightPermBimodule R A M) (n : ℕ)
    (f : B.permCochains n) :
    B.permCoboundary (n + 1) (B.permCoboundary n f) = 0 :=
  Subtype.ext (nonUnitalHochschildCoboundary_nonUnitalHochschildCoboundary
    B.toNonUnitalBimodule n f)

theorem permCoboundary_comp_permCoboundary (B : RightPermBimodule R A M) (n : ℕ) :
    (B.permCoboundary (n + 1)).comp (B.permCoboundary n) = 0 :=
  LinearMap.ext (B.permCoboundary_permCoboundary n)

/-- The right Perm cochain complex `(C^*_{\mathrm{perm}}(A, M), δ_{\mathrm{perm}})` in
`ModuleCat R`. -/
def permCochainComplex (B : RightPermBimodule R A M) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (B.permCochains n))
    (fun n ↦ ModuleCat.ofHom (B.permCoboundary n))
    (fun n ↦ ModuleCat.hom_ext (B.permCoboundary_comp_permCoboundary n))

/-- Identification of the degree-`n` object of `B.permCochainComplex` with `B.permCochains n`. -/
def permCochainComplexXIso (B : RightPermBimodule R A M) (n : ℕ) :
    (B.permCochainComplex).X n ≅ ModuleCat.of R (B.permCochains n) :=
  Iso.refl _

@[reassoc, elementwise]
theorem permCochainComplex_d (B : RightPermBimodule R A M) (n : ℕ) :
    (B.permCochainComplex).d n (n + 1) ≫ (B.permCochainComplexXIso (n + 1)).hom =
      (B.permCochainComplexXIso n).hom ≫ ModuleCat.ofHom (B.permCoboundary n) := by
  simp [permCochainComplex, permCochainComplexXIso]

/-- Degree-`n` right Perm cocycles `Z^n_{\mathrm{perm}}(A, M) := ker δ^n_{\mathrm{perm}}`. -/
def permCocycles (B : RightPermBimodule R A M) (n : ℕ) :
    Submodule R (B.permCochains n) :=
  LinearMap.ker (B.permCoboundary n)

@[simp, grind =]
theorem mem_permCocycles_iff (B : RightPermBimodule R A M) {n : ℕ} (f : B.permCochains n) :
    f ∈ B.permCocycles n ↔ B.permCoboundary n f = 0 :=
  LinearMap.mem_ker

/-- Degree-`n` right Perm coboundaries (`⊥` in degree `0`, `range δ^n_{\mathrm{perm}}` in degree
`n + 1`). -/
def permCoboundaries (B : RightPermBimodule R A M) :
    (n : ℕ) → Submodule R (B.permCochains n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (B.permCoboundary n)

@[simp]
theorem permCoboundaries_zero (B : RightPermBimodule R A M) : B.permCoboundaries 0 = ⊥ := rfl

@[simp]
theorem permCoboundaries_succ (B : RightPermBimodule R A M) (n : ℕ) :
    B.permCoboundaries (n + 1) = LinearMap.range (B.permCoboundary n) := rfl

/-- Degree-`n` right Perm cohomology `H^n_{\mathrm{perm}}(A, M)`. -/
abbrev permCohomology (B : RightPermBimodule R A M) (n : ℕ) :
    ModuleCat.{max v w} R :=
  (B.permCochainComplex).homology n

theorem mem_permCocycles_iff_complex (B : RightPermBimodule R A M) (n : ℕ)
    (f : B.permCochains n) :
    f ∈ B.permCocycles n ↔
      (B.permCochainComplex).d n (n + 1) ((B.permCochainComplexXIso n).inv f) = 0 := by
  rw [mem_permCocycles_iff,
    (B.permCochainComplex).moduleCat_d_inv_eq_zero_iff
      B.permCoboundary B.permCochainComplex_d]

theorem mem_permCoboundaries_iff_complex (B : RightPermBimodule R A M) (n : ℕ)
    (f : B.permCochains n) :
    f ∈ B.permCoboundaries n ↔
      ∃ y : (B.permCochainComplex).X ((ComplexShape.up ℕ).prev n),
        (B.permCochainComplex).d ((ComplexShape.up ℕ).prev n) n y =
          (B.permCochainComplexXIso n).inv f :=
  (B.permCochainComplex).moduleCat_mem_iff_exists_d_eq_inv
    B.permCoboundaries B.permCoboundary B.permCochainComplex_d
    B.permCoboundaries_zero B.permCoboundaries_succ n f

namespace permCohomology

/-- The cohomology class of a right Perm cocycle. -/
def mk (B : RightPermBimodule R A M) (n : ℕ) :
    B.permCocycles n →ₗ[R] B.permCohomology n :=
  (B.permCochainComplex).moduleCatCohomologyClassOfIso
    (fun n ↦ B.permCochains n) B.permCocycles B.permCochainComplexXIso
    B.mem_permCocycles_iff_complex n

theorem mk_surjective (B : RightPermBimodule R A M) (n : ℕ) :
    Function.Surjective (mk B n) :=
  (B.permCochainComplex).moduleCatCohomologyClassOfIso_surjective
    (fun n ↦ B.permCochains n) B.permCocycles B.permCochainComplexXIso
    B.mem_permCocycles_iff_complex n

@[simp]
theorem mk_eq_zero_iff (B : RightPermBimodule R A M) (n : ℕ) (f : B.permCocycles n) :
    mk B n f = 0 ↔ (f : B.permCochains n) ∈ B.permCoboundaries n :=
  (B.permCochainComplex).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun n ↦ B.permCochains n) B.permCocycles B.permCoboundaries
    B.permCochainComplexXIso B.mem_permCocycles_iff_complex
    B.mem_permCoboundaries_iff_complex n f

theorem mk_eq_mk_iff (B : RightPermBimodule R A M) (n : ℕ) (f₁ f₂ : B.permCocycles n) :
    mk B n f₁ = mk B n f₂ ↔ (f₁ : B.permCochains n) - f₂ ∈ B.permCoboundaries n :=
  (B.permCochainComplex).moduleCatCohomologyClassOfIso_eq_iff
    (fun n ↦ B.permCochains n) B.permCocycles B.permCoboundaries
    B.permCochainComplexXIso B.mem_permCocycles_iff_complex
    B.mem_permCoboundaries_iff_complex n f₁ f₂

end permCohomology

/-- Canonical cochain complex embedding `C^*_{\mathrm{perm}}(A, M) ⟶ C^*_{\mathrm{Hoch}}(A, M)`.
-/
def permToHochschildChainMap (B : RightPermBimodule R A M) :
    B.permCochainComplex ⟶ nonUnitalHochschildCochainComplex R A M B.toNonUnitalBimodule where
  f n := ModuleCat.ofHom (B.permCochains n).subtype
  comm' n m hnm := by
    rcases hnm with rfl
    rw [nonUnitalHochschildCochainComplex_d_eq]
    simp [permCochainComplex]
    rfl

@[simp]
theorem permToHochschildChainMap_f_apply (B : RightPermBimodule R A M) (n : ℕ)
    (f : B.permCochains n) :
    (B.permToHochschildChainMap.f n) f =
      (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) M) := rfl

theorem permToHochschildChainMap_f_injective (B : RightPermBimodule R A M) (n : ℕ) :
    Function.Injective (B.permToHochschildChainMap.f n) :=
  Subtype.coe_injective

/-- Induced map `H^n_{\mathrm{perm}}(A, M) ⟶ HH^n(A, M)` on cohomology. -/
def permToHochschildCohomology (B : RightPermBimodule R A M) (n : ℕ) :
    B.permCohomology n ⟶ nonUnitalHochschildCohomology R A M B.toNonUnitalBimodule n :=
  HomologicalComplex.homologyMap B.permToHochschildChainMap n

end PermComplex

private structure ZeroMulPerm (R : Type u) where
  val : R

private instance instRightPermRingZeroMulPerm (R : Type u) [CommRing R] :
    RightPermRing (ZeroMulPerm R) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc a b c := congrArg ZeroMulPerm.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg ZeroMulPerm.mk (zero_add a.val)
  add_zero a := congrArg ZeroMulPerm.mk (add_zero a.val)
  nsmul_zero x := congrArg ZeroMulPerm.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg ZeroMulPerm.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg ZeroMulPerm.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg ZeroMulPerm.mk (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg ZeroMulPerm.mk (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel a := congrArg ZeroMulPerm.mk (neg_add_cancel a.val)
  add_comm a b := congrArg ZeroMulPerm.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg ZeroMulPerm.mk (sub_eq_add_neg a.val b.val)
  mul _ _ := ⟨0⟩
  left_distrib _ _ _ := congrArg ZeroMulPerm.mk (add_zero (0 : R)).symm
  right_distrib _ _ _ := congrArg ZeroMulPerm.mk (add_zero (0 : R)).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl
  mul_right_comm' _ _ _ := rfl

private instance instModuleZeroMulPerm (R : Type u) [CommRing R] :
    Module R (ZeroMulPerm R) where
  smul r x := ⟨r * x.val⟩
  one_smul x := congrArg ZeroMulPerm.mk (one_mul x.val)
  mul_smul r s x := congrArg ZeroMulPerm.mk (mul_assoc r s x.val)
  smul_zero r := congrArg ZeroMulPerm.mk (mul_zero r)
  smul_add r x y := congrArg ZeroMulPerm.mk (mul_add r x.val y.val)
  add_smul r s x := congrArg ZeroMulPerm.mk (add_mul r s x.val)
  zero_smul x := congrArg ZeroMulPerm.mk (zero_mul x.val)

private instance instIsScalarTowerZeroMulPerm (R : Type u) [CommRing R] :
    IsScalarTower R (ZeroMulPerm R) (ZeroMulPerm R) where
  smul_assoc r x y := congrArg ZeroMulPerm.mk (by change (0 : R) = r * 0; simp)

private instance instSMulCommClassZeroMulPerm (R : Type u) [CommRing R] :
    SMulCommClass R (ZeroMulPerm R) (ZeroMulPerm R) where
  smul_comm r x y := congrArg ZeroMulPerm.mk (by change r * (0 : R) = 0; simp)

private instance instRightPermModuleZeroMulPerm (R : Type u) [CommRing R] :
    RightPermModule R (ZeroMulPerm R) where

/-- On the zero-multiplication right Perm algebra over any nontrivial commutative ring `R`, the
identity map is a nonzero `1`-cocycle with trivial `1`-coboundaries, so `H¹_{\mathrm{perm}}(A, A)`
is nontrivial. -/
theorem exists_nontrivial_permCohomology_one (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A : Type u) (_ : RightPermRing A) (_ : RightPermModule R A)
      (B : RightPermBimodule R A A), Nontrivial (B.permCohomology 1) := by
  let B := RightPermBimodule.self R (ZeroMulPerm R)
  let id1 : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ ZeroMulPerm R) (ZeroMulPerm R) :=
    { toFun := fun v ↦ v 0
      map_update_add' := fun v i x y ↦ by rw [Fin.eq_zero i]; simp
      map_update_smul' := fun v i r x ↦ by rw [Fin.eq_zero i]; simp }
  have hid_mem : id1 ∈ B.permCochains 1 := by
    refine ⟨fun a γ v ↦ ?_, fun v i hi _ ↦ ?_, fun a b v _ ↦ ?_, fun a b v _ ↦ ?_,
      fun a b v _ _ ↦ ?_⟩
    · rfl
    · exact absurd (Fin.val_eq_of_eq (Fin.eq_zero i)) hi
    · rfl
    · rfl
    · rfl
  let c1 : B.permCochains 1 := ⟨id1, hid_mem⟩
  have hcoc : c1 ∈ B.permCocycles 1 := by
    rw [mem_permCocycles_iff]
    ext v
    rw [coe_permCoboundary_apply, nonUnitalHochschildCoboundary_apply_eq]
    have h0 : B.toNonUnitalBimodule.lact (v 0) (id1 (Fin.tail v)) = 0 := rfl
    have h1 : B.toNonUnitalBimodule.ract (id1 (Fin.init v)) (v (Fin.last 1)) = 0 := rfl
    have hm : id1 (Fin.contractNth (0 : Fin 1).castSucc (· * ·) v) = 0 := rfl
    change B.toNonUnitalBimodule.lact (v 0) (id1 (Fin.tail v)) +
        ∑ j : Fin 1, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          id1 (Fin.contractNth j.castSucc (· * ·) v) +
        (-1 : ℤ) ^ 2 • B.toNonUnitalBimodule.ract (id1 (Fin.init v)) (v (Fin.last 1)) = 0
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul]
    rw [h0, hm, h1]
    simp
  have hcob : B.permCoboundaries 1 = ⊥ := by
    rw [permCoboundaries_succ, Submodule.eq_bot_iff]
    rintro g ⟨f0, rfl⟩
    ext v
    rw [coe_permCoboundary_apply, nonUnitalHochschildCoboundary_apply_eq]
    have h0 : B.toNonUnitalBimodule.lact (v 0) (f0.1 (Fin.tail v)) = 0 := rfl
    have h1 : B.toNonUnitalBimodule.ract (f0.1 (Fin.init v)) (v (Fin.last 0)) = 0 := rfl
    simp only [Fin.sum_univ_zero, add_zero]
    rw [h0, h1]
    simp
  have hc_ne : permCohomology.mk B 1 ⟨c1, hcoc⟩ ≠ 0 := by
    intro hmk
    rw [permCohomology.mk_eq_zero_iff, hcob, Submodule.mem_bot] at hmk
    have hval :=
      MultilinearMap.congr_fun (congrArg Subtype.val hmk) (fun _ ↦ (⟨1⟩ : ZeroMulPerm R))
    exact one_ne_zero (congrArg ZeroMulPerm.val hval)
  exact ⟨ZeroMulPerm R, inferInstance, inferInstance, B,
    ⟨⟨permCohomology.mk B 1 ⟨c1, hcoc⟩, 0, hc_ne⟩⟩⟩

end RightPermBimodule
