/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqGl.Basic
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo

import TauCeti.KnotTheory.Jimbo.Basic
import Mathlib.Tactic.Module

/-!
# Levi Subalgebra and Tensor Power Representation of $U_q(\mathfrak{gl}_n)$

Defines the canonical rank embeddings `QuantumGroup.UqGl.inclLE` and `QuantumGroup.UqGl.inclSucc`
of $U_q(\mathfrak{gl}_n)$ into $U_q(\mathfrak{gl}_{n+1})$ as Hopf algebra homomorphisms, constructs
the Levi Hopf subalgebra `QuantumGroup.UqGl.leviSubalgebra q n`, develops the iterated tensor
power representation `QuantumGroup.UqGl.stdRepTensor` via `TauCeti.BialgebraModule.Tensor`, proves
quantum Schur–Weyl commutation `QuantumGroup.UqGl.commute_stdRepTensor_jimbo` with the Jimbo
representation of the type-A Hecke algebra, and establishes the branching action and Lagrange
interpolation projectors `QuantumGroup.UqGl.lagrangeIdemp`.
-/

public section
open scoped TensorProduct
universe u v
namespace QuantumGroup
namespace UqGl

/-! ### 1. Canonical rank embeddings `inclLE` and `inclSucc` -/

section RankEmbeddings
variable {F : Type u} [Field F]

/-- Canonical `F`-algebra embedding `UqGl F q m →ₐ[F] UqGl F q n` for `m ≤ n`. -/
def inclLE {q : F} {m n : ℕ} (h : m ≤ n) : UqGl F q m →ₐ[F] UqGl F q n :=
  lift (q := q)
    (fun j ↦ d q (Fin.castLE h j)) (fun j ↦ dInv q (Fin.castLE h j))
    (fun i ↦ e q (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun i ↦ f q (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun _ ↦ d_mul_dInv _) (fun _ ↦ dInv_mul_d _) (fun _ _ ↦ d_comm _ _)
    (fun _ _ ↦ by rw [d_mul_e, cartanScale_def, cartanScale_def]; rfl)
    (fun _ _ ↦ by rw [d_mul_f, cartanScaleInv_def, cartanScaleInv_def]; rfl)
    (fun i ↦ by
      rw [e_mul_f_sub_f_mul_e, k_def, kInv_def]
      have h1 : (⟨(Fin.castLE (Nat.sub_le_sub_right h 1) i).val + 1, by omega⟩ : Fin n) =
          Fin.castLE h ⟨i.val + 1, by omega⟩ := Fin.ext rfl
      have h0 : (⟨(Fin.castLE (Nat.sub_le_sub_right h 1) i).val, by omega⟩ : Fin n) =
          Fin.castLE h ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [h1, h0])
    (fun _ _ hij ↦ e_mul_f_of_ne (fun h' ↦ hij (Fin.castLE_injective _ h')))
    (fun _ _ hij ↦ commute_e hij) (fun _ _ hij ↦ commute_f hij)
    (fun _ _ hij ↦ e_serre hij) (fun _ _ hij ↦ f_serre hij)

/-- Definitional formula for `QuantumGroup.UqGl.inclLE`. -/
theorem inclLE_def {q : F} {m n : ℕ} (h : m ≤ n) :
    ∀ hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre,
      inclLE (q := q) h = lift (q := q)
        (fun j ↦ d q (Fin.castLE h j)) (fun j ↦ dInv q (Fin.castLE h j))
        (fun i ↦ e q (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        (fun i ↦ f q (Fin.castLE (Nat.sub_le_sub_right h 1) i))
        hd1 hd2 hdComm hde hdf hefSame hefNe heComm hfComm heSerre hfSerre :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ (rfl)

/-- `inclLE h` sends `d q j` to `d q (Fin.castLE h j)`. -/
@[simp] theorem inclLE_d {q : F} {m n : ℕ} (h : m ≤ n) (j : Fin m) :
    inclLE h (d q j) = d q (Fin.castLE h j) := lift_d j

/-- `inclLE h` sends `dInv q j` to `dInv q (Fin.castLE h j)`. -/
@[simp] theorem inclLE_dInv {q : F} {m n : ℕ} (h : m ≤ n) (j : Fin m) :
    inclLE h (dInv q j) = dInv q (Fin.castLE h j) := lift_dInv j

/-- `inclLE h` sends `e q i` to `e q (Fin.castLE _ i)`. -/
@[simp] theorem inclLE_e {q : F} {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    inclLE h (e q i) = e q (Fin.castLE (Nat.sub_le_sub_right h 1) i) := lift_e i

/-- `inclLE h` sends `f q i` to `f q (Fin.castLE _ i)`. -/
@[simp] theorem inclLE_f {q : F} {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    inclLE h (f q i) = f q (Fin.castLE (Nat.sub_le_sub_right h 1) i) := lift_f i

/-- `inclLE h` sends `k q i` to `k q (Fin.castLE _ i)`. -/
@[simp] theorem inclLE_k {q : F} {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    inclLE h (k q i) = k q (Fin.castLE (Nat.sub_le_sub_right h 1) i) := by
  rw [k_def, map_mul, inclLE_d, inclLE_dInv, k_def]; rfl

/-- `inclLE h` sends `kInv q i` to `kInv q (Fin.castLE _ i)`. -/
@[simp] theorem inclLE_kInv {q : F} {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    inclLE h (kInv q i) = kInv q (Fin.castLE (Nat.sub_le_sub_right h 1) i) := by
  rw [kInv_def, map_mul, inclLE_d, inclLE_dInv, kInv_def]; rfl

/-- `inclLE (le_refl n)` is the identity homomorphism. -/
@[simp] theorem inclLE_refl (q : F) (n : ℕ) :
    inclLE (q := q) (le_refl n) = AlgHom.id F (UqGl F q n) := by apply hom_ext <;> intro <;> simp

/-- `inclLE` is functorial under composition. -/
theorem inclLE_trans {q : F} {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    (inclLE (q := q) hmn).comp (inclLE hlm) = inclLE (hlm.trans hmn) := by
  apply hom_ext <;> intro <;> simp

/-- `inclLE h` intertwines comultiplication unconditionally for all `q : F`. -/
theorem comul_inclLE {q : F} {m n : ℕ} (h : m ≤ n) (x : UqGl F q m) :
    Coalgebra.comul (R := F) (inclLE h x) =
      Algebra.TensorProduct.map (inclLE h) (inclLE h) (Coalgebra.comul (R := F) x) :=
  DFunLike.congr_fun (by apply hom_ext <;> intro <;> simp :
    (Bialgebra.comulAlgHom F (UqGl F q n)).comp (inclLE h) =
      (Algebra.TensorProduct.map (inclLE h) (inclLE h)).comp
        (Bialgebra.comulAlgHom F (UqGl F q m))) x

/-- `inclLE h` intertwines the counit unconditionally for all `q : F`. -/
theorem counit_inclLE {q : F} {m n : ℕ} (h : m ≤ n) (x : UqGl F q m) :
    Coalgebra.counit (R := F) (inclLE h x) = Coalgebra.counit (R := F) x :=
  DFunLike.congr_fun (by apply hom_ext <;> intro <;> simp :
    (Bialgebra.counitAlgHom F (UqGl F q n)).comp (inclLE h) =
      Bialgebra.counitAlgHom F (UqGl F q m)) x

/-- `inclLE h` intertwines the antipode unconditionally for all `q : F`. -/
theorem antipode_inclLE {q : F} {m n : ℕ} (h : m ≤ n) (x : UqGl F q m) :
    HopfAlgebra.antipode F (inclLE h x) = inclLE h (HopfAlgebra.antipode F x) :=
  MulOpposite.op_injective <| DFunLike.congr_fun (by apply hom_ext <;> intro <;> simp :
    (antipodeOp q n).comp (inclLE h) = ((inclLE h).op).comp (antipodeOp q m)) x

/-- Canonical `F`-algebra embedding `UqGl F q n →ₐ[F] UqGl F q (n + 1)`. -/
def inclSucc {q : F} {n : ℕ} : UqGl F q n →ₐ[F] UqGl F q (n + 1) := inclLE (Nat.le_succ n)

/-- Definitional formula for `QuantumGroup.UqGl.inclSucc`. -/
theorem inclSucc_def (q : F) (n : ℕ) :
    inclSucc (q := q) (n := n) = inclLE (Nat.le_succ n) := (rfl)

/-- `inclSucc` sends `d q j` to `d q j.castSucc`. -/
@[simp] theorem inclSucc_d {q : F} {n : ℕ} (j : Fin n) :
    inclSucc (d q j) = d q j.castSucc := inclLE_d (Nat.le_succ n) j

/-- `inclSucc` sends `dInv q j` to `dInv q j.castSucc`. -/
@[simp] theorem inclSucc_dInv {q : F} {n : ℕ} (j : Fin n) :
    inclSucc (dInv q j) = dInv q j.castSucc := inclLE_dInv (Nat.le_succ n) j

/-- `inclSucc` sends `e q i` to `e q (Fin.castLE _ i)`. -/
@[simp] theorem inclSucc_e {q : F} {n : ℕ} (i : Fin (n - 1)) :
    inclSucc (e q i) = e q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) :=
  inclLE_e (Nat.le_succ n) i

/-- `inclSucc` sends `f q i` to `f q (Fin.castLE _ i)`. -/
@[simp] theorem inclSucc_f {q : F} {n : ℕ} (i : Fin (n - 1)) :
    inclSucc (f q i) = f q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) :=
  inclLE_f (Nat.le_succ n) i

/-- `inclSucc` sends `k q i` to `k q (Fin.castLE _ i)`. -/
@[simp] theorem inclSucc_k {q : F} {n : ℕ} (i : Fin (n - 1)) :
    inclSucc (k q i) = k q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) :=
  inclLE_k (Nat.le_succ n) i

/-- `inclSucc` sends `kInv q i` to `kInv q (Fin.castLE _ i)`. -/
@[simp] theorem inclSucc_kInv {q : F} {n : ℕ} (i : Fin (n - 1)) :
    inclSucc (kInv q i) = kInv q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) :=
  inclLE_kInv (Nat.le_succ n) i

/-- `inclSucc` intertwines comultiplication unconditionally for all `q : F`. -/
theorem comul_inclSucc {q : F} {n : ℕ} (x : UqGl F q n) :
    Coalgebra.comul (R := F) (inclSucc x) =
      Algebra.TensorProduct.map inclSucc inclSucc (Coalgebra.comul (R := F) x) :=
  comul_inclLE (Nat.le_succ n) x

/-- `inclSucc` intertwines the counit unconditionally for all `q : F`. -/
theorem counit_inclSucc {q : F} {n : ℕ} (x : UqGl F q n) :
    Coalgebra.counit (R := F) (inclSucc x) = Coalgebra.counit (R := F) x :=
  counit_inclLE (Nat.le_succ n) x

/-- `inclSucc` intertwines the antipode unconditionally for all `q : F`. -/
theorem antipode_inclSucc {q : F} {n : ℕ} (x : UqGl F q n) :
    HopfAlgebra.antipode F (inclSucc x) = inclSucc (HopfAlgebra.antipode F x) :=
  antipode_inclLE (Nat.le_succ n) x

end RankEmbeddings

/-! ### 2. Levi subalgebra and Hopf subalgebra structure -/

section LeviSubalgebra
variable {F : Type u} [Field F]

/-- The Levi subalgebra `U_q(glₙ ⊕ gl₁)` inside `UqGl F q (n + 1)`, generated by
`e q (Fin.castLE _ i)`, `f q (Fin.castLE _ i)` (`i : Fin (n - 1)`) and `d q j`, `dInv q j`. -/
def leviSubalgebra (q : F) (n : ℕ) : Subalgebra F (UqGl F q (n + 1)) :=
  Algebra.adjoin F
    (Set.range (fun i : Fin (n - 1) ↦ e q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i)) ∪
     Set.range (fun i : Fin (n - 1) ↦ f q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i)) ∪
     Set.range (d q (n := n + 1)) ∪ Set.range (dInv q (n := n + 1)))

/-- Definitional formula for `QuantumGroup.UqGl.leviSubalgebra`. -/
theorem leviSubalgebra_def (q : F) (n : ℕ) :
    leviSubalgebra q n = Algebra.adjoin F
      (Set.range
        (fun i : Fin (n - 1) ↦ e q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i)) ∪
       Set.range
        (fun i : Fin (n - 1) ↦ f q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i)) ∪
       Set.range (d q (n := n + 1)) ∪ Set.range (dInv q (n := n + 1))) := (rfl)

/-- Every `e q (Fin.castLE _ i)` belongs to `leviSubalgebra q n`. -/
@[simp] theorem e_mem_leviSubalgebra (q : F) {n : ℕ} (i : Fin (n - 1)) :
    e q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) ∈ leviSubalgebra q n :=
  Algebra.subset_adjoin (Or.inl <| Or.inl <| Or.inl ⟨i, rfl⟩)

/-- Every `f q (Fin.castLE _ i)` belongs to `leviSubalgebra q n`. -/
@[simp] theorem f_mem_leviSubalgebra (q : F) {n : ℕ} (i : Fin (n - 1)) :
    f q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) ∈ leviSubalgebra q n :=
  Algebra.subset_adjoin (Or.inl <| Or.inl <| Or.inr ⟨i, rfl⟩)

/-- Every `d q j` (`j : Fin (n + 1)`) belongs to `leviSubalgebra q n`. -/
@[simp] theorem d_mem_leviSubalgebra (q : F) {n : ℕ} (j : Fin (n + 1)) :
    d q j ∈ leviSubalgebra q n := Algebra.subset_adjoin (Or.inl <| Or.inr ⟨j, rfl⟩)

/-- Every `dInv q j` (`j : Fin (n + 1)`) belongs to `leviSubalgebra q n`. -/
@[simp] theorem dInv_mem_leviSubalgebra (q : F) {n : ℕ} (j : Fin (n + 1)) :
    dInv q j ∈ leviSubalgebra q n := Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

/-- Every `k q (Fin.castLE _ i)` belongs to `leviSubalgebra q n`. -/
@[simp] theorem k_mem_leviSubalgebra (q : F) {n : ℕ} (i : Fin (n - 1)) :
    k q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) ∈ leviSubalgebra q n := by
  rw [k_def]; exact mul_mem (d_mem_leviSubalgebra q _) (dInv_mem_leviSubalgebra q _)

/-- Every `kInv q (Fin.castLE _ i)` belongs to `leviSubalgebra q n`. -/
@[simp] theorem kInv_mem_leviSubalgebra (q : F) {n : ℕ} (i : Fin (n - 1)) :
    kInv q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i) ∈ leviSubalgebra q n := by
  rw [kInv_def]; exact mul_mem (d_mem_leviSubalgebra q _) (dInv_mem_leviSubalgebra q _)

/-- The image of `inclSucc` is contained in `leviSubalgebra q n`. -/
theorem inclSucc_mem_leviSubalgebra {q : F} {n : ℕ} (x : UqGl F q n) :
    inclSucc x ∈ leviSubalgebra q n := by
  induction x using UqGl.induction with
  | algebraMap c => simp only [AlgHom.commutes]; exact algebraMap_mem _ c
  | generator g =>
    cases g <;> simp only [← d_def, ← dInv_def, ← e_def, ← f_def, inclSucc_d, inclSucc_dInv,
      inclSucc_e, inclSucc_f, d_mem_leviSubalgebra, dInv_mem_leviSubalgebra,
      e_mem_leviSubalgebra, f_mem_leviSubalgebra]
  | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb

/-- `leviSubalgebra q n` is generated by `Set.range inclSucc` and `d q (Fin.last n)`,
`dInv q (Fin.last n)`. -/
theorem leviSubalgebra_eq_adjoin_inclSucc (q : F) (n : ℕ) :
    leviSubalgebra q n = Algebra.adjoin F
      (Set.range (inclSucc (q := q) (n := n)) ∪ {d q (Fin.last n), dInv q (Fin.last n)}) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨e q i, inclSucc_e i⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨f q i, inclSucc_f i⟩)
    · induction j using Fin.lastCases with
      | last => exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
      | cast j' => exact Algebra.subset_adjoin (Or.inl ⟨d q j', inclSucc_d j'⟩)
    · induction j using Fin.lastCases with
      | last => exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
      | cast j' => exact Algebra.subset_adjoin (Or.inl ⟨dInv q j', inclSucc_dInv j'⟩)
  · rintro _ (⟨x, rfl⟩ | rfl | rfl)
    · exact inclSucc_mem_leviSubalgebra x
    · exact d_mem_leviSubalgebra q (Fin.last n)
    · exact dInv_mem_leviSubalgebra q (Fin.last n)

/-- `leviSubalgebra q n` is a Hopf subalgebra of `UqGl F q (n + 1)`. -/
theorem leviSubalgebra_isHopfSubalgebra (q : F) (n : ℕ) :
    (leviSubalgebra q n).IsHopfSubalgebra where
  comul_mem x hx := by
    let A := leviSubalgebra q n
    let L := (Algebra.TensorProduct.map A.val A.val).range
    have htmul : ∀ (u v : UqGl F q (n + 1)), u ∈ A → v ∈ A → u ⊗ₜ[F] v ∈ L :=
      fun u v hu hv ↦ ⟨⟨u, hu⟩ ⊗ₜ[F] ⟨v, hv⟩, rfl⟩
    change Coalgebra.comul (R := F) x ∈ L
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · rw [comul_e]; exact add_mem (htmul _ _ (e_mem_leviSubalgebra q i) (one_mem A))
          (htmul _ _ (k_mem_leviSubalgebra q i) (e_mem_leviSubalgebra q i))
      · rw [comul_f]; exact add_mem
          (htmul _ _ (f_mem_leviSubalgebra q i) (kInv_mem_leviSubalgebra q i))
          (htmul _ _ (one_mem A) (f_mem_leviSubalgebra q i))
      · rw [comul_d]; exact htmul _ _ (d_mem_leviSubalgebra q j) (d_mem_leviSubalgebra q j)
      · rw [comul_dInv]; exact htmul _ _ (dInv_mem_leviSubalgebra q j) (dInv_mem_leviSubalgebra q j)
    | algebraMap c => rw [← comul_apply, AlgHom.commutes]; exact algebraMap_mem L c
    | mul _ _ _ _ hu hv => rw [← comul_apply, map_mul]; exact mul_mem hu hv
    | add _ _ _ _ hu hv => rw [← comul_apply, map_add]; exact add_mem hu hv
  antipode_mem x hx := by
    let A := leviSubalgebra q n
    change HopfAlgebra.antipode F x ∈ A
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · rw [antipode_e]
        exact neg_mem (mul_mem (kInv_mem_leviSubalgebra q i) (e_mem_leviSubalgebra q i))
      · rw [antipode_f]
        exact neg_mem (mul_mem (f_mem_leviSubalgebra q i) (k_mem_leviSubalgebra q i))
      · rw [antipode_d]; exact dInv_mem_leviSubalgebra q j
      · rw [antipode_dInv]; exact d_mem_leviSubalgebra q j
    | algebraMap c =>
      have h1 : HopfAlgebra.antipode F (1 : UqGl F q (n + 1)) = 1 :=
        MulOpposite.op_injective (by simp)
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, ← Algebra.algebraMap_eq_smul_one]
      exact algebraMap_mem A c
    | mul u v _ _ hu hv =>
      have hmul : HopfAlgebra.antipode F (u * v) =
          HopfAlgebra.antipode F v * HopfAlgebra.antipode F u :=
        MulOpposite.op_injective (by
          rw [← antipodeOp_apply, map_mul, antipodeOp_apply, antipodeOp_apply,
            ← MulOpposite.op_mul])
      rw [hmul]; exact mul_mem hv hu
    | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv

/-- `d q (Fin.last n)` commutes with every element of `inclSucc`. -/
theorem commute_d_last_inclSucc {q : F} {n : ℕ} (x : UqGl F q n) :
    Commute (d q (Fin.last n)) (inclSucc x) := by
  induction x using UqGl.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact (Algebra.commutes c _).symm
  | generator g =>
    cases g with
    | d j => rw [← d_def, inclSucc_d]; exact d_comm _ _
    | dInv j => rw [← dInv_def, inclSucc_dInv]; exact d_mul_dInv_comm _ _
    | e i =>
      rw [← e_def, inclSucc_e, Commute, SemiconjBy, d_mul_e, cartanScale_of_ne] <;>
        simp <;> omega
    | f i =>
      rw [← f_def, inclSucc_f, Commute, SemiconjBy, d_mul_f, cartanScaleInv_of_ne] <;>
        simp <;> omega
  | mul _ _ ha hb => rw [map_mul]; exact Commute.mul_right ha hb
  | add _ _ ha hb => rw [map_add]; exact Commute.add_right ha hb

/-- `dInv q (Fin.last n)` commutes with every element of `inclSucc`. -/
theorem commute_dInv_last_inclSucc {q : F} {n : ℕ} (x : UqGl F q n) :
    Commute (dInv q (Fin.last n)) (inclSucc x) := by
  have h := (commute_d_last_inclSucc x).symm
  rw [← dUnit_val] at h; rw [← dUnit_inv]; exact (Commute.units_inv_right h).symm

end LeviSubalgebra

/-! ### 3. Iterated tensor power representation `stdRepTensor` -/

section TensorRepresentation

/-- Bundled carrier and algebraic instances for the `r`-fold tensor power of `V`. -/
@[expose] noncomputable def tensorPowerBundle (F H V : Type u) [CommRing F] [Semiring H]
    [Bialgebra F H] [AddCommGroup V] [Module F V] [Module H V] [IsScalarTower F H V] :
    ℕ → Σ' (T : Type u) (ag : AddCommGroup T)
      (mf : @Module F T _ ag.toAddCommMonoid) (mh : @Module H T _ ag.toAddCommMonoid),
      @IsScalarTower F H T (Algebra.toSMul (R := F) (A := H)) mh.toSMul mf.toSMul
  | 0 => ⟨TauCeti.BialgebraModule.Trivial F H,
      inferInstance, inferInstance, inferInstance, inferInstance⟩
  | r + 1 =>
    match tensorPowerBundle F H V r with
    | ⟨T, ag, mf, mh, tower⟩ =>
      let _ := ag
      let _ := mf
      let _ := mh
      let _ := tower
      ⟨TauCeti.BialgebraModule.Tensor F H V T,
        inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Iterated `r`-fold tensor power of a bialgebra module `V` over `F` via
`TauCeti.BialgebraModule.Tensor`. -/
abbrev TensorPower (F H V : Type u) [CommRing F] [Semiring H] [Bialgebra F H]
    [AddCommGroup V] [Module F V] [Module H V] [IsScalarTower F H V] (r : ℕ) : Type u :=
  (tensorPowerBundle F H V r).1

noncomputable instance instAddCommGroupTensorPower (F H V : Type u) [CommRing F] [Semiring H]
    [Bialgebra F H] [AddCommGroup V] [Module F V] [Module H V] [IsScalarTower F H V] (r : ℕ) :
    AddCommGroup (TensorPower F H V r) := (tensorPowerBundle F H V r).2.1

noncomputable instance instModuleFTensorPower (F H V : Type u) [CommRing F] [Semiring H]
    [Bialgebra F H] [AddCommGroup V] [Module F V] [Module H V] [IsScalarTower F H V] (r : ℕ) :
    Module F (TensorPower F H V r) := (tensorPowerBundle F H V r).2.2.1

noncomputable instance instModuleHTensorPower (F H V : Type u) [CommRing F] [Semiring H]
    [Bialgebra F H] [AddCommGroup V] [Module F V] [Module H V] [IsScalarTower F H V] (r : ℕ) :
    Module H (TensorPower F H V r) := (tensorPowerBundle F H V r).2.2.2.1

noncomputable instance instIsScalarTowerTensorPower (F H V : Type u) [CommRing F] [Semiring H]
    [Bialgebra F H] [AddCommGroup V] [Module F V] [Module H V] [IsScalarTower F H V] (r : ℕ) :
    IsScalarTower F H (TensorPower F H V r) := (tensorPowerBundle F H V r).2.2.2.2

/-- The standard `n`-dimensional representation carrier of `UqGl F q n` for `q - q⁻¹ ≠ 0`. -/
@[expose] def StdVec (F : Type u) [Field F] {q : F} (_hq : q - q⁻¹ ≠ 0) (n : ℕ) : Type u :=
  Fin n → F

instance instAddCommGroupStdVec (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    AddCommGroup (StdVec F hq n) :=
  inferInstanceAs (AddCommGroup (Fin n → F))

instance instModuleFStdVec (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    Module F (StdVec F hq n) :=
  inferInstanceAs (Module F (Fin n → F))

noncomputable instance instModuleUqGlStdVec (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    (n : ℕ) : Module (UqGl F q n) (StdVec F hq n) :=
  Module.compHom (Fin n → F) (stdRep hq).toRingHom

noncomputable instance instIsScalarTowerStdVec (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    (n : ℕ) : IsScalarTower F (UqGl F q n) (StdVec F hq n) :=
  IsScalarTower.of_algebraMap_smul fun c (v : StdVec F hq n) ↦ by
    change stdRep hq (algebraMap F (UqGl F q n) c) v = c • (v : Fin n → F)
    rw [AlgHom.commutes]
    rfl

/-- Canonical `F`-linear identification `StdVec F hq n ≃ₗ[F] (Fin n → F)`. -/
@[expose] def stdVecEquiv (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    StdVec F hq n ≃ₗ[F] (Fin n → F) :=
  LinearEquiv.refl F (Fin n → F)

private noncomputable def tensorCombine (F : Type u) [Field F] (n r : ℕ) :
    ((Fin n → F) ⊗[F] ((Fin r → Fin n) →₀ F)) ≃ₗ[F] ((Fin (r + 1) → Fin n) →₀ F) :=
  ((Pi.basisFun F (Fin n)).tensorProduct
    (Finsupp.basisSingleOne : Module.Basis (Fin r → Fin n) F ((Fin r → Fin n) →₀ F))).equiv
    (Finsupp.basisSingleOne :
      Module.Basis (Fin (r + 1) → Fin n) F ((Fin (r + 1) → Fin n) →₀ F))
    (Fin.consEquiv fun _ : Fin (r + 1) ↦ Fin n)

private theorem tensorCombine_tmul (F : Type u) [Field F] (n r : ℕ) (a : Fin n)
    (u : Fin r → Fin n) :
    tensorCombine F n r ((Pi.single a (1 : F)) ⊗ₜ[F] (Finsupp.single u (1 : F))) =
      Finsupp.single (Fin.cons (α := fun _ ↦ Fin n) a u) (1 : F) := by
  have hb1 : Pi.single a (1 : F) = Pi.basisFun F (Fin n) a := (Pi.basisFun_apply F (Fin n) a).symm
  have hb2 : Finsupp.single u (1 : F) =
      (Finsupp.basisSingleOne : Module.Basis (Fin r → Fin n) F ((Fin r → Fin n) →₀ F)) u :=
    (congrFun Finsupp.coe_basisSingleOne u).symm
  rw [tensorCombine, hb1, hb2, ← Module.Basis.tensorProduct_apply, Module.Basis.equiv_apply]
  exact congrFun Finsupp.coe_basisSingleOne (Fin.cons (α := fun _ ↦ Fin n) a u)

/-- Canonical `F`-linear equivalence identifying the `r`-fold tensor power of `StdVec F hq n`
with `(Fin r → Fin n) →₀ F`. -/
noncomputable def stdRepTensorEquiv (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ r : ℕ, TensorPower F (UqGl F q n) (StdVec F hq n) r ≃ₗ[F] ((Fin r → Fin n) →₀ F)
  | 0 =>
    (TauCeti.BialgebraModule.trivialEquiv F (UqGl F q n)).trans
      (Finsupp.uniqueLinearEquiv F F (default : Fin 0 → Fin n)).symm
  | r + 1 =>
    (TauCeti.BialgebraModule.tensorEquiv F (UqGl F q n) (StdVec F hq n)
      (TensorPower F (UqGl F q n) (StdVec F hq n) r)).trans
      ((TensorProduct.congr (stdVecEquiv F hq n) (stdRepTensorEquiv F hq n r)).trans
        (tensorCombine F n r))

/-- The `r`-fold tensor power representation of `UqGl F q n` on `(Fin r → Fin n) →₀ F`. -/
noncomputable def stdRepTensor (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n r : ℕ) :
    UqGl F q n →ₐ[F] Module.End F ((Fin r → Fin n) →₀ F) :=
  (AlgEquiv.ofLinearEquiv (stdRepTensorEquiv F hq n r).conj
    (LinearEquiv.conj_id _) (fun f g ↦ LinearEquiv.conj_comp _ g f)).toAlgHom.comp
    (Algebra.lsmul F F (TensorPower F (UqGl F q n) (StdVec F hq n) r))

/-- Definitional formula for `QuantumGroup.UqGl.stdRepTensor`. -/
theorem stdRepTensor_def (F : Type u) [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n r : ℕ)
    (x : UqGl F q n) :
    stdRepTensor F hq n r x = (stdRepTensorEquiv F hq n r).conj
      (Algebra.lsmul F F (TensorPower F (UqGl F q n) (StdVec F hq n) r) x) := (rfl)

/-- `stdRepTensor` acts by conjugating the `TensorPower` action along `stdRepTensorEquiv`. -/
theorem stdRepTensor_apply {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n r : ℕ)
    (x : UqGl F q n) (v : (Fin r → Fin n) →₀ F) :
    stdRepTensor F hq n r x v =
      stdRepTensorEquiv F hq n r (x • (stdRepTensorEquiv F hq n r).symm v) := (rfl)

private theorem stdRepTensor_zero_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0) (n : ℕ)
    (x : UqGl F q n) (w : Fin 0 → Fin n) :
    stdRepTensor F hq n 0 x (Finsupp.single w 1) =
      Coalgebra.counit (R := F) x • Finsupp.single w 1 := by
  have hw : w = default := Subsingleton.elim w default
  subst hw
  change (Finsupp.uniqueLinearEquiv F F (default : Fin 0 → Fin n)).symm
      (TauCeti.BialgebraModule.trivialEquiv F (UqGl F q n)
        (x • (TauCeti.BialgebraModule.trivialEquiv F (UqGl F q n)).symm
          (Finsupp.uniqueLinearEquiv F F (default : Fin 0 → Fin n)
            (Finsupp.single default 1)))) = _
  rw [TauCeti.BialgebraModule.trivialEquiv_smul, LinearEquiv.apply_symm_apply]
  simp [Finsupp.smul_single]

private theorem stdRepTensorEquiv_symm_succ_single {F : Type u} [Field F] {q : F}
    (hq : q - q⁻¹ ≠ 0) {n r : ℕ} (w : Fin (r + 1) → Fin n) :
    (stdRepTensorEquiv F hq n (r + 1)).symm (Finsupp.single w 1) =
      TauCeti.BialgebraModule.tmul F (UqGl F q n) ((stdVecEquiv F hq n).symm (Pi.single (w 0) 1))
        ((stdRepTensorEquiv F hq n r).symm (Finsupp.single (Fin.tail w) 1)) := by
  apply (stdRepTensorEquiv F hq n (r + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change (Finsupp.single w 1) =
    tensorCombine F n r (TensorProduct.congr (stdVecEquiv F hq n) (stdRepTensorEquiv F hq n r)
      (TauCeti.BialgebraModule.tensorEquiv F (UqGl F q n) (StdVec F hq n)
        (TensorPower F (UqGl F q n) (StdVec F hq n) r)
        (TauCeti.BialgebraModule.tmul F (UqGl F q n) ((stdVecEquiv F hq n).symm (Pi.single (w 0) 1))
          ((stdRepTensorEquiv F hq n r).symm (Finsupp.single (Fin.tail w) 1)))))
  rw [TauCeti.BialgebraModule.tensorEquiv_tmul, TensorProduct.congr_tmul,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, tensorCombine_tmul,
    Fin.cons_self_tail]

private theorem stdRepTensor_succ_of_comul_tmul {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} {x a b : UqGl F q n} (hcomul : Coalgebra.comul (R := F) x = a ⊗ₜ[F] b)
    (w : Fin (r + 1) → Fin n) :
    stdRepTensor F hq n (r + 1) x (Finsupp.single w 1) =
      tensorCombine F n r ((stdRep hq a (Pi.single (w 0) 1)) ⊗ₜ[F]
        (stdRepTensor F hq n r b (Finsupp.single (Fin.tail w) 1))) := by
  rw [stdRepTensor_apply, stdRepTensorEquiv_symm_succ_single]
  change tensorCombine F n r (TensorProduct.congr (stdVecEquiv F hq n) (stdRepTensorEquiv F hq n r)
    (TauCeti.BialgebraModule.tensorEquiv F (UqGl F q n) (StdVec F hq n)
      (TensorPower F (UqGl F q n) (StdVec F hq n) r) (x • _))) = _
  rw [TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorAction_apply, hcomul,
    TauCeti.BialgebraModule.tensorEquiv_tmul, TauCeti.BialgebraModule.tensorPairAction_tmul,
    TensorProduct.congr_tmul]
  rfl

private theorem stdRepTensor_succ_of_comul_add {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} {x a₁ b₁ a₂ b₂ : UqGl F q n}
    (hcomul : Coalgebra.comul (R := F) x = a₁ ⊗ₜ[F] b₁ + a₂ ⊗ₜ[F] b₂)
    (w : Fin (r + 1) → Fin n) :
    stdRepTensor F hq n (r + 1) x (Finsupp.single w 1) =
      tensorCombine F n r ((stdRep hq a₁ (Pi.single (w 0) 1)) ⊗ₜ[F]
        (stdRepTensor F hq n r b₁ (Finsupp.single (Fin.tail w) 1))) +
      tensorCombine F n r ((stdRep hq a₂ (Pi.single (w 0) 1)) ⊗ₜ[F]
        (stdRepTensor F hq n r b₂ (Finsupp.single (Fin.tail w) 1))) := by
  rw [stdRepTensor_apply, stdRepTensorEquiv_symm_succ_single]
  change tensorCombine F n r (TensorProduct.congr (stdVecEquiv F hq n) (stdRepTensorEquiv F hq n r)
    (TauCeti.BialgebraModule.tensorEquiv F (UqGl F q n) (StdVec F hq n)
      (TensorPower F (UqGl F q n) (StdVec F hq n) r) (x • _))) = _
  rw [TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorAction_apply, hcomul,
    map_add, LinearMap.add_apply, TauCeti.BialgebraModule.tensorEquiv_tmul,
    TauCeti.BialgebraModule.tensorPairAction_tmul, TauCeti.BialgebraModule.tensorPairAction_tmul,
    map_add, TensorProduct.congr_tmul, TensorProduct.congr_tmul, map_add]
  rfl

private theorem stdRepTensor_diag_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} {x : UqGl F q n} (hcomul : Coalgebra.comul (R := F) x = x ⊗ₜ[F] x)
    (hcounit : Coalgebra.counit (R := F) x = 1)
    {c : Fin n → F} (hvec : ∀ a : Fin n, stdRep hq x (Pi.single a 1) = c a • Pi.single a 1)
    (w : Fin r → Fin n) :
    stdRepTensor F hq n r x (Finsupp.single w 1) =
      (∏ s : Fin r, c (w s)) • Finsupp.single w 1 := by
  induction r with
  | zero => rw [stdRepTensor_zero_single, hcounit, one_smul]; simp
  | succ r ih =>
    rw [stdRepTensor_succ_of_comul_tmul hq hcomul w, hvec, ih, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_smul, map_smul, tensorCombine_tmul, Fin.cons_self_tail,
      smul_smul, Fin.prod_univ_succ]
    rfl

/-- Action of `d q j` on the basis vector `Finsupp.single w 1`. -/
@[simp] theorem stdRepTensor_d_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (j : Fin n) (w : Fin r → Fin n) :
    stdRepTensor F hq n r (d q j) (Finsupp.single w 1) =
      (∏ s : Fin r, if w s = j then q else 1) • Finsupp.single w 1 :=
  stdRepTensor_diag_single hq (comul_d q n j) (counit_d q n j) (stdRep_d_single hq j) w

/-- Action of `dInv q j` on the basis vector `Finsupp.single w 1`. -/
@[simp] theorem stdRepTensor_dInv_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (j : Fin n) (w : Fin r → Fin n) :
    stdRepTensor F hq n r (dInv q j) (Finsupp.single w 1) =
      (∏ s : Fin r, if w s = j then q⁻¹ else 1) • Finsupp.single w 1 :=
  stdRepTensor_diag_single hq (comul_dInv q n j) (counit_dInv q n j) (stdRep_dInv_single hq j) w

/-- Action of `k q i` on the basis vector `Finsupp.single w 1`. -/
@[simp] theorem stdRepTensor_k_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (i : Fin (n - 1)) (w : Fin r → Fin n) :
    stdRepTensor F hq n r (k q i) (Finsupp.single w 1) =
      (∏ s : Fin r, if (w s : ℕ) = (i : ℕ) + 1 then q
        else if (w s : ℕ) = (i : ℕ) then q⁻¹ else 1) • Finsupp.single w 1 :=
  stdRepTensor_diag_single hq (comul_k q n i) (counit_k q n i) (stdRep_k_single hq i) w

/-- Action of `kInv q i` on the basis vector `Finsupp.single w 1`. -/
@[simp] theorem stdRepTensor_kInv_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (i : Fin (n - 1)) (w : Fin r → Fin n) :
    stdRepTensor F hq n r (kInv q i) (Finsupp.single w 1) =
      (∏ s : Fin r, if (w s : ℕ) = (i : ℕ) + 1 then q⁻¹
        else if (w s : ℕ) = (i : ℕ) then q else 1) • Finsupp.single w 1 :=
  stdRepTensor_diag_single hq (comul_kInv q n i) (counit_kInv q n i) (stdRep_kInv_single hq i) w

private theorem fin_cons_update {α : Type*} {r : ℕ} (w : Fin (r + 1) → α) (s : Fin r) (x : α) :
    Fin.cons (w 0) (Function.update (Fin.tail w) s x) = Function.update w s.succ x := by
  ext t; cases t using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero s).symm]
  | succ t' => by_cases h : t' = s <;> [simp [h]; (simp [h]; rfl)]

private theorem fin_cons_update_zero {α : Type*} {r : ℕ} (w : Fin (r + 1) → α) (x : α) :
    Fin.cons x (Fin.tail w) = Function.update w 0 x := by
  ext t; cases t using Fin.cases <;> simp; rfl

private theorem stdRepTensor_chevalley_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} {x a b : UqGl F q n}
    (hcomul : Coalgebra.comul (R := F) x = x ⊗ₜ[F] a + b ⊗ₜ[F] x)
    (hcounit : Coalgebra.counit (R := F) x = 0)
    (ha_comul : Coalgebra.comul (R := F) a = a ⊗ₜ[F] a)
    (ha_counit : Coalgebra.counit (R := F) a = 1)
    (_hb_comul : Coalgebra.comul (R := F) b = b ⊗ₜ[F] b)
    (_hb_counit : Coalgebra.counit (R := F) b = 1)
    (ca cb : Fin n → F)
    (ha_vec : ∀ y, stdRep hq a (Pi.single y 1) = ca y • Pi.single y 1)
    (hb_vec : ∀ y, stdRep hq b (Pi.single y 1) = cb y • Pi.single y 1)
    (src dst : Fin n)
    (hx_vec : ∀ y, stdRep hq x (Pi.single y 1) = if y = src then Pi.single dst 1 else 0)
    (w : Fin r → Fin n) :
    stdRepTensor F hq n r x (Finsupp.single w 1) =
      ∑ s : Fin r, if w s = src then
        ((∏ t : Fin r, if t < s then cb (w t) else 1) *
         (∏ t : Fin r, if s < t then ca (w t) else 1)) •
          Finsupp.single (Function.update w s dst) 1 else 0 := by
  induction r with
  | zero => rw [stdRepTensor_zero_single, hcounit, zero_smul]; simp
  | succ r ih =>
    rw [stdRepTensor_succ_of_comul_add hq hcomul w, hx_vec,
      stdRepTensor_diag_single hq ha_comul ha_counit ha_vec, hb_vec, ih,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_sum, map_smul, map_sum,
      Finset.smul_sum, Fin.sum_univ_succ]
    congr 1
    · by_cases hw : w 0 = src
      · simp only [hw, ↓reduceIte, TensorProduct.tmul_smul, map_smul, tensorCombine_tmul,
          fin_cons_update_zero]
        congr 1
        have hp1 : (∏ t : Fin (r + 1), if t < 0 then cb (w t) else 1) = 1 :=
          Finset.prod_eq_one fun t _ ↦ by simp
        rw [hp1, one_mul, Fin.prod_univ_succ]
        simp only [lt_irrefl, ↓reduceIte, Fin.succ_pos, one_mul]; rfl
      · simp [hw]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : w s.succ = src
      · simp only [Fin.tail, hs, ↓reduceIte, TensorProduct.tmul_smul, map_smul, tensorCombine_tmul,
          fin_cons_update, smul_smul]
        congr 1
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff, Fin.not_lt_zero, one_mul,
          mul_assoc]
      · simp [Fin.tail, hs]

/-- Action of `e q i` on the basis vector `Finsupp.single w 1`. -/
@[simp] theorem stdRepTensor_e_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (i : Fin (n - 1)) (w : Fin r → Fin n) :
    stdRepTensor F hq n r (e q i) (Finsupp.single w 1) =
      ∑ s : Fin r,
        if w s = ⟨i.val, by omega⟩ then
          (∏ t : Fin r, if t < s then
            (if (w t : ℕ) = (i : ℕ) + 1 then q
             else if (w t : ℕ) = (i : ℕ) then q⁻¹ else 1)
           else 1) • Finsupp.single (Function.update w s ⟨i.val + 1, by omega⟩) 1
        else 0 := by
  rw [stdRepTensor_chevalley_single hq (comul_e q n i) (counit_e q n i)
    (by rw [← Bialgebra.comulAlgHom_apply, map_one]; rfl)
    (by rw [← Bialgebra.counitAlgHom_apply, map_one]) (comul_k q n i) (counit_k q n i)
    (fun _ ↦ 1) (fun x ↦ if (x : ℕ) = (i : ℕ) + 1 then q else if (x : ℕ) = (i : ℕ) then q⁻¹ else 1)
    (fun y ↦ by simp) (stdRep_k_single hq i) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
    (fun y ↦ by rw [stdRep_e_single]; simp [Fin.ext_iff]) w]
  simp only [ite_self, Finset.prod_const_one, mul_one]

/-- Action of `f q i` on the basis vector `Finsupp.single w 1`. -/
@[simp] theorem stdRepTensor_f_single {F : Type u} [Field F] {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (i : Fin (n - 1)) (w : Fin r → Fin n) :
    stdRepTensor F hq n r (f q i) (Finsupp.single w 1) =
      ∑ s : Fin r,
        if w s = ⟨i.val + 1, by omega⟩ then
          (∏ t : Fin r, if s < t then
            (if (w t : ℕ) = (i : ℕ) + 1 then q⁻¹
             else if (w t : ℕ) = (i : ℕ) then q else 1)
           else 1) • Finsupp.single (Function.update w s ⟨i.val, by omega⟩) 1
        else 0 := by
  rw [stdRepTensor_chevalley_single hq (comul_f q n i) (counit_f q n i)
    (comul_kInv q n i) (counit_kInv q n i)
    (by rw [← Bialgebra.comulAlgHom_apply, map_one]; rfl)
    (by rw [← Bialgebra.counitAlgHom_apply, map_one])
    (fun x ↦ if (x : ℕ) = (i : ℕ) + 1 then q⁻¹ else if (x : ℕ) = (i : ℕ) then q else 1)
    (fun _ ↦ 1) (stdRep_kInv_single hq i) (fun y ↦ by simp)
    ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
    (fun y ↦ by rw [stdRep_f_single]; simp [Fin.ext_iff]) w]
  simp only [ite_self, Finset.prod_const_one, one_mul]

end TensorRepresentation

/-! ### 4. Quantum Schur–Weyl commutation with the type-A Hecke algebra -/

section SchurWeyl
open TauCeti.KnotTheory TauCeti.BraidGroup

private def diagWt {F : Type u} (a b : F) [One F] (n : ℕ) (i : Fin (n - 1)) (x : Fin n) : F :=
  if (x : ℕ) = (i : ℕ) + 1 then a else if (x : ℕ) = (i : ℕ) then b else 1

private noncomputable def updateSlice {F : Type u} [Field F] {n r : ℕ} (src dst : Fin n)
    (c : (Fin r → Fin n) → F) (s : Fin r) : Module.End F ((Fin r → Fin n) →₀ F) :=
  Finsupp.linearCombination F fun w ↦
    if w s = src then c w • Finsupp.single (Function.update w s dst) 1 else 0

private theorem jimbo_decomp {F : Type u} [Field F] (q : Fˣ) {n r : ℕ} (m₀ m₁ : Fin r)
    (w : Fin r → Fin n) :
    jimboGenerator (ι := Fin n) q m₀ m₁ (Finsupp.single w 1) =
      (if w m₀ = w m₁ then (q : F) else if w m₀ < w m₁ then 0 else (q : F) - (q⁻¹ : Fˣ)) •
        Finsupp.single w 1 +
      (if w m₀ = w m₁ then (0 : F) else 1) •
        Finsupp.single (w ∘ Equiv.swap m₀ m₁) 1 := by
  rw [jimboGenerator_single_one]
  by_cases h1 : w m₀ = w m₁ <;> [simp [h1]; by_cases h2 : w m₀ < w m₁ <;>
    [simp [h1, h2]; (simp only [h1, ↓reduceIte, h2, one_smul]; rw [add_comm])]]

private theorem jimbo_eq {F : Type u} [Field F] (q : Fˣ) {n r : ℕ} {m₀ m₁ : Fin r}
    (hne : m₀ ≠ m₁) (w : Fin r → Fin n) (x : Fin n) :
    jimboGenerator q m₀ m₁ (Finsupp.single (Function.update (Function.update w m₀ x) m₁ x) 1) =
      (q : F) • Finsupp.single (Function.update (Function.update w m₀ x) m₁ x) 1 := by
  rw [jimboGenerator_single_update_update q hne]; simp

private theorem jimbo_lt {F : Type u} [Field F] (q : Fˣ) {n r : ℕ} {m₀ m₁ : Fin r}
    (hne : m₀ ≠ m₁) (w : Fin r → Fin n) {x y : Fin n} (hxy : x < y) :
    jimboGenerator q m₀ m₁ (Finsupp.single (Function.update (Function.update w m₀ x) m₁ y) 1) =
      Finsupp.single (Function.update (Function.update w m₀ y) m₁ x) 1 := by
  rw [jimboGenerator_single_update_update q hne]; simp [ne_of_lt hxy, hxy]

private theorem jimbo_gt {F : Type u} [Field F] (q : Fˣ) {n r : ℕ} {m₀ m₁ : Fin r}
    (hne : m₀ ≠ m₁) (w : Fin r → Fin n) {x y : Fin n} (hyx : y < x) :
    jimboGenerator q m₀ m₁ (Finsupp.single (Function.update (Function.update w m₀ x) m₁ y) 1) =
      Finsupp.single (Function.update (Function.update w m₀ y) m₁ x) 1 +
        ((q : F) - (q⁻¹ : Fˣ)) •
          Finsupp.single (Function.update (Function.update w m₀ x) m₁ y) 1 := by
  rw [jimboGenerator_single_update_update q hne]; simp [ne_of_gt hyx, not_lt.mpr (le_of_lt hyx)]

private theorem commute_updateSlice_jimbo {F : Type u} [Field F] (q : Fˣ) {n r : ℕ}
    (src dst : Fin n) (c : (Fin r → Fin n) → F) (m₀ m₁ s : Fin r)
    (hs0 : s ≠ m₀) (hs1 : s ≠ m₁) (hswap : ∀ w, c (w ∘ Equiv.swap m₀ m₁) = c w) :
    Commute (updateSlice src dst c s) (jimboGenerator (ι := Fin n) q m₀ m₁) := by
  have hσs : Equiv.swap m₀ m₁ s = s := Equiv.swap_apply_of_ne_of_ne hs0 hs1
  rw [Commute, SemiconjBy]
  apply Module.Basis.ext Finsupp.basisSingleOne
  intro w
  simp only [Finsupp.coe_basisSingleOne, mul_apply_eq_comp]
  have hupd_swap : Function.update (w ∘ Equiv.swap m₀ m₁) s dst =
      (Function.update w s dst) ∘ Equiv.swap m₀ m₁ := by
    ext t; by_cases ht : t = s
    · subst ht; simp [hσs]
    · have hne : Equiv.swap m₀ m₁ t ≠ s :=
        fun h ↦ ht ((Equiv.swap m₀ m₁).injective (h.trans hσs.symm))
      simp [ht, hne]
  have hu0 : Function.update w s dst m₀ = w m₀ := Function.update_of_ne hs0.symm _ _
  have hu1 : Function.update w s dst m₁ = w m₁ := Function.update_of_ne hs1.symm _ _
  rw [jimbo_decomp q m₀ m₁ w, map_add, map_smul, map_smul]
  simp only [updateSlice, Finsupp.linearCombination_single, one_smul, Function.comp_apply, hσs]
  by_cases hs : w s = src
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      map_smul, jimbo_decomp q m₀ m₁ (Function.update w s dst), hu0, hu1, hswap w, ← hupd_swap,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · exact mul_comm _ (c w)
    · exact mul_comm _ (c w)
  · simp [hs]

private theorem commute_of_jimbo_lt {F : Type u} [Field F] (q : Fˣ) {n r : ℕ}
    {m₀ m₁ : Fin r} (hm : m₀ < m₁) (L : Module.End F ((Fin r → Fin n) →₀ F))
    (heq : ∀ (w : Fin r → Fin n) (x : Fin n),
      L (jimboGenerator q m₀ m₁
        (Finsupp.single (Function.update (Function.update w m₀ x) m₁ x) 1)) =
      jimboGenerator q m₀ m₁
        (L (Finsupp.single (Function.update (Function.update w m₀ x) m₁ x) 1)))
    (hlt : ∀ (w : Fin r → Fin n) {x y : Fin n}, x < y →
      L (jimboGenerator q m₀ m₁
        (Finsupp.single (Function.update (Function.update w m₀ x) m₁ y) 1)) =
      jimboGenerator q m₀ m₁
        (L (Finsupp.single (Function.update (Function.update w m₀ x) m₁ y) 1))) :
    Commute L (jimboGenerator (ι := Fin n) q m₀ m₁) := by
  rw [Commute, SemiconjBy]
  apply Module.Basis.ext Finsupp.basisSingleOne
  intro w
  simp only [Finsupp.coe_basisSingleOne, mul_apply_eq_comp]
  have hne : m₀ ≠ m₁ := ne_of_lt hm
  have hw : w = Function.update (Function.update w m₀ (w m₀)) m₁ (w m₁) := by
    ext s; by_cases h1 : s = m₁ <;> by_cases h0 : s = m₀ <;> simp [h0, h1, hne]
  rcases lt_trichotomy (w m₀) (w m₁) with h | h | h
  · conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    exact hlt w h
  · conv_lhs => rw [hw, h]
    conv_rhs => rw [hw, h]
    exact heq w (w m₁)
  · let w' := Function.update (Function.update w m₀ (w m₁)) m₁ (w m₀)
    have hT : jimboGenerator (ι := Fin n) q m₀ m₁ (Finsupp.single w' 1) = Finsupp.single w 1 := by
      rw [jimbo_lt q hne w h, ← hw]
    have hcom := hlt w h
    have hsq := LinearMap.congr_fun (jimboGenerator_mul_self (ι := Fin n) q hne)
      (Finsupp.single w' 1)
    have hsq2 := LinearMap.congr_fun (jimboGenerator_mul_self (ι := Fin n) q hne)
      (L (Finsupp.single w' 1))
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      one_apply_eq_self] at hsq hsq2
    calc L (jimboGenerator (ι := Fin n) q m₀ m₁ (Finsupp.single w 1))
        = L (jimboGenerator (ι := Fin n) q m₀ m₁
            (jimboGenerator (ι := Fin n) q m₀ m₁ (Finsupp.single w' 1))) := by rw [hT]
      _ = ((q : F) - (q⁻¹ : Fˣ)) • L (jimboGenerator (ι := Fin n) q m₀ m₁ (Finsupp.single w' 1)) +
            L (Finsupp.single w' 1) := by rw [hsq, map_add, map_smul]
      _ = jimboGenerator (ι := Fin n) q m₀ m₁
            (jimboGenerator (ι := Fin n) q m₀ m₁ (L (Finsupp.single w' 1))) := by
          rw [hcom, ← hsq2]
      _ = jimboGenerator (ι := Fin n) q m₀ m₁ (L (Finsupp.single w 1)) := by rw [← hcom, hT]

private theorem commute_diag_jimbo {F : Type u} [Field F] (q : Fˣ) {n r : ℕ}
    (j k : Fin r) (L : Module.End F ((Fin r → Fin n) →₀ F)) (c : (Fin r → Fin n) → F)
    (hL : ∀ w : Fin r → Fin n, L (Finsupp.single w 1) = c w • Finsupp.single w 1)
    (hswap : ∀ w : Fin r → Fin n, c (w ∘ Equiv.swap j k) = c w) :
    Commute L (jimboGenerator (ι := Fin n) q j k) := by
  rw [Commute, SemiconjBy]
  apply Module.Basis.ext Finsupp.basisSingleOne
  intro w
  simp only [Finsupp.coe_basisSingleOne, mul_apply_eq_comp]
  rw [jimbo_decomp q j k w, map_add, map_smul, map_smul, hL w, hL (w ∘ Equiv.swap j k), hswap w,
    map_smul, jimbo_decomp q j k w, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_comm _ (c w)]
  simp only [mul_comm (c w) _]

private theorem update_update_comm {α β : Type*} [DecidableEq α] {m₀ m₁ : α}
    (hne : m₀ ≠ m₁) (w : α → β) (a b c : β) :
    Function.update (Function.update (Function.update w m₀ a) m₁ b) m₀ c =
      Function.update (Function.update w m₀ c) m₁ b := by
  ext s; by_cases h1 : s = m₁ <;> by_cases h0 : s = m₀ <;> simp [h0, h1, hne, hne.symm]

private theorem prod_update_pair {F : Type u} [CommMonoid F] {n r : ℕ}
    (g : Fin n → F) (w : Fin r → Fin n) {m₀ m₁ : Fin r}
    (a b : Fin n) (P : Fin r → Prop) [DecidablePred P] (h0 : ¬ P m₀) (h1 : ¬ P m₁) :
    (∏ t : Fin r, if P t then g (Function.update (Function.update w m₀ a) m₁ b t) else 1) =
      ∏ t : Fin r, if P t then g (w t) else 1 := by
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases ht : P t
  · have ht0 : t ≠ m₀ := fun h ↦ h0 (h ▸ ht)
    have ht1 : t ≠ m₁ := fun h ↦ h1 (h ▸ ht)
    simp [ht, ht0, ht1]
  · simp [ht]

private theorem pair_apply {F : Type u} [Field F] {n r : ℕ} (src dst : Fin n) (wt : Fin n → F)
    (P : Fin r → Fin r → Prop) [DecidableRel P] (m₀ m₁ : Fin r)
    (h0 : ¬ P m₀ m₀) (h1 : P m₀ m₁)
    (hiff : ∀ t, t ≠ m₀ → (P t m₁ ↔ P t m₀)) (w : Fin r → Fin n) :
    (updateSlice src dst (fun u ↦ ∏ t : Fin r, if P t m₀ then wt (u t) else 1) m₀ +
     updateSlice src dst (fun u ↦ ∏ t : Fin r, if P t m₁ then wt (u t) else 1) m₁)
      (Finsupp.single w 1) =
    (∏ t : Fin r, if P t m₀ then wt (w t) else 1) •
      ((if w m₀ = src then Finsupp.single (Function.update w m₀ dst) 1 else 0) +
       wt (w m₀) • (if w m₁ = src then Finsupp.single (Function.update w m₁ dst) 1 else 0)) := by
  simp only [LinearMap.add_apply, updateSlice, Finsupp.linearCombination_single, one_smul]
  have hp : (∏ t : Fin r, if P t m₁ then wt (w t) else 1) =
      wt (w m₀) * ∏ t : Fin r, if P t m₀ then wt (w t) else 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun t ↦ if P t m₀ then wt (w t) else 1) (Finset.mem_univ m₀)]
    simp only [h1, ↓reduceIte, h0, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    rw [if_congr (hiff t (Finset.mem_erase.mp ht).1) rfl rfl]
  rw [hp, smul_add, smul_smul, mul_comm _ (wt (w m₀))]
  split_ifs <;> simp

private theorem adj_lt_iff {r : ℕ} (m : Fin (r - 1)) {t : Fin r} (ht : t ≠ strand m) :
    (t < strandSucc m) ↔ (t < strand m) := by
  simp only [Fin.lt_def, val_strand, val_strandSucc]
  have : (t : ℕ) ≠ m := fun h ↦ ht (Fin.ext (by rw [val_strand]; exact h))
  omega

private theorem adj_gt_iff {r : ℕ} (m : Fin (r - 1)) {t : Fin r} (ht : t ≠ strandSucc m) :
    (strand m < t) ↔ (strandSucc m < t) := by
  simp only [Fin.lt_def, val_strand, val_strandSucc]
  have : (t : ℕ) ≠ m + 1 := fun h ↦ ht (Fin.ext (by rw [val_strandSucc]; exact h))
  omega

private theorem pair_e_upd {F : Type u} [Field F] {n r : ℕ} (src dst : Fin n) (wt : Fin n → F)
    (m : Fin (r - 1)) (w : Fin r → Fin n) (a b : Fin n) :
    (updateSlice src dst (fun u ↦ ∏ t : Fin r, if t < strand m then wt (u t) else 1) (strand m) +
     updateSlice src dst (fun u ↦ ∏ t : Fin r, if t < strandSucc m then wt (u t) else 1)
       (strandSucc m))
      (Finsupp.single (Function.update (Function.update w (strand m) a) (strandSucc m) b) 1) =
    (∏ t : Fin r, if t < strand m then wt (w t) else 1) •
      ((if a = src then
          Finsupp.single (Function.update (Function.update w (strand m) dst) (strandSucc m) b) 1
        else 0) +
       wt a • (if b = src then
          Finsupp.single (Function.update (Function.update w (strand m) a) (strandSucc m) dst) 1
        else 0)) := by
  have hm_lt : strand m < strandSucc m :=
    Fin.lt_def.mpr (by rw [val_strand, val_strandSucc]; omega)
  have hm_ne : strand m ≠ strandSucc m := strand_ne_strandSucc m
  rw [pair_apply src dst wt (· < ·) (strand m) (strandSucc m) (lt_irrefl _) hm_lt
    (fun _ ht ↦ adj_lt_iff m ht)]
  simp [hm_ne, update_update_comm hm_ne, prod_update_pair wt w a b (· < strand m)
    (lt_irrefl _) (not_lt.mpr (le_of_lt hm_lt))]

private theorem pair_f_upd {F : Type u} [Field F] {n r : ℕ} (src dst : Fin n) (wt : Fin n → F)
    (m : Fin (r - 1)) (w : Fin r → Fin n) (a b : Fin n) :
    (updateSlice src dst (fun u ↦ ∏ t : Fin r, if strand m < t then wt (u t) else 1) (strand m) +
     updateSlice src dst (fun u ↦ ∏ t : Fin r, if strandSucc m < t then wt (u t) else 1)
       (strandSucc m))
      (Finsupp.single (Function.update (Function.update w (strand m) a) (strandSucc m) b) 1) =
    (∏ t : Fin r, if strandSucc m < t then wt (w t) else 1) •
      (wt b • (if a = src then
          Finsupp.single (Function.update (Function.update w (strand m) dst) (strandSucc m) b) 1
        else 0) +
       (if b = src then
          Finsupp.single (Function.update (Function.update w (strand m) a) (strandSucc m) dst) 1
        else 0)) := by
  have hm_lt : strand m < strandSucc m :=
    Fin.lt_def.mpr (by rw [val_strand, val_strandSucc]; omega)
  have hm_ne : strand m ≠ strandSucc m := strand_ne_strandSucc m
  rw [add_comm, pair_apply src dst wt (fun t s ↦ s < t) (strandSucc m) (strand m)
    (lt_irrefl _) hm_lt (fun _ ht ↦ adj_gt_iff m ht)]
  simp [hm_ne, update_update_comm hm_ne, prod_update_pair wt w a b (strandSucc m < ·)
    (not_lt.mpr (le_of_lt hm_lt)) (lt_irrefl _), add_comm]

private theorem commute_ePair_aux {F : Type u} [Field F] (q : Fˣ) (n r : ℕ)
    (src dst : Fin n) (hsd : src < dst) (hnobet : ∀ z : Fin n, ¬ (src < z ∧ z < dst))
    (wt : Fin n → F) (hsrc : wt src = (q⁻¹ : Fˣ)) (hdst : wt dst = q)
    (hother : ∀ z : Fin n, z ≠ src → z ≠ dst → wt z = 1) (m : Fin (r - 1)) :
    Commute
      (updateSlice src dst (fun u ↦ ∏ t : Fin r, if t < strand m then wt (u t) else 1) (strand m) +
       updateSlice src dst (fun u ↦ ∏ t : Fin r, if t < strandSucc m then wt (u t) else 1)
         (strandSucc m))
      (jimboGenerator (ι := Fin n) q (strand m) (strandSucc m)) := by
  have hm_lt : strand m < strandSucc m :=
    Fin.lt_def.mpr (by rw [val_strand, val_strandSucc]; omega)
  have hm_ne : strand m ≠ strandSucc m := strand_ne_strandSucc m
  refine commute_of_jimbo_lt q hm_lt _ (fun w x ↦ ?_) (fun w x y hxy ↦ ?_)
  · rw [jimbo_eq q hm_ne, map_smul, pair_e_upd]
    by_cases hx : x = src
    · subst hx
      simp only [↓reduceIte, map_smul, map_add, jimbo_gt q hm_ne w hsd, jimbo_lt q hm_ne w hsd,
        hsrc, smul_add, smul_smul, Units.val_inv_eq_inv_val]
      rw [mul_comm _ (q : F)⁻¹, ← mul_assoc, mul_inv_cancel₀ q.ne_zero, one_mul]; module
    · simp [hx]
  · rw [jimbo_lt q hm_ne w hxy, pair_e_upd]
    conv_rhs => arg 2; rw [pair_e_upd]
    by_cases hx : x = src
    · have hy0 : y ≠ src := (hx ▸ hxy).ne'
      rcases lt_trichotomy y dst with hy1 | rfl | hy1
      · exact False.elim (hnobet y ⟨hx ▸ hxy, hy1⟩)
      · simp only [hx, hy0, ↓reduceIte, zero_add, smul_zero, add_zero, hdst, map_smul,
          jimbo_eq q hm_ne]
      · simp only [hx, hy0, ↓reduceIte, zero_add, smul_zero, add_zero,
          hother y hy0 (ne_of_gt hy1), one_smul, map_smul, jimbo_lt q hm_ne w hy1]
    · by_cases hy : y = src
      · have hxd : x < dst := hxy.trans (hy ▸ hsd)
        simp only [hx, hy, ↓reduceIte, zero_add, smul_zero, add_zero, hother x hx (ne_of_lt hxd),
          hsrc, one_smul, map_smul, jimbo_lt q hm_ne w hxd]
      · simp [hx, hy]

private theorem commute_fPair_aux {F : Type u} [Field F] (q : Fˣ) (n r : ℕ)
    (src dst : Fin n) (hds : dst < src) (hnobet : ∀ z : Fin n, ¬ (dst < z ∧ z < src))
    (wt : Fin n → F) (hsrc : wt src = (q⁻¹ : Fˣ)) (hdst : wt dst = q)
    (hother : ∀ z : Fin n, z ≠ src → z ≠ dst → wt z = 1) (m : Fin (r - 1)) :
    Commute
      (updateSlice src dst (fun u ↦ ∏ t : Fin r, if strand m < t then wt (u t) else 1) (strand m) +
       updateSlice src dst (fun u ↦ ∏ t : Fin r, if strandSucc m < t then wt (u t) else 1)
         (strandSucc m))
      (jimboGenerator (ι := Fin n) q (strand m) (strandSucc m)) := by
  have hm_lt : strand m < strandSucc m :=
    Fin.lt_def.mpr (by rw [val_strand, val_strandSucc]; omega)
  have hm_ne : strand m ≠ strandSucc m := strand_ne_strandSucc m
  refine commute_of_jimbo_lt q hm_lt _ (fun w x ↦ ?_) (fun w x y hxy ↦ ?_)
  · rw [jimbo_eq q hm_ne, map_smul, pair_f_upd]
    by_cases hx : x = src
    · subst hx
      simp only [↓reduceIte, map_smul, map_add, jimbo_lt q hm_ne w hds, jimbo_gt q hm_ne w hds,
        hsrc, smul_add, smul_smul, Units.val_inv_eq_inv_val]
      rw [mul_comm _ (q : F)⁻¹, ← mul_assoc, mul_inv_cancel₀ q.ne_zero, one_mul]; module
    · simp [hx]
  · rw [jimbo_lt q hm_ne w hxy, pair_f_upd]
    conv_rhs => arg 2; rw [pair_f_upd]
    by_cases hy : y = src
    · have hx1 : x ≠ src := (hy ▸ hxy).ne
      rcases lt_trichotomy x dst with hx0 | rfl | hx0
      · simp only [hy, hx1, ↓reduceIte, zero_add, smul_zero, add_zero, hother x hx1 (ne_of_lt hx0),
          one_smul, map_smul, jimbo_lt q hm_ne w hx0]
      · simp only [hy, hx1, ↓reduceIte, zero_add, smul_zero, add_zero, hdst, map_smul,
          jimbo_eq q hm_ne]
      · exact False.elim (hnobet x ⟨hx0, hy ▸ hxy⟩)
    · by_cases hx : x = src
      · have hdy : dst < y := (hx ▸ hds).trans hxy
        simp only [hx, hy, ↓reduceIte, zero_add, smul_zero, add_zero,
          hother y hy (ne_of_gt hdy), hsrc, one_smul, map_smul, jimbo_lt q hm_ne w hdy]
      · simp [hx, hy]

private theorem sum_erase_two {M : Type*} [AddCommMonoid M] {r : ℕ} (f : Fin r → M)
    {m₀ m₁ : Fin r} (hne : m₀ ≠ m₁) :
    (∑ s : Fin r, f s) = (f m₀ + f m₁) + ∑ s ∈ (Finset.univ.erase m₀).erase m₁, f s := by
  have h1 := Finset.add_sum_erase (Finset.univ.erase m₀) f
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₁⟩)
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m₀), ← h1, add_assoc]

private theorem commute_gen_jimbo {F : Type u} [Field F] (q : Fˣ)
    (hq : (q : F) - (q : F)⁻¹ ≠ 0) {n r : ℕ} (g : Gen n) (m : Fin (r - 1)) :
    Commute (stdRepTensor F hq n r (generator (q : F) g))
      (TauCeti.TypeAHeckeAlgebra.jimbo (Fin n) q (TauCeti.TypeAHeckeAlgebra.T q m)) := by
  rw [TauCeti.TypeAHeckeAlgebra.jimbo_T]
  let m₀ := strand m; let m₁ := strandSucc m
  have hm_ne : m₀ ≠ m₁ := strand_ne_strandSucc m
  have hm0v : (m₀ : ℕ) = m := val_strand m
  have hm1v : (m₁ : ℕ) = m + 1 := val_strandSucc m
  cases g with
  | d j =>
    rw [← d_def]
    exact commute_diag_jimbo q m₀ m₁ _ _ (stdRepTensor_d_single hq j) fun w ↦
      Fintype.prod_equiv (Equiv.swap m₀ m₁) _ _ fun _ ↦ rfl
  | dInv j =>
    rw [← dInv_def]
    exact commute_diag_jimbo q m₀ m₁ _ _ (stdRepTensor_dInv_single hq j) fun w ↦
      Fintype.prod_equiv (Equiv.swap m₀ m₁) _ _ fun _ ↦ rfl
  | e i =>
    have hi : (i : ℕ) < n - 1 := i.isLt
    rw [← e_def]
    let c : Fin r → (Fin r → Fin n) → F :=
      fun s u ↦ ∏ t : Fin r, if t < s then diagWt (q : F) q⁻¹ n i (u t) else 1
    let sl : Fin r → Module.End F ((Fin r → Fin n) →₀ F) :=
      fun s ↦ updateSlice ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (c s) s
    have he : stdRepTensor F hq n r (e (q : F) i) = ∑ s : Fin r, sl s := by
      apply Module.Basis.ext Finsupp.basisSingleOne
      intro w; rw [Finsupp.coe_basisSingleOne, stdRepTensor_e_single]; simp [sl, updateSlice, c,
        diagWt]
    rw [he, sum_erase_two sl hm_ne]
    refine Commute.add_left
      (commute_ePair_aux q n r ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
        (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
        (fun z ⟨h1, h2⟩ ↦ by simp only [Fin.lt_def] at h1 h2; omega)
        (diagWt (q : F) q⁻¹ n i) (by simp [diagWt]) (by simp [diagWt])
        (fun z h0 h1 ↦ by simp [diagWt, Fin.ext_iff.not.mp h0, Fin.ext_iff.not.mp h1]) m)
      (Commute.sum_left ((Finset.univ.erase m₀).erase m₁) sl _ fun s hs ↦ ?_)
    have hs1 : s ≠ m₁ := (Finset.mem_erase.mp hs).1
    have hs0 : s ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    refine commute_updateSlice_jimbo q _ _ (c s) m₀ m₁ s hs0 hs1 fun w ↦
      Fintype.prod_equiv (Equiv.swap m₀ m₁) _ _ fun t ↦ ?_
    simp only [Function.comp_apply]
    have hs0' : (s : ℕ) ≠ m := fun h ↦ hs0 (Fin.ext (hm0v ▸ h))
    have hs1' : (s : ℕ) ≠ m + 1 := fun h ↦ hs1 (Fin.ext (hm1v ▸ h))
    have hlt : Equiv.swap m₀ m₁ t < s ↔ t < s := by
      by_cases ht0 : t = m₀
      · subst ht0; rw [Equiv.swap_apply_left]; simp only [Fin.lt_def, hm0v, hm1v]; omega
      · by_cases ht1 : t = m₁
        · subst ht1; rw [Equiv.swap_apply_right]; simp only [Fin.lt_def, hm0v, hm1v]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ht0 ht1]
    rw [if_congr hlt rfl rfl]
  | f i =>
    have hi : (i : ℕ) < n - 1 := i.isLt
    rw [← f_def]
    let c : Fin r → (Fin r → Fin n) → F :=
      fun s u ↦ ∏ t : Fin r, if s < t then diagWt (q⁻¹ : F) q n i (u t) else 1
    let sl : Fin r → Module.End F ((Fin r → Fin n) →₀ F) :=
      fun s ↦ updateSlice ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ (c s) s
    have hf : stdRepTensor F hq n r (f (q : F) i) = ∑ s : Fin r, sl s := by
      apply Module.Basis.ext Finsupp.basisSingleOne
      intro w; rw [Finsupp.coe_basisSingleOne, stdRepTensor_f_single]; simp [sl, updateSlice, c,
        diagWt]
    rw [hf, sum_erase_two sl hm_ne]
    refine Commute.add_left
      (commute_fPair_aux q n r ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
        (Fin.lt_def.mpr (Nat.lt_succ_self i.val))
        (fun z ⟨h1, h2⟩ ↦ by simp only [Fin.lt_def] at h1 h2; omega)
        (diagWt (q⁻¹ : F) q n i) (by simp [diagWt]) (by simp [diagWt])
        (fun z h1 h0 ↦ by simp [diagWt, Fin.ext_iff.not.mp h0, Fin.ext_iff.not.mp h1]) m)
      (Commute.sum_left ((Finset.univ.erase m₀).erase m₁) sl _ fun s hs ↦ ?_)
    have hs1 : s ≠ m₁ := (Finset.mem_erase.mp hs).1
    have hs0 : s ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    refine commute_updateSlice_jimbo q _ _ (c s) m₀ m₁ s hs0 hs1 fun w ↦
      Fintype.prod_equiv (Equiv.swap m₀ m₁) _ _ fun t ↦ ?_
    simp only [Function.comp_apply]
    have hs0' : (s : ℕ) ≠ m := fun h ↦ hs0 (Fin.ext (hm0v ▸ h))
    have hs1' : (s : ℕ) ≠ m + 1 := fun h ↦ hs1 (Fin.ext (hm1v ▸ h))
    have hlt : s < Equiv.swap m₀ m₁ t ↔ s < t := by
      by_cases ht0 : t = m₀
      · subst ht0; rw [Equiv.swap_apply_left]; simp only [Fin.lt_def, hm0v, hm1v]; omega
      · by_cases ht1 : t = m₁
        · subst ht1; rw [Equiv.swap_apply_right]; simp only [Fin.lt_def, hm0v, hm1v]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne ht0 ht1]
    rw [if_congr hlt rfl rfl]

/-- Quantum Schur–Weyl commutation: for every `x : UqGl F q n` and
`h : TauCeti.TypeAHeckeAlgebra F q r`,
  `stdRepTensor F hq n r x` commutes with `jimbo (Fin n) q h`. -/
theorem commute_stdRepTensor_jimbo {F : Type u} [Field F] {q : Fˣ}
    (hq : (q : F) - (q : F)⁻¹ ≠ 0) {n r : ℕ}
    (x : UqGl F q n) (h : TauCeti.TypeAHeckeAlgebra F q r) :
    Commute (stdRepTensor F hq n r x) (TauCeti.TypeAHeckeAlgebra.jimbo (Fin n) q h) := by
  have hT : ∀ m : Fin (r - 1),
      Commute (stdRepTensor F hq n r x)
        (TauCeti.TypeAHeckeAlgebra.jimbo (Fin n) q (TauCeti.TypeAHeckeAlgebra.T q m)) := by
    intro m
    induction x using UqGl.induction with
    | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left c _
    | generator g => exact commute_gen_jimbo q hq g m
    | mul _ _ ha hb => rw [map_mul]; exact Commute.mul_left ha hb
    | add _ _ ha hb => rw [map_add]; exact Commute.add_left ha hb
  have hadj : h ∈ Algebra.adjoin F
      (Set.range (TauCeti.TypeAHeckeAlgebra.T (R := F) (n := r) q)) :=
    TauCeti.TypeAHeckeAlgebra.adjoin_range_T (R := F) (q := q) (n := r) ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (R := F)
    (p := fun y _ ↦ Commute (stdRepTensor F hq n r x) (TauCeti.TypeAHeckeAlgebra.jimbo (Fin n) q y))
    (fun _ hy ↦ by rcases hy with ⟨m, rfl⟩; exact hT m)
    (fun c ↦ by rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Commute.add_right ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Commute.mul_right ha hb)
    hadj

end SchurWeyl

/-! ### 5. Branching action and Lagrange interpolation projectors -/

section BranchingAndLagrange
variable {F : Type u} [Field F]

/-- Number of tensor positions where `w : Fin r → Fin (n + 1)` equals `Fin.last n`. -/
def countLast {n r : ℕ} (w : Fin r → Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun s ↦ w s = Fin.last n).card

/-- Definitional formula for `QuantumGroup.UqGl.countLast`. -/
theorem countLast_def {n r : ℕ} (w : Fin r → Fin (n + 1)) :
    countLast w = (Finset.univ.filter fun s ↦ w s = Fin.last n).card := (rfl)

/-- `countLast w ≤ r` for every `w : Fin r → Fin (n + 1)`. -/
theorem countLast_le {n r : ℕ} (w : Fin r → Fin (n + 1)) : countLast w ≤ r :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin r)

/-- On `(Fin r → Fin (n + 1)) →₀ F`, `d q (Fin.last n)` acts as `q ^ countLast w`. -/
theorem stdRepTensor_d_last_single {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (w : Fin r → Fin (n + 1)) :
    stdRepTensor F hq (n + 1) r (d q (Fin.last n)) (Finsupp.single w 1) =
      q ^ countLast w • Finsupp.single w 1 := by
  rw [stdRepTensor_d_single]; congr 1; rw [← Finset.prod_filter, Finset.prod_const, countLast_def]

/-- On `(Fin r → Fin (n + 1)) →₀ F`, `dInv q (Fin.last n)` acts as `(q⁻¹) ^ countLast w`. -/
theorem stdRepTensor_dInv_last_single {q : F} (hq : q - q⁻¹ ≠ 0)
    {n r : ℕ} (w : Fin r → Fin (n + 1)) :
    stdRepTensor F hq (n + 1) r (dInv q (Fin.last n)) (Finsupp.single w 1) =
      (q⁻¹) ^ countLast w • Finsupp.single w 1 := by
  rw [stdRepTensor_dInv_single]; congr 1; rw [← Finset.prod_filter, Finset.prod_const,
    countLast_def]

/-- Extends a word `u : Fin m → Fin n` along an order embedding `emb : Fin m ↪o Fin r`
to `Fin r → Fin (n + 1)` by filling off-image positions with `Fin.last n`. -/
noncomputable def extendWord {m n r : ℕ} (emb : Fin m ↪o Fin r) (u : Fin m → Fin n)
    (s : Fin r) : Fin (n + 1) :=
  if h : ∃ k, emb k = s then (u (Classical.choose h)).castSucc else Fin.last n

/-- Definitional formula for `QuantumGroup.UqGl.extendWord`. -/
theorem extendWord_def {m n r : ℕ} (emb : Fin m ↪o Fin r) (u : Fin m → Fin n) (s : Fin r) :
    extendWord emb u s =
      if h : ∃ k, emb k = s then (u (Classical.choose h)).castSucc else Fin.last n := (rfl)

/-- At `emb k`, `extendWord emb u` evaluates to `(u k).castSucc`. -/
@[simp] theorem extendWord_apply_emb {m n r : ℕ} (emb : Fin m ↪o Fin r) (u : Fin m → Fin n)
    (k : Fin m) : extendWord emb u (emb k) = (u k).castSucc := by
  rw [extendWord_def]; split_ifs with h
  · exact congrArg Fin.castSucc (congrArg u (emb.injective (Classical.choose_spec h)))
  · exact False.elim (h ⟨k, rfl⟩)

/-- Off `Set.range emb`, `extendWord emb u` evaluates to `Fin.last n`. -/
theorem extendWord_apply_of_notMem {m n r : ℕ} (emb : Fin m ↪o Fin r) (u : Fin m → Fin n)
    {s : Fin r} (hs : s ∉ Set.range emb) : extendWord emb u s = Fin.last n := by
  rw [extendWord_def]; split_ifs with h
  · exact False.elim (hs h)
  · rfl

private theorem extendWord_update {m n r : ℕ} (emb : Fin m ↪o Fin r) (u : Fin m → Fin n)
    (k : Fin m) (a : Fin n) :
    Function.update (extendWord emb u) (emb k) a.castSucc =
      extendWord emb (Function.update u k a) := by
  ext s
  by_cases hs : s ∈ Set.range emb
  · rcases hs with ⟨k', rfl⟩
    by_cases hk : k' = k <;> [subst hk; skip] <;> simp [emb.injective.ne, *]
  · rw [Function.update_of_ne (fun h ↦ hs ⟨k, h.symm⟩), extendWord_apply_of_notMem emb _ hs,
      extendWord_apply_of_notMem emb _ hs]

end BranchingAndLagrange

/-- Canonical `F`-linear embedding `((Fin m → Fin n) →₀ F) →ₗ[F] ((Fin r → Fin (n + 1)) →₀ F)`
induced by `extendWord emb`. -/
noncomputable def extendMap (F : Type u) [Field F] {m n r : ℕ} (emb : Fin m ↪o Fin r) :
    ((Fin m → Fin n) →₀ F) →ₗ[F] ((Fin r → Fin (n + 1)) →₀ F) :=
  Finsupp.lmapDomain F F (extendWord emb)

/-- Definitional formula for `QuantumGroup.UqGl.extendMap`. -/
theorem extendMap_def (F : Type u) [Field F] {m n r : ℕ} (emb : Fin m ↪o Fin r) :
    extendMap (n := n) F emb = Finsupp.lmapDomain F F (extendWord (n := n) emb) := (rfl)

/-- `extendMap F emb` sends `Finsupp.single u c` to `Finsupp.single (extendWord emb u) c`. -/
@[simp] theorem extendMap_single (F : Type u) [Field F] {m n r : ℕ} (emb : Fin m ↪o Fin r)
    (u : Fin m → Fin n) (c : F) :
    extendMap F emb (Finsupp.single u c) = Finsupp.single (extendWord emb u) c :=
  Finsupp.mapDomain_single

section BranchingAndLagrangeCont
variable {F : Type u} [Field F]

private theorem prod_extendWord_eq {m n r : ℕ} (emb : Fin m ↪o Fin r) (u : Fin m → Fin n)
    (g : Fin r → Fin (n + 1) → F) (hlast : ∀ s, s ∉ Set.range emb → g s (Fin.last n) = 1) :
    (∏ s : Fin r, g s (extendWord emb u s)) = ∏ k : Fin m, g (emb k) (u k).castSucc := by
  symm
  refine Fintype.prod_of_injective emb emb.injective
    (fun k ↦ g (emb k) (u k).castSucc) (fun s ↦ g s (extendWord emb u s))
    (fun s hs ↦ ?_) (fun k ↦ ?_)
  · rw [extendWord_apply_of_notMem emb u hs, hlast s hs]
  · rw [extendWord_apply_emb]

private theorem extendMap_sum_update {m n r : ℕ} (emb : Fin m ↪o Fin r) (u : Fin m → Fin n)
    (src_n dst_n : Fin n) (src_np1 dst_np1 : Fin (n + 1))
    (hsrc : src_np1 = src_n.castSucc) (hdst : dst_np1 = dst_n.castSucc)
    (wt_n : Fin n → F) (wt_np1 : Fin (n + 1) → F)
    (hwt_cast : ∀ y : Fin n, wt_np1 y.castSucc = wt_n y) (hwt_last : wt_np1 (Fin.last n) = 1)
    (rel : ∀ {k : ℕ}, Fin k → Fin k → Prop) [∀ k, DecidableRel (@rel k)]
    (hrel_emb : ∀ k t : Fin m, rel (emb t) (emb k) ↔ rel t k) :
    extendMap F emb
      (∑ k : Fin m, if u k = src_n then
        (∏ t : Fin m, if rel t k then wt_n (u t) else 1) •
          Finsupp.single (Function.update u k dst_n) 1 else 0) =
    ∑ s : Fin r, if extendWord emb u s = src_np1 then
      (∏ t : Fin r, if rel t s then wt_np1 (extendWord emb u t) else 1) •
        Finsupp.single (Function.update (extendWord emb u) s dst_np1) 1 else 0 := by
  rw [map_sum]
  refine Fintype.sum_of_injective emb emb.injective _ _ (fun s hs ↦ ?_) (fun k ↦ ?_)
  · rw [extendWord_apply_of_notMem emb u hs, hsrc]
    simp [(Fin.castSucc_ne_last src_n).symm]
  · by_cases hk : u k = src_n
    · have hs : extendWord emb u (emb k) = src_np1 := by simp [hk, hsrc]
      simp only [hk, ↓reduceIte, hs, map_smul, extendMap_single, hdst, extendWord_update]
      congr 1
      have hp := prod_extendWord_eq emb u
        (fun t x ↦ if rel t (emb k) then wt_np1 x else 1)
        (fun t _ ↦ by split_ifs <;> [exact hwt_last; rfl])
      simp only [hrel_emb, hwt_cast] at hp
      exact hp.symm
    · have hs : extendWord emb u (emb k) ≠ src_np1 := by
        rw [extendWord_apply_emb, hsrc]; exact (Fin.castSucc_injective n).ne hk
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs), map_zero]

/-- `inclSucc x` acts on `extendMap F emb v` as `extendMap F emb (stdRepTensor F hq n m x v)`. -/
theorem stdRepTensor_inclSucc_extendMap {q : F} (hq : q - q⁻¹ ≠ 0) {m n r : ℕ}
    (emb : Fin m ↪o Fin r) (x : UqGl F q n) (v : (Fin m → Fin n) →₀ F) :
    stdRepTensor F hq (n + 1) r (inclSucc x) (extendMap F emb v) =
      extendMap F emb (stdRepTensor F hq n m x v) := by
  induction x using UqGl.induction generalizing v with
  | algebraMap c => simp [AlgHom.commutes]
  | generator g =>
    suffices hlin : (stdRepTensor F hq (n + 1) r (inclSucc (generator q g))).comp
        (extendMap F emb) =
        (extendMap F emb).comp (stdRepTensor F hq n m (generator q g)) from
      LinearMap.congr_fun hlin v
    apply Module.Basis.ext Finsupp.basisSingleOne
    intro u
    simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, extendMap_single]
    cases g with
    | d j =>
      rw [← d_def, inclSucc_d, stdRepTensor_d_single, stdRepTensor_d_single, map_smul,
        extendMap_single]
      congr 1
      rw [prod_extendWord_eq emb u (fun _ x ↦ if x = j.castSucc then q else 1)
        (fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last j h.symm))]
      simp
    | dInv j =>
      rw [← dInv_def, inclSucc_dInv, stdRepTensor_dInv_single, stdRepTensor_dInv_single, map_smul,
        extendMap_single]
      congr 1
      rw [prod_extendWord_eq emb u (fun _ x ↦ if x = j.castSucc then q⁻¹ else 1)
        (fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.castSucc_ne_last j h.symm))]
      simp
    | e i =>
      have hi : (i : ℕ) < n - 1 := i.isLt
      rw [← e_def, inclSucc_e, stdRepTensor_e_single, stdRepTensor_e_single]
      refine (extendMap_sum_update emb u ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
        _ _ (Fin.ext rfl) (Fin.ext rfl)
        (diagWt q q⁻¹ n i)
        (diagWt q q⁻¹ (n + 1) (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i))
        (fun y ↦ by simp [diagWt]) (by simp [diagWt, show n ≠ (i : ℕ) + 1 by omega,
          show n ≠ (i : ℕ) by omega])
        (fun {k} a b ↦ a < b) (fun k t ↦ emb.lt_iff_lt)).symm
    | f i =>
      have hi : (i : ℕ) < n - 1 := i.isLt
      rw [← f_def, inclSucc_f, stdRepTensor_f_single, stdRepTensor_f_single]
      refine (extendMap_sum_update emb u ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
        _ _ (Fin.ext rfl) (Fin.ext rfl)
        (diagWt q⁻¹ q n i)
        (diagWt q⁻¹ q (n + 1) (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ n) 1) i))
        (fun y ↦ by simp [diagWt]) (by simp [diagWt, show n ≠ (i : ℕ) + 1 by omega,
          show n ≠ (i : ℕ) by omega])
        (fun {k} a b ↦ b < a) (fun k t ↦ emb.lt_iff_lt)).symm
  | mul _ _ hx hy => simp only [map_mul, mul_apply_eq_comp, hy, hx]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Positions in `w : Fin r → Fin (n + 1)` strictly below `Fin.last n`. -/
def activePos {n r : ℕ} (w : Fin r → Fin (n + 1)) : Finset (Fin r) :=
  Finset.univ.filter fun s ↦ w s ≠ Fin.last n

/-- Order-preserving enumeration of `activePos w`. -/
noncomputable def activeEmb {n r : ℕ} (w : Fin r → Fin (n + 1)) :
    Fin (activePos w).card ↪o Fin r :=
  (activePos w).orderEmbOfFin rfl

/-- Subword of `w : Fin r → Fin (n + 1)` on positions strictly below `Fin.last n`. -/
noncomputable def activeWord {n r : ℕ} (w : Fin r → Fin (n + 1))
    (k : Fin (activePos w).card) : Fin n :=
  ⟨(w (activeEmb w k)).val, by
    have hk := Finset.orderEmbOfFin_mem (activePos w) rfl k
    simp only [activePos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Fin.val_lt_last hk⟩

/-- Reconstructing `w : Fin r → Fin (n + 1)` from `activeEmb w` and `activeWord w`. -/
theorem extendWord_active {n r : ℕ} (w : Fin r → Fin (n + 1)) :
    extendWord (activeEmb w) (activeWord w) = w := by
  funext s
  by_cases hs : s ∈ activePos w
  · obtain ⟨k, rfl⟩ : s ∈ Set.range (activeEmb w) := by
      rw [activeEmb, Finset.range_orderEmbOfFin]; exact hs
    rw [extendWord_apply_emb, activeWord]; exact Fin.ext rfl
  · have hmem : s ∉ Set.range (activeEmb w) := by
      rw [activeEmb, Finset.range_orderEmbOfFin]; exact hs
    rw [extendWord_apply_of_notMem _ _ hmem]
    simp only [activePos, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
    exact hs.symm

/-- `inclSucc x` acts on `Finsupp.single w 1` via `activeEmb w` and `activeWord w`. -/
theorem stdRepTensor_inclSucc_single {q : F} (hq : q - q⁻¹ ≠ 0) {n r : ℕ}
    (x : UqGl F q n) (w : Fin r → Fin (n + 1)) :
    stdRepTensor F hq (n + 1) r (inclSucc x) (Finsupp.single w 1) =
      extendMap F (activeEmb w) (stdRepTensor F hq n _ x (Finsupp.single (activeWord w) 1)) := by
  conv_lhs => rw [← extendWord_active w, ← extendMap_single F (activeEmb w) (activeWord w) 1]
  exact stdRepTensor_inclSucc_extendMap hq (activeEmb w) x (Finsupp.single (activeWord w) 1)

private theorem fin_snoc_mk {α : Type*} {n : ℕ} (v : Fin n → α) (c : α) (k : ℕ) (hk : k < n) :
    Fin.snoc (α := fun _ ↦ α) v c ⟨k, Nat.lt_succ_of_lt hk⟩ = v ⟨k, hk⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ α) c v ⟨k, hk⟩

/-- On `Fin (n + 1) → F`, `inclSucc x` acts on `Fin.snoc v c` by `stdRep hq x v` on the first `n`
coordinates and `Coalgebra.counit (R := F) x * c` on the last coordinate. -/
theorem stdRep_inclSucc_snoc {q : F} (hq : q - q⁻¹ ≠ 0) {n : ℕ}
    (x : UqGl F q n) (v : Fin n → F) (c : F) :
    stdRep hq (inclSucc x) (Fin.snoc v c) =
      Fin.snoc (stdRep hq x v) (Coalgebra.counit (R := F) x * c) := by
  induction x using UqGl.induction generalizing v c with
  | algebraMap a =>
    ext s; cases s using Fin.lastCases <;> simp [AlgHom.commutes, Algebra.smul_def]
  | generator g =>
    cases g with
    | d j =>
      rw [← d_def, inclSucc_d, counit_d, one_mul]
      ext s; cases s using Fin.lastCases with
      | last => simp [stdRep_d_apply, (Fin.castSucc_ne_last j).symm]
      | cast j' => simp [stdRep_d_apply, Fin.castSucc_inj]
    | dInv j =>
      rw [← dInv_def, inclSucc_dInv, counit_dInv, one_mul]
      ext s; cases s using Fin.lastCases with
      | last => simp [stdRep_dInv_apply, (Fin.castSucc_ne_last j).symm]
      | cast j' => simp [stdRep_dInv_apply, Fin.castSucc_inj]
    | e i =>
      rw [← e_def, inclSucc_e, counit_e, zero_mul]
      ext s; cases s using Fin.lastCases with
      | last =>
        rw [stdRep_e_apply, Fin.snoc_last]
        exact ite_eq_right_iff.mpr fun h ↦ by
          have hi := i.isLt; simp only [Fin.val_last, Fin.val_castLE] at h; omega
      | cast j' =>
        rw [stdRep_e_apply, Fin.snoc_castSucc, stdRep_e_apply]; simp only [Fin.val_castSucc,
          Fin.val_castLE]
        split_ifs
        · exact fin_snoc_mk v c i.val (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1))
        · rfl
    | f i =>
      rw [← f_def, inclSucc_f, counit_f, zero_mul]
      ext s; cases s using Fin.lastCases with
      | last =>
        rw [stdRep_f_apply, Fin.snoc_last]
        exact ite_eq_right_iff.mpr fun h ↦ by
          have hi := i.isLt; simp only [Fin.val_last, Fin.val_castLE] at h; omega
      | cast j' =>
        rw [stdRep_f_apply, Fin.snoc_castSucc, stdRep_f_apply]; simp only [Fin.val_castSucc,
          Fin.val_castLE]
        split_ifs
        · exact fin_snoc_mk v c (i.val + 1) (Nat.add_lt_of_lt_sub i.isLt)
        · rfl
  | mul x y hx hy => simp only [map_mul, mul_apply_eq_comp, hy, hx, ← counit_apply, mul_assoc]
  | add x y hx hy => ext s; cases s using Fin.lastCases <;> simp [hx, hy, add_mul]

/-- Lagrange interpolation projector onto the `l`-th `d q (Fin.last n)`-eigenspace in
`UqGl F q (n + 1)`. -/
def lagrangeIdemp (q : F) (n r l : ℕ) : UqGl F q (n + 1) :=
  (((List.range (r + 1)).filter (· ≠ l)).map fun k ↦
    (q ^ l - q ^ k)⁻¹ • (d q (Fin.last n) - algebraMap F (UqGl F q (n + 1)) (q ^ k))).prod

/-- Definitional formula for `QuantumGroup.UqGl.lagrangeIdemp`. -/
theorem lagrangeIdemp_def (q : F) (n r l : ℕ) :
    lagrangeIdemp q n r l = (((List.range (r + 1)).filter (· ≠ l)).map fun k ↦
      (q ^ l - q ^ k)⁻¹ • (d q (Fin.last n) - algebraMap F (UqGl F q (n + 1)) (q ^ k))).prod :=
  (rfl)

/-- Every `lagrangeIdemp q n r l` belongs to `leviSubalgebra q n`. -/
theorem lagrangeIdemp_mem_leviSubalgebra (q : F) (n r l : ℕ) :
    lagrangeIdemp q n r l ∈ leviSubalgebra q n := by
  rw [lagrangeIdemp_def]
  refine Subalgebra.list_prod_mem _ fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
  exact Subalgebra.smul_mem _ (sub_mem (d_mem_leviSubalgebra q _) (algebraMap_mem _ _)) _

/-- `lagrangeIdemp q n r l` commutes with `inclSucc x` for every `x : UqGl F q n`. -/
theorem commute_lagrangeIdemp_inclSucc (q : F) (n r l : ℕ) (x : UqGl F q n) :
    Commute (lagrangeIdemp q n r l) (inclSucc x) := by
  rw [lagrangeIdemp_def]
  refine Commute.list_prod_left _ _ fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
  exact Commute.smul_left (Commute.sub_left (commute_d_last_inclSucc x)
    (Algebra.commute_algebraMap_left _ _)) _

/-- Any two Lagrange projectors commute in `UqGl F q (n + 1)`. -/
theorem commute_lagrangeIdemp (q : F) (n r l₁ l₂ : ℕ) :
    Commute (lagrangeIdemp q n r l₁) (lagrangeIdemp q n r l₂) := by
  rw [lagrangeIdemp_def, lagrangeIdemp_def]
  refine Commute.list_prod_left _ _ fun x hx ↦ Commute.list_prod_right _ _ fun y hy ↦ ?_
  rcases List.mem_map.mp hx with ⟨k₁, _, rfl⟩; rcases List.mem_map.mp hy with ⟨k₂, _, rfl⟩
  exact Commute.smul_left (Commute.smul_right
    (Commute.sub_left (Commute.sub_right (Commute.refl _) (Algebra.commute_algebraMap_right _ _))
      (Algebra.commute_algebraMap_left _ _)) _) _

private theorem list_prod_lagrange_single {q : F} (hq : q - q⁻¹ ≠ 0) {n r l : ℕ}
    (L : List ℕ) (w : Fin r → Fin (n + 1)) :
    stdRepTensor F hq (n + 1) r ((L.map fun k ↦
      (q ^ l - q ^ k)⁻¹ • (d q (Fin.last n) - algebraMap F (UqGl F q (n + 1)) (q ^ k))).prod)
      (Finsupp.single w 1) =
      (L.map fun k ↦ (q ^ l - q ^ k)⁻¹ * (q ^ countLast w - q ^ k)).prod •
        Finsupp.single w 1 := by
  induction L with
  | nil => simp
  | cons k t ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih, map_smul, map_smul,
      map_sub, AlgHom.commutes]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, stdRepTensor_d_last_single,
      Module.algebraMap_end_apply, ← sub_smul, smul_smul, List.map_cons, List.prod_cons]
    congr 1; ring

/-- `lagrangeIdemp q n r l` acts as `1` on `Finsupp.single w 1` when `countLast w = l`. -/
theorem stdRepTensor_lagrangeIdemp_single_eq {q : F} (hq : q - q⁻¹ ≠ 0) {n r l : ℕ}
    (hl : ∀ k ≤ r, k ≠ l → q ^ k - q ^ l ≠ 0) {w : Fin r → Fin (n + 1)} (hw : countLast w = l) :
    stdRepTensor F hq (n + 1) r (lagrangeIdemp q n r l) (Finsupp.single w 1) =
      Finsupp.single w 1 := by
  rw [lagrangeIdemp_def, list_prod_lagrange_single, hw]
  have h1 : (((List.range (r + 1)).filter (· ≠ l)).map fun k ↦
      (q ^ l - q ^ k)⁻¹ * (q ^ l - q ^ k)).prod = 1 := by
    refine List.prod_eq_one fun c hc ↦ ?_
    rcases List.mem_map.mp hc with ⟨k, hk, rfl⟩
    rw [List.mem_filter, List.mem_range] at hk
    exact inv_mul_cancel₀ fun h ↦
      hl k (by omega) (by simpa using hk.2) (by rw [← neg_sub, h, neg_zero])
  rw [h1, one_smul]

/-- `lagrangeIdemp q n r l` acts as `0` on `Finsupp.single w 1` when `countLast w ≠ l`. -/
theorem stdRepTensor_lagrangeIdemp_single_ne {q : F} (hq : q - q⁻¹ ≠ 0) {n r l : ℕ}
    {w : Fin r → Fin (n + 1)} (hw : countLast w ≠ l) :
    stdRepTensor F hq (n + 1) r (lagrangeIdemp q n r l) (Finsupp.single w 1) = 0 := by
  rw [lagrangeIdemp_def, list_prod_lagrange_single]
  have h0 : (0 : F) ∈ (((List.range (r + 1)).filter (· ≠ l)).map fun k ↦
      (q ^ l - q ^ k)⁻¹ * (q ^ countLast w - q ^ k)) :=
    List.mem_map.mpr ⟨countLast w, List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le (countLast_le w)), by simpa using hw⟩, by simp⟩
  rw [List.prod_eq_zero h0, zero_smul]

/-- Action of `lagrangeIdemp q n r l` on `Finsupp.single w 1`. -/
@[simp] theorem stdRepTensor_lagrangeIdemp_single {q : F} (hq : q - q⁻¹ ≠ 0) {n r l : ℕ}
    (hl : ∀ k ≤ r, k ≠ l → q ^ k - q ^ l ≠ 0) (w : Fin r → Fin (n + 1)) :
    stdRepTensor F hq (n + 1) r (lagrangeIdemp q n r l) (Finsupp.single w 1) =
      if countLast w = l then Finsupp.single w 1 else 0 := by
  split_ifs with hw
  · exact stdRepTensor_lagrangeIdemp_single_eq hq hl hw
  · exact stdRepTensor_lagrangeIdemp_single_ne hq hw

/-- `lagrangeIdemp q n r l` acts as an idempotent on `(Fin r → Fin (n + 1)) →₀ F`. -/
theorem stdRepTensor_lagrangeIdemp_mul_self {q : F} (hq : q - q⁻¹ ≠ 0) {n r l : ℕ}
    (hl : ∀ k ≤ r, k ≠ l → q ^ k - q ^ l ≠ 0) :
    stdRepTensor F hq (n + 1) r (lagrangeIdemp q n r l * lagrangeIdemp q n r l) =
      stdRepTensor F hq (n + 1) r (lagrangeIdemp q n r l) := by
  apply Module.Basis.ext Finsupp.basisSingleOne; intro w
  simp only [Finsupp.coe_basisSingleOne]
  rw [map_mul, mul_apply_eq_comp, stdRepTensor_lagrangeIdemp_single hq hl]
  split_ifs with hw <;> [exact stdRepTensor_lagrangeIdemp_single_eq hq hl hw; rw [map_zero]]

/-- Distinct Lagrange projectors are orthogonal on `(Fin r → Fin (n + 1)) →₀ F`. -/
theorem stdRepTensor_lagrangeIdemp_mul_of_ne {q : F} (hq : q - q⁻¹ ≠ 0) {n r l₁ l₂ : ℕ}
    (hl₁ : ∀ k ≤ r, k ≠ l₁ → q ^ k - q ^ l₁ ≠ 0) (hne : l₁ ≠ l₂) :
    stdRepTensor F hq (n + 1) r (lagrangeIdemp q n r l₁ * lagrangeIdemp q n r l₂) = 0 := by
  rw [(commute_lagrangeIdemp q n r l₁ l₂).eq]
  apply Module.Basis.ext Finsupp.basisSingleOne; intro w
  simp only [Finsupp.coe_basisSingleOne, LinearMap.zero_apply, map_mul, mul_apply_eq_comp]
  by_cases hw1 : countLast w = l₁
  · rw [stdRepTensor_lagrangeIdemp_single_eq hq hl₁ hw1]
    exact stdRepTensor_lagrangeIdemp_single_ne hq (hw1 ▸ hne)
  · rw [stdRepTensor_lagrangeIdemp_single_ne hq hw1, map_zero]

/-- Resolution of the identity by Lagrange projectors on `(Fin r → Fin (n + 1)) →₀ F`. -/
theorem sum_stdRepTensor_lagrangeIdemp {q : F} (hq : q - q⁻¹ ≠ 0) (n r : ℕ)
    (hdistinct : ∀ j ≤ r, ∀ k ≤ r, k ≠ j → q ^ k - q ^ j ≠ 0) :
    ∑ l ∈ Finset.range (r + 1), stdRepTensor F hq (n + 1) r (lagrangeIdemp q n r l) = 1 := by
  apply Module.Basis.ext Finsupp.basisSingleOne; intro w
  simp only [Finsupp.coe_basisSingleOne, LinearMap.sum_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single (countLast w)]
  · exact stdRepTensor_lagrangeIdemp_single_eq hq (hdistinct (countLast w) (countLast_le w)) rfl
  · intro l _ hl; exact stdRepTensor_lagrangeIdemp_single_ne hq hl.symm
  · intro hw; exact False.elim (hw (Finset.mem_range.mpr (Nat.lt_succ_of_le (countLast_le w))))

end BranchingAndLagrangeCont
end UqGl
end QuantumGroup
