/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.AcyclicParentCount
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Harer--Zagier One-Vertex Formula (Lass's Combinatorial Proof)

This module proves the Harer--Zagier one-vertex cell-graph enumeration formula via Bodo Lass's
(2001) combinatorial double-counting proof using the permutation-level BEST theorem and Cayley's
degree-sequence in-arborescence count from `AcyclicParentCount`, entirely under standard Lean
axioms.

## Main results

* `PaperLib.CellGraph.harerZagier_eval_nat`: for `1 ≤ m` and `N : ℕ`,
  `∑ g ∈ Finset.range (m / 2 + 1), cellGraphCount g ![2 * m] * N ^ (m + 1 - 2 * g) =`
  `(2 * m - 1)‼ * ∑ k ∈ Finset.Icc 1 (m + 1), 2 ^ (k - 1) * m.choose (k - 1) * N.choose k`.
* `PaperLib.CellGraph.harerZagier_poly_eq`: the corresponding polynomial identity in `ℚ[X]`
  expressed in the falling-factorial (`descPochhammer ℚ k`) basis.

## References

* J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math.
  **85** (1986), 457–485.
* B. Lass, *Démonstration combinatoire de la formule de Harer–Zagier*, C. R. Acad. Sci. Paris
  Sér. I Math. **333** (2001), 155–160.
-/

public section

open Finset
open scoped BigOperators Nat

namespace PaperLib.CellGraph

/-! ### 1. Fixed-Point-Free Involutions and Canonical Conjugacy -/

private abbrev FPFInvol (m : ℕ) :=
  {τ : Equiv.Perm (Fin (2 * m)) // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x)}

private def canonInv (m : ℕ) : Equiv.Perm (Fin m × Fin 2) where
  toFun p := (p.1, 1 - p.2)
  invFun p := (p.1, 1 - p.2)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases j <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases j <;> rfl

private lemma canonInv_apply (m : ℕ) (p : Fin m × Fin 2) :
    canonInv m p = (p.1, 1 - p.2) := rfl

private lemma canonInv_invol (m : ℕ) (p : Fin m × Fin 2) :
    canonInv m (canonInv m p) = p := by
  rcases p with ⟨i, j⟩; fin_cases j <;> simp [canonInv_apply]

private lemma canonInv_ne (m : ℕ) (p : Fin m × Fin 2) :
    canonInv m p ≠ p := by
  rcases p with ⟨i, j⟩
  intro h
  have h2 := congrArg Prod.snd h
  fin_cases j <;> simp [canonInv_apply] at h2

private lemma exists_equiv_canonInv {m : ℕ} (τ : FPFInvol m) :
    ∃ e : Fin m × Fin 2 ≃ Fin (2 * m), ∀ p, e (canonInv m p) = τ.1 (e p) := by
  classical
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun x ↦ x < τ.1 x
  have hdisj : Disjoint L (L.image τ.1) := by
    rw [Finset.disjoint_left]
    intro x hxL hxI
    obtain ⟨y, hyL, rfl⟩ := mem_image.mp hxI
    rw [mem_filter] at hxL hyL
    have h1 : τ.1 y < τ.1 (τ.1 y) := hxL.2
    rw [τ.2.1 y] at h1
    exact lt_asymm hyL.2 h1
  have hunion : L ∪ L.image τ.1 = Finset.univ := by
    ext x; simp only [L, mem_union, mem_filter, mem_univ, true_and, mem_image, iff_true]
    rcases lt_or_gt_of_ne (τ.2.2 x) with h | h
    · exact Or.inr ⟨τ.1 x, by rwa [τ.2.1 x], τ.2.1 x⟩
    · exact Or.inl h
  have hcardL : L.card = m := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective L τ.1.injective] at h1
    omega
  let emb : Fin m ≃o L := L.orderIsoOfFin hcardL
  have htau_mem : ∀ x : Fin (2 * m), x ∉ L → τ.1 x ∈ L := fun x hx ↦ by
    have hxU : x ∈ L ∪ L.image τ.1 := by rw [hunion]; exact mem_univ x
    rcases mem_union.mp hxU with h | h
    · exact absurd h hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rwa [τ.2.1 y]
  have htau_notMem : ∀ x : Fin (2 * m), x ∈ L → τ.1 x ∉ L := fun x hx htx ↦
    Finset.disjoint_left.mp hdisj htx (mem_image_of_mem τ.1 hx)
  refine ⟨{
    toFun := fun p ↦ if p.2 = 0 then (emb p.1).1 else τ.1 (emb p.1).1
    invFun := fun x ↦
      if hx : x ∈ L then (emb.symm ⟨x, hx⟩, 0) else (emb.symm ⟨τ.1 x, htau_mem x hx⟩, 1)
    left_inv := fun p ↦ by
      rcases p with ⟨i, b⟩
      fin_cases b
      · simp [(emb i).2]
      · simp only [Fin.reduceEq, ↓reduceIte, Fin.mk_one]
        have hnot : τ.1 (emb i).1 ∉ L := htau_notMem _ (emb i).2
        simp [hnot, τ.2.1]
    right_inv := fun x ↦ by
      by_cases hx : x ∈ L
      · simp [hx]
      · simp [hx, τ.2.1] }, ?_⟩
  intro ⟨i, b⟩
  fin_cases b
  · simp [canonInv_apply]
  · simp [canonInv_apply, τ.2.1]

private lemma orbitCount_fpf_invol {m : ℕ} (τ : FPFInvol m) :
    TauCeti.orbitCount τ.1 = m := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_canonInv τ
  have hconj : e.permCongr (canonInv m) = τ.1 := Equiv.ext fun x ↦ by
    simp only [Equiv.permCongr_apply]
    rw [he, e.apply_symm_apply]
  rw [← hconj, Equiv.orbitCount_permCongr, TauCeti.orbitCount_def]
  let qEquiv : Quotient (Equiv.Perm.SameCycle.setoid (canonInv m)) ≃ Fin m :=
    { toFun := Quotient.lift Prod.fst fun a b hab ↦ by
        obtain ⟨z, rfl⟩ := hab
        suffices ∀ k : ℤ, ∀ c : Fin m × Fin 2, ((canonInv m ^ k) c).1 = c.1 from (this z a).symm
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro c; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, canonInv_apply]
        | pred k ih =>
          intro c
          have hinv : (canonInv m)⁻¹ = canonInv m :=
            inv_eq_of_mul_eq_one_right (Equiv.ext fun p ↦ canonInv_invol m p)
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv, canonInv_apply]
      invFun := fun i ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid (canonInv m)) (i, 0)
      left_inv := Quotient.ind fun ⟨i, b⟩ ↦ Quotient.sound <| by
        fin_cases b
        · exact ⟨0, rfl⟩
        · exact ⟨(1 : ℤ), rfl⟩
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr qEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_fpf_invol_type.{u} {α : Type u} [Fintype α] {m : ℕ}
    (hcard : Fintype.card α = 2 * m) :
    Nat.card {τ : Equiv.Perm α // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x)} = (2 * m - 1)‼ := by
  classical
  induction m generalizing α with
  | zero =>
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by omega)
    have huniq : Unique {τ : Equiv.Perm α // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x)} :=
      { default := ⟨1, fun x ↦ IsEmpty.elim ‹IsEmpty α› x, fun x ↦ IsEmpty.elim ‹IsEmpty α› x⟩
        uniq := fun ⟨τ, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ IsEmpty.elim ‹IsEmpty α› x) }
    rw [Nat.card_unique]; rfl
  | succ m ih =>
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hpos
    let FPF (β : Type u) := {τ : Equiv.Perm β // (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x)}
    let Rest (y : {x : α // x ≠ a₀}) := {x : α // x ≠ a₀ ∧ x ≠ y.1}
    let splitEquiv : FPF α ≃ Σ y : {x : α // x ≠ a₀}, FPF (Rest y) :=
      { toFun := fun τ ↦
          let y : {x : α // x ≠ a₀} := ⟨τ.1 a₀, τ.2.2 a₀⟩
          ⟨y,
            ⟨{ toFun := fun x ↦ ⟨τ.1 x.1,
                 fun h ↦ x.2.2 (τ.1.injective (h.trans (τ.2.1 a₀).symm)),
                 fun h ↦ x.2.1 (τ.1.injective h)⟩
               invFun := fun x ↦ ⟨τ.1 x.1,
                 fun h ↦ x.2.2 (τ.1.injective (h.trans (τ.2.1 a₀).symm)),
                 fun h ↦ x.2.1 (τ.1.injective h)⟩
               left_inv := fun x ↦ Subtype.ext (τ.2.1 x.1)
               right_inv := fun x ↦ Subtype.ext (τ.2.1 x.1) },
             fun x ↦ Subtype.ext (τ.2.1 x.1),
             fun x hx ↦ τ.2.2 x.1 (congrArg Subtype.val hx)⟩⟩
        invFun := fun ⟨y, σ⟩ ↦
          ⟨{ toFun := fun x ↦
               if hx0 : x = a₀ then y.1
               else if hxy : x = y.1 then a₀
               else (σ.1 ⟨x, hx0, hxy⟩).1
             invFun := fun x ↦
               if hx0 : x = a₀ then y.1
               else if hxy : x = y.1 then a₀
               else (σ.1 ⟨x, hx0, hxy⟩).1
             left_inv := fun x ↦ by
               by_cases hx0 : x = a₀
               · subst hx0; simp [y.2]
               · by_cases hxy : x = y.1
                 · subst hxy; simp [hx0]
                 · have hmem := (σ.1 ⟨x, hx0, hxy⟩).2
                   simp only [hx0, hxy, ↓reduceDIte, hmem.1, hmem.2]
                   exact congrArg Subtype.val (σ.2.1 ⟨x, hx0, hxy⟩)
             right_inv := fun x ↦ by
               by_cases hx0 : x = a₀
               · subst hx0; simp [y.2]
               · by_cases hxy : x = y.1
                 · subst hxy; simp [hx0]
                 · have hmem := (σ.1 ⟨x, hx0, hxy⟩).2
                   simp only [hx0, hxy, ↓reduceDIte, hmem.1, hmem.2]
                   exact congrArg Subtype.val (σ.2.1 ⟨x, hx0, hxy⟩) },
           fun x ↦ by
             by_cases hx0 : x = a₀
             · subst hx0; simp [y.2]
             · by_cases hxy : x = y.1
               · subst hxy; simp [hx0]
               · have hmem := (σ.1 ⟨x, hx0, hxy⟩).2
                 simp only [Equiv.coe_fn_mk, hx0, hxy, ↓reduceDIte, hmem.1, hmem.2]
                 exact congrArg Subtype.val (σ.2.1 ⟨x, hx0, hxy⟩),
           fun x ↦ by
             by_cases hx0 : x = a₀
             · subst hx0; simp [y.2]
             · by_cases hxy : x = y.1
               · subst hxy; simp [hx0, Ne.symm y.2]
               · simp only [Equiv.coe_fn_mk, hx0, hxy, ↓reduceDIte]
                 exact fun h ↦ σ.2.2 ⟨x, hx0, hxy⟩ (Subtype.ext h)⟩
        left_inv := fun τ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
          by_cases hx0 : x = a₀
          · subst hx0; simp
          · by_cases hxy : x = τ.1 a₀
            · subst hxy; simp [hx0, τ.2.1]
            · simp [hx0, hxy]
        right_inv := fun ⟨y, σ⟩ ↦ by
          refine Sigma.ext (Subtype.ext (by simp)) ?_
          have hcast : ∀ (y' : {x : α // x ≠ a₀}) (hy' : y' = y) (σ' : FPF (Rest y')),
              (∀ x : Rest y', (σ'.1 x).1 =
                (σ.1 ⟨x.1, x.2.1, hy' ▸ x.2.2⟩).1) → HEq σ' σ := by
            rintro _ rfl σ' hval
            exact heq_of_eq (Subtype.ext <| Equiv.ext fun x ↦ Subtype.ext (hval x))
          refine hcast _ (Subtype.ext (by simp)) _ fun x ↦ ?_
          have h1 : x.1 ≠ a₀ := x.2.1
          have h2 : x.1 ≠ y.1 := by simpa using x.2.2
          simp [h1, h2] }
    rw [Nat.card_congr splitEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ y : {x : α // x ≠ a₀}, Fintype.card (FPF (Rest y)) = (2 * m - 1)‼ := fun y ↦ by
      rw [← Nat.card_eq_fintype_card]
      apply ih
      have hsub : (Finset.univ.filter fun x : α ↦ x ≠ a₀ ∧ x ≠ y.1) =
          (Finset.univ.erase a₀).erase y.1 := by
        ext x; simp [and_comm]
      rw [Fintype.card_subtype, hsub,
        Finset.card_erase_of_mem (mem_erase.mpr ⟨y.2, mem_univ _⟩),
        Finset.card_erase_of_mem (mem_univ a₀), Finset.card_univ, hcard]
      omega
    have hcard_y : Fintype.card {x : α // x ≠ a₀} = 2 * m + 1 := by
      rw [Fintype.card_subtype_compl,
        show Fintype.card {x : α // x = a₀} = 1 from Fintype.card_unique, hcard]
      omega
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_y]
    cases m with
    | zero => decide
    | succ m' =>
      rw [show 2 * (m' + 1 + 1) - 1 = (2 * (m' + 1) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two]
      have : 2 * (m' + 1) - 1 + 2 = 2 * (m' + 1) + 1 := by omega
      rw [this]

private lemma card_fpf_invol (m : ℕ) : Nat.card (FPFInvol m) = (2 * m - 1)‼ :=
  card_fpf_invol_type (Fintype.card_fin (2 * m))

/-! ### 2. Face Colorings and the Left-Hand Side Sum by Genus -/

private abbrev FaceColoring (m N : ℕ) :=
  {p : FPFInvol m × (Fin (2 * m) → Fin N) //
    ∀ x : Fin (2 * m), p.2 (finRotate (2 * m) x) = p.2 (p.1.1 x)}

private lemma exists_genus_of_fpf_invol {m : ℕ} (hm : 1 ≤ m) (τ : FPFInvol m) :
    ∃ g ∈ Finset.range (m / 2 + 1),
      (1 : ℤ) - (m : ℤ) + (TauCeti.orbitCount (finRotate (2 * m) * τ.1) : ℤ) =
        2 - 2 * (g : ℤ) := by
  let t : TauCeti.PermutationTriple (2 * m) :=
    TauCeti.PermutationTriple.ofTwo (finRotate (2 * m)) τ.1
  have hconn : t.IsConnected := by
    rw [TauCeti.PermutationTriple.isConnected_iff]
    refine ⟨by omega, ⟨fun x y ↦ ?_⟩⟩
    have horb : TauCeti.orbitCount (finRotate (2 * m)) ≤ 1 := by
      rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
    obtain ⟨z, hz⟩ := (TauCeti.orbitCount_le_one_iff.mp horb) x y
    exact ⟨⟨finRotate (2 * m) ^ z, zpow_mem t.σ0_mem_monodromyGroup z⟩, hz⟩
  have heuler : t.eulerChar =
      (1 : ℤ) - (m : ℤ) + (TauCeti.orbitCount (finRotate (2 * m) * τ.1) : ℤ) := by
    rw [t.eulerChar_def]
    have h0 : TauCeti.orbitCount t.σ0 = 1 := by
      change TauCeti.orbitCount (finRotate (2 * m)) = 1
      rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
    have h1 : TauCeti.orbitCount t.σ1 = m := orbitCount_fpf_invol τ
    have hinf : TauCeti.orbitCount t.σinf = TauCeti.orbitCount (finRotate (2 * m) * τ.1) := by
      change TauCeti.orbitCount (τ.1 * finRotate (2 * m))⁻¹ = _
      rw [Equiv.Perm.orbitCount_inv, TauCeti.orbitCount_mul_comm]
    rw [h0, h1, hinf]; push_cast; ring
  have h2g := hconn.two_sub_two_mul_genus
  rw [heuler] at h2g
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hpos : 0 < TauCeti.orbitCount (finRotate (2 * m) * τ.1) :=
    Equiv.Perm.orbitCount_pos (finRotate (2 * m) * τ.1)
  refine ⟨t.genus, mem_range.mpr (by omega), h2g.symm⟩

private lemma card_faceColoring_fiber {m N : ℕ} (τ : FPFInvol m) :
    Nat.card {col : Fin (2 * m) → Fin N // ∀ x, col (finRotate (2 * m) x) = col (τ.1 x)} =
      N ^ TauCeti.orbitCount (finRotate (2 * m) * τ.1) := by
  classical
  let π := finRotate (2 * m) * τ.1
  let e : {col : Fin (2 * m) → Fin N // ∀ x, col (finRotate (2 * m) x) = col (τ.1 x)} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid π) → Fin N) :=
    { toFun := fun col ↦ Quotient.lift col.1 fun x y hxy ↦ by
        obtain ⟨z, rfl⟩ := hxy
        have hstep : ∀ u, col.1 (π u) = col.1 u := fun u ↦ by
          change col.1 (finRotate (2 * m) (τ.1 u)) = col.1 u
          rw [col.2 (τ.1 u), τ.2.1 u]
        have hstep_inv : ∀ u, col.1 (π⁻¹ u) = col.1 u := fun u ↦ by
          have h := hstep (π⁻¹ u)
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
          exact h.symm
        suffices ∀ k : ℤ, ∀ u, col.1 ((π ^ k) u) = col.1 u from (this z x).symm
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih => intro u; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hstep]
        | pred k ih => intro u; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hstep_inv]
      invFun := fun f ↦ ⟨fun x ↦ f (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x), fun x ↦ by
        apply congrArg f; apply Quotient.sound
        refine ⟨(-1 : ℤ), ?_⟩
        rw [zpow_neg_one]
        apply π.injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        change finRotate (2 * m) x = finRotate (2 * m) (τ.1 (τ.1 x))
        rw [τ.2.1 x]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ funext (Quotient.ind fun _ ↦ rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, TauCeti.orbitCount_def]

private lemma card_faceColoring_eq_lhs {m N : ℕ} (hm : 1 ≤ m) :
    Nat.card (FaceColoring m N) =
      ∑ g ∈ Finset.range (m / 2 + 1), cellGraphCount g ![2 * m] * N ^ (m + 1 - 2 * g) := by
  classical
  let e1 : FaceColoring m N ≃
      Σ τ : FPFInvol m,
        {col : Fin (2 * m) → Fin N // ∀ x, col (finRotate (2 * m) x) = col (τ.1 x)} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ τ : FPFInvol m,
      Fintype.card {col : Fin (2 * m) → Fin N //
        ∀ x, col (finRotate (2 * m) x) = col (τ.1 x)} =
        N ^ TauCeti.orbitCount (finRotate (2 * m) * τ.1) := fun τ ↦ by
    rw [← Nat.card_eq_fintype_card]; exact card_faceColoring_fiber τ
  simp_rw [hfib]
  let G (g : ℕ) : Finset (FPFInvol m) :=
    Finset.univ.filter fun τ ↦
      (1 : ℤ) - (m : ℤ) + (TauCeti.orbitCount (finRotate (2 * m) * τ.1) : ℤ) = 2 - 2 * (g : ℤ)
  have hpart : (Finset.univ : Finset (FPFInvol m)) =
      (Finset.range (m / 2 + 1)).biUnion G := by
    ext τ; simp only [mem_univ, mem_biUnion, G, mem_filter, true_and, true_iff]
    exact exists_genus_of_fpf_invol hm τ
  have hdisj : Set.PairwiseDisjoint (Finset.range (m / 2 + 1) : Set ℕ) G := by
    intro g₁ _ g₂ _ hne
    change Disjoint (G g₁) (G g₂)
    rw [Finset.disjoint_left]
    intro τ h1 h2
    rw [mem_filter] at h1 h2
    have : (2 : ℤ) - 2 * (g₁ : ℤ) = 2 - 2 * (g₂ : ℤ) := h1.2.symm.trans h2.2
    exact hne (by omega)
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hconst : ∀ τ ∈ G g, N ^ TauCeti.orbitCount (finRotate (2 * m) * τ.1) =
      N ^ (m + 1 - 2 * g) := fun τ hτ ↦ by
    rw [mem_filter] at hτ
    have : TauCeti.orbitCount (finRotate (2 * m) * τ.1) = m + 1 - 2 * g := by omega
    rw [this]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [cellGraphCount_oneVertex_even g m (by omega), Nat.card_eq_fintype_card]
  let eG : {τ : FPFInvol m // τ ∈ G g} ≃
      {τ : Equiv.Perm (Fin (2 * m)) //
        (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧
          (1 : ℤ) - (m : ℤ) + (TauCeti.orbitCount (finRotate (2 * m) * τ) : ℤ) =
            2 - 2 * (g : ℤ)} :=
    { toFun := fun τ ↦ ⟨τ.1.1, τ.1.2.1, τ.1.2.2, (mem_filter.mp τ.2).2⟩
      invFun := fun τ ↦ ⟨⟨τ.1, τ.2.1, τ.2.2.1⟩, mem_filter.mpr ⟨mem_univ _, τ.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr eG]

/-! ### 3. Double-Counting Triples `(σ, τ, col)` -/

private abbrev Triple (m N : ℕ) :=
  {t : Equiv.Perm (Fin (2 * m)) × FPFInvol m × (Fin (2 * m) → Fin N) //
    TauCeti.orbitCount t.1 = 1 ∧ ∀ x, t.2.2 (t.1 x) = t.2.2 (t.2.1.1 x)}

private abbrev CanonPairs (m N : ℕ) :=
  {p : Equiv.Perm (Fin m × Fin 2) × (Fin m × Fin 2 → Fin N) //
    TauCeti.orbitCount p.1 = 1 ∧ ∀ x, p.2 (p.1 x) = p.2 (canonInv m x)}

private lemma doubleCount_triple {m N : ℕ} (hm : 1 ≤ m) :
    (2 * m - 1).factorial * Nat.card (FaceColoring m N) =
      (2 * m - 1)‼ * Nat.card (CanonPairs m N) := by
  classical
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have h1 : Nat.card (Triple m N) = (2 * m - 1).factorial * Nat.card (FaceColoring m N) := by
    let eS : Triple m N ≃
        Σ σ : {σ : Equiv.Perm (Fin (2 * m)) // TauCeti.orbitCount σ = 1},
          {p : FPFInvol m × (Fin (2 * m) → Fin N) // ∀ x, p.2 (σ.1 x) = p.2 (p.1.1 x)} :=
      { toFun := fun t ↦ ⟨⟨t.1.1, t.2.1⟩, ⟨t.1.2, t.2.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ σ : {σ : Equiv.Perm (Fin (2 * m)) // TauCeti.orbitCount σ = 1},
        Fintype.card {p : FPFInvol m × (Fin (2 * m) → Fin N) //
          ∀ x, p.2 (σ.1 x) = p.2 (p.1.1 x)} = Nat.card (FaceColoring m N) := fun σ ↦ by
      obtain ⟨e0, he0⟩ := exists_equiv_finRotate_of_orbitCount_eq_one σ.1 σ.2
      let e : Fin (2 * m) ≃ Fin (2 * m) := (finCongr (Fintype.card_fin (2 * m))).symm.trans e0
      have he : ∀ i : Fin (2 * m), e (finRotate (2 * m) i) = σ.1 (e i) := fun i ↦ by
        have hrot : ∀ (n : ℕ) (hn : n = 2 * m) (j : Fin (2 * m)),
            (finCongr hn).symm (finRotate (2 * m) j) = finRotate n ((finCongr hn).symm j) := by
          rintro _ rfl _; rfl
        change e0 ((finCongr (Fintype.card_fin (2 * m))).symm (finRotate (2 * m) i)) =
          σ.1 (e0 ((finCongr (Fintype.card_fin (2 * m))).symm i))
        rw [hrot _ (Fintype.card_fin (2 * m)) i]; exact he0 _
      let eqF : FaceColoring m N ≃
          {p : FPFInvol m × (Fin (2 * m) → Fin N) // ∀ x, p.2 (σ.1 x) = p.2 (p.1.1 x)} :=
        { toFun := fun p ↦
            ⟨⟨⟨e.permCongr p.1.1.1,
                fun x ↦ by simp [p.1.1.2.1],
                fun x hx ↦ p.1.1.2.2 (e.symm x)
                  (by simpa [Equiv.permCongr_apply] using congrArg e.symm hx)⟩,
              p.1.2 ∘ e.symm⟩, fun x ↦ by
              have hinv : e.symm (σ.1 x) = finRotate (2 * m) (e.symm x) :=
                e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
              simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hinv]
              exact p.2 (e.symm x)⟩
          invFun := fun p ↦
            ⟨⟨⟨e.symm.permCongr p.1.1.1,
                fun x ↦ by simp [p.1.1.2.1],
                fun x hx ↦ p.1.1.2.2 (e x)
                  (by simpa [Equiv.permCongr_apply] using congrArg e hx)⟩,
              p.1.2 ∘ e⟩, fun x ↦ by
              simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.apply_symm_apply, he]
              exact p.2 (e x)⟩
          left_inv := fun p ↦ Subtype.ext <| Prod.ext
            (Subtype.ext <| Equiv.ext fun x ↦ by simp)
            (funext fun x ↦ by simp)
          right_inv := fun p ↦ Subtype.ext <| Prod.ext
            (Subtype.ext <| Equiv.ext fun x ↦ by simp)
            (funext fun x ↦ by simp) }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eqF.symm]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      card_singleCycle_perm, Fintype.card_fin]
  have h2 : Nat.card (Triple m N) = (2 * m - 1)‼ * Nat.card (CanonPairs m N) := by
    let eT : Triple m N ≃
        Σ τ : FPFInvol m,
          {p : Equiv.Perm (Fin (2 * m)) × (Fin (2 * m) → Fin N) //
            TauCeti.orbitCount p.1 = 1 ∧ ∀ x, p.2 (p.1 x) = p.2 (τ.1 x)} :=
      { toFun := fun t ↦ ⟨t.1.2.1, ⟨⟨t.1.1, t.1.2.2⟩, t.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.2.1.1, p.1, p.2.1.2⟩, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eT, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ τ : FPFInvol m,
        Fintype.card {p : Equiv.Perm (Fin (2 * m)) × (Fin (2 * m) → Fin N) //
          TauCeti.orbitCount p.1 = 1 ∧ ∀ x, p.2 (p.1 x) = p.2 (τ.1 x)} =
          Nat.card (CanonPairs m N) := fun τ ↦ by
      obtain ⟨e, he⟩ := exists_equiv_canonInv τ
      let eqC : CanonPairs m N ≃
          {p : Equiv.Perm (Fin (2 * m)) × (Fin (2 * m) → Fin N) //
            TauCeti.orbitCount p.1 = 1 ∧ ∀ x, p.2 (p.1 x) = p.2 (τ.1 x)} :=
        { toFun := fun p ↦
            ⟨⟨e.permCongr p.1.1, p.1.2 ∘ e.symm⟩,
              by rw [Equiv.orbitCount_permCongr]; exact p.2.1,
              fun x ↦ by
                have hinv : e.symm (τ.1 x) = canonInv m (e.symm x) :=
                  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
                simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hinv]
                exact p.2.2 (e.symm x)⟩
          invFun := fun p ↦
            ⟨⟨e.symm.permCongr p.1.1, p.1.2 ∘ e⟩,
              by rw [Equiv.orbitCount_permCongr]; exact p.2.1,
              fun x ↦ by
                simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.apply_symm_apply, he]
                exact p.2.2 (e x)⟩
          left_inv := fun p ↦ Subtype.ext <| Prod.ext
            (Equiv.ext fun x ↦ by simp)
            (funext fun x ↦ by simp)
          right_inv := fun p ↦ Subtype.ext <| Prod.ext
            (Equiv.ext fun x ↦ by simp)
            (funext fun x ↦ by simp) }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eqC.symm]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      card_fpf_invol]
  exact h1.symm.trans h2

/-! ### 4. Stratification by Active Color Set and BEST + Cayley Evaluation -/

private abbrev SurjPairs (m k : ℕ) :=
  {p : Equiv.Perm (Fin m × Fin 2) × (Fin m × Fin 2 → Fin k) //
    TauCeti.orbitCount p.1 = 1 ∧ Function.Surjective p.2 ∧ ∀ x, p.2 (p.1 x) = p.2 (canonInv m x)}

private lemma card_canonPairs_eq_sum_surj {m N : ℕ} (hm : 1 ≤ m) :
    Nat.card (CanonPairs m N) =
      ∑ k ∈ Finset.Icc 1 N, N.choose k * Nat.card (SurjPairs m k) := by
  classical
  let imgOf (p : CanonPairs m N) : Finset (Fin N) := Finset.univ.image p.1.2
  have himg_card : ∀ p : CanonPairs m N, (imgOf p).card ∈ Finset.Icc 1 N := fun p ↦ by
    rw [mem_Icc]
    refine ⟨?_, ?_⟩
    · exact Finset.card_pos.mpr ⟨p.1.2 (⟨0, by omega⟩, 0), mem_image_of_mem _ (mem_univ _)⟩
    · calc (imgOf p).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
        _ = N := Fintype.card_fin N
  let F (_ : ℕ) (S : Finset (Fin N)) := {p : CanonPairs m N // imgOf p = S}
  have hpart : Nat.card (CanonPairs m N) =
      ∑ k ∈ Finset.Icc 1 N, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        Nat.card (F k S) := by
    rw [Nat.card_eq_fintype_card]
    let e : CanonPairs m N ≃
        Σ k : Finset.Icc 1 N, Σ S : (Finset.univ : Finset (Fin N)).powersetCard k.1, F k.1 S.1 :=
      { toFun := fun p ↦ ⟨⟨(imgOf p).card, himg_card p⟩,
          ⟨imgOf p, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩, ⟨p, rfl⟩⟩
        invFun := fun x ↦ x.2.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨k, S, ⟨p, hp⟩⟩ ↦ by
          have hk : (imgOf p).card = k.1 := hp ▸ (mem_powersetCard.mp S.2).2
          have hk' : (⟨(imgOf p).card, himg_card p⟩ : Finset.Icc 1 N) = k := Subtype.ext hk
          cases k; cases S
          dsimp only at hp hk hk'
          subst hk; subst hp; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.Icc 1 N)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin N)).powersetCard k.1)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      Nat.card (F k S) = Nat.card (SurjPairs m k) := fun S hS ↦ by
    have hScard : S.card = k := (mem_powersetCard.mp hS).2
    let emb : Fin k ≃o S := S.orderIsoOfFin hScard
    let eqS : SurjPairs m k ≃ F k S :=
      { toFun := fun p ↦
          ⟨⟨⟨p.1.1, fun x ↦ (emb (p.1.2 x)).1⟩, p.2.1, fun x ↦ by
            simp only [p.2.2.2 x]⟩, by
            ext c; simp only [imgOf, mem_image, mem_univ, true_and]
            refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (emb (p.1.2 x)).2, fun hc ↦ ?_⟩
            obtain ⟨x, hx⟩ := p.2.2.1 (emb.symm ⟨c, hc⟩)
            exact ⟨x, by rw [hx, emb.apply_symm_apply]⟩⟩
        invFun := fun q ↦
          ⟨⟨q.1.1.1, fun x ↦ emb.symm ⟨q.1.1.2 x,
              Finset.mem_of_subset (le_of_eq q.2) (mem_image_of_mem _ (mem_univ x))⟩⟩,
            q.1.2.1,
            fun j ↦ by
              have hj : (emb j).1 ∈ imgOf q.1 :=
                Finset.mem_of_subset (le_of_eq q.2.symm) (emb j).2
              obtain ⟨x, _, hx⟩ := mem_image.mp hj
              exact ⟨x, by simp [hx]⟩,
            fun x ↦ congrArg emb.symm (Subtype.ext (q.1.2.2 x))⟩
        left_inv := fun p ↦ Subtype.ext <| Prod.ext rfl (funext fun x ↦ by simp)
        right_inv := fun q ↦ Subtype.ext <| Subtype.ext <| Prod.ext rfl (funext fun x ↦ by simp) }
    exact Nat.card_congr eqS.symm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_surjPairs_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (SurjPairs m 1) = (2 * m - 1).factorial := by
  have : Nonempty (Fin m × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  let e : SurjPairs m 1 ≃ {σ : Equiv.Perm (Fin m × Fin 2) // TauCeti.orbitCount σ = 1} :=
    { toFun := fun p ↦ ⟨p.1.1, p.2.1⟩
      invFun := fun σ ↦ ⟨⟨σ.1, fun _ ↦ 0⟩, σ.2,
        fun y ↦ ⟨(⟨0, by omega⟩, 0), Subsingleton.elim _ _⟩,
        fun _ ↦ rfl⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext rfl (funext fun _ ↦ Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, card_singleCycle_perm, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

private lemma fin2_sub_eq_of_ne {a b : Fin 2} (h : a ≠ b) : 1 - a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma tree_fst_injective {m k : ℕ} {r : Fin k} {col : Fin m × Fin 2 → Fin k}
    {t : {v : Fin k // v ≠ r} → Fin m × Fin 2}
    (hsrc : ∀ v, col (t v) = v.1)
    (hacyc : IsAcyclicParent r fun v ↦ col (canonInv m (t v))) :
    Function.Injective fun v ↦ (t v).1 := by
  intro u v huv
  by_contra hne
  have htne : t u ≠ t v := fun h ↦ hne (Subtype.ext (by rw [← hsrc u, ← hsrc v, h]))
  have hswap1 : canonInv m (t u) = t v := by
    apply Prod.ext
    · simpa [canonInv_apply] using huv
    · exact fin2_sub_eq_of_ne fun h ↦ htne (Prod.ext huv h)
  have hswap2 : canonInv m (t v) = t u := by rw [← hswap1, canonInv_invol]
  have hp1 : col (canonInv m (t u)) = v.1 := by rw [hswap1, hsrc v]
  have hp2 : col (canonInv m (t v)) = u.1 := by rw [hswap2, hsrc u]
  exact hacyc.not_two_cycle hp1 hp2

private lemma card_surjPairs_eulerian_fiber {m k : ℕ} (hk : 1 ≤ k)
    (col : Fin m × Fin 2 → Fin k) (hsurj : Function.Surjective col) :
    Nat.card {σ : Equiv.Perm (Fin m × Fin 2) //
        TauCeti.orbitCount σ = 1 ∧ ∀ x, col (σ x) = col (canonInv m x)} =
      Nat.card {t : {v : Fin k // v ≠ ⟨0, hk⟩} → Fin m × Fin 2 //
          (∀ v, col (t v) = v.1) ∧
            IsAcyclicParent ⟨0, hk⟩ fun v ↦ col (canonInv m (t v))} *
        ∏ v : Fin k, (outdeg col v - 1).factorial := by
  classical
  obtain ⟨e₀, he₀⟩ := hsurj ⟨0, hk⟩
  let dst : Fin m × Fin 2 → Fin k := fun x ↦ col (canonInv m x)
  have hbal : ∀ v : Fin k, outdeg col v = indeg dst v := fun v ↦ by
    rw [outdeg_def, indeg_def]
    refine Finset.card_bij (fun x _ ↦ canonInv m x)
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by simpa [dst,
        canonInv_invol] using (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ (canonInv m).injective h)
      fun x hx ↦ ⟨canonInv m x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩,
        canonInv_invol m x⟩
  have hpos : ∀ v : Fin k, 0 < outdeg col v := fun v ↦ by
    obtain ⟨x, hx⟩ := hsurj v
    rw [outdeg_def]; exact Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hiff : Nat.card {σ : Equiv.Perm (Fin m × Fin 2) //
      TauCeti.orbitCount σ = 1 ∧ ∀ x, col (σ x) = col (canonInv m x)} =
      Nat.card {σ : Equiv.Perm (Fin m × Fin 2) // IsEulerianPerm col dst σ} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ (isEulerianPerm_iff col dst _).symm)
  rw [hiff, card_eulerianPerm_eq col dst e₀ hbal hpos]
  congr 1
  let eTree : {t : {v : Fin k // v ≠ col e₀} → Fin m × Fin 2 //
      (∀ v, col (t v) = v.1) ∧ IsAcyclicParent (col e₀) fun v ↦ dst (t v)} ≃
      {t : {v : Fin k // v ≠ ⟨0, hk⟩} → Fin m × Fin 2 //
        (∀ v, col (t v) = v.1) ∧ IsAcyclicParent ⟨0, hk⟩ fun v ↦ dst (t v)} := by
    rw [he₀]
  exact Nat.card_congr eTree

private lemma card_surjPairs_gt {m k : ℕ} (hgt : m + 1 < k) :
    Nat.card (SurjPairs m k) = 0 := by
  have hk : 1 ≤ k := by omega
  apply Nat.card_eq_zero.mpr; left; refine ⟨fun p ↦ ?_⟩
  have hpos : 0 < Nat.card {σ : Equiv.Perm (Fin m × Fin 2) //
      TauCeti.orbitCount σ = 1 ∧ ∀ x, p.1.2 (σ x) = p.1.2 (canonInv m x)} :=
    Nat.card_pos_iff.mpr ⟨⟨p.1.1, p.2.1, p.2.2.2⟩, Finite.of_fintype _⟩
  rw [card_surjPairs_eulerian_fiber hk p.1.2 p.2.2.1] at hpos
  have htpos : 0 < Nat.card {t : {v : Fin k // v ≠ ⟨0, hk⟩} → Fin m × Fin 2 //
      (∀ v, p.1.2 (t v) = v.1) ∧
        IsAcyclicParent ⟨0, hk⟩ fun v ↦ p.1.2 (canonInv m (t v))} :=
    Nat.pos_of_mul_pos_right hpos
  obtain ⟨⟨t, hsrc, hacyc⟩⟩ := (Nat.card_pos_iff.mp htpos).1
  have hinj := tree_fst_injective hsrc hacyc
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_subtype_compl,
    show Fintype.card {v : Fin k // v = ⟨0, hk⟩} = 1 from Fintype.card_unique,
    Fintype.card_fin, Fintype.card_fin] at hle
  omega

private abbrev NonRoot (k : ℕ) (hk : 1 ≤ k) := {v : Fin k // v ≠ ⟨0, hk⟩}

private abbrev TreeEdges (m k : ℕ) (hk : 1 ≤ k) :=
  {t : NonRoot k hk → Fin m × Fin 2 // Function.Injective fun v ↦ (t v).1}

private abbrev AcycPar (k : ℕ) (hk : 1 ≤ k) :=
  {p : NonRoot k hk → Fin k // IsAcyclicParent (⟨0, hk⟩ : Fin k) p}

private abbrev Consist {m k : ℕ} {hk : 1 ≤ k}
    (t : TreeEdges m k hk) (p : AcycPar k hk) :=
  {col : Fin m × Fin 2 → Fin k //
    ∀ v : NonRoot k hk, col (t.1 v) = v.1 ∧ col (canonInv m (t.1 v)) = p.1 v}

private noncomputable def indegP {k : ℕ} {hk : 1 ≤ k} (p : AcycPar k hk) (w : Fin k) : ℕ :=
  (Finset.univ.filter fun v : NonRoot k hk ↦ p.1 v = w).card

private noncomputable def bOf {k : ℕ} {hk : 1 ≤ k} (p : AcycPar k hk) (w : Fin k) : ℕ :=
  if w = ⟨0, hk⟩ then indegP p ⟨0, hk⟩ - 1 else indegP p w

private lemma card_nonRoot {k : ℕ} (hk : 1 ≤ k) : Fintype.card (NonRoot k hk) = k - 1 := by
  classical
  rw [Fintype.card_subtype_compl,
    show Fintype.card {v : Fin k // v = ⟨0, hk⟩} = 1 from Fintype.card_unique, Fintype.card_fin]

private lemma indegP_root_pos {k : ℕ} (hk2 : 2 ≤ k) (p : AcycPar k (by omega)) :
    1 ≤ indegP p ⟨0, by omega⟩ := by
  classical
  obtain ⟨v, hv⟩ := p.2.exists_eq_root (v := ⟨1, by omega⟩)
    (fun h ↦ by have := congrArg Fin.val h; simp at this)
  exact Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩

private lemma bOf_mem_compositions {k : ℕ} (hk2 : 2 ≤ k) (p : AcycPar k (by omega)) :
    bOf p ∈ compositions k (k - 2) := by
  classical
  let r : Fin k := ⟨0, by omega⟩
  rw [mem_compositions]
  have hcr : 1 ≤ indegP p r := indegP_root_pos hk2 p
  have hsum_c : ∑ w : Fin k, indegP p w = k - 1 := by
    have h1 : ∑ w : Fin k, (Finset.univ.filter fun v : NonRoot k (by omega) ↦ p.1 v = w).card =
        Fintype.card (NonRoot k (by omega)) := by
      rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
      have hun : (Finset.univ : Finset (Fin k)).biUnion
          (fun w ↦ Finset.univ.filter fun v : NonRoot k (by omega) ↦ p.1 v = w) = Finset.univ := by
        ext v; simp
      rw [hun, Finset.card_univ]
    exact h1.trans (card_nonRoot (by omega))
  rw [← Finset.add_sum_erase _ _ (mem_univ r)] at hsum_c ⊢
  have hbr : bOf p r = indegP p r - 1 := by simp [bOf, r]
  have hrest : ∑ w ∈ Finset.univ.erase r, bOf p w =
      ∑ w ∈ Finset.univ.erase r, indegP p w :=
    Finset.sum_congr rfl fun w hw ↦ by
      simp only [bOf, ite_eq_right_iff]; intro h; exact absurd h (mem_erase.mp hw).1
  rw [hbr, hrest]; omega

private lemma card_surjPairs_swap_sum {m k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k)
    [Fintype (TreeEdges m k hk)] [Fintype (AcycPar k hk)] :
    Nat.card (SurjPairs m k) =
      ∑ t : TreeEdges m k hk, ∑ p : AcycPar k hk,
        ∑ col : Consist t p, ∏ v : Fin k, (outdeg col.1 v - 1).factorial := by
  classical
  let r : Fin k := ⟨0, hk⟩
  let SurjCol := {col : Fin m × Fin 2 → Fin k // Function.Surjective col}
  let e1 : SurjPairs m k ≃
      Σ col : SurjCol,
        {σ : Equiv.Perm (Fin m × Fin 2) //
          TauCeti.orbitCount σ = 1 ∧ ∀ x, col.1 (σ x) = col.1 (canonInv m x)} :=
    { toFun := fun p ↦ ⟨⟨p.1.2, p.2.2.1⟩, ⟨p.1.1, p.2.1, p.2.2.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.2.1, p.1.1⟩, p.2.2.1, p.1.2, p.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hstep1 : Nat.card (SurjPairs m k) =
      ∑ col : SurjCol,
        Nat.card {t : NonRoot k hk → Fin m × Fin 2 //
          (∀ v, col.1 (t v) = v.1) ∧ IsAcyclicParent r fun v ↦ col.1 (canonInv m (t v))} *
          ∏ v : Fin k, (outdeg col.1 v - 1).factorial := by
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    exact card_surjPairs_eulerian_fiber hk col.1 col.2
  have hconsist_surj : ∀ (t : TreeEdges m k hk) (p : AcycPar k hk) (col : Consist t p),
      Function.Surjective col.1 := fun t p col w ↦ by
    by_cases hw : w = r
    · rw [hw]
      obtain ⟨v, hv⟩ := p.2.exists_eq_root (v := ⟨1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; simp at this)
      exact ⟨canonInv m (t.1 v), (col.2 v).2.trans hv⟩
    · exact ⟨t.1 ⟨w, hw⟩, (col.2 ⟨w, hw⟩).1⟩
  let Tri := Σ col : SurjCol,
    {t : NonRoot k hk → Fin m × Fin 2 //
      (∀ v, col.1 (t v) = v.1) ∧ IsAcyclicParent r fun v ↦ col.1 (canonInv m (t v))}
  let Tri' := Σ t : TreeEdges m k hk, Σ p : AcycPar k hk, Consist t p
  let swapEquiv : Tri ≃ Tri' :=
    { toFun := fun ⟨col, t⟩ ↦
        ⟨⟨t.1, tree_fst_injective t.2.1 t.2.2⟩,
         ⟨fun v ↦ col.1 (canonInv m (t.1 v)), t.2.2⟩,
         ⟨col.1, fun v ↦ ⟨t.2.1 v, rfl⟩⟩⟩
      invFun := fun ⟨t, p, col⟩ ↦
        ⟨⟨col.1, hconsist_surj t p col⟩,
         ⟨t.1, fun v ↦ (col.2 v).1, by
           have heq : (fun v ↦ col.1 (canonInv m (t.1 v))) = p.1 := funext fun v ↦ (col.2 v).2
           rw [heq]; exact p.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨t, ht⟩, p, col⟩ ↦ by
        have hcast : ∀ (p₁ p₂ : AcycPar k hk), p₁ = p₂ →
            ∀ (c₁ : Consist ⟨t, ht⟩ p₁) (c₂ : Consist ⟨t, ht⟩ p₂),
            c₁.1 = c₂.1 → HEq c₁ c₂ := by
          rintro p₁ _ rfl c₁ c₂ hc; exact heq_of_eq (Subtype.ext hc)
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext (Subtype.ext (funext fun v ↦ (col.2 v).2)) ?_))
        exact hcast _ p (Subtype.ext (funext fun v ↦ (col.2 v).2)) _ col rfl }
  rw [hstep1]
  have hL : ∑ col : SurjCol,
      Nat.card {t : NonRoot k hk → Fin m × Fin 2 //
        (∀ v, col.1 (t v) = v.1) ∧ IsAcyclicParent r fun v ↦ col.1 (canonInv m (t v))} *
        ∏ v : Fin k, (outdeg col.1 v - 1).factorial =
      ∑ x : Tri, ∏ v : Fin k, (outdeg x.1.1 v - 1).factorial := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hR : ∑ x : Tri', ∏ v : Fin k, (outdeg x.2.2.1 v - 1).factorial =
      ∑ t : TreeEdges m k hk, ∑ p : AcycPar k hk, ∑ col : Consist t p,
        ∏ v : Fin k, (outdeg col.1 v - 1).factorial := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun t _ ↦ Fintype.sum_sigma _
  rw [hL, ← hR]
  exact Fintype.sum_equiv swapEquiv _ _ fun _ ↦ rfl

private noncomputable def remSetOf {m k : ℕ} {hk : 1 ≤ k} (t : TreeEdges m k hk) :
    Finset (Fin m × Fin 2) :=
  let treeIdx : Finset (Fin m) := Finset.univ.image fun v : NonRoot k hk ↦ (t.1 v).1
  Finset.univ.filter fun x ↦ x.1 ∉ treeIdx

private lemma card_remSetOf {m k : ℕ} {hk : 1 ≤ k} (hkm : k ≤ m + 1) (t : TreeEdges m k hk) :
    Fintype.card {x : Fin m × Fin 2 // x ∈ remSetOf t} = 2 * (m + 1 - k) := by
  classical
  let treeIdx : Finset (Fin m) := Finset.univ.image fun v : NonRoot k hk ↦ (t.1 v).1
  let treeSet : Finset (Fin m × Fin 2) := Finset.univ.filter fun x ↦ x.1 ∈ treeIdx
  have hcard_idx : treeIdx.card = k - 1 := by
    rw [Finset.card_image_of_injective _ t.2, Finset.card_univ, card_nonRoot hk]
  have hcard_tree : treeSet.card = 2 * (k - 1) := by
    have heq : treeSet = treeIdx ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨i, j⟩; simp [treeSet]
    rw [heq, Finset.card_product, hcard_idx, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [Fintype.card_coe]
  have h1 : treeSet.card + (remSetOf t).card = 2 * m := by
    have hrem : remSetOf t = Finset.univ.filter fun x : Fin m × Fin 2 ↦ x.1 ∉ treeIdx := by
      ext x; simp [remSetOf, treeIdx]
    rw [hrem, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  omega

private noncomputable def consistEquiv {m k : ℕ} {hk : 1 ≤ k}
    (t : TreeEdges m k hk) (p : AcycPar k hk) :
    Consist t p ≃ ({x : Fin m × Fin 2 // x ∈ remSetOf t} → Fin k) := by
  classical
  let treeIdx : Finset (Fin m) := Finset.univ.image fun v : NonRoot k hk ↦ (t.1 v).1
  have hrem_iff : ∀ x : Fin m × Fin 2, x ∈ remSetOf t ↔ x.1 ∉ treeIdx := fun x ↦ by
    simp [remSetOf, treeIdx]
  exact
    { toFun := fun col x ↦ col.1 x.1
      invFun := fun g ↦
        ⟨fun x ↦
          if hx : x ∈ remSetOf t then g ⟨x, hx⟩
          else
            have hmem : x.1 ∈ treeIdx := by
              by_contra h; exact hx ((hrem_iff x).mpr h)
            let v := Classical.choose (mem_image.mp hmem)
            if x = t.1 v then v.1 else p.1 v,
         fun v ↦ by
           have hmem1 : (t.1 v).1 ∈ treeIdx :=
             mem_image_of_mem (fun w : NonRoot k hk ↦ (t.1 w).1) (mem_univ v)
           have hmem2 : (canonInv m (t.1 v)).1 ∈ treeIdx := hmem1
           have hnot1 : t.1 v ∉ remSetOf t := fun h ↦ (hrem_iff (t.1 v)).mp h hmem1
           have hnot2 : canonInv m (t.1 v) ∉ remSetOf t := fun h ↦
             (hrem_iff (canonInv m (t.1 v))).mp h hmem2
           have hv_eq : ∀ (x : Fin m × Fin 2) (hmem : x.1 ∈ treeIdx),
               x.1 = (t.1 v).1 → Classical.choose (mem_image.mp hmem) = v := fun x hmem hx1 ↦
             t.2 ((Classical.choose_spec (mem_image.mp hmem)).2.trans hx1)
           constructor
           · simp only [hnot1, ↓reduceDIte]
             rw [hv_eq (t.1 v) hmem1 rfl]; simp
           · simp only [hnot2, ↓reduceDIte]
             rw [hv_eq (canonInv m (t.1 v)) hmem2 rfl,
               ite_eq_right_iff.mpr fun h ↦ absurd h (canonInv_ne m (t.1 v))]⟩
      left_inv := fun col ↦ Subtype.ext <| funext fun x ↦ by
        by_cases hx : x ∈ remSetOf t
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          have hmem : x.1 ∈ treeIdx := by by_contra h; exact hx ((hrem_iff x).mpr h)
          set v := Classical.choose (mem_image.mp hmem)
          have hv1 : (t.1 v).1 = x.1 := (Classical.choose_spec (mem_image.mp hmem)).2
          by_cases hxt : x = t.1 v
          · simp only [hxt, ↓reduceIte]; exact (col.2 v).1.symm
          · simp only [hxt, ↓reduceIte]
            have hxct : x = canonInv m (t.1 v) := by
              apply Prod.ext
              · simpa [canonInv_apply] using hv1.symm
              · exact (fin2_sub_eq_of_ne fun h ↦ hxt (Prod.ext hv1.symm h.symm)).symm
            rw [hxct, (col.2 v).2]
      right_inv := fun g ↦ funext fun x ↦ by simp [x.2] }

private lemma outdeg_consist_sub_one {m k : ℕ} (hk2 : 2 ≤ k)
    (t : TreeEdges m k (by omega)) (p : AcycPar k (by omega))
    (col : Consist t p) (w : Fin k) :
    outdeg col.1 w - 1 =
      (Finset.univ.filter fun x : {x : Fin m × Fin 2 // x ∈ remSetOf t} ↦
        consistEquiv t p col x = w).card + bOf p w := by
  classical
  have hk : 1 ≤ k := by omega
  let r : Fin k := ⟨0, hk⟩
  let treeIdx : Finset (Fin m) := Finset.univ.image fun v : NonRoot k hk ↦ (t.1 v).1
  let treeSet : Finset (Fin m × Fin 2) := Finset.univ.filter fun x ↦ x.1 ∈ treeIdx
  have hrem_eq_f : remSetOf t = Finset.univ.filter fun x : Fin m × Fin 2 ↦ x.1 ∉ treeIdx := by
    ext x; simp [remSetOf, treeIdx]
  have hsplit : outdeg col.1 w =
      (treeSet.filter fun x ↦ col.1 x = w).card +
        ((remSetOf t).filter fun x ↦ col.1 x = w).card := by
    rw [outdeg_def, hrem_eq_f, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1))]
    congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hrem_card : ((remSetOf t).filter fun x ↦ col.1 x = w).card =
      (Finset.univ.filter fun x : {x : Fin m × Fin 2 // x ∈ remSetOf t} ↦
        consistEquiv t p col x = w).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (mem_filter.mp hx).1⟩)
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      fun x hx ↦ ⟨x.1, mem_filter.mpr ⟨x.2, (mem_filter.mp hx).2⟩, Subtype.ext rfl⟩
  let S1 := Finset.univ.image t.1
  let S2 := Finset.univ.image fun v : NonRoot k hk ↦ canonInv m (t.1 v)
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨u, _, rfl⟩ := mem_image.mp h1
    obtain ⟨v, _, hv⟩ := mem_image.mp h2
    have huv : u = v := t.2 (by simpa [canonInv_apply] using congrArg Prod.fst hv.symm)
    subst huv; exact canonInv_ne m (t.1 u) hv
  have hunion12 : treeSet = S1 ∪ S2 := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨v, _, hv⟩ := mem_image.mp (mem_filter.mp hx).2
      by_cases h2 : x.2 = (t.1 v).2
      · exact mem_union_left _ (mem_image.mpr ⟨v, mem_univ _, Prod.ext hv h2.symm⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨v, mem_univ _, Prod.ext ?_ ?_⟩)
        · simpa [canonInv_apply] using hv
        · exact fin2_sub_eq_of_ne (Ne.symm h2)
    · rcases mem_union.mp hx with h | h
      · obtain ⟨v, _, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _,
          mem_image_of_mem (fun u : NonRoot k hk ↦ (t.1 u).1) (mem_univ v)⟩
      · obtain ⟨v, _, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _,
          mem_image_of_mem (fun u : NonRoot k hk ↦ (t.1 u).1) (mem_univ v)⟩
  have htree_eq : (treeSet.filter fun x ↦ col.1 x = w).card =
      (if w = r then 0 else 1) + indegP p w := by
    rw [hunion12, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj12)]
    congr 1
    · by_cases hw : w = r
      · subst hw; simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; obtain ⟨v, _, rfl⟩ := mem_image.mp hx
        rw [(col.2 v).1]; exact v.2
      · simp only [hw, ↓reduceIte]
        have hsing : S1.filter (fun x ↦ col.1 x = w) = {t.1 ⟨w, hw⟩} := by
          ext x; simp only [mem_filter, mem_singleton, S1, mem_image, mem_univ, true_and]
          refine ⟨fun ⟨⟨v, hv⟩, hcol⟩ ↦ ?_, fun h ↦ ⟨⟨⟨w, hw⟩, h.symm⟩, h ▸ (col.2 ⟨w, hw⟩).1⟩⟩
          subst hv; rw [(col.2 v).1] at hcol; subst hcol; rfl
        rw [hsing, Finset.card_singleton]
    · refine Finset.card_bij
        (fun x hx ↦ Classical.choose (mem_image.mp (mem_filter.mp hx).1)) ?_ ?_ ?_
      · intro x hx
        set v := Classical.choose (mem_image.mp (mem_filter.mp hx).1)
        have hv : canonInv m (t.1 v) = x :=
          (Classical.choose_spec (mem_image.mp (mem_filter.mp hx).1)).2
        rw [mem_filter]
        exact ⟨mem_univ _, by rw [← (col.2 v).2, hv]; exact (mem_filter.mp hx).2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Classical.choose_spec (mem_image.mp (mem_filter.mp hx₁).1)).2
        have h2 := (Classical.choose_spec (mem_image.mp (mem_filter.mp hx₂).1)).2
        rw [← h1, ← h2, heq]
      · intro v hv
        refine ⟨canonInv m (t.1 v),
          mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ v), (col.2 v).2.trans (mem_filter.mp hv).2⟩,
          ?_⟩
        have hspec := (Classical.choose_spec (mem_image.mp
          (mem_image_of_mem (fun u : NonRoot k hk ↦ canonInv m (t.1 u)) (mem_univ v)))).2
        exact t.2 (by simpa [canonInv_apply] using congrArg Prod.fst hspec)
  have hcr : 1 ≤ indegP p r := indegP_root_pos hk2 p
  rw [hsplit, hrem_card, htree_eq]
  by_cases hw : w = r
  · subst hw; simp only [bOf, r, ↓reduceIte] at hcr ⊢; omega
  · have hw0 : w ≠ ⟨0, hk⟩ := hw
    simp only [bOf, r, hw0, ↓reduceIte]; omega

private lemma sum_consist_eq {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m + 1)
    (t : TreeEdges m k (by omega)) (p : AcycPar k (by omega)) :
    ∑ col : Consist t p, ∏ w : Fin k, (outdeg col.1 w - 1).factorial =
      (2 * (m + 1 - k)).factorial * (∏ w : Fin k, (bOf p w).factorial) *
        ∑ a ∈ compositions k (2 * (m + 1 - k)),
          ∏ w : Fin k, (a w + bOf p w).choose (bOf p w) := by
  classical
  let B := 2 * (m + 1 - k)
  have hcard_rem : Fintype.card {x : Fin m × Fin 2 // x ∈ remSetOf t} = B := card_remSetOf hkm t
  let fib (g : {x : Fin m × Fin 2 // x ∈ remSetOf t} → Fin k) : Fin k → ℕ :=
    fun w ↦ (Finset.univ.filter fun x ↦ g x = w).card
  rw [Fintype.sum_equiv (consistEquiv t p) _ (fun g ↦ ∏ w : Fin k, (fib g w + bOf p w).factorial)
    (fun col ↦ Finset.prod_congr rfl fun w _ ↦ by rw [outdeg_consist_sub_one hk2 t p col w])]
  have hfib_mem : ∀ g, fib g ∈ compositions k B := fun g ↦ by
    rw [mem_compositions]
    have h1 : ∑ w : Fin k, (Finset.univ.filter fun x : {x : Fin m × Fin 2 // x ∈ remSetOf t} ↦
        g x = w).card = Fintype.card {x : Fin m × Fin 2 // x ∈ remSetOf t} := by
      rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)),
        show Finset.univ.biUnion (fun w : Fin k ↦ Finset.univ.filter fun x ↦ g x = w) =
          Finset.univ from by ext x; simp, Finset.card_univ]
    exact h1.trans hcard_rem
  rw [← Finset.sum_fiberwise_of_maps_to (fun g _ ↦ hfib_mem g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hconst : ∀ g ∈ Finset.univ.filter (fun g ↦ fib g = a),
      ∏ w : Fin k, (fib g w + bOf p w).factorial = ∏ w : Fin k, (a w + bOf p w).factorial :=
    fun g hg ↦ by rw [(mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcard_a : (Finset.univ.filter fun g ↦ fib g = a).card =
      Nat.card {g : {x : Fin m × Fin 2 // x ∈ remSetOf t} → Fin k //
        ∀ w : Fin k, (Finset.univ.filter fun x ↦ g x = w).card = a w} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext g; simp only [mem_filter, mem_univ, true_and, fib, funext_iff]
  have hmult := card_fun_fiber_mul_prod_factorial
    (ι := {x : Fin m × Fin 2 // x ∈ remSetOf t}) a ((mem_compositions.mp ha).trans hcard_rem.symm)
  rw [hcard_rem] at hmult
  have hfac_prod : ∏ w : Fin k, (a w + bOf p w).factorial =
      (∏ w : Fin k, (a w).factorial) * (∏ w : Fin k, (bOf p w).factorial) *
        (∏ w : Fin k, (a w + bOf p w).choose (bOf p w)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (bOf p w) (a w))
    rw [Nat.add_sub_cancel] at hch
    linarith
  rw [hcard_a, hfac_prod]
  calc Nat.card {g : {x : Fin m × Fin 2 // x ∈ remSetOf t} → Fin k //
          ∀ w : Fin k, (Finset.univ.filter fun x ↦ g x = w).card = a w} *
        ((∏ w : Fin k, (a w).factorial) * (∏ w : Fin k, (bOf p w).factorial) *
          ∏ w : Fin k, (a w + bOf p w).choose (bOf p w))
      = (Nat.card {g : {x : Fin m × Fin 2 // x ∈ remSetOf t} → Fin k //
          ∀ w : Fin k, (Finset.univ.filter fun x ↦ g x = w).card = a w} *
          ∏ w : Fin k, (a w).factorial) *
        (∏ w : Fin k, (bOf p w).factorial) *
          ∏ w : Fin k, (a w + bOf p w).choose (bOf p w) := by ring
    _ = B.factorial * (∏ w : Fin k, (bOf p w).factorial) *
          ∏ w : Fin k, (a w + bOf p w).choose (bOf p w) := by rw [hmult]

private lemma sum_acycPar_eq {m k : ℕ} (hk : 1 ≤ k) (hk2 : 2 ≤ k) (hkm : k ≤ m + 1)
    [Fintype (AcycPar k hk)] (t : TreeEdges m k hk) :
    ∑ p : AcycPar k hk, ∑ col : Consist t p,
        ∏ w : Fin k, (outdeg col.1 w - 1).factorial =
      (2 * m - 1).choose (k - 1) * (2 * m - k).factorial := by
  classical
  let r : Fin k := ⟨0, hk⟩
  let B := 2 * (m + 1 - k)
  simp_rw [sum_consist_eq hk2 hkm t]
  rw [← Finset.sum_fiberwise_of_maps_to (g := bOf) (fun p _ ↦ bOf_mem_compositions hk2 p)]
  have hterm_b : ∀ b ∈ compositions k (k - 2),
      ∑ p ∈ Finset.univ.filter (fun p : AcycPar k hk ↦ bOf p = b),
        B.factorial * (∏ w : Fin k, (bOf p w).factorial) *
          (∑ a ∈ compositions k B, ∏ w : Fin k, (a w + bOf p w).choose (bOf p w)) =
      B.factorial * (k - 2).factorial *
        ∑ a ∈ compositions k B, ∏ w : Fin k, (a w + b w).choose (b w) := fun b hb ↦ by
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : AcycPar k hk ↦ bOf p = b),
        B.factorial * (∏ w : Fin k, (bOf p w).factorial) *
          (∑ a ∈ compositions k B, ∏ w : Fin k, (a w + bOf p w).choose (bOf p w)) =
        B.factorial * (∏ w : Fin k, (b w).factorial) *
          (∑ a ∈ compositions k B, ∏ w : Fin k, (a w + b w).choose (b w)) := fun p hp ↦ by
      rw [(mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    let c : Fin k → ℕ := fun w ↦ if w = r then b r + 1 else b w
    have hcr : 1 ≤ c r := by simp [c]
    have hsum_c : ∑ w : Fin k, c w = k - 1 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ r)]
      have hbm := mem_compositions.mp hb
      rw [← Finset.add_sum_erase _ _ (mem_univ r)] at hbm
      have hrest : ∑ w ∈ Finset.univ.erase r, c w = ∑ w ∈ Finset.univ.erase r, b w :=
        Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hw).1
      simp only [c, ↓reduceIte] at *; omega
    have hcay := card_isAcyclicParent_degSeq k hk2 (Fintype.card_fin k) r c hcr hsum_c
    have hprod_b : ∏ w : Fin k, (b w).factorial =
        (c r - 1).factorial * ∏ w ∈ Finset.univ.erase r, (c w).factorial := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ r), show b r = c r - 1 by simp [c]]
      congr 1
      exact Finset.prod_congr rfl fun w hw ↦ by simp [c, (mem_erase.mp hw).1]
    have hcard_b : (Finset.univ.filter fun p : AcycPar k hk ↦ bOf p = b).card =
        Nat.card {p : NonRoot k hk → Fin k // IsAcyclicParent r p ∧
          ∀ w : Fin k, (Finset.univ.filter fun v : NonRoot k hk ↦ p v = w).card = c w} := by
      rw [Nat.card_eq_fintype_card]
      let eP : {p : AcycPar k hk // bOf p = b} ≃
          {p : NonRoot k hk → Fin k // IsAcyclicParent r p ∧
            ∀ w : Fin k, (Finset.univ.filter fun v : NonRoot k hk ↦ p v = w).card = c w} :=
        { toFun := fun p ↦ ⟨p.1.1, p.1.2, fun w ↦ by
            have hw := congrFun p.2 w
            by_cases hwr : w = r
            · subst hwr
              have hpos : 1 ≤ indegP p.1 r := indegP_root_pos hk2 p.1
              have hw' : indegP p.1 r - 1 = b r := by simpa [bOf, r] using hw
              simp only [c, ↓reduceIte]
              change indegP p.1 r = b r + 1
              omega
            · have hw' : indegP p.1 w = b w := by simpa [bOf, r, hwr] using hw
              simp only [c, hwr, ↓reduceIte]
              exact hw'⟩
          invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, funext fun w ↦ by
            have hw := p.2.2 w
            by_cases hwr : w = r
            · subst hwr
              have hw' : (Finset.univ.filter fun v : NonRoot k hk ↦ p.1 v = r).card = b r + 1 := by
                simpa [c] using hw
              change bOf ⟨p.1, p.2.1⟩ r = b r
              simp only [bOf, r, ↓reduceIte, indegP] at hw' ⊢
              omega
            · have hw' : (Finset.univ.filter fun v : NonRoot k hk ↦ p.1 v = w).card = b w := by
                simpa [c, hwr] using hw
              have hwr0 : w ≠ ⟨0, hk⟩ := hwr
              simp only [bOf, hwr0, ↓reduceIte, indegP]
              exact hw'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr eP]
    rw [hcard_b, hprod_b]
    calc Nat.card {p : NonRoot k hk → Fin k // IsAcyclicParent r p ∧
            ∀ w : Fin k, (Finset.univ.filter fun v : NonRoot k hk ↦ p v = w).card = c w} *
          (B.factorial * ((c r - 1).factorial * ∏ w ∈ Finset.univ.erase r, (c w).factorial) *
            ∑ a ∈ compositions k B, ∏ w : Fin k, (a w + b w).choose (b w))
        = B.factorial * (Nat.card {p : NonRoot k hk → Fin k // IsAcyclicParent r p ∧
            ∀ w : Fin k, (Finset.univ.filter fun v : NonRoot k hk ↦ p v = w).card = c w} *
            ((c r - 1).factorial * ∏ w ∈ Finset.univ.erase r, (c w).factorial)) *
            ∑ a ∈ compositions k B, ∏ w : Fin k, (a w + b w).choose (b w) := by ring
      _ = B.factorial * (k - 2).factorial *
            ∑ a ∈ compositions k B, ∏ w : Fin k, (a w + b w).choose (b w) := by rw [hcay]
  rw [Finset.sum_congr rfl hterm_b, ← Finset.mul_sum, sum_prod_choose_eq k hk (k - 2) B]
  have hAB : (k - 2) + B = 2 * m - k := by dsimp only [B]; omega
  have hABk : (k - 2) + B + k - 1 = 2 * m - 1 := by omega
  rw [hABk, hAB]
  have hch := Nat.choose_mul_factorial_mul_factorial (n := 2 * m - k) (k := k - 2) (by omega)
  have hsub : (2 * m - k) - (k - 2) = B := by dsimp only [B]; omega
  rw [hsub] at hch
  calc B.factorial * (k - 2).factorial *
        ((2 * m - 1).choose (k - 1) * (2 * m - k).choose (k - 2))
      = (2 * m - 1).choose (k - 1) *
          ((2 * m - k).choose (k - 2) * (k - 2).factorial * B.factorial) := by ring
    _ = (2 * m - 1).choose (k - 1) * (2 * m - k).factorial := by rw [hch]

private lemma card_surjPairs_ge_two {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m + 1) :
    Nat.card (SurjPairs m k) =
      2 ^ (k - 1) * m.choose (k - 1) * (2 * m - 1).factorial := by
  classical
  have hk : 1 ≤ k := by omega
  rw [card_surjPairs_swap_sum hk hk2]
  simp_rw [sum_acycPar_eq hk hk2 hkm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let eTE : TreeEdges m k hk ≃ (NonRoot k hk ↪ Fin m) × (NonRoot k hk → Fin 2) :=
    { toFun := fun t ↦ (⟨fun v ↦ (t.1 v).1, t.2⟩, fun v ↦ (t.1 v).2)
      invFun := fun p ↦ ⟨fun v ↦ (p.1 v, p.2 v), p.1.injective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_TE : Fintype.card (TreeEdges m k hk) =
      2 ^ (k - 1) * m.choose (k - 1) * (k - 1).factorial := by
    rw [Fintype.card_congr eTE, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_nonRoot hk,
        Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [hcard_TE]
  have hch2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m - 1) (k := k - 1) (by omega)
  have hsub2 : (2 * m - 1) - (k - 1) = 2 * m - k := by omega
  rw [hsub2] at hch2
  calc 2 ^ (k - 1) * m.choose (k - 1) * (k - 1).factorial *
        ((2 * m - 1).choose (k - 1) * (2 * m - k).factorial)
      = 2 ^ (k - 1) * m.choose (k - 1) *
          ((2 * m - 1).choose (k - 1) * (k - 1).factorial * (2 * m - k).factorial) := by ring
    _ = 2 ^ (k - 1) * m.choose (k - 1) * (2 * m - 1).factorial := by rw [hch2]

private lemma card_surjPairs_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    Nat.card (SurjPairs m k) =
      2 ^ (k - 1) * m.choose (k - 1) * (2 * m - 1).factorial := by
  by_cases hk1 : k = 1
  · subst hk1; simpa using card_surjPairs_one hm
  · exact card_surjPairs_ge_two (by omega) hkm

/-! ### 5. Main Harer--Zagier One-Vertex Formulas -/

/-- **Harer--Zagier one-vertex evaluation formula** (via Lass 2001): for all `1 ≤ m` and `N : ℕ`,
`∑ g ∈ Finset.range (m / 2 + 1), cellGraphCount g ![2 * m] * N ^ (m + 1 - 2 * g) =`
`(2 * m - 1)‼ * ∑ k ∈ Finset.Icc 1 (m + 1), 2 ^ (k - 1) * m.choose (k - 1) * N.choose k`. -/
theorem harerZagier_eval_nat (m N : ℕ) (hm : 1 ≤ m) :
    ∑ g ∈ Finset.range (m / 2 + 1), cellGraphCount g ![2 * m] * N ^ (m + 1 - 2 * g) =
      (2 * m - 1)‼ *
        ∑ k ∈ Finset.Icc 1 (m + 1), 2 ^ (k - 1) * m.choose (k - 1) * N.choose k := by
  have hdc := doubleCount_triple (N := N) hm
  rw [card_faceColoring_eq_lhs hm, card_canonPairs_eq_sum_surj hm] at hdc
  have hsum : ∑ k ∈ Finset.Icc 1 N, N.choose k * Nat.card (SurjPairs m k) =
      (2 * m - 1).factorial *
        ∑ k ∈ Finset.Icc 1 (m + 1), 2 ^ (k - 1) * m.choose (k - 1) * N.choose k := by
    let f : ℕ → ℕ := fun k ↦ N.choose k * Nat.card (SurjPairs m k)
    let g : ℕ → ℕ := fun k ↦ 2 ^ (k - 1) * m.choose (k - 1) * N.choose k * (2 * m - 1).factorial
    have hfg : ∀ k ∈ Finset.Icc 1 (min N (m + 1)), f k = g k := fun k hk ↦ by
      rw [mem_Icc] at hk
      dsimp only [f, g]
      rw [card_surjPairs_eq hm hk.1 (le_trans hk.2 (min_le_right _ _))]
      ring
    have hL : ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.Icc 1 (min N (m + 1)), f k := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) ?_).symm
      intro k hk hnot
      rw [mem_Icc] at hk hnot
      have hgt : m + 1 < k := by omega
      dsimp only [f]
      rw [card_surjPairs_gt hgt, mul_zero]
    have hR : ∑ k ∈ Finset.Icc 1 (m + 1), g k = ∑ k ∈ Finset.Icc 1 (min N (m + 1)), g k := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right _ _)) ?_).symm
      intro k hk hnot
      rw [mem_Icc] at hk hnot
      have hgt : N < k := by omega
      simp [g, Nat.choose_eq_zero_of_lt hgt]
    rw [hL, Finset.sum_congr rfl hfg, ← hR, ← Finset.sum_mul, mul_comm]
  rw [hsum] at hdc
  have hpos : 0 < (2 * m - 1).factorial := Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos (hdc.trans (by ring))

private lemma descPochhammer_eval_natCast_rat (N k : ℕ) :
    (descPochhammer ℚ k).eval (N : ℚ) = (k.factorial : ℚ) * (N.choose k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hlt : N < k + 1
    · rw [descPochhammer_eval_natCast_of_lt hlt, Nat.choose_eq_zero_of_lt hlt]
      simp
    · rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, ih]
      have hch := Nat.choose_succ_right_eq N k
      have hcast : ((N - k : ℕ) : ℚ) = (N : ℚ) - (k : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      rw [← hcast]
      have hnat : k.factorial * N.choose k * (N - k) = (k + 1).factorial * N.choose (k + 1) := by
        rw [Nat.factorial_succ]
        calc k.factorial * N.choose k * (N - k)
            = k.factorial * (N.choose k * (N - k)) := by ring
          _ = k.factorial * (N.choose (k + 1) * (k + 1)) := by rw [← hch]
          _ = (k + 1) * k.factorial * N.choose (k + 1) := by ring
      exact_mod_cast hnat

/-- **Harer--Zagier one-vertex polynomial identity**: for every `1 ≤ m`,
`∑ g ∈ Finset.range (m / 2 + 1), C (cellGraphCount g ![2 * m] : ℚ) * X ^ (m + 1 - 2 * g) =`
`C ((2 * m - 1)‼ : ℚ) * ∑ k ∈ Finset.Icc 1 (m + 1),`
`C ((2^(k-1) * m.choose (k-1) : ℚ) / k!) * descPochhammer ℚ k`. -/
theorem harerZagier_poly_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ g ∈ Finset.range (m / 2 + 1),
        Polynomial.C (cellGraphCount g ![2 * m] : ℚ) * Polynomial.X ^ (m + 1 - 2 * g) =
      Polynomial.C ((2 * m - 1)‼ : ℚ) *
        ∑ k ∈ Finset.Icc 1 (m + 1),
          Polynomial.C ((2 ^ (k - 1) * m.choose (k - 1) : ℚ) / (k.factorial : ℚ)) *
            descPochhammer ℚ k := by
  let P : Polynomial ℚ :=
    ∑ g ∈ Finset.range (m / 2 + 1),
      Polynomial.C (cellGraphCount g ![2 * m] : ℚ) * Polynomial.X ^ (m + 1 - 2 * g)
  let Q : Polynomial ℚ :=
    Polynomial.C ((2 * m - 1)‼ : ℚ) *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        Polynomial.C ((2 ^ (k - 1) * m.choose (k - 1) : ℚ) / (k.factorial : ℚ)) *
          descPochhammer ℚ k
  have heval : ∀ N : ℕ, 1 ≤ N → P.eval (N : ℚ) = Q.eval (N : ℚ) := fun N _ ↦ by
    have hnat : ((∑ g ∈ Finset.range (m / 2 + 1),
        cellGraphCount g ![2 * m] * N ^ (m + 1 - 2 * g) : ℕ) : ℚ) =
        (((2 * m - 1)‼ * ∑ k ∈ Finset.Icc 1 (m + 1),
          2 ^ (k - 1) * m.choose (k - 1) * N.choose k : ℕ) : ℚ) :=
      congrArg Nat.cast (harerZagier_eval_nat m N hm)
    push_cast at hnat
    have hP : P.eval (N : ℚ) =
        ∑ g ∈ Finset.range (m / 2 + 1),
          (cellGraphCount g ![2 * m] : ℚ) * (N : ℚ) ^ (m + 1 - 2 * g) := by
      change Polynomial.evalRingHom (N : ℚ) P = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
    have hQ : Q.eval (N : ℚ) =
        ((2 * m - 1)‼ : ℚ) *
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (2 : ℚ) ^ (k - 1) * (m.choose (k - 1) : ℚ) * (N.choose k : ℚ) := by
      change Polynomial.evalRingHom (N : ℚ) Q = _
      simp only [Q, map_mul, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [descPochhammer_eval_natCast_rat]
      have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
    rw [hP, hQ]; exact hnat
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.Icc 1 ((P - Q).natDegree + 1)).image (Nat.cast : ℕ → ℚ)
  have hSsub : S ⊆ (P - Q).roots.toFinset := fun x hx ↦ by
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, heval N (mem_Icc.mp hN).1, sub_self]
  have hScard : S.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hle : S.card ≤ (P - Q).natDegree :=
    (Finset.card_le_card hSsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

end PaperLib.CellGraph
