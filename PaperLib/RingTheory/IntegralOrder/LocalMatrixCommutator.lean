module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Tactic

/-!
# Dieudonné Gaussian Elimination over a Division Ring

Factors every invertible `(n + 1) × (n + 1)` matrix over a characteristic-zero division ring `D`
as a product of an element of the commutator subgroup `[GL_{n+1}(D), GL_{n+1}(D)]` and a single
diagonal matrix `diag(d, 1, ..., 1)` (`d ∈ Dˣ`). Proved under standard Lean axioms.

## Main results

- `PaperLib.IntegralOrder.diag0UnitHom`
- `PaperLib.IntegralOrder.exists_commutator_mul_diag0_matrix_divisionRing`

## References

- J. Dieudonné, *Les déterminants sur un corps non commutatif*, Bull. Soc. Math. France 71 (1943).
- I. Reiner, *Maximal Orders*, LMS Monographs 28, Oxford Univ. Press, 2003, §17.
-/

public section

open scoped Matrix commutatorElement

namespace PaperLib.IntegralOrder

section MatrixGaussianElimination

private def transvUnit {D : Type*} [Ring D] {m : ℕ} (i j : Fin m) (hij : i ≠ j) (a : D) :
    (Matrix (Fin m) (Fin m) D)ˣ where
  val := 1 + Matrix.single i j a
  inv := 1 + Matrix.single i j (-a)
  val_inv := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _, add_zero, add_assoc,
      ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _, add_zero, add_assoc,
      ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

/-- Embedding `Dˣ →* (M_{n+1}(D))ˣ` into the `(0, 0)` diagonal entry. -/
def diag0UnitHom (D : Type*) [Ring D] (n : ℕ) :
    Dˣ →* (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ where
  toFun u :=
    { val := Matrix.diagonal fun i : Fin (n + 1) ↦ if i = 0 then (u : D) else 1
      inv := Matrix.diagonal fun i : Fin (n + 1) ↦ if i = 0 then (↑u⁻¹ : D) else 1
      val_inv := by
        ext i j; by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      inv_val := by
        ext i j; by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij] }
  map_one' := Units.ext (by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij])
  map_mul' u v := Units.ext (by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij])

private lemma list_prod_one_add_of_mul_eq_zero {R α : Type*} [Ring R] (f : α → R)
    (h0 : ∀ a b : α, f a * f b = 0) :
    ∀ l : List α, (l.map fun a ↦ 1 + f a).prod = 1 + (l.map f).sum
  | [] => by simp
  | a :: tl => by
    rw [List.map_cons, List.prod_cons, list_prod_one_add_of_mul_eq_zero f h0 tl,
      List.map_cons, List.sum_cons, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
    have hmul0 : f a * (tl.map f).sum = 0 := by
      induction tl with
      | nil => simp
      | cons b bs ih => rw [List.map_cons, List.sum_cons, mul_add, h0 a b, ih, add_zero]
    rw [hmul0, add_zero, add_assoc, add_comm (tl.map f).sum (f a)]

private lemma transvUnit_mem_commutator {E D : Type*} [Field E] [CharZero E]
    [DivisionRing D] [Algebra E D] {m : ℕ} (i j : Fin m) (hij : i ≠ j) (a : D) :
    transvUnit i j hij a ∈ commutator (Matrix (Fin m) (Fin m) D)ˣ := by
  have h2ne : (2 : D) ≠ 0 := by
    rw [← map_ofNat (algebraMap E D) 2]
    exact (map_ne_zero_iff (algebraMap E D) (algebraMap E D).injective).mpr two_ne_zero
  let D2 : (Matrix (Fin m) (Fin m) D)ˣ :=
    { val := Matrix.diagonal fun k ↦ if k = i then (2 : D) else 1
      inv := Matrix.diagonal fun k ↦ if k = i then (2 : D)⁻¹ else 1
      val_inv := by
        ext r s; by_cases hrs : r = s
        · subst hrs; by_cases hr : r = i <;> simp [hr, h2ne]
        · simp [Matrix.diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs]
      inv_val := by
        ext r s; by_cases hrs : r = s
        · subst hrs; by_cases hr : r = i <;> simp [hr, h2ne]
        · simp [Matrix.diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs] }
  have heq : transvUnit i j hij a = ⁅D2, transvUnit i j hij a⁆ := by
    apply Units.ext
    change (1 + Matrix.single i j a : Matrix (Fin m) (Fin m) D) =
      D2.1 * (1 + Matrix.single i j a) * D2.2 * (1 + Matrix.single i j (-a))
    have hconj : D2.1 * (1 + Matrix.single i j a) * D2.2 = 1 + Matrix.single i j (2 * a) := by
      ext r s
      simp only [D2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply]
      have h1 : (Matrix.diagonal fun k ↦ if k = i then (2 : D) else 1) *
          (Matrix.diagonal fun k ↦ if k = i then (2 : D)⁻¹ else 1) = 1 := D2.val_inv
      rw [h1]; congr 1
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases h : i = r ∧ j = s
      · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single, hij.symm]
      · simp [Matrix.single, h]
    rw [hconj, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _, add_zero, add_assoc,
      ← Matrix.single_add]
    congr 1; ext r s; by_cases h : i = r ∧ j = s
    · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single, two_mul]
    · simp [Matrix.single, h]
  rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma diagPair_mem_commutator {E D : Type*} [Field E] [CharZero E]
    [DivisionRing D] [Algebra E D] {m : ℕ} (i j : Fin m) (hij : i ≠ j) (u : Dˣ) :
    ∃ d : (Matrix (Fin m) (Fin m) D)ˣ,
      d ∈ commutator (Matrix (Fin m) (Fin m) D)ˣ ∧
      (d : Matrix (Fin m) (Fin m) D) =
        Matrix.diagonal fun k ↦ if k = i then (u : D) else if k = j then (↑u⁻¹ : D) else 1 := by
  let W : Dˣ → (Matrix (Fin m) (Fin m) D)ˣ := fun v ↦
    transvUnit i j hij (v : D) * transvUnit j i hij.symm (-(↑v⁻¹ : D)) * transvUnit i j hij (v : D)
  have hW_mem : ∀ v : Dˣ, W v ∈ commutator (Matrix (Fin m) (Fin m) D)ˣ := fun v ↦
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (transvUnit_mem_commutator (E := E) i j hij _)
      (transvUnit_mem_commutator (E := E) j i hij.symm _))
      (transvUnit_mem_commutator (E := E) i j hij _)
  have hW_val : ∀ (v : Dˣ) (r s : Fin m), (W v : Matrix (Fin m) (Fin m) D) r s =
      if r = i ∧ s = j then (v : D) else if r = j ∧ s = i then -(↑v⁻¹ : D)
      else if r = s ∧ r ≠ i ∧ r ≠ j then 1 else 0 := fun v r s ↦ by
    change ((1 + Matrix.single i j (v : D)) * (1 + Matrix.single j i (-(↑v⁻¹ : D))) *
      (1 + Matrix.single i j (v : D))) r s = _
    have hexp : (1 + Matrix.single i j (v : D)) * (1 + Matrix.single j i (-(↑v⁻¹ : D))) *
        (1 + Matrix.single i j (v : D)) =
        1 - Matrix.single i i (1 : D) - Matrix.single j j (1 : D) +
          Matrix.single i j (v : D) + Matrix.single j i (-(↑v⁻¹ : D)) := by
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _]
      ext a b
      by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases ha' : a = j <;> by_cases hb' : b = i
      all_goals try (subst ha; exact absurd ha' hij)
      all_goals try (subst hb; exact absurd hb' hij.symm)
      all_goals simp [Matrix.single, ha, hb, ha', hb', hij, hij.symm, mul_neg, neg_mul,
        eq_comm (a := i), eq_comm (a := j)]
    rw [hexp]
    by_cases h1 : r = i ∧ s = j
    · rcases h1 with ⟨rfl, rfl⟩; simp [Matrix.single, hij, hij.symm, Matrix.one_apply_ne hij]
    · by_cases h2 : r = j ∧ s = i
      · rcases h2 with ⟨rfl, rfl⟩; simp [Matrix.single, hij, hij.symm, Matrix.one_apply_ne hij.symm]
      · by_cases h3 : r = s
        · subst h3
          by_cases hri : r = i
          · subst hri; simp [Matrix.single, hij, hij.symm]
          · by_cases hrj : r = j
            · subst hrj; simp [Matrix.single, hij, hij.symm]
            · simp [Matrix.single, hri, hrj, Ne.symm hri, Ne.symm hrj]
        · have hri_si : ¬ (r = i ∧ s = i) := fun ⟨hri, hsi⟩ ↦ h3 (hri.trans hsi.symm)
          have hrj_sj : ¬ (r = j ∧ s = j) := fun ⟨hrj, hsj⟩ ↦ h3 (hrj.trans hsj.symm)
          simp [Matrix.single, h1, h2, h3, hri_si, hrj_sj, Matrix.one_apply_ne h3,
            eq_comm (a := i), eq_comm (a := j)]
  refine ⟨W u * W (-1 : Dˣ), Subgroup.mul_mem _ (hW_mem u) (hW_mem (-1)), ?_⟩
  ext r s
  change (∑ k : Fin m, (W u : Matrix (Fin m) (Fin m) D) r k *
    (W (-1 : Dˣ) : Matrix (Fin m) (Fin m) D) k s) = _
  simp only [hW_val]
  by_cases hri : i = r
  · subst hri; rw [Finset.sum_eq_single j]
    · by_cases hsi : i = s
      · subst hsi; simp [hij.symm]
      · simp [hij.symm, Ne.symm hsi, Matrix.diagonal_apply_ne _ hsi]
    · intro k _ hkj; simp [hkj, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · by_cases hrj : j = r
    · subst hrj; rw [Finset.sum_eq_single i]
      · by_cases hsj : j = s
        · subst hsj; simp [hij, hij.symm]
        · simp [hij, hij.symm, Ne.symm hsj, Matrix.diagonal_apply_ne _ hsj]
      · intro k _ hki; simp [hki, hij.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · subst hrs; simp [Ne.symm hri, Ne.symm hrj]
        · simp [Ne.symm hri, Ne.symm hrj, hrs]
      · intro k _ hkr; simp [Ne.symm hri, Ne.symm hrj, Ne.symm hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr

/-- **Dieudonné Gaussian elimination over a division ring**: in characteristic zero, every
invertible matrix `g ∈ GL_{n+1}(D)` factors as `g = e * diag(d, 1, ..., 1)` with
`e ∈ [GL_{n+1}(D), GL_{n+1}(D)]` and `d ∈ Dˣ`. -/
theorem exists_commutator_mul_diag0_matrix_divisionRing
    {E D : Type*} [Field E] [CharZero E] [DivisionRing D] [Algebra E D] :
    ∀ (n : ℕ) (g : (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ),
      ∃ (e : (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ) (d : Dˣ),
        e ∈ commutator (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ ∧
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) D) = (e : Matrix (Fin (n + 1)) (Fin (n + 1)) D) *
          Matrix.diagonal (fun i : Fin (n + 1) ↦ if i = 0 then (d : D) else 1)
  | 0, g => by
    have h0 : g.1 0 0 * (g⁻¹).1 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 1) (Fin 1) D ↦ M 0 0) g.val_inv
    have h0' : (g⁻¹).1 0 0 * g.1 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 1) (Fin 1) D ↦ M 0 0) g.inv_val
    refine ⟨1, ⟨g.1 0 0, (g⁻¹).1 0 0, h0, h0'⟩, Subgroup.one_mem _, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp
  | n + 1, g => by
    let last : Fin (n + 2) := Fin.last (n + 1)
    have hcol_ne : ∃ r : Fin (n + 2), g.1 r last ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) D ↦ M last last) g.inv_val
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      exact zero_ne_one ((Finset.sum_eq_zero fun k _ ↦ by rw [hall k, mul_zero]).symm.trans h1)
    have hstep1 : ∃ e1 ∈ commutator (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ,
        ((e1 * g : (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ) : Matrix _ _ D) last last ≠ 0 := by
      by_cases hll : g.1 last last ≠ 0
      · exact ⟨1, Subgroup.one_mem _, by simpa using hll⟩
      · push Not at hll; obtain ⟨r, hr⟩ := hcol_ne
        have hrl : last ≠ r := fun h ↦ hr (h ▸ hll)
        refine ⟨transvUnit last r hrl 1, transvUnit_mem_commutator (E := E) last r hrl 1, ?_⟩
        change ((1 + Matrix.single last r (1 : D)) * g.1) last last ≠ 0
        rw [add_mul, one_mul, Matrix.add_apply, hll, zero_add, Matrix.single_mul_apply_same,
          one_mul]; exact hr
    obtain ⟨e1, he1_mem, he1_ne⟩ := hstep1
    let g1 := e1 * g
    have h0last : (0 : Fin (n + 2)) ≠ last := Fin.castSucc_ne_last (0 : Fin (n + 1))
    obtain ⟨dP, hdP_mem, hdP_val⟩ :=
      diagPair_mem_commutator (E := E) 0 last h0last (Units.mk0 (g1.1 last last) he1_ne)
    let g2 := dP * g1
    have hg2_ll : g2.1 last last = 1 := by
      change (dP.1 * g1.1) last last = 1
      rw [hdP_val, Matrix.diagonal_mul]
      simp only [h0last.symm, ↓reduceIte, Units.val_inv_eq_inv_val, Units.val_mk0]
      exact inv_mul_cancel₀ he1_ne
    let eL : (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ :=
      ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦
        transvUnit i.castSucc last (Fin.castSucc_ne_last i) (-g2.1 i.castSucc last)).prod
    have heL_mem : eL ∈ commutator (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ :=
      Subgroup.list_prod_mem _ fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact transvUnit_mem_commutator (E := E) _ _ _ _
    have heL_val : eL.1 = 1 + ∑ i : Fin (n + 1),
        Matrix.single i.castSucc last (-g2.1 i.castSucc last) := by
      have h1 : eL.1 = ((List.finRange (n + 1)).map fun i : Fin (n + 1) ↦
          1 + Matrix.single i.castSucc last (-g2.1 i.castSucc last)).prod := by
        change Units.coeHom _ eL = _; rw [map_list_prod, List.map_map]; rfl
      rw [h1, list_prod_one_add_of_mul_eq_zero
        (fun i : Fin (n + 1) ↦ Matrix.single i.castSucc last (-g2.1 i.castSucc last))
        (fun _ b ↦ Matrix.single_mul_single_of_ne _ _ _ _ (Fin.castSucc_ne_last b).symm _),
        Fin.sum_univ_def]
    let g3 := eL * g2
    have hg3_col : ∀ r : Fin (n + 2), g3.1 r last = if r = last then 1 else 0 := fun r ↦ by
      change (eL.1 * g2.1) r last = _
      rw [heL_val, add_mul, one_mul, Matrix.add_apply, Finset.sum_mul, Matrix.sum_apply]
      refine Fin.lastCases ?_ ?_ r
      · have h0 : ∑ i : Fin (n + 1),
            (Matrix.single i.castSucc last (-g2.1 i.castSucc last) * g2.1) last last = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            Matrix.single_mul_apply_of_ne _ _ _ _ _ (Fin.castSucc_ne_last i).symm _
        change g2.1 last last + _ = if last = last then 1 else 0
        rw [h0, add_zero, hg2_ll, ite_eq_left rfl]
      · intro j; rw [ite_eq_right (Fin.castSucc_ne_last j)]
        rw [Finset.sum_eq_single j]
        · rw [Matrix.single_mul_apply_same, hg2_ll, mul_one, add_neg_cancel]
        · intro i _ hij
          exact Matrix.single_mul_apply_of_ne _ _ _ _ _ (fun h ↦ hij (Fin.castSucc_inj.mp h).symm) _
        · intro hj; exact absurd (Finset.mem_univ j) hj
    let eR : (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ :=
      ((List.finRange (n + 1)).map fun j : Fin (n + 1) ↦
        transvUnit last j.castSucc (Fin.castSucc_ne_last j).symm (-g3.1 last j.castSucc)).prod
    have heR_mem : eR ∈ commutator (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ :=
      Subgroup.list_prod_mem _ fun u hu ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact transvUnit_mem_commutator (E := E) _ _ _ _
    have heR_val : eR.1 = 1 + ∑ j : Fin (n + 1),
        Matrix.single last j.castSucc (-g3.1 last j.castSucc) := by
      have h1 : eR.1 = ((List.finRange (n + 1)).map fun j : Fin (n + 1) ↦
          1 + Matrix.single last j.castSucc (-g3.1 last j.castSucc)).prod := by
        change Units.coeHom _ eR = _; rw [map_list_prod, List.map_map]; rfl
      rw [h1, list_prod_one_add_of_mul_eq_zero
        (fun j : Fin (n + 1) ↦ Matrix.single last j.castSucc (-g3.1 last j.castSucc))
        (fun a _ ↦ Matrix.single_mul_single_of_ne _ _ _ _ (Fin.castSucc_ne_last a) _),
        Fin.sum_univ_def]
    let g4 := g3 * eR
    have hg4_col : ∀ r : Fin (n + 2), g4.1 r last = if r = last then 1 else 0 := fun r ↦ by
      change (g3.1 * eR.1) r last = _
      rw [heR_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply, hg3_col r]
      have h0 : ∑ j : Fin (n + 1),
          (g3.1 * Matrix.single last j.castSucc (-g3.1 last j.castSucc)) r last = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          Matrix.mul_single_apply_of_ne _ _ _ _ _ (Fin.castSucc_ne_last j).symm _
      rw [h0, add_zero]
    have hg4_row : ∀ s : Fin (n + 2), g4.1 last s = if s = last then 1 else 0 := fun s ↦ by
      change (g3.1 * eR.1) last s = _
      rw [heR_val, mul_add, mul_one, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply]
      refine Fin.lastCases ?_ ?_ s
      · have h0 : ∑ j : Fin (n + 1),
            (g3.1 * Matrix.single last j.castSucc (-g3.1 last j.castSucc)) last last = 0 :=
          Finset.sum_eq_zero fun j _ ↦
            Matrix.mul_single_apply_of_ne _ _ _ _ _ (Fin.castSucc_ne_last j).symm _
        change g3.1 last last + _ = if last = last then 1 else 0
        rw [h0, add_zero, hg3_col last, ite_eq_left rfl]
      · intro k; rw [ite_eq_right (Fin.castSucc_ne_last k)]
        rw [Finset.sum_eq_single k]
        · rw [Matrix.mul_single_apply_same, hg3_col last, ite_eq_left rfl, one_mul, add_neg_cancel]
        · intro j _ hjk
          exact Matrix.mul_single_apply_of_ne _ _ _ _ _ (fun h ↦ hjk (Fin.castSucc_inj.mp h).symm) _
        · intro hk; exact absurd (Finset.mem_univ k) hk
    let hU : (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ :=
      { val := Matrix.of fun i j ↦ g4.1 i.castSucc j.castSucc
        inv := Matrix.of fun i j ↦ g4.inv i.castSucc j.castSucc
        val_inv := Matrix.ext fun i j ↦ by
          have h := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) D ↦
            M i.castSucc j.castSucc) g4.val_inv
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg4_col i.castSucc,
            ite_eq_right (Fin.castSucc_ne_last i), zero_mul, add_zero] at h
          change ∑ k : Fin (n + 1), g4.1 i.castSucc k.castSucc * g4.inv k.castSucc j.castSucc = _
          rw [h]; simp [Matrix.one_apply]
        inv_val := Matrix.ext fun i j ↦ by
          have h := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) D ↦
            M i.castSucc j.castSucc) g4.inv_val
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg4_row j.castSucc,
            ite_eq_right (Fin.castSucc_ne_last j), mul_zero, add_zero] at h
          change ∑ k : Fin (n + 1), g4.inv i.castSucc k.castSucc * g4.1 k.castSucc j.castSucc = _
          rw [h]; simp [Matrix.one_apply] }
    obtain ⟨eh, d, heh_mem, heh_eq⟩ := exists_commutator_mul_diag0_matrix_divisionRing (E := E) n hU
    let embedMat : Matrix (Fin (n + 1)) (Fin (n + 1)) D →*
        Matrix (Fin (n + 2)) (Fin (n + 2)) D :=
      { toFun := fun M ↦ Matrix.of fun r s ↦
          Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) s)
            (fun i ↦ Fin.lastCases 0 (fun j ↦ M i j) s) r
        map_one' := by
          ext r s; refine Fin.lastCases ?_ ?_ r <;> refine Fin.lastCases ?_ ?_ s
          · simp
          · intro j; simp [Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
          · intro i; simp [Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
          · intro i j; simp [Matrix.one_apply]
        map_mul' := fun A B ↦ by
          ext r s; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          refine Fin.lastCases ?_ ?_ r <;> refine Fin.lastCases ?_ ?_ s <;>
            simp [Matrix.mul_apply] }
    let embU := Units.map embedMat
    have hemb_comm : embU eh ∈ commutator (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ := by
      have hle : Subgroup.map embU (commutator (Matrix (Fin (n + 1)) (Fin (n + 1)) D)ˣ) ≤
          commutator (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ := by
        rw [commutator_def, Subgroup.map_commutator]; exact Subgroup.commutator_mono le_top le_top
      exact hle ⟨eh, heh_mem, rfl⟩
    let diag0D := diag0UnitHom D (n + 1) d
    have hg4_eq : g4 = embU eh * diag0D := by
      apply Units.ext; ext r s
      have hdiag_emb : diag0D.1 =
          embedMat (Matrix.diagonal fun i : Fin (n + 1) ↦ if i = 0 then (d : D) else 1) := by
        ext a b; refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
        · simp [diag0D, diag0UnitHom, embedMat]
        · intro j; simp [diag0D, diag0UnitHom, embedMat,
            Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j).symm]
        · intro i; simp [diag0D, diag0UnitHom, embedMat]
        · intro j i; dsimp [diag0D, diag0UnitHom, embedMat]
          simp only [Fin.lastCases_castSucc]
          by_cases hij : i = j
          · subst hij; simp [Fin.castSucc_eq_zero_iff]
          · rw [Matrix.diagonal_apply_ne _ hij,
              Matrix.diagonal_apply_ne _ (fun h ↦ hij (Fin.castSucc_inj.mp h))]
      change g4.1 r s = ((embU eh).1 * diag0D.1) r s
      have hmul : (embU eh).1 * diag0D.1 = embedMat hU.1 := by
        rw [hdiag_emb]; change embedMat eh.1 * _ = _; rw [← map_mul, ← heh_eq]
      rw [hmul]; refine Fin.lastCases ?_ ?_ r <;> refine Fin.lastCases ?_ ?_ s
      · dsimp [embedMat]; rw [Fin.lastCases_last, Fin.lastCases_last, hg4_col last, ite_eq_left rfl]
      · intro j; dsimp [embedMat]
        rw [Fin.lastCases_last, Fin.lastCases_castSucc, hg4_row j.castSucc,
          ite_eq_right (Fin.castSucc_ne_last j)]
      · intro i; dsimp [embedMat]
        rw [Fin.lastCases_castSucc, Fin.lastCases_last, hg4_col i.castSucc,
          ite_eq_right (Fin.castSucc_ne_last i)]
      · intro j i; dsimp [embedMat, hU]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    let eAll := e1⁻¹ * dP⁻¹ * eL⁻¹ * embU eh * (diag0D * eR⁻¹ * diag0D⁻¹)
    have hnorm : (commutator (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ).Normal :=
      inferInstance
    have heAll_mem : eAll ∈ commutator (Matrix (Fin (n + 2)) (Fin (n + 2)) D)ˣ :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ he1_mem) (Subgroup.inv_mem _ hdP_mem))
        (Subgroup.inv_mem _ heL_mem)) hemb_comm)
        (hnorm.conj_mem _ (Subgroup.inv_mem _ heR_mem) diag0D)
    refine ⟨eAll, d, heAll_mem, ?_⟩
    have hfact : g = eAll * diag0D := by
      have hg4_def : g4 = eL * dP * e1 * g * eR := by simp [g4, g3, g2, g1, mul_assoc]
      calc g = e1⁻¹ * dP⁻¹ * eL⁻¹ * g4 * eR⁻¹ := by rw [hg4_def]; group
        _ = e1⁻¹ * dP⁻¹ * eL⁻¹ * (embU eh * diag0D) * eR⁻¹ := by rw [hg4_eq]
        _ = eAll * diag0D := by simp [eAll]; group
    exact congrArg Units.val hfact

end MatrixGaussianElimination

end PaperLib.IntegralOrder
