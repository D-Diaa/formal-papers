module

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import PaperLib.NumberTheory.LSeries.SubringZeta.Irreducible

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irreducible Subring Counts, Composition Stratification, and First-Part Recurrence

This module defines the irreducible subring counting function $g_n(p^e)$ and the composition-indexed
irreducible matrix counting function $g_\alpha(p)$, proves the stratification of $g_n(p^e)$ over
positive compositions $\alpha \in \mathcal{C}_{n-1}(e)$, evaluates the all-ones composition
$g_{(1, \dots, 1)}(p) = 1$, and establishes the first-coordinate recurrence splitting compositions
according to whether $\alpha_0 = 1$ or $\alpha_0 > 1$.

## Main declarations

* `NumberTheory.irredSubringCount`, `NumberTheory.irredSubringCount_def`,
  `NumberTheory.irredSubringCount_eq_natCard`, `NumberTheory.irredSubringCount_eq_natCard_matrix`,
  `NumberTheory.irredSubringCount_zero_dim`, `NumberTheory.irredSubringCount_one_dim`,
  `NumberTheory.irredSubringCount_zero_exp`.
* `NumberTheory.irredCompCount`, `NumberTheory.irredCompCount_def`,
  `NumberTheory.finite_irredComp`,
  `NumberTheory.irredSubringCount_eq_sum_posCompositionsOfLength`,
  `NumberTheory.irredSubringCount_lt_pred_eq_zero`.
* `NumberTheory.ofIrredOffDiag_col_mul_sub_eq_zero`,
  `NumberTheory.ofIrredOffDiag_col_mul_mem_pos_zero_iff`,
  `NumberTheory.irredCompCount_replicate_one`, `NumberTheory.irredSubringCount_diag_one_eq_one`,
  `NumberTheory.irredCompCount_cons_one`, `NumberTheory.irredSubringCount_first_gt_one_rec`.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory

open Matrix (ofIrredOffDiag intLatticeSubgroup ofIrredOffDiag_diag ofIrredOffDiag_of_lt
  ofIrredOffDiag_of_gt ofIrredOffDiag_last_col ofIrredOffDiag_last_row
  ofIrredOffDiag_isUpperTriangular ofIrredOffDiag_isColHermiteNormalForm
  mem_intLatticeSubgroup_iff col_mul_mem_iff_sub_smul)

section IrredCounting

/-- Number of irreducible unital subrings of `Fin n → ℤ` of index `p ^ e` at `p`. -/
noncomputable def irredSubringCount (p n e : ℕ) : ℕ :=
  Nat.card {S : Subring (Fin n → ℤ) //
    S.toAddSubgroup.FiniteIndex ∧ S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p}

/-- Definitional unfolding of `NumberTheory.irredSubringCount`. -/
theorem irredSubringCount_def (p n e : ℕ) :
    irredSubringCount p n e = Nat.card {S : Subring (Fin n → ℤ) //
      S.toAddSubgroup.FiniteIndex ∧ S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p} := rfl

/-- Equivalent cardinality expression for `NumberTheory.irredSubringCount` dropping the explicit
`FiniteIndex` proof when `p` is prime. -/
theorem irredSubringCount_eq_natCard {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    irredSubringCount p n e =
      Nat.card {S : Subring (Fin n → ℤ) // S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p} :=
  (irredSubringCount_def p n e).symm ▸ Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1 ▸ (pow_pos hp.pos e).ne'⟩, h⟩⟩)

/-- Matrix cardinality formula for `NumberTheory.irredSubringCount`. -/
theorem irredSubringCount_eq_natCard_matrix {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    irredSubringCount p n e = Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
      A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e} :=
  (irredSubringCount_eq_natCard hp n e).symm ▸
    Nat.card_congr (irredSubringEquivIrredSubringMatrix hp n e)

/-- Number of irreducible subring matrices at `p` with non-final diagonal entries `p ^ α[i]`. -/
noncomputable def irredCompCount (p : ℕ) (α : List ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ //
    A.IsIrreducibleSubringMatrix p ∧
      ∀ i : Fin α.length, A i.castSucc i.castSucc = (p : ℤ) ^ α[i]}

/-- Definitional unfolding of `NumberTheory.irredCompCount`. -/
theorem irredCompCount_def (p : ℕ) (α : List ℕ) :
    irredCompCount p α = Nat.card {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧
        ∀ i : Fin α.length, A i.castSucc i.castSucc = (p : ℤ) ^ α[i]} := rfl

private lemma det_eq_pow_sum_of_irredComp {p : ℕ} {α : List ℕ}
    {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ}
    (hIrr : A.IsIrreducibleSubringMatrix p)
    (hdiag : ∀ i : Fin α.length, A i.castSucc i.castSucc = (p : ℤ) ^ α[i]) :
    A.det = (p : ℤ) ^ α.sum := by
  rw [hIrr.isColHermiteNormalForm.det_eq_prod, Fin.prod_univ_castSucc,
    hIrr.last_col_eq_one (Fin.last α.length) (by simp), mul_one]; simp_rw [hdiag]
  rw [Finset.prod_pow_eq_pow_sum, show ∑ i : Fin α.length, α[i] = α.sum by
    simp [Fin.sum_univ_getElem]]

/-- Finiteness of irreducible subring matrices realizing composition `α`. -/
theorem finite_irredComp {p : ℕ} (hp : p.Prime) (α : List ℕ) :
    Finite {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧
        ∀ i : Fin α.length, A i.castSucc i.castSucc = (p : ℤ) ^ α[i]} :=
  have := finite_irredSubringMatrix_det_eq hp (α.length + 1) α.sum
  Finite.of_injective (fun A ↦ (⟨A.1, A.2.1, det_eq_pow_sum_of_irredComp A.2.1 A.2.2⟩ :
    {A : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ α.sum}))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (by simp only [Subtype.mk.injEq] at h; exact h)

private lemma irredSubringCount_of_forall_eq_top {n : ℕ} (htop : ∀ S : Subring (Fin n → ℤ), S = ⊤)
    (hIrrTop : ∀ p, (⊤ : Subring (Fin n → ℤ)).IsIrreducible p) (p e : ℕ) :
    irredSubringCount p n e = if p ^ e = 1 then 1 else 0 := by
  rw [irredSubringCount_def]; split_ifs with hpe
  · have : Unique {S : Subring (Fin n → ℤ) // S.toAddSubgroup.FiniteIndex ∧
        S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p} :=
      { default := ⟨⊤, by rw [Subring.toAddSubgroup_top]; infer_instance, by simp [hpe], hIrrTop p⟩
        uniq := fun ⟨S, _⟩ ↦ Subtype.ext (htop S) }
    exact Nat.card_unique
  · have : IsEmpty {S : Subring (Fin n → ℤ) // S.toAddSubgroup.FiniteIndex ∧
        S.toAddSubgroup.index = p ^ e ∧ S.IsIrreducible p} :=
      ⟨fun ⟨S, _, hidx, _⟩ ↦ hpe (hidx.symm.trans (by simp [htop S]))⟩
    exact Nat.card_of_isEmpty

/-- In dimension `n = 0`, `irredSubringCount p 0 e = if p ^ e = 1 then 1 else 0`. -/
theorem irredSubringCount_zero_dim (p e : ℕ) :
    irredSubringCount p 0 e = if p ^ e = 1 then 1 else 0 :=
  irredSubringCount_of_forall_eq_top
    (fun S ↦ S.eq_top_iff'.mpr fun x ↦ by rw [Subsingleton.elim x 0]; exact S.zero_mem)
    (fun _ _ _ i ↦ Fin.elim0 i) p e

/-- In dimension `n = 1`, `irredSubringCount p 1 e = if p ^ e = 1 then 1 else 0`. -/
theorem irredSubringCount_one_dim (p e : ℕ) :
    irredSubringCount p 1 e = if p ^ e = 1 then 1 else 0 :=
  irredSubringCount_of_forall_eq_top
    (fun S ↦ S.eq_top_iff'.mpr fun x ↦ by
      rw [show x = (x 0) • (1 : Fin 1 → ℤ) by ext i; rw [Fin.eq_zero i]; simp]
      exact S.zsmul_mem S.one_mem (x 0))
    (fun _ _ _ i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]) p e

/-- For prime `p` and exponent `0`, `irredSubringCount p n 0 = if n ≤ 1 then 1 else 0`. -/
theorem irredSubringCount_zero_exp {p : ℕ} (hp : p.Prime) (n : ℕ) :
    irredSubringCount p n 0 = if n ≤ 1 then 1 else 0 := by
  rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
  · have hn0 : n = 0 := by omega
    subst hn0; simp [irredSubringCount_zero_dim]
  · simp [irredSubringCount_one_dim]
  · rw [ite_eq_right (by omega), irredSubringCount_eq_natCard hp]
    have : IsEmpty {S : Subring (Fin n → ℤ) //
        S.toAddSubgroup.index = p ^ 0 ∧ S.IsIrreducible p} := ⟨fun ⟨S, hidx, hIrr⟩ ↦ by
      rw [pow_zero, AddSubgroup.index_eq_one, Subring.toAddSubgroup_eq_top] at hidx; subst hidx
      have h01 := hIrr (Pi.single ⟨0, by omega⟩ 1) trivial ⟨0, by omega⟩ ⟨1, by omega⟩
      have : NeZero p := ⟨hp.ne_zero⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩; simp at h01⟩
    exact Nat.card_of_isEmpty

private def castMatrix {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) ℤ) :
    Matrix (Fin b) (Fin b) ℤ := Matrix.of fun i j ↦ A (i.cast h.symm) (j.cast h.symm)

private lemma isIrreducibleSubringMatrix_castMatrix {a b : ℕ} (h : a = b) {p : ℕ}
    {A : Matrix (Fin a) (Fin a) ℤ} :
    (castMatrix h A).IsIrreducibleSubringMatrix p ↔ A.IsIrreducibleSubringMatrix p := by
  subst h; exact Iff.of_eq (congrArg (Matrix.IsIrreducibleSubringMatrix p) (by ext i j; rfl))

private lemma det_castMatrix {a b : ℕ} (h : a = b) (A : Matrix (Fin a) (Fin a) ℤ) :
    (castMatrix h A).det = A.det := by subst h; exact congrArg Matrix.det (by ext i j; rfl)

private lemma sigma_irred_ext {p : ℕ} {S : Finset (List ℕ)} {α₁ α₂ : {α : List ℕ // α ∈ S}}
    {B₁ : {B : Matrix (Fin (α₁.1.length + 1)) (Fin (α₁.1.length + 1)) ℤ //
      B.IsIrreducibleSubringMatrix p ∧
        ∀ i : Fin α₁.1.length, B i.castSucc i.castSucc = (p : ℤ) ^ α₁.1[i]}}
    {B₂ : {B : Matrix (Fin (α₂.1.length + 1)) (Fin (α₂.1.length + 1)) ℤ //
      B.IsIrreducibleSubringMatrix p ∧
        ∀ i : Fin α₂.1.length, B i.castSucc i.castSucc = (p : ℤ) ^ α₂.1[i]}}
    (hα : α₁.1 = α₂.1) (hB : castMatrix (by rw [hα]) B₁.1 = B₂.1) :
    (⟨α₁, B₁⟩ : Σ α : {α : List ℕ // α ∈ S},
      {B : Matrix (Fin (α.1.length + 1)) (Fin (α.1.length + 1)) ℤ //
        B.IsIrreducibleSubringMatrix p ∧
          ∀ i : Fin α.1.length, B i.castSucc i.castSucc = (p : ℤ) ^ α.1[i]}) = ⟨α₂, B₂⟩ := by
  rcases α₁ with ⟨_, _⟩; rcases α₂ with ⟨_, _⟩; dsimp only at hα; subst hα
  congr 1; ext1; exact (by ext i j; rfl : castMatrix rfl B₁.1 = B₁.1) ▸ hB

private lemma exists_primePow_of_dvd {p e : ℕ} (hp : p.Prime) {d : ℤ}
    (hd : 1 < d) (hdvd : d ∣ (p : ℤ) ^ e) : ∃ k : ℕ, 1 ≤ k ∧ d = (p : ℤ) ^ k := by
  have hdn : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (by omega)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp
    (by rw [← Int.natCast_dvd_natCast, hdn]; exact hdvd)
  refine ⟨k, ?_, by rw [← hdn, hk, Nat.cast_pow]⟩
  by_contra hk0; rw [show k = 0 by omega, pow_zero] at hk; omega

private noncomputable def primePowExp {p e : ℕ} (hp : p.Prime) {d : ℤ}
    (hd : 1 < d) (hdvd : d ∣ (p : ℤ) ^ e) : ℕ := (exists_primePow_of_dvd hp hd hdvd).choose

private lemma primePowExp_spec {p e : ℕ} (hp : p.Prime) {d : ℤ} (hd : 1 < d)
    (hdvd : d ∣ (p : ℤ) ^ e) :
    1 ≤ primePowExp hp hd hdvd ∧ d = (p : ℤ) ^ primePowExp hp hd hdvd :=
  (exists_primePow_of_dvd hp hd hdvd).choose_spec

/-- Composition stratification: for prime `p` and `n ≥ 1`, `irredSubringCount p n e` is the sum
of `irredCompCount p α` over positive compositions `α` of `e` into `n - 1` parts. -/
theorem irredSubringCount_eq_sum_posCompositionsOfLength {p : ℕ} (hp : p.Prime)
    {n : ℕ} (hn : 1 ≤ n) (e : ℕ) :
    irredSubringCount p n e =
      ∑ α ∈ Combinatorics.posCompositionsOfLength (n - 1) e, irredCompCount p α := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m from rfl, irredSubringCount_eq_natCard_matrix hp]
  let S := Combinatorics.posCompositionsOfLength m e
  let T (α : List ℕ) := {B : Matrix (Fin (α.length + 1)) (Fin (α.length + 1)) ℤ //
    B.IsIrreducibleSubringMatrix p ∧ ∀ i : Fin α.length, B i.castSucc i.castSucc = (p : ℤ) ^ α[i]}
  let hdvdOf (A : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e}) (i : Fin m) :
      A.1 i.castSucc i.castSucc ∣ (p : ℤ) ^ e := by
    conv_rhs => rw [← A.2.2, A.2.1.isColHermiteNormalForm.det_eq_prod]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.castSucc)
  let compOf (A : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e}) : {α : List ℕ // α ∈ S} :=
    let k : Fin m → ℕ := fun i ↦ primePowExp hp (A.2.1.one_lt_diag (by simp)) (hdvdOf A i)
    let α := List.ofFn k
    have hsum_pow : (p : ℤ) ^ α.sum = (p : ℤ) ^ e := by
      have hprod : ∏ i : Fin m, (p : ℤ) ^ k i = (p : ℤ) ^ e := by
        have hdiag : ∀ i : Fin m, (p : ℤ) ^ k i = A.1 i.castSucc i.castSucc := fun i ↦
          (primePowExp_spec hp (A.2.1.one_lt_diag (by simp)) (hdvdOf A i)).2.symm
        simp_rw [hdiag]; have hdet := A.2.1.isColHermiteNormalForm.det_eq_prod
        rw [Fin.prod_univ_castSucc, A.2.1.last_col_eq_one (Fin.last m) (by simp), mul_one] at hdet
        rw [← hdet, A.2.2]
      rwa [Finset.prod_pow_eq_pow_sum, List.sum_ofFn.symm] at hprod
    ⟨α, Combinatorics.mem_posCompositionsOfLength_iff.mpr ⟨List.length_ofFn, fun x hx ↦ by
      rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
      exact (primePowExp_spec hp (A.2.1.one_lt_diag (by simp)) (hdvdOf A i)).1,
      Nat.pow_right_injective hp.two_le (by exact_mod_cast hsum_pow)⟩⟩
  let equivSigma : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ //
      A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e} ≃ Σ α : {α : List ℕ // α ∈ S}, T α.1 :=
    { toFun := fun A ↦
        let α := compOf A
        have hlen : m + 1 = α.1.length + 1 := by
          rw [(Combinatorics.mem_posCompositionsOfLength_iff.mp α.2).1]
        ⟨α, ⟨castMatrix hlen A.1, (isIrreducibleSubringMatrix_castMatrix hlen).mpr A.2.1, fun i ↦ by
          have hi := (Combinatorics.mem_posCompositionsOfLength_iff.mp α.2).1
          have hpow := (primePowExp_spec hp (A.2.1.one_lt_diag (i := (i.cast hi).castSucc)
            (by simp only [Fin.val_castSucc, Fin.val_cast]; omega)) (hdvdOf A (i.cast hi))).2
          change A.1 ((i.castSucc).cast hlen.symm) ((i.castSucc).cast hlen.symm) = (p : ℤ) ^ α.1[i]
          rw [show (i.castSucc).cast hlen.symm = (i.cast hi).castSucc from rfl, hpow]
          simp only [α, compOf, Fin.getElem_fin, List.getElem_ofFn]⟩⟩
      invFun := fun ⟨α, B⟩ ↦
        have hlen : α.1.length + 1 = m + 1 := by
          rw [(Combinatorics.mem_posCompositionsOfLength_iff.mp α.2).1]
        ⟨castMatrix hlen B.1, (isIrreducibleSubringMatrix_castMatrix hlen).mpr B.2.1, by
          rw [det_castMatrix, det_eq_pow_sum_of_irredComp B.2.1 B.2.2,
            (Combinatorics.mem_posCompositionsOfLength_iff.mp α.2).2.2]⟩
      left_inv := fun A ↦ Subtype.ext (by ext i j; rfl)
      right_inv := fun ⟨⟨α, hα⟩, B⟩ ↦ by
        dsimp only
        have hlen : α.length = m := (Combinatorics.mem_posCompositionsOfLength_iff.mp hα).1
        have hlen1 : α.length + 1 = m + 1 := by rw [hlen]
        let A' : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ //
            A.IsIrreducibleSubringMatrix p ∧ A.det = (p : ℤ) ^ e} :=
          ⟨castMatrix hlen1 B.1, (isIrreducibleSubringMatrix_castMatrix hlen1).mpr B.2.1, by
            rw [det_castMatrix, det_eq_pow_sum_of_irredComp B.2.1 B.2.2,
              (Combinatorics.mem_posCompositionsOfLength_iff.mp hα).2.2]⟩
        have hα_eq : (compOf A').1 = α := List.ext_getElem (by simp [compOf, hlen]) fun j _ hj₂ ↦ by
          simp only [compOf, List.getElem_ofFn]; have hj_lt_m : j < m := hlen ▸ hj₂
          have hcast_diag : A'.1 (⟨j, hj_lt_m⟩ : Fin m).castSucc
              (⟨j, hj_lt_m⟩ : Fin m).castSucc = (p : ℤ) ^ α[j] := by
            simpa [A', castMatrix] using B.2.2 ⟨j, hj₂⟩
          have hp_eq : (p : ℤ) ^ primePowExp hp
              (A'.2.1.one_lt_diag (i := (⟨j, hj_lt_m⟩ : Fin m).castSucc) (by simp [hj_lt_m]))
              (hdvdOf A' ⟨j, hj_lt_m⟩) = (p : ℤ) ^ α[j] :=
            (primePowExp_spec hp (A'.2.1.one_lt_diag (i := (⟨j, hj_lt_m⟩ : Fin m).castSucc)
              (by simp [hj_lt_m])) (hdvdOf A' ⟨j, hj_lt_m⟩)).2.symm.trans hcast_diag
          exact Nat.pow_right_injective hp.two_le (by exact_mod_cast hp_eq)
        exact sigma_irred_ext hα_eq (by dsimp only [A']; ext i j; rfl) }
  rw [Nat.card_congr equivSigma]
  have : ∀ α : {α : List ℕ // α ∈ S}, Finite (T α.1) := fun α ↦ finite_irredComp hp α.1
  have : ∀ α : {α : List ℕ // α ∈ S}, Fintype (T α.1) := fun α ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [fun α : {α : List ℕ // α ∈ S} ↦ (Nat.card_eq_fintype_card (α := T α.1)).symm]
  exact Finset.sum_attach S (irredCompCount p)

/-- If `e < n - 1`, then `irredSubringCount p n e = 0`. -/
theorem irredSubringCount_lt_pred_eq_zero {p : ℕ} (hp : p.Prime) {n e : ℕ} (he : e < n - 1) :
    irredSubringCount p n e = 0 := by
  rw [irredSubringCount_eq_sum_posCompositionsOfLength hp (by omega) e,
    Combinatorics.posCompositionsOfLength_eq_empty_of_lt he, Finset.sum_empty]

/-- Helper congruence for off-diagonal entries `a i j h` under index equalities. -/
lemma congr_irredOffDiag {α : List ℕ} (a : ∀ i j : Fin α.length, i < j → ℕ)
    {i i' j j' : Fin α.length} (hi : i = i') (hj : j = j') (h : i < j) (h' : i' < j') :
    a i j h = a i' j' h' := by subst hi hj; rfl

/-- Nonvanishing of diagonal entries of `Matrix.ofIrredOffDiag` for `0 < p`. -/
lemma ofIrredOffDiag_diag_vec_ne_zero {p : ℕ} (hp : 0 < p) {α : List ℕ}
    (a : ∀ i j : Fin α.length, i < j → ℕ) (r : Fin (α.length + 1)) :
    ofIrredOffDiag p α a r r ≠ 0 := by
  induction r using Fin.lastCases with
  | last => simp
  | cast i => rw [ofIrredOffDiag_diag]; exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne')

/-- Coordinatewise vanishing criterion for shifted column products of `Matrix.ofIrredOffDiag`. -/
lemma ofIrredOffDiag_col_mul_sub_eq_zero {p : ℕ} {α : List ℕ}
    (a : ∀ i j : Fin α.length, i < j → ℕ) {i j : Fin α.length} (hij : i ≤ j) (k₀ : Fin α.length)
    (ha_zero : ∀ {r c : Fin α.length} (h : r < c), 0 < r.val → r ≠ k₀ → a r c h = 0)
    (s : ℤ) (hs_eq : s = if i = j then ofIrredOffDiag p α a i.castSucc i.castSucc else
      if i ≤ k₀ then ofIrredOffDiag p α a i.castSucc j.castSucc else 0)
    {r : Fin (α.length + 1)} (hr0 : 0 < r) (hrk : r ≠ k₀.castSucc ∨ i ≤ k₀) :
    ((ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc -
      s • (ofIrredOffDiag p α a).col i.castSucc) r = 0 := by
  induction r using Fin.lastCases with
  | last =>
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      ofIrredOffDiag_last_row]; ring
  | cast r' =>
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    rcases lt_trichotomy r' i with hlt | rfl | hgt
    · have hr'_ne : r' ≠ k₀ := by
        rcases hrk with hne | hik
        · exact fun h ↦ hne (congrArg Fin.castSucc h)
        · exact ne_of_lt (lt_of_lt_of_le hlt hik)
      simp [ofIrredOffDiag_of_lt p α a hlt, ha_zero hlt hr0 hr'_ne]
    · rw [hs_eq]; by_cases heq : r' = j
      · subst heq; simp
      · have hij' : r' < j := lt_of_le_of_ne hij heq
        by_cases hik : r' ≤ k₀
        · simp [heq, hik, mul_comm]
        · have hr'_ne : r' ≠ k₀ := fun h ↦ hik (le_of_eq h)
          simp [heq, hik, ofIrredOffDiag_of_lt p α a hij', ha_zero hij' hr0 hr'_ne]
    · simp [ofIrredOffDiag_of_gt p α a hgt]

/-- Top-row membership equivalence for column products of `Matrix.ofIrredOffDiag` when all positive
rows vanish after subtracting the diagonal multiple. -/
lemma ofIrredOffDiag_col_mul_mem_pos_zero_iff {p : ℕ} (hp : 0 < p)
    {α : List ℕ} (hα_pos : 0 < α.length) (a : ∀ i j : Fin α.length, i < j → ℕ)
    (i j : Fin α.length)
    (hw : ∀ r : Fin (α.length + 1), 0 < r →
      ((ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc -
        (if i = j then ofIrredOffDiag p α a i.castSucc i.castSucc else 0) •
          (ofIrredOffDiag p α a).col i.castSucc) r = 0) :
    (ofIrredOffDiag p α a).col i.castSucc * (ofIrredOffDiag p α a).col j.castSucc ∈
      intLatticeSubgroup (ofIrredOffDiag p α a) ↔
    (p : ℤ) ^ α[0] ∣ (ofIrredOffDiag p α a 0 i.castSucc * ofIrredOffDiag p α a 0 j.castSucc -
        (if i = j then ofIrredOffDiag p α a i.castSucc i.castSucc *
          ofIrredOffDiag p α a 0 i.castSucc else 0)) := by
  let A := ofIrredOffDiag p α a; let s : ℤ := if i = j then A i.castSucc i.castSucc else 0
  have hiff : A.col i.castSucc * A.col j.castSucc ∈ intLatticeSubgroup A ↔
      (A.col i.castSucc * A.col j.castSucc - s • A.col i.castSucc) ∈ intLatticeSubgroup A := by
    by_cases heq : i = j
    · subst heq; simpa [s] using col_mul_mem_iff_sub_smul A i.castSucc i.castSucc
    · simp [s, heq]
  rw [hiff, (ofIrredOffDiag_isUpperTriangular p α a).mem_intLatticeSubgroup_iff_of_pos_eq_zero
    (ofIrredOffDiag_diag_vec_ne_zero hp a) hw]
  have h00 : ofIrredOffDiag p α a 0 0 = (p : ℤ) ^ α[0] := by
    rw [show (0 : Fin (α.length + 1)) = (⟨0, hα_pos⟩ : Fin α.length).castSucc from rfl]
    exact ofIrredOffDiag_diag p α a ⟨0, hα_pos⟩
  rw [h00]; simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  by_cases heq : i = j <;> simp [heq]

/-- For prime `p` and any `m : ℕ`, `irredCompCount p (List.replicate m 1) = 1`. -/
theorem irredCompCount_replicate_one {p : ℕ} (hp : p.Prime) (m : ℕ) :
    irredCompCount p (List.replicate m 1) = 1 := by
  rw [irredCompCount_def]; let α := List.replicate m 1
  have hα : ∀ k ∈ α, 1 ≤ k := fun k hk ↦ by simp [α] at hk; omega
  rw [Nat.card_congr (irredCompEquivOffDiag hp hα)]
  let a₀ : ∀ i j : Fin α.length, i < j → ℕ := fun _ _ _ ↦ 0
  have ha₀_col : ∀ i j : Fin α.length, 0 < i.val → i ≤ j →
      (ofIrredOffDiag p α a₀).col i.castSucc * (ofIrredOffDiag p α a₀).col j.castSucc ∈
        intLatticeSubgroup (ofIrredOffDiag p α a₀) := fun i j hi hij ↦ by
    have hw : ∀ r : Fin (α.length + 1), 0 < r →
        ((ofIrredOffDiag p α a₀).col i.castSucc * (ofIrredOffDiag p α a₀).col j.castSucc -
          (if i = j then ofIrredOffDiag p α a₀ i.castSucc i.castSucc else 0) •
            (ofIrredOffDiag p α a₀).col i.castSucc) r = 0 := fun r hr ↦
      ofIrredOffDiag_col_mul_sub_eq_zero a₀ hij i (fun _ _ _ ↦ rfl) _
        (by
          by_cases heq : i = j
          · simp [heq]
          · simp [heq, ofIrredOffDiag_of_lt p α a₀ (lt_of_le_of_ne hij heq), a₀])
        hr (Or.inr le_rfl)
    rw [ofIrredOffDiag_col_mul_mem_pos_zero_iff hp.pos (by have := i.isLt; omega) a₀ i j hw]
    have h0i : (⟨0, by have := i.isLt; omega⟩ : Fin α.length) < i := Fin.lt_def.mpr (by simp [hi])
    rw [show (0 : Fin (α.length + 1)) =
        (⟨0, by have := i.isLt; omega⟩ : Fin α.length).castSucc from rfl,
      ofIrredOffDiag_of_lt p α a₀ h0i]; simp [a₀]
  have : Unique (IrredOffDiag p α) :=
    { default := ⟨a₀, fun i _ _ ↦ by
        have hαi : α[i.val] = 1 := by simp [α]
        simp [a₀, hαi], ha₀_col⟩
      uniq := fun ⟨a, ha, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ by
        have hlt := ha i j hij; have hαi : α[i.val] = 1 := by simp [α]
        rw [hαi] at hlt; simpa using hlt) }
  exact Nat.card_unique

private lemma list_eq_replicate_one_of_sum_eq_length :
    ∀ {α : List ℕ}, (∀ k ∈ α, 1 ≤ k) → α.sum = α.length → α = List.replicate α.length 1
  | [], _, _ => rfl
  | k :: L, hpos, hsum => by
    have hk : 1 ≤ k := hpos k (by simp)
    have hLpos : ∀ x ∈ L, 1 ≤ x := fun x hx ↦ hpos x (by simp [hx])
    have hLlen : L.length ≤ L.sum := Combinatorics.length_le_sum_of_forall_pos hLpos
    simp only [List.sum_cons, List.length_cons] at hsum
    have hk1 : k = 1 := by omega
    have hLsum : L.sum = L.length := by omega
    conv_rhs => rw [List.length_cons, List.replicate_succ]
    rw [hk1, list_eq_replicate_one_of_sum_eq_length hLpos hLsum, List.length_replicate]

/-- For prime `p` and `m : ℕ`, `irredSubringCount p (m + 2) (m + 1) = 1`. -/
theorem irredSubringCount_diag_one_eq_one {p : ℕ} (hp : p.Prime) (m : ℕ) :
    irredSubringCount p (m + 2) (m + 1) = 1 := by
  rw [irredSubringCount_eq_sum_posCompositionsOfLength hp (by omega),
    show m + 2 - 1 = m + 1 from rfl]
  have hset : Combinatorics.posCompositionsOfLength (m + 1) (m + 1) =
      {List.replicate (m + 1) 1} := by
    ext α; rw [Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hlen, hpos, hsum⟩ ↦ hlen ▸ list_eq_replicate_one_of_sum_eq_length hpos
      (hsum.trans hlen.symm), fun h ↦ by simp [h]⟩
  rw [hset, Finset.sum_singleton, irredCompCount_replicate_one hp (m + 1)]

private lemma ofIrredOffDiag_cons_succ_succ {p : ℕ} {β : List ℕ}
    {a : ∀ i j : Fin (1 :: β).length, i < j → ℕ} {b : ∀ i j : Fin β.length, i < j → ℕ}
    (hab : ∀ i j : Fin β.length, (h : i < j) →
      a i.succ j.succ (Fin.succ_lt_succ_iff.mpr h) = b i j h)
    (r c : Fin (β.length + 1)) :
    ofIrredOffDiag p (1 :: β) a r.succ c.succ = ofIrredOffDiag p β b r c := by
  induction r using Fin.lastCases with
  | last => induction c using Fin.lastCases with
    | last => rw [show (Fin.last β.length).succ = Fin.last (1 :: β).length from rfl,
        ofIrredOffDiag_last_col, ofIrredOffDiag_last_col]
    | cast c' => rw [show (Fin.last β.length).succ = Fin.last (1 :: β).length from rfl,
        show c'.castSucc.succ = c'.succ.castSucc from rfl,
        ofIrredOffDiag_last_row, ofIrredOffDiag_last_row]
  | cast r' => induction c using Fin.lastCases with
    | last => rw [show (Fin.last β.length).succ = Fin.last (1 :: β).length from rfl,
        show r'.castSucc.succ = r'.succ.castSucc from rfl,
        ofIrredOffDiag_last_col, ofIrredOffDiag_last_col]
    | cast c' =>
      simp only [show r'.castSucc.succ = r'.succ.castSucc from rfl,
        show c'.castSucc.succ = c'.succ.castSucc from rfl]
      rcases lt_trichotomy r' c' with h | rfl | h
      · rw [ofIrredOffDiag_of_lt p (1 :: β) a (Fin.succ_lt_succ_iff.mpr h),
          ofIrredOffDiag_of_lt p β b h, hab r' c' h]
      · rw [ofIrredOffDiag_diag, ofIrredOffDiag_diag]; simp
      · rw [ofIrredOffDiag_of_gt p (1 :: β) a (Fin.succ_lt_succ_iff.mpr h),
          ofIrredOffDiag_of_gt p β b h]

/-- Prepending `1` to a composition preserves `NumberTheory.irredCompCount` at any prime `p`. -/
theorem irredCompCount_cons_one {p : ℕ} (hp : p.Prime) (β : List ℕ) :
    irredCompCount p (1 :: β) = irredCompCount p β := by
  by_cases hβ : ∀ k ∈ β, 1 ≤ k
  · have hα : ∀ k ∈ 1 :: β, 1 ≤ k := fun k hk ↦ by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact le_rfl
      · exact hβ k hk
    rw [irredCompCount_def, irredCompCount_def, Nat.card_congr (irredCompEquivOffDiag hp hα),
      Nat.card_congr (irredCompEquivOffDiag hp hβ)]
    let equivP : IrredOffDiag p (1 :: β) ≃ IrredOffDiag p β :=
      { toFun := fun a ↦ ⟨fun i j hij ↦ a.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
          fun i j hij ↦ by simpa using a.2.1 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
          fun i j _ hij ↦ by
            obtain ⟨x, hx⟩ := mem_intLatticeSubgroup_iff.mp
              (a.2.2 i.succ j.succ (by simp) (Fin.succ_le_succ_iff.mpr hij))
            refine mem_intLatticeSubgroup_iff.mpr ⟨fun k ↦ x k.succ, funext fun r ↦ ?_⟩
            have hr := congrFun hx r.succ; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hr
            have h0 : ofIrredOffDiag p (1 :: β) a.1 r.succ 0 = 0 := by
              induction r using Fin.lastCases with
              | last => exact ofIrredOffDiag_last_row p (1 :: β) a.1 0
              | cast r' => exact ofIrredOffDiag_of_gt p (1 :: β) a.1 (Fin.succ_pos r')
            rw [h0, zero_mul, zero_add] at hr
            simpa [Matrix.mulVec, dotProduct,
              ofIrredOffDiag_cons_succ_succ (fun _ _ _ ↦ rfl)] using hr⟩
        invFun := fun b ↦
          let a : ∀ i j : Fin (1 :: β).length, i < j → ℕ :=
            Fin.cases (motive := fun i ↦ ∀ j, i < j → ℕ) (fun _ _ ↦ 0)
              (fun i' ↦ Fin.cases (motive := fun j ↦ i'.succ < j → ℕ)
                (fun h ↦ absurd h (Fin.succ_pos i').not_gt)
                (fun j' h ↦ b.1 i' j' (Fin.succ_lt_succ_iff.mp h)))
          have ha_bound : ∀ (i j : Fin (1 :: β).length) (hij : i < j),
              a i j hij < p ^ ((1 :: β)[i.val] - 1) := fun i j hij ↦ by
            induction i using Fin.cases with
            | zero => simp [a]
            | succ i' => induction j using Fin.cases with
              | zero => exact absurd hij (Fin.succ_pos i').not_gt
              | succ j' => simpa [a] using b.2.1 i' j' (Fin.succ_lt_succ_iff.mp hij)
          ⟨a, ha_bound, fun i j hi hij ↦ by
            induction i using Fin.cases with
            | zero => simp at hi
            | succ i₀ => induction j using Fin.cases with
              | zero => simp at hij
              | succ j₀ =>
                have hB_HNF := ofIrredOffDiag_isColHermiteNormalForm hp.one_lt hβ b.1 b.2.1
                have hmemB : (ofIrredOffDiag p β b.1).col i₀.castSucc *
                    (ofIrredOffDiag p β b.1).col j₀.castSucc ∈
                    intLatticeSubgroup (ofIrredOffDiag p β b.1) := by
                  rcases eq_or_ne i₀.val 0 with h0 | h0
                  · rw [show i₀.castSucc = 0 from Fin.ext h0]
                    exact hB_HNF.zero_col_mul_mem j₀.castSucc
                  · exact b.2.2 i₀ j₀ (Nat.pos_of_ne_zero h0) (Fin.succ_le_succ_iff.mp hij)
                obtain ⟨y, hy⟩ := mem_intLatticeSubgroup_iff.mp hmemB
                have hylast : y (Fin.last β.length) = 0 := by
                  have hlast_eq := congrFun hy (Fin.last β.length)
                  have hBy : (ofIrredOffDiag p β b.1 *ᵥ y) (Fin.last β.length) =
                      y (Fin.last β.length) := by
                    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; simp
                  have hcol_last : ((ofIrredOffDiag p β b.1).col i₀.castSucc *
                      (ofIrredOffDiag p β b.1).col j₀.castSucc) (Fin.last β.length) = 0 := by simp
                  linarith
                have hab_eq : ∀ i' j' : Fin β.length, (h : i' < j') →
                    a i'.succ j'.succ (Fin.succ_lt_succ_iff.mpr h) = b.1 i' j' h :=
                  fun i' j' h ↦ by simp [a]
                have ha0 : ∀ c' : Fin β.length,
                    ofIrredOffDiag p (1 :: β) a 0 c'.succ.castSucc = 0 := fun c' ↦ by
                  rw [show (0 : Fin ((1 :: β).length + 1)) =
                      (0 : Fin (1 :: β).length).castSucc from rfl,
                    ofIrredOffDiag_of_lt p (1 :: β) a (Fin.succ_pos c')]
                  have hz : a 0 c'.succ (Fin.succ_pos c') = 0 := by simp [a]
                  rw [hz, Nat.cast_zero, mul_zero]
                refine mem_intLatticeSubgroup_iff.mpr ⟨Fin.cons 0 y, funext fun r ↦ ?_⟩
                induction r using Fin.cases with
                | zero =>
                  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  have hsum0 : ∑ k : Fin (β.length + 1),
                      ofIrredOffDiag p (1 :: β) a 0 k.succ * y k = 0 := by
                    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun k' _ ↦ by
                      rw [show k'.castSucc.succ = k'.succ.castSucc from rfl, ha0 k', zero_mul],
                      zero_add, hylast, mul_zero]
                  change ofIrredOffDiag p (1 :: β) a 0 0 * 0 +
                    ∑ k : Fin (β.length + 1), ofIrredOffDiag p (1 :: β) a 0 k.succ * y k =
                    ofIrredOffDiag p (1 :: β) a 0 i₀.succ.castSucc *
                      ofIrredOffDiag p (1 :: β) a 0 j₀.succ.castSucc
                  rw [mul_zero, zero_add, hsum0, ha0 i₀, ha0 j₀, zero_mul]
                | succ r' =>
                  have hr' := congrFun hy r'
                  have h0 : ofIrredOffDiag p (1 :: β) a r'.succ 0 = 0 := by
                    induction r' using Fin.lastCases with
                    | last => exact ofIrredOffDiag_last_row p (1 :: β) a 0
                    | cast r'' => exact ofIrredOffDiag_of_gt p (1 :: β) a (Fin.succ_pos r'')
                  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  rw [h0, mul_zero, zero_add]; simp_rw [ofIrredOffDiag_cons_succ_succ hab_eq r']
                  simp only [Pi.mul_apply, Matrix.col_apply]
                  rw [show i₀.succ.castSucc = i₀.castSucc.succ from rfl,
                    show j₀.succ.castSucc = j₀.castSucc.succ from rfl,
                    ofIrredOffDiag_cons_succ_succ hab_eq r' i₀.castSucc,
                    ofIrredOffDiag_cons_succ_succ hab_eq r' j₀.castSucc]
                  simpa [Matrix.mulVec, dotProduct] using hr'⟩
        left_inv := fun ⟨a, ha, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ by
          dsimp only; induction i using Fin.cases with
          | zero =>
            have hlt := ha 0 j hij; have h0 : (1 :: β)[(0 : Fin (1 :: β).length).val] = 1 := rfl
            rw [h0] at hlt; simp only [Fin.cases_zero]
            exact (by simpa using hlt : a 0 j hij = 0).symm
          | succ i' => induction j using Fin.cases with
            | zero => exact absurd hij (Fin.succ_pos i').not_gt
            | succ j' => simp only [Fin.cases_succ])
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
          dsimp only; simp only [Fin.cases_succ]) }
    exact Nat.card_congr equivP
  · push Not at hβ; obtain ⟨k₀, hk₀_mem, hk₀_lt⟩ := hβ; have hk₀_0 : k₀ = 0 := by omega
    obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp hk₀_mem
    have hE1 : IsEmpty {A : Matrix (Fin ((1 :: β).length + 1)) (Fin ((1 :: β).length + 1)) ℤ //
        A.IsIrreducibleSubringMatrix p ∧
          ∀ i : Fin (1 :: β).length, A i.castSucc i.castSucc = (p : ℤ) ^ (1 :: β)[i]} :=
      ⟨fun ⟨A, hIrr, hdiag⟩ ↦ by
        have h1 := hIrr.one_lt_diag
          (i := (⟨idx + 1, by simp; omega⟩ : Fin (1 :: β).length).castSucc) (by simp; omega)
        rw [hdiag ⟨idx + 1, by simp; omega⟩] at h1; simp [hidx, hk₀_0] at h1⟩
    have hE2 : IsEmpty {B : Matrix (Fin (β.length + 1)) (Fin (β.length + 1)) ℤ //
        B.IsIrreducibleSubringMatrix p ∧
          ∀ i : Fin β.length, B i.castSucc i.castSucc = (p : ℤ) ^ β[i]} :=
      ⟨fun ⟨B, hIrr, hdiag⟩ ↦ by
        have h1 := hIrr.one_lt_diag (i := (⟨idx, hidx_lt⟩ : Fin β.length).castSucc) (by simp; omega)
        rw [hdiag ⟨idx, hidx_lt⟩] at h1; simp [hidx, hk₀_0] at h1⟩
    rw [irredCompCount_def, irredCompCount_def, Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- First-coordinate composition recurrence: for prime `p` and `m + 1 ≤ e`,
`irredSubringCount p (m + 2) e` splits into `irredSubringCount p (m + 1) (e - 1)` plus the sum of
`irredCompCount p α` over compositions `α` of `e` of length `m + 1` with `1 < α.head!`. -/
theorem irredSubringCount_first_gt_one_rec {p : ℕ} (hp : p.Prime) {m e : ℕ} (he : m + 1 ≤ e) :
    irredSubringCount p (m + 2) e = irredSubringCount p (m + 1) (e - 1) +
      ∑ α ∈ (Combinatorics.posCompositionsOfLength (m + 1) e).filter (fun α ↦ 1 < α.head!),
        irredCompCount p α := by
  rw [irredSubringCount_eq_sum_posCompositionsOfLength hp (by omega) e,
    irredSubringCount_eq_sum_posCompositionsOfLength hp (by omega) (e - 1),
    show m + 2 - 1 = m + 1 from rfl, show m + 1 - 1 = m from rfl,
    ← Finset.sum_filter_add_sum_filter_not
      (Combinatorics.posCompositionsOfLength (m + 1) e) (fun α : List ℕ ↦ 1 < α.head!), add_comm]
  congr 1; refine Finset.sum_bij (fun α _ ↦ α.tail) ?_ ?_ ?_ ?_
  · intro α hα; rw [Finset.mem_filter, Combinatorics.mem_posCompositionsOfLength_iff] at hα
    rcases α with _ | ⟨a, β⟩; · simp at hα
    simp only [List.length_cons, Nat.succ.injEq, List.sum_cons, List.head!_cons] at hα
    have ha : a = 1 := by have := hα.1.2.1 a (by simp); omega
    exact Combinatorics.mem_posCompositionsOfLength_iff.mpr
      ⟨by simpa using hα.1.1, fun k hk ↦ hα.1.2.1 k (by simp at hk; simp [hk]),
        by simp only [List.tail_cons]; omega⟩
  · intro α₁ h₁ α₂ h₂ htail
    rw [Finset.mem_filter, Combinatorics.mem_posCompositionsOfLength_iff] at h₁ h₂
    rcases α₁ with _ | ⟨a₁, β₁⟩; · simp at h₁
    rcases α₂ with _ | ⟨a₂, β₂⟩; · simp at h₂
    have ha₁ : a₁ = 1 := by have := h₁.1.2.1 a₁ (by simp); simp at h₁; omega
    have ha₂ : a₂ = 1 := by have := h₂.1.2.1 a₂ (by simp); simp at h₂; omega
    simp only [List.tail_cons] at htail; rw [ha₁, ha₂, htail]
  · intro β hβ; rw [Combinatorics.mem_posCompositionsOfLength_iff] at hβ
    refine ⟨1 :: β, Finset.mem_filter.mpr ⟨Combinatorics.mem_posCompositionsOfLength_iff.mpr
      ⟨by simp [hβ.1], fun k hk ↦ ?_, by simp [hβ.2.2]; omega⟩, by simp⟩, rfl⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact le_rfl
    · exact hβ.2.1 k hk
  · intro α hα; rw [Finset.mem_filter, Combinatorics.mem_posCompositionsOfLength_iff] at hα
    rcases α with _ | ⟨a, β⟩; · simp at hα
    have ha : a = 1 := by have := hα.1.2.1 a (by simp); simp at hα; omega
    simp only [List.tail_cons, ha]; exact irredCompCount_cons_one hp β

end IrredCounting

end NumberTheory
