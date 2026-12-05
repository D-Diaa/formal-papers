module

public import TauCeti.RingTheory.FittingIdeal.Matrix

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The Eagon–Northcott Complex and Unit-Minor Exactness

This module constructs the Eagon–Northcott complex `E_•(M)` associated with an `r × n` matrix `M`
over an arbitrary commutative ring `R`, verifies `d_k ∘ d_{k+1} = 0`, identifies `im d_1` with the
ideal of `r × r` minors of `M`, establishes localization compatibility and `GL_r`-equivariance, and
proves unit-minor exactness over any commutative ring `R`.

## Main declarations

* `Matrix.ENIndex`, `Matrix.ENModule`: combinatorial basis indices and free modules of `E_•(M)`.
* `Matrix.enSign`, `Matrix.enDiffCoeff`, `Matrix.enDiffZero`, `Matrix.enDiffSucc`, `Matrix.enDiff`:
  differentials of `E_•(M)` with definitional unfolding and `@[simp, grind =]` lemmas.
* `Matrix.enDiff_comp_enDiff`: chain-complex identity `d_k ∘ d_{k+1} = 0`.
* `Matrix.range_enDiffZero`: `LinearMap.range (enDiffZero M) =`
  `(LinearMap.range Mᵀ.mulVecLin).minorsIdeal r`.
* `Matrix.exact_localizedModule_enDiff_iff`, `Matrix.injective_localizedModule_enDiff_iff`:
  base-change compatibility of exactness and injectivity under localization.
* `Matrix.exact_enDiff_of_isUnit_det_submatrix`: unit-minor exactness of `E_•(M)` over any
  commutative ring.
-/

@[expose] public section

universe u v

namespace Matrix

section ENComplex

/-- Combinatorial basis index for degree `k ≥ 1` of the Eagon–Northcott complex of an `r × n`
matrix: pairs `(I, α)` where `I ⊆ Fin n` has cardinality `r + k - 1` and `α : Fin r → ℕ` has
total weight `k - 1`. -/
abbrev ENIndex (r n k : ℕ) : Type :=
  { p : Finset (Fin n) × (Fin r → ℕ) // p.1.card = r + k - 1 ∧ ∑ i, p.2 i = k - 1 }

instance instFintypeENIndex (r n k : ℕ) : Fintype (ENIndex r n k) := by
  let S : Finset (Finset (Fin n) × (Fin r → ℕ)) :=
    (Finset.univ.powersetCard (r + k - 1)) ×ˢ
      (Fintype.piFinset fun _ : Fin r ↦ Finset.range (k + 1))
  let T : Finset (Finset (Fin n) × (Fin r → ℕ)) :=
    S.filter fun p ↦ p.1.card = r + k - 1 ∧ ∑ i, p.2 i = k - 1
  let emb : { x // x ∈ T } ↪ ENIndex r n k :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
     fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ENIndex r n k → _) h)⟩
  refine ⟨T.attach.map emb, fun p ↦ ?_⟩
  rw [Finset.mem_map]
  refine ⟨⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, p.2.1⟩, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_⟩,
    p.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hle : p.1.2 i ≤ ∑ j, p.1.2 j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hsum := p.2.2
  omega

/-- The degree-`k` free module `E_k` of the Eagon–Northcott complex of an `r × n` matrix over `R`:
`E_0 = R` and `E_k = ENIndex r n k → R` for `k ≥ 1`. -/
abbrev ENModule (R : Type u) (r n : ℕ) : ℕ → Type u
  | 0 => R
  | k + 1 => ENIndex r n (k + 1) → R

instance instAddCommGroupENModule (R : Type u) [CommRing R] (r n : ℕ) :
    ∀ k, AddCommGroup (ENModule R r n k)
  | 0 => inferInstanceAs (AddCommGroup R)
  | k + 1 => inferInstanceAs (AddCommGroup (ENIndex r n (k + 1) → R))

instance instModuleENModule (R : Type u) [CommRing R] (r n : ℕ) :
    ∀ k, Module R (ENModule R r n k)
  | 0 => inferInstanceAs (Module R R)
  | k + 1 => inferInstanceAs (Module R (ENIndex r n (k + 1) → R))

instance instFiniteENModule (R : Type u) [CommRing R] (r n : ℕ) :
    ∀ k, Module.Finite R (ENModule R r n k)
  | 0 => inferInstanceAs (Module.Finite R R)
  | k + 1 => inferInstanceAs (Module.Finite R (ENIndex r n (k + 1) → R))

instance instFreeENModule (R : Type u) [CommRing R] (r n : ℕ) :
    ∀ k, Module.Free R (ENModule R r n k)
  | 0 => inferInstanceAs (Module.Free R R)
  | k + 1 => inferInstanceAs (Module.Free R (ENIndex r n (k + 1) → R))

/-- Position sign `(-1)^(#{j ∈ I | j < a})` for an element `a` in a subset `I ⊆ Fin n`. -/
def enSign {n : ℕ} (I : Finset (Fin n)) (a : Fin n) : ℤ :=
  (-1 : ℤ) ^ (I.filter (· < a)).card

/-- Definitional unfolding of `Matrix.enSign`. -/
theorem enSign_def {n : ℕ} (I : Finset (Fin n)) (a : Fin n) :
    enSign I a = (-1 : ℤ) ^ (I.filter (· < a)).card := rfl

@[simp, grind =] theorem enSign_sq {n : ℕ} (I : Finset (Fin n)) (a : Fin n) :
    enSign I a * enSign I a = 1 := by
  rw [enSign_def, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma enSign_erase_comm {n : ℕ} (I : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b)
    (ha : a ∈ I) (hb : b ∈ I) :
    enSign I a * enSign (I.erase a) b = -(enSign I b * enSign (I.erase b) a) := by
  have h1 : ∀ {x y : Fin n}, x < y → x ∈ I →
      ((I.erase x).filter (· < y)).card + 1 = (I.filter (· < y)).card := fun hxy hx ↦ by
    rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx, hxy⟩)]
  have h2 : ∀ {x y : Fin n}, y < x →
      ((I.erase x).filter (· < y)).card = (I.filter (· < y)).card := fun hyx ↦ by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]; simp [not_lt.mpr hyx.le]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have ca := h1 hlt ha; have cb := h2 hlt
    simp only [enSign_def, ← pow_add]; rw [cb, ← ca,
      show ((I.erase a).filter (· < b)).card + 1 + (I.filter (· < a)).card =
        ((I.filter (· < a)).card + ((I.erase a).filter (· < b)).card) + 1 by omega,
      pow_succ, mul_neg_one, neg_neg]
  · have ca := h1 hgt hb; have cb := h2 hgt
    simp only [enSign_def, ← pow_add]; rw [cb, ← ca,
      show ((I.erase b).filter (· < a)).card + 1 + (I.filter (· < b)).card =
        ((I.filter (· < b)).card + ((I.erase b).filter (· < a)).card) + 1 by omega,
      pow_succ, mul_neg_one]

private lemma card_filter_lt_orderEmbOfFin {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m)
    (t : Fin m) : (I.filter (· < I.orderEmbOfFin hI t)).card = t.1 := by
  let e := I.orderEmbOfFin hI
  have hbij : I.filter (· < e t) = (Finset.Iio t).image e := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun ⟨hxI, hxlt⟩ ↦ ?_, fun ⟨j, hj, hje⟩ ↦
      hje ▸ ⟨Finset.orderEmbOfFin_mem I hI j, e.strictMono hj⟩⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxI
    exact ⟨j, e.lt_iff_lt.mp hxlt, rfl⟩
  rw [hbij, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

private lemma enSign_orderEmbOfFin {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m) (t : Fin m) :
    enSign I (I.orderEmbOfFin hI t) = (-1 : ℤ) ^ (t : ℕ) := by
  rw [enSign_def, card_filter_lt_orderEmbOfFin]

private lemma orderEmbOfFin_erase_eq {n m : ℕ} (I : Finset (Fin n)) (hI : I.card = m + 1)
    (t : Fin (m + 1)) (hI' : (I.erase (I.orderEmbOfFin hI t)).card = m) (j : Fin m) :
    (I.erase (I.orderEmbOfFin hI t)).orderEmbOfFin hI' j =
      I.orderEmbOfFin hI (t.succAbove j) := by
  let e := I.orderEmbOfFin hI
  let f : Fin m ↪o Fin n :=
    ⟨⟨fun j ↦ e (t.succAbove j), e.injective.comp (Fin.succAbove_right_injective)⟩,
      fun {a b} ↦ by simp [e.le_iff_le, Fin.succAbove_le_succAbove_iff]⟩
  have hmem : ∀ x : Fin m, f x ∈ I.erase (e t) := fun x ↦
    Finset.mem_erase.mpr
      ⟨fun h ↦ Fin.succAbove_ne t x (e.injective h), Finset.orderEmbOfFin_mem I hI _⟩
  have huniq : f = (I.erase (e t)).orderEmbOfFin hI' :=
    Finset.orderEmbOfFin_unique' hI' hmem
  exact congrFun (congrArg DFunLike.coe huniq.symm) j

private lemma alpha_sub_single_sum {r k : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = k)
    {s : Fin r} (hs : 0 < α s) :
    ∑ i, Function.update α s (α s - 1) i = k - 1 := by
  have hsum := Finset.sum_update_of_mem (s := Finset.univ) (f := α) (Finset.mem_univ s) (α s - 1)
  have hrest : ∑ i ∈ Finset.univ.erase s, α i + α s = k := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ s), hα]
  have hsdiff : Finset.univ \ {s} = Finset.univ.erase s := by ext x; simp [Finset.mem_erase]
  rw [hsdiff] at hsum
  omega

/-- Entry coefficient of `d_{k+2} : E_{k+2} → E_{k+1}` (`k ≥ 0`) at basis pair `(p, q)`. -/
def enDiffCoeff {R : Type u} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) (k : ℕ)
    (p : ENIndex r n (k + 2)) (q : ENIndex r n (k + 1)) : R :=
  ∑ s : Fin r, if 0 < p.1.2 s then
    ∑ a ∈ p.1.1,
      if p.1.1.erase a = q.1.1 ∧ Function.update p.1.2 s (p.1.2 s - 1) = q.1.2 then
        (enSign p.1.1 a : R) * M s a
      else 0
  else 0

/-- Definitional unfolding of `Matrix.enDiffCoeff`. -/
theorem enDiffCoeff_def {R : Type u} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) (k : ℕ)
    (p : ENIndex r n (k + 2)) (q : ENIndex r n (k + 1)) :
    enDiffCoeff M k p q =
      ∑ s : Fin r, if 0 < p.1.2 s then
        ∑ a ∈ p.1.1,
          if p.1.1.erase a = q.1.1 ∧ Function.update p.1.2 s (p.1.2 s - 1) = q.1.2 then
            (enSign p.1.1 a : R) * M s a
          else 0
      else 0 := rfl

/-- Degree-`1` differential `d_1 : E_1 → R` of the Eagon–Northcott complex, mapping basis vector
`(I, 0)` to the `r × r` minor `det (M_{*, I})`. -/
def enDiffZero {R : Type u} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) :
    (ENIndex r n 1 → R) →ₗ[R] R where
  toFun v := ∑ p : ENIndex r n 1,
    v p * (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))).det
  map_add' v w := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Definitional unfolding of `Matrix.enDiffZero`. -/
theorem enDiffZero_def {R : Type u} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R)
    (v : ENIndex r n 1 → R) :
    enDiffZero M v = ∑ p : ENIndex r n 1,
      v p * (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))).det := rfl

@[simp, grind =] theorem enDiffZero_single {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (p : ENIndex r n 1) (c : R) :
    enDiffZero M (Pi.single p c) =
      c * (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))).det := by
  simp [enDiffZero_def, Pi.single_apply]

/-- Higher differentials `d_{k+2} : E_{k+2} → E_{k+1}` (`k ≥ 0`) of the Eagon–Northcott complex. -/
def enDiffSucc {R : Type u} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) (k : ℕ) :
    (ENIndex r n (k + 2) → R) →ₗ[R] (ENIndex r n (k + 1) → R) where
  toFun v q := ∑ p : ENIndex r n (k + 2), v p * enDiffCoeff M k p q
  map_add' v w := by
    ext q; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Definitional unfolding of `Matrix.enDiffSucc`. -/
theorem enDiffSucc_def {R : Type u} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R)
    (k : ℕ) (v : ENIndex r n (k + 2) → R) (q : ENIndex r n (k + 1)) :
    enDiffSucc M k v q = ∑ p : ENIndex r n (k + 2), v p * enDiffCoeff M k p q := rfl

@[simp, grind =] theorem enDiffSucc_single {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (k : ℕ) (p : ENIndex r n (k + 2)) (c : R)
    (q : ENIndex r n (k + 1)) :
    enDiffSucc M k (Pi.single p c) q = c * enDiffCoeff M k p q := by
  simp [enDiffSucc_def, Pi.single_apply]

/-- Uniformly indexed Eagon–Northcott differentials `d_k : E_{k+1} → E_k` for `k : ℕ`. -/
def enDiff {R : Type u} [CommRing R] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) :
    ∀ k : ℕ, ENModule R r n (k + 1) →ₗ[R] ENModule R r n k
  | 0 => enDiffZero M
  | k + 1 => enDiffSucc M k

@[simp, grind =] theorem enDiff_zero {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) : enDiff M 0 = enDiffZero M := rfl

@[simp, grind =] theorem enDiff_succ {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (k : ℕ) : enDiff M (k + 1) = enDiffSucc M k := rfl

private lemma enDiffSucc_single_one_eq_sum {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (k : ℕ) (p : ENIndex r n (k + 2)) :
    enDiffSucc M k (Pi.single p 1) =
      ∑ s : Fin r, if hs : 0 < p.1.2 s then
        ∑ a ∈ p.1.1.attach,
          ((enSign p.1.1 a.1 : R) * M s a.1) •
            Pi.single (⟨(p.1.1.erase a.1, Function.update p.1.2 s (p.1.2 s - 1)),
              ⟨by rw [Finset.card_erase_of_mem a.2, p.2.1]; omega,
               by simpa using alpha_sub_single_sum p.2.2 hs⟩⟩ : ENIndex r n (k + 1)) (1 : R)
      else 0 := by
  ext q; rw [enDiffSucc_single, one_mul, enDiffCoeff_def]; simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hs
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    rw [← Finset.sum_attach p.1.1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have heq : (⟨(p.1.1.erase a.1, Function.update p.1.2 s (p.1.2 s - 1)),
        ⟨by rw [Finset.card_erase_of_mem a.2, p.2.1]; omega,
         by simpa using alpha_sub_single_sum p.2.2 hs⟩⟩ : ENIndex r n (k + 1)) = q ↔
        p.1.1.erase a.1 = q.1.1 ∧ Function.update p.1.2 s (p.1.2 s - 1) = q.1.2 := by
      rw [Subtype.ext_iff, Prod.ext_iff]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (heq.mpr h1).symm h2
    · exact absurd (heq.mp h2.symm) h1
    · rfl
  · simp

private lemma enDiffZero_comp_enDiffSucc_zero {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) : (enDiffZero M).comp (enDiffSucc M 0) = 0 := by
  refine LinearMap.pi_ext' fun p ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.single_apply]
  rw [show Pi.single p c = c • Pi.single p (1 : R) by ext q; simp [Pi.single_apply],
    map_smul, map_smul]
  suffices enDiffZero M (enDiffSucc M 0 (Pi.single p 1)) = 0 by rw [this, smul_zero]
  rw [enDiffSucc_single_one_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  split_ifs with hs
  · rw [map_sum]
    have hIcard : p.1.1.card = r + 1 := by simpa using p.2.1
    let eI := p.1.1.orderEmbOfFin hIcard
    let A : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
      Matrix.of fun i j ↦ Fin.cases (M s (eI j)) (fun i' ↦ M i' (eI j)) i
    have hdet0 : A.det = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero s).symm (by ext j; simp [A])
    rw [Matrix.det_succ_row_zero] at hdet0
    have hsum_eq :
        ∑ a ∈ p.1.1.attach, enDiffZero M
          (((enSign p.1.1 a.1 : R) * M s a.1) •
            Pi.single (⟨(p.1.1.erase a.1, Function.update p.1.2 s (p.1.2 s - 1)),
              ⟨by rw [Finset.card_erase_of_mem a.2, p.2.1]; omega,
               by simpa using alpha_sub_single_sum p.2.2 hs⟩⟩ : ENIndex r n 1) (1 : R)) =
        ∑ t : Fin (r + 1), (-1 : R) ^ (t : ℕ) * A 0 t * (A.submatrix Fin.succ t.succAbove).det := by
      refine Finset.sum_bij (fun a _ ↦
        (Finset.range_orderEmbOfFin p.1.1 hIcard ▸ a.2 : a.1 ∈ Set.range eI).choose)
        (fun _ _ ↦ Finset.mem_univ _) (fun a₁ _ a₂ _ h ↦ Subtype.ext (by
          rw [← (Finset.range_orderEmbOfFin p.1.1 hIcard ▸ a₁.2 : a₁.1 ∈ Set.range eI).choose_spec,
            ← (Finset.range_orderEmbOfFin p.1.1 hIcard ▸ a₂.2 : a₂.1 ∈ Set.range eI).choose_spec,
            h]))
        (fun t _ ↦ ⟨⟨eI t, Finset.orderEmbOfFin_mem p.1.1 hIcard t⟩, Finset.mem_attach _ _,
          eI.injective (Finset.range_orderEmbOfFin p.1.1 hIcard ▸
            (Finset.orderEmbOfFin_mem p.1.1 hIcard t) : eI t ∈ Set.range eI).choose_spec⟩)
        fun a _ ↦ ?_
      set t := (Finset.range_orderEmbOfFin p.1.1 hIcard ▸ a.2 : a.1 ∈ Set.range eI).choose
      have ht : eI t = a.1 :=
        (Finset.range_orderEmbOfFin p.1.1 hIcard ▸ a.2 : a.1 ∈ Set.range eI).choose_spec
      rw [map_smul, enDiffZero_single, one_mul, smul_eq_mul]
      have hsign : (enSign p.1.1 a.1 : R) = (-1 : R) ^ (t : ℕ) := by
        rw [← ht, enSign_orderEmbOfFin p.1.1 hIcard t]; push_cast; rfl
      have hsub : (M.submatrix id
          ((p.1.1.erase a.1).orderEmbOfFin (by rw [Finset.card_erase_of_mem a.2, hIcard]; omega))) =
          A.submatrix Fin.succ t.succAbove := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, A, Matrix.of_apply, Fin.cases_succ]
        congr 1; generalize_proofs hcard'
        have hord := orderEmbOfFin_erase_eq p.1.1 hIcard t (by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem p.1.1 hIcard t), hIcard]; omega) j
        have heq_emb : ∀ (b : Fin n) (hb : (p.1.1.erase b).card = r) (hbe : eI t = b),
            (p.1.1.erase b).orderEmbOfFin hb j = eI (t.succAbove j) := fun b hb hbe ↦ by
          subst hbe; exact hord
        exact heq_emb a.1 hcard' ht
      rw [hsign, hsub]; simp [A, ht]
    rw [hsum_eq, hdet0]
  · simp

private lemma enDiffSucc_comp_enDiffSucc {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (k : ℕ) :
    (enDiffSucc M k).comp (enDiffSucc M (k + 1)) = 0 := by
  refine LinearMap.pi_ext' fun p ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.single_apply]
  rw [show Pi.single p c = c • Pi.single p (1 : R) by ext q; simp [Pi.single_apply],
    map_smul, map_smul]
  suffices enDiffSucc M k (enDiffSucc M (k + 1) (Pi.single p 1)) = 0 by rw [this, smul_zero]
  ext q; rw [enDiffSucc_single_one_eq_sum, map_sum, Finset.sum_apply, Pi.zero_apply]
  let f : ((Fin r × Fin r) × (Fin n × Fin n)) → R := fun x ↦
    let s₁ := x.1.1; let s₂ := x.1.2; let a₁ := x.2.1; let a₂ := x.2.2
    if 0 < p.1.2 s₁ ∧ 0 < Function.update p.1.2 s₁ (p.1.2 s₁ - 1) s₂ ∧
        (p.1.1.erase a₁).erase a₂ = q.1.1 ∧
        Function.update (Function.update p.1.2 s₁ (p.1.2 s₁ - 1)) s₂
          (Function.update p.1.2 s₁ (p.1.2 s₁ - 1) s₂ - 1) = q.1.2 then
      ((enSign p.1.1 a₁ * enSign (p.1.1.erase a₁) a₂ : ℤ) : R) * (M s₁ a₁ * M s₂ a₂)
    else 0
  set S := ((Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r))) ×ˢ p.1.1.offDiag
  have hterm :
      (∑ s₁ : Fin r, (enDiffSucc M k (if hs₁ : 0 < p.1.2 s₁ then
        ∑ a₁ ∈ p.1.1.attach, ((enSign p.1.1 a₁.1 : R) * M s₁ a₁.1) •
          Pi.single (⟨(p.1.1.erase a₁.1, Function.update p.1.2 s₁ (p.1.2 s₁ - 1)),
            ⟨by rw [Finset.card_erase_of_mem a₁.2, p.2.1]; omega,
             by simpa using alpha_sub_single_sum p.2.2 hs₁⟩⟩ : ENIndex r n (k + 2)) 1
      else 0)) q) = ∑ x ∈ S, f x := by
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    split_ifs with hs₁
    · rw [map_sum, Finset.sum_apply]
      trans ∑ a₁ ∈ p.1.1, ∑ s₂ : Fin r, ∑ a₂ ∈ p.1.1.erase a₁, f ((s₁, s₂), (a₁, a₂))
      · rw [← Finset.sum_attach p.1.1]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, enDiffSucc_single, one_mul, enDiffCoeff_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        split_ifs with hs₂
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
          dsimp only [f]; simp only [hs₁, hs₂, true_and]
          split_ifs
          · push_cast; ring
          · rw [mul_zero]
        · rw [mul_zero]; exact (Finset.sum_eq_zero fun a₂ _ ↦ by simp [f, hs₂]).symm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        have heq : p.1.1.offDiag = p.1.1.biUnion fun a₁ ↦ (p.1.1.erase a₁).image (a₁, ·) := by
          ext ⟨a₁, a₂⟩; simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_erase, Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2, hne⟩ ↦ ⟨a₁, h1, a₂, ⟨hne.symm, h2⟩, rfl, rfl⟩,
            fun ⟨_, hx, _, ⟨hyx, hy⟩, h1, h2⟩ ↦ ⟨h1 ▸ hx, h2 ▸ hy, h1 ▸ h2 ▸ hyx.symm⟩⟩
        rw [heq, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
        · intro x _ y _ hxy; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hz2
          exact hxy (Prod.mk.inj h2).1.symm
    · rw [map_zero, Pi.zero_apply]
      exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [f, hs₁]).symm
  rw [hterm]
  let ι : ((Fin r × Fin r) × (Fin n × Fin n)) → ((Fin r × Fin r) × (Fin n × Fin n)) :=
    fun x ↦ ((x.1.2, x.1.1), (x.2.2, x.2.1))
  have hzero : ∀ x ∈ S, f x + f (ι x) = 0 := fun x hx ↦ by
    obtain ⟨ha₁, ha₂, hne⟩ := Finset.mem_offDiag.mp (Finset.mem_product.mp hx).2
    set s₁ := x.1.1; set s₂ := x.1.2; set a₁ := x.2.1; set a₂ := x.2.2
    have hupd : Function.update (Function.update p.1.2 s₁ (p.1.2 s₁ - 1)) s₂
          (Function.update p.1.2 s₁ (p.1.2 s₁ - 1) s₂ - 1) =
        Function.update (Function.update p.1.2 s₂ (p.1.2 s₂ - 1)) s₁
          (Function.update p.1.2 s₂ (p.1.2 s₂ - 1) s₁ - 1) := funext fun i ↦ by
      by_cases h12 : s₁ = s₂
      · rw [h12]
      · by_cases hi1 : i = s₁ <;> by_cases hi2 : i = s₂ <;> simp [h12, Ne.symm h12, hi1, hi2]
    have hpos : (0 < p.1.2 s₁ ∧ 0 < Function.update p.1.2 s₁ (p.1.2 s₁ - 1) s₂) ↔
        (0 < p.1.2 s₂ ∧ 0 < Function.update p.1.2 s₂ (p.1.2 s₂ - 1) s₁) := by
      by_cases h12 : s₁ = s₂
      · rw [h12]
      · simp [Function.update_of_ne h12, Function.update_of_ne (Ne.symm h12), and_comm]
    have hcond : (0 < p.1.2 s₁ ∧ 0 < Function.update p.1.2 s₁ (p.1.2 s₁ - 1) s₂ ∧
        (p.1.1.erase a₁).erase a₂ = q.1.1 ∧
        Function.update (Function.update p.1.2 s₁ (p.1.2 s₁ - 1)) s₂
          (Function.update p.1.2 s₁ (p.1.2 s₁ - 1) s₂ - 1) = q.1.2) ↔
      (0 < p.1.2 s₂ ∧ 0 < Function.update p.1.2 s₂ (p.1.2 s₂ - 1) s₁ ∧
        (p.1.1.erase a₂).erase a₁ = q.1.1 ∧
        Function.update (Function.update p.1.2 s₂ (p.1.2 s₂ - 1)) s₁
          (Function.update p.1.2 s₂ (p.1.2 s₂ - 1) s₁ - 1) = q.1.2) := by
      simp only [Finset.erase_right_comm, hupd, ← and_assoc, hpos]
    dsimp only [f, ι]; split_ifs with hc1 hc2 hc2
    · rw [enSign_erase_comm p.1.1 hne ha₁ ha₂]; push_cast; ring
    · exact absurd (hcond.mp hc1) hc2
    · exact absurd (hcond.mpr hc2) hc1
    · rw [add_zero]
  have hpart : S = S.filter (fun x ↦ x.2.1 < x.2.2) ∪ S.filter (fun x ↦ x.2.2 < x.2.1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ (lt_or_gt_of_ne (Finset.mem_offDiag.mp (Finset.mem_product.mp hx).2).2.2).imp
      (⟨hx, ·⟩) (⟨hx, ·⟩), fun h ↦ h.elim And.left And.left⟩
  rw [hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ ↦ lt_asymm)]
  have hι : ∀ x, ι (ι x) = x := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  have hbij : ∑ x ∈ S.filter (fun x ↦ x.2.2 < x.2.1), f x =
      ∑ x ∈ S.filter (fun x ↦ x.2.1 < x.2.2), f (ι x) :=
    Finset.sum_bij (fun x _ ↦ ι x)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, S, ι, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_offDiag] at hx ⊢
        exact ⟨⟨hx.1.2.1, hx.1.1, hx.1.2.2.symm⟩, hx.2⟩)
      (fun x _ y _ h ↦ by rw [← hι x, ← hι y, h])
      (fun y hy ↦ ⟨ι y, by
        simp only [Finset.mem_filter, S, ι, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_offDiag] at hy ⊢
        exact ⟨⟨hy.1.2.1, hy.1.1, hy.1.2.2.symm⟩, hy.2⟩, hι y⟩)
      (fun x _ ↦ by rw [hι])
  rw [hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x hx ↦ hzero x (Finset.mem_filter.mp hx).1

/-- **Chain complex identity `d_k ∘ d_{k+1} = 0`** for the Eagon–Northcott complex. -/
theorem enDiff_comp_enDiff {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (k : ℕ) : (enDiff M k).comp (enDiff M (k + 1)) = 0 := by
  cases k with
  | zero => exact enDiffZero_comp_enDiffSucc_zero M
  | succ k => exact enDiffSucc_comp_enDiffSucc M k

/-- The image of the first Eagon–Northcott differential `d_1 : E_1 → R` is the ideal of `r × r`
minors of `M`, i.e., `(LinearMap.range Mᵀ.mulVecLin).minorsIdeal r`. -/
theorem range_enDiffZero {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) :
    LinearMap.range (enDiffZero M) = (LinearMap.range Mᵀ.mulVecLin).minorsIdeal r := by
  rw [Matrix.minorsIdeal_range_eq_span_det_submatrix]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; rw [enDiffZero_def]
    refine Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ ?_
    rw [show (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))).det =
      (Mᵀ.submatrix (p.1.1.orderEmbOfFin (by simpa using p.2.1)) id).det by
        rw [← Matrix.det_transpose]; rfl]
    exact Ideal.subset_span ⟨(p.1.1.orderEmbOfFin (by simpa using p.2.1), id), rfl⟩
  · rw [Ideal.span_le]; rintro _ ⟨⟨c, row⟩, rfl⟩
    change (Mᵀ.submatrix c row).det ∈ LinearMap.range (enDiffZero M)
    rw [show (Mᵀ.submatrix c row).det = (M.submatrix row c).det by rw [← Matrix.det_transpose]; rfl]
    by_cases hrow : Function.Injective row
    · by_cases hcol : Function.Injective c
      · let eRow : Equiv.Perm (Fin r) :=
          Equiv.ofBijective row (Finite.injective_iff_bijective.mp hrow)
        let I : Finset (Fin n) := Finset.univ.image c
        have hIcard : I.card = r := by rw [Finset.card_image_of_injective _ hcol, Finset.card_fin]
        let eI := I.orderEmbOfFin hIcard
        have hmem : ∀ j, c j ∈ Set.range eI := fun j ↦ by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem c (Finset.mem_univ j)
        let eCol : Equiv.Perm (Fin r) := Equiv.ofBijective (fun j ↦ (hmem j).choose)
          (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ hcol (by
            rw [← (hmem j₁).choose_spec, ← (hmem j₂).choose_spec, h]))
        have hdet : (M.submatrix row c).det =
            ((Equiv.Perm.sign eRow * Equiv.Perm.sign eCol : ℤˣ) : R) * (M.submatrix id eI).det := by
          rw [show M.submatrix row c = ((M.submatrix id eI).submatrix eRow id).submatrix id eCol by
                ext i j; simp [Matrix.submatrix_apply, eRow, eCol, (hmem j).choose_spec],
            ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
            Matrix.det_transpose, Matrix.det_permute]; push_cast; ring
        rw [hdet]
        refine ⟨Pi.single (⟨(I, 0), ⟨by simpa using hIcard, by simp⟩⟩ : ENIndex r n 1)
          (((Equiv.Perm.sign eRow * Equiv.Perm.sign eCol : ℤˣ) : ℤ) : R),
          by rw [enDiffZero_single]⟩
      · obtain ⟨j₁, j₂, heq, hne⟩ := Function.not_injective_iff.mp hcol
        rw [Matrix.det_zero_of_column_eq hne (fun _ ↦ by simp [heq])]; exact Submodule.zero_mem _
    · obtain ⟨i₁, i₂, heq, hne⟩ := Function.not_injective_iff.mp hrow
      rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [heq])]; exact Submodule.zero_mem _

/-! #### Localization compatibility and `GL_r` invariance of `E_•(M)` -/
private lemma pi_linearMap_eq_of_single {ι : Type*} [Finite ι] [DecidableEq ι]
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {f g : (ι → R) →ₗ[R] M} (h : ∀ p, f (Pi.single p 1) = g (Pi.single p 1)) : f = g := by
  let _ := Fintype.ofFinite ι
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = ∑ p : ι, v p • Pi.single p (1 : R) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, map_smul, h p]

private lemma enLocEquivSucc_exists {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] {r n : ℕ} (k : ℕ) :
    ∃ e : LocalizedModule T (ENIndex r n (k + 1) → R) ≃ₗ[R] (ENIndex r n (k + 1) → S),
      ∀ v p, e (LocalizedModule.mk v 1) p = algebraMap R S (v p) := by
  let f : (ENIndex r n (k + 1) → R) →ₗ[R] (ENIndex r n (k + 1) → S) :=
    { toFun := fun v p ↦ algebraMap R S (v p)
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun c _ ↦ by ext p; simp [Algebra.smul_def] }
  have : IsLocalizedModule T f := by
    refine ⟨fun t ↦ (Module.End.isUnit_iff _).mpr ⟨fun v w h ↦ ?_, fun v ↦ ?_⟩,
      fun v ↦ ?_, fun {v w} h ↦ ?_⟩
    · exact funext fun p ↦ ((Module.End.isUnit_iff _).mp
        (IsLocalizedModule.map_units (Algebra.linearMap R S) t)).1 (congrFun h p)
    · refine ⟨fun p ↦ IsLocalization.mk' S (1 : R) t * v p, funext fun p ↦ ?_⟩
      simp only [Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def]
      rw [← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
        IsLocalization.mk'_self, one_mul]
    · choose z hz using fun p ↦ IsLocalization.surj T (v p)
      let d : T := ∏ p : ENIndex r n (k + 1), (z p).2
      refine ⟨⟨fun p ↦ (z p).1 * ∏ q ∈ Finset.univ.erase p, ((z q).2 : R), d⟩, funext fun p ↦ ?_⟩
      simp only [Submonoid.smul_def, Pi.smul_apply, Algebra.smul_def, f, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hd : (d : R) = ((z p).2 : R) * ∏ q ∈ Finset.univ.erase p, ((z q).2 : R) := by
        dsimp only [d]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]; simp
      rw [hd, map_mul, mul_comm (algebraMap R S ((z p).2 : R)), mul_assoc,
        mul_comm (algebraMap R S ((z p).2 : R)) (v p), hz p, ← map_mul, mul_comm]
    · choose c hc using fun p ↦ (IsLocalization.eq_iff_exists T S).mp (congrFun h p)
      refine ⟨∏ p : ENIndex r n (k + 1), c p, funext fun p ↦ ?_⟩
      simp only [Submonoid.smul_def, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), Submonoid.coe_mul,
        mul_comm (c p : R), mul_assoc, mul_assoc, hc p]
  exact ⟨IsLocalizedModule.iso T f, fun v p ↦ congrFun (IsLocalizedModule.iso_mk_one T f v) p⟩

private noncomputable def enLocFun {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] {r n : ℕ} :
    ∀ k, LocalizedModule T (ENModule R r n k) ≃ ENModule S r n k
  | 0 => (IsLocalizedModule.iso T (Algebra.linearMap R S)).toEquiv
  | k + 1 => (enLocEquivSucc_exists (S := S) T (r := r) (n := n) k).choose.toEquiv

private lemma enLocFun_mk_zero {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] {r n : ℕ} (x : R) (t : T) :
    enLocFun (S := S) (r := r) (n := n) T 0 (LocalizedModule.mk x t) =
      IsLocalization.mk' S x t := by
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (Algebra.linearMap R S) t)).1
  have hcan : (t : R) • LocalizedModule.mk x t = LocalizedModule.mk x (1 : T) := by
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def, smul_eq_mul]⟩
  change (t : R) • IsLocalizedModule.iso T (Algebra.linearMap R S) (LocalizedModule.mk x t) =
    (t : R) • IsLocalization.mk' S x t
  rw [← map_smul, hcan, IsLocalizedModule.iso_mk_one, Algebra.linearMap_apply,
    Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]

private lemma enLocFun_mk_succ {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] {r n : ℕ} (k : ℕ) (v : ENIndex r n (k + 1) → R)
    (t : T) (p : ENIndex r n (k + 1)) :
    enLocFun (S := S) (r := r) (n := n) T (k + 1) (LocalizedModule.mk v t) p =
      IsLocalization.mk' S (v p) t := by
  let e := (enLocEquivSucc_exists (S := S) T (r := r) (n := n) k).choose
  have he := (enLocEquivSucc_exists (S := S) T (r := r) (n := n) k).choose_spec
  have hcan : (t : R) • (LocalizedModule.mk v t : LocalizedModule T (ENIndex r n (k + 1) → R)) =
      LocalizedModule.mk v (1 : T) := by
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by ext q; simp [Submonoid.smul_def, smul_eq_mul]⟩
  have hsm : (t : R) • e (LocalizedModule.mk v t) p = algebraMap R S (v p) := by
    have h1 := congrFun (map_smul e (t : R) (LocalizedModule.mk v t)).symm p
    rw [hcan] at h1; exact h1.trans (he v p)
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (Algebra.linearMap R S) t)).1
  change (t : R) • e (LocalizedModule.mk v t) p = (t : R) • IsLocalization.mk' S (v p) t
  rw [hsm, Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_mul_cancel_left]

private lemma enLocFun_map_zero {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] {r n : ℕ} (k : ℕ) :
    enLocFun (S := S) (r := r) (n := n) T k 0 = 0 := by
  cases k with
  | zero => exact map_zero (IsLocalizedModule.iso T (Algebra.linearMap R S))
  | succ k => exact map_zero (enLocEquivSucc_exists (S := S) T (r := r) (n := n) k).choose

private lemma enLocFun_comm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] {r n : ℕ} (M : Matrix (Fin r) (Fin n) R) (k : ℕ)
    (z : LocalizedModule T (ENModule R r n (k + 1))) :
    enLocFun (S := S) T k (LocalizedModule.map T (enDiff M k) z) =
      enDiff (M.map (algebraMap R S)) k (enLocFun (S := S) T (k + 1) z) := by
  induction z using LocalizedModule.induction_on with | h v t =>
  cases k with
  | zero =>
    rw [LocalizedModule.map_mk, enLocFun_mk_zero]
    change IsLocalization.mk' S (enDiffZero M v) t =
      enDiffZero (M.map (algebraMap R S)) (enLocFun (S := S) T 1 (LocalizedModule.mk v t))
    rw [enDiffZero_def, enDiffZero_def, IsLocalization.mk'_eq_iff_eq_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [enLocFun_mk_succ (S := S) T 0 v t p, mul_comm (IsLocalization.mk' S (v p) t), mul_assoc,
      IsLocalization.mk'_spec S (v p) t, map_mul, mul_comm]
    congr 1
    exact RingHom.map_det (algebraMap R S)
      (M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1)))
  | succ k =>
    ext q; rw [LocalizedModule.map_mk, enLocFun_mk_succ]
    change IsLocalization.mk' S (enDiffSucc M k v q) t =
      enDiffSucc (M.map (algebraMap R S)) k
        (enLocFun (S := S) T (k + 2) (LocalizedModule.mk v t)) q
    rw [enDiffSucc_def, enDiffSucc_def, IsLocalization.mk'_eq_iff_eq_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [enLocFun_mk_succ (S := S) T (k + 1) v t p, mul_comm (IsLocalization.mk' S (v p) t),
      mul_assoc, IsLocalization.mk'_spec S (v p) t, map_mul, mul_comm]
    congr 1
    simp only [enDiffCoeff_def, map_sum, apply_ite (algebraMap R S), map_zero, map_mul,
      map_intCast, Matrix.map_apply]

/-- Localization compatibility: the localized Eagon–Northcott complex `LocalizedModule T (E_•(M))`
is exact at degree `k + 1` iff `E_•(M.map (algebraMap R S))` is exact at degree `k + 1`. -/
theorem exact_localizedModule_enDiff_iff {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (T : Submonoid R) [IsLocalization T S] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (k : ℕ) :
    Function.Exact (LocalizedModule.map T (enDiff M (k + 1)))
        (LocalizedModule.map T (enDiff M k)) ↔
      Function.Exact (enDiff (M.map (algebraMap R S)) (k + 1))
        (enDiff (M.map (algebraMap R S)) k) := by
  let e0 := enLocFun (S := S) (r := r) (n := n) T k
  let e1 := enLocFun (S := S) (r := r) (n := n) T (k + 1)
  let e2 := enLocFun (S := S) (r := r) (n := n) T (k + 2)
  have h1 := enLocFun_comm (S := S) T M k; have h2 := enLocFun_comm (S := S) T M (k + 1)
  constructor
  · intro hex y
    refine ⟨fun hy ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff _ k) w⟩
    obtain ⟨w, hw⟩ := (hex (e1.symm y)).mp
      (e0.injective (by rw [h1, e1.apply_symm_apply, hy, enLocFun_map_zero]))
    exact ⟨e2 w, by rw [← h2, hw, e1.apply_symm_apply]⟩
  · intro hex y
    refine ⟨fun hy ↦ ?_, fun ⟨w, hw⟩ ↦ e0.injective (by
      rw [← hw, h1, h2, enLocFun_map_zero]
      exact LinearMap.congr_fun (enDiff_comp_enDiff _ k) (e2 w))⟩
    obtain ⟨w, hw⟩ := (hex (e1 y)).mp (by rw [← h1, hy, enLocFun_map_zero])
    exact ⟨e2.symm w, e1.injective (by rw [h2, e2.apply_symm_apply, hw])⟩

/-- Localization compatibility: `LocalizedModule.map T (enDiff M k)` is injective iff
`enDiff (M.map (algebraMap R S)) k` is injective. -/
theorem injective_localizedModule_enDiff_iff {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (T : Submonoid R) [IsLocalization T S] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (k : ℕ) :
    Function.Injective (LocalizedModule.map T (enDiff M k)) ↔
      Function.Injective (enDiff (M.map (algebraMap R S)) k) := by
  let e0 := enLocFun (S := S) (r := r) (n := n) T k
  let e1 := enLocFun (S := S) (r := r) (n := n) T (k + 1)
  have h1 := enLocFun_comm (S := S) T M k
  exact ⟨fun hinj x y hxy ↦ e1.symm.injective (hinj (e0.injective (by
      rw [h1, h1, e1.apply_symm_apply, e1.apply_symm_apply, hxy]))),
    fun hinj x y hxy ↦ e1.injective (hinj (by rw [← h1, ← h1, hxy]))⟩

private noncomputable def enPolyHom {R : Type u} [CommRing R] {r : ℕ}
    (U : Matrix (Fin r) (Fin r) R) : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R :=
  MvPolynomial.aeval fun s : Fin r ↦ ∑ j : Fin r, MvPolynomial.C (U j s) * MvPolynomial.X j

private lemma enPolyHom_mul {R : Type u} [CommRing R] {r : ℕ}
    (U V : Matrix (Fin r) (Fin r) R) :
    enPolyHom (U * V) = (enPolyHom U).comp (enPolyHom V) := by
  apply MvPolynomial.algHom_ext; intro s
  simp only [AlgHom.comp_apply, enPolyHom, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

private noncomputable def enGLCoeff {R : Type u} [CommRing R] {r : ℕ}
    (U : Matrix (Fin r) (Fin r) R) (α β : Fin r → ℕ) : R :=
  (enPolyHom U (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (1 : R))).coeff
    (Finsupp.equivFunOnFinite.symm α)

private lemma enPolyHom_homogeneous {R : Type u} [CommRing R] {r : ℕ}
    (U : Matrix (Fin r) (Fin r) R) (β : Fin r → ℕ) :
    (enPolyHom U (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (1 : R))).IsHomogeneous
      (∑ i, β i) := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), map_prod]
  refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ ?_
  rw [map_pow]
  have h1 : (enPolyHom U (MvPolynomial.X i)).IsHomogeneous 1 := by
    rw [enPolyHom, MvPolynomial.aeval_X]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C _ (U j i)).mul (MvPolynomial.isHomogeneous_X R j)
  simpa using h1.pow (β i)

private lemma enGLCoeff_mul {R : Type u} [CommRing R] {r k : ℕ}
    (U V : Matrix (Fin r) (Fin r) R) {α β : Fin r → ℕ} (hβ : ∑ i, β i = k) :
    ∑ γ ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (k + 1)).filter (fun γ ↦ ∑ i, γ i = k),
        enGLCoeff U α γ * enGLCoeff V γ β = enGLCoeff (U * V) α β := by
  let P := enPolyHom V (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (1 : R))
  rw [show enGLCoeff (U * V) α β = (enPolyHom U P).coeff (Finsupp.equivFunOnFinite.symm α) by
    simp [enGLCoeff, enPolyHom_mul, P], P.as_sum, map_sum, MvPolynomial.coeff_sum]
  let S := (Fintype.piFinset fun _ : Fin r ↦ Finset.range (k + 1)).filter (fun γ ↦ ∑ i, γ i = k)
  let e : (Fin r → ℕ) ↪ (Fin r →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  have hsub : P.support ⊆ S.map e := fun d hd ↦ by
    have hdsum : ∑ i : Fin r, d i = k := by
      have h := enPolyHom_homogeneous V β (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h
      simpa [hβ] using h
    refine Finset.mem_map.mpr ⟨fun i ↦ d i, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr ?_, hdsum⟩, by ext i; rfl⟩
    have := Finset.single_le_sum (f := fun j : Fin r ↦ d j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i); omega
  rw [Finset.sum_subset hsub (fun d _ hd ↦ by simp [MvPolynomial.notMem_support_iff.mp hd]),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [show MvPolynomial.monomial (e γ) (P.coeff (e γ)) =
      MvPolynomial.C (P.coeff (e γ)) * MvPolynomial.monomial (e γ) 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one],
    map_mul, enPolyHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeff_C_mul, mul_comm]; rfl

private noncomputable def enGLAct {R : Type u} [CommRing R] {r n : ℕ}
    (U : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    (ENIndex r n (k + 1) → R) →ₗ[R] (ENIndex r n (k + 1) → R) where
  toFun v q := ∑ p : ENIndex r n (k + 1),
    if p.1.1 = q.1.1 then v p * enGLCoeff U p.1.2 q.1.2 else 0
  map_add' v w := funext fun q ↦ by
    simp only [Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  map_smul' c v := funext fun q ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring

private lemma enGLAct_single {R : Type u} [CommRing R] {r n : ℕ}
    (U : Matrix (Fin r) (Fin r) R) (k : ℕ) (p q : ENIndex r n (k + 1)) :
    enGLAct U k (Pi.single p 1) q = if p.1.1 = q.1.1 then enGLCoeff U p.1.2 q.1.2 else 0 := by
  change (∑ p' : ENIndex r n (k + 1),
    if p'.1.1 = q.1.1 then (Pi.single p (1 : R) : ENIndex r n (k + 1) → R) p' *
      enGLCoeff U p'.1.2 q.1.2 else 0) = _
  rw [Finset.sum_eq_single p (fun p' _ hp' ↦ by simp [Pi.single_eq_of_ne hp'])
    (fun h ↦ absurd (Finset.mem_univ p) h)]; simp

private lemma enGLAct_one {R : Type u} [CommRing R] {r n : ℕ} (k : ℕ) :
    enGLAct (R := R) (r := r) (n := n) (1 : Matrix (Fin r) (Fin r) R) k = LinearMap.id := by
  refine pi_linearMap_eq_of_single fun p ↦ funext fun q ↦ ?_
  rw [enGLAct_single, LinearMap.id_apply, Pi.single_apply]
  have hpoly : enPolyHom (1 : Matrix (Fin r) (Fin r) R) = AlgHom.id R _ := by
    ext s; simp [enPolyHom, Matrix.one_apply]
  have h1 : enGLCoeff (1 : Matrix (Fin r) (Fin r) R) p.1.2 q.1.2 =
      if p.1.2 = q.1.2 then 1 else 0 := by
    simp only [enGLCoeff, hpoly, AlgHom.id_apply, MvPolynomial.coeff_monomial,
      Equiv.apply_eq_iff_eq, eq_comm]
  rw [h1]; by_cases hI : p.1.1 = q.1.1 <;> by_cases hα : p.1.2 = q.1.2 <;>
    simp [hI, hα, Subtype.ext_iff, Prod.ext_iff, eq_comm]

private lemma enGLAct_comp {R : Type u} [CommRing R] {r n : ℕ}
    (U V : Matrix (Fin r) (Fin r) R) (k : ℕ) :
    (enGLAct (R := R) (r := r) (n := n) V k).comp (enGLAct U k) = enGLAct (U * V) k := by
  refine pi_linearMap_eq_of_single fun p ↦ funext fun q ↦ ?_
  simp only [LinearMap.comp_apply, enGLAct_single]
  have h1 : enGLAct V k (enGLAct U k (Pi.single p 1)) q = ∑ w : ENIndex r n (k + 1),
      if w.1.1 = q.1.1 then
        (if p.1.1 = w.1.1 then enGLCoeff U p.1.2 w.1.2 else 0) * enGLCoeff V w.1.2 q.1.2
      else 0 := by
    change (∑ w : ENIndex r n (k + 1),
      if w.1.1 = q.1.1 then enGLAct U k (Pi.single p 1) w * enGLCoeff V w.1.2 q.1.2 else 0) = _
    exact Finset.sum_congr rfl fun w _ ↦ by rw [enGLAct_single]
  rw [h1]
  by_cases hpq : p.1.1 = q.1.1
  · simp only [hpq, ↓reduceIte]
    rw [← Finset.sum_filter, ← enGLCoeff_mul U V (by simpa using q.2.2)]
    refine Finset.sum_bij (fun w _ ↦ w.1.2) (fun w _ ↦ Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (by
          have := Finset.single_le_sum (f := w.1.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hsum : ∑ j, w.1.2 j = k := by simpa using w.2.2
          omega), by simpa using w.2.2⟩)
      (fun w₁ hw₁ w₂ hw₂ h ↦ Subtype.ext (Prod.ext
        ((Finset.mem_filter.mp hw₁).2.trans (Finset.mem_filter.mp hw₂).2.symm) h))
      (fun γ hγ ↦ ⟨⟨(q.1.1, γ), ⟨q.2.1, by simpa using (Finset.mem_filter.mp hγ).2⟩⟩,
        by simp, rfl⟩)
      (fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2])
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : w.1.1 = q.1.1
    · by_cases h2 : p.1.1 = w.1.1
      · exact absurd (h2.trans h1) hpq
      · simp [h1, hpq]
    · simp [h1]

private lemma alpha_update_add_sum {r k : ℕ} {α : Fin r → ℕ} (hα : ∑ i, α i = k) (s : Fin r) :
    ∑ i, Function.update α s (α s + 1) i = k + 1 := by
  have hsum := Finset.sum_update_of_mem (s := Finset.univ) (f := α) (Finset.mem_univ s) (α s + 1)
  have hrest : ∑ i ∈ Finset.univ.erase s, α i + α s = k := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ s), hα]
  rw [show Finset.univ \ {s} = Finset.univ.erase s by ext x; simp [Finset.mem_erase]] at hsum
  omega

private lemma enGLAct_comm {R : Type u} [CommRing R] {r n : ℕ}
    (U : Matrix (Fin r) (Fin r) R) (M : Matrix (Fin r) (Fin n) R) (k : ℕ) :
    (enGLAct U k).comp (enDiffSucc (U * M) k) =
      (enDiffSucc M k).comp (enGLAct U (k + 1)) := by
  refine pi_linearMap_eq_of_single fun p ↦ funext fun q ↦ ?_
  simp only [LinearMap.comp_apply]
  change (∑ w : ENIndex r n (k + 1), if w.1.1 = q.1.1 then
      enDiffSucc (U * M) k (Pi.single p 1) w * enGLCoeff U w.1.2 q.1.2 else 0) =
    ∑ p' : ENIndex r n (k + 2), enGLAct U (k + 1) (Pi.single p 1) p' * enDiffCoeff M k p' q
  simp only [enDiffSucc_single, one_mul, enGLAct_single]
  have hlhs : (∑ w : ENIndex r n (k + 1), if w.1.1 = q.1.1 then
      enDiffCoeff (U * M) k p w * enGLCoeff U w.1.2 q.1.2 else 0) =
      ∑ j : Fin r, if 0 < p.1.2 j then ∑ a ∈ p.1.1, if p.1.1.erase a = q.1.1 then
        (enSign p.1.1 a : R) * (U * M) j a *
          enGLCoeff U (Function.update p.1.2 j (p.1.2 j - 1)) q.1.2 else 0 else 0 := by
    have hr : ∀ w : ENIndex r n (k + 1),
        (if w.1.1 = q.1.1 then enDiffCoeff (U * M) k p w * enGLCoeff U w.1.2 q.1.2 else 0) =
        ∑ j : Fin r, if 0 < p.1.2 j then ∑ a ∈ p.1.1, if w.1.1 = q.1.1 ∧
            p.1.1.erase a = w.1.1 ∧ Function.update p.1.2 j (p.1.2 j - 1) = w.1.2 then
          (enSign p.1.1 a : R) * (U * M) j a * enGLCoeff U w.1.2 q.1.2 else 0 else 0 := fun w ↦ by
      rw [enDiffCoeff_def]; by_cases hw : w.1.1 = q.1.1
      · simp only [hw, true_and, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hj
        · simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
        · simp
      · simp [hw]
    simp_rw [hr]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < p.1.2 j
    · simp only [hj, ↓reduceIte]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases haq : p.1.1.erase a = q.1.1
      · simp only [haq, ↓reduceIte]
        have hαj : ∑ i, Function.update p.1.2 j (p.1.2 j - 1) i = k := by
          have := alpha_sub_single_sum (k := k + 1) (by simpa using p.2.2) hj; omega
        let w₀ : ENIndex r n (k + 1) := ⟨(q.1.1, Function.update p.1.2 j (p.1.2 j - 1)),
          ⟨q.2.1, by simpa using hαj⟩⟩
        rw [Finset.sum_eq_single w₀]
        · simp [w₀]
        · intro w _ hne; split_ifs with hc
          · exact absurd (Subtype.ext (Prod.ext (show w.1.1 = w₀.1.1 from hc.1)
              (show w.1.2 = w₀.1.2 from hc.2.2.symm))) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ w₀) h
      · simp only [haq, ↓reduceIte]
        exact Finset.sum_eq_zero fun w _ ↦ by
          split_ifs with hc
          · exact absurd (hc.2.1.trans hc.1) haq
          · rfl
    · simp [hj]
  have hrhs : (∑ p' : ENIndex r n (k + 2),
      (if p.1.1 = p'.1.1 then enGLCoeff U p.1.2 p'.1.2 else 0) * enDiffCoeff M k p' q) =
      ∑ s : Fin r, ∑ a ∈ p.1.1, if p.1.1.erase a = q.1.1 then
        (enSign p.1.1 a : R) * M s a *
          enGLCoeff U p.1.2 (Function.update q.1.2 s (q.1.2 s + 1)) else 0 := by
    simp_rw [enDiffCoeff_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    let β₀ : Fin r → ℕ := Function.update q.1.2 s (q.1.2 s + 1)
    let p₀ : ENIndex r n (k + 2) := ⟨(p.1.1, β₀),
      ⟨p.2.1, by simpa using alpha_update_add_sum (by simpa using q.2.2) s⟩⟩
    rw [Finset.sum_eq_single p₀ _ (fun h ↦ absurd (Finset.mem_univ p₀) h)]
    · have hupd : Function.update β₀ s (β₀ s - 1) = q.1.2 :=
        funext fun i ↦ by by_cases hi : i = s <;> simp [β₀, hi]
      simp only [p₀, ↓reduceIte, show 0 < β₀ s by simp [β₀], hupd, and_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    · intro p' _ hne; by_cases h1 : p.1.1 = p'.1.1
      · by_cases hs' : 0 < p'.1.2 s
        · simp only [h1, hs', ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_eq_zero fun a _ ↦ ?_; split_ifs with hc
          · exfalso; refine hne (Subtype.ext (Prod.ext h1.symm (funext fun i ↦ ?_)))
            have hi := congrFun hc.2 i; by_cases his : i = s
            · subst his; simp only [Function.update_self] at hi
              change p'.1.2 i = β₀ i; simp only [β₀, Function.update_self]; omega
            · simp only [Function.update_of_ne his] at hi
              change p'.1.2 i = β₀ i; simp [β₀, his, hi]
          · ring
        · simp [h1, hs']
      · simp [h1]
  rw [hlhs, hrhs]
  have hstep : ∀ s : Fin r,
      enGLCoeff U p.1.2 (Function.update q.1.2 s (q.1.2 s + 1)) =
        ∑ j : Fin r, if 0 < p.1.2 j then
          U j s * enGLCoeff U (Function.update p.1.2 j (p.1.2 j - 1)) q.1.2 else 0 := fun s ↦ by
    have hmon : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
          (Function.update q.1.2 s (q.1.2 s + 1))) (1 : R) =
        MvPolynomial.X s * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm q.1.2) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : R))
        (Finsupp.ext fun i ↦ by by_cases hi : i = s <;> simp [hi, add_comm])
    rw [enGLCoeff, hmon, map_mul, enPolyHom, MvPolynomial.aeval_X, Finset.sum_mul,
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X j), MvPolynomial.coeff_mul_X']
    have hmem : j ∈ (Finsupp.equivFunOnFinite.symm p.1.2).support ↔ 0 < p.1.2 j := by
      rw [Finsupp.mem_support_iff]; exact Nat.pos_iff_ne_zero.symm
    have hsub : Finsupp.equivFunOnFinite.symm p.1.2 - Finsupp.single j 1 =
        Finsupp.equivFunOnFinite.symm (Function.update p.1.2 j (p.1.2 j - 1)) :=
      Finsupp.ext fun i ↦ by by_cases hi : i = j <;> simp [hi]
    simp only [hmem, hsub]; split_ifs <;> simp [enGLCoeff, enPolyHom]
  simp only [hstep]
  have h1 : ∀ (s : Fin r) (a : Fin n),
      (if p.1.1.erase a = q.1.1 then (enSign p.1.1 a : R) * M s a *
        ∑ j : Fin r, (if 0 < p.1.2 j then
          U j s * enGLCoeff U (Function.update p.1.2 j (p.1.2 j - 1)) q.1.2 else 0) else 0) =
      ∑ j : Fin r, if 0 < p.1.2 j then if p.1.1.erase a = q.1.1 then
        (enSign p.1.1 a : R) * (U j s * M s a) *
          enGLCoeff U (Function.update p.1.2 j (p.1.2 j - 1)) q.1.2 else 0 else 0 := fun s a ↦ by
    split_ifs with haq
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    · symm; exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> rfl
  simp_rw [h1]; conv_rhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < p.1.2 j
  · simp only [hj, ↓reduceIte]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases haq : p.1.1.erase a = q.1.1
    · simp only [haq, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    · simp [haq]
  · simp [hj]

private lemma enDiffZero_mul_left {R : Type u} [CommRing R] {r n : ℕ}
    (U : Matrix (Fin r) (Fin r) R) (M : Matrix (Fin r) (Fin n) R) (v : ENIndex r n 1 → R) :
    enDiffZero (U * M) v = U.det * enDiffZero M v := by
  rw [enDiffZero_def, enDiffZero_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (U * M).submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1)) =
      U * M.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1)) by
        ext i j; simp [Matrix.mul_apply], Matrix.det_mul]; ring

/-! #### Unit-minor exactness of `E_•(M)` -/

private def enDegT {r n k : ℕ} (c : Fin r → Fin n) (p : ENIndex r n k) : ℕ :=
  (p.1.1.filter (· ∉ Finset.univ.image c)).card

private lemma enDegT_le {r n k : ℕ} {c : Fin r → Fin n} (hc : Function.Injective c)
    (p : ENIndex r n k) : enDegT c p ≤ n - r := by
  have hcard := Finset.card_le_card (show p.1.1.filter (· ∉ Finset.univ.image c) ⊆
      Finset.univ \ Finset.univ.image c from fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma enDegT_pos_of_succ {r n k : ℕ} (c : Fin r → Fin n) (p : ENIndex r n (k + 2)) :
    0 < enDegT c p := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := p.1.1)
    (p := (· ∈ Finset.univ.image c))
  have hle : (p.1.1.filter (· ∈ Finset.univ.image c)).card ≤ r :=
    (Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2).trans
      ((Finset.card_image_le).trans (by simp))
  have hcard : p.1.1.card = r + k + 1 := by have := p.2.1; omega
  change 0 < (p.1.1.filter (· ∉ Finset.univ.image c)).card; omega

private lemma enDiffCoeff_degT_le {R : Type u} [CommRing R] {r n k : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (c : Fin r → Fin n)
    (p : ENIndex r n (k + 2)) (q : ENIndex r n (k + 1)) (h : enDegT c p < enDegT c q) :
    enDiffCoeff M k p q = 0 := by
  rw [enDiffCoeff_def]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  split_ifs with hs
  · refine Finset.sum_eq_zero fun a _ ↦ ?_; split_ifs with hc
    · exfalso; have hle : enDegT c q ≤ enDegT c p := by
        rw [enDegT, enDegT, ← hc.1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset a p.1.1))
      omega
    · rfl
  · rfl

private lemma enDiffCoeff_eq_of_submatrix_one_same_degT {R : Type u} [CommRing R] {r n k : ℕ}
    {M : Matrix (Fin r) (Fin n) R} {c : Fin r → Fin n}
    (h1 : ∀ i j : Fin r, M i (c j) = if i = j then 1 else 0)
    (p : ENIndex r n (k + 2)) (q : ENIndex r n (k + 1)) (hdeg : enDegT c p = enDegT c q) :
    enDiffCoeff M k p q = ∑ s : Fin r,
      if 0 < p.1.2 s ∧ c s ∈ p.1.1 ∧ p.1.1.erase (c s) = q.1.1 ∧
          Function.update p.1.2 s (p.1.2 s - 1) = q.1.2 then (enSign p.1.1 (c s) : R) else 0 := by
  have hzero_ne : ∀ (s : Fin r) (a : Fin n), a ∈ p.1.1 → a ≠ c s →
      (if p.1.1.erase a = q.1.1 ∧ Function.update p.1.2 s (p.1.2 s - 1) = q.1.2 then
        (enSign p.1.1 a : R) * M s a else 0) = 0 := fun s a ha hne ↦ by
    split_ifs with hcond
    · by_cases haS : a ∈ Finset.univ.image c
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp haS
        rw [h1 s j, ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hne (congrArg c h'.symm)),
          mul_zero]
      · exfalso
        have hlt : enDegT c q < enDegT c p := by
          rw [enDegT, enDegT, ← hcond.1, Finset.filter_erase]
          exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨ha, haS⟩)
        omega
    · rfl
  rw [enDiffCoeff_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : 0 < p.1.2 s
  · simp only [hs, true_and, ↓reduceIte]
    by_cases hcs : c s ∈ p.1.1
    · rw [Finset.sum_eq_single (c s) (fun a ha hne ↦ hzero_ne s a ha hne) (fun h ↦ absurd hcs h)]
      simp only [hcs, true_and, h1 s s, ↓reduceIte, mul_one]
    · simp only [hcs, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun a ha ↦ hzero_ne s a ha (fun h ↦ hcs (h ▸ ha))
  · simp [hs]

private lemma enActive_nonempty {r n m : ℕ} {c : Fin r → Fin n} (hc : Function.Injective c)
    (q : ENIndex r n (m + 1)) (hq : 0 < enDegT c q) :
    (Finset.univ.filter fun i : Fin r ↦ c i ∉ q.1.1 ∨ 0 < q.1.2 i).Nonempty := by
  by_contra hA; rw [Finset.not_nonempty_iff_eq_empty] at hA
  have hall : Finset.univ.image c ⊆ q.1.1 := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; by_contra hnot
    exact Finset.notMem_empty i (hA ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hnot⟩)
  have hzero : ∀ i : Fin r, q.1.2 i = 0 := fun i ↦ by
    by_contra hnz; exact Finset.notMem_empty i
      (hA ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (Nat.pos_of_ne_zero hnz)⟩)
  have hm0 : m = 0 := by have := q.2.2; simp only [hzero, Finset.sum_const_zero] at this; omega
  have hS : q.1.1 = Finset.univ.image c := (Finset.eq_of_subset_of_card_le hall
    (by rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
        have := q.2.1; omega)).symm
  have : enDegT c q = 0 := by rw [enDegT, hS]; simp
  omega

private def enHomotopyAt {R : Type u} [CommRing R] {r n : ℕ} (c : Fin r → Fin n)
    (m : ℕ) (q : ENIndex r n (m + 1)) (s : Fin r) : ENIndex r n (m + 2) → R :=
  if hs : c s ∉ q.1.1 then
    let p : ENIndex r n (m + 2) :=
      ⟨(insert (c s) q.1.1, Function.update q.1.2 s (q.1.2 s + 1)),
       ⟨by rw [Finset.card_insert_of_notMem hs, q.2.1]; omega,
        by simpa using alpha_update_add_sum (by simpa using q.2.2) s⟩⟩
    Pi.single p (enSign (insert (c s) q.1.1) (c s) : R)
  else 0

private def enHomotopyBasis {R : Type u} [CommRing R] {r n : ℕ}
    {c : Fin r → Fin n} (hc : Function.Injective c)
    (m : ℕ) (q : ENIndex r n (m + 1)) (hq : 0 < enDegT c q) :
    ENIndex r n (m + 2) → R :=
  enHomotopyAt c m q ((Finset.univ.filter fun i : Fin r ↦ c i ∉ q.1.1 ∨ 0 < q.1.2 i).min'
    (enActive_nonempty hc q hq))

private lemma enHomotopyAt_degT {R : Type u} [CommRing R] {r n : ℕ} (c : Fin r → Fin n)
    (m : ℕ) (q : ENIndex r n (m + 1)) (s : Fin r) (p : ENIndex r n (m + 2))
    (hp : enHomotopyAt (R := R) c m q s p ≠ 0) : enDegT c p = enDegT c q := by
  rw [enHomotopyAt] at hp; by_cases hs : c s ∈ q.1.1
  · simp [hs] at hp
  · simp only [hs, not_false_eq_true, ↓reduceDIte, Pi.single_apply, ne_eq,
      ite_eq_right_iff, not_forall] at hp
    obtain ⟨hpeq, _⟩ := hp
    rw [enDegT, enDegT, hpeq, Finset.filter_insert]
    simp [Finset.mem_image_of_mem c (Finset.mem_univ s)]

private def enHomotopyRem {R : Type u} [CommRing R] {r n : ℕ}
    (N : Matrix (Fin r) (Fin n) R) {c : Fin r → Fin n} (hc : Function.Injective c) :
    ∀ (m : ℕ) (q : ENIndex r n (m + 1)), 0 < enDegT c q → ENIndex r n (m + 1) → R
  | 0, _, _, _ => 0
  | m' + 1, q, hq, q' => ∑ w : ENIndex r n (m' + 1),
      if hw : enDegT c w = enDegT c q then
        enDiffCoeff N m' q w * enHomotopyBasis hc m' w (hw ▸ hq) q' else 0

private lemma enHomotopy_contracting {R : Type u} [CommRing R] {r n : ℕ}
    {N : Matrix (Fin r) (Fin n) R} {c : Fin r → Fin n} (hc : Function.Injective c)
    (h1 : ∀ i j : Fin r, N i (c j) = if i = j then 1 else 0)
    (m : ℕ) (q : ENIndex r n (m + 1)) (hq : 0 < enDegT c q)
    (q' : ENIndex r n (m + 1)) (hdeg' : enDegT c q' = enDegT c q) :
    enDiffSucc N m (enHomotopyBasis hc m q hq) q' + enHomotopyRem N hc m q hq q' =
      if q' = q then 1 else 0 := by
  let A : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ c i ∉ q.1.1 ∨ 0 < q.1.2 i
  have hAne : A.Nonempty := enActive_nonempty hc q hq
  let s₀ : Fin r := A.min' hAne
  have hs₀_mem : c s₀ ∉ q.1.1 ∨ 0 < q.1.2 s₀ := (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
  have hs₀_min : ∀ i : Fin r, (c i ∉ q.1.1 ∨ 0 < q.1.2 i) → s₀ ≤ i := fun i hi ↦
    Finset.min'_le A i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hfirst : enDiffSucc N m (enHomotopyBasis hc m q hq) q' =
      if c s₀ ∉ q.1.1 then
        ∑ j : Fin r,
          if (j = s₀ ∨ 0 < q.1.2 j) ∧ (j = s₀ ∨ c j ∈ q.1.1) ∧
              (insert (c s₀) q.1.1).erase (c j) = q'.1.1 ∧
              Function.update (Function.update q.1.2 s₀ (q.1.2 s₀ + 1)) j
                (Function.update q.1.2 s₀ (q.1.2 s₀ + 1) j - 1) = q'.1.2 then
            ((enSign (insert (c s₀) q.1.1) (c s₀) *
              enSign (insert (c s₀) q.1.1) (c j) : ℤ) : R) else 0
      else 0 := by
    change enDiffSucc N m (enHomotopyAt c m q s₀) q' = _
    rw [enHomotopyAt]; by_cases hs : c s₀ ∈ q.1.1
    · simp only [hs, not_true_eq_false, ↓reduceDIte, ↓reduceIte, map_zero, Pi.zero_apply]
    · simp only [hs, not_false_eq_true, ↓reduceDIte, ↓reduceIte, enDiffSucc_single]
      have hdegp : ∀ hp, enDegT c (⟨(insert (c s₀) q.1.1,
          Function.update q.1.2 s₀ (q.1.2 s₀ + 1)), hp⟩ : ENIndex r n (m + 2)) = enDegT c q' :=
        fun _ ↦ by
          rw [hdeg', enDegT, enDegT, Finset.filter_insert]
          simp [Finset.mem_image_of_mem c (Finset.mem_univ s₀)]
      rw [enDiffCoeff_eq_of_submatrix_one_same_degT h1 _ _ (hdegp _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : 0 < Function.update q.1.2 s₀ (q.1.2 s₀ + 1) j ↔ j = s₀ ∨ 0 < q.1.2 j := by
        by_cases hjs : j = s₀ <;> simp [hjs]
      have hj2 : c j ∈ insert (c s₀) q.1.1 ↔ j = s₀ ∨ c j ∈ q.1.1 := by
        simp [Finset.mem_insert, hc.eq_iff]
      simp only [hj1, hj2, mul_ite, mul_zero]; split_ifs <;> [push_cast; skip] <;> rfl
  have hsecond : enHomotopyRem N hc m q hq q' =
      ∑ j : Fin r, if 0 < q.1.2 j ∧ c j ∈ q.1.1 then
        if c s₀ ∉ q.1.1 then
          if j ≠ s₀ ∧ insert (c s₀) (q.1.1.erase (c j)) = q'.1.1 ∧
              Function.update (Function.update q.1.2 j (q.1.2 j - 1)) s₀
                (Function.update q.1.2 j (q.1.2 j - 1) s₀ + 1) = q'.1.2 then
            ((enSign q.1.1 (c j) * enSign (insert (c s₀) (q.1.1.erase (c j))) (c s₀) : ℤ) : R)
          else 0
        else if j = s₀ ∧ q.1.1 = q'.1.1 ∧ q.1.2 = q'.1.2 then 1 else 0
      else 0 := by
    cases m with
    | zero =>
      change (0 : R) = _; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hq0 : q.1.2 j = 0 := by
        have := Finset.single_le_sum (f := q.1.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hsum : ∑ i, q.1.2 i = 0 := by simpa using q.2.2
        omega
      simp [hq0]
    | succ m' =>
      change (∑ w : ENIndex r n (m' + 1), if hw : enDegT c w = enDegT c q then
        enDiffCoeff N m' q w * enHomotopyBasis hc m' w (hw ▸ hq) q' else 0) = _
      have hterm : ∀ w : ENIndex r n (m' + 1),
          (if hw : enDegT c w = enDegT c q then
            enDiffCoeff N m' q w * enHomotopyBasis hc m' w (hw ▸ hq) q' else 0) =
          ∑ j : Fin r, if hw : enDegT c w = enDegT c q then
            if 0 < q.1.2 j ∧ c j ∈ q.1.1 ∧ q.1.1.erase (c j) = w.1.1 ∧
                Function.update q.1.2 j (q.1.2 j - 1) = w.1.2 then
              (enSign q.1.1 (c j) : R) * enHomotopyBasis hc m' w (hw ▸ hq) q' else 0 else 0 :=
        fun w ↦ by
          split_ifs with hw
          · rw [enDiffCoeff_eq_of_submatrix_one_same_degT h1 q w hw.symm, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
          · symm; exact Finset.sum_eq_zero fun _ _ ↦ rfl
      simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : 0 < q.1.2 j ∧ c j ∈ q.1.1
      · simp only [hj, true_and, ↓reduceIte]
        have hαj : ∑ i, Function.update q.1.2 j (q.1.2 j - 1) i = m' := by
          have := alpha_sub_single_sum (k := m' + 1) (by simpa using q.2.2) hj.1; omega
        let w₀ : ENIndex r n (m' + 1) :=
          ⟨(q.1.1.erase (c j), Function.update q.1.2 j (q.1.2 j - 1)),
           ⟨by rw [Finset.card_erase_of_mem hj.2, q.2.1]; omega, by simpa using hαj⟩⟩
        have hw₀ : enDegT c w₀ = enDegT c q := by
          rw [enDegT, enDegT]; change ((q.1.1.erase (c j)).filter _).card = _
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]; simp
        rw [Finset.sum_eq_single w₀]
        · simp only [hw₀, ↓reduceDIte, show q.1.1.erase (c j) = w₀.1.1 from rfl,
            show Function.update q.1.2 j (q.1.2 j - 1) = w₀.1.2 from rfl, and_self, ↓reduceIte]
          let Aw : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦
            c i ∉ w₀.1.1 ∨ 0 < w₀.1.2 i
          have hminw : Aw.min' (enActive_nonempty hc w₀ (hw₀ ▸ hq)) = s₀ := by
            apply le_antisymm
            · refine Finset.min'_le Aw s₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
              rcases hs₀_mem with hnot | hpos
              · exact Or.inl fun hm ↦ hnot (Finset.mem_of_mem_erase hm)
              · by_cases hjs : j = s₀
                · exact Or.inl (hjs ▸ Finset.notMem_erase _ _)
                · exact Or.inr (by simpa [w₀, Ne.symm hjs] using hpos)
            · let i := Aw.min' (enActive_nonempty hc w₀ (hw₀ ▸ hq))
              have hm : c i ∉ w₀.1.1 ∨ 0 < w₀.1.2 i :=
                (Finset.mem_filter.mp (Finset.min'_mem Aw _)).2
              refine hs₀_min i ?_
              rcases hm with hnot | hpos
              · by_cases hij : i = j
                · exact Or.inr (hij ▸ hj.1)
                · exact Or.inl fun hmem ↦ hnot (Finset.mem_erase.mpr ⟨fun h ↦ hij (hc h), hmem⟩)
              · by_cases hij : i = j
                · exact Or.inr (hij ▸ hj.1)
                · exact Or.inr (by simpa [w₀, hij] using hpos)
          rw [enHomotopyBasis, hminw, enHomotopyAt]
          by_cases hs : c s₀ ∈ q.1.1
          · simp only [hs, not_true_eq_false, ↓reduceIte]
            by_cases hjs : j = s₀
            · have hsw : c s₀ ∉ w₀.1.1 := hjs ▸ Finset.notMem_erase _ _
              have hIeq : insert (c s₀) w₀.1.1 = q.1.1 := by
                rw [← hjs]; exact Finset.insert_erase hj.2
              have hαeq : Function.update w₀.1.2 s₀ (w₀.1.2 s₀ + 1) = q.1.2 := funext fun i ↦ by
                by_cases hi : i = s₀
                · rw [hi, ← hjs]; simp [w₀]; omega
                · simp [w₀, hi, hjs]
              simp only [hsw, not_false_eq_true, ↓reduceDIte, hjs, true_and,
                Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, hIeq, hαeq, mul_ite, mul_zero]
              split_ifs with h1 h2 h2
              · rw [← Int.cast_mul, enSign_sq, Int.cast_one]
              · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
              · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
              · rfl
            · have hsw : c s₀ ∈ w₀.1.1 := Finset.mem_erase.mpr ⟨fun h ↦ hjs (hc h.symm), hs⟩
              simp [hsw, hjs]
          · have hsw : c s₀ ∉ w₀.1.1 := fun hm ↦ hs (Finset.mem_of_mem_erase hm)
            have hne : j ≠ s₀ := fun h ↦ hs (h ▸ hj.2)
            simp only [hs, hsw, not_false_eq_true, ↓reduceDIte, ↓reduceIte,
              Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, mul_ite, mul_zero]
            split_ifs with h1 h2 h2
            · push_cast; rfl
            · exact absurd ⟨hne, h1.1.symm, h1.2.symm⟩ h2
            · exact absurd ⟨h2.2.1.symm, h2.2.2.symm⟩ h1
            · rfl
        · intro w _ hne; split_ifs with hw hc
          · exact absurd (Subtype.ext (Prod.ext (show w.1.1 = w₀.1.1 from hc.1.symm)
              (show w.1.2 = w₀.1.2 from hc.2.symm))) hne
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ w₀) h
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero fun w _ ↦ by
          split_ifs with hw hc
          · exact absurd ⟨hc.1, hc.2.1⟩ hj
          · rfl
          · rfl
  rw [hfirst, hsecond]
  by_cases hs : c s₀ ∈ q.1.1
  · have hpos : 0 < q.1.2 s₀ := hs₀_mem.resolve_left (not_not.mpr hs)
    simp only [hs, not_true_eq_false, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single s₀]
    · simp only [hpos, hs, and_self, true_and, ↓reduceIte]
      by_cases hqq' : q' = q
      · subst hqq'; simp
      · have hne : ¬ (q.1.1 = q'.1.1 ∧ q.1.2 = q'.1.2) :=
          fun ⟨ha, hb⟩ ↦ hqq' (Subtype.ext (Prod.ext ha.symm hb.symm))
        simp [hqq', hne]
    · intro j _ hne; split_ifs with h1 h2
      · exact absurd h2.1 hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · simp only [hs, not_false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single s₀]
    · have hIeq : (insert (c s₀) q.1.1).erase (c s₀) = q.1.1 := Finset.erase_insert hs
      have hαeq : Function.update (Function.update q.1.2 s₀ (q.1.2 s₀ + 1)) s₀
          (Function.update q.1.2 s₀ (q.1.2 s₀ + 1) s₀ - 1) = q.1.2 := funext fun i ↦ by
        by_cases hi : i = s₀ <;> simp [hi]
      simp only [true_or, true_and, hIeq, hαeq, hs, and_false, ↓reduceIte, add_zero,
        enSign_sq, Int.cast_one]
      by_cases hqq' : q' = q
      · subst hqq'; simp
      · have hne : ¬ (q.1.1 = q'.1.1 ∧ q.1.2 = q'.1.2) :=
          fun ⟨ha, hb⟩ ↦ hqq' (Subtype.ext (Prod.ext ha.symm hb.symm))
        simp [hqq', hne]
    · intro j _ hne
      by_cases hj : 0 < q.1.2 j ∧ c j ∈ q.1.1
      · have herase : (insert (c s₀) q.1.1).erase (c j) = insert (c s₀) (q.1.1.erase (c j)) :=
          Finset.erase_insert_of_ne (fun h ↦ hne (hc h.symm))
        have hupd : Function.update (Function.update q.1.2 s₀ (q.1.2 s₀ + 1)) j
              (Function.update q.1.2 s₀ (q.1.2 s₀ + 1) j - 1) =
            Function.update (Function.update q.1.2 j (q.1.2 j - 1)) s₀
              (Function.update q.1.2 j (q.1.2 j - 1) s₀ + 1) := funext fun i ↦ by
          by_cases hi1 : i = s₀ <;> by_cases hi2 : i = j <;> simp [hne, Ne.symm hne, hi1, hi2]
        simp only [hj, or_true, true_and, hne, ↓reduceIte, herase, hupd]
        by_cases hcond : insert (c s₀) (q.1.1.erase (c j)) = q'.1.1 ∧
            Function.update (Function.update q.1.2 j (q.1.2 j - 1)) s₀
              (Function.update q.1.2 j (q.1.2 j - 1) s₀ + 1) = q'.1.2
        · simp only [hcond, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have hcomm := enSign_erase_comm (insert (c s₀) q.1.1) (fun h ↦ hne (hc h.symm))
            (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj.2)
          rw [Finset.erase_insert hs, herase] at hcomm
          set e1 := enSign (insert (c s₀) q.1.1) (c s₀)
          set e2 := enSign (insert (c s₀) q.1.1) (c j)
          set e3 := enSign q.1.1 (c j)
          set e4 := enSign (insert (c s₀) (q.1.1.erase (c j))) (c s₀)
          have hsgn : e1 * e2 + e3 * e4 = 0 := by
            have hmul := congrArg (· * (e2 * e3)) hcomm
            have ha : e1 * e3 * (e2 * e3) = e1 * e2 := by
              calc e1 * e3 * (e2 * e3) = e1 * e2 * (e3 * e3) := by ring
                _ = e1 * e2 := by rw [enSign_sq, mul_one]
            have hb : -(e2 * e4) * (e2 * e3) = -(e3 * e4) := by
              calc -(e2 * e4) * (e2 * e3) = -(e2 * e2 * (e3 * e4)) := by ring
                _ = -(e3 * e4) := by rw [enSign_sq, one_mul]
            rw [ha, hb] at hmul; linarith
          rw [← hcond.1, ← Int.cast_add, hsgn, Int.cast_zero]
        · simp only [hcond, and_false, ↓reduceIte, add_zero]
      · simp only [hj, ↓reduceIte, add_zero, hne, false_or]
        split_ifs with hcond
        · exact absurd ⟨hcond.1, hcond.2.1⟩ hj
        · rfl
    · intro h; exact absurd (Finset.mem_univ s₀) h

private lemma exact_enDiff_of_submatrix_one {R : Type u} [CommRing R] {r n : ℕ}
    {N : Matrix (Fin r) (Fin n) R} {c : Fin r → Fin n} (hc : Function.Injective c)
    (h1 : ∀ i j : Fin r, N i (c j) = if i = j then 1 else 0) :
    (∀ k : ℕ, Function.Exact (enDiff N (k + 1)) (enDiff N k)) ∧
      (r ≤ n → Function.Injective (enDiff N (n - r))) := by
  have hstep : ∀ (k t : ℕ) (v : ENIndex r n (k + 1) → R),
      enDiff N k v = 0 → (∀ q, t < enDegT c q → v q = 0) →
      ∃ w : ENIndex r n (k + 2) → R, v = enDiffSucc N k w := by
    intro k t; induction t with
    | zero =>
      intro v hv hvan
      cases k with
      | zero =>
        refine ⟨0, funext fun q ↦ ?_⟩; rw [map_zero, Pi.zero_apply]
        by_cases h0 : enDegT c q = 0
        · have hS_of : ∀ p : ENIndex r n 1, enDegT c p = 0 → p.1.1 = Finset.univ.image c :=
            fun p hp ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ by
              by_contra hxS
              have : 0 < enDegT c p := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxS⟩⟩
              omega) (by
                rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
                have := p.2.1; omega)
          have hS : q.1.1 = Finset.univ.image c := hS_of q h0
          have hq_uniq : ∀ p : ENIndex r n 1, enDegT c p = 0 → p = q := fun p hp ↦ by
            have hα : p.1.2 = q.1.2 := funext fun i ↦ by
              have := Finset.single_le_sum (f := p.1.2)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              have := Finset.single_le_sum (f := q.1.2)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              have hp2 : ∑ j, p.1.2 j = 0 := by simpa using p.2.2
              have hq2 : ∑ j, q.1.2 j = 0 := by simpa using q.2.2
              omega
            exact Subtype.ext (Prod.ext ((hS_of p hp).trans hS.symm) hα)
          rw [enDiff_zero, enDiffZero_def, Finset.sum_eq_single q] at hv
          · let eI := q.1.1.orderEmbOfFin (by simpa using q.2.1)
            have hmem : ∀ j, eI j ∈ Finset.univ.image c := fun j ↦
              hS ▸ Finset.orderEmbOfFin_mem q.1.1 _ j
            let τFun : Fin r → Fin r := fun j ↦ (Finset.mem_image.mp (hmem j)).choose
            have hτ : ∀ j, c (τFun j) = eI j := fun j ↦ (Finset.mem_image.mp (hmem j)).choose_spec.2
            let τ : Equiv.Perm (Fin r) := Equiv.ofBijective τFun
              (Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ eI.injective (by
                rw [← hτ j₁, ← hτ j₂, h]))
            have hdet : (N.submatrix id eI).det = (Equiv.Perm.sign τ : R) := by
              rw [show N.submatrix id eI = (1 : Matrix (Fin r) (Fin r) R).submatrix id τ by
                    ext i j; simp [Matrix.submatrix_apply, ← hτ j, h1, Matrix.one_apply, τ],
                ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
                Matrix.det_transpose, Matrix.det_one, mul_one]
            rw [hdet, mul_comm] at hv
            exact (Units.map (Int.castRingHom R).toMonoidHom
              (Equiv.Perm.sign τ)).isUnit.mul_right_eq_zero.mp hv
          · intro p _ hne
            rw [hvan p (Nat.pos_of_ne_zero fun h0' ↦ hne (hq_uniq p h0')), zero_mul]
          · intro h; exact absurd (Finset.mem_univ q) h
        · exact hvan q (Nat.pos_of_ne_zero h0)
      | succ k' =>
        refine ⟨0, funext fun q ↦ ?_⟩
        rw [map_zero, Pi.zero_apply]; exact hvan q (enDegT_pos_of_succ c q)
    | succ t ih =>
      intro v hv hvan
      let S : Finset (ENIndex r n (k + 1)) := Finset.univ.filter fun q ↦ enDegT c q = t + 1
      let w : ENIndex r n (k + 2) → R := ∑ q ∈ S.attach,
        v q.1 • enHomotopyBasis hc k q.1 (by have := (Finset.mem_filter.mp q.2).2; omega)
      have hv' : enDiff N k (v - enDiffSucc N k w) = 0 := by
        rw [map_sub, hv, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun (enDiff_comp_enDiff N k) w
      have hvan' : ∀ q', t < enDegT c q' → (v - enDiffSucc N k w) q' = 0 := fun q' hq' ↦ by
        rw [Pi.sub_apply]
        by_cases hgt : t + 1 < enDegT c q'
        · rw [hvan q' hgt, zero_sub, neg_eq_zero, map_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, enDiffSucc_def]
          have h0 : ∑ p : ENIndex r n (k + 2), enHomotopyBasis hc k q.1 _ p *
              enDiffCoeff N k p q' = 0 := Finset.sum_eq_zero fun p _ ↦ by
            by_cases hp : enHomotopyBasis (R := R) hc k q.1
                (by have := (Finset.mem_filter.mp q.2).2; omega) p = 0
            · rw [hp, zero_mul]
            · have hdp := enHomotopyAt_degT c k q.1 _ p hp
              have hdq := (Finset.mem_filter.mp q.2).2
              rw [enDiffCoeff_degT_le N c p q' (by omega), mul_zero]
          rw [h0, mul_zero]
        · have hdegq' : enDegT c q' = t + 1 := by omega
          rw [map_sum, Finset.sum_apply, sub_eq_zero]
          have hrem : ∑ q ∈ S.attach,
              v q.1 * enHomotopyRem N hc k q.1
                (by have := (Finset.mem_filter.mp q.2).2; omega) q' = 0 := by
            cases k with
            | zero => simp [enHomotopyRem]
            | succ m' =>
              change (∑ q ∈ S.attach, v q.1 * ∑ w' : ENIndex r n (m' + 1),
                if hw' : enDegT c w' = enDegT c q.1 then
                  enDiffCoeff N m' q.1 w' * enHomotopyBasis hc m' w'
                    (hw' ▸ (by have := (Finset.mem_filter.mp q.2).2; omega)) q' else 0) = 0
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun w' _ ↦ ?_
              by_cases hw' : enDegT c w' = t + 1
              · have hvw' : ∑ q : ENIndex r n (m' + 2), v q * enDiffCoeff N m' q w' = 0 :=
                  congrFun hv w'
                have hsub : ∑ q ∈ S, v q * enDiffCoeff N m' q w' =
                    ∑ q : ENIndex r n (m' + 2), v q * enDiffCoeff N m' q w' := by
                  refine Finset.sum_subset (Finset.subset_univ S) fun q _ hqnot ↦ ?_
                  have hneq : enDegT c q ≠ t + 1 := by simpa [S] using hqnot
                  by_cases hgt' : t + 1 < enDegT c q
                  · rw [hvan q hgt', zero_mul]
                  · rw [enDiffCoeff_degT_le N c q w' (by omega), mul_zero]
                have hsplit : ∑ q ∈ S.attach,
                    v q.1 * (if hw'' : enDegT c w' = enDegT c q.1 then
                      enDiffCoeff N m' q.1 w' * enHomotopyBasis hc m' w'
                        (hw'' ▸ (by have := (Finset.mem_filter.mp q.2).2; omega)) q' else 0) =
                    (∑ q ∈ S, v q * enDiffCoeff N m' q w') *
                      enHomotopyBasis hc m' w' (by omega) q' := by
                  rw [Finset.sum_mul, ← Finset.sum_attach S]
                  refine Finset.sum_congr rfl fun q _ ↦ ?_
                  have hdq : enDegT c q.1 = t + 1 := (Finset.mem_filter.mp q.2).2
                  have hwq : enDegT c w' = enDegT c q.1 := hw'.trans hdq.symm
                  simp only [hwq, ↓reduceDIte, mul_assoc]
                rw [hsplit, hsub, hvw', zero_mul]
              · refine Finset.sum_eq_zero fun q _ ↦ ?_
                have hdq : enDegT c q.1 = t + 1 := (Finset.mem_filter.mp q.2).2
                have hne' : ¬ enDegT c w' = enDegT c q.1 := by omega
                simp only [hne', ↓reduceDIte, mul_zero]
          have hsum_eq : ∑ q ∈ S.attach,
              (enDiffSucc N k (v q.1 • enHomotopyBasis hc k q.1
                (by have := (Finset.mem_filter.mp q.2).2; omega))) q' =
              ∑ q ∈ S.attach, v q.1 * (if q' = q.1 then 1 else 0) := by
            calc ∑ q ∈ S.attach, (enDiffSucc N k (v q.1 • enHomotopyBasis hc k q.1
                    (by have := (Finset.mem_filter.mp q.2).2; omega))) q'
                = (∑ q ∈ S.attach, (enDiffSucc N k (v q.1 • enHomotopyBasis hc k q.1
                    (by have := (Finset.mem_filter.mp q.2).2; omega))) q') +
                  (∑ q ∈ S.attach, v q.1 * enHomotopyRem N hc k q.1
                    (by have := (Finset.mem_filter.mp q.2).2; omega) q') := by rw [hrem, add_zero]
              _ = _ := by
                rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
                have hdq : enDegT c q.1 = t + 1 := (Finset.mem_filter.mp q.2).2
                rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_add,
                  enHomotopy_contracting hc h1 k q.1 _ q' (hdegq'.trans hdq.symm)]
          rw [hsum_eq]; symm
          rw [Finset.sum_eq_single ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdegq'⟩⟩]
          · simp
          · intro q _ hne; simp [show q' ≠ q.1 from fun h ↦ hne (Subtype.ext h.symm)]
          · intro h; exact absurd (Finset.mem_attach _ _) h
      obtain ⟨w₂, hw₂⟩ := ih (v - enDiffSucc N k w) hv' hvan'
      exact ⟨w + w₂, by rw [map_add, ← hw₂, add_sub_cancel]⟩
  refine ⟨fun k y ↦ ⟨fun hy ↦ ?_,
      fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff N k) w⟩,
    fun hrn ↦ LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_)⟩
  · obtain ⟨w, rfl⟩ := hstep k (n - r) y hy (fun q hq ↦ absurd (enDegT_le hc q) (by omega))
    exact ⟨w, rfl⟩
  · obtain ⟨w, rfl⟩ := hstep (n - r) (n - r) v hv (fun q hq ↦ absurd (enDegT_le hc q) (by omega))
    have hEmpty : IsEmpty (ENIndex r n (n - r + 2)) := ⟨fun p ↦ by
      have hle := Finset.card_le_univ p.1.1
      rw [Fintype.card_fin] at hle; have := p.2.1; omega⟩
    rw [show w = 0 from funext fun p ↦ (hEmpty.false p).elim, map_zero]

/-- **Unit-minor exactness of the Eagon–Northcott complex.** Over any commutative ring `R`, if some
`r × r` submatrix `M.submatrix id c` has unit determinant in `R`, then `E_•(M)` is exact at every
positive degree `k + 1` (and when `r ≤ n`, the top differential `d_{n-r}` is injective). -/
theorem exact_enDiff_of_isUnit_det_submatrix {R : Type u} [CommRing R] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) R) (c : Fin r → Fin n)
    (hu : IsUnit (M.submatrix id c).det) :
    (∀ k : ℕ, Function.Exact (enDiff M (k + 1)) (enDiff M k)) ∧
      (r ≤ n → Function.Injective (enDiff M (n - r))) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have hsub : ∀ k, Subsingleton (ENModule R r n k) := fun k ↦ by cases k <;> infer_instance
    exact ⟨fun k y ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ (hsub k).elim _ _⟩,
      fun _ x y _ ↦ (hsub (n - r + 1)).elim x y⟩
  have hcinj : Function.Injective c := by
    by_contra hnot
    obtain ⟨j₁, j₂, heq, hne⟩ := Function.not_injective_iff.mp hnot
    have h0 : (M.submatrix id c).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun _ ↦ by simp [heq])
    rw [h0] at hu; exact not_isUnit_zero hu
  obtain ⟨u, hu'⟩ := hu
  let A : Matrix (Fin r) (Fin r) R := M.submatrix id c
  let U : Matrix (Fin r) (Fin r) R := (u⁻¹ : Rˣ).1 • A.adjugate
  have hAdet : A.det = u := hu'.symm
  have hUA : U * A = 1 := by
    simp only [U, Matrix.smul_mul, Matrix.adjugate_mul, hAdet, smul_smul, Units.inv_mul, one_smul]
  have hAU : A * U = 1 := by
    simp only [U, Matrix.mul_smul, Matrix.mul_adjugate, hAdet, smul_smul, Units.inv_mul, one_smul]
  let N : Matrix (Fin r) (Fin n) R := U * M
  have hN1 : ∀ i j : Fin r, N i (c j) = if i = j then 1 else 0 := fun i j ↦ by
    have hsub : N.submatrix id c = 1 := by
      rw [← hUA]; ext i' j'; simp [N, A, Matrix.mul_apply]
    simpa [Matrix.one_apply] using congrFun (congrFun hsub i) j
  obtain ⟨hexN, hinjN⟩ := exact_enDiff_of_submatrix_one (N := N) hcinj hN1
  have hact_inv' : ∀ (k : ℕ) (v : ENIndex r n (k + 1) → R), enGLAct U k (enGLAct A k v) = v :=
    fun k v ↦ LinearMap.congr_fun
      ((enGLAct_comp (n := n) A U k).trans (by rw [hAU, enGLAct_one])) v
  have hUM : ∀ k v, enGLAct U k (enDiffSucc N k v) = enDiffSucc M k (enGLAct U (k + 1) v) :=
    fun k v ↦ LinearMap.congr_fun (enGLAct_comm U M k) v
  have hM_eq : A * N = M := by rw [← Matrix.mul_assoc, hAU, Matrix.one_mul]
  have hAN : ∀ k v, enGLAct A k (enDiffSucc M k v) = enDiffSucc N k (enGLAct A (k + 1) v) :=
    fun k v ↦ by simpa [hM_eq] using LinearMap.congr_fun (enGLAct_comm A N k) v
  refine ⟨fun k y ↦ ⟨fun hy ↦ ?_,
      fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (enDiff_comp_enDiff M k) w⟩,
    fun hrn ↦ ?_⟩
  · cases k with
    | zero =>
      rw [enDiff_zero] at hy
      obtain ⟨w, hw⟩ := (hexN 0 y).mp (by rw [enDiff_zero, enDiffZero_mul_left, hy, mul_zero])
      rw [enDiff_succ] at hw
      have h0 : enGLAct U 0 y = y := by
        have hpol : ∀ α β : Fin r → ℕ, ∑ i, β i = 0 →
            enGLCoeff U α β = if α = β then 1 else 0 := fun α β hβ ↦ by
          have hβ0 : β = 0 := funext fun i ↦ by
            have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            change β i = 0; omega
          subst hβ0
          have hfs0 : Finsupp.equivFunOnFinite.symm (0 : Fin r → ℕ) = 0 := by ext i; simp
          have hiff : (0 : Fin r →₀ ℕ) = Finsupp.equivFunOnFinite.symm α ↔ α = 0 :=
            ⟨fun h ↦ funext fun i ↦ by simpa using (DFunLike.congr_fun h i).symm,
             fun h ↦ by subst h; exact hfs0.symm⟩
          rw [enGLCoeff, hfs0, MvPolynomial.monomial_zero',
            show MvPolynomial.C (1 : R) = 1 from map_one _, map_one, MvPolynomial.coeff_one]
          simp [hiff]
        ext q
        change (∑ p : ENIndex r n 1,
          if p.1.1 = q.1.1 then y p * enGLCoeff U p.1.2 q.1.2 else 0) = y q
        rw [Finset.sum_eq_single q]
        · simp [hpol _ _ (by simpa using q.2.2)]
        · intro p _ hne; split_ifs with hI
          · rw [hpol _ _ (by simpa using q.2.2)]
            split_ifs with hα
            · exact absurd (Subtype.ext (Prod.ext hI hα)) hne
            · rw [mul_zero]
          · rfl
        · intro h; exact absurd (Finset.mem_univ q) h
      exact ⟨enGLAct U 1 w, by rw [enDiff_succ, ← hUM 0 w, hw, h0]⟩
    | succ k' =>
      rw [enDiff_succ] at hy
      obtain ⟨w, hw⟩ := (hexN (k' + 1) (enGLAct A (k' + 1) y)).mp
        (by rw [enDiff_succ, ← hAN k' y, hy, map_zero])
      rw [enDiff_succ] at hw
      exact ⟨enGLAct U (k' + 2) w, by rw [enDiff_succ, ← hUM (k' + 1) w, hw, hact_inv']⟩
  · have hinj_eq : ∀ d, n - r = d → Function.Injective (enDiff N d) →
        Function.Injective (enDiff M d) := by
      intro d _ hinjN'
      cases d with
      | zero =>
        intro x y hxy; rw [enDiff_zero] at hxy
        exact hinjN' (by rw [enDiff_zero, enDiffZero_mul_left, enDiffZero_mul_left, hxy])
      | succ k' =>
        intro x y hxy; rw [enDiff_succ] at hxy
        have hxy' : enDiff N (k' + 1) (enGLAct A (k' + 1) x) =
            enDiff N (k' + 1) (enGLAct A (k' + 1) y) := by
          rw [enDiff_succ, ← hAN k' x, ← hAN k' y, hxy]
        have heq := hinjN' hxy'
        rw [← hact_inv' (k' + 1) x, ← hact_inv' (k' + 1) y, heq]
    exact hinj_eq (n - r) rfl (hinjN hrn)

end ENComplex

end Matrix
