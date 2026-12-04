module

public import PaperLib.Computability.ProbabilisticPolynomial.SchonhageMatrixMul

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Crosstalk Subset Packing, Fast Rectangular Matrix Multiplication, and Batch Evaluation

This module completes the fast rectangular matrix multiplication circuit over
$\mathbb{Z}/2\mathbb{Z}$ and establishes combinatorial-rectangle batch polynomial evaluation:

- Zero-crosstalk subset packing (`supp3`, `packLeft`, `packRight`, `packOut`,
  `schonTargetKernel_prod_packOut_eq_one_iff`) embedding
  $(\lfloor \sqrt{\binom{s}{t_0}} \rfloor \cdot 3^{s - t_0}) \times 4^{t_0} \times
  (\lfloor \sqrt{\binom{s}{t_0}} \rfloor \cdot 3^{s - t_0})$ matrix multiplication over
  $\mathbb{Z}/2\mathbb{Z}$ into `schonTensorCircuit s` with zero extra De Morgan gates
  (`schonBlockMatMulCircuit`).
- Unimodal binomial maximization at $t_0 = \lfloor (s + 1) / 10 \rfloor$ (`binom_nine_pow_le_t0`,
  `ten_pow_le_succ_mul_t0`) and $4$-chunk inner tiling (`fastRectMatMulCircuit`,
  `hasMultiCircuitSize_rectMatMul`) multiplying any $n \times m$ and $m \times n$ matrices over
  $\mathbb{Z}/2\mathbb{Z}$ ($m^{10} \le n$) in
  $O((n + 1)^2 (\lfloor \log_2(n + 2) \rfloor + 3)^6)$ De Morgan gates.
- Combinatorial-rectangle batch polynomial evaluation: ring-level factorization
  (`rectEvalLeftMatrix`, `rectEvalRightMatrix`, `rectEvalMatrix_mul_apply`), variable-coefficient
  De Morgan circuit (`varPolyRectEvalCircuit`), and fixed sparse-polynomial De Morgan circuit
  (`fixedPolyRectEvalCircuit`).

## Main declarations

- `Computability.supp3`, `Computability.packLeft`, `Computability.packRight`,
  `Computability.packOut`, `Computability.schonTargetKernel_prod_packOut_eq_one_iff`,
  `Computability.schonBlockMatMulCircuit`.
- `Computability.binom_nine_pow_le_t0`, `Computability.ten_pow_le_succ_mul_t0`,
  `Computability.fastRectMatMulCircuit`, `Computability.size_fastRectMatMulCircuit_le`,
  `Computability.eval_fastRectMatMulCircuit`, `Computability.hasMultiCircuitSize_rectMatMul`.
- `Computability.rectEvalLeftMatrix`, `Computability.rectEvalRightMatrix`,
  `Computability.rectEvalMatrix_mul_apply`, `Computability.varPolyRectEvalCircuit`,
  `Computability.fixedPolyRectEvalCircuit`.
-/

@[expose] public section

open scoped BigOperators

namespace Computability

/-! ### Zero-Crosstalk Subset Packing into `schonTensorCircuit` -/

/-- Support subset of coordinates where $\alpha : \mathrm{Fin}\, s \to \mathrm{Fin}\, 7$ takes
inner-product values $\{3, 4, 5, 6\}$. -/
def supp3 {s : ℕ} (α : Fin s → Fin 7) : Finset (Fin s) :=
  Finset.univ.filter fun i ↦ 3 ≤ (α i).val

/-- Packs outer-product digits `p_fn : (univ \ S) → Fin 3` and inner-product digits
`k_fn : S → Fin 4` into a left tensor index `Fin s → Fin 7` with `supp3 = S`. -/
def packLeft {s : ℕ} (S : Finset (Fin s))
    (p_fn : (Finset.univ \ S : Finset (Fin s)) → Fin 3)
    (k_fn : S → Fin 4) (i : Fin s) : Fin 7 :=
  if hi : i ∈ S then ⟨3 + (k_fn ⟨i, hi⟩).val, by have := (k_fn ⟨i, hi⟩).isLt; omega⟩
  else
    let hm : i ∈ (Finset.univ \ S : Finset (Fin s)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    ⟨(p_fn ⟨i, hm⟩).val, by have := (p_fn ⟨i, hm⟩).isLt; omega⟩

/-- Packs outer-product digits `q_fn : (univ \ S) → Fin 3` and inner-product digits
`k_fn : S → Fin 4` into a right tensor index `Fin s → Fin 7` with `supp3 = S`. -/
def packRight {s : ℕ} (S : Finset (Fin s))
    (q_fn : (Finset.univ \ S : Finset (Fin s)) → Fin 3)
    (k_fn : S → Fin 4) (i : Fin s) : Fin 7 :=
  if hi : i ∈ S then ⟨3 + (k_fn ⟨i, hi⟩).val, by have := (k_fn ⟨i, hi⟩).isLt; omega⟩
  else
    let hm : i ∈ (Finset.univ \ S : Finset (Fin s)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    ⟨(q_fn ⟨i, hm⟩).val, by have := (q_fn ⟨i, hm⟩).isLt; omega⟩

/-- Packs outer-product row/column digit pairs `(p_fn, q_fn)` outside $S$ and slot $9$ on $S$ into
an output tensor index `Fin s → Fin 10`. -/
def packOut {s : ℕ} (S : Finset (Fin s))
    (p_fn q_fn : (Finset.univ \ S : Finset (Fin s)) → Fin 3) (i : Fin s) : Fin 10 :=
  if hi : i ∈ S then ⟨9, by omega⟩
  else
    let hm : i ∈ (Finset.univ \ S : Finset (Fin s)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    ⟨3 * (p_fn ⟨i, hm⟩).val + (q_fn ⟨i, hm⟩).val, by
      have hp := (p_fn ⟨i, hm⟩).isLt
      have hq := (q_fn ⟨i, hm⟩).isLt
      omega⟩

/-- `supp3 (packLeft S p_fn k_fn) = S`. -/
@[simp] lemma supp3_packLeft {s : ℕ} (S : Finset (Fin s))
    (p_fn : (Finset.univ \ S : Finset (Fin s)) → Fin 3) (k_fn : S → Fin 4) :
    supp3 (packLeft S p_fn k_fn) = S := by
  ext i
  simp only [supp3, Finset.mem_filter, Finset.mem_univ, true_and, packLeft]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    exact iff_false_intro
      (not_le_of_gt (p_fn ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).isLt)

/-- `supp3 (packRight S q_fn k_fn) = S`. -/
@[simp] lemma supp3_packRight {s : ℕ} (S : Finset (Fin s))
    (q_fn : (Finset.univ \ S : Finset (Fin s)) → Fin 3) (k_fn : S → Fin 4) :
    supp3 (packRight S q_fn k_fn) = S :=
  supp3_packLeft S q_fn k_fn

/-- Injectivity of `k_fn ↦ packLeft S p_fn k_fn`. -/
lemma packLeft_injective_k {s : ℕ} (S : Finset (Fin s))
    (p_fn : (Finset.univ \ S : Finset (Fin s)) → Fin 3) :
    Function.Injective (packLeft S p_fn) := by
  intro k₁ k₂ heq
  ext ⟨i, hi⟩
  have hi_eq := congrFun heq i
  simp only [packLeft, hi, ↓reduceDIte, Fin.mk.injEq] at hi_eq
  omega

/-- Zero-crosstalk characterization: the $s$-fold kernel product at `packOut S p_fn q_fn` equals $1$
in $\mathbb{Z}/2\mathbb{Z}$ if and only if $(\alpha, \beta)$ is a matched inner-product pair
`(packLeft S p_fn k_fn, packRight S q_fn k_fn)` for some `k_fn : S → Fin 4`. -/
lemma schonTargetKernel_prod_packOut_eq_one_iff {s : ℕ} (S : Finset (Fin s))
    (p_fn q_fn : (Finset.univ \ S : Finset (Fin s)) → Fin 3)
    (α β : Fin s → Fin 7) :
    (∏ i : Fin s, (schonTargetKernel (α i) (β i) (packOut S p_fn q_fn i) : ZMod 2)) = 1 ↔
      ∃ k_fn : S → Fin 4, α = packLeft S p_fn k_fn ∧ β = packRight S q_fn k_fn := by
  have hfactor : ∀ i : Fin s,
      (schonTargetKernel (α i) (β i) (packOut S p_fn q_fn i) : ZMod 2) = 1 ↔
        (if hi : i ∈ S then 3 ≤ (α i).val ∧ (α i).val = (β i).val
         else
           let hm : i ∈ (Finset.univ \ S : Finset (Fin s)) :=
             Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
           (α i).val = (p_fn ⟨i, hm⟩).val ∧ (β i).val = (q_fn ⟨i, hm⟩).val) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [packOut, hi, ↓reduceDIte, schonTargetKernel_def, show ¬ (9 : ℕ) < 9 by omega,
        ↓reduceIte]
      by_cases hc : 3 ≤ (α i).val ∧ (α i).val = (β i).val <;> simp [hc]
    · simp only [packOut, hi, ↓reduceDIte, schonTargetKernel_def]
      let hm : i ∈ (Finset.univ \ S : Finset (Fin s)) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have hp := (p_fn ⟨i, hm⟩).isLt
      have hq := (q_fn ⟨i, hm⟩).isLt
      have hlt9 : 3 * (p_fn ⟨i, hm⟩).val + (q_fn ⟨i, hm⟩).val < 9 := by omega
      have hdiv : (3 * (p_fn ⟨i, hm⟩).val + (q_fn ⟨i, hm⟩).val) / 3 = (p_fn ⟨i, hm⟩).val := by
        omega
      have hmod : (3 * (p_fn ⟨i, hm⟩).val + (q_fn ⟨i, hm⟩).val) % 3 = (q_fn ⟨i, hm⟩).val := by
        omega
      simp only [hlt9, ↓reduceIte, hdiv, hmod]
      by_cases hc : (α i).val = (p_fn ⟨i, hm⟩).val ∧ (β i).val = (q_fn ⟨i, hm⟩).val <;> simp [hc]
  have hall_one : (∏ i : Fin s,
      (schonTargetKernel (α i) (β i) (packOut S p_fn q_fn i) : ZMod 2)) = 1 ↔
      ∀ i : Fin s, (schonTargetKernel (α i) (β i) (packOut S p_fn q_fn i) : ZMod 2) = 1 := by
    constructor
    · intro hprod i
      by_contra hne
      have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by
        intro z h; fin_cases z
        · rfl
        · exact False.elim (h rfl)
      have hzero : (∏ j : Fin s,
          (schonTargetKernel (α j) (β j) (packOut S p_fn q_fn j) : ZMod 2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (hz (schonTargetKernel (α i) (β i) (packOut S p_fn q_fn i) : ZMod 2) hne)
      rw [hprod] at hzero
      exact one_ne_zero hzero
    · exact fun hall ↦ Finset.prod_eq_one fun i _ ↦ hall i
  rw [hall_one]
  constructor
  · intro hall
    have hcond := fun i ↦ (hfactor i).mp (hall i)
    let k_fn : S → Fin 4 := fun ⟨i, hi⟩ ↦
      ⟨(α i).val - 3, Nat.sub_lt_left_of_lt_add
        (by have h := hcond i; simp only [hi, ↓reduceDIte] at h; omega) (α i).isLt⟩
    refine ⟨k_fn, ?_, ?_⟩
    · ext i
      have h := hcond i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte] at h
        simp only [packLeft, hi, ↓reduceDIte, k_fn]; omega
      · simp only [hi, ↓reduceDIte] at h
        simp only [packLeft, hi, ↓reduceDIte, h.1]
    · ext i
      have h := hcond i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceDIte] at h
        simp only [packRight, hi, ↓reduceDIte, k_fn]; omega
      · simp only [hi, ↓reduceDIte] at h
        simp only [packRight, hi, ↓reduceDIte, h.2]
  · rintro ⟨k_fn, rfl, rfl⟩ i
    rw [hfactor i]
    by_cases hi : i ∈ S <;> simp [packLeft, packRight, hi]

/-- Extracts outer-product digits `(univ \ supp3 α) → Fin 3` from `α : Fin s → Fin 7`. -/
def unpackOuter {s : ℕ} (α : Fin s → Fin 7) :
    (Finset.univ \ supp3 α : Finset (Fin s)) → Fin 3 := fun ⟨i, hi⟩ ↦
  ⟨(α i).val, by
    have hnot : i ∉ supp3 α := (Finset.mem_sdiff.mp hi).2
    simp only [supp3, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    exact hnot⟩

/-- Extracts inner-product digits `supp3 α → Fin 4` from `α : Fin s → Fin 7`. -/
def unpackInner {s : ℕ} (α : Fin s → Fin 7) : supp3 α → Fin 4 := fun ⟨i, hi⟩ ↦
  ⟨(α i).val - 3,
    Nat.sub_lt_left_of_lt_add (Finset.mem_filter.mp hi).2 (α i).isLt⟩

/-- Injective assignment of $t_0$-element subsets of `Fin s` to block pairs
`Fin (Nat.sqrt (s.choose t₀)) × Fin (Nat.sqrt (s.choose t₀))`. -/
noncomputable def schonBlockSubOfPair (s t₀ : ℕ) :
    Fin (Nat.sqrt (s.choose t₀)) × Fin (Nat.sqrt (s.choose t₀)) → Finset (Fin s) :=
  let PowT := (Finset.univ : Finset (Fin s)).powersetCard t₀
  have hr_sq : Nat.sqrt (s.choose t₀) * Nat.sqrt (s.choose t₀) ≤ Fintype.card PowT := by
    calc Nat.sqrt (s.choose t₀) * Nat.sqrt (s.choose t₀) ≤ s.choose t₀ := Nat.sqrt_le _
      _ = Fintype.card PowT := by simp [PowT]
  fun uv ↦ ((Fintype.equivFin PowT).symm ((finProdFinEquiv uv).castLE hr_sq)).1

/-- `schonBlockSubOfPair s t₀` is injective. -/
lemma injective_schonBlockSubOfPair (s t₀ : ℕ) :
    Function.Injective (schonBlockSubOfPair s t₀) := by
  intro uv₁ uv₂ h
  dsimp only [schonBlockSubOfPair] at h
  have hsub := Subtype.ext h
  exact finProdFinEquiv.injective
    (Fin.castLE_injective _ ((Fintype.equivFin _).symm.injective hsub))

/-- Every subset assigned by `schonBlockSubOfPair s t₀` has cardinality $t_0$. -/
lemma card_schonBlockSubOfPair (s t₀ : ℕ)
    (uv : Fin (Nat.sqrt (s.choose t₀)) × Fin (Nat.sqrt (s.choose t₀))) :
    (schonBlockSubOfPair s t₀ uv).card = t₀ := by
  dsimp only [schonBlockSubOfPair]
  let PowT := (Finset.univ : Finset (Fin s)).powersetCard t₀
  have hr_sq : Nat.sqrt (s.choose t₀) * Nat.sqrt (s.choose t₀) ≤ Fintype.card PowT := by
    calc Nat.sqrt (s.choose t₀) * Nat.sqrt (s.choose t₀) ≤ s.choose t₀ := Nat.sqrt_le _
      _ = Fintype.card PowT := by simp [PowT]
  exact (Finset.mem_powersetCard.mp
    ((Fintype.equivFin PowT).symm ((finProdFinEquiv uv).castLE hr_sq)).2).2

/-- Canonical outer-index equivalence `((univ \ S) → Fin 3) ≃ Fin (3 ^ (s - t₀))`. -/
noncomputable def schonOuterEquiv {s t₀ : ℕ} (S : Finset (Fin s)) (hS : S.card = t₀) :
    ((Finset.univ \ S : Finset (Fin s)) → Fin 3) ≃ Fin (3 ^ (s - t₀)) :=
  Fintype.equivOfCardEq (by simp [hS])

/-- Canonical inner-index equivalence `(S → Fin 4) ≃ Fin (4 ^ t₀)`. -/
noncomputable def schonInnerEquiv {s t₀ : ℕ} (S : Finset (Fin s)) (hS : S.card = t₀) :
    (S → Fin 4) ≃ Fin (4 ^ t₀) :=
  Fintype.equivOfCardEq (by simp [hS])

/-- Zero-gate input wiring circuit packing `A` and `B` into `Fin s → Fin 7`. -/
noncomputable def schonBlockInputCircuit (s t₀ : ℕ) :
    let N_side := Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)
    let Q_in := 4 ^ t₀
    BooleanCircuit.MultiCircuit
      ((Fin N_side × Fin Q_in) ⊕ (Fin Q_in × Fin N_side))
      ((Fin s → Fin 7) ⊕ (Fin s → Fin 7)) :=
  BooleanCircuit.MultiCircuit.ofWireMap (Sum.elim
    (fun α ↦
      if hex : ∃ uv, schonBlockSubOfPair s t₀ uv = supp3 α then
        let uv := Classical.choose hex
        let hScard : (supp3 α).card = t₀ := by
          rw [← Classical.choose_spec hex]; exact card_schonBlockSubOfPair s t₀ uv
        .input (Sum.inl
          (finProdFinEquiv (uv.1, schonOuterEquiv (supp3 α) hScard (unpackOuter α)),
           schonInnerEquiv (supp3 α) hScard (unpackInner α)))
      else .const false)
    (fun β ↦
      if hex : ∃ uv, schonBlockSubOfPair s t₀ uv = supp3 β then
        let uv := Classical.choose hex
        let hScard : (supp3 β).card = t₀ := by
          rw [← Classical.choose_spec hex]; exact card_schonBlockSubOfPair s t₀ uv
        .input (Sum.inr
          (schonInnerEquiv (supp3 β) hScard (unpackInner β),
           finProdFinEquiv (uv.2, schonOuterEquiv (supp3 β) hScard (unpackOuter β))))
      else .const false))

/-- Multi-output De Morgan circuit multiplying any
$(\lfloor \sqrt{\binom{s}{t_0}} \rfloor \cdot 3^{s - t_0}) \times 4^{t_0}$ and
$4^{t_0} \times (\lfloor \sqrt{\binom{s}{t_0}} \rfloor \cdot 3^{s - t_0})$ Boolean matrices over
$\mathbb{Z}/2\mathbb{Z}$ via zero-gate subset packing into `schonTensorCircuit s`. -/
noncomputable def schonBlockMatMulCircuit (s t₀ : ℕ) :
    let N_side := Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)
    let Q_in := 4 ^ t₀
    BooleanCircuit.MultiCircuit
      ((Fin N_side × Fin Q_in) ⊕ (Fin Q_in × Fin N_side))
      (Fin N_side × Fin N_side) :=
  ((schonBlockInputCircuit s t₀).comp (schonTensorCircuit s)).mapOutput fun rc ↦
    let up := finProdFinEquiv.symm rc.1
    let vq := finProdFinEquiv.symm rc.2
    let S := schonBlockSubOfPair s t₀ (up.1, vq.1)
    let hScard := card_schonBlockSubOfPair s t₀ (up.1, vq.1)
    packOut S ((schonOuterEquiv S hScard).symm up.2) ((schonOuterEquiv S hScard).symm vq.2)

/-- `schonBlockMatMulCircuit s t₀` has the exact same gate size as `schonTensorCircuit s`. -/
@[simp] lemma size_schonBlockMatMulCircuit (s t₀ : ℕ) :
    (schonBlockMatMulCircuit s t₀).size = (schonTensorCircuit s).size := by
  simp only [schonBlockMatMulCircuit, schonBlockInputCircuit,
    BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofWireMap, zero_add]

/-- `schonBlockMatMulCircuit s t₀` computes the exact Boolean matrix product over
$\mathbb{Z}/2\mathbb{Z}$. -/
lemma eval_schonBlockMatMulCircuit (s t₀ : ℕ)
    (A : Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)) × Fin (4 ^ t₀) → Bool)
    (B : Fin (4 ^ t₀) × Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)) → Bool)
    (rc : Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)) ×
          Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀))) :
    (schonBlockMatMulCircuit s t₀).eval (Sum.elim A B) rc =
      zmod2ToBool (∑ k : Fin (4 ^ t₀),
        boolBit (ZMod 2) (A (rc.1, k)) * boolBit (ZMod 2) (B (k, rc.2))) := by
  classical
  simp only [schonBlockMatMulCircuit, BooleanCircuit.MultiCircuit.eval_mapOutput,
    BooleanCircuit.MultiCircuit.eval_comp]
  let up := finProdFinEquiv.symm rc.1
  let vq := finProdFinEquiv.symm rc.2
  let S := schonBlockSubOfPair s t₀ (up.1, vq.1)
  let hScard := card_schonBlockSubOfPair s t₀ (up.1, vq.1)
  let p_fn := (schonOuterEquiv S hScard).symm up.2
  let q_fn := (schonOuterEquiv S hScard).symm vq.2
  let w_in := (schonBlockInputCircuit s t₀).eval (Sum.elim A B)
  let X₀ : (Fin s → Fin 7) → Bool := fun α ↦ w_in (Sum.inl α)
  let Y₀ : (Fin s → Fin 7) → Bool := fun β ↦ w_in (Sum.inr β)
  have hw_eq : w_in = Sum.elim X₀ Y₀ := by ext z; cases z <;> rfl
  have hXY : ∀ k_fn : S → Fin 4,
      X₀ (packLeft S p_fn k_fn) = A (rc.1, schonInnerEquiv S hScard k_fn) ∧
      Y₀ (packRight S q_fn k_fn) = B (schonInnerEquiv S hScard k_fn, rc.2) := by
    intro k_fn
    constructor
    · dsimp only [X₀, w_in, schonBlockInputCircuit]
      rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
      dsimp only [Sum.elim_inl]
      have hsupp : supp3 (packLeft S p_fn k_fn) = S := supp3_packLeft S p_fn k_fn
      have hex : ∃ uv, schonBlockSubOfPair s t₀ uv = supp3 (packLeft S p_fn k_fn) :=
        ⟨(up.1, vq.1), hsupp.symm⟩
      simp only [hex, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input, Sum.elim_inl]
      have huv : Classical.choose hex = (up.1, vq.1) :=
        injective_schonBlockSubOfPair s t₀ ((Classical.choose_spec hex).trans hsupp)
      congr 1; apply Prod.ext
      · generalize_proofs hsc
        have hp_unp :
            schonOuterEquiv (supp3 (packLeft S p_fn k_fn)) hsc
              (unpackOuter (packLeft S p_fn k_fn)) = up.2 := by
          have hcast : ∀ (S' : Finset (Fin s)) (_heqS : S' = S) (hsc' : S'.card = t₀)
              (f : (Finset.univ \ S' : Finset (Fin s)) → Fin 3),
              (∀ i (hi₁ : i ∈ Finset.univ \ S') (hi₂ : i ∈ Finset.univ \ S),
                f ⟨i, hi₁⟩ = p_fn ⟨i, hi₂⟩) →
              schonOuterEquiv S' hsc' f = up.2 := by
            rintro _ rfl hsc' f hf
            have hfeq : f = p_fn := funext fun ⟨i, hi⟩ ↦ hf i hi hi
            rw [hfeq]
            exact Equiv.apply_symm_apply _ up.2
          exact hcast _ hsupp hsc _ fun i hi₁ hi₂ ↦ by
            have hnot : i ∉ S := (Finset.mem_sdiff.mp hi₂).2
            simp [unpackOuter, packLeft, hnot]
        rw [hp_unp, huv]
        exact finProdFinEquiv.apply_symm_apply rc.1
      · generalize_proofs hsc
        have hcast : ∀ (S' : Finset (Fin s)) (_heqS : S' = S) (hsc' : S'.card = t₀)
            (g : S' → Fin 4),
            (∀ i (hi₁ : i ∈ S') (hi₂ : i ∈ S), g ⟨i, hi₁⟩ = k_fn ⟨i, hi₂⟩) →
            schonInnerEquiv S' hsc' g = schonInnerEquiv S hScard k_fn := by
          rintro _ rfl hsc' g hg
          have hgeq : g = k_fn := funext fun ⟨i, hi⟩ ↦ hg i hi hi
          rw [hgeq]
        exact hcast _ hsupp hsc _ fun i hi₁ hi₂ ↦ by simp [unpackInner, packLeft, hi₂]
    · dsimp only [Y₀, w_in, schonBlockInputCircuit]
      rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
      dsimp only [Sum.elim_inr]
      have hsupp : supp3 (packRight S q_fn k_fn) = S := supp3_packRight S q_fn k_fn
      have hex : ∃ uv, schonBlockSubOfPair s t₀ uv = supp3 (packRight S q_fn k_fn) :=
        ⟨(up.1, vq.1), hsupp.symm⟩
      simp only [hex, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input, Sum.elim_inr]
      have huv : Classical.choose hex = (up.1, vq.1) :=
        injective_schonBlockSubOfPair s t₀ ((Classical.choose_spec hex).trans hsupp)
      congr 1; apply Prod.ext
      · generalize_proofs hsc
        have hcast : ∀ (S' : Finset (Fin s)) (_heqS : S' = S) (hsc' : S'.card = t₀)
            (g : S' → Fin 4),
            (∀ i (hi₁ : i ∈ S') (hi₂ : i ∈ S), g ⟨i, hi₁⟩ = k_fn ⟨i, hi₂⟩) →
            schonInnerEquiv S' hsc' g = schonInnerEquiv S hScard k_fn := by
          rintro _ rfl hsc' g hg
          have hgeq : g = k_fn := funext fun ⟨i, hi⟩ ↦ hg i hi hi
          rw [hgeq]
        exact hcast _ hsupp hsc _ fun i hi₁ hi₂ ↦ by simp [unpackInner, packRight, hi₂]
      · generalize_proofs hsc
        have hq_unp :
            schonOuterEquiv (supp3 (packRight S q_fn k_fn)) hsc
              (unpackOuter (packRight S q_fn k_fn)) = vq.2 := by
          have hcast : ∀ (S' : Finset (Fin s)) (_heqS : S' = S) (hsc' : S'.card = t₀)
              (f : (Finset.univ \ S' : Finset (Fin s)) → Fin 3),
              (∀ i (hi₁ : i ∈ Finset.univ \ S') (hi₂ : i ∈ Finset.univ \ S),
                f ⟨i, hi₁⟩ = q_fn ⟨i, hi₂⟩) →
              schonOuterEquiv S' hsc' f = vq.2 := by
            rintro _ rfl hsc' f hf
            have hfeq : f = q_fn := funext fun ⟨i, hi⟩ ↦ hf i hi hi
            rw [hfeq]
            exact Equiv.apply_symm_apply _ vq.2
          exact hcast _ hsupp hsc _ fun i hi₁ hi₂ ↦ by
            have hnot : i ∉ S := (Finset.mem_sdiff.mp hi₂).2
            simp [unpackOuter, packRight, hnot]
        rw [hq_unp, huv]
        exact finProdFinEquiv.apply_symm_apply rc.2
  change (schonTensorCircuit s).eval w_in (packOut S p_fn q_fn) = _
  rw [hw_eq, eval_schonTensorCircuit]
  congr 1
  rw [← Fintype.sum_prod_type']
  let pairEmb : (S → Fin 4) ↪ (Fin s → Fin 7) × (Fin s → Fin 7) :=
    ⟨fun k_fn ↦ (packLeft S p_fn k_fn, packRight S q_fn k_fn),
     fun k₁ k₂ h ↦ packLeft_injective_k S p_fn (congrArg Prod.fst h)⟩
  have hzero_outside : ∀ ab : (Fin s → Fin 7) × (Fin s → Fin 7),
      ab ∉ Finset.univ.map pairEmb →
        (∏ i : Fin s, (schonTargetKernel (ab.1 i) (ab.2 i) (packOut S p_fn q_fn i) : ZMod 2)) *
          boolBit (ZMod 2) (X₀ ab.1) * boolBit (ZMod 2) (Y₀ ab.2) = 0 := by
    intro ab hab
    have hnot1 : (∏ i : Fin s,
        (schonTargetKernel (ab.1 i) (ab.2 i) (packOut S p_fn q_fn i) : ZMod 2)) ≠ 1 := by
      intro h1
      rcases (schonTargetKernel_prod_packOut_eq_one_iff S p_fn q_fn ab.1 ab.2).mp h1 with
        ⟨k_fn, h1a, h1b⟩
      exact hab (Finset.mem_map.mpr ⟨k_fn, Finset.mem_univ k_fn, Prod.ext h1a.symm h1b.symm⟩)
    have hz : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by
      intro z h; fin_cases z
      · rfl
      · exact False.elim (h rfl)
    rw [hz _ hnot1, zero_mul, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map pairEmb))
      (fun ab _ hab ↦ hzero_outside ab hab),
    Finset.sum_map]
  have hterm : ∀ k_fn : S → Fin 4,
      (∏ i : Fin s, (schonTargetKernel ((pairEmb k_fn).1 i) ((pairEmb k_fn).2 i)
          (packOut S p_fn q_fn i) : ZMod 2)) *
        boolBit (ZMod 2) (X₀ (pairEmb k_fn).1) *
        boolBit (ZMod 2) (Y₀ (pairEmb k_fn).2) =
      boolBit (ZMod 2) (A (rc.1, schonInnerEquiv S hScard k_fn)) *
        boolBit (ZMod 2) (B (schonInnerEquiv S hScard k_fn, rc.2)) := by
    intro k_fn
    have hp_eq : pairEmb k_fn = (packLeft S p_fn k_fn, packRight S q_fn k_fn) := rfl
    rw [hp_eq]
    have h1 := (schonTargetKernel_prod_packOut_eq_one_iff S p_fn q_fn _ _).mpr ⟨k_fn, rfl, rfl⟩
    rw [h1, one_mul, (hXY k_fn).1, (hXY k_fn).2]
  rw [Finset.sum_congr rfl fun k_fn _ ↦ hterm k_fn]
  exact Fintype.sum_equiv (schonInnerEquiv S hScard)
    (fun k_fn ↦ boolBit (ZMod 2) (A (rc.1, schonInnerEquiv S hScard k_fn)) *
      boolBit (ZMod 2) (B (schonInnerEquiv S hScard k_fn, rc.2)))
    (fun k ↦ boolBit (ZMod 2) (A (rc.1, k)) * boolBit (ZMod 2) (B (k, rc.2)))
    fun _ ↦ rfl

/-! ### Unimodal Binomial Maximizer and Fast Rectangular Matrix Multiplication -/

private lemma step_binom_nine_pow (s t : ℕ) (ht : t < s) :
    (s.choose (t + 1) * 9 ^ (s - (t + 1))) * (9 * (t + 1)) =
      (s.choose t * 9 ^ (s - t)) * (s - t) := by
  have hpow : 9 ^ (s - t) = 9 * 9 ^ (s - (t + 1)) := by
    have hsub : s - t = (s - (t + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have hch := Nat.choose_succ_right_eq s t
  calc (s.choose (t + 1) * 9 ^ (s - (t + 1))) * (9 * (t + 1))
      = (s.choose (t + 1) * (t + 1)) * (9 * 9 ^ (s - (t + 1))) := by ring
    _ = (s.choose t * (s - t)) * 9 ^ (s - t) := by rw [hch, ← hpow]
    _ = (s.choose t * 9 ^ (s - t)) * (s - t) := by ring

/-- Unimodal maximization of $t \mapsto \binom{s}{t} 9^{s - t}$ at
$t_0 = \lfloor (s + 1)/10 \rfloor$. -/
lemma binom_nine_pow_le_t0 (s t : ℕ) (hts : t ≤ s) :
    s.choose t * 9 ^ (s - t) ≤ s.choose ((s + 1) / 10) * 9 ^ (s - (s + 1) / 10) := by
  let t₀ := (s + 1) / 10
  have ht₀_le_s : t₀ ≤ s := by dsimp only [t₀]; omega
  change s.choose t * 9 ^ (s - t) ≤ s.choose t₀ * 9 ^ (s - t₀)
  by_cases hle : t ≤ t₀
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hup : ∀ d' ≤ d,
        s.choose t * 9 ^ (s - t) ≤ s.choose (t + d') * 9 ^ (s - (t + d')) := by
      intro d'
      induction d' with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlt_t0 : t + k < t₀ := by omega
        have hts' : t + k < s := Nat.lt_of_lt_of_le hlt_t0 ht₀_le_s
        have hstep := step_binom_nine_pow s (t + k) hts'
        have hineq : 9 * (t + k + 1) ≤ s - (t + k) := by dsimp only [t₀] at hlt_t0; omega
        have hmul : (s.choose (t + k) * 9 ^ (s - (t + k))) * (9 * (t + k + 1)) ≤
            (s.choose (t + k + 1) * 9 ^ (s - (t + k + 1))) * (9 * (t + k + 1)) := by
          rw [hstep]
          exact Nat.mul_le_mul_left _ hineq
        have hstep_le := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < 9 * (t + k + 1))
        exact hprev.trans (by simpa [Nat.add_assoc] using hstep_le)
    rw [hd]
    exact hup d le_rfl
  · have hge : t₀ ≤ t := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    clear hle hge
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega)
      have hts' : t₀ + d < s := by omega
      have hstep := step_binom_nine_pow s (t₀ + d) hts'
      have hineq : s - (t₀ + d) ≤ 9 * (t₀ + d + 1) := by dsimp only [t₀]; omega
      have hmul : (s.choose (t₀ + d + 1) * 9 ^ (s - (t₀ + d + 1))) * (9 * (t₀ + d + 1)) ≤
          (s.choose (t₀ + d) * 9 ^ (s - (t₀ + d))) * (9 * (t₀ + d + 1)) := by
        rw [hstep]
        exact Nat.mul_le_mul_left _ hineq
      have hstep_le := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < 9 * (t₀ + d + 1))
      have hstep' : s.choose (t₀ + (d + 1)) * 9 ^ (s - (t₀ + (d + 1))) ≤
          s.choose (t₀ + d) * 9 ^ (s - (t₀ + d)) := by
        simpa [Nat.add_assoc] using hstep_le
      exact hstep'.trans hprev

/-- Elementary upper bound $10^s \le (s + 1) \binom{s}{\lfloor (s + 1)/10 \rfloor}
9^{s - \lfloor (s + 1)/10 \rfloor}$. -/
lemma ten_pow_le_succ_mul_t0 (s : ℕ) :
    10 ^ s ≤ (s + 1) * (s.choose ((s + 1) / 10) * 9 ^ (s - (s + 1) / 10)) := by
  have h10 : 10 ^ s = ∑ t ∈ Finset.range (s + 1), s.choose t * 9 ^ (s - t) := by
    have h := add_pow 1 9 s
    norm_num at h
    rw [h]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [h10]
  calc ∑ t ∈ Finset.range (s + 1), s.choose t * 9 ^ (s - t)
      ≤ ∑ _t ∈ Finset.range (s + 1), s.choose ((s + 1) / 10) * 9 ^ (s - (s + 1) / 10) :=
        Finset.sum_le_sum fun t ht ↦ binom_nine_pow_le_t0 s t (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp ht))
    _ = (s + 1) * (s.choose ((s + 1) / 10) * 9 ^ (s - (s + 1) / 10)) := by simp

/-- Outer block capacity $N_{\mathrm{cap}}(s) = \lfloor \sqrt{\binom{s}{t_0}} \rfloor \cdot
3^{s - t_0}$ at $t_0 = \lfloor (s + 1)/10 \rfloor$. -/
abbrev schonOuterCap (s : ℕ) : ℕ :=
  Nat.sqrt (s.choose ((s + 1) / 10)) * 3 ^ (s - (s + 1) / 10)

/-- Existence of a tensor level $s$ with outer capacity at least $n$. -/
lemma exists_schonOuterCap_ge (n : ℕ) : ∃ s, n ≤ schonOuterCap s := by
  refine ⟨2 * n, ?_⟩
  dsimp only [schonOuterCap]
  have ht0 : (2 * n + 1) / 10 ≤ 2 * n := by omega
  have hpos : 1 ≤ Nat.sqrt ((2 * n).choose ((2 * n + 1) / 10)) :=
    Nat.sqrt_pos.mpr (Nat.choose_pos ht0)
  have hsub : n ≤ 2 * n - (2 * n + 1) / 10 := by omega
  have h3 : n ≤ 3 ^ n := (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  calc n ≤ 1 * 3 ^ n := by omega
    _ ≤ Nat.sqrt ((2 * n).choose ((2 * n + 1) / 10)) * 3 ^ (2 * n - (2 * n + 1) / 10) :=
        Nat.mul_le_mul hpos (Nat.pow_le_pow_right (by norm_num) hsub)

/-- Minimal tensor level $s(n)$ such that `n ≤ schonOuterCap (s(n))`. -/
noncomputable def schonOptLevel (n : ℕ) : ℕ :=
  Nat.find (exists_schonOuterCap_ge n)

/-- Outer capacity at `schonOptLevel n` is at least $n$. -/
lemma le_schonOuterCap_opt (n : ℕ) : n ≤ schonOuterCap (schonOptLevel n) := by
  classical
  unfold schonOptLevel
  exact Nat.find_spec (exists_schonOuterCap_ge n)

private lemma inner_le_four_mul_opt (n m : ℕ) (hm : m ^ 10 ≤ n) :
    m ≤ 4 * 4 ^ ((schonOptLevel n + 1) / 10) := by
  let s := schonOptLevel n
  let t₀ := (s + 1) / 10
  have hn_le : n ≤ schonOuterCap s := le_schonOuterCap_opt n
  have hn2 : n ^ 2 ≤ 10 ^ s := by
    have hsq : (schonOuterCap s) ^ 2 ≤ s.choose t₀ * 9 ^ (s - t₀) := by
      dsimp only [schonOuterCap]
      have h9 : (3 ^ (s - t₀)) ^ 2 = 9 ^ (s - t₀) := by
        rw [← pow_mul, mul_comm (s - t₀) 2, pow_mul]; norm_num
      calc (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)) ^ 2
          = (Nat.sqrt (s.choose t₀) * Nat.sqrt (s.choose t₀)) * (3 ^ (s - t₀)) ^ 2 := by ring
        _ = (Nat.sqrt (s.choose t₀) * Nat.sqrt (s.choose t₀)) * 9 ^ (s - t₀) := by rw [h9]
        _ ≤ s.choose t₀ * 9 ^ (s - t₀) := Nat.mul_le_mul_right _ (Nat.sqrt_le (s.choose t₀))
    have ht0_le : t₀ ≤ s := by dsimp only [t₀]; omega
    have hterm : s.choose t₀ * 9 ^ (s - t₀) ≤ 10 ^ s := by
      have h10 : 10 ^ s = ∑ t ∈ Finset.range (s + 1), s.choose t * 9 ^ (s - t) := by
        have h := add_pow 1 9 s; norm_num at h; rw [h]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [h10]
      exact Finset.single_le_sum (f := fun t ↦ s.choose t * 9 ^ (s - t))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht0_le))
    exact (Nat.pow_le_pow_left hn_le 2).trans (hsq.trans hterm)
  have hm20 : m ^ 20 ≤ (4 * 4 ^ t₀) ^ 20 := by
    have h2s : 2 * s ≤ 20 * (t₀ + 1) := by dsimp only [t₀]; omega
    have h4succ : 4 ^ (t₀ + 1) = 4 * 4 ^ t₀ := pow_succ' 4 t₀
    calc m ^ 20 = (m ^ 10) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
      _ ≤ 10 ^ s := hn2
      _ ≤ 16 ^ s := Nat.pow_le_pow_left (by norm_num) s
      _ = 4 ^ (2 * s) := by rw [show (16 : ℕ) = 4 ^ 2 by norm_num, pow_mul]
      _ ≤ 4 ^ (20 * (t₀ + 1)) := Nat.pow_le_pow_right (by norm_num) h2s
      _ = (4 ^ (t₀ + 1)) ^ 20 := by rw [mul_comm, pow_mul]
      _ = (4 * 4 ^ t₀) ^ 20 := by rw [h4succ]
  exact (Nat.pow_le_pow_iff_left (by omega : 20 ≠ 0)).mp hm20

private lemma opt_level_and_ten_pow_le (n : ℕ) :
    schonOptLevel n ≤ Nat.log 2 (n + 2) + 2 ∧
      10 ^ schonOptLevel n ≤ 40 * (Nat.log 2 (n + 2) + 2) * (n + 1) ^ 2 := by
  classical
  let s := schonOptLevel n
  change s ≤ Nat.log 2 (n + 2) + 2 ∧ 10 ^ s ≤ 40 * (Nat.log 2 (n + 2) + 2) * (n + 1) ^ 2
  by_cases hs0 : s = 0
  · constructor
    · rw [hs0]; omega
    · rw [hs0]
      calc (10 ^ 0 : ℕ) = 1 := rfl
        _ ≤ 40 * 2 * 1 := by omega
        _ ≤ 40 * (Nat.log 2 (n + 2) + 2) * (n + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega))
              (one_le_pow₀ (by omega))
  · obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    have hmin : schonOuterCap s' < n := by
      by_contra hge
      have hle : s ≤ s' := by
        dsimp only [s, schonOptLevel]
        exact Nat.find_min' (exists_schonOuterCap_ge n) (Nat.not_lt.mp hge)
      omega
    let t₀' := (s' + 1) / 10
    let r' := Nat.sqrt (s'.choose t₀')
    have hr'1 : 1 ≤ r' := Nat.sqrt_pos.mpr (Nat.choose_pos (by dsimp only [t₀']; omega))
    have hcap_up : s'.choose t₀' * 9 ^ (s' - t₀') ≤ 4 * n ^ 2 := by
      have hch_lt : s'.choose t₀' ≤ (r' + 1) ^ 2 := by
        have hlt := Nat.lt_succ_sqrt (s'.choose t₀')
        simpa [r', sq] using hlt.le
      have hr2 : r' + 1 ≤ 2 * r' := by omega
      have h9 : 9 ^ (s' - t₀') = (3 ^ (s' - t₀')) ^ 2 := by
        rw [← pow_mul, mul_comm (s' - t₀') 2, pow_mul]; norm_num
      calc s'.choose t₀' * 9 ^ (s' - t₀')
          = s'.choose t₀' * (3 ^ (s' - t₀')) ^ 2 := by rw [h9]
        _ ≤ (r' + 1) ^ 2 * (3 ^ (s' - t₀')) ^ 2 := Nat.mul_le_mul_right _ hch_lt
        _ = ((r' + 1) * 3 ^ (s' - t₀')) ^ 2 := by ring
        _ ≤ (2 * r' * 3 ^ (s' - t₀')) ^ 2 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hr2) 2
        _ = (2 * schonOuterCap s') ^ 2 := by dsimp only [r', t₀', schonOuterCap]; ring
        _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * n ^ 2 := by ring
    have h10_s' : 10 ^ s' ≤ 4 * (s' + 1) * n ^ 2 := by
      calc 10 ^ s' ≤ (s' + 1) * (s'.choose t₀' * 9 ^ (s' - t₀')) := ten_pow_le_succ_mul_t0 s'
        _ ≤ (s' + 1) * (4 * n ^ 2) := Nat.mul_le_mul_left _ hcap_up
        _ = 4 * (s' + 1) * n ^ 2 := by ring
    have hs'_pow : s' + 1 ≤ 2 ^ s' := by
      cases s' with
      | zero => simp
      | succ k => exact Nat.lt_pow_self (by norm_num : 1 < 2)
    have h4_s' : (2 ^ s') ^ 2 ≤ (2 * (n + 1)) ^ 2 := by
      have h8 : 4 ^ s' * 2 ^ s' ≤ (4 * (n + 1) ^ 2) * 2 ^ s' := by
        calc 4 ^ s' * 2 ^ s' = (4 * 2) ^ s' := (mul_pow 4 2 s').symm
          _ = 8 ^ s' := by norm_num
          _ ≤ 10 ^ s' := Nat.pow_le_pow_left (by norm_num) s'
          _ ≤ 4 * (s' + 1) * n ^ 2 := h10_s'
          _ ≤ 4 * 2 ^ s' * (n + 1) ^ 2 := by
              have hn_le : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              calc 4 * (s' + 1) * n ^ 2 ≤ 4 * 2 ^ s' * n ^ 2 :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hs'_pow)
                _ ≤ 4 * 2 ^ s' * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn_le
          _ = (4 * (n + 1) ^ 2) * 2 ^ s' := by ring
      have h4 : 4 ^ s' ≤ 4 * (n + 1) ^ 2 :=
        Nat.le_of_mul_le_mul_right h8 (by positivity : 0 < 2 ^ s')
      calc (2 ^ s') ^ 2 = 4 ^ s' := by rw [← pow_mul, mul_comm s' 2, pow_mul]; norm_num
        _ ≤ 4 * (n + 1) ^ 2 := h4
        _ = (2 * (n + 1)) ^ 2 := by ring
    have h2_s' : 2 ^ s' ≤ 2 * (n + 2) := by
      have hle := (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp h4_s'
      omega
    have hs'_log : s' ≤ Nat.log 2 (n + 2) + 1 := by
      cases s' with
      | zero => omega
      | succ k =>
        have h2k : 2 ^ k ≤ n + 2 := by
          rw [pow_succ'] at h2_s'
          omega
        have hk := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2k
        omega
    constructor
    · omega
    · rw [hs', pow_succ']
      calc 10 * 10 ^ s' ≤ 10 * (4 * (s' + 1) * n ^ 2) := Nat.mul_le_mul_left 10 h10_s'
        _ = 40 * (s' + 1) * n ^ 2 := by ring
        _ ≤ 40 * (Nat.log 2 (n + 2) + 2) * (n + 1) ^ 2 := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) 2)
            omega

/-- Zero-gate input padding slice for chunk `c : Fin 4` of `fastRectMatMulCircuit`. -/
def fastRectChunkIn (n m s t₀ : ℕ) (c : Fin 4) :
    BooleanCircuit.MultiCircuit
      ((Fin n × Fin m) ⊕ (Fin m × Fin n))
      ((Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)) × Fin (4 ^ t₀)) ⊕
        (Fin (4 ^ t₀) × Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)))) :=
  BooleanCircuit.MultiCircuit.ofWireMap (Sum.elim
    (fun ik ↦
      if h₁ : ik.1.val < n then
        if h₂ : c.val * 4 ^ t₀ + ik.2.val < m then
          .input (Sum.inl (⟨ik.1.val, h₁⟩, ⟨c.val * 4 ^ t₀ + ik.2.val, h₂⟩))
        else .const false
      else .const false)
    (fun kj ↦
      if h₁ : c.val * 4 ^ t₀ + kj.1.val < m then
        if h₂ : kj.2.val < n then
          .input (Sum.inr (⟨c.val * 4 ^ t₀ + kj.1.val, h₁⟩, ⟨kj.2.val, h₂⟩))
        else .const false
      else .const false))

/-- Deterministic straight-line De Morgan circuit multiplying an $n \times m$ matrix and an
$m \times n$ matrix over $\mathbb{Z}/2\mathbb{Z}$ ($m^{10} \le n$) in
$O((n + 1)^2 (\lfloor \log_2(n + 2) \rfloor + 3)^6)$ gates via $4$-chunk inner tiling of
`schonBlockMatMulCircuit`. -/
noncomputable def fastRectMatMulCircuit (n m : ℕ) :
    BooleanCircuit.MultiCircuit
      ((Fin n × Fin m) ⊕ (Fin m × Fin n)) (Fin n × Fin n) :=
  let s := schonOptLevel n
  let t₀ := (s + 1) / 10
  have hn_le : n ≤ schonOuterCap s := le_schonOuterCap_opt n
  let chunk (c : Fin 4) : BooleanCircuit.MultiCircuit
      ((Fin n × Fin m) ⊕ (Fin m × Fin n)) (Fin n × Fin n) :=
    ((fastRectChunkIn n m s t₀ c).comp (schonBlockMatMulCircuit s t₀)).mapOutput
      fun ij : Fin n × Fin n ↦ (ij.1.castLE hn_le, ij.2.castLE hn_le)
  let all4 := BooleanCircuit.MultiCircuit.finTuple chunk
  let eqOut : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let xor4 : BooleanCircuit.Circuit (Fin 4) :=
    xorCombineCircuit
      (xorCombineCircuit (BooleanCircuit.Circuit.var 0) (BooleanCircuit.Circuit.var 1))
      (xorCombineCircuit (BooleanCircuit.Circuit.var 2) (BooleanCircuit.Circuit.var 3))
  let sum4 : BooleanCircuit.MultiCircuit (Fin 4 × (Fin n × Fin n)) (Fin n × Fin n) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (n * n) ↦
      xor4.mapInput fun c : Fin 4 ↦ (c, eqOut.symm idx)).mapOutput eqOut
  all4.comp sum4

/-- Gate-size bound for `fastRectMatMulCircuit n m`: at most
$2 \cdot 10^8 (n + 1)^2 (\lfloor \log_2(n + 2) \rfloor + 3)^6$ De Morgan gates. -/
lemma size_fastRectMatMulCircuit_le (n m : ℕ) :
    (fastRectMatMulCircuit n m).size ≤
      200000000 * (n + 1) ^ 2 * (Nat.log 2 (n + 2) + 3) ^ 6 := by
  let s := schonOptLevel n
  let L := Nat.log 2 (n + 2) + 3
  have hs_le : s + 1 ≤ L := by
    have h := (opt_level_and_ten_pow_le n).1
    dsimp only [s, L]; omega
  have h10_le : 10 ^ s ≤ 40 * L * (n + 1) ^ 2 := by
    have h := (opt_level_and_ten_pow_le n).2
    calc 10 ^ s ≤ 40 * (Nat.log 2 (n + 2) + 2) * (n + 1) ^ 2 := h
      _ ≤ 40 * L * (n + 1) ^ 2 := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 ?_)
          dsimp only [L]; omega
  have hr_le : Nat.log 2 (4 * s + 1) + 1 ≤ 3 * L := by
    have h4s : 4 * s + 1 < 2 ^ (3 * L) := by
      have hpow_ge : 4 * L ≤ 2 ^ (2 * L + 1) := by
        induction L with
        | zero => simp
        | succ k ih =>
          cases k with
          | zero => norm_num
          | succ k' =>
            have hstep : 2 ^ (2 * (k' + 1 + 1) + 1) = 4 * 2 ^ (2 * (k' + 1) + 1) := by ring
            rw [hstep]
            calc 4 * (k' + 1 + 1) = 4 * (k' + 1) + 4 := by ring
              _ ≤ 4 * (4 * (k' + 1)) := by omega
              _ ≤ 4 * 2 ^ (2 * (k' + 1) + 1) := Nat.mul_le_mul_left 4 ih
      have hexp : 2 * L + 1 < 3 * L := by dsimp only [L]; omega
      calc 4 * s + 1 ≤ 4 * (s + 1) := by omega
        _ ≤ 4 * L := Nat.mul_le_mul_left 4 hs_le
        _ ≤ 2 ^ (2 * L + 1) := hpow_ge
        _ < 2 ^ (3 * L) := Nat.pow_lt_pow_right (by norm_num) hexp
    have hlog := Nat.log_lt_of_lt_pow (by omega : 4 * s + 1 ≠ 0) h4s
    omega
  simp only [fastRectMatMulCircuit, fastRectChunkIn, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofWireMap, BooleanCircuit.MultiCircuit.size_mapOutput,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily, BooleanCircuit.Circuit.size_mapInput,
    size_xorCombineCircuit, BooleanCircuit.Circuit.size_var, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, BooleanCircuit.MultiCircuit.size_finTuple, add_zero]
  rw [size_schonBlockMatMulCircuit]
  have htensor := size_schonTensorCircuit_le s
  have h4tensor : 4 * (schonTensorCircuit s).size ≤ 21600000 * (n + 1) ^ 2 * L ^ 6 := by
    calc 4 * (schonTensorCircuit s).size
        ≤ 4 * (5000 * (s + 1) ^ 2 * (Nat.log 2 (4 * s + 1) + 1) ^ 3 * 10 ^ s) :=
          Nat.mul_le_mul_left 4 htensor
      _ ≤ 4 * (5000 * L ^ 2 * (3 * L) ^ 3 * (40 * L * (n + 1) ^ 2)) := by
          refine Nat.mul_le_mul_left 4 (Nat.mul_le_mul ?_ h10_le)
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 5000 (Nat.pow_le_pow_left hs_le 2))
            (Nat.pow_le_pow_left hr_le 3)
      _ = 21600000 * (n + 1) ^ 2 * L ^ 6 := by ring
  have hxor : n * n * 12 ≤ 12 * (n + 1) ^ 2 * L ^ 6 := by
    have hL1 : 1 ≤ L ^ 6 := one_le_pow₀ (by dsimp only [L]; omega)
    have hn1 : n * n ≤ (n + 1) ^ 2 := by nlinarith
    calc n * n * 12 = 12 * (n * n) * 1 := by ring
      _ ≤ 12 * (n + 1) ^ 2 * L ^ 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 12 hn1) hL1
  have hlhs : 4 * (0 + (schonTensorCircuit s).size) + n * n * (0 + 4 + (0 + 4) + 4) =
      n * n * 12 + 4 * (schonTensorCircuit s).size := by ring
  rw [hlhs]
  calc n * n * 12 + 4 * (schonTensorCircuit s).size
      ≤ 12 * (n + 1) ^ 2 * L ^ 6 + 21600000 * (n + 1) ^ 2 * L ^ 6 := add_le_add hxor h4tensor
    _ = 21600012 * ((n + 1) ^ 2 * L ^ 6) := by ring
    _ ≤ 200000000 * ((n + 1) ^ 2 * L ^ 6) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 200000000 * (n + 1) ^ 2 * L ^ 6 := by ring

/-- `fastRectMatMulCircuit n m` computes the exact Boolean rectangular matrix product
`(i, j) ↦ zmod2ToBool (∑ k : Fin m, A i k * B k j)` over $\mathbb{Z}/2\mathbb{Z}$ whenever
$m^{10} \le n$. -/
lemma eval_fastRectMatMulCircuit (n m : ℕ) (hm : m ^ 10 ≤ n)
    (A : Fin n × Fin m → Bool) (B : Fin m × Fin n → Bool) (ij : Fin n × Fin n) :
    (fastRectMatMulCircuit n m).eval (Sum.elim A B) ij =
      zmod2ToBool (∑ k : Fin m,
        boolBit (ZMod 2) (A (ij.1, k)) * boolBit (ZMod 2) (B (k, ij.2))) := by
  let s := schonOptLevel n
  let t₀ := (s + 1) / 10
  let Q_in := 4 ^ t₀
  have hm_le : m ≤ 4 * Q_in := inner_le_four_mul_opt n m hm
  simp only [fastRectMatMulCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    BooleanCircuit.MultiCircuit.eval_mapOutput, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily,
    BooleanCircuit.Circuit.eval_mapInput, Equiv.symm_apply_apply, eval_xorCombineCircuit,
    BooleanCircuit.Circuit.eval_var, Function.comp_apply,
    BooleanCircuit.MultiCircuit.eval_finTuple]
  have hchunk : ∀ c : Fin 4,
      (schonBlockMatMulCircuit s t₀).eval ((fastRectChunkIn n m s t₀ c).eval (Sum.elim A B))
        (ij.1.castLE (le_schonOuterCap_opt n), ij.2.castLE (le_schonOuterCap_opt n)) =
      zmod2ToBool (∑ u : Fin Q_in,
        if h : c.val * Q_in + u.val < m then
          boolBit (ZMod 2) (A (ij.1, ⟨c.val * Q_in + u.val, h⟩)) *
            boolBit (ZMod 2) (B (⟨c.val * Q_in + u.val, h⟩, ij.2))
        else 0) := by
    intro c
    let w_pad := (fastRectChunkIn n m s t₀ c).eval (Sum.elim A B)
    let Ap : Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)) × Fin Q_in → Bool :=
      fun ik ↦ w_pad (Sum.inl ik)
    let Bp : Fin Q_in × Fin (Nat.sqrt (s.choose t₀) * 3 ^ (s - t₀)) → Bool :=
      fun kj ↦ w_pad (Sum.inr kj)
    have hw : w_pad = Sum.elim Ap Bp := by ext z; cases z <;> rfl
    change (schonBlockMatMulCircuit s t₀).eval w_pad _ = _
    rw [hw, eval_schonBlockMatMulCircuit]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hA : Ap (ij.1.castLE (le_schonOuterCap_opt n), u) =
        if h : c.val * Q_in + u.val < m then A (ij.1, ⟨c.val * Q_in + u.val, h⟩) else false := by
      dsimp only [Ap, w_pad, fastRectChunkIn]
      rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
      dsimp only [Sum.elim_inl, Fin.val_castLE, Q_in]
      simp only [ij.1.isLt, ↓reduceDIte]
      by_cases h2 : c.val * 4 ^ t₀ + u.val < m <;> simp [h2]
    have hB : Bp (u, ij.2.castLE (le_schonOuterCap_opt n)) =
        if h : c.val * Q_in + u.val < m then B (⟨c.val * Q_in + u.val, h⟩, ij.2) else false := by
      dsimp only [Bp, w_pad, fastRectChunkIn]
      rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
      dsimp only [Sum.elim_inr, Fin.val_castLE, Q_in]
      by_cases h2 : c.val * 4 ^ t₀ + u.val < m
      · simp only [h2, ij.2.isLt, ↓reduceDIte, BooleanCircuit.Wire.evalVal_input,
          Sum.elim_inr, Fin.eta]
      · simp [h2]
    rw [hA, hB]
    by_cases h2 : c.val * Q_in + u.val < m
    · simp [h2]
    · simp [h2]
  rw [hchunk 0, hchunk 1, hchunk 2, hchunk 3]
  rw [← zmod2ToBool_add, ← zmod2ToBool_add, ← zmod2ToBool_add]
  congr 1
  have hsum4 : ∀ f : Fin 4 → ZMod 2, f 0 + f 1 + (f 2 + f 3) = ∑ c : Fin 4, f c := by
    intro f
    simp only [Fin.sum_univ_four]
    ring
  let f_ch : Fin 4 → ZMod 2 := fun c ↦ ∑ u : Fin Q_in,
    if h : c.val * Q_in + u.val < m then
      boolBit (ZMod 2) (A (ij.1, ⟨c.val * Q_in + u.val, h⟩)) *
        boolBit (ZMod 2) (B (⟨c.val * Q_in + u.val, h⟩, ij.2))
    else 0
  change f_ch 0 + f_ch 1 + (f_ch 2 + f_ch 3) = _
  rw [hsum4 f_ch, ← Fintype.sum_prod_type']
  let embM : Fin m ↪ Fin 4 × Fin Q_in :=
    ⟨fun k ↦ (⟨k.val / Q_in, by
        have hpos : 0 < Q_in := by dsimp only [Q_in]; positivity
        have hk := k.isLt
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)⟩,
      ⟨k.val % Q_in, Nat.mod_lt _ (by dsimp only [Q_in]; positivity)⟩),
     fun k₁ k₂ h ↦ by
       have h1 := congrArg (fun p : Fin 4 × Fin Q_in ↦ p.1.val) h
       have h2 := congrArg (fun p : Fin 4 × Fin Q_in ↦ p.2.val) h
       dsimp only at h1 h2
       apply Fin.ext
       rw [← Nat.div_add_mod k₁.val Q_in, ← Nat.div_add_mod k₂.val Q_in, h1, h2]⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embM))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hemb1 : (embM k).1.val = k.val / Q_in := rfl
    have hemb2 : (embM k).2.val = k.val % Q_in := rfl
    rw [hemb1, hemb2]
    have hdiv : (k.val / Q_in) * Q_in + k.val % Q_in = k.val := by
      rw [mul_comm, Nat.div_add_mod]
    have hlt : (k.val / Q_in) * Q_in + k.val % Q_in < m := by rw [hdiv]; exact k.isLt
    split_ifs
    have hk_eq : (⟨(k.val / Q_in) * Q_in + k.val % Q_in, hlt⟩ : Fin m) = k := Fin.ext hdiv
    rw [hk_eq]
  · intro cu _ hnot
    by_cases hlt : cu.1.val * Q_in + cu.2.val < m
    · exfalso
      apply hnot
      refine Finset.mem_map.mpr ⟨⟨cu.1.val * Q_in + cu.2.val, hlt⟩, Finset.mem_univ _, ?_⟩
      have hpos : 0 < Q_in := by dsimp only [Q_in]; positivity
      have hcu2 := cu.2.isLt
      apply Prod.ext <;> apply Fin.ext
      · change (cu.1.val * Q_in + cu.2.val) / Q_in = cu.1.val
        rw [mul_comm cu.1.val Q_in, Nat.mul_add_div hpos, Nat.div_eq_of_lt hcu2, add_zero]
      · change (cu.1.val * Q_in + cu.2.val) % Q_in = cu.2.val
        rw [mul_comm cu.1.val Q_in, Nat.mul_add_mod, Nat.mod_eq_of_lt hcu2]
    · simp [hlt]

/-- Complexity-predicate packaging of `fastRectMatMulCircuit`: rectangular Boolean matrix
multiplication over $\mathbb{Z}/2\mathbb{Z}$ with $m^{10} \le n$ has `HasMultiCircuitSize` at most
$2 \cdot 10^8 (n + 1)^2 (\lfloor \log_2(n + 2) \rfloor + 3)^6$. -/
theorem hasMultiCircuitSize_rectMatMul (n m : ℕ) (hm : m ^ 10 ≤ n) :
    BooleanCircuit.HasMultiCircuitSize
      (fun (v : (Fin n × Fin m) ⊕ (Fin m × Fin n) → Bool) (ij : Fin n × Fin n) ↦
        zmod2ToBool (∑ k : Fin m,
          boolBit (ZMod 2) (v (Sum.inl (ij.1, k))) *
            boolBit (ZMod 2) (v (Sum.inr (k, ij.2)))))
      (200000000 * (n + 1) ^ 2 * (Nat.log 2 (n + 2) + 3) ^ 6) := by
  refine ⟨fastRectMatMulCircuit n m, size_fastRectMatMulCircuit_le n m, fun v ↦ ?_⟩
  ext ij
  have hv : v = Sum.elim (fun ik ↦ v (Sum.inl ik)) (fun kj ↦ v (Sum.inr kj)) := by
    ext z; cases z <;> rfl
  conv_lhs => rw [hv]
  exact eval_fastRectMatMulCircuit n m hm _ _ ij

/-! ### Combinatorial-Rectangle Batch Polynomial Evaluation -/

/-- Left $n \times M$ evaluation matrix for a multilinear polynomial $P \in R[\alpha \oplus \beta]$
on left points $A : \mathrm{Fin}\, n \to \alpha \to \mathrm{Bool}$. -/
noncomputable def rectEvalLeftMatrix {α β R : Type*} [Fintype α] [CommRing R]
    {n M : ℕ} (P : MvPolynomial (α ⊕ β) R) (e : Fin M ≃ P.support)
    (A : Fin n → α → Bool) : Matrix (Fin n) (Fin M) R :=
  Matrix.of fun i u ↦
    P.coeff (e u).1 * ∏ a : α, if (e u).1 (Sum.inl a) = 0 then 1 else boolBit R (A i a)

/-- Right $M \times n$ evaluation matrix for a multilinear polynomial $P \in R[\alpha \oplus \beta]$
on right points $B : \mathrm{Fin}\, n \to \beta \to \mathrm{Bool}$. -/
noncomputable def rectEvalRightMatrix {α β R : Type*} [Fintype β] [CommRing R]
    {n M : ℕ} (P : MvPolynomial (α ⊕ β) R) (e : Fin M ≃ P.support)
    (B : Fin n → β → Bool) : Matrix (Fin M) (Fin n) R :=
  Matrix.of fun u j ↦
    ∏ b : β, if (e u).1 (Sum.inr b) = 0 then 1 else boolBit R (B j b)

/-- Algebraic combinatorial-rectangle factorization: for any multilinear polynomial
$P \in R[\alpha \oplus \beta]$, the $(i, j)$ entry of
`rectEvalLeftMatrix P e A * rectEvalRightMatrix P e B` equals
`evalCube P (Sum.elim (A i) (B j))`. -/
theorem rectEvalMatrix_mul_apply {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    {n M : ℕ} (P : MvPolynomial (α ⊕ β) R) (hP : HasMultilinearSupport P)
    (e : Fin M ≃ P.support) (A : Fin n → α → Bool) (B : Fin n → β → Bool)
    (i j : Fin n) :
    (rectEvalLeftMatrix P e A * rectEvalRightMatrix P e B) i j =
      evalCube P (Sum.elim (A i) (B j)) := by
  classical
  rw [hasMultilinearSupport_def] at hP
  rw [Matrix.mul_apply, evalCube_def, MvPolynomial.eval_eq]
  have hterm : ∀ d ∈ P.support,
      P.coeff d * (∏ v ∈ d.support, boolPoint R (Sum.elim (A i) (B j)) v ^ d v) =
        (P.coeff d * ∏ a : α, if d (Sum.inl a) = 0 then 1 else boolBit R (A i a)) *
          (∏ b : β, if d (Sum.inr b) = 0 then 1 else boolBit R (B j b)) := by
    intro d hd
    have hd_ml := hP d hd
    have hfull : (∏ v ∈ d.support, boolPoint R (Sum.elim (A i) (B j)) v ^ d v) =
        ∏ v : α ⊕ β, if d v = 0 then 1 else boolBit R (Sum.elim (A i) (B j) v) := by
      rw [← Finset.prod_subset (Finset.subset_univ d.support)]
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hle1 : d v ≤ 1 := hd_ml v
        have h1 : d v = 1 := by omega
        simp [h1, boolPoint_apply]
      · intro v _ hv
        have h0 : d v = 0 := Finsupp.notMem_support_iff.mp hv
        simp [h0]
    rw [hfull, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  rw [← Finset.sum_attach P.support]
  refine Fintype.sum_equiv e
    (fun u ↦ rectEvalLeftMatrix P e A i u * rectEvalRightMatrix P e B u j)
    (fun d : P.support ↦ P.coeff d.1 * ∏ v ∈ d.1.support,
      boolPoint R (Sum.elim (A i) (B j)) v ^ d.1 v)
    fun u ↦ ?_
  dsimp only [rectEvalLeftMatrix, rectEvalRightMatrix, Matrix.of_apply]
  exact (hterm (e u).1 (e u).2).symm

/-- Variable-coefficient combinatorial-rectangle evaluation circuit over $\mathbb{Z}/2\mathbb{Z}$:
given a fixed candidate support `𝒰 : Fin M → Finset α × Finset β` with $M^{10} \le n$, evaluates
`∑ u, c_u * (∏ a ∈ (𝒰 u).1, A_i(a)) * (∏ b ∈ (𝒰 u).2, B_j(b))` on all $(i, j) \in \mathrm{Fin}\, n
\times \mathrm{Fin}\, n$ simultaneously, taking `(c, A, B)` as input wires. -/
noncomputable def varPolyRectEvalCircuit {α β : Type*}
    (n M : ℕ) (𝒰 : Fin M → Finset α × Finset β) :
    BooleanCircuit.MultiCircuit
      (Fin M ⊕ ((Fin n × α) ⊕ (Fin n × β))) (Fin n × Fin n) :=
  let eqL : Fin n × Fin M ≃ Fin (n * M) := finProdFinEquiv
  let eqR : Fin M × Fin n ≃ Fin (M * n) := finProdFinEquiv
  let leftMat : BooleanCircuit.MultiCircuit
      (Fin M ⊕ ((Fin n × α) ⊕ (Fin n × β))) (Fin n × Fin M) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (n * M) ↦
      let iu := eqL.symm idx
      (BooleanCircuit.Circuit.var (Sum.inl iu.2)).inf
        ((BooleanCircuit.bigAndCircuit (𝒰 iu.2).1).mapInput
          fun a ↦ Sum.inr (Sum.inl (iu.1, a)))).mapOutput eqL
  let rightMat : BooleanCircuit.MultiCircuit
      (Fin M ⊕ ((Fin n × α) ⊕ (Fin n × β))) (Fin M × Fin n) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (M * n) ↦
      let uj := eqR.symm idx
      (BooleanCircuit.bigAndCircuit (𝒰 uj.1).2).mapInput
        fun b ↦ Sum.inr (Sum.inr (uj.2, b))).mapOutput eqR
  (leftMat.pair rightMat).comp (fastRectMatMulCircuit n M)

/-- Gate-size upper bound for `varPolyRectEvalCircuit`: at most
$2 \cdot 10^8 (n + 1)^2 (\lfloor \log_2(n + 2) \rfloor + 3)^6 + (|\alpha| + |\beta| + 1) n M$. -/
lemma size_varPolyRectEvalCircuit_le {α β : Type*} [Fintype α] [Fintype β]
    (n M : ℕ) (𝒰 : Fin M → Finset α × Finset β) :
    (varPolyRectEvalCircuit n M 𝒰).size ≤
      200000000 * (n + 1) ^ 2 * (Nat.log 2 (n + 2) + 3) ^ 6 +
        (Fintype.card α + Fintype.card β + 1) * n * M := by
  simp only [varPolyRectEvalCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_mapOutput,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily, BooleanCircuit.Circuit.size_inf,
    BooleanCircuit.Circuit.size_var, BooleanCircuit.Circuit.size_mapInput,
    BooleanCircuit.size_bigAndCircuit, zero_add]
  have hL : (∑ idx : Fin (n * M), ((𝒰 (finProdFinEquiv.symm idx).2).1.card + 1)) ≤
      n * M * (Fintype.card α + 1) := by
    calc ∑ idx : Fin (n * M), ((𝒰 (finProdFinEquiv.symm idx).2).1.card + 1)
        ≤ ∑ _idx : Fin (n * M), (Fintype.card α + 1) :=
          Finset.sum_le_sum fun idx _ ↦ Nat.add_le_add_right (Finset.card_le_univ _) 1
      _ = n * M * (Fintype.card α + 1) := by simp
  have hR : (∑ idx : Fin (M * n), (𝒰 (finProdFinEquiv.symm idx).1).2.card) ≤
      M * n * Fintype.card β := by
    calc ∑ idx : Fin (M * n), (𝒰 (finProdFinEquiv.symm idx).1).2.card
        ≤ ∑ _idx : Fin (M * n), Fintype.card β :=
          Finset.sum_le_sum fun idx _ ↦ Finset.card_le_univ _
      _ = M * n * Fintype.card β := by simp
  have hMM := size_fastRectMatMulCircuit_le n M
  have hcomb : n * M * (Fintype.card α + 1) + M * n * Fintype.card β =
      (Fintype.card α + Fintype.card β + 1) * n * M := by ring
  omega

private lemma boolBit_eval_bigAndCircuit {α : Type*} (S : Finset α) (v : α → Bool) :
    boolBit (ZMod 2) ((BooleanCircuit.bigAndCircuit S).eval v) =
      ∏ a ∈ S, boolBit (ZMod 2) (v a) := by
  by_cases hall : ∀ a ∈ S, v a = true
  · have ht := (BooleanCircuit.eval_bigAndCircuit_eq_true_iff S v).mpr hall
    rw [ht, boolBit_true]
    exact (Finset.prod_eq_one fun a ha ↦ by rw [hall a ha, boolBit_true]).symm
  · have hf : (BooleanCircuit.bigAndCircuit S).eval v = false := by
      cases h : (BooleanCircuit.bigAndCircuit S).eval v
      · rfl
      · exact False.elim (hall ((BooleanCircuit.eval_bigAndCircuit_eq_true_iff S v).mp h))
    rw [hf, boolBit_false]
    push Not at hall
    rcases hall with ⟨a, haS, hva⟩
    have hv0 : v a = false := by cases h : v a <;> simp_all
    exact (Finset.prod_eq_zero haS (by rw [hv0, boolBit_false])).symm

/-- `varPolyRectEvalCircuit` evaluates output `(i, j)` to the exact multilinear polynomial value on
`(A i, B j)` over $\mathbb{Z}/2\mathbb{Z}$. -/
lemma eval_varPolyRectEvalCircuit {α β : Type*}
    (n M : ℕ) (hm : M ^ 10 ≤ n) (𝒰 : Fin M → Finset α × Finset β)
    (coeff : Fin M → Bool) (A : Fin n × α → Bool) (B : Fin n × β → Bool)
    (ij : Fin n × Fin n) :
    (varPolyRectEvalCircuit n M 𝒰).eval (Sum.elim coeff (Sum.elim A B)) ij =
      zmod2ToBool (∑ u : Fin M,
        boolBit (ZMod 2) (coeff u) *
          (∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (A (ij.1, a))) *
          (∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (B (ij.2, b)))) := by
  let eqL : Fin n × Fin M ≃ Fin (n * M) := finProdFinEquiv
  let eqR : Fin M × Fin n ≃ Fin (M * n) := finProdFinEquiv
  let leftMat : BooleanCircuit.MultiCircuit
      (Fin M ⊕ ((Fin n × α) ⊕ (Fin n × β))) (Fin n × Fin M) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (n * M) ↦
      let iu := eqL.symm idx
      (BooleanCircuit.Circuit.var (Sum.inl iu.2)).inf
        ((BooleanCircuit.bigAndCircuit (𝒰 iu.2).1).mapInput
          fun a ↦ Sum.inr (Sum.inl (iu.1, a)))).mapOutput eqL
  let rightMat : BooleanCircuit.MultiCircuit
      (Fin M ⊕ ((Fin n × α) ⊕ (Fin n × β))) (Fin M × Fin n) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (M * n) ↦
      let uj := eqR.symm idx
      (BooleanCircuit.bigAndCircuit (𝒰 uj.1).2).mapInput
        fun b ↦ Sum.inr (Sum.inr (uj.2, b))).mapOutput eqR
  change ((leftMat.pair rightMat).comp (fastRectMatMulCircuit n M)).eval
    (Sum.elim coeff (Sum.elim A B)) ij = _
  rw [BooleanCircuit.MultiCircuit.eval_comp]
  let w_in := (leftMat.pair rightMat).eval (Sum.elim coeff (Sum.elim A B))
  let Lmat : Fin n × Fin M → Bool := fun iu ↦ w_in (Sum.inl iu)
  let Rmat : Fin M × Fin n → Bool := fun uj ↦ w_in (Sum.inr uj)
  have hw : w_in = Sum.elim Lmat Rmat := by ext z; cases z <;> rfl
  change (fastRectMatMulCircuit n M).eval w_in ij = _
  rw [hw, eval_fastRectMatMulCircuit n M hm]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hL : boolBit (ZMod 2) (Lmat (ij.1, u)) =
      boolBit (ZMod 2) (coeff u) * ∏ a ∈ (𝒰 u).1, boolBit (ZMod 2) (A (ij.1, a)) := by
    dsimp only [Lmat, w_in, leftMat]
    simp only [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
      BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, Equiv.symm_apply_apply,
      BooleanCircuit.Circuit.eval_inf, BooleanCircuit.Circuit.eval_var,
      BooleanCircuit.Circuit.eval_mapInput, Bool.inf_eq_band, boolBit_and]
    congr 1
    exact boolBit_eval_bigAndCircuit (𝒰 u).1 (fun a ↦ A (ij.1, a))
  have hR : boolBit (ZMod 2) (Rmat (u, ij.2)) =
      ∏ b ∈ (𝒰 u).2, boolBit (ZMod 2) (B (ij.2, b)) := by
    dsimp only [Rmat, w_in, rightMat]
    simp only [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
      BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, Equiv.symm_apply_apply,
      BooleanCircuit.Circuit.eval_mapInput]
    exact boolBit_eval_bigAndCircuit (𝒰 u).2 (fun b ↦ B (ij.2, b))
  rw [hL, hR]

/-- Fixed-polynomial combinatorial-rectangle evaluation circuit over $\mathbb{Z}/2\mathbb{Z}$: for
any $P \in \mathbb{F}_2[\mathrm{Fin}\, d \oplus \mathrm{Fin}\, d]$ whose multilinearization has at
most $M$ monomials ($M^{10} \le n$), evaluates `P` on all $n \times n$ pairs `(A_i, B_j)` in
$\tilde{O}(n^2 + d n M)$ De Morgan gates. -/
noncomputable def fixedPolyRectEvalCircuit (d n M : ℕ)
    (P : MvPolynomial (Fin d ⊕ Fin d) (ZMod 2)) :
    BooleanCircuit.MultiCircuit
      ((Fin n × Fin d) ⊕ (Fin n × Fin d)) (Fin n × Fin n) :=
  let P_ml := multilinPoly P
  let eSupp : P_ml.support ≃ Fin P_ml.support.card :=
    (Fintype.equivFin P_ml.support).trans (finCongr (Fintype.card_coe P_ml.support))
  let 𝒰 : Fin M → Finset (Fin d) × Finset (Fin d) := fun u ↦
    if hu : u.val < P_ml.support.card then
      let m := (eSupp.symm ⟨u.val, hu⟩).1
      (Finset.univ.filter (fun a ↦ m (Sum.inl a) ≠ 0),
       Finset.univ.filter (fun b ↦ m (Sum.inr b) ≠ 0))
    else (∅, ∅)
  let coeff : Fin M → Bool := fun u ↦ decide (u.val < P_ml.support.card)
  ((BooleanCircuit.MultiCircuit.constBool coeff).pair
    (BooleanCircuit.MultiCircuit.relabel id)).comp (varPolyRectEvalCircuit n M 𝒰)

/-- Gate-size bound for `fixedPolyRectEvalCircuit`: at most
$2 \cdot 10^8 (n + 1)^2 (\lfloor \log_2(n + 2) \rfloor + 3)^6 + (2 d + 1) n M$ De Morgan gates. -/
lemma size_fixedPolyRectEvalCircuit_le (d n M : ℕ)
    (P : MvPolynomial (Fin d ⊕ Fin d) (ZMod 2)) :
    (fixedPolyRectEvalCircuit d n M P).size ≤
      200000000 * (n + 1) ^ 2 * (Nat.log 2 (n + 2) + 3) ^ 6 + (2 * d + 1) * n * M := by
  let P_ml := multilinPoly P
  let eSupp : P_ml.support ≃ Fin P_ml.support.card :=
    (Fintype.equivFin P_ml.support).trans (finCongr (Fintype.card_coe P_ml.support))
  let 𝒰 : Fin M → Finset (Fin d) × Finset (Fin d) := fun u ↦
    if hu : u.val < P_ml.support.card then
      let m := (eSupp.symm ⟨u.val, hu⟩).1
      (Finset.univ.filter (fun a ↦ m (Sum.inl a) ≠ 0),
       Finset.univ.filter (fun b ↦ m (Sum.inr b) ≠ 0))
    else (∅, ∅)
  simp only [fixedPolyRectEvalCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_constBool,
    BooleanCircuit.MultiCircuit.size_relabel, zero_add]
  have hv := size_varPolyRectEvalCircuit_le (α := Fin d) (β := Fin d) n M 𝒰
  simpa [𝒰, P_ml, eSupp, Fintype.card_fin, two_mul, add_assoc] using hv

/-- `fixedPolyRectEvalCircuit` evaluates output `(i, j)` to
`zmod2ToBool (evalCube P (Sum.elim (A_i) (B_j)))`. -/
lemma eval_fixedPolyRectEvalCircuit (d n M : ℕ) (hm : M ^ 10 ≤ n)
    (P : MvPolynomial (Fin d ⊕ Fin d) (ZMod 2))
    (hsupp : (multilinPoly P).support.card ≤ M)
    (A B : Fin n × Fin d → Bool) (ij : Fin n × Fin n) :
    (fixedPolyRectEvalCircuit d n M P).eval (Sum.elim A B) ij =
      zmod2ToBool (evalCube P
        (Sum.elim (fun a ↦ A (ij.1, a)) (fun b ↦ B (ij.2, b)))) := by
  let P_ml := multilinPoly P
  let eSupp : P_ml.support ≃ Fin P_ml.support.card :=
    (Fintype.equivFin P_ml.support).trans (finCongr (Fintype.card_coe P_ml.support))
  let 𝒰 : Fin M → Finset (Fin d) × Finset (Fin d) := fun u ↦
    if hu : u.val < P_ml.support.card then
      let m := (eSupp.symm ⟨u.val, hu⟩).1
      (Finset.univ.filter (fun a ↦ m (Sum.inl a) ≠ 0),
       Finset.univ.filter (fun b ↦ m (Sum.inr b) ≠ 0))
    else (∅, ∅)
  let coeff : Fin M → Bool := fun u ↦ decide (u.val < P_ml.support.card)
  change (((BooleanCircuit.MultiCircuit.constBool coeff).pair
    (BooleanCircuit.MultiCircuit.relabel id)).comp (varPolyRectEvalCircuit n M 𝒰)).eval
    (Sum.elim A B) ij = _
  rw [BooleanCircuit.MultiCircuit.eval_comp]
  have hin : (((BooleanCircuit.MultiCircuit.constBool coeff).pair
      (BooleanCircuit.MultiCircuit.relabel id)).eval (Sum.elim A B)) =
      Sum.elim coeff (Sum.elim A B) := by
    ext z; cases z <;> simp
  rw [hin, eval_varPolyRectEvalCircuit n M hm, ← evalCube_multilinPoly P]
  congr 1
  rw [evalCube_def, MvPolynomial.eval_eq]
  let embSupp : P_ml.support ↪ Fin M :=
    ⟨fun m ↦ (eSupp m).castLE hsupp,
     fun m₁ m₂ h ↦ eSupp.injective (Fin.castLE_injective hsupp h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embSupp))]
  · rw [Finset.sum_map, ← Finset.sum_attach P_ml.support]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hlt : (eSupp m).val < P_ml.support.card := (eSupp m).isLt
    have hc_val : coeff (embSupp m) = true := by
      change decide ((eSupp m).val < P_ml.support.card) = true
      exact decide_eq_true hlt
    have hU_val : 𝒰 (embSupp m) =
        (Finset.univ.filter (fun a ↦ m.1 (Sum.inl a) ≠ 0),
         Finset.univ.filter (fun b ↦ m.1 (Sum.inr b) ≠ 0)) := by
      change (if hu : (eSupp m).val < P_ml.support.card then
        let m' := (eSupp.symm ⟨(eSupp m).val, hu⟩).1
        (Finset.univ.filter (fun a ↦ m' (Sum.inl a) ≠ 0),
         Finset.univ.filter (fun b ↦ m' (Sum.inr b) ≠ 0))
        else (∅, ∅)) = _
      split_ifs
      have hsymm : eSupp.symm ⟨(eSupp m).val, hlt⟩ = m := by
        rw [Fin.eta]
        exact eSupp.symm_apply_apply m
      rw [hsymm]
    rw [hc_val, boolBit_true, one_mul, hU_val]
    have hcoeff1 : P_ml.coeff m.1 = 1 := by
      have hne : P_ml.coeff m.1 ≠ 0 := MvPolynomial.mem_support_iff.mp m.2
      have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by
        intro z hz0; fin_cases z
        · exact False.elim (hz0 rfl)
        · rfl
      exact hz _ hne
    rw [hcoeff1, one_mul]
    have hml : ∀ v, m.1 v ≤ 1 := by
      have h := hasMultilinearSupport_multilinPoly P
      rw [hasMultilinearSupport_def] at h
      exact h m.1 m.2
    have hfull : (∏ v ∈ m.1.support,
        boolPoint (ZMod 2) (Sum.elim (fun a ↦ A (ij.1, a)) (fun b ↦ B (ij.2, b))) v ^ m.1 v) =
        ∏ v : Fin d ⊕ Fin d,
          if m.1 v ≠ 0 then
            boolBit (ZMod 2) (Sum.elim (fun a ↦ A (ij.1, a)) (fun b ↦ B (ij.2, b)) v)
          else 1 := by
      rw [← Finset.prod_subset (Finset.subset_univ m.1.support)]
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : m.1 v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hle1 : m.1 v ≤ 1 := hml v
        have h1 : m.1 v = 1 := by omega
        simp [h1, boolPoint_apply]
      · intro v _ hv
        have h0 : m.1 v = 0 := Finsupp.notMem_support_iff.mp hv
        simp [h0]
    rw [hfull, Fintype.prod_sum_type]
    congr 1
    · rw [Finset.prod_filter]
      rfl
    · rw [Finset.prod_filter]
      rfl
  · intro u _ hnot
    by_cases hu : u.val < P_ml.support.card
    · exfalso
      apply hnot
      refine Finset.mem_map.mpr ⟨eSupp.symm ⟨u.val, hu⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change (eSupp (eSupp.symm ⟨u.val, hu⟩)).val = u.val
      rw [Equiv.apply_symm_apply]
    · have hc0 : coeff u = false := by
        change decide (u.val < P_ml.support.card) = false
        exact decide_eq_false hu
      rw [hc0, boolBit_false, zero_mul, zero_mul]

end Computability
