module

public import PaperLib.InformationTheory.Coding.LocalPropertyThreshold
public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Random Linear Code List-Decoding Threshold (Li–Wootters)

This module formalizes list-decodability as a monotone-increasing, `(L + 1)`-local,
row-symmetric, and scalar-invariant property of linear codes, and proves the Li–Wootters (2021)
binary random linear code list-decoding bound via an elementary exponential potential function:
a binary RLC of rate `R ≤ 1 - ((L + 1) / L) * h_2(ρ) - 3 α` fails `(ρ, L)`-list-decodability with
probability at most `2 * k * 2 ^ (-(α / 2) * n)`, hence
`R_RLC(¬LD(ρ, L)) ≥ 1 - ((L + 1) / L) * h_2(ρ) - o(1)`.

## Main definitions

* `PaperLib.InformationTheory.Coding.IsFiniteListDecodableCode`: canonical
  `(ρ, L)`-list-decodability of a linear code `C ≤ Fin n → F` over an arbitrary field.
* `PaperLib.InformationTheory.Coding.notFiniteListDecodableProp`: the canonical property of
  *not* being `(ρ, L)`-list-decodable.
* `PaperLib.InformationTheory.Coding.IsListDecodableCode`, `notListDecodableProp`:
  `Set.ncard`-based versions (coinciding with the canonical definitions over finite fields).

## Main results

* `PaperLib.InformationTheory.Coding.isMonotoneIncreasing_notListDecodableProp`,
  `isBLocal_notListDecodableProp`, `isRowSymmetric_notListDecodableProp`,
  `isScalarInvariant_notListDecodableProp`: structural properties of `notListDecodableProp`
  (with corresponding lemmas for `notFiniteListDecodableProp`).
* `PaperLib.InformationTheory.Coding.liWootters_rlcProb_le`, `liWootters_rlcProb_le'`:
  finite-`n` exponential failure probability bound for binary RLC list-decoding.
* `PaperLib.InformationTheory.Coding.rlcThreshold_notListDecodable_zmod2_ge`: lower bound on the
  binary RLC list-decoding threshold rate `R_RLC(¬LD(ρ, L))`.

## References

* R. Li and M. Wootters, *Improved list-decodability of random linear binary codes*,
  IEEE Trans. Inform. Theory 67(3), 2021, pp. 1522–1536. doi:10.1109/TIT.2020.3046421.

## Tags

random linear codes, list decoding, Li-Wootters, binary codes, coding theory
-/

public section

namespace PaperLib.InformationTheory.Coding

/-! ### List-Decodability as a Local, Row-Symmetric, Scalar-Invariant Property -/

section ListDecodingProperty

/-- Canonical `(ρ, L)`-list-decodability of a linear code `C ≤ Fin n → F` over an arbitrary
field `F`: every Hamming ball of relative radius `ρ` contains finitely many codewords of `C`,
and at most `L` of them. Over a finite field `[Finite F]`, this coincides with
`IsListDecodableCode`. -/
def IsFiniteListDecodableCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (ρ : ℝ) (L : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ z : Fin n → F,
    {c : Fin n → F | c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}.Finite ∧
    {c : Fin n → F | c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}.ncard ≤ L

/-- The property of *not* being `(ρ, L)`-list-decodable in the canonical sense
`IsFiniteListDecodableCode` (valid over arbitrary fields). -/
def notFiniteListDecodableProp (F : Type*) [Field F] [DecidableEq F] (n : ℕ) (ρ : ℝ)
    (L : ℕ) : Submodule F (Fin n → F) → Prop :=
  fun C ↦ ¬ IsFiniteListDecodableCode ρ L C

theorem isFiniteListDecodableCode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {ρ : ℝ}
    {L : ℕ} {C : Submodule F (Fin n → F)} :
    IsFiniteListDecodableCode ρ L C ↔
      ∀ z : Fin n → F,
        {c : Fin n → F | c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}.Finite ∧
        {c : Fin n → F | c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}.ncard ≤ L := Iff.rfl

theorem notFiniteListDecodableProp_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {ρ : ℝ}
    {L : ℕ} {C : Submodule F (Fin n → F)} :
    notFiniteListDecodableProp F n ρ L C ↔ ¬ IsFiniteListDecodableCode ρ L C := Iff.rfl

theorem IsFiniteListDecodableCode.anti {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {ρ : ℝ} {L : ℕ} {C₁ C₂ : Submodule F (Fin n → F)} (hle : C₁ ≤ C₂)
    (hC₂ : IsFiniteListDecodableCode ρ L C₂) :
    IsFiniteListDecodableCode ρ L C₁ := by
  intro z
  let S₁ := {c : Fin n → F | c ∈ C₁ ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}
  let S₂ := {c : Fin n → F | c ∈ C₂ ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}
  have hfin₂ : S₂.Finite := (hC₂ z).1
  have hcard₂ : S₂.ncard ≤ L := (hC₂ z).2
  have hsub : S₁ ⊆ S₂ := fun _ ⟨hc, hd⟩ ↦ ⟨hle hc, hd⟩
  have hfin₁ : S₁.Finite := hfin₂.subset hsub
  refine ⟨hfin₁, ?_⟩
  have hle_card : S₁.ncard ≤ S₂.ncard := by
    rw [Set.ncard_eq_toFinset_card S₁ hfin₁, Set.ncard_eq_toFinset_card S₂ hfin₂]
    exact Finset.card_le_card fun c hc ↦
      hfin₂.mem_toFinset.mpr (hsub (hfin₁.mem_toFinset.mp hc))
  exact hle_card.trans hcard₂

/-- A linear code `C ≤ Fin n → F` is `(ρ, L)`-list-decodable if every Hamming ball of relative
radius `ρ` contains at most `L` codewords of `C`.

Note: this definition uses `Set.ncard`, which returns `0` on infinite sets, so it is intended for
finite fields `[Finite F]`. For the canonical definition valid over arbitrary fields, see
`IsFiniteListDecodableCode`; the two coincide under `[Finite F]`
(`isFiniteListDecodableCode_iff_isListDecodableCode`). -/
def IsListDecodableCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (ρ : ℝ) (L : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ z : Fin n → F,
    {c : Fin n → F | c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}.ncard ≤ L

/-- The property of *not* being `(ρ, L)`-list-decodable (intended for finite fields `[Finite F]`;
see `notFiniteListDecodableProp` for the canonical version over arbitrary fields). -/
def notListDecodableProp (F : Type*) [Field F] [DecidableEq F] (n : ℕ) (ρ : ℝ)
    (L : ℕ) : Submodule F (Fin n → F) → Prop :=
  fun C ↦ ¬ IsListDecodableCode ρ L C

theorem isListDecodableCode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {ρ : ℝ}
    {L : ℕ} {C : Submodule F (Fin n → F)} :
    IsListDecodableCode ρ L C ↔
      ∀ z : Fin n → F,
        {c : Fin n → F | c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}.ncard ≤ L := Iff.rfl

theorem notListDecodableProp_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {ρ : ℝ}
    {L : ℕ} {C : Submodule F (Fin n → F)} :
    notListDecodableProp F n ρ L C ↔ ¬ IsListDecodableCode ρ L C := Iff.rfl

theorem isFiniteListDecodableCode_iff_isListDecodableCode {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {n : ℕ} {ρ : ℝ} {L : ℕ} {C : Submodule F (Fin n → F)} :
    IsFiniteListDecodableCode ρ L C ↔ IsListDecodableCode ρ L C :=
  ⟨fun h z ↦ (h z).2, fun h z ↦ ⟨Set.toFinite _, h z⟩⟩

theorem notFiniteListDecodableProp_eq {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (n : ℕ) (ρ : ℝ) (L : ℕ) :
    notFiniteListDecodableProp F n ρ L = notListDecodableProp F n ρ L := by
  funext C
  exact propext (not_congr isFiniteListDecodableCode_iff_isListDecodableCode)

private lemma ncard_ball_inter_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (ρ : ℝ) (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (z : Fin n → F) :
    {c : Fin n → F | c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}.ncard =
      (Finset.univ.filter fun c : Fin n → F ↦
        c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext c; simp

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

omit [Field F] [Finite F] in
private lemma hammingDist_comp_equiv_local {n : ℕ} (π : Equiv.Perm (Fin n)) (c z : Fin n → F) :
    hammingDist (fun i ↦ c (π i)) (fun i ↦ z (π i)) = hammingDist c z := by
  unfold hammingDist
  refine Finset.card_bij (fun i _ ↦ π i) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ h; exact π.injective h
  · intro j hj
    refine ⟨π⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply j⟩
    simpa using (Finset.mem_filter.mp hj).2

theorem isMonotoneIncreasing_notListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsMonotoneIncreasing (notListDecodableProp F n ρ L) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [isMonotoneIncreasing_iff]
  intro C₁ C₂ hle
  simp only [notListDecodableProp, IsListDecodableCode, ncard_ball_inter_eq]
  intro h₁ h₂
  apply h₁
  intro z
  refine (Finset.card_le_card fun c hc ↦ ?_).trans (h₂ z)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact ⟨hle hc.1, hc.2⟩

theorem isBLocal_notListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsBLocal (L + 1) (notListDecodableProp F n ρ L) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [isBLocal_iff]
  refine ⟨{B : Set (Fin n → F) | B.ncard = L + 1 ∧
      ∃ z : Fin n → F, ∀ c ∈ B, (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)}, ?_, ?_⟩
  · rintro B ⟨hcard, _⟩; exact le_of_eq hcard
  · intro C
    simp only [notListDecodableProp, IsListDecodableCode, ncard_ball_inter_eq, not_forall, not_le]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hz)
      refine ⟨(S : Set (Fin n → F)), ⟨?_, z, fun c hc ↦ (Finset.mem_filter.mp (hSsub hc)).2.2⟩,
        fun c hc ↦ (Finset.mem_filter.mp (hSsub hc)).2.1⟩
      rw [Set.ncard_coe_finset, hScard]
    · rintro ⟨B, ⟨hcard, z, hz⟩, hBC⟩
      refine ⟨z, ?_⟩
      have hfin : B.Finite := Set.toFinite B
      have hsub : hfin.toFinset ⊆
          Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ) := by
        intro c hc
        have hcB : c ∈ B := hfin.mem_toFinset.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBC hcB, hz c hcB⟩
      have hle := Finset.card_le_card hsub
      rw [← Set.ncard_eq_toFinset_card B hfin, hcard] at hle
      omega

theorem isRowSymmetric_notListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsRowSymmetric (notListDecodableProp F n ρ L) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [isRowSymmetric_iff]
  intro C π
  simp only [notListDecodableProp, IsListDecodableCode, ncard_ball_inter_eq]
  intro hC hperm
  apply hC
  intro z
  have hbij :
      (Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)).card =
        (Finset.univ.filter fun c : Fin n → F ↦
          c ∈ permuteCode C π ∧ (hammingDist c (fun i ↦ z (π i)) : ℝ) ≤ ρ * (n : ℝ)).card := by
    refine Finset.card_bij (fun c _ ↦ fun i ↦ c (π i)) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcC, hcd⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [mem_permuteCode]; convert hcC using 1; ext i; simp
      · have hdist : hammingDist (fun i ↦ c (π i)) (fun i ↦ z (π i)) = hammingDist c z :=
          hammingDist_comp_equiv_local π c z
        rwa [hdist]
    · intro c₁ _ c₂ _ h
      ext i
      have := congrFun h (π⁻¹ i)
      simpa using this
    · intro c hc
      obtain ⟨hcP, hcd⟩ := (Finset.mem_filter.mp hc).2
      refine ⟨fun i ↦ c (π⁻¹ i), ?_, funext fun i ↦ by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_permuteCode.mp hcP, ?_⟩
      have hdist : hammingDist (fun i ↦ c (π⁻¹ i)) z =
          hammingDist c (fun i ↦ z (π i)) := by
        have h := hammingDist_comp_equiv_local π (fun i ↦ c (π⁻¹ i)) z
        simpa [Function.comp_def] using h.symm
      rwa [hdist]
  rw [hbij]
  exact hperm (fun i ↦ z (π i))

theorem isScalarInvariant_notListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsScalarInvariant (notListDecodableProp F n ρ L) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [isScalarInvariant_iff]
  intro C Λ
  simp only [notListDecodableProp, IsListDecodableCode, ncard_ball_inter_eq]
  intro hC hsc
  apply hC
  intro z
  have hbij :
      (Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ (hammingDist c z : ℝ) ≤ ρ * (n : ℝ)).card =
        (Finset.univ.filter fun c : Fin n → F ↦
          c ∈ scaleCode C Λ ∧
            (hammingDist c (fun i ↦ (Λ i : F) * z i) : ℝ) ≤ ρ * (n : ℝ)).card := by
    refine Finset.card_bij (fun c _ ↦ fun i ↦ (Λ i : F) * c i) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hcC, hcd⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [mem_scaleCode]; convert hcC using 1; ext i; simp
      · have hdist : hammingDist (fun i ↦ (Λ i : F) * c i) (fun i ↦ (Λ i : F) * z i) =
            hammingDist c z := by
          unfold hammingDist
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            mul_eq_mul_left_iff, Units.ne_zero, or_false]
        rwa [hdist]
    · intro c₁ _ c₂ _ h
      ext i
      exact mul_left_cancel₀ (Λ i).ne_zero (congrFun h i)
    · intro c hc
      obtain ⟨hcS, hcd⟩ := (Finset.mem_filter.mp hc).2
      refine ⟨fun i ↦ ((Λ i)⁻¹ : Fˣ) * c i, ?_, funext fun i ↦ by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_scaleCode.mp hcS, ?_⟩
      have hdist : hammingDist (fun i ↦ ((Λ i)⁻¹ : Fˣ) * c i) z =
          hammingDist c (fun i ↦ (Λ i : F) * z i) := by
        unfold hammingDist
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        constructor <;> intro hne heq
        · apply hne; rw [heq]; simp
        · apply hne
          calc c i = (Λ i : F) * (((Λ i)⁻¹ : Fˣ) * c i) := by simp
          _ = (Λ i : F) * z i := by rw [heq]
      rwa [hdist]
  rw [hbij]
  exact hsc (fun i ↦ (Λ i : F) * z i)

theorem isMonotoneIncreasing_notFiniteListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsMonotoneIncreasing (notFiniteListDecodableProp F n ρ L) := by
  rw [notFiniteListDecodableProp_eq]
  exact isMonotoneIncreasing_notListDecodableProp n ρ L

theorem isBLocal_notFiniteListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsBLocal (L + 1) (notFiniteListDecodableProp F n ρ L) := by
  rw [notFiniteListDecodableProp_eq]
  exact isBLocal_notListDecodableProp n ρ L

theorem isRowSymmetric_notFiniteListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsRowSymmetric (notFiniteListDecodableProp F n ρ L) := by
  rw [notFiniteListDecodableProp_eq]
  exact isRowSymmetric_notListDecodableProp n ρ L

theorem isScalarInvariant_notFiniteListDecodableProp (n : ℕ) (ρ : ℝ) (L : ℕ) :
    IsScalarInvariant (notFiniteListDecodableProp F n ρ L) := by
  rw [notFiniteListDecodableProp_eq]
  exact isScalarInvariant_notListDecodableProp n ρ L

end ListDecodingProperty

/-! ### Li–Wootters Binary RLC List-Decoding Potential Function Bound -/

section LiWootters

/-- Convexity inequality `m * (2^x - 1) ≤ 2^(m * x) - 1` for `1 ≤ m` and `0 ≤ x`. -/
private lemma mul_two_rpow_sub_one_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (m : ℝ) * ((2 : ℝ) ^ x - 1) ≤ (2 : ℝ) ^ ((m : ℝ) * x) - 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · have hih := ih hm'
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * x) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ x - 1 := by
        have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hx
        linarith
      have hstep : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * x) = (2 : ℝ) ^ ((m : ℝ) * x) * (2 : ℝ) ^ x := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [hstep, Nat.cast_succ]
      nlinarith

private lemma liWootters_bad_potential_gt {n k L : ℕ} (hn : 0 < n) (hL : 1 ≤ L)
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hα : 0 < α)
    (hR : (k : ℝ) / (n : ℝ) ≤ 1 - ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ - 3 * α)
    (hn_large : 2 ≤ α * (n : ℝ)) (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hnot : notListDecodableProp (ZMod 2) n ρ L (rowSpan G)) :
    let R : ℝ := (k : ℝ) / (n : ℝ)
    let γ : ℝ := 1 - Real.qaryEntropyBase 2 ρ - R - (3 / 2 : ℝ) * α
    let β : ℝ := γ * (n : ℝ)
    let M : (Fin n → ZMod 2) → ℕ :=
      fun z ↦ (Finset.univ.filter fun u : Fin k → ZMod 2 ↦
        (hammingDist (Matrix.vecMul u G) z : ℝ) ≤ ρ * (n : ℝ)).card
    (2 : ℝ) ^ (-α * (n : ℝ)) <
      ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M z : ℝ)) - 1) := by
  classical
  intro R γ β M
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hγ_pos : α ≤ γ := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hh_nn : 0 ≤ Real.qaryEntropyBase 2 ρ :=
      Real.qaryEntropyBase_nonneg 2 hρ0.le (by linarith)
    have hmul : (1 : ℝ) ≤ (L + 1 : ℝ) / (L : ℝ) := by
      rw [one_le_div hL_pos]; linarith
    dsimp only [γ, R]
    nlinarith
  have hβ_pos : 0 ≤ β := by dsimp only [β]; nlinarith
  simp only [notListDecodableProp, IsListDecodableCode, ncard_ball_inter_eq, not_forall,
    not_le] at hnot
  obtain ⟨z, hz⟩ := hnot
  let C := rowSpan G
  let r := Module.finrank (ZMod 2) C
  have hr_le : r ≤ k := by
    dsimp only [r, C]
    rw [(LinearEquiv.ofEq _ _ (rowSpan_eq_span_range G)).finrank_eq]
    have h1 := finrank_span_le_card (R := ZMod 2) (Set.range fun i : Fin k ↦ G i)
    refine h1.trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hC_card : Fintype.card C = 2 ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := C), ZMod.card]
  have hM_shift : ∀ c ∈ C, 2 ^ (k - r) * (L + 1) ≤ M (z + c) := by
    intro c hc
    let φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun u ↦ Matrix.vecMul u G
        map_add' := fun u v ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s u ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
    have hrange : LinearMap.range φ = C := by
      ext v
      simp only [LinearMap.mem_range, φ, LinearMap.coe_mk, AddHom.coe_mk, C,
        mem_rowSpan_iff_exists_vecMul]
    have hker_card : Fintype.card (LinearMap.ker φ) = 2 ^ (k - r) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ), ZMod.card]
      congr 1
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange, Module.finrank_pi, Fintype.card_fin] at hrn
      omega
    let S_w := Finset.univ.filter fun w : Fin n → ZMod 2 ↦
      w ∈ C ∧ (hammingDist w z : ℝ) ≤ ρ * (n : ℝ)
    have hfib_card : ∀ w ∈ S_w,
        (Finset.univ.filter fun u : Fin k → ZMod 2 ↦ φ u = w + c).card = 2 ^ (k - r) := by
      intro w hw
      have hwc : w + c ∈ LinearMap.range φ :=
        hrange.symm ▸ C.add_mem (Finset.mem_filter.mp hw).2.1 hc
      obtain ⟨u₀, hu₀⟩ := hwc
      rw [← Fintype.card_subtype, ← hker_card]
      exact Fintype.card_congr
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u - u₀, by simp [map_sub, hu, hu₀]⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨v + u₀, by have hv0 : φ v = 0 := hv; simp [map_add, hv0, hu₀]⟩
          left_inv := fun ⟨u, _⟩ ↦ by ext j; simp
          right_inv := fun ⟨v, _⟩ ↦ by ext j; simp }
    have hbi : (S_w.biUnion fun w ↦ Finset.univ.filter fun u : Fin k → ZMod 2 ↦ φ u = w + c) ⊆
        Finset.univ.filter fun u : Fin k → ZMod 2 ↦
          (hammingDist (Matrix.vecMul u G) (z + c) : ℝ) ≤ ρ * (n : ℝ) := by
      intro u hu
      obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu
      have hφu : Matrix.vecMul u G = w + c := (Finset.mem_filter.mp huw).2
      have hdw : (hammingDist w z : ℝ) ≤ ρ * (n : ℝ) := (Finset.mem_filter.mp hw).2.2
      have hdist : hammingDist (w + c) (z + c) = hammingDist w z := by
        unfold hammingDist; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Pi.add_apply,
          add_left_inj]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hφu, hdist]; exact hdw⟩
    have hcard_bi := Finset.card_le_card hbi
    rw [Finset.card_biUnion] at hcard_bi
    · rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul] at hcard_bi
      calc
        2 ^ (k - r) * (L + 1) ≤ 2 ^ (k - r) * S_w.card :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hz)
        _ = S_w.card * 2 ^ (k - r) := Nat.mul_comm _ _
        _ ≤ M (z + c) := hcard_bi
    · intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun u h₁ h₂ ↦
        hne (add_right_cancel
          ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))
  let S_pts : Finset (Fin n → ZMod 2) := (Finset.univ : Finset C).image fun c ↦ z + c.1
  have hSpts_card : S_pts.card = 2 ^ r := by
    rw [Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ Subtype.ext (add_left_cancel h)),
      Finset.card_univ, hC_card]
  have hEk_ge : (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) * ((2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1) ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ w : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M w : ℝ)) - 1) := by
    have hsum_sub :
        ∑ w ∈ S_pts, ((2 : ℝ) ^ (β * (M w : ℝ)) - 1) ≤
          ∑ w : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M w : ℝ)) - 1) :=
      Finset.sum_le_univ_sum_of_nonneg fun w ↦ by
        have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ β * (M w : ℝ))
        linarith
    have hterm_ge : ∀ w ∈ S_pts,
        ((2 : ℝ) ^ (k - r : ℕ)) * ((2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1) ≤
          (2 : ℝ) ^ (β * (M w : ℝ)) - 1 := by
      intro w hw
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hw
      have hMge : (2 ^ (k - r) * (L + 1) : ℕ) ≤ M (z + c) := hM_shift c hc
      have h1 := mul_two_rpow_sub_one_le (m := 2 ^ (k - r)) (Nat.one_le_pow _ _ (by norm_num))
        (by positivity : 0 ≤ β * ((L + 1 : ℕ) : ℝ))
      have h2 : (2 : ℝ) ^ (((2 ^ (k - r) : ℕ) : ℝ) * (β * ((L + 1 : ℕ) : ℝ))) ≤
          (2 : ℝ) ^ (β * (M (z + c) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hcast : (((2 ^ (k - r) * (L + 1) : ℕ) : ℝ)) ≤ (M (z + c) : ℝ) := by
          exact_mod_cast hMge
        push_cast at hcast ⊢; nlinarith
      have h1' : (2 : ℝ) ^ (k - r) * ((2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1) ≤
          (2 : ℝ) ^ (((2 ^ (k - r) : ℕ) : ℝ) * (β * ((L + 1 : ℕ) : ℝ))) - 1 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
      linarith
    calc
      (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) * ((2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1)
          = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ r * ((2 : ℝ) ^ (k - r) *
              ((2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num), ← mul_assoc, ← mul_assoc,
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; rw [Nat.cast_sub hr_le]; ring
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ _w ∈ S_pts,
            ((2 : ℝ) ^ (k - r : ℕ)) * ((2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1) := by
        rw [Finset.sum_const, hSpts_card, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ w ∈ S_pts, ((2 : ℝ) ^ (β * (M w : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (by positivity)
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ w : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M w : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left hsum_sub (by positivity)
  have hexp_ge : 0 ≤ β * ((L + 1 : ℕ) : ℝ) - ((n : ℝ) - (k : ℝ)) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have h1 : (L : ℝ) * (1 - R) - ((L : ℝ) + 1) * Real.qaryEntropyBase 2 ρ -
        (3 / 2 : ℝ) * ((L : ℝ) + 1) * α ≥ 0 := by
      have hR' : ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ + 3 * α ≤ 1 - R := by
        dsimp only [R]; linarith
      have hmul := mul_le_mul_of_nonneg_left hR' hL_pos.le
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hL_pos.ne'] at hmul
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have h2 : β * ((L + 1 : ℕ) : ℝ) - ((n : ℝ) - (k : ℝ)) =
        (n : ℝ) * ((L : ℝ) * (1 - R) - ((L : ℝ) + 1) * Real.qaryEntropyBase 2 ρ -
          (3 / 2 : ℝ) * ((L : ℝ) + 1) * α) := by
      dsimp only [β, γ, R]; push_cast; field_simp [hn_pos.ne']; ring
    rw [h2]; exact mul_nonneg hn_pos.le h1
  have hβL_ge1 : 1 ≤ β * ((L + 1 : ℕ) : ℝ) := by
    have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + 1)
    dsimp only [β]; nlinarith
  have hhalf_pow : (1 / 2 : ℝ) * (2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1 := by
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hβL_ge1
    linarith
  have hEk_gt_half :
      (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ w : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M w : ℝ)) - 1) := by
    calc
      (1 / 2 : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (0 : ℝ) := by simp
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ) - ((n : ℝ) - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge)
          (by norm_num)
      _ = (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ))) := by
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ ((k : ℝ) - (n : ℝ))) (1 / 2 : ℝ), mul_assoc,
          mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2; ring
      _ ≤ (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) * ((2 : ℝ) ^ (β * ((L + 1 : ℕ) : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left hhalf_pow (by positivity)
      _ ≤ _ := hEk_ge
  have hτ_lt_half : (2 : ℝ) ^ (-α * (n : ℝ)) < 1 / 2 := by
    calc (2 : ℝ) ^ (-α * (n : ℝ)) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 4 := by norm_num
    _ < 1 / 2 := by norm_num
  linarith

/-- **Li–Wootters (2021) Binary RLC List-Decoding Probability Bound**:
for `0 < ρ < 1/2`, `1 ≤ L`, `0 < α`, `k ≤ n`, if `k / n ≤ 1 - ((L + 1) / L) * h_2(ρ) - 3 α`,
`n * 2 ^ (-α * n) ≤ 1`, and `2 ≤ α * n`, then
`rlcProb (ZMod 2) n k (notListDecodableProp (ZMod 2) n ρ L) ≤ 2 * k * 2 ^ (-(α / 2) * n)`. -/
theorem liWootters_rlcProb_le {n k L : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hL : 1 ≤ L)
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hα : 0 < α)
    (hR : (k : ℝ) / (n : ℝ) ≤ 1 - ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ - 3 * α)
    (hn_small : (n : ℝ) * (2 : ℝ) ^ (-α * (n : ℝ)) ≤ 1)
    (hn_large : 2 ≤ α * (n : ℝ)) :
    rlcProb (ZMod 2) n k (notListDecodableProp (ZMod 2) n ρ L) ≤
      2 * (k : ℝ) * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let R : ℝ := (k : ℝ) / (n : ℝ)
  let γ : ℝ := 1 - Real.qaryEntropyBase 2 ρ - R - (3 / 2 : ℝ) * α
  let β : ℝ := γ * (n : ℝ)
  let τ : ℝ := (2 : ℝ) ^ (-α * (n : ℝ))
  have hγ_pos : α ≤ γ := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hh_nn : 0 ≤ Real.qaryEntropyBase 2 ρ :=
      Real.qaryEntropyBase_nonneg 2 hρ0.le (by linarith)
    have hmul : (1 : ℝ) ≤ (L + 1 : ℝ) / (L : ℝ) := by
      rw [one_le_div hL_pos]; linarith
    dsimp only [γ, R]
    nlinarith
  have hβ_pos : 0 ≤ β := by dsimp only [β]; nlinarith
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  let M : ∀ {i : ℕ}, Matrix (Fin i) (Fin n) (ZMod 2) → (Fin n → ZMod 2) → ℕ :=
    fun G z ↦ (Finset.univ.filter fun u ↦ (hammingDist (Matrix.vecMul u G) z : ℝ) ≤
      ρ * (n : ℝ)).card
  let E : ∀ {i : ℕ}, Matrix (Fin i) (Fin n) (ZMod 2) → ℝ :=
    fun G ↦ ((2 : ℝ) ^ n)⁻¹ * ∑ z : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M G z : ℝ)) - 1)
  have hE_nonneg : ∀ {i : ℕ} (G : Matrix (Fin i) (Fin n) (ZMod 2)), 0 ≤ E G := by
    intro i G
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦ ?_)
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ β * (M G z : ℝ))
    linarith
  have hsnoc_cast : ∀ {i : ℕ} (G : Matrix (Fin i) (Fin n) (ZMod 2)) (g : Fin n → ZMod 2)
      (r : Fin i) (j : Fin n),
      (Fin.snoc (α := fun _ ↦ Fin n → ZMod 2) G g) r.castSucc j = G r j := fun G g r j ↦
    congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin n → ZMod 2) g G r) j
  have hsnoc_last : ∀ {i : ℕ} (G : Matrix (Fin i) (Fin n) (ZMod 2)) (g : Fin n → ZMod 2)
      (j : Fin n),
      (Fin.snoc (α := fun _ ↦ Fin n → ZMod 2) G g) (Fin.last i) j = g j := fun G g j ↦
    congrFun (Fin.snoc_last (α := fun _ ↦ Fin n → ZMod 2) g G) j
  have hrec : ∀ {i : ℕ} (G : Matrix (Fin i) (Fin n) (ZMod 2)),
      ((2 : ℝ) ^ n)⁻¹ * ∑ g : Fin n → ZMod 2, E (Fin.snoc G g) = (E G) ^ 2 + 2 * E G := by
    intro i G
    have hM_snoc : ∀ (g z : Fin n → ZMod 2), M (Fin.snoc G g) z = M G z + M G (z + g) := by
      intro g z
      let S0 := Finset.univ.filter fun u : Fin (i + 1) → ZMod 2 ↦
        (hammingDist (Matrix.vecMul u (Fin.snoc G g)) z : ℝ) ≤ ρ * (n : ℝ) ∧ u (Fin.last i) = 0
      let S1 := Finset.univ.filter fun u : Fin (i + 1) → ZMod 2 ↦
        (hammingDist (Matrix.vecMul u (Fin.snoc G g)) z : ℝ) ≤ ρ * (n : ℝ) ∧ u (Fin.last i) = 1
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro u h0 h1
        have := (Finset.mem_filter.mp h0).2.2.symm.trans (Finset.mem_filter.mp h1).2.2
        exact zero_ne_one this
      have hunion :
          (Finset.univ.filter fun u : Fin (i + 1) → ZMod 2 ↦
            (hammingDist (Matrix.vecMul u (Fin.snoc G g)) z : ℝ) ≤ ρ * (n : ℝ)) = S0 ∪ S1 := by
        ext u
        simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          exact (hc (u (Fin.last i))).imp (fun h0 ↦ ⟨h, h0⟩) (fun h1 ↦ ⟨h, h1⟩)
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hS0 : S0.card = M G z := by
        refine Finset.card_bij (fun u _ ↦ fun j : Fin i ↦ u j.castSucc) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hd, hlast⟩ := (Finset.mem_filter.mp hu).2
          have hvm : Matrix.vecMul (fun j : Fin i ↦ u j.castSucc) G =
              Matrix.vecMul u (Fin.snoc G g) := by
            ext j
            simp only [Matrix.vecMul, dotProduct]
            rw [Fin.sum_univ_castSucc]
            simp [hsnoc_cast, hlast]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm.symm ▸ hd⟩
        · intro u₁ h₁ u₂ h₂ h
          ext j
          refine Fin.lastCases ?_ ?_ j
          · exact (Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm
          · intro r; exact congrFun h r
        · intro v hv
          refine ⟨Fin.snoc v 0, ?_, by ext r; simp [Fin.snoc_castSucc]⟩
          have hvm : Matrix.vecMul (Fin.snoc v 0) (Fin.snoc G g) = Matrix.vecMul v G := by
            ext j
            simp only [Matrix.vecMul, dotProduct]
            rw [Fin.sum_univ_castSucc]
            simp [hsnoc_cast]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hvm.symm ▸ (Finset.mem_filter.mp hv).2, by simp [Fin.snoc_last]⟩
      have hS1 : S1.card = M G (z + g) := by
        refine Finset.card_bij (fun u _ ↦ fun j : Fin i ↦ u j.castSucc) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hd, hlast⟩ := (Finset.mem_filter.mp hu).2
          have hvm : Matrix.vecMul u (Fin.snoc G g) =
              Matrix.vecMul (fun j : Fin i ↦ u j.castSucc) G + g := by
            ext j
            simp only [Matrix.vecMul, dotProduct, Pi.add_apply]
            rw [Fin.sum_univ_castSucc]
            simp [hsnoc_cast, hsnoc_last, hlast]
          have hdist : hammingDist (Matrix.vecMul (fun j : Fin i ↦ u j.castSucc) G) (z + g) =
              hammingDist (Matrix.vecMul u (Fin.snoc G g)) z := by
            rw [hvm]
            unfold hammingDist
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Pi.add_apply]
            constructor <;> intro hne heq
            · apply hne; rw [← heq]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            · apply hne; rw [heq]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist.symm ▸ hd⟩
        · intro u₁ h₁ u₂ h₂ h
          ext j
          refine Fin.lastCases ?_ ?_ j
          · exact (Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm
          · intro r; exact congrFun h r
        · intro v hv
          refine ⟨Fin.snoc v 1, ?_, by ext r; simp [Fin.snoc_castSucc]⟩
          have hvm : Matrix.vecMul (Fin.snoc v 1) (Fin.snoc G g) = Matrix.vecMul v G + g := by
            ext j
            simp only [Matrix.vecMul, dotProduct, Pi.add_apply]
            rw [Fin.sum_univ_castSucc]
            simp [hsnoc_cast, hsnoc_last]
          have hdist : hammingDist (Matrix.vecMul (Fin.snoc v 1) (Fin.snoc G g)) z =
              hammingDist (Matrix.vecMul v G) (z + g) := by
            rw [hvm]
            unfold hammingDist
            congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Pi.add_apply]
            constructor <;> intro hne heq
            · apply hne; rw [heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            · apply hne; rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hdist.symm ▸ (Finset.mem_filter.mp hv).2, by simp [Fin.snoc_last]⟩
      dsimp only [M]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hS0, hS1]
    have hpsi : ∀ (g z : Fin n → ZMod 2),
        (2 : ℝ) ^ (β * (M (Fin.snoc G g) z : ℝ)) - 1 =
          ((2 : ℝ) ^ (β * (M G z : ℝ)) - 1) * ((2 : ℝ) ^ (β * (M G (z + g) : ℝ)) - 1) +
            ((2 : ℝ) ^ (β * (M G z : ℝ)) - 1) + ((2 : ℝ) ^ (β * (M G (z + g) : ℝ)) - 1) := by
      intro g z
      rw [hM_snoc g z, Nat.cast_add, mul_add, Real.rpow_add (by norm_num)]
      ring
    dsimp only [E]
    simp_rw [hpsi]
    have hshift : ∀ z : Fin n → ZMod 2,
        ∑ g : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M G (z + g) : ℝ)) - 1) =
          ∑ w : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M G w : ℝ)) - 1) := fun z ↦
      Fintype.sum_equiv (Equiv.addLeft z) _ _ fun _ ↦ rfl
    have hsum1 :
        ∑ g : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
            (((2 : ℝ) ^ (β * (M G z : ℝ)) - 1) * ((2 : ℝ) ^ (β * (M G (z + g) : ℝ)) - 1) +
              ((2 : ℝ) ^ (β * (M G z : ℝ)) - 1) + ((2 : ℝ) ^ (β * (M G (z + g) : ℝ)) - 1)) =
          (∑ z : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M G z : ℝ)) - 1)) ^ 2 +
            2 * (2 : ℝ) ^ n * ∑ z : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M G z : ℝ)) - 1) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hshift, Finset.sum_const,
        Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← sq]
      rw [← Finset.mul_sum]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [← Finset.mul_sum, hsum1]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  have hE0 : E (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) ≤
    (2 : ℝ) ^ (-(R + (3 / 2 : ℝ) * α) * (n : ℝ)) := by
    let G₀ : Matrix (Fin 0) (Fin n) (ZMod 2) := 0
    have hM0 : ∀ z : Fin n → ZMod 2,
        M G₀ z = if (hammingNorm z : ℝ) ≤ ρ * (n : ℝ) then 1 else 0 := by
      intro z
      dsimp only [M]
      have hcard : Fintype.card (Fin 0 → ZMod 2) = 1 := by simp
      have h0 : ∀ u : Fin 0 → ZMod 2, Matrix.vecMul u G₀ = 0 := fun u ↦ by
        ext j; simp [Matrix.vecMul, dotProduct]
      by_cases hz : (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)
      · simp only [hz, ↓reduceIte]
        have huniv :
            (Finset.univ.filter fun u : Fin 0 → ZMod 2 ↦
              (hammingDist (Matrix.vecMul u G₀) z : ℝ) ≤ ρ * (n : ℝ)) = Finset.univ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0 u, hammingDist_zero_left, hz]
        rw [huniv, Finset.card_univ, hcard]
      · simp only [hz, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _
        rw [h0 u, hammingDist_zero_left]
        exact hz
    have hE0_eq : E G₀ =
        ((2 : ℝ) ^ n)⁻¹ *
          ((Finset.univ.filter fun z : Fin n →
            ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)).card : ℝ) *
          ((2 : ℝ) ^ β - 1) := by
      dsimp only [E]
      have hsum :
          ∑ z : Fin n → ZMod 2, ((2 : ℝ) ^ (β * (M G₀ z : ℝ)) - 1) =
            ((Finset.univ.filter fun z : Fin n →
              ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)).card : ℝ) *
              ((2 : ℝ) ^ β - 1) := by
        simp_rw [hM0, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun z : Fin n → ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ))]
        have h1 :
            ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)),
                ((2 : ℝ) ^ (β * (if (hammingNorm z : ℝ) ≤
                  ρ * (n : ℝ) then (1 : ℝ) else 0)) - 1) =
              ((Finset.univ.filter fun z : Fin n →
                ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)).card : ℝ) *
                ((2 : ℝ) ^ β - 1) := by
          refine (Finset.sum_congr (g := fun _ ↦ (2 : ℝ) ^ β - 1) rfl fun z hz ↦ ?_).trans ?_
          · have hzm := (Finset.mem_filter.mp hz).2
            simp [hzm]
          · rw [Finset.sum_const, nsmul_eq_mul]
        have h2 :
            ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ ¬(hammingNorm z : ℝ) ≤ ρ * (n : ℝ)),
                ((2 : ℝ) ^ (β * (if (hammingNorm z : ℝ) ≤
                  ρ * (n : ℝ) then (1 : ℝ) else 0)) - 1) = 0 := by
          refine Finset.sum_eq_zero fun z hz ↦ ?_
          have hzm := (Finset.mem_filter.mp hz).2
          simp [hzm]
        rw [h1, h2, add_zero]
      rw [hsum, mul_assoc]
    have hball :
        ((Finset.univ.filter fun z : Fin n → ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ρ) := by
      have hsub :
          (Finset.univ.filter fun z : Fin n → ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)) =
            TauCeti.hammingBall (0 : Fin n → ZMod 2) ⌊ρ * (n : ℝ)⌋₊ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_hammingBall,
          hammingDist_zero_left]
        exact ⟨fun h ↦ Nat.le_floor h, fun h ↦
          (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))⟩
      rw [hsub, TauCeti.card_hammingBall, ZMod.card]
      simpa using TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase (q := 2) (n := n)
        (by norm_num) hn ⟨hρ0.le, by norm_num; linarith⟩
    rw [hE0_eq]
    have h2β_le : (2 : ℝ) ^ β - 1 ≤ (2 : ℝ) ^ β := by linarith
    calc
      ((2 : ℝ) ^ n)⁻¹ *
          ((Finset.univ.filter fun z : Fin n →
            ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)).card : ℝ) *
          ((2 : ℝ) ^ β - 1)
          ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ρ) * (2 : ℝ) ^ β := by
        have h1 : ((2 : ℝ) ^ n)⁻¹ *
            ((Finset.univ.filter fun z : Fin n →
              ZMod 2 ↦ (hammingNorm z : ℝ) ≤ ρ * (n : ℝ)).card : ℝ) ≤
            ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 ρ) :=
          mul_le_mul_of_nonneg_left hball (by positivity)
        exact mul_le_mul h1 h2β_le (by
          have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hβ_pos; linarith) (by positivity)
      _ = (2 : ℝ) ^ (-(R + (3 / 2 : ℝ) * α) * (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; dsimp only [β, γ, R]; ring
  let prefixMat : ∀ {m : ℕ} (j : ℕ) (hj : j ≤ m),
      Matrix (Fin m) (Fin n) (ZMod 2) → Matrix (Fin j) (Fin n) (ZMod 2) :=
    fun j hj G r ↦ G (r.castLE hj)
  let A_ev : ∀ (i : ℕ), Matrix (Fin i) (Fin n) (ZMod 2) → Prop :=
    fun i G ↦ ∀ (j : ℕ) (hj : j ≤ i), E (prefixMat j hj G) ≤ τ
  have hstop : ∀ (i : ℕ),
      ((2 : ℝ) ^ (i * n))⁻¹ *
        ∑ G : Matrix (Fin i) (Fin n) (ZMod 2),
          (if ∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G) ≤ τ then E G else 0) ≤
        (2 + τ) ^ i * E (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) := by
    intro i
    induction i with
    | zero =>
      simp only [zero_mul, pow_zero, inv_one, one_mul]
      have huniv : (Finset.univ : Finset (Matrix (Fin 0) (Fin n) (ZMod 2))) = {0} := by
        ext G; simp [Subsingleton.elim G 0]
      rw [huniv, Finset.sum_singleton]; simp
    | succ i ih =>
      let eSnoc : Matrix (Fin (i + 1)) (Fin n) (ZMod 2) ≃
          Matrix (Fin i) (Fin n) (ZMod 2) × (Fin n → ZMod 2) :=
        { toFun := fun G ↦ (prefixMat i (Nat.le_succ i) G, G (Fin.last i))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun G ↦ by
            ext r j
            refine Fin.lastCases ?_ ?_ r
            · exact hsnoc_last (prefixMat i (Nat.le_succ i) G) (G (Fin.last i)) j
            · intro t
              exact (hsnoc_cast (prefixMat i (Nat.le_succ i) G) (G (Fin.last i)) t j).trans rfl
          right_inv := fun ⟨G', g⟩ ↦ by
            refine Prod.ext ?_ ?_
            · ext r j; exact hsnoc_cast G' g r j
            · ext j; exact hsnoc_last G' g j }
      have hsum_eq :
          ∑ G : Matrix (Fin (i + 1)) (Fin n) (ZMod 2),
            (if ∀ (j : ℕ) (hj : j < i + 1), E (prefixMat j hj.le G) ≤ τ then E G else 0) =
          ∑ G' : Matrix (Fin i) (Fin n) (ZMod 2),
            (if A_ev i G' then ∑ g : Fin n → ZMod 2, E (Fin.snoc G' g) else 0) := by
        rw [← Fintype.sum_equiv eSnoc.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun G' _ ↦ ?_
        have hcond : ∀ g : Fin n → ZMod 2,
            (∀ (j : ℕ) (hj : j < i + 1), E (prefixMat j hj.le (Fin.snoc G' g)) ≤ τ) ↔
              A_ev i G' := by
          intro g
          constructor
          · intro h j hj
            have h1 := h j (Nat.lt_succ_of_le hj)
            have heq : prefixMat j (Nat.le_succ_of_le hj) (Fin.snoc G' g) = prefixMat j hj G' := by
              ext r c
              exact hsnoc_cast G' g (r.castLE hj) c
            rwa [heq] at h1
          · intro h j hj
            have hj' : j ≤ i := Nat.le_of_lt_succ hj
            have heq : prefixMat j hj.le (Fin.snoc G' g) = prefixMat j hj' G' := by
              ext r c
              exact hsnoc_cast G' g (r.castLE hj') c
            rw [heq]; exact h j hj'
        by_cases hA : A_ev i G'
        · simp only [hA, ↓reduceIte]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hg := (hcond g).mpr hA
          change (if ∀ (j : ℕ) (hj : j < i + 1), E (prefixMat j hj.le (Fin.snoc G' g)) ≤ τ
            then E (Fin.snoc G' g) else 0) = E (Fin.snoc G' g)
          split_ifs; rfl
        · simp only [hA, ↓reduceIte]
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          have hg := mt (hcond g).mp hA
          change (if ∀ (j : ℕ) (hj : j < i + 1), E (prefixMat j hj.le (Fin.snoc G' g)) ≤ τ
            then E (Fin.snoc G' g) else 0) = 0
          split_ifs; rfl
      rw [hsum_eq]
      have hstep :
          ((2 : ℝ) ^ ((i + 1) * n))⁻¹ *
            ∑ G' : Matrix (Fin i) (Fin n) (ZMod 2),
              (if A_ev i G' then ∑ g : Fin n → ZMod 2, E (Fin.snoc G' g) else 0) ≤
          (2 + τ) * (((2 : ℝ) ^ (i * n))⁻¹ *
            ∑ G' : Matrix (Fin i) (Fin n) (ZMod 2),
              (if ∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G') ≤ τ then E G' else 0)) := by
        have hpow : ((2 : ℝ) ^ ((i + 1) * n))⁻¹ = ((2 : ℝ) ^ (i * n))⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
          rw [← mul_inv, ← pow_add]; congr 2; ring
        rw [hpow, mul_assoc]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun G' _ ↦ ?_
        by_cases hA : A_ev i G'
        · have hA_prev : ∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G') ≤ τ :=
            fun j hj ↦ hA j hj.le
          simp only [hA, ↓reduceIte]
          split_ifs
          have hEi : E G' ≤ τ := by
            have := hA i (le_refl i)
            have heq : prefixMat i (le_refl i) G' = G' := by ext r c; rfl
            rwa [heq] at this
          have hinner : ((2 : ℝ) ^ n)⁻¹ * ∑ g : Fin n → ZMod 2, E (Fin.snoc G' g) ≤
              (2 + τ) * E G' := by
            rw [hrec G']; have := hE_nonneg G'; nlinarith
          have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (i * n))⁻¹ := by positivity
          calc
            ((2 : ℝ) ^ (i * n))⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ g, E (Fin.snoc G' g))
                ≤ ((2 : ℝ) ^ (i * n))⁻¹ * ((2 + τ) * E G') :=
              mul_le_mul_of_nonneg_left hinner hinv_nn
            _ = (2 + τ) * (((2 : ℝ) ^ (i * n))⁻¹ * E G') := by ring
        · simp only [hA, ↓reduceIte, mul_zero]
          have hnn : 0 ≤ (if ∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G') ≤
            τ then E G' else 0) := by
            split_ifs
            · exact hE_nonneg G'
            · exact le_refl 0
          positivity
      refine hstep.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by linarith)
  have h2tau : (2 + τ) ^ k ≤ 2 * (2 : ℝ) ^ k := by
    have hktau : (k : ℝ) * τ ≤ 1 := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      exact (mul_le_mul_of_nonneg_right hk_le hτ_pos.le).trans hn_small
    have h1 : (2 + τ) ^ k = (2 : ℝ) ^ k * (1 + τ / 2) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [h1, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (1 + τ / 2) ^ k ≤ (Real.exp (τ / 2)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (τ / 2)]) k
      _ = Real.exp ((k : ℝ) * (τ / 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := by
        have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [Real.exp_neg] at h
        have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hinv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
        have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp hinv
        linarith
  have hbad_imp : ∀ G : Matrix (Fin k) (Fin n) (ZMod 2),
      notListDecodableProp (ZMod 2) n ρ L (rowSpan G) → ¬ A_ev k G := by
    intro G hnot hA
    have hEk : E G ≤ τ := by
      have := hA k (le_refl k)
      have heq : prefixMat k (le_refl k) G = G := by ext r c; rfl
      rwa [heq] at this
    exact not_lt_of_ge hEk (liWootters_bad_potential_gt hn hL hρ0 hρ1 hα hR hn_large G hnot)
  have hE0_le_τ : E (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) ≤ τ := by
    refine hE0.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hR0 : 0 ≤ R := by dsimp only [R]; positivity
    nlinarith
  have hcover :
      (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) (ZMod 2) ↦
          notListDecodableProp (ZMod 2) n ρ L (rowSpan G)) ⊆
        (Finset.Icc 1 k).biUnion fun i ↦
          Finset.univ.filter fun G : Matrix (Fin k) (Fin n) (ZMod 2) ↦
            ∃ hi : i ≤ k, (∀ (j : ℕ) (hj : j < i), E (prefixMat j (hj.le.trans hi) G) ≤ τ) ∧
              τ < E (prefixMat i hi G) := by
    intro G hG
    have hnotA : ¬ A_ev k G := hbad_imp G (Finset.mem_filter.mp hG).2
    simp only [A_ev, not_forall, not_le] at hnotA
    let S_viol : Set ℕ := {i | ∃ hi : i ≤ k, τ < E (prefixMat i hi G)}
    have hSne : S_viol.Nonempty := by obtain ⟨j, hj, hgt⟩ := hnotA; exact ⟨j, hj, hgt⟩
    let i₀ := Nat.find hSne
    obtain ⟨hi₀, hgt₀⟩ := Nat.find_spec hSne
    have hi₀_pos : 1 ≤ i₀ := by
      by_contra h0
      have hz : i₀ = 0 := by omega
      have hgt0 : ∀ (j : ℕ) (hj : j ≤ k), j = 0 → E (prefixMat j hj G) ≤ τ := by
        rintro _ hj rfl
        have h0eq : prefixMat 0 hj G = (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) := by
          ext r c; exact Fin.elim0 r
        rw [h0eq]; exact hE0_le_τ
      linarith [hgt0 i₀ hi₀ hz]
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_Icc.mpr ⟨hi₀_pos, hi₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀, ?_, hgt₀⟩⟩
    intro j hj; by_contra hnot; exact Nat.find_min hSne hj ⟨hj.le.trans hi₀, not_le.mp hnot⟩
  have hslice : ∀ i ∈ Finset.Icc 1 k,
      (((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) (ZMod 2) ↦
          ∃ hi : i ≤ k, (∀ (j : ℕ) (hj : j < i), E (prefixMat j (hj.le.trans hi) G) ≤ τ) ∧
            τ < E (prefixMat i hi G)).card : ℝ) /
        (Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) : ℝ)) ≤
        2 * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) := by
    intro i hi_mem
    have hik : i ≤ k := (Finset.mem_Icc.mp hi_mem).2
    let S_i := Finset.univ.filter fun G' : Matrix (Fin i) (Fin n) (ZMod 2) ↦
      (∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G') ≤ τ) ∧ τ < E G'
    have hcard_proj :
        (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) (ZMod 2) ↦
            ∃ hi : i ≤ k, (∀ (j : ℕ) (hj : j < i), E (prefixMat j (hj.le.trans hi) G) ≤ τ) ∧
              τ < E (prefixMat i hi G)).card =
          S_i.card * 2 ^ ((k - i) * n) := by
      have hbij :
          (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) (ZMod 2) ↦
              ∃ hi : i ≤ k, (∀ (j : ℕ) (hj : j < i), E (prefixMat j (hj.le.trans hi) G) ≤ τ) ∧
                τ < E (prefixMat i hi G)).card =
            (S_i ×ˢ (Finset.univ : Finset (Matrix (Fin (k - i)) (Fin n) (ZMod 2)))).card := by
        refine Finset.card_bij
          (fun G _ ↦ (prefixMat i hik G, fun r c ↦ G ⟨i + r.val, by omega⟩ c)) ?_ ?_ ?_
        · intro G hG
          obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hG).2
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
            Finset.mem_univ _⟩
        · intro G₁ _ G₂ _ h
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          ext r c
          by_cases hr : r.val < i
          · exact congrFun (congrFun h1 ⟨r.val, hr⟩) c
          · have := congrFun (congrFun h2 ⟨r.val - i, by omega⟩) c
            have hidx : (⟨i + (r.val - i), by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
            simpa [hidx] using this
        · rintro ⟨G', H⟩ hp
          have hG' := (Finset.mem_product.mp hp).1
          let G : Matrix (Fin k) (Fin n) (ZMod 2) := fun r c ↦
            if h : r.val < i then G' ⟨r.val, h⟩ c else H ⟨r.val - i, by omega⟩ c
          refine ⟨G, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, ?_, ?_⟩
            · intro j hj
              have heq : prefixMat j (hj.le.trans hik) G = prefixMat j hj.le G' := by
                ext r c
                have hr : (r.castLE (hj.le.trans hik)).val < i :=
                  Nat.lt_of_lt_of_le r.isLt hj.le
                change (if h : (r.castLE (hj.le.trans hik)).val < i then G' ⟨_, h⟩ c
                  else H ⟨_, _⟩ c) = G' (r.castLE hj.le) c
                simp only [hr, ↓reduceDIte]; rfl
              rw [heq]; exact (Finset.mem_filter.mp hG').2.1 j hj
            · have heq : prefixMat i hik G = G' := by
                ext r c
                have hr : (r.castLE hik).val < i := r.isLt
                change (if h : (r.castLE hik).val < i then G' ⟨_, h⟩ c else H ⟨_, _⟩ c) = G' r c
                simp only [hr, ↓reduceDIte]; rfl
              rw [heq]; exact (Finset.mem_filter.mp hG').2.2
          · refine Prod.ext ?_ ?_
            · ext r c
              have hr : (r.castLE hik).val < i := r.isLt
              change (if h : (r.castLE hik).val < i then G' ⟨_, h⟩ c else H ⟨_, _⟩ c) = G' r c
              simp only [hr, ↓reduceDIte]; rfl
            · ext r c
              have hnotlt : ¬ (i + r.val < i) := by omega
              change (if h : (⟨i + r.val, by omega⟩ : Fin k).val < i then G' ⟨_, h⟩ c
                else H ⟨_, _⟩ c) = H r c
              simp only [hnotlt, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
      have hcard_mat :
          Fintype.card (Matrix (Fin (k - i)) (Fin n) (ZMod 2)) = 2 ^ ((k - i) * n) := by
        change Fintype.card (Fin (k - i) → Fin n → ZMod 2) = _
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm n]
      rw [hbij, Finset.card_product, Finset.card_univ, hcard_mat]
    have hprob_eq :
        (((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) (ZMod 2) ↦
            ∃ hi : i ≤ k, (∀ (j : ℕ) (hj : j < i), E (prefixMat j (hj.le.trans hi) G) ≤ τ) ∧
              τ < E (prefixMat i hi G)).card : ℝ) /
          (Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) : ℝ)) =
        ((2 : ℝ) ^ (i * n))⁻¹ * (S_i.card : ℝ) := by
      rw [hcard_proj]
      have htot : (Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) : ℝ) = (2 : ℝ) ^ (k * n) := by
        have h : Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) = 2 ^ (k * n) := by
          change Fintype.card (Fin k → Fin n → ZMod 2) = _
          rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
            ← pow_mul, mul_comm n]
        exact_mod_cast h
      rw [htot]; push_cast
      have hmul : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ (i * n) * (2 : ℝ) ^ ((k - i) * n) := by
        rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hik]
      rw [hmul]
      have h1 : (2 : ℝ) ^ (i * n) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ ((k - i) * n) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hprob_eq]
    have hmarkov :
        (((2 : ℝ) ^ (i * n))⁻¹ * (S_i.card : ℝ)) * τ ≤
          (2 + τ) ^ i * E (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) := by
      have h1 : τ * (S_i.card : ℝ) ≤
          ∑ G' : Matrix (Fin i) (Fin n) (ZMod 2),
            (if ∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G') ≤ τ then E G' else 0) := by
        calc
          τ * (S_i.card : ℝ) = ∑ _G' ∈ S_i, τ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ G' ∈ S_i, E G' := Finset.sum_le_sum fun G' hG' ↦ (Finset.mem_filter.mp hG').2.2.le
          _ = ∑ G' ∈ S_i,
                (if ∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G') ≤ τ then E G' else 0) :=
            Finset.sum_congr rfl fun G' hG' ↦ by
              have h1 := (Finset.mem_filter.mp hG').2.1
              split_ifs; rfl
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun G' ↦ by
            split_ifs
            · exact hE_nonneg G'
            · exact le_refl 0
      calc
        (((2 : ℝ) ^ (i * n))⁻¹ * (S_i.card : ℝ)) * τ =
          ((2 : ℝ) ^ (i * n))⁻¹ * (τ * (S_i.card : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ (i * n))⁻¹ *
              ∑ G' : Matrix (Fin i) (Fin n) (ZMod 2),
                (if ∀ (j : ℕ) (hj : j < i), E (prefixMat j hj.le G') ≤ τ then E G' else 0) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (2 + τ) ^ i * E (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) := hstop i
    have hpow_mono : (2 + τ) ^ i ≤ (2 + τ) ^ k := pow_le_pow_right₀ (by linarith) hik
    have hbound_top :
        (2 + τ) ^ i * E (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) ≤
          2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * α * (n : ℝ)) := by
      calc
        (2 + τ) ^ i * E (0 : Matrix (Fin 0) (Fin n) (ZMod 2))
            ≤ (2 + τ) ^ k * (2 : ℝ) ^ (-(R + (3 / 2 : ℝ) * α) * (n : ℝ)) :=
          mul_le_mul hpow_mono hE0 (hE_nonneg _) (by positivity)
        _ ≤ (2 * (2 : ℝ) ^ k) * (2 : ℝ) ^ (-(R + (3 / 2 : ℝ) * α) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h2tau (by positivity)
        _ = 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * α * (n : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
          congr 2; dsimp only [R]; field_simp [hn_pos.ne']; ring
    refine ((le_div_iff₀ hτ_pos).mpr (hmarkov.trans hbound_top)).trans (le_of_eq ?_)
    dsimp only [τ]; rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]; congr 2; ring
  have hsum_prob :
      rlcProb (ZMod 2) n k (notListDecodableProp (ZMod 2) n ρ L) ≤
        ∑ i ∈ Finset.Icc 1 k,
          (((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) (ZMod 2) ↦
            ∃ hi : i ≤ k, (∀ (j : ℕ) (hj : j < i), E (prefixMat j (hj.le.trans hi) G) ≤ τ) ∧
              τ < E (prefixMat i hi G)).card : ℝ) /
            (Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) : ℝ)) := by
    rw [rlcProb_eq_card_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc
    rlcProb (ZMod 2) n k (notListDecodableProp (ZMod 2) n ρ L)
        ≤ ∑ _i ∈ Finset.Icc 1 k, (2 * (2 : ℝ) ^ (-(α / 2) * (n : ℝ))) :=
      hsum_prob.trans (Finset.sum_le_sum hslice)
    _ = ((Finset.Icc 1 k).card : ℝ) * (2 * (2 : ℝ) ^ (-(α / 2) * (n : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (k : ℝ) * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) := by
      rw [Nat.card_Icc, show k + 1 - 1 = k by omega]; ring

/-- **Li–Wootters (2021) Binary RLC List-Decoding Probability Bound** (without the redundant
`k ≤ n` hypothesis, which follows from `hR`, `hn`, `hL`, `hρ0`, `hρ1`, and `hα`). -/
theorem liWootters_rlcProb_le' {n k L : ℕ} (hn : 0 < n) (hL : 1 ≤ L)
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hα : 0 < α)
    (hR : (k : ℝ) / (n : ℝ) ≤ 1 - ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ - 3 * α)
    (hn_small : (n : ℝ) * (2 : ℝ) ^ (-α * (n : ℝ)) ≤ 1)
    (hn_large : 2 ≤ α * (n : ℝ)) :
    rlcProb (ZMod 2) n k (notListDecodableProp (ZMod 2) n ρ L) ≤
      2 * (k : ℝ) * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_nn : 0 ≤ Real.qaryEntropyBase 2 ρ :=
    Real.qaryEntropyBase_nonneg 2 hρ0.le (by linarith)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hdiv : 0 ≤ ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ := by positivity
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by
    have h1 : (k : ℝ) / (n : ℝ) ≤ 1 := by linarith
    rwa [div_le_one hn_pos] at h1
  have hkn : k ≤ n := by exact_mod_cast hk_le
  exact liWootters_rlcProb_le hn hkn hL hρ0 hρ1 hα hR hn_small hn_large

/-- **Li–Wootters (2021) Binary RLC List-Decoding Threshold**:
`1 - ((L + 1) / L) * h_2(ρ) - 3 α ≤ rlcThreshold (ZMod 2) n (notListDecodableProp (ZMod 2) n ρ L)`
whenever `4 * n * 2 ^ (-(α / 2) * n) < 1` and `2 ≤ α * n`. -/
theorem rlcThreshold_notListDecodable_zmod2_ge {n L : ℕ} (hn : 0 < n) (hL : 1 ≤ L)
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hα : 0 < α)
    (hn_tail : 4 * (n : ℝ) * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) < 1)
    (hn_large : 2 ≤ α * (n : ℝ)) :
    1 - ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ - 3 * α ≤
      rlcThreshold (ZMod 2) n (notListDecodableProp (ZMod 2) n ρ L) := by
  have hle1 : 1 - ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ - 3 * α ≤ 1 := by
    have hh : 0 ≤ Real.qaryEntropyBase 2 ρ :=
      Real.qaryEntropyBase_nonneg 2 hρ0.le (by linarith)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hdiv : 0 ≤ ((L + 1 : ℝ) / (L : ℝ)) * Real.qaryEntropyBase 2 ρ := by positivity
    linarith
  refine le_rlcThreshold_of_forall_lt hle1 fun k hkn hlt ↦ ?_
  have hn_small : (n : ℝ) * (2 : ℝ) ^ (-α * (n : ℝ)) ≤ 1 := by
    have hpow : (2 : ℝ) ^ (-α * (n : ℝ)) ≤ (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h1 : (n : ℝ) * (2 : ℝ) ^ (-α * (n : ℝ)) ≤ (n : ℝ) * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(α / 2) * (n : ℝ))]
  have hprob := liWootters_rlcProb_le hn hkn hL hρ0 hρ1 hα hlt.le hn_small hn_large
  have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have h1 : 2 * (k : ℝ) * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) ≤
      2 * (n : ℝ) * (2 : ℝ) ^ (-(α / 2) * (n : ℝ)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  linarith

end LiWootters

end PaperLib.InformationTheory.Coding
