module

public import PaperLib.Combinatorics.Young.ResidueQuotient
public import PaperLib.Combinatorics.Young.SelfConjugate
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula

import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Classification of 2-Cores, the 2-Core Tower, and Macdonald's 2-Adic Valuation Formula

Classification of $2$-core Young diagrams and integer partitions, the $t$-quotient hook-length
divisibility bijection, the $2$-core tower and $2^k$-core truncations, and Macdonald's $2$-adic
valuation formula for the number of standard Young tableaux `f^μ`.
-/

public section

open scoped BigOperators Finset

namespace YoungDiagram

/-! ### 1. Classification of 2-cores as staircase diagrams -/

/-- The standard staircase map `r ↦ YoungDiagram.staircase r` is injective. -/
theorem staircase_injective : Function.Injective staircase := fun _ _ h ↦ by
  simpa only [colLen_zero_staircase] using congrArg (fun ν : YoungDiagram ↦ ν.colLen 0) h

@[simp, grind =] theorem staircase_inj {r₁ r₂ : ℕ} : staircase r₁ = staircase r₂ ↔ r₁ = r₂ :=
  staircase_injective.eq_iff

/-- The first-column $\beta$-set of `staircase r` is `{1, 3, ..., 2r - 1}`. -/
theorem betaSet_staircase (r : ℕ) :
    (staircase r).betaSet = (Finset.range r).image (fun k ↦ 2 * k + 1) := by
  ext h; simp only [mem_betaSet_iff, colLen_zero_staircase, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [firstColHook_eq_rowLen_add (by simp [hi]), colLen_zero_staircase, staircase_def,
      rowLen_shiftedStaircase, ite_eq_left hi, zero_add]
    exact ⟨r - 1 - i, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩; refine ⟨r - 1 - k, by omega, ?_⟩
    rw [firstColHook_eq_rowLen_add (by rw [colLen_zero_staircase]; omega), colLen_zero_staircase,
      staircase_def, rowLen_shiftedStaircase, ite_eq_left (by omega : r - 1 - k < r), zero_add]
    omega

/-- Every standard staircase Young diagram `staircase r` is a $2$-core. -/
theorem isCore_staircase_two (r : ℕ) : (staircase r).IsCore 2 := by
  intro ⟨i, j⟩ hc
  have hi : i < r := by simpa [colLen_zero_staircase] using lt_colLen_zero_of_mem hc
  have hj : j < r - i := by
    simpa [staircase_def, rowLen_shiftedStaircase, ite_eq_left hi] using mem_iff_lt_rowLen.mp hc
  have hcol : (staircase r).colLen j = r - j := by
    rw [(isSelfConjugate_staircase r).colLen_eq_rowLen j, staircase_def, rowLen_shiftedStaircase,
      ite_eq_left (by omega : j < r), zero_add]
  have hrow : (staircase r).rowLen i = r - i := by
    rw [staircase_def, rowLen_shiftedStaircase, ite_eq_left hi, zero_add]
  rw [hookLength_def, armLength_def, legLength_def, hrow, hcol]; omega
private theorem sub_two_mul_mem_of_sub_two_closed {B : Finset ℕ}
    (hsub : ∀ h ∈ B, 2 < h → h - 2 ∈ B) : ∀ d h : ℕ, h ∈ B → 2 * d < h → h - 2 * d ∈ B
  | 0, _, hh, _ => by simpa using hh
  | d + 1, h, hh, _ => by
    have hmem := sub_two_mul_mem_of_sub_two_closed hsub d h hh (by omega)
    simpa only [Nat.mul_add, Nat.mul_one, ← Nat.sub_sub] using hsub (h - 2 * d) hmem (by omega)
private theorem odd_sub_two_closed_eq_image {B : Finset ℕ}
    (hodd : ∀ h ∈ B, ¬ 2 ∣ h) (hsub : ∀ h ∈ B, 2 < h → h - 2 ∈ B) :
    B = (Finset.range B.card).image (fun k ↦ 2 * k + 1) := by
  classical
  have hex : ∃ m : ℕ, 2 * m + 1 ∉ B := ⟨B.sup id + 1, fun hmem ↦ by
    have hle := Finset.le_sup (f := id) hmem; dsimp only [id] at hle; omega⟩
  let m := Nat.find hex; have hm_not := Nat.find_spec hex
  have hm_mem : ∀ k < m, 2 * k + 1 ∈ B := fun k hk ↦ by
    by_contra hnot; exact Nat.lt_le_asymm hk (Nat.find_min' hex hnot)
  have hlt_m : ∀ h ∈ B, h < 2 * m + 1 := fun h hh ↦ by
    by_contra hge; have := hodd h hh; let d := (h - (2 * m + 1)) / 2
    rcases eq_or_ne d 0 with _ | _
    · exact hm_not ((by omega : h = 2 * m + 1) ▸ hh)
    · exact hm_not ((by omega : h - 2 * d = 2 * m + 1) ▸
        sub_two_mul_mem_of_sub_two_closed hsub d h hh (by omega))
  have hB : B = (Finset.range m).image (fun k ↦ 2 * k + 1) := by
    ext h; simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨fun hh ↦ ?_, fun ⟨k, hk, heq⟩ ↦ heq ▸ hm_mem k hk⟩
    have := hodd h hh; have := hlt_m h hh; exact ⟨h / 2, by omega, by omega⟩
  rwa [show B.card = m by
    rw [hB, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]]

/-- **Classification of $2$-core Young diagrams**: `μ` is a $2$-core iff `μ = staircase r`. -/
theorem isCore_two_iff_exists_staircase (μ : YoungDiagram) :
    μ.IsCore 2 ↔ ∃ r : ℕ, μ = staircase r := by
  refine ⟨fun hcore ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ isCore_staircase_two r⟩
  obtain ⟨hndvd, hsub⟩ := (isCore_iff_betaSet (by decide : 0 < 2)).mp hcore; exact ⟨μ.betaSet.card,
    eq_of_betaSet_eq ((odd_sub_two_closed_eq_image hndvd hsub).trans (betaSet_staircase _).symm)⟩

/-- **Unique classification of $2$-core Young diagrams**. -/
theorem isCore_two_iff_existsUnique_staircase (μ : YoungDiagram) :
    μ.IsCore 2 ↔ ∃! r : ℕ, μ = staircase r := by
  rw [isCore_two_iff_exists_staircase]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr, fun _ hr' ↦ staircase_injective (hr'.symm.trans hr)⟩,
    fun ⟨r, hr, _⟩ ↦ ⟨r, hr⟩⟩

/-- Every $2$-core Young diagram is self-conjugate. -/
theorem isCore_two_isSelfConjugate {μ : YoungDiagram} (hμ : μ.IsCore 2) : μ.IsSelfConjugate := by
  obtain ⟨r, rfl⟩ := (isCore_two_iff_exists_staircase μ).mp hμ; exact isSelfConjugate_staircase r

/-- Every $2$-core Young diagram equals its own transpose. -/
theorem transpose_eq_self_of_isCore_two {μ : YoungDiagram} (hμ : μ.IsCore 2) : μ.transpose = μ :=
  isSelfConjugate_iff.mp (isCore_two_isSelfConjugate hμ)
private theorem mem_staircase_iff {r : ℕ} {c : ℕ × ℕ} : c ∈ staircase r ↔ c.1 + c.2 < r := by
  rw [mem_iff_lt_rowLen, staircase_def, rowLen_shiftedStaircase]; split_ifs <;> omega
private theorem residueCount_two_staircase_succ (r s : ℕ) : (staircase (r + 1)).residueCount 2 s =
    (staircase r).residueCount 2 s + if s = r % 2 then r + 1 else 0 := by
  have hcells : (staircase (r + 1)).cells =
      (staircase r).cells ∪ (Finset.range (r + 1)).image (fun i ↦ (i, r - i)) := by
    ext ⟨i, j⟩
    simp only [mem_cells, mem_staircase_iff, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    refine ⟨fun h ↦ (lt_or_ge (i + j) r).imp id
      fun _ ↦ ⟨i, by omega, Prod.ext rfl (by omega)⟩, ?_⟩
    rintro (h | ⟨w, hw, heq⟩)
    · omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; omega
  have hdisj : Disjoint (staircase r).cells
      ((Finset.range (r + 1)).image (fun i ↦ (i, r - i))) := by
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2; rw [mem_cells, mem_staircase_iff] at h1
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h2; rw [Finset.mem_range] at hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; omega
  have hres : ∀ i ≤ r, cellResidue 2 (i, r - i) = r % 2 := fun i hi ↦ by
    rw [cellResidue_def]; dsimp only
    have h1 : (((r - i : ℕ) : ℤ) - (i : ℤ)) % ((2 : ℕ) : ℤ) = ((r : ℤ) % 2) := by omega
    rw [h1]; omega
  rw [residueCount_def, residueCount_def, hcells, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]; congr 1
  by_cases hs : s = r % 2
  · rw [ite_eq_left hs, Finset.filter_true_of_mem,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
    intro c hc; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    rw [hres i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), hs]
  · rw [ite_eq_right hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hr; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    rw [hres i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] at hr; exact hs hr.symm

/-- Exact $2$-residue difference formula for `staircase r`. -/
theorem residueDiff_two_staircase_zero (r : ℕ) : (staircase r).residueDiff 2 0 =
    if Even r then -((r / 2 : ℕ) : ℤ) else (((r + 1) / 2 : ℕ) : ℤ) := by
  induction r with
  | zero => simp [residueDiff_def]
  | succ r ih =>
    have hstep : (staircase (r + 1)).residueDiff 2 0 = (staircase r).residueDiff 2 0 +
        if r % 2 = 0 then (r + 1 : ℤ) else -((r + 1 : ℕ) : ℤ) := by
      rw [residueDiff_def, residueDiff_def, residueCount_two_staircase_succ r 0,
        residueCount_two_staircase_succ r 1]
      rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod <;> simp [hmod] <;> ring
    rw [hstep, ih]; rcases Nat.even_or_odd r with heven | hodd
    · have hmod := Nat.even_iff.mp heven
      rw [ite_eq_left heven, ite_eq_left hmod, ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
    · have h0 := Nat.odd_iff.mp hodd
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), ite_eq_right (by omega),
        ite_eq_left (Nat.even_iff.mpr (by omega))]; omega

/-- The $0$-residue difference map `r ↦ (staircase r).residueDiff 2 0` is a bijection `ℕ → ℤ`. -/
theorem residueDiff_two_staircase_zero_bijective :
    Function.Bijective (fun r : ℕ ↦ (staircase r).residueDiff 2 0) := by
  refine ⟨fun r₁ r₂ h ↦ ?_, fun z ↦ ?_⟩
  · dsimp only at h; rw [residueDiff_two_staircase_zero, residueDiff_two_staircase_zero] at h
    rcases Nat.even_or_odd r₁ with he₁ | ho₁ <;> rcases Nat.even_or_odd r₂ with he₂ | ho₂
    · rw [ite_eq_left he₁, ite_eq_left he₂] at h
      have := Nat.even_iff.mp he₁; have := Nat.even_iff.mp he₂; omega
    · rw [ite_eq_left he₁, ite_eq_right (Nat.not_even_iff_odd.mpr ho₂)] at h
      have := Nat.odd_iff.mp ho₂; omega
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho₁), ite_eq_left he₂] at h
      have := Nat.odd_iff.mp ho₁; omega
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho₁), ite_eq_right (Nat.not_even_iff_odd.mpr ho₂)]
        at h; have := Nat.odd_iff.mp ho₁; have := Nat.odd_iff.mp ho₂; omega
  · by_cases hz : z ≤ 0
    · exact ⟨2 * (-z).toNat, by
        dsimp only; rw [residueDiff_two_staircase_zero, ite_eq_left (Nat.even_iff.mpr (by omega))]
        omega⟩
    · exact ⟨2 * z.toNat - 1, by
        dsimp only; rw [residueDiff_two_staircase_zero, ite_eq_right (by rw [Nat.even_iff]; omega)]
        omega⟩

end YoungDiagram

namespace Nat.Partition

/-- **Classification of $2$-core integer partitions**. -/
theorem isCore_two_iff_exists_staircase {n : ℕ} (p : n.Partition) :
    p.IsCore 2 ↔ ∃ r : ℕ, YoungDiagram.ofPartition p = YoungDiagram.staircase r := by
  rw [isCore_iff, YoungDiagram.isCore_two_iff_exists_staircase]

/-- Every $2$-core integer partition is self-conjugate. -/
theorem IsCore.isSelfConjugate_of_two {n : ℕ} {p : n.Partition} (hp : p.IsCore 2) :
    p.IsSelfConjugate :=
  isSelfConjugate_iff_ofPartition.mpr (YoungDiagram.isCore_two_isSelfConjugate (isCore_iff.mp hp))

/-- Every $2$-core partition $p \vdash n$ has size $n = \binom{r + 1}{2}$ and staircase diagram. -/
theorem IsCore.card_eq_choose_two_of_two {n : ℕ} {p : n.Partition} (hp : p.IsCore 2) :
    ∃ r : ℕ, n = (r + 1).choose 2 ∧ YoungDiagram.ofPartition p = YoungDiagram.staircase r := by
  obtain ⟨r, hr⟩ := (isCore_two_iff_exists_staircase p).mp hp
  exact ⟨r, by rw [← YoungDiagram.card_ofPartition p, hr, YoungDiagram.card_staircase], hr⟩

end Nat.Partition

namespace YoungDiagram

/-! ### 2. The $t$-quotient hook-length divisibility bijection -/

private theorem exists_abacusRow {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) (i : ℕ) :
    ∃ ra : Σ _ : Fin t, ℕ, μ.intBetaNumber i = (t : ℤ) * (((pCoreQuotientEquiv t ht μ).2
      ra.1).intBetaNumber ra.2 + μ.pAbacusCharge t ht ra.1) + (ra.1.1 : ℤ) := by
  have hr_nn : 0 ≤ μ.intBetaNumber i % (t : ℤ) := Int.emod_nonneg _ (by omega)
  have ht_pos : (0 : ℤ) < t := Int.lt_of_lt_of_le Int.zero_lt_one (Int.ofNat_le.mpr ht)
  let r : Fin t := ⟨(μ.intBetaNumber i % (t : ℤ)).toNat,
    Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hr_nn]; exact Int.emod_lt_of_pos _ ht_pos)⟩
  have hq := μ.intBetaNumber_ediv_mem_abacusRunner ht i
  rw [abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ r, mem_shiftedBetaSet_iff] at hq
  obtain ⟨a, ha⟩ := hq; refine ⟨⟨r, a⟩, ?_⟩; dsimp only; rw [ha, Int.toNat_of_nonneg hr_nn]
  exact (Int.mul_ediv_add_emod (μ.intBetaNumber i) (t : ℤ)).symm
private theorem exists_row_of_abacusPair {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (ra : Σ _ : Fin t, ℕ) : ∃ i : ℕ, μ.intBetaNumber i = (t : ℤ) * (((pCoreQuotientEquiv t ht
      μ).2 ra.1).intBetaNumber ra.2 + μ.pAbacusCharge t ht ra.1) + (ra.1.1 : ℤ) :=
  mem_abacusRunner_iff.mp <| by
    rw [abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ ra.1, mem_shiftedBetaSet_iff]
    exact ⟨ra.2, rfl⟩
private theorem abacusPair_inj {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) {ra₁ ra₂ : Σ _ : Fin t, ℕ}
    (heq : (t : ℤ) * (((pCoreQuotientEquiv t ht μ).2 ra₁.1).intBetaNumber ra₁.2 +
        μ.pAbacusCharge t ht ra₁.1) + (ra₁.1.1 : ℤ) =
      (t : ℤ) * (((pCoreQuotientEquiv t ht μ).2 ra₂.1).intBetaNumber ra₂.2 +
        μ.pAbacusCharge t ht ra₂.1) + (ra₂.1.1 : ℤ)) : ra₁ = ra₂ := by
  rcases ra₁ with ⟨r₁, a₁⟩; rcases ra₂ with ⟨r₂, a₂⟩; dsimp only at heq
  have hmod := congrArg (· % (t : ℤ)) heq
  rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by have := r₁.2; omega),
    Int.emod_eq_of_lt (by omega) (by have := r₂.2; omega)] at hmod
  obtain rfl : r₁ = r₂ := Fin.ext (by omega)
  have hq := mul_left_cancel₀ (by omega : (t : ℤ) ≠ 0) (by linarith :
    (t : ℤ) * (((pCoreQuotientEquiv t ht μ).2 r₁).intBetaNumber a₁ + μ.pAbacusCharge t ht r₁) =
    (t : ℤ) * (((pCoreQuotientEquiv t ht μ).2 r₁).intBetaNumber a₂ + μ.pAbacusCharge t ht r₁))
  obtain rfl : a₁ = a₂ :=
    ((pCoreQuotientEquiv t ht μ).2 r₁).strictAnti_intBetaNumber.injective (by linarith)
  rfl
private noncomputable def abacusRowEquiv (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    ℕ ≃ Σ _ : Fin t, ℕ where
  toFun i := (exists_abacusRow ht μ i).choose
  invFun ra := (exists_row_of_abacusPair ht μ ra).choose
  left_inv i := μ.strictAnti_intBetaNumber.injective
    ((exists_row_of_abacusPair ht μ _).choose_spec.trans (exists_abacusRow ht μ i).choose_spec.symm)
  right_inv ra := abacusPair_inj ht μ ((exists_abacusRow ht μ _).choose_spec.symm.trans
    (exists_row_of_abacusPair ht μ ra).choose_spec)
private theorem exists_col_hookLength_mul_iff_pQuotient {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (i : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (∃ j : ℕ, (i, j) ∈ μ ∧ μ.hookLength (i, j) = t * d) ↔ ∃ b : ℕ, ((abacusRowEquiv t ht μ i).2,
      b) ∈ (pCoreQuotientEquiv t ht μ).2 (abacusRowEquiv t ht μ i).1 ∧ ((pCoreQuotientEquiv t ht
      μ).2 (abacusRowEquiv t ht μ i).1).hookLength ((abacusRowEquiv t ht μ i).2, b) = d := by
  set ra := abacusRowEquiv t ht μ; set γ := (pCoreQuotientEquiv t ht μ).2 (ra i).1
  set ch := μ.pAbacusCharge t ht (ra i).1
  rw [μ.exists_mem_and_hookLength_eq_iff i (Nat.mul_pos ht hd),
    γ.exists_mem_and_hookLength_eq_iff (ra i).2 hd, not_iff_not]
  have hspec : μ.intBetaNumber i = (t : ℤ) * (γ.intBetaNumber (ra i).2 + ch) + ((ra i).1.1 : ℤ) :=
    (exists_abacusRow ht μ i).choose_spec
  have hbeta : μ.intBetaNumber i - ((t * d : ℕ) : ℤ) =
      (t : ℤ) * (γ.intBetaNumber (ra i).2 - (d : ℤ) + ch) + ((ra i).1.1 : ℤ) := by
    push_cast; linarith
  rw [hbeta]; refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩; have hrun := mem_abacusRunner_iff.mpr ⟨k, hk⟩
    rw [abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ (ra i).1,
      mem_shiftedBetaSet_iff] at hrun; obtain ⟨m, hm⟩ := hrun; exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩; exact mem_abacusRunner_iff.mp <| by
      rw [abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ (ra i).1,
        mem_shiftedBetaSet_iff]; exact ⟨m, by linarith⟩
private theorem col_inj_of_hookLength_eq (γ : YoungDiagram) {i j₁ j₂ : ℕ}
    (h₁ : (i, j₁) ∈ γ) (h₂ : (i, j₂) ∈ γ) (heq : γ.hookLength (i, j₁) = γ.hookLength (i, j₂)) :
    j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact False.elim ((γ.hookLength_lt_hookLength_of_col_lt h₂ hlt).ne' heq)
  · rfl
  · exact False.elim ((γ.hookLength_lt_hookLength_of_col_lt h₁ hgt).ne heq)
private theorem sigma_cells_eq {ι : Type*} {F : ι → YoungDiagram} {r₁ r₂ : ι}
    {c₁ : (F r₁).cells} {c₂ : (F r₂).cells} (hr : r₁ = r₂) (hc : c₁.1 = c₂.1) :
    (⟨r₁, c₁⟩ : Σ r, (F r).cells) = ⟨r₂, c₂⟩ := by subst hr; congr 1; exact Subtype.ext hc
private theorem dvd_hookLength_to_pQuotient_mem {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (c : {c : μ.cells // t ∣ μ.hookLength c.1}) :
    ∃ b : ℕ, ((abacusRowEquiv t ht μ c.1.1.1).2, b) ∈
        (pCoreQuotientEquiv t ht μ).2 (abacusRowEquiv t ht μ c.1.1.1).1 ∧
      ((pCoreQuotientEquiv t ht μ).2 (abacusRowEquiv t ht μ c.1.1.1).1).hookLength
        ((abacusRowEquiv t ht μ c.1.1.1).2, b) = μ.hookLength c.1.1 / t :=
  (exists_col_hookLength_mul_iff_pQuotient ht μ c.1.1.1
    (Nat.div_pos (Nat.le_of_dvd (μ.hookLength_pos _) c.2) ht)).mp
    ⟨c.1.1.2, (mem_cells _).mp c.1.2, (Nat.mul_div_cancel' c.2).symm⟩
private theorem dvd_hookLength_of_pQuotient_mem {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (x : Σ r : Fin t, ((pCoreQuotientEquiv t ht μ).2 r).cells) :
    ∃ j : ℕ, ((abacusRowEquiv t ht μ).symm ⟨x.1, x.2.1.1⟩, j) ∈ μ ∧
      μ.hookLength ((abacusRowEquiv t ht μ).symm ⟨x.1, x.2.1.1⟩, j) =
        t * ((pCoreQuotientEquiv t ht μ).2 x.1).hookLength x.2.1 := by
  refine (exists_col_hookLength_mul_iff_pQuotient ht μ _
    (((pCoreQuotientEquiv t ht μ).2 x.1).hookLength_pos _)).mpr ?_
  rw [(abacusRowEquiv t ht μ).apply_symm_apply ⟨x.1, x.2.1.1⟩]
  exact ⟨x.2.1.2, (mem_cells _).mp x.2.2, rfl⟩
private noncomputable def dvdHookLengthToPQuotient {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (c : {c : μ.cells // t ∣ μ.hookLength c.1}) :
    Σ r : Fin t, ((pCoreQuotientEquiv t ht μ).2 r).cells := by
  classical
  exact ⟨(abacusRowEquiv t ht μ c.1.1.1).1,
    ⟨((abacusRowEquiv t ht μ c.1.1.1).2, (dvd_hookLength_to_pQuotient_mem ht μ c).choose),
      (mem_cells _).mpr (dvd_hookLength_to_pQuotient_mem ht μ c).choose_spec.1⟩⟩
private noncomputable def dvdHookLengthOfPQuotient {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram)
    (x : Σ r : Fin t, ((pCoreQuotientEquiv t ht μ).2 r).cells) :
    {c : μ.cells // t ∣ μ.hookLength c.1} := by
  classical
  exact ⟨⟨((abacusRowEquiv t ht μ).symm ⟨x.1, x.2.1.1⟩,
      (dvd_hookLength_of_pQuotient_mem ht μ x).choose),
    (mem_cells _).mpr (dvd_hookLength_of_pQuotient_mem ht μ x).choose_spec.1⟩,
    ⟨_, (dvd_hookLength_of_pQuotient_mem ht μ x).choose_spec.2⟩⟩

/-- **Littlewood / James–Kerber $p$-quotient hook-length divisibility bijection**. -/
noncomputable def dvdHookLengthEquivPQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    {c : μ.cells // t ∣ μ.hookLength c.1} ≃
      Σ r : Fin t, ((pCoreQuotientEquiv t ht μ).2 r).cells where
  toFun := dvdHookLengthToPQuotient ht μ; invFun := dvdHookLengthOfPQuotient ht μ
  left_inv c := by
    classical
    rcases c with ⟨⟨⟨i, j⟩, hmem⟩, hdvd⟩
    let c₀ : {c : μ.cells // t ∣ μ.hookLength c.1} := ⟨⟨(i, j), hmem⟩, hdvd⟩
    let y := dvdHookLengthToPQuotient ht μ c₀; let c' := dvdHookLengthOfPQuotient ht μ y
    have hback_i : c'.1.1.1 = i := (abacusRowEquiv t ht μ).symm_apply_apply i
    have hpair : c'.1.1 = (i, c'.1.1.2) := Prod.ext hback_i rfl
    have hlen_c' : μ.hookLength (i, c'.1.1.2) =
        t * ((pCoreQuotientEquiv t ht μ).2 y.1).hookLength y.2.1 :=
      hpair ▸ (dvd_hookLength_of_pQuotient_mem ht μ y).choose_spec.2
    have hlen_y : ((pCoreQuotientEquiv t ht μ).2 y.1).hookLength y.2.1 =
        μ.hookLength (i, j) / t := by
      dsimp only [y, dvdHookLengthToPQuotient]
      exact (dvd_hookLength_to_pQuotient_mem ht μ c₀).choose_spec.2
    exact Subtype.ext (Subtype.ext (Prod.ext hback_i (col_inj_of_hookLength_eq μ
      (hpair ▸ (mem_cells _).mp c'.1.2) ((mem_cells _).mp hmem)
      (by rw [hlen_c', hlen_y, Nat.mul_div_cancel' hdvd]))))
  right_inv x := by
    classical
    rcases x with ⟨r, ⟨⟨a, b⟩, hmem⟩⟩
    let x₀ : Σ r : Fin t, ((pCoreQuotientEquiv t ht μ).2 r).cells := ⟨r, ⟨(a, b), hmem⟩⟩
    let c := dvdHookLengthOfPQuotient ht μ x₀; let y := dvdHookLengthToPQuotient ht μ c
    set i := (abacusRowEquiv t ht μ).symm ⟨r, a⟩
    have hrow : abacusRowEquiv t ht μ i = ⟨r, a⟩ := (abacusRowEquiv t ht μ).apply_symm_apply ⟨r, a⟩
    have hr_eq : y.1 = r := by
      dsimp only [y, dvdHookLengthToPQuotient]; change (abacusRowEquiv t ht μ i).1 = r; rw [hrow]
    have ha_eq : y.2.1.1 = a := by
      dsimp only [y, dvdHookLengthToPQuotient]; change (abacusRowEquiv t ht μ i).2 = a; rw [hrow]
    have hlen_c := (dvd_hookLength_of_pQuotient_mem ht μ x₀).choose_spec.2
    have hlen_y : ((pCoreQuotientEquiv t ht μ).2 y.1).hookLength y.2.1 = μ.hookLength c.1.1 / t :=
      (dvd_hookLength_to_pQuotient_mem ht μ c).choose_spec.2
    have hy_mem : (a, y.2.1.2) ∈ (pCoreQuotientEquiv t ht μ).2 r := by
      have hm := (mem_cells _).mp y.2.2; rw [← hr_eq]; convert hm using 2; exact ha_eq.symm
    have hlen_eq : ((pCoreQuotientEquiv t ht μ).2 r).hookLength (a, y.2.1.2) =
        ((pCoreQuotientEquiv t ht μ).2 r).hookLength (a, b) := by
      have h1 : ((pCoreQuotientEquiv t ht μ).2 r).hookLength (a, y.2.1.2) =
          ((pCoreQuotientEquiv t ht μ).2 y.1).hookLength y.2.1 := by
        rw [← hr_eq]; congr 1; exact Prod.ext ha_eq.symm rfl
      rw [h1, hlen_y]; exact congrArg (· / t) hlen_c |>.trans (Nat.mul_div_right _ ht)
    exact sigma_cells_eq hr_eq (Prod.ext ha_eq
      (col_inj_of_hookLength_eq _ hy_mem ((mem_cells _).mp hmem) hlen_eq))

/-- Hook-length scaling under `YoungDiagram.dvdHookLengthEquivPQuotient`. -/
theorem hookLength_eq_mul_dvd_hookLength_equiv_pQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (c : {c : μ.cells // t ∣ μ.hookLength c.1}) : μ.hookLength c.1.1 = t *
      ((pCoreQuotientEquiv t ht μ).2 (μ.dvdHookLengthEquivPQuotient t ht c).1).hookLength
        (μ.dvdHookLengthEquivPQuotient t ht c).2.1 := by
  have h1 := (dvd_hookLength_to_pQuotient_mem ht μ c).choose_spec.2
  change ((pCoreQuotientEquiv t ht μ).2 (μ.dvdHookLengthEquivPQuotient t ht c).1).hookLength
    (μ.dvdHookLengthEquivPQuotient t ht c).2.1 = μ.hookLength c.1.1 / t at h1
  rw [h1, Nat.mul_div_cancel' c.2]
private def shiftFin (t : ℕ) (ht : 1 ≤ t) : Fin t ≃ Fin t where
  toFun i := ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩; invFun r := ⟨(r.1 + t - 1) % t, Nat.mod_lt _ ht⟩
  left_inv i := by
    ext; dsimp only; by_cases hlt : i.1 + 1 < t
    · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + t - 1 = t + i.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt i.2]
    · rw [show i.1 + 1 = t by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv r := by
    ext; dsimp only; rcases eq_or_lt_of_le (Nat.zero_le r.1) with hr0 | _
    · rw [← hr0, zero_add, Nat.mod_eq_of_lt (by omega : t - 1 < t),
        show t - 1 + 1 = t by omega, Nat.mod_self]
    · rw [show r.1 + t - 1 = t + (r.1 - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : r.1 - 1 < t), show r.1 - 1 + 1 = r.1 by omega,
        Nat.mod_eq_of_lt r.2]
private theorem tQuotient_symm_shiftFin {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) (r : Fin t) :
    μ.tQuotient t ht ((shiftFin t ht).symm r) = ((pCoreQuotientEquiv t ht μ).2 r).transpose := by
  rw [tQuotient_apply]; exact congrArg (fun k ↦ ((pCoreQuotientEquiv t ht μ).2 k).transpose)
    ((shiftFin t ht).apply_symm_apply r)
private noncomputable def pQuotientCellsEquivTQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    (Σ r : Fin t, ((pCoreQuotientEquiv t ht μ).2 r).cells) ≃
      Σ i : Fin t, (μ.tQuotient t ht i).cells where
  toFun x := ⟨(shiftFin t ht).symm x.1, ⟨x.2.1.swap, (tQuotient_symm_shiftFin ht μ x.1).symm ▸
    (mem_cells _).mpr (mem_transpose.mpr ((mem_cells _).mp x.2.2))⟩⟩
  invFun y := ⟨shiftFin t ht y.1, ⟨y.2.1.swap, (mem_cells _).mpr (mem_transpose.mp (by
    let cell : ℕ × ℕ := y.2.1; have hm : cell ∈ μ.tQuotient t ht y.1 := (mem_cells _).mp y.2.2
    rwa [tQuotient_apply] at hm))⟩⟩
  left_inv x := sigma_cells_eq ((shiftFin t ht).apply_symm_apply x.1) (Prod.swap_swap _)
  right_inv y := sigma_cells_eq ((shiftFin t ht).symm_apply_apply y.1) (Prod.swap_swap _)

/-- **Littlewood / James–Kerber $t$-quotient hook-length divisibility bijection**. -/
noncomputable def dvdHookLengthEquivTQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    {c : μ.cells // t ∣ μ.hookLength c.1} ≃ Σ r : Fin t, (μ.tQuotient t ht r).cells :=
  (μ.dvdHookLengthEquivPQuotient t ht).trans (pQuotientCellsEquivTQuotient t ht μ)

/-- **Hook-length scaling under `YoungDiagram.dvdHookLengthEquivTQuotient`**. -/
theorem hookLength_eq_mul_dvd_hookLength_equiv_tQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (c : {c : μ.cells // t ∣ μ.hookLength c.1}) : μ.hookLength c.1.1 =
      t * (μ.tQuotient t ht (μ.dvdHookLengthEquivTQuotient t ht c).1).hookLength
        (μ.dvdHookLengthEquivTQuotient t ht c).2.1 := by
  have h1 := μ.hookLength_eq_mul_dvd_hookLength_equiv_pQuotient t ht c
  set x := μ.dvdHookLengthEquivPQuotient t ht c
  change μ.hookLength c.1.1 =
    t * (μ.tQuotient t ht ((shiftFin t ht).symm x.1)).hookLength x.2.1.swap
  rw [tQuotient_symm_shiftFin ht μ x.1, hookLength_transpose, Prod.swap_swap, h1]

/-- Inverse hook-length scaling under `(YoungDiagram.dvdHookLengthEquivTQuotient t ht).symm`. -/
theorem hookLength_dvd_hookLength_equiv_tQuotient_symm (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram)
    (x : Σ r : Fin t, (μ.tQuotient t ht r).cells) :
    μ.hookLength ((μ.dvdHookLengthEquivTQuotient t ht).symm x).1.1 =
      t * (μ.tQuotient t ht x.1).hookLength x.2.1 := by
  have h := μ.hookLength_eq_mul_dvd_hookLength_equiv_tQuotient t ht
    ((μ.dvdHookLengthEquivTQuotient t ht).symm x)
  rwa [(μ.dvdHookLengthEquivTQuotient t ht).apply_symm_apply x] at h
private theorem card_filter_cells_eq_fintype_card (μ : YoungDiagram) (P : ℕ × ℕ → Prop)
    [DecidablePred P] [Fintype {c : μ.cells // P c.1}] :
    (μ.cells.filter P).card = Fintype.card {c : μ.cells // P c.1} := by
  rw [Fintype.card_congr (Equiv.refl _), Fintype.card_subtype]
  exact Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).1⟩)
    (fun _ hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨c, hc⟩ hd ↦ ⟨c, Finset.mem_filter.mpr ⟨hc, (Finset.mem_filter.mp hd).2⟩, rfl⟩)

/-- **Cell-count identity for $t$-divisible hook lengths**. -/
theorem card_filter_dvd_hookLength_eq_sum_tQuotient (t : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    (μ.cells.filter fun c ↦ t ∣ μ.hookLength c).card =
      ∑ r : Fin t, (μ.tQuotient t ht r).card := by
  rw [card_filter_cells_eq_fintype_card,
    Fintype.card_congr (μ.dvdHookLengthEquivTQuotient t ht), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Fintype.card_coe, YoungDiagram.card]

/-- **Multiplicative core factorization**: `μ.IsCore (t * m)` iff every $t$-quotient is an
$m$-core. -/
theorem isCore_mul_iff_forall_tQuotient_isCore (t m : ℕ) (ht : 1 ≤ t) (μ : YoungDiagram) :
    μ.IsCore (t * m) ↔ ∀ r : Fin t, (μ.tQuotient t ht r).IsCore m := by
  rcases eq_or_ne m 0 with rfl | _
  · exact ⟨fun _ _ ↦ isCore_zero _, fun _ ↦ by rw [mul_zero]; exact isCore_zero _⟩
  · constructor
    · intro hcore r c hc hdvd
      have hc' : c ∈ (μ.tQuotient t ht r).cells := (mem_cells _).mpr hc
      let y := (μ.dvdHookLengthEquivTQuotient t ht).symm ⟨r, ⟨c, hc'⟩⟩
      apply hcore y.1.1 ((mem_cells _).mp y.1.2)
      rw [μ.hookLength_dvd_hookLength_equiv_tQuotient_symm t ht ⟨r, ⟨c, hc'⟩⟩]
      exact Nat.mul_dvd_mul_left t hdvd
    · intro hq c hc hdvd
      let csub : {c : μ.cells // t ∣ μ.hookLength c.1} :=
        ⟨⟨c, (mem_cells _).mpr hc⟩, dvd_trans (dvd_mul_right t m) hdvd⟩
      rw [μ.hookLength_eq_mul_dvd_hookLength_equiv_tQuotient t ht csub] at hdvd
      exact hq _ _ ((mem_cells _).mp (μ.dvdHookLengthEquivTQuotient t ht csub).2.2)
        ((Nat.mul_dvd_mul_iff_left ht).mp hdvd)

end YoungDiagram

namespace Nat.Partition

/-- **Cell-count identity for $t$-divisible hook lengths on integer partitions**. -/
theorem card_filter_dvd_hookLength_eq_sum_tQuotient {n : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (p : n.Partition) : ((YoungDiagram.ofPartition p).cells.filter
      fun c ↦ t ∣ (YoungDiagram.ofPartition p).hookLength c).card =
      ∑ r : Fin t, ((YoungDiagram.ofPartition p).tQuotient t ht r).card :=
  (YoungDiagram.ofPartition p).card_filter_dvd_hookLength_eq_sum_tQuotient t ht

end Nat.Partition

namespace YoungDiagram

/-! ### 3. The $2$-core tower and $2^k$-core truncation -/

/-- The **iterated $2$-quotient** `μ.twoQuotient b` at a binary word `b : List Bool`. -/
noncomputable def twoQuotient (μ : YoungDiagram) : List Bool → YoungDiagram
  | [] => μ | false :: bs => (μ.tQuotient 2 (by decide) 0).twoQuotient bs
  | true :: bs => (μ.tQuotient 2 (by decide) 1).twoQuotient bs

@[simp, grind =] theorem twoQuotient_nil (μ : YoungDiagram) : μ.twoQuotient [] = μ := by rfl
@[simp, grind =] theorem twoQuotient_cons_false (μ : YoungDiagram) (bs : List Bool) :
    μ.twoQuotient (false :: bs) = (μ.tQuotient 2 (by decide) 0).twoQuotient bs := by rfl
@[simp, grind =] theorem twoQuotient_cons_true (μ : YoungDiagram) (bs : List Bool) :
    μ.twoQuotient (true :: bs) = (μ.tQuotient 2 (by decide) 1).twoQuotient bs := by rfl
theorem twoQuotient_cons (μ : YoungDiagram) (b : Bool) (bs : List Bool) : μ.twoQuotient (b :: bs)
    = (μ.tQuotient 2 (by decide) (if b then 1 else 0)).twoQuotient bs := by cases b <;> rfl
theorem twoQuotient_def (μ : YoungDiagram) (b : List Bool) : μ.twoQuotient b = match b with
    | [] => μ | false :: bs => (μ.tQuotient 2 (by decide) 0).twoQuotient bs
    | true :: bs => (μ.tQuotient 2 (by decide) 1).twoQuotient bs := by
  cases b with | nil => rfl | cons hd _ => cases hd <;> rfl
theorem twoQuotient_append (μ : YoungDiagram) (b₁ b₂ : List Bool) :
    μ.twoQuotient (b₁ ++ b₂) = (μ.twoQuotient b₁).twoQuotient b₂ := by
  induction b₁ generalizing μ with | nil => rfl | cons hd _ ih => cases hd <;> simp [ih]
@[simp, grind =] theorem twoQuotient_bot (b : List Bool) :
    (⊥ : YoungDiagram).twoQuotient b = ⊥ := by
  induction b with | nil => rfl | cons hd _ ih => cases hd <;> simp [tQuotient_bot, ih]

/-- The **$2$-core tower node** `μ.twoTowerNode b` at binary address `b : List Bool`. -/
noncomputable def twoTowerNode (μ : YoungDiagram) : List Bool → {ν : YoungDiagram // ν.IsCore 2}
  | [] => μ.tCore 2 (by decide)
  | false :: bs => (μ.tQuotient 2 (by decide) 0).twoTowerNode bs
  | true :: bs => (μ.tQuotient 2 (by decide) 1).twoTowerNode bs

@[simp, grind =] theorem twoTowerNode_nil (μ : YoungDiagram) :
    μ.twoTowerNode [] = μ.tCore 2 (by decide) := by rfl
@[simp, grind =] theorem twoTowerNode_cons_false (μ : YoungDiagram) (bs : List Bool) :
    μ.twoTowerNode (false :: bs) = (μ.tQuotient 2 (by decide) 0).twoTowerNode bs := by rfl
@[simp, grind =] theorem twoTowerNode_cons_true (μ : YoungDiagram) (bs : List Bool) :
    μ.twoTowerNode (true :: bs) = (μ.tQuotient 2 (by decide) 1).twoTowerNode bs := by rfl
theorem twoTowerNode_cons (μ : YoungDiagram) (b : Bool) (bs : List Bool) : μ.twoTowerNode (b :: bs)
    = (μ.tQuotient 2 (by decide) (if b then 1 else 0)).twoTowerNode bs := by cases b <;> rfl
theorem twoTowerNode_def (μ : YoungDiagram) (b : List Bool) : μ.twoTowerNode b = match b with
    | [] => μ.tCore 2 (by decide) | false :: bs => (μ.tQuotient 2 (by decide) 0).twoTowerNode bs
    | true :: bs => (μ.tQuotient 2 (by decide) 1).twoTowerNode bs := by
  cases b with | nil => rfl | cons hd _ => cases hd <;> rfl
theorem twoTowerNode_eq_tCore_twoQuotient (μ : YoungDiagram) (b : List Bool) :
    μ.twoTowerNode b = (μ.twoQuotient b).tCore 2 (by decide) := by
  induction b generalizing μ with | nil => rfl | cons hd _ ih => cases hd <;> simp [ih]
theorem twoTowerNode_append (μ : YoungDiagram) (b₁ b₂ : List Bool) :
    μ.twoTowerNode (b₁ ++ b₂) = (μ.twoQuotient b₁).twoTowerNode b₂ := by
  rw [twoTowerNode_eq_tCore_twoQuotient, twoQuotient_append, ← twoTowerNode_eq_tCore_twoQuotient]
@[simp, grind =] theorem twoTowerNode_bot (b : List Bool) :
    (⊥ : YoungDiagram).twoTowerNode b = ⟨⊥, isCore_bot 2⟩ := by
  rw [twoTowerNode_eq_tCore_twoQuotient, twoQuotient_bot, tCore_bot]

/-- Transpose symmetry of iterated $2$-quotients. -/
theorem twoQuotient_transpose (μ : YoungDiagram) (b : List Bool) :
    μ.transpose.twoQuotient b = (μ.twoQuotient (b.map (!·))).transpose := by
  induction b generalizing μ with
  | nil => rfl
  | cons hd _ ih =>
    cases hd
    · have hq := tQuotient_transpose 2 (by decide) μ 0
      rw [show (0 : Fin 2).rev = 1 by decide] at hq
      simp only [List.map_cons, Bool.not_false, twoQuotient_cons_false, twoQuotient_cons_true,
        hq, ih]
    · have hq := tQuotient_transpose 2 (by decide) μ 1
      rw [show (1 : Fin 2).rev = 0 by decide] at hq
      simp only [List.map_cons, Bool.not_true, twoQuotient_cons_true, twoQuotient_cons_false,
        hq, ih]

/-- **Transpose symmetry of the $2$-core tower**: transposing `μ` flips every bit along `b`. -/
@[simp, grind =] theorem twoTowerNode_transpose (μ : YoungDiagram) (b : List Bool) :
    μ.transpose.twoTowerNode b = μ.twoTowerNode (b.map (!·)) := by
  apply Subtype.ext; rw [twoTowerNode_eq_tCore_twoQuotient, twoTowerNode_eq_tCore_twoQuotient,
    twoQuotient_transpose, tCore_transpose]
  exact transpose_eq_self_of_isCore_two ((μ.twoQuotient (b.map (!·))).tCore 2 (by decide)).2

/-- The **$k$-th row weight** $w_k(\mu) = \sum_{b \in \{0, 1\}^k} |\mathrm{node}_b(\mu)|$. -/
noncomputable def twoTowerRowWeight (μ : YoungDiagram) (k : ℕ) : ℕ :=
  ∑ b : Fin k → Bool, (μ.twoTowerNode (List.ofFn b)).1.card

theorem twoTowerRowWeight_def (μ : YoungDiagram) (k : ℕ) :
    μ.twoTowerRowWeight k = ∑ b : Fin k → Bool, (μ.twoTowerNode (List.ofFn b)).1.card := by rfl

@[simp, grind =] theorem twoTowerRowWeight_zero (μ : YoungDiagram) :
    μ.twoTowerRowWeight 0 = (μ.tCore 2 (by decide)).1.card := by
  rw [twoTowerRowWeight_def, Fintype.sum_unique]; simp
private def piFinSuccEquivBool (k : ℕ) : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) where
  toFun b := (b 0, fun i ↦ b i.succ); invFun p := Fin.cons p.1 p.2
  left_inv b := Fin.cons_self_tail b; right_inv p := by ext <;> simp
private theorem sum_pi_bool_succ {k : ℕ} (f : List Bool → ℕ) :
    ∑ b : Fin (k + 1) → Bool, f (List.ofFn b) = (∑ b : Fin k → Bool, f (false :: List.ofFn b)) +
      ∑ b : Fin k → Bool, f (true :: List.ofFn b) := by
  rw [← Equiv.sum_comp (piFinSuccEquivBool k).symm, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun b _ ↦ ?_
  · change f (List.ofFn (Fin.cons false b)) = _; rw [List.ofFn_succ]; simp
  · change f (List.ofFn (Fin.cons true b)) = _; rw [List.ofFn_succ]; simp

/-- Recursive branching formula for `YoungDiagram.twoTowerRowWeight`. -/
theorem twoTowerRowWeight_succ (μ : YoungDiagram) (k : ℕ) :
    μ.twoTowerRowWeight (k + 1) = (μ.tQuotient 2 (by decide) 0).twoTowerRowWeight k +
      (μ.tQuotient 2 (by decide) 1).twoTowerRowWeight k := by
  rw [twoTowerRowWeight_def, twoTowerRowWeight_def, twoTowerRowWeight_def]
  change ∑ b : Fin (k + 1) → Bool, (fun xs ↦ (μ.twoTowerNode xs).1.card) (List.ofFn b) = _
  rw [sum_pi_bool_succ (f := fun xs ↦ (μ.twoTowerNode xs).1.card)]; rfl

@[simp, grind =] theorem twoTowerRowWeight_bot (k : ℕ) :
    (⊥ : YoungDiagram).twoTowerRowWeight k = 0 := by simp [twoTowerRowWeight_def]
private def boolNotEquiv : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩

/-- Transpose invariance of `YoungDiagram.twoTowerRowWeight`. -/
@[simp, grind =] theorem twoTowerRowWeight_transpose (μ : YoungDiagram) (k : ℕ) :
    μ.transpose.twoTowerRowWeight k = μ.twoTowerRowWeight k := by
  rw [twoTowerRowWeight_def, twoTowerRowWeight_def,
    ← Equiv.sum_comp (Equiv.piCongrRight fun (_ : Fin k) ↦ boolNotEquiv)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [twoTowerNode_transpose]; congr 3
  change List.map (!·) (List.ofFn (fun i ↦ !(b i))) = List.ofFn b
  rw [List.map_ofFn]; exact congrArg List.ofFn (funext fun i ↦ Bool.not_not (b i))
private theorem eq_bot_of_card_eq_zero {μ : YoungDiagram} (h : μ.card = 0) : μ = ⊥ :=
  YoungDiagram.ext_iff.mpr (Finset.card_eq_zero.mp h)
private theorem tQuotient_two_card_lt_of_card_lt_two_pow {μ : YoungDiagram} {K : ℕ}
    (hK : μ.card < 2 ^ (K + 1)) (r : Fin 2) : (μ.tQuotient 2 (by decide) r).card < 2 ^ K := by
  have hw := card_eq_card_tCore_add_mul_sum_tQuotient 2 (by decide) μ
  have hsingle := Finset.single_le_sum (f := fun i : Fin 2 ↦ (μ.tQuotient 2 (by decide) i).card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  rw [pow_succ'] at hK; omega

/-- If `μ.card < 2 ^ K`, then every iterated $2$-quotient at depth `K ≤ b.length` is $\bot$. -/
theorem twoQuotient_eq_bot_of_card_lt_pow {μ : YoungDiagram} {K : ℕ} (hK : μ.card < 2 ^ K)
    {b : List Bool} (hb : K ≤ b.length) : μ.twoQuotient b = ⊥ := by
  induction K generalizing μ b with
  | zero =>
    have hbot := eq_bot_of_card_eq_zero (by simpa using hK); subst hbot; exact twoQuotient_bot b
  | succ K ih =>
    rcases b with _ | ⟨_, _⟩
    · simp at hb
    · rw [twoQuotient_cons]
      exact ih (tQuotient_two_card_lt_of_card_lt_two_pow hK _) (by simpa using hb)

/-- If `μ.card < 2 ^ K`, then every $2$-core tower node at depth `K ≤ b.length` is $\bot$. -/
theorem twoTowerNode_eq_bot_of_card_lt_pow {μ : YoungDiagram} {K : ℕ} (hK : μ.card < 2 ^ K)
    {b : List Bool} (hb : K ≤ b.length) : (μ.twoTowerNode b).1 = ⊥ := by
  rw [twoTowerNode_eq_tCore_twoQuotient, twoQuotient_eq_bot_of_card_lt_pow hK hb, tCore_bot]

/-- If `μ.card < 2 ^ K`, then all row weights at depth `K ≤ k` vanish. -/
theorem twoTowerRowWeight_eq_zero_of_card_lt_pow {μ : YoungDiagram} {K k : ℕ}
    (hK : μ.card < 2 ^ K) (hk : K ≤ k) : μ.twoTowerRowWeight k = 0 := by
  rw [twoTowerRowWeight_def]; exact Finset.sum_eq_zero fun b _ ↦ by
    rw [twoTowerNode_eq_bot_of_card_lt_pow hK (by simpa using hk)]; simp [YoungDiagram.card]

/-- General level-$K$ weight decomposition of `μ` along its $2$-core tower. -/
theorem card_eq_sum_twoTowerRowWeight_add (μ : YoungDiagram) (K : ℕ) :
    μ.card = (∑ k ∈ Finset.range K, 2 ^ k * μ.twoTowerRowWeight k) +
      2 ^ K * ∑ b : Fin K → Bool, (μ.twoQuotient (List.ofFn b)).card := by
  induction K generalizing μ with
  | zero => simp [twoQuotient_nil]
  | succ K ih =>
    have hw := card_eq_card_tCore_add_mul_sum_tQuotient 2 (by decide) μ
    rw [Fin.sum_univ_two] at hw
    have ih0 := ih (μ.tQuotient 2 (by decide) 0); have ih1 := ih (μ.tQuotient 2 (by decide) 1)
    have hsplit_sum : (∑ k ∈ Finset.range (K + 1), 2 ^ k * μ.twoTowerRowWeight k) =
        (μ.tCore 2 (by decide)).1.card + 2 *
          ((∑ k ∈ Finset.range K, 2 ^ k * (μ.tQuotient 2 (by decide) 0).twoTowerRowWeight k) +
            ∑ k ∈ Finset.range K, 2 ^ k * (μ.tQuotient 2 (by decide) 1).twoTowerRowWeight k) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, twoTowerRowWeight_zero, add_comm]
      congr 1; simp_rw [twoTowerRowWeight_succ, pow_succ', mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
        (Finset.sum_congr rfl fun k _ ↦ by ring)
    have hsplit_q : (∑ b : Fin (K + 1) → Bool, (μ.twoQuotient (List.ofFn b)).card) =
        (∑ b : Fin K → Bool, ((μ.tQuotient 2 (by decide) 0).twoQuotient (List.ofFn b)).card) +
          ∑ b : Fin K → Bool, ((μ.tQuotient 2 (by decide) 1).twoQuotient (List.ofFn b)).card := by
      change ∑ b : Fin (K + 1) → Bool, (fun xs ↦ (μ.twoQuotient xs).card) (List.ofFn b) = _
      exact sum_pi_bool_succ (fun xs ↦ (μ.twoQuotient xs).card)
    rw [hsplit_sum, hsplit_q, pow_succ']; linarith

/-- **Dyadic weight identity for the $2$-core tower**. -/
theorem card_eq_sum_twoTowerRowWeight {μ : YoungDiagram} {K : ℕ} (hK : μ.card < 2 ^ K) :
    μ.card = ∑ k ∈ Finset.range K, 2 ^ k * μ.twoTowerRowWeight k := by
  have h := μ.card_eq_sum_twoTowerRowWeight_add K
  have hrem : ∑ b : Fin K → Bool, (μ.twoQuotient (List.ofFn b)).card = 0 := Finset.sum_eq_zero
    fun b _ ↦ by rw [twoQuotient_eq_bot_of_card_lt_pow hK (by simp)]; simp [YoungDiagram.card]
  rw [hrem, mul_zero, add_zero] at h; exact h

/-- Every Young diagram has finitely many non-$\bot$ nodes in its $2$-core tower. -/
theorem finite_support_twoTowerNode (μ : YoungDiagram) :
    {b : List Bool | (μ.twoTowerNode b).1 ≠ ⊥}.Finite := by
  let K := μ.card + 1
  have hlt : μ.card < 2 ^ K := (Nat.lt_pow_self (a := 2) (n := μ.card) (by decide)).trans
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  refine (Finset.finite_toSet ((Finset.range K).biUnion
    (fun k ↦ (Finset.univ : Finset (Fin k → Bool)).image List.ofFn))).subset fun b hb ↦ ?_
  have hlen : b.length < K := by
    by_contra hge; exact hb (twoTowerNode_eq_bot_of_card_lt_pow hlt (Nat.le_of_not_lt hge))
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]; exact ⟨b.length, hlen, fun i ↦ b[i], by simp⟩
private noncomputable def ofTwoTowerBounded :
    ℕ → (List Bool → {ν : YoungDiagram // ν.IsCore 2}) → YoungDiagram
  | 0, _ => ⊥
  | K + 1, f => (tCoreQuotientEquiv 2 (by decide)).symm (f [], fun i ↦
      if i.1 = 0 then ofTwoTowerBounded K (fun bs ↦ f (false :: bs))
      else ofTwoTowerBounded K (fun bs ↦ f (true :: bs)))
private theorem ofTwoTowerBounded_succ_eq (K : ℕ)
    (f : List Bool → {ν : YoungDiagram // ν.IsCore 2})
    (hb : ∀ b : List Bool, K ≤ b.length → (f b).1 = ⊥) :
    ofTwoTowerBounded (K + 1) f = ofTwoTowerBounded K f := by
  induction K generalizing f with
  | zero =>
    have hnil : f [] = ⟨⊥, isCore_bot 2⟩ := Subtype.ext (hb [] le_rfl)
    have hfn : (fun i : Fin 2 ↦ if i.1 = 0 then (⊥ : YoungDiagram) else ⊥) =
        (⊥ : YoungDiagram).tQuotient 2 (by decide) :=
      funext fun i ↦ by rw [tQuotient_bot]; split_ifs <;> rfl
    dsimp only [ofTwoTowerBounded]; rw [hnil, hfn, ← tCore_bot 2 (by decide),
      ← tCoreQuotientEquiv_apply 2 (by decide) ⊥]
    exact (tCoreQuotientEquiv 2 (by decide)).symm_apply_apply ⊥
  | succ K ih =>
    have ih0 := ih (fun bs ↦ f (false :: bs)) fun bs hbs ↦ hb (false :: bs) (by simpa using hbs)
    have ih1 := ih (fun bs ↦ f (true :: bs)) fun bs hbs ↦ hb (true :: bs) (by simpa using hbs)
    change (tCoreQuotientEquiv 2 (by decide)).symm (f [], fun i ↦ if i.1 = 0 then
      ofTwoTowerBounded (K + 1) (fun bs ↦ f (false :: bs))
      else ofTwoTowerBounded (K + 1) (fun bs ↦ f (true :: bs))) = _
    rw [ih0, ih1]; rfl
private theorem ofTwoTowerBounded_eq_of_le {K₁ K₂ : ℕ} (hle : K₁ ≤ K₂)
    (f : List Bool → {ν : YoungDiagram // ν.IsCore 2})
    (hb : ∀ b : List Bool, K₁ ≤ b.length → (f b).1 = ⊥) :
    ofTwoTowerBounded K₂ f = ofTwoTowerBounded K₁ f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with | zero => simp | succ d ih =>
    rw [← add_assoc, ofTwoTowerBounded_succ_eq (K₁ + d) f (fun b hlen ↦ hb b (by omega))]
    exact ih (by omega)
private theorem twoTowerNode_ofTwoTowerBounded (K : ℕ)
    (f : List Bool → {ν : YoungDiagram // ν.IsCore 2}) (b : List Bool) :
    (ofTwoTowerBounded K f).twoTowerNode b = if b.length < K then f b else ⟨⊥, isCore_bot 2⟩ := by
  induction K generalizing f b with
  | zero => simp [ofTwoTowerBounded]
  | succ K ih =>
    dsimp only [ofTwoTowerBounded]
    set μ₀ := ofTwoTowerBounded K (fun bs ↦ f (false :: bs))
    set μ₁ := ofTwoTowerBounded K (fun bs ↦ f (true :: bs))
    set γ := (tCoreQuotientEquiv 2 (by decide)).symm (f [], fun i ↦ if i.1 = 0 then μ₀ else μ₁)
    have hcore : γ.tCore 2 (by decide) = f [] := tCore_tCoreQuotientEquiv_symm 2 (by decide) _
    have hq0 : γ.tQuotient 2 (by decide) 0 = μ₀ := congrFun (tQuotient_tCoreQuotientEquiv_symm
      2 (by decide) (f [], fun i : Fin 2 ↦ if i.1 = 0 then μ₀ else μ₁)) 0
    have hq1 : γ.tQuotient 2 (by decide) 1 = μ₁ := congrFun (tQuotient_tCoreQuotientEquiv_symm
      2 (by decide) (f [], fun i : Fin 2 ↦ if i.1 = 0 then μ₀ else μ₁)) 1
    cases b with
    | nil => simp [twoTowerNode_nil, hcore]
    | cons hd tl =>
      cases hd
      · simp only [List.length_cons, Nat.add_lt_add_iff_right, twoTowerNode_cons_false, hq0]
        exact ih (fun bs ↦ f (false :: bs)) tl
      · simp only [List.length_cons, Nat.add_lt_add_iff_right, twoTowerNode_cons_true, hq1]
        exact ih (fun bs ↦ f (true :: bs)) tl
private theorem ofTwoTowerBounded_twoTowerNode (K : ℕ) (μ : YoungDiagram) (hK : μ.card < 2 ^ K) :
    ofTwoTowerBounded K μ.twoTowerNode = μ := by
  induction K generalizing μ with
  | zero => exact (eq_bot_of_card_eq_zero (by simpa using hK)).symm
  | succ K ih =>
    dsimp only [ofTwoTowerBounded]
    have hfn : (fun i : Fin 2 ↦ if i.1 = 0 then
        ofTwoTowerBounded K (fun bs ↦ μ.twoTowerNode (false :: bs))
      else ofTwoTowerBounded K (fun bs ↦ μ.twoTowerNode (true :: bs))) =
        μ.tQuotient 2 (by decide) := by
      funext i; fin_cases i
      · simpa [twoTowerNode_cons_false] using
          ih (μ.tQuotient 2 (by decide) 0) (tQuotient_two_card_lt_of_card_lt_two_pow hK 0)
      · simpa [twoTowerNode_cons_true] using
          ih (μ.tQuotient 2 (by decide) 1) (tQuotient_two_card_lt_of_card_lt_two_pow hK 1)
    rw [hfn, twoTowerNode_nil, ← tCoreQuotientEquiv_apply 2 (by decide) μ]
    exact (tCoreQuotientEquiv 2 (by decide)).symm_apply_apply μ

/-- **Bijection with finitely supported $2$-core towers**. -/
noncomputable def twoCoreTowerEquiv : YoungDiagram ≃
    {f : List Bool → {ν : YoungDiagram // ν.IsCore 2} //
      {b : List Bool | (f b).1 ≠ ⊥}.Finite} where
  toFun μ := ⟨μ.twoTowerNode, finite_support_twoTowerNode μ⟩
  invFun f := ofTwoTowerBounded (f.2.toFinset.sup (fun b ↦ b.length + 1)) f.1
  left_inv μ := by
    let K := (finite_support_twoTowerNode μ).toFinset.sup (fun b ↦ b.length + 1)
    have hlt : μ.card < 2 ^ max K (μ.card + 1) :=
      ((Nat.lt_pow_self (a := 2) (n := μ.card) (by decide)).trans
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))).trans_le
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hb : ∀ b : List Bool, K ≤ b.length → (μ.twoTowerNode b).1 = ⊥ := fun b _ ↦ by
      by_contra hne; have := Finset.le_sup (f := fun x : List Bool ↦ x.length + 1)
        ((finite_support_twoTowerNode μ).mem_toFinset.mpr hne); omega
    change ofTwoTowerBounded K μ.twoTowerNode = μ
    rw [← ofTwoTowerBounded_eq_of_le (le_max_left K (μ.card + 1)) μ.twoTowerNode hb]
    exact ofTwoTowerBounded_twoTowerNode _ μ hlt
  right_inv f := by
    apply Subtype.ext; funext b; let K := f.2.toFinset.sup (fun x ↦ x.length + 1)
    change (ofTwoTowerBounded K f.1).twoTowerNode b = f.1 b
    rw [twoTowerNode_ofTwoTowerBounded K f.1 b]; split_ifs with hlt
    · rfl
    · symm; apply Subtype.ext; by_contra hne
      have := Finset.le_sup (f := fun x : List Bool ↦ x.length + 1) (f.2.mem_toFinset.mpr hne)
      omega

@[simp, grind =] theorem twoCoreTowerEquiv_apply_coe (μ : YoungDiagram) :
    (twoCoreTowerEquiv μ).1 = μ.twoTowerNode := by rfl
@[simp, grind =] theorem twoTowerNode_twoCoreTowerEquiv_symm (f : {f : List Bool →
    {ν : YoungDiagram // ν.IsCore 2} // {b : List Bool | (f b).1 ≠ ⊥}.Finite}) :
    ((twoCoreTowerEquiv).symm f).twoTowerNode = f.1 :=
  congrArg Subtype.val (twoCoreTowerEquiv.apply_symm_apply f)
private theorem abacusRunner_two_mul (m : ℕ) (μ : YoungDiagram) (s : Fin (2 * m)) (z : ℤ) :
    z ∈ μ.abacusRunner (2 * m) s.1 ↔
      (m : ℤ) * z + ((s.1 / 2 : ℕ) : ℤ) ∈ μ.abacusRunner 2 (s.1 % 2) := by
  simp only [mem_abacusRunner_iff]; refine exists_congr fun i ↦ ?_
  have hcast : ((2 * m : ℕ) : ℤ) = (2 : ℤ) * (m : ℤ) := by push_cast; ring
  have hs : (s.1 : ℤ) = (2 : ℤ) * ((s.1 / 2 : ℕ) : ℤ) + ((s.1 % 2 : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod s.1 2).symm
  rw [hcast, hs]
  exact ⟨fun h ↦ by push_cast at h ⊢; linarith, fun h ↦ by push_cast at h ⊢; linarith⟩
private theorem pCoreQuotientEquiv_two_snd_eq_tQuotient_transpose (ν : YoungDiagram) (i : Fin 2) :
    (pCoreQuotientEquiv 2 (by decide) ν).2 i =
      (ν.tQuotient 2 (by decide) ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩).transpose := by
  rw [tQuotient_apply]
  have heq : (⟨(((i.1 + 1) % 2) + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = i := by
    fin_cases i <;> decide
  rw [heq, transpose_transpose]
private theorem abacusRunner_two_mul_shift {m : ℕ} (hm : 1 ≤ m) (P : YoungDiagram)
    (ch : ℤ) (s : Fin (2 * m)) (q1 : ℤ) (r1 : Fin m)
    (hsplit : ∀ z : ℤ, (m : ℤ) * z + ((s.1 / 2 : ℕ) : ℤ) - ch = (m : ℤ) * (z + q1) + r1.1) :
    ∀ z : ℤ, (∃ k : ℕ, P.intBetaNumber k + ch = (m : ℤ) * z + ((s.1 / 2 : ℕ) : ℤ)) ↔
      z ∈ ((pCoreQuotientEquiv m hm P).2 r1).shiftedBetaSet (P.pAbacusCharge m hm r1 - q1) := by
  intro z; have h1 : (∃ k : ℕ, P.intBetaNumber k + ch = (m : ℤ) * z + ((s.1 / 2 : ℕ) : ℤ)) ↔
      z + q1 ∈ P.abacusRunner m r1.1 := by
    rw [mem_abacusRunner_iff]
    exact exists_congr fun k ↦ by have := hsplit z; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv m hm P r1, mem_shiftedBetaSet_iff,
    mem_shiftedBetaSet_iff]
  exact exists_congr fun k ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **$(2m)$-core factorization identity**. -/
theorem tCore_two_mul_eq (m : ℕ) (hm : 1 ≤ m) (μ : YoungDiagram) :
    (μ.tCore (2 * m) (by omega)).1 = (tCoreQuotientEquiv 2 (by decide)).symm
      (μ.tCore 2 (by decide), fun i ↦ ((μ.tQuotient 2 (by decide) i).tCore m hm).1) := by
  set γ := (tCoreQuotientEquiv 2 (by decide)).symm
    (μ.tCore 2 (by decide), fun i ↦ ((μ.tQuotient 2 (by decide) i).tCore m hm).1)
  have hγ_core : γ.IsCore (2 * m) := by
    rw [isCore_mul_iff_forall_tQuotient_isCore 2 m (by decide) γ]
    intro i; rw [congrFun (tQuotient_tCoreQuotientEquiv_symm 2 (by decide) _) i]
    exact ((μ.tQuotient 2 (by decide) i).tCore m hm).2
  have hγ_charge2 : ∀ i : Fin 2,
      γ.pAbacusCharge 2 (by decide) i = μ.pAbacusCharge 2 (by decide) i := fun i ↦ by
    have h1 := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot 2 (by decide) γ i
    have h2 := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot 2 (by decide) μ i
    rw [← tCore_def, tCore_tCoreQuotientEquiv_symm 2 (by decide) _, tCore_def] at h1
    exact (shiftedBetaSet_inj.mp (h1.symm.trans h2)).1
  have hγ_pquot2 : ∀ i : Fin 2, (pCoreQuotientEquiv 2 (by decide) γ).2 i =
      (((pCoreQuotientEquiv 2 (by decide) μ).2 i).tCore m hm).1 := fun i ↦ by
    rw [pCoreQuotientEquiv_two_snd_eq_tQuotient_transpose γ i,
      congrFun (tQuotient_tCoreQuotientEquiv_symm 2 (by decide) _)
        ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩]
    dsimp only; rw [← tCore_transpose, ← pCoreQuotientEquiv_two_snd_eq_tQuotient_transpose μ i]
  let idx2 : Fin (2 * m) → Fin 2 := fun s ↦ ⟨s.1 % 2, Nat.mod_lt _ (by decide)⟩
  let d : Fin (2 * m) → ℤ := fun s ↦ ((s.1 / 2 : ℕ) : ℤ) - μ.pAbacusCharge 2 (by decide) (idx2 s)
  let q1 : Fin (2 * m) → ℤ := fun s ↦ d s / (m : ℤ)
  let r1 : Fin (2 * m) → Fin m := fun s ↦ ⟨(d s % (m : ℤ)).toNat, by
    have := Int.emod_lt_of_pos (d s) (by omega : (0 : ℤ) < m); omega⟩
  let Q : Fin (2 * m) → YoungDiagram := fun s ↦
    (pCoreQuotientEquiv m hm ((pCoreQuotientEquiv 2 (by decide) μ).2 (idx2 s))).2 (r1 s)
  let C : Fin (2 * m) → ℤ := fun s ↦
    ((pCoreQuotientEquiv 2 (by decide) μ).2 (idx2 s)).pAbacusCharge m hm (r1 s) - q1 s
  have hsplit : ∀ (s : Fin (2 * m)) (z : ℤ),
      (m : ℤ) * z + ((s.1 / 2 : ℕ) : ℤ) - μ.pAbacusCharge 2 (by decide) (idx2 s) =
        (m : ℤ) * (z + q1 s) + ((r1 s).1 : ℤ) := fun s z ↦ by
    have hto := Int.toNat_of_nonneg (Int.emod_nonneg (d s) (by omega : (m : ℤ) ≠ 0))
    have hed := Int.mul_ediv_add_emod (d s) (m : ℤ); dsimp only [q1, r1, d] at *; rw [hto]; linarith
  have hμ_run : ∀ s : Fin (2 * m), μ.abacusRunner (2 * m) s.1 = (Q s).shiftedBetaSet (C s) :=
    fun s ↦ by ext z; rw [abacusRunner_two_mul m μ s z, show s.1 % 2 = (idx2 s).1 from rfl,
      abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv 2 (by decide) μ (idx2 s),
      mem_shiftedBetaSet_iff]; exact abacusRunner_two_mul_shift hm _ _ s (q1 s) (r1 s) (hsplit s) z
  have hγ_run : ∀ s : Fin (2 * m),
      γ.abacusRunner (2 * m) s.1 = (⊥ : YoungDiagram).shiftedBetaSet (C s) := fun s ↦ by
    ext z; rw [abacusRunner_two_mul m γ s z, show s.1 % 2 = (idx2 s).1 from rfl,
      abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv 2 (by decide) γ (idx2 s),
      hγ_charge2 (idx2 s), hγ_pquot2 (idx2 s), mem_shiftedBetaSet_iff]
    set P := (pCoreQuotientEquiv 2 (by decide) μ).2 (idx2 s)
    have h1 := abacusRunner_two_mul_shift hm (P.tCore m hm).1
      (μ.pAbacusCharge 2 (by decide) (idx2 s)) s (q1 s) (r1 s) (hsplit s) z
    have ha := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot m hm P (r1 s)
    have hb := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot
      m hm (P.tCore m hm).1 (r1 s)
    have hc := abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv m hm (P.tCore m hm).1 (r1 s)
    rw [← tCore_def] at ha; rw [← tCore_def, tCore_of_isCore m hm (P.tCore m hm).2] at hb
    rwa [(shiftedBetaSet_inj.mp (hb.symm.trans ha)).1,
      (shiftedBetaSet_inj.mp (hc.symm.trans hb)).2] at h1
  rw [tCore_def]; exact congrArg (fun p ↦ p.1.1)
    ((pCoreQuotientEquiv_eq_iff (2 * m) (by omega) μ (⟨γ, hγ_core⟩, Q)).mpr ⟨C, hμ_run, hγ_run⟩)
private theorem tCore_val_congr {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a = b)
    (μ : YoungDiagram) : (μ.tCore a ha).1 = (μ.tCore b hb).1 := by subst hab; rfl

/-- **Truncation compatibility of the $2$-core tower with $2^k$-cores**. -/
theorem twoTowerNode_tCore_two_pow (k : ℕ) (μ : YoungDiagram) (b : List Bool) :
    (μ.tCore (2 ^ k) Nat.one_le_two_pow).1.twoTowerNode b =
      if b.length < k then μ.twoTowerNode b else ⟨⊥, isCore_bot 2⟩ := by
  induction k generalizing μ b with
  | zero =>
    have hbot : (μ.tCore (2 ^ 0) Nat.one_le_two_pow).1 = ⊥ :=
      isCore_one_iff.mp (μ.tCore (2 ^ 0) Nat.one_le_two_pow).2
    simp [hbot]
  | succ k ih =>
    let ν := (μ.tCore (2 ^ (k + 1)) Nat.one_le_two_pow).1
    have h1 : 1 ≤ 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
    have hν : ν = (tCoreQuotientEquiv 2 (by decide)).symm (μ.tCore 2 (by decide),
          fun i ↦ ((μ.tQuotient 2 (by decide) i).tCore (2 ^ k) Nat.one_le_two_pow).1) :=
      (tCore_val_congr Nat.one_le_two_pow h1 (pow_succ' 2 k) μ).trans
        (tCore_two_mul_eq (2 ^ k) Nat.one_le_two_pow μ)
    have hν_core : ν.tCore 2 (by decide) = μ.tCore 2 (by decide) := by
      rw [hν, tCore_tCoreQuotientEquiv_symm]
    have hν_quot : ∀ i : Fin 2, ν.tQuotient 2 (by decide) i =
        ((μ.tQuotient 2 (by decide) i).tCore (2 ^ k) Nat.one_le_two_pow).1 := fun i ↦ by
      rw [hν]; exact congrFun (tQuotient_tCoreQuotientEquiv_symm 2 (by decide) _) i
    cases b with
    | nil => change ν.twoTowerNode [] = _; simp [twoTowerNode_nil, hν_core]
    | cons hd tl => cases hd <;> [
        (change ν.twoTowerNode (false :: tl) = _;
          rw [twoTowerNode_cons_false, hν_quot 0, ih]; simp [twoTowerNode_cons_false]);
        (change ν.twoTowerNode (true :: tl) = _;
          rw [twoTowerNode_cons_true, hν_quot 1, ih]; simp [twoTowerNode_cons_true])]

/-- Level-$j$ row weight of `(μ.tCore (2 ^ k) _).1`. -/
theorem twoTowerRowWeight_tCore_two_pow (k j : ℕ) (μ : YoungDiagram) :
    (μ.tCore (2 ^ k) Nat.one_le_two_pow).1.twoTowerRowWeight j =
      if j < k then μ.twoTowerRowWeight j else 0 := by
  rw [twoTowerRowWeight_def, twoTowerRowWeight_def]
  simp_rw [twoTowerNode_tCore_two_pow, List.length_ofFn]; split_ifs <;> simp

/-- `μ.IsCore (2 ^ k)` iff all nodes at depth `k ≤ b.length` in `μ.twoTowerNode` equal $\bot$. -/
theorem isCore_two_pow_iff_twoTowerNode (k : ℕ) (μ : YoungDiagram) :
    μ.IsCore (2 ^ k) ↔ ∀ b : List Bool, k ≤ b.length → (μ.twoTowerNode b).1 = ⊥ := by
  constructor
  · intro hcore b hb; have h1 := twoTowerNode_tCore_two_pow k μ b
    rw [tCore_of_isCore (2 ^ k) Nat.one_le_two_pow hcore] at h1
    rw [h1, ite_eq_right (Nat.not_lt.mpr hb)]
  · intro hbot
    have htower : (μ.tCore (2 ^ k) Nat.one_le_two_pow).1.twoTowerNode = μ.twoTowerNode := by
      funext b; rw [twoTowerNode_tCore_two_pow]; split_ifs with hlt
      · rfl
      · exact Subtype.ext (hbot b (Nat.le_of_not_lt hlt)).symm
    rw [← twoCoreTowerEquiv.injective (Subtype.ext htower)]
    exact (μ.tCore (2 ^ k) Nat.one_le_two_pow).2

/-! ### 4. Macdonald's $2$-adic valuation formula and criteria -/

private theorem pow_two_succ_dvd_quotient {k : ℕ} {μ : YoungDiagram}
    (c : {c : μ.cells // 2 ^ (k + 1) ∣ μ.hookLength c.1}) :
    let x := μ.dvdHookLengthEquivTQuotient 2 (by decide)
      ⟨c.1, dvd_trans ⟨2 ^ k, pow_succ' 2 k⟩ c.2⟩
    2 ^ k ∣ (μ.tQuotient 2 (by decide) x.1).hookLength x.2.1 := by
  dsimp only
  let c₀ : {c : μ.cells // 2 ∣ μ.hookLength c.1} := ⟨c.1, dvd_trans ⟨2 ^ k, pow_succ' 2 k⟩ c.2⟩
  have hc : 2 ^ (k + 1) ∣ μ.hookLength c₀.1.1 := c.2
  rw [pow_succ', μ.hookLength_eq_mul_dvd_hookLength_equiv_tQuotient 2 (by decide) c₀] at hc
  exact (Nat.mul_dvd_mul_iff_left (by decide)).mp hc
private noncomputable def powTwoSuccDvdEquiv (k : ℕ) (μ : YoungDiagram) :
    {c : μ.cells // 2 ^ (k + 1) ∣ μ.hookLength c.1} ≃ Σ r : Fin 2,
      {c' : (μ.tQuotient 2 (by decide) r).cells //
        2 ^ k ∣ (μ.tQuotient 2 (by decide) r).hookLength c'.1} where
  toFun c :=
    let x := μ.dvdHookLengthEquivTQuotient 2 (by decide)
      ⟨c.1, dvd_trans ⟨2 ^ k, pow_succ' 2 k⟩ c.2⟩
    ⟨x.1, ⟨x.2, pow_two_succ_dvd_quotient c⟩⟩
  invFun y := ⟨((μ.dvdHookLengthEquivTQuotient 2 (by decide)).symm ⟨y.1, y.2.1⟩).1, by
    rw [pow_succ', μ.hookLength_dvd_hookLength_equiv_tQuotient_symm 2 (by decide) ⟨y.1, y.2.1⟩]
    exact Nat.mul_dvd_mul_left 2 y.2.2⟩
  left_inv c := Subtype.ext (by
    dsimp only; exact congrArg Subtype.val ((μ.dvdHookLengthEquivTQuotient 2
      (by decide)).left_inv ⟨c.1, dvd_trans ⟨2 ^ k, pow_succ' 2 k⟩ c.2⟩))
  right_inv y := by
    rcases y with ⟨r, ⟨c', hd'⟩⟩
    have h := (μ.dvdHookLengthEquivTQuotient 2 (by decide)).right_inv ⟨r, c'⟩
    have hr := congrArg Sigma.fst h; refine Sigma.ext hr ?_
    have hsub : ∀ {r' : Fin 2} (_ : r' = r) {c₁ : (μ.tQuotient 2 (by decide) r').cells}
        (_ : HEq c₁ c') (h₁ : 2 ^ k ∣ (μ.tQuotient 2 (by decide) r').hookLength c₁.1),
        HEq (⟨c₁, h₁⟩ : {c : (μ.tQuotient 2 (by decide) r').cells //
            2 ^ k ∣ (μ.tQuotient 2 (by decide) r').hookLength c.1})
          (⟨c', hd'⟩ : {c : (μ.tQuotient 2 (by decide) r).cells //
            2 ^ k ∣ (μ.tQuotient 2 (by decide) r).hookLength c.1}) := by
      rintro r' rfl c₁ hc₁ h₁; cases eq_of_heq hc₁; rfl
    exact hsub hr (Sigma.ext_iff.mp h).2 _

/-- For every $k \in \mathbb{N}$, `#{c ∈ μ | 2^k ∣ h(c)}` equals the sum of depth-$k$
$2$-quotient sizes. -/
theorem card_filter_pow_two_dvd_hookLength_eq_sum_twoQuotient (k : ℕ) (μ : YoungDiagram) :
    (μ.cells.filter fun c ↦ 2 ^ k ∣ μ.hookLength c).card =
      ∑ b : Fin k → Bool, (μ.twoQuotient (List.ofFn b)).card := by
  induction k generalizing μ with | zero => simp | succ k ih =>
    rw [card_filter_cells_eq_fintype_card, Fintype.card_congr (powTwoSuccDvdEquiv k μ),
      Fintype.card_sigma, Fin.sum_univ_two,
      ← card_filter_cells_eq_fintype_card (μ.tQuotient 2 (by decide) 0)
        (fun c ↦ 2 ^ k ∣ (μ.tQuotient 2 (by decide) 0).hookLength c),
      ← card_filter_cells_eq_fintype_card (μ.tQuotient 2 (by decide) 1)
        (fun c ↦ 2 ^ k ∣ (μ.tQuotient 2 (by decide) 1).hookLength c), ih, ih]
    exact (sum_pi_bool_succ (fun xs ↦ (μ.twoQuotient xs).card)).symm
private def appendBoolEquiv (k m : ℕ) :
    (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) where
  toFun f := (fun i ↦ f (Fin.castAdd m i), fun j ↦ f (Fin.natAdd k j))
  invFun p := Fin.append p.1 p.2
  left_inv f := funext fun i ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  right_inv p := Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)
private theorem list_ofFn_append {k m : ℕ} (b₁ : Fin k → Bool) (b₂ : Fin m → Bool) :
    List.ofFn (Fin.append b₁ b₂) = List.ofFn b₁ ++ List.ofFn b₂ := by
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with hlt <;> rw [List.length_ofFn] at hlt <;>
    (rw [List.getElem_ofFn]; simp [Fin.append, Fin.addCases, hlt])
private theorem sum_twoTowerRowWeight_twoQuotient (k m : ℕ) (μ : YoungDiagram) :
    (∑ b : Fin k → Bool, (μ.twoQuotient (List.ofFn b)).twoTowerRowWeight m) =
      μ.twoTowerRowWeight (k + m) := by
  simp only [twoTowerRowWeight_def]; rw [← Fintype.sum_prod_type']; symm
  rw [← Equiv.sum_comp (appendBoolEquiv k m).symm]; refine Finset.sum_congr rfl fun ⟨b₁, b₂⟩ _ ↦ ?_
  change ((μ.twoTowerNode (List.ofFn (Fin.append b₁ b₂))).1).card = _
  rw [list_ofFn_append, twoTowerNode_append]

/-- **Hook-count formula for powers of $2$**. -/
theorem card_filter_pow_two_dvd_hookLength_eq {k K : ℕ} {μ : YoungDiagram} (hK : μ.card < 2 ^ K) :
    (μ.cells.filter fun c ↦ 2 ^ k ∣ μ.hookLength c).card =
      ∑ j ∈ Finset.Ico k K, 2 ^ (j - k) * μ.twoTowerRowWeight j := by
  by_cases hlt : k < K
  · rw [card_filter_pow_two_dvd_hookLength_eq_sum_twoQuotient]
    have hbnd : ∀ b : Fin k → Bool, (μ.twoQuotient (List.ofFn b)).card < 2 ^ (K - k) := fun b ↦ by
      have hdecomp := μ.card_eq_sum_twoTowerRowWeight_add k
      have hle1 := Finset.single_le_sum (f := fun b' : Fin k → Bool ↦
        (μ.twoQuotient (List.ofFn b')).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
      have hmul : 2 ^ k * (μ.twoQuotient (List.ofFn b)).card < 2 ^ k * 2 ^ (K - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]; have := Nat.mul_le_mul_left (2 ^ k) hle1; omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsum : (∑ b : Fin k → Bool, (μ.twoQuotient (List.ofFn b)).card) = ∑ b : Fin k → Bool,
        ∑ m ∈ Finset.range (K - k), 2 ^ m * (μ.twoQuotient (List.ofFn b)).twoTowerRowWeight m :=
      Finset.sum_congr rfl fun b _ ↦ card_eq_sum_twoTowerRowWeight (hbnd b)
    rw [hsum, Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_twoTowerRowWeight_twoQuotient]
    exact Finset.sum_bij (fun m _ ↦ k + m) (fun m hm ↦ Finset.mem_Ico.mpr
      ⟨Nat.le_add_right k m, by rw [Finset.mem_range] at hm; omega⟩) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - k, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega),
        by rw [Finset.mem_Ico] at hj; omega⟩) (fun _ _ ↦ by simp)
  · have hge := Nat.le_of_not_lt hlt
    rw [Finset.Ico_eq_empty_of_le hge, Finset.sum_empty, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro c hc hdvd; have := μ.hookLength_pos c; have := μ.hookLength_le_card ((mem_cells _).mp hc)
    have : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    have := Nat.le_of_dvd (μ.hookLength_pos c) hdvd; omega
private theorem padicValNat_two_eq_card_filter {h K : ℕ} (hh : 0 < h) (hK : h < 2 ^ K) :
    padicValNat 2 h = #{k ∈ Finset.Ico 1 K | 2 ^ k ∣ h} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; set v := padicValNat 2 h
  have hv_dvd : 2 ^ v ∣ h := by
    dsimp only [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 h
  have hv_lt : v < K := by
    by_contra hge; have := Nat.le_of_dvd hh hv_dvd
    have : 2 ^ K ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge); omega
  have hset : {k ∈ Finset.Ico 1 K | 2 ^ k ∣ h} = Finset.Ico 1 (v + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; constructor
    · rintro ⟨⟨_, _⟩, hd⟩
      have hk_le : k ≤ v := by
        dsimp only [v]; rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hh.ne').mp hd
      omega
    · rintro ⟨hk1, hkv⟩; exact ⟨⟨hk1, by omega⟩, (multiplicity_dvd_iff_le hh.ne').mpr (by
        dsimp only [v] at hkv; rw [← Nat.padicValNat_def]; omega)⟩
  rw [hset, Nat.card_Ico]; omega
private theorem sum_range_two_pow (j : ℕ) : ∑ m ∈ Finset.range j, 2 ^ m = 2 ^ j - 1 := by
  induction j with | zero => simp | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']; have := Nat.one_le_two_pow (n := j); omega
private theorem sum_Ico_two_pow_sub (j K : ℕ) (hj : j < K) :
    (∑ k ∈ Finset.Ico 1 K, if k ≤ j then 2 ^ (j - k) else 0) = 2 ^ j - 1 := by
  cases j with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega)]
  | succ j =>
    rw [← Finset.sum_filter, show {k ∈ Finset.Ico 1 K | k ≤ j + 1} = Finset.Ico 1 (j + 2) by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
    have hbij : ∑ k ∈ Finset.Ico 1 (j + 2), 2 ^ (j + 1 - k) = ∑ m ∈ Finset.range (j + 1), 2 ^ m :=
      Finset.sum_bij (fun k _ ↦ j + 1 - k)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun m hm ↦ ⟨j + 1 - m, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at hm; omega),
          by rw [Finset.mem_range] at hm; omega⟩) (fun _ _ ↦ rfl)
    rw [hbij, sum_range_two_pow]

/-- Exact sum of $2$-adic valuations of hook lengths of `μ`. -/
theorem sum_padicValNat_two_hookLength_eq {μ : YoungDiagram} {K : ℕ} (hK : μ.card < 2 ^ K) :
    ∑ c ∈ μ.cells, padicValNat 2 (μ.hookLength c) =
      μ.card - ∑ k ∈ Finset.range K, μ.twoTowerRowWeight k := by
  have hterm : ∀ c ∈ μ.cells, padicValNat 2 (μ.hookLength c) =
      ∑ k ∈ Finset.Ico 1 K, if 2 ^ k ∣ μ.hookLength c then 1 else 0 := fun c hc ↦ by
    rw [padicValNat_two_eq_card_filter (μ.hookLength_pos c)
      (lt_of_le_of_lt (μ.hookLength_le_card ((mem_cells _).mp hc)) hK), Finset.card_filter]
  have hinner : ∀ k ∈ Finset.Ico 1 K, (∑ c ∈ μ.cells, if 2 ^ k ∣ μ.hookLength c then 1 else 0) =
      ∑ j ∈ Finset.range K, if k ≤ j then 2 ^ (j - k) * μ.twoTowerRowWeight j else 0 :=
    fun k _ ↦ by
      rw [← Finset.card_filter, card_filter_pow_two_dvd_hookLength_eq hK, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; omega
  have hcol : ∑ j ∈ Finset.range K, (∑ k ∈ Finset.Ico 1 K,
      if k ≤ j then 2 ^ (j - k) * μ.twoTowerRowWeight j else 0) =
      ∑ j ∈ Finset.range K, (2 ^ j - 1) * μ.twoTowerRowWeight j :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hmul : (∑ k ∈ Finset.Ico 1 K, if k ≤ j then 2 ^ (j - k) * μ.twoTowerRowWeight j else 0) =
          (∑ k ∈ Finset.Ico 1 K, if k ≤ j then 2 ^ (j - k) else 0) * μ.twoTowerRowWeight j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [hmul, sum_Ico_two_pow_sub j K (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_congr rfl hinner, Finset.sum_comm,
    hcol]
  have hadd : (∑ j ∈ Finset.range K, (2 ^ j - 1) * μ.twoTowerRowWeight j) +
      ∑ j ∈ Finset.range K, μ.twoTowerRowWeight j = μ.card := by
    rw [← Finset.sum_add_distrib, card_eq_sum_twoTowerRowWeight hK]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Nat.add_one_mul (2 ^ j - 1) _, Nat.sub_add_cancel Nat.one_le_two_pow]
  omega
private theorem padicValNat_two_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) : padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp [Nat.padicValNat_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.padicValNat_def,
      Nat.multiplicity_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ← Nat.padicValNat_def, ← Nat.padicValNat_def,
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]
private theorem padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  rw [Nat.padicValNat_def]; simpa using Nat.Prime.sub_one_mul_multiplicity_factorial (n := n)
    Nat.prime_two
private theorem padicValNat_standardCount_add_digits {μ : YoungDiagram} {K : ℕ}
    (hK : μ.card < 2 ^ K) : padicValNat 2 (TauCeti.standardCount μ) + (Nat.digits 2 μ.card).sum =
      ∑ k ∈ Finset.range K, μ.twoTowerRowWeight k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval := congrArg (padicValNat 2) (TauCeti.standardCount_mul_prod_hookLength μ)
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (TauCeti.standardCount_ne_zero μ)
      μ.prod_hookLength_pos.ne', ← Nat.padicValNat_def, ← Nat.padicValNat_def,
    padicValNat_two_prod μ.cells _ (fun c _ ↦ (μ.hookLength_pos c).ne'),
    sum_padicValNat_two_hookLength_eq hK, padicValNat_two_factorial] at hval
  have hw_le : ∑ k ∈ Finset.range K, μ.twoTowerRowWeight k ≤ μ.card := by
    rw [card_eq_sum_twoTowerRowWeight hK]
    exact Finset.sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  have hd_le : (Nat.digits 2 μ.card).sum ≤ μ.card := Nat.digit_sum_le 2 μ.card; omega

/-- The sum of the base-$2$ digits of $|\mu|$ is at most $\sum_{k = 0}^{K - 1} w_k(\mu)$. -/
theorem sum_digits_two_le_sum_twoTowerRowWeight {μ : YoungDiagram} {K : ℕ} (hK : μ.card < 2 ^ K) :
    (Nat.digits 2 μ.card).sum ≤ ∑ k ∈ Finset.range K, μ.twoTowerRowWeight k := by
  have := padicValNat_standardCount_add_digits hK; omega

/-- **Macdonald's $2$-adic valuation formula**: for `μ.card < 2 ^ K`,
$v_2(f^\mu) = \sum_{k = 0}^{K - 1} w_k(\mu) - s_2(|\mu|)$. -/
theorem padicValNat_standardCount_eq {μ : YoungDiagram} {K : ℕ} (hK : μ.card < 2 ^ K) :
    padicValNat 2 (TauCeti.standardCount μ) =
      (∑ k ∈ Finset.range K, μ.twoTowerRowWeight k) - (Nat.digits 2 μ.card).sum := by
  have := padicValNat_standardCount_add_digits hK; omega
private theorem sum_digits_two_eq_sum_range :
    ∀ K n : ℕ, n < 2 ^ K → (Nat.digits 2 n).sum = ∑ k ∈ Finset.range K, (n / 2 ^ k) % 2
  | 0, n, hn => by simp only [pow_zero, Nat.lt_one_iff] at hn; subst hn; simp
  | K + 1, n, hn => by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn0), List.sum_cons,
        Finset.sum_range_succ', pow_zero, Nat.div_one,
        sum_digits_two_eq_sum_range K (n / 2) (by rw [pow_succ'] at hn; omega), add_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', Nat.div_div_eq_div_mul]
private theorem eq_digits_of_le_one :
    ∀ K n : ℕ, ∀ w : ℕ → ℕ, n < 2 ^ K → (∀ k ∈ Finset.range K, w k ≤ 1) →
      (∑ k ∈ Finset.range K, 2 ^ k * w k = n) → ∀ k ∈ Finset.range K, w k = (n / 2 ^ k) % 2
  | 0, _, _, _, _, _, k, hk => by simp at hk
  | K + 1, n, w, hn, hle, hsum, k, hk => by
    rw [Finset.sum_range_succ', pow_zero, one_mul] at hsum
    have hw0_le := hle 0 (Finset.mem_range.mpr (Nat.succ_pos K))
    have heven : ∑ j ∈ Finset.range K, 2 ^ (j + 1) * w (j + 1) =
        2 * ∑ j ∈ Finset.range K, 2 ^ j * w (j + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
    rw [heven] at hsum; have hw0_eq : w 0 = n % 2 := by omega
    have hdiv_eq : ∑ j ∈ Finset.range K, 2 ^ j * w (j + 1) = n / 2 := by omega
    cases k with
    | zero => simpa using hw0_eq
    | succ k =>
      have hle' : ∀ j ∈ Finset.range K, w (j + 1) ≤ 1 := fun j hj ↦
        hle (j + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)))
      simpa only [pow_succ', Nat.div_div_eq_div_mul] using
        eq_digits_of_le_one K (n / 2) (fun j ↦ w (j + 1)) (by rw [pow_succ'] at hn; omega)
          hle' hdiv_eq k (Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hk)))
private def carryWeight (w : ℕ → ℕ) (k₀ j : ℕ) : ℕ :=
  if j = k₀ then w k₀ - 2 else if j = k₀ + 1 then w (k₀ + 1) + 1 else w j
private theorem carryWeight_props {K n k₀ : ℕ} {w : ℕ → ℕ} (hn : n < 2 ^ K)
    (hk₀ : k₀ ∈ Finset.range K) (hgt1 : 2 ≤ w k₀)
    (hweighted : ∑ k ∈ Finset.range K, 2 ^ k * w k = n) : k₀ + 1 < K ∧
      (∑ k ∈ Finset.range K, 2 ^ k * carryWeight w k₀ k = n) ∧
      (∑ k ∈ Finset.range K, carryWeight w k₀ k + 1 = ∑ k ∈ Finset.range K, w k) := by
  have hk₀_lt := Finset.mem_range.mp hk₀
  have hterm_le : 2 ^ k₀ * w k₀ ≤ n := by
    rw [← hweighted]
    exact Finset.single_le_sum (f := fun j ↦ 2 ^ j * w j) (fun _ _ ↦ Nat.zero_le _) hk₀
  have h2_le : 2 ^ (k₀ + 1) ≤ 2 ^ k₀ * w k₀ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hgt1
  have hk₀1_lt : k₀ + 1 < K :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (h2_le.trans hterm_le) hn)
  have hk₀1_mem : k₀ + 1 ∈ (Finset.range K).erase k₀ :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hk₀1_lt⟩
  have hsplit_er : ∀ f : ℕ → ℕ, ∑ k ∈ Finset.range K, f k = f k₀ + f (k₀ + 1) +
      ∑ k ∈ ((Finset.range K).erase k₀).erase (k₀ + 1), f k := fun f ↦ by
    rw [← Finset.add_sum_erase _ f hk₀, ← Finset.add_sum_erase _ f hk₀1_mem]; ring
  have hrest : ∀ g : ℕ → ℕ → ℕ,
      ∑ k ∈ ((Finset.range K).erase k₀).erase (k₀ + 1), g k (carryWeight w k₀ k) =
      ∑ k ∈ ((Finset.range K).erase k₀).erase (k₀ + 1), g k (w k) := fun g ↦
    Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hx; simp [carryWeight, hx.1, hx.2.1]
  refine ⟨hk₀1_lt, ?_, ?_⟩
  · rw [← hweighted, hsplit_er (fun k ↦ 2 ^ k * carryWeight w k₀ k),
      hsplit_er (fun k ↦ 2 ^ k * w k), hrest (fun k v ↦ 2 ^ k * v)]
    simp only [carryWeight, ↓reduceIte, show k₀ + 1 ≠ k₀ by omega]
    have hpow : 2 ^ (k₀ + 1) = 2 ^ k₀ * 2 := pow_succ 2 k₀; zify [hgt1]; ring
  · rw [hsplit_er (carryWeight w k₀), hsplit_er w, hrest (fun _ v ↦ v)]
    simp only [carryWeight, ↓reduceIte, show k₀ + 1 ≠ k₀ by omega]; omega
private theorem sum_digits_le_sum_of_weighted_eq_aux :
    ∀ m K n : ℕ, ∀ w : ℕ → ℕ, n < 2 ^ K →
      (∑ k ∈ Finset.range K, 2 ^ k * w k = n) → (∑ k ∈ Finset.range K, w k = m) →
      (∑ k ∈ Finset.range K, (n / 2 ^ k) % 2) ≤ ∑ k ∈ Finset.range K, w k ∧
        (∑ k ∈ Finset.range K, w k = ∑ k ∈ Finset.range K, (n / 2 ^ k) % 2 ↔
          ∀ k ∈ Finset.range K, w k = (n / 2 ^ k) % 2) := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro K n w hn hweighted hsum
    by_cases hle1 : ∀ k ∈ Finset.range K, w k ≤ 1
    · have hdig := eq_digits_of_le_one K n w hn hle1 hweighted
      have heq := Finset.sum_congr rfl hdig; exact ⟨heq.ge, ⟨fun _ ↦ hdig, fun _ ↦ heq⟩⟩
    · push Not at hle1; obtain ⟨k₀, hk₀, hgt1⟩ := hle1
      obtain ⟨_, hweighted', hsum'⟩ := carryWeight_props hn hk₀ hgt1 hweighted
      have hih := ih (∑ k ∈ Finset.range K, carryWeight w k₀ k) (by omega)
        K n (carryWeight w k₀) hn hweighted' rfl
      refine ⟨by omega, ⟨fun heq ↦ absurd heq (by omega), fun hall ↦ ?_⟩⟩
      have := hall k₀ hk₀; have : (n / 2 ^ k₀) % 2 < 2 := Nat.mod_lt _ (by decide); omega
private theorem sum_digits_le_sum_of_weighted_eq {K n : ℕ} {w : ℕ → ℕ}
    (hn : n < 2 ^ K) (hweighted : ∑ k ∈ Finset.range K, 2 ^ k * w k = n) :
    (∑ k ∈ Finset.range K, (n / 2 ^ k) % 2) ≤ ∑ k ∈ Finset.range K, w k ∧
      (∑ k ∈ Finset.range K, w k = ∑ k ∈ Finset.range K, (n / 2 ^ k) % 2 ↔
        ∀ k ∈ Finset.range K, w k = (n / 2 ^ k) % 2) :=
  sum_digits_le_sum_of_weighted_eq_aux (∑ k ∈ Finset.range K, w k) K n w hn hweighted rfl
private theorem sum_eq_sum_digits_add_one_iff {K n : ℕ} {w : ℕ → ℕ} (hn : n < 2 ^ K)
    (hw0 : ∀ k, K ≤ k → w k = 0) (hweighted : ∑ k ∈ Finset.range K, 2 ^ k * w k = n) :
    (∑ k ∈ Finset.range K, w k) = (∑ k ∈ Finset.range K, (n / 2 ^ k) % 2) + 1 ↔
      ∃ R ≥ 1, (n / 2 ^ R) % 2 = 1 ∧ w (R - 1) = (n / 2 ^ (R - 1)) % 2 + 2 ∧
        w R = 0 ∧ ∀ i, i ≠ R - 1 → i ≠ R → w i = (n / 2 ^ i) % 2 := by
  constructor
  · intro hsum
    have hnot_le1 : ¬ (∀ k ∈ Finset.range K, w k ≤ 1) := fun hle1 ↦ by
      have heq : ∑ k ∈ Finset.range K, w k = ∑ k ∈ Finset.range K, (n / 2 ^ k) % 2 :=
        Finset.sum_congr rfl (eq_digits_of_le_one K n w hn hle1 hweighted)
      omega
    push Not at hnot_le1; obtain ⟨k₀, hk₀, hgt1⟩ := hnot_le1
    obtain ⟨hk₀1_lt, hweighted', hsum'⟩ := carryWeight_props hn hk₀ hgt1 hweighted
    have hdig' := (sum_digits_le_sum_of_weighted_eq hn hweighted').2.mp (by omega)
    have h0 := hdig' k₀ hk₀; have h1 := hdig' (k₀ + 1) (Finset.mem_range.mpr hk₀1_lt)
    have hmod1 : (n / 2 ^ (k₀ + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [carryWeight, ↓reduceIte, show k₀ + 1 ≠ k₀ by omega] at h0 h1
    refine ⟨k₀ + 1, Nat.succ_pos k₀, by omega, by simp only [Nat.add_sub_cancel]; omega,
      by omega, fun i hi0 hi1 ↦ ?_⟩
    simp only [Nat.add_sub_cancel] at hi0; by_cases hi_lt : i < K
    · simpa [carryWeight, hi0, hi1] using hdig' i (Finset.mem_range.mpr hi_lt)
    · have hge := Nat.le_of_not_lt hi_lt
      rw [hw0 i hge, Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hge)),
        Nat.zero_mod]
  · rintro ⟨R, hR1, hdR, hwRm, hwR, hrest⟩
    have hpow_le : 2 ^ R ≤ n := by
      by_contra hlt; rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt), Nat.zero_mod] at hdR; omega
    have hR_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hpow_le hn)
    have hRm_mem : R - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
    have hR_er : R ∈ (Finset.range K).erase (R - 1) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hR_lt⟩
    have hsplit : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range K, f i =
        f (R - 1) + f R + ∑ i ∈ ((Finset.range K).erase (R - 1)).erase R, f i := fun f ↦ by
      rw [← Finset.add_sum_erase _ f hRm_mem, ← Finset.add_sum_erase _ f hR_er]; ring
    have hrest_sum : ∑ i ∈ ((Finset.range K).erase (R - 1)).erase R, w i =
        ∑ i ∈ ((Finset.range K).erase (R - 1)).erase R, (n / 2 ^ i) % 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi; exact hrest i hi.2.1 hi.1
    rw [hsplit w, hsplit (fun k ↦ (n / 2 ^ k) % 2), hrest_sum, hwRm, hwR, hdR]; omega

/-- **Macdonald's odd-degree criterion (bounded range form)**. -/
theorem odd_standardCount_iff_twoTowerRowWeight_range {μ : YoungDiagram} {K : ℕ}
    (hK : μ.card < 2 ^ K) : Odd (TauCeti.standardCount μ) ↔
      ∀ k ∈ Finset.range K, μ.twoTowerRowWeight k = (μ.card / 2 ^ k) % 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd_iff : Odd (TauCeti.standardCount μ) ↔ padicValNat 2 (TauCeti.standardCount μ) = 0 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.padicValNat_def,
      dvd_iff_multiplicity_ne_zero (TauCeti.standardCount_ne_zero μ), not_ne_iff]
  rw [hodd_iff, padicValNat_standardCount_eq hK, sum_digits_two_eq_sum_range K μ.card hK]
  have haux := sum_digits_le_sum_of_weighted_eq hK (card_eq_sum_twoTowerRowWeight hK).symm
  rw [← haux.2]; have := haux.1; omega

/-- **Macdonald's odd-degree criterion**. -/
theorem odd_standardCount_iff_twoTowerRowWeight (μ : YoungDiagram) :
    Odd (TauCeti.standardCount μ) ↔ ∀ k : ℕ, μ.twoTowerRowWeight k = (μ.card / 2 ^ k) % 2 := by
  let K := μ.card + 1
  have hK : μ.card < 2 ^ K := (Nat.lt_pow_self (a := 2) (n := μ.card) (by decide)).trans
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [odd_standardCount_iff_twoTowerRowWeight_range hK]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
  by_cases hlt : k < K
  · exact h k (Finset.mem_range.mpr hlt)
  · have hge := Nat.le_of_not_lt hlt
    rw [twoTowerRowWeight_eq_zero_of_card_lt_pow hK hge,
      Nat.div_eq_of_lt (lt_of_lt_of_le hK (Nat.pow_le_pow_right (by decide) hge)), Nat.zero_mod]

/-- **Macdonald's $v_2(f^\mu) = 1$ criterion**. -/
theorem padicValNat_standardCount_eq_one_iff_twoTowerRowWeight (μ : YoungDiagram) :
    padicValNat 2 (TauCeti.standardCount μ) = 1 ↔
      ∃ R ≥ 1, (μ.card / 2 ^ R) % 2 = 1 ∧
        μ.twoTowerRowWeight (R - 1) = (μ.card / 2 ^ (R - 1)) % 2 + 2 ∧
        μ.twoTowerRowWeight R = 0 ∧
        ∀ i, i ≠ R - 1 → i ≠ R → μ.twoTowerRowWeight i = (μ.card / 2 ^ i) % 2 := by
  let K := μ.card + 1
  have hK : μ.card < 2 ^ K := (Nat.lt_pow_self (a := 2) (n := μ.card) (by decide)).trans
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [padicValNat_standardCount_eq hK, sum_digits_two_eq_sum_range K μ.card hK]
  have hle := sum_digits_two_le_sum_twoTowerRowWeight hK
  rw [sum_digits_two_eq_sum_range K μ.card hK] at hle
  have hdiff : (∑ k ∈ Finset.range K, μ.twoTowerRowWeight k) -
      (∑ k ∈ Finset.range K, (μ.card / 2 ^ k) % 2) = 1 ↔
      (∑ k ∈ Finset.range K, μ.twoTowerRowWeight k) =
        (∑ k ∈ Finset.range K, (μ.card / 2 ^ k) % 2) + 1 := by omega
  rw [hdiff]; exact sum_eq_sum_digits_add_one_iff hK
    (fun k hk ↦ twoTowerRowWeight_eq_zero_of_card_lt_pow hK hk)
    (card_eq_sum_twoTowerRowWeight hK).symm

/-! ### 5. Concrete benchmark witnesses on `(3, 1)`, `(2, 2)`, and `staircase 2 = (2, 1)` -/

private theorem abacusRunner_two_eq_of_two_rows {μ : YoungDiagram} (hM : μ.colLen 0 ≤ 2)
    (r : ℕ) (q : ℤ) : q ∈ μ.abacusRunner 2 r ↔ (μ.rowLen 0 : ℤ) = 2 * q + r ∨
      (μ.rowLen 1 : ℤ) - 1 = 2 * q + r ∨ 2 * q + r ≤ -2 := by
  rw [mem_abacusRunner_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_ | _ | i, hi⟩
    · left; rw [intBetaNumber_apply] at hi; omega
    · right; left; rw [intBetaNumber_apply] at hi; omega
    · right; right; rw [μ.intBetaNumber_eq_neg_of_colLen_le (hM.trans (by omega))] at hi; omega
  · rintro (h0 | h1 | hle)
    · exact ⟨0, by rw [intBetaNumber_apply]; omega⟩
    · exact ⟨1, by rw [intBetaNumber_apply]; omega⟩
    · exact ⟨(-(2 * q + r)).toNat, by
        rw [μ.intBetaNumber_eq_neg_of_colLen_le (hM.trans (by omega)),
          Int.toNat_of_nonneg (by omega)]; ring⟩
private theorem tQuotient_two_eq_of_abacusRunner (μ α₀ α₁ : YoungDiagram)
    (h0 : μ.abacusRunner 2 0 = α₁.transpose.shiftedBetaSet 0)
    (h1 : μ.abacusRunner 2 1 = α₀.transpose.shiftedBetaSet (-1)) :
    μ.tCore 2 (by decide) = ⟨⊥, isCore_bot 2⟩ ∧
      μ.tQuotient 2 (by decide) 0 = α₀ ∧ μ.tQuotient 2 (by decide) 1 = α₁ := by
  have hcol0 : (⊥ : YoungDiagram).colLen 0 ≤ 2 := by rw [colLen_bot]; decide
  have hbot : ∀ r : Fin 2, (⊥ : YoungDiagram).abacusRunner 2 r.1 =
      (⊥ : YoungDiagram).shiftedBetaSet (![0, -1] r) := fun r ↦ by
    ext q; fin_cases r
    · change q ∈ (⊥ : YoungDiagram).abacusRunner 2 0 ↔ q ∈ (⊥ : YoungDiagram).shiftedBetaSet 0
      rw [abacusRunner_two_eq_of_two_rows hcol0 0 q, shiftedBetaSet_bot, Set.mem_ofPred_eq,
        rowLen_bot, rowLen_bot]; omega
    · change q ∈ (⊥ : YoungDiagram).abacusRunner 2 1 ↔ q ∈ (⊥ : YoungDiagram).shiftedBetaSet (-1)
      rw [abacusRunner_two_eq_of_two_rows hcol0 1 q, shiftedBetaSet_bot, Set.mem_ofPred_eq,
        rowLen_bot, rowLen_bot]; omega
  have heq := (pCoreQuotientEquiv_eq_iff 2 (by decide) μ
    (⟨⊥, isCore_bot 2⟩, ![α₁.transpose, α₀.transpose])).mpr
    ⟨![0, -1], fun r ↦ by fin_cases r <;> assumption, hbot⟩
  refine ⟨by rw [tCore_def]; exact congrArg Prod.fst heq, ?_, ?_⟩ <;>
    (rw [tQuotient_apply, congrFun (congrArg Prod.snd heq)]; simp)
private theorem mem_shiftedBetaSet_of_colLen_le_one {ν : YoungDiagram} (hν : ν.colLen 0 ≤ 1)
    (c q : ℤ) : q ∈ ν.shiftedBetaSet c ↔ q = c + (ν.rowLen 0 : ℤ) ∨ q ≤ c - 1 := by
  rw [mem_shiftedBetaSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_ | i, hi⟩
    · left; rw [intBetaNumber_apply] at hi; omega
    · right; rw [ν.intBetaNumber_eq_neg_of_colLen_le (hν.trans (by omega))] at hi; omega
  · rintro (rfl | hle)
    · exact ⟨0, by rw [intBetaNumber_apply]; ring⟩
    · exact ⟨(c - q).toNat, by
        rw [ν.intBetaNumber_eq_neg_of_colLen_le (hν.trans (by omega)),
          Int.toNat_of_nonneg (by omega)]; ring⟩
private theorem transpose_bot_eq_bot : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
private theorem isCore_two_horizontal_one : (horizontal 1).IsCore 2 := isCore_horizontal (by decide)
private theorem colLen_vertical_one_le_one : (vertical 1).colLen 0 ≤ 1 := by
  rw [colLen_vertical_zero]
private theorem colLen_horizontal_two_le_one : (horizontal 2).colLen 0 ≤ 1 := by
  rw [colLen_horizontal]; split_ifs <;> decide
private theorem hookProd_of_two_rows {μ : YoungDiagram} (hM : μ.colLen 0 ≤ 2) :
    ∏ c ∈ μ.cells, μ.hookLength c =
      (∏ j ∈ Finset.range (μ.rowLen 0), (μ.rowLen 0 - j - 1 + (μ.colLen j - 0 - 1) + 1)) *
        ∏ j ∈ Finset.range (μ.rowLen 1), (μ.rowLen 1 - j - 1 + (μ.colLen j - 1 - 1) + 1) := by
  rw [prod_cells_eq_prod_range μ hM, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [hookLength_def, armLength_def, legLength_def]

/-- **Benchmark witness `(3, 1)`**. -/
theorem benchmark_three_one :
    let μ := ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ.card = 4 ∧ μ.twoTowerRowWeight 0 = 0 ∧ μ.twoTowerRowWeight 1 = 0 ∧
      μ.twoTowerRowWeight 2 = 1 ∧ (∀ k ≥ 3, μ.twoTowerRowWeight k = 0) ∧
      TauCeti.standardCount μ = 3 ∧ Odd (TauCeti.standardCount μ) ∧
      padicValNat 2 (TauCeti.standardCount μ) = 0 := by
  intro μ
  have hcard : μ.card = 4 := by rw [card_ofRowLensFin]; decide
  have hcol : μ.colLen 0 ≤ 2 := colLen_zero_ofRowLensFin_le _ _
  have hr0 : μ.rowLen 0 = 3 := rowLen_ofRowLensFin _ _ (0 : Fin 2)
  have hr1 : μ.rowLen 1 = 1 := rowLen_ofRowLensFin _ _ (1 : Fin 2)
  obtain ⟨hc, hq0, hq1⟩ := tQuotient_two_eq_of_abacusRunner μ (vertical 2) ⊥
    (by ext q; rw [abacusRunner_two_eq_of_two_rows hcol, hr0, hr1, transpose_bot_eq_bot,
      shiftedBetaSet_bot, Set.mem_ofPred_eq]; omega)
    (by ext q; rw [abacusRunner_two_eq_of_two_rows hcol, hr0, hr1, transpose_vertical,
      mem_shiftedBetaSet_of_colLen_le_one colLen_horizontal_two_le_one,
      rowLen_horizontal_zero]; omega)
  have hvcol : (vertical 2).colLen 0 ≤ 2 := by rw [colLen_vertical_zero]
  have hvr0 : (vertical 2).rowLen 0 = 1 := by rw [rowLen_vertical]; decide
  have hvr1 : (vertical 2).rowLen 1 = 1 := by rw [rowLen_vertical]; decide
  obtain ⟨hvc, hvq0, hvq1⟩ := tQuotient_two_eq_of_abacusRunner (vertical 2) (horizontal 1) ⊥
    (by ext q; rw [abacusRunner_two_eq_of_two_rows hvcol, hvr0, hvr1, transpose_bot_eq_bot,
      shiftedBetaSet_bot, Set.mem_ofPred_eq]; omega)
    (by ext q; rw [abacusRunner_two_eq_of_two_rows hvcol, hvr0, hvr1, transpose_horizontal,
      mem_shiftedBetaSet_of_colLen_le_one colLen_vertical_one_le_one, rowLen_vertical]; simp; omega)
  have hc0 : μ.colLen 0 = 2 := by rw [colLen_ofRowLensFin]; decide
  have hc1 : μ.colLen 1 = 1 := by rw [colLen_ofRowLensFin]; decide
  have hc2 : μ.colLen 2 = 1 := by rw [colLen_ofRowLensFin]; decide
  have hsc : TauCeti.standardCount μ = 3 := by
    rw [TauCeti.standardCount_eq_factorial_div_prod_hookLength, hcard, hookProd_of_two_rows hcol,
      hr0, hr1]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, hc0, hc1, hc2]; decide
  refine ⟨hcard, by rw [twoTowerRowWeight_zero, hc]; simp [YoungDiagram.card],
    by rw [twoTowerRowWeight_succ, twoTowerRowWeight_zero, twoTowerRowWeight_zero, hq0, hq1,
      hvc, tCore_bot]; simp [YoungDiagram.card],
    by rw [twoTowerRowWeight_succ, hq0, hq1, twoTowerRowWeight_bot, add_zero,
      twoTowerRowWeight_succ, hvq0, hvq1, twoTowerRowWeight_zero, twoTowerRowWeight_zero,
      tCore_of_isCore 2 (by decide) isCore_two_horizontal_one, tCore_bot, card_horizontal]
       simp [YoungDiagram.card],
    fun _ hk ↦ twoTowerRowWeight_eq_zero_of_card_lt_pow (K := 3) (by rw [hcard]; decide) hk,
    hsc, by rw [hsc]; decide,
    by rw [hsc, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]⟩

/-- **Benchmark witness `(2, 2)`**. -/
theorem benchmark_two_two :
    let μ := ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ.card = 4 ∧ μ.twoTowerRowWeight 0 = 0 ∧ μ.twoTowerRowWeight 1 = 2 ∧
      (∀ k ≥ 2, μ.twoTowerRowWeight k = 0) ∧
      TauCeti.standardCount μ = 2 ∧ padicValNat 2 (TauCeti.standardCount μ) = 1 := by
  intro μ
  have hcard : μ.card = 4 := by rw [card_ofRowLensFin]; decide
  have hcol : μ.colLen 0 ≤ 2 := colLen_zero_ofRowLensFin_le _ _
  have hr0 : μ.rowLen 0 = 2 := rowLen_ofRowLensFin _ _ (0 : Fin 2)
  have hr1 : μ.rowLen 1 = 2 := rowLen_ofRowLensFin _ _ (1 : Fin 2)
  have hrun : ∀ r : Fin 2, μ.abacusRunner 2 r.1 = (horizontal 1).transpose.shiftedBetaSet
      (if r = 0 then 0 else -1) := fun r ↦ by
    ext q; rw [abacusRunner_two_eq_of_two_rows hcol, hr0, hr1, transpose_horizontal,
      mem_shiftedBetaSet_of_colLen_le_one colLen_vertical_one_le_one, rowLen_vertical]
    fin_cases r <;> simp <;> omega
  obtain ⟨hc, hq0, hq1⟩ := tQuotient_two_eq_of_abacusRunner μ (horizontal 1) (horizontal 1)
    (hrun 0) (hrun 1)
  have hc0 : μ.colLen 0 = 2 := by rw [colLen_ofRowLensFin]; decide
  have hc1 : μ.colLen 1 = 2 := by rw [colLen_ofRowLensFin]; decide
  have hsc : TauCeti.standardCount μ = 2 := by
    rw [TauCeti.standardCount_eq_factorial_div_prod_hookLength, hcard, hookProd_of_two_rows hcol,
      hr0, hr1]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, hc0, hc1]; decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hcard, by rw [twoTowerRowWeight_zero, hc]; simp [YoungDiagram.card],
    by rw [twoTowerRowWeight_succ, twoTowerRowWeight_zero, twoTowerRowWeight_zero, hq0, hq1,
      tCore_of_isCore 2 (by decide) isCore_two_horizontal_one, card_horizontal],
    fun k _ ↦ by rcases k with _ | _ | k <;> [omega; omega;
      (rw [twoTowerRowWeight_succ, hq0, hq1, twoTowerRowWeight_succ,
        tQuotient_of_isCore 2 (by decide) isCore_two_horizontal_one]; simp)],
    hsc, by rw [hsc, Nat.padicValNat_def, Nat.Prime.multiplicity_self]⟩

/-- **Benchmark witness `staircase 2 = (2, 1)`**. -/
theorem benchmark_staircase_two :
    (staircase 2).IsCore 2 ∧ (staircase 2).card = 3 ∧ (staircase 2).twoTowerRowWeight 0 = 3 ∧
      (∀ k ≥ 1, (staircase 2).twoTowerRowWeight k = 0) ∧
      TauCeti.standardCount (staircase 2) = 2 ∧
      padicValNat 2 (TauCeti.standardCount (staircase 2)) = 1 := by
  have hcore := isCore_staircase_two 2; have hcard : (staircase 2).card = 3 := by simp
  have hr0 : (staircase 2).rowLen 0 = 2 := by rw [staircase_def, rowLen_shiftedStaircase]; decide
  have hr1 : (staircase 2).rowLen 1 = 1 := by rw [staircase_def, rowLen_shiftedStaircase]; decide
  have hc1 : (staircase 2).colLen 1 = 1 := by
    rw [(isSelfConjugate_staircase 2).colLen_eq_rowLen 1, hr1]
  have hsc : TauCeti.standardCount (staircase 2) = 2 := by
    rw [TauCeti.standardCount_eq_factorial_div_prod_hookLength, hcard,
      hookProd_of_two_rows (by rw [colLen_zero_staircase]), hr0, hr1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, colLen_zero_staircase 2, hc1]; decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hcore, hcard,
    by rw [twoTowerRowWeight_zero, tCore_of_isCore 2 (by decide) hcore, hcard],
    fun k _ ↦ by rcases k with _ | k <;> [omega;
      (rw [twoTowerRowWeight_succ, tQuotient_of_isCore 2 (by decide) hcore]; simp)],
    hsc, by rw [hsc, Nat.padicValNat_def, Nat.Prime.multiplicity_self]⟩

end YoungDiagram

end
