module

public import PaperLib.NumberTheory.Additive.GeneralizedZeckendorf.Asymptotics
public import PaperLib.NumberTheory.Additive.GeneralizedZeckendorf.Defs
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Digit Moments, Perron Concentration, and Generalized Zeckendorf Digit Density

Exact matrix-moment identities, quantitative Perron–Frobenius expectation and covariance estimates,
linear-in-length variance bounds, and Chebyshev digit-proportion concentration for periodic
generalized Zeckendorf expansions associated with a principal maximal block $L = (a_1, \dots, a_N)$
($N \ge 2$, $a_1 \ge 1$).

## Main declarations

- `PaperLib.GeneralizedZeckendorf.digitWeightMatrix`,
  `PaperLib.GeneralizedZeckendorf.digitWeightMatrix_nonneg`,
  `PaperLib.GeneralizedZeckendorf.digitWeightMatrix_apply_zero_of_lt`,
  `PaperLib.GeneralizedZeckendorf.digitWeightMatrix_apply_zero_of_last`,
  `PaperLib.GeneralizedZeckendorf.digitWeightMatrix_apply_succ`,
  `PaperLib.GeneralizedZeckendorf.digitWeightMatrix_zero_one_pos`
- `PaperLib.GeneralizedZeckendorf.initStepVec`, `PaperLib.GeneralizedZeckendorf.initStepVec_nonneg`,
  `PaperLib.GeneralizedZeckendorf.initStepVec_zero`,
  `PaperLib.GeneralizedZeckendorf.initStepVec_one`,
  `PaperLib.GeneralizedZeckendorf.initStepVec_of_two_le`,
  `PaperLib.GeneralizedZeckendorf.initStepVec_dotProduct`
- `PaperLib.GeneralizedZeckendorf.genZeckFinset`,
  `PaperLib.GeneralizedZeckendorf.card_genZeckFinset`,
  `PaperLib.GeneralizedZeckendorf.card_genZeckFinset_pos`,
  `PaperLib.GeneralizedZeckendorf.card_genZeck_eq_dotProduct`,
  `PaperLib.GeneralizedZeckendorf.sum_getD_genZeckFinset`,
  `PaperLib.GeneralizedZeckendorf.sum_getD_mul_getD_genZeckFinset`
- `PaperLib.GeneralizedZeckendorf.meanDigit`, `PaperLib.GeneralizedZeckendorf.meanDigit_pos`,
  `PaperLib.GeneralizedZeckendorf.genZeckExp`,
  `PaperLib.GeneralizedZeckendorf.exists_abs_genZeckExp_sub_meanDigit_le`,
  `PaperLib.GeneralizedZeckendorf.exists_abs_cov_genZeck_le`,
  `PaperLib.GeneralizedZeckendorf.exists_var_weightedSum_le`
- `PaperLib.GeneralizedZeckendorf.digitProportion`,
  `PaperLib.GeneralizedZeckendorf.revDigitProportion`,
  `PaperLib.GeneralizedZeckendorf.tendsto_digitConcentration`,
  `PaperLib.GeneralizedZeckendorf.tendsto_revDigitConcentration`

## References

* Miller–Wang, *From Fibonacci numbers to central limit type theorems*, JCTA **119** (2012),
  `doi:10.1016/j.jcta.2012.03.014`.
* Grabner–Tichy–Nemes–Pethő, *Generalized Zeckendorf expansions*, Appl. Math. Lett. **7** (1994),
  `doi:10.1016/0893-9659(94)90025-6`.
* Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981,
  `doi:10.1007/0-387-32792-4`.
* Lothaire, *Algebraic Combinatorics on Words*, Cambridge Univ. Press, 2002,
  `doi:10.1017/cbo9781107326019`.
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace PaperLib.GeneralizedZeckendorf

/-! ### 1. Digit-weighted transition matrix and initial step vector -/

private lemma genZeckStep_eq (L : List ℕ) (u : Fin L.length) (d : ℕ) :
    genZeckStep L u d = if d < L[u] then some ⟨0, Fin.pos u⟩
      else if d = L[u] then some ⟨(u + 1) % L.length, Nat.mod_lt _ (Fin.pos u)⟩ else none :=
  genZeckStep_def L u d

private lemma genZeckStep_eq_some_le {L : List ℕ} {u v : Fin L.length} {d : ℕ}
    (h : genZeckStep L u d = some v) : d ≤ L[u] := by
  rw [genZeckStep_eq] at h; split_ifs at h with hlt heq; exacts [hlt.le, heq.le]

private lemma genZeckStep_eq_some_zero_iff {L : List ℕ} {u v : Fin L.length} (hv : (v : ℕ) = 0)
    (d : ℕ) : genZeckStep L u d = some v ↔ d < L[u] ∨ (d = L[u] ∧ (u : ℕ) + 1 = L.length) := by
  rw [genZeckStep_eq]; split_ifs with hlt heq
  · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ congrArg some (Fin.ext hv.symm)⟩
  · constructor
    · intro h; have hm : ((u : ℕ) + 1) % L.length = 0 := by
        simpa [hv] using congrArg Fin.val (Option.some.inj h)
      rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr u.isLt) with hl | hl
      · exact Or.inr ⟨heq, hl⟩
      · rw [Nat.mod_eq_of_lt hl] at hm; omega
    · rintro (h | ⟨_, hl⟩); · exact absurd h hlt
      · exact congrArg some (Fin.ext (by dsimp only; rw [hl, Nat.mod_self, hv]))
  · exact ⟨fun h ↦ by simp at h, by rintro (h | ⟨h, _⟩); exacts [absurd h hlt, absurd h heq]⟩

private lemma genZeckStep_eq_some_ne_zero_iff {L : List ℕ} {u v : Fin L.length}
    (hv : (v : ℕ) ≠ 0) (d : ℕ) : genZeckStep L u d = some v ↔ d = L[u] ∧ (u : ℕ) + 1 = (v : ℕ) := by
  rw [genZeckStep_eq]
  have hv0 : (⟨0, Fin.pos u⟩ : Fin L.length) ≠ v := fun h ↦ hv (congrArg Fin.val h).symm
  split_ifs with hlt heq
  · exact ⟨fun h ↦ absurd (Option.some.inj h) hv0, fun h ↦ absurd h.1 (ne_of_lt hlt)⟩
  · constructor
    · intro h; have hm : ((u : ℕ) + 1) % L.length = (v : ℕ) := by
        simpa using congrArg Fin.val (Option.some.inj h)
      rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr u.isLt) with hl | hl
      · rw [hl, Nat.mod_self] at hm; exact absurd hm.symm hv
      · rw [Nat.mod_eq_of_lt hl] at hm; exact ⟨heq, hm⟩
    · rintro ⟨_, hs⟩
      exact congrArg some (Fin.ext (by dsimp only; rw [hs, Nat.mod_eq_of_lt v.isLt]))
  · exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h.1 heq⟩

private lemma sum_range_genZeckStep (L : List ℕ) (u v : Fin L.length) (f : ℕ → ℝ) :
    (∑ d ∈ Finset.range (L[u] + 1), if genZeckStep L u d = some v then f d else 0) =
      if (v : ℕ) = 0 then (if (u : ℕ) + 1 = L.length then ∑ d ∈ Finset.range (L[u] + 1), f d
        else ∑ d ∈ Finset.range L[u], f d)
      else if (u : ℕ) + 1 = (v : ℕ) then f L[u] else 0 := by
  by_cases hv0 : (v : ℕ) = 0
  · simp only [hv0, ↓reduceIte]; by_cases hl : (u : ℕ) + 1 = L.length
    · simp only [hl, ↓reduceIte]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hs := (genZeckStep_eq_some_zero_iff hv0 d).mpr (by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) with rfl | hlt
        exacts [Or.inr ⟨rfl, hl⟩, Or.inl hlt])
      simp only [hs, ↓reduceIte]
    · simp only [hl, ↓reduceIte, Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
      have htop : ¬ genZeckStep L u L[u] = some v := by rw [genZeckStep_eq_some_zero_iff hv0]; omega
      simp only [htop, ↓reduceIte, zero_add]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp only [(genZeckStep_eq_some_zero_iff hv0 d).mpr (Or.inl (Finset.mem_range.mp hd)),
        ↓reduceIte]
  · simp only [hv0, ↓reduceIte]; by_cases hsucc : (u : ℕ) + 1 = (v : ℕ)
    · simp only [hsucc, ↓reduceIte]; rw [Finset.sum_eq_single L[u]]
      · simp only [(genZeckStep_eq_some_ne_zero_iff hv0 L[u]).mpr ⟨rfl, hsucc⟩, ↓reduceIte]
      · intro d _ hne; have hns : ¬ genZeckStep L u d = some v := by
          rw [genZeckStep_eq_some_ne_zero_iff hv0]; exact fun h ↦ hne h.1
        simp only [hns, ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hm
    · simp only [hsucc, ↓reduceIte]; refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hns : ¬ genZeckStep L u d = some v := by
        rw [genZeckStep_eq_some_ne_zero_iff hv0]; exact fun h ↦ hsucc h.2
      simp only [hns, ↓reduceIte]

/-- Digit-weighted automaton transition matrix `D_L ∈ ℝ^{N × N}`. -/
def digitWeightMatrix (L : List ℕ) : Matrix (Fin L.length) (Fin L.length) ℝ := Matrix.of fun u v ↦
  ∑ d ∈ Finset.range (L[u] + 1), if genZeckStep L u d = some v then (d : ℝ) else 0

theorem digitWeightMatrix_def (L : List ℕ) : digitWeightMatrix L = Matrix.of fun u v ↦
    ∑ d ∈ Finset.range (L[u] + 1), if genZeckStep L u d = some v then (d : ℝ) else 0 := by rfl

theorem digitWeightMatrix_apply (L : List ℕ) (u v : Fin L.length) : digitWeightMatrix L u v =
    ∑ d ∈ Finset.range (L[u] + 1), if genZeckStep L u d = some v then (d : ℝ) else 0 := by rfl

/-- Every entry of `digitWeightMatrix L` is nonnegative. -/
theorem digitWeightMatrix_nonneg (L : List ℕ) (u v : Fin L.length) :
    0 ≤ digitWeightMatrix L u v := by
  rw [digitWeightMatrix_apply]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Entry `(u, 0)` of `digitWeightMatrix L` when `(u : ℕ) + 1 < L.length`. -/
theorem digitWeightMatrix_apply_zero_of_lt {L : List ℕ} {u v : Fin L.length}
    (hl : (u : ℕ) + 1 < L.length) (hv : (v : ℕ) = 0) :
    digitWeightMatrix L u v = ∑ d ∈ Finset.range L[u], (d : ℝ) := by
  rw [digitWeightMatrix_apply, sum_range_genZeckStep]; simp [hv, hl.ne]

/-- Entry `(u, 0)` of `digitWeightMatrix L` at the final state `(u : ℕ) + 1 = L.length`. -/
theorem digitWeightMatrix_apply_zero_of_last {L : List ℕ} {u v : Fin L.length}
    (hl : (u : ℕ) + 1 = L.length) (hv : (v : ℕ) = 0) :
    digitWeightMatrix L u v = ∑ d ∈ Finset.range (L[u] + 1), (d : ℝ) := by
  rw [digitWeightMatrix_apply, sum_range_genZeckStep]; simp [hv, hl]

/-- Entry `(u, u + 1)` of `digitWeightMatrix L` equals `(L[u] : ℝ)`. -/
theorem digitWeightMatrix_apply_succ {L : List ℕ} {u v : Fin L.length}
    (hs : (v : ℕ) = (u : ℕ) + 1) : digitWeightMatrix L u v = (L[u] : ℝ) := by
  rw [digitWeightMatrix_apply, sum_range_genZeckStep]; have hv0 : (v : ℕ) ≠ 0 := by omega
  simp [hv0, hs.symm]

/-- For any principal maximal block `L`, `digitWeightMatrix L 0 1 > 0`. -/
theorem digitWeightMatrix_zero_one_pos {L : List ℕ} (hL : IsPrincipalBlock L) :
    0 < digitWeightMatrix L ⟨0, hL.pos_length⟩ ⟨1, hL.two_le_length⟩ := by
  rw [digitWeightMatrix_apply_succ (by simp)]; exact_mod_cast hL.head_pos

/-- Initial state distribution vector after the nonzero leading digit `d ∈ {1, ..., L[0]}`. -/
def initStepVec (L : List ℕ) : Fin L.length → ℝ := fun v ↦
  ∑ d ∈ Finset.Icc 1 (L.headD 0), if genZeckStep L ⟨0, Fin.pos v⟩ d = some v then (1 : ℝ) else 0

theorem initStepVec_def (L : List ℕ) : initStepVec L = fun v ↦ ∑ d ∈ Finset.Icc 1 (L.headD 0),
    if genZeckStep L ⟨0, Fin.pos v⟩ d = some v then (1 : ℝ) else 0 := by rfl

theorem initStepVec_apply {L : List ℕ} (hL : 0 < L.length) (v : Fin L.length) :
    initStepVec L v = ∑ d ∈ Finset.Icc 1 (L[0]'hL),
      if genZeckStep L ⟨0, hL⟩ d = some v then (1 : ℝ) else 0 := by
  rcases L with _ | ⟨a, t⟩; · simp at hL
  · simp [initStepVec_def]

/-- Every entry of `initStepVec L` is nonnegative. -/
theorem initStepVec_nonneg (L : List ℕ) (v : Fin L.length) : 0 ≤ initStepVec L v := by
  rw [initStepVec_def]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Entry `0` of `initStepVec L` equals `(L[0] : ℝ) - 1` for a principal maximal block `L`. -/
theorem initStepVec_zero {L : List ℕ} (hL : IsPrincipalBlock L) :
    initStepVec L ⟨0, hL.pos_length⟩ = (L[0]'(hL.pos_length) : ℝ) - 1 := by
  rw [initStepVec_apply hL.pos_length]; have h2 := hL.two_le_length
  have hL0 : L[(⟨0, hL.pos_length⟩ : Fin L.length)] = L[0]'hL.pos_length := rfl
  have hsum : ∀ d ∈ Finset.Icc 1 (L[0]'hL.pos_length),
      (if genZeckStep L ⟨0, hL.pos_length⟩ d = some ⟨0, hL.pos_length⟩ then (1 : ℝ) else 0) =
        if d ∈ Finset.Ico 1 (L[0]'hL.pos_length) then 1 else 0 := fun d hd ↦ by
    have hm := Finset.mem_Icc.mp hd; rcases eq_or_lt_of_le hm.2 with rfl | hlt
    · have hns : ¬ genZeckStep L ⟨0, hL.pos_length⟩ (L[0]'hL.pos_length) =
          some ⟨0, hL.pos_length⟩ := by
        have hz : ((⟨0, hL.pos_length⟩ : Fin L.length) : ℕ) = 0 := rfl
        rw [genZeckStep_eq_some_zero_iff rfl, hL0, hz]; omega
      simp [hns]
    · have hs := (genZeckStep_eq_some_zero_iff (u := ⟨0, hL.pos_length⟩)
        (v := ⟨0, hL.pos_length⟩) rfl d).mpr (Or.inl (hL0.symm ▸ hlt))
      simp [hs, Finset.mem_Ico.mpr ⟨hm.1, hlt⟩]
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_comm, Finset.inter_eq_left.mpr Finset.Ico_subset_Icc_self, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hL.head_pos, Nat.cast_one]

/-- Entry `1` of `initStepVec L` equals `1` for a principal maximal block `L`. -/
theorem initStepVec_one {L : List ℕ} (hL : IsPrincipalBlock L) :
    initStepVec L ⟨1, hL.two_le_length⟩ = 1 := by
  rw [initStepVec_apply hL.pos_length, Finset.sum_eq_single (L[0]'hL.pos_length)]
  · have hL0 : L[(⟨0, hL.pos_length⟩ : Fin L.length)] = L[0]'hL.pos_length := rfl
    simp only [(genZeckStep_eq_some_ne_zero_iff (v := ⟨1, hL.two_le_length⟩) (by simp)
      (L[0]'hL.pos_length)).mpr ⟨hL0.symm, rfl⟩, ↓reduceIte]
  · intro d _ hne
    have hns : ¬ genZeckStep L ⟨0, hL.pos_length⟩ d = some ⟨1, hL.two_le_length⟩ := by
      rw [genZeckStep_eq_some_ne_zero_iff (by simp), Fin.getElem_fin]; exact fun h ↦ hne h.1
    simp only [hns, ↓reduceIte]
  · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨hL.head_pos, le_rfl⟩) hm

/-- Entries `v ≥ 2` of `initStepVec L` vanish for a principal maximal block `L`. -/
theorem initStepVec_of_two_le {L : List ℕ} (hL : IsPrincipalBlock L) {v : Fin L.length}
    (hv : 2 ≤ (v : ℕ)) : initStepVec L v = 0 := by
  rw [initStepVec_apply hL.pos_length]; refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hns : ¬ genZeckStep L ⟨0, hL.pos_length⟩ d = some v := by
    rw [genZeckStep_eq_some_ne_zero_iff (by omega)]; simp only [zero_add]; omega
  simp only [hns, ↓reduceIte]

/-- Explicit dot-product formula `initStepVec L ⬝ᵥ x = (L[0] - 1) * x 0 + x 1`. -/
theorem initStepVec_dotProduct {L : List ℕ} (hL : IsPrincipalBlock L) (x : Fin L.length → ℝ) :
    initStepVec L ⬝ᵥ x =
      ((L[0]'(hL.pos_length) : ℝ) - 1) * x ⟨0, hL.pos_length⟩ + x ⟨1, hL.two_le_length⟩ := by
  let v₀ : Fin L.length := ⟨0, hL.pos_length⟩; let v₁ : Fin L.length := ⟨1, hL.two_le_length⟩
  have hne : v₀ ≠ v₁ := Fin.ne_of_val_ne (by simp [v₀, v₁])
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v₁⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase v₀).erase v₁, initStepVec L i * x i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have h0 : (i : ℕ) ≠ 0 :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have h1 : (i : ℕ) ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [initStepVec_of_two_le hL (by omega), zero_mul]
  rw [hrest, add_zero, initStepVec_zero hL, initStepVec_one hL, one_mul]

private lemma transitionMatrix_eq_sum_step (L : List ℕ) (u v : Fin L.length) :
    transitionMatrix L u v =
      ∑ d ∈ Finset.range (L[u] + 1), if genZeckStep L u d = some v then (1 : ℝ) else 0 := by
  rw [transitionMatrix_apply, sum_range_genZeckStep]; by_cases hv0 : (v : ℕ) = 0
  · by_cases hl : (u : ℕ) + 1 = L.length
    · simp only [hv0, hl, (Fin.pos u).ne', ↓reduceIte, add_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; ring
    · simp only [hv0, hl, Nat.succ_ne_zero, ↓reduceIte, add_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
  · simp [hv0]

private lemma sum_step_mulVec {L : List ℕ} (s : Finset ℕ) (u : Fin L.length) (c : ℕ → ℝ)
    (g : Fin L.length → ℝ) :
    (∑ d ∈ s, match genZeckStep L u d with | none => 0 | some v => c d * g v) =
      ∑ v : Fin L.length, (∑ d ∈ s, if genZeckStep L u d = some v then c d else 0) * g v := by
  have hm : ∀ d ∈ s, (match genZeckStep L u d with | none => 0 | some v => c d * g v) =
      ∑ v : Fin L.length, (if genZeckStep L u d = some v then c d else 0) * g v :=
    fun d _ ↦ by cases genZeckStep L u d <;> simp
  rw [Finset.sum_congr rfl hm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm

/-! ### 2. Admissible length-`M` finset and exact matrix-moment formulas -/

/-- The finite set $\mathcal{H}_M$ of admissible length-`M` tuples in `IsGenZeckendorf L`. -/
noncomputable def genZeckFinset (L : List ℕ) (M : ℕ) : Finset (List ℕ) :=
  if IsPrincipalBlock L ∧ 1 ≤ M then
    (Finset.Ico (fundamentalSeq L M) (fundamentalSeq L (M + 1))).image (genZeckRep L)
  else ∅

theorem genZeckFinset_def (L : List ℕ) (M : ℕ) : genZeckFinset L M = if IsPrincipalBlock L ∧ 1 ≤ M
    then (Finset.Ico (fundamentalSeq L M) (fundamentalSeq L (M + 1))).image (genZeckRep L)
    else ∅ := by rfl

@[simp] theorem genZeckFinset_zero (L : List ℕ) : genZeckFinset L 0 = ∅ := by
  simp [genZeckFinset_def]

@[simp] theorem mem_genZeckFinset {L : List ℕ} {M : ℕ} {ε : List ℕ} :
    ε ∈ genZeckFinset L M ↔ IsGenZeckendorf L ε ∧ ε.length = M := by
  rw [genZeckFinset_def]; constructor
  · intro h; split_ifs at h with hc
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h; rw [Finset.mem_Ico] at hn
      exact ⟨isGenZeckendorf_genZeckRep hc.1 ((one_le_fundamentalSeq hc.1 hc.2).trans hn.1),
        length_genZeckRep_of_mem_Ico hc.1 hc.2 hn⟩
    · simp at h
  · rintro ⟨hε, rfl⟩; have hε' := (isGenZeckendorf_iff L ε).mp hε; have hL := hε'.1.isPrincipalBlock
    have hpos : 1 ≤ ε.length := by cases ε with | nil => simp at hε | cons _ _ => simp
    have hge := (isGenZeckendorf_iff_fundamentalSeq_le hL hpos hε'.1 rfl).mp hε
    simp only [hL, hpos, and_self, ↓reduceIte, Finset.mem_image]
    exact ⟨convList ε (fundamentalSeq L),
      Finset.mem_Ico.mpr ⟨hge, convList_lt_fundamentalSeq_succ hε'.1⟩,
      (genZeckRep_eq_iff hL ((one_le_fundamentalSeq hL hpos).trans hge)).mpr ⟨hε, rfl⟩⟩

/-- Exact cardinality `(genZeckFinset L M).card = H_{M+1} - H_M` for `M ≥ 1`. -/
theorem card_genZeckFinset {L : List ℕ} (hL : IsPrincipalBlock L) {M : ℕ} (hM : 1 ≤ M) :
    (genZeckFinset L M).card = fundamentalSeq L (M + 1) - fundamentalSeq L M := by
  rw [genZeckFinset_def]; simp only [hL, hM, and_self, ↓reduceIte]
  rw [Finset.card_image_of_injOn, Nat.card_Ico]; intro a ha b hb hab
  have ha1 := (one_le_fundamentalSeq hL hM).trans (Finset.mem_Ico.mp (by simpa using ha)).1
  have hb1 := (one_le_fundamentalSeq hL hM).trans (Finset.mem_Ico.mp (by simpa using hb)).1
  calc a = convList (genZeckRep L a) (fundamentalSeq L) := (convList_genZeckRep hL ha1).symm
    _ = convList (genZeckRep L b) (fundamentalSeq L) := by rw [hab]
    _ = b := convList_genZeckRep hL hb1

/-- `genZeckFinset L M` has strictly positive cardinality for `M ≥ 1`. -/
theorem card_genZeckFinset_pos {L : List ℕ} (hL : IsPrincipalBlock L) {M : ℕ} (hM : 1 ≤ M) :
    0 < (genZeckFinset L M).card := by
  rw [card_genZeckFinset hL hM]; have := fundamentalSeq_lt_succ hL hM; omega

private def validWords (L : List ℕ) (u : Fin L.length) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (Finset.range (L[u] + 1)).biUnion fun d ↦
      match genZeckStep L u d with | none => ∅ | some v => (validWords L v m).image (d :: ·)

private lemma mem_validWords {L : List ℕ} {u : Fin L.length} {m : ℕ} {ε : List ℕ} :
    ε ∈ validWords L u m ↔ ε.length = m ∧ (runGenZeck L u ε).isSome := by
  induction m generalizing u ε with
  | zero => simp only [validWords, Finset.mem_singleton, List.length_eq_zero_iff]
            exact ⟨by rintro rfl; simp, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [validWords, Finset.mem_biUnion, Finset.mem_range]; constructor
    · rintro ⟨d, _, hm⟩; cases hs : genZeckStep L u d with
      | none => simp [hs] at hm
      | some v => simp only [hs, Finset.mem_image] at hm; obtain ⟨t, ht, rfl⟩ := hm
                  obtain ⟨hl, hr⟩ := (ih (u := v) (ε := t)).mp ht
                  exact ⟨by simp [hl], by simpa [runGenZeck_cons, hs] using hr⟩
    · rintro ⟨hl, hr⟩; rcases ε with _ | ⟨d, t⟩; · simp at hl
      · simp only [runGenZeck_cons] at hr; cases hs : genZeckStep L u d with
        | none => simp [hs] at hr
        | some v =>
          simp only [hs, Option.bind_some] at hr
          exact ⟨d, Nat.lt_succ_iff.mpr (genZeckStep_eq_some_le hs), by
            simp only [hs, Finset.mem_image]
            exact ⟨t, (ih (u := v) (ε := t)).mpr ⟨by simpa using hl, hr⟩, rfl⟩⟩

private lemma pairwiseDisjoint_cons_image (s : Finset ℕ) (g : ℕ → Finset (List ℕ)) :
    (s : Set ℕ).PairwiseDisjoint fun d ↦ (g d).image (d :: ·) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨_, _, hc⟩ := Finset.mem_image.mp h₂
    exact hne (List.cons.inj hc).1.symm

private lemma sum_validWords_succ (L : List ℕ) (u : Fin L.length) (m : ℕ) (f : List ℕ → ℝ) :
    ∑ ε ∈ validWords L u (m + 1), f ε = ∑ d ∈ Finset.range (L[u] + 1),
      match genZeckStep L u d with
      | none => 0 | some v => ∑ t ∈ validWords L v m, f (d :: t) := by
  let g : ℕ → Finset (List ℕ) := fun d ↦
    match genZeckStep L u d with | none => ∅ | some v => validWords L v m
  have hv : validWords L u (m + 1) = (Finset.range (L[u] + 1)).biUnion fun d ↦
      (g d).image (d :: ·) := by
    simp only [validWords, g]
    exact Finset.biUnion_congr rfl fun d _ ↦ by cases genZeckStep L u d <;> simp
  rw [hv, Finset.sum_biUnion (pairwiseDisjoint_cons_image _ _)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; dsimp only [g]
  cases genZeckStep L u d with
  | none => simp | some v => exact Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2

private lemma sum_validWords_drop (L : List ℕ) (k m : ℕ) (φ : List ℕ → ℝ) (vec : Fin L.length → ℝ)
    (hvec : ∀ v, ∑ t ∈ validWords L v m, φ t = vec v) (u : Fin L.length) :
    ∑ ε ∈ validWords L u (k + m), φ (ε.drop k) = (transitionMatrix L ^ k *ᵥ vec) u := by
  induction k generalizing u with
  | zero => simpa using hvec u
  | succ k ih =>
    rw [Nat.succ_add, sum_validWords_succ]
    have hi : (∑ d ∈ Finset.range (L[u] + 1), match genZeckStep L u d with
        | none => 0 | some v => ∑ t ∈ validWords L v (k + m), φ ((d :: t).drop (k + 1))) =
        ∑ d ∈ Finset.range (L[u] + 1), match genZeckStep L u d with
          | none => 0 | some v => (1 : ℝ) * (transitionMatrix L ^ k *ᵥ vec) v :=
      Finset.sum_congr rfl fun d _ ↦ by
        cases genZeckStep L u d with | none => rfl | some v => simpa using ih v
    rw [hi, sum_step_mulVec]
    have hd : (∑ v : Fin L.length, (∑ d ∈ Finset.range (L[u] + 1),
        if genZeckStep L u d = some v then (1 : ℝ) else 0) * (transitionMatrix L ^ k *ᵥ vec) v) =
        (transitionMatrix L *ᵥ (transitionMatrix L ^ k *ᵥ vec)) u := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [← transitionMatrix_eq_sum_step]
    rw [hd, Matrix.mulVec_mulVec, ← pow_succ']

private lemma sum_validWords_head_mul_drop (L : List ℕ) (m : ℕ) (φ : List ℕ → ℝ)
    (vec : Fin L.length → ℝ) (hvec : ∀ v, ∑ t ∈ validWords L v m, φ t = vec v)
    (u : Fin L.length) :
    ∑ ε ∈ validWords L u (1 + m), (ε.getD 0 0 : ℝ) * φ (ε.drop 1) =
      (digitWeightMatrix L *ᵥ vec) u := by
  rw [Nat.one_add, sum_validWords_succ]
  have hi : (∑ d ∈ Finset.range (L[u] + 1), match genZeckStep L u d with
      | none => 0
      | some v => ∑ t ∈ validWords L v m, ((d :: t).getD 0 0 : ℝ) * φ ((d :: t).drop 1)) =
      ∑ d ∈ Finset.range (L[u] + 1), match genZeckStep L u d with
        | none => 0 | some v => (d : ℝ) * vec v := Finset.sum_congr rfl fun d _ ↦ by
    cases genZeckStep L u d with | none => rfl | some v => simp [← Finset.mul_sum, hvec v]
  rw [hi, sum_step_mulVec, Matrix.mulVec]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [← digitWeightMatrix_apply]

private lemma sum_genZeckFinset_succ {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ)
    (φ : List ℕ → ℝ) (vec : Fin L.length → ℝ)
    (hvec : ∀ v, ∑ t ∈ validWords L v m, φ t = vec v) :
    ∑ ε ∈ genZeckFinset L (m + 1), φ (ε.drop 1) = initStepVec L ⬝ᵥ vec := by
  let g : ℕ → Finset (List ℕ) := fun d ↦
    match genZeckStep L ⟨0, hL.pos_length⟩ d with | none => ∅ | some v => validWords L v m
  have hp : genZeckFinset L (m + 1) =
      (Finset.Icc 1 (L[0]'hL.pos_length)).biUnion fun d ↦ (g d).image (d :: ·) := by
    ext ε; rw [mem_genZeckFinset, Finset.mem_biUnion]; constructor
    · rintro ⟨hε, hlen⟩; rcases ε with _ | ⟨d, t⟩; · simp at hlen
      · have hε' := (isGenZeckendorf_iff L (d :: t)).mp hε
        have hrun := (isGenZeckendorfCirc_iff_runGenZeck hL _).mp hε'.1
        rw [runGenZeck_cons] at hrun
        cases hs : genZeckStep L ⟨0, hL.pos_length⟩ d with
        | none => simp [hs] at hrun
        | some v => simp only [hs, Option.bind_some] at hrun
                    exact ⟨d, Finset.mem_Icc.mpr ⟨(isCoeffFn_cons d t).mp hε'.2,
                      genZeckStep_eq_some_le hs⟩, by simp only [g, hs, Finset.mem_image]; exact
                      ⟨t, mem_validWords.mpr ⟨by simpa using hlen, hrun⟩, rfl⟩⟩
    · rintro ⟨d, hd, hmem⟩; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hmem
      cases hs : genZeckStep L ⟨0, hL.pos_length⟩ d with
      | none => simp [g, hs] at ht
      | some v => simp only [g, hs] at ht; obtain ⟨htl, htr⟩ := mem_validWords.mp ht
                  refine ⟨(isGenZeckendorf_iff L (d :: t)).mpr
                    ⟨(isGenZeckendorfCirc_iff_runGenZeck hL _).mpr ?_, ?_⟩, by simp [htl]⟩
                  · simpa [runGenZeck_cons, hs] using htr
                  · exact (isCoeffFn_cons d t).mpr (Finset.mem_Icc.mp hd).1
  rw [hp, Finset.sum_biUnion (pairwiseDisjoint_cons_image _ _)]
  have hm : (∑ d ∈ Finset.Icc 1 (L[0]'hL.pos_length),
      ∑ ε ∈ (g d).image (d :: ·), φ (ε.drop 1)) =
      ∑ d ∈ Finset.Icc 1 (L[0]'hL.pos_length), match genZeckStep L ⟨0, hL.pos_length⟩ d with
        | none => 0 | some v => (1 : ℝ) * vec v := Finset.sum_congr rfl fun d _ ↦ by
    dsimp only [g]; cases genZeckStep L ⟨0, hL.pos_length⟩ d with
    | none => simp | some v =>
      rw [Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
      simpa only [List.drop_succ_cons, List.drop_zero, one_mul] using hvec v
  rw [hm, sum_step_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [initStepVec_apply hL.pos_length v]

private lemma getD_drop (ε : List ℕ) (a b : ℕ) : (ε.drop a).getD b 0 = ε.getD (a + b) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma sum_validWords_one (L : List ℕ) (m : ℕ) (u : Fin L.length) :
    ∑ _ ∈ validWords L u m, (1 : ℝ) = (transitionMatrix L ^ m *ᵥ fun _ ↦ 1) u :=
  sum_validWords_drop L m 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ by simp [validWords]) u

private lemma sum_validWords_getD (L : List ℕ) (k m : ℕ) (hk : k < m) (u : Fin L.length) :
    ∑ t ∈ validWords L u m, (t.getD k 0 : ℝ) =
      (transitionMatrix L ^ k *ᵥ (digitWeightMatrix L *ᵥ
        (transitionMatrix L ^ (m - 1 - k) *ᵥ fun _ ↦ 1))) u := by
  have h1 : (∑ t ∈ validWords L u m, (t.getD k 0 : ℝ)) =
      ∑ t ∈ validWords L u (k + (1 + (m - 1 - k))), ((t.drop k).getD 0 0 : ℝ) * 1 := by
    rw [show k + (1 + (m - 1 - k)) = m by omega]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [getD_drop, add_zero, mul_one]
  rw [h1]; exact sum_validWords_drop L k (1 + (m - 1 - k)) (fun s ↦ (s.getD 0 0 : ℝ) * 1) _
    (fun w ↦ sum_validWords_head_mul_drop L (m - 1 - k) (fun _ ↦ 1) _
      (sum_validWords_one L (m - 1 - k)) w) u

/-- Matrix formula for `((genZeckFinset L M).card : ℝ)` when `IsPrincipalBlock L` and `1 ≤ M`. -/
theorem card_genZeck_eq_dotProduct {L : List ℕ} (hL : IsPrincipalBlock L) {M : ℕ} (hM : 1 ≤ M) :
    ((genZeckFinset L M).card : ℝ) =
      initStepVec L ⬝ᵥ (transitionMatrix L ^ (M - 1) *ᵥ fun _ ↦ 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  rw [show ((genZeckFinset L (m + 1)).card : ℝ) = ∑ _ ∈ genZeckFinset L (m + 1), (1 : ℝ) by simp,
    Nat.add_sub_cancel]
  exact sum_genZeckFinset_succ hL m (fun _ ↦ 1) _ (sum_validWords_one L m)

/-- Exact first-moment formula over `genZeckFinset L M` for `1 ≤ k < M`. -/
theorem sum_getD_genZeckFinset {L : List ℕ} (hL : IsPrincipalBlock L) {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k < M) :
    ∑ ε ∈ genZeckFinset L M, (ε.getD k 0 : ℝ) =
      initStepVec L ⬝ᵥ (transitionMatrix L ^ (k - 1) *ᵥ (digitWeightMatrix L *ᵥ
        (transitionMatrix L ^ (M - 1 - k) *ᵥ fun _ ↦ 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ M)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have heq : ∑ ε ∈ genZeckFinset L (m + 1), (ε.getD (k' + 1) 0 : ℝ) =
      ∑ ε ∈ genZeckFinset L (m + 1), ((ε.drop 1).getD k' 0 : ℝ) :=
    Finset.sum_congr rfl fun ε _ ↦ by rw [getD_drop, add_comm 1 k']
  rw [heq, Nat.add_sub_cancel, show m + 1 - 1 - (k' + 1) = m - 1 - k' by omega]
  exact sum_genZeckFinset_succ hL m (fun t ↦ (t.getD k' 0 : ℝ)) _
    (sum_validWords_getD L k' m (by omega))

/-- Exact second-moment formula over `genZeckFinset L M` for `1 ≤ k < j < M`. -/
theorem sum_getD_mul_getD_genZeckFinset {L : List ℕ} (hL : IsPrincipalBlock L) {M k j : ℕ}
    (hk1 : 1 ≤ k) (hkj : k < j) (hjM : j < M) :
    ∑ ε ∈ genZeckFinset L M, (ε.getD k 0 : ℝ) * (ε.getD j 0 : ℝ) =
      initStepVec L ⬝ᵥ (transitionMatrix L ^ (k - 1) *ᵥ (digitWeightMatrix L *ᵥ
        (transitionMatrix L ^ (j - k - 1) *ᵥ (digitWeightMatrix L *ᵥ
          (transitionMatrix L ^ (M - 1 - j) *ᵥ fun _ ↦ 1))))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ M)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
  have heq : ∑ ε ∈ genZeckFinset L (m + 1), (ε.getD (k' + 1) 0 : ℝ) * (ε.getD (j' + 1) 0 : ℝ) =
      ∑ ε ∈ genZeckFinset L (m + 1), ((ε.drop 1).getD k' 0 : ℝ) * ((ε.drop 1).getD j' 0 : ℝ) :=
    Finset.sum_congr rfl fun ε _ ↦ by rw [getD_drop, getD_drop, add_comm 1 k', add_comm 1 j']
  rw [heq, Nat.add_sub_cancel, show j' + 1 - (k' + 1) - 1 = j' - k' - 1 by omega,
    show m + 1 - 1 - (j' + 1) = m - 1 - j' by omega]
  refine sum_genZeckFinset_succ hL m (fun t ↦ (t.getD k' 0 : ℝ) * (t.getD j' 0 : ℝ)) _ fun v ↦ ?_
  have h1 : (∑ t ∈ validWords L v m, (t.getD k' 0 : ℝ) * (t.getD j' 0 : ℝ)) =
      ∑ t ∈ validWords L v (k' + (1 + (m - 1 - k'))),
        ((t.drop k').getD 0 0 : ℝ) * (((t.drop k').drop 1).getD (j' - k' - 1) 0 : ℝ) := by
    rw [show k' + (1 + (m - 1 - k')) = m by omega]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [getD_drop, add_zero, List.drop_drop, getD_drop, show k' + 1 + (j' - k' - 1) = j' by omega]
  rw [h1]; refine (sum_validWords_drop L k' _ (fun s ↦ (s.getD 0 0 : ℝ) *
    (s.drop 1).getD (j' - k' - 1) 0) _ (fun w ↦ sum_validWords_head_mul_drop L _
      (fun r ↦ (r.getD (j' - k' - 1) 0 : ℝ)) _
      (sum_validWords_getD L (j' - k' - 1) (m - 1 - k') (by omega)) w) v).trans ?_
  rw [show m - 1 - k' - 1 - (j' - k' - 1) = m - 1 - j' by omega]

/-! ### 3. Mean digit, Perron projection bounds, and variance estimate -/

/-- Asymptotic mean digit value `μ_L` for a principal maximal block `L`. -/
noncomputable def meanDigit (L : List ℕ) : ℝ :=
  (leftPerronVec L ⬝ᵥ (digitWeightMatrix L *ᵥ rightPerronVec L)) /
    (dominantZero L * (leftPerronVec L ⬝ᵥ rightPerronVec L))

theorem meanDigit_def (L : List ℕ) : meanDigit L =
    (leftPerronVec L ⬝ᵥ (digitWeightMatrix L *ᵥ rightPerronVec L)) /
      (dominantZero L * (leftPerronVec L ⬝ᵥ rightPerronVec L)) := by rfl

/-- For every principal maximal block `L`, `0 < meanDigit L`. -/
theorem meanDigit_pos {L : List ℕ} (hL : IsPrincipalBlock L) : 0 < meanDigit L := by
  have : Nonempty (Fin L.length) := ⟨⟨0, hL.pos_length⟩⟩
  have hden : 0 < dominantZero L * (leftPerronVec L ⬝ᵥ rightPerronVec L) := mul_pos
    (dominantZero_pos hL) (Finset.sum_pos (fun u _ ↦ mul_pos (leftPerronVec_pos hL u)
      (rightPerronVec_pos hL u)) Finset.univ_nonempty)
  have hrow_nn : ∀ u, 0 ≤ (digitWeightMatrix L *ᵥ rightPerronVec L) u := fun u ↦ by
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg (digitWeightMatrix_nonneg L u v) (rightPerronVec_pos hL v).le
  have hrow0 : 0 < (digitWeightMatrix L *ᵥ rightPerronVec L) ⟨0, hL.pos_length⟩ := by
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_pos' (fun v _ ↦ mul_nonneg
      (digitWeightMatrix_nonneg L _ v) (rightPerronVec_pos hL v).le)
      ⟨⟨1, hL.two_le_length⟩, Finset.mem_univ _, mul_pos (digitWeightMatrix_zero_one_pos hL)
        (rightPerronVec_pos hL _)⟩
  have hnum : 0 < leftPerronVec L ⬝ᵥ (digitWeightMatrix L *ᵥ rightPerronVec L) := Finset.sum_pos'
    (fun u _ ↦ mul_nonneg (leftPerronVec_pos hL u).le (hrow_nn u))
    ⟨⟨0, hL.pos_length⟩, Finset.mem_univ _, mul_pos (leftPerronVec_pos hL _) hrow0⟩
  rw [meanDigit_def]; exact div_pos hnum hden

/-- Uniform empirical expectation over `genZeckFinset L M`. -/
noncomputable def genZeckExp (L : List ℕ) (M : ℕ) (f : List ℕ → ℝ) : ℝ :=
  (∑ ε ∈ genZeckFinset L M, f ε) / ((genZeckFinset L M).card : ℝ)

theorem genZeckExp_def (L : List ℕ) (M : ℕ) (f : List ℕ → ℝ) :
    genZeckExp L M f = (∑ ε ∈ genZeckFinset L M, f ε) / ((genZeckFinset L M).card : ℝ) := by rfl

private lemma genZeckExp_sum {ι : Type*} (L : List ℕ) (M : ℕ) (s : Finset ι)
    (f : ι → List ℕ → ℝ) :
    genZeckExp L M (fun ε ↦ ∑ i ∈ s, f i ε) = ∑ i ∈ s, genZeckExp L M (f i) := by
  simp only [genZeckExp_def, Finset.sum_div]; rw [Finset.sum_comm]

private lemma abs_genZeckExp_le {L : List ℕ} {M : ℕ} {f : List ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ ε ∈ genZeckFinset L M, |f ε| ≤ B) : |genZeckExp L M f| ≤ B := by
  rcases eq_or_ne (genZeckFinset L M).card 0 with h0 | hne
  · simp [genZeckExp_def, h0, hB]
  · have hpos : (0 : ℝ) < (genZeckFinset L M).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [genZeckExp_def, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum hf).trans_eq (by simp [nsmul_eq_mul, mul_comm])

private lemma getD_le_foldr_max {L ε : List ℕ} (hε : IsGenZeckendorf L ε) (i : ℕ) :
    (ε.getD i 0 : ℝ) ≤ ((L.foldr max 0 : ℕ) : ℝ) := by
  by_cases hi : i < ε.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact Nat.cast_le.mpr (((isGenZeckendorf_iff L ε).mp hε).1.getElem_le hi)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]

private noncomputable abbrev pProj (L : List ℕ) :=
  Matrix.vecMulVec (rightPerronVec L) ((leftPerronVec L ⬝ᵥ rightPerronVec L)⁻¹ • leftPerronVec L)

private noncomputable abbrev sMat (L : List ℕ) (m : ℕ) :=
  ((dominantZero L)⁻¹ • transitionMatrix L) ^ m

private lemma pow_transitionMatrix_eq_smul_scaled {L : List ℕ} (hL : IsPrincipalBlock L) (m : ℕ) :
    transitionMatrix L ^ m = (dominantZero L) ^ m • sMat L m := by
  rw [sMat, smul_pow, smul_smul, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero m (dominantZero_pos hL).ne'), one_smul]

private lemma norm_sub_pow_sub_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {M P : Matrix n n ℝ} {C ρ : ℝ} (hρ0 : 0 < ρ)
    (hpow : ∀ m, ‖M ^ m - P‖ ≤ C * ρ ^ m) {a : ℕ} (ha : 1 ≤ a) :
    ‖M ^ (a - 1) - P‖ ≤ C * ρ⁻¹ * ρ ^ a := by
  have h := hpow (a - 1)
  have hp : ρ ^ (a - 1) = ρ⁻¹ * ρ ^ a := by
    conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    rw [← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul]
  rwa [hp, ← mul_assoc] at h

private lemma norm_mul_le_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul hA hB (norm_nonneg B) ((norm_nonneg A).trans hA))

private lemma scaled_sandwich1 {n : Type*} [Fintype n]
    (a b : ℝ) (A D B : Matrix n n ℝ) (v : n → ℝ) :
    (a • A) *ᵥ (D *ᵥ ((b • B) *ᵥ v)) = (a * b) • ((A * D * B) *ᵥ v) := by
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul,
    smul_smul, Matrix.mul_assoc]; rw [mul_comm b a]

private lemma scaled_sandwich2 {n : Type*} [Fintype n]
    (a b c : ℝ) (A D B C : Matrix n n ℝ) (v : n → ℝ) :
    (a • A) *ᵥ (D *ᵥ ((b • B) *ᵥ (D *ᵥ ((c • C) *ᵥ v)))) =
      (a * b * c) • ((A * D * B * D * C) *ᵥ v) := by
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul,
    smul_smul, Matrix.mul_assoc]; rw [show c * b * a = a * b * c by ring]

private lemma abs_initStepVec_dotProduct_mulVec_le (L : List ℕ)
    (X : Matrix (Fin L.length) (Fin L.length) ℝ) :
    |initStepVec L ⬝ᵥ (X *ᵥ fun _ ↦ 1)| ≤
      (∑ u : Fin L.length, |initStepVec L u|) * (L.length : ℝ) * ‖X‖ := by
  rw [dotProduct]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ u : Fin L.length, |initStepVec L u * (X *ᵥ fun _ ↦ 1) u|
      ≤ ∑ u : Fin L.length, |initStepVec L u| * ((L.length : ℝ) * ‖X‖) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_; rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [Matrix.mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun v _ ↦ by
          simpa [mul_one, Real.norm_eq_abs] using
            Matrix.norm_apply_le_linfty_opNorm X u v).trans_eq (by simp [nsmul_eq_mul])
    _ = (∑ u : Fin L.length, |initStepVec L u|) * (L.length : ℝ) * ‖X‖ := by
        rw [← Finset.sum_mul]; ring

private lemma perronProj_mul_digitWeight_mul_perronProj {L : List ℕ} (hL : IsPrincipalBlock L) :
    pProj L * digitWeightMatrix L * pProj L = (dominantZero L * meanDigit L) • pProj L := by
  have : Nonempty (Fin L.length) := ⟨⟨0, hL.pos_length⟩⟩
  have hs : leftPerronVec L ⬝ᵥ rightPerronVec L ≠ 0 := (Finset.sum_pos
    (fun u _ ↦ mul_pos (leftPerronVec_pos hL u) (rightPerronVec_pos hL u)) Finset.univ_nonempty).ne'
  ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pProj,
    Matrix.vecMulVec_apply, Pi.smul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hi : (∑ x : Fin L.length, ∑ y : Fin L.length, rightPerronVec L i *
      ((leftPerronVec L ⬝ᵥ rightPerronVec L)⁻¹ * leftPerronVec L x) * digitWeightMatrix L x y *
      (rightPerronVec L y * ((leftPerronVec L ⬝ᵥ rightPerronVec L)⁻¹ * leftPerronVec L j))) =
      (rightPerronVec L i * ((leftPerronVec L ⬝ᵥ rightPerronVec L)⁻¹ * leftPerronVec L j)) *
        ((leftPerronVec L ⬝ᵥ rightPerronVec L)⁻¹ *
          (leftPerronVec L ⬝ᵥ (digitWeightMatrix L *ᵥ rightPerronVec L))) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hi, meanDigit_def]; field_simp [(dominantZero_pos hL).ne', hs]

private lemma exists_perron_scaled_bound {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C B c₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < c₀ ∧
      (∀ m, ‖sMat L m - pProj L‖ ≤ C * ρ ^ m) ∧ (∀ m, ‖sMat L m‖ ≤ B) ∧ ‖pProj L‖ ≤ B ∧
      (∀ M, 1 ≤ M → c₀ * dominantZero L ^ (M - 1) ≤ ((genZeckFinset L M).card : ℝ)) := by
  have : Nonempty (Fin L.length) := ⟨⟨0, hL.pos_length⟩⟩; set ψ := dominantZero L
  obtain ⟨_, _, _, hPp, ρ, hρ, C₀, hC₀, hexp, _⟩ :=
    exists_perronProjection_exp_bound_transitionMatrix hL
  set C : ℝ := max C₀ (‖(1 : Matrix (Fin L.length) (Fin L.length) ℝ) - pProj L‖ + 1)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hpow : ∀ m, ‖sMat L m - pProj L‖ ≤ C * ρ ^ m := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [sMat, pow_zero, pow_zero, mul_one]
      exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    · exact (hexp m (Nat.pos_of_ne_zero hm)).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.1.le _))
  set B : ℝ := ‖pProj L‖ + C
  have hn : ∀ m, ‖sMat L m‖ ≤ B := fun m ↦ calc
    ‖sMat L m‖ = ‖pProj L + (sMat L m - pProj L)‖ := by congr 1; abel
    _ ≤ ‖pProj L‖ + C * ρ ^ m := (norm_add_le _ _).trans (add_le_add_right (hpow m) _)
    _ ≤ ‖pProj L‖ + C * 1 := add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_one₀ hρ.1.le hρ.2.le) hC.le) _
    _ = B := by ring
  set α : ℝ := initStepVec L ⬝ᵥ (pProj L *ᵥ fun _ ↦ 1)
  have hα : 0 < α := by
    rw [show α = initStepVec L ⬝ᵥ (pProj L *ᵥ fun _ ↦ 1) from rfl, initStepVec_dotProduct hL]
    have hL0 : (0 : ℝ) ≤ (L[0]'hL.pos_length : ℝ) - 1 :=
      sub_nonneg.mpr (by exact_mod_cast hL.head_pos)
    have h1 : 0 ≤ (pProj L *ᵥ fun _ ↦ 1) ⟨0, hL.pos_length⟩ := by
      rw [Matrix.mulVec, dotProduct]; exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hPp _ v).le
        zero_le_one
    have h2 : 0 < (pProj L *ᵥ fun _ ↦ 1) ⟨1, hL.two_le_length⟩ := by
      rw [Matrix.mulVec, dotProduct]; exact Finset.sum_pos (fun v _ ↦ mul_pos
        (hPp ⟨1, hL.two_le_length⟩ v) zero_lt_one) Finset.univ_nonempty
    nlinarith
  set K₀ : ℝ := (∑ u : Fin L.length, |initStepVec L u|) * (L.length : ℝ)
  have hK₀ : 0 ≤ K₀ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  have hlim : Tendsto (fun m : ℕ ↦ K₀ * C * ρ ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul _
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) (α / 2) (half_pos hα))
  set c₀ : ℝ := min (α / 2) ((ψ ^ M₀)⁻¹); have hψ1 : 1 < ψ := one_lt_dominantZero hL
  refine ⟨ρ, hρ, C, B, c₀, hC, add_pos_of_nonneg_of_pos (norm_nonneg _) hC,
    lt_min (half_pos hα) (inv_pos.mpr (pow_pos (zero_lt_one.trans hψ1) M₀)),
    hpow, hn, le_add_of_nonneg_right hC.le, fun M hM ↦ ?_⟩
  rcases lt_or_ge (M - 1) M₀ with hlt | hge
  · calc c₀ * ψ ^ (M - 1) ≤ (ψ ^ M₀)⁻¹ * ψ ^ M₀ := mul_le_mul (min_le_right _ _)
          (pow_le_pow_right₀ hψ1.le hlt.le) (pow_nonneg (zero_lt_one.trans hψ1).le _)
          (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero M₀ (zero_lt_one.trans hψ1).ne')
      _ ≤ ((genZeckFinset L M).card : ℝ) := by exact_mod_cast card_genZeckFinset_pos hL hM
  · rw [card_genZeck_eq_dotProduct hL hM, pow_transitionMatrix_eq_smul_scaled hL (M - 1),
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hM₀' := hM₀ (M - 1) hge; rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (mul_nonneg hK₀ hC.le) (pow_nonneg hρ.1.le _))] at hM₀'
    have herr : |initStepVec L ⬝ᵥ ((sMat L (M - 1) - pProj L) *ᵥ fun _ ↦ 1)| ≤ α / 2 :=
      (abs_initStepVec_dotProduct_mulVec_le L _).trans <| (mul_le_mul_of_nonneg_left (hpow (M - 1))
        hK₀).trans (by simpa [K₀, mul_assoc] using hM₀'.le)
    have hh : α / 2 ≤ initStepVec L ⬝ᵥ (sMat L (M - 1) *ᵥ fun _ ↦ 1) := by
      have : initStepVec L ⬝ᵥ (sMat L (M - 1) *ᵥ fun _ ↦ 1) =
          α + initStepVec L ⬝ᵥ ((sMat L (M - 1) - pProj L) *ᵥ fun _ ↦ 1) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]; dsimp only [α]; ring
      linarith [(abs_le.mp herr).1]
    calc c₀ * ψ ^ (M - 1) ≤ (α / 2) * ψ ^ (M - 1) := mul_le_mul_of_nonneg_right (min_le_left _ _)
          (pow_nonneg (zero_lt_one.trans hψ1).le _)
      _ ≤ ψ ^ (M - 1) * initStepVec L ⬝ᵥ (sMat L (M - 1) *ᵥ fun _ ↦ 1) := by
          rw [mul_comm (ψ ^ (M - 1))]
          exact mul_le_mul_of_nonneg_right hh (pow_nonneg (zero_lt_one.trans hψ1).le _)

private lemma perron_diff_div_card_le {L : List ℕ} (hL : IsPrincipalBlock L)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcard : ∀ M, 1 ≤ M → c₀ * dominantZero L ^ (M - 1) ≤ ((genZeckFinset L M).card : ℝ))
    {M d : ℕ} (hMd : d + 1 ≤ M) {num E R : ℝ} (hE : 0 ≤ E) (hR : 0 ≤ R)
    {X : Matrix (Fin L.length) (Fin L.length) ℝ}
    (hnum : num = dominantZero L ^ (M - (d + 1)) * (initStepVec L ⬝ᵥ (X *ᵥ fun _ ↦ 1)))
    (hX : ‖X‖ ≤ E * R) :
    let K₀ := (∑ u : Fin L.length, |initStepVec L u|) * (L.length : ℝ)
    |num / ((genZeckFinset L M).card : ℝ)| ≤ ((K₀ * E + 1) / (c₀ * dominantZero L ^ d)) * R := by
  intro K₀; have hψ := dominantZero_pos hL
  have hK₀ : 0 ≤ K₀ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  have hcp : 0 < ((genZeckFinset L M).card : ℝ) :=
    Nat.cast_pos.mpr (card_genZeckFinset_pos hL (by omega))
  have hden : c₀ * dominantZero L ^ d * dominantZero L ^ (M - (d + 1)) ≤
      ((genZeckFinset L M).card : ℝ) := by
    have h := hcard M (by omega); rwa [show dominantZero L ^ (M - 1) =
      dominantZero L ^ d * dominantZero L ^ (M - (d + 1)) by
        rw [← pow_add, show d + (M - (d + 1)) = M - 1 by omega], ← mul_assoc] at h
  rw [abs_div, abs_of_pos hcp, div_le_iff₀ hcp]
  calc |num| ≤ dominantZero L ^ (M - (d + 1)) * (K₀ * E + 1) * R := by
        rw [hnum, abs_mul, abs_of_pos (pow_pos hψ _)]
        have := (abs_initStepVec_dotProduct_mulVec_le L X).trans (mul_le_mul_of_nonneg_left hX hK₀)
        nlinarith [pow_nonneg hψ.le (M - (d + 1))]
    _ = ((K₀ * E + 1) / (c₀ * dominantZero L ^ d)) * R *
          (c₀ * dominantZero L ^ d * dominantZero L ^ (M - (d + 1))) := by
        field_simp [(mul_pos hc₀ (pow_pos hψ d)).ne']
    _ ≤ ((K₀ * E + 1) / (c₀ * dominantZero L ^ d)) * R * ((genZeckFinset L M).card : ℝ) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

private lemma exp_bound_of {L : List ℕ} (hL : IsPrincipalBlock L) {ρ C B c₀ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hC : 0 < C) (hB : 0 < B) (hc₀ : 0 < c₀)
    (hpow : ∀ m, ‖sMat L m - pProj L‖ ≤ C * ρ ^ m) (hnorm : ∀ m, ‖sMat L m‖ ≤ B)
    (hPnorm : ‖pProj L‖ ≤ B)
    (hcard : ∀ M, 1 ≤ M → c₀ * dominantZero L ^ (M - 1) ≤ ((genZeckFinset L M).card : ℝ)) :
    ∃ C₁ > 0, ∀ M k, 1 ≤ k → k < M →
      |genZeckExp L M (fun ε ↦ (ε.getD k 0 : ℝ)) - meanDigit L| ≤ C₁ * (ρ ^ k + ρ ^ (M - k)) := by
  set ψ := dominantZero L; set D := digitWeightMatrix L; set μ := meanDigit L
  set P := pProj L; set A := sMat L
  set K₀ : ℝ := (∑ u : Fin L.length, |initStepVec L u|) * (L.length : ℝ)
  have hψ := dominantZero_pos hL; have hμ := meanDigit_pos hL; have hρ0 := hρ.1; have hρ1 := hρ.2
  set E₁ : ℝ := 2 * B * ‖D‖ * C * ρ⁻¹ + ψ * μ * C
  refine ⟨(K₀ * E₁ + 1) / (c₀ * ψ), div_pos (by
    have : 0 ≤ K₀ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
    positivity) (mul_pos hc₀ hψ), fun M k hk1 hkM ↦ ?_⟩
  rw [genZeckExp_def, div_sub' (Nat.cast_pos.mpr (card_genZeckFinset_pos hL (by omega))).ne',
    mul_comm _ μ]
  have hPDP : P * D * P = (ψ * μ) • P := perronProj_mul_digitWeight_mul_perronProj hL
  have hnum : ∑ ε ∈ genZeckFinset L M, (ε.getD k 0 : ℝ) - μ * ((genZeckFinset L M).card : ℝ) =
      ψ ^ (M - 2) * (initStepVec L ⬝ᵥ (((A (k - 1) - P) * D * A (M - 1 - k) +
        P * D * (A (M - 1 - k) - P) - (ψ * μ) • (A (M - 1) - P)) *ᵥ fun _ ↦ 1)) := by
    rw [sum_getD_genZeckFinset hL hk1 hkM, card_genZeck_eq_dotProduct hL (by omega),
      pow_transitionMatrix_eq_smul_scaled hL (k - 1),
      pow_transitionMatrix_eq_smul_scaled hL (M - 1 - k),
      pow_transitionMatrix_eq_smul_scaled hL (M - 1), scaled_sandwich1,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show ψ ^ (k - 1) * ψ ^ (M - 1 - k) = ψ ^ (M - 2) by rw [← pow_add]; congr 1; omega,
      show ψ ^ (M - 1) = ψ ^ (M - 2) * ψ by rw [← pow_succ]; congr 1; omega]
    have hm : (A (k - 1) - P) * D * A (M - 1 - k) + P * D * (A (M - 1 - k) - P) -
        (ψ * μ) • (A (M - 1) - P) = A (k - 1) * D * A (M - 1 - k) - (ψ * μ) • A (M - 1) := by
      simp only [sub_mul, mul_sub, smul_sub, ← hPDP]; abel
    rw [hm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  set M₁ : ℝ := B * ‖D‖ * C * ρ⁻¹; have hM₁ : 0 ≤ M₁ := by positivity
  have hnorm_mat : ‖(A (k - 1) - P) * D * A (M - 1 - k) + P * D * (A (M - 1 - k) - P) -
      (ψ * μ) • (A (M - 1) - P)‖ ≤ E₁ * (ρ ^ k + ρ ^ (M - k)) := by
    have h1 : ‖(A (k - 1) - P) * D * A (M - 1 - k)‖ ≤ M₁ * ρ ^ k :=
      (norm_mul_le_mul (norm_mul_le_mul (norm_sub_pow_sub_one_le hρ0 hpow hk1) le_rfl)
        (hnorm (M - 1 - k))).trans_eq (by dsimp only [M₁]; ring)
    have h2 : ‖P * D * (A (M - 1 - k) - P)‖ ≤ M₁ * ρ ^ (M - k) := by
      rw [show M - 1 - k = (M - k) - 1 by omega]
      exact (norm_mul_le_mul (norm_mul_le_mul hPnorm le_rfl)
        (norm_sub_pow_sub_one_le hρ0 hpow (by omega))).trans_eq (by dsimp only [M₁]; ring)
    have h3 : ‖(ψ * μ) • (A (M - 1) - P)‖ ≤ ψ * μ * C * ρ ^ (M - k) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hψ hμ).le]
      exact (mul_le_mul_of_nonneg_left ((hpow (M - 1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega : M - k ≤ M - 1)) hC.le))
        (mul_pos hψ hμ).le).trans_eq (by dsimp only [ψ, μ]; ring)
    have hs := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    have hpk : 0 ≤ ψ * μ * C * ρ ^ k := by positivity
    have hpm : 0 ≤ M₁ * (ρ ^ k + ρ ^ (M - k)) := mul_nonneg hM₁ (by positivity)
    calc ‖_‖ ≤ M₁ * ρ ^ k + M₁ * ρ ^ (M - k) + ψ * μ * C * ρ ^ (M - k) := hs
      _ ≤ (2 * M₁ + ψ * μ * C) * (ρ ^ k + ρ ^ (M - k)) := by linarith
      _ = E₁ * (ρ ^ k + ρ ^ (M - k)) := by dsimp only [E₁, M₁]; ring
  simpa only [pow_one] using perron_diff_div_card_le hL hc₀ hcard (d := 1) (by omega)
    (by positivity : 0 ≤ E₁) (by positivity) hnum hnorm_mat

/-- Quantitative Perron–Frobenius expectation bound:
`|E_M[ε[k]] - meanDigit L| ≤ C₁ (ρ^k + ρ^{M-k})` for all `1 ≤ k < M`. -/
theorem exists_abs_genZeckExp_sub_meanDigit_le {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ > 0, ∀ M k : ℕ, 1 ≤ k → k < M →
      |genZeckExp L M (fun ε ↦ (ε.getD k 0 : ℝ)) - meanDigit L| ≤ C₁ * (ρ ^ k + ρ ^ (M - k)) := by
  obtain ⟨ρ, hρ, C, B, c₀, hC, hB, hc₀, hpow, hnorm, hPnorm, hcard⟩ := exists_perron_scaled_bound hL
  obtain ⟨C₁, hC₁, hexp⟩ := exp_bound_of hL hρ hC hB hc₀ hpow hnorm hPnorm hcard
  exact ⟨ρ, hρ, C₁, hC₁, hexp⟩

/-- Quantitative Perron–Frobenius covariance bound for all `1 ≤ k < j < M`. -/
theorem exists_abs_cov_genZeck_le {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₂ > 0, ∀ M k j : ℕ, 1 ≤ k → k < j → j < M →
      |genZeckExp L M (fun ε ↦ (ε.getD k 0 : ℝ) * (ε.getD j 0 : ℝ)) -
          genZeckExp L M (fun ε ↦ (ε.getD k 0 : ℝ)) *
            genZeckExp L M (fun ε ↦ (ε.getD j 0 : ℝ))| ≤
        C₂ * (ρ ^ k + ρ ^ (j - k) + ρ ^ (M - j)) := by
  obtain ⟨ρ, hρ, C, B, c₀, hC, hB, hc₀, hpow, hnorm, hPnorm, hcard⟩ := exists_perron_scaled_bound hL
  obtain ⟨C₁, hC₁, hexp1⟩ := exp_bound_of hL hρ hC hB hc₀ hpow hnorm hPnorm hcard
  set ψ := dominantZero L; set D := digitWeightMatrix L; set μ := meanDigit L
  set P := pProj L; set A := sMat L; set E := genZeckExp L
  set K₀ : ℝ := (∑ u : Fin L.length, |initStepVec L u|) * (L.length : ℝ)
  have hψ := dominantZero_pos hL; have hμ := meanDigit_pos hL; have hρ0 := hρ.1; have hρ1 := hρ.2
  let maxL : ℝ := ((L.foldr max 0 : ℕ) : ℝ); have hmaxL : 0 ≤ maxL := Nat.cast_nonneg _
  set E₂ : ℝ := 3 * B ^ 2 * ‖D‖ ^ 2 * C * ρ⁻¹ + (ψ * μ) ^ 2 * C
  set C₂' : ℝ := (K₀ * E₂ + 1) / (c₀ * ψ ^ 2); set C₂ : ℝ := C₂' + C₁ * (maxL + μ)
  refine ⟨ρ, hρ, C₂, add_pos (div_pos (by
    have : 0 ≤ K₀ := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
    positivity) (mul_pos hc₀ (pow_pos hψ 2)))
    (mul_pos hC₁ (add_pos_of_nonneg_of_pos hmaxL hμ)), fun M k j hk1 hkj hjM ↦ ?_⟩
  let g : ℕ → List ℕ → ℝ := fun i ε ↦ (ε.getD i 0 : ℝ)
  let R : ℝ := ρ ^ k + ρ ^ (j - k) + ρ ^ (M - j)
  have hPDP2 : P * D * P * D * P = (ψ * μ) ^ 2 • P := by
    have h1 : P * D * P = (ψ * μ) • P := perronProj_mul_digitWeight_mul_perronProj hL
    rw [h1, Matrix.smul_mul, Matrix.smul_mul, h1, smul_smul, sq]
  have h2_bd : |E M (fun ε ↦ g k ε * g j ε) - μ ^ 2| ≤ C₂' * R := by
    dsimp only [E]
    rw [genZeckExp_def, div_sub' (Nat.cast_pos.mpr (card_genZeckFinset_pos hL (by omega))).ne',
      mul_comm _ (μ ^ 2)]
    have hnum : ∑ ε ∈ genZeckFinset L M, g k ε * g j ε - μ ^ 2 * ((genZeckFinset L M).card : ℝ) =
        ψ ^ (M - 3) * (initStepVec L ⬝ᵥ (((A (k - 1) - P) * D * A (j - k - 1) * D * A (M - 1 - j) +
          P * D * (A (j - k - 1) - P) * D * A (M - 1 - j) +
          P * D * P * D * (A (M - 1 - j) - P) - (ψ * μ) ^ 2 • (A (M - 1) - P)) *ᵥ fun _ ↦ 1)) := by
      dsimp only [g]; rw [sum_getD_mul_getD_genZeckFinset hL hk1 hkj hjM,
        card_genZeck_eq_dotProduct hL (by omega), pow_transitionMatrix_eq_smul_scaled hL (k - 1),
        pow_transitionMatrix_eq_smul_scaled hL (j - k - 1),
        pow_transitionMatrix_eq_smul_scaled hL (M - 1 - j),
        pow_transitionMatrix_eq_smul_scaled hL (M - 1), scaled_sandwich2,
        Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        show ψ ^ (k - 1) * ψ ^ (j - k - 1) * ψ ^ (M - 1 - j) = ψ ^ (M - 3) by
          rw [← pow_add, ← pow_add]; congr 1; omega,
        show ψ ^ (M - 1) = ψ ^ (M - 3) * ψ ^ 2 by rw [← pow_add]; congr 1; omega]
      have hm : (A (k - 1) - P) * D * A (j - k - 1) * D * A (M - 1 - j) +
          P * D * (A (j - k - 1) - P) * D * A (M - 1 - j) +
          P * D * P * D * (A (M - 1 - j) - P) - (ψ * μ) ^ 2 • (A (M - 1) - P) =
          A (k - 1) * D * A (j - k - 1) * D * A (M - 1 - j) - (ψ * μ) ^ 2 • A (M - 1) := by
        simp only [sub_mul, mul_sub, smul_sub, ← hPDP2]; abel
      rw [hm, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    set M₂ : ℝ := B ^ 2 * ‖D‖ ^ 2 * C * ρ⁻¹; have hM₂ : 0 ≤ M₂ := by positivity
    have hnorm_mat : ‖(A (k - 1) - P) * D * A (j - k - 1) * D * A (M - 1 - j) +
        P * D * (A (j - k - 1) - P) * D * A (M - 1 - j) +
        P * D * P * D * (A (M - 1 - j) - P) - (ψ * μ) ^ 2 • (A (M - 1) - P)‖ ≤ E₂ * R := by
      have hm1 : ‖(A (k - 1) - P) * D * A (j - k - 1) * D * A (M - 1 - j)‖ ≤ M₂ * ρ ^ k :=
        (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul
          (norm_sub_pow_sub_one_le hρ0 hpow hk1) le_rfl) (hnorm (j - k - 1))) le_rfl)
          (hnorm (M - 1 - j))).trans_eq (by dsimp only [M₂]; ring)
      have hm2 : ‖P * D * (A (j - k - 1) - P) * D * A (M - 1 - j)‖ ≤ M₂ * ρ ^ (j - k) := by
        rw [show j - k - 1 = (j - k) - 1 by omega]
        exact (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul hPnorm le_rfl)
          (norm_sub_pow_sub_one_le hρ0 hpow (by omega))) le_rfl)
          (hnorm (M - 1 - j))).trans_eq (by dsimp only [M₂]; ring)
      have hm3 : ‖P * D * P * D * (A (M - 1 - j) - P)‖ ≤ M₂ * ρ ^ (M - j) := by
        rw [show M - 1 - j = (M - j) - 1 by omega]
        exact (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul (norm_mul_le_mul hPnorm le_rfl)
          hPnorm) le_rfl) (norm_sub_pow_sub_one_le hρ0 hpow (by omega))).trans_eq
          (by dsimp only [M₂]; ring)
      have hm4 : ‖(ψ * μ) ^ 2 • (A (M - 1) - P)‖ ≤ (ψ * μ) ^ 2 * C * ρ ^ (M - j) := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left ((hpow (M - 1)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega : M - j ≤ M - 1)) hC.le))
          (sq_nonneg _)).trans_eq (by dsimp only [ψ, μ]; ring)
      have ht := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hm1 hm2)) hm3)) hm4)
      have hp1 : 0 ≤ M₂ * R := mul_nonneg hM₂ (by positivity)
      have hp2 : 0 ≤ (ψ * μ) ^ 2 * C * (ρ ^ k + ρ ^ (j - k)) := by positivity
      calc ‖_‖ ≤ M₂ * ρ ^ k + M₂ * ρ ^ (j - k) + M₂ * ρ ^ (M - j) +
            (ψ * μ) ^ 2 * C * ρ ^ (M - j) := ht
        _ ≤ (3 * M₂ + (ψ * μ) ^ 2 * C) * R := by dsimp only [R]; linarith
        _ = E₂ * R := by dsimp only [E₂, M₂]; ring
    exact perron_diff_div_card_le hL hc₀ hcard (d := 2) (by omega) (by positivity : 0 ≤ E₂)
      (by positivity) hnum hnorm_mat
  have hEj : |E M (g j)| ≤ maxL := by
    refine abs_genZeckExp_le hmaxL fun ε hε ↦ ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact getD_le_foldr_max (mem_genZeckFinset.mp hε).1 j
  have hk_err : |E M (g k) - μ| ≤ C₁ * R := (hexp1 M k hk1 (by omega)).trans
    (mul_le_mul_of_nonneg_left (by
      have h1 := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega : M - j ≤ M - k)
      have h2 := pow_nonneg hρ0.le (j - k); dsimp only [R]; linarith) hC₁.le)
  have hj_err : |E M (g j) - μ| ≤ C₁ * R := (hexp1 M j (by omega) hjM).trans
    (mul_le_mul_of_nonneg_left (by
      have h1 := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega : k ≤ j)
      have h2 := pow_nonneg hρ0.le (j - k); dsimp only [R]; linarith) hC₁.le)
  have hprod : |E M (g k) * E M (g j) - μ ^ 2| ≤ C₁ * (maxL + μ) * R := by
    rw [show E M (g k) * E M (g j) - μ ^ 2 = (E M (g k) - μ) * E M (g j) + μ * (E M (g j) - μ)
      by ring]
    calc |(E M (g k) - μ) * E M (g j) + μ * (E M (g j) - μ)|
        ≤ |E M (g k) - μ| * |E M (g j)| + μ * |E M (g j) - μ| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hμ])
      _ ≤ C₁ * R * maxL + μ * (C₁ * R) := add_le_add
          (mul_le_mul hk_err hEj (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hj_err hμ.le)
      _ = C₁ * (maxL + μ) * R := by ring
  calc |E M (fun ε ↦ g k ε * g j ε) - E M (g k) * E M (g j)|
      ≤ |E M (fun ε ↦ g k ε * g j ε) - μ ^ 2| + |E M (g k) * E M (g j) - μ ^ 2| :=
        (sub_sub_sub_cancel_right _ _ (μ ^ 2)).symm ▸ abs_sub _ _
    _ ≤ C₂ * R := by dsimp only [C₂]; linarith

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ d ∈ Finset.range n, ρ ^ d ≤ (1 - ρ)⁻¹ := by
  rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ0 n))
    (inv_nonneg.mpr (sub_pos.mpr hρ1).le)).trans_eq (one_mul _)

private lemma sum_inj_range_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {s : Finset ℕ}
    (f : ℕ → ℕ) (M : ℕ) (hmap : ∀ x ∈ s, f x < M) (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    ∑ x ∈ s, ρ ^ f x ≤ (1 - ρ)⁻¹ :=
  ((Finset.sum_image hinj).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr fun x hx ↦ Finset.mem_range.mpr (hmap x hx))
    fun _ _ _ ↦ pow_nonneg hρ0 _)).trans (geom_sum_le_inv_one_sub hρ0 hρ1 M)

private lemma sum_Ico_geom_triple_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (M : ℕ) :
    ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M, (ρ ^ i + ρ ^ (j - i) + ρ ^ (M - j)) ≤
      3 * (1 - ρ)⁻¹ * M := by
  have hinv : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hρ1).le
  have hIco : ∑ _ ∈ Finset.Ico 1 M, (1 - ρ)⁻¹ ≤ (1 - ρ)⁻¹ * M := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le M 1) hinv
  have hs1 : ∑ i ∈ Finset.Ico 1 M, ∑ _ ∈ Finset.Ico (i + 1) M, ρ ^ i ≤ (1 - ρ)⁻¹ * M := calc
    _ ≤ ∑ i ∈ Finset.Ico 1 M, (M : ℝ) * ρ ^ i := Finset.sum_le_sum fun i _ ↦ by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M (i + 1)) (pow_nonneg hρ0 i)
    _ = (M : ℝ) * ∑ i ∈ Finset.Ico 1 M, ρ ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left (sum_inj_range_le hρ0 hρ1 (fun i ↦ i) M
        (fun i hi ↦ (Finset.mem_Ico.mp hi).2) (fun _ _ _ _ h ↦ h)) (Nat.cast_nonneg M)
    _ = (1 - ρ)⁻¹ * M := mul_comm _ _
  have hs2 : ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M, ρ ^ (j - i) ≤ (1 - ρ)⁻¹ * M :=
    (Finset.sum_le_sum fun i _ ↦ sum_inj_range_le hρ0 hρ1 (fun j ↦ j - i) M
      (fun j hj ↦ by have := Finset.mem_Ico.mp hj; omega) (fun j₁ h1 j₂ h2 _ ↦ by
        have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)).trans hIco
  have hs3 : ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M, ρ ^ (M - j) ≤ (1 - ρ)⁻¹ * M :=
    (Finset.sum_le_sum fun i _ ↦ sum_inj_range_le hρ0 hρ1 (fun j ↦ M - j) M
      (fun j hj ↦ by have := Finset.mem_Ico.mp hj; omega) (fun j₁ h1 j₂ h2 _ ↦ by
        have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)).trans hIco
  simp only [Finset.sum_add_distrib] at *; linarith

private lemma genZeckExp_cov_eq {L : List ℕ} (hL : IsPrincipalBlock L) {M : ℕ} (hM : 1 ≤ M)
    (f g : List ℕ → ℝ) :
    genZeckExp L M (fun ε ↦ (f ε - genZeckExp L M f) * (g ε - genZeckExp L M g)) =
      genZeckExp L M (fun ε ↦ f ε * g ε) - genZeckExp L M f * genZeckExp L M g := by
  have hc : ((genZeckFinset L M).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_genZeckFinset_pos hL hM).ne'
  rw [show (fun ε ↦ (f ε - genZeckExp L M f) * (g ε - genZeckExp L M g)) =
      fun ε ↦ f ε * g ε - genZeckExp L M f * g ε - genZeckExp L M g * f ε +
        genZeckExp L M f * genZeckExp L M g by ext ε; ring]
  simp only [genZeckExp_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  field_simp [hc]; ring

private lemma sum_Ico_symm_le (M : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M, F i j ≤
      ∑ i ∈ Finset.Ico 1 M, F i i +
        2 * ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M, F i j := by
  have h1 : ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M, F i j ≤
      ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M,
        ((if i = j then F i i else 0) + (if i < j then F i j else 0) +
          (if j < i then F j i else 0)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne, not_lt_of_gt hij]
      · simp
      · simp [hji, hji.ne.symm, not_lt_of_gt hji, hF]
  simp only [Finset.sum_add_distrib] at h1
  have hd : ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M, (if i = j then F i i else 0) =
      ∑ i ∈ Finset.Ico 1 M, F i i := Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hu : ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M, (if i < j then F i j else 0) =
      ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M, F i j := Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_Ico, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  have hl : ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M, (if j < i then F j i else 0) =
      ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M, F i j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp only [Finset.mem_Ico, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  linarith

/-- Linear-in-`M` variance bound for any `[-1, 1]`-weighted digit sum over `genZeckFinset L M`. -/
theorem exists_var_weightedSum_le {L : List ℕ} (hL : IsPrincipalBlock L) :
    ∃ C₃ > 0, ∀ (w : ℕ → ℝ), (∀ i, |w i| ≤ 1) → ∀ M : ℕ, 1 ≤ M →
      let X : List ℕ → ℝ := fun ε ↦ ∑ i ∈ Finset.range M, w i * (ε.getD i 0 : ℝ)
      genZeckExp L M (fun ε ↦ (X ε - genZeckExp L M X) ^ 2) ≤ C₃ * M := by
  obtain ⟨ρ, hρ, C₂, hC₂, hcov⟩ := exists_abs_cov_genZeck_le hL
  let maxL : ℝ := ((L.foldr max 0 : ℕ) : ℝ); have hmaxL : 0 ≤ maxL := Nat.cast_nonneg _
  set C₃ : ℝ := 10 * maxL ^ 2 + 12 * C₂ * (1 - ρ)⁻¹ + 1
  refine ⟨C₃, by have := inv_pos.mpr (sub_pos.mpr hρ.2); positivity, fun w hw M hM ↦ ?_⟩
  let E := genZeckExp L M; let S := genZeckFinset L M
  let g : ℕ → List ℕ → ℝ := fun i ε ↦ (ε.getD i 0 : ℝ)
  let X : List ℕ → ℝ := fun ε ↦ ∑ i ∈ Finset.range M, w i * g i ε
  let f₀ : List ℕ → ℝ := fun ε ↦ w 0 * g 0 ε
  let Y : List ℕ → ℝ := fun ε ↦ ∑ i ∈ Finset.Ico 1 M, w i * g i ε
  have hXY : ∀ ε, X ε = f₀ ε + Y ε := fun ε ↦ by
    dsimp only [X, f₀, Y]; rw [show Finset.range M = insert 0 (Finset.Ico 1 M) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  have hvar_split : E (fun ε ↦ (X ε - E X) ^ 2) ≤
      2 * E (fun ε ↦ (f₀ ε - E f₀) ^ 2) + 2 * E (fun ε ↦ (Y ε - E Y) ^ 2) := by
    have h1 : E X = E f₀ + E Y := by
      simp only [E, genZeckExp_def, hXY, Finset.sum_add_distrib, add_div]
    rw [h1]; have hpt : ∀ ε ∈ S, (X ε - (E f₀ + E Y)) ^ 2 ≤
        2 * (f₀ ε - E f₀) ^ 2 + 2 * (Y ε - E Y) ^ 2 := fun ε _ ↦ by
      rw [hXY]; nlinarith [sq_nonneg ((f₀ ε - E f₀) - (Y ε - E Y))]
    simpa only [E, S, genZeckExp_def, Finset.sum_add_distrib, ← Finset.mul_sum, add_div,
      mul_div_assoc] using div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
  have hf₀_bd : ∀ ε ∈ S, |f₀ ε| ≤ maxL := fun ε hε ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (ε.getD 0 0) : (0 : ℝ) ≤ _)]
    exact (mul_le_mul (hw 0) (getD_le_foldr_max (mem_genZeckFinset.mp hε).1 0)
      (Nat.cast_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hEf₀_bd : |E f₀| ≤ maxL := abs_genZeckExp_le hmaxL hf₀_bd
  have hvar_f₀ : E (fun ε ↦ (f₀ ε - E f₀) ^ 2) ≤ 4 * maxL ^ 2 * M := by
    have hle : E (fun ε ↦ (f₀ ε - E f₀) ^ 2) ≤ 4 * maxL ^ 2 :=
      (le_abs_self _).trans (abs_genZeckExp_le (by positivity) fun ε hε ↦ by
        have := abs_le.mp (hf₀_bd ε hε); have := abs_le.mp hEf₀_bd
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_abs (f₀ ε - E f₀)])
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [sq_nonneg maxL]
  let F : ℕ → ℕ → ℝ := fun i j ↦ |E (fun ε ↦ g i ε * g j ε) - E (g i) * E (g j)|
  have hvar_Y_le :
      E (fun ε ↦ (Y ε - E Y) ^ 2) ≤ ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M, F i j := by
    have hYe : E Y = ∑ i ∈ Finset.Ico 1 M, w i * E (g i) := by
      dsimp only [Y, E]; rw [genZeckExp_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [g]; simp only [genZeckExp_def, ← Finset.mul_sum, mul_div_assoc]
    have hsq : ∀ ε, (Y ε - E Y) ^ 2 = ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico 1 M,
        w i * w j * ((g i ε - E (g i)) * (g j ε - E (g j))) := fun ε ↦ by
      rw [hYe, show Y ε - ∑ i ∈ Finset.Ico 1 M, w i * E (g i) =
        ∑ i ∈ Finset.Ico 1 M, w i * (g i ε - E (g i)) by
          dsimp only [Y]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsq]; dsimp only [E]; rw [genZeckExp_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [genZeckExp_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show genZeckExp L M (fun ε ↦ w i * w j * ((g i ε - genZeckExp L M (g i)) *
        (g j ε - genZeckExp L M (g j)))) = w i * w j * (genZeckExp L M (fun ε ↦ g i ε * g j ε) -
        genZeckExp L M (g i) * genZeckExp L M (g j)) by
      rw [← genZeckExp_cov_eq hL hM]; simp only [genZeckExp_def, ← Finset.mul_sum, mul_div_assoc]]
    refine (le_abs_self _).trans ?_; rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_mul (hw i) (hw j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hdiag : ∑ i ∈ Finset.Ico 1 M, F i i ≤ maxL ^ 2 * M := by
    have hFii : ∀ i, F i i ≤ maxL ^ 2 := fun i ↦ by
      dsimp only [F, E]; rw [← genZeckExp_cov_eq hL hM]
      refine abs_genZeckExp_le (sq_nonneg _) fun ε hε ↦ ?_
      have hg0 : 0 ≤ g i ε := Nat.cast_nonneg _
      have hg1 : g i ε ≤ maxL := getD_le_foldr_max (mem_genZeckFinset.mp hε).1 i
      have hE0 : 0 ≤ genZeckExp L M (g i) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hE1 : genZeckExp L M (g i) ≤ maxL := by
        refine (le_abs_self _).trans (abs_genZeckExp_le hmaxL fun ε' hε' ↦ ?_)
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact getD_le_foldr_max (mem_genZeckFinset.mp hε').1 i
      rw [← sq, abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg maxL]
    exact (Finset.sum_le_sum fun i _ ↦ hFii i).trans (by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le M 1) (sq_nonneg _))
  have hoff : ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M, F i j ≤
      3 * C₂ * (1 - ρ)⁻¹ * M := calc
    _ ≤ ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M,
          C₂ * (ρ ^ i + ρ ^ (j - i) + ρ ^ (M - j)) := Finset.sum_le_sum fun i hi ↦
        Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_Ico] at hi hj; exact hcov M i j hi.1 hj.1 hj.2
    _ = C₂ * ∑ i ∈ Finset.Ico 1 M, ∑ j ∈ Finset.Ico (i + 1) M,
          (ρ ^ i + ρ ^ (j - i) + ρ ^ (M - j)) := by simp_rw [Finset.mul_sum]
    _ ≤ C₂ * (3 * (1 - ρ)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left (sum_Ico_geom_triple_le hρ.1.le hρ.2 M) hC₂.le
    _ = 3 * C₂ * (1 - ρ)⁻¹ * M := by ring
  have hsymm := sum_Ico_symm_le M F fun i j ↦ by
    dsimp only [F]; simp_rw [mul_comm (g i _), mul_comm (E (g i))]
  have _hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc E (fun ε ↦ (X ε - E X) ^ 2)
      ≤ 2 * (4 * maxL ^ 2 * M) + 2 * ((maxL ^ 2 + 6 * C₂ * (1 - ρ)⁻¹) * M) := by linarith
    _ ≤ C₃ * M := by dsimp only [C₃]; linarith

/-! ### 4. Digit proportions and Chebyshev concentration -/

/-- Forward $1$-based proportion of digits in `genZeckRep L n` at positions in `S`. -/
noncomputable def digitProportion (L : List ℕ) (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact (∑ i : Fin (genZeckRep L n).length,
      if (i : ℕ) + 1 ∈ S then ((genZeckRep L n)[i] : ℝ) else 0) /
    (∑ i : Fin (genZeckRep L n).length, ((genZeckRep L n)[i] : ℝ))

theorem digitProportion_def (L : List ℕ) (S : Set ℕ) (n : ℕ) :
    digitProportion L S n = by
      classical
      exact (∑ i : Fin (genZeckRep L n).length,
          if (i : ℕ) + 1 ∈ S then ((genZeckRep L n)[i] : ℝ) else 0) /
        (∑ i : Fin (genZeckRep L n).length, ((genZeckRep L n)[i] : ℝ)) := by rfl

/-- Reversed $1$-based proportion of digits in `genZeckRep L n` at `length - i ∈ S`. -/
noncomputable def revDigitProportion (L : List ℕ) (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact (∑ i : Fin (genZeckRep L n).length,
      if (genZeckRep L n).length - (i : ℕ) ∈ S then ((genZeckRep L n)[i] : ℝ) else 0) /
    (∑ i : Fin (genZeckRep L n).length, ((genZeckRep L n)[i] : ℝ))

theorem revDigitProportion_def (L : List ℕ) (S : Set ℕ) (n : ℕ) :
    revDigitProportion L S n = by
      classical
      exact (∑ i : Fin (genZeckRep L n).length,
          if (genZeckRep L n).length - (i : ℕ) ∈ S then ((genZeckRep L n)[i] : ℝ) else 0) /
        (∑ i : Fin (genZeckRep L n).length, ((genZeckRep L n)[i] : ℝ)) := by rfl

@[simp] theorem digitProportion_zero_right (L : List ℕ) (S : Set ℕ) :
    digitProportion L S 0 = 0 := by
  have hrep : genZeckRep L 0 = [] := by simp [genZeckRep_def]
  simp [digitProportion_def, hrep]

@[simp] theorem revDigitProportion_zero_right (L : List ℕ) (S : Set ℕ) :
    revDigitProportion L S 0 = 0 := by
  have hrep : genZeckRep L 0 = [] := by simp [genZeckRep_def]
  simp [revDigitProportion_def, hrep]

private lemma finset_card_filter_le_div_var {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let μ := (∑ x ∈ s, f x) / (s.card : ℝ)
    ((s.filter (fun x ↦ δ ≤ |f x - μ|)).card : ℝ) / (s.card : ℝ) ≤
      ((∑ x ∈ s, (f x - μ) ^ 2) / (s.card : ℝ)) / δ ^ 2 := by
  intro μ; have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h1 : ((s.filter (fun x ↦ δ ≤ |f x - μ|)).card : ℝ) * δ ^ 2 ≤ ∑ x ∈ s, (f x - μ) ^ 2 := calc
    _ = ∑ _ ∈ s.filter (fun x ↦ δ ≤ |f x - μ|), δ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ s.filter (fun x ↦ δ ≤ |f x - μ|), (f x - μ) ^ 2 := Finset.sum_le_sum fun x hx ↦ by
        simpa [sq_abs] using sq_le_sq'
          (by linarith [abs_nonneg (f x - μ), (Finset.mem_filter.mp hx).2])
          (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, (f x - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  rw [div_le_div_iff₀ hc (sq_pos_of_pos hδ)]
  calc ((s.filter (fun x ↦ δ ≤ |f x - μ|)).card : ℝ) * δ ^ 2 ≤ ∑ x ∈ s, (f x - μ) ^ 2 := h1
    _ = ((∑ x ∈ s, (f x - μ) ^ 2) / (s.card : ℝ)) * (s.card : ℝ) := by rw [div_mul_cancel₀ _ hc.ne']

private lemma tendsto_weightedSum_div_bad {L : List ℕ} (hL : IsPrincipalBlock L)
    (w : ℕ → ℕ → ℝ) (hw : ∀ M i, |w M i| ≤ 1) {q : ℝ}
    (hw_lim : Tendsto (fun M : ℕ ↦ (∑ i ∈ Finset.range M, w M i) / (M : ℝ)) atTop (nhds q))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun M : ℕ ↦ ((genZeckFinset L M).filter (fun ε ↦
      δ ≤ |(∑ i ∈ Finset.range M, w M i * (ε.getD i 0 : ℝ)) / (M : ℝ) -
        q * meanDigit L|)).card / ((genZeckFinset L M).card : ℝ)) atTop (nhds 0) := by
  obtain ⟨ρ, hρ, C₁, hC₁, hexp⟩ := exists_abs_genZeckExp_sub_meanDigit_le hL
  obtain ⟨C₃, _, hvar⟩ := exists_var_weightedSum_le hL
  set μ := meanDigit L; let maxL : ℝ := ((L.foldr max 0 : ℕ) : ℝ)
  have hmaxL : 0 ≤ maxL := Nat.cast_nonneg _
  set C₄ : ℝ := maxL + μ + 2 * C₁ * (1 - ρ)⁻¹
  let g : ℕ → List ℕ → ℝ := fun i ε ↦ (ε.getD i 0 : ℝ)
  let avgW : ℕ → List ℕ → ℝ := fun M ε ↦ (∑ i ∈ Finset.range M, w M i * g i ε) / (M : ℝ)
  have hmean_err : ∀ M ≥ 1, |genZeckExp L M (avgW M) -
      ((∑ i ∈ Finset.range M, w M i) / (M : ℝ)) * μ| ≤ C₄ / (M : ℝ) := fun M hM ↦ by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlin : genZeckExp L M (avgW M) =
        (∑ i ∈ Finset.range M, w M i * genZeckExp L M (g i)) / (M : ℝ) := by
      simp only [avgW, genZeckExp_def, ← Finset.sum_div]
      rw [div_right_comm, Finset.sum_comm]; congr 1
      simp only [Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
    rw [hlin, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hMpos]
    refine div_le_div_of_nonneg_right ?_ hMpos.le
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, show Finset.range M = insert 0 (Finset.Ico 1 M) by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← mul_sub, abs_mul]
      have hE0 : |genZeckExp L M (g 0)| ≤ maxL := by
        refine abs_genZeckExp_le hmaxL fun ε hε ↦ ?_
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact getD_le_foldr_max (mem_genZeckFinset.mp hε).1 0
      calc |w M 0| * |genZeckExp L M (g 0) - μ| ≤ 1 * (maxL + μ) := mul_le_mul (hw M 0)
            ((abs_sub _ _).trans (by rw [abs_of_pos (meanDigit_pos hL)]; linarith))
            (abs_nonneg _) zero_le_one
        _ = maxL + μ := one_mul _
    · calc |∑ i ∈ Finset.Ico 1 M, (w M i * genZeckExp L M (g i) - w M i * μ)|
          ≤ ∑ i ∈ Finset.Ico 1 M, C₁ * (ρ ^ i + ρ ^ (M - i)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
              rw [Finset.mem_Ico] at hi; rw [← mul_sub, abs_mul]
              exact (mul_le_mul (hw M i) (hexp M i hi.1 hi.2) (abs_nonneg _) zero_le_one).trans_eq
                (one_mul _))
        _ ≤ 2 * C₁ * (1 - ρ)⁻¹ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hs1 : ∑ i ∈ Finset.Ico 1 M, ρ ^ i ≤ (1 - ρ)⁻¹ := sum_inj_range_le hρ.1.le hρ.2
              (fun i ↦ i) M (fun i hi ↦ (Finset.mem_Ico.mp hi).2) (fun _ _ _ _ h ↦ h)
            have hs2 : ∑ i ∈ Finset.Ico 1 M, ρ ^ (M - i) ≤ (1 - ρ)⁻¹ := sum_inj_range_le hρ.1.le
              hρ.2 (fun i ↦ M - i) M (fun i hi ↦ by have := Finset.mem_Ico.mp hi; omega)
              (fun i₁ h1 i₂ h2 _ ↦ by
                have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
            linarith [mul_le_mul_of_nonneg_left hs1 hC₁.le, mul_le_mul_of_nonneg_left hs2 hC₁.le]
  have hmean_diff : Tendsto (fun M : ℕ ↦ genZeckExp L M (avgW M) -
      ((∑ i ∈ Finset.range M, w M i) / (M : ℝ)) * μ) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (by filter_upwards [eventually_ge_atTop 1] with M hM; exact hmean_err M hM)
      (tendsto_const_div_atTop_nhds_zero_nat C₄)
  have hmean_tendsto : Tendsto (fun M ↦ genZeckExp L M (avgW M)) atTop (nhds (q * μ)) := by
    simpa only [zero_add, sub_add_cancel] using hmean_diff.add (hw_lim.mul_const μ)
  have hup : Tendsto (fun M : ℕ ↦ C₃ / ((δ / 2) ^ 2 * (M : ℝ))) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_assoc] using
      (tendsto_const_div_atTop_nhds_zero_nat (C₃ / (δ / 2) ^ 2)).congr fun M ↦ by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hup
  filter_upwards [eventually_ge_atTop 1,
    hmean_tendsto.eventually (Metric.ball_mem_nhds (q * μ) (half_pos hδ))] with M hM hball
  have hE_close : |genZeckExp L M (avgW M) - q * μ| < δ / 2 := by simpa [Real.dist_eq] using hball
  have hsub : (genZeckFinset L M).filter (fun ε ↦ δ ≤ |avgW M ε - q * μ|) ⊆
      (genZeckFinset L M).filter (fun ε ↦ δ / 2 ≤ |avgW M ε - genZeckExp L M (avgW M)|) := by
    intro ε hε; rw [Finset.mem_filter] at hε ⊢
    exact ⟨hε.1, by linarith [abs_sub_le (avgW M ε) (genZeckExp L M (avgW M)) (q * μ)]⟩
  have hcheb := finset_card_filter_le_div_var (genZeckFinset L M)
    (Finset.card_pos.mp (card_genZeckFinset_pos hL hM)) (avgW M) (half_pos hδ)
  have hvar_avg : genZeckExp L M (fun ε ↦ (avgW M ε - genZeckExp L M (avgW M)) ^ 2) ≤
      C₃ / (M : ℝ) := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    let X : List ℕ → ℝ := fun ε ↦ ∑ i ∈ Finset.range M, w M i * g i ε
    have hlin : genZeckExp L M (avgW M) = genZeckExp L M X / (M : ℝ) := by
      simp only [avgW, X, genZeckExp_def, ← Finset.sum_div, div_right_comm]
    have hsq : genZeckExp L M (fun ε ↦ (avgW M ε - genZeckExp L M (avgW M)) ^ 2) =
        genZeckExp L M (fun ε ↦ (X ε - genZeckExp L M X) ^ 2) / (M : ℝ) ^ 2 := by
      have hpt : ∀ ε, (avgW M ε - genZeckExp L M (avgW M)) ^ 2 =
          (X ε - genZeckExp L M X) ^ 2 / (M : ℝ) ^ 2 := fun ε ↦ by
        rw [hlin, show avgW M ε = X ε / (M : ℝ) from rfl, ← sub_div, div_pow]
      simp_rw [hpt]; simp only [genZeckExp_def, ← Finset.sum_div, div_right_comm]
    rw [hsq, div_le_div_iff₀ (sq_pos_of_pos hMpos) hMpos]
    calc genZeckExp L M (fun ε ↦ (X ε - genZeckExp L M X) ^ 2) * (M : ℝ)
        ≤ (C₃ * (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_right (hvar (w M) (hw M) M hM) hMpos.le
      _ = C₃ * (M : ℝ) ^ 2 := by ring
  calc (((genZeckFinset L M).filter (fun ε ↦ δ ≤ |avgW M ε - q * μ|)).card : ℝ) /
        ((genZeckFinset L M).card : ℝ)
      ≤ (((genZeckFinset L M).filter (fun ε ↦
          δ / 2 ≤ |avgW M ε - genZeckExp L M (avgW M)|)).card : ℝ) /
          ((genZeckFinset L M).card : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)
    _ ≤ genZeckExp L M (fun ε ↦ (avgW M ε - genZeckExp L M (avgW M)) ^ 2) / (δ / 2) ^ 2 := hcheb
    _ ≤ (C₃ / (M : ℝ)) / (δ / 2) ^ 2 := div_le_div_of_nonneg_right hvar_avg (sq_nonneg _)
    _ = C₃ / ((δ / 2) ^ 2 * (M : ℝ)) := by ring

private lemma lt_fundamentalSeq_succ' {L : List ℕ} (hL : IsPrincipalBlock L) (t : ℕ) :
    t < fundamentalSeq L (t + 1) := by
  induction t with
  | zero => simp | succ t ih => exact lt_of_le_of_lt ih (fundamentalSeq_lt_succ hL (by omega))

private lemma sum_Icc_fundamentalSeq_sub {L : List ℕ} (hL : IsPrincipalBlock L) (a t : ℕ)
    (ha : 1 ≤ a) (hat : a ≤ t + 1) :
    ∑ M ∈ Finset.Icc a t, (fundamentalSeq L (M + 1) - fundamentalSeq L M) =
      fundamentalSeq L (t + 1) - fundamentalSeq L a := by
  induction t with
  | zero => obtain rfl : a = 1 := by omega
            rw [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1)]; simp
  | succ t ih =>
    rcases eq_or_lt_of_le hat with rfl | hlt
    · simp [Finset.Icc_eq_empty_of_lt]
    · rw [show Finset.Icc a (t + 1) = insert (t + 1) (Finset.Icc a t) by
          ext M; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih (by omega)]
      have h1 := (fundamentalSeq_monoOn hL) ha (by omega : 1 ≤ t + 1) (by omega : a ≤ t + 1)
      have h2 := (fundamentalSeq_lt_succ hL (by omega : 1 ≤ t + 1)).le; omega

private lemma mem_Ico_fundamentalSeq_of_lt {L : List ℕ} {t n : ℕ}
    (hn1 : 1 ≤ n) (hnt : n < fundamentalSeq L (t + 1)) :
    ∃ M ∈ Finset.Icc 1 t, n ∈ Finset.Ico (fundamentalSeq L M) (fundamentalSeq L (M + 1)) := by
  induction t with
  | zero => simp only [zero_add, fundamentalSeq_one] at hnt; omega
  | succ t ih =>
    rcases lt_or_ge n (fundamentalSeq L (t + 1)) with hlt | hge
    · obtain ⟨M, hM, hmem⟩ := ih hlt
      exact ⟨M, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hM).1, by
        have := (Finset.mem_Icc.mp hM).2; omega⟩, hmem⟩
    · exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Finset.mem_Ico.mpr ⟨hge, hnt⟩⟩

private lemma tendsto_genZeckFinset_bad_ratio {L : List ℕ} (hL : IsPrincipalBlock L)
    (w : ℕ → ℕ → ℝ) (hw : ∀ M i, |w M i| ≤ 1) {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hε : 0 < ε)
    (hw_lim : Tendsto (fun M : ℕ ↦ (∑ i ∈ Finset.range M, w M i) / (M : ℝ)) atTop (nhds q)) :
    Tendsto (fun M : ℕ ↦ ((genZeckFinset L M).filter (fun η ↦
      ε ≤ |(∑ i ∈ Finset.range M, w M i * (η.getD i 0 : ℝ)) /
        (∑ i ∈ Finset.range M, (η.getD i 0 : ℝ)) - q|)).card /
      ((genZeckFinset L M).card : ℝ)) atTop (nhds 0) := by
  set μ := meanDigit L; have hμ : 0 < μ := meanDigit_pos hL
  set δ : ℝ := min (μ / 2) (ε * μ / 4); have hδ : 0 < δ := lt_min (half_pos hμ) (by positivity)
  have hw_bad := tendsto_weightedSum_div_bad hL w hw hw_lim hδ
  have h1_lim : Tendsto (fun M : ℕ ↦ (∑ _ ∈ Finset.range M, (1 : ℝ)) / (M : ℝ)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop 1] with M hM
    simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
  have h1_bad := tendsto_weightedSum_div_bad hL (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num) h1_lim hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (by simpa only [add_zero, one_mul] using hw_bad.add h1_bad)
  filter_upwards [eventually_ge_atTop 1] with M hM
  let A := (genZeckFinset L M).filter (fun η ↦ ε ≤ |(∑ i ∈ Finset.range M, w M i *
    (η.getD i 0 : ℝ)) / (∑ i ∈ Finset.range M, (η.getD i 0 : ℝ)) - q|)
  let B := (genZeckFinset L M).filter (fun η ↦
    δ ≤ |(∑ i ∈ Finset.range M, w M i * (η.getD i 0 : ℝ)) / (M : ℝ) - q * μ|)
  let C := (genZeckFinset L M).filter (fun η ↦
    δ ≤ |(∑ i ∈ Finset.range M, (η.getD i 0 : ℝ)) / (M : ℝ) - μ|)
  have hsub : A ⊆ B ∪ C := by
    intro η hη; simp only [A, B, C, Finset.mem_filter, Finset.mem_union] at hη ⊢
    by_contra hnot; push Not at hnot
    have ha := hnot.1 hη.1; have hb := hnot.2 hη.1; have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    set SW := ∑ i ∈ Finset.range M, w M i * (η.getD i 0 : ℝ)
    set S1 := ∑ i ∈ Finset.range M, (η.getD i 0 : ℝ)
    have hS1M : μ / 2 < S1 / M := by linarith [min_le_left (μ / 2) (ε * μ / 4), (abs_lt.mp hb).1]
    have hS1pos : 0 < S1 := (div_pos_iff_of_pos_right hMpos).mp (lt_trans (half_pos hμ) hS1M)
    have hid : (SW / S1 - q) * (S1 / M) = (SW / M - q * μ) - q * (S1 / M - μ) := by
      field_simp [hS1pos.ne', hMpos.ne']; ring
    have hmul : |SW / S1 - q| * (S1 / M) < ε * (S1 / M) := calc
      |SW / S1 - q| * (S1 / M) = |(SW / S1 - q) * (S1 / M)| := by
          rw [abs_mul, abs_of_pos (lt_trans (half_pos hμ) hS1M)]
      _ ≤ |SW / M - q * μ| + q * |S1 / M - μ| := by
          rw [hid]; exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hq0])
      _ < δ + 1 * δ := by
          have hq := mul_le_mul_of_nonneg_right hq1 (abs_nonneg (S1 / M - μ)); linarith
      _ ≤ ε * (μ / 2) := by linarith [min_le_right (μ / 2) (ε * μ / 4)]
      _ < ε * (S1 / M) := mul_lt_mul_of_pos_left hS1M hε
    exact not_lt_of_ge hη.2 (lt_of_mul_lt_mul_right hmul (lt_trans (half_pos hμ) hS1M).le)
  have hc' : (A.card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B C)
  simpa only [add_div] using div_le_div_of_nonneg_right hc' (Nat.cast_nonneg _)

private lemma tendsto_concentration_of_weights {L : List ℕ} (hL : IsPrincipalBlock L)
    (w : ℕ → ℕ → ℝ) (hw : ∀ M i, |w M i| ≤ 1) (prop : ℕ → ℝ) {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hε : 0 < ε)
    (hw_lim : Tendsto (fun M : ℕ ↦ (∑ i ∈ Finset.range M, w M i) / (M : ℝ)) atTop (nhds q))
    (hprop_eq : ∀ M n, 1 ≤ M → n ∈ Finset.Ico (fundamentalSeq L M) (fundamentalSeq L (M + 1)) →
      prop n = (∑ i ∈ Finset.range M, w M i * ((genZeckRep L n).getD i 0 : ℝ)) /
        (∑ i ∈ Finset.range M, ((genZeckRep L n).getD i 0 : ℝ))) :
    Tendsto (fun t : ℕ ↦
      ((Finset.Ico 1 (fundamentalSeq L (t + 1))).filter (fun n ↦ |prop n - q| < ε)).card /
        ((fundamentalSeq L (t + 1) - 1 : ℕ) : ℝ)) atTop (nhds 1) := by
  have hM_bad := tendsto_genZeckFinset_bad_ratio hL w hw hq0 hq1 hε hw_lim
  let H := fundamentalSeq L
  let bad : ℕ → ℕ → Finset ℕ := fun a b ↦ (Finset.Ico a b).filter (fun n ↦ ε ≤ |prop n - q|)
  have hbad_zero : Tendsto (fun t : ℕ ↦
      ((bad 1 (H (t + 1))).card : ℝ) / ((H (t + 1) - 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hM_bad.eventually (gt_mem_nhds (half_pos hη)))
    set M₁ : ℕ := max M₀ 1; have hM₁ : 1 ≤ M₁ := le_max_right _ _
    have hM₀' : ∀ M ≥ M₁, ((bad (H M) (H (M + 1))).card : ℝ) ≤
        (η / 2) * ((H (M + 1) - H M : ℕ) : ℝ) := fun M hM ↦ by
      have hM1 : 1 ≤ M := hM₁.trans hM
      have hmap : (bad (H M) (H (M + 1))).image (genZeckRep L) ⊆ (genZeckFinset L M).filter fun ζ ↦
          ε ≤ |(∑ i ∈ Finset.range M, w M i * (ζ.getD i 0 : ℝ)) /
            (∑ i ∈ Finset.range M, (ζ.getD i 0 : ℝ)) - q| := by
        intro ζ hζ; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hζ
        simp only [bad, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        refine ⟨mem_genZeckFinset.mpr ⟨isGenZeckendorf_genZeckRep hL
          ((one_le_fundamentalSeq hL hM1).trans hn.1.1),
          length_genZeckRep_of_mem_Ico hL hM1 hn.1⟩, ?_⟩
        rw [← hprop_eq M n hM1 (Finset.mem_Ico.mpr hn.1)]; exact hn.2
      have hinj : Set.InjOn (genZeckRep L) ↑(bad (H M) (H (M + 1))) := fun a ha b hb hab ↦ by
        simp only [bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
        calc a = convList (genZeckRep L a) H := (convList_genZeckRep hL
              ((one_le_fundamentalSeq hL hM1).trans ha.1.1)).symm
          _ = convList (genZeckRep L b) H := by rw [hab]
          _ = b := convList_genZeckRep hL ((one_le_fundamentalSeq hL hM1).trans hb.1.1)
      rw [← card_genZeckFinset hL hM1]
      exact (Nat.cast_le.mpr ((Finset.card_image_of_injOn hinj).symm.trans_le
        (Finset.card_le_card hmap))).trans ((div_lt_iff₀ (Nat.cast_pos.mpr
        (card_genZeckFinset_pos hL hM1))).mp (hM₀ M (le_trans (le_max_left _ _) hM))).le
    have hH_atTop : Tendsto (fun t : ℕ ↦ ((H (t + 1) - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun t ↦ by
        have := lt_fundamentalSeq_succ' hL t; dsimp [H]; omega) tendsto_id)
    filter_upwards [eventually_ge_atTop M₁, (Metric.tendsto_nhds.mp
      (tendsto_const_nhds.div_atTop hH_atTop)) (η / 2) (half_pos hη)] with t ht htail_t
    have hH_pos : (0 : ℝ) < ((H (t + 1) - 1 : ℕ) : ℝ) := by
      have := lt_fundamentalSeq_succ' hL t
      exact_mod_cast (by dsimp [H]; omega : 0 < H (t + 1) - 1)
    have hcov : bad 1 (H (t + 1)) ⊆
        Finset.Ico 1 (H M₁) ∪ (Finset.Icc M₁ t).biUnion fun M ↦ bad (H M) (H (M + 1)) := by
      intro n hn; simp only [bad, Finset.mem_filter, Finset.mem_Ico] at hn
      obtain ⟨M, hM, hmem⟩ := mem_Ico_fundamentalSeq_of_lt hn.1.1 hn.1.2
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_biUnion]
      rcases lt_or_ge M M₁ with hlt | hge
      · exact Or.inl ⟨hn.1.1, lt_of_lt_of_le (Finset.mem_Ico.mp hmem).2
          ((fundamentalSeq_monoOn hL) (by omega : 1 ≤ M + 1) hM₁ (by omega : M + 1 ≤ M₁))⟩
      · exact Or.inr ⟨M, Finset.mem_Icc.mpr ⟨hge, (Finset.mem_Icc.mp hM).2⟩,
          Finset.mem_filter.mpr ⟨hmem, hn.2⟩⟩
    have hcl : (bad 1 (H (t + 1))).card ≤
        H M₁ + ∑ M ∈ Finset.Icc M₁ t, (bad (H M) (H (M + 1))).card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Nat.card_Ico _ _).trans_le (Nat.sub_le _ _)) Finset.card_biUnion_le))
    have hhi : ∑ M ∈ Finset.Icc M₁ t, ((bad (H M) (H (M + 1))).card : ℝ) ≤
        (η / 2) * ((H (t + 1) - 1 : ℕ) : ℝ) := calc
      _ ≤ ∑ M ∈ Finset.Icc M₁ t, (η / 2) * ((H (M + 1) - H M : ℕ) : ℝ) :=
          Finset.sum_le_sum fun M hM ↦ hM₀' M (Finset.mem_Icc.mp hM).1
      _ = (η / 2) * ∑ M ∈ Finset.Icc M₁ t, ((H (M + 1) - H M : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (η / 2) * ((H (t + 1) - 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (half_pos hη).le
          norm_cast; rw [sum_Icc_fundamentalSeq_sub hL M₁ t hM₁ (by omega)]
          exact Nat.sub_le_sub_left (one_le_fundamentalSeq hL hM₁) _
    have htl : (H M₁ : ℝ) < (η / 2) * ((H (t + 1) - 1 : ℕ) : ℝ) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hH_pos.le),
        div_lt_iff₀ hH_pos] at htail_t; exact htail_t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hH_pos]
    calc ((bad 1 (H (t + 1))).card : ℝ)
        ≤ (H M₁ : ℝ) + ∑ M ∈ Finset.Icc M₁ t, ((bad (H M) (H (M + 1))).card : ℝ) := by
          exact_mod_cast hcl
      _ < (η / 2) * ((H (t + 1) - 1 : ℕ) : ℝ) + (η / 2) * ((H (t + 1) - 1 : ℕ) : ℝ) :=
          add_lt_add_of_lt_of_le htl hhi
      _ = η * ((H (t + 1) - 1 : ℕ) : ℝ) := by ring
  simpa only [sub_zero] using (tendsto_const_nhds.sub hbad_zero).congr' (by
    filter_upwards [eventually_ge_atTop 1] with t _
    have hH_pos : (0 : ℝ) < ((H (t + 1) - 1 : ℕ) : ℝ) := by
      have := lt_fundamentalSeq_succ' hL t
      exact_mod_cast (by dsimp [H]; omega : 0 < H (t + 1) - 1)
    have hp := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 (H (t + 1)))
      (p := fun n ↦ |prop n - q| < ε)
    simp only [not_lt, Nat.card_Ico] at hp
    have hc : (((Finset.Ico 1 (H (t + 1))).filter (fun n ↦ |prop n - q| < ε)).card : ℝ) +
        ((bad 1 (H (t + 1))).card : ℝ) = ((H (t + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hp
    rw [sub_eq_iff_eq_add, ← add_div, hc, div_self hH_pos.ne'])

private lemma sum_fin_eq_sum_range {ζ : List ℕ} {M : ℕ} (hM : ζ.length = M) (f : ℕ → ℕ → ℝ) :
    (∑ i : Fin ζ.length, f (i : ℕ) ζ[i]) = ∑ i ∈ Finset.range M, f i (ζ.getD i 0) := by
  subst hM; rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [List.getD_eq_getElem?_getD]

private lemma tendsto_sum_indicator_of_bij {S : Set ℕ} [DecidablePred (· ∈ S)] {q : ℝ}
    (hS : ProbabilityTheory.HasAsymptoticDensity S q) (f : ℕ → ℕ → ℕ)
    (hf_mem : ∀ M i, i < M → 1 ≤ f M i ∧ f M i ≤ M)
    (hf_inj : ∀ M i j, i < M → j < M → f M i = f M j → i = j)
    (hf_surj : ∀ M k, 1 ≤ k → k ≤ M → ∃ i < M, f M i = k) :
    Tendsto (fun M : ℕ ↦ (∑ i ∈ Finset.range M, (if f M i ∈ S then (1 : ℝ) else 0)) / (M : ℝ))
      atTop (nhds q) := by
  refine (PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc.mp hS).congr
    fun M ↦ ?_
  rw [Dynamics.prefixCardIcc_eq_card_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]; congr 2; symm
  refine Finset.card_bij (fun i _ ↦ f M i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢
    exact ⟨hf_mem M i hi.1, hi.2⟩
  · intro i hi j hj h; simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    exact hf_inj M i j hi.1 hj.1 h
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨i, hiM, rfl⟩ := hf_surj M k hk.1.1 hk.1.2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiM, hk.2⟩, rfl⟩

/-- **Generalized Zeckendorf Digit Concentration (Forward Positions)**: for any principal maximal
block `L` and set `S : Set ℕ` of asymptotic natural density `q`, the proportion of digits at
$1$-based positions `i + 1 ∈ S` concentrates around `q` for almost all `n ∈ [1, H_{t+1})`. -/
theorem tendsto_digitConcentration {L : List ℕ} (hL : IsPrincipalBlock L) {S : Set ℕ} {q : ℝ}
    (hS : ProbabilityTheory.HasAsymptoticDensity S q) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℕ ↦
      ((Finset.Ico 1 (fundamentalSeq L (t + 1))).filter
        (fun n ↦ |digitProportion L S n - q| < ε)).card /
      ((fundamentalSeq L (t + 1) - 1 : ℕ) : ℝ)) atTop (nhds 1) := by
  classical
  let w : ℕ → ℕ → ℝ := fun _ i ↦ if i + 1 ∈ S then 1 else 0
  refine tendsto_concentration_of_weights hL w (fun _ i ↦ by dsimp only [w]; split_ifs <;> norm_num)
    (digitProportion L S) hS.nonneg hS.le_one hε ?_ fun M n hM hn ↦ ?_
  · exact tendsto_sum_indicator_of_bij hS (fun _ i ↦ i + 1) (fun M i hi ↦ by omega)
      (fun _ _ _ _ _ h ↦ by omega) (fun M k hk1 hkM ↦ ⟨k - 1, by omega, by omega⟩)
  · have hlen := length_genZeckRep_of_mem_Ico hL hM (Finset.mem_Ico.mp hn)
    have hnum : (∑ i : Fin (genZeckRep L n).length,
        if (i : ℕ) + 1 ∈ S then ((genZeckRep L n)[i] : ℝ) else 0) =
        ∑ i ∈ Finset.range M, w M i * ((genZeckRep L n).getD i 0 : ℝ) := by
      rw [sum_fin_eq_sum_range hlen (fun i d ↦ if i + 1 ∈ S then (d : ℝ) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; split_ifs <;> simp
    rw [digitProportion_def, hnum, sum_fin_eq_sum_range hlen (fun _ d ↦ (d : ℝ))]

/-- **Generalized Zeckendorf Digit Concentration (Reversed Positions)**: for any principal maximal
block `L` and set `S : Set ℕ` of asymptotic natural density `q`, the proportion of digits at
$1$-based reversed positions `M - i ∈ S` concentrates around `q` for almost all
`n ∈ [1, H_{t+1})`. -/
theorem tendsto_revDigitConcentration {L : List ℕ} (hL : IsPrincipalBlock L) {S : Set ℕ} {q : ℝ}
    (hS : ProbabilityTheory.HasAsymptoticDensity S q) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℕ ↦
      ((Finset.Ico 1 (fundamentalSeq L (t + 1))).filter
        (fun n ↦ |revDigitProportion L S n - q| < ε)).card /
      ((fundamentalSeq L (t + 1) - 1 : ℕ) : ℝ)) atTop (nhds 1) := by
  classical
  let w : ℕ → ℕ → ℝ := fun M i ↦ if M - i ∈ S then 1 else 0
  refine tendsto_concentration_of_weights hL w (fun M i ↦ by dsimp only [w]; split_ifs <;> norm_num)
    (revDigitProportion L S) hS.nonneg hS.le_one hε ?_ fun M n hM hn ↦ ?_
  · exact tendsto_sum_indicator_of_bij hS (fun M i ↦ M - i) (fun M i hi ↦ by omega)
      (fun M i j hi hj h ↦ by omega) (fun M k hk1 hkM ↦ ⟨M - k, by omega, by omega⟩)
  · have hlen := length_genZeckRep_of_mem_Ico hL hM (Finset.mem_Ico.mp hn)
    have hnum : (∑ i : Fin (genZeckRep L n).length,
        if (genZeckRep L n).length - (i : ℕ) ∈ S then ((genZeckRep L n)[i] : ℝ) else 0) =
        ∑ i ∈ Finset.range M, w M i * ((genZeckRep L n).getD i 0 : ℝ) := by
      rw [sum_fin_eq_sum_range hlen
        (fun i d ↦ if (genZeckRep L n).length - i ∈ S then (d : ℝ) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; rw [hlen]; split_ifs <;> simp
    rw [revDigitProportion_def, hnum, sum_fin_eq_sum_range hlen (fun _ d ↦ (d : ℝ))]

end PaperLib.GeneralizedZeckendorf
