module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PartitionReduction
public import PaperLib.Optimization.Scheduling.StepEncoding
public import PaperLib.Optimization.Scheduling.UniformMachine

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of Uniform Parallel-Machine Makespan Scheduling

Exact combinatorial characterizations and complexity classification for deterministic
uniform parallel-machine makespan scheduling ($Q \mid p_j = p \mid C_{\max}$,
$P_2 \mid \mid C_{\max}$, and $Q \mid \mid C_{\max}$) built on `Scheduling.optimalUniformMakespan`
and multi-stack Turing machine polynomial-time complexity (`Computability.InP`,
`Computability.InNP`, `Computability.IsNPHard`, `Computability.IsNPComplete`).

## Main declarations

- **Combinatorial makespan bridges**: `Scheduling.optimalUniformMakespan_le_iff`,
  `Scheduling.optimalUniformMakespan_const_proc_le_iff`,
  `Scheduling.optimalUniformMakespan_two_unit_eq_sum_sub_twoWayPartitionVal`,
  `Scheduling.optimalUniformMakespan_two_unit_le_half_sum_iff`, and
  `Scheduling.optimalUniformMakespan_two_unit_le_half_sum_iff_exists_finset`.
- **LSB-first binary division**: `Scheduling.binDiv`, `Scheduling.binVal_binDiv`,
  `Scheduling.length_binDiv_le`, and `Scheduling.computableInPolyTime_binDiv`.
- **Tractability of $Q \mid p_j = p \mid C_{\max}$**:
  `Scheduling.UniformIdenticalMakespanInstance`, `Scheduling.encodeUniformIdenticalMakespan`,
  `Scheduling.uniformIdenticalMakespanLanguage`,
  `Scheduling.mem_uniformIdenticalMakespanLanguage_iff_capacity_sum`,
  `Scheduling.inP_uniformIdenticalMakespanLanguage`, and
  `Scheduling.inP_eq_inNP_of_isNPHard_uniformIdenticalMakespan`.
- **Unconditional $\mathrm{NP}$-completeness of $P_2 \mid \mid C_{\max}$ and
  $Q \mid \mid C_{\max}$**: `Scheduling.UniformMakespanInstance`,
  `Scheduling.encodeUniformMakespan`, `Scheduling.uniformMakespanLanguage`,
  `Scheduling.twoIdenticalMakespanLanguage`, `Scheduling.partitionToUniformMakespan`,
  `Scheduling.inNP_uniformMakespanLanguage`, `Scheduling.inNP_twoIdenticalMakespanLanguage`,
  `Scheduling.isNPComplete_twoIdenticalMakespanLanguage`,
  `Scheduling.isNPComplete_uniformMakespanLanguage`,
  `Scheduling.inP_twoIdenticalMakespanLanguage_iff_eq`,
  `Scheduling.inP_uniformMakespanLanguage_iff_eq`,
  `Scheduling.uniformIdenticalMakespan_witness_separation`, and
  `Scheduling.uniformMakespan_witness_separation`.
-/

public section

namespace Scheduling

open Computability

/-! ### Continuous and Combinatorial Bridges on `optimalUniformMakespan` -/

section CombinatorialBridges

/-- Epigraph characterization of `optimalUniformMakespan`: the minimum achievable makespan is at
most `B` if and only if some job-to-machine allocation achieves makespan at most `B`. -/
theorem optimalUniformMakespan_le_iff {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (B : ℝ) :
    optimalUniformMakespan v p ≤ B ↔ ∃ φ : J → M, uniformMakespan v p φ ≤ B :=
  ⟨fun h ↦ let ⟨φ, hφ⟩ := exists_uniformMakespan_eq_optimalUniformMakespan v p
    ⟨φ, hφ.trans_le h⟩,
   fun ⟨φ, hφ⟩ ↦ (optimalUniformMakespan_le v p φ).trans hφ⟩

private lemma exists_subset_fiber_card_le {M J : Type*} [Fintype M] [Nonempty M] [DecidableEq M]
    (c : M → ℕ) :
    ∀ s : Finset J, s.card ≤ ∑ i : M, c i →
      ∃ φ : J → M, ∀ i : M, (s.filter (fun j ↦ φ j = i)).card ≤ c i := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ ↦ ⟨fun _ ↦ Classical.arbitrary M, fun _ ↦ by simp⟩
  | @insert a s ha ih =>
    intro hcard
    rw [Finset.card_insert_of_notMem ha] at hcard
    obtain ⟨φ, hφ⟩ := ih (by omega)
    have hex : ∃ i₀ : M, (s.filter (fun j ↦ φ j = i₀)).card < c i₀ := by
      by_contra! hall
      have hsum : ∑ i : M, c i ≤ ∑ i : M, (s.filter (fun j ↦ φ j = i)).card :=
        Finset.sum_le_sum fun i _ ↦ hall i
      rw [Finset.card_eq_sum_card_fiberwise (f := φ) (s := s) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)] at hcard
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨Function.update φ a i₀, fun i ↦ ?_⟩
    rw [Finset.filter_insert]
    have hcongr : s.filter (fun j ↦ Function.update φ a i₀ j = i) =
        s.filter (fun j ↦ φ j = i) :=
      Finset.filter_congr fun j hj ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]
    split_ifs with heq
    · rw [hcongr]; rw [Function.update_self] at heq; subst heq
      exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [hcongr]; exact hφ i

/-- Exact capacity-sum characterization for identical-job uniform-machine makespan
($Q \mid p_j = p \mid C_{\max}$): for positive speeds `v`, positive common processing requirement
`p₀`, and nonnegative horizon `B`, `optimalUniformMakespan v (fun _ ↦ p₀) ≤ B` holds if and only
if the job count `Fintype.card J` does not exceed `∑ i : M, ⌊B * v i / p₀⌋₊`. -/
theorem optimalUniformMakespan_const_proc_le_iff {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] {v : M → ℝ} (hv : ∀ i, 0 < v i) {p₀ : ℝ} (hp₀ : 0 < p₀) {B : ℝ}
    (hB : 0 ≤ B) :
    optimalUniformMakespan v (fun _ : J ↦ p₀) ≤ B ↔
      Fintype.card J ≤ ∑ i : M, ⌊B * v i / p₀⌋₊ := by
  classical
  rw [optimalUniformMakespan_le_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [uniformMakespan_le_iff] at hφ
    have hfib : ∀ i : M, (Finset.univ.filter (fun j ↦ φ j = i)).card ≤ ⌊B * v i / p₀⌋₊ := by
      intro i
      have hi := hφ i
      rw [uniformMachineLoad_eq_filter, Finset.sum_const, nsmul_eq_mul,
        div_le_iff₀ (hv i)] at hi
      have hBp : 0 ≤ B * v i / p₀ := div_nonneg (mul_nonneg hB (hv i).le) hp₀.le
      exact (Nat.le_floor_iff hBp).mpr ((le_div_iff₀ hp₀).mpr hi)
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_le_sum fun i _ ↦ hfib i
  · intro hcap
    obtain ⟨φ, hφ⟩ := exists_subset_fiber_card_le (J := J) (fun i ↦ ⌊B * v i / p₀⌋₊)
      Finset.univ (by simpa using hcap)
    refine ⟨φ, (uniformMakespan_le_iff _ _ _ _).mpr fun i ↦ ?_⟩
    rw [uniformMachineLoad_eq_filter, Finset.sum_const, nsmul_eq_mul, div_le_iff₀ (hv i)]
    have hBp : 0 ≤ B * v i / p₀ := div_nonneg (mul_nonneg hB (hv i).le) hp₀.le
    exact (le_div_iff₀ hp₀).mp ((Nat.cast_le.mpr (hφ i)).trans (Nat.floor_le hBp))

private lemma uniformMakespan_two_unit_eq {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℝ) (φ : J → Fin 2) :
    let E := Finset.univ.filter (fun j ↦ φ j = 0)
    uniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ)) p φ =
      (∑ j : J, p j) - min (∑ j ∈ E, p j) (∑ j ∈ Eᶜ, p j) := by
  intro E
  have hEc : Finset.univ.filter (fun j ↦ φ j = 1) = Eᶜ := by
    ext j
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Fin.ext_iff,
      Fin.val_zero, Fin.val_one]
    have := (φ j).isLt; omega
  have h0 : uniformMachineLoad (fun _ : Fin 2 ↦ (1 : ℝ)) p φ 0 = ∑ j ∈ E, p j := by
    rw [uniformMachineLoad_eq_filter, div_one]
  have h1 : uniformMachineLoad (fun _ : Fin 2 ↦ (1 : ℝ)) p φ 1 = ∑ j ∈ Eᶜ, p j := by
    rw [uniformMachineLoad_eq_filter, hEc, div_one]
  have hmax : uniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ)) p φ =
      max (∑ j ∈ E, p j) (∑ j ∈ Eᶜ, p j) :=
    le_antisymm
      ((uniformMakespan_le_iff _ _ _ _).mpr fun i ↦ by
        fin_cases i
        · exact h0.trans_le (le_max_left _ _)
        · exact h1.trans_le (le_max_right _ _))
      (max_le (h0.symm.trans_le (uniformMachineLoad_le_uniformMakespan _ p φ 0))
        (h1.symm.trans_le (uniformMachineLoad_le_uniformMakespan _ p φ 1)))
  rw [hmax, ← Finset.sum_add_sum_compl E p]
  cases le_total (∑ j ∈ E, p j) (∑ j ∈ Eᶜ, p j) with
  | inl hle => simp [max_eq_right hle, min_eq_left hle]
  | inr hle => simp [max_eq_left hle, min_eq_right hle]

/-- Exact duality between two-unit-speed-machine makespan ($P_2 \mid \mid C_{\max}$) and
`Finset.twoWayPartitionVal`: the optimal makespan equals total processing time minus the maximum
smaller-side subset sum. -/
theorem optimalUniformMakespan_two_unit_eq_sum_sub_twoWayPartitionVal
    {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) :
    optimalUniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ)) p =
      (∑ j : J, p j) - Finset.twoWayPartitionVal p := by
  refine le_antisymm ?_ ?_
  · obtain ⟨E, hE⟩ := Finset.exists_finset_eq_twoWayPartitionVal p
    let φ : J → Fin 2 := fun j ↦ if j ∈ E then 0 else 1
    have hfilter : Finset.univ.filter (fun j ↦ φ j = 0) = E := by ext j; simp [φ]
    have hm := uniformMakespan_two_unit_eq p φ
    dsimp only at hm; rw [hfilter, hE] at hm
    exact (optimalUniformMakespan_le _ p φ).trans hm.le
  · rw [le_optimalUniformMakespan_iff]
    intro φ
    have hm := uniformMakespan_two_unit_eq p φ
    dsimp only at hm; rw [hm]
    have hle := Finset.le_twoWayPartitionVal p (Finset.univ.filter (fun j ↦ φ j = 0))
    linarith

/-- On two unit-speed machines, an allocation achieves makespan at most `(∑ j, p j) / 2` if and
only if `Finset.twoWayPartitionVal p = (∑ j, p j) / 2`. -/
theorem optimalUniformMakespan_two_unit_le_half_sum_iff
    {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) :
    optimalUniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ)) p ≤ (∑ j : J, p j) / 2 ↔
      Finset.twoWayPartitionVal p = (∑ j : J, p j) / 2 := by
  rw [optimalUniformMakespan_two_unit_eq_sum_sub_twoWayPartitionVal]
  have hle := Finset.twoWayPartitionVal_le_half_sum p
  constructor <;> intro h <;> linarith

/-- Subset-sum form of the two-unit-speed-machine half-load criterion: optimal makespan is at most
`(∑ j, p j) / 2` if and only if `J` splits into `E` and `Eᶜ` of equal processing sum. -/
theorem optimalUniformMakespan_two_unit_le_half_sum_iff_exists_finset
    {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) :
    optimalUniformMakespan (fun _ : Fin 2 ↦ (1 : ℝ)) p ≤ (∑ j : J, p j) / 2 ↔
      ∃ E : Finset J, ∑ j ∈ E, p j = ∑ j ∈ Eᶜ, p j := by
  rw [optimalUniformMakespan_two_unit_le_half_sum_iff, Finset.twoWayPartitionVal_eq_half_sum_iff]

end CombinatorialBridges

/-! ### LSB-First Binary Integer Division (`binDiv`) -/

section BinaryDivision

private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool} {g : α → List Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binMul (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinOfU {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea idB (fun x ↦ binOfUnary (f x)) :=
  hf.comp computableInPolyTime_binOfUnary

private lemma binVal_replicate_false (k : ℕ) : binVal (List.replicate k false) = 0 := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

/-- LSB-first binary integer division on `List Bool`: evaluates `binVal a / binVal d` via
most-significant-to-least-significant trial multiplication, returning `[]` when `binVal d = 0`. -/
def binDiv (a d : List Bool) : List Bool :=
  if binLe [true] d then
    iterUnary (fun p ↦
      binLe (List.replicate (p.1.1.1.length - 1 - p.1.2) false ++
        binMul (true :: p.2) p.1.1.2) p.1.1.1 :: p.2) (fun _ ↦ []) (a, d) a.length
  else []

lemma binDiv_def (a d : List Bool) :
    binDiv a d =
      if binLe [true] d then
        iterUnary (fun p ↦
          binLe (List.replicate (p.1.1.1.length - 1 - p.1.2) false ++
            binMul (true :: p.2) p.1.1.2) p.1.1.1 :: p.2) (fun _ ↦ []) (a, d) a.length
      else [] := by rfl

private abbrev binDivStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  binLe (List.replicate (p.1.1.1.length - 1 - p.1.2) false ++
    binMul (true :: p.2) p.1.1.2) p.1.1.1 :: p.2

private lemma length_binDiv_iter (a d : List Bool) (j : ℕ) :
    (iterUnary binDivStep (fun _ ↦ []) (a, d) j).length = j := by
  induction j with | zero => simp | succ j ih => rw [iterUnary_succ]; simp [binDivStep, ih]

private lemma binDiv_iter_val (a d : List Bool) (hd : 1 ≤ binVal d) :
    ∀ j ≤ a.length, binVal (iterUnary binDivStep (fun _ ↦ []) (a, d) j) =
      (binVal a / binVal d) / 2 ^ (a.length - j) := by
  intro j; induction j with
  | zero =>
    intro _
    have hlt : binVal a / binVal d < 2 ^ a.length :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (binVal_lt_two_pow a)
    simp [Nat.div_eq_of_lt hlt]
  | succ j ih =>
    intro hj
    have ihv := ih (by omega)
    rw [iterUnary_succ]; dsimp only [binDivStep]
    let idx := a.length - 1 - j
    let q := iterUnary binDivStep (fun _ ↦ []) (a, d) j
    let Q := binVal a / binVal d
    have hsub1 : a.length - j = idx + 1 := by omega
    have hsub2 : a.length - (j + 1) = idx := by omega
    have hq_div : (Q / 2 ^ idx) / 2 = binVal q := by
      rw [ihv, hsub1, pow_succ, Nat.div_div_eq_div_mul]
    have hQ_idx : binVal a / (2 ^ idx * binVal d) = Q / 2 ^ idx := by
      rw [mul_comm, ← Nat.div_div_eq_div_mul]
    have hcand : binVal (List.replicate idx false ++ binMul (true :: q) d) =
        (1 + 2 * binVal q) * (2 ^ idx * binVal d) := by
      rw [binVal_append, binVal_replicate_false, List.length_replicate, zero_add, binVal_binMul,
        binVal_cons, Bool.toNat_true]; ring
    have hpos : 0 < 2 ^ idx * binVal d := Nat.mul_pos (by positivity) hd
    rw [binVal_cons, binLe_eq_decide, hcand, hsub2]
    by_cases hle : (1 + 2 * binVal q) * (2 ^ idx * binVal d) ≤ binVal a
    · have hle' : 1 + 2 * binVal q ≤ Q / 2 ^ idx := by
        rw [← hQ_idx]; exact (Nat.le_div_iff_mul_le hpos).mpr hle
      simp only [hle, decide_true, Bool.toNat_true]
      change 1 + 2 * binVal q = Q / 2 ^ idx; omega
    · have hlt' : ¬ (1 + 2 * binVal q ≤ Q / 2 ^ idx) := by
        rw [← hQ_idx]; exact fun h ↦ hle ((Nat.le_div_iff_mul_le hpos).mp h)
      simp only [hle, decide_false, Bool.toNat_false, zero_add]
      change 2 * binVal q = Q / 2 ^ idx; omega

@[simp, grind =] theorem binVal_binDiv (a d : List Bool) :
    binVal (binDiv a d) = binVal a / binVal d := by
  rw [binDiv_def, binLe_eq_decide [true] d, show binVal [true] = 1 by simp]
  by_cases hd : 1 ≤ binVal d
  · simp only [hd, decide_true, ↓reduceIte]
    have hv := binDiv_iter_val a d hd a.length le_rfl
    rwa [Nat.sub_self, pow_zero, Nat.div_one] at hv
  · simp [show binVal d = 0 by omega]

/-- Bit-length bound for `binDiv a d`: the output has length at most `a.length`. -/
theorem length_binDiv_le (a d : List Bool) : (binDiv a d).length ≤ a.length := by
  rw [binDiv_def]; split_ifs
  · exact (length_binDiv_iter a d a.length).le
  · simp

/-- `binDiv` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binDiv :
    ComputableInPolyTime (encodeProdList id id) id (fun p ↦ binDiv p.1 p.2) := by
  let pairEnc := encodeProdList idB idB
  let stepInEnc := encodeProdList pairEnc unaryUnit
  let stepEnc := encodeProdList stepInEnc idB
  have hlenA : ComputableInPolyTime pairEnc unaryUnit (fun p ↦ p.1.length) :=
    (pfst (ea := idB) (eb := idB)).comp (computableInPolyTime_length idB)
  have hp1 : ComputableInPolyTime stepEnc stepInEnc Prod.fst := pfst
  have hpair : ComputableInPolyTime stepEnc pairEnc (fun p ↦ p.1.1) := hp1.comp pfst
  have ha : ComputableInPolyTime stepEnc idB (fun p ↦ p.1.1.1) := hpair.comp pfst
  have hd : ComputableInPolyTime stepEnc idB (fun p ↦ p.1.1.2) := hpair.comp psnd
  have hj : ComputableInPolyTime stepEnc unaryUnit (fun p ↦ p.1.2) := hp1.comp psnd
  have hq : ComputableInPolyTime stepEnc idB Prod.snd := psnd
  have hidx := psub (psub (ha.comp (computableInPolyTime_length idB)) (pconst 1)) hj
  have hrep := (hidx.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hstep : ComputableInPolyTime stepEnc idB binDivStep :=
    (pcons (pbinLe (pappend hrep (pbinMul (pcons (pconst true) hq) hd)) ha) hq).of_eq fun _ ↦ rfl
  have hiter : ComputableInPolyTime pairEnc idB
      (fun p ↦ iterUnary binDivStep (fun _ ↦ []) p p.1.length) :=
    hlenA.iterate_unary (pconst []) hstep Polynomial.X fun ⟨a, d⟩ j hjle ↦ by
      dsimp only [pairEnc, idB] at hjle ⊢
      simp only [length_binDiv_iter, length_encodeProdList, id_eq, Polynomial.eval_X]; omega
  exact (ComputableInPolyTime.ite
    (pbinLe (pconst [true]) (psnd (ea := idB) (eb := idB))) hiter (pconst [])).of_eq fun _ ↦ rfl

private lemma pbinDiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binDiv (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binDiv

private def binEq (a b : List Bool) : Bool := binLe a b && binLe b a

@[simp] private lemma binEq_eq_decide (a b : List Bool) :
    binEq a b = decide (binVal a = binVal b) := by
  dsimp only [binEq]; rw [binLe_eq_decide, binLe_eq_decide]
  exact Bool.eq_iff_iff.mpr (by simp; omega)

private lemma pbinEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binEq (f x) (g x)) :=
  (pbinLe hf hg).and (pbinLe hg hf)

private def binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) : List Bool :=
  iterUnary (fun p ↦ binAdd p.2 (f p.1)) (fun _ ↦ []) x (bound x)

@[simp] private lemma binVal_binSumLt {α : Type} (bound : α → ℕ) (f : α × ℕ → List Bool) (x : α) :
    binVal (binSumLt bound f x) = ((List.range (bound x)).map fun i ↦ binVal (f (x, i))).sum := by
  dsimp only [binSumLt]
  have haux : ∀ k, binVal (iterUnary (fun p : (α × ℕ) × List Bool ↦ binAdd p.2 (f p.1))
      (fun _ ↦ []) x k) = ((List.range k).map fun i ↦ binVal (f (x, i))).sum := fun k ↦ by
    induction k with | zero => simp | succ k ih => simp [List.range_succ, ih]
  exact haux (bound x)

private lemma pbinSumLt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) idB f) :
    ComputableInPolyTime ea idB (binSumLt bound f) := by
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) idB) idB
      (fun p ↦ binAdd p.2 (f p.1)) := pbinAdd psnd (pfst.comp hf)
  have hlen : ∀ x j, j ≤ bound x →
      (iterUnary (fun p ↦ binAdd p.2 (f p.1)) (fun _ ↦ []) x j).length ≤
        C.eval (ea x).length + j := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [iterUnary_succ]; dsimp only; rw [length_binAdd]
      have h1 := ih (by omega)
      have hbf := hBf (x, j)
      simp only [idB, id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbj : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
      omega
  exact (hbound.iterate_unary (pconst []) hstep (C + Bb) fun x j hj ↦ by
    rw [Polynomial.eval_add]; have h1 := hlen x j hj
    have h2 : j ≤ Bb.eval (ea x).length := hj.trans (by simpa [length_unaryUnit] using hBb x)
    omega).of_eq fun _ ↦ rfl

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

private lemma binVal_encodeBinaryNat (n : ℕ) : binVal (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, binVal_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega

private lemma binTrim_eq_encodeBinaryNat (bs : List Bool) :
    binTrim bs = encodeBinaryNat (binVal bs) := by
  rw [binTrim_eq_digits]
  suffices ∀ n : ℕ, (Nat.digits 2 n).map (fun d ↦ decide (d = 1)) = encodeBinaryNat n from
    this (binVal bs)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn), List.map_cons,
        encodeBinaryNat_eq_cons n hn,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]

private def delimBeforeBin (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private def numItems (L : List Bool) : ℕ := delimBeforeBin L (L.length / 2)

private def dBits (L : List Bool) (i : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if decide (delimBeforeBin L p = i) && L.getD (2 * p) false then [L.getD (2 * p + 1) false]
    else []

private lemma enc_pair_props (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    L.length / 2 = u + 1 + L'.length / 2 ∧
    (∀ p < u, L.getD (2 * p) false = true ∧ L.getD (2 * p + 1) false =
      (encodeBinaryNat d).getD p false) ∧ L.getD (2 * u) false = false ∧
    (∀ q, L.getD (2 * (u + 1 + q)) false = L'.getD (2 * q) false ∧
      L.getD (2 * (u + 1 + q) + 1) false = L'.getD (2 * q + 1) false) := by
  have hfm (bs : List Bool) : (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l : List ℕ, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  dsimp only; refine ⟨?_, fun p hp ↦ ?_, ?_, fun q ↦ ?_⟩
  · have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    exact (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) p).1 hp
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 2)).2
    have h2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 3)).2
    exact ⟨by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) =
      2 * (encodeBinaryNat d).length + (2 * q + 2) by omega] using h1,
      by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) + 1 =
        2 * (encodeBinaryNat d).length + (2 * q + 3) by omega] using h2⟩

private lemma delimBeforeBin_cons (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    (∀ p ≤ u, delimBeforeBin L p = 0) ∧
    (∀ q, delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin (encodeBinaryNatList ds) q) := by
  obtain ⟨_, hbit, hsep, hrest⟩ := enc_pair_props d ds
  let u := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds); let L' := encodeBinaryNatList ds
  have h0 : ∀ p ≤ u, delimBeforeBin L p = 0 := fun p hp ↦ by
    dsimp only [delimBeforeBin]; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr; rw [(hbit r (lt_of_lt_of_le (List.mem_range.mp hr) hp)).1]; simp
  refine ⟨h0, fun q ↦ ?_⟩
  change delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin L' q; dsimp only [delimBeforeBin]
  have h0u : ((List.range u).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 := h0 u le_rfl
  rw [list_range_add (u + 1) q, List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, h0u]
  have hmid : (([u]).filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
    rw [List.filter_singleton, hsep]; rfl
  have hpost : (((List.range q).map (u + 1 + ·)).filter fun r ↦ !(L.getD (2 * r) false)).length =
      ((List.range q).filter fun r ↦ !(L'.getD (2 * r) false)).length := by
    rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by dsimp only [Function.comp_apply]; rw [(hrest r).1]
  rw [hmid, hpost, zero_add]

private lemma numItems_encodeBinaryNatList (ds : List ℕ) :
    numItems (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [numItems, delimBeforeBin]
  | cons d ds ih =>
    dsimp only [numItems] at ih ⊢
    rw [(enc_pair_props d ds).1, (delimBeforeBin_cons d ds).2, ih]; simp; omega

private lemma dBits_encodeBinaryNatList (ds : List ℕ) (i : ℕ) :
    binVal (dBits (encodeBinaryNatList ds) i) = ds.getD i 0 := by
  induction ds generalizing i with
  | nil => simp [dBits]
  | cons d ds ih =>
    obtain ⟨hlen, hbit, hsep, hrest⟩ := enc_pair_props d ds
    obtain ⟨hdb0, hdbs⟩ := delimBeforeBin_cons d ds
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds); let L' := encodeBinaryNatList ds
    change binVal (dBits L i) = (d :: ds).getD i 0; dsimp only [dBits]
    rw [hlen, list_range_add (u + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton]
    have hmid : (if decide (delimBeforeBin L u = i) && L.getD (2 * u) false then
        [L.getD (2 * u + 1) false] else []) = [] := by rw [hsep]; simp
    rw [hmid, List.append_nil]
    cases i with
    | zero =>
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; rw [hdbs q]; simp
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = encodeBinaryNat d := by
        have hcongr : ((List.range u).flatMap fun p ↦
            if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
              [L.getD (2 * p + 1) false] else []) =
            (List.range u).map fun p ↦ (encodeBinaryNat d).getD p false := by
          rw [← List.flatMap_pure_eq_map]; refine List.flatMap_congr fun p hp ↦ ?_
          have hpu := List.mem_range.mp hp
          rw [hdb0 p (by omega), (hbit p hpu).1, (hbit p hpu).2]; rfl
        rw [hcongr]; refine List.ext_getElem (by simp [u]) fun p hp1 hp2 ↦ ?_
        simp only [List.length_map, List.length_range] at hp1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, hpost, List.append_nil, List.getD_cons_zero, binVal_encodeBinaryNat]
    | succ i' =>
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; rw [hdb0 p (by have := List.mem_range.mp hp; omega)]; simp
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = dBits L' i' := by
        rw [List.flatMap_map, dBits]; refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdbs q, (hrest q).1, (hrest q).2]
        have hdec : decide (1 + delimBeforeBin L' q = i' + 1) =
            decide (delimBeforeBin L' q = i') :=
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hdec]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, List.nil_append, hpost, List.getD_cons_succ, ih i']

private lemma phalfLen : ComputableInPolyTime idB unaryUnit (fun L ↦ L.length / 2) :=
  ((computableInPolyTime_length idB).prodMk (pconst 2)).comp computableInPolyTime_div_unary

private lemma pdelimBeforeBin :
    ComputableInPolyTime (encodeProdList idB unaryUnit) unaryUnit
      (fun q ↦ delimBeforeBin q.1 q.2) := by
  let enc2 := encodeProdList (encodeProdList idB unaryUnit) unaryUnit
  have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := (pfst (eb := unaryUnit)).comp pfst
  have hq2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  exact ((psnd (ea := idB)).count_lt (pgetD hL2 (padd hq2 hq2)).not).of_eq fun q ↦ by
    simp [delimBeforeBin, two_mul]

private lemma pnumItems : ComputableInPolyTime idB unaryUnit numItems :=
  ((computableInPolyTime_id idB).prodMk phalfLen).comp pdelimBeforeBin

private lemma pdBits :
    ComputableInPolyTime (encodeProdList idB unaryUnit) idB (fun q ↦ dBits q.1 q.2) := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
  have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := hp1.comp pfst
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
  have hp2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hcond := (peq ((hL2.prodMk hp2).comp pdelimBeforeBin) hi2).and (pgetD hL2 (padd hp2 hp2))
  have hbit := (pgetD hL2 (padd (padd hp2 hp2) (pconst 1))).comp
    computableInPolyTime_list_encodeBool_to_list
  exact ((pfst.comp phalfLen).build_flatMap_bool
    (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun q ↦ by simp [dBits, two_mul]

end BinaryDivision

/-! ### Polynomial-Time Solvability of $Q \mid p_j = p \mid C_{\max}$ -/

section IdenticalJobMakespan

/-- Decision instance for identical-job uniform parallel-machine makespan scheduling
($Q \mid p_j = p \mid C_{\max}$), specifying machine speeds `speeds`, job count `numJobs`, common
processing requirement `jobSize`, and target rational makespan bound `boundNum / boundDen`. -/
@[ext]
structure UniformIdenticalMakespanInstance where
  /-- Speeds of the uniform parallel machines. -/
  speeds : List ℕ
  /-- Number of identical jobs to schedule. -/
  numJobs : ℕ
  /-- Common processing requirement of every job. -/
  jobSize : ℕ
  /-- Numerator of the target makespan bound. -/
  boundNum : ℕ
  /-- Denominator of the target makespan bound. -/
  boundDen : ℕ
  deriving DecidableEq, Repr

/-- Binary list encoding of `UniformIdenticalMakespanInstance` via `encodeBinaryNatList`. -/
def encodeUniformIdenticalMakespan (I : UniformIdenticalMakespanInstance) : List Bool :=
  encodeBinaryNatList (I.numJobs :: I.jobSize :: I.boundNum :: I.boundDen :: I.speeds)

lemma encodeUniformIdenticalMakespan_def : encodeUniformIdenticalMakespan = fun I ↦
    encodeBinaryNatList (I.numJobs :: I.jobSize :: I.boundNum :: I.boundDen :: I.speeds) := by rfl

@[simp, grind =] lemma encodeUniformIdenticalMakespan_apply
    (I : UniformIdenticalMakespanInstance) : encodeUniformIdenticalMakespan I =
      encodeBinaryNatList (I.numJobs :: I.jobSize :: I.boundNum :: I.boundDen :: I.speeds) := by
  rfl

/-- `encodeUniformIdenticalMakespan` is injective on `UniformIdenticalMakespanInstance`. -/
theorem encodeUniformIdenticalMakespan_injective :
    Function.Injective encodeUniformIdenticalMakespan := fun _ _ h ↦ by
  have hinj := encodeBinaryNatList_injective h; simp only [List.cons.injEq] at hinj
  exact UniformIdenticalMakespanInstance.ext hinj.2.2.2.2 hinj.1 hinj.2.1 hinj.2.2.1 hinj.2.2.2.1

/-- Decision language for identical-job uniform parallel-machine makespan scheduling
($Q \mid p_j = p \mid C_{\max}$). -/
def uniformIdenticalMakespanLanguage : Set UniformIdenticalMakespanInstance :=
  {I : UniformIdenticalMakespanInstance |
    I.speeds ≠ [] ∧ (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.jobSize ∧ 0 < I.boundDen ∧
      ∃ φ : Fin I.numJobs → Fin I.speeds.length, ∀ i : Fin I.speeds.length,
        ((Finset.univ.filter (fun j ↦ φ j = i)).card : ℝ) * (I.jobSize : ℝ) /
          (I.speeds[i] : ℝ) ≤ (I.boundNum : ℝ) / (I.boundDen : ℝ)}

lemma uniformIdenticalMakespanLanguage_def : uniformIdenticalMakespanLanguage =
    {I : UniformIdenticalMakespanInstance |
      I.speeds ≠ [] ∧ (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.jobSize ∧ 0 < I.boundDen ∧
        ∃ φ : Fin I.numJobs → Fin I.speeds.length, ∀ i : Fin I.speeds.length,
          ((Finset.univ.filter (fun j ↦ φ j = i)).card : ℝ) * (I.jobSize : ℝ) /
            (I.speeds[i] : ℝ) ≤ (I.boundNum : ℝ) / (I.boundDen : ℝ)} := by rfl

@[simp, grind =] lemma mem_uniformIdenticalMakespanLanguage_iff
    (I : UniformIdenticalMakespanInstance) : I ∈ uniformIdenticalMakespanLanguage ↔
      I.speeds ≠ [] ∧ (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.jobSize ∧ 0 < I.boundDen ∧
        ∃ φ : Fin I.numJobs → Fin I.speeds.length, ∀ i : Fin I.speeds.length,
          ((Finset.univ.filter (fun j ↦ φ j = i)).card : ℝ) * (I.jobSize : ℝ) /
            (I.speeds[i] : ℝ) ≤ (I.boundNum : ℝ) / (I.boundDen : ℝ) := by rfl

/-- Equivalence between `uniformIdenticalMakespanLanguage` and `optimalUniformMakespan ≤ B`. -/
theorem mem_uniformIdenticalMakespanLanguage_iff_optimalUniformMakespan_le
    (I : UniformIdenticalMakespanInstance) : I ∈ uniformIdenticalMakespanLanguage ↔
      ∃ hsp : I.speeds ≠ [],
        let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
        (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.jobSize ∧ 0 < I.boundDen ∧
          optimalUniformMakespan (fun i : Fin I.speeds.length ↦ (I.speeds[i] : ℝ))
            (fun _ : Fin I.numJobs ↦ (I.jobSize : ℝ)) ≤ (I.boundNum : ℝ) / (I.boundDen : ℝ) := by
  rw [mem_uniformIdenticalMakespanLanguage_iff]; constructor
  · rintro ⟨hsp, hv, hj, hd, φ, hφ⟩
    let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
    refine ⟨hsp, hv, hj, hd, (optimalUniformMakespan_le_iff _ _ _).mpr ⟨φ, ?_⟩⟩
    rw [uniformMakespan_le_iff]
    intro i; rw [uniformMachineLoad_eq_filter, Finset.sum_const, nsmul_eq_mul]; exact hφ i
  · rintro ⟨hsp, hv, hj, hd, hopt⟩
    let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
    obtain ⟨φ, hφ⟩ := (optimalUniformMakespan_le_iff _ _ _).mp hopt
    refine ⟨hsp, hv, hj, hd, φ, fun i ↦ ?_⟩
    have hi := (uniformMakespan_le_iff _ _ _ _).mp hφ i
    rwa [uniformMachineLoad_eq_filter, Finset.sum_const, nsmul_eq_mul] at hi

private lemma nat_floor_cast_div (a b : ℕ) : ⌊(a : ℝ) / (b : ℝ)⌋₊ = a / b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · have hb : 0 < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
    refine le_antisymm ?_ ?_
    · have hle : (⌊(a : ℝ) / (b : ℝ)⌋₊ : ℝ) * (b : ℝ) ≤ (a : ℝ) :=
        (le_div_iff₀ hb).mp (Nat.floor_le (by positivity))
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb0)).mpr
        ((Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_mul]; exact hle))
    · refine (Nat.le_floor_iff (by positivity)).mpr ?_
      rw [le_div_iff₀ hb]; exact_mod_cast Nat.div_mul_le_self a b

private lemma sum_fin_getElem {M : Type*} [AddCommMonoid M] (xs : List ℕ) (f : ℕ → M) :
    (∑ i : Fin xs.length, f xs[i]) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs _ =>
    change (∑ i : Fin (xs.length + 1), f (x :: xs)[i]) = (f x :: xs.map f).sum
    rw [Fin.sum_univ_succ, List.sum_cons]; simp

/-- Discrete integer capacity-sum characterization of `uniformIdenticalMakespanLanguage`:
reduces to `I.numJobs ≤ ∑_{v ∈ I.speeds} (I.boundNum * v) / (I.boundDen * I.jobSize)`. -/
theorem mem_uniformIdenticalMakespanLanguage_iff_capacity_sum
    (I : UniformIdenticalMakespanInstance) :
    I ∈ uniformIdenticalMakespanLanguage ↔
      I.speeds ≠ [] ∧ (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.jobSize ∧ 0 < I.boundDen ∧
        I.numJobs ≤
          (I.speeds.map fun v ↦ (I.boundNum * v) / (I.boundDen * I.jobSize)).sum := by
  rw [mem_uniformIdenticalMakespanLanguage_iff_optimalUniformMakespan_le]
  have hsum_eq :
      (∑ i : Fin I.speeds.length,
        ⌊((I.boundNum : ℝ) / (I.boundDen : ℝ)) * (I.speeds[i] : ℝ) / (I.jobSize : ℝ)⌋₊) =
        (I.speeds.map fun v ↦ (I.boundNum * v) / (I.boundDen * I.jobSize)).sum := by
    rw [← sum_fin_getElem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrew : ((I.boundNum : ℝ) / (I.boundDen : ℝ)) * (I.speeds[i] : ℝ) / (I.jobSize : ℝ) =
        ((I.boundNum * I.speeds[i] : ℕ) : ℝ) / ((I.boundDen * I.jobSize : ℕ) : ℝ) := by
      push_cast; ring
    rw [hrew, nat_floor_cast_div]
  constructor
  · rintro ⟨hsp, hv, hj, hd, hopt⟩
    let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
    have hv' : ∀ i : Fin I.speeds.length, 0 < (I.speeds[i] : ℝ) :=
      fun i ↦ Nat.cast_pos.mpr (hv _ (List.getElem_mem _))
    rw [optimalUniformMakespan_const_proc_le_iff hv' (Nat.cast_pos.mpr hj) (by positivity),
      Fintype.card_fin, hsum_eq] at hopt
    exact ⟨hsp, hv, hj, hd, hopt⟩
  · rintro ⟨hsp, hv, hj, hd, hcap⟩
    let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
    have hv' : ∀ i : Fin I.speeds.length, 0 < (I.speeds[i] : ℝ) :=
      fun i ↦ Nat.cast_pos.mpr (hv _ (List.getElem_mem _))
    refine ⟨hsp, hv, hj, hd,
      (optimalUniformMakespan_const_proc_le_iff hv' (Nat.cast_pos.mpr hj) (by positivity)).mpr ?_⟩
    rwa [Fintype.card_fin, hsum_eq]

private def identCapBits (L : List Bool) (r : ℕ) : List Bool :=
  binDiv (binMul (dBits L 2) (dBits L (r + 4))) (binMul (dBits L 3) (dBits L 1))

private def decideUniformIdenticalWord (L : List Bool) : Bool :=
  decide (5 ≤ numItems L) &&
    (List.range (numItems L - 4)).all (fun r ↦ binLe [true] (dBits L (r + 4))) &&
    binLe [true] (dBits L 1) &&
    binLe [true] (dBits L 3) &&
    binLe (dBits L 0) (binSumLt (fun w ↦ numItems w - 4) (fun q ↦ identCapBits q.1 q.2) L)

private lemma decideUniformIdenticalWord_spec (I : UniformIdenticalMakespanInstance) :
    I ∈ uniformIdenticalMakespanLanguage ↔
      decideUniformIdenticalWord (encodeUniformIdenticalMakespan I) = true := by
  let L := encodeUniformIdenticalMakespan I
  let items := I.numJobs :: I.jobSize :: I.boundNum :: I.boundDen :: I.speeds
  have hm : numItems L = I.speeds.length + 4 := by
    dsimp only [L, encodeUniformIdenticalMakespan]; rw [numItems_encodeBinaryNatList]; simp
  have hd0 : binVal (dBits L 0) = I.numJobs := dBits_encodeBinaryNatList items 0
  have hd1 : binVal (dBits L 1) = I.jobSize := dBits_encodeBinaryNatList items 1
  have hd2 : binVal (dBits L 2) = I.boundNum := dBits_encodeBinaryNatList items 2
  have hd3 : binVal (dBits L 3) = I.boundDen := dBits_encodeBinaryNatList items 3
  have hdr : ∀ r, binVal (dBits L (r + 4)) = I.speeds.getD r 0 :=
    fun r ↦ dBits_encodeBinaryNatList items (r + 4)
  have hsum : binVal (binSumLt (fun w ↦ numItems w - 4) (fun q ↦ identCapBits q.1 q.2) L) =
      (I.speeds.map fun v ↦ (I.boundNum * v) / (I.boundDen * I.jobSize)).sum := by
    rw [binVal_binSumLt, hm, show I.speeds.length + 4 - 4 = I.speeds.length by omega]
    simp only [identCapBits, binVal_binDiv, binVal_binMul, hd1, hd2, hd3, hdr]
    congr 1
    refine List.ext_getElem (by simp) fun r hr1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at hr1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hr1]; rfl
  have hall : ((List.range I.speeds.length).all (fun r ↦ binLe [true] (dBits L (r + 4))) =
      true) ↔ ∀ v ∈ I.speeds, 0 < v := by
    simp only [List.all_eq_true, List.mem_range, binLe_eq_decide, hdr, decide_eq_true_eq,
      show binVal [true] = 1 by simp]
    refine ⟨fun h v hv ↦ ?_, fun h r hr ↦ ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
      have hget : I.speeds.getD r 0 = I.speeds[r] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
      have := h r hr; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      exact h _ (List.getElem_mem hr)
  rw [mem_uniformIdenticalMakespanLanguage_iff_capacity_sum]
  dsimp only [decideUniformIdenticalWord]
  change _ ↔ (decide (5 ≤ numItems L) &&
    (List.range (numItems L - 4)).all (fun r ↦ binLe [true] (dBits L (r + 4))) &&
    binLe [true] (dBits L 1) && binLe [true] (dBits L 3) &&
    binLe (dBits L 0)
      (binSumLt (fun w ↦ numItems w - 4) (fun q ↦ identCapBits q.1 q.2) L)) = true
  rw [hm, show I.speeds.length + 4 - 4 = I.speeds.length by omega]
  simp only [Bool.and_eq_true]
  rw [hall]
  simp only [binLe_eq_decide, hd0, hd1, hd3, hsum, decide_eq_true_eq,
    show binVal [true] = 1 by simp, ← List.length_pos_iff_ne_nil]
  constructor
  · rintro ⟨hsp, hv, hj, hd, hc⟩; exact ⟨⟨⟨⟨by omega, hv⟩, by omega⟩, by omega⟩, hc⟩
  · rintro ⟨⟨⟨⟨hsp, hv⟩, hj⟩, hd⟩, hc⟩; exact ⟨by omega, hv, by omega, by omega, hc⟩

/-- Identical-job uniform parallel-machine makespan ($Q \mid p_j = p \mid C_{\max}$) belongs to
deterministic polynomial time `InP encodeUniformIdenticalMakespan`. -/
theorem inP_uniformIdenticalMakespanLanguage :
    InP encodeUniformIdenticalMakespan uniformIdenticalMakespanLanguage := by
  let enc1 := encodeProdList idB unaryUnit
  have hdAt : ∀ k : ℕ, ComputableInPolyTime idB idB (fun L ↦ dBits L k) :=
    fun k ↦ ((computableInPolyTime_id idB).prodMk (pconst k)).comp pdBits
  have hdShift : ComputableInPolyTime enc1 idB (fun q ↦ dBits q.1 (q.2 + 4)) :=
    (pfst.prodMk (padd psnd (pconst 4))).comp pdBits
  have hcap : ComputableInPolyTime enc1 idB (fun q ↦ identCapBits q.1 q.2) :=
    pbinDiv (pbinMul (pfst.comp (hdAt 2)) hdShift)
      (pbinMul (pfst.comp (hdAt 3)) (pfst.comp (hdAt 1)))
  have hm4 : ComputableInPolyTime idB unaryUnit (fun L ↦ numItems L - 4) :=
    psub pnumItems (pconst 4)
  have hword : ComputableInPolyTime idB encodeBool decideUniformIdenticalWord :=
    (((((ple (pconst 5) pnumItems).and (hm4.forall_lt (pbinLe (pconst [true]) hdShift))).and
      (pbinLe (pconst [true]) (hdAt 1))).and (pbinLe (pconst [true]) (hdAt 3))).and
      (pbinLe (hdAt 0) (pbinSumLt hm4 hcap))).of_eq fun _ ↦ rfl
  have hea : ComputableInPolyTime encodeUniformIdenticalMakespan idB
      encodeUniformIdenticalMakespan :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  exact inP_iff.mpr ⟨fun I ↦ decideUniformIdenticalWord (encodeUniformIdenticalMakespan I),
    decideUniformIdenticalWord_spec, hea.comp hword⟩

/-- Tractability barrier: if `uniformIdenticalMakespanLanguage` were $\mathrm{NP}$-hard under
`encodeUniformIdenticalMakespan`, then $\mathrm{P}$ and $\mathrm{NP}$ would coincide over
`UniformIdenticalMakespanInstance`. -/
theorem inP_eq_inNP_of_isNPHard_uniformIdenticalMakespan
    (hhard : IsNPHard encodeUniformIdenticalMakespan uniformIdenticalMakespanLanguage) :
    {S : Set UniformIdenticalMakespanInstance | InP encodeUniformIdenticalMakespan S} =
      {S : Set UniformIdenticalMakespanInstance | InNP encodeUniformIdenticalMakespan S} :=
  (isNPComplete_iff.mpr ⟨inP_uniformIdenticalMakespanLanguage.inNP, hhard⟩).inP_iff_eq.mp
    inP_uniformIdenticalMakespanLanguage

end IdenticalJobMakespan

/-! ### Unconditional $\mathrm{NP}$-Completeness of $P_2 \mid \mid C_{\max}$ and
$Q \mid \mid C_{\max}$ -/

section HeterogeneousMakespan

/-- Decision instance for heterogeneous uniform parallel-machine makespan scheduling
($Q \mid \mid C_{\max}$), specifying machine speeds `speeds`, job processing requirements `jobs`,
and target rational makespan bound `boundNum / boundDen`. -/
@[ext]
structure UniformMakespanInstance where
  /-- Speeds of the uniform parallel machines. -/
  speeds : List ℕ
  /-- Processing requirements of the jobs. -/
  jobs : List ℕ
  /-- Numerator of the target makespan bound. -/
  boundNum : ℕ
  /-- Denominator of the target makespan bound. -/
  boundDen : ℕ
  deriving DecidableEq, Repr

/-- Injective binary list encoding of `UniformMakespanInstance` via `encodeBinaryNatList` on
`I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs)`. -/
def encodeUniformMakespan (I : UniformMakespanInstance) : List Bool :=
  encodeBinaryNatList (I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs))

lemma encodeUniformMakespan_def :
    encodeUniformMakespan = fun I ↦
      encodeBinaryNatList (I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs)) :=
  by rfl

@[simp, grind =] lemma encodeUniformMakespan_apply (I : UniformMakespanInstance) :
    encodeUniformMakespan I =
      encodeBinaryNatList (I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs)) :=
  by rfl

/-- `encodeUniformMakespan` is injective on `UniformMakespanInstance`. -/
theorem encodeUniformMakespan_injective : Function.Injective encodeUniformMakespan := by
  intro I₁ I₂ h
  have hinj := encodeBinaryNatList_injective h
  simp only [List.cons.injEq] at hinj
  obtain ⟨hsp, hjb⟩ := List.append_inj hinj.2.2.2 hinj.1
  exact UniformMakespanInstance.ext hsp hjb hinj.2.1 hinj.2.2.1

/-- Decision language for heterogeneous uniform parallel-machine makespan scheduling
($Q \mid \mid C_{\max}$): nonempty positive speeds, positive threshold denominator, and existence
of a job-to-machine assignment with maximum machine load at most `boundNum / boundDen`. -/
def uniformMakespanLanguage : Set UniformMakespanInstance :=
  {I : UniformMakespanInstance |
    I.speeds ≠ [] ∧ (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.boundDen ∧
      ∃ φ : Fin I.jobs.length → Fin I.speeds.length,
        ∀ i : Fin I.speeds.length,
          (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), (I.jobs[j] : ℝ)) / (I.speeds[i] : ℝ) ≤
            (I.boundNum : ℝ) / (I.boundDen : ℝ)}

lemma uniformMakespanLanguage_def :
    uniformMakespanLanguage =
      {I : UniformMakespanInstance |
        I.speeds ≠ [] ∧ (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.boundDen ∧
          ∃ φ : Fin I.jobs.length → Fin I.speeds.length,
            ∀ i : Fin I.speeds.length,
              (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), (I.jobs[j] : ℝ)) / (I.speeds[i] : ℝ) ≤
                (I.boundNum : ℝ) / (I.boundDen : ℝ)} := by rfl

@[simp, grind =] lemma mem_uniformMakespanLanguage_iff (I : UniformMakespanInstance) :
    I ∈ uniformMakespanLanguage ↔
      I.speeds ≠ [] ∧ (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.boundDen ∧
        ∃ φ : Fin I.jobs.length → Fin I.speeds.length,
          ∀ i : Fin I.speeds.length,
            (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), (I.jobs[j] : ℝ)) / (I.speeds[i] : ℝ) ≤
              (I.boundNum : ℝ) / (I.boundDen : ℝ) := by rfl

/-- Decision sublanguage for two identical unit-speed machines ($P_2 \mid \mid C_{\max}$),
restricting `uniformMakespanLanguage` to `I.speeds = [1, 1]`. -/
def twoIdenticalMakespanLanguage : Set UniformMakespanInstance :=
  {I : UniformMakespanInstance | I.speeds = [1, 1] ∧ I ∈ uniformMakespanLanguage}

lemma twoIdenticalMakespanLanguage_def :
    twoIdenticalMakespanLanguage =
      {I : UniformMakespanInstance | I.speeds = [1, 1] ∧ I ∈ uniformMakespanLanguage} := by rfl

@[simp, grind =] lemma mem_twoIdenticalMakespanLanguage_iff (I : UniformMakespanInstance) :
    I ∈ twoIdenticalMakespanLanguage ↔ I.speeds = [1, 1] ∧ I ∈ uniformMakespanLanguage := by rfl

/-- Equivalence between membership in `uniformMakespanLanguage` and the continuous
optimal-makespan inequality `optimalUniformMakespan ≤ boundNum / boundDen`. -/
theorem mem_uniformMakespanLanguage_iff_optimalUniformMakespan_le (I : UniformMakespanInstance) :
    I ∈ uniformMakespanLanguage ↔
      ∃ hsp : I.speeds ≠ [],
        let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
        (∀ v ∈ I.speeds, 0 < v) ∧ 0 < I.boundDen ∧
          optimalUniformMakespan (fun i : Fin I.speeds.length ↦ (I.speeds[i] : ℝ))
            (fun j : Fin I.jobs.length ↦ (I.jobs[j] : ℝ)) ≤
            (I.boundNum : ℝ) / (I.boundDen : ℝ) := by
  rw [mem_uniformMakespanLanguage_iff]
  constructor
  · rintro ⟨hsp, hv, hd, φ, hφ⟩
    let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
    refine ⟨hsp, hv, hd, (optimalUniformMakespan_le_iff _ _ _).mpr ⟨φ, ?_⟩⟩
    rw [uniformMakespan_le_iff]; intro i; rw [uniformMachineLoad_eq_filter]; exact hφ i
  · rintro ⟨hsp, hv, hd, hopt⟩
    let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
    obtain ⟨φ, hφ⟩ := (optimalUniformMakespan_le_iff _ _ _).mp hopt
    refine ⟨hsp, hv, hd, φ, fun i ↦ ?_⟩
    have hi := (uniformMakespan_le_iff _ _ _ _).mp hφ i
    rwa [uniformMachineLoad_eq_filter] at hi

/-- Karp reduction mapping a binary `Partition` instance `ds : List ℕ` to a two-unit-speed-machine
makespan instance `⟨[1, 1], ds, ds.sum / 2, 1⟩` when `ds.sum` is even and to the canonical
infeasible two-machine instance `⟨[1, 1], [1], 0, 1⟩` when `ds.sum` is odd. -/
def partitionToUniformMakespan (ds : List ℕ) : UniformMakespanInstance :=
  if ds.sum % 2 = 0 then ⟨[1, 1], ds, ds.sum / 2, 1⟩ else ⟨[1, 1], [1], 0, 1⟩

lemma partitionToUniformMakespan_def (ds : List ℕ) :
    partitionToUniformMakespan ds =
      if ds.sum % 2 = 0 then ⟨[1, 1], ds, ds.sum / 2, 1⟩ else ⟨[1, 1], [1], 0, 1⟩ := by rfl

@[simp, grind =] theorem speeds_partitionToUniformMakespan (ds : List ℕ) :
    (partitionToUniformMakespan ds).speeds = [1, 1] := by
  rw [partitionToUniformMakespan_def]; split_ifs <;> rfl

private lemma sum_fin_cast_real (ds : List ℕ) :
    (∑ j : Fin ds.length, (ds[j] : ℝ)) = (ds.sum : ℝ) := by
  rw [sum_fin_getElem]
  induction ds with
  | nil => simp
  | cons d ds ih => rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih]

private lemma not_mem_uniformMakespan_of_total_work_gt (I : UniformMakespanInstance)
    (hlt : I.boundNum * I.speeds.sum < I.jobs.sum * I.boundDen) :
    I ∉ uniformMakespanLanguage := by
  rw [mem_uniformMakespanLanguage_iff_optimalUniformMakespan_le]
  rintro ⟨hsp, hv, hd, hopt⟩
  let _ : Nonempty (Fin I.speeds.length) := ⟨⟨0, List.length_pos_of_ne_nil hsp⟩⟩
  have hv' : ∀ i : Fin I.speeds.length, 0 < (I.speeds[i] : ℝ) :=
    fun i ↦ Nat.cast_pos.mpr (hv _ (List.getElem_mem _))
  have hlb := sum_div_sum_le_optimalUniformMakespan hv'
    (fun j : Fin I.jobs.length ↦ (I.jobs[j] : ℝ))
  rw [sum_fin_cast_real, sum_fin_cast_real] at hlb
  have hsum_v : 0 < (I.speeds.sum : ℝ) := by
    rw [← sum_fin_cast_real]
    exact Finset.sum_pos (fun i _ ↦ hv' i) Finset.univ_nonempty
  have hd_pos : 0 < (I.boundDen : ℝ) := Nat.cast_pos.mpr hd
  have hle := hlb.trans hopt
  rw [div_le_div_iff₀ hsum_v hd_pos] at hle
  have hlt' : (I.boundNum : ℝ) * (I.speeds.sum : ℝ) < (I.jobs.sum : ℝ) * (I.boundDen : ℝ) := by
    exact_mod_cast hlt
  linarith

/-- Membership preservation of `partitionToUniformMakespan` for `uniformMakespanLanguage`. -/
theorem partitionToUniformMakespan_mem_uniform_iff (ds : List ℕ) :
    partitionToUniformMakespan ds ∈ uniformMakespanLanguage ↔ ds ∈ partitionLanguage := by
  rw [partitionToUniformMakespan_def]
  split_ifs with hev
  · rw [mem_uniformMakespanLanguage_iff_optimalUniformMakespan_le,
      mem_partitionLanguage_iff_twoWayPartitionVal_eq_half_sum]
    have hsp : ([1, 1] : List ℕ) ≠ [] := by decide
    have hv : ∀ v ∈ ([1, 1] : List ℕ), 0 < v := by decide
    have hv_eq : (fun i : Fin ([1, 1] : List ℕ).length ↦ (([1, 1] : List ℕ)[i] : ℝ)) =
        fun _ : Fin 2 ↦ (1 : ℝ) := by ext i; fin_cases i <;> simp
    have hbound : ((ds.sum / 2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) =
        (∑ j : Fin ds.length, (ds[j] : ℝ)) / 2 := by
      rw [sum_fin_cast_real, Nat.cast_one, div_one]
      have h2r : (2 : ℝ) * ((ds.sum / 2 : ℕ) : ℝ) = (ds.sum : ℝ) := by
        exact_mod_cast (show 2 * (ds.sum / 2) = ds.sum by omega)
      linarith
    constructor
    · rintro ⟨_, _, _, hopt⟩
      change optimalUniformMakespan
        (fun i : Fin ([1, 1] : List ℕ).length ↦ (([1, 1] : List ℕ)[i] : ℝ))
        (fun j : Fin ds.length ↦ (ds[j] : ℝ)) ≤ _ at hopt
      rwa [hv_eq, hbound, optimalUniformMakespan_two_unit_le_half_sum_iff] at hopt
    · intro hpart
      refine ⟨hsp, hv, Nat.zero_lt_one, ?_⟩
      change optimalUniformMakespan
        (fun i : Fin ([1, 1] : List ℕ).length ↦ (([1, 1] : List ℕ)[i] : ℝ))
        (fun j : Fin ds.length ↦ (ds[j] : ℝ)) ≤ _
      rwa [hv_eq, hbound, optimalUniformMakespan_two_unit_le_half_sum_iff]
  · refine ⟨fun h ↦ False.elim (not_mem_uniformMakespan_of_total_work_gt _ (by decide) h),
      fun hmem ↦ ?_⟩
    obtain ⟨mask, hlen, heq⟩ := (mem_partitionLanguage_iff ds).mp hmem
    have hsum := maskedSum_true_add_false ds mask hlen
    omega

/-- Exact membership preservation of `partitionToUniformMakespan` for
`twoIdenticalMakespanLanguage`. -/
theorem partitionToUniformMakespan_mem_twoIdentical_iff (ds : List ℕ) :
    partitionToUniformMakespan ds ∈ twoIdenticalMakespanLanguage ↔ ds ∈ partitionLanguage := by
  rw [mem_twoIdenticalMakespanLanguage_iff, speeds_partitionToUniformMakespan,
    partitionToUniformMakespan_mem_uniform_iff]; simp

private def encItemBits (bs : List Bool) : List Bool :=
  (List.range bs.length).flatMap (fun k ↦ [true, bs.getD k false]) ++ [false, false]

private lemma encItemBits_eq (bs : List Bool) :
    encItemBits bs = bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  dsimp only [encItemBits]; congr 1
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.getD_cons_zero, List.flatMap_cons, ← ih]
    exact congrArg ([true, b] ++ ·) (List.flatMap_congr fun k _ ↦ by rw [List.getD_cons_succ])

private lemma encodeBinaryNatList_append (xs ys : List ℕ) :
    encodeBinaryNatList (xs ++ ys) = encodeBinaryNatList xs ++ encodeBinaryNatList ys := by
  rw [encodeBinaryNatList_def, encodeBinaryNatList_def, encodeBinaryNatList_def,
    List.flatMap_append]

/-- `partitionToUniformMakespan` is computable in deterministic polynomial time from
`encodeBinaryNatList` to `encodeUniformMakespan`. -/
theorem computableInPolyTime_partitionToUniformMakespan :
    ComputableInPolyTime encodeBinaryNatList encodeUniformMakespan
      partitionToUniformMakespan := by
  have hsBits : ComputableInPolyTime idB idB
      (fun L ↦ binSumLt numItems (fun q ↦ dBits q.1 q.2) L) := pbinSumLt pnumItems pdBits
  have heven : ComputableInPolyTime idB encodeBool
      (fun L ↦ !((binSumLt numItems (fun q ↦ dBits q.1 q.2) L).headD false)) :=
    (hsBits.comp computableInPolyTime_list_headD).not
  have hbTrim : ComputableInPolyTime idB idB
      (fun L ↦ binTrim (binSumLt numItems (fun q ↦ dBits q.1 q.2) L).tail) :=
    (hsBits.comp computableInPolyTime_list_tail).comp computableInPolyTime_binTrim
  have hencItem : ComputableInPolyTime idB idB encItemBits :=
    (pappend ((computableInPolyTime_length idB).build_flatMap_bool
      (pcons (pconst true) (pcons (pgetD pfst psnd) (pconst []))))
      (pconst [false, false])).of_eq fun _ ↦ rfl
  have hevenBranch := pappend (pappend (pappend (pconst (encodeBinaryNatList [2]))
      (hbTrim.comp hencItem)) (pconst (encodeBinaryNatList [1, 1, 1])))
      (computableInPolyTime_id idB)
  refine (ComputableInPolyTime.ite heven hevenBranch
    (pconst (encodeUniformMakespan ⟨[1, 1], [1], 0, 1⟩))).reencode fun ds ↦ ?_
  let L := encodeBinaryNatList ds
  have hsval : binVal (binSumLt numItems (fun q ↦ dBits q.1 q.2) L) = ds.sum := by
    rw [binVal_binSumLt, numItems_encodeBinaryNatList]; simp only [L, dBits_encodeBinaryNatList]
    congr 1; refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
    simp only [List.length_map, List.length_range] at hk1
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk1]; rfl
  have hhead : (!((binSumLt numItems (fun q ↦ dBits q.1 q.2) L).headD false)) =
      decide (ds.sum % 2 = 0) := by
    rw [headD_eq_decide_mod_two, hsval]; by_cases hm : ds.sum % 2 = 0 <;> simp [hm]; omega
  rw [partitionToUniformMakespan_def]
  change encodeUniformMakespan (if ds.sum % 2 = 0 then ⟨[1, 1], ds, ds.sum / 2, 1⟩
      else ⟨[1, 1], [1], 0, 1⟩) =
    if (!((binSumLt numItems (fun q ↦ dBits q.1 q.2) L).headD false)) = true then
      encodeBinaryNatList [2] ++
        encItemBits (binTrim (binSumLt numItems (fun q ↦ dBits q.1 q.2) L).tail) ++
        encodeBinaryNatList [1, 1, 1] ++ L
    else encodeUniformMakespan ⟨[1, 1], [1], 0, 1⟩
  rw [hhead]
  by_cases hev : ds.sum % 2 = 0
  · simp only [hev, decide_true, ↓reduceIte, encodeUniformMakespan_apply]
    rw [binTrim_eq_encodeBinaryNat, binVal_tail, hsval, encItemBits_eq]
    have h1 : (encodeBinaryNat (ds.sum / 2)).flatMap (fun b ↦ [true, b]) ++ [false, false] =
        encodeBinaryNatList [ds.sum / 2] := by
      rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil]
    rw [h1, ← encodeBinaryNatList_append, ← encodeBinaryNatList_append,
      ← encodeBinaryNatList_append]; rfl
  · simp [hev]

/-! ### Polynomial-Time Certificate Verification (`InNP`) -/

private def unaryMinVal (bound : ℕ) (bs : List Bool) : ℕ :=
  ((List.range bound).filter fun r ↦ binLe (binOfUnary (r + 1)) bs).length

private lemma unaryMinVal_eq (bound : ℕ) (bs : List Bool) :
    unaryMinVal bound bs = min bound (binVal bs) := by
  dsimp only [unaryMinVal]; induction bound with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_singleton,
      binLe_eq_decide, binVal_binOfUnary]
    by_cases hle : k + 1 ≤ binVal bs <;> simp [hle] <;> omega

private def mWord (L : List Bool) : ℕ := unaryMinVal (numItems L) (dBits L 0)

private def nWord (L : List Bool) : ℕ := numItems L - 3 - mWord L

private def machineJobSumBits (L w : List Bool) (i : ℕ) : List Bool :=
  binSumLt (fun p : (List Bool × List Bool) × ℕ ↦ nWord p.1.1)
    (fun r ↦ if binEq (dBits r.1.1.2 r.2) (binOfUnary r.1.2) then
      dBits r.1.1.1 (mWord r.1.1.1 + r.2 + 3) else []) ((L, w), i)

private def verifyUniformMakespanWord (L w : List Bool) : Bool :=
  decide (1 ≤ mWord L) &&
    (List.range (mWord L)).all (fun i ↦ binLe [true] (dBits L (i + 3))) &&
    binLe [true] (dBits L 2) &&
    (List.range (nWord L)).all (fun j ↦ !(binLe (binOfUnary (mWord L)) (dBits w j))) &&
    (List.range (mWord L)).all (fun i ↦
      binLe (binMul (machineJobSumBits L w i) (dBits L 2))
        (binMul (dBits L 1) (dBits L (i + 3))))

private lemma verifyUniformMakespanWord_eq_true_iff (L w : List Bool) :
    verifyUniformMakespanWord L w = true ↔
      1 ≤ mWord L ∧ (∀ i < mWord L, 1 ≤ binVal (dBits L (i + 3))) ∧
        1 ≤ binVal (dBits L 2) ∧ (∀ j < nWord L, binVal (dBits w j) < mWord L) ∧
        ∀ i < mWord L, binVal (machineJobSumBits L w i) * binVal (dBits L 2) ≤
          binVal (dBits L 1) * binVal (dBits L (i + 3)) := by
  dsimp only [verifyUniformMakespanWord]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    binLe_eq_decide, binVal_binOfUnary, binVal_binMul, show binVal [true] = 1 by simp,
    decide_eq_true_eq, decide_eq_false_iff_not, not_le]; tauto

private lemma mWord_nWord_encode (I : UniformMakespanInstance) :
    mWord (encodeUniformMakespan I) = I.speeds.length ∧
      nWord (encodeUniformMakespan I) = I.jobs.length := by
  dsimp only [mWord, nWord, encodeUniformMakespan]
  let items := I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs)
  have hm_items : numItems (encodeBinaryNatList items) = 3 + I.speeds.length + I.jobs.length := by
    rw [numItems_encodeBinaryNatList]; simp [items]; omega
  rw [unaryMinVal_eq, hm_items, show binVal (dBits (encodeBinaryNatList items) 0) =
    I.speeds.length from dBits_encodeBinaryNatList items 0]; exact ⟨by omega, by omega⟩

private lemma length_encodeBinaryNatList_lt_bound (xs : List ℕ) (M : ℕ) (hM : ∀ x ∈ xs, x < M) :
    (encodeBinaryNatList xs).length ≤ xs.length * (2 * M + 2) := by
  have hfm (bs : List Bool) : (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    have hxM : x < M := hM x List.mem_cons_self
    have hlenx : (encodeBinaryNat x).length ≤ M := by
      have := length_encodeBinaryNat_le x; have := Nat.log_le_self 2 x; omega
    have hih := ih fun y hy ↦ hM y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons]
    calc 2 * (encodeBinaryNat x).length + 2 + (encodeBinaryNatList xs).length
        ≤ (2 * M + 2) + xs.length * (2 * M + 2) := by omega
      _ = (xs.length + 1) * (2 * M + 2) := by ring

private lemma list_range_map_sum_eq_sum_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Fin.sum_univ_castSucc]; rfl

private lemma verifyUniformMakespanWord_spec (I : UniformMakespanInstance) :
    let q : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X
    I ∈ uniformMakespanLanguage ↔
      ∃ w : List Bool, w.length ≤ q.eval (encodeUniformMakespan I).length ∧
        verifyUniformMakespanWord (encodeUniformMakespan I) w = true := by
  intro q
  let L := encodeUniformMakespan I
  let items := I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs)
  obtain ⟨hmW, hnW⟩ := mWord_nWord_encode I
  have hd1 : binVal (dBits L 1) = I.boundNum := dBits_encodeBinaryNatList items 1
  have hd2 : binVal (dBits L 2) = I.boundDen := dBits_encodeBinaryNatList items 2
  have hspd : ∀ i (hi : i < I.speeds.length), binVal (dBits L (i + 3)) = I.speeds[i] := by
    intro i hi
    rw [show binVal (dBits L (i + 3)) = items.getD (i + 3) 0 from
      dBits_encodeBinaryNatList items (i + 3)]; dsimp only [items]
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]; rfl
  have hjob : ∀ j (hj : j < I.jobs.length),
      binVal (dBits L (I.speeds.length + j + 3)) = I.jobs[j] := by
    intro j hj
    rw [show binVal (dBits L (I.speeds.length + j + 3)) = items.getD (I.speeds.length + j + 3) 0
      from dBits_encodeBinaryNatList items (I.speeds.length + j + 3)]; dsimp only [items]
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega),
      show I.speeds.length + j - I.speeds.length = j by omega, List.getElem?_eq_getElem hj]; rfl
  have hmsum : ∀ (w : List Bool) (i : ℕ), binVal (machineJobSumBits L w i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin I.jobs.length ↦ binVal (dBits w j.val) = i),
        I.jobs[j] := by
    intro w i; dsimp only [machineJobSumBits]; rw [binVal_binSumLt]; dsimp only
    rw [hmW, hnW, list_range_map_sum_eq_sum_fin, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases heq : binVal (dBits w j.val) = i <;> simp [heq, hjob j.val j.isLt]
  rw [mem_uniformMakespanLanguage_iff]; constructor
  · rintro ⟨hsp, hv, hd, φ, hφ⟩
    let codes : List ℕ := List.ofFn fun j : Fin I.jobs.length ↦ (φ j).val
    let w : List Bool := encodeBinaryNatList codes
    refine ⟨w, ?_, ?_⟩
    · have hwlen : w.length ≤ I.jobs.length * (2 * I.speeds.length + 2) := by
        simpa [w, codes] using
          length_encodeBinaryNatList_lt_bound codes I.speeds.length fun c hc ↦
            let ⟨j, hj⟩ := List.mem_ofFn.mp hc; hj ▸ (φ j).isLt
      have hN : I.speeds.length + I.jobs.length + 3 ≤ L.length := by
        simpa [L, items, encodeUniformMakespan, add_assoc, add_comm, add_left_comm] using
          length_le_length_encodeBinaryNatList items
      have hprod : I.jobs.length * (2 * I.speeds.length + 2) ≤ L.length * (2 * L.length + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      change w.length ≤ 2 * L.length ^ 2 + 2 * L.length
      have hring : L.length * (2 * L.length + 2) = 2 * L.length ^ 2 + 2 * L.length := by ring
      omega
    · have hw_val : ∀ j : Fin I.jobs.length, binVal (dBits w j.val) = (φ j).val := fun j ↦ by
        have hjc : j.val < codes.length := by simp [codes]
        rw [show binVal (dBits w j.val) = codes.getD j.val 0 from
          dBits_encodeBinaryNatList codes j.val,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc]; simp [codes]
      rw [verifyUniformMakespanWord_eq_true_iff, hmW, hnW, hd1, hd2]
      refine ⟨List.length_pos_of_ne_nil hsp, fun i hi ↦ ?_, hd, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hspd i hi]; exact hv _ (List.getElem_mem hi)
      · rw [hw_val ⟨j, hj⟩]; exact (φ ⟨j, hj⟩).isLt
      · rw [hmsum w i, hspd i hi]
        have hfilt : Finset.univ.filter (fun j : Fin I.jobs.length ↦ binVal (dBits w j.val) = i) =
            Finset.univ.filter (fun j : Fin I.jobs.length ↦ φ j = ⟨i, hi⟩) :=
          Finset.filter_congr fun j _ ↦ by simp [hw_val j, Fin.ext_iff]
        rw [hfilt]; have hi_real := hφ ⟨i, hi⟩; simp only [Fin.getElem_fin] at hi_real
        have hsi_pos : 0 < (I.speeds[i] : ℝ) := Nat.cast_pos.mpr (hv _ (List.getElem_mem hi))
        have hd_pos : 0 < (I.boundDen : ℝ) := Nat.cast_pos.mpr hd
        rw [div_le_div_iff₀ hsi_pos hd_pos] at hi_real; exact_mod_cast hi_real
  · rintro ⟨w, _, hV⟩
    rw [verifyUniformMakespanWord_eq_true_iff, hmW, hnW, hd1, hd2] at hV
    rcases hV with ⟨hm_pos, hv_idx, hd, hlt_w, hload⟩
    have hv : ∀ v ∈ I.speeds, 0 < v := fun v hv_mem ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv_mem
      have := hv_idx i hi; rwa [hspd i hi] at this
    let φ : Fin I.jobs.length → Fin I.speeds.length :=
      fun j ↦ ⟨binVal (dBits w j.val), hlt_w j.val j.isLt⟩
    refine ⟨List.ne_nil_of_length_pos hm_pos, hv, hd, φ, fun i ↦ ?_⟩
    have hi_nat := hload i.val i.isLt
    rw [hmsum w i.val, hspd i.val i.isLt] at hi_nat
    have hfilt : Finset.univ.filter (fun j : Fin I.jobs.length ↦ binVal (dBits w j.val) = i.val) =
        Finset.univ.filter (fun j : Fin I.jobs.length ↦ φ j = i) :=
      Finset.filter_congr fun j _ ↦ by simp [φ, Fin.ext_iff]
    rw [hfilt] at hi_nat
    have hsi_pos : 0 < (I.speeds[i] : ℝ) := Nat.cast_pos.mpr (hv _ (List.getElem_mem i.isLt))
    have hd_pos : 0 < (I.boundDen : ℝ) := Nat.cast_pos.mpr hd
    rw [div_le_div_iff₀ hsi_pos hd_pos]; exact_mod_cast hi_nat

private lemma pmWord : ComputableInPolyTime idB unaryUnit mWord := by
  have hd0 : ComputableInPolyTime idB idB (fun L ↦ dBits L 0) :=
    ((computableInPolyTime_id idB).prodMk (pconst 0)).comp pdBits
  exact (pnumItems.count_lt (pbinLe (pbinOfU (padd psnd (pconst 1))) (pfst.comp hd0))).of_eq
    fun _ ↦ rfl

private lemma pnWord : ComputableInPolyTime idB unaryUnit nWord :=
  psub (psub pnumItems (pconst 3)) pmWord

/-- Heterogeneous uniform parallel-machine makespan ($Q \mid \mid C_{\max}$) belongs to
`InNP encodeUniformMakespan`. -/
theorem inNP_uniformMakespanLanguage : InNP encodeUniformMakespan uniformMakespanLanguage := by
  let pairBB := encodeProdList idB idB
  let enc1 := encodeProdList pairBB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hL : ComputableInPolyTime pairBB idB Prod.fst := pfst
  have hw : ComputableInPolyTime pairBB idB Prod.snd := psnd
  have hm_pair : ComputableInPolyTime pairBB unaryUnit (fun p ↦ mWord p.1) := hL.comp pmWord
  have hn_pair : ComputableInPolyTime pairBB unaryUnit (fun p ↦ nWord p.1) := hL.comp pnWord
  have hdLAt : ∀ k : ℕ, ComputableInPolyTime pairBB idB (fun p ↦ dBits p.1 k) :=
    fun k ↦ (hL.prodMk (pconst k)).comp pdBits
  have hdSpd1 : ComputableInPolyTime enc1 idB (fun q ↦ dBits q.1.1 (q.2 + 3)) :=
    ((pfst.comp hL).prodMk (padd psnd (pconst 3))).comp pdBits
  have hdw1 : ComputableInPolyTime enc1 idB (fun q ↦ dBits q.1.2 q.2) :=
    ((pfst.comp hw).prodMk psnd).comp pdBits
  have hmsum : ComputableInPolyTime enc1 idB (fun q ↦ machineJobSumBits q.1.1 q.1.2 q.2) := by
    have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
    have hpBB : ComputableInPolyTime enc2 pairBB (fun r ↦ r.1.1) := hp1.comp pfst
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1.1) := hpBB.comp hL
    have hw2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1.2) := hpBB.comp hw
    have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
    have hj2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    have hcond := pbinEq ((hw2.prodMk hj2).comp pdBits) (pbinOfU hi2)
    have hjobIdx := padd (padd (hL2.comp pmWord) hj2) (pconst 3)
    exact pbinSumLt (pfst.comp hn_pair)
      (ComputableInPolyTime.ite hcond ((hL2.prodMk hjobIdx).comp pdBits) (pconst []))
  have hV_word : ComputableInPolyTime pairBB encodeBool
      (fun p ↦ verifyUniformMakespanWord p.1 p.2) :=
    (((((ple (pconst 1) hm_pair).and (hm_pair.forall_lt (pbinLe (pconst [true]) hdSpd1))).and
      (pbinLe (pconst [true]) (hdLAt 2))).and
      (hn_pair.forall_lt (pbinLe (pbinOfU (pfst.comp hm_pair)) hdw1).not)).and
      (hm_pair.forall_lt (pbinLe (pbinMul hmsum (pfst.comp (hdLAt 2)))
        (pbinMul (pfst.comp (hdLAt 1)) hdSpd1)))).of_eq fun _ ↦ rfl
  have hea : ComputableInPolyTime encodeUniformMakespan idB encodeUniformMakespan :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  have hV : ComputableInPolyTime (encodeProdList encodeUniformMakespan idB) encodeBool
      (fun p ↦ verifyUniformMakespanWord (encodeUniformMakespan p.1) p.2) :=
    (((pfst (ea := encodeUniformMakespan) (eb := idB)).comp hea).prodMk psnd).comp hV_word
  exact inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X,
    fun p ↦ verifyUniformMakespanWord (encodeUniformMakespan p.1) p.2, hV,
    verifyUniformMakespanWord_spec⟩

/-- Two-identical-machine makespan ($P_2 \mid \mid C_{\max}$) belongs to
`InNP encodeUniformMakespan`. -/
theorem inNP_twoIdenticalMakespanLanguage :
    InNP encodeUniformMakespan twoIdenticalMakespanLanguage := by
  have hspeedsP :
      InP encodeUniformMakespan {I : UniformMakespanInstance | I.speeds = [1, 1]} := by
    have hdAt : ∀ k : ℕ, ComputableInPolyTime idB idB (fun L ↦ dBits L k) :=
      fun k ↦ ((computableInPolyTime_id idB).prodMk (pconst k)).comp pdBits
    have hword := ((peq pmWord (pconst 2)).and (pbinEq (hdAt 3) (pconst [true]))).and
      (pbinEq (hdAt 4) (pconst [true]))
    have hea : ComputableInPolyTime encodeUniformMakespan idB encodeUniformMakespan :=
      (computableInPolyTime_id idB).reencode fun _ ↦ rfl
    refine inP_iff.mpr ⟨fun I ↦ (decide (mWord (encodeUniformMakespan I) = 2) &&
        binEq (dBits (encodeUniformMakespan I) 3) [true] &&
        binEq (dBits (encodeUniformMakespan I) 4) [true]), ?_, hea.comp hword⟩
    intro I
    change I.speeds = [1, 1] ↔ (decide (mWord (encodeUniformMakespan I) = 2) &&
      binEq (dBits (encodeUniformMakespan I) 3) [true] &&
      binEq (dBits (encodeUniformMakespan I) 4) [true]) = true
    rw [(mWord_nWord_encode I).1]
    have hd3 := dBits_encodeBinaryNatList
      (I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs)) 3
    have hd4 := dBits_encodeBinaryNatList
      (I.speeds.length :: I.boundNum :: I.boundDen :: (I.speeds ++ I.jobs)) 4
    rw [encodeUniformMakespan_apply]
    simp only [Bool.and_eq_true, binEq_eq_decide, hd3, hd4, show binVal [true] = 1 by simp,
      decide_eq_true_eq]
    refine ⟨fun h ↦ by rw [h]; simp, ?_⟩
    rintro ⟨⟨hlen, hv0⟩, hv1⟩; rcases hsp : I.speeds with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp_all
  have heq : twoIdenticalMakespanLanguage =
      uniformMakespanLanguage ∩ {I : UniformMakespanInstance | I.speeds = [1, 1]} := by
    ext I; simp [and_comm]
  rw [heq]; exact inNP_uniformMakespanLanguage.inter_inP hspeedsP

/-! ### Karp Reductions, Unconditional $\mathrm{NP}$-Completeness, and Collapse -/

/-- Karp reduction from `partitionLanguage` to `twoIdenticalMakespanLanguage`. -/
theorem polyTimeManyOneReducible_partition_twoIdenticalMakespan :
    PolyTimeManyOneReducible encodeBinaryNatList encodeUniformMakespan
      partitionLanguage twoIdenticalMakespanLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨partitionToUniformMakespan,
    computableInPolyTime_partitionToUniformMakespan,
    fun ds ↦ (partitionToUniformMakespan_mem_twoIdentical_iff ds).symm⟩

/-- Karp reduction from `partitionLanguage` to `uniformMakespanLanguage`. -/
theorem polyTimeManyOneReducible_partition_uniformMakespan :
    PolyTimeManyOneReducible encodeBinaryNatList encodeUniformMakespan
      partitionLanguage uniformMakespanLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨partitionToUniformMakespan,
    computableInPolyTime_partitionToUniformMakespan,
    fun ds ↦ (partitionToUniformMakespan_mem_uniform_iff ds).symm⟩

/-- Composed Karp reduction from `threeSATLanguage` to `twoIdenticalMakespanLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_twoIdenticalMakespan :
    PolyTimeManyOneReducible encodeThreeSAT encodeUniformMakespan
      threeSATLanguage twoIdenticalMakespanLanguage :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    (polyTimeManyOneReducible_posPartition_partition.trans
      polyTimeManyOneReducible_partition_twoIdenticalMakespan)

/-- Composed Karp reduction from `threeSATLanguage` to `uniformMakespanLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_uniformMakespan :
    PolyTimeManyOneReducible encodeThreeSAT encodeUniformMakespan
      threeSATLanguage uniformMakespanLanguage :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    (polyTimeManyOneReducible_posPartition_partition.trans
      polyTimeManyOneReducible_partition_uniformMakespan)

/-- $P_2 \mid \mid C_{\max}$ is unconditionally $\mathrm{NP}$-hard. -/
theorem isNPHard_twoIdenticalMakespanLanguage :
    IsNPHard encodeUniformMakespan twoIdenticalMakespanLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_twoIdenticalMakespan

/-- $P_2 \mid \mid C_{\max}$ is unconditionally $\mathrm{NP}$-complete. -/
theorem isNPComplete_twoIdenticalMakespanLanguage :
    IsNPComplete encodeUniformMakespan twoIdenticalMakespanLanguage :=
  IsNPComplete.of_threeSAT_reducible inNP_twoIdenticalMakespanLanguage
    polyTimeManyOneReducible_threeSAT_twoIdenticalMakespan

/-- $Q \mid \mid C_{\max}$ is unconditionally $\mathrm{NP}$-hard under `encodeUniformMakespan`. -/
theorem isNPHard_uniformMakespanLanguage :
    IsNPHard encodeUniformMakespan uniformMakespanLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_uniformMakespan

/-- $Q \mid \mid C_{\max}$ is unconditionally $\mathrm{NP}$-complete. -/
theorem isNPComplete_uniformMakespanLanguage :
    IsNPComplete encodeUniformMakespan uniformMakespanLanguage :=
  IsNPComplete.of_threeSAT_reducible inNP_uniformMakespanLanguage
    polyTimeManyOneReducible_threeSAT_uniformMakespan

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse equivalence for $P_2 \mid \mid C_{\max}$. -/
theorem inP_twoIdenticalMakespanLanguage_iff_eq :
    InP encodeUniformMakespan twoIdenticalMakespanLanguage ↔
      {S : Set UniformMakespanInstance | InP encodeUniformMakespan S} =
        {S : Set UniformMakespanInstance | InNP encodeUniformMakespan S} :=
  isNPComplete_twoIdenticalMakespanLanguage.inP_iff_eq

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse equivalence for $Q \mid \mid C_{\max}$. -/
theorem inP_uniformMakespanLanguage_iff_eq :
    InP encodeUniformMakespan uniformMakespanLanguage ↔
      {S : Set UniformMakespanInstance | InP encodeUniformMakespan S} =
        {S : Set UniformMakespanInstance | InNP encodeUniformMakespan S} :=
  isNPComplete_uniformMakespanLanguage.inP_iff_eq

/-! ### Concrete Positive and Negative Benchmark Witnesses -/

/-- Concrete yes- and no-instances for identical-job uniform parallel-machine makespan
($Q \mid p_j = p \mid C_{\max}$) on speeds `[1, 2]` with common job size `2` and bound `3`:
four jobs are feasible (`1 + 3 = 4`), whereas five jobs are infeasible (`4 < 5`). -/
theorem uniformIdenticalMakespan_witness_separation :
    (⟨[1, 2], 4, 2, 3, 1⟩ : UniformIdenticalMakespanInstance) ∈ uniformIdenticalMakespanLanguage ∧
      (⟨[1, 2], 5, 2, 3, 1⟩ : UniformIdenticalMakespanInstance) ∉
        uniformIdenticalMakespanLanguage := by
  rw [mem_uniformIdenticalMakespanLanguage_iff_capacity_sum,
    mem_uniformIdenticalMakespanLanguage_iff_capacity_sum]; decide

/-- Concrete yes- and no-instances separating `twoIdenticalMakespanLanguage` and
`uniformMakespanLanguage` from `∅` and `Set.univ`, covering both two-unit-speed Partition images
(`[5, 5, 2, 2]` vs. `[4, 3, 3]`) and genuinely heterogeneous speeds `[1, 2]`. -/
theorem uniformMakespan_witness_separation :
    partitionToUniformMakespan [5, 5, 2, 2] ∈ twoIdenticalMakespanLanguage ∧
      partitionToUniformMakespan [4, 3, 3] ∉ uniformMakespanLanguage ∧
      (⟨[1, 2], [2, 3, 4], 3, 1⟩ : UniformMakespanInstance) ∈ uniformMakespanLanguage ∧
      (⟨[1, 2], [2, 3, 4], 5, 2⟩ : UniformMakespanInstance) ∉ uniformMakespanLanguage := by
  refine ⟨?_, ?_, ?_, not_mem_uniformMakespan_of_total_work_gt _ (by decide)⟩
  · rw [partitionToUniformMakespan_mem_twoIdentical_iff]
    exact ((mem_posPartitionLanguage_iff _).mp partition_witness_5522.2.2.1).2.2
  · rw [partitionToUniformMakespan_mem_uniform_iff]; exact partition_witness_433.2.2.1
  · rw [mem_uniformMakespanLanguage_iff]
    refine ⟨by decide, by decide, by decide, ![1, 0, 1], fun i ↦ ?_⟩
    fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_three]; norm_num

end HeterogeneousMakespan

end Scheduling
