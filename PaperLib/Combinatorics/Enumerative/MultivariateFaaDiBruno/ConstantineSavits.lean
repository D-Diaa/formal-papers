module

public import PaperLib.Combinatorics.Enumerative.MultivariateFaaDiBruno.MultiIndex
public import PaperLib.Data.Finset.MultiIndex

/-!
# Rectangular Constantine--Savits Partitions and Faà di Bruno Multiplicity Tables

This module develops rectangular block partitions and multiplicity tables for multivariate
compositions between coordinate spaces of arbitrary dimensions $k$ and $m$ under standard Lean
axioms (Constantine and Savits, *Trans. Amer. Math. Soc.* 348 (1996), 503--520).

## Main definitions

* `PaperLib.MultiIndex.boundedPosMultiIndices`: the finite set of nonzero multi-indices
  $\beta \in \mathbb{N}^m$ satisfying $1 \le |\beta| \le n$.
* `PaperLib.MultiIndex.IsFaaTable`, `PaperLib.MultiIndex.extendFaaSubTable`, and
  `PaperLib.MultiIndex.faaTables`: Faà di Bruno multiplicity tables $M : \mathbb{N}^k \to
  \mathbb{N}^m$ supported on nonzero $\gamma \le \alpha$ satisfying
  $\sum_{0 \ne \gamma \le \alpha} |M(\gamma)|\,\gamma = \alpha$.
* `PaperLib.MultiIndex.IsConstantineSavitsPartition` and
  `PaperLib.MultiIndex.constantineSavitsPartitions`: rectangular Constantine--Savits padded ordered
  block partitions $(\eta, \zeta)$ of length $|\alpha|$ with active tail sorted strictly in
  `PaperLib.Fin.gradedLexLt`.
* `PaperLib.MultiIndex.constantineSavitsToFaaTable` and
  `PaperLib.MultiIndex.faaTablesEquivConstantineSavits`: explicit support-sorting bijection between
  `PaperLib.MultiIndex.faaTables α m` and the sigma finset of rectangular Constantine--Savits
  partitions over `PaperLib.MultiIndex.boundedPosMultiIndices m α.degree`.

## Main results

* `PaperLib.MultiIndex.boundedPosMultiIndices_def`,
  `PaperLib.MultiIndex.mem_boundedPosMultiIndices_iff`.
* `PaperLib.MultiIndex.isFaaTable_def`, `PaperLib.MultiIndex.faaTables_def`,
  `PaperLib.MultiIndex.mem_faaTables_iff`, `PaperLib.MultiIndex.faaTables_zero`.
* `PaperLib.MultiIndex.isConstantineSavitsPartition_def`,
  `PaperLib.MultiIndex.constantineSavitsPartitions_def`,
  `PaperLib.MultiIndex.mem_constantineSavitsPartitions_iff`,
  `PaperLib.MultiIndex.constantineSavitsPartitions_zero_left`.
* `PaperLib.MultiIndex.constantineSavitsToFaaTable_apply`,
  `PaperLib.MultiIndex.constantineSavitsToFaaTable_injective`,
  `PaperLib.MultiIndex.constantineSavitsToFaaTable_surjective`,
  `PaperLib.MultiIndex.faaTablesEquivConstantineSavits_symm_apply`.
* `PaperLib.MultiIndex.constantineSavitsPartitions_two_one_card`.

## References

- G. M. Constantine and T. H. Savits (1996), *A Multivariate Faa di Bruno Formula with
  Applications*, Trans. Amer. Math. Soc. 348(2), 503--520, doi:10.1090/s0002-9947-96-01501-2.
- W. P. Johnson (2002), *The Curious History of Faà di Bruno's Formula*, Amer. Math. Monthly
  109(3), 217--234, doi:10.1080/00029890.2002.11919857.
- T.-W. Ma (2009), *Higher Chain Formula proved by Combinatorics*, Electron. J. Combin. 16(1),
  doi:10.37236/259.
- L. Comtet (1974), *Advanced Combinatorics*, Springer, doi:10.1007/978-94-010-2196-8.
- R. P. Stanley and S. Fomin (1999), *Enumerative Combinatorics*, Vol. 2, Cambridge University
  Press, doi:10.1017/cbo9780511609589.
-/

public section

open Finset Function
open _root_.MultiIndex

namespace PaperLib.MultiIndex

/-! ### Multiplicity Tables, Constantine--Savits Partitions, and Support-Sorting Bijection -/

section TablesAndPartitions

/-- Finite set of nonzero multi-indices `β : MultiIndex m` satisfying `1 ≤ β.degree ≤ n`. -/
@[expose] def boundedPosMultiIndices (m n : ℕ) : Finset (MultiIndex m) :=
  (Fintype.piFinset fun _ : Fin m ↦ range (n + 1)).filter
    fun β ↦ 1 ≤ degree β ∧ degree β ≤ n

/-- Definitional unfolding of `PaperLib.MultiIndex.boundedPosMultiIndices`. -/
theorem boundedPosMultiIndices_def (m n : ℕ) :
    boundedPosMultiIndices m n =
      (Fintype.piFinset fun _ : Fin m ↦ range (n + 1)).filter
        fun β ↦ 1 ≤ degree β ∧ degree β ≤ n := rfl

@[simp, grind =]
theorem mem_boundedPosMultiIndices_iff {m n : ℕ} {β : MultiIndex m} :
    β ∈ boundedPosMultiIndices m n ↔ 1 ≤ β.degree ∧ β.degree ≤ n := by
  simp only [boundedPosMultiIndices_def, mem_filter, Fintype.mem_piFinset, mem_range,
    and_iff_right_iff_imp]
  rintro ⟨_, hle⟩ c
  exact Nat.lt_succ_of_le ((apply_le_degree β c).trans hle)

/-- Predicate characterizing an active Faà di Bruno multiplicity table `M : MultiIndex k →
MultiIndex m` for `α : MultiIndex k`: `M` vanishes at `0` and outside `α.iicFinset`, and satisfies
the weighted order decomposition `∑ γ ∈ α.iicFinset.erase 0, (M γ).degree • γ = α`. -/
@[expose] def IsFaaTable {k m : ℕ} (α : MultiIndex k) (M : MultiIndex k → MultiIndex m) : Prop :=
  M 0 = 0 ∧ (∀ γ, ¬ γ ≤ α → M γ = 0) ∧ ∑ γ ∈ α.iicFinset.erase 0, (M γ).degree • γ = α

/-- Definitional unfolding of `PaperLib.MultiIndex.IsFaaTable`. -/
theorem isFaaTable_def {k m : ℕ} (α : MultiIndex k) (M : MultiIndex k → MultiIndex m) :
    IsFaaTable α M ↔
      M 0 = 0 ∧ (∀ γ, ¬ γ ≤ α → M γ = 0) ∧
        ∑ γ ∈ α.iicFinset.erase 0, (M γ).degree • γ = α := Iff.rfl

/-- Zero-extension embedding from restricted multiplicity tables on `α.iicFinset.erase 0` to total
tables `MultiIndex k → MultiIndex m`. -/
@[expose] def extendFaaSubTable {k m : ℕ} (α : MultiIndex k) :
    ((α.iicFinset.erase 0) → MultiIndex m) ↪ (MultiIndex k → MultiIndex m) where
  toFun M₀ γ := if hγ : γ ∈ α.iicFinset.erase 0 then M₀ ⟨γ, hγ⟩ else 0
  inj' M₁ M₂ h := by
    ext ⟨γ, hγ⟩ c
    have hγ' := congrFun (congrFun h γ) c
    simpa [hγ] using hγ'

/-- Finite set of Faà di Bruno multiplicity tables `M : MultiIndex k → MultiIndex m` for `α`. -/
@[expose] def faaTables {k : ℕ} (α : MultiIndex k) (m : ℕ) :
    Finset (MultiIndex k → MultiIndex m) :=
  (((Fintype.piFinset fun _ : α.iicFinset.erase 0 ↦
      Fintype.piFinset fun _ : Fin m ↦ range (α.degree + 1)).map (extendFaaSubTable α)).filter
    fun M ↦ ∑ γ ∈ α.iicFinset.erase 0, degree (M γ) • γ = α)

/-- Definitional characterization of `MultiIndex.faaTables`. -/
theorem faaTables_def {k : ℕ} (α : MultiIndex k) (m : ℕ) :
    faaTables α m =
      (((Fintype.piFinset fun _ : α.iicFinset.erase 0 ↦
          Fintype.piFinset fun _ : Fin m ↦ range (α.degree + 1)).map (extendFaaSubTable α)).filter
        fun M ↦ ∑ γ ∈ α.iicFinset.erase 0, degree (M γ) • γ = α) := rfl

private lemma degree_sum_nsmul {k : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℕ)
    (v : ι → MultiIndex k) :
    (∑ a ∈ s, c a • v a).degree = ∑ a ∈ s, c a * (v a).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [sum_insert hat, degree_add, ih, sum_insert hat]
    congr 1
    simp [degree_def, mul_sum]

private lemma extendFaaSubTable_apply {k m : ℕ} (α : MultiIndex k)
    (M₀ : (α.iicFinset.erase 0) → MultiIndex m) (γ : MultiIndex k) :
    extendFaaSubTable α M₀ γ = if hγ : γ ∈ α.iicFinset.erase 0 then M₀ ⟨γ, hγ⟩ else 0 := rfl

@[simp, grind =]
theorem mem_faaTables_iff {k m : ℕ} {α : MultiIndex k} {M : MultiIndex k → MultiIndex m} :
    M ∈ faaTables α m ↔ IsFaaTable α M := by
  simp only [faaTables_def, mem_filter, Finset.mem_map, Fintype.mem_piFinset, mem_range,
    isFaaTable_def]
  constructor
  · rintro ⟨⟨M₀, _, rfl⟩, hsum⟩
    refine ⟨by simp [extendFaaSubTable_apply], fun γ hγ ↦ ?_, hsum⟩
    have hnot : γ ∉ α.iicFinset.erase 0 := fun h ↦ hγ (mem_iicFinset_iff.mp (mem_erase.mp h).2)
    simp only [extendFaaSubTable_apply, hnot, ↓reduceDIte]
  · rintro ⟨hM0, hMout, hsum⟩
    refine ⟨⟨fun γ ↦ M γ.1, fun ⟨γ, hγ⟩ c ↦ ?_, ?_⟩, hsum⟩
    · have hγ0 : γ ≠ 0 := (mem_erase.mp hγ).1
      have hγpos : 1 ≤ γ.degree := Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp hγ0)
      have hdeg_eq : ∑ δ ∈ α.iicFinset.erase 0, (M δ).degree * δ.degree = α.degree := by
        rw [← degree_sum_nsmul, hsum]
      have hle : (M γ).degree ≤ α.degree := calc
        (M γ).degree = (M γ).degree * 1 := (mul_one _).symm
        _ ≤ (M γ).degree * γ.degree := Nat.mul_le_mul_left _ hγpos
        _ ≤ ∑ δ ∈ α.iicFinset.erase 0, (M δ).degree * δ.degree :=
          single_le_sum (f := fun δ ↦ (M δ).degree * δ.degree) (fun _ _ ↦ Nat.zero_le _) hγ
        _ = α.degree := hdeg_eq
      exact Nat.lt_succ_of_le ((apply_le_degree (M γ) c).trans hle)
    · ext γ c
      rw [extendFaaSubTable_apply]
      split_ifs with hγ
      · rfl
      · by_cases h0 : γ = 0
        · rw [h0, hM0]
        · rw [hMout γ fun hle ↦ hγ (mem_erase.mpr ⟨h0, mem_iicFinset_iff.mpr hle⟩)]

@[simp, grind =]
theorem faaTables_zero {k : ℕ} (m : ℕ) :
    faaTables (0 : MultiIndex k) m = {0} := by
  ext M
  rw [mem_faaTables_iff, mem_singleton, isFaaTable_def]
  simp only [iicFinset_zero, erase_singleton, sum_empty, and_true]
  refine ⟨fun ⟨h0, hout⟩ ↦ funext fun γ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hγ : γ = 0
    · rw [hγ, h0]; rfl
    · rw [hout γ fun hle ↦ hγ (funext fun i ↦ Nat.eq_zero_of_le_zero (hle i))]; rfl
  · subst h; exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Rectangular Constantine--Savits block-partition predicate for `α : MultiIndex k` and
`β : MultiIndex m`: `η : Fin α.degree → MultiIndex m` and `ζ : Fin α.degree → MultiIndex k` vanish
before a threshold `s : Fin α.degree`, are strictly positive from `s` onward with `ζ` strictly
increasing in `PaperLib.Fin.gradedLexLt`, and satisfy `∑ i, η i = β` and
`∑ i, (η i).degree • ζ i = α`. -/
@[expose] def IsConstantineSavitsPartition {k m : ℕ} (α : MultiIndex k) (β : MultiIndex m)
    (η : Fin α.degree → MultiIndex m) (ζ : Fin α.degree → MultiIndex k) : Prop :=
  ∃ s : Fin α.degree,
    (∀ i : Fin α.degree, i < s → η i = 0 ∧ ζ i = 0) ∧
    (∀ i : Fin α.degree, s ≤ i → 0 < (η i).degree ∧ 0 < (ζ i).degree) ∧
    (∀ i₁ i₂ : Fin α.degree, s ≤ i₁ → i₁ < i₂ → PaperLib.Fin.gradedLexLt (ζ i₁) (ζ i₂)) ∧
    (∑ i : Fin α.degree, η i) = β ∧
    (∑ i : Fin α.degree, (η i).degree • ζ i) = α

/-- Definitional unfolding of `PaperLib.MultiIndex.IsConstantineSavitsPartition`. -/
theorem isConstantineSavitsPartition_def {k m : ℕ} (α : MultiIndex k) (β : MultiIndex m)
    (η : Fin α.degree → MultiIndex m) (ζ : Fin α.degree → MultiIndex k) :
    IsConstantineSavitsPartition α β η ζ ↔
      ∃ s : Fin α.degree,
        (∀ i : Fin α.degree, i < s → η i = 0 ∧ ζ i = 0) ∧
        (∀ i : Fin α.degree, s ≤ i → 0 < (η i).degree ∧ 0 < (ζ i).degree) ∧
        (∀ i₁ i₂ : Fin α.degree,
          s ≤ i₁ → i₁ < i₂ → PaperLib.Fin.gradedLexLt (ζ i₁) (ζ i₂)) ∧
        (∑ i : Fin α.degree, η i) = β ∧
        (∑ i : Fin α.degree, (η i).degree • ζ i) = α := Iff.rfl

private lemma isConstantineSavitsPartition_bounds {k m : ℕ} {α : MultiIndex k} {β : MultiIndex m}
    {η : Fin α.degree → MultiIndex m} {ζ : Fin α.degree → MultiIndex k}
    (h : IsConstantineSavitsPartition α β η ζ) :
    (∀ i c, η i c < β c + 1) ∧ (∀ i r, ζ i r < α r + 1) := by
  rcases h with ⟨s, hzero, hpos, _, hsumη, hsumζ⟩
  refine ⟨fun i c ↦ Nat.lt_succ_of_le ?_, fun i r ↦ Nat.lt_succ_of_le ?_⟩
  · have hc : ∑ j : Fin α.degree, η j c = β c := by simpa using congrFun hsumη c
    rw [← hc]
    exact single_le_sum (f := fun j ↦ η j c) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  · by_cases hi : i < s
    · simp [(hzero i hi).2]
    · have hηpos : 1 ≤ (η i).degree := (hpos i (le_of_not_gt hi)).1
      have hr : ∑ j : Fin α.degree, (η j).degree * ζ j r = α r := by
        simpa using congrFun hsumζ r
      calc
        ζ i r = 1 * ζ i r := (one_mul _).symm
        _ ≤ (η i).degree * ζ i r := Nat.mul_le_mul_right _ hηpos
        _ ≤ ∑ j : Fin α.degree, (η j).degree * ζ j r :=
          single_le_sum (f := fun j ↦ (η j).degree * ζ j r) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        _ = α r := hr

/-- Finite set $p(\alpha, \beta)$ of rectangular Constantine--Savits block partitions `(η, ζ)` for
`α : MultiIndex k` and `β : MultiIndex m`. -/
@[expose] noncomputable def constantineSavitsPartitions {k m : ℕ} (α : MultiIndex k)
    (β : MultiIndex m) :
    Finset ((Fin α.degree → MultiIndex m) × (Fin α.degree → MultiIndex k)) :=
  @Finset.filter _ (fun p ↦ IsConstantineSavitsPartition α β p.1 p.2) (Classical.decPred _)
    ((Fintype.piFinset fun _ : Fin α.degree ↦
        Fintype.piFinset fun c : Fin m ↦ range (β c + 1)) ×ˢ
      (Fintype.piFinset fun _ : Fin α.degree ↦
        Fintype.piFinset fun r : Fin k ↦ range (α r + 1)))

/-- Definitional unfolding of `PaperLib.MultiIndex.constantineSavitsPartitions`. -/
theorem constantineSavitsPartitions_def {k m : ℕ} (α : MultiIndex k) (β : MultiIndex m) :
    constantineSavitsPartitions α β =
      @Finset.filter _ (fun p ↦ IsConstantineSavitsPartition α β p.1 p.2) (Classical.decPred _)
        ((Fintype.piFinset fun _ : Fin α.degree ↦
            Fintype.piFinset fun c : Fin m ↦ range (β c + 1)) ×ˢ
          (Fintype.piFinset fun _ : Fin α.degree ↦
            Fintype.piFinset fun r : Fin k ↦ range (α r + 1))) := rfl

@[simp, grind =]
theorem mem_constantineSavitsPartitions_iff {k m : ℕ} {α : MultiIndex k} {β : MultiIndex m}
    {p : (Fin α.degree → MultiIndex m) × (Fin α.degree → MultiIndex k)} :
    p ∈ constantineSavitsPartitions α β ↔ IsConstantineSavitsPartition α β p.1 p.2 := by
  simp only [constantineSavitsPartitions_def, mem_filter, mem_product, Fintype.mem_piFinset,
    mem_range, and_iff_right_iff_imp]
  exact isConstantineSavitsPartition_bounds

@[simp, grind =]
theorem constantineSavitsPartitions_zero_left {k m : ℕ} (β : MultiIndex m) :
    constantineSavitsPartitions (0 : MultiIndex k) β = ∅ := by
  ext p
  simp only [mem_constantineSavitsPartitions_iff, notMem_empty, iff_false,
    isConstantineSavitsPartition_def]
  rintro ⟨s, -⟩
  exact Fin.elim0 (degree_zero ▸ s)

private lemma cs_active_props {k m : ℕ} {α : MultiIndex k} {β : MultiIndex m}
    {η : Fin α.degree → MultiIndex m} {ζ : Fin α.degree → MultiIndex k}
    (hp : IsConstantineSavitsPartition α β η ζ) :
    (∀ j, ζ j = 0 → η j = 0) ∧
    (∀ j, ζ j ≠ 0 → ζ j ∈ α.iicFinset.erase 0 ∧ η j ≠ 0) ∧
    (∀ i₁ i₂, ζ i₁ ≠ 0 → ζ i₂ ≠ 0 → ζ i₁ = ζ i₂ → i₁ = i₂) := by
  have hbounds := isConstantineSavitsPartition_bounds hp
  rcases hp with ⟨s, hzero, hpos, hlt, _, _⟩
  have hact : ∀ j : Fin α.degree, ζ j ≠ 0 ↔ s ≤ j := by
    intro j
    refine ⟨fun hj ↦ le_of_not_gt fun hjs ↦ hj (hzero j hjs).2, fun hj hζ0 ↦ ?_⟩
    have := (hpos j hj).2
    rw [hζ0, degree_zero] at this
    exact lt_irrefl 0 this
  refine ⟨fun j hj0 ↦ ?_, fun j hj ↦ ?_, fun i₁ i₂ h₁ h₂ heq ↦ ?_⟩
  · by_cases hjs : j < s
    · exact (hzero j hjs).1
    · exact False.elim ((hact j).2 (le_of_not_gt hjs) hj0)
  · refine ⟨mem_erase.mpr ⟨hj, mem_iicFinset_iff.mpr fun r ↦ Nat.lt_succ_iff.mp (hbounds.2 j r)⟩,
      ?_⟩
    exact mt degree_eq_zero_iff.mpr (hpos j ((hact j).1 hj)).1.ne'
  · have hs₁ := (hact i₁).1 h₁
    have hs₂ := (hact i₂).1 h₂
    rcases lt_trichotomy i₁ i₂ with h | h | h
    · have hg := hlt i₁ i₂ hs₁ h
      rw [heq] at hg
      exact False.elim (PaperLib.Fin.gradedLexLt_irrefl _ hg)
    · exact h
    · have hg := hlt i₂ i₁ hs₂ h
      rw [← heq] at hg
      exact False.elim (PaperLib.Fin.gradedLexLt_irrefl _ hg)

/-- Canonical map sending a pair `⟨β, (η, ζ)⟩` in the sigma finset of Constantine--Savits
partitions for `α` to its Faà di Bruno multiplicity table `M γ = ∑_{ζ j = γ} η j`. -/
@[expose] def constantineSavitsToFaaTable {k m : ℕ} {α : MultiIndex k}
    (q : {q // q ∈ (boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)}) :
    {M // M ∈ faaTables α m} :=
  ⟨fun γ ↦ ∑ j ∈ univ.filter (fun j : Fin α.degree ↦ q.1.2.2 j = γ), q.1.2.1 j, by
    rcases mem_sigma.mp q.2 with ⟨_, hp_mem⟩
    have hp := mem_constantineSavitsPartitions_iff.mp hp_mem
    rcases cs_active_props hp with ⟨hz0, hmemS, _⟩
    rcases hp with ⟨_, _, _, _, _, hsumζ⟩
    rw [mem_faaTables_iff, isFaaTable_def]
    refine ⟨?_, fun γ hγ ↦ ?_, ?_⟩
    · exact sum_eq_zero fun j hj ↦ hz0 j (mem_filter.mp hj).2
    · refine sum_eq_zero fun j hj ↦ ?_
      have hζ := (mem_filter.mp hj).2
      by_cases hj0 : q.1.2.2 j = 0
      · exact hz0 j hj0
      · exact False.elim (hγ (mem_iicFinset_iff.mp (mem_erase.mp (hζ ▸ (hmemS j hj0).1)).2))
    · have hterm : ∀ γ ∈ α.iicFinset.erase 0,
          (∑ j ∈ univ.filter (fun j : Fin α.degree ↦ q.1.2.2 j = γ), q.1.2.1 j).degree • γ =
            ∑ j ∈ univ.filter (fun j : Fin α.degree ↦ q.1.2.2 j = γ),
              (q.1.2.1 j).degree • q.1.2.2 j := by
        intro γ _
        have hdeg : ∀ t : Finset (Fin α.degree),
            (∑ j ∈ t, q.1.2.1 j).degree = ∑ j ∈ t, (q.1.2.1 j).degree := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a u hau ih => rw [sum_insert hau, degree_add, ih, sum_insert hau]
        rw [hdeg, sum_smul]
        exact sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
      rw [sum_congr rfl hterm]
      trans ∑ γ ∈ insert 0 (α.iicFinset.erase 0),
          ∑ j ∈ univ.filter (fun j : Fin α.degree ↦ q.1.2.2 j = γ),
            (q.1.2.1 j).degree • q.1.2.2 j
      · symm
        rw [sum_insert (notMem_erase 0 _),
          sum_eq_zero (fun j hj ↦ by simp [(mem_filter.mp hj).2]), zero_add]
      · rw [sum_fiberwise_of_maps_to fun j _ ↦ by
          by_cases hj0 : q.1.2.2 j = 0
          · simp [hj0]
          · exact mem_insert_of_mem (hmemS j hj0).1]
        exact hsumζ⟩

@[simp, grind =]
theorem constantineSavitsToFaaTable_apply {k m : ℕ} {α : MultiIndex k}
    (q : {q // q ∈ (boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)})
    (γ : MultiIndex k) :
    (constantineSavitsToFaaTable q).1 γ =
      ∑ j ∈ univ.filter (fun j : Fin α.degree ↦ q.1.2.2 j = γ), q.1.2.1 j := rfl

private lemma constantineSavitsToFaaTable_sum_eq {k m : ℕ} {α : MultiIndex k}
    (q : {q // q ∈ (boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)}) :
    ∑ γ ∈ α.iicFinset.erase 0, (constantineSavitsToFaaTable q).1 γ = q.1.1 := by
  rcases mem_sigma.mp q.2 with ⟨_, hp_mem⟩
  have hp := mem_constantineSavitsPartitions_iff.mp hp_mem
  rcases cs_active_props hp with ⟨hz0, hmemS, _⟩
  rcases hp with ⟨_, _, _, _, hsumη, _⟩
  simp only [constantineSavitsToFaaTable_apply]
  trans ∑ γ ∈ insert 0 (α.iicFinset.erase 0),
      ∑ j ∈ univ.filter (fun j : Fin α.degree ↦ q.1.2.2 j = γ), q.1.2.1 j
  · symm
    rw [sum_insert (notMem_erase 0 _),
      sum_eq_zero (fun j hj ↦ hz0 j (mem_filter.mp hj).2), zero_add]
  · rw [sum_fiberwise_of_maps_to fun j _ ↦ by
      by_cases hj0 : q.1.2.2 j = 0
      · simp [hj0]
      · exact mem_insert_of_mem (hmemS j hj0).1]
    exact hsumη

private def gradedLexEmbed (k : ℕ) : MultiIndex k ↪ ℕ ×ₗ Lex (Fin k → ℕ) where
  toFun u := toLex (PaperLib.Fin.multiDegree u, toLex u)
  inj' _ _ huv := ofLex_inj.mp (congrArg Prod.snd (congrArg ofLex huv))

private lemma card_filter_fin_ge (n : ℕ) (s : Fin n) :
    (univ.filter fun j : Fin n ↦ s ≤ j).card = n - s.1 := by
  have hmap : (univ.filter fun j : Fin n ↦ s ≤ j) =
      (Ico s.1 n).attach.map
        ⟨fun x ↦ ⟨x.1, (mem_Ico.mp x.2).2⟩, fun a b h ↦ by ext; exact Fin.mk.inj h⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, mem_attach, Fin.le_def]
    refine ⟨fun hj ↦ ⟨⟨j.1, mem_Ico.mpr ⟨hj, j.2⟩⟩, rfl⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, rfl⟩
    exact (mem_Ico.mp ha).1
  rw [hmap, card_map, card_attach, Nat.card_Ico]

/-- `PaperLib.MultiIndex.constantineSavitsToFaaTable` is injective. -/
theorem constantineSavitsToFaaTable_injective {k m : ℕ} {α : MultiIndex k} :
    Function.Injective (constantineSavitsToFaaTable (m := m) (α := α)) := by
  rintro ⟨⟨β₁, η₁, ζ₁⟩, hq₁⟩ ⟨⟨β₂, η₂, ζ₂⟩, hq₂⟩ heq
  have hβ : β₁ = β₂ := by
    have h1 := constantineSavitsToFaaTable_sum_eq ⟨⟨β₁, η₁, ζ₁⟩, hq₁⟩
    have h2 := constantineSavitsToFaaTable_sum_eq ⟨⟨β₂, η₂, ζ₂⟩, hq₂⟩
    dsimp only at h1 h2
    rw [← h1, ← h2, heq]
  subst hβ
  have htab : ∀ γ, (∑ j ∈ univ.filter (fun j : Fin α.degree ↦ ζ₁ j = γ), η₁ j) =
      ∑ j ∈ univ.filter (fun j : Fin α.degree ↦ ζ₂ j = γ), η₂ j :=
    fun γ ↦ congrFun (Subtype.ext_iff.mp heq) γ
  have hp₁ : IsConstantineSavitsPartition α β₁ η₁ ζ₁ :=
    mem_constantineSavitsPartitions_iff.mp (mem_sigma.mp hq₁).2
  have hp₂ : IsConstantineSavitsPartition α β₁ η₂ ζ₂ :=
    mem_constantineSavitsPartitions_iff.mp (mem_sigma.mp hq₂).2
  rcases cs_active_props hp₁ with ⟨_, _, hinj₁⟩
  rcases cs_active_props hp₂ with ⟨_, _, hinj₂⟩
  rcases hp₁ with ⟨s₁, hz₁, hpos₁, hlt₁, _, _⟩
  rcases hp₂ with ⟨s₂, hz₂, hpos₂, hlt₂, _, _⟩
  have hζ_ne₁ : ∀ j, s₁ ≤ j → ζ₁ j ≠ 0 :=
    fun j hj h0 ↦ (hpos₁ j hj).2.ne' (by rw [h0, degree_zero])
  have hζ_ne₂ : ∀ j, s₂ ≤ j → ζ₂ j ≠ 0 :=
    fun j hj h0 ↦ (hpos₂ j hj).2.ne' (by rw [h0, degree_zero])
  have hsingle₁ : ∀ j, s₁ ≤ j →
      (∑ a ∈ univ.filter (fun a : Fin α.degree ↦ ζ₁ a = ζ₁ j), η₁ a) = η₁ j := fun j hj ↦
    sum_eq_single j (fun a ha haj ↦ False.elim (haj (hinj₁ a j
      (by rw [(mem_filter.mp ha).2]; exact hζ_ne₁ j hj) (hζ_ne₁ j hj) (mem_filter.mp ha).2)))
      (fun hnot ↦ False.elim (hnot (mem_filter.mpr ⟨mem_univ j, rfl⟩)))
  have hsingle₂ : ∀ j, s₂ ≤ j →
      (∑ a ∈ univ.filter (fun a : Fin α.degree ↦ ζ₂ a = ζ₂ j), η₂ a) = η₂ j := fun j hj ↦
    sum_eq_single j (fun a ha haj ↦ False.elim (haj (hinj₂ a j
      (by rw [(mem_filter.mp ha).2]; exact hζ_ne₂ j hj) (hζ_ne₂ j hj) (mem_filter.mp ha).2)))
      (fun hnot ↦ False.elim (hnot (mem_filter.mpr ⟨mem_univ j, rfl⟩)))
  have hset : (univ.filter fun j : Fin α.degree ↦ s₁ ≤ j).image ζ₁ =
      (univ.filter fun j : Fin α.degree ↦ s₂ ≤ j).image ζ₂ := by
    ext γ
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hsum_ne : (∑ a ∈ univ.filter (fun a ↦ ζ₂ a = ζ₁ j), η₂ a) ≠ 0 := by
        rw [← htab (ζ₁ j), hsingle₁ j hj]
        exact mt degree_eq_zero_iff.mpr (hpos₁ j hj).1.ne'
      obtain ⟨a, ha, ha_ne⟩ := exists_ne_zero_of_sum_ne_zero hsum_ne
      refine ⟨a, le_of_not_gt fun has ↦ ha_ne (hz₂ a has).1, (mem_filter.mp ha).2⟩
    · rintro ⟨j, hj, rfl⟩
      have hsum_ne : (∑ a ∈ univ.filter (fun a ↦ ζ₁ a = ζ₂ j), η₁ a) ≠ 0 := by
        rw [htab (ζ₂ j), hsingle₂ j hj]
        exact mt degree_eq_zero_iff.mpr (hpos₂ j hj).1.ne'
      obtain ⟨a, ha, ha_ne⟩ := exists_ne_zero_of_sum_ne_zero hsum_ne
      refine ⟨a, le_of_not_gt fun has ↦ ha_ne (hz₁ a has).1, (mem_filter.mp ha).2⟩
  have hs_eq : s₁ = s₂ := by
    have hc := congrArg Finset.card hset
    rw [card_image_of_injOn (fun a ha b hb ↦ hinj₁ a b (hζ_ne₁ a (mem_filter.mp ha).2)
        (hζ_ne₁ b (mem_filter.mp hb).2)),
      card_image_of_injOn (fun a ha b hb ↦ hinj₂ a b (hζ_ne₂ a (mem_filter.mp ha).2)
        (hζ_ne₂ b (mem_filter.mp hb).2)),
      card_filter_fin_ge _ s₁, card_filter_fin_ge _ s₂] at hc
    ext
    have := s₁.2; have := s₂.2; omega
  subst hs_eq
  let r := α.degree - s₁.1
  have hζ_eq : ζ₁ = ζ₂ := by
    ext j c
    by_cases hj : j < s₁
    · rw [(hz₁ j hj).2, (hz₂ j hj).2]
    · have hjge : s₁ ≤ j := le_of_not_gt hj
      let F := univ.filter fun a : Fin α.degree ↦ s₁ ≤ a
      let C := F.image (gradedLexEmbed k ∘ ζ₁)
      have hC₂ : C = F.image (gradedLexEmbed k ∘ ζ₂) := by
        dsimp only [C, F]; rw [← image_image, ← image_image, hset]
      have hmono₁ : StrictMono fun x : Fin r ↦
          gradedLexEmbed k (ζ₁ ⟨s₁.1 + x.1, by omega⟩) := fun a b hab ↦ by
        change toLex (PaperLib.Fin.multiDegree _, toLex _) <
          toLex (PaperLib.Fin.multiDegree _, toLex _)
        rw [← PaperLib.Fin.gradedLexLt_iff]
        exact hlt₁ ⟨s₁.1 + a.1, by omega⟩ ⟨s₁.1 + b.1, by omega⟩
          (Fin.le_def.mpr (Nat.le_add_right _ _))
          (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) _))
      have hmono₂ : StrictMono fun x : Fin r ↦
          gradedLexEmbed k (ζ₂ ⟨s₁.1 + x.1, by omega⟩) := fun a b hab ↦ by
        change toLex (PaperLib.Fin.multiDegree _, toLex _) <
          toLex (PaperLib.Fin.multiDegree _, toLex _)
        rw [← PaperLib.Fin.gradedLexLt_iff]
        exact hlt₂ ⟨s₁.1 + a.1, by omega⟩ ⟨s₁.1 + b.1, by omega⟩
          (Fin.le_def.mpr (Nat.le_add_right _ _))
          (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) _))
      have himg : ∀ (ζ : Fin α.degree → MultiIndex k)
          (_ : C = F.image (gradedLexEmbed k ∘ ζ)),
          univ.image (fun x : Fin r ↦ gradedLexEmbed k (ζ ⟨s₁.1 + x.1, by omega⟩)) = C :=
        fun ζ hC ↦ by
          ext y
          simp only [hC, F, mem_image, mem_univ, true_and, mem_filter, Function.comp_apply,
            Fin.le_def]
          refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨s₁.1 + x.1, by omega⟩, Nat.le_add_right _ _, hx⟩,
            fun ⟨a, ha, hay⟩ ↦ ⟨⟨a.1 - s₁.1, by have := a.2; omega⟩, ?_⟩⟩
          have ha' : (⟨s₁.1 + (a.1 - s₁.1), by have := a.2; omega⟩ : Fin α.degree) = a := by
            ext; dsimp; omega
          simpa [ha'] using hay
      have hcardC : C.card = r := by
        rw [← himg ζ₁ rfl, card_image_of_injective _ hmono₁.injective, card_fin]
      have he₁ := orderEmbOfFin_unique hcardC (fun x ↦ by rw [← himg ζ₁ rfl]; simp) hmono₁
      have he₂ := orderEmbOfFin_unique hcardC (fun x ↦ by rw [← himg ζ₂ hC₂]; simp) hmono₂
      have hemb := (gradedLexEmbed k).injective
        (congrFun (he₁.trans he₂.symm) ⟨j.1 - s₁.1, by
          have := j.2; have := Fin.le_def.mp hjge; omega⟩)
      have hidx : (⟨s₁.1 + (j.1 - s₁.1), by
          have := j.2; have := Fin.le_def.mp hjge; omega⟩ : Fin α.degree) = j := by
        ext; dsimp; have := Fin.le_def.mp hjge; omega
      rw [hidx] at hemb
      exact congrFun hemb c
  subst hζ_eq
  have hη_eq : η₁ = η₂ := by
    ext j c
    by_cases hj : j < s₁
    · rw [(hz₁ j hj).1, (hz₂ j hj).1]
    · have hjge : s₁ ≤ j := le_of_not_gt hj
      have h := htab (ζ₁ j)
      rw [hsingle₁ j hjge, hsingle₂ j hjge] at h
      exact congrFun h c
  subst hη_eq; rfl

private lemma sum_tail_fin_ge {A : Type*} [AddCommMonoid A] {n : ℕ} (s : Fin n)
    (f : Fin n → A) (hz : ∀ j : Fin n, j < s → f j = 0) :
    (∑ j : Fin n, f j) = ∑ idx : Fin (n - s.1), f ⟨s.1 + idx.1, by omega⟩ := by
  have hsplit : (univ : Finset (Fin n)) =
      (univ.filter fun j : Fin n ↦ j < s) ∪ (univ.filter fun j : Fin n ↦ s ≤ j) := by
    ext j; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; exact lt_or_ge j s
  have hdisj : Disjoint (univ.filter fun j : Fin n ↦ j < s)
      (univ.filter fun j : Fin n ↦ s ≤ j) := by
    rw [disjoint_filter]; intro _ _ h1 h2; exact not_le_of_gt h1 h2
  rw [hsplit, sum_union hdisj, sum_eq_zero (fun j hj ↦ hz j (mem_filter.mp hj).2), zero_add]
  refine sum_bij
    (fun j hj ↦ (⟨j.1 - s.1, by have := Fin.le_def.mp (mem_filter.mp hj).2; omega⟩ :
      Fin (n - s.1)))
    (fun _ _ ↦ mem_univ _) (fun a ha b hb h ↦ ?_) (fun idx _ ↦ ?_) (fun j hj ↦ ?_)
  · have ha' := Fin.le_def.mp (mem_filter.mp ha).2
    have hb' := Fin.le_def.mp (mem_filter.mp hb).2
    have hv := congrArg Fin.val h
    ext; dsimp at hv; omega
  · refine ⟨⟨s.1 + idx.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr ?_⟩, ?_⟩
    · dsimp; omega
    · ext; dsimp; omega
  · have hj' := Fin.le_def.mp (mem_filter.mp hj).2
    congr 1; ext; dsimp; omega

/-- `PaperLib.MultiIndex.constantineSavitsToFaaTable` is surjective whenever `0 < α.degree`. -/
theorem constantineSavitsToFaaTable_surjective {k m : ℕ} {α : MultiIndex k}
    (hα : 0 < α.degree) :
    Function.Surjective (constantineSavitsToFaaTable (m := m) (α := α)) := by
  rintro ⟨M, hM⟩
  rcases mem_faaTables_iff.mp hM with ⟨hM0, hMout, hsumα⟩
  let supp := (α.iicFinset.erase 0).filter fun γ ↦ M γ ≠ 0
  have hsumα_supp : ∑ γ ∈ supp, (M γ).degree • γ = α := by
    rw [← hsumα]
    refine sum_subset (filter_subset _ _) fun γ hγ hnot ↦ ?_
    simp only [supp, mem_filter, hγ, true_and, not_not] at hnot
    simp [hnot]
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sum_empty] at hsumα_supp
    exact hα.ne' (hsumα_supp ▸ degree_zero)
  let r := supp.card
  have hr1 : 1 ≤ r := Nonempty.card_pos hsupp_ne
  have hr_le : r ≤ α.degree := by
    have hdeg : α.degree = ∑ γ ∈ supp, (M γ).degree * γ.degree := by
      rw [← hsumα_supp, degree_sum_nsmul]
    rw [hdeg]
    calc
      r = ∑ _γ ∈ supp, 1 := by simp [r]
      _ ≤ ∑ γ ∈ supp, (M γ).degree * γ.degree := sum_le_sum fun γ hγ ↦
        Nat.mul_pos (Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp (mem_filter.mp hγ).2))
          (Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp (mem_erase.mp (mem_filter.mp hγ).1).1))
  let s : Fin α.degree := ⟨α.degree - r, by omega⟩
  have hsub_r : α.degree - s.1 = r := by dsimp [s]; omega
  let suppCode := supp.map (gradedLexEmbed k)
  have hcardCode : suppCode.card = α.degree - s.1 := (card_map _).trans hsub_r.symm
  let emb := suppCode.orderEmbOfFin hcardCode
  have hemb_mem : ∀ idx : Fin (α.degree - s.1),
      ∃ γ ∈ supp, gradedLexEmbed k γ = emb idx := fun idx ↦
    Finset.mem_map.mp (suppCode.orderEmbOfFin_mem hcardCode idx)
  let γOf : Fin (α.degree - s.1) → MultiIndex k := fun idx ↦ Classical.choose (hemb_mem idx)
  have hγ_mem : ∀ idx, γOf idx ∈ supp := fun idx ↦ (Classical.choose_spec (hemb_mem idx)).1
  have hγ_code : ∀ idx, gradedLexEmbed k (γOf idx) = emb idx :=
    fun idx ↦ (Classical.choose_spec (hemb_mem idx)).2
  have hγ_strict : ∀ a b, a < b → PaperLib.Fin.gradedLexLt (γOf a) (γOf b) := fun a b hab ↦ by
    rw [PaperLib.Fin.gradedLexLt_iff]
    change gradedLexEmbed k (γOf a) < gradedLexEmbed k (γOf b)
    rw [hγ_code, hγ_code]; exact emb.strictMono hab
  have hγ_inj : Function.Injective γOf :=
    fun a b hab ↦ emb.injective (by rw [← hγ_code, ← hγ_code, hab])
  have hγ_img : univ.image γOf = supp :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun idx _ ↦ hγ_mem idx)
      (by rw [card_image_of_injective _ hγ_inj, card_fin, hsub_r])
  let ζ : Fin α.degree → MultiIndex k := fun j ↦
    if hj : s ≤ j then γOf ⟨j.1 - s.1, by have := Fin.le_def.mp hj; omega⟩ else 0
  let η : Fin α.degree → MultiIndex m := fun j ↦
    if hj : s ≤ j then M (γOf ⟨j.1 - s.1, by have := Fin.le_def.mp hj; omega⟩) else 0
  let β : MultiIndex m := ∑ γ ∈ α.iicFinset.erase 0, M γ
  have hβ_supp : ∑ γ ∈ supp, M γ = β := by
    refine sum_subset (filter_subset _ _) fun γ hγ hnot ↦ ?_
    simp only [supp, mem_filter, hγ, true_and, not_not] at hnot
    exact hnot
  have hβ_mem : β ∈ boundedPosMultiIndices m α.degree := by
    rw [mem_boundedPosMultiIndices_iff]
    have hβ_deg : β.degree = ∑ γ ∈ supp, (M γ).degree := by
      rw [← hβ_supp]
      induction supp using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih => rw [sum_insert hat, degree_add, ih, sum_insert hat]
    rw [hβ_deg]
    refine ⟨?_, ?_⟩
    · calc
        1 ≤ r := hr1
        _ = ∑ _γ ∈ supp, 1 := by simp [r]
        _ ≤ ∑ γ ∈ supp, (M γ).degree := sum_le_sum fun γ hγ ↦
          Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp (mem_filter.mp hγ).2)
    · have hα_deg : α.degree = ∑ γ ∈ supp, (M γ).degree * γ.degree := by
        rw [← hsumα_supp, degree_sum_nsmul]
      rw [hα_deg]
      exact sum_le_sum fun γ hγ ↦ Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp (mem_erase.mp (mem_filter.mp hγ).1).1))
  have hp_mem : (η, ζ) ∈ constantineSavitsPartitions α β := by
    rw [mem_constantineSavitsPartitions_iff, isConstantineSavitsPartition_def]
    refine ⟨s, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i₁ i₂ hs₁ hlt ↦ ?_, ?_, ?_⟩
    · have hnot : ¬ s ≤ j := not_le_of_gt hj
      simp [η, ζ, hnot]
    · simp only [η, ζ, hj, ↓reduceDIte]
      have hmem := hγ_mem ⟨j.1 - s.1, by have := Fin.le_def.mp hj; omega⟩
      exact ⟨Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp (mem_filter.mp hmem).2),
        Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp (mem_erase.mp (mem_filter.mp hmem).1).1)⟩
    · have hs₂ : s ≤ i₂ := le_trans hs₁ hlt.le
      simp only [ζ, hs₁, hs₂, ↓reduceDIte]
      exact hγ_strict _ _ (by
        simp only [Fin.lt_def]
        have := Fin.le_def.mp hs₁; have := Fin.lt_def.mp hlt; omega)
    · rw [sum_tail_fin_ge s η (fun j hj ↦ by simp [η, not_le_of_gt hj]),
        ← hβ_supp, ← hγ_img, sum_image (fun _ _ _ _ h ↦ hγ_inj h)]
      refine sum_congr rfl fun idx _ ↦ ?_
      have hj : s ≤ (⟨s.1 + idx.1, by omega⟩ : Fin α.degree) :=
        Fin.le_def.mpr (Nat.le_add_right _ _)
      simp only [η, hj, ↓reduceDIte]
      congr 2; ext; dsimp; omega
    · rw [sum_tail_fin_ge s (fun j ↦ (η j).degree • ζ j) (fun j hj ↦ by
          simp [ζ, not_le_of_gt hj])]
      trans ∑ γ ∈ supp, (M γ).degree • γ
      · rw [← hγ_img, sum_image (fun _ _ _ _ h ↦ hγ_inj h)]
        refine sum_congr rfl fun idx _ ↦ ?_
        have hj : s ≤ (⟨s.1 + idx.1, by omega⟩ : Fin α.degree) :=
          Fin.le_def.mpr (Nat.le_add_right _ _)
        simp only [η, ζ, hj, ↓reduceDIte]
        have hidx : (⟨s.1 + idx.1 - s.1, by omega⟩ : Fin (α.degree - s.1)) = idx := by
          ext; dsimp; omega
        rw [hidx]
      · exact hsumα_supp
  refine ⟨⟨⟨β, η, ζ⟩, mem_sigma.mpr ⟨hβ_mem, hp_mem⟩⟩, ?_⟩
  ext γ c
  rw [constantineSavitsToFaaTable_apply, Finset.sum_apply]
  dsimp only
  by_cases hγ : γ ∈ supp
  · rcases mem_image.mp (hγ_img.symm ▸ hγ) with ⟨idx, _, rfl⟩
    have hγ0 : γOf idx ≠ 0 := (mem_erase.mp (mem_filter.mp (hγ_mem idx)).1).1
    let j₀ : Fin α.degree := ⟨s.1 + idx.1, by omega⟩
    have hj₀ : s ≤ j₀ := Fin.le_def.mpr (Nat.le_add_right _ _)
    have hζ₀ : ζ j₀ = γOf idx := by
      simp only [ζ, hj₀, ↓reduceDIte]; congr 1; ext; dsimp [j₀]; omega
    rw [sum_eq_single j₀]
    · simp only [η, hj₀, ↓reduceDIte]; congr 2; ext; dsimp [j₀]; omega
    · intro j hj hne
      have hζj : ζ j = γOf idx := (mem_filter.mp hj).2
      by_cases hjs : s ≤ j
      · simp only [ζ, hjs, ↓reduceDIte] at hζj
        have hv := congrArg Fin.val (hγ_inj hζj)
        exfalso; apply hne; ext; dsimp [j₀] at hv ⊢; have := Fin.le_def.mp hjs; omega
      · simp only [ζ, hjs, ↓reduceDIte] at hζj
        exact False.elim (hγ0 hζj.symm)
    · exact fun hnot ↦ False.elim (hnot (mem_filter.mpr ⟨mem_univ j₀, hζ₀⟩))
  · have hMγ0 : M γ = 0 := by
      by_cases hγE : γ ∈ α.iicFinset.erase 0
      · by_contra hne; exact hγ (mem_filter.mpr ⟨hγE, hne⟩)
      · by_cases h0 : γ = 0
        · rwa [h0]
        · exact hMout γ fun hle ↦ hγE (mem_erase.mpr ⟨h0, mem_iicFinset_iff.mpr hle⟩)
    rw [hMγ0, Pi.zero_apply]
    refine sum_eq_zero fun j hj ↦ ?_
    have hζj : ζ j = γ := (mem_filter.mp hj).2
    by_cases hjs : s ≤ j
    · simp only [ζ, hjs, ↓reduceDIte] at hζj
      exact False.elim (hγ (hζj ▸ hγ_mem _))
    · simp [η, hjs]

/-- Explicit bijection (for `0 < α.degree`) between Faà di Bruno multiplicity tables
`faaTables α m` and the sigma finset of rectangular Constantine--Savits partitions
`(boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)`. -/
@[expose] noncomputable def faaTablesEquivConstantineSavits {k m : ℕ} {α : MultiIndex k}
    (hα : 0 < α.degree) :
    {M // M ∈ faaTables α m} ≃
      {q // q ∈ (boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)} :=
  (Equiv.ofBijective constantineSavitsToFaaTable
    ⟨constantineSavitsToFaaTable_injective, constantineSavitsToFaaTable_surjective hα⟩).symm

@[simp, grind =]
theorem faaTablesEquivConstantineSavits_symm_apply {k m : ℕ} {α : MultiIndex k}
    (hα : 0 < α.degree)
    (q : {q // q ∈ (boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)}) :
    (faaTablesEquivConstantineSavits hα).symm q = constantineSavitsToFaaTable q := rfl

/-- Univariate degree-`2` benchmark: `constantineSavitsPartitions ![2] ![1]` is a singleton with
active threshold `s = 1 : Fin 2` (`s.1 ≥ m = 1`). -/
theorem constantineSavitsPartitions_two_one_card :
    (constantineSavitsPartitions (![2] : MultiIndex 1) (![1] : MultiIndex 1)).card = 1 := by
  let α₀ : MultiIndex 1 := ![2]
  have hdeg : degree α₀ = 2 := by simp [α₀, degree_def]
  let e2 : Fin (degree α₀) ≃ Fin 2 := finCongr hdeg
  let i₀ : Fin (degree α₀) := e2.symm 0
  let i₁ : Fin (degree α₀) := e2.symm 1
  have hi₀_val : i₀.1 = 0 := by simp [i₀, e2]
  have hi₁_val : i₁.1 = 1 := by simp [i₁, e2]
  let η₀ : Fin (degree α₀) → MultiIndex 1 := fun i ↦ if e2 i = 0 then 0 else ![1]
  let ζ₀ : Fin (degree α₀) → MultiIndex 1 := fun i ↦ if e2 i = 0 then 0 else ![2]
  suffices hset : constantineSavitsPartitions α₀ (![1] : MultiIndex 1) =
      {(η₀, ζ₀)} by rw [hset, card_singleton]
  rw [eq_singleton_iff_unique_mem, mem_constantineSavitsPartitions_iff]
  refine ⟨⟨i₁, fun i hi ↦ ?_, fun i hi ↦ ?_, fun j₁ j₂ hs₁ hlt ↦ ?_, ?_, ?_⟩, ?_⟩
  · have hi0 : i.1 = 0 := by have := Fin.lt_def.mp hi; omega
    have he : e2 i = 0 := Fin.ext (by simpa [e2] using hi0)
    simp [η₀, ζ₀, he]
  · have _hi2 : i.1 < 2 := hdeg ▸ i.2
    have hi1 : i.1 = 1 := by have := Fin.le_def.mp hi; omega
    have he : e2 i = 1 := Fin.ext (by simpa [e2] using hi1)
    dsimp only [η₀, ζ₀]
    rw [he]
    simp [degree_def]
  · exfalso
    have _hj2 : j₂.1 < 2 := hdeg ▸ j₂.2
    have := Fin.le_def.mp hs₁; have := Fin.lt_def.mp hlt; omega
  · ext c; fin_cases c
    rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
    simp [η₀]
  · ext r; fin_cases r
    rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
    dsimp only [η₀, ζ₀]
    rw [e2.apply_symm_apply, e2.apply_symm_apply]
    simp [α₀, degree_def]
  · rintro ⟨η, ζ⟩ hp
    rcases mem_constantineSavitsPartitions_iff.mp hp with ⟨s, hz, hpos, _, hsumη, hsumζ⟩
    have hs2 : s.1 < 2 := hdeg ▸ s.2
    have hs1 : s.1 = 1 := by
      by_contra hs_ne
      have hs0 : s.1 = 0 := by omega
      have h0le : s ≤ i₀ := Fin.le_def.mpr (by omega)
      have h1le : s ≤ i₁ := Fin.le_def.mpr (by omega)
      have hp0 : 0 < η i₀ 0 := by simpa [degree_def] using (hpos i₀ h0le).1
      have hp1 : 0 < η i₁ 0 := by simpa [degree_def] using (hpos i₁ h1le).1
      have htot : η i₀ 0 + η i₁ 0 = 1 := by
        have hc := congrFun hsumη 0
        rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two] at hc
        simpa [i₀, i₁] using hc
      omega
    have h0lt : i₀ < s := Fin.lt_def.mpr (by omega)
    have hη0 : η i₀ = 0 := (hz i₀ h0lt).1
    have hζ0 : ζ i₀ = 0 := (hz i₀ h0lt).2
    have hη1 : η i₁ = ![1] := by
      ext c; fin_cases c
      have hc := congrFun hsumη 0
      rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two] at hc
      have h0c : η i₀ 0 = 0 := congrFun hη0 0
      simpa [i₀, i₁, h0c] using hc
    have hζ1 : ζ i₁ = ![2] := by
      ext r; fin_cases r
      have hr := congrFun hsumζ 0
      rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two] at hr
      have h0r : ζ i₀ 0 = 0 := congrFun hζ0 0
      have hd1 : degree (η i₁) = 1 := by rw [hη1]; simp [degree_def]
      simpa [i₀, i₁, h0r, hd1, α₀] using hr
    have hcases : ∀ i : Fin (degree α₀), i = i₀ ∨ i = i₁ := fun i ↦ by
      have hi2 : i.1 < 2 := hdeg ▸ i.2
      by_cases hi0 : i.1 = 0
      · exact Or.inl (Fin.ext (hi0.trans hi₀_val.symm))
      · exact Or.inr (Fin.ext ((by omega : i.1 = 1).trans hi₁_val.symm))
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rcases hcases i with rfl | rfl <;> simp [η₀, i₀, i₁, hη0, hη1]
    · rcases hcases i with rfl | rfl <;> simp [ζ₀, i₀, i₁, hζ0, hζ1]

end TablesAndPartitions

end PaperLib.MultiIndex
