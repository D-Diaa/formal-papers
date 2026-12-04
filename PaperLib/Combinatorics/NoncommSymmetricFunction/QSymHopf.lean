module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.QSymBialgebra
public import PaperLib.Algebra.HopfAlgebra.ConnectedFiltered

/-!
# Connected Weight Filtration, Fundamental Coproduct, and `HopfAlgebra` Structure on `QSymAlgebra`

This module develops weight-cut prefix and suffix splitting (`NSym.compTakeWeight`,
`NSym.compDropWeight`) on strong compositions, establishes the coproduct formula on Gessel's
fundamental basis (`NSym.qsymComul_fundamentalQSymAlg`) and labeled chains
(`NSym.qsymComul_fundamentalQSymAlg_descentCompOfList`), constructs the ascending cumulative weight
filtration `NSym.qsymAlgFiltration`, proves that it is a connected `ℕ`-filtration on
`NSym.QSymAlgebra R` over any commutative ring $R$, equips `NSym.QSymAlgebra R` with its canonical
`HopfAlgebra` structure (`NSym.instHopfAlgebra`), and provides a non-cocommutativity witness.

## Main declarations

- **Weight-cut splitting & fundamental coproduct**: `NSym.compTakeWeight`, `NSym.compDropWeight`,
  `NSym.compWeight_compTakeWeight`, `NSym.compWeight_compDropWeight`,
  `NSym.qsymComul_fundamentalQSymAlg`, `NSym.qsymComul_fundamentalQSymAlg_descentCompOfList`.
- **Boundary helper API**: `NSym.pos_lt_of_mem_desPositions`, `NSym.desPositions_append_nonempty`,
  `NSym.eq_of_compWeight_eq_of_desPositions_eq`.
- **Connected weight filtration & Hopf algebra**: `NSym.qsymAlgFiltration`,
  `NSym.qsymAlgFiltration_def`, `NSym.mem_qsymAlgFiltration_iff`,
  `NSym.instIsConnectedFiltrationQSymAlg`, `NSym.instHopfAlgebra`, `NSym.antipode_one`,
  `NSym.counit_antipode`, `NSym.qsymComul_monomialQSymAlg_one_two_not_comm`.
-/

public section

namespace NSym

open Finset
open scoped TensorProduct

/-! ### 1. Weight-cut composition splitting and fundamental coproduct -/

section FundamentalCoproduct

/-- Weight-$k$ prefix $\alpha_{< k}$ of a strong composition $\alpha$. -/
def compTakeWeight : List ℕ+ → ℕ → List ℕ+
  | [], _ => []
  | _, 0 => []
  | a :: rest, k + 1 =>
    if k + 1 < (a : ℕ) then [Nat.toPNat (k + 1) (Nat.succ_pos k)]
    else a :: compTakeWeight rest (k + 1 - (a : ℕ))

/-- Weight-$k$ suffix $\alpha_{\ge k}$ of a strong composition $\alpha$. -/
def compDropWeight : List ℕ+ → ℕ → List ℕ+
  | [], _ => []
  | α, 0 => α
  | a :: rest, k + 1 =>
    if h : k + 1 < (a : ℕ) then Nat.toPNat ((a : ℕ) - (k + 1)) (by omega) :: rest
    else compDropWeight rest (k + 1 - (a : ℕ))

@[simp] theorem compTakeWeight_nil (k : ℕ) : compTakeWeight [] k = [] := by
  cases k <;> rfl

@[simp] theorem compTakeWeight_zero (α : List ℕ+) : compTakeWeight α 0 = [] := by
  cases α <;> rfl

@[simp] theorem compDropWeight_nil (k : ℕ) : compDropWeight [] k = [] := by
  cases k <;> rfl

@[simp] theorem compDropWeight_zero (α : List ℕ+) : compDropWeight α 0 = α := by
  cases α <;> rfl

/-- Weight of the weight-$k$ prefix $\alpha_{< k}$ equals $k$ whenever $k \le |\alpha|$. -/
@[simp] theorem compWeight_compTakeWeight :
    ∀ (α : List ℕ+) {k : ℕ}, k ≤ compWeight α → compWeight (compTakeWeight α k) = k
  | _, 0, _ => by simp
  | [], _ + 1, hk => by simp at hk
  | a :: rest, k + 1, hk => by
    rw [compTakeWeight]; split_ifs with hlt
    · rw [compWeight_singleton]; rfl
    · simp only [compWeight_cons] at hk ⊢
      rw [compWeight_compTakeWeight rest (by omega)]; omega

/-- Weight of the weight-$k$ suffix $\alpha_{\ge k}$ equals $|\alpha| - k$ whenever
$k \le |\alpha|$. -/
@[simp] theorem compWeight_compDropWeight :
    ∀ (α : List ℕ+) {k : ℕ}, k ≤ compWeight α →
      compWeight (compDropWeight α k) = compWeight α - k
  | _, 0, _ => by simp
  | [], _ + 1, hk => by simp at hk
  | a :: rest, k + 1, hk => by
    rw [compDropWeight]; split_ifs with hlt
    · simp only [compWeight_cons]
      have hval : (Nat.toPNat ((a : ℕ) - (k + 1)) (by omega) : ℕ) = (a : ℕ) - (k + 1) := rfl
      rw [hval]; omega
    · simp only [compWeight_cons] at hk ⊢
      rw [compWeight_compDropWeight rest (by omega)]; omega

/-- Every boundary position of a strong composition $\alpha$ satisfies $0 < m < |\alpha|$. -/
theorem pos_lt_of_mem_desPositions :
    ∀ {α : List ℕ+} {m : ℕ}, m ∈ desPositions α → 0 < m ∧ m < compWeight α
  | [], _, hm | [_], _, hm => absurd hm (Finset.notMem_empty _)
  | a :: b :: rest, m, hm => by
    rw [desPositions_cons_cons, Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with rfl | ⟨x, hx, rfl⟩
    · refine ⟨a.pos, ?_⟩; simp only [compWeight_cons]; have := b.pos; omega
    · have ih := pos_lt_of_mem_desPositions hx; simp only [compWeight_cons] at ih ⊢; omega

private lemma desPositions_compTakeWeight :
    ∀ (α : List ℕ+) {k : ℕ}, k ≤ compWeight α →
      desPositions (compTakeWeight α k) = (desPositions α).filter (· < k)
  | _, 0, _ => by simp
  | [], _ + 1, hk => by simp at hk
  | [a], k + 1, hk => by
    rw [compTakeWeight]; split_ifs with hlt
    · simp
    · rw [compWeight_singleton] at hk; rw [show k + 1 - (a : ℕ) = 0 by omega]; simp
  | a :: b :: rest, k + 1, hk => by
    rw [compTakeWeight]; split_ifs with hlt
    · simp only [desPositions_singleton]; symm; rw [Finset.filter_eq_empty_iff]; intro m hm
      rw [desPositions_cons_cons, Finset.mem_insert, Finset.mem_image] at hm
      rcases hm with rfl | ⟨x, hx, rfl⟩
      · omega
      · have := (pos_lt_of_mem_desPositions hx).1; omega
    · by_cases heq : k + 1 = (a : ℕ)
      · rw [show k + 1 - (a : ℕ) = 0 by omega, compTakeWeight_zero, desPositions_singleton]
        ext m; simp only [Finset.notMem_empty, false_iff, Finset.mem_filter,
          desPositions_cons_cons, Finset.mem_insert, Finset.mem_image]
        rintro ⟨rfl | ⟨x, hx, rfl⟩, _⟩
        · omega
        · have := (pos_lt_of_mem_desPositions hx).1; omega
      · have hgt : (a : ℕ) < k + 1 := by omega
        have hle : k + 1 - (a : ℕ) ≤ compWeight (b :: rest) := by
          simp only [compWeight_cons] at hk ⊢; omega
        cases hct : compTakeWeight (b :: rest) (k + 1 - (a : ℕ)) with
        | nil =>
          have hw := compWeight_compTakeWeight (b :: rest) hle
          rw [hct, compWeight_nil] at hw; omega
        | cons c cs =>
          rw [desPositions_cons_cons, ← hct, desPositions_compTakeWeight (b :: rest) hle,
            desPositions_cons_cons]; ext m
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]; refine ⟨?_, ?_⟩
          · rintro (rfl | ⟨x, ⟨hx, _⟩, rfl⟩)
            · exact ⟨Or.inl rfl, hgt⟩
            · exact ⟨Or.inr ⟨x, hx, rfl⟩, by omega⟩
          · rintro ⟨rfl | ⟨x, hx, rfl⟩, _⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨x, ⟨hx, by omega⟩, rfl⟩

private lemma desPositions_compDropWeight :
    ∀ (α : List ℕ+) {k : ℕ}, k ≤ compWeight α →
      desPositions (compDropWeight α k) = ((desPositions α).filter (k < ·)).image (· - k)
  | α, 0, _ => by
    ext m; simp only [compDropWeight_zero, Finset.mem_image, Finset.mem_filter, Nat.sub_zero]
    exact ⟨fun hm ↦ ⟨m, ⟨hm, (pos_lt_of_mem_desPositions hm).1⟩, rfl⟩,
      fun ⟨_, ⟨hx, _⟩, rfl⟩ ↦ hx⟩
  | [], _ + 1, hk => by simp at hk
  | [a], k + 1, hk => by
    rw [compDropWeight]; split_ifs with hlt
    · simp
    · rw [compWeight_singleton] at hk; rw [show k + 1 - (a : ℕ) = 0 by omega]; simp
  | a :: b :: rest, k + 1, hk => by
    rw [compDropWeight]; split_ifs with hlt
    · have hval : (Nat.toPNat ((a : ℕ) - (k + 1)) (by omega) : ℕ) = (a : ℕ) - (k + 1) := rfl
      rw [desPositions_cons_cons, desPositions_cons_cons, hval]
      ext m; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]; refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨(a : ℕ), ⟨Or.inl rfl, hlt⟩, rfl⟩
        · exact ⟨x + (a : ℕ), ⟨Or.inr ⟨x, hx, rfl⟩, by omega⟩, by omega⟩
      · rintro ⟨y, ⟨rfl | ⟨x, hx, rfl⟩, hygt⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, by omega⟩
    · have hle : k + 1 - (a : ℕ) ≤ compWeight (b :: rest) := by
        simp only [compWeight_cons] at hk ⊢; omega
      rw [desPositions_compDropWeight (b :: rest) hle, desPositions_cons_cons]; ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert]; refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨x + (a : ℕ), ⟨Or.inr ⟨x, hx, rfl⟩, by omega⟩, by omega⟩
      · rintro ⟨_, ⟨rfl | ⟨x, hx, rfl⟩, _⟩, rfl⟩
        · omega
        · exact ⟨x, ⟨hx, by omega⟩, by omega⟩

/-- Boundary set of the concatenation $\gamma_1 \cdot \gamma_2$ of two nonempty strong
compositions. -/
theorem desPositions_append_nonempty :
    ∀ {γ₁ γ₂ : List ℕ+}, γ₁ ≠ [] → γ₂ ≠ [] →
      desPositions (γ₁ ++ γ₂) =
        desPositions γ₁ ∪ {compWeight γ₁} ∪ (desPositions γ₂).image (· + compWeight γ₁)
  | [], _, h₁, _ => absurd rfl h₁
  | [_], [], _, h₂ => absurd rfl h₂
  | [a], c :: cs, _, _ => by
    simp only [List.singleton_append, desPositions_cons_cons, desPositions_singleton,
      Finset.empty_union, compWeight_singleton]; ext m; simp
  | a :: b :: rest, γ₂, _, h₂ => by
    have ih := desPositions_append_nonempty (γ₁ := b :: rest) (List.cons_ne_nil _ _) h₂
    cases h_app : (b :: rest) ++ γ₂ with
    | nil => simp at h_app
    | cons c cs =>
      have hcons : (a :: b :: rest) ++ γ₂ = a :: c :: cs := by rw [List.cons_append, h_app]
      rw [hcons, desPositions_cons_cons, ← h_app, ih, desPositions_cons_cons]; ext m
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_union, Finset.mem_singleton,
        compWeight_cons]; refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨x, ((hx1 | rfl) | ⟨y, hy, rfl⟩), rfl⟩)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr ⟨x, hx1, rfl⟩))
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr ⟨y, hy, by omega⟩
      · rintro (((rfl | ⟨x, hx1, rfl⟩) | rfl) | ⟨y, hy, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨x, Or.inl (Or.inl hx1), rfl⟩
        · exact Or.inr ⟨(b : ℕ) + compWeight rest, Or.inl (Or.inr rfl), by omega⟩
        · exact Or.inr ⟨y + ((b : ℕ) + compWeight rest), Or.inr ⟨y, hy, rfl⟩, by omega⟩

/-- Two strong compositions with the same weight and same boundary set are equal. -/
theorem eq_of_compWeight_eq_of_desPositions_eq {α β : List ℕ+}
    (hw : compWeight α = compWeight β) (hd : desPositions α = desPositions β) : α = β :=
  coarsens_antisymm (coarsens_iff_desPositions.mpr ⟨hw, hd.symm.subset⟩)
    (coarsens_iff_desPositions.mpr ⟨hw.symm, hd.subset⟩)

/-- **Fundamental coproduct formula**: $\Delta(F_\alpha) = \sum_{k=0}^{|\alpha|}
F_{\alpha_{< k}} \otimes F_{\alpha_{\ge k}}$. -/
theorem qsymComul_fundamentalQSymAlg {R : Type*} [CommSemiring R] (α : List ℕ+) :
    qsymComul (fundamentalQSymAlg α : QSymAlgebra R) =
      ∑ k ∈ Finset.range (compWeight α + 1),
        fundamentalQSymAlg (compTakeWeight α k) ⊗ₜ[R]
          fundamentalQSymAlg (compDropWeight α k) := by
  classical
  apply ext_coeffMTensor; intro γ₁ γ₂
  rw [coeffMTensor_qsymComul, map_sum, coeffMAlg_fundamentalQSymAlg]
  simp only [coeffMTensor_tmul, coeffMAlg_fundamentalQSymAlg, mul_ite, mul_one, mul_zero]
  by_cases hc : Coarsens (γ₁ ++ γ₂) α
  · rw [ite_eq_left hc]
    have hw_tot : compWeight γ₁ + compWeight γ₂ = compWeight α := by
      rw [← compWeight_append, (compWeight_eq_of_coarsens hc).symm]
    have hk_le : compWeight γ₁ ≤ compWeight α := by omega
    rw [Finset.sum_eq_single (compWeight γ₁)]
    · have hsub := (coarsens_iff_desPositions.mp hc).2
      have hc1 : Coarsens γ₁ (compTakeWeight α (compWeight γ₁)) := by
        rw [coarsens_iff_desPositions, compWeight_compTakeWeight α hk_le,
          desPositions_compTakeWeight α hk_le]
        refine ⟨rfl, fun m hm ↦ ?_⟩; rw [Finset.mem_filter] at hm
        have hm_app := hsub hm.1
        have hγ₁ : γ₁ ≠ [] := fun hnil ↦ by rw [hnil, compWeight_nil] at hm; omega
        by_cases hγ₂ : γ₂ = []
        · subst hγ₂; simpa using hm_app
        · rw [desPositions_append_nonempty hγ₁ hγ₂] at hm_app
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hm_app
          rcases hm_app with (hm1 | rfl) | ⟨y, hy, rfl⟩
          · exact hm1
          · exact absurd hm.2 (lt_irrefl _)
          · have := (pos_lt_of_mem_desPositions hy).1; omega
      have hc2 : Coarsens γ₂ (compDropWeight α (compWeight γ₁)) := by
        rw [coarsens_iff_desPositions, compWeight_compDropWeight α hk_le,
          desPositions_compDropWeight α hk_le]
        refine ⟨by omega, fun m hm ↦ ?_⟩
        rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩; rw [Finset.mem_filter] at hy
        have hy_app := hsub hy.1
        have hy_lt := (pos_lt_of_mem_desPositions hy.1).2
        have hγ₂ : γ₂ ≠ [] := fun hnil ↦ by rw [hnil, compWeight_nil] at hw_tot; omega
        by_cases hγ₁ : γ₁ = []
        · subst hγ₁; simpa using hy_app
        · rw [desPositions_append_nonempty hγ₁ hγ₂] at hy_app
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hy_app
          rcases hy_app with (hy1 | rfl) | ⟨z, hz, rfl⟩
          · have := (pos_lt_of_mem_desPositions hy1).2; omega
          · omega
          · rwa [Nat.add_sub_cancel]
      rw [ite_eq_left hc2, ite_eq_left hc1]
    · intro k hk hne
      have hk' : k ≤ compWeight α := by rw [Finset.mem_range] at hk; omega
      have hnot1 : ¬ Coarsens γ₁ (compTakeWeight α k) := fun h ↦
        hne ((compWeight_compTakeWeight α hk').symm.trans (compWeight_eq_of_coarsens h))
      simp [hnot1]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right hc]; symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ compWeight α := by rw [Finset.mem_range] at hk; omega
    split_ifs with hc2 hc1
    · exfalso; apply hc
      have hw1 : compWeight γ₁ = k :=
        (compWeight_eq_of_coarsens hc1).symm.trans (compWeight_compTakeWeight α hk_le)
      have hw2 : compWeight γ₂ = compWeight α - k :=
        (compWeight_eq_of_coarsens hc2).symm.trans (compWeight_compDropWeight α hk_le)
      rw [coarsens_iff_desPositions, compWeight_append, hw1, hw2]
      refine ⟨by omega, fun m hm ↦ ?_⟩
      have hm_bounds := pos_lt_of_mem_desPositions hm
      have hsub1 := (coarsens_iff_desPositions.mp hc1).2
      have hsub2 := (coarsens_iff_desPositions.mp hc2).2
      rw [desPositions_compTakeWeight α hk_le] at hsub1
      rw [desPositions_compDropWeight α hk_le] at hsub2
      by_cases hk0 : k = 0
      · have hγ₁ : γ₁ = [] := compWeight_eq_zero_iff.mp (hw1.trans hk0); subst hk0 hγ₁
        simpa using hsub2 (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hm_bounds.1⟩, rfl⟩)
      · by_cases hkn : k = compWeight α
        · have hγ₂ : γ₂ = [] := compWeight_eq_zero_iff.mp (by omega); subst hkn hγ₂
          simpa using hsub1 (Finset.mem_filter.mpr ⟨hm, hm_bounds.2⟩)
        · have hγ₁ : γ₁ ≠ [] := fun h ↦ by rw [h, compWeight_nil] at hw1; omega
          have hγ₂ : γ₂ ≠ [] := fun h ↦ by rw [h, compWeight_nil] at hw2; omega
          rw [desPositions_append_nonempty hγ₁ hγ₂, hw1]
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
          rcases lt_trichotomy m k with hlt | rfl | hgt
          · exact Or.inl (Or.inl (hsub1 (Finset.mem_filter.mpr ⟨hm, hlt⟩)))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨m - k,
              hsub2 (Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hgt⟩, rfl⟩), by omega⟩
    all_goals rfl

private lemma mem_desPositions_descentCompOfList_iff {A : Type*} [LT A]
    [DecidableRel ((· < ·) : A → A → Prop)] (w : List A) (m : ℕ) :
    m ∈ desPositions (descentCompOfList w) ↔
      ∃ (i : ℕ) (hi : i + 1 < w.length), m = i + 1 ∧ ¬ (w[i] < w[i + 1]) := by
  let γ : Fin w.length → A := fun i ↦ w[i]
  have hw : List.ofFn γ = w := List.ofFn_getElem
  have hdes : descentComp γ = descentCompOfList w := by rw [descentComp_def, hw]
  rw [← hdes, mem_desPositions_descentComp_iff]
  refine ⟨fun ⟨i, hi, hm, hnot⟩ ↦ ⟨i.1, hi, hm, hnot⟩,
    fun ⟨i, hi, hm, hnot⟩ ↦ ⟨⟨i, by omega⟩, hi, hm, hnot⟩⟩

/-- **Chain deconcatenation formula for $F_{\mathrm{des}(w)}$**: for any list $w$ over a preordered
type $A$ with decidable $<$, $\Delta(F_{\mathrm{des}(w)}) = \sum_{k=0}^{|w|}
F_{\mathrm{des}(w_{< k})} \otimes F_{\mathrm{des}(w_{\ge k})}$. -/
theorem qsymComul_fundamentalQSymAlg_descentCompOfList {R : Type*} [CommSemiring R]
    {A : Type*} [LT A] [DecidableRel ((· < ·) : A → A → Prop)] (w : List A) :
    qsymComul (fundamentalQSymAlg (descentCompOfList w) : QSymAlgebra R) =
      ∑ k ∈ Finset.range (w.length + 1),
        fundamentalQSymAlg (descentCompOfList (w.take k)) ⊗ₜ[R]
          fundamentalQSymAlg (descentCompOfList (w.drop k)) := by
  rw [qsymComul_fundamentalQSymAlg, compWeight_descentCompOfList]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ w.length := by rw [Finset.mem_range] at hk; omega
  have hk_wt : k ≤ compWeight (descentCompOfList w) := by rwa [compWeight_descentCompOfList]
  have htake : compTakeWeight (descentCompOfList w) k = descentCompOfList (w.take k) := by
    refine eq_of_compWeight_eq_of_desPositions_eq
      (by rw [compWeight_compTakeWeight _ hk_wt, compWeight_descentCompOfList, List.length_take,
            min_eq_left hk_le]) ?_
    rw [desPositions_compTakeWeight _ hk_wt]; ext m
    simp only [Finset.mem_filter, mem_desPositions_descentCompOfList_iff, List.length_take,
      min_eq_left hk_le]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, hi, rfl, hnot⟩, hlt⟩
      exact ⟨i, hlt, rfl, by simpa [List.getElem_take] using hnot⟩
    · rintro ⟨i, hi, rfl, hnot⟩
      exact ⟨⟨i, by omega, rfl, by simpa [List.getElem_take] using hnot⟩, hi⟩
  have hdrop : compDropWeight (descentCompOfList w) k = descentCompOfList (w.drop k) := by
    refine eq_of_compWeight_eq_of_desPositions_eq
      (by rw [compWeight_compDropWeight _ hk_wt, compWeight_descentCompOfList,
            compWeight_descentCompOfList, List.length_drop]) ?_
    rw [desPositions_compDropWeight _ hk_wt]; ext m
    simp only [Finset.mem_image, Finset.mem_filter, mem_desPositions_descentCompOfList_iff,
      List.length_drop]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨i, hi, rfl, hnot⟩, _⟩, rfl⟩
      refine ⟨i - k, by omega, by omega, ?_⟩
      simpa only [List.getElem_drop, show k + (i - k) = i by omega,
        show k + (i - k + 1) = i + 1 by omega] using hnot
    · rintro ⟨j, hj, rfl, hnot⟩
      exact ⟨k + j + 1, ⟨⟨k + j, by omega, rfl,
        by simpa only [List.getElem_drop, Nat.add_assoc] using hnot⟩, by omega⟩, by omega⟩
  rw [htake, hdrop]

end FundamentalCoproduct

/-! ### 2. Connected weight filtration and `HopfAlgebra` structure -/

section FiltrationAndHopf

/-- Ascending cumulative weight filtration $\mathcal{F}_n = \sum_{i=0}^n \mathrm{QSym}_i(R)$ on
`QSymAlgebra R`. -/
noncomputable def qsymAlgFiltration (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (QSymAlgebra R) :=
  ∑ i ∈ Finset.range (n + 1), qsymAlgWeightSubmodule R i

/-- Definitional unfolding of `NSym.qsymAlgFiltration`. -/
theorem qsymAlgFiltration_def (R : Type*) [CommRing R] (n : ℕ) :
    qsymAlgFiltration R n = ∑ i ∈ Finset.range (n + 1), qsymAlgWeightSubmodule R i := by rfl

private lemma sum_submodule_le_iff_loc {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {s : Finset ι} {f : ι → Submodule R M} {N : Submodule R M} :
    ∑ i ∈ s, f i ≤ N ↔ ∀ i ∈ s, f i ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup, sup_le_iff, ih, Finset.forall_mem_insert]

private lemma le_sum_submodule_of_mem_loc {R ι M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (s : Finset ι) (f : ι → Submodule R M) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  Finset.single_le_sum (f := f) (fun _ _ ↦ bot_le) hi

/-- Membership characterization of `NSym.qsymAlgFiltration`: $x \in \mathcal{F}_n$ iff every
monomial composition of weight strictly exceeding $n$ has zero coefficient in $x$. -/
@[simp] theorem mem_qsymAlgFiltration_iff {R : Type*} [CommRing R] {n : ℕ} {x : QSymAlgebra R} :
    x ∈ qsymAlgFiltration R n ↔ ∀ α : List ℕ+, n < compWeight α → coeffMAlg α x = 0 := by
  let S : Submodule R (QSymAlgebra R) :=
    { carrier := {y : QSymAlgebra R | ∀ α : List ℕ+, n < compWeight α → coeffMAlg α y = 0}
      add_mem' := fun hx hy α hgt ↦ by rw [map_add, hx α hgt, hy α hgt, add_zero]
      zero_mem' := fun _ _ ↦ map_zero _
      smul_mem' := fun _ _ hx α hgt ↦ by rw [map_smul, hx α hgt, smul_zero] }
  have hle : qsymAlgFiltration R n ≤ S :=
    sum_submodule_le_iff_loc.mpr fun i hi y hy α hgt ↦
      hy α (by rw [Finset.mem_range] at hi; omega)
  refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  rw [eq_sum_coeffMAlg_smul_monomialQSymAlg x]; refine Submodule.sum_mem _ fun α hα ↦ ?_
  have hle_wt : compWeight α ≤ n := by
    by_contra hgt; exact Finsupp.mem_support_iff.mp hα (hx α (Nat.lt_of_not_ge hgt))
  exact Submodule.smul_mem _ _ (le_sum_submodule_of_mem_loc (Finset.range (n + 1))
    (qsymAlgWeightSubmodule R) (Finset.mem_range.mpr (Nat.lt_succ_of_le hle_wt))
    (monomialQSymAlg_mem_qsymAlgWeightSubmodule rfl))

/-- `NSym.qsymAlgFiltration` is a connected `ℕ`-filtration on the `R`-bialgebra `QSymAlgebra R`. -/
instance instIsConnectedFiltrationQSymAlg (R : Type*) [CommRing R] :
    Bialgebra.IsConnectedFiltration R (qsymAlgFiltration R) := by
  refine Bialgebra.IsConnectedFiltration.ofComulLe
    (fun n x hx ↦ mem_qsymAlgFiltration_iff.mpr fun α hgt ↦
      mem_qsymAlgFiltration_iff.mp hx α (by omega))
    (fun x ↦ ⟨x.toQSym.support.sup compWeight, mem_qsymAlgFiltration_iff.mpr fun α hgt ↦ by
      by_contra hne; have hmem : α ∈ x.toQSym.support := Finsupp.mem_support_iff.mpr hne
      have := Finset.le_sup (f := compWeight) hmem; omega⟩)
    (fun x hx ↦ ?_)
    (mem_qsymAlgFiltration_iff.mpr fun α hgt ↦ by
      rw [coeffMAlg_one, ite_eq_right]; rintro rfl; simp at hgt)
    (fun {p q x y} hx hy ↦ ?_) (fun {n x} hx ↦ ?_)
  · have hx0 : x ∈ qsymAlgWeightSubmodule R 0 := fun α hne ↦
      mem_qsymAlgFiltration_iff.mp hx α (Nat.pos_of_ne_zero hne)
    refine ⟨coeffMAlg [] x, ?_⟩
    rw [Algebra.linearMap_apply, algebraMap_eq_smul_one, one_eq_monomialQSymAlg_nil]
    simpa using (eq_sum_compsOfWeight_coeffMAlg_smul_monomialQSymAlg hx0).symm
  · have hmul_wt : ∀ i ∈ Finset.range (p + 1), ∀ u ∈ qsymAlgWeightSubmodule R i,
        ∀ j ∈ Finset.range (q + 1), ∀ v ∈ qsymAlgWeightSubmodule R j,
          u * v ∈ qsymAlgFiltration R (p + q) := fun i hi u hu j hj v hv ↦ by
      rw [Finset.mem_range] at hi hj
      exact le_sum_submodule_of_mem_loc (Finset.range (p + q + 1)) (qsymAlgWeightSubmodule R)
        (Finset.mem_range.mpr (by omega)) (mul_mem_qsymAlgWeightSubmodule hu hv)
    exact (sum_submodule_le_iff_loc.mpr fun i hi u hu ↦
      (sum_submodule_le_iff_loc.mpr fun j hj _ hv ↦ hmul_wt i hi u hu j hj _ hv :
        qsymAlgFiltration R q ≤ (qsymAlgFiltration R (p + q)).comap (LinearMap.mulLeft R u)) hy :
      qsymAlgFiltration R p ≤ (qsymAlgFiltration R (p + q)).comap (LinearMap.mulRight R y)) hx
  · rw [eq_sum_coeffMAlg_smul_monomialQSymAlg x, map_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hα_le : compWeight α ≤ n := by
      by_contra hgt
      exact Finsupp.mem_support_iff.mp hα (mem_qsymAlgFiltration_iff.mp hx α (by omega))
    rw [map_smul, comul_apply, qsymComul_monomialQSymAlg]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    let p := compWeight (α.take k); let q := compWeight (α.drop k)
    have hmem_pq : (p, q) ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun pq ↦ pq.1 + pq.2 ≤ n) := by
      have : p + q = compWeight α := by
        dsimp [p, q]; rw [← compWeight_append, List.take_append_drop]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    refine le_sum_submodule_of_mem_loc _ _ hmem_pq
      ⟨⟨monomialQSymAlg (α.take k), mem_qsymAlgFiltration_iff.mpr fun β hgt ↦ by
          rw [coeffMAlg_monomialQSymAlg, ite_eq_right]; rintro rfl; dsimp [p] at hgt; omega⟩ ⊗ₜ[R]
       ⟨monomialQSymAlg (α.drop k), mem_qsymAlgFiltration_iff.mpr fun β hgt ↦ by
          rw [coeffMAlg_monomialQSymAlg, ite_eq_right]; rintro rfl; dsimp [q] at hgt; omega⟩, rfl⟩

/-- Canonical commutative `HopfAlgebra` instance on `QSymAlgebra R` induced by its connected weight
filtration. -/
noncomputable instance instHopfAlgebra {R : Type*} [CommRing R] :
    HopfAlgebra R (QSymAlgebra R) :=
  Bialgebra.hopfAlgebraOfConnectedFiltration (qsymAlgFiltration R)

/-- The antipode on `QSymAlgebra R` preserves the multiplicative unit $1$. -/
theorem antipode_one (R : Type*) [CommRing R] :
    HopfAlgebra.antipode R (1 : QSymAlgebra R) = 1 :=
  HopfAlgebra.antipode_one

/-- The counit on `QSymAlgebra R` is invariant under the antipode. -/
theorem counit_antipode {R : Type*} [CommRing R] (x : QSymAlgebra R) :
    counitAlgHom R (HopfAlgebra.antipode R x) = counitAlgHom R x := by
  rw [counitAlgHom_apply, counitAlgHom_apply, ← counit_apply, ← counit_apply]
  exact HopfAlgebra.counit_antipode x

/-- Non-cocommutativity witness on `QSymAlgebra R`: over any nontrivial commutative semiring,
$\tau(\Delta(M_{(1, 2)})) \ne \Delta(M_{(1, 2)})$. -/
theorem qsymComul_monomialQSymAlg_one_two_not_comm (R : Type*) [CommSemiring R] [Nontrivial R] :
    TensorProduct.comm R (QSymAlgebra R) (QSymAlgebra R)
        (qsymComul (monomialQSymAlg [(1 : ℕ+), 2] : QSymAlgebra R)) ≠
      qsymComul (monomialQSymAlg [(1 : ℕ+), 2] : QSymAlgebra R) := by
  intro hEq; have hcoord := congrArg (coeffMTensor [(2 : ℕ+)] [(1 : ℕ+)]) hEq
  have hlhs : coeffMTensor [(2 : ℕ+)] [(1 : ℕ+)]
      (TensorProduct.comm R (QSymAlgebra R) (QSymAlgebra R)
        (qsymComul (monomialQSymAlg [(1 : ℕ+), 2] : QSymAlgebra R))) = 1 := by
    rw [qsymComul_monomialQSymAlg]; simp [Finset.sum_range_succ]
  have hrhs : coeffMTensor [(2 : ℕ+)] [(1 : ℕ+)]
      (qsymComul (monomialQSymAlg [(1 : ℕ+), 2] : QSymAlgebra R)) = 0 := by
    rw [coeffMTensor_qsymComul, coeffMAlg_monomialQSymAlg]; simp
  rw [hlhs, hrhs] at hcoord; exact one_ne_zero hcoord

end FiltrationAndHopf

end NSym
