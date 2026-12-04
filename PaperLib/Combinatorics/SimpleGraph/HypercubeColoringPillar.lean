module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge-Colored Hypercubes and Monochromatic Induced Even Cycles

This module proves an Alon–Radoičić–Sudakov–Vondrák-type Ramsey theorem establishing that for
every number of colors $k \ge 1$ and every half-length $\ell \ge 6$ (Theorem 1.1 of Alon et al.
2006 additionally covers $\ell = 5$), all sufficiently high-dimensional $k$-edge-colored
hypercubes contain a monochromatic *induced* even cycle $C_{2\ell}$, together with an
unconditional $C_4 \hookrightarrow Q_2$ base case and a sharpness counterexample excluding $C_3$
in all dimensions.

## Main results

* `PaperLib.SimpleGraph.alon_radoicic_sudakov_vondrak_hypercube_induced_cycle`: for every `k ≥ 1`
  and `ℓ ≥ 6`, there exists `d₀` such that for all `d ≥ d₀`, every `k`-edge-coloring of
  `hypercubeGraph d` admits a monochromatic induced embedding of `cycleGraph (2 * ℓ)`.
* `PaperLib.SimpleGraph.nonempty_cycleGraph_four_embedding_hypercubeGraph_two`: base-case induced
  embedding of $C_4$ into the 2-dimensional hypercube $Q_2$.
* `PaperLib.SimpleGraph.isEmpty_cycleGraph_three_embedding_hypercubeGraph`: sharpness witness
  showing that $C_3$ never embeds into $Q_d$ for any dimension $d$.

## References

* N. Alon, R. Radoičić, B. Sudakov, and J. Vondrák, "A Ramsey-Type Result for the Hypercube",
  *J. Graph Theory* **53**:3 (2006), 196–208, Theorem 1.1, `doi:10.1002/jgt.20178`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset
open scoped BigOperators

/-! ### 1. Finite Multicolor Hypergraph Ramsey Theorem -/

private theorem exists_hypergraph_ramsey_aux :
    ∀ (r : ℕ) {C : ℕ} (ms : Fin C → ℕ),
      ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
        ∀ (col : Finset ℕ → Fin C),
          ∃ (c : Fin C) (T : Finset ℕ), T ⊆ S ∧ T.card = ms c ∧
            ∀ A ⊆ T, A.card = r → col A = c
  | 0, C, ms => by
    refine ⟨Finset.univ.sup ms, fun S hS col ↦ ?_⟩
    let c₀ : Fin C := col ∅
    have hle : ms c₀ ≤ S.card :=
      (Finset.le_sup (f := ms) (Finset.mem_univ c₀)).trans hS
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨c₀, T, hTS, hTcard, fun A _ hA0 ↦ by
      rw [Finset.card_eq_zero.mp hA0]⟩
  | r + 1, C, ms => by
    have hstrong : ∀ (M : ℕ) (ms : Fin C → ℕ), (∑ c : Fin C, ms c) = M →
        ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
          ∀ (col : Finset ℕ → Fin C),
            ∃ (c : Fin C) (T : Finset ℕ), T ⊆ S ∧ T.card = ms c ∧
              ∀ A ⊆ T, A.card = r + 1 → col A = c := by
      intro M
      induction M using Nat.strong_induction_on with
      | _ M ihM =>
        intro ms hM
        by_cases hsmall : ∃ c : Fin C, ms c ≤ r
        · obtain ⟨c₀, hc₀⟩ := hsmall
          refine ⟨ms c₀, fun S hS col ↦ ?_⟩
          obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
          refine ⟨c₀, T, hTS, hTcard, fun A hAT hAcard ↦ ?_⟩
          have := Finset.card_le_card hAT
          omega
        · push Not at hsmall
          have hprev : ∀ c : Fin C, ∃ N_c : ℕ, ∀ (S : Finset ℕ), N_c ≤ S.card →
              ∀ (col : Finset ℕ → Fin C),
                ∃ (c' : Fin C) (T : Finset ℕ), T ⊆ S ∧
                  T.card = Function.update ms c (ms c - 1) c' ∧
                  ∀ A ⊆ T, A.card = r + 1 → col A = c' := by
            intro c
            have hsum_lt : (∑ d : Fin C, Function.update ms c (ms c - 1) d) < M := by
              rw [← hM]
              refine Finset.sum_lt_sum (fun d _ ↦ ?_) ⟨c, Finset.mem_univ c, ?_⟩
              · by_cases hdc : d = c
                · subst hdc; simp
                · simp [hdc]
              · simp; have := hsmall c; omega
            exact ihM _ hsum_lt (Function.update ms c (ms c - 1)) rfl
          choose N_c hN_c using hprev
          obtain ⟨N_prev, hN_prev⟩ := exists_hypergraph_ramsey_aux r N_c
          refine ⟨N_prev + 1, fun S hS col ↦ ?_⟩
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hxS⟩ := hSne
          have hcard_erase : N_prev ≤ (S.erase x).card := by
            rw [Finset.card_erase_of_mem hxS]; omega
          obtain ⟨c₀, T₁, hT₁S, hT₁card, hT₁mono⟩ :=
            hN_prev (S.erase x) hcard_erase (fun B ↦ col (insert x B))
          obtain ⟨c, T₂, hT₂T₁, hT₂card, hT₂mono⟩ := hN_c c₀ T₁ hT₁card.ge col
          have hT₂S : T₂ ⊆ S := hT₂T₁.trans (hT₁S.trans (Finset.erase_subset x S))
          by_cases hcc : c = c₀
          · subst hcc
            have hxT₂ : x ∉ T₂ := fun h ↦
              (Finset.notMem_erase x S) (hT₁S (hT₂T₁ h))
            refine ⟨c, insert x T₂, Finset.insert_subset hxS hT₂S, ?_, fun A hA hAcard ↦ ?_⟩
            · rw [Finset.card_insert_of_notMem hxT₂, hT₂card]
              simp only [Function.update_self]
              have := hsmall c; omega
            · by_cases hxA : x ∈ A
              · have hsub : A.erase x ⊆ T₁ := fun y hy ↦ by
                  have hyA := Finset.mem_of_mem_erase hy
                  have hyne := Finset.ne_of_mem_erase hy
                  rcases Finset.mem_insert.mp (hA hyA) with rfl | hyT₂
                  · exact absurd rfl hyne
                  · exact hT₂T₁ hyT₂
                have hcard_er : (A.erase x).card = r := by
                  rw [Finset.card_erase_of_mem hxA, hAcard]; omega
                have hAeq : insert x (A.erase x) = A := Finset.insert_erase hxA
                rw [← hAeq]
                exact hT₁mono (A.erase x) hsub hcard_er
              · have hsub : A ⊆ T₂ := fun y hy ↦ by
                  rcases Finset.mem_insert.mp (hA hy) with rfl | hyT₂
                  · exact absurd hy hxA
                  · exact hyT₂
                exact hT₂mono A hsub hAcard
          · refine ⟨c, T₂, hT₂S, ?_, hT₂mono⟩
            simpa [Function.update, hcc] using hT₂card
    exact hstrong (∑ c : Fin C, ms c) ms rfl

private theorem exists_hypergraph_ramsey (r C m : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset ℕ), N ≤ S.card →
      ∀ (col : Finset ℕ → Fin C),
        ∃ (c : Fin C) (T : Finset ℕ), T ⊆ S ∧ T.card = m ∧
          ∀ A ⊆ T, A.card = r → col A = c :=
  exists_hypergraph_ramsey_aux r (fun _ : Fin C ↦ m)

/-! ### 2. Indicator Vectors and Hypercube Adjacency -/

private def vecOfFinset {d : ℕ} (S : Finset (Fin d)) : Fin d → Bool :=
  fun i ↦ decide (i ∈ S)

private theorem vecOfFinset_injective {d : ℕ} :
    Function.Injective (vecOfFinset (d := d)) := by
  intro A B h
  ext i
  have hi : decide (i ∈ A) = decide (i ∈ B) := congrFun h i
  simpa using hi

private theorem hypercubeGraph_adj_vecOfFinset_iff {d : ℕ} (A B : Finset (Fin d)) :
    (_root_.SimpleGraph.hypercubeGraph d).Adj (vecOfFinset A) (vecOfFinset B) ↔
      (A ⊆ B ∧ B.card = A.card + 1) ∨ (B ⊆ A ∧ A.card = B.card + 1) := by
  rw [_root_.SimpleGraph.hypercubeGraph_adj]
  constructor
  · rintro ⟨i, hne, hall⟩
    have hdiff : (i ∈ A ∧ i ∉ B) ∨ (i ∉ A ∧ i ∈ B) := by
      dsimp [vecOfFinset] at hne
      by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all
    rcases hdiff with ⟨hiA, hiB⟩ | ⟨hiA, hiB⟩
    · right
      have hBA : B ⊆ A := by
        intro j hjB
        by_cases hji : j = i
        · exact absurd (hji ▸ hjB) hiB
        · have hj := hall j hji
          dsimp [vecOfFinset] at hj
          simpa [hjB] using hj.symm
      have hAeq : A = insert i B := by
        ext j
        rw [Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hiA]
        · have hj := hall j hji
          dsimp [vecOfFinset] at hj
          simp only [hji, false_or]
          by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all
      exact ⟨hBA, by rw [hAeq, Finset.card_insert_of_notMem hiB]⟩
    · left
      have hAB : A ⊆ B := by
        intro j hjA
        by_cases hji : j = i
        · exact absurd (hji ▸ hjA) hiA
        · have hj := hall j hji
          dsimp [vecOfFinset] at hj
          simpa [hjA] using hj
      have hBeq : B = insert i A := by
        ext j
        rw [Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hiB]
        · have hj := hall j hji
          dsimp [vecOfFinset] at hj
          simp only [hji, false_or]
          by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;> simp_all
      exact ⟨hAB, by rw [hBeq, Finset.card_insert_of_notMem hiA]⟩
  · rintro (⟨hAB, hcard⟩ | ⟨hBA, hcard⟩)
    · have hsdiff : (B \ A).card = 1 := by
        rw [Finset.card_sdiff_of_subset hAB]; omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hiB : i ∈ B := (Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self i)).1
      have hiA : i ∉ A := (Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self i)).2
      refine ⟨i, by simp [vecOfFinset, hiA, hiB], fun j hji ↦ ?_⟩
      dsimp [vecOfFinset]
      by_cases hjA : j ∈ A
      · simp [hjA, hAB hjA]
      · have hjB : j ∉ B := fun hjB ↦ by
          have : j ∈ B \ A := Finset.mem_sdiff.mpr ⟨hjB, hjA⟩
          rw [hi_eq, Finset.mem_singleton] at this
          exact hji this
        simp [hjA, hjB]
    · have hsdiff : (A \ B).card = 1 := by
        rw [Finset.card_sdiff_of_subset hBA]; omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hiA : i ∈ A := (Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self i)).1
      have hiB : i ∉ B := (Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self i)).2
      refine ⟨i, by simp [vecOfFinset, hiA, hiB], fun j hji ↦ ?_⟩
      dsimp [vecOfFinset]
      by_cases hjB : j ∈ B
      · simp [hjB, hBA hjB]
      · have hjA : j ∉ A := fun hjA ↦ by
          have : j ∈ A \ B := Finset.mem_sdiff.mpr ⟨hjA, hjB⟩
          rw [hi_eq, Finset.mem_singleton] at this
          exact hji this
        simp [hjA, hjB]

/-! ### 3. Induced Cycle Construction in a 3-Bank Subcube -/

private lemma exists_tripartite_cycle_sets {ℓ : ℕ} (hℓ : 6 ≤ ℓ) :
    ∃ (A : Fin ℓ → Finset (Fin 3 × Fin ℓ))
      (α β γ : Fin ℓ → Fin ℓ),
      let B : Fin ℓ → Finset (Fin 3 × Fin ℓ) :=
        fun i ↦ {(0, α i), (1, β i), (2, γ i)}
      Function.Injective A ∧ Function.Injective B ∧
      (∀ i, (A i).card = 2) ∧
      (∀ i j : Fin ℓ, A i ⊆ B j ↔ j = i ∨ (j.1 + 1) % ℓ = i.1) := by
  have hmemB : ∀ (a b c : Fin ℓ) (p : Fin 3 × Fin ℓ),
      p ∈ ({(0, a), (1, b), (2, c)} : Finset (Fin 3 × Fin ℓ)) ↔
        p = (0, a) ∨ p = (1, b) ∨ p = (2, c) := by
    intro a b c p; simp
  have hpair_sub : ∀ (x y : Fin 3 × Fin ℓ) (a b c : Fin ℓ),
      ({x, y} : Finset (Fin 3 × Fin ℓ)) ⊆ {(0, a), (1, b), (2, c)} ↔
        (x = (0, a) ∨ x = (1, b) ∨ x = (2, c)) ∧ (y = (0, a) ∨ y = (1, b) ∨ y = (2, c)) := by
    intro x y a b c
    simp [Finset.insert_subset_iff]
  rcases Nat.even_or_odd ℓ with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even case: `ℓ = m + m` with `m ≥ 3`
    have hm3 : 3 ≤ m := by omega
    let f0 : Fin ℓ := ⟨0, by omega⟩
    let α : Fin ℓ → Fin ℓ := fun t ↦
      if t.1 % 2 = 0 then ⟨t.1 / 2, by omega⟩
      else ⟨(t.1 / 2 + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    let β : Fin ℓ → Fin ℓ := fun t ↦ ⟨t.1 / 2, by omega⟩
    let γ : Fin ℓ → Fin ℓ := fun _ ↦ f0
    let A : Fin ℓ → Finset (Fin 3 × Fin ℓ) := fun i ↦
      if i.1 % 2 = 0 then {(0, ⟨i.1 / 2, by omega⟩), (2, f0)}
      else {(1, ⟨i.1 / 2, by omega⟩), (2, f0)}
    refine ⟨A, α, β, γ, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ heq
      dsimp only [A] at heq
      split_ifs at heq with h1 h2 h2
      · have hmem : (0, (⟨i₁.1 / 2, by omega⟩ : Fin ℓ)) ∈
            ({(0, ⟨i₂.1 / 2, by omega⟩), (2, f0)} : Finset (Fin 3 × Fin ℓ)) :=
          heq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at hmem
        rcases hmem with ⟨_, hdiv⟩ | ⟨h02, _⟩
        · exact Fin.ext (by omega)
        · exact absurd h02 (by decide)
      · have hmem : (0, (⟨i₁.1 / 2, by omega⟩ : Fin ℓ)) ∈
            ({(1, ⟨i₂.1 / 2, by omega⟩), (2, f0)} : Finset (Fin 3 × Fin ℓ)) :=
          heq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · have hmem : (1, (⟨i₁.1 / 2, by omega⟩ : Fin ℓ)) ∈
            ({(0, ⟨i₂.1 / 2, by omega⟩), (2, f0)} : Finset (Fin 3 × Fin ℓ)) :=
          heq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      · have hmem : (1, (⟨i₁.1 / 2, by omega⟩ : Fin ℓ)) ∈
            ({(1, ⟨i₂.1 / 2, by omega⟩), (2, f0)} : Finset (Fin 3 × Fin ℓ)) :=
          heq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at hmem
        rcases hmem with ⟨_, hdiv⟩ | ⟨h12, _⟩
        · exact Fin.ext (by omega)
        · exact absurd h12 (by decide)
    · intro t₁ t₂ heq
      dsimp only at heq
      have hα : α t₁ = α t₂ := by
        have hmem : (0, α t₁) ∈ ({(0, α t₂), (1, β t₂), (2, γ t₂)} : Finset (Fin 3 × Fin ℓ)) :=
          heq ▸ Finset.mem_insert_self _ _
        simp only [hmemB, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      have hβ : β t₁ = β t₂ := by
        have hmem : (1, β t₁) ∈ ({(0, α t₂), (1, β t₂), (2, γ t₂)} : Finset (Fin 3 × Fin ℓ)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        simp only [hmemB, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact h
        · exact absurd h (by decide)
      have hdiv : t₁.1 / 2 = t₂.1 / 2 := congrArg Fin.val hβ
      have hαv := congrArg Fin.val hα
      dsimp only [α] at hαv
      have ht1 : t₁.1 < ℓ := t₁.2
      have ht2 : t₂.1 < ℓ := t₂.2
      split_ifs at hαv with h1 h2 h2
      · exact Fin.ext (by omega)
      · exfalso
        dsimp only at hαv
        have hlt : t₂.1 / 2 < m := by omega
        by_cases hlast : t₂.1 / 2 + 1 = m
        · rw [hlast, Nat.mod_self] at hαv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hαv; omega
      · exfalso
        dsimp only at hαv
        have hlt : t₁.1 / 2 < m := by omega
        by_cases hlast : t₁.1 / 2 + 1 = m
        · rw [hlast, Nat.mod_self] at hαv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hαv; omega
      · exact Fin.ext (by omega)
    · intro i
      dsimp only [A]
      split_ifs <;> rw [Finset.card_pair] <;> simp
    · intro i j
      dsimp only [A]
      have hi : i.1 < ℓ := i.2
      have hj : j.1 < ℓ := j.2
      split_ifs with hip
      · rw [hpair_sub]
        have hα_iff : (⟨i.1 / 2, by omega⟩ : Fin ℓ) = α j ↔
            j = i ∨ (j.1 + 1) % ℓ = i.1 := by
          rw [Fin.ext_iff, Fin.ext_iff]
          dsimp only [α]
          split_ifs with hjp
          · dsimp only
            constructor
            · intro h; left; omega
            · rintro (h | h)
              · omega
              · exfalso
                have hmod : (j.1 + 1) % ℓ = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
                omega
          · dsimp only
            constructor
            · intro h
              right
              by_cases hlast : j.1 + 1 = ℓ
              · rw [hlast, Nat.mod_self]
                have hjdiv : j.1 / 2 + 1 = m := by omega
                rw [hjdiv, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)]
                have hjdiv : j.1 / 2 + 1 < m := by omega
                rw [Nat.mod_eq_of_lt hjdiv] at h; omega
            · rintro (h | h)
              · omega
              · by_cases hlast : j.1 + 1 = ℓ
                · rw [hlast, Nat.mod_self] at h
                  have hjdiv : j.1 / 2 + 1 = m := by omega
                  rw [hjdiv, Nat.mod_self]; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h
                  have hjdiv : j.1 / 2 + 1 < m := by omega
                  rw [Nat.mod_eq_of_lt hjdiv]; omega
        rw [← hα_iff]
        simp [γ]
      · rw [hpair_sub]
        have hβ_iff : (⟨i.1 / 2, by omega⟩ : Fin ℓ) = β j ↔
            j = i ∨ (j.1 + 1) % ℓ = i.1 := by
          rw [Fin.ext_iff, Fin.ext_iff]
          dsimp only [β]
          constructor
          · intro h
            by_cases hjp : j.1 % 2 = 0
            · right
              have hlt : j.1 + 1 < ℓ := by omega
              rw [Nat.mod_eq_of_lt hlt]; omega
            · left; omega
          · rintro (h | h)
            · omega
            · by_cases hlast : j.1 + 1 = ℓ
              · rw [hlast, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        rw [← hβ_iff]
        simp [γ]
  · -- Odd case: `ℓ = 2 * m + 1` with `m ≥ 3`
    have hm3 : 3 ≤ m := by omega
    let f0 : Fin ℓ := ⟨0, by omega⟩
    let f1 : Fin ℓ := ⟨1, by omega⟩
    let f2 : Fin ℓ := ⟨2, by omega⟩
    let fm2 : Fin ℓ := ⟨m - 2, by omega⟩
    let α : Fin ℓ → Fin ℓ := fun t ↦
      if t.1 = 0 then f0
      else if t.1 < 2 * m - 3 then
        if t.1 % 2 = 1 then ⟨(t.1 - 1) / 2, by omega⟩ else ⟨t.1 / 2, by omega⟩
      else if t.1 < 2 * m then fm2
      else f0
    let β : Fin ℓ → Fin ℓ := fun t ↦
      if t.1 = 0 then f0
      else if t.1 < 2 * m - 3 then
        if t.1 % 2 = 1 then ⟨(t.1 + 1) / 2, by omega⟩ else ⟨t.1 / 2, by omega⟩
      else if t.1 = 2 * m - 3 then fm2
      else f0
    let γ : Fin ℓ → Fin ℓ := fun t ↦
      if t.1 < 2 * m - 3 then f0
      else if t.1 < 2 * m - 1 then f1
      else f2
    let A : Fin ℓ → Finset (Fin 3 × Fin ℓ) := fun i ↦
      if i.1 = 0 then {(0, f0), (1, f0)}
      else if i.1 < 2 * m - 3 then
        if i.1 % 2 = 1 then {(0, ⟨(i.1 - 1) / 2, by omega⟩), (2, f0)}
        else {(1, ⟨i.1 / 2, by omega⟩), (2, f0)}
      else if i.1 = 2 * m - 3 then {(0, fm2), (1, fm2)}
      else if i.1 = 2 * m - 2 then {(0, fm2), (2, f1)}
      else if i.1 = 2 * m - 1 then {(0, fm2), (1, f0)}
      else {(1, f0), (2, f2)}
    have hpair01 : ∀ u v j : Fin ℓ,
        ({(0, u), (1, v)} : Finset (Fin 3 × Fin ℓ)) ⊆ {(0, α j), (1, β j), (2, γ j)} ↔
          u.1 = (α j).1 ∧ v.1 = (β j).1 := by
      intro u v j; rw [hpair_sub]; simp [Fin.ext_iff]
    have hpair02 : ∀ u v j : Fin ℓ,
        ({(0, u), (2, v)} : Finset (Fin 3 × Fin ℓ)) ⊆ {(0, α j), (1, β j), (2, γ j)} ↔
          u.1 = (α j).1 ∧ v.1 = (γ j).1 := by
      intro u v j; rw [hpair_sub]; simp [Fin.ext_iff]
    have hpair12 : ∀ u v j : Fin ℓ,
        ({(1, u), (2, v)} : Finset (Fin 3 × Fin ℓ)) ⊆ {(0, α j), (1, β j), (2, γ j)} ↔
          u.1 = (β j).1 ∧ v.1 = (γ j).1 := by
      intro u v j; rw [hpair_sub]; simp [Fin.ext_iff]
    have hsub_iff : ∀ i j : Fin ℓ, A i ⊆ {(0, α j), (1, β j), (2, γ j)} ↔
        j = i ∨ (j.1 + 1) % ℓ = i.1 := by
      intro i j
      have hi : i.1 < ℓ := i.2
      have hj : j.1 < ℓ := j.2
      rw [Fin.ext_iff]
      have hαv : (α j).1 =
          if j.1 = 0 then 0
          else if j.1 < 2 * m - 3 then
            if j.1 % 2 = 1 then (j.1 - 1) / 2 else j.1 / 2
          else if j.1 < 2 * m then m - 2
          else 0 := by
        dsimp only [α, f0, fm2]; split_ifs <;> rfl
      have hβv : (β j).1 =
          if j.1 = 0 then 0
          else if j.1 < 2 * m - 3 then
            if j.1 % 2 = 1 then (j.1 + 1) / 2 else j.1 / 2
          else if j.1 = 2 * m - 3 then m - 2
          else 0 := by
        dsimp only [β, f0, fm2]; split_ifs <;> rfl
      have hγv : (γ j).1 =
          if j.1 < 2 * m - 3 then 0
          else if j.1 < 2 * m - 1 then 1
          else 2 := by
        dsimp only [γ, f0, f1, f2]; split_ifs <;> rfl
      have hmod_cases : (j.1 + 1) % ℓ = if j.1 = 2 * m then 0 else j.1 + 1 := by
        split_ifs with h
        · rw [show j.1 + 1 = ℓ by omega, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hfin0 : f0.1 = 0 := rfl
      have hfin1 : f1.1 = 1 := rfl
      have hfin2 : f2.1 = 2 := rfl
      have hfinm2 : fm2.1 = m - 2 := rfl
      have hj_cases :
          j.1 = 0 ∨
          (0 < j.1 ∧ j.1 < 2 * m - 3 ∧ j.1 % 2 = 1) ∨
          (0 < j.1 ∧ j.1 < 2 * m - 3 ∧ j.1 % 2 = 0) ∨
          j.1 = 2 * m - 3 ∨
          j.1 = 2 * m - 2 ∨
          j.1 = 2 * m - 1 ∨
          j.1 = 2 * m := by omega
      have hi_cases :
          i.1 = 0 ∨
          (0 < i.1 ∧ i.1 < 2 * m - 3 ∧ i.1 % 2 = 1) ∨
          (0 < i.1 ∧ i.1 < 2 * m - 3 ∧ i.1 % 2 = 0) ∨
          i.1 = 2 * m - 3 ∨
          i.1 = 2 * m - 2 ∨
          i.1 = 2 * m - 1 ∨
          i.1 = 2 * m := by omega
      -- Compute `(α j).1, (β j).1, (γ j).1, (j.1 + 1) % ℓ` in all 7 cases of `j`
      have hj_val :
          (j.1 = 0 ∧ (α j).1 = 0 ∧ (β j).1 = 0 ∧ (γ j).1 = 0 ∧ (j.1 + 1) % ℓ = 1) ∨
          (0 < j.1 ∧ j.1 < 2 * m - 3 ∧ j.1 % 2 = 1 ∧ (α j).1 = (j.1 - 1) / 2 ∧
            (β j).1 = (j.1 + 1) / 2 ∧ (γ j).1 = 0 ∧ (j.1 + 1) % ℓ = j.1 + 1) ∨
          (0 < j.1 ∧ j.1 < 2 * m - 3 ∧ j.1 % 2 = 0 ∧ (α j).1 = j.1 / 2 ∧
            (β j).1 = j.1 / 2 ∧ (γ j).1 = 0 ∧ (j.1 + 1) % ℓ = j.1 + 1) ∨
          (j.1 = 2 * m - 3 ∧ (α j).1 = m - 2 ∧ (β j).1 = m - 2 ∧ (γ j).1 = 1 ∧
            (j.1 + 1) % ℓ = 2 * m - 2) ∨
          (j.1 = 2 * m - 2 ∧ (α j).1 = m - 2 ∧ (β j).1 = 0 ∧ (γ j).1 = 1 ∧
            (j.1 + 1) % ℓ = 2 * m - 1) ∨
          (j.1 = 2 * m - 1 ∧ (α j).1 = m - 2 ∧ (β j).1 = 0 ∧ (γ j).1 = 2 ∧
            (j.1 + 1) % ℓ = 2 * m) ∨
          (j.1 = 2 * m ∧ (α j).1 = 0 ∧ (β j).1 = 0 ∧ (γ j).1 = 2 ∧
            (j.1 + 1) % ℓ = 0) := by
        rcases hj_cases with hj0 | ⟨hj1, hj2, hj3⟩ | ⟨hj1, hj2, hj3⟩ | hj0 | hj0 | hj0 | hj0
        · exact Or.inl ⟨hj0,
            by rw [hαv]; simp only [hj0, ↓reduceIte],
            by rw [hβv]; simp only [hj0, ↓reduceIte],
            by rw [hγv]; simp only [show j.1 < 2 * m - 3 by omega, ↓reduceIte],
            by rw [hmod_cases]; simp only [show ¬j.1 = 2 * m by omega, ↓reduceIte]; omega⟩
        · exact Or.inr (Or.inl ⟨hj1, hj2, hj3,
            by rw [hαv]; simp only [show ¬j.1 = 0 by omega, hj2, hj3, ↓reduceIte],
            by rw [hβv]; simp only [show ¬j.1 = 0 by omega, hj2, hj3, ↓reduceIte],
            by rw [hγv]; simp only [hj2, ↓reduceIte],
            by rw [hmod_cases]; simp only [show ¬j.1 = 2 * m by omega, ↓reduceIte]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hj1, hj2, hj3,
            by rw [hαv]; simp only [show ¬j.1 = 0 by omega, hj2,
              show ¬j.1 % 2 = 1 by omega, ↓reduceIte],
            by rw [hβv]; simp only [show ¬j.1 = 0 by omega, hj2,
              show ¬j.1 % 2 = 1 by omega, ↓reduceIte],
            by rw [hγv]; simp only [hj2, ↓reduceIte],
            by rw [hmod_cases]; simp only [show ¬j.1 = 2 * m by omega, ↓reduceIte]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj0,
            by rw [hαv]; simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega,
              show j.1 < 2 * m by omega, ↓reduceIte],
            by rw [hβv]
               simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega, ↓reduceIte]
               simp only [hj0, ↓reduceIte],
            by rw [hγv]; simp only [show ¬j.1 < 2 * m - 3 by omega,
              show j.1 < 2 * m - 1 by omega, ↓reduceIte],
            by rw [hmod_cases]; simp only [show ¬j.1 = 2 * m by omega, ↓reduceIte]; omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj0,
            by rw [hαv]; simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega,
              show j.1 < 2 * m by omega, ↓reduceIte],
            by rw [hβv]; simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega,
              show ¬j.1 = 2 * m - 3 by omega, ↓reduceIte],
            by rw [hγv]; simp only [show ¬j.1 < 2 * m - 3 by omega,
              show j.1 < 2 * m - 1 by omega, ↓reduceIte],
            by rw [hmod_cases]; simp only [show ¬j.1 = 2 * m by omega, ↓reduceIte]; omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj0,
            by rw [hαv]; simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega,
              show j.1 < 2 * m by omega, ↓reduceIte],
            by rw [hβv]; simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega,
              show ¬j.1 = 2 * m - 3 by omega, ↓reduceIte],
            by rw [hγv]; simp only [show ¬j.1 < 2 * m - 3 by omega,
              show ¬j.1 < 2 * m - 1 by omega, ↓reduceIte],
            by rw [hmod_cases]; simp only [show ¬j.1 = 2 * m by omega, ↓reduceIte]; omega⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hj0,
            by rw [hαv]; simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega,
              show ¬j.1 < 2 * m by omega, ↓reduceIte],
            by rw [hβv]; simp only [show ¬j.1 = 0 by omega, show ¬j.1 < 2 * m - 3 by omega,
              show ¬j.1 = 2 * m - 3 by omega, ↓reduceIte],
            by rw [hγv]; simp only [show ¬j.1 < 2 * m - 3 by omega,
              show ¬j.1 < 2 * m - 1 by omega, ↓reduceIte],
            by rw [hmod_cases]; simp only [hj0, ↓reduceIte]⟩)))))
      rcases hi_cases with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h | h | h | h
      · have hA : A i = {(0, f0), (1, f0)} := by dsimp only [A]; simp only [h, ↓reduceIte]
        rw [hA, hpair01, hfin0]
        rcases hj_val with ⟨_, ha, hb, _, hd⟩ | ⟨_, _, _, ha, hb, _, hd⟩ |
          ⟨_, _, _, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ |
          ⟨_, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ <;>
        exact ⟨fun ⟨_, _⟩ ↦ by omega,
          fun h' ↦ by rcases h' with h' | h' <;> exact ⟨by omega, by omega⟩⟩
      · have hA : A i = {(0, ⟨(i.1 - 1) / 2, by omega⟩), (2, f0)} := by
          dsimp only [A]; simp only [show ¬i.1 = 0 by omega, h2, h3, ↓reduceIte]
        rw [hA, hpair02, hfin0]
        dsimp only
        rcases hj_val with ⟨_, ha, _, hc, hd⟩ | ⟨_, _, _, ha, _, hc, hd⟩ |
          ⟨_, _, _, ha, _, hc, hd⟩ | ⟨_, ha, _, hc, hd⟩ | ⟨_, ha, _, hc, hd⟩ |
          ⟨_, ha, _, hc, hd⟩ | ⟨_, ha, _, hc, hd⟩ <;>
        exact ⟨fun ⟨_, _⟩ ↦ by omega,
          fun h' ↦ by rcases h' with h' | h' <;> exact ⟨by omega, by omega⟩⟩
      · have hA : A i = {(1, ⟨i.1 / 2, by omega⟩), (2, f0)} := by
          dsimp only [A]
          simp only [show ¬i.1 = 0 by omega, h2, show ¬i.1 % 2 = 1 by omega, ↓reduceIte]
        rw [hA, hpair12, hfin0]
        dsimp only
        rcases hj_val with ⟨_, _, hb, hc, hd⟩ | ⟨_, _, _, _, hb, hc, hd⟩ |
          ⟨_, _, _, _, hb, hc, hd⟩ | ⟨_, _, hb, hc, hd⟩ | ⟨_, _, hb, hc, hd⟩ |
          ⟨_, _, hb, hc, hd⟩ | ⟨_, _, hb, hc, hd⟩ <;>
        exact ⟨fun ⟨_, _⟩ ↦ by omega,
          fun h' ↦ by rcases h' with h' | h' <;> exact ⟨by omega, by omega⟩⟩
      · have hA : A i = {(0, fm2), (1, fm2)} := by
          dsimp only [A]
          simp only [show ¬i.1 = 0 by omega, show ¬i.1 < 2 * m - 3 by omega, ↓reduceIte]
          simp only [h, ↓reduceIte]
        rw [hA, hpair01, hfinm2]
        rcases hj_val with ⟨_, ha, hb, _, hd⟩ | ⟨_, _, _, ha, hb, _, hd⟩ |
          ⟨_, _, _, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ |
          ⟨_, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ <;>
        exact ⟨fun ⟨_, _⟩ ↦ by omega,
          fun h' ↦ by rcases h' with h' | h' <;> exact ⟨by omega, by omega⟩⟩
      · have hA : A i = {(0, fm2), (2, f1)} := by
          dsimp only [A]
          simp only [show ¬i.1 = 0 by omega, show ¬i.1 < 2 * m - 3 by omega,
            show ¬i.1 = 2 * m - 3 by omega, ↓reduceIte]
          simp only [h, ↓reduceIte]
        rw [hA, hpair02, hfinm2, hfin1]
        rcases hj_val with ⟨_, ha, _, hc, hd⟩ | ⟨_, _, _, ha, _, hc, hd⟩ |
          ⟨_, _, _, ha, _, hc, hd⟩ | ⟨_, ha, _, hc, hd⟩ | ⟨_, ha, _, hc, hd⟩ |
          ⟨_, ha, _, hc, hd⟩ | ⟨_, ha, _, hc, hd⟩ <;>
        exact ⟨fun ⟨_, _⟩ ↦ by omega,
          fun h' ↦ by rcases h' with h' | h' <;> exact ⟨by omega, by omega⟩⟩
      · have hA : A i = {(0, fm2), (1, f0)} := by
          dsimp only [A]
          simp only [show ¬i.1 = 0 by omega, show ¬i.1 < 2 * m - 3 by omega,
            show ¬i.1 = 2 * m - 3 by omega, show ¬i.1 = 2 * m - 2 by omega, ↓reduceIte]
          simp only [h, ↓reduceIte]
        rw [hA, hpair01, hfinm2, hfin0]
        rcases hj_val with ⟨_, ha, hb, _, hd⟩ | ⟨_, _, _, ha, hb, _, hd⟩ |
          ⟨_, _, _, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ |
          ⟨_, ha, hb, _, hd⟩ | ⟨_, ha, hb, _, hd⟩ <;>
        exact ⟨fun ⟨_, _⟩ ↦ by omega,
          fun h' ↦ by rcases h' with h' | h' <;> exact ⟨by omega, by omega⟩⟩
      · have hA : A i = {(1, f0), (2, f2)} := by
          dsimp only [A]
          simp only [show ¬i.1 = 0 by omega, show ¬i.1 < 2 * m - 3 by omega,
            show ¬i.1 = 2 * m - 3 by omega, show ¬i.1 = 2 * m - 2 by omega,
            show ¬i.1 = 2 * m - 1 by omega, ↓reduceIte]
        rw [hA, hpair12, hfin0, hfin2]
        rcases hj_val with ⟨_, _, hb, hc, hd⟩ | ⟨_, _, _, _, hb, hc, hd⟩ |
          ⟨_, _, _, _, hb, hc, hd⟩ | ⟨_, _, hb, hc, hd⟩ | ⟨_, _, hb, hc, hd⟩ |
          ⟨_, _, hb, hc, hd⟩ | ⟨_, _, hb, hc, hd⟩ <;>
        exact ⟨fun ⟨_, _⟩ ↦ by omega,
          fun h' ↦ by rcases h' with h' | h' <;> exact ⟨by omega, by omega⟩⟩
    refine ⟨A, α, β, γ, ?_, ?_, ?_, hsub_iff⟩
    · -- Injectivity of `A` from `hsub_iff`: `A i₁ = A i₂` implies same subset-neighbors in `B`!
      intro i₁ i₂ heq
      have h1 : i₁ = i₂ ∨ (i₁.1 + 1) % ℓ = i₂.1 :=
        (hsub_iff i₂ i₁).mp (heq ▸ (hsub_iff i₁ i₁).mpr (Or.inl rfl))
      have h2 : i₂ = i₁ ∨ (i₂.1 + 1) % ℓ = i₁.1 :=
        (hsub_iff i₁ i₂).mp (heq.symm ▸ (hsub_iff i₂ i₂).mpr (Or.inl rfl))
      rcases h1 with rfl | h1
      · rfl
      · rcases h2 with rfl | h2
        · rfl
        · exfalso
          have hi1 : i₁.1 < ℓ := i₁.2
          have hi2 : i₂.1 < ℓ := i₂.2
          by_cases h1last : i₁.1 + 1 = ℓ <;> by_cases h2last : i₂.1 + 1 = ℓ
          · rw [h1last, Nat.mod_self] at h1; omega
          · rw [h1last, Nat.mod_self] at h1
            rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          · rw [h2last, Nat.mod_self] at h2
            rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1 h2; omega
    · -- Injectivity of `B` from `hsub_iff`
      intro j₁ j₂ heq
      dsimp only at heq
      have h1 : j₂ = j₁ ∨ (j₂.1 + 1) % ℓ = j₁.1 :=
        (hsub_iff j₁ j₂).mp (heq ▸ (hsub_iff j₁ j₁).mpr (Or.inl rfl))
      have h2 : j₁ = j₂ ∨ (j₁.1 + 1) % ℓ = j₂.1 :=
        (hsub_iff j₂ j₁).mp (heq.symm ▸ (hsub_iff j₂ j₂).mpr (Or.inl rfl))
      rcases h1 with rfl | h1
      · rfl
      · rcases h2 with rfl | h2
        · rfl
        · exfalso
          have hj1 : j₁.1 < ℓ := j₁.2
          have hj2 : j₂.1 < ℓ := j₂.2
          by_cases h1last : j₁.1 + 1 = ℓ <;> by_cases h2last : j₂.1 + 1 = ℓ
          · rw [h1last, Nat.mod_self] at h2; omega
          · rw [h1last, Nat.mod_self] at h2
            rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [h2last, Nat.mod_self] at h1
            rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1 h2; omega
    · intro i
      dsimp only [A]
      split_ifs <;> rw [Finset.card_pair] <;> simp

/-! ### 4. Alon–Radoičić–Sudakov–Vondrák Hypercube Induced Cycle Theorem -/

/-- **Alon–Radoičić–Sudakov–Vondrák hypercube monochromatic induced even cycle theorem**
(N. Alon, R. Radoičić, B. Sudakov, and J. Vondrák, "A Ramsey-Type Result for the Hypercube",
*J. Graph Theory* **53**:3 (2006), 196–208, Theorem 1.1, which additionally covers `ℓ = 5`): for
every `k ≥ 1` and `ℓ ≥ 6`, there exists a dimension threshold `d₀` such that for every `d ≥ d₀`
and every `k`-coloring of the unordered vertex pairs of `hypercubeGraph d`, some induced
`cycleGraph (2 * ℓ)` subgraph of `hypercubeGraph d` is monochromatic. -/
theorem alon_radoicic_sudakov_vondrak_hypercube_induced_cycle
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 6 ≤ ℓ) :
    ∃ d₀ : ℕ, ∀ ⦃d : ℕ⦄, d₀ ≤ d → ∀ color : Sym2 (Fin d → Bool) → Fin k,
      ∃ (c₀ : Fin k) (emb : cycleGraph (2 * ℓ) ↪g _root_.SimpleGraph.hypercubeGraph d),
        ∀ u v : Fin (2 * ℓ), (cycleGraph (2 * ℓ)).Adj u v → color s(emb u, emb v) = c₀ := by
  let s : ℕ := 2 * k
  let C : ℕ := Fintype.card (Fin (s + 1) → Fin k)
  let M : ℕ := 2 * k + 3 * ℓ + 4
  obtain ⟨d₀, hd₀⟩ := exists_hypergraph_ramsey (s + 1) C M
  refine ⟨d₀, fun d hd color ↦ ?_⟩
  let eCol : (Fin (s + 1) → Fin k) ≃ Fin C := Fintype.equivFin (Fin (s + 1) → Fin k)
  let cDefault : Fin k := ⟨0, hk⟩
  let toFinD (T : Finset ℕ) : Finset (Fin d) :=
    Finset.univ.filter (fun i : Fin d ↦ i.1 ∈ T)
  let rankCol (T : Finset ℕ) : Fin C :=
    eCol fun p : Fin (s + 1) ↦
      if hcard : (toFinD T).card = s + 1 then
        let x := (toFinD T).orderEmbOfFin hcard p
        color s(vecOfFinset ((toFinD T).erase x), vecOfFinset (toFinD T))
      else cDefault
  have hrange_card : d₀ ≤ (Finset.range d).card := by rw [Finset.card_range]; exact hd
  obtain ⟨colCode, X, hXsub, hXcard, hXmono⟩ := hd₀ (Finset.range d) hrange_card rankCol
  let χ : Fin (s + 1) → Fin k := eCol.symm colCode
  -- Pigeonhole on `2 * k + 1` ranks with `k` colors yields a color `c₀` occurring at least 3 times
  have hsum_fib : (∑ c : Fin k, (Finset.univ.filter fun p : Fin (s + 1) ↦ χ p = c).card) =
      2 * k + 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := χ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hex3 : ∃ c₀ : Fin k, 3 ≤ (Finset.univ.filter fun p : Fin (s + 1) ↦ χ p = c₀).card := by
    by_contra hall
    push Not at hall
    have hle : (∑ c : Fin k, (Finset.univ.filter fun p : Fin (s + 1) ↦ χ p = c).card) ≤
        ∑ _c : Fin k, 2 := Finset.sum_le_sum fun c _ ↦ by have := hall c; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨c₀, hc₀⟩ := hex3
  have hex_p : ∃ p₁ p₂ p₃ : Fin (s + 1),
      p₁.1 < p₂.1 ∧ p₂.1 < p₃.1 ∧ χ p₁ = c₀ ∧ χ p₂ = c₀ ∧ χ p₃ = c₀ := by
    let F := Finset.univ.filter fun p : Fin (s + 1) ↦ χ p = c₀
    have hFcard : 3 ≤ F.card := hc₀
    let fEmb := F.orderEmbOfFin rfl
    refine ⟨fEmb ⟨0, by omega⟩, fEmb ⟨1, by omega⟩, fEmb ⟨2, by omega⟩,
      fEmb.strictMono (show (⟨0, by omega⟩ : Fin F.card) < ⟨1, by omega⟩ by simp [Fin.lt_def]),
      fEmb.strictMono (show (⟨1, by omega⟩ : Fin F.card) < ⟨2, by omega⟩ by simp [Fin.lt_def]),
      (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl ⟨0, by omega⟩)).2,
      (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl ⟨1, by omega⟩)).2,
      (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl ⟨2, by omega⟩)).2⟩
  obtain ⟨p₁, p₂, p₃, hp12, hp23, hχ1, hχ2, hχ3⟩ := hex_p
  have hp3lt : p₃.1 < s + 1 := p₃.2
  -- Order-embed `Fin M` into `Fin d` via `X ⊆ range d`
  have hex_g : ∃ g : Fin M ↪o Fin d, ∀ t : Fin M, (g t).1 ∈ X := by
    let xOrd := X.orderEmbOfFin hXcard
    have hxLt : ∀ t : Fin M, xOrd t < d := fun t ↦
      Finset.mem_range.mp (hXsub (X.orderEmbOfFin_mem hXcard t))
    exact ⟨{ toFun := fun t ↦ ⟨xOrd t, hxLt t⟩
             inj' := fun t₁ t₂ h ↦ xOrd.injective (congrArg Fin.val h)
             map_rel_iff' := fun {t₁ t₂} ↦ xOrd.map_rel_iff },
      fun t ↦ X.orderEmbOfFin_mem hXcard t⟩
  obtain ⟨g, hg_mem⟩ := hex_g
  -- Index blocks in `Fin M`: `P0`, `L`, `P1`, `C`, `P2`, `R`, `P3`
  let padIdx : Finset (Fin M) := Finset.univ.filter fun t : Fin M ↦
    t.1 < p₁.1 ∨
    (p₁.1 + ℓ ≤ t.1 ∧ t.1 < p₂.1 - 1 + ℓ) ∨
    (p₂.1 - 1 + 2 * ℓ ≤ t.1 ∧ t.1 < p₃.1 - 2 + 2 * ℓ) ∨
    (p₃.1 - 2 + 3 * ℓ ≤ t.1 ∧ t.1 < 2 * k - 2 + 3 * ℓ)
  let bankIdx : Fin 3 × Fin ℓ → Fin M := fun p ↦
    if p.1.1 = 0 then ⟨p₁.1 + p.2.1, by omega⟩
    else if p.1.1 = 1 then ⟨p₂.1 - 1 + ℓ + p.2.1, by omega⟩
    else ⟨p₃.1 - 2 + 2 * ℓ + p.2.1, by omega⟩
  have hbank0 : ∀ j : Fin ℓ, (bankIdx (0, j)).1 = p₁.1 + j.1 := fun _ ↦ rfl
  have hbank1 : ∀ j : Fin ℓ, (bankIdx (1, j)).1 = p₂.1 - 1 + ℓ + j.1 := fun _ ↦ rfl
  have hbank2 : ∀ j : Fin ℓ, (bankIdx (2, j)).1 = p₃.1 - 2 + 2 * ℓ + j.1 := fun _ ↦ rfl
  have hfin3 : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  have hbank_inj : Function.Injective bankIdx := by
    rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq
    have hv := congrArg Fin.val heq
    have hj1 := j₁.2; have hj2 := j₂.2
    rcases hfin3 b₁ with rfl | rfl | rfl <;> rcases hfin3 b₂ with rfl | rfl | rfl <;>
      simp only [hbank0, hbank1, hbank2] at hv
    · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · omega
    · omega
    · omega
    · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · omega
    · omega
    · omega
    · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  have hbank_not_pad : ∀ p : Fin 3 × Fin ℓ, bankIdx p ∉ padIdx := by
    rintro ⟨b, j⟩ hmem
    simp only [padIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hj := j.2
    rcases hfin3 b with rfl | rfl | rfl <;>
      simp only [hbank0, hbank1, hbank2] at hmem <;> omega
  have hpad_card : padIdx.card = 2 * k - 2 := by
    let P0 := Finset.univ.filter fun t : Fin M ↦ t.1 < p₁.1
    let P1 := Finset.univ.filter fun t : Fin M ↦ p₁.1 + ℓ ≤ t.1 ∧ t.1 < p₂.1 - 1 + ℓ
    let P2 := Finset.univ.filter fun t : Fin M ↦ p₂.1 - 1 + 2 * ℓ ≤ t.1 ∧ t.1 < p₃.1 - 2 + 2 * ℓ
    let P3 := Finset.univ.filter fun t : Fin M ↦ p₃.1 - 2 + 3 * ℓ ≤ t.1 ∧ t.1 < 2 * k - 2 + 3 * ℓ
    have hcard_Ico : ∀ a b : ℕ, a ≤ b → b ≤ M →
        (Finset.univ.filter fun t : Fin M ↦ a ≤ t.1 ∧ t.1 < b).card = b - a := by
      intro a b hab hbM
      have hbij : Finset.card (Finset.univ.filter fun t : Fin M ↦ a ≤ t.1 ∧ t.1 < b) =
          (Finset.Ico a b).card := by
        refine Finset.card_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_)
          (fun t₁ _ t₂ _ h ↦ Fin.ext h) (fun n hn ↦ ?_)
        · exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2
        · obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hn
          exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have h0 : P0.card = p₁.1 := by
      simpa [P0] using hcard_Ico 0 p₁.1 (Nat.zero_le _) (by omega)
    have h1 : P1.card = p₂.1 - 1 - p₁.1 := by
      have := hcard_Ico (p₁.1 + ℓ) (p₂.1 - 1 + ℓ) (by omega) (by omega)
      simpa [P1, show p₂.1 - 1 + ℓ - (p₁.1 + ℓ) = p₂.1 - 1 - p₁.1 by omega] using this
    have h2 : P2.card = p₃.1 - 1 - p₂.1 := by
      have := hcard_Ico (p₂.1 - 1 + 2 * ℓ) (p₃.1 - 2 + 2 * ℓ) (by omega) (by omega)
      simpa [P2, show p₃.1 - 2 + 2 * ℓ - (p₂.1 - 1 + 2 * ℓ) = p₃.1 - 1 - p₂.1 by omega] using this
    have h3 : P3.card = 2 * k - p₃.1 := by
      have := hcard_Ico (p₃.1 - 2 + 3 * ℓ) (2 * k - 2 + 3 * ℓ) (by omega) (by omega)
      simpa [P3, show 2 * k - 2 + 3 * ℓ - (p₃.1 - 2 + 3 * ℓ) = 2 * k - p₃.1 by omega] using this
    have heq : padIdx = ((P0 ∪ P1) ∪ P2) ∪ P3 := by
      ext t; simp only [padIdx, P0, P1, P2, P3, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    rw [heq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, h0, h1, h2, h3]
    · omega
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [P0, P1, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2; omega
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [P0, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at ht1 ht2
      omega
    · rw [Finset.disjoint_left]; intro t ht1 ht2
      simp only [P0, P1, P2, P3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        at ht1 ht2
      omega
  let liftSet (S : Finset (Fin 3 × Fin ℓ)) : Finset (Fin d) :=
    (padIdx ∪ S.image bankIdx).image g
  have hlift_card : ∀ S : Finset (Fin 3 × Fin ℓ), (liftSet S).card = 2 * k - 2 + S.card := by
    intro S
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_union_of_disjoint, hpad_card,
      Finset.card_image_of_injective _ hbank_inj]
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht2
    exact hbank_not_pad p ht1
  have hlift_sub_iff : ∀ S₁ S₂ : Finset (Fin 3 × Fin ℓ), liftSet S₁ ⊆ liftSet S₂ ↔ S₁ ⊆ S₂ := by
    intro S₁ S₂
    constructor
    · intro h p hp
      have hm : g (bankIdx p) ∈ liftSet S₂ :=
        h (Finset.mem_image_of_mem g (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
      obtain ⟨t, ht, hgt⟩ := Finset.mem_image.mp hm
      have hteq : t = bankIdx p := g.injective hgt
      subst hteq
      rcases Finset.mem_union.mp ht with hpad | himg
      · exact absurd hpad (hbank_not_pad p)
      · obtain ⟨q, hq, hbq⟩ := Finset.mem_image.mp himg
        exact hbank_inj hbq ▸ hq
    · intro h
      exact Finset.image_subset_image
        (Finset.union_subset_union_right (Finset.image_subset_image h))
  have hlift_inj : Function.Injective liftSet := fun S₁ S₂ h ↦
    Finset.Subset.antisymm ((hlift_sub_iff S₁ S₂).mp h.le) ((hlift_sub_iff S₂ S₁).mp h.ge)
  -- Key coloring lemma: erasing any of the 3 bank elements from a triple yields color `c₀`
  have htriple_color : ∀ (a b c : Fin ℓ) (e : Fin 3 × Fin ℓ),
      let B : Finset (Fin 3 × Fin ℓ) := {(0, a), (1, b), (2, c)}
      e ∈ B → color s(vecOfFinset (liftSet (B.erase e)), vecOfFinset (liftSet B)) = c₀ := by
    intro a b c e B heB
    have hBcard : B.card = 3 := by
      dsimp only [B]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
    have hTcard : (liftSet B).card = s + 1 := by
      rw [hlift_card, hBcard]; omega
    let TN : Finset ℕ := (liftSet B).image Fin.val
    have hTN_sub : TN ⊆ X := by
      intro n hn
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
      exact hg_mem t
    have hTN_card : TN.card = s + 1 := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, hTcard]
    have htoFinD : toFinD TN = liftSet B := by
      ext u
      simp only [toFinD, TN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.val_inj, exists_eq_right]
    have hrank_eq : ∀ p : Fin (s + 1),
        color s(vecOfFinset ((liftSet B).erase ((liftSet B).orderEmbOfFin hTcard p)),
          vecOfFinset (liftSet B)) = χ p := by
      intro p
      have hm := hXmono TN hTN_sub hTN_card
      have hfun : eCol.symm (rankCol TN) = χ := by rw [hm]
      have hp := congrFun hfun p
      dsimp only [rankCol] at hp
      rw [Equiv.symm_apply_apply] at hp
      have hcard' : (toFinD TN).card = s + 1 := htoFinD ▸ hTcard
      simp only [hcard', ↓reduceDIte] at hp
      have h1 : ∀ (T₁ T₂ : Finset (Fin d)) (h1 : T₁.card = s + 1) (h2 : T₂.card = s + 1),
          T₁ = T₂ → color s(vecOfFinset (T₁.erase (T₁.orderEmbOfFin h1 p)), vecOfFinset T₁) =
            color s(vecOfFinset (T₂.erase (T₂.orderEmbOfFin h2 p)), vecOfFinset T₂) := by
        rintro T _ h1 h2 rfl; rfl
      exact (h1 (liftSet B) (toFinD TN) hTcard hcard' htoFinD.symm).trans hp
    -- Helper: if `x ∈ T` has exactly `r` strictly smaller elements in `T`, then `T.orderEmbOfFin _
    -- r = x`
    have hord_of_lt_card : ∀ (idx : Fin (s + 1)) (t : Fin M),
        t ∈ padIdx ∪ B.image bankIdx →
        ((padIdx ∪ B.image bankIdx).filter fun u ↦ u < t).card = idx.1 →
        (liftSet B).orderEmbOfFin hTcard idx = g t := by
      intro idx t ht hltcard
      let eOrd := (liftSet B).orderEmbOfFin hTcard
      have hmem : g t ∈ liftSet B := Finset.mem_image_of_mem g ht
      have hsurj : Finset.univ.image eOrd = liftSet B := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro v hv
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
          exact (liftSet B).orderEmbOfFin_mem hTcard q
        · rw [Finset.card_image_of_injective _ eOrd.injective, Finset.card_univ, Fintype.card_fin,
            hTcard]
      obtain ⟨idx', _, hidx'⟩ := Finset.mem_image.mp (hsurj.symm ▸ hmem)
      suffices idx = idx' by rw [this, hidx']
      apply Fin.ext
      have hcard_lt : ((liftSet B).filter fun v ↦ v < g t).card = idx'.1 := by
        have hbij : (Finset.univ.filter fun q : Fin (s + 1) ↦ q < idx').card =
            ((liftSet B).filter fun v ↦ v < g t).card := by
          refine Finset.card_bij (fun q _ ↦ eOrd q) (fun q hq ↦ ?_)
            (fun q₁ _ q₂ _ h ↦ eOrd.injective h) (fun v hv ↦ ?_)
          · exact Finset.mem_filter.mpr
              ⟨(liftSet B).orderEmbOfFin_mem hTcard q,
                hidx' ▸ eOrd.strictMono (Finset.mem_filter.mp hq).2⟩
          · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (hsurj.symm ▸ (Finset.mem_filter.mp hv).1)
            refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            exact eOrd.lt_iff_lt.mp (hidx'.symm ▸ (Finset.mem_filter.mp hv).2)
        rw [← hbij]
        have hfin : (Finset.univ.filter fun q : Fin (s + 1) ↦ q < idx').card =
            (Finset.range idx'.1).card := by
          refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_)
            (fun q₁ _ q₂ _ h ↦ Fin.ext h) (fun n hn ↦ ?_)
          · exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
          · exact ⟨⟨n, lt_trans (Finset.mem_range.mp hn) idx'.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
        rw [hfin, Finset.card_range]
      have hcard_g : ((liftSet B).filter fun v ↦ v < g t).card =
          ((padIdx ∪ B.image bankIdx).filter fun u ↦ u < t).card := by
        refine Finset.card_bij (fun v hv ↦
            Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hv).1))
          (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun u hu ↦ ?_)
        · have hs := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hv).1)
          exact Finset.mem_filter.mpr ⟨hs.1,
            g.lt_iff_lt.mp (hs.2.symm ▸ (Finset.mem_filter.mp hv).2)⟩
        · have hs1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1)
          have hs2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1)
          rw [← hs1.2, ← hs2.2, h]
        · refine ⟨g u, Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem g (Finset.mem_filter.mp hu).1,
              g.strictMono (Finset.mem_filter.mp hu).2⟩, ?_⟩
          exact g.injective
            (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem g
              (Finset.mem_filter.mp hu).1))).2
      omega
    -- Rewrite `liftSet (B.erase e) = (liftSet B).erase (g (bankIdx e))`
    have herase_eq : liftSet (B.erase e) = (liftSet B).erase (g (bankIdx e)) := by
      ext v
      simp only [liftSet, Finset.mem_erase, Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨t, ht | ⟨q, ⟨hqe, hqB⟩, rfl⟩, rfl⟩
        · exact ⟨fun h ↦ hbank_not_pad e (g.injective h ▸ ht), t, Or.inl ht, rfl⟩
        · exact ⟨fun h ↦ hqe (hbank_inj (g.injective h)), bankIdx q, Or.inr ⟨q, hqB, rfl⟩, rfl⟩
      · rintro ⟨hne, t, ht | ⟨q, hq, rfl⟩, rfl⟩
        · exact ⟨t, Or.inl ht, rfl⟩
        · exact ⟨bankIdx q, Or.inr ⟨q, ⟨fun h ↦ hne (by rw [h]), hq⟩, rfl⟩, rfl⟩
    rw [herase_eq]
    have hlt_Ico : ∀ lim : ℕ, lim ≤ M →
        (Finset.univ.filter fun u : Fin M ↦ u.1 < lim).card = lim := by
      intro lim hlim
      have hbij : (Finset.univ.filter fun u : Fin M ↦ u.1 < lim).card = (Finset.range lim).card :=
        Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
          (fun u₁ _ u₂ _ h ↦ Fin.ext h)
          (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hlim⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hlt_Ico2 : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ M →
        (Finset.univ.filter fun u : Fin M ↦ lo ≤ u.1 ∧ u.1 < hi).card = hi - lo := by
      intro lo hi hlo hhi
      have hbij : (Finset.univ.filter fun u : Fin M ↦ lo ≤ u.1 ∧ u.1 < hi).card =
          (Finset.Ico lo hi).card :=
        Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2)
          (fun u₁ _ u₂ _ h ↦ Fin.ext h)
          (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hhi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]
    have hB_cases : e = (0, a) ∨ e = (1, b) ∨ e = (2, c) := by simpa [B] using heB
    rcases hB_cases with rfl | rfl | rfl
    · have hord : (liftSet B).orderEmbOfFin hTcard p₁ = g (bankIdx (0, a)) := by
        apply hord_of_lt_card p₁ (bankIdx (0, a))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heB))
        have hfilt : (padIdx ∪ B.image bankIdx).filter (fun u ↦ u < bankIdx (0, a)) =
            Finset.univ.filter (fun u : Fin M ↦ u.1 < p₁.1) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_union, padIdx, Finset.mem_image,
            Finset.mem_univ, true_and, Fin.lt_def, hbank0, B, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | ⟨q, rfl | rfl | rfl, rfl⟩, hlt⟩
            · omega
            · rw [hbank0] at hlt; omega
            · rw [hbank1] at hlt; have := a.2; omega
            · rw [hbank2] at hlt; have := a.2; omega
          · intro hlt; exact ⟨Or.inl (Or.inl hlt), by omega⟩
        rw [hfilt, hlt_Ico p₁.1 (by omega)]
      rw [← hord, hrank_eq p₁, hχ1]
    · have hord : (liftSet B).orderEmbOfFin hTcard p₂ = g (bankIdx (1, b)) := by
        apply hord_of_lt_card p₂ (bankIdx (1, b))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heB))
        let S0 := Finset.univ.filter fun u : Fin M ↦ u.1 < p₁.1
        let S1 := Finset.univ.filter fun u : Fin M ↦ p₁.1 + ℓ ≤ u.1 ∧ u.1 < p₂.1 - 1 + ℓ
        have hfilt : (padIdx ∪ B.image bankIdx).filter (fun u ↦ u < bankIdx (1, b)) =
            (S0 ∪ S1) ∪ {bankIdx (0, a)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, padIdx, S0, S1,
            Finset.mem_image, Finset.mem_univ, true_and, Fin.lt_def, hbank1, B, Finset.mem_insert]
          constructor
          · rintro ⟨h1 | ⟨q, rfl | rfl | rfl, rfl⟩, hlt⟩
            · have := b.2; omega
            · right; rfl
            · rw [hbank1] at hlt; omega
            · rw [hbank2] at hlt; have := b.2; omega
          · rintro ((h0 | h1) | rfl)
            · exact ⟨Or.inl (Or.inl h0), by omega⟩
            · exact ⟨Or.inl (Or.inr (Or.inl h1)), by omega⟩
            · exact ⟨Or.inr ⟨(0, a), Or.inl rfl, rfl⟩, by rw [hbank0]; have := a.2; omega⟩
        rw [hfilt, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
          Finset.card_singleton,
          hlt_Ico p₁.1 (by omega), hlt_Ico2 (p₁.1 + ℓ) (p₂.1 - 1 + ℓ) (by omega) (by omega)]
        · omega
        · rw [Finset.disjoint_left]; intro u hu0 hu1
          simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hu0 hu1; omega
        · rw [Finset.disjoint_right]; intro u hu hu01
          rw [Finset.mem_singleton] at hu; subst hu
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            hbank0] at hu01; have := a.2; omega
      rw [← hord, hrank_eq p₂, hχ2]
    · have hord : (liftSet B).orderEmbOfFin hTcard p₃ = g (bankIdx (2, c)) := by
        apply hord_of_lt_card p₃ (bankIdx (2, c))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ heB))
        let S0 := Finset.univ.filter fun u : Fin M ↦ u.1 < p₁.1
        let S1 := Finset.univ.filter fun u : Fin M ↦ p₁.1 + ℓ ≤ u.1 ∧ u.1 < p₂.1 - 1 + ℓ
        let S2 := Finset.univ.filter fun u : Fin M ↦ p₂.1 - 1 + 2 * ℓ ≤ u.1 ∧ u.1 < p₃.1 - 2 + 2 * ℓ
        have hfilt : (padIdx ∪ B.image bankIdx).filter (fun u ↦ u < bankIdx (2, c)) =
            ((S0 ∪ S1) ∪ S2) ∪ {bankIdx (0, a), bankIdx (1, b)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            padIdx, S0, S1, S2, Finset.mem_image, Finset.mem_univ, true_and, Fin.lt_def, hbank2, B]
          constructor
          · rintro ⟨h1 | ⟨q, rfl | rfl | rfl, rfl⟩, hlt⟩
            · have := c.2; omega
            · right; left; rfl
            · right; right; rfl
            · rw [hbank2] at hlt; omega
          · rintro (((h0 | h1) | h2) | (rfl | rfl))
            · exact ⟨Or.inl (Or.inl h0), by omega⟩
            · exact ⟨Or.inl (Or.inr (Or.inl h1)), by omega⟩
            · exact ⟨Or.inl (Or.inr (Or.inr (Or.inl h2))), by omega⟩
            · exact ⟨Or.inr ⟨(0, a), Or.inl rfl, rfl⟩, by rw [hbank0]; have := a.2; omega⟩
            · exact ⟨Or.inr ⟨(1, b), Or.inr (Or.inl rfl), rfl⟩,
                by rw [hbank1]; have := b.2; omega⟩
        rw [hfilt, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
          Finset.card_union_of_disjoint,
          Finset.card_pair (hbank_inj.ne (a₁ := (0, a)) (a₂ := (1, b)) (by simp)),
          hlt_Ico p₁.1 (by omega), hlt_Ico2 (p₁.1 + ℓ) (p₂.1 - 1 + ℓ) (by omega) (by omega),
          hlt_Ico2 (p₂.1 - 1 + 2 * ℓ) (p₃.1 - 2 + 2 * ℓ) (by omega) (by omega)]
        · omega
        · rw [Finset.disjoint_left]; intro u hu0 hu1
          simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hu0 hu1; omega
        · rw [Finset.disjoint_left]; intro u hu01 hu2
          simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            at hu01 hu2
          omega
        · rw [Finset.disjoint_right]; intro u hu hu012
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              hbank0] at hu012; have := a.2; omega
          · simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              hbank1] at hu012; have := b.2; omega
      rw [← hord, hrank_eq p₃, hχ3]
  -- Assemble the induced cycle embedding from `exists_tripartite_cycle_sets`
  obtain ⟨A, α, β, γ, hAinj, hBinj, hAcard, hsub_iff⟩ := exists_tripartite_cycle_sets hℓ
  let B : Fin ℓ → Finset (Fin 3 × Fin ℓ) := fun i ↦ {(0, α i), (1, β i), (2, γ i)}
  have hBcard : ∀ i : Fin ℓ, (B i).card = 3 := fun i ↦ by
    dsimp only [B]; rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  let setOfVert (u : Fin (2 * ℓ)) : Finset (Fin 3 × Fin ℓ) :=
    if u.1 % 2 = 0 then A ⟨u.1 / 2, by omega⟩ else B ⟨u.1 / 2, by omega⟩
  have hset_inj : Function.Injective setOfVert := by
    intro u₁ u₂ heq
    dsimp only [setOfVert] at heq
    split_ifs at heq with h1 h2 h2
    · have hv := congrArg Fin.val (hAinj heq); dsimp only at hv; exact Fin.ext (by omega)
    · exfalso; have hca := congrArg Finset.card heq; rw [hAcard, hBcard] at hca; omega
    · exfalso; have hca := congrArg Finset.card heq; rw [hBcard, hAcard] at hca; omega
    · have hv := congrArg Fin.val (hBinj heq); dsimp only at hv; exact Fin.ext (by omega)
  let _ : NeZero (2 * ℓ) := ⟨by omega⟩
  have hcyc_iff : ∀ u v : Fin (2 * ℓ), (cycleGraph (2 * ℓ)).Adj u v ↔
      (u.1 % 2 = 0 ∧ v.1 % 2 = 1 ∧
        (v.1 / 2 = u.1 / 2 ∨ (v.1 / 2 + 1) % ℓ = u.1 / 2)) ∨
      (u.1 % 2 = 1 ∧ v.1 % 2 = 0 ∧
        (u.1 / 2 = v.1 / 2 ∨ (u.1 / 2 + 1) % ℓ = v.1 / 2)) := by
    intro u v
    rw [cycleGraph_adj']
    have hu : u.1 < 2 * ℓ := u.2
    have hv : v.1 < 2 * ℓ := v.2
    have hsub_eq : ∀ x y : Fin (2 * ℓ), (x - y).1 = 1 ↔ (y.1 + 1) % (2 * ℓ) = x.1 := by
      intro x y
      have h1 : (1 : Fin (2 * ℓ)).1 = 1 := Nat.mod_eq_of_lt (show 1 < 2 * ℓ by omega)
      have hiff : (x - y).1 = 1 ↔ x = y + 1 := by
        rw [← h1, ← Fin.ext_iff, sub_eq_iff_eq_add, add_comm]
      rw [hiff, Fin.ext_iff, Fin.val_add, h1, eq_comm]
    rw [hsub_eq u v, hsub_eq v u]
    have hmod_step : ∀ a b : ℕ, a < 2 * ℓ → b < 2 * ℓ →
        ((a + 1) % (2 * ℓ) = b ↔
          (a % 2 = 0 ∧ b % 2 = 1 ∧ a / 2 = b / 2) ∨
          (a % 2 = 1 ∧ b % 2 = 0 ∧ (a / 2 + 1) % ℓ = b / 2)) := by
      intro a b ha hb
      by_cases hal : a + 1 = 2 * ℓ
      · rw [hal, Nat.mod_self]
        have h1 : a % 2 = 1 := by omega
        have h2 : (a / 2 + 1) % ℓ = 0 := by rw [show a / 2 + 1 = ℓ by omega, Nat.mod_self]
        rw [h1, h2]; constructor <;> intro h <;> omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hap : a % 2 = 0
        · rw [hap]; constructor <;> intro h <;> omega
        · have h1 : a % 2 = 1 := by omega
          have hlt : a / 2 + 1 < ℓ := by omega
          rw [h1, Nat.mod_eq_of_lt hlt]
          constructor <;> intro h <;> omega
    rw [hmod_step v.1 u.1 hv hu, hmod_step u.1 v.1 hu hv]
    constructor
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩))
      · exact Or.inr ⟨h2, h1, Or.inl h3.symm⟩
      · exact Or.inl ⟨h2, h1, Or.inr h3⟩
      · exact Or.inl ⟨h1, h2, Or.inl h3.symm⟩
      · exact Or.inr ⟨h1, h2, Or.inr h3⟩
    · rintro (⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h3.symm⟩)
      · exact Or.inl (Or.inr ⟨h2, h1, h3⟩)
      · exact Or.inl (Or.inl ⟨h2, h1, h3.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
  let emb : cycleGraph (2 * ℓ) ↪g _root_.SimpleGraph.hypercubeGraph d :=
    { toFun := fun u ↦ vecOfFinset (liftSet (setOfVert u))
      inj' := vecOfFinset_injective.comp (hlift_inj.comp hset_inj)
      map_rel_iff' := fun {u v} ↦ by
        change (_root_.SimpleGraph.hypercubeGraph d).Adj (vecOfFinset (liftSet (setOfVert u)))
          (vecOfFinset (liftSet (setOfVert v))) ↔ (cycleGraph (2 * ℓ)).Adj u v
        rw [hypercubeGraph_adj_vecOfFinset_iff, hlift_sub_iff, hlift_sub_iff,
          hlift_card, hlift_card, hcyc_iff]
        dsimp only [setOfVert]
        split_ifs with hu hv hv
        · rw [hAcard, hAcard]; omega
        · rw [hAcard, hBcard, hsub_iff]
          have hv1 : v.1 % 2 = 1 := by omega
          simp [hu, hv1, Fin.ext_iff]
        · rw [hBcard, hAcard, hsub_iff]
          have hu1 : u.1 % 2 = 1 := by omega
          simp [hu1, hv, Fin.ext_iff]
        · rw [hBcard, hBcard]; omega }
  refine ⟨c₀, emb, fun u v huv ↦ ?_⟩
  have hcyc := (hcyc_iff u v).mp huv
  rcases hcyc with ⟨hu0, hv1, hrel⟩ | ⟨hu1, hv0, hrel⟩
  · have hsub : A ⟨u.1 / 2, by omega⟩ ⊆ B ⟨v.1 / 2, by omega⟩ :=
      (hsub_iff _ _).mpr (hrel.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr h))
    have hsdiff : (B ⟨v.1 / 2, by omega⟩ \ A ⟨u.1 / 2, by omega⟩).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hAcard, hBcard]
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsdiff
    have heB : e ∈ B ⟨v.1 / 2, by omega⟩ :=
      (Finset.mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self e)).1
    have hAeq : A ⟨u.1 / 2, by omega⟩ = (B ⟨v.1 / 2, by omega⟩).erase e := by
      ext x
      rw [Finset.mem_erase]
      constructor
      · intro hx
        refine ⟨fun h ↦ ?_, hsub hx⟩
        subst h
        exact (Finset.mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self x)).2 hx
      · rintro ⟨hne, hxB⟩
        by_contra hxA
        have : x ∈ B ⟨v.1 / 2, by omega⟩ \ A ⟨u.1 / 2, by omega⟩ := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
        rw [he_eq, Finset.mem_singleton] at this
        exact hne this
    have hvne : v.1 % 2 ≠ 0 := by omega
    change color s(vecOfFinset (liftSet (setOfVert u)), vecOfFinset (liftSet (setOfVert v))) = c₀
    simp only [setOfVert, hu0, hvne, ↓reduceIte, hAeq]
    exact htriple_color (α ⟨v.1 / 2, by omega⟩) (β ⟨v.1 / 2, by omega⟩) (γ ⟨v.1 / 2, by omega⟩)
      e heB
  · have hsub : A ⟨v.1 / 2, by omega⟩ ⊆ B ⟨u.1 / 2, by omega⟩ :=
      (hsub_iff _ _).mpr (hrel.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr h))
    have hsdiff : (B ⟨u.1 / 2, by omega⟩ \ A ⟨v.1 / 2, by omega⟩).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hAcard, hBcard]
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsdiff
    have heB : e ∈ B ⟨u.1 / 2, by omega⟩ :=
      (Finset.mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self e)).1
    have hAeq : A ⟨v.1 / 2, by omega⟩ = (B ⟨u.1 / 2, by omega⟩).erase e := by
      ext x
      rw [Finset.mem_erase]
      constructor
      · intro hx
        refine ⟨fun h ↦ ?_, hsub hx⟩
        subst h
        exact (Finset.mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self x)).2 hx
      · rintro ⟨hne, hxB⟩
        by_contra hxA
        have : x ∈ B ⟨u.1 / 2, by omega⟩ \ A ⟨v.1 / 2, by omega⟩ := Finset.mem_sdiff.mpr ⟨hxB, hxA⟩
        rw [he_eq, Finset.mem_singleton] at this
        exact hne this
    have hune : u.1 % 2 ≠ 0 := by omega
    change color s(vecOfFinset (liftSet (setOfVert u)), vecOfFinset (liftSet (setOfVert v))) = c₀
    rw [Sym2.eq_swap]
    simp only [setOfVert, hv0, hune, ↓reduceIte, hAeq]
    exact htriple_color (α ⟨u.1 / 2, by omega⟩) (β ⟨u.1 / 2, by omega⟩) (γ ⟨u.1 / 2, by omega⟩)
      e heB

/-- Base case (`k = 1, ℓ = 2, d = 2`): the 4-cycle `cycleGraph 4` embeds as an induced subgraph
into the 2-dimensional hypercube `hypercubeGraph 2` via standard Gray code. -/
theorem nonempty_cycleGraph_four_embedding_hypercubeGraph_two :
    Nonempty (cycleGraph 4 ↪g _root_.SimpleGraph.hypercubeGraph 2) := by
  let gray : Fin 4 → (Fin 2 → Bool)
    | 0 => fun _ ↦ false
    | 1 => fun i ↦ decide (i = 1)
    | 2 => fun _ ↦ true
    | 3 => fun i ↦ decide (i = 0)
  refine ⟨{ toFun := gray
            inj' := fun u v huv ↦ by
              fin_cases u <;> fin_cases v
              all_goals first | rfl | (exfalso; revert huv; decide)
            map_rel_iff' := fun {u v} ↦ by
              rw [_root_.SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
              fin_cases u <;> fin_cases v <;> decide }⟩

/-- Parity sharpness witness: the odd cycle `cycleGraph 3` does not embed into `hypercubeGraph d`
for any dimension `d : ℕ`. -/
theorem isEmpty_cycleGraph_three_embedding_hypercubeGraph (d : ℕ) :
    IsEmpty (cycleGraph 3 ↪g _root_.SimpleGraph.hypercubeGraph d) := by
  refine ⟨fun emb ↦ ?_⟩
  obtain ⟨col⟩ := _root_.SimpleGraph.isBipartite_hypercubeGraph d
  have h01 : col (emb 0) ≠ col (emb 1) := col.valid (emb.map_adj_iff.mpr (by decide))
  have h12 : col (emb 1) ≠ col (emb 2) := col.valid (emb.map_adj_iff.mpr (by decide))
  have h20 : col (emb 2) ≠ col (emb 0) := col.valid (emb.map_adj_iff.mpr (by decide))
  have h01' : (col (emb 0)).1 ≠ (col (emb 1)).1 := Fin.val_ne_of_ne h01
  have h12' : (col (emb 1)).1 ≠ (col (emb 2)).1 := Fin.val_ne_of_ne h12
  have h20' : (col (emb 2)).1 ≠ (col (emb 0)).1 := Fin.val_ne_of_ne h20
  have := (col (emb 0)).2; have := (col (emb 1)).2; have := (col (emb 2)).2
  omega

end PaperLib.SimpleGraph
