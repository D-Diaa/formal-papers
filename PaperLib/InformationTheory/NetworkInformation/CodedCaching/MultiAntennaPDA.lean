module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Multi-Antenna Placement Delivery Arrays

This module formalizes $(L, K, F, Z, N)$ multi-antenna placement delivery arrays (MLPDAs)
introduced for cache-aided multiple-input single-output (MISO) broadcast channels:

1. **Structural sets** (`PaperLib.InformationTheory.pdaCacheSet`,
   `PaperLib.InformationTheory.pdaUserSet`, `PaperLib.InformationTheory.pdaSubfileSet`,
   `PaperLib.InformationTheory.pdaTempIndexSet`): row cache sets, slot active-user sets, slot
   subfile sets, and user temporal index sets on a placement delivery matrix
   `Q : Matrix (Fin F) (Fin K) (Option (Fin N))`, where `none` represents the cache star symbol
   $\ast$ and `some n` represents transmission slot $n$.
2. **Defining axioms** (`PaperLib.InformationTheory.IsMLPDA`): the four Yang–Wan–Cheng–Qiu–Caire
   conditions (C1)–(C4) ensuring constant column cache count $Z$, slot nonemptiness, unique column
   occurrence (no successive interference cancellation), and multi-antenna interference cardinality
   at most $L$, together with basic combinatorial consequences including temporal index cardinality
   $F - Z$, nonemptiness of slot sets, unique transmission rows
   `PaperLib.InformationTheory.pdaTxRow`, and no-SIC uniqueness.
3. **Interference sets and zero-forcing feasibility**
   (`PaperLib.InformationTheory.pdaInterferenceSet`,
   `PaperLib.InformationTheory.pdaRecvInterferenceSet`,
   `PaperLib.InformationTheory.IsMLPDA.exists_nonzero_zeroForcing`): transmit and receive
   interference sets, interference cardinality bound `#(pdaInterferenceSet Q n k) + 1 ≤ L`,
   cache-complementarity of non-interfering users, and existence of a nonzero (and unit-norm)
   zero-forcing complex precoding vector $v \in \mathbb{C}^L$ orthogonal to all interfered channel
   vectors via rank–nullity.
4. **Double counting and the sum-DoF upper bound**
   (`PaperLib.InformationTheory.IsMLPDA.sum_card_pdaUserSet_eq`,
   `PaperLib.InformationTheory.IsMLPDA.sumDoF_mul_le_nat`,
   `PaperLib.InformationTheory.IsMLPDA.sumDoF_le`): exact double counting
   $\sum_n |\mathcal{U}_n(Q)| = K(F - Z)$ and the sum degrees-of-freedom bound
   $\frac{K(F - Z)}{N} \le K \frac{Z}{F} + L$ via Cauchy–Schwarz and discrete variance.
5. **Concrete witnesses** (`PaperLib.InformationTheory.cyclicMLPDAExample`): a cyclic
   $(2, 4, 4, 2, 2)$-MLPDA witnessing positive feasibility, equality in `sumDoF_le`, and a
   negative $L = 1$ witness violating condition (C4).

## Main declarations

- `PaperLib.InformationTheory.pdaCacheSet`, `PaperLib.InformationTheory.pdaUserSet`,
  `PaperLib.InformationTheory.pdaSubfileSet`, `PaperLib.InformationTheory.pdaTempIndexSet`
- `PaperLib.InformationTheory.IsMLPDA`, `PaperLib.InformationTheory.isMLPDA_def`,
  `PaperLib.InformationTheory.isMLPDA_iff`
- `PaperLib.InformationTheory.IsMLPDA.card_pdaTempIndexSet`,
  `PaperLib.InformationTheory.IsMLPDA.nonempty_pdaUserSet`,
  `PaperLib.InformationTheory.IsMLPDA.nonempty_pdaSubfileSet`,
  `PaperLib.InformationTheory.IsMLPDA.existsUnique_row_of_mem_pdaUserSet`
- `PaperLib.InformationTheory.pdaTxRow`, `PaperLib.InformationTheory.pdaTxRow_spec`,
  `PaperLib.InformationTheory.IsMLPDA.pdaTxRow_eq`
- `PaperLib.InformationTheory.pdaInterferenceSet`,
  `PaperLib.InformationTheory.pdaRecvInterferenceSet`,
  `PaperLib.InformationTheory.IsMLPDA.card_pdaInterferenceSet_add_one_le`,
  `PaperLib.InformationTheory.mem_pdaCacheSet_of_notMem_pdaInterferenceSet`,
  `PaperLib.InformationTheory.IsMLPDA.mem_pdaCacheSet_of_notMem_pdaInterferenceSet`,
  `PaperLib.InformationTheory.IsMLPDA.exists_nonzero_zeroForcing`
- `PaperLib.InformationTheory.IsMLPDA.sum_card_pdaUserSet_eq`,
  `PaperLib.InformationTheory.IsMLPDA.sumDoF_mul_le_nat`,
  `PaperLib.InformationTheory.IsMLPDA.sumDoF_le`
- `PaperLib.InformationTheory.cyclicMLPDAExample`,
  `PaperLib.InformationTheory.isMLPDA_cyclicMLPDAExample`,
  `PaperLib.InformationTheory.not_isMLPDA_one_cyclicMLPDAExample`,
  `PaperLib.InformationTheory.sumDoF_cyclicMLPDAExample_eq`

## References

- T. Yang, K. Wan, M. Cheng, R. Qiu, and G. Caire, "Multiple-Antenna Placement Delivery Array
  for Cache-Aided MISO Systems," *IEEE Transactions on Information Theory*, 2023
  (DOI: 10.1109/TIT.2023.3263975, arXiv:2201.11462).
- Q. Yan, M. Cheng, X. Tang, and Q. Chen, "On the Placement Delivery Array Design for Centralized
  Coded Caching Scheme," *IEEE Transactions on Information Theory*, 2017
  (DOI: 10.1109/tit.2017.2725272).
- M. A. Maddah-Ali and U. Niesen, "Fundamental Limits of Caching," *IEEE Transactions on
  Information Theory*, 2014 (DOI: 10.1109/TIT.2014.2306938).
- M. Cheng, Y. Xie, Z. Huang, M. Zhang, and Y. Wu, "Coded Caching Scheme for Partially
  Connected Linear Networks via Multi-Antenna Placement Delivery Array," *IEEE Transactions on
  Communications*, 2024 (DOI: 10.1109/tcomm.2024.3416888).
-/

public section

open Finset Module

namespace PaperLib.InformationTheory

/-! ### 1. Structural sets of a placement delivery array -/

section Sets

variable {F K N : ℕ}

/-- The set of users caching subfile `f` in placement delivery matrix `Q` (entries `Q f k = none`,
representing the cache star symbol $\ast$). -/
def pdaCacheSet (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (f : Fin F) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ Q f k = none

/-- Definitional unfolding of `PaperLib.InformationTheory.pdaCacheSet`. -/
lemma pdaCacheSet_def (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (f : Fin F) :
    pdaCacheSet Q f = Finset.univ.filter fun k ↦ Q f k = none := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.pdaCacheSet`. -/
@[simp, grind =]
theorem mem_pdaCacheSet {Q : Matrix (Fin F) (Fin K) (Option (Fin N))} {f : Fin F} {k : Fin K} :
    k ∈ pdaCacheSet Q f ↔ Q f k = none := by
  simp [pdaCacheSet]

/-- The set of users served in transmission slot `n` of `Q`. -/
def pdaUserSet (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (n : Fin N) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ ∃ f, Q f k = some n

/-- Definitional unfolding of `PaperLib.InformationTheory.pdaUserSet`. -/
lemma pdaUserSet_def (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (n : Fin N) :
    pdaUserSet Q n = Finset.univ.filter fun k ↦ ∃ f, Q f k = some n := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.pdaUserSet`. -/
@[simp, grind =]
theorem mem_pdaUserSet {Q : Matrix (Fin F) (Fin K) (Option (Fin N))} {n : Fin N} {k : Fin K} :
    k ∈ pdaUserSet Q n ↔ ∃ f, Q f k = some n := by
  simp [pdaUserSet]

/-- The set of subfiles transmitted in slot `n` of `Q`. -/
def pdaSubfileSet (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (n : Fin N) : Finset (Fin F) :=
  @Finset.filter (Fin F) (fun f ↦ ∃ k, Q f k = some n)
    (fun f ↦ @Nat.decidableExistsFin K (fun k ↦ Q f k = some n)
      (fun k ↦ inferInstanceAs (Decidable (Q f k = some n)))) Finset.univ

/-- Definitional unfolding of `PaperLib.InformationTheory.pdaSubfileSet`. -/
lemma pdaSubfileSet_def (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (n : Fin N) :
    pdaSubfileSet Q n =
      @Finset.filter (Fin F) (fun f ↦ ∃ k, Q f k = some n)
        (fun f ↦ @Nat.decidableExistsFin K (fun k ↦ Q f k = some n)
          (fun k ↦ inferInstanceAs (Decidable (Q f k = some n)))) Finset.univ := by
  rfl

/-- Filter characterization of `PaperLib.InformationTheory.pdaSubfileSet` under an arbitrary
`DecidablePred` instance. -/
lemma pdaSubfileSet_eq_filter (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (n : Fin N)
    [DecidablePred fun f ↦ ∃ k, Q f k = some n] :
    pdaSubfileSet Q n = Finset.univ.filter fun f ↦ ∃ k, Q f k = some n := by
  ext f
  simp [pdaSubfileSet]

/-- Membership characterization for `PaperLib.InformationTheory.pdaSubfileSet`. -/
@[simp, grind =]
theorem mem_pdaSubfileSet {Q : Matrix (Fin F) (Fin K) (Option (Fin N))} {n : Fin N} {f : Fin F} :
    f ∈ pdaSubfileSet Q n ↔ ∃ k, Q f k = some n := by
  simp [pdaSubfileSet]

/-- The temporal index set of user `k`: all subfiles `f` whose entry `Q f k` is not cached (`none`).
-/
def pdaTempIndexSet (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (k : Fin K) :
    Finset (Fin F) :=
  Finset.univ.filter fun f ↦ (Q f k).isSome

/-- Definitional unfolding of `PaperLib.InformationTheory.pdaTempIndexSet`. -/
lemma pdaTempIndexSet_def (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) (k : Fin K) :
    pdaTempIndexSet Q k = Finset.univ.filter fun f ↦ (Q f k).isSome := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.pdaTempIndexSet`. -/
@[simp, grind =]
theorem mem_pdaTempIndexSet {Q : Matrix (Fin F) (Fin K) (Option (Fin N))} {k : Fin K} {f : Fin F} :
    f ∈ pdaTempIndexSet Q k ↔ (Q f k).isSome := by
  simp [pdaTempIndexSet]

/-- Alternative existential membership characterization for
`PaperLib.InformationTheory.pdaTempIndexSet`. -/
theorem mem_pdaTempIndexSet_iff_exists {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    {k : Fin K} {f : Fin F} : f ∈ pdaTempIndexSet Q k ↔ ∃ n, Q f k = some n := by
  rw [mem_pdaTempIndexSet, Option.isSome_iff_exists]

end Sets

/-! ### 2. Multi-antenna placement delivery array predicate -/

section Axioms

/-- A matrix `Q : Matrix (Fin F) (Fin K) (Option (Fin N))` is an $(L, K, F, Z, N)$-multi-antenna
placement delivery array (MLPDA) if it satisfies the Yang–Wan–Cheng–Qiu–Caire conditions (C1)–(C4):
1. Every column `k` has exactly `Z` cached entries (`none`).
2. Every transmission slot `n : Fin N` occurs at least once in `Q`.
3. Every slot `n` occurs at most once in any column `k` (no-SIC condition).
4. For every slot `n` and every subfile `f ∈ pdaSubfileSet Q n`, at most `L` users in
   `pdaUserSet Q n` do not cache subfile `f`. -/
def IsMLPDA (L K F Z N : ℕ) (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) : Prop :=
  (∀ k : Fin K, (Finset.univ.filter fun f ↦ Q f k = none).card = Z) ∧
  (∀ n : Fin N, ∃ f k, Q f k = some n) ∧
  (∀ k : Fin K, ∀ n : Fin N, (Finset.univ.filter fun f ↦ Q f k = some n).card ≤ 1) ∧
  (∀ n : Fin N, ∀ f ∈ pdaSubfileSet Q n, ((pdaUserSet Q n).filter fun k ↦ (Q f k).isSome).card ≤ L)

/-- Definitional unfolding of `PaperLib.InformationTheory.IsMLPDA`. -/
lemma isMLPDA_def (L K F Z N : ℕ) (Q : Matrix (Fin F) (Fin K) (Option (Fin N))) :
    IsMLPDA L K F Z N Q =
      ((∀ k : Fin K, (Finset.univ.filter fun f ↦ Q f k = none).card = Z) ∧
       (∀ n : Fin N, ∃ f k, Q f k = some n) ∧
       (∀ k : Fin K, ∀ n : Fin N, (Finset.univ.filter fun f ↦ Q f k = some n).card ≤ 1) ∧
       (∀ n : Fin N, ∀ f ∈ pdaSubfileSet Q n,
         ((pdaUserSet Q n).filter fun k ↦ (Q f k).isSome).card ≤ L)) := by
  rfl

/-- Logical characterization of `PaperLib.InformationTheory.IsMLPDA`. -/
@[grind =]
theorem isMLPDA_iff {L K F Z N : ℕ} {Q : Matrix (Fin F) (Fin K) (Option (Fin N))} :
    IsMLPDA L K F Z N Q ↔
      (∀ k : Fin K, (Finset.univ.filter fun f ↦ Q f k = none).card = Z) ∧
      (∀ n : Fin N, ∃ f k, Q f k = some n) ∧
      (∀ k : Fin K, ∀ n : Fin N, (Finset.univ.filter fun f ↦ Q f k = some n).card ≤ 1) ∧
      (∀ n : Fin N, ∀ f ∈ pdaSubfileSet Q n,
        ((pdaUserSet Q n).filter fun k ↦ (Q f k).isSome).card ≤ L) :=
  Iff.rfl

namespace IsMLPDA

variable {L K F Z N : ℕ} {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}

/-- Condition (C1): every column `k` has exactly `Z` cached (`none`) entries. -/
theorem card_filter_eq_none (hQ : IsMLPDA L K F Z N Q) (k : Fin K) :
    (Finset.univ.filter fun f ↦ Q f k = none).card = Z :=
  hQ.1 k

/-- Condition (C2): every transmission slot `n` appears at least once in `Q`. -/
theorem exists_entry_eq_some (hQ : IsMLPDA L K F Z N Q) (n : Fin N) :
    ∃ f k, Q f k = some n :=
  hQ.2.1 n

/-- Condition (C3): every slot `n` appears at most once in each column `k`. -/
theorem card_filter_eq_some_le_one (hQ : IsMLPDA L K F Z N Q) (k : Fin K) (n : Fin N) :
    (Finset.univ.filter fun f ↦ Q f k = some n).card ≤ 1 :=
  hQ.2.2.1 k n

/-- Condition (C4): for every slot `n` and subfile `f ∈ pdaSubfileSet Q n`, at most `L` active
users in `pdaUserSet Q n` lack subfile `f` in their cache. -/
theorem card_filter_isSome_le (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {f : Fin F}
    (hf : f ∈ pdaSubfileSet Q n) :
    ((pdaUserSet Q n).filter fun k ↦ (Q f k).isSome).card ≤ L :=
  hQ.2.2.2 n f hf

/-! ### 3. Core combinatorial properties -/

/-- Whenever a user `k : Fin K` exists, condition (C1) forces `Z ≤ F`. -/
theorem z_le_f (hQ : IsMLPDA L K F Z N Q) (k : Fin K) : Z ≤ F := by
  calc
    Z = (Finset.univ.filter fun f ↦ Q f k = none).card := (hQ.card_filter_eq_none k).symm
    _ ≤ (Finset.univ : Finset (Fin F)).card := Finset.card_le_univ _
    _ = F := Fintype.card_fin F

/-- Whenever `0 < K`, condition (C1) forces `Z ≤ F`. -/
theorem z_le_f_of_pos (hQ : IsMLPDA L K F Z N Q) (hK : 0 < K) : Z ≤ F :=
  hQ.z_le_f ⟨0, hK⟩

/-- Exact cardinality of the temporal index set: `#(pdaTempIndexSet Q k) = F - Z`. -/
theorem card_pdaTempIndexSet (hQ : IsMLPDA L K F Z N Q) (k : Fin K) :
    (pdaTempIndexSet Q k).card = F - Z := by
  have hcomp : pdaTempIndexSet Q k = (Finset.univ.filter fun f ↦ Q f k = none)ᶜ := by
    ext f
    simp [mem_pdaTempIndexSet, Option.isSome_iff_ne_none]
  rw [hcomp, Finset.card_compl, Fintype.card_fin, hQ.card_filter_eq_none k]

/-- By condition (C2), every transmission slot `n` has a nonempty active-user set. -/
theorem nonempty_pdaUserSet (hQ : IsMLPDA L K F Z N Q) (n : Fin N) :
    (pdaUserSet Q n).Nonempty := by
  obtain ⟨f, k, hfk⟩ := hQ.exists_entry_eq_some n
  exact ⟨k, mem_pdaUserSet.mpr ⟨f, hfk⟩⟩

/-- By condition (C2), every transmission slot `n` has a nonempty subfile set. -/
theorem nonempty_pdaSubfileSet (hQ : IsMLPDA L K F Z N Q) (n : Fin N) :
    (pdaSubfileSet Q n).Nonempty := by
  obtain ⟨f, k, hfk⟩ := hQ.exists_entry_eq_some n
  exact ⟨f, mem_pdaSubfileSet.mpr ⟨k, hfk⟩⟩

/-- By condition (C3) (no-SIC property), every active user `k ∈ pdaUserSet Q n` receives a unique
subfile `f : Fin F` in transmission slot `n`. -/
theorem existsUnique_row_of_mem_pdaUserSet (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {k : Fin K}
    (hk : k ∈ pdaUserSet Q n) : ∃! f : Fin F, Q f k = some n := by
  obtain ⟨f₀, hf₀⟩ := mem_pdaUserSet.mp hk
  refine ⟨f₀, hf₀, fun f hf ↦ ?_⟩
  have hle : (Finset.univ.filter fun r ↦ Q r k = some n).card ≤ 1 :=
    hQ.card_filter_eq_some_le_one k n
  exact Finset.card_le_one.mp hle f (by simp [hf]) f₀ (by simp [hf₀])

end IsMLPDA

/-- Chosen subfile row `f : Fin F` transmitted to active user `k ∈ pdaUserSet Q n` in slot `n`. -/
noncomputable def pdaTxRow {F K N : ℕ} (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) (hk : k ∈ pdaUserSet Q n) : Fin F :=
  Classical.choose (mem_pdaUserSet.mp hk)

/-- Definitional unfolding of `PaperLib.InformationTheory.pdaTxRow`. -/
lemma pdaTxRow_def {F K N : ℕ} (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) (hk : k ∈ pdaUserSet Q n) :
    pdaTxRow Q n k hk = Classical.choose (mem_pdaUserSet.mp hk) := by rfl

/-- Specification of `PaperLib.InformationTheory.pdaTxRow`: `Q (pdaTxRow Q n k hk) k = some n`. -/
theorem pdaTxRow_spec {F K N : ℕ} (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) (hk : k ∈ pdaUserSet Q n) :
    Q (pdaTxRow Q n k hk) k = some n :=
  Classical.choose_spec (mem_pdaUserSet.mp hk)

/-- The chosen transmission row `pdaTxRow Q n k hk` belongs to `pdaSubfileSet Q n`. -/
theorem pdaTxRow_mem_pdaSubfileSet {F K N : ℕ} (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) (hk : k ∈ pdaUserSet Q n) :
    pdaTxRow Q n k hk ∈ pdaSubfileSet Q n :=
  mem_pdaSubfileSet.mpr ⟨k, pdaTxRow_spec Q n k hk⟩

/-- Uniqueness of `PaperLib.InformationTheory.pdaTxRow` in an MLPDA: any `f` with `Q f k = some n`
equals `pdaTxRow Q n k hk`. -/
theorem IsMLPDA.pdaTxRow_eq {L K F Z N : ℕ} {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {k : Fin K} (hk : k ∈ pdaUserSet Q n)
    {f : Fin F} (hf : Q f k = some n) : pdaTxRow Q n k hk = f := by
  obtain ⟨f₀, _, huniq⟩ := hQ.existsUnique_row_of_mem_pdaUserSet hk
  exact (huniq _ (pdaTxRow_spec Q n k hk)).trans (huniq f hf).symm

end Axioms

/-! ### 4. Interference sets and zero-forcing precoding -/

section ZeroForcing

variable {L K F Z N : ℕ}

/-- Transmit interference set of user `k` in slot `n`: when `k ∈ pdaUserSet Q n`, the active users
`j ∈ pdaUserSet Q n` distinct from `k` that do not cache `pdaTxRow Q n k hk` (and `∅` otherwise).
-/
noncomputable def pdaInterferenceSet (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) : Finset (Fin K) :=
  if hk : k ∈ pdaUserSet Q n then
    ((pdaUserSet Q n).erase k).filter fun j ↦ (Q (pdaTxRow Q n k hk) j).isSome
  else ∅

/-- Definitional unfolding of `PaperLib.InformationTheory.pdaInterferenceSet`. -/
lemma pdaInterferenceSet_def (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) :
    pdaInterferenceSet Q n k =
      if hk : k ∈ pdaUserSet Q n then
        ((pdaUserSet Q n).erase k).filter fun j ↦ (Q (pdaTxRow Q n k hk) j).isSome
      else ∅ := by rfl

/-- Evaluation of `PaperLib.InformationTheory.pdaInterferenceSet` when `k ∈ pdaUserSet Q n`. -/
theorem pdaInterferenceSet_of_mem {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    {n : Fin N} {k : Fin K} (hk : k ∈ pdaUserSet Q n) :
    pdaInterferenceSet Q n k =
      ((pdaUserSet Q n).erase k).filter fun j ↦ (Q (pdaTxRow Q n k hk) j).isSome :=
  dite_eq_left hk

/-- Evaluation of `PaperLib.InformationTheory.pdaInterferenceSet` when `k ∉ pdaUserSet Q n`. -/
theorem pdaInterferenceSet_of_notMem {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    {n : Fin N} {k : Fin K} (hk : k ∉ pdaUserSet Q n) :
    pdaInterferenceSet Q n k = ∅ :=
  dite_eq_right hk

/-- Membership characterization for `PaperLib.InformationTheory.pdaInterferenceSet`. -/
@[simp, grind =]
theorem mem_pdaInterferenceSet {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    {n : Fin N} {k j : Fin K} :
    j ∈ pdaInterferenceSet Q n k ↔
      ∃ hk : k ∈ pdaUserSet Q n,
        j ∈ pdaUserSet Q n ∧ j ≠ k ∧ (Q (pdaTxRow Q n k hk) j).isSome := by
  by_cases hk : k ∈ pdaUserSet Q n
  · rw [pdaInterferenceSet_of_mem hk]
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨⟨hjk, hj⟩, hsome⟩
      exact ⟨hk, hj, hjk, hsome⟩
    · rintro ⟨_, hj, hjk, hsome⟩
      exact ⟨⟨hjk, hj⟩, hsome⟩
  · rw [pdaInterferenceSet_of_notMem hk]
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨hk', _⟩
    exact hk hk'

/-- Receive interference set of user `k` in slot `n`: active users `i ∈ (pdaUserSet Q n).erase k`
whose transmission interferes with user `k` (`k ∈ pdaInterferenceSet Q n i`). -/
noncomputable def pdaRecvInterferenceSet (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) : Finset (Fin K) :=
  ((pdaUserSet Q n).erase k).filter fun i ↦ k ∈ pdaInterferenceSet Q n i

/-- Definitional unfolding of `PaperLib.InformationTheory.pdaRecvInterferenceSet`. -/
lemma pdaRecvInterferenceSet_def (Q : Matrix (Fin F) (Fin K) (Option (Fin N)))
    (n : Fin N) (k : Fin K) :
    pdaRecvInterferenceSet Q n k =
      ((pdaUserSet Q n).erase k).filter fun i ↦ k ∈ pdaInterferenceSet Q n i := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.pdaRecvInterferenceSet`. -/
@[simp, grind =]
theorem mem_pdaRecvInterferenceSet {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    {n : Fin N} {k i : Fin K} :
    i ∈ pdaRecvInterferenceSet Q n k ↔
      i ∈ pdaUserSet Q n ∧ i ≠ k ∧ k ∈ pdaInterferenceSet Q n i := by
  simp only [pdaRecvInterferenceSet, Finset.mem_filter, Finset.mem_erase, ne_eq]
  tauto

/-- Duality between `PaperLib.InformationTheory.pdaRecvInterferenceSet` and
`PaperLib.InformationTheory.pdaInterferenceSet`. -/
theorem mem_pdaRecvInterferenceSet_iff {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    {n : Fin N} {k i : Fin K} :
    i ∈ pdaRecvInterferenceSet Q n k ↔ k ∈ pdaInterferenceSet Q n i := by
  rw [mem_pdaRecvInterferenceSet]
  refine ⟨fun h ↦ h.2.2, fun hi ↦ ?_⟩
  rcases mem_pdaInterferenceSet.mp hi with ⟨hiu, _, hki, _⟩
  exact ⟨hiu, hki.symm, hi⟩

/-- Any active user `j ∈ (pdaUserSet Q n).erase k` omitted from `pdaInterferenceSet Q n k` already
caches `pdaTxRow Q n k hk`. -/
theorem mem_pdaCacheSet_of_notMem_pdaInterferenceSet
    {Q : Matrix (Fin F) (Fin K) (Option (Fin N))} {n : Fin N} {k j : Fin K}
    (hk : k ∈ pdaUserSet Q n) (hj : j ∈ pdaUserSet Q n) (hjk : j ≠ k)
    (hjI : j ∉ pdaInterferenceSet Q n k) :
    j ∈ pdaCacheSet Q (pdaTxRow Q n k hk) := by
  rw [mem_pdaCacheSet, ← Option.not_isSome_iff_eq_none]
  intro hsome
  exact hjI (mem_pdaInterferenceSet.mpr ⟨hk, hj, hjk, hsome⟩)

namespace IsMLPDA

/-- In an MLPDA, any active user `j ∈ (pdaUserSet Q n).erase k` omitted from
`pdaInterferenceSet Q n k` already caches the unique subfile `f` transmitted to `k` in slot `n`. -/
theorem mem_pdaCacheSet_of_notMem_pdaInterferenceSet
    {Q : Matrix (Fin F) (Fin K) (Option (Fin N))} (hQ : IsMLPDA L K F Z N Q)
    {n : Fin N} {k j : Fin K} {f : Fin F} (hf : Q f k = some n)
    (hj : j ∈ pdaUserSet Q n) (hjk : j ≠ k) (hjI : j ∉ pdaInterferenceSet Q n k) :
    j ∈ pdaCacheSet Q f := by
  have hk : k ∈ pdaUserSet Q n := mem_pdaUserSet.mpr ⟨f, hf⟩
  rw [← hQ.pdaTxRow_eq hk hf]
  exact PaperLib.InformationTheory.mem_pdaCacheSet_of_notMem_pdaInterferenceSet hk hj hjk hjI

/-- Condition (C4) bounds the interference set size of every active user `k ∈ pdaUserSet Q n` by
`#(pdaInterferenceSet Q n k) + 1 ≤ L`. -/
theorem card_pdaInterferenceSet_add_one_le {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {k : Fin K} (hk : k ∈ pdaUserSet Q n) :
    (pdaInterferenceSet Q n k).card + 1 ≤ L := by
  let S : Finset (Fin K) := (pdaUserSet Q n).filter fun j ↦ (Q (pdaTxRow Q n k hk) j).isSome
  have hI_eq : pdaInterferenceSet Q n k = S.erase k := by
    ext j
    simp only [pdaInterferenceSet_of_mem hk, S, Finset.mem_filter, Finset.mem_erase, ne_eq]
    tauto
  have hkS : k ∈ S := by
    simp only [S, Finset.mem_filter]
    exact ⟨hk, by rw [pdaTxRow_spec Q n k hk]; rfl⟩
  rw [hI_eq, Finset.card_erase_add_one hkS]
  exact hQ.card_filter_isSome_le (pdaTxRow_mem_pdaSubfileSet Q n k hk)

/-- Strict inequality `#(pdaInterferenceSet Q n k) < L` for every `k ∈ pdaUserSet Q n`. -/
theorem card_pdaInterferenceSet_lt {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {k : Fin K} (hk : k ∈ pdaUserSet Q n) :
    (pdaInterferenceSet Q n k).card < L :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hQ.card_pdaInterferenceSet_add_one_le hk)

/-- Zero-forcing interference bound `#(pdaInterferenceSet Q n k) ≤ L - 1` for every
`k ∈ pdaUserSet Q n`. -/
theorem card_pdaInterferenceSet_le {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {k : Fin K} (hk : k ∈ pdaUserSet Q n) :
    (pdaInterferenceSet Q n k).card ≤ L - 1 :=
  Nat.le_sub_of_add_le (hQ.card_pdaInterferenceSet_add_one_le hk)

/-- **Zero-forcing precoding feasibility**: for any channel vectors
`h : Fin K → EuclideanSpace ℂ (Fin L)` and any active user `k ∈ pdaUserSet Q n` in an MLPDA,
there exists a nonzero precoding vector `v : EuclideanSpace ℂ (Fin L)` orthogonal to every
interfered channel `h j` with `j ∈ pdaInterferenceSet Q n k`. -/
theorem exists_nonzero_zeroForcing {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {k : Fin K} (hk : k ∈ pdaUserSet Q n)
    (h : Fin K → EuclideanSpace ℂ (Fin L)) :
    ∃ v : EuclideanSpace ℂ (Fin L),
      v ≠ 0 ∧ ∀ j ∈ pdaInterferenceSet Q n k, inner ℂ (h j) v = 0 := by
  let I := pdaInterferenceSet Q n k
  let φ : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] (↥I → ℂ) :=
    { toFun := fun v j ↦ inner ℂ (h j.1) v
      map_add' := fun u v ↦ by
        ext j
        exact inner_add_right (h j.1) u v
      map_smul' := fun c v ↦ by
        ext j
        exact inner_smul_right (h j.1) v c }
  have hdim_lt : Module.finrank ℂ (↥I → ℂ) < Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) := by
    rw [Module.finrank_pi ℂ, Fintype.card_coe, finrank_euclideanSpace_fin]
    exact hQ.card_pdaInterferenceSet_lt hk
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim_lt
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨v, hv_ne, fun j hj ↦ ?_⟩
  have hv0 : φ v = 0 := LinearMap.mem_ker.mp hv_ker
  exact congrFun hv0 ⟨j, hj⟩

/-- Unit-norm zero-forcing precoding feasibility: there exists `v : EuclideanSpace ℂ (Fin L)` with
`‖v‖ = 1` orthogonal to `h j` for every `j ∈ pdaInterferenceSet Q n k`. -/
theorem exists_norm_one_zeroForcing {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}
    (hQ : IsMLPDA L K F Z N Q) {n : Fin N} {k : Fin K} (hk : k ∈ pdaUserSet Q n)
    (h : Fin K → EuclideanSpace ℂ (Fin L)) :
    ∃ v : EuclideanSpace ℂ (Fin L),
      ‖v‖ = 1 ∧ ∀ j ∈ pdaInterferenceSet Q n k, inner ℂ (h j) v = 0 := by
  obtain ⟨u, hu_ne, hu_orth⟩ := hQ.exists_nonzero_zeroForcing hk h
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  refine ⟨((‖u‖ : ℂ)⁻¹) • u, ?_, fun j hj ↦ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  · rw [inner_smul_right, hu_orth j hj, mul_zero]

end IsMLPDA

end ZeroForcing

/-! ### 5. Double counting and the sum-DoF upper bound -/

section SumDoF

namespace IsMLPDA

variable {L K F Z N : ℕ} {Q : Matrix (Fin F) (Fin K) (Option (Fin N))}

/-- Double counting of cached entries: `∑ f : Fin F, #(pdaCacheSet Q f) = K * Z`. -/
theorem sum_card_pdaCacheSet_eq (hQ : IsMLPDA L K F Z N Q) :
    ∑ f : Fin F, (pdaCacheSet Q f).card = K * Z := by
  have h1 : ∀ f : Fin F, (pdaCacheSet Q f).card = ∑ k : Fin K, if Q f k = none then 1 else 0 :=
    fun f ↦ by rw [pdaCacheSet_def, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin K, (∑ f : Fin F, if Q f k = none then 1 else 0) = Z := by
    intro k
    have h := hQ.card_filter_eq_none k
    rwa [Finset.card_filter] at h
  simp [h2]

/-- Double counting of active users across slots: `∑ n : Fin N, #(pdaUserSet Q n) = K * (F - Z)`.
-/
theorem sum_card_pdaUserSet_eq (hQ : IsMLPDA L K F Z N Q) :
    ∑ n : Fin N, (pdaUserSet Q n).card = K * (F - Z) := by
  have hind : ∀ (n : Fin N) (k : Fin K),
      (if k ∈ pdaUserSet Q n then 1 else 0) =
        (Finset.univ.filter fun f : Fin F ↦ Q f k = some n).card := by
    intro n k
    by_cases hk : k ∈ pdaUserSet Q n
    · rw [ite_eq_left hk]
      obtain ⟨f, hf⟩ := mem_pdaUserSet.mp hk
      have hpos : 1 ≤ (Finset.univ.filter fun f : Fin F ↦ Q f k = some n).card :=
        Finset.card_pos.mpr ⟨f, by simp [hf]⟩
      have hle : (Finset.univ.filter fun f : Fin F ↦ Q f k = some n).card ≤ 1 :=
        hQ.card_filter_eq_some_le_one k n
      omega
    · rw [ite_eq_right hk]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      exact hk (mem_pdaUserSet.mpr ⟨f, hf⟩)
  calc
    ∑ n : Fin N, (pdaUserSet Q n).card
      = ∑ n : Fin N, ∑ k : Fin K, if k ∈ pdaUserSet Q n then 1 else 0 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext k
          simp
    _ = ∑ n : Fin N, ∑ k : Fin K,
          (Finset.univ.filter fun f : Fin F ↦ Q f k = some n).card := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ hind n k
    _ = ∑ k : Fin K, ∑ n : Fin N, ∑ f : Fin F, if Q f k = some n then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ k : Fin K, ∑ f : Fin F, ∑ n : Fin N, if Q f k = some n then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ k : Fin K, (pdaTempIndexSet Q k).card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pdaTempIndexSet_def, Finset.card_filter]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          cases hq : Q f k with
          | none => simp
          | some m =>
            simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            have heq : (∑ n : Fin N, if m = n then 1 else 0) =
                ∑ n : Fin N, if n = m then 1 else 0 := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              simp [eq_comm]
            rw [heq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ m)]
    _ = ∑ _k : Fin K, (F - Z) := by
          refine Finset.sum_congr rfl fun k _ ↦ hQ.card_pdaTempIndexSet k
    _ = K * (F - Z) := by simp

/-- For every non-cached entry `Q f k = some n`, the number of active users in slot `n` is at most
`L + #(pdaCacheSet Q f)`. -/
theorem card_pdaUserSet_le_add_card_pdaCacheSet (hQ : IsMLPDA L K F Z N Q)
    {n : Fin N} {f : Fin F} {k : Fin K} (hfk : Q f k = some n) :
    (pdaUserSet Q n).card ≤ L + (pdaCacheSet Q f).card := by
  have hsub : pdaUserSet Q n ⊆
      ((pdaUserSet Q n).filter fun j ↦ (Q f j).isSome) ∪ pdaCacheSet Q f := by
    intro j hj
    rcases Option.eq_none_or_eq_some (Q f j) with hnone | ⟨m, hsome⟩
    · exact Finset.mem_union_right _ (mem_pdaCacheSet.mpr hnone)
    · refine Finset.mem_union_left _ ?_
      simp [hj, hsome]
  have hcard : (pdaUserSet Q n).card ≤
      ((pdaUserSet Q n).filter fun j ↦ (Q f j).isSome).card + (pdaCacheSet Q f).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hfsub : f ∈ pdaSubfileSet Q n := mem_pdaSubfileSet.mpr ⟨k, hfk⟩
  exact hcard.trans (Nat.add_le_add_right (hQ.card_filter_isSome_le hfsub) _)

/-- Row-wise upper bound on the sum of squared active-user counts across slots:
`∑ n : Fin N, #(pdaUserSet Q n) ^ 2 ≤
  ∑ f : Fin F, (K - #(pdaCacheSet Q f)) * (L + #(pdaCacheSet Q f))`. -/
theorem sum_card_pdaUserSet_sq_le (hQ : IsMLPDA L K F Z N Q) :
    ∑ n : Fin N, (pdaUserSet Q n).card ^ 2 ≤
      ∑ f : Fin F, (K - (pdaCacheSet Q f).card) * (L + (pdaCacheSet Q f).card) := by
  let w : Fin F → Fin K → ℕ := fun f k ↦ Option.elim (Q f k) 0 fun n ↦ (pdaUserSet Q n).card
  have hleft : ∑ f : Fin F, ∑ k : Fin K, w f k = ∑ n : Fin N, (pdaUserSet Q n).card ^ 2 := by
    have hsplit : ∀ (f : Fin F) (k : Fin K),
        w f k = ∑ n : Fin N, if Q f k = some n then (pdaUserSet Q n).card else 0 := by
      intro f k
      cases hq : Q f k with
      | none =>
        dsimp [w]
        rw [hq]
        simp
      | some m =>
        dsimp [w]
        rw [hq]
        simp only [Option.elim_some, Option.some.injEq]
        have heq : (∑ n : Fin N, if m = n then (pdaUserSet Q n).card else 0) =
            ∑ n : Fin N, if n = m then (pdaUserSet Q n).card else 0 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp [eq_comm]
        rw [heq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ m)]
    calc
      ∑ f : Fin F, ∑ k : Fin K, w f k
        = ∑ f : Fin F, ∑ k : Fin K, ∑ n : Fin N,
            if Q f k = some n then (pdaUserSet Q n).card else 0 := by
            refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun k _ ↦ hsplit f k
      _ = ∑ n : Fin N, ∑ k : Fin K, ∑ f : Fin F,
            if Q f k = some n then (pdaUserSet Q n).card else 0 := by
            rw [Finset.sum_comm]
            refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ n : Fin N, ∑ k : Fin K,
            (Finset.univ.filter fun f : Fin F ↦ Q f k = some n).card * (pdaUserSet Q n).card := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.card_filter, Finset.sum_mul]
            simp
      _ = ∑ n : Fin N, ∑ k : Fin K,
            (if k ∈ pdaUserSet Q n then 1 else 0) * (pdaUserSet Q n).card := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            by_cases hk : k ∈ pdaUserSet Q n
            · rw [ite_eq_left hk]
              obtain ⟨f, hf⟩ := mem_pdaUserSet.mp hk
              have hpos : 1 ≤ (Finset.univ.filter fun f : Fin F ↦ Q f k = some n).card :=
                Finset.card_pos.mpr ⟨f, by simp [hf]⟩
              have hle : (Finset.univ.filter fun f : Fin F ↦ Q f k = some n).card ≤ 1 :=
                hQ.card_filter_eq_some_le_one k n
              omega
            · rw [ite_eq_right hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro f _ hf
              exact hk (mem_pdaUserSet.mpr ⟨f, hf⟩)
      _ = ∑ n : Fin N, (pdaUserSet Q n).card ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun k : Fin K ↦ k ∈ pdaUserSet Q n) =
                pdaUserSet Q n := by
              ext k
              simp
            rw [hfilt, Finset.sum_const, smul_eq_mul, sq]
  have hright : ∑ f : Fin F, ∑ k : Fin K, w f k ≤
      ∑ f : Fin F, (K - (pdaCacheSet Q f).card) * (L + (pdaCacheSet Q f).card) := by
    refine Finset.sum_le_sum fun f _ ↦ ?_
    calc
      ∑ k : Fin K, w f k
        ≤ ∑ k : Fin K, if k ∉ pdaCacheSet Q f then L + (pdaCacheSet Q f).card else 0 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            cases hq : Q f k with
            | none =>
              dsimp [w]
              rw [hq]
              simp
            | some n =>
              have hnot : k ∉ pdaCacheSet Q f := by simp [mem_pdaCacheSet, hq]
              rw [ite_eq_left hnot]
              dsimp [w]
              rw [hq]
              exact hQ.card_pdaUserSet_le_add_card_pdaCacheSet hq
      _ = ∑ _k ∈ (pdaCacheSet Q f)ᶜ, (L + (pdaCacheSet Q f).card) := by
            have hfilt : Finset.univ.filter (fun k : Fin K ↦ k ∉ pdaCacheSet Q f) =
                (pdaCacheSet Q f)ᶜ := by
              ext k
              simp
            rw [← Finset.sum_filter, hfilt]
      _ = (K - (pdaCacheSet Q f).card) * (L + (pdaCacheSet Q f).card) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin]
  exact hleft ▸ hright

/-- Cleared-denominator integer form of the sum-DoF upper bound for any MLPDA:
`K ^ 2 * (F - Z) ^ 2 * F ≤ N * K * (F - Z) * (K * Z + L * F)`. -/
theorem sumDoF_mul_le_nat (hQ : IsMLPDA L K F Z N Q) :
    K ^ 2 * (F - Z) ^ 2 * F ≤ N * K * (F - Z) * (K * Z + L * F) := by
  by_cases hF : F = 0
  · subst hF
    simp
  by_cases hK : K = 0
  · subst hK
    simp
  have hF_pos : 0 < F := Nat.pos_of_ne_zero hF
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  have hZF : Z ≤ F := hQ.z_le_f_of_pos hK_pos
  have hcs : (K * (F - Z)) ^ 2 ≤ N * ∑ n : Fin N, (pdaUserSet Q n).card ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun n ↦ (pdaUserSet Q n).card)
    rw [Finset.card_univ, Fintype.card_fin, hQ.sum_card_pdaUserSet_eq] at h
    exact h
  have hrow := hQ.sum_card_pdaUserSet_sq_le
  have hrow_cs : (K * (F - Z)) ^ 2 ≤
      N * ∑ f : Fin F, (K - (pdaCacheSet Q f).card) * (L + (pdaCacheSet Q f).card) :=
    hcs.trans (Nat.mul_le_mul_left N hrow)
  have hF_int : (0 : ℤ) < (F : ℤ) := Int.natCast_pos.mpr hF_pos
  have hN_int : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  let s : Fin F → ℤ := fun f ↦ ((pdaCacheSet Q f).card : ℤ)
  have hs_sum : ∑ f : Fin F, s f = (K : ℤ) * (Z : ℤ) := by
    have h := congrArg (Int.ofNat) hQ.sum_card_pdaCacheSet_eq
    simpa [s] using h
  have hsub : ((F - Z : ℕ) : ℤ) = (F : ℤ) - (Z : ℤ) := Int.ofNat_sub hZF
  have hrow_cs_z : ((K : ℤ) * ((F : ℤ) - (Z : ℤ))) ^ 2 ≤
      (N : ℤ) * ∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f) := by
    have hz : (((K * (F - Z)) ^ 2 : ℕ) : ℤ) ≤
        ((N * ∑ f : Fin F, (K - (pdaCacheSet Q f).card) *
          (L + (pdaCacheSet Q f).card) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hrow_cs
    have hs_le : ∀ f : Fin F, (pdaCacheSet Q f).card ≤ K := fun f ↦
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin K)
    have hsum_cast :
        ((∑ f : Fin F, (K - (pdaCacheSet Q f).card) * (L + (pdaCacheSet Q f).card) : ℕ) : ℤ) =
          ∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f) := by
      push_cast
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Int.ofNat_sub (hs_le f)]
    rw [Nat.cast_mul, hsum_cast] at hz
    simpa [Nat.cast_pow, Nat.cast_mul, hsub] using hz
  have hvar_nonneg : (0 : ℤ) ≤ ∑ f : Fin F, ((F : ℤ) * s f - (K : ℤ) * (Z : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hvar_expand : ∑ f : Fin F, ((F : ℤ) * s f - (K : ℤ) * (Z : ℤ)) ^ 2 =
      (F : ℤ) ^ 2 * ∑ f : Fin F, s f ^ 2 - (F : ℤ) * ((K : ℤ) * (Z : ℤ)) ^ 2 := by
    have hstep : ∑ f : Fin F, ((F : ℤ) * s f - (K : ℤ) * (Z : ℤ)) ^ 2 =
        (F : ℤ) ^ 2 * ∑ f : Fin F, s f ^ 2 -
          2 * (F : ℤ) * (K : ℤ) * (Z : ℤ) * ∑ f : Fin F, s f +
          (F : ℤ) * ((K : ℤ) * (Z : ℤ)) ^ 2 := by
      have hconst : ∑ _f : Fin F, ((K : ℤ) * (Z : ℤ)) ^ 2 =
          (F : ℤ) * ((K : ℤ) * (Z : ℤ)) ^ 2 := by
        simp [Finset.sum_const]
      calc
        ∑ f : Fin F, ((F : ℤ) * s f - (K : ℤ) * (Z : ℤ)) ^ 2
          = ∑ f : Fin F, ((F : ℤ) ^ 2 * s f ^ 2 -
              2 * (F : ℤ) * (K : ℤ) * (Z : ℤ) * s f + ((K : ℤ) * (Z : ℤ)) ^ 2) := by
              refine Finset.sum_congr rfl fun f _ ↦ by ring
        _ = (∑ f : Fin F, (F : ℤ) ^ 2 * s f ^ 2) -
              (∑ f : Fin F, 2 * (F : ℤ) * (K : ℤ) * (Z : ℤ) * s f) +
              (∑ _f : Fin F, ((K : ℤ) * (Z : ℤ)) ^ 2) := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (F : ℤ) ^ 2 * ∑ f : Fin F, s f ^ 2 -
              2 * (F : ℤ) * (K : ℤ) * (Z : ℤ) * ∑ f : Fin F, s f +
              (F : ℤ) * ((K : ℤ) * (Z : ℤ)) ^ 2 := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, hconst]
    rw [hstep, hs_sum]
    ring
  have hprod_expand :
      ∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f) =
        (F : ℤ) * (K : ℤ) * (L : ℤ) +
          ((K : ℤ) - (L : ℤ)) * ((K : ℤ) * (Z : ℤ)) - ∑ f : Fin F, s f ^ 2 := by
    have hconst : ∑ _f : Fin F, (K : ℤ) * (L : ℤ) = (F : ℤ) * (K : ℤ) * (L : ℤ) := by
      simp [Finset.sum_const, mul_assoc]
    calc
      ∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f)
        = ∑ f : Fin F, ((K : ℤ) * (L : ℤ) + ((K : ℤ) - (L : ℤ)) * s f - s f ^ 2) := by
            refine Finset.sum_congr rfl fun f _ ↦ by ring
      _ = (∑ _f : Fin F, (K : ℤ) * (L : ℤ)) +
            (∑ f : Fin F, ((K : ℤ) - (L : ℤ)) * s f) - ∑ f : Fin F, s f ^ 2 := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (F : ℤ) * (K : ℤ) * (L : ℤ) +
            ((K : ℤ) - (L : ℤ)) * ((K : ℤ) * (Z : ℤ)) - ∑ f : Fin F, s f ^ 2 := by
            rw [hconst, ← Finset.mul_sum, hs_sum]
  have hF_mul_row :
      (F : ℤ) * ∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f) ≤
        (K : ℤ) * ((F : ℤ) - (Z : ℤ)) * ((K : ℤ) * (Z : ℤ) + (L : ℤ) * (F : ℤ)) := by
    refine le_of_mul_le_mul_left ?_ hF_int
    have hid :
        (F : ℤ) * ((K : ℤ) * ((F : ℤ) - (Z : ℤ)) * ((K : ℤ) * (Z : ℤ) + (L : ℤ) * (F : ℤ))) -
          (F : ℤ) * ((F : ℤ) * ∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f)) =
          ∑ f : Fin F, ((F : ℤ) * s f - (K : ℤ) * (Z : ℤ)) ^ 2 := by
      rw [hprod_expand, hvar_expand]
      ring
    linarith [hvar_nonneg]
  have hfinal_z :
      ((K : ℤ) * ((F : ℤ) - (Z : ℤ))) ^ 2 * (F : ℤ) ≤
        (N : ℤ) * (K : ℤ) * ((F : ℤ) - (Z : ℤ)) * ((K : ℤ) * (Z : ℤ) + (L : ℤ) * (F : ℤ)) := by
    have h1 := mul_le_mul_of_nonneg_right hrow_cs_z hF_int.le
    have h2 : (N : ℤ) * (∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f)) * (F : ℤ) ≤
        (N : ℤ) * ((K : ℤ) * ((F : ℤ) - (Z : ℤ)) * ((K : ℤ) * (Z : ℤ) + (L : ℤ) * (F : ℤ))) := by
      calc
        (N : ℤ) * (∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f)) * (F : ℤ)
          = (N : ℤ) * ((F : ℤ) * ∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f)) := by ring
        _ ≤ (N : ℤ) * ((K : ℤ) * ((F : ℤ) - (Z : ℤ)) * ((K : ℤ) * (Z : ℤ) + (L : ℤ) * (F : ℤ))) :=
            mul_le_mul_of_nonneg_left hF_mul_row hN_int
    calc
      ((K : ℤ) * ((F : ℤ) - (Z : ℤ))) ^ 2 * (F : ℤ)
        ≤ (N : ℤ) * (∑ f : Fin F, ((K : ℤ) - s f) * ((L : ℤ) + s f)) * (F : ℤ) := h1
      _ ≤ (N : ℤ) * ((K : ℤ) * ((F : ℤ) - (Z : ℤ)) *
            ((K : ℤ) * (Z : ℤ) + (L : ℤ) * (F : ℤ))) := h2
      _ = (N : ℤ) * (K : ℤ) * ((F : ℤ) - (Z : ℤ)) *
            ((K : ℤ) * (Z : ℤ) + (L : ℤ) * (F : ℤ)) := by ring
  rw [← Int.ofNat_le]
  push_cast [hsub]
  simpa [mul_pow, mul_assoc] using hfinal_z

/-- **Yang–Wan–Cheng–Qiu–Caire sum-DoF upper bound**: for any $(L, K, F, Z, N)$-MLPDA with
`0 < F` and `0 < N`, the achievable sum degrees of freedom satisfies
`(K * (F - Z) : ℝ) / N ≤ K * ((Z : ℝ) / F) + L`. -/
theorem sumDoF_le (hQ : IsMLPDA L K F Z N Q) (hF : 0 < F) (hN : 0 < N) :
    (K * (F - Z) : ℝ) / N ≤ K * ((Z : ℝ) / F) + L := by
  obtain ⟨_, k₀, _⟩ := hQ.exists_entry_eq_some ⟨0, hN⟩
  have hZF : Z ≤ F := hQ.z_le_f k₀
  have hsub : ((F - Z : ℕ) : ℝ) = (F : ℝ) - (Z : ℝ) := Nat.cast_sub hZF
  have hFr : (0 : ℝ) < F := Nat.cast_pos.mpr hF
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNr, ← hsub]
  have hmul : ((K * (F - Z) : ℕ) : ℝ) * F ≤ N * (K * Z + L * F : ℝ) := by
    by_cases hKFZ : K * (F - Z) = 0
    · rw [hKFZ, Nat.cast_zero, zero_mul]
      positivity
    · have hpos : (0 : ℝ) < ((K * (F - Z) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hKFZ)
      have hnat : ((K ^ 2 * (F - Z) ^ 2 * F : ℕ) : ℝ) ≤
          ((N * K * (F - Z) * (K * Z + L * F) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hQ.sumDoF_mul_le_nat
      have hcast :
          ((K * (F - Z) : ℕ) : ℝ) * (((K * (F - Z) : ℕ) : ℝ) * F) ≤
            ((K * (F - Z) : ℕ) : ℝ) * (N * (K * Z + L * F : ℝ)) := by
        push_cast at hnat ⊢
        linarith
      exact le_of_mul_le_mul_left hcast hpos
  calc
    (K : ℝ) * ((F - Z : ℕ) : ℝ)
      = (((K * (F - Z) : ℕ) : ℝ) * F) / F := by
          rw [Nat.cast_mul, mul_div_cancel_right₀ _ hFr.ne']
    _ ≤ (N * (K * Z + L * F : ℝ)) / F := div_le_div_of_nonneg_right hmul hFr.le
    _ = (K * ((Z : ℝ) / F) + L) * N := by
          field_simp [hFr.ne']

/-- Natural-subtraction cast variant of `PaperLib.InformationTheory.IsMLPDA.sumDoF_le`. -/
theorem sumDoF_nat_le (hQ : IsMLPDA L K F Z N Q) (hF : 0 < F) (hN : 0 < N) :
    ((K * (F - Z) : ℕ) : ℝ) / N ≤ K * ((Z : ℝ) / F) + L := by
  obtain ⟨_, k₀, _⟩ := hQ.exists_entry_eq_some ⟨0, hN⟩
  have hsub : ((F - Z : ℕ) : ℝ) = (F : ℝ) - (Z : ℝ) := Nat.cast_sub (hQ.z_le_f k₀)
  simpa [Nat.cast_mul, hsub] using hQ.sumDoF_le hF hN

end IsMLPDA

end SumDoF

/-! ### 6. Concrete cyclic witnesses and sharpness -/

section Witnesses

/-- Concrete $4 \times 4$ cyclic $(2, 4, 4, 2, 2)$-MLPDA matrix with $L = 2, K = 4, F = 4, Z = 2,
N = 2$: entry `(f, k)` is `some 0` when `(k - f).val = 2`, `some 1` when `(k - f).val = 3`, and
`none` ($\ast$) otherwise. -/
def cyclicMLPDAExample : Matrix (Fin 4) (Fin 4) (Option (Fin 2)) :=
  Matrix.of fun f k ↦
    match (k - f).val with
    | 2 => some 0
    | 3 => some 1
    | _ => none

/-- Entry evaluation lemma for `PaperLib.InformationTheory.cyclicMLPDAExample`. -/
@[simp, grind =]
theorem cyclicMLPDAExample_apply (f k : Fin 4) :
    cyclicMLPDAExample f k =
      match (k - f).val with
      | 2 => some 0
      | 3 => some 1
      | _ => none := by rfl

/-- Positive feasibility witness: `cyclicMLPDAExample` is a valid `(2, 4, 4, 2, 2)`-MLPDA. -/
theorem isMLPDA_cyclicMLPDAExample : IsMLPDA 2 4 4 2 2 cyclicMLPDAExample := by
  rw [isMLPDA_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> decide
  · intro n
    fin_cases n
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 3, by decide⟩
  · intro k n
    fin_cases k <;> fin_cases n <;> decide
  · intro n f _
    fin_cases n <;> fin_cases f <;> decide

/-- Negative witness violating condition (C4): `cyclicMLPDAExample` is not a
`(1, 4, 4, 2, 2)`-MLPDA because slot `0`, subfile `0` has `2 > 1` active non-caching users. -/
theorem not_isMLPDA_one_cyclicMLPDAExample : ¬ IsMLPDA 1 4 4 2 2 cyclicMLPDAExample := by
  intro hQ
  have hf : (0 : Fin 4) ∈ pdaSubfileSet cyclicMLPDAExample 0 :=
    mem_pdaSubfileSet.mpr ⟨2, by decide⟩
  have hle : ((pdaUserSet cyclicMLPDAExample 0).filter
      fun k ↦ (cyclicMLPDAExample 0 k).isSome).card ≤ 1 :=
    hQ.card_filter_isSome_le hf
  have hcard : ((pdaUserSet cyclicMLPDAExample 0).filter
      fun k ↦ (cyclicMLPDAExample 0 k).isSome).card = 2 := by
    decide
  omega

/-- Sharpness witness via `sumDoF_mul_le_nat`: no `(1, 4, 4, 2, 2)`-MLPDA exists. -/
theorem not_exists_isMLPDA_one_four :
    ¬ ∃ Q : Matrix (Fin 4) (Fin 4) (Option (Fin 2)), IsMLPDA 1 4 4 2 2 Q := by
  rintro ⟨Q, hQ⟩
  have h := hQ.sumDoF_mul_le_nat
  norm_num at h

/-- Exact equality witness for `IsMLPDA.sumDoF_le` on the cyclic `(2, 4, 4, 2, 2)`-MLPDA: both
sides equal `4`. -/
theorem sumDoF_cyclicMLPDAExample_eq :
    ((4 * (4 - 2) : ℕ) : ℝ) / 2 = 4 * ((2 : ℝ) / 4) + 2 ∧
      (4 * ((2 : ℝ) / 4) + 2 : ℝ) = 4 := by
  norm_num

/-- Concrete interference calculation on `cyclicMLPDAExample`: in slot `0`, user `2` has unique
interference partner `{3}` (cardinality `1 < 2 = L`). -/
theorem pdaInterferenceSet_cyclicMLPDAExample_zero_two :
    (pdaInterferenceSet cyclicMLPDAExample 0 2).card = 1 := by
  have h2 : (2 : Fin 4) ∈ pdaUserSet cyclicMLPDAExample 0 :=
    mem_pdaUserSet.mpr ⟨0, by decide⟩
  have hrow : pdaTxRow cyclicMLPDAExample 0 2 h2 = 0 :=
    isMLPDA_cyclicMLPDAExample.pdaTxRow_eq h2 (by decide)
  rw [pdaInterferenceSet_of_mem h2, hrow]
  decide

end Witnesses

end PaperLib.InformationTheory
