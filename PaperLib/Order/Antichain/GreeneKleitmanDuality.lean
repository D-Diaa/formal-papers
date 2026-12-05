module

public import PaperLib.Combinatorics.Young.Greene
public import PaperLib.Order.UpperLower.Dilworth

import PaperLib.Optimization.Combinatorial.ShortestPath
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Greene--Kleitman Duality, Conjugate Young Diagrams, and the RSK Shape Bridge

For a finite partially ordered set `P`, this module develops the full Greene--Kleitman--Saks
duality between `k`-chain families, `k`-antichain families, chain partitions, and antichain
partitions, constructs the conjugate chain and antichain Young diagrams associated to `P`, and
derives Dilworth's theorem, Mirsky's theorem, the Erdős--Szekeres monotone subsequence theorem,
and the Robinson--Schensted shape theorem for permutation posets. All proofs use only standard
Lean axioms.
-/

public section

namespace PaperLib.Order.KatonaLawvereGreene

/-! ### `k`-chain and `k`-antichain families, partitions, and cut weights -/

section BasicDefs
variable (P : Type*) [LE P]
/-- A finite subset `U` of `P` is a *`k`-chain family* if it is the union of `k` chains in `P`. -/
def IsKChainFamily (k : ℕ) (U : Finset P) : Prop := ∃ C : Fin k → Finset P,
  (∀ i, IsChain (· ≤ ·) (C i : Set P)) ∧ ∀ x : P, x ∈ U ↔ ∃ i : Fin k, x ∈ C i

/-- Definitional characterization of `IsKChainFamily`. -/
theorem isKChainFamily_def (k : ℕ) (U : Finset P) : IsKChainFamily P k U ↔ ∃ C : Fin k → Finset P,
    (∀ i, IsChain (· ≤ ·) (C i : Set P)) ∧ ∀ x : P, x ∈ U ↔ ∃ i : Fin k, x ∈ C i := by rfl

@[grind =] lemma isKChainFamily_iff (k : ℕ) (U : Finset P) : IsKChainFamily P k U ↔
    ∃ C : Fin k → Finset P,
      (∀ i, IsChain (· ≤ ·) (C i : Set P)) ∧ ∀ x : P, x ∈ U ↔ ∃ i : Fin k, x ∈ C i := by rfl

/-- A finite subset `U` of `P` is a *`k`-antichain family* if it is the union of `k`
antichains. -/
def IsKAntichainFamily (k : ℕ) (U : Finset P) : Prop := ∃ A : Fin k → Finset P,
  (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) ∧ ∀ x : P, x ∈ U ↔ ∃ i : Fin k, x ∈ A i

/-- Definitional characterization of `IsKAntichainFamily`. -/
theorem isKAntichainFamily_def (k : ℕ) (U : Finset P) : IsKAntichainFamily P k U ↔
    ∃ A : Fin k → Finset P,
      (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) ∧ ∀ x : P, x ∈ U ↔ ∃ i : Fin k, x ∈ A i := by rfl

@[grind =] lemma isKAntichainFamily_iff (k : ℕ) (U : Finset P) : IsKAntichainFamily P k U ↔
    ∃ A : Fin k → Finset P,
      (∀ i, IsAntichain (· ≤ ·) (A i : Set P)) ∧ ∀ x : P, x ∈ U ↔ ∃ i : Fin k, x ∈ A i := by rfl

/-- Maximum cardinality `c_k(P)` of a `k`-chain family in a finite ordered set `P`. -/
noncomputable def kChainMax [Fintype P] (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (IsKChainFamily P k)).sup Finset.card

/-- Definitional characterization of `kChainMax`. -/
theorem kChainMax_def [Fintype P] (k : ℕ) : kChainMax P k =
    (by classical exact (Finset.univ.filter (IsKChainFamily P k)).sup Finset.card) := by rfl

/-- Maximum cardinality `a_k(P)` of a `k`-antichain family in a finite ordered set `P`. -/
noncomputable def kAntichainMax [Fintype P] (k : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (IsKAntichainFamily P k)).sup Finset.card

/-- Definitional characterization of `kAntichainMax`. -/
theorem kAntichainMax_def [Fintype P] (k : ℕ) : kAntichainMax P k =
    (by classical exact (Finset.univ.filter (IsKAntichainFamily P k)).sup Finset.card) := by rfl

/-- A finite family `𝒜` of finite subsets of `P` is an *antichain partition* of `P` if every
`A ∈ 𝒜` is a nonempty antichain, distinct members of `𝒜` are disjoint, and `𝒜` covers `P`. -/
def IsAntichainPartition (𝒜 : Finset (Finset P)) : Prop :=
  (∀ A ∈ 𝒜, A.Nonempty ∧ IsAntichain (· ≤ ·) (A : Set P)) ∧
    (𝒜 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A

/-- Definitional characterization of `IsAntichainPartition`. -/
theorem isAntichainPartition_def (𝒜 : Finset (Finset P)) : IsAntichainPartition P 𝒜 ↔
    (∀ A ∈ 𝒜, A.Nonempty ∧ IsAntichain (· ≤ ·) (A : Set P)) ∧
      (𝒜 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A := by rfl

@[grind =] lemma isAntichainPartition_iff (𝒜 : Finset (Finset P)) :
    IsAntichainPartition P 𝒜 ↔ (∀ A ∈ 𝒜, A.Nonempty ∧ IsAntichain (· ≤ ·) (A : Set P)) ∧
      (𝒜 : Set (Finset P)).PairwiseDisjoint id ∧ ∀ x : P, ∃ A ∈ 𝒜, x ∈ A := by rfl

/-- The `k`-cut weight `∑ C ∈ 𝒞, min C.card k` of a finite family of chains `𝒞`. -/
def chainCutWeight {P : Type*} (k : ℕ) (𝒞 : Finset (Finset P)) : ℕ := ∑ C ∈ 𝒞, min C.card k

/-- Definitional characterization of `chainCutWeight`. -/
theorem chainCutWeight_def {P : Type*} (k : ℕ) (𝒞 : Finset (Finset P)) :
    chainCutWeight k 𝒞 = ∑ C ∈ 𝒞, min C.card k := by rfl

/-- The `k`-cut weight `∑ A ∈ 𝒜, min A.card k` of a finite family of antichains `𝒜`. -/
def antichainCutWeight {P : Type*} (k : ℕ) (𝒜 : Finset (Finset P)) : ℕ := ∑ A ∈ 𝒜, min A.card k

/-- Definitional characterization of `antichainCutWeight`. -/
theorem antichainCutWeight_def {P : Type*} (k : ℕ) (𝒜 : Finset (Finset P)) :
    antichainCutWeight k 𝒜 = ∑ A ∈ 𝒜, min A.card k := by rfl
end BasicDefs

section BasicAPI
private lemma family_mono_aux {P : Type*} {Q : Finset P → Prop} (h0 : Q ∅) {k₁ k₂ : ℕ}
    {U : Finset P} (h : ∃ F : Fin k₁ → Finset P, (∀ i, Q (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i)
    (hk : k₁ ≤ k₂) : ∃ F : Fin k₂ → Finset P, (∀ i, Q (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i :=
  let ⟨F, hF, hm⟩ := h; ⟨fun i ↦ if hi : (i : ℕ) < k₁ then F ⟨i, hi⟩ else ∅,
    fun i ↦ by by_cases hi : (i : ℕ) < k₁ <;> simp [hi, hF, h0], fun x ↦ by
    rw [hm]; exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, by simp [j.2, hj]⟩,
      fun ⟨i, hi⟩ ↦ by by_cases hlt : (i : ℕ) < k₁
                       exacts [⟨⟨i, hlt⟩, by simpa [hlt] using hi⟩, by simp [hlt] at hi]⟩⟩

private lemma family_one_iff_aux {P : Type*} {Q : Finset P → Prop} {U : Finset P} :
    (∃ F : Fin 1 → Finset P, (∀ i, Q (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) ↔ Q U :=
  ⟨fun ⟨F, hF, hm⟩ ↦ by convert hF 0 using 1; ext x; rw [hm]; exact
      ⟨fun ⟨i, hi⟩ ↦ by simpa [Fin.eq_zero i] using hi, fun hx ↦ ⟨0, hx⟩⟩,
    fun h ↦ ⟨fun _ ↦ U, fun _ ↦ h, fun _ ↦ ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩⟩⟩

private lemma exists_fam_max {P : Type*} [Fintype P] (Pred : Finset P → Prop) (h0 : Pred ∅) :
    ∃ U : Finset P, Pred U ∧
      U.card = (by classical exact (Finset.univ.filter Pred).sup Finset.card) := by
  classical
  obtain ⟨U, hU, hm⟩ := Finset.exists_mem_eq_sup (s := Finset.univ.filter Pred)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, h0⟩⟩ Finset.card
  exact ⟨U, (Finset.mem_filter.mp hU).2, hm.symm⟩

private lemma family_univ_of_card_le {P : Type*} [Fintype P] {Q : Finset P → Prop}
    (h0 : Q ∅) (hs : ∀ x : P, Q {x}) {k : ℕ} (hk : Fintype.card P ≤ k) :
    ∃ F : Fin k → Finset P, (∀ i, Q (F i)) ∧ ∀ x : P, x ∈ Finset.univ ↔ ∃ i, x ∈ F i :=
  ⟨fun i ↦ if hi : (i : ℕ) < Fintype.card P then {(Fintype.equivFin P).symm ⟨i, hi⟩} else ∅,
    fun i ↦ by by_cases hi : (i : ℕ) < Fintype.card P <;> simp [hi, hs, h0], fun x ↦ ⟨fun _ ↦
      ⟨⟨(Fintype.equivFin P x).1, lt_of_lt_of_le (Fintype.equivFin P x).2 hk⟩,
        by simp [(Fintype.equivFin P x).2]⟩, fun _ ↦ Finset.mem_univ x⟩⟩

private lemma weak_duality_aux {P : Type*} {k : ℕ} {U : Finset P} {ℱ : Finset (Finset P)}
    {F : Fin k → Finset P} (hm : ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) (hc : ∀ x : P, ∃ B ∈ ℱ, x ∈ B)
    (hi : ∀ B ∈ ℱ, ∀ i : Fin k, ∀ [DecidableEq P], (B ∩ F i).card ≤ 1) :
    U.card ≤ ∑ B ∈ ℱ, min B.card k := by
  classical
  refine (Finset.card_le_card fun x hx ↦ let ⟨B, hB, h⟩ := hc x
    Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_inter.mpr ⟨h, hx⟩⟩).trans <|
    Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun B hB ↦
    le_min (Finset.card_le_card Finset.inter_subset_left) <| (Finset.card_le_card fun x hx ↦
      let ⟨i, hxi⟩ := (hm x).mp (Finset.mem_inter.mp hx).2; Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxi⟩⟩).trans <|
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun i _ ↦ hi B hB i).trans (by simp)
variable {P : Type*} [LE P]
/-- The empty set is a `k`-chain family for every `k`. -/
theorem isKChainFamily_empty (k : ℕ) : IsKChainFamily P k ∅ := ⟨fun _ ↦ ∅, by simp, by simp⟩

/-- The empty set is a `k`-antichain family for every `k`. -/
theorem isKAntichainFamily_empty (k : ℕ) : IsKAntichainFamily P k ∅ := ⟨fun _ ↦ ∅, by simp, by simp⟩

/-- Every `k₁`-chain family is a `k₂`-chain family whenever `k₁ ≤ k₂`. -/
theorem IsKChainFamily.mono {k₁ k₂ : ℕ} {U : Finset P} (hU : IsKChainFamily P k₁ U)
    (hk : k₁ ≤ k₂) : IsKChainFamily P k₂ U :=
  family_mono_aux (Q := fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P)) (by simp) hU hk

/-- Every `k₁`-antichain family is a `k₂`-antichain family whenever `k₁ ≤ k₂`. -/
theorem IsKAntichainFamily.mono {k₁ k₂ : ℕ} {U : Finset P} (hU : IsKAntichainFamily P k₁ U)
    (hk : k₁ ≤ k₂) : IsKAntichainFamily P k₂ U :=
  family_mono_aux (Q := fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P)) (by simp) hU hk

/-- A `1`-chain family is simply a chain. -/
theorem isKChainFamily_one_iff (U : Finset P) :
    IsKChainFamily P 1 U ↔ IsChain (· ≤ ·) (U : Set P) :=
  family_one_iff_aux (Q := fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P))

/-- A `1`-antichain family is simply an antichain. -/
theorem isKAntichainFamily_one_iff (U : Finset P) :
    IsKAntichainFamily P 1 U ↔ IsAntichain (· ≤ ·) (U : Set P) :=
  family_one_iff_aux (Q := fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P))

/-- Every `k`-chain family has cardinality at most `kChainMax P k`. -/
theorem IsKChainFamily.card_le_kChainMax [Fintype P] {k : ℕ} {U : Finset P}
    (hU : IsKChainFamily P k U) : U.card ≤ kChainMax P k := by
  classical exact kChainMax_def P k ▸ Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩)

/-- Every `k`-antichain family has cardinality at most `kAntichainMax P k`. -/
theorem IsKAntichainFamily.card_le_kAntichainMax [Fintype P] {k : ℕ} {U : Finset P}
    (hU : IsKAntichainFamily P k U) : U.card ≤ kAntichainMax P k := by
  classical
  exact kAntichainMax_def P k ▸ Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩)

/-- There exists a `k`-chain family attaining `kChainMax P k`. -/
theorem exists_isKChainFamily_card_eq_kChainMax [Fintype P] (k : ℕ) :
    ∃ U : Finset P, IsKChainFamily P k U ∧ U.card = kChainMax P k :=
  (kChainMax_def P k).symm ▸ exists_fam_max _ (isKChainFamily_empty k)

/-- There exists a `k`-antichain family attaining `kAntichainMax P k`. -/
theorem exists_isKAntichainFamily_card_eq_kAntichainMax [Fintype P] (k : ℕ) :
    ∃ U : Finset P, IsKAntichainFamily P k U ∧ U.card = kAntichainMax P k :=
  (kAntichainMax_def P k).symm ▸ exists_fam_max _ (isKAntichainFamily_empty k)

/-- `kChainMax P 0 = 0`. -/
@[simp] theorem kChainMax_zero [Fintype P] : kChainMax P 0 = 0 :=
  let ⟨U, ⟨_, _, hm⟩, hc⟩ := exists_isKChainFamily_card_eq_kChainMax (P := P) 0
  by simp [← hc, show U = ∅ from Finset.ext fun x ↦ by simp [hm]]

/-- `kAntichainMax P 0 = 0`. -/
@[simp] theorem kAntichainMax_zero [Fintype P] : kAntichainMax P 0 = 0 :=
  let ⟨U, ⟨_, _, hm⟩, hc⟩ := exists_isKAntichainFamily_card_eq_kAntichainMax (P := P) 0
  by simp [← hc, show U = ∅ from Finset.ext fun x ↦ by simp [hm]]

/-- `kChainMax P` is monotone in `k`. -/
theorem kChainMax_mono [Fintype P] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : kChainMax P k₁ ≤ kChainMax P k₂ :=
  let ⟨_, hU, hc⟩ := exists_isKChainFamily_card_eq_kChainMax (P := P) k₁
  hc ▸ (hU.mono hk).card_le_kChainMax

/-- `kAntichainMax P` is monotone in `k`. -/
theorem kAntichainMax_mono [Fintype P] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kAntichainMax P k₁ ≤ kAntichainMax P k₂ :=
  let ⟨_, hU, hc⟩ := exists_isKAntichainFamily_card_eq_kAntichainMax (P := P) k₁
  hc ▸ (hU.mono hk).card_le_kAntichainMax

/-- `kChainMax P k ≤ Fintype.card P`. -/
theorem kChainMax_le_card [Fintype P] (k : ℕ) : kChainMax P k ≤ Fintype.card P :=
  let ⟨U, _, hc⟩ := exists_isKChainFamily_card_eq_kChainMax (P := P) k; hc ▸ Finset.card_le_univ U

/-- `kAntichainMax P k ≤ Fintype.card P`. -/
theorem kAntichainMax_le_card [Fintype P] (k : ℕ) : kAntichainMax P k ≤ Fintype.card P :=
  let ⟨U, _, hc⟩ := exists_isKAntichainFamily_card_eq_kAntichainMax (P := P) k
  hc ▸ Finset.card_le_univ U

/-- Once `Fintype.card P ≤ k`, `kChainMax P k = Fintype.card P`. -/
theorem kChainMax_eq_card_of_card_le [Fintype P] {k : ℕ} (hk : Fintype.card P ≤ k) :
    kChainMax P k = Fintype.card P := le_antisymm (kChainMax_le_card k) <| by
  simpa using (family_univ_of_card_le (Q := fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P))
    (by simp) (fun _ ↦ by simp) hk |> IsKChainFamily.card_le_kChainMax)

/-- Once `Fintype.card P ≤ k`, `kAntichainMax P k = Fintype.card P`. -/
theorem kAntichainMax_eq_card_of_card_le [Fintype P] {k : ℕ} (hk : Fintype.card P ≤ k) :
    kAntichainMax P k = Fintype.card P := le_antisymm (kAntichainMax_le_card k) <| by
  simpa using (family_univ_of_card_le (Q := fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P))
    (by simp) (fun _ ↦ by simp) hk |> IsKAntichainFamily.card_le_kAntichainMax)

private lemma card_inter_chain_antichain_le_one [DecidableEq P] {C A : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    (C ∩ A).card ≤ 1 := Finset.card_le_one.mpr fun _ hx _ hy ↦ by
  by_contra hne; simp only [Finset.mem_inter] at hx hy
  exact (hC hx.1 hy.1 hne).elim (hA hx.2 hy.2 hne) (hA hy.2 hx.2 (Ne.symm hne))

/-- Weak duality for `k`-antichain families and chain partitions. -/
theorem card_le_chainCutWeight_of_isKAntichainFamily {k : ℕ} {U : Finset P}
    {𝒞 : Finset (Finset P)} (hU : IsKAntichainFamily P k U)
    (h𝒞 : _root_.Order.IsChainPartition P 𝒞) :
    U.card ≤ chainCutWeight k 𝒞 := let ⟨_, hA, hm⟩ := hU
  weak_duality_aux hm h𝒞.2.2 fun C hC i _ ↦ card_inter_chain_antichain_le_one (h𝒞.1 C hC).2 (hA i)

/-- Weak duality for `k`-chain families and antichain partitions. -/
theorem card_le_antichainCutWeight_of_isKChainFamily {k : ℕ} {U : Finset P}
    {𝒜 : Finset (Finset P)} (hU : IsKChainFamily P k U) (h𝒜 : IsAntichainPartition P 𝒜) :
    U.card ≤ antichainCutWeight k 𝒜 := let ⟨_, hC, hm⟩ := hU
  weak_duality_aux hm h𝒜.2.2 fun A hA i _ ↦ by
    rw [Finset.inter_comm]; exact card_inter_chain_antichain_le_one (hC i) (h𝒜.1 A hA).2

/-- Weak duality for `kAntichainMax`. -/
theorem kAntichainMax_le_chainCutWeight [Fintype P] {k : ℕ} {𝒞 : Finset (Finset P)}
    (h𝒞 : _root_.Order.IsChainPartition P 𝒞) : kAntichainMax P k ≤ chainCutWeight k 𝒞 :=
  let ⟨_, hU, hc⟩ := exists_isKAntichainFamily_card_eq_kAntichainMax (P := P) k
  hc ▸ card_le_chainCutWeight_of_isKAntichainFamily hU h𝒞

/-- Weak duality for `kChainMax`. -/
theorem kChainMax_le_antichainCutWeight [Fintype P] {k : ℕ} {𝒜 : Finset (Finset P)}
    (h𝒜 : IsAntichainPartition P 𝒜) : kChainMax P k ≤ antichainCutWeight k 𝒜 :=
  let ⟨_, hU, hc⟩ := exists_isKChainFamily_card_eq_kChainMax (P := P) k
  hc ▸ card_le_antichainCutWeight_of_isKChainFamily hU h𝒜

/-- For any chain partition `𝒞`, the `1`-cut weight equals `𝒞.card`. -/
theorem chainCutWeight_one_of_isChainPartition {𝒞 : Finset (Finset P)}
    (h𝒞 : _root_.Order.IsChainPartition P 𝒞) : chainCutWeight 1 𝒞 = 𝒞.card := by
  rw [chainCutWeight_def, Finset.sum_congr rfl fun C hC ↦
    min_eq_right (Finset.one_le_card.mpr (h𝒞.1 C hC).1)]; simp

/-- For any antichain partition `𝒜`, the `1`-cut weight equals `𝒜.card`. -/
theorem antichainCutWeight_one_of_isAntichainPartition {𝒜 : Finset (Finset P)}
    (h𝒜 : IsAntichainPartition P 𝒜) : antichainCutWeight 1 𝒜 = 𝒜.card := by
  rw [antichainCutWeight_def, Finset.sum_congr rfl fun A hA ↦
    min_eq_right (Finset.one_le_card.mpr (h𝒜.1 A hA).1)]; simp
end BasicAPI

/-- `kAntichainMax P 1` agrees with `Order.antichainWidth P`. -/
theorem kAntichainMax_one_eq_antichainWidth {P : Type*} [PartialOrder P] [Fintype P] :
    kAntichainMax P 1 = _root_.Order.antichainWidth P := le_antisymm
  (let ⟨U, hU, hc⟩ := exists_isKAntichainFamily_card_eq_kAntichainMax (P := P) 1
   hc ▸ _root_.Order.card_le_antichainWidth ((isKAntichainFamily_one_iff U).mp hU))
  (let ⟨A, hA, hc⟩ := _root_.Order.exists_isAntichain_card_eq_antichainWidth (P := P)
   hc ▸ ((isKAntichainFamily_one_iff A).mpr hA).card_le_kAntichainMax)

/-! ### Private shortest-path potential engine and split-DAG flow network -/

section NetworkDualityEngine
private def cycleEdges {V : Type*} : List V → List (V × V)
  | [] => [] | a :: t => (a :: t).zip (t ++ [a])

private def cycleWeight {V : Type*} (wt : V → V → ℤ) (c : List V) : ℤ :=
  ((cycleEdges c).map fun e ↦ wt e.1 e.2).sum

private lemma pathZip_props {V : Type*} [Quiver V] {adj : V → V → Prop}
    (hadj : ∀ {x y : V}, (x ⟶ y) → adj x y) (wt : V → V → ℤ) : ∀ {u v : V} (p : Quiver.Path u v),
      (∀ e ∈ p.vertices.dropLast.zip p.vertices.tail, adj e.1 e.2) ∧
        ((p.vertices.dropLast.zip p.vertices.tail).map fun e ↦ wt e.1 e.2).sum =
          p.addWeight (fun {x y} _ ↦ wt x y)
  | _, _, .nil => by simp
  | _, _, .cons (b := x) (c := v) q f => by
    have hne := q.vertices_ne_nil; have hl := List.dropLast_append_getLast hne
    rw [q.vertices_getLast hne] at hl
    have hzip : (q.cons f).vertices.dropLast.zip (q.cons f).vertices.tail =
        q.vertices.dropLast.zip q.vertices.tail ++ [(x, v)] := by
      rw [Quiver.Path.vertices_cons, List.concat_eq_append,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil v []), List.dropLast_singleton,
        List.append_nil, List.tail_append_of_ne_nil hne]
      (conv_lhs => arg 1; rw [← hl]); rw [List.zip_append (by simp)]; rfl
    obtain ⟨ih1, ih2⟩ := pathZip_props hadj wt q; rw [hzip, Quiver.Path.addWeight_cons]
    exact ⟨fun e he ↦ (List.mem_append.mp he).elim (ih1 e) fun h ↦
        (List.mem_singleton.mp h) ▸ hadj f, by simp [ih2]⟩

private lemma exists_potential_of_no_neg_cycle {V : Type*} [Finite V]
    (adj : V → V → Prop) (wt : V → V → ℤ) (hsimple : ∀ c : List V, c ≠ [] → c.Nodup →
      (∀ e ∈ cycleEdges c, adj e.1 e.2) → 0 ≤ cycleWeight wt c) :
    ∃ π : V → ℤ, ∀ u v, adj u v → π v - π u ≤ wt u v := by
  let : Quiver V := ⟨fun u v ↦ PLift (adj u v)⟩
  have : ∀ u v : V, Finite (u ⟶ v) := fun _ _ ↦ @Finite.of_subsingleton _ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  let wt' : ∀ {u v : V}, (u ⟶ v) → ℤ := fun {u v} _ ↦ wt u v
  have hcons : Quiver.IsConservativeWeight wt' := fun u p ↦ by
    induction hlen : p.length using Nat.strong_induction_on generalizing u with | _ n ih =>
    by_cases h0 : p.length = 0; · cases p with | nil => simp | cons => simp at h0
    · let c := p.vertices.dropLast; have hclen : c.length = n := by simp [c, hlen]
      have hne : c ≠ [] := (by rw [← List.length_pos_iff_ne_nil]; omega); by_cases hnd : c.Nodup
      · have hzip_cyc : p.vertices.dropLast.zip p.vertices.tail = cycleEdges c := by
          rcases hc : c with _ | ⟨a, t⟩; · exact (hne hc).elim
          have hfull : p.vertices = a :: (t ++ [u]) := by
            rw [← List.dropLast_append_getLast p.vertices_ne_nil, p.vertices_getLast _]
            change c ++ [u] = _; rw [hc]; rfl
          obtain rfl : a = u := Option.some.inj
            ((by rw [hfull]; rfl : p.vertices.head? = some a).symm.trans p.vertices_head?)
          rw [show p.vertices.tail = t ++ [a] by rw [hfull]; rfl,
            show p.vertices.dropLast = a :: t from hc]; rfl
        obtain ⟨hadj_p, hwt_p⟩ := pathZip_props
          (fun {x y} (f : x ⟶ y) ↦ (f : PLift (adj x y)).down) wt p
        have h0c := hsimple c hne hnd (hzip_cyc ▸ hadj_p)
        rwa [cycleWeight, ← hzip_cyc, hwt_p] at h0c
      · rw [List.nodup_iff_injective_get] at hnd; simp only [Function.Injective, not_forall] at hnd
        rcases hnd with ⟨i₀, j₀, hij_eq, hij_ne⟩
        obtain ⟨i, j, hi, hj, hij, hveq⟩ : ∃ (i j : ℕ) (_ : i < c.length) (_ : j < c.length),
            i < j ∧ c[i] = c[j] := (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)).elim
          (fun h ↦ ⟨i₀.1, j₀.1, i₀.2, j₀.2, h, hij_eq⟩)
          (fun h ↦ ⟨j₀.1, i₀.1, j₀.2, i₀.2, h, hij_eq.symm⟩)
        obtain ⟨w, p_j, p₂, hp_split, hp_j_len, hw⟩ :=
          p.exists_eq_comp_and_length_eq_of_lt_length j (by rw [Quiver.Path.vertices_length]; omega)
        obtain ⟨w', p₁, q, hpj_split, hp₁_len, hw'⟩ := p_j.exists_eq_comp_and_length_eq_of_lt_length
          i (by rw [Quiver.Path.vertices_length, hp_j_len]; exact hij.trans (Nat.lt_succ_self j))
        have hcv : p.vertices = p_j.vertices.dropLast ++ p₂.vertices := by
          rw [hp_split, Quiver.Path.vertices_comp]
        have hdl : i < p_j.vertices.dropLast.length := by simp [hp_j_len, hij]
        have hi_pj : i < p_j.vertices.length := by rw [Quiver.Path.vertices_length, hp_j_len]; omega
        have hvi : p.vertices[i]'(by rw [Quiver.Path.vertices_length]; omega) =
            p_j.vertices[i]'hi_pj :=
          (List.getElem_of_eq hcv (by rw [Quiver.Path.vertices_length]; omega)).trans
            ((List.getElem_append_left hdl).trans (List.getElem_dropLast hdl))
        obtain rfl : w' = w := by
          rw [hw', ← hvi, ← List.getElem_dropLast hi, hveq, List.getElem_dropLast hj, ← hw]
        have : j = p₁.length + q.length := by rw [← hp_j_len, hpj_split, Quiver.Path.length_comp]
        have : n = p₁.length + q.length + p₂.length := by
          rw [← hlen, hp_split, hpj_split, Quiver.Path.length_comp, Quiver.Path.length_comp]
        have hwt : p.addWeight wt' = q.addWeight wt' + (p₁.comp p₂).addWeight wt' := by
          simp only [hp_split, hpj_split, Quiver.Path.addWeight_comp]; ac_rfl
        rw [hwt]; exact add_nonneg (ih q.length (by omega) w' q rfl)
          (ih (p₁.comp p₂).length (by rw [Quiver.Path.length_comp]; omega) u (p₁.comp p₂) rfl)
  obtain ⟨π, hπ⟩ :=
    (Quiver.exists_isFeasiblePotential_iff_isConservativeWeight (c := wt')).mpr hcons
  exact ⟨π, fun u v huv ↦ hπ ⟨huv⟩⟩

private inductive Node (P : Type*) | src | snk | neg (x : P) | pos (x : P) deriving DecidableEq

private def nodeEquiv (P : Type*) : Node P ≃ Bool ⊕ (P ⊕ P) where
  toFun | .src => .inl false | .snk => .inl true | .neg x => .inr (.inl x) | .pos x => .inr (.inr x)
  invFun := fun
    | .inl false => .src | .inl true => .snk | .inr (.inl x) => .neg x | .inr (.inr x) => .pos x
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

private local instance instFintypeNode {P : Type*} [Fintype P] : Fintype (Node P) :=
  Fintype.ofEquiv _ (nodeEquiv P).symm

private local instance instNonemptyNode {P : Type*} : Nonempty (Node P) := ⟨.src⟩

private lemma sum_node {P : Type*} [Fintype P] {M : Type*} [AddCommMonoid M] (g : Node P → M) :
    ∑ v : Node P, g v = g .src + g .snk + (∑ x : P, g (.neg x)) + (∑ x : P, g (.pos x)) := by
  classical rw [← (nodeEquiv P).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_bool,
    Fintype.sum_sum_type]; simp only [nodeEquiv, Equiv.coe_fn_symm_mk]; ac_rfl

private structure Flow (P : Type*) [PartialOrder P] [Fintype P] where
  src : P → ℕ
  snk : P → ℕ
  mid : P → ℕ
  ord : P → P → ℕ
  mid_le : ∀ x, mid x ≤ 1
  ord_zero : ∀ x y, ¬ x < y → ord x y = 0
  bal_neg : ∀ x, src x + ∑ y, ord y x = mid x
  bal_pos : ∀ x, snk x + ∑ y, ord x y = mid x

private def Flow.val {P : Type*} [PartialOrder P] [Fintype P] (f : Flow P) : ℕ := ∑ x, f.src x

private def Flow.cov {P : Type*} [PartialOrder P] [Fintype P] (f : Flow P) : ℕ := ∑ x, f.mid x

private lemma Flow.src_le_one {P : Type*} [PartialOrder P] [Fintype P] (f : Flow P) (x : P) :
    f.src x ≤ 1 := by have := f.bal_neg x; have := f.mid_le x; omega

private lemma Flow.snk_le_one {P : Type*} [PartialOrder P] [Fintype P] (f : Flow P) (x : P) :
    f.snk x ≤ 1 := by have := f.bal_pos x; have := f.mid_le x; omega

private lemma Flow.ord_le_one {P : Type*} [PartialOrder P] [Fintype P] (f : Flow P) (x y : P) :
    f.ord x y ≤ 1 := by
  have := Finset.single_le_sum (f := f.ord x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)
  have := f.bal_pos x; have := f.mid_le x; omega

private lemma Flow.ord_lt {P : Type*} [PartialOrder P] [Fintype P] (f : Flow P) {x y : P}
    (h : f.ord x y = 1) : x < y := by by_contra hlt; exact absurd (f.ord_zero x y hlt) (by omega)

private lemma Flow.finite {P : Type*} [PartialOrder P] [Fintype P] : Finite (Flow P) := by
  refine Finite.of_injective (fun f : Flow P ↦
    (fun x ↦ (⟨f.src x, Nat.lt_succ_of_le (f.src_le_one x)⟩ : Fin 2),
     fun x ↦ (⟨f.snk x, Nat.lt_succ_of_le (f.snk_le_one x)⟩ : Fin 2),
     fun x ↦ (⟨f.mid x, Nat.lt_succ_of_le (f.mid_le x)⟩ : Fin 2),
     fun x y ↦ (⟨f.ord x y, Nat.lt_succ_of_le (f.ord_le_one x y)⟩ : Fin 2))) ?_
  rintro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h
  simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2, h3, h4⟩ := h
  congr 1 <;> funext x; exacts [congrArg Fin.val (congrFun h1 x), congrArg Fin.val (congrFun h2 x),
    congrArg Fin.val (congrFun h3 x), funext fun y ↦ congrArg Fin.val (congrFun (congrFun h4 x) y)]

private def Flow.ofSubset {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (S : Finset P) : Flow P :=
  { src := fun x ↦ if x ∈ S then 1 else 0, snk := fun x ↦ if x ∈ S then 1 else 0
    mid := fun x ↦ if x ∈ S then 1 else 0, ord := fun _ _ ↦ 0
    mid_le := fun x ↦ by split_ifs <;> omega
    ord_zero := fun _ _ _ ↦ rfl, bal_neg := fun _ ↦ by simp, bal_pos := fun _ ↦ by simp }

private lemma Flow.to_kChainFamily {P : Type*} [PartialOrder P] [Fintype P] (f : Flow P) :
    ∃ U : Finset P, IsKChainFamily P f.val U ∧ U.card = f.cov := by
  classical
  have huniq {x y₁ y₂ : P} (h1 : f.ord x y₁ = 1) (h2 : f.ord x y₂ = 1) : y₁ = y₂ := by
    by_contra hne; have := Finset.sum_le_sum_of_subset (f := f.ord x) (Finset.subset_univ {y₁, y₂})
    rw [Finset.sum_pair hne, h1, h2] at this; have := f.bal_pos x; have := f.mid_le x; omega
  have hmr {x y : P} (_ : f.ord x y = 1) : f.mid y = 1 := by
    have := Finset.single_le_sum (f := (f.ord · y)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    have := f.bal_neg y; have := f.mid_le y; omega
  let R := Relation.ReflTransGen (fun a b : P ↦ f.ord a b = 1)
  have hR_le : ∀ {a b}, R a b → a ≤ b := fun h ↦ by
    induction h with | refl => exact le_refl _ | tail _ hs ih => exact ih.trans (f.ord_lt hs).le
  have hR_chain (r : P) : IsChain (· ≤ ·) {x : P | R r x} := by
    induction r using WellFoundedGT.induction with | ind r ih =>
    intro a ha b hb _
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨u, hru, hua⟩; · exact Or.inl (hR_le hb)
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨v, hrv, hvb⟩
    · exact Or.inr (hR_le (Relation.ReflTransGen.head hru hua))
    · obtain rfl := huniq hru hrv
      exact if hab : a = b then Or.inl (le_of_eq hab) else ih u (f.ord_lt hru) hua hvb hab
  have hex_root (x : P) : f.mid x = 1 → ∃ r, f.src r = 1 ∧ R r x := by
    induction x using WellFoundedLT.induction with | ind x ih =>
    intro hx; by_cases hs : f.src x = 1; · exact ⟨x, hs, .refl⟩
    have hsum : ∑ y, f.ord y x = 1 := by have := f.src_le_one x; have := f.bal_neg x; omega
    obtain ⟨y, hy⟩ : ∃ y, f.ord y x = 1 := by_contra fun hno ↦ by
      have h0 (y : P) : f.ord y x = 0 := by
        have := f.ord_le_one y x; have := not_exists.mp hno y; omega
      simp [h0] at hsum
    have := Finset.single_le_sum (f := f.ord y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    have := f.bal_pos y; have := f.mid_le y
    obtain ⟨r, hr, hry⟩ := ih y (f.ord_lt hy) (by omega); exact ⟨r, hr, hry.tail hy⟩
  let S : Finset P := Finset.univ.filter fun r ↦ f.src r = 1; have hScard : S.card = f.val := by
    rw [Finset.card_filter, Flow.val]
    exact Finset.sum_congr rfl fun r _ ↦ by have := f.src_le_one r; split_ifs <;> omega
  let e : Fin f.val ≃ {r // r ∈ S} := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  refine ⟨Finset.univ.filter fun x ↦ f.mid x = 1, ⟨fun i ↦ Finset.univ.filter fun x ↦ R (e i).1 x,
    fun i ↦ by rw [Finset.coe_filter]; simpa using hR_chain (e i).1, fun x ↦ ?_⟩, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hmx ↦ let ⟨r, hr, hrx⟩ := hex_root x hmx
        ⟨e.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩, by simpa using hrx⟩,
      fun ⟨i, hR⟩ ↦ by induction hR with
        | refl => have := (Finset.mem_filter.mp (e i).2).2; have := f.bal_neg (e i).1
                  have := f.mid_le (e i).1; omega
        | tail _ hs _ => exact hmr hs⟩
  · rw [Finset.card_filter, Flow.cov]
    exact Finset.sum_congr rfl fun x _ ↦ by have := f.mid_le x; split_ifs <;> omega

private def resAdj {P : Type*} [PartialOrder P] [Fintype P]
    (allowJump : Bool) (f : Flow P) : Node P → Node P → Prop
  | .src, .neg _ => True | .neg x, .src => f.src x = 1
  | .pos _, .snk => True | .snk, .pos x => f.snk x = 1
  | .neg a, .pos b => (a = b ∧ f.mid a = 0) ∨ (b < a ∧ f.ord b a = 1)
  | .pos a, .neg b => (a = b ∧ f.mid a = 1) ∨ a < b
  | .src, .snk => allowJump = true | .snk, .src => allowJump = true | _, _ => False

private def resWt {P : Type*} [DecidableEq P] (k : ℤ) : Node P → Node P → ℤ
  | .src, .neg _ => k | .neg _, .src => -k
  | .neg a, .pos b => if a = b then -1 else 0 | .pos a, .neg b => if a = b then 1 else 0 | _, _ => 0

private lemma flow_ord_sum {P : Type*} [Fintype P] (p : P → Prop) [DecidablePred p] (x : P)
    (o gIn gOut : P → ℕ) (hpx : ¬ p x) (ho : ∀ y, ¬ p y → o y = 0)
    (hIn0 : ∀ y, ¬ p y → y ≠ x → gIn y = 0) (hOut0 : ∀ y, ¬ p y → y ≠ x → gOut y = 0)
    (hb : ∀ y, p y → gOut y ≤ o y) {a b : ℕ} (hEq : a + ∑ y, gIn y = b + ∑ y, gOut y) :
    (a + ∑ y, if p y then o y + gIn y - gOut y else 0) + gIn x = (b + ∑ y, o y) + gOut x := by
  classical
  have hsp (g : P → ℕ) (hg : ∀ y, ¬ p y → y ≠ x → g y = 0) :
      ∑ y, g y = g x + ∑ y, if p y then g y else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun y ↦ if p y then g y else 0) (Finset.mem_univ x)]
    simp only [hpx, ↓reduceIte, zero_add]
    exact congrArg (g x + ·) (Finset.sum_congr rfl fun y hy ↦ by
      by_cases hp : p y <;> simp [hp, fun h ↦ hg y h (Finset.mem_erase.mp hy).1])
  have hbal : (∑ y, if p y then o y + gIn y - gOut y else 0) + (∑ y, if p y then gOut y else 0) =
      (∑ y, o y) + ∑ y, if p y then gIn y else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦
      by by_cases hp : p y; · have := hb y hp; simp [hp]; omega
         · simp [hp, ho y hp]
  rw [hsp gIn hIn0, hsp gOut hOut0] at hEq; omega

private lemma flow_augment_of_nodup_cycle {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (allowJump : Bool) (k : ℤ) (f : Flow P) {c : List (Node P)}
    (hnd : c.Nodup) (hadj : ∀ e ∈ cycleEdges c, resAdj allowJump f e.1 e.2) :
    ∃ f' : Flow P, (allowJump = false → f'.val = f.val) ∧ (k * (f'.val : ℤ) - (f'.cov : ℤ)) =
      (k * (f.val : ℤ) - (f.cov : ℤ)) + cycleWeight (resWt k) c := by
  classical
  let E := cycleEdges c; let ind : Node P → Node P → ℕ := fun u v ↦ if (u, v) ∈ E then 1 else 0
  have hE_fst : E.map Prod.fst = c := by
    cases c with | nil => rfl | cons a t => simp [E, cycleEdges, List.map_fst_zip]
  have hE_snd : (E.map Prod.snd).Perm c := by cases c <;> simp [E, cycleEdges, List.map_snd_zip]
  have hE_nd : E.Nodup := List.Nodup.of_map Prod.fst (by rwa [hE_fst])
  have hdeg (v : Node P) : (∑ u : Node P, ind u v) = ∑ w : Node P, ind v w := by
    have hc (p : Node P × Node P → Node P) (g : Node P → Node P × Node P) (hp : ∀ x, p (g x) = v)
        (hg : ∀ e, p e = v → ∃ x, g x = e) (hi : Function.Injective g) :
        (∑ x : Node P, if g x ∈ E then 1 else 0) = E.countP (fun e ↦ decide (p e = v)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hE_nd.filter _),
        ← Finset.card_filter]
      exact Finset.card_bij (fun x _ ↦ g x) (fun _ hx ↦ by simp [(Finset.mem_filter.mp hx).2, hp])
        (fun _ _ _ _ h ↦ hi h) fun e he ↦ by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
          obtain ⟨x, rfl⟩ := hg e he.2; exact ⟨x, by simp [he.1], rfl⟩
    rw [hc Prod.snd (·, v) (fun _ ↦ rfl) (fun ⟨a, _⟩ h ↦ ⟨a, h ▸ rfl⟩)
        (fun _ _ h ↦ (Prod.mk.inj h).1), hc Prod.fst (v, ·) (fun _ ↦ rfl)
        (fun ⟨_, b⟩ h ↦ ⟨b, h ▸ rfl⟩) (fun _ _ h ↦ (Prod.mk.inj h).2),
      show E.countP (fun e ↦ decide (e.2 = v)) = c.countP (fun x ↦ decide (x = v)) by
        rw [← hE_snd.countP_eq (fun x ↦ decide (x = v)), List.countP_map]; rfl,
      show E.countP (fun e ↦ decide (e.1 = v)) = c.countP (fun x ↦ decide (x = v)) by
        rw [← hE_fst, List.countP_map]; rfl]
  have hind0 (u v : Node P) (h : ¬ resAdj allowJump f u v) : ind u v = 0 :=
    ite_eq_right_iff.mpr fun hm ↦ absurd (hadj (u, v) hm) h
  have hle_ind {u v : Node P} {n : ℕ} (h : (u, v) ∈ E → 1 ≤ n) : ind u v ≤ n := by
    dsimp [ind]; split_ifs with hm; exacts [h hm, Nat.zero_le _]
  have hle_src (x : P) : ind (.neg x) .src ≤ f.src x := hle_ind fun h ↦ le_of_eq (hadj _ h).symm
  have hle_snk (x : P) : ind .snk (.pos x) ≤ f.snk x := hle_ind fun h ↦ le_of_eq (hadj _ h).symm
  have hle_mid (x : P) : ind (.pos x) (.neg x) ≤ f.mid x :=
    hle_ind fun h ↦ (hadj _ h).elim (fun h' ↦ le_of_eq h'.2.symm) (fun h' ↦ absurd h' (lt_irrefl _))
  have hle_ord (x y : P) (hxy : x < y) : ind (.neg y) (.pos x) ≤ f.ord x y :=
    hle_ind fun h ↦ (hadj _ h).elim (fun h' ↦ absurd h'.1 hxy.ne') (fun h' ↦ le_of_eq h'.2.symm)
  let f' : Flow P :=
    { src := fun x ↦ f.src x + ind .src (.neg x) - ind (.neg x) .src
      snk := fun x ↦ f.snk x + ind (.pos x) .snk - ind .snk (.pos x)
      mid := fun x ↦ f.mid x + ind (.neg x) (.pos x) - ind (.pos x) (.neg x)
      ord := fun x y ↦ if x < y then f.ord x y + ind (.pos x) (.neg y) - ind (.neg y) (.pos x)
        else 0
      mid_le := fun x ↦ by
        have := f.mid_le x; by_cases h1 : (.neg x, .pos x) ∈ E
        · rcases hadj _ h1 with ⟨_, hm0⟩ | ⟨hlt, _⟩ <;>
            [simp [ind, h1, hm0]; exact absurd hlt (lt_irrefl _)]
        · simp [ind, h1]; omega
      ord_zero := fun _ _ h ↦ by simp [h]
      bal_neg := fun x ↦ by
        have hd := hdeg (.neg x); rw [sum_node, sum_node] at hd
        simp only [hind0 .snk (.neg x) (by simp [resAdj]), hind0 (.neg x) .snk (by simp [resAdj]),
          fun y ↦ hind0 (.neg y) (.neg x) (by simp [resAdj]), Finset.sum_const_zero, add_zero,
          fun y ↦ hind0 (.neg x) (.neg y) (by simp [resAdj])] at hd
        have := flow_ord_sum (· < x) x (f.ord · x) (fun y ↦ ind (.pos y) (.neg x))
          (fun y ↦ ind (.neg x) (.pos y)) (lt_irrefl x) (f.ord_zero · x)
          (fun _ hlt hne ↦ hind0 _ _ (by simp [resAdj, hlt, hne]))
          (fun _ hlt hne ↦ hind0 _ _ (by simp [resAdj, hlt, hne.symm])) (hle_ord · x) hd
        have := f.bal_neg x; have := hle_src x; have := hle_mid x; omega
      bal_pos := fun x ↦ by
        have hd := hdeg (.pos x); rw [sum_node, sum_node] at hd
        simp only [hind0 .src (.pos x) (by simp [resAdj]), hind0 (.pos x) .src (by simp [resAdj]),
          fun y ↦ hind0 (.pos y) (.pos x) (by simp [resAdj]), Finset.sum_const_zero, add_zero,
          fun y ↦ hind0 (.pos x) (.pos y) (by simp [resAdj]), zero_add] at hd
        have := flow_ord_sum (x < ·) x (f.ord x) (fun y ↦ ind (.pos x) (.neg y))
          (fun y ↦ ind (.neg y) (.pos x)) (lt_irrefl x) (f.ord_zero x)
          (fun _ hlt hne ↦ hind0 _ _ (by simp [resAdj, hlt, hne.symm]))
          (fun _ hlt hne ↦ hind0 _ _ (by simp [resAdj, hlt, hne])) (hle_ord x) hd.symm
        have := f.bal_pos x; have := hle_snk x; have := hle_mid x; omega }
  have hval_nat : f'.val + ∑ x, ind (.neg x) .src = f.val + ∑ x, ind .src (.neg x) := by
    simp only [Flow.val, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp [f']; have := hle_src x; omega
  have hcov_nat : f'.cov + ∑ x, ind (.pos x) (.neg x) = f.cov + ∑ x, ind (.neg x) (.pos x) := by
    simp only [Flow.cov, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp [f']; have := hle_mid x; omega
  refine ⟨f', fun hno ↦ ?_, ?_⟩
  · have hd := hdeg .src; rw [sum_node, sum_node] at hd
    simp only [hind0 .src .src (by simp [resAdj]), hind0 .snk .src (by simp [resAdj, hno]),
      hind0 .src .snk (by simp [resAdj, hno]), fun x ↦ hind0 (.pos x) .src (by simp [resAdj]),
      fun x ↦ hind0 .src (.pos x) (by simp [resAdj]), Finset.sum_const_zero, add_zero, zero_add]
      at hd; omega
  · have hcw : cycleWeight (resWt k) c = ∑ u, ∑ v, (ind u v : ℤ) * resWt k u v := by
      rw [show cycleWeight (resWt k) c = ∑ e ∈ E.toFinset, resWt k e.1 e.2 by
          rw [cycleWeight, ← List.sum_toFinset _ hE_nd], ← Fintype.sum_prod_type',
        ← Finset.sum_subset (Finset.subset_univ E.toFinset)]
      · exact Finset.sum_congr rfl fun e he ↦ by simp [ind, List.mem_toFinset.mp he]
      · intro e _ hne; simp [ind, show e ∉ E from fun h ↦ hne (List.mem_toFinset.mpr h)]
    have hsum_ite (g : P → ℤ) (x : P) (c : ℤ) : (∑ y : P, g y * if x = y then c else 0) =
        g x * c := by rw [Finset.sum_eq_single x (fun y _ h ↦ by simp [h.symm]) (by simp)]; simp
    rw [hcw, sum_node]; simp only [sum_node, resWt, mul_zero, add_zero, zero_add,
      Finset.sum_const_zero, hsum_ite, mul_neg, mul_one, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul]; have hv := congrArg (Nat.cast (R := ℤ)) hval_nat
    have hc := congrArg (Nat.cast (R := ℤ)) hcov_nat; push_cast at hv hc
    have := congrArg (k * ·) (show (f'.val : ℤ) - f.val =
      (∑ x, (ind .src (.neg x) : ℤ)) - ∑ x, (ind (.neg x) .src : ℤ) by linarith); linarith

private lemma Flow.potential_props {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (allowJump : Bool) (k : ℤ) (f : Flow P) (π p : Node P → ℤ) (hp : ∀ v, p v = π v - π .snk)
    (hπ : ∀ u v, resAdj allowJump f u v → π v - π u ≤ resWt k u v) :
    (∀ x, p (.neg x) ≤ p .src + k) ∧ (∀ x, 0 ≤ p (.pos x)) ∧
      (∀ {x y}, x < y → p (.neg y) ≤ p (.pos x)) ∧
      (∀ {x}, f.mid x = 0 → p (.pos x) + 1 ≤ p (.neg x)) ∧
      (∀ {x}, f.mid x = 1 → p (.neg x) ≤ p (.pos x) + 1) ∧
      (f.val : ℤ) * (k + p .src) = ∑ x : P, (f.mid x : ℤ) * (p (.neg x) - p (.pos x)) := by
  refine ⟨fun x ↦ by
      have := hπ .src (.neg x) trivial; simp [resWt] at this; linarith [hp (.neg x), hp .src],
    fun x ↦ by have := hπ (.pos x) .snk trivial; simp [resWt] at this; linarith [hp (.pos x)],
    fun {x y} hlt ↦ by have := hπ (.pos x) (.neg y) (Or.inr hlt)
                       simp [resWt, hlt.ne] at this; linarith [hp (.neg y), hp (.pos x)],
    fun {x} h0 ↦ by have := hπ (.neg x) (.pos x) (Or.inl ⟨rfl, h0⟩)
                    simp [resWt] at this; linarith [hp (.pos x), hp (.neg x)],
    fun {x} h1 ↦ by have := hπ (.pos x) (.neg x) (Or.inl ⟨rfl, h1⟩)
                    simp [resWt] at this; linarith [hp (.neg x), hp (.pos x)], ?_⟩
  have ht {a : ℕ} {z : ℤ} (ha : a ≤ 1) (hz : a = 1 → z = 0) : (a : ℤ) * z = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> [simp; simp [hz rfl]]
  have hS1 : ∑ x, (f.src x : ℤ) * p (.neg x) = (f.val : ℤ) * (k + p .src) := by
    rw [Finset.sum_congr rfl fun x _ ↦ show (f.src x : ℤ) * p (.neg x) =
        (f.src x : ℤ) * (k + p .src) from sub_eq_zero.mp (by
      rw [← mul_sub]; exact ht (f.src_le_one x) fun h ↦ by
        have := hπ .src (.neg x) trivial; have := hπ (.neg x) .src h
        simp only [resWt] at *; linarith [hp (.neg x), hp .src]),
      ← Finset.sum_mul, ← Nat.cast_sum]; rfl
  have hS2 : ∑ x, (f.snk x : ℤ) * p (.pos x) = 0 := Finset.sum_eq_zero fun x _ ↦
    ht (f.snk_le_one x) fun h ↦ by have := hπ (.pos x) .snk trivial; have := hπ .snk (.pos x) h
                                   simp only [resWt] at *; linarith [hp (.pos x)]
  have hS3 : ∑ x, ∑ y, (f.ord x y : ℤ) * (p (.neg y) - p (.pos x)) = 0 := Finset.sum_eq_zero
    fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ht (f.ord_le_one x y) fun h ↦ by
      have hlt := f.ord_lt h; have := hπ (.pos x) (.neg y) (Or.inr hlt)
      have := hπ (.neg y) (.pos x) (Or.inr ⟨hlt, h⟩)
      simp only [resWt, hlt.ne, hlt.ne', ↓reduceIte] at *; linarith [hp (.neg y), hp (.pos x)]
  have hbz (a : P → ℕ) (b : P → P → ℕ) (q : P → ℤ) (h : ∀ x, a x + ∑ y, b x y = f.mid x) :
      (∑ x, (a x : ℤ) * q x) + ∑ x, (∑ y, (b x y : ℤ)) * q x = ∑ x, (f.mid x : ℤ) * q x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by
      have hc : ((a x + ∑ y, b x y : ℕ) : ℤ) = (f.mid x : ℤ) := by exact_mod_cast h x
      push_cast at hc; rw [← add_mul, hc]
  have hneg := hbz f.src (fun x y ↦ f.ord y x) (fun x ↦ p (.neg x)) f.bal_neg
  have hpos := hbz f.snk f.ord (fun x ↦ p (.pos x)) f.bal_pos
  simp only [Finset.sum_mul] at hneg hpos; rw [Finset.sum_comm] at hneg
  simp only [mul_sub, Finset.sum_sub_distrib] at hS3 ⊢; linarith

/-! ### Strong Greene--Kleitman duality and conjugate Young diagrams -/

private lemma partition_union_singletons {P : Type*} [DecidableEq P]
    {Q : Finset P → Prop} (hs : ∀ x : P, Q {x}) (ℱ₀ : Finset (Finset P)) (U₀ : Finset P)
    (hQ₀ : ∀ B ∈ ℱ₀, B.Nonempty ∧ Q B) (hd₀ : (ℱ₀ : Set (Finset P)).PairwiseDisjoint id)
    (hcov : ∀ x : P, (∃ B ∈ ℱ₀, x ∈ B) ↔ x ∉ U₀) :
    let ℱ₁ : Finset (Finset P) := U₀.image ({·} : P → Finset P)
    Disjoint ℱ₀ ℱ₁ ∧ (∀ B ∈ ℱ₀ ∪ ℱ₁, B.Nonempty ∧ Q B) ∧
      ((ℱ₀ ∪ ℱ₁ : Finset (Finset P)) : Set (Finset P)).PairwiseDisjoint id ∧
      ∀ x : P, ∃ B ∈ ℱ₀ ∪ ℱ₁, x ∈ B := by
  intro ℱ₁; have hmix : ∀ B ∈ ℱ₀, ∀ x ∈ U₀, Disjoint B {x} := fun B hB x hx ↦
    Finset.disjoint_singleton_right.mpr fun hB' ↦ (hcov x).mp ⟨B, hB, hB'⟩ hx
  refine ⟨Finset.disjoint_left.mpr fun B h0 h1 ↦ let ⟨x, hx, he⟩ := Finset.mem_image.mp h1
      Finset.disjoint_left.mp (hmix B h0 x hx) (he ▸ Finset.mem_singleton_self x) (by simp),
    fun B hB ↦ (Finset.mem_union.mp hB).elim (hQ₀ B) fun h ↦
      let ⟨x, _, hx⟩ := Finset.mem_image.mp h; hx ▸ ⟨⟨x, by simp⟩, hs x⟩,
    fun B₁ h1 B₂ h2 hne ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp h1) with ha | ha <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp h2) with hb | hb
      exacts [hd₀ ha hb hne,
        let ⟨x, hx, he⟩ := Finset.mem_image.mp hb; he ▸ hmix B₁ ha x hx,
        let ⟨x, hx, he⟩ := Finset.mem_image.mp ha; he ▸ (hmix B₂ hb x hx).symm,
        let ⟨_, _, ha'⟩ := Finset.mem_image.mp ha; let ⟨_, _, hb'⟩ := Finset.mem_image.mp hb
        ha' ▸ hb' ▸ Finset.disjoint_singleton.mpr fun h ↦ hne <| by rw [← ha', ← hb', h]],
    fun x ↦ if hx : x ∈ U₀ then ⟨{x}, Finset.mem_union_right _ (by simp [ℱ₁, hx]), by simp⟩
      else let ⟨B, hB, hxB⟩ := (hcov x).mpr hx; ⟨B, Finset.mem_union_left _ hB, hxB⟩⟩

private lemma exists_partition_of_kFamily {P : Type*} [Fintype P] {Q : Finset P → Prop}
    (hsub : ∀ {S T : Finset P}, Q T → S ⊆ T → Q S) (hs : ∀ x : P, Q {x})
    {k m : ℕ} (hk : 1 ≤ k) {U : Finset P}
    (hU : ∃ F : Fin m → Finset P, (∀ i, Q (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) :
    ∃ ℱ : Finset (Finset P), (∀ B ∈ ℱ, B.Nonempty ∧ Q B) ∧
      (ℱ : Set (Finset P)).PairwiseDisjoint id ∧ (∀ x : P, ∃ B ∈ ℱ, x ∈ B) ∧
      ∑ B ∈ ℱ, min B.card k ≤ Fintype.card P - U.card + k * m := by
  classical
  obtain ⟨F, hF, hm⟩ := hU
  let D : Fin m → Finset P := fun i ↦ F i \ (Finset.univ.filter (· < i)).biUnion F
  let ℱ₀ : Finset (Finset P) := (Finset.univ.image D).filter Finset.Nonempty
  have hD (x : P) : x ∈ U ↔ ∃ i, x ∈ D i := ⟨fun hx ↦ by
    obtain ⟨i, hi⟩ := (hm x).mp hx; let S := Finset.univ.filter fun j : Fin m ↦ x ∈ F j
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact ⟨S.min' hS, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (S.min'_mem hS)).2, fun h ↦
      let ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp h; not_le_of_gt (Finset.mem_filter.mp hj).2
        (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))⟩⟩,
    fun ⟨i, hi⟩ ↦ (hm x).mpr ⟨i, Finset.sdiff_subset hi⟩⟩
  have hcov (x : P) : (∃ B ∈ ℱ₀, x ∈ B) ↔ x ∉ Finset.univ \ U := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, hD]
    exact ⟨fun ⟨_, hB, hxB⟩ ↦ let ⟨i, _, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      ⟨i, hEq ▸ hxB⟩, fun ⟨i, hxi⟩ ↦ ⟨D i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, by simp, rfl⟩, ⟨x, hxi⟩⟩, hxi⟩⟩
  obtain ⟨hd, hQ, hpd, hAll⟩ := partition_union_singletons hs ℱ₀ (Finset.univ \ U)
    (fun B hB ↦ let ⟨hi, hne⟩ := Finset.mem_filter.mp hB
      let ⟨i, _, he⟩ := Finset.mem_image.mp hi; ⟨hne, he ▸ hsub (hF i) Finset.sdiff_subset⟩)
    (fun B₁ h1 B₂ h2 hne ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
      refine Finset.disjoint_left.mpr fun x hxi hxj ↦
        (lt_or_gt_of_ne fun h ↦ hne (congrArg D h)).elim
          (fun hlt ↦ (Finset.mem_sdiff.mp hxj).2 (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.sdiff_subset hxi⟩))
          (fun hgt ↦ (Finset.mem_sdiff.mp hxi).2 (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.sdiff_subset hxj⟩))) hcov
  have h1 : ∑ B ∈ ℱ₀, min B.card k ≤ k * m := (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans
    (by simpa [mul_comm] using Nat.mul_le_mul_right k <|
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_image_le.trans (by simp)))
  have h2 : ∑ B ∈ (Finset.univ \ U).image ({·} : P → Finset P), min B.card k =
      Fintype.card P - U.card := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    simp [min_eq_left hk, Finset.card_sdiff]
  exact ⟨_, hQ, hpd, hAll, by rw [Finset.sum_union hd]; omega⟩

private lemma split_partition_weight {P : Type*} [Fintype P] {Q : Finset P → Prop} {k : ℕ}
    {ℱ : Finset (Finset P)} (hQ : ∀ B ∈ ℱ, B.Nonempty ∧ Q B)
    (hdisj : (ℱ : Set (Finset P)).PairwiseDisjoint id) (hcov : ∀ x : P, ∃ B ∈ ℱ, x ∈ B) :
    ∃ (m : ℕ) (U : Finset P),
      (∃ F : Fin m → Finset P, (∀ i, Q (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) ∧
      ∑ B ∈ ℱ, min B.card k = Fintype.card P - U.card + k * m := by
  classical
  let ℱ_hi := ℱ.filter fun B ↦ k ≤ B.card; let ℱ_lo := ℱ.filter fun B ↦ ¬ k ≤ B.card
  let m := ℱ_hi.card; let U := ℱ_hi.biUnion id
  let e : Fin m ≃ {B // B ∈ ℱ_hi} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  have hU_c : U.card = ∑ B ∈ ℱ_hi, B.card := Finset.card_biUnion fun A hA B hB hne ↦
    hdisj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne
  have hsp : ∑ B ∈ ℱ_hi, B.card + ∑ B ∈ ℱ_lo, B.card = Fintype.card P := by
    rw [Finset.sum_filter_add_sum_filter_not, show ∑ B ∈ ℱ, B.card = (ℱ.biUnion id).card from
      (Finset.card_biUnion fun A hA B hB hne ↦ hdisj hA hB hne).symm]
    congr 1; ext x; simpa using hcov x
  have hw : ∑ B ∈ ℱ, min B.card k = k * m + ∑ B ∈ ℱ_lo, B.card := by
    rw [← Finset.sum_filter_add_sum_filter_not ℱ (fun B ↦ k ≤ B.card),
      Finset.sum_congr rfl fun B hB ↦ min_eq_right (Finset.mem_filter.mp hB).2, Finset.sum_const,
      smul_eq_mul, mul_comm, Finset.sum_congr rfl fun B hB ↦
        min_eq_left (by have := (Finset.mem_filter.mp hB).2; omega)]
  refine ⟨m, U, ⟨fun i ↦ (e i).1, fun i ↦ (hQ _ (Finset.mem_filter.mp (e i).2).1).2, fun x ↦ by
    simp only [U, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨B, hB, hx⟩ ↦ ⟨e.symm ⟨B, hB⟩, by simpa using hx⟩,
      fun ⟨i, hx⟩ ↦ ⟨(e i).1, (e i).2, hx⟩⟩⟩, by omega⟩

variable {P : Type*} [PartialOrder P] [Fintype P]
/-- **Greene--Kleitman duality for `k`-chain families**: `kChainMax P k` equals the minimum
`k`-cut weight over all antichain partitions of `P`. -/
theorem greeneKleitman_kChain_eq_minAntichainCut (k : ℕ) :
    (∃ 𝒜 : Finset (Finset P), IsAntichainPartition P 𝒜 ∧ kChainMax P k = antichainCutWeight k 𝒜) ∧
      ∀ 𝒜 : Finset (Finset P), IsAntichainPartition P 𝒜 →
        kChainMax P k ≤ antichainCutWeight k 𝒜 := by
  classical
  refine ⟨?_, fun 𝒜 h𝒜 ↦ kChainMax_le_antichainCutWeight h𝒜⟩
  let 𝒜s := Finset.univ.image ({·} : P → Finset P)
  have hs : IsAntichainPartition P 𝒜s := by
    simpa [𝒜s, isAntichainPartition_iff] using (partition_union_singletons (P := P)
      (Q := fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P))
      (fun _ ↦ by simp) ∅ Finset.univ (by simp) (by simp) (by simp)).2
  have hsw (hk : 1 ≤ k) : antichainCutWeight k 𝒜s = Fintype.card P := by
    rw [antichainCutWeight_def, Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    simp [min_eq_left hk]
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨𝒜s, hs, by simp [antichainCutWeight_def]⟩
  by_cases hkn : Fintype.card P ≤ k
  · exact ⟨𝒜s, hs, by rw [kChainMax_eq_card_of_card_le hkn, hsw (by omega)]⟩
  have _ := Flow.finite (P := P); have _ := Fintype.ofFinite (Flow P)
  let S : Finset (Flow P) := Finset.univ.filter fun f ↦ f.val = k; have hSne : S.Nonempty := by
    obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P))
      (n := k) (by simp; omega)
    exact ⟨Flow.ofSubset T, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Flow.val, Flow.ofSubset, hT]⟩⟩
  obtain ⟨f, hfS, hfmin⟩ := Finset.exists_min_image S (fun g ↦ -(g.cov : ℤ)) hSne
  have hfval : f.val = k := (Finset.mem_filter.mp hfS).2
  obtain ⟨π, hπ⟩ := exists_potential_of_no_neg_cycle (V := Node P) (resAdj false f) (resWt 0)
    fun c _ hnd hadj ↦ by
      obtain ⟨f', hval', hcost'⟩ := flow_augment_of_nodup_cycle false 0 f hnd hadj
      have := hfmin f' (Finset.mem_filter.mpr ⟨Finset.mem_univ f', (hval' rfl).trans hfval⟩)
      simp only [zero_mul, zero_sub] at hcost'; linarith
  let p : Node P → ℤ := fun v ↦ π v - π .snk
  obtain ⟨hp_neg, hp_pos, hp_ord, hp_m0, hp_m1, htele⟩ :=
    f.potential_props false 0 π p (fun _ ↦ rfl) hπ
  have hfcov : f.cov ≤ kChainMax P k :=
    let ⟨U, hU, hc⟩ := f.to_kChainFamily; hc ▸ hfval ▸ hU.card_le_kChainMax
  by_cases hΔ : p .src ≤ 0
  · have hall (x : P) : f.mid x = 1 := by
      by_contra hne; have h0 : f.mid x = 0 := by have := f.mid_le x; omega
      linarith [hp_neg x, hp_pos x, hp_m0 h0]
    exact ⟨𝒜s, hs, by rw [le_antisymm (kChainMax_le_card k)
      (by simpa [Flow.cov, hall] using hfcov), hsw (by omega)]⟩
  · let Δ : ℕ := (p .src).toNat; have hΔc : (Δ : ℤ) = p .src := by omega
    let U₁0 : Finset P := Finset.univ.filter fun x ↦ f.mid x = 1 ∧ p (.neg x) ≤ p (.pos x)
    let B : ℤ → Finset P := fun r ↦
      Finset.univ.filter fun x ↦ (f.mid x = 0 ∨ p (.neg x) = p (.pos x) + 1) ∧ p (.neg x) = r
    let 𝒜₁ : Finset (Finset P) := (((Finset.range Δ).image
      fun i : ℕ ↦ ((i + 1 : ℕ) : ℤ)).filter fun r ↦ (B r).Nonempty).image B
    have hcov₁ (x : P) : (∃ A ∈ 𝒜₁, x ∈ A) ↔ x ∉ U₁0 := ⟨fun ⟨A, hA, hxA⟩ hx0 ↦ by
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hA; have := (Finset.mem_filter.mp hx0).2
      rcases (Finset.mem_filter.mp hxA).2.1 with h0 | h1 <;> omega, fun hx0 ↦ by
      have hm0 := f.mid_le x; have hBc : f.mid x = 0 ∨ p (.neg x) = p (.pos x) + 1 :=
        (Nat.eq_zero_or_pos (f.mid x)).imp_right fun hpos ↦ by
          have hm1 : f.mid x = 1 := by omega
          have := hp_m1 hm1; simp only [U₁0, Finset.mem_filter, Finset.mem_univ, true_and, hm1]
            at hx0; omega
      have hpx : 1 ≤ p (.neg x) := by
        rcases hBc with h0 | h1 <;> [linarith [hp_pos x, hp_m0 h0]; linarith [hp_pos x]]
      have hxB : x ∈ B (p (.neg x)) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hBc, rfl⟩
      exact ⟨B (p (.neg x)), Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(p (.neg x) - 1).toNat, Finset.mem_range.mpr (by have := hp_neg x; omega), by omega⟩,
        ⟨x, hxB⟩⟩, rfl⟩, hxB⟩⟩
    obtain ⟨hd, hQ, hpd, hAll⟩ := partition_union_singletons
      (Q := fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P)) (fun _ ↦ by simp) 𝒜₁ U₁0
      (fun A hA ↦ let ⟨r, hr, he⟩ := Finset.mem_image.mp hA
        he ▸ ⟨(Finset.mem_filter.mp hr).2, fun x hx y hy hne hle ↦ by
          obtain ⟨hx1, _⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have : p (.pos x) + 1 ≤ r := by
            rcases hx1 with h0 | h1 <;> [linarith [hp_m0 h0]; linarith]
          linarith [hp_ord (lt_of_le_of_ne hle hne),
            (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.2]⟩)
      (fun A₁ h1 A₂ h2 hne ↦ by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| congrArg B
          ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)) hcov₁
    have hsum : Δ * k + U₁0.card ≤ f.cov := by
      suffices (Δ : ℤ) * (k : ℤ) + (U₁0.card : ℤ) ≤ (f.cov : ℤ) by exact_mod_cast this
      rw [show (Δ : ℤ) * (k : ℤ) = ∑ x : P, (f.mid x : ℤ) * (p (.neg x) - p (.pos x)) by
          rw [← htele, hfval, hΔc, zero_add, mul_comm], Flow.cov, Nat.cast_sum,
        show (U₁0.card : ℤ) = ∑ x : P, if f.mid x = 1 ∧ p (.neg x) ≤ p (.pos x) then (1 : ℤ)
          else 0 by simp [U₁0], ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_; have := f.mid_le x; by_cases hm : f.mid x = 0
      · simp [hm]
      · have hm1 : f.mid x = 1 := by omega
        have := hp_m1 hm1; simp only [hm1, Nat.cast_one, one_mul, true_and]; split_ifs <;> omega
    have hw1 : ∑ A ∈ 𝒜₁, min A.card k ≤ Δ * k := (Finset.sum_le_sum fun _ _ ↦
      min_le_right _ _).trans (by simpa using Nat.mul_le_mul_right k <|
        Finset.card_image_le.trans <| (Finset.card_le_card (Finset.filter_subset _ _)).trans <|
          Finset.card_image_le.trans (by simp))
    have hw2 : ∑ A ∈ U₁0.image ({·} : P → Finset P), min A.card k ≤ U₁0.card := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
      exact (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans (by simp)
    exact ⟨𝒜₁ ∪ U₁0.image ({·} : P → Finset P), ⟨hQ, hpd, hAll⟩,
      le_antisymm (kChainMax_le_antichainCutWeight ⟨hQ, hpd, hAll⟩)
        (le_trans (by rw [antichainCutWeight_def, Finset.sum_union hd]; omega) hfcov)⟩

/-- **Greene--Kleitman duality for `k`-antichain families**: `kAntichainMax P k` equals the
minimum `k`-cut weight over all chain partitions of `P`. -/
theorem greeneKleitman_kAntichain_eq_minChainCut (k : ℕ) : (∃ 𝒞 : Finset (Finset P),
      _root_.Order.IsChainPartition P 𝒞 ∧ kAntichainMax P k = chainCutWeight k 𝒞) ∧
      ∀ 𝒞 : Finset (Finset P), _root_.Order.IsChainPartition P 𝒞 →
        kAntichainMax P k ≤ chainCutWeight k 𝒞 := by
  classical
  refine ⟨?_, fun 𝒞 h𝒞 ↦ kAntichainMax_le_chainCutWeight h𝒞⟩; by_cases hk0 : k = 0
  · subst hk0; exact ⟨Finset.univ.image ({·}), by simpa using (partition_union_singletons (P := P)
      (Q := fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P))
      (fun _ ↦ by simp) ∅ Finset.univ (by simp) (by simp) (by simp)).2,
      by simp [chainCutWeight_def]⟩
  have hk1 : 1 ≤ k := (by omega)
  have _ := Flow.finite (P := P); have _ := Fintype.ofFinite (Flow P)
  obtain ⟨f, -, hfmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Flow P))
    (fun g ↦ (k : ℤ) * (g.val : ℤ) - (g.cov : ℤ)) ⟨Flow.ofSubset ∅, Finset.mem_univ _⟩
  obtain ⟨π, hπ⟩ := exists_potential_of_no_neg_cycle (V := Node P) (resAdj true f) (resWt (k : ℤ))
    fun c _ hnd hadj ↦ by
      obtain ⟨f', _, hcost'⟩ := flow_augment_of_nodup_cycle true (k : ℤ) f hnd hadj
      have := hfmin f' (Finset.mem_univ f'); linarith
  let p : Node P → ℤ := fun v ↦ π v - π .snk
  obtain ⟨hp_neg, hp_pos, hp_ord, hp_m0, hp_m1, htele⟩ :=
    f.potential_props true (k : ℤ) π p (fun _ ↦ rfl) hπ
  have hpsrc : p .src = 0 := by
    have := hπ .src .snk rfl; have := hπ .snk .src rfl; simp [resWt] at *; dsimp [p]; linarith
  let A : Fin k → Finset P := fun i ↦
    Finset.univ.filter fun x ↦ p (.pos x) < ((i.1 + 1 : ℕ) : ℤ) ∧ ((i.1 + 1 : ℕ) : ℤ) ≤ p (.neg x)
  let U : Finset P := Finset.univ.filter fun x ↦ p (.pos x) < p (.neg x)
  have hU : IsKAntichainFamily P k U := ⟨A, fun i x hx y hy hne hle ↦ by
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    linarith [hp_ord (lt_of_le_of_ne hle hne)], fun x ↦ by
    simp only [U, A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hlt ↦ let _ := hp_pos x; let _ := hp_neg x
      ⟨⟨(p (.neg x) - 1).toNat, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩,
      fun ⟨_, h1, h2⟩ ↦ lt_of_lt_of_le h1 h2⟩⟩
  have hU_lb : (Fintype.card P : ℤ) - (f.cov : ℤ) + (k : ℤ) * (f.val : ℤ) ≤ (U.card : ℤ) := by
    rw [show (k : ℤ) * (f.val : ℤ) = ∑ x : P, (f.mid x : ℤ) * (p (.neg x) - p (.pos x)) by
        rw [← htele, hpsrc, add_zero, mul_comm],
      show (Fintype.card P : ℤ) - (f.cov : ℤ) = ∑ x : P, (1 - (f.mid x : ℤ)) by
        rw [Finset.sum_sub_distrib]; simp [Flow.cov], ← Finset.sum_add_distrib,
      show (U.card : ℤ) = ∑ x : P, if p (.pos x) < p (.neg x) then (1 : ℤ) else 0 by simp [U]]
    refine Finset.sum_le_sum fun x _ ↦ ?_; have := f.mid_le x; by_cases hm : f.mid x = 0
    exacts [by have := hp_m0 hm; simp [hm, show p (.pos x) < p (.neg x) by omega], by
      have hm1 : f.mid x = 1 := (by omega); have := hp_m1 hm1
      simp only [hm1, Nat.cast_one, sub_self, zero_add, one_mul]; split_ifs <;> omega]
  have hcl : f.cov ≤ Fintype.card P := (Finset.sum_le_sum fun x _ ↦ f.mid_le x).trans (by simp)
  have hU_nat : Fintype.card P - f.cov + k * f.val ≤ U.card := by zify [hcl]; exact hU_lb
  obtain ⟨U_f, hU_f, hU_fc⟩ := f.to_kChainFamily
  obtain ⟨𝒞, h1, h2, h3, hw𝒞⟩ := exists_partition_of_kFamily
    (Q := fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P))
    (fun hT hST ↦ hT.mono (Finset.coe_subset.mpr hST)) (fun _ ↦ by simp) hk1 hU_f
  exact ⟨𝒞, ⟨h1, h2, h3⟩, le_antisymm (kAntichainMax_le_chainCutWeight ⟨h1, h2, h3⟩)
    ((hU_fc ▸ hw𝒞).trans (hU_nat.trans hU.card_le_kAntichainMax))⟩

omit [PartialOrder P] in
private lemma dual_legendre (Q : Finset P → Prop) {M₁ M₂ : ℕ → ℕ}
    (hsub : ∀ {S T : Finset P}, Q T → S ⊆ T → Q S) (hs : ∀ x : P, Q {x})
    (hcap : M₁ (Fintype.card P) = Fintype.card P) (h0 : M₂ 0 = 0)
    (hm1 : ∀ m, M₁ m ≤ Fintype.card P) (hex : ∀ m, ∃ U : Finset P,
      (∃ F : Fin m → Finset P, (∀ i, Q (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) ∧ U.card = M₁ m)
    (hfam : ∀ {m} {U : Finset P},
      (∃ F : Fin m → Finset P, (∀ i, Q (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) → U.card ≤ M₁ m)
    (hwd : ∀ k (ℱ : Finset (Finset P)), (∀ B ∈ ℱ, B.Nonempty ∧ Q B) →
      (ℱ : Set (Finset P)).PairwiseDisjoint id → (∀ x : P, ∃ B ∈ ℱ, x ∈ B) →
      M₂ k ≤ ∑ B ∈ ℱ, min B.card k)
    (hmin : ∀ k, ∃ ℱ : Finset (Finset P), (∀ B ∈ ℱ, B.Nonempty ∧ Q B) ∧
      (ℱ : Set (Finset P)).PairwiseDisjoint id ∧ (∀ x : P, ∃ B ∈ ℱ, x ∈ B) ∧
      M₂ k = ∑ B ∈ ℱ, min B.card k) : (∀ k m, M₂ k ≤ Fintype.card P - M₁ m + k * m) ∧
      ∀ k, ∃ m, M₂ k = Fintype.card P - M₁ m + k * m := by
  have hle (k m : ℕ) : M₂ k ≤ Fintype.card P - M₁ m + k * m := by
    by_cases hk0 : k = 0; · subst hk0; simp [h0]
    obtain ⟨U, hU, hc⟩ := hex m
    obtain ⟨ℱ, h1, h2, h3, hw⟩ := exists_partition_of_kFamily hsub hs (k := k) (by omega) hU
    exact (hwd k ℱ h1 h2 h3).trans (hc ▸ hw)
  refine ⟨hle, fun k ↦ ?_⟩
  by_cases hk0 : k = 0; · subst hk0; exact ⟨Fintype.card P, by simp [h0, hcap]⟩
  obtain ⟨ℱ, h1, h2, h3, hEq⟩ := hmin k
  obtain ⟨m, U, hU, hw⟩ := split_partition_weight (k := k) h1 h2 h3
  have := hfam hU; have := hm1 m; rw [← hEq] at hw; exact ⟨m, le_antisymm (hle k m) (by omega)⟩

private lemma kAntichainMax_legendre :
    (∀ k m, kAntichainMax P k ≤ Fintype.card P - kChainMax P m + k * m) ∧
      ∀ k, ∃ m, kAntichainMax P k = Fintype.card P - kChainMax P m + k * m :=
  dual_legendre (fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P))
    (fun hT hST ↦ hT.mono (Finset.coe_subset.mpr hST)) (fun _ ↦ by simp)
    (kChainMax_eq_card_of_card_le le_rfl) kAntichainMax_zero kChainMax_le_card
    (exists_isKChainFamily_card_eq_kChainMax (P := P))
    (fun hU ↦ IsKChainFamily.card_le_kChainMax hU)
    (fun k _ h1 h2 h3 ↦ kAntichainMax_le_chainCutWeight (k := k) ⟨h1, h2, h3⟩)
    fun k ↦ let ⟨𝒞, h𝒞, h⟩ := (greeneKleitman_kAntichain_eq_minChainCut (P := P) k).1
      ⟨𝒞, h𝒞.1, h𝒞.2.1, h𝒞.2.2, h.trans (chainCutWeight_def k 𝒞)⟩

private lemma sub_antitone_of_legendre {f g : ℕ → ℕ} {n : ℕ} (hm : ∀ {a b}, a ≤ b → f a ≤ f b)
    (hp : (∀ k m, f k ≤ n - g m + k * m) ∧ ∀ k, ∃ m, f k = n - g m + k * m) :
    Antitone (fun k ↦ f (k + 1) - f k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨m, _⟩ := hp.2 (k + 1); have := hp.1 k m; have := hp.1 (k + 2) m
  have := hm (Nat.le_succ k); have := hm (Nat.le_succ (k + 1))
  have : k * m + (k + 2) * m = 2 * ((k + 1) * m) := by linarith
  change f (k + 2) - f (k + 1) ≤ f (k + 1) - f k; omega

/-- Concavity of `kChainMax`: the first differences `c_{k+1}(P) - c_k(P)` are antitone in `k`. -/
theorem kChainMax_sub_antitone : Antitone (fun k ↦ kChainMax P (k + 1) - kChainMax P k) :=
  sub_antitone_of_legendre kChainMax_mono <| dual_legendre
    (fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P))
    (fun hT hST ↦ hT.subset (Finset.coe_subset.mpr hST)) (fun _ ↦ by simp)
    (kAntichainMax_eq_card_of_card_le le_rfl) kChainMax_zero kAntichainMax_le_card
    (exists_isKAntichainFamily_card_eq_kAntichainMax (P := P))
    (fun hU ↦ IsKAntichainFamily.card_le_kAntichainMax hU)
    (fun k _ h1 h2 h3 ↦ kChainMax_le_antichainCutWeight (k := k) ⟨h1, h2, h3⟩)
    fun k ↦ let ⟨𝒜, h𝒜, h⟩ := (greeneKleitman_kChain_eq_minAntichainCut (P := P) k).1
      ⟨𝒜, h𝒜.1, h𝒜.2.1, h𝒜.2.2, h.trans (antichainCutWeight_def k 𝒜)⟩

/-- Concavity of `kAntichainMax`: the first differences `a_{k+1}(P) - a_k(P)` are antitone in
`k`. -/
theorem kAntichainMax_sub_antitone :
    Antitone (fun k ↦ kAntichainMax P (k + 1) - kAntichainMax P k) :=
  sub_antitone_of_legendre kAntichainMax_mono kAntichainMax_legendre
end NetworkDualityEngine

section DiagramAPI
private def diagramOfSeq (n : ℕ) (f : ℕ → ℕ)
    (ha : Antitone fun k ↦ f (k + 1) - f k) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range n).filter fun c ↦ c.2 < f (c.1 + 1) - f c.1
  isLowerSet := fun _ _ hab h ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨⟨hab.1.trans_lt h.1.1, hab.2.trans_lt h.1.2⟩, hab.2.trans_lt (h.2.trans_le (ha hab.1))⟩

private lemma mem_diagramOfSeq_iff {n : ℕ} {f : ℕ → ℕ} {ha : Antitone fun k ↦ f (k + 1) - f k}
    (hle : ∀ k, f k ≤ n) (hcap : ∀ k, n ≤ k → f k = n) (c : ℕ × ℕ) :
    c ∈ diagramOfSeq n f ha ↔ c.2 < f (c.1 + 1) - f c.1 := by
  change c ∈ (Finset.range n ×ˢ Finset.range n).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h ↦ ⟨by by_contra hg; have := hcap c.1 (by omega); have := hcap (c.1 + 1) (by omega)
                    omega, lt_of_lt_of_le h ((Nat.sub_le _ _).trans (hle _))⟩

private lemma rowLen_diagramOfSeq {n : ℕ} {f : ℕ → ℕ} {ha : Antitone fun k ↦ f (k + 1) - f k}
    (hle : ∀ k, f k ≤ n) (hcap : ∀ k, n ≤ k → f k = n) (i : ℕ) :
    (diagramOfSeq n f ha).rowLen i = f (i + 1) - f i := by
  apply le_antisymm <;> by_contra hgt
  · exact lt_irrefl _ <| (mem_diagramOfSeq_iff hle hcap (i, f (i + 1) - f i)).mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  · exact lt_irrefl _ <| YoungDiagram.mem_iff_lt_rowLen.mp <|
      (mem_diagramOfSeq_iff hle hcap (i, (diagramOfSeq n f ha).rowLen i)).mpr (by dsimp; omega)

/-- The Greene chain Young diagram of `P`, with `i`-th row length
`kChainMax P (i + 1) - kChainMax P i`. -/
noncomputable def greeneChainDiagram (P : Type*) [PartialOrder P] [Fintype P] : YoungDiagram :=
  diagramOfSeq (Fintype.card P) (kChainMax P) kChainMax_sub_antitone

/-- The Greene antichain Young diagram of `P`, with `j`-th row length
`kAntichainMax P (j + 1) - kAntichainMax P j`. -/
noncomputable def greeneAntichainDiagram (P : Type*) [PartialOrder P] [Fintype P] :
    YoungDiagram := diagramOfSeq (Fintype.card P) (kAntichainMax P) kAntichainMax_sub_antitone

variable {P : Type*} [PartialOrder P] [Fintype P]
/-- Membership characterization for `greeneChainDiagram P`. -/
@[simp] theorem mem_greeneChainDiagram_iff (c : ℕ × ℕ) :
    c ∈ greeneChainDiagram P ↔ c.2 < kChainMax P (c.1 + 1) - kChainMax P c.1 :=
  mem_diagramOfSeq_iff kChainMax_le_card (fun _ ↦ kChainMax_eq_card_of_card_le) c

/-- Membership characterization for `greeneAntichainDiagram P`. -/
@[simp] theorem mem_greeneAntichainDiagram_iff (c : ℕ × ℕ) :
    c ∈ greeneAntichainDiagram P ↔ c.2 < kAntichainMax P (c.1 + 1) - kAntichainMax P c.1 :=
  mem_diagramOfSeq_iff kAntichainMax_le_card (fun _ ↦ kAntichainMax_eq_card_of_card_le) c

/-- The `i`-th row length of `greeneChainDiagram P` is `kChainMax P (i + 1) - kChainMax P i`. -/
theorem rowLen_greeneChainDiagram (i : ℕ) :
    (greeneChainDiagram P).rowLen i = kChainMax P (i + 1) - kChainMax P i :=
  rowLen_diagramOfSeq kChainMax_le_card (fun _ ↦ kChainMax_eq_card_of_card_le) i

/-- The `j`-th row length of `greeneAntichainDiagram P` is
`kAntichainMax P (j + 1) - kAntichainMax P j`. -/
theorem rowLen_greeneAntichainDiagram (j : ℕ) :
    (greeneAntichainDiagram P).rowLen j = kAntichainMax P (j + 1) - kAntichainMax P j :=
  rowLen_diagramOfSeq kAntichainMax_le_card (fun _ ↦ kAntichainMax_eq_card_of_card_le) j

private lemma sum_range_sub_eq {f : ℕ → ℕ} (h0 : f 0 = 0) (hm : Monotone f) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f (i + 1) - f i) = f k := by
  induction k with | zero => simp [h0] | succ k ih =>
    rw [Finset.sum_range_succ, ih]; have := hm (Nat.le_add_right k 1); omega

/-- Partial sums of row lengths of `greeneChainDiagram P` recover `kChainMax P`. -/
theorem sum_range_rowLen_greeneChainDiagram (k : ℕ) :
    ∑ i ∈ Finset.range k, (greeneChainDiagram P).rowLen i = kChainMax P k := by
  simp_rw [rowLen_greeneChainDiagram]
  exact sum_range_sub_eq kChainMax_zero (fun _ _ h ↦ kChainMax_mono h) k

/-- Partial sums of row lengths of `greeneAntichainDiagram P` recover `kAntichainMax P`. -/
theorem sum_range_rowLen_greeneAntichainDiagram (k : ℕ) :
    ∑ j ∈ Finset.range k, (greeneAntichainDiagram P).rowLen j = kAntichainMax P k := by
  simp_rw [rowLen_greeneAntichainDiagram]
  exact sum_range_sub_eq kAntichainMax_zero (fun _ _ h ↦ kAntichainMax_mono h) k

/-- **Greene--Kleitman--Saks Conjugate-Partition Theorem**: the chain Young diagram and the
antichain Young diagram of any finite partial order `P` are conjugate (transposes). -/
theorem greenePoset_chainAntichain_conjugatePart :
    (greeneChainDiagram P).transpose = greeneAntichainDiagram P := by
  let μ := greeneChainDiagram P; let n := Fintype.card P
  have hi_lt {i j : ℕ} (hm : (i, j) ∈ μ) : i < n := by
    have := (mem_greeneChainDiagram_iff (P := P) (i, j)).mp hm; by_contra hge
    rw [kChainMax_eq_card_of_card_le (by omega), kChainMax_eq_card_of_card_le (by omega)] at this
    dsimp at this; omega
  have hsum_col (k : ℕ) :
      ∑ j ∈ Finset.range k, μ.colLen j = ∑ i ∈ Finset.range n, min (μ.rowLen i) k := by
    rw [Finset.sum_congr rfl fun j _ ↦ show μ.colLen j =
        ∑ i ∈ Finset.range n, if (i, j) ∈ μ then 1 else 0 by
      rw [← Finset.card_filter, show (Finset.range n).filter (fun i ↦ (i, j) ∈ μ) =
        Finset.range (μ.colLen j) by ext i; simp only [Finset.mem_filter, Finset.mem_range,
          YoungDiagram.mem_iff_lt_colLen]; exact ⟨(·.2),
            fun h ↦ ⟨hi_lt (YoungDiagram.mem_iff_lt_colLen.mpr h), h⟩⟩]; simp, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.card_filter, show
      (Finset.range k).filter (fun j ↦ (i, j) ∈ μ) = Finset.range (min (μ.rowLen i) k) by
        ext j; simp [YoungDiagram.mem_iff_lt_rowLen]; omega]; simp
  have hico_eq {m : ℕ} (hm : m ≤ n) : ∑ i ∈ Finset.Ico m n, μ.rowLen i = n - kChainMax P m := by
    have : ∑ i ∈ Finset.range n, μ.rowLen i = n :=
      (sum_range_rowLen_greeneChainDiagram (P := P) n).trans (kChainMax_eq_card_of_card_le le_rfl)
    have : ∑ i ∈ Finset.range m, μ.rowLen i = kChainMax P m := sum_range_rowLen_greeneChainDiagram m
    have := kChainMax_le_card (P := P) m
    have := Finset.sum_range_add_sum_Ico (fun i ↦ μ.rowLen i) hm; omega
  have hcol_eq_a (k : ℕ) : ∑ j ∈ Finset.range k, μ.colLen j = kAntichainMax P k := by
    rw [hsum_col k]; apply le_antisymm
    · obtain ⟨m, hm⟩ := (kAntichainMax_legendre (P := P)).2 k; rw [hm]; by_cases hmn : m ≤ n
      · rw [← Finset.sum_range_add_sum_Ico (fun i ↦ min (μ.rowLen i) k) hmn]
        have : ∑ i ∈ Finset.range m, min (μ.rowLen i) k ≤ k * m :=
          (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans (by simp [mul_comm])
        have : ∑ i ∈ Finset.Ico m n, min (μ.rowLen i) k ≤ n - kChainMax P m :=
          (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans (hico_eq hmn).le
        omega
      · have := Nat.mul_le_mul_left k (show n ≤ m by omega)
        exact (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans (by simp; nlinarith)
    · let S_hi := (Finset.range n).filter fun i ↦ k ≤ μ.rowLen i; let m₀ := S_hi.card
      have hm₀ : m₀ ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      have hS_eq : S_hi = Finset.range m₀ := Finset.eq_of_subset_of_card_le (fun i hi ↦ by
        rw [Finset.mem_range]; by_contra hge
        have : i + 1 ≤ m₀ := (Finset.card_range (i + 1)).symm.trans_le <| Finset.card_le_card
          fun t ht ↦ let ⟨hin, hik⟩ := Finset.mem_filter.mp hi
            have hti := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hti.trans_lt (Finset.mem_range.mp hin)),
              hik.trans (μ.rowLen_anti t i hti)⟩
        omega) (by simp [m₀])
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ min (μ.rowLen i) k) hm₀,
        Finset.sum_congr rfl fun i hi ↦ min_eq_right
          (Finset.mem_filter.mp (by rwa [hS_eq] : i ∈ S_hi)).2,
        Finset.sum_congr rfl fun i hi ↦ min_eq_left <| Nat.le_of_not_lt fun h ↦ (show i ∉ S_hi by
          rw [hS_eq, Finset.mem_range]; have := (Finset.mem_Ico.mp hi).1; omega)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2, h.le⟩),
        hico_eq hm₀, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm, add_comm]
      exact (kAntichainMax_legendre (P := P)).1 k m₀
  ext ⟨j, i⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_transpose, YoungDiagram.mem_iff_lt_rowLen, rowLen_greeneAntichainDiagram]
  have := hcol_eq_a (j + 1); have := hcol_eq_a j; rw [Finset.sum_range_succ] at *
  rw [show μ.colLen j = kAntichainMax P (j + 1) - kAntichainMax P j by omega]

/-- The `j`-th column length of `greeneChainDiagram P` equals
`kAntichainMax P (j + 1) - kAntichainMax P j`. -/
theorem colLen_greeneChainDiagram (j : ℕ) :
    (greeneChainDiagram P).colLen j = kAntichainMax P (j + 1) - kAntichainMax P j := by
  rw [← YoungDiagram.rowLen_transpose, greenePoset_chainAntichain_conjugatePart,
    rowLen_greeneAntichainDiagram]

/-- The `i`-th column length of `greeneAntichainDiagram P` equals
`kChainMax P (i + 1) - kChainMax P i`. -/
theorem colLen_greeneAntichainDiagram (i : ℕ) :
    (greeneAntichainDiagram P).colLen i = kChainMax P (i + 1) - kChainMax P i := by
  rw [← greenePoset_chainAntichain_conjugatePart, YoungDiagram.colLen_transpose,
    rowLen_greeneChainDiagram]

/-- The number of cells of `greeneChainDiagram P` equals `Fintype.card P`. -/
theorem greeneChainDiagram_card : (greeneChainDiagram P).card = Fintype.card P := by
  let μ := greeneChainDiagram P; let n := Fintype.card P; change μ.cells.card = n
  rw [show μ.cells = (Finset.range n).biUnion fun i ↦ {i} ×ˢ Finset.range (μ.rowLen i) by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_product, Finset.mem_singleton, YoungDiagram.mem_iff_lt_rowLen]
      refine ⟨fun hj ↦ ⟨i, ?_, rfl, hj⟩, fun ⟨_, _, hiEq, hj⟩ ↦ hiEq ▸ hj⟩
      rw [rowLen_greeneChainDiagram] at hj; by_contra hge
      rw [kChainMax_eq_card_of_card_le (by omega), kChainMax_eq_card_of_card_le (by omega)] at hj
      omega,
    Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne <|
      (Finset.mem_singleton.mp (Finset.mem_product.mp h1).1).symm.trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp h2).1)]
  simpa using (sum_range_rowLen_greeneChainDiagram (P := P) n).trans
    (kChainMax_eq_card_of_card_le le_rfl)

/-- The number of cells of `greeneAntichainDiagram P` equals `Fintype.card P`. -/
theorem greeneAntichainDiagram_card : (greeneAntichainDiagram P).card = Fintype.card P := by
  rw [← greenePoset_chainAntichain_conjugatePart, YoungDiagram.card_transpose,
    greeneChainDiagram_card]
end DiagramAPI

/-! ### Classical corollaries: Dilworth, Mirsky, Erdős--Szekeres, and RSK shape -/

section Corollaries
/-- **Dilworth's theorem** deduced from Greene--Kleitman duality at `k = 1`. -/
theorem dilworth_fromGreeneKleitman {P : Type*} [PartialOrder P] [Fintype P] :
    (∃ 𝒞 : Finset (Finset P),
        _root_.Order.IsChainPartition P 𝒞 ∧ kAntichainMax P 1 = 𝒞.card) ∧
      (∀ 𝒞 : Finset (Finset P),
        _root_.Order.IsChainPartition P 𝒞 → kAntichainMax P 1 ≤ 𝒞.card) ∧
      kAntichainMax P 1 = _root_.Order.minChainCover P :=
  let ⟨⟨𝒞₀, h𝒞₀, hEq⟩, hmin⟩ := greeneKleitman_kAntichain_eq_minChainCut (P := P) 1
  ⟨⟨𝒞₀, h𝒞₀, hEq.trans (chainCutWeight_one_of_isChainPartition h𝒞₀)⟩,
    fun 𝒞 h𝒞 ↦ (hmin 𝒞 h𝒞).trans_eq (chainCutWeight_one_of_isChainPartition h𝒞),
    by rw [kAntichainMax_one_eq_antichainWidth, _root_.Order.minChainCover_eq_antichainWidth]⟩

/-- **Mirsky's theorem** deduced from Greene--Kleitman duality at `k = 1`. -/
theorem mirsky_fromGreeneKleitman {P : Type*} [PartialOrder P] [Fintype P] :
    (∃ 𝒜 : Finset (Finset P), IsAntichainPartition P 𝒜 ∧ kChainMax P 1 = 𝒜.card) ∧
      ∀ 𝒜 : Finset (Finset P), IsAntichainPartition P 𝒜 → kChainMax P 1 ≤ 𝒜.card :=
  let ⟨⟨𝒜₀, h𝒜₀, hEq⟩, hmin⟩ := greeneKleitman_kChain_eq_minAntichainCut (P := P) 1
  ⟨⟨𝒜₀, h𝒜₀, hEq.trans (antichainCutWeight_one_of_isAntichainPartition h𝒜₀)⟩,
    fun 𝒜 h𝒜 ↦ (hmin 𝒜 h𝒜).trans_eq (antichainCutWeight_one_of_isAntichainPartition h𝒜)⟩

/-- Every finite partial order satisfies `|P| ≤ c_1(P) * a_1(P)`, read directly off the bounding
rectangle of `greeneChainDiagram P`. -/
theorem card_le_kChainMax_one_mul_kAntichainMax_one {P : Type*} [PartialOrder P] [Fintype P] :
    Fintype.card P ≤ kChainMax P 1 * kAntichainMax P 1 := by
  calc Fintype.card P = (greeneChainDiagram P).cells.card := greeneChainDiagram_card.symm
    _ ≤ (Finset.range (kAntichainMax P 1) ×ˢ Finset.range (kChainMax P 1)).card :=
      Finset.card_le_card fun ⟨i, j⟩ hc ↦ Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le
          (((greeneChainDiagram P).colLen_anti 0 j (Nat.zero_le j)).trans_eq
            (by simp [colLen_greeneChainDiagram]))), Finset.mem_range.mpr
          ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (((greeneChainDiagram P).rowLen_anti
            0 i (Nat.zero_le i)).trans_eq (by simp [rowLen_greeneChainDiagram])))⟩
    _ = kChainMax P 1 * kAntichainMax P 1 := by simp [mul_comm]

/-- The sequence poset on `Fin N` induced by `f : Fin N → α`, with `i ≤ j` iff `i = j` or
`i < j ∧ f i ≤ f j`. -/
structure SeqPoset {N : ℕ} {α : Type*} (f : Fin N → α) where
  /-- Underlying index in `Fin N`. -/
  idx : Fin N

instance instDecidableEqSeqPoset {N : ℕ} {α : Type*} (f : Fin N → α) : DecidableEq (SeqPoset f)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩

/-- Equivalence between `SeqPoset f` and `Fin N`. -/
def SeqPoset.equivFin {N : ℕ} {α : Type*} (f : Fin N → α) : SeqPoset f ≃ Fin N where
  toFun := SeqPoset.idx; invFun := SeqPoset.mk; left_inv _ := rfl; right_inv _ := rfl

instance instFintypeSeqPoset {N : ℕ} {α : Type*} (f : Fin N → α) : Fintype (SeqPoset f) :=
  Fintype.ofEquiv (Fin N) (SeqPoset.equivFin f).symm

instance instPartialOrderSeqPoset {N : ℕ} {α : Type*} [Preorder α] (f : Fin N → α) :
    PartialOrder (SeqPoset f) where
  le a b := a.idx = b.idx ∨ (a.idx < b.idx ∧ f a.idx ≤ f b.idx); le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, f1⟩ <;> rcases hbc with h2 | ⟨h2, f2⟩
    exacts [Or.inl (h1.trans h2), Or.inr ⟨h1 ▸ h2, h1 ▸ f2⟩,
      Or.inr ⟨h2 ▸ h1, h2 ▸ f1⟩, Or.inr ⟨h1.trans h2, f1.trans f2⟩]
  le_antisymm := by rintro ⟨i⟩ ⟨j⟩ (h | ⟨h, _⟩) (g | ⟨g, _⟩) <;>
    first | (subst h; rfl) | (subst g; rfl) | exact absurd (h.trans g) (lt_irrefl _)

@[grind =] lemma seqPoset_le_iff {N : ℕ} {α : Type*} [Preorder α] {f : Fin N → α}
    {a b : SeqPoset f} : a ≤ b ↔ a.idx = b.idx ∨ (a.idx < b.idx ∧ f a.idx ≤ f b.idx) := by rfl

private lemma seqPoset_subseq {N m : ℕ} {α : Type*} {f : Fin N → α} {U : Finset (SeqPoset f)}
    (hm : m ≤ U.card) : ∃ g : Fin m ↪o Fin N, ∀ i : Fin m, ∃ x ∈ U, g i = x.idx := by
  obtain ⟨S, hSU, hSc⟩ := Finset.exists_subset_card_eq hm
  have hTc : (S.image SeqPoset.idx).card = m :=
    (Finset.card_image_of_injective S fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl).trans hSc
  refine ⟨(S.image SeqPoset.idx).orderEmbOfFin hTc, fun i ↦ ?_⟩
  obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp ((S.image SeqPoset.idx).orderEmbOfFin_mem hTc i)
  exact ⟨x, hSU hxS, hx.symm⟩

/-- **Erdős--Szekeres monotone subsequence theorem** deduced from Greene--Kleitman duality on
`SeqPoset f`. -/
theorem erdosSzekeres_monotoneSubseq_fromGreene {α : Type*} [LinearOrder α] {a b N : ℕ}
    (hN : (a - 1) * (b - 1) + 1 ≤ N) (f : Fin N → α) :
    (∃ g : Fin a ↪o Fin N, Monotone (f ∘ g)) ∨ (∃ h : Fin b ↪o Fin N, StrictAnti (f ∘ h)) := by
  by_cases ha : a = 0
  · subst ha; exact Or.inl ⟨OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  by_cases hb : b = 0
  · subst hb; exact Or.inr ⟨OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hprod : N ≤ kChainMax (SeqPoset f) 1 * kAntichainMax (SeqPoset f) 1 := by
    simpa [Fintype.card_congr (SeqPoset.equivFin f)] using
      card_le_kChainMax_one_mul_kAntichainMax_one (P := SeqPoset f)
  by_cases hc : a ≤ kChainMax (SeqPoset f) 1
  · obtain ⟨U, hU, hcU⟩ := exists_isKChainFamily_card_eq_kChainMax (P := SeqPoset f) 1
    obtain ⟨g, hg⟩ := seqPoset_subseq (hcU.symm ▸ hc); refine Or.inl ⟨g, fun i j hij ↦ ?_⟩
    rcases lt_or_eq_of_le hij with hlt | rfl; swap; · exact le_refl _
    obtain ⟨x, hxU, hx⟩ := hg i; obtain ⟨y, hyU, hy⟩ := hg j
    have hlt' : x.idx < y.idx := by simpa [hx, hy] using g.strictMono hlt
    rcases (isKChainFamily_one_iff U).mp hU hxU hyU (fun h ↦ hlt'.ne (congrArg SeqPoset.idx h))
      with ⟨heq | ⟨_, hf⟩⟩ | ⟨heq | ⟨hgt, _⟩⟩
    exacts [absurd heq hlt'.ne, by simpa [hx, hy] using hf,
      absurd heq hlt'.ne', absurd (hlt'.trans hgt) (lt_irrefl _)]
  · have hd : b ≤ kAntichainMax (SeqPoset f) 1 := by
      by_contra hlt; have := Nat.mul_le_mul (show kChainMax (SeqPoset f) 1 ≤ a - 1 by omega)
        (show kAntichainMax (SeqPoset f) 1 ≤ b - 1 by omega); omega
    obtain ⟨U, hU, hcU⟩ := exists_isKAntichainFamily_card_eq_kAntichainMax (P := SeqPoset f) 1
    obtain ⟨h, hh⟩ := seqPoset_subseq (hcU.symm ▸ hd); refine Or.inr ⟨h, fun i j hij ↦ ?_⟩
    obtain ⟨x, hxU, hx⟩ := hh i; obtain ⟨y, hyU, hy⟩ := hh j
    have hlt' : x.idx < y.idx := by simpa [hx, hy] using h.strictMono hij
    by_contra hnot; exact (isKAntichainFamily_one_iff U).mp hU hxU hyU
      (fun h ↦ hlt'.ne (congrArg SeqPoset.idx h))
      (Or.inr ⟨hlt', by simpa [hx, hy] using not_lt.mp hnot⟩)

/-- The permutation poset on `Fin n` associated to `σ : Equiv.Perm (Fin n)`. -/
abbrev PermPoset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Type := SeqPoset (σ : Fin n → Fin n)

private def permPosetEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PermPoset σ ≃ Fin (List.ofFn σ).length :=
  (SeqPoset.equivFin (σ : Fin n → Fin n)).trans (finCongr (List.length_ofFn (f := σ)).symm)

private lemma permPosetEquiv_get {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : PermPoset σ) :
    (List.ofFn σ)[(permPosetEquiv σ).toEmbedding a] = σ a.idx := by
  simp [permPosetEquiv, SeqPoset.equivFin]

private lemma permPoset_kFam_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {k m₁ m₂ : ℕ}
    (Q₁ : Finset (PermPoset σ) → Prop) (Q₂ : Finset (Fin (List.ofFn σ).length) → Prop)
    (h1 : ∃ U : Finset _, (∃ F : Fin k → _, (∀ i, Q₁ (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) ∧
      U.card = m₁)
    (h2 : ∀ {U : Finset _}, (∃ F : Fin k → _, (∀ i, Q₁ (F i)) ∧ ∀ x, x ∈ U ↔ ∃ i, x ∈ F i) →
      U.card ≤ m₁)
    (h3 : ∃ U : Finset _, (∃ C : Fin k → _, (∀ i, Q₂ (C i)) ∧ U = Finset.univ.biUnion C) ∧
      U.card = m₂)
    (h4 : ∀ {U : Finset _}, (∃ C : Fin k → _, (∀ i, Q₂ (C i)) ∧ U = Finset.univ.biUnion C) →
      U.card ≤ m₂)
    (hiff : ∀ S : Finset (PermPoset σ), Q₁ S ↔ Q₂ (S.map (permPosetEquiv σ).toEmbedding)) :
    m₁ = m₂ := by
  let e := permPosetEquiv σ
  refine le_antisymm (let ⟨U, ⟨F, hF, hm⟩, hc⟩ := h1; hc ▸ Finset.card_map (s := U) e.toEmbedding ▸
    h4 ⟨fun i ↦ (F i).map e.toEmbedding, fun i ↦ (hiff _).mp (hF i), by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [e, hm]⟩) ?_
  obtain ⟨U, ⟨C, hC, hU⟩, hc⟩ := h3; rw [← hc, ← Finset.card_map (s := U) e.symm.toEmbedding]
  exact h2 ⟨fun i ↦ (C i).map e.symm.toEmbedding, fun i ↦ (hiff _).mpr <| by
    rw [show ((C i).map e.symm.toEmbedding).map e.toEmbedding = C i by ext; simp]; exact hC i,
    fun x ↦ by subst hU; simp [e]⟩

/-- `kChainMax (PermPoset σ) k` equals `List.maxIncUnion k (List.ofFn σ)`. -/
theorem kChainMax_permPoset_eq_maxIncUnion {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    kChainMax (PermPoset σ) k = List.maxIncUnion k (List.ofFn σ) := permPoset_kFam_eq σ
    (fun C : Finset (PermPoset σ) ↦ IsChain (· ≤ ·) (C : Set (PermPoset σ)))
    (List.IsIncPosChain (List.ofFn σ)) (exists_isKChainFamily_card_eq_kChainMax k)
    (fun h ↦ ((isKChainFamily_iff (PermPoset σ) k _).mpr h).card_le_kChainMax)
    (List.exists_isIncUnion_card_eq_maxIncUnion k (List.ofFn σ))
    (fun h ↦ List.IsIncUnion.card_le_maxIncUnion h) fun S ↦ ⟨fun hS i j hi hj hij ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
      have hab : a.idx < b.idx := hij; rw [permPosetEquiv_get, permPosetEquiv_get]
      rcases hS ha hb fun h ↦ hab.ne (congrArg SeqPoset.idx h) with
        ⟨heq | ⟨_, hf⟩⟩ | ⟨heq | ⟨hgt, _⟩⟩
      exacts [absurd heq hab.ne, lt_of_le_of_ne hf fun h ↦ hab.ne (σ.injective h),
        absurd heq hab.ne', absurd (hab.trans hgt) (lt_irrefl _)],
     fun hS a ha b hb hne ↦ by
      rcases lt_or_gt_of_ne (fun h ↦ hne ((SeqPoset.equivFin _).injective h)) with hlt | hgt
      exacts [Or.inl (Or.inr ⟨hlt, by simpa only [permPosetEquiv_get] using
          (hS (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb) hlt).le⟩),
        Or.inr (Or.inr ⟨hgt, by simpa only [permPosetEquiv_get] using
          (hS (Finset.mem_map_of_mem _ hb) (Finset.mem_map_of_mem _ ha) hgt).le⟩)]⟩

/-- `kAntichainMax (PermPoset σ) k` equals `List.maxDecUnion k (List.ofFn σ)`. -/
theorem kAntichainMax_permPoset_eq_maxDecUnion {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    kAntichainMax (PermPoset σ) k = List.maxDecUnion k (List.ofFn σ) := permPoset_kFam_eq σ
    (fun A : Finset (PermPoset σ) ↦ IsAntichain (· ≤ ·) (A : Set (PermPoset σ)))
    (List.IsDecPosChain (List.ofFn σ)) (exists_isKAntichainFamily_card_eq_kAntichainMax k)
    (fun h ↦ ((isKAntichainFamily_iff (PermPoset σ) k _).mpr h).card_le_kAntichainMax)
    (List.exists_isDecUnion_card_eq_maxDecUnion k (List.ofFn σ))
    (fun h ↦ List.IsDecUnion.card_le_maxDecUnion h) fun S ↦ ⟨fun hS i j hi hj hij ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
      have hab : a.idx < b.idx := hij; rw [permPosetEquiv_get, permPosetEquiv_get]
      exact lt_of_not_ge fun h ↦
        hS ha hb (fun heq ↦ hab.ne (congrArg SeqPoset.idx heq)) (Or.inr ⟨hab, h⟩),
     fun hS a ha b hb hne hle ↦ by
      rcases hle with heq | ⟨hlt, hfle⟩; · exact hne ((SeqPoset.equivFin _).injective heq)
      have hd := hS (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb) hlt
      rw [permPosetEquiv_get, permPosetEquiv_get] at hd; exact not_lt_of_ge hfle hd⟩

/-- **Robinson--Schensted Shape Theorem**: for `σ : Equiv.Perm (Fin n)`, the Greene chain Young
diagram of `PermPoset σ` is the RSK shape of `σ` and the antichain diagram is its transpose. -/
theorem rsk_shape_eq_greenePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    greeneChainDiagram (PermPoset σ) = YoungDiagram.ofPartition (TauCeti.rsk n σ).1 ∧
      greeneAntichainDiagram (PermPoset σ) =
        (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).transpose := by
  have h1 : greeneChainDiagram (PermPoset σ) = YoungDiagram.ofPartition (TauCeti.rsk n σ).1 := by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_greeneChainDiagram, Equiv.Perm.rowLen_ofPartition_rsk,
      kChainMax_permPoset_eq_maxIncUnion]
  exact ⟨h1, by rw [← greenePoset_chainAntichain_conjugatePart, h1]⟩
end Corollaries

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses
private local instance instDecidableLESeqPoset {N : ℕ} {α : Type*} [Preorder α]
    [DecidableRel (· ≤ · : α → α → Prop)] (f : Fin N → α) :
    DecidableRel (· ≤ · : SeqPoset f → SeqPoset f → Prop) := fun a b ↦
  decidable_of_iff (a.idx = b.idx ∨ (a.idx < b.idx ∧ f a.idx ≤ f b.idx)) seqPoset_le_iff.symm

private lemma isAntichain_finset {P : Type*} [LE P] {A : Finset P}
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x ≤ y) : IsAntichain (· ≤ ·) (A : Set P) :=
  fun _ hx _ hy ↦ h _ hx _ hy

private lemma isChain_finset {P : Type*} [LE P] {C : Finset P}
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ≤ y ∨ y ≤ x) : IsChain (· ≤ ·) (C : Set P) :=
  fun _ hx _ hy ↦ h _ hx _ hy

private lemma witness_two_chains_diagrams {P : Type*} [PartialOrder P] [Fintype P]
    (a b : ℕ) (s : List ℕ) (hr : [a, b].SortedGE) (hs : s.SortedGE)
    (hpos : ∀ x ∈ [a, b], 0 < x) (hspos : ∀ x ∈ s, 0 < x) (A : Fin a → Finset P)
    (hA : ∀ i, (A i).Nonempty ∧ IsAntichain (· ≤ ·) (A i : Set P))
    (hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hAc : ∀ x : P, ∃ i, x ∈ A i)
    (Cmax : Finset P) (hCmax_c : a ≤ Cmax.card) (hCmax : IsChain (· ≤ ·) (Cmax : Set P))
    (C₀ C₁ : Finset P) (h0 : C₀.Nonempty ∧ IsChain (· ≤ ·) (C₀ : Set P))
    (h1 : C₁.Nonempty ∧ IsChain (· ≤ ·) (C₁ : Set P)) (hd : Disjoint C₀ C₁)
    (hc : ∀ x : P, x ∈ C₀ ∨ x ∈ C₁) (hcard : Fintype.card P = a + b)
    (ht : (YoungDiagram.ofRowLens [a, b] hr).transpose = YoungDiagram.ofRowLens s hs) :
    (kChainMax P 1 = a ∧ kChainMax P 2 = a + b ∧ (greeneChainDiagram P).rowLens = [a, b] ∧
      (greeneAntichainDiagram P).rowLens = s) ∧
      ∀ k, kAntichainMax P k ≤ min C₀.card k + min C₁.card k := by
  classical
  have hc1_ub : kChainMax P 1 ≤ ∑ i : Fin a, min (A i).card 1 := (kChainMax_le_antichainCutWeight
    ⟨fun _ hS ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hS; hi ▸ hA i, fun _ hX _ hY hne ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
      exact hAd i j fun h ↦ hne (congrArg A h), fun x ↦ let ⟨i, hx⟩ := hAc x; ⟨A i,
      Finset.mem_image_of_mem A (Finset.mem_univ i), hx⟩⟩).trans_eq <| by
    rw [antichainCutWeight_def, Finset.sum_image]; intro i _ j _ h; by_contra hij
    exact Finset.disjoint_left.mp (hAd i j hij) (hA i).1.choose_spec (h ▸ (hA i).1.choose_spec)
  have hc1 : kChainMax P 1 = a := le_antisymm (hc1_ub.trans <|
    (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _).trans (by simp))
    (hCmax_c.trans ((isKChainFamily_one_iff Cmax).mpr hCmax).card_le_kChainMax)
  have hc2 : kChainMax P 2 = a + b := le_antisymm ((kChainMax_le_card 2).trans_eq hcard) <| by
    simpa [hcard] using IsKChainFamily.card_le_kChainMax <| (isKChainFamily_iff P 2 Finset.univ).mpr
      ⟨fun i ↦ if i = 0 then C₀ else C₁, fun i ↦ by fin_cases i <;> [exact h0.2; exact h1.2],
        fun x ↦ ⟨fun _ ↦ (hc x).elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩),
          fun _ ↦ Finset.mem_univ x⟩⟩
  have hμ : greeneChainDiagram P = YoungDiagram.ofRowLens [a, b] hr := by
    ext ⟨i, j⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_greeneChainDiagram, YoungDiagram.mem_ofRowLens]
    by_cases hi : i < 2
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hc1, hc2]
    · have hge (m : ℕ) (hm : 2 ≤ m) : kChainMax P m = a + b :=
        le_antisymm (hcard ▸ kChainMax_le_card m) (hc2 ▸ kChainMax_mono hm)
      simp [hge i (by omega), hge (i + 1) (by omega), hi]
  have hne : C₀ ≠ C₁ := fun h ↦ let ⟨x, hx⟩ := h0.1; Finset.disjoint_left.mp hd hx (h ▸ hx)
  exact ⟨⟨hc1, hc2, hμ ▸ YoungDiagram.rowLens_ofRowLens_eq_self hpos,
      (by rw [← greenePoset_chainAntichain_conjugatePart, hμ, ht] :
        greeneAntichainDiagram P = YoungDiagram.ofRowLens s hs) ▸
        YoungDiagram.rowLens_ofRowLens_eq_self hspos⟩, fun k ↦
      (kAntichainMax_le_chainCutWeight ⟨fun C hC ↦ (Finset.mem_insert.mp hC).elim (· ▸ h0)
          (fun h ↦ Finset.mem_singleton.mp h ▸ h1), fun X hX Y hY hxy ↦ by
          rcases (by simpa using hX : X = C₀ ∨ X = C₁) with hX₀ | hX₁ <;>
            rcases (by simpa using hY : Y = C₀ ∨ Y = C₁) with hY₀ | hY₁ <;>
            first | exact absurd (hX₀.trans hY₀.symm) hxy |
              exact absurd (hX₁.trans hY₁.symm) hxy |
              exact hX₀ ▸ hY₁ ▸ hd | exact hX₁ ▸ hY₀ ▸ hd.symm,
        fun x ↦ (hc x).elim (fun h ↦ ⟨C₀, by simp, h⟩) (fun h ↦ ⟨C₁, by simp, h⟩)⟩).trans_eq <|
        by rw [chainCutWeight_def, Finset.sum_pair hne]⟩

/- Concrete witness on `Fin 2 × Fin 3`: chain diagram `[4, 2]` and conjugate antichain diagram
`[2, 2, 1, 1]`. -/
example :
    kChainMax (Fin 2 × Fin 3) 1 = 4 ∧ kChainMax (Fin 2 × Fin 3) 2 = 6 ∧
      kAntichainMax (Fin 2 × Fin 3) 1 = 2 ∧ kAntichainMax (Fin 2 × Fin 3) 2 = 4 ∧
      (greeneChainDiagram (Fin 2 × Fin 3)).rowLens = [4, 2] ∧
      (greeneAntichainDiagram (Fin 2 × Fin 3)).rowLens = [2, 2, 1, 1] := by
  let A : Fin 4 → Finset (Fin 2 × Fin 3) :=
    ![{(0, 0)}, {(1, 0), (0, 1)}, {(1, 1), (0, 2)}, {(1, 2)}]
  let C₀ : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2)}
  let C₁ : Finset (Fin 2 × Fin 3) := {(1, 0), (1, 1), (1, 2)}
  obtain ⟨⟨hc1, hc2, hr1, hr2⟩, hC_le⟩ := witness_two_chains_diagrams (P := Fin 2 × Fin 3)
    4 2 [2, 2, 1, 1] (by decide) (by decide) (by decide) (by decide) A
    (fun i ↦ by fin_cases i <;> exact ⟨by decide, isAntichain_finset (by decide)⟩)
    (fun i j hne ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide)
    {(0, 0), (0, 1), (0, 2), (1, 2)} (by decide) (isChain_finset (by decide)) C₀ C₁
    ⟨by decide, isChain_finset (by decide)⟩ ⟨by decide, isChain_finset (by decide)⟩ (by decide)
    (fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide) (by decide) (by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
        YoungDiagram.mem_ofRowLens]
      rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp)
  have hA1 : IsAntichain (· ≤ ·) (A 1 : Set (Fin 2 × Fin 3)) := isAntichain_finset (by decide)
  exact ⟨hc1, hc2, le_antisymm ((hC_le 1).trans (by decide)) ((by decide : 2 ≤ (A 1).card).trans
      ((isKAntichainFamily_one_iff (A 1)).mpr hA1).card_le_kAntichainMax),
    le_antisymm ((hC_le 2).trans (by decide)) ((by decide : 4 ≤ (A 1 ∪ A 2).card).trans <|
      IsKAntichainFamily.card_le_kAntichainMax <| (isKAntichainFamily_iff (Fin 2 × Fin 3) 2 _).mpr
        ⟨fun i ↦ if i = 0 then A 1 else A 2,
          fun i ↦ by fin_cases i <;> exact isAntichain_finset (by decide),
          fun x ↦ by simp [Fin.exists_fin_two]⟩), hr1, hr2⟩

/- Concrete RSK witness for the permutation `[2, 4, 1, 5, 3]` (0-indexed `[1, 3, 0, 4, 2]`):
both the Greene chain diagram and the RSK shape are `[3, 2]`, and the antichain diagram is
`[2, 2, 1]`. -/
example :
    let σ : Equiv.Perm (Fin 5) := ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩
    (greeneChainDiagram (PermPoset σ)).rowLens = [3, 2] ∧
      (YoungDiagram.ofPartition (TauCeti.rsk 5 σ).1).rowLens = [3, 2] ∧
      (greeneAntichainDiagram (PermPoset σ)).rowLens = [2, 2, 1] := by
  intro σ; let A : Fin 3 → Finset (PermPoset σ) := ![{⟨0⟩, ⟨2⟩}, {⟨1⟩, ⟨4⟩}, {⟨3⟩}]
  let C₀ : Finset (PermPoset σ) := {⟨0⟩, ⟨1⟩, ⟨3⟩}; let C₁ : Finset (PermPoset σ) := {⟨2⟩, ⟨4⟩}
  obtain ⟨⟨_, _, hr1, hr2⟩, _⟩ := witness_two_chains_diagrams (P := PermPoset σ) 3 2 [2, 2, 1]
    (by decide) (by decide) (by decide) (by decide) A
    (fun i ↦ by fin_cases i <;> exact ⟨by decide, isAntichain_finset (by decide)⟩)
    (fun i j hne ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun ⟨a⟩ ↦ by fin_cases a <;> decide) C₀ (by decide) (isChain_finset (by decide)) C₀ C₁
    ⟨by decide, isChain_finset (by decide)⟩ ⟨by decide, isChain_finset (by decide)⟩ (by decide)
    (fun ⟨a⟩ ↦ by fin_cases a <;> decide) (by simp [Fintype.card_congr (SeqPoset.equivFin _)])
    (by ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
          Prod.swap_prod_mk, YoungDiagram.mem_ofRowLens]
        rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> simp)
  exact ⟨hr1, (rsk_shape_eq_greenePartition σ).1 ▸ hr1, hr2⟩

/- Sharpness and negative witness on `Bool × Bool`: `Bool × Bool` is not a `1`-chain family,
while `kChainMax (Bool × Bool) 1 = 3` and `kAntichainMax (Bool × Bool) 1 = 2`. -/
example : ¬ IsKChainFamily (Bool × Bool) 1 Finset.univ ∧
      kChainMax (Bool × Bool) 1 = 3 ∧ kAntichainMax (Bool × Bool) 1 = 2 := by
  have hnot : ¬ IsKChainFamily (Bool × Bool) 1 Finset.univ := fun h ↦ by
    rcases (isKChainFamily_one_iff Finset.univ).mp h (Finset.mem_univ (true, false))
      (Finset.mem_univ (false, true)) (by decide) with hle | hle <;> exact absurd hle (by decide)
  exact ⟨hnot, le_antisymm (le_of_not_gt fun hgt ↦
      let ⟨U, hU, _⟩ := exists_isKChainFamily_card_eq_kChainMax (P := Bool × Bool) 1
      have h4 : Fintype.card (Bool × Bool) = 4 := by decide
      hnot (Finset.eq_univ_of_card U (by have := Finset.card_le_univ U; omega) ▸ hU))
    ((by decide : 3 ≤ ({(false, false), (false, true), (true, true)} :
        Finset (Bool × Bool)).card).trans
      ((isKChainFamily_one_iff _).mpr (isChain_finset (by decide))).card_le_kChainMax),
    by rw [kAntichainMax_one_eq_antichainWidth, _root_.Order.antichainWidth_bool_prod]⟩
end Witnesses

end PaperLib.Order.KatonaLawvereGreene
