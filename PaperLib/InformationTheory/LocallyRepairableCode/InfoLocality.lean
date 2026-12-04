module

public import PaperLib.InformationTheory.LocallyRepairableCode.CoordLocality

import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Information-Locality Minimum-Distance Bound and High-Index Dual GHWs

This module defines $(\delta - 1)$-independent local parity families and their maximum count $a$,
proves $\lceil k / r \rceil \le a$, establishes the Prakash--Kamath--Lalitha--Kumar
minimum-distance bound
$$d \le n - k + 1 - \left(\left\lceil \frac{k}{r} \right\rceil - 1\right)(\delta - 1)$$
for $(r, \delta)_i$ and $(r, \delta)_a$ codes (together with Gopalan's $\delta = 2$ specialization),
and determines the top dual generalized Hamming weights of optimal $(r, \delta)_i$ codes.

## Main declarations

* `TauCeti.IsIndepLocalFamily`, `TauCeti.maxIndepLocalCount`,
  `TauCeti.ceil_div_le_maxIndepLocalCount`: $(\delta - 1)$-independent local parity families and
  $\lceil k / r \rceil \le a$.
* `TauCeti.dual_ghw_index_lt_and_le_of_hasInfoLocality`,
  `TauCeti.hammingMinDist_le_localityBound_of_hasInfoLocality`,
  `TauCeti.hammingMinDist_le_localityBound_of_hasAllSymbolLocality`,
  `TauCeti.hammingMinDist_le_gopalan_bound_of_hasInfoLocality`: $(r, \delta)_i$ and $(r, \delta)_a$
  minimum-distance bounds and Gopalan's $\delta = 2$ bound.
* `TauCeti.IsOptimalInfoLocalCode`, `TauCeti.IsOptimalAllSymbolLocalCode`,
  `TauCeti.le_hammingMinDist_of_isOptimalInfoLocalCode`,
  `TauCeti.generalizedHammingWeight_euclideanDual_eq_of_isOptimalInfoLocalCode`: optimal
  $(r, \delta)_i$ and $(r, \delta)_a$ codes, $\delta \le d_{\min}(C)$, and top dual GHWs.
-/

public section

open scoped Matrix

namespace TauCeti

/-! ### $(\delta - 1)$-independent local parity families and the minimum-distance bound -/

section InfoLocalityBound

variable {F ι : Type*} [Field F]

/-- Support of a finite-set supremum `B.sup V` of linear subcodes. -/
theorem subcodeSupport_finsetSup {α : Type*} (B : Finset α) (V : α → LinearCode F ι) :
    subcodeSupport (B.sup V) = ⋃ j ∈ B, subcodeSupport (V j) := by
  rw [Finset.sup_eq_iSup, subcodeSupport_biSup]

/-- A finite subset $A \subseteq \iota$ forms a $(\delta - 1)$-independent local parity family for
$V : \iota \to \mathrm{LinearCode}\ F\ \iota$ if every index $j_0 \in A$ contributes at least
$\delta - 1$ to $\dim_F(\sum_{j \in A} V_j)$:
$\dim_F(\sum_{j \in A} V_j) - \dim_F(\sum_{j \in A \setminus \{j_0\}} V_j) \ge \delta - 1$. -/
def IsIndepLocalFamily (V : ι → LinearCode F ι) (δ : ℕ) (A : Finset ι) : Prop :=
  ∀ j₀ : ι, j₀ ∈ A →
    δ - 1 ≤
      Module.finrank F ↥(A.sup V) -
        Module.finrank F ↥((let _ := Classical.decEq ι; A.erase j₀).sup V)

/-- Defining equivalence for `IsIndepLocalFamily`. -/
theorem isIndepLocalFamily_def (V : ι → LinearCode F ι) (δ : ℕ) (A : Finset ι) :
    IsIndepLocalFamily V δ A ↔
      ∀ j₀ : ι, j₀ ∈ A →
        δ - 1 ≤
          Module.finrank F ↥(A.sup V) -
            Module.finrank F ↥((let _ := Classical.decEq ι; A.erase j₀).sup V) := by
  rfl

/-- Largest cardinality $a$ of a $(\delta - 1)$-independent subset $A \subseteq K$ for the local
parity family $V$. -/
noncomputable def maxIndepLocalCount (K : Finset ι) (V : ι → LinearCode F ι) (δ : ℕ) : ℕ := by
  classical
  exact (K.powerset.filter (IsIndepLocalFamily V δ)).sup Finset.card

/-- Defining equation for `maxIndepLocalCount`. -/
theorem maxIndepLocalCount_def (K : Finset ι) (V : ι → LinearCode F ι) (δ : ℕ) :
    maxIndepLocalCount K V δ =
      (let _ := Classical.decEq ι; let _ := Classical.decPred (IsIndepLocalFamily V δ);
        (K.powerset.filter (IsIndepLocalFamily V δ)).sup Finset.card) := by
  unfold maxIndepLocalCount
  congr!

/-- Every subset $A \subseteq K$ with `IsIndepLocalFamily V δ A` has
`A.card ≤ maxIndepLocalCount K V δ`. -/
theorem card_le_maxIndepLocalCount {K A : Finset ι} {V : ι → LinearCode F ι} {δ : ℕ}
    (hAK : A ⊆ K) (hA : IsIndepLocalFamily V δ A) :
    A.card ≤ maxIndepLocalCount K V δ := by
  classical
  have hmem : A ∈ K.powerset.filter (IsIndepLocalFamily V δ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAK, hA⟩
  have hle := Finset.le_sup (f := Finset.card) hmem
  simpa [maxIndepLocalCount_def] using hle

/-- Every subset $B \subseteq A$ of a $(\delta - 1)$-independent family $A$ remains
$(\delta - 1)$-independent and satisfies $|B| (\delta - 1) \le \dim_F(\sum_{j \in B} V_j)$. -/
theorem isIndepLocalFamily_subset_and_card_mul_le [Finite ι]
    {V : ι → LinearCode F ι} {δ : ℕ} {A B : Finset ι}
    (hA : IsIndepLocalFamily V δ A) (hBA : B ⊆ A) :
    IsIndepLocalFamily V δ B ∧ B.card * (δ - 1) ≤ Module.finrank F ↥(B.sup V) := by
  let _ := Fintype.ofFinite ι
  classical
  have hsub_indep : ∀ {X Y : Finset ι}, IsIndepLocalFamily V δ Y → X ⊆ Y →
      IsIndepLocalFamily V δ X := by
    intro X Y hY hXY j₀ hj₀
    have hj₀Y : j₀ ∈ Y := hXY hj₀
    have hY_step := hY j₀ hj₀Y
    have heqX : (let _ := Classical.decEq ι; X.erase j₀) = X.erase j₀ := by congr!
    have heqY : (let _ := Classical.decEq ι; Y.erase j₀) = Y.erase j₀ := by congr!
    rw [heqY] at hY_step
    rw [heqX]
    let WX' : LinearCode F ι := (X.erase j₀).sup V
    let WY' : LinearCode F ι := (Y.erase j₀).sup V
    have hle_W : WX' ≤ WY' := Finset.sup_mono (Finset.erase_subset_erase j₀ hXY)
    have hsupX : X.sup V = V j₀ ⊔ WX' := by
      rw [← Finset.insert_erase hj₀, Finset.sup_insert]
    have hsupY : Y.sup V = V j₀ ⊔ WY' := by
      rw [← Finset.insert_erase hj₀Y, Finset.sup_insert]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V j₀ : Submodule F (ι → F)) WX'
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V j₀ : Submodule F (ι → F)) WY'
    have hinf_le : Module.finrank F (V j₀ ⊓ WX' : LinearCode F ι) ≤
        Module.finrank F (V j₀ ⊓ WY' : LinearCode F ι) :=
      Submodule.finrank_mono (inf_le_inf_left (V j₀) hle_W)
    rw [hsupY] at hY_step
    rw [hsupX]
    dsimp only [WX', WY'] at *
    omega
  have hB_indep : IsIndepLocalFamily V δ B := hsub_indep hA hBA
  refine ⟨hB_indep, ?_⟩
  revert hBA hB_indep
  induction B using Finset.induction_on with
  | empty => intros; simp
  | @insert x s hx ih =>
    intro hBA h_indep
    have hsA : s ⊆ A := (Finset.subset_insert x s).trans hBA
    have hs_indep : IsIndepLocalFamily V δ s := hsub_indep h_indep (Finset.subset_insert x s)
    have hprev := ih hsA hs_indep
    have hx_step := h_indep x (Finset.mem_insert_self x s)
    have heq_er : (let _ := Classical.decEq ι; (insert x s).erase x) = s := by
      have h1 : (let _ := Classical.decEq ι; (insert x s).erase x) = (insert x s).erase x := by
        congr!
      rw [h1, Finset.erase_insert hx]
    rw [heq_er] at hx_step
    have hmono : Module.finrank F ↥(s.sup V) ≤ Module.finrank F ↥((insert x s).sup V) :=
      Submodule.finrank_mono (Finset.sup_mono (Finset.subset_insert x s))
    rw [Finset.card_insert_of_notMem hx, add_mul, one_mul]
    omega

/-- Attainment of `maxIndepLocalCount`: when `K` is nonempty and every `i ∈ K` has
`δ - 1 ≤ finrank F (V i)`, there exists a subset `A ⊆ K` with `IsIndepLocalFamily V δ A` and
`A.card = maxIndepLocalCount K V δ`. -/
theorem exists_isIndepLocalFamily_card_eq_maxIndepLocalCount
    {K : Finset ι} {V : ι → LinearCode F ι} {δ : ℕ} (hK : K.Nonempty)
    (hV : ∀ i ∈ K, δ - 1 ≤ Module.finrank F (V i)) :
    ∃ A : Finset ι, A ⊆ K ∧ IsIndepLocalFamily V δ A ∧ A.card = maxIndepLocalCount K V δ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hK
  have hsingle : IsIndepLocalFamily V δ {i₀} := by
    intro j hj
    rw [Finset.mem_singleton] at hj
    subst j
    have heq_er : (let _ := Classical.decEq ι; ({i₀} : Finset ι).erase i₀) = ∅ := by
      have h1 : (let _ := Classical.decEq ι; ({i₀} : Finset ι).erase i₀) =
          ({i₀} : Finset ι).erase i₀ := by congr!
      rw [h1, Finset.erase_singleton i₀]
    rw [heq_er, Finset.sup_singleton, Finset.sup_empty, finrank_bot, tsub_zero]
    exact hV i₀ hi₀
  have hne : (K.powerset.filter (IsIndepLocalFamily V δ)).Nonempty :=
    ⟨{i₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi₀),
      hsingle⟩⟩
  obtain ⟨A, hA_mem, hA_sup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rcases Finset.mem_filter.mp hA_mem with ⟨hAK, hA_indep⟩
  refine ⟨A, Finset.mem_powerset.mp hAK, hA_indep, ?_⟩
  simpa [maxIndepLocalCount_def] using hA_sup.symm

/-- Lower bound $\lceil k / r \rceil \le a$ on the maximum $(\delta - 1)$-independent local parity
count: for any information set $I$ of $C$ ($|I| = k \ge 1$), parameters $r \ge 1$, $\delta \ge 2$,
and local recovery sets $S_i$ ($i \in I$) witnessing $(r, \delta)$ coordinate locality, the maximal
$(\delta - 1)$-independent count $a$ of $V_i = \mathrm{localParitySubcode}\ C\ S_i$ satisfies
$\lceil k / r \rceil \le a$. -/
theorem ceil_div_le_maxIndepLocalCount [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {I : Set ι} {K : Finset ι} {r δ : ℕ}
    {S : ι → Finset ι}
    (hI : IsInformationSet C I) (hKI : (K : Set ι) = I)
    (hk1 : 1 ≤ Module.finrank F C) (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ)
    (hS : ∀ i ∈ K, i ∈ S i ∧ (S i).card ≤ r + δ - 1 ∧
      δ ≤ (puncture C (S i : Set ι) : Set (↥(S i : Set ι) → F)).hammingMinDist) :
    ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤
      maxIndepLocalCount K (fun i ↦ localParitySubcode C (S i : Set ι)) δ := by
  classical
  let V : ι → LinearCode F ι := fun i ↦ localParitySubcode C (S i : Set ι)
  have hKcard : K.card = Module.finrank F C := by
    simpa [← hKI] using hI.ncard_eq_finrank
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  -- Reverse-pruning induction over nonempty subsets B ⊆ K
  have hprune : ∀ n : ℕ, ∀ B : Finset ι, B.card = n → B.Nonempty → B ⊆ K →
      ∃ A : Finset ι, A ⊆ B ∧ IsIndepLocalFamily V δ A ∧
        (⋃ i ∈ B, (S i : Set ι)).ncard ≤
          A.card * r + Module.finrank F ↥(B.sup V) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro B hBcard hBne hBK
      by_cases hB_indep : IsIndepLocalFamily V δ B
      · refine ⟨B, Finset.Subset.refl B, hB_indep, ?_⟩
        have hdimB := (isIndepLocalFamily_subset_and_card_mul_le hB_indep (Finset.Subset.refl B)).2
        have hcard_union : (⋃ i ∈ B, (S i : Set ι)).ncard ≤ B.card * (r + δ - 1) := by
          have hfin_union : (⋃ i ∈ B, (S i : Set ι)) = ((B.biUnion S : Finset ι) : Set ι) := by
            ext x; simp
          rw [hfin_union, Set.ncard_coe_finset]
          exact (Finset.card_biUnion_le).trans <| by
            calc
              ∑ i ∈ B, (S i).card ≤ ∑ _i ∈ B, (r + δ - 1) :=
                Finset.sum_le_sum fun i hi ↦ (hS i (hBK hi)).2.1
              _ = B.card * (r + δ - 1) := by simp
        have hmul : B.card * (r + δ - 1) = B.card * r + B.card * (δ - 1) := by
          have h1 : r + δ - 1 = r + (δ - 1) := by omega
          rw [h1, mul_add]
        omega
      · have hnot : ∃ j₀ ∈ B, Module.finrank F ↥(B.sup V) -
            Module.finrank F ↥((B.erase j₀).sup V) ≤ δ - 2 := by
          unfold IsIndepLocalFamily at hB_indep
          push Not at hB_indep
          rcases hB_indep with ⟨j₀, hj₀, hlt⟩
          refine ⟨j₀, hj₀, ?_⟩
          have heq : (let _ := Classical.decEq ι; B.erase j₀) = B.erase j₀ := by congr!
          rw [heq] at hlt
          omega
        rcases hnot with ⟨j₀, hj₀B, hj₀_inc⟩
        have hBcard_ge2 : 2 ≤ B.card := by
          by_contra hlt2
          obtain ⟨x, rfl⟩ : ∃ x, B = {x} := Finset.card_eq_one.mp (by
            have hpos := Finset.card_pos.mpr hBne; omega)
          have hx_mem : j₀ = x := Finset.mem_singleton.mp hj₀B
          subst hx_mem
          have herase : ({j₀} : Finset ι).erase j₀ = ∅ := Finset.erase_singleton j₀
          have hV_ge := sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ)
            (hS j₀ (hBK (Finset.mem_singleton_self j₀))).2.2
          rw [herase, Finset.sup_empty, Finset.sup_singleton, finrank_bot, tsub_zero] at hj₀_inc
          dsimp only [V] at hj₀_inc
          omega
        let B' : Finset ι := B.erase j₀
        have hB'card : B'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hj₀B, hBcard]
        have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
        have hB'K : B' ⊆ K := (Finset.erase_subset j₀ B).trans hBK
        obtain ⟨A, hAB', hA_indep, hA_bound⟩ := ih (n - 1) (by omega) B' hB'card hB'ne hB'K
        let W' : LinearCode F ι := B'.sup V
        have hWB_eq : B.sup V = W' ⊔ V j₀ := by
          have h1 : B = insert j₀ B' := (Finset.insert_erase hj₀B).symm
          rw [h1, Finset.sup_insert, sup_comm]
        have hW'_supp : subcodeSupport W' = ⋃ j ∈ B', (S j : Set ι) := by
          rw [subcodeSupport_finsetSup]
          ext x
          simp only [Set.mem_iUnion, exists_prop]
          refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
          rw [subcodeSupport_localParitySubcode_eq hδ2 (hS j (hB'K hj)).2.2]
        have hinc' : Module.finrank F (W' ⊔ V j₀ : LinearCode F ι) -
            Module.finrank F W' ≤ δ - 2 := by
          rw [← hWB_eq]
          exact hj₀_inc
        have hdiff_le := ncard_diff_subcodeSupport_le_finrank_sup_sub hδ2
          (hS j₀ (hBK hj₀B)).2.2 W' hinc'
        rw [hW'_supp, ← hWB_eq] at hdiff_le
        have hunion_eq : (⋃ j ∈ B, (S j : Set ι)) =
            (⋃ j ∈ B', (S j : Set ι)) ∪ (S j₀ : Set ι) := by
          rw [← Finset.insert_erase hj₀B, Finset.set_biUnion_insert, Set.union_comm]
        have hunion_card : (⋃ j ∈ B, (S j : Set ι)).ncard ≤
            (⋃ j ∈ B', (S j : Set ι)).ncard +
              ((S j₀ : Set ι) \ (⋃ j ∈ B', (S j : Set ι))).ncard := by
          rw [hunion_eq, ← Set.union_sdiff_self]
          exact Set.ncard_union_le _ _
        have hW'_le_WB : Module.finrank F W' ≤ Module.finrank F ↥(B.sup V) :=
          Submodule.finrank_mono (Finset.sup_mono (Finset.erase_subset j₀ B))
        refine ⟨A, hAB'.trans (Finset.erase_subset j₀ B), hA_indep, ?_⟩
        dsimp only [W'] at *
        omega
  obtain ⟨A, hAK, hA_indep, hA_bound⟩ := hprune K.card K rfl hKne (Finset.Subset.refl K)
  let Psi : Set ι := ⋃ i ∈ K, (S i : Set ι)
  let WK : LinearCode F ι := K.sup V
  have hI_sub_Psi : I ⊆ Psi := by
    intro i hiI
    have hiK : i ∈ K := by rwa [← hKI] at hiI
    exact Set.mem_biUnion hiK (hS i hiK).1
  have hWK_dual : WK ≤ Submodule.euclideanDual C :=
    Finset.sup_le fun i _ ↦ localParitySubcode_le_euclideanDual C (S i : Set ι)
  have hWK_supp : subcodeSupport WK ⊆ Psi := by
    rw [subcodeSupport_finsetSup]
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hiK, hxi⟩
    exact Set.mem_biUnion hiK (subcodeSupport_localParitySubcode_subset C (S i : Set ι) hxi)
  have hpr := (finrank_puncture_compl_eq_and_le_ncard_sub_of_isInformationSet
    hI hI_sub_Psi hWK_dual hWK_supp).2
  have hPsi_ge : Module.finrank F C + Module.finrank F WK ≤ Psi.ncard := by
    have hI_le : Module.finrank F C ≤ Psi.ncard := by
      rw [← hI.ncard_eq_finrank]
      exact Set.ncard_le_ncard hI_sub_Psi
    omega
  have hk_le_Ar : Module.finrank F C ≤ A.card * r := by
    dsimp only [Psi, WK] at hPsi_ge
    omega
  have hceil_le_A : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ A.card := by
    rw [ceil_rat_div_eq (Module.finrank F C) hr1, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hcomm : r * A.card = A.card * r := Nat.mul_comm _ _
    omega
  exact hceil_le_A.trans (card_le_maxIndepLocalCount hAK hA_indep)

/-- Intermediate dual generalized Hamming weight bounds for $(r, \delta)_i$ codes: for any nonzero
$(r, \delta)_i$ code $C$ with $r \ge 1$ and $\delta \ge 2$,
$(\lceil k / r \rceil - 1)(\delta - 1) < n - k$, and when $r < k$,
$d^{\perp}_{(\lceil k / r \rceil - 1)(\delta - 1)}$ is at most
$(\lceil k / r \rceil - 1)(r + \delta - 1)$. -/
theorem dual_ghw_index_lt_and_le_of_hasInfoLocality [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (hC : C ≠ ⊥) (hr1 : 1 ≤ r) (hδ2 : 2 ≤ δ)
    (hloc : HasInfoLocality C r δ) :
    let k := Module.finrank F C
    let m := ⌈(k : ℚ) / (r : ℚ)⌉₊ - 1
    m * (δ - 1) < Fintype.card ι - k ∧
      generalizedHammingWeight (Submodule.euclideanDual C) (m * (δ - 1)) ≤
        m * (r + δ - 1) := by
  classical
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  rcases hasInfoLocality_iff.mp hloc with ⟨I, hI, hcoord⟩
  let K : Finset ι := I.toFinset
  have hKI : (K : Set ι) = I := Set.coe_toFinset I
  have hS_ex : ∀ i, ∃ S : Finset ι, i ∈ K →
      i ∈ S ∧ S.card ≤ r + δ - 1 ∧
        δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist := by
    intro i
    by_cases hiK : i ∈ K
    · have hiI : i ∈ I := hKI ▸ Finset.mem_coe.mpr hiK
      rcases hasCoordLocality_iff.mp (hcoord i hiI) with ⟨S, h1, h2, h3⟩
      exact ⟨S, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hiK⟩
  choose S hS using hS_ex
  let V : ι → LinearCode F ι := fun i ↦ localParitySubcode C (S i : Set ι)
  have hKcard : K.card = Module.finrank F C := by
    simpa [← hKI] using hI.ncard_eq_finrank
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hV_ge : ∀ i ∈ K, δ - 1 ≤ Module.finrank F (V i) := fun i hi ↦
    sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ) (hS i hi).2.2
  obtain ⟨A, hAK, hA_indep, hA_card⟩ :=
    exists_isIndepLocalFamily_card_eq_maxIndepLocalCount hKne hV_ge
  have hceil_le_a : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ A.card := by
    rw [hA_card]
    exact ceil_div_le_maxIndepLocalCount hI hKI hk1 hr1 hδ2 hS
  have hceil_pos : 1 ≤ ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
    rw [ceil_rat_div_eq _ hr1]
    exact Nat.div_pos (by omega) (by omega)
  have hA_dim := (isIndepLocalFamily_subset_and_card_mul_le hA_indep (Finset.Subset.refl A)).2
  have hWA_le_dual : A.sup V ≤ Submodule.euclideanDual C :=
    Finset.sup_le fun j _ ↦ localParitySubcode_le_euclideanDual C (S j : Set ι)
  have hWA_dim_le : Module.finrank F ↥(A.sup V) ≤ Fintype.card ι - Module.finrank F C := by
    have hle := Submodule.finrank_mono hWA_le_dual
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  let m : ℕ := ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1
  have hm_lt_A : m < A.card := by omega
  have hlt_nk : m * (δ - 1) < Fintype.card ι - Module.finrank F C := by
    have hmul_lt : m * (δ - 1) < A.card * (δ - 1) :=
      Nat.mul_lt_mul_of_pos_right hm_lt_A (by omega : 0 < δ - 1)
    omega
  refine ⟨hlt_nk, ?_⟩
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hm_lt_A.le
  let WB : LinearCode F ι := B.sup V
  have hWB_dim : m * (δ - 1) ≤ Module.finrank F WB := by
    rw [← hBcard]
    exact (isIndepLocalFamily_subset_and_card_mul_le hA_indep hBA).2
  have hWB_dual : WB ≤ Submodule.euclideanDual C :=
    (Finset.sup_mono hBA).trans hWA_le_dual
  have hWB_supp : (subcodeSupport WB).ncard ≤ m * (r + δ - 1) := by
    have hsub : subcodeSupport WB ⊆ ((B.biUnion S : Finset ι) : Set ι) := by
      rw [subcodeSupport_finsetSup]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨j, hjB, hxj⟩
      have hjS := subcodeSupport_localParitySubcode_subset C (S j : Set ι) hxj
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hjB, hjS⟩)
    refine (Set.ncard_le_ncard hsub).trans ?_
    rw [Set.ncard_coe_finset]
    calc
      (B.biUnion S).card ≤ ∑ j ∈ B, (S j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ B, (r + δ - 1) := Finset.sum_le_sum fun j hjB ↦ (hS j (hAK (hBA hjB))).2.1
      _ = m * (r + δ - 1) := by simp [hBcard]
  obtain ⟨D, hDWB, hDdim⟩ := exists_subcode_finrank_eq WB hWB_dim
  calc
    generalizedHammingWeight (Submodule.euclideanDual C) (m * (δ - 1)) ≤
        (subcodeSupport D).ncard :=
      generalizedHammingWeight_le_ncard_subcodeSupport (hDWB.trans hWB_dual) hDdim
    _ ≤ (subcodeSupport WB).ncard := Set.ncard_le_ncard (subcodeSupport_mono hDWB)
    _ ≤ m * (r + δ - 1) := hWB_supp

/-- **Information-Locality Minimum-Distance Upper Bound**: for any nonzero linear code $C$ with
information locality $(r, \delta)$ ($r \ge 1$, $\delta \ge 1$),
$$d_{\min}(C) \le n - k + 1 - \left(\left\lceil \frac{k}{r} \right\rceil - 1\right)(\delta - 1),$$
together with the clamping-free inequality $(\lceil k / r \rceil - 1)(\delta - 1) \le n - k$. -/
theorem hammingMinDist_le_localityBound_of_hasInfoLocality [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (hC : C ≠ ⊥) (hr1 : 1 ≤ r) (hδ1 : 1 ≤ δ)
    (hloc : HasInfoLocality C r δ) :
    (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1) ≤
        Fintype.card ι - Module.finrank F C ∧
      (C : Set (ι → F)).hammingMinDist ≤
        localityBound (Fintype.card ι) (Module.finrank F C) r δ := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hsing := finrank_add_hammingMinDist_le_card_add_one hC
  rcases eq_or_lt_of_le hδ1 with rfl | hδ2
  · simp only [localityBound_def, Nat.sub_self, mul_zero, tsub_zero]
    exact ⟨Nat.zero_le _, by omega⟩
  · have hdual_bounds := dual_ghw_index_lt_and_le_of_hasInfoLocality hC hr1 hδ2 hloc
    dsimp only at hdual_bounds
    let m : ℕ := ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1
    refine ⟨hdual_bounds.1.le, ?_⟩
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [localityBound_def]
      change (C : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι - Module.finrank F C + 1 - m * (δ - 1)
      rw [hm0]
      omega
    · have hm1_pos : 1 ≤ m * (δ - 1) := Nat.mul_pos hm_pos (by omega)
      have hm_le_dual : m * (δ - 1) ≤ Module.finrank F (Submodule.euclideanDual C) := by
        have hsum := Submodule.finrank_add_finrank_euclideanDual C
        dsimp only [m]
        omega
      have hm_mul_eq : m * (r + δ - 1) = m * (δ - 1) + m * r := by
        have h1 : r + δ - 1 = (δ - 1) + r := by omega
        rw [h1, mul_add]
      have hmr_lt_k : m * r < Module.finrank F C := by
        have hceil_eq := ceil_rat_div_eq (Module.finrank F C) hr1
        have hdiv_mod := Nat.div_add_mod (Module.finrank F C + r - 1) r
        have hmod_lt : (Module.finrank F C + r - 1) % r < r := Nat.mod_lt _ (by omega)
        have hm_def : m = (Module.finrank F C + r - 1) / r - 1 := by simp [m, hceil_eq]
        have hdiv_pos : 1 ≤ (Module.finrank F C + r - 1) / r := Nat.div_pos (by omega) (by omega)
        have hstep : m * r + r = r * ((Module.finrank F C + r - 1) / r) := by
          rw [hm_def]
          calc
            ((Module.finrank F C + r - 1) / r - 1) * r + r =
                ((Module.finrank F C + r - 1) / r - 1 + 1) * r := by ring
            _ = ((Module.finrank F C + r - 1) / r) * r := by rw [Nat.sub_add_cancel hdiv_pos]
            _ = r * ((Module.finrank F C + r - 1) / r) := Nat.mul_comm _ _
        omega
      have hgap_ge := largest_gapNumber_ge_of_generalizedHammingWeight_euclideanDual_le
        hC hm1_pos hm_le_dual (hm_mul_eq ▸ hdual_bounds.2) hmr_lt_k
      have hd_gap := hammingMinDist_add_largest_gapNumber_euclideanDual hC
      rw [localityBound_def]
      change (C : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι - Module.finrank F C + 1 - m * (δ - 1)
      omega

/-- All-symbol locality minimum-distance upper bound: every nonzero $(r, \delta)_a$ code
($r \ge 1$, $\delta \ge 1$) satisfies $d_{\min}(C) \le \mathrm{localityBound}(n, k, r, \delta)$. -/
theorem hammingMinDist_le_localityBound_of_hasAllSymbolLocality [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (hC : C ≠ ⊥) (hr1 : 1 ≤ r) (hδ1 : 1 ≤ δ)
    (hloc : HasAllSymbolLocality C r δ) :
    (C : Set (ι → F)).hammingMinDist ≤
      localityBound (Fintype.card ι) (Module.finrank F C) r δ :=
  (hammingMinDist_le_localityBound_of_hasInfoLocality hC hr1 hδ1 hloc.hasInfoLocality).2

/-- Single-erasure locality specialization ($\delta = 2$): for any nonzero linear code $C$ with
information locality $(r, 2)$ ($r \ge 1$),
$d_{\min}(C) \le n - k - \lceil k / r \rceil + 2$. -/
theorem hammingMinDist_le_gopalan_bound_of_hasInfoLocality [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r : ℕ} (hC : C ≠ ⊥) (hr1 : 1 ≤ r)
    (hloc : HasInfoLocality C r 2) :
    (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card ι - Module.finrank F C + 2 - ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hmain := hammingMinDist_le_localityBound_of_hasInfoLocality hC hr1 (by decide) hloc
  have hm1 : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1 ≤ Fintype.card ι - Module.finrank F C := by
    simpa using hmain.1
  rw [localityBound_two_eq _ _ _ hk1 hr1 hm1] at hmain
  exact hmain.2

end InfoLocalityBound

/-! ### Optimal $(r, \delta)_i$ and $(r, \delta)_a$ codes and high-index dual GHWs -/

section OptimalCodes

variable {F ι : Type*} [Field F] [Fintype ι]

/-- A nonzero linear code $C$ is an **optimal $(r, \delta)_i$ code** if it has information locality
$(r, \delta)$ and achieves `localityBound` with equality. -/
def IsOptimalInfoLocalCode [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) : Prop :=
  C ≠ ⊥ ∧ HasInfoLocality C r δ ∧
    (C : Set (ι → F)).hammingMinDist =
      localityBound (Fintype.card ι) (Module.finrank F C) r δ

/-- Defining equivalence for `IsOptimalInfoLocalCode`. -/
theorem isOptimalInfoLocalCode_def [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) :
    IsOptimalInfoLocalCode C r δ ↔
      C ≠ ⊥ ∧ HasInfoLocality C r δ ∧
        (C : Set (ι → F)).hammingMinDist =
          localityBound (Fintype.card ι) (Module.finrank F C) r δ := by
  rfl

/-- Simp characterization of `IsOptimalInfoLocalCode`. -/
@[simp, grind =]
theorem isOptimalInfoLocalCode_iff [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ} :
    IsOptimalInfoLocalCode C r δ ↔
      C ≠ ⊥ ∧ HasInfoLocality C r δ ∧
        (C : Set (ι → F)).hammingMinDist =
          localityBound (Fintype.card ι) (Module.finrank F C) r δ := by
  rfl

/-- A nonzero linear code $C$ is an **optimal $(r, \delta)_a$ code** if it has all-symbol locality
$(r, \delta)$ and achieves `localityBound` with equality. -/
def IsOptimalAllSymbolLocalCode [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) : Prop :=
  C ≠ ⊥ ∧ HasAllSymbolLocality C r δ ∧
    (C : Set (ι → F)).hammingMinDist =
      localityBound (Fintype.card ι) (Module.finrank F C) r δ

/-- Defining equivalence for `IsOptimalAllSymbolLocalCode`. -/
theorem isOptimalAllSymbolLocalCode_def [DecidableEq F] (C : LinearCode F ι) (r δ : ℕ) :
    IsOptimalAllSymbolLocalCode C r δ ↔
      C ≠ ⊥ ∧ HasAllSymbolLocality C r δ ∧
        (C : Set (ι → F)).hammingMinDist =
          localityBound (Fintype.card ι) (Module.finrank F C) r δ := by
  rfl

/-- Simp characterization of `IsOptimalAllSymbolLocalCode`. -/
@[simp, grind =]
theorem isOptimalAllSymbolLocalCode_iff [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ} :
    IsOptimalAllSymbolLocalCode C r δ ↔
      C ≠ ⊥ ∧ HasAllSymbolLocality C r δ ∧
        (C : Set (ι → F)).hammingMinDist =
          localityBound (Fintype.card ι) (Module.finrank F C) r δ := by
  rfl

/-- Nonzero projection for `IsOptimalInfoLocalCode`. -/
theorem IsOptimalInfoLocalCode.ne_bot [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ}
    (h : IsOptimalInfoLocalCode C r δ) : C ≠ ⊥ :=
  h.1

/-- Information-locality projection for `IsOptimalInfoLocalCode`. -/
theorem IsOptimalInfoLocalCode.hasInfoLocality [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ}
    (h : IsOptimalInfoLocalCode C r δ) : HasInfoLocality C r δ :=
  h.2.1

/-- Minimum-distance equality projection for `IsOptimalInfoLocalCode`. -/
theorem IsOptimalInfoLocalCode.hammingMinDist_eq [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ}
    (h : IsOptimalInfoLocalCode C r δ) :
    (C : Set (ι → F)).hammingMinDist = localityBound (Fintype.card ι) (Module.finrank F C) r δ :=
  h.2.2

/-- Nonzero projection for `IsOptimalAllSymbolLocalCode`. -/
theorem IsOptimalAllSymbolLocalCode.ne_bot [DecidableEq F] {C : LinearCode F ι} {r δ : ℕ}
    (h : IsOptimalAllSymbolLocalCode C r δ) : C ≠ ⊥ :=
  h.1

/-- All-symbol locality projection for `IsOptimalAllSymbolLocalCode`. -/
theorem IsOptimalAllSymbolLocalCode.hasAllSymbolLocality [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (h : IsOptimalAllSymbolLocalCode C r δ) :
    HasAllSymbolLocality C r δ :=
  h.2.1

/-- Minimum-distance equality projection for `IsOptimalAllSymbolLocalCode`. -/
theorem IsOptimalAllSymbolLocalCode.hammingMinDist_eq [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (h : IsOptimalAllSymbolLocalCode C r δ) :
    (C : Set (ι → F)).hammingMinDist = localityBound (Fintype.card ι) (Module.finrank F C) r δ :=
  h.2.2

/-- Every optimal $(r, \delta)_a$ code is also an optimal $(r, \delta)_i$ code. -/
theorem IsOptimalAllSymbolLocalCode.isOptimalInfoLocalCode [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (h : IsOptimalAllSymbolLocalCode C r δ) :
    IsOptimalInfoLocalCode C r δ :=
  ⟨h.1, h.2.1.hasInfoLocality, h.2.2⟩

/-- Every optimal $(r, \delta)_i$ code with $r \ge 1$ and $\delta \ge 1$ automatically satisfies
$\delta \le d_{\min}(C)$. -/
theorem le_hammingMinDist_of_isOptimalInfoLocalCode [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (hr1 : 1 ≤ r) (hδ1 : 1 ≤ δ)
    (hopt : IsOptimalInfoLocalCode C r δ) :
    δ ≤ (C : Set (ι → F)).hammingMinDist := by
  rcases hopt with ⟨hC, hloc, hd_eq⟩
  have hpos_dist : 1 ≤ (C : Set (ι → F)).hammingMinDist := by
    have hnt : (C : Set (ι → F)).Nontrivial := by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
      exact ⟨0, C.zero_mem, x, hx, hx0.symm⟩
    have hp := Set.hammingMinDist_pos_iff.mpr hnt
    omega
  rcases eq_or_lt_of_le hδ1 with rfl | hδ2
  · exact hpos_dist
  · have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
    rcases hasInfoLocality_iff.mp hloc with ⟨I, hI, hcoord⟩
    classical
    let K : Finset ι := I.toFinset
    have hKI : (K : Set ι) = I := Set.coe_toFinset I
    have hS_ex : ∀ i, ∃ S : Finset ι, i ∈ K →
        i ∈ S ∧ S.card ≤ r + δ - 1 ∧
          δ ≤ (puncture C (S : Set ι) : Set (↥(S : Set ι) → F)).hammingMinDist := by
      intro i
      by_cases hiK : i ∈ K
      · have hiI : i ∈ I := hKI ▸ Finset.mem_coe.mpr hiK
        rcases hasCoordLocality_iff.mp (hcoord i hiI) with ⟨S, h1, h2, h3⟩
        exact ⟨S, fun _ ↦ ⟨h1, h2, h3⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hiK⟩
    choose S hS using hS_ex
    let V : ι → LinearCode F ι := fun i ↦ localParitySubcode C (S i : Set ι)
    have hKcard : K.card = Module.finrank F C := by
      simpa [← hKI] using hI.ncard_eq_finrank
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    have hV_ge : ∀ i ∈ K, δ - 1 ≤ Module.finrank F (V i) := fun i hi ↦
      sub_one_le_finrank_localParitySubcode (by omega : 1 ≤ δ) (hS i hi).2.2
    obtain ⟨A, _, hA_indep, hA_card⟩ :=
      exists_isIndepLocalFamily_card_eq_maxIndepLocalCount hKne hV_ge
    have hceil_le_a : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ A.card := by
      rw [hA_card]
      exact ceil_div_le_maxIndepLocalCount hI hKI hk1 hr1 hδ2 hS
    have hceil_pos : 1 ≤ ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
      rw [ceil_rat_div_eq _ hr1]
      exact Nat.div_pos (by omega) (by omega)
    have hA_dim := (isIndepLocalFamily_subset_and_card_mul_le hA_indep (Finset.Subset.refl A)).2
    have hWA_le_dual : A.sup V ≤ Submodule.euclideanDual C :=
      Finset.sup_le fun j _ ↦ localParitySubcode_le_euclideanDual C (S j : Set ι)
    have hWA_dim_le : Module.finrank F ↥(A.sup V) ≤ Fintype.card ι - Module.finrank F C := by
      have hle := Submodule.finrank_mono hWA_le_dual
      have hsum := Submodule.finrank_add_finrank_euclideanDual C
      omega
    have hceil_mul_le : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ * (δ - 1) ≤
        Fintype.card ι - Module.finrank F C :=
      (Nat.mul_le_mul_right (δ - 1) hceil_le_a).trans (hA_dim.trans hWA_dim_le)
    have hexp : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ * (δ - 1) =
        (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1) + (δ - 1) := by
      calc
        ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ * (δ - 1) =
            (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1 + 1) * (δ - 1) := by
          rw [Nat.sub_add_cancel hceil_pos]
        _ = (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1) + (δ - 1) := by ring
    rw [hd_eq, localityBound_def]
    omega

/-- **High-Index Dual Generalized Hamming Weights of Optimal $(r, \delta)_i$ Codes**: for any
optimal $(r, \delta)_i$ code $C$ ($r \ge 1$, $\delta \ge 1$) and every
$1 \le i \le n - k - (\lceil k / r \rceil - 1)(\delta - 1)$,
$$d^{\perp}_{(\lceil k / r \rceil - 1)(\delta - 1) + i} =
  k + \left(\left\lceil \frac{k}{r} \right\rceil - 1\right)(\delta - 1) + i.$$ -/
theorem generalizedHammingWeight_euclideanDual_eq_of_isOptimalInfoLocalCode [DecidableEq F]
    {C : LinearCode F ι} {r δ i : ℕ} (hr1 : 1 ≤ r) (hδ1 : 1 ≤ δ)
    (hopt : IsOptimalInfoLocalCode C r δ)
    (hi1 : 1 ≤ i)
    (hi : i ≤ Fintype.card ι - Module.finrank F C -
      (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1)) :
    generalizedHammingWeight (Submodule.euclideanDual C)
      ((⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1) + i) =
      Module.finrank F C + (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1) + i := by
  rcases hopt with ⟨hC, hloc, hd_eq⟩
  let M : ℕ := (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1)
  have hM_le := (hammingMinDist_le_localityBound_of_hasInfoLocality hC hr1 hδ1 hloc).1
  have hd_gap := hammingMinDist_add_largest_gapNumber_euclideanDual hC
  rw [hd_eq, localityBound_def] at hd_gap
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hgk_eq : gapNumber (Submodule.euclideanDual C) (Module.finrank F C) =
      Module.finrank F C + M := by
    dsimp only [M] at *
    omega
  have hdual_dim : Module.finrank F (Submodule.euclideanDual C) =
      Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hk_dual_gap : Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) =
      Module.finrank F C := by omega
  -- Every `x ∈ [k + M + 1, n]` exceeds `g^⊥_k`, so `x` lies in `ghwFinset C^⊥`.
  have hmem_above : ∀ x : ℕ, Module.finrank F C + M + 1 ≤ x → x ≤ Fintype.card ι →
      x ∈ ghwFinset (Submodule.euclideanDual C) := by
    intro x hx_lo hx_hi
    by_contra hx_not
    have hx_gap : x ∈ gapFinset (Submodule.euclideanDual C) :=
      mem_gapFinset.mpr ⟨by omega, hx_hi, hx_not⟩
    rw [← image_gapNumber_eq_gapFinset] at hx_gap
    rcases Finset.mem_image.mp hx_gap with ⟨j, hj_icc, hj_eq⟩
    rw [Finset.mem_Icc] at hj_icc
    rcases eq_or_lt_of_le (hj_icc.2.trans hk_dual_gap.le) with hjk | hj_lt
    · rw [hjk, hgk_eq] at hj_eq
      omega
    · have hlt := gapNumber_strictMonoOn (Submodule.euclideanDual C) hj_icc.1 hj_lt
        hk_dual_gap.symm.le
      rw [hgk_eq, hj_eq] at hlt
      omega
  -- First prove `k + M + 1 ≤ d^⊥_{M + 1}`, then step upward to `M + i` vs upper bound `≤ n`.
  have hM1_le_dim : M + 1 ≤ Module.finrank F (Submodule.euclideanDual C) := by
    dsimp only [M] at *
    omega
  have hbase_ge : Module.finrank F C + M + 1 ≤
      generalizedHammingWeight (Submodule.euclideanDual C) (M + 1) := by
    by_contra hlt
    push Not at hlt
    let S_hi : Finset ℕ := Finset.Icc (Module.finrank F C + M + 1) (Fintype.card ι)
    let S_idx : Finset ℕ :=
      (Finset.Icc (M + 2) (Module.finrank F (Submodule.euclideanDual C))).image
      (generalizedHammingWeight (Submodule.euclideanDual C))
    have hsub : S_hi ⊆ S_idx := by
      intro x hx
      rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
      rcases mem_ghwFinset.mp (hmem_above x hx1 hx2) with ⟨j, hj1, hj2, rfl⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, hj2⟩, rfl⟩
      by_contra hj_le
      have hmono : generalizedHammingWeight (Submodule.euclideanDual C) j ≤
          generalizedHammingWeight (Submodule.euclideanDual C) (M + 1) := by
        rcases eq_or_lt_of_le (by omega : j ≤ M + 1) with rfl | hlt_j
        · exact le_rfl
        · exact (generalizedHammingWeight_strictMonoOn (Submodule.euclideanDual C)
            hlt_j hM1_le_dim).le
      omega
    have hcard_le := Finset.card_le_card hsub
    have hcard_idx : S_idx.card ≤ Module.finrank F (Submodule.euclideanDual C) - (M + 1) := by
      refine Finset.card_image_le.trans ?_
      simp [Nat.card_Icc]
    have hcard_hi : S_hi.card = Fintype.card ι - (Module.finrank F C + M) := by
      simp [S_hi, Nat.card_Icc]
    omega
  have hMi_le_dim : M + i ≤ Module.finrank F (Submodule.euclideanDual C) := by
    dsimp only [M] at *
    omega
  have hupper := generalizedHammingWeight_le_card_sub_finrank_add (Submodule.euclideanDual C)
    hMi_le_dim
  rw [hk_dual_gap] at hupper
  suffices ∀ t : ℕ, 1 ≤ t → M + t ≤ Module.finrank F (Submodule.euclideanDual C) →
      Module.finrank F C + M + t ≤
        generalizedHammingWeight (Submodule.euclideanDual C) (M + t) by
    have hlow := this i hi1 hMi_le_dim
    dsimp only [M] at hlow hupper ⊢
    omega
  intro t ht1 ht_le
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simpa using hbase_ge
    · have hprev := ih hpos (by omega)
      have hlt := generalizedHammingWeight_lt_succ (Submodule.euclideanDual C)
        (by omega : (M + t) + 1 ≤ Module.finrank F (Submodule.euclideanDual C))
      have hadd : M + (t + 1) = (M + t) + 1 := by omega
      rw [hadd]
      omega

/-! ### Non-vacuity and non-tautology witnesses -/

local instance instFactPrimeTwoLoc : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Nontrivial positive and negative witnesses on `Fin 3 → ZMod 2` at the shared parameter pair
`(r, δ) = (1, 3)`: the `[3, 1, 3]` binary repetition code is an optimal $(1, 3)_a$ and $(1, 3)_i$
code, whereas `⊤ : LinearCode (ZMod 2) (Fin 3)` does not have information locality $(1, 3)$. -/
theorem exists_optimalAllSymbolLocalCode_and_not_hasInfoLocality_witness :
    Nontrivial (Fin 3 → ZMod 2) ∧
      IsOptimalAllSymbolLocalCode (repetitionCode (ZMod 2) (Fin 3)) 1 3 ∧
      ¬ HasInfoLocality (⊤ : LinearCode (ZMod 2) (Fin 3)) 1 3 := by
  have hMDS : IsMDS (repetitionCode (ZMod 2) (Fin 3)) := isMDS_repetitionCode
  have hne : repetitionCode (ZMod 2) (Fin 3) ≠ ⊥ := hMDS.ne_bot
  have hd : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
    simp
  have hfin : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) = 1 := by
    have hsing := hMDS.finrank_add_hammingMinDist
    rw [hd, Fintype.card_fin] at hsing
    omega
  have hall : HasAllSymbolLocality (repetitionCode (ZMod 2) (Fin 3)) 1 3 := by
    rw [hasAllSymbolLocality_def]
    intro i
    rw [hasCoordLocality_def]
    refine ⟨Finset.univ, Finset.mem_univ i, by simp, ?_⟩
    let eUniv : ↥(↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ≃ Fin 3 :=
      { toFun := Subtype.val
        invFun := fun j ↦ ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hpunc : puncture (repetitionCode (ZMod 2) (Fin 3))
        (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
          TauCeti.reindex (repetitionCode (ZMod 2) (Fin 3)) eUniv := by
      ext y
      simp only [mem_puncture, mem_reindex, eUniv]
      rfl
    rw [hpunc, hammingMinDist_reindex, hd]
  refine ⟨inferInstance, ⟨hne, hall, ?_⟩, ?_⟩
  · rw [hd, hfin, Fintype.card_fin, localityBound_eq_nat_div _ _ le_rfl]
  · intro hbad
    have hle := (hammingMinDist_le_localityBound_of_hasInfoLocality
      (top_ne_bot : (⊤ : LinearCode (ZMod 2) (Fin 3)) ≠ ⊥) le_rfl (by decide) hbad).1
    have htop_dim : Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin 3)) = 3 := by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [htop_dim, Fintype.card_fin, ceil_rat_div_eq 3 le_rfl] at hle
    omega

end OptimalCodes

end TauCeti
