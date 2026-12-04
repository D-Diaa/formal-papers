module

public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast

/-!
# Dense and Moderately Dense Chromatic-Number Upper Tail via Janson's Inequality

Establishes the deterministic greedy coloring bound from window-hereditary local `t`-stability
(`PaperLib.SimpleGraph.improperChromaticNumber_toNat_le_of_forall_powersetCard_localStable`,
`PaperLib.SimpleGraph.chromaticNumber_toNat_le_of_forall_powersetCard_indepSet`) and Bollobás's
uniform Janson upper-tail bound on `G.chromaticNumber` across `(Real.log n)⁻¹ ^ 4 ≤ q ≤ 1 - c₀`
(`PaperLib.SimpleGraph.exists_dense_binomialRandom_chromaticNumber_upper_tail`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

namespace PaperLib.SimpleGraph

/-! ### 1. Greedy Extraction of Locally Stable Color Classes -/

section GreedyExtraction

private lemma induce_improperColorable_card {V : Type*} (G : _root_.SimpleGraph V)
    (t : ℕ) (U : Finset V) :
    (G.induce (U : Set V)).ImproperColorable t #U := by
  classical
  let e : (U : Set V) ≃ Fin #U := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  refine ⟨e, (_root_.SimpleGraph.isImproperColoring_def _ t e).mpr fun x ↦ ?_⟩
  have hemp : (G.induce (U : Set V)).monoNeighborSet e x = ∅ := by
    ext y
    simp only [_root_.SimpleGraph.mem_monoNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hadj heq
    exact (G.induce (U : Set V)).ne_of_adj hadj (e.injective heq.symm)
  simp [hemp]

private lemma induce_improperColorable_one_of_localStable {V : Type*} (G : _root_.SimpleGraph V)
    {t : ℕ} {S : Set V} (hfin : S.Finite) (hS : G.IsLocalStableSet t S) :
    (G.induce S).ImproperColorable t 1 := by
  let c : S → Fin 1 := fun _ ↦ 0
  refine ⟨c, (_root_.SimpleGraph.isImproperColoring_def _ t c).mpr fun x ↦ ?_⟩
  have hsub : Subtype.val '' (G.induce S).monoNeighborSet c x ⊆ G.neighborSet x.1 ∩ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(_root_.SimpleGraph.mem_monoNeighborSet_iff.mp hy).1, y.2⟩
  have hle := (_root_.SimpleGraph.isLocalStableSet_iff_encard_le.mp hS) x.1 x.2
  have hfin_int : (G.neighborSet x.1 ∩ S).Finite := hfin.subset Set.inter_subset_right
  have hnc : (G.neighborSet x.1 ∩ S).ncard ≤ t := by
    rwa [← hfin_int.cast_ncard_eq, Nat.cast_le] at hle
  have hfin_mono : ((G.induce S).monoNeighborSet c x).Finite := by
    let _ : Finite S := hfin.to_subtype
    exact Set.toFinite _
  refine ⟨hfin_mono, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub hfin_int).trans hnc

/-- **Greedy defective coloring from window-hereditary local stability**: if `1 ≤ k'`, `1 ≤ m₀`,
and every `m₀`-subset `W : Finset V` contains a locally `t`-stable `k'`-subset `K ⊆ W`, then
`(G.improperChromaticNumber t).toNat ≤ Fintype.card V / k' + m₀`. -/
theorem improperChromaticNumber_toNat_le_of_forall_powersetCard_localStable {V : Type*}
    [Fintype V] (G : _root_.SimpleGraph V) {t k' m₀ : ℕ} (hk' : 1 ≤ k') (_hm₀ : 1 ≤ m₀)
    (hW : ∀ W : Finset V, #W = m₀ → ∃ K ⊆ W, #K = k' ∧ G.IsLocalStableSet t (K : Set V)) :
    (G.improperChromaticNumber t).toNat ≤ Fintype.card V / k' + m₀ := by
  classical
  have hind : ∀ (c : ℕ) (U : Finset V), #U = c →
      ((G.induce (U : Set V)).improperChromaticNumber t).toNat ≤ c / k' + m₀ := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro U hU
      by_cases hlt : c < m₀
      · have hcol : (G.induce (U : Set V)).ImproperColorable t c :=
          hU ▸ induce_improperColorable_card G t U
        have hle : ((G.induce (U : Set V)).improperChromaticNumber t).toNat ≤ c :=
          (_root_.SimpleGraph.toNat_improperChromaticNumber_le_iff).mpr hcol
        exact hle.trans (hlt.le.trans (Nat.le_add_left m₀ (c / k')))
      · have hm₀_le : m₀ ≤ #U := by omega
        obtain ⟨W, hWU, hW_card⟩ := Finset.exists_subset_card_eq hm₀_le
        obtain ⟨K, hKW, hK_card, hK_loc⟩ := hW W hW_card
        have hKU : K ⊆ U := hKW.trans hWU
        have hk'_le_c : k' ≤ c := hK_card ▸ hU ▸ Finset.card_le_card hKU
        let H := G.induce (U : Set V)
        let A : Set (U : Set V) := {x | x.1 ∈ K}
        let B : Set (U : Set V) := {x | x.1 ∈ U \ K}
        have hAB : A ∪ B = Set.univ := by
          ext x
          simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_sdiff, Set.mem_univ,
            iff_true]
          by_cases hx : x.1 ∈ K
          · exact Or.inl hx
          · exact Or.inr ⟨x.2, hx⟩
        have hsub : (H.improperChromaticNumber t).toNat ≤
            ((H.induce A).improperChromaticNumber t).toNat +
              ((H.induce B).improperChromaticNumber t).toNat :=
          _root_.SimpleGraph.toNat_improperChromaticNumber_le_add_induce hAB
        have hA_le : ((H.induce A).improperChromaticNumber t).toNat ≤ 1 := by
          let embA : H.induce A ↪g G.induce (K : Set V) :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
              map_rel_iff' := Iff.rfl }
          have h1 := embA.improperChromaticNumber_le t
          have hK1 := (_root_.SimpleGraph.improperChromaticNumber_le_iff_improperColorable).mpr
            (induce_improperColorable_one_of_localStable G K.finite_toSet hK_loc)
          have hle_enat : (H.induce A).improperChromaticNumber t ≤ (1 : ℕ) := h1.trans hK1
          rwa [← (H.induce A).coe_toNat_improperChromaticNumber t, Nat.cast_le] at hle_enat
        have hB_le : ((H.induce B).improperChromaticNumber t).toNat ≤
            ((G.induce ((U \ K : Finset V) : Set V)).improperChromaticNumber t).toNat := by
          let embB : H.induce B ↪g G.induce ((U \ K : Finset V) : Set V) :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
              map_rel_iff' := Iff.rfl }
          have h1 := embB.improperChromaticNumber_le t
          rwa [← (H.induce B).coe_toNat_improperChromaticNumber t,
            ← (G.induce ((U \ K : Finset V) : Set V)).coe_toNat_improperChromaticNumber t,
            Nat.cast_le] at h1
        have hUK_card : #(U \ K) = c - k' := by
          rw [Finset.card_sdiff_of_subset hKU, hU, hK_card]
        have hUK_lt : c - k' < c := Nat.sub_lt (lt_of_lt_of_le hk' hk'_le_c) hk'
        have hih := ih (c - k') hUK_lt (U \ K) hUK_card
        have hdiv : 1 + (c - k') / k' = c / k' := by
          rw [add_comm, ← Nat.div_eq_sub_div hk' hk'_le_c]
        change (H.improperChromaticNumber t).toNat ≤ c / k' + m₀
        omega
  have huniv := hind (Fintype.card V) Finset.univ Finset.card_univ
  let embU : G ↪g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      inj' := fun _ _ h ↦ congrArg Subtype.val h
      map_rel_iff' := Iff.rfl }
  have hle_U : (G.improperChromaticNumber t).toNat ≤
      ((G.induce ((Finset.univ : Finset V) : Set V)).improperChromaticNumber t).toNat := by
    have h1 := embU.improperChromaticNumber_le t
    rwa [← G.coe_toNat_improperChromaticNumber t,
      ← (G.induce ((Finset.univ : Finset V) : Set V)).coe_toNat_improperChromaticNumber t,
      Nat.cast_le] at h1
  exact hle_U.trans huniv

/-- **Greedy proper coloring from window-hereditary independent sets**: if `1 ≤ k'`, `1 ≤ m₀`, and
every `m₀`-subset `W : Finset V` contains an independent `k'`-subset `K ⊆ W`, then
`G.chromaticNumber.toNat ≤ Fintype.card V / k' + m₀`. -/
theorem chromaticNumber_toNat_le_of_forall_powersetCard_indepSet {V : Type*}
    [Fintype V] (G : _root_.SimpleGraph V) {k' m₀ : ℕ} (hk' : 1 ≤ k') (hm₀ : 1 ≤ m₀)
    (hW : ∀ W : Finset V, #W = m₀ → ∃ K ⊆ W, #K = k' ∧ G.IsIndepSet (K : Set V)) :
    G.chromaticNumber.toNat ≤ Fintype.card V / k' + m₀ := by
  have h0 : G.chromaticNumber.toNat ≤ (G.improperChromaticNumber 0).toNat := by simp
  refine h0.trans (improperChromaticNumber_toNat_le_of_forall_powersetCard_localStable G hk' hm₀
    fun W hWc ↦ ?_)
  obtain ⟨K, hKW, hKc, hKind⟩ := hW W hWc
  exact ⟨K, hKW, hKc, _root_.SimpleGraph.isLocalStableSet_zero_iff_isIndepSet.mpr hKind⟩

end GreedyExtraction

/-! ### 2. Combinatorial Choose Ratio Inequalities and Off-Diagonal Clique Pairs -/

section CombinatorialHelpers

private lemma succ_descFactorial_succ (n k : ℕ) :
    (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
    ring

private lemma descFactorial_mono_left {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hab k) ih

private lemma factorial_mono_le {a b : ℕ} (hab : a ≤ b) : a.factorial ≤ b.factorial := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))

private lemma div_pow_le_choose {m k : ℕ} (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
  induction k generalizing m with
  | zero => simp
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hm1 : 1 ≤ m := by omega
      have hjm : j ≤ m - 1 := by omega
      have hih := ih hjm
      have hstep_nat : (j + 1) * m.choose (j + 1) = m * (m - 1).choose j := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hm_sub : m' + 1 - 1 = m' := by omega
        rw [hm_sub]
        refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) ?_
        calc j.factorial * ((j + 1) * (m' + 1).choose (j + 1))
            = (j + 1).factorial * (m' + 1).choose (j + 1) := by
                rw [Nat.factorial_succ]; ring
          _ = (m' + 1).descFactorial (j + 1) :=
                (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
          _ = (m' + 1) * m'.descFactorial j := succ_descFactorial_succ m' j
          _ = (m' + 1) * (j.factorial * m'.choose j) := by
                rw [Nat.descFactorial_eq_factorial_mul_choose]
          _ = j.factorial * ((m' + 1) * m'.choose j) := by ring
      have hstep_r : ((j + 1 : ℕ) : ℝ) * (m.choose (j + 1) : ℝ) =
          (m : ℝ) * ((m - 1).choose j : ℝ) := by exact_mod_cast hstep_nat
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
      have hfrac : (m : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ hj1_pos hj_pos, Nat.cast_sub hm1]
        push_cast
        have hmr : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        push_cast at hmr
        nlinarith
      have hpow_le : ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ j ≤
          (((m - 1 : ℕ) : ℝ) / (j : ℝ)) ^ j :=
        pow_le_pow_left₀ (by positivity) hfrac j
      rw [pow_succ']
      calc ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ j
          ≤ ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * (((m - 1 : ℕ) : ℝ) / (j : ℝ)) ^ j :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) * ((m - 1).choose j : ℝ) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (m.choose (j + 1) : ℝ) := by
            rw [div_mul_eq_mul_div, ← hstep_r, mul_div_cancel_left₀ _ hj1_pos.ne']

private lemma factorial_le_pow_mul_sub_factorial {k ℓ : ℕ} (hℓk : ℓ ≤ k) :
    k.factorial ≤ k ^ ℓ * (k - ℓ).factorial := by
  induction ℓ generalizing k with
  | zero => simp
  | succ j ih =>
    cases k with
    | zero => omega
    | succ r =>
      have hjr : j ≤ r := by omega
      have h1 := ih hjr
      have hr_sub : r + 1 - (j + 1) = r - j := by omega
      rw [hr_sub, Nat.factorial_succ, pow_succ']
      calc (r + 1) * r.factorial
          ≤ (r + 1) * (r ^ j * (r - j).factorial) := Nat.mul_le_mul_left _ h1
        _ ≤ (r + 1) * ((r + 1) ^ j * (r - j).factorial) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ r) j))
        _ = (r + 1) * (r + 1) ^ j * (r - j).factorial := by ring

private lemma sub_pow_mul_descFactorial_le {m k ℓ : ℕ} (hℓk : ℓ ≤ k) (_hkm : k ≤ m) :
    (m - k) ^ ℓ * (m - k).descFactorial (k - ℓ) ≤ m.descFactorial k := by
  induction ℓ generalizing m k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.sub_zero]
    exact descFactorial_mono_left (Nat.sub_le m k) k
  | succ j ih =>
    rcases Nat.eq_zero_or_pos (m - k) with h0 | hpos
    · rw [h0, zero_pow (Nat.succ_ne_zero j), zero_mul]; exact Nat.zero_le _
    · cases k with
      | zero => omega
      | succ r =>
        cases m with
        | zero => omega
        | succ m' =>
          have hjr : j ≤ r := by omega
          have hrm : r ≤ m' := by omega
          have hsub_eq : m' + 1 - (r + 1) = m' - r := by omega
          have hr_sub : r + 1 - (j + 1) = r - j := by omega
          rw [hsub_eq, hr_sub, pow_succ', succ_descFactorial_succ]
          have hih := ih hjr hrm
          calc (m' - r) * (m' - r) ^ j * (m' - r).descFactorial (r - j)
              = (m' - r) * ((m' - r) ^ j * (m' - r).descFactorial (r - j)) := by ring
            _ ≤ (m' + 1) * m'.descFactorial r :=
                Nat.mul_le_mul (by omega) hih

private lemma choose_sub_mul_pow_le {m k ℓ : ℕ} (hℓk : ℓ ≤ k) (hkm : k ≤ m) :
    (m - k).choose (k - ℓ) * (m - k) ^ ℓ ≤ m.choose k * k ^ ℓ := by
  have hpos : 0 < (k - ℓ).factorial := Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (m - k).choose (k - ℓ) * (m - k) ^ ℓ * (k - ℓ).factorial
      = (m - k) ^ ℓ * ((k - ℓ).factorial * (m - k).choose (k - ℓ)) := by ring
    _ = (m - k) ^ ℓ * (m - k).descFactorial (k - ℓ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ m.descFactorial k := sub_pow_mul_descFactorial_le hℓk hkm
    _ = m.choose k * k.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ m.choose k * (k ^ ℓ * (k - ℓ).factorial) :=
        Nat.mul_le_mul_left _ (factorial_le_pow_mul_sub_factorial hℓk)
    _ = m.choose k * k ^ ℓ * (k - ℓ).factorial := by ring

private lemma two_mul_choose_le_pow {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) :
    2 * k.choose ℓ ≤ k ^ ℓ := by
  have hfac2 : 2 ≤ ℓ.factorial :=
    (by decide : 2 ≤ (2 : ℕ).factorial).trans (factorial_mono_le hℓ2)
  calc 2 * k.choose ℓ ≤ ℓ.factorial * k.choose ℓ := Nat.mul_le_mul_right _ hfac2
    _ = k.descFactorial ℓ := (Nat.descFactorial_eq_factorial_mul_choose k ℓ).symm
    _ ≤ k ^ ℓ := Nat.descFactorial_le_pow k ℓ

private def cliqueSym2 {V : Type*} [DecidableEq V] (K : Finset V) : Finset (Sym2 V) :=
  K.offDiag.image fun p ↦ s(p.1, p.2)

private lemma mem_cliqueSym2_iff {V : Type*} [DecidableEq V] {K : Finset V} {u v : V} :
    s(u, v) ∈ cliqueSym2 K ↔ u ∈ K ∧ v ∈ K ∧ u ≠ v := by
  simp only [cliqueSym2, Finset.mem_image, Finset.mem_offDiag, Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma cliqueSym2_subset_compl_diagSet {V : Type*} [DecidableEq V] (K : Finset V) :
    (cliqueSym2 K : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [Finset.mem_coe, mem_cliqueSym2_iff] at he
  rw [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
  exact he.2.2

private lemma cliqueSym2_inter {V : Type*} [DecidableEq V] (K₁ K₂ : Finset V) :
    cliqueSym2 K₁ ∩ cliqueSym2 K₂ = cliqueSym2 (K₁ ∩ K₂) := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_inter, mem_cliqueSym2_iff]
  tauto

private lemma card_cliqueSym2 {V : Type*} [DecidableEq V] (K : Finset V) :
    #(cliqueSym2 K) = (#K).choose 2 := by
  have hmaps : ∀ p ∈ K.offDiag, s(p.1, p.2) ∈ cliqueSym2 K :=
    fun p hp ↦ Finset.mem_image_of_mem _ hp
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ e ∈ cliqueSym2 K, #(K.offDiag.filter fun p ↦ s(p.1, p.2) = e) = 2 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv, huv⟩ := mem_cliqueSym2_iff.mp he
    have hset : (K.offDiag.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hv, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    have hne_pair : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.mk.inj h).1
    rw [hset, Finset.card_pair hne_pair]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.offDiag_card] at hsum
  have hch : 2 * (#K).choose 2 = #K * #K - #K := by
    cases #K with
    | zero => simp
    | succ m =>
      have hd := (Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2).symm
      simp only [Nat.factorial, Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
        Nat.add_sub_cancel, Nat.sub_zero] at hd
      have hsq : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by ring
      rw [hd, hsq, Nat.add_sub_cancel]
  omega

private lemma card_inter_powersetCard_eq {V : Type*} [DecidableEq V] {W K₁ : Finset V}
    {k' ℓ : ℕ} (hK₁ : K₁ ∈ W.powersetCard k') (hℓ : ℓ ≤ k') :
    #((W.powersetCard k').filter fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) =
      k'.choose ℓ * (#W - k').choose (k' - ℓ) := by
  obtain ⟨hK₁W, hK₁c⟩ := Finset.mem_powersetCard.mp hK₁
  let P₁ := K₁.powersetCard ℓ
  let P₂ := (W \ K₁).powersetCard (k' - ℓ)
  have hcard1 : #P₁ = k'.choose ℓ := by rw [Finset.card_powersetCard, hK₁c]
  have hcard2 : #P₂ = (#W - k').choose (k' - ℓ) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hK₁W, hK₁c]
  rw [← hcard1, ← hcard2, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun q _ ↦ q.1 ∪ q.2)
    (fun q hq ↦ by
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      obtain ⟨h1sub, h1c⟩ := Finset.mem_powersetCard.mp hq1
      obtain ⟨h2sub, h2c⟩ := Finset.mem_powersetCard.mp hq2
      have hdisj : Disjoint q.1 q.2 :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (Finset.mem_sdiff.mp (h2sub hx2)).2 (h1sub hx1)
      have hinter : K₁ ∩ (q.1 ∪ q.2) = q.1 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hxK, hx12⟩ ↦ hx12.resolve_right fun hx2 ↦
          (Finset.mem_sdiff.mp (h2sub hx2)).2 hxK, fun hx1 ↦ ⟨h1sub hx1, Or.inl hx1⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (h1sub.trans hK₁W) (h2sub.trans Finset.sdiff_subset),
          by rw [Finset.card_union_of_disjoint hdisj, h1c, h2c]; omega⟩,
        by rw [hinter, h1c]⟩)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ by
      obtain ⟨hq11, hq12⟩ := Finset.mem_product.mp hq₁
      have hs11 := (Finset.mem_powersetCard.mp hq11).1
      have hs12 := (Finset.mem_powersetCard.mp hq12).1
      have hs21 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq₂).1).1
      have hs22 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hq₂).2).1
      have hi : ∀ (A B : Finset V), A ⊆ K₁ → B ⊆ W \ K₁ → K₁ ∩ (A ∪ B) = A :=
        fun A B hA hB ↦ by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hxK, hxAB⟩ ↦ hxAB.resolve_right fun hxB ↦
            (Finset.mem_sdiff.mp (hB hxB)).2 hxK, fun hxA ↦ ⟨hA hxA, Or.inl hxA⟩⟩
      have hd : ∀ (A B : Finset V), A ⊆ K₁ → B ⊆ W \ K₁ → (A ∪ B) \ K₁ = B :=
        fun A B hA hB ↦ by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hxAB, hnot⟩ ↦ hxAB.resolve_left fun hxA ↦ hnot (hA hxA),
            fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hB hxB)).2⟩⟩
      exact Prod.ext
        (by rw [← hi q₁.1 q₁.2 hs11 hs12, heq, hi q₂.1 q₂.2 hs21 hs22])
        (by rw [← hd q₁.1 q₁.2 hs11 hs12, heq, hd q₂.1 q₂.2 hs21 hs22]))
    (fun K₂ hK₂ ↦ by
      obtain ⟨hK₂p, hK₂i⟩ := Finset.mem_filter.mp hK₂
      obtain ⟨hK₂W, hK₂c⟩ := Finset.mem_powersetCard.mp hK₂p
      have hsub1 : K₁ ∩ K₂ ⊆ K₂ := Finset.inter_subset_right
      have hdiff_c : #(K₂ \ K₁) = k' - ℓ := by
        have hs : #(K₂ \ (K₁ ∩ K₂)) = #K₂ - #(K₁ ∩ K₂) := Finset.card_sdiff_of_subset hsub1
        have heq_sd : K₂ \ (K₁ ∩ K₂) = K₂ \ K₁ := by ext x; simp
        rw [← heq_sd, hs, hK₂c, hK₂i]
      refine ⟨(K₁ ∩ K₂, K₂ \ K₁), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hK₂i⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hK₂W (Finset.Subset.refl _),
            hdiff_c⟩⟩, ?_⟩
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto)

end CombinatorialHelpers

/-! ### 3. Uniform Janson Upper-Tail Bound Above `(log n)⁻¹ ^ 4` -/

section DenseUpperTail

private lemma dense_window_janson_bound {n m₀ k' : ℕ} (hn16 : 16 ≤ n) (hk'_1 : 1 ≤ k')
    (hm₀_1 : 1 ≤ m₀) (h2k_le_m₀ : 2 * k' ≤ m₀) (q : unitInterval) {W : Finset (Fin n)}
    (hW_card : #W = m₀) {L b B₀ δ : ℝ} (hδ_pos : 0 < δ)
    (hL_200 : 200 ≤ L) (hL_pos : 0 < L) (hL_B₀ : 4 * B₀ + 40 ≤ L)
    (hlogL_le_δ : Real.log L ≤ (δ / 64) * L) (hlogL_small : Real.log L ≤ L / 1024)
    (hexpL : Real.exp L = (n : ℝ)) (h1q_exp : 1 - (q : ℝ) = Real.exp (-b))
    (hb_pos : 0 < b) (hb_hi : b ≤ B₀) (hbk_le : b * (k' : ℝ) / 2 ≤ (1 - δ) * L)
    (hk'_hi_exp : (k' : ℝ) ≤ Real.exp (6 * Real.log L))
    (hm₀_lo_exp : Real.exp (L - 6 * Real.log L) ≤ (m₀ : ℝ))
    (hk_ge_8δ : 8 / δ + 1 ≤ (k' : ℝ)) :
    (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
      ∀ K ∈ W.powersetCard k', ¬ G.IsIndepSet (K : Set (Fin n))} ≤
      Real.exp (-2 * (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk'_pos_r : (0 : ℝ) < k' := Nat.cast_pos.mpr hk'_1
  have hm₀_pos_r : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_1
  have hδL_pos : 0 < δ * L := mul_pos hδ_pos hL_pos
  let u0 : Set (Sym2 (Fin n)) := Sym2.diagSetᶜ
  let sK : Finset (Finset (Fin n)) := W.powersetCard k'
  let BK : Finset (Fin n) → Finset (Sym2 (Fin n)) := cliqueSym2
  have hBK_u0 : ∀ K ∈ sK, (BK K : Set (Sym2 (Fin n))) ⊆ u0 :=
    fun K _ ↦ cliqueSym2_subset_compl_diagSet K
  have hjanson_eq : (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
      ∀ K ∈ sK, ¬ G.IsIndepSet (K : Set (Fin n))} =
      (setBer(u0, σ q)).real (⋂ K ∈ sK, {S : Set (Sym2 (Fin n)) | (BK K : Set _) ⊆ S}ᶜ) := by
    let EvH : Set (_root_.SimpleGraph (Fin n)) :=
      {H | ∀ K ∈ sK, ¬ (BK K : Set (Sym2 (Fin n))) ⊆ H.edgeSet}
    have hpre_compl : (Compl.compl : _root_.SimpleGraph (Fin n) → _) ⁻¹' EvH =
        {G | ∀ K ∈ sK, ¬ G.IsIndepSet (K : Set (Fin n))} := by
      ext G
      simp only [EvH, Set.mem_preimage, Set.mem_ofPred_eq]
      refine forall₂_congr fun K _ ↦ not_congr ?_
      constructor
      · intro hsub u hu v hv huv hadj
        have hmem : s(u, v) ∈ BK K := mem_cliqueSym2_iff.mpr ⟨hu, hv, huv⟩
        have hc : Gᶜ.Adj u v := hsub hmem
        exact hc.2 hadj
      · intro hind e he
        induction e using Sym2.ind with | _ u v =>
        obtain ⟨hu, hv, huv⟩ := mem_cliqueSym2_iff.mp he
        exact (_root_.SimpleGraph.compl_adj G u v).mpr ⟨huv, hind hu hv huv⟩
    have hm_EvH : MeasurableSet EvH := (Set.toFinite EvH).measurableSet
    have h1 : (G(Fin n, q)).real ((Compl.compl : _root_.SimpleGraph (Fin n) → _) ⁻¹' EvH) =
        (G(Fin n, σ q)).real EvH := by
      rw [← _root_.SimpleGraph.map_compl_binomialRandom (Fin n) q,
        map_measureReal_apply _root_.SimpleGraph.measurable_compl hm_EvH]
    rw [← hpre_compl, h1, _root_.SimpleGraph.binomialRandom_eq_map,
      map_measureReal_apply _root_.SimpleGraph.measurable_fromEdgeSet hm_EvH]
    congr 1
    ext S
    simp only [EvH, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    refine forall₂_congr fun K hK ↦ not_congr ?_
    rw [_root_.SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨fun h x hx ↦ (h hx).1, fun h x hx ↦ ⟨h hx, hBK_u0 K hK hx⟩⟩
  rw [hjanson_eq]
  refine (ProbabilityTheory.janson_exp_sq_div_le u0 (σ q) sK BK).trans (Real.exp_le_exp.mpr ?_)
  obtain ⟨μ, hμ_def⟩ : ∃ x, x = ProbabilityTheory.jansonMean u0 (σ q) sK BK := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ_def⟩ : ∃ x, x = ProbabilityTheory.jansonDelta u0 (σ q) sK BK := ⟨_, rfl⟩
  rw [← hμ_def, ← hΔ_def]
  have hσq : ((σ q : unitInterval) : ℝ) = 1 - (q : ℝ) := unitInterval.coe_symm_eq q
  have h1q_nn : 0 ≤ 1 - (q : ℝ) := unitInterval.one_sub_nonneg q
  have hμ_val : μ = (m₀.choose k' : ℝ) * (1 - (q : ℝ)) ^ (k'.choose 2) := by
    rw [hμ_def, ProbabilityTheory.jansonMean_eq_sum_pow (σ q) hBK_u0, hσq]
    have hcongr : ∑ K ∈ sK, (1 - (q : ℝ)) ^ #(BK K) =
        ∑ _K ∈ sK, (1 - (q : ℝ)) ^ (k'.choose 2) :=
      Finset.sum_congr rfl fun K hK ↦ by
        rw [card_cliqueSym2, (Finset.mem_powersetCard.mp hK).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hW_card]
  have hμ_ge_8n : 8 * (n : ℝ) ≤ μ := by
    have hch_lo := div_pow_le_choose (show k' ≤ m₀ by omega)
    have hm_div_k : Real.exp (L - 12 * Real.log L) ≤ (m₀ : ℝ) / (k' : ℝ) := by
      rw [le_div_iff₀ hk'_pos_r]
      calc Real.exp (L - 12 * Real.log L) * (k' : ℝ)
          ≤ Real.exp (L - 12 * Real.log L) * Real.exp (6 * Real.log L) :=
            mul_le_mul_of_nonneg_left hk'_hi_exp (by positivity)
        _ = Real.exp (L - 6 * Real.log L) := by rw [← Real.exp_add]; ring_nf
        _ ≤ (m₀ : ℝ) := hm₀_lo_exp
    have hpow_mk : Real.exp ((k' : ℝ) * (L - 12 * Real.log L)) ≤
        ((m₀ : ℝ) / (k' : ℝ)) ^ k' := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hm_div_k k'
    have h1q_pow : Real.exp (-(k' : ℝ) * ((1 - δ) * L)) ≤ (1 - (q : ℝ)) ^ (k'.choose 2) := by
      rw [h1q_exp, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hch2 : (k'.choose 2 : ℝ) ≤ (k' : ℝ) ^ 2 / 2 := by
        rw [Nat.cast_choose_two]
        have hm := mul_le_mul_of_nonneg_left (show (k' : ℝ) - 1 ≤ (k' : ℝ) by linarith) hk'_pos_r.le
        have hsq : (k' : ℝ) * (k' : ℝ) = (k' : ℝ) ^ 2 := (sq _).symm
        linarith
      have hmul : (k'.choose 2 : ℝ) * b ≤ (k' : ℝ) * (b * (k' : ℝ) / 2) := by
        have hm := mul_le_mul_of_nonneg_right hch2 hb_pos.le
        have hr : ((k' : ℝ) ^ 2 / 2) * b = (k' : ℝ) * (b * (k' : ℝ) / 2) := by ring
        linarith
      have hmul2 : (k' : ℝ) * (b * (k' : ℝ) / 2) ≤ (k' : ℝ) * ((1 - δ) * L) :=
        mul_le_mul_of_nonneg_left hbk_le hk'_pos_r.le
      linarith
    have hprod_lo : Real.exp ((k' : ℝ) * (δ * L - 12 * Real.log L)) ≤ μ := by
      rw [hμ_val]
      calc Real.exp ((k' : ℝ) * (δ * L - 12 * Real.log L))
          = Real.exp ((k' : ℝ) * (L - 12 * Real.log L)) *
              Real.exp (-(k' : ℝ) * ((1 - δ) * L)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ ((m₀ : ℝ) / (k' : ℝ)) ^ k' * (1 - (q : ℝ)) ^ (k'.choose 2) :=
            mul_le_mul hpow_mk h1q_pow (by positivity) (by positivity)
        _ ≤ (m₀.choose k' : ℝ) * (1 - (q : ℝ)) ^ (k'.choose 2) :=
            mul_le_mul_of_nonneg_right hch_lo (pow_nonneg h1q_nn _)
    have hexp_big : 8 * (n : ℝ) ≤ Real.exp ((k' : ℝ) * (δ * L - 12 * Real.log L)) := by
      have h1 : 2 * L ≤ (k' : ℝ) * (δ * L - 12 * Real.log L) := by
        have hdL : (δ / 2) * L ≤ δ * L - 12 * Real.log L := by linarith
        have hk_ge : 4 / δ ≤ (k' : ℝ) := by
          have : 0 < 4 / δ := by positivity
          have heq_δ : 4 / δ + 4 / δ = 8 / δ := by ring
          linarith
        calc 2 * L = (4 / δ) * ((δ / 2) * L) := by
              rw [show (4 / δ) * ((δ / 2) * L) = 2 * (δ / δ) * L by ring, div_self hδ_pos.ne']
              ring
          _ ≤ (k' : ℝ) * (δ * L - 12 * Real.log L) :=
              mul_le_mul hk_ge hdL (by positivity) hk'_pos_r.le
      have h8n : 8 * (n : ℝ) ≤ Real.exp (2 * L) := by
        rw [show 2 * L = L + L by ring, Real.exp_add, hexpL]
        have : (8 : ℝ) ≤ n := by exact_mod_cast (by omega : 8 ≤ n)
        exact mul_le_mul_of_nonneg_right this hn_pos.le
      exact h8n.trans (Real.exp_le_exp.mpr h1)
    exact hexp_big.trans hprod_lo
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge_8n
  obtain ⟨A, hA_def⟩ : ∃ x : ℝ, x = 2 * (k' : ℝ) ^ 2 / (m₀ : ℝ) := ⟨_, rfl⟩
  have hA_pos : 0 < A := by rw [hA_def]; positivity
  have hA_exp : A ≤ Real.exp (19 * Real.log L - L) := by
    rw [hA_def, div_le_iff₀ hm₀_pos_r]
    have h2k2 : 2 * (k' : ℝ) ^ 2 ≤ Real.exp (13 * Real.log L) := by
      have h2L : (2 : ℝ) ≤ Real.exp (Real.log L) := by rw [Real.exp_log hL_pos]; linarith
      calc 2 * (k' : ℝ) ^ 2
          ≤ Real.exp (Real.log L) * (Real.exp (6 * Real.log L)) ^ 2 :=
            mul_le_mul h2L (pow_le_pow_left₀ hk'_pos_r.le hk'_hi_exp 2) (by positivity)
              (by positivity)
        _ = Real.exp (13 * Real.log L) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hrhs : Real.exp (13 * Real.log L) =
        Real.exp (19 * Real.log L - L) * Real.exp (L - 6 * Real.log L) := by
      rw [← Real.exp_add]; congr 1; ring
    exact h2k2.trans (hrhs.trans_le (mul_le_mul_of_nonneg_left hm₀_lo_exp (by positivity)))
  have hΔ_le : Δ ≤ μ ^ 2 / (8 * (n : ℝ)) := by
    rw [hΔ_def, ProbabilityTheory.jansonDelta_eq_sum_pow (σ q) hBK_u0, hσq]
    have hrow : ∀ K₁ ∈ sK,
        (∑ K₂ ∈ sK, if K₂ ≠ K₁ ∧ ¬ Disjoint (BK K₁) (BK K₂)
          then (1 - (q : ℝ)) ^ #(BK K₁ ∪ BK K₂) else 0) ≤
        (1 - (q : ℝ)) ^ (k'.choose 2) * (μ / (8 * (n : ℝ))) := by
      intro K₁ hK₁
      have hK₁_c : #K₁ = k' := (Finset.mem_powersetCard.mp hK₁).2
      let active := sK.filter fun K₂ ↦ K₂ ≠ K₁ ∧ ¬ Disjoint (BK K₁) (BK K₂)
      have hsum_act : (∑ K₂ ∈ sK, if K₂ ≠ K₁ ∧ ¬ Disjoint (BK K₁) (BK K₂)
          then (1 - (q : ℝ)) ^ #(BK K₁ ∪ BK K₂) else 0) =
          ∑ K₂ ∈ active, (1 - (q : ℝ)) ^ #(BK K₁ ∪ BK K₂) :=
        (Finset.sum_filter _ _).symm
      rw [hsum_act]
      have hmaps_ℓ : ∀ K₂ ∈ active, #(K₁ ∩ K₂) ∈ Finset.Icc 2 (k' - 1) := by
        intro K₂ hK₂
        obtain ⟨hK₂s, hne, hnd⟩ := Finset.mem_filter.mp hK₂
        have hK₂_c : #K₂ = k' := (Finset.mem_powersetCard.mp hK₂s).2
        have h2 : 2 ≤ #(K₁ ∩ K₂) := by
          by_contra! hlt2
          apply hnd
          rw [Finset.disjoint_iff_inter_eq_empty, cliqueSym2_inter, ← Finset.card_eq_zero,
            card_cliqueSym2]
          have : #(K₁ ∩ K₂) ≤ 1 := by omega
          interval_cases #(K₁ ∩ K₂) <;> decide
        have hlt_k : #(K₁ ∩ K₂) ≤ k' - 1 := by
          have hle_k : #(K₁ ∩ K₂) ≤ k' :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq hK₁_c
          rcases hle_k.eq_or_lt with heq | hlt
          · exfalso; apply hne
            have hsub1 : K₁ ⊆ K₁ ∩ K₂ → K₁ = K₂ := fun hs ↦
              Finset.eq_of_subset_of_card_le (hs.trans Finset.inter_subset_right)
                (by rw [hK₁_c, hK₂_c])
            exact (hsub1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hK₁_c, heq])).symm.subset).symm
          · omega
        exact Finset.mem_Icc.mpr ⟨h2, hlt_k⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_ℓ]
      have hfib_le : ∀ ℓ ∈ Finset.Icc 2 (k' - 1),
          (∑ K₂ ∈ active.filter (fun K₂ ↦ #(K₁ ∩ K₂) = ℓ),
            (1 - (q : ℝ)) ^ #(BK K₁ ∪ BK K₂)) ≤
          (1 - (q : ℝ)) ^ (k'.choose 2) * μ * Real.exp (-9 * L / 8) := by
        intro ℓ hℓ_mem
        obtain ⟨hℓ2, hℓ_hi⟩ := Finset.mem_Icc.mp hℓ_mem
        have hℓ_le_k : ℓ ≤ k' := by omega
        have hunion_c : ∀ K₂ ∈ active.filter (fun K₂ ↦ #(K₁ ∩ K₂) = ℓ),
            #(BK K₁ ∪ BK K₂) = 2 * k'.choose 2 - ℓ.choose 2 := by
          intro K₂ hK₂
          obtain ⟨hK₂a, hK₂i⟩ := Finset.mem_filter.mp hK₂
          have hK₂s := (Finset.mem_filter.mp hK₂a).1
          have hK₂_c : #K₂ = k' := (Finset.mem_powersetCard.mp hK₂s).2
          have hci := Finset.card_union_add_card_inter (BK K₁) (BK K₂)
          rw [cliqueSym2_inter, card_cliqueSym2, card_cliqueSym2, card_cliqueSym2,
            hK₁_c, hK₂_c, hK₂i] at hci
          omega
        rw [Finset.sum_congr rfl fun K₂ hK₂ ↦ by rw [hunion_c K₂ hK₂], Finset.sum_const,
          nsmul_eq_mul]
        have hsub_f : active.filter (fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) ⊆
            sK.filter (fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hcard_f : #(active.filter fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) ≤
            k'.choose ℓ * (m₀ - k').choose (k' - ℓ) :=
          (Finset.card_le_card hsub_f).trans_eq (by
            simpa [sK, hW_card] using card_inter_powersetCard_eq hK₁ hℓ_le_k)
        have hchoose_A : ((k'.choose ℓ * (m₀ - k').choose (k' - ℓ) : ℕ) : ℝ) ≤
            (m₀.choose k' : ℝ) * A ^ ℓ := by
          have h1 := choose_sub_mul_pow_le hℓ_le_k (show k' ≤ m₀ by omega)
          have h2 := two_mul_choose_le_pow (k := k') hℓ2
          have hm_sub : (m₀ : ℝ) / 2 ≤ ((m₀ - k' : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            have : 2 * (k' : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast h2k_le_m₀
            linarith
          have h1r : ((m₀ - k').choose (k' - ℓ) : ℝ) * ((m₀ : ℝ) / 2) ^ ℓ ≤
              (m₀.choose k' : ℝ) * (k' : ℝ) ^ ℓ := by
            calc ((m₀ - k').choose (k' - ℓ) : ℝ) * ((m₀ : ℝ) / 2) ^ ℓ
                ≤ ((m₀ - k').choose (k' - ℓ) : ℝ) * (((m₀ - k' : ℕ) : ℝ)) ^ ℓ :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_sub ℓ)
                    (by positivity)
              _ ≤ (m₀.choose k' : ℝ) * (k' : ℝ) ^ ℓ := by exact_mod_cast h1
          have h2r : (k'.choose ℓ : ℝ) ≤ (k' : ℝ) ^ ℓ := by
            have : 2 * (k'.choose ℓ : ℝ) ≤ (k' : ℝ) ^ ℓ := by exact_mod_cast h2
            linarith [Nat.cast_nonneg (α := ℝ) (k'.choose ℓ)]
          rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos zero_lt_two ℓ)] at h1r
          rw [hA_def, div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hm₀_pos_r ℓ)]
          push_cast
          calc (k'.choose ℓ : ℝ) * ((m₀ - k').choose (k' - ℓ) : ℝ) * (m₀ : ℝ) ^ ℓ
              = (k'.choose ℓ : ℝ) * (((m₀ - k').choose (k' - ℓ) : ℝ) * (m₀ : ℝ) ^ ℓ) := by ring
            _ ≤ (k' : ℝ) ^ ℓ * ((m₀.choose k' : ℝ) * (k' : ℝ) ^ ℓ * 2 ^ ℓ) :=
                mul_le_mul h2r h1r (by positivity) (pow_nonneg (Nat.cast_nonneg k') ℓ)
            _ = (m₀.choose k' : ℝ) * (2 * (k' : ℝ) ^ 2) ^ ℓ := by
                rw [mul_pow, ← pow_mul, show 2 * ℓ = ℓ + ℓ by ring, pow_add]
                ring
        have hpow_split : (1 - (q : ℝ)) ^ (2 * k'.choose 2 - ℓ.choose 2) =
            (1 - (q : ℝ)) ^ (k'.choose 2) * (1 - (q : ℝ)) ^ (k'.choose 2) *
              Real.exp (b * (ℓ.choose 2 : ℝ)) := by
          have hle_ch : ℓ.choose 2 ≤ 2 * k'.choose 2 :=
            (Nat.choose_le_choose 2 hℓ_le_k).trans (by omega)
          rw [h1q_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [Nat.cast_sub hle_ch, Nat.cast_mul, Nat.cast_ofNat]
          ring
        have hterm_A : ((#(active.filter fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) : ℝ)) *
            (1 - (q : ℝ)) ^ (2 * k'.choose 2 - ℓ.choose 2) ≤
            (1 - (q : ℝ)) ^ (k'.choose 2) * μ *
              (A * Real.exp (b * ((ℓ : ℝ) - 1) / 2)) ^ ℓ := by
          have hexp_ℓ : Real.exp (b * (ℓ.choose 2 : ℝ)) =
              (Real.exp (b * ((ℓ : ℝ) - 1) / 2)) ^ ℓ := by
            rw [← Real.exp_nat_mul, Nat.cast_choose_two]
            congr 1; ring
          rw [hpow_split, hμ_val, hexp_ℓ]
          have hc_le : ((#(active.filter fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) : ℝ)) ≤
              (m₀.choose k' : ℝ) * A ^ ℓ :=
            (Nat.cast_le.mpr hcard_f).trans hchoose_A
          calc ((#(active.filter fun K₂ ↦ #(K₁ ∩ K₂) = ℓ) : ℝ)) *
                ((1 - (q : ℝ)) ^ k'.choose 2 * (1 - (q : ℝ)) ^ k'.choose 2 *
                  Real.exp (b * ((ℓ : ℝ) - 1) / 2) ^ ℓ)
              ≤ ((m₀.choose k' : ℝ) * A ^ ℓ) *
                  ((1 - (q : ℝ)) ^ k'.choose 2 * (1 - (q : ℝ)) ^ k'.choose 2 *
                    Real.exp (b * ((ℓ : ℝ) - 1) / 2) ^ ℓ) :=
                mul_le_mul_of_nonneg_right hc_le
                  (mul_nonneg (mul_nonneg (pow_nonneg h1q_nn _) (pow_nonneg h1q_nn _))
                    (by positivity))
            _ = (1 - (q : ℝ)) ^ k'.choose 2 *
                  ((m₀.choose k' : ℝ) * (1 - (q : ℝ)) ^ k'.choose 2) *
                  (A * Real.exp (b * ((ℓ : ℝ) - 1) / 2)) ^ ℓ := by
                rw [mul_pow]; ring
        have hR_bound : (A * Real.exp (b * ((ℓ : ℝ) - 1) / 2)) ^ ℓ ≤
            Real.exp (-9 * L / 8) := by
          by_cases hℓ_eq2 : ℓ = 2
          · subst hℓ_eq2
            have hbase : A * Real.exp (b * ((2 : ℝ) - 1) / 2) ≤ Real.exp (-3 * L / 4) := by
              calc A * Real.exp (b * ((2 : ℝ) - 1) / 2)
                  ≤ Real.exp (19 * Real.log L - L) * Real.exp (B₀ / 2) :=
                    mul_le_mul hA_exp (Real.exp_le_exp.mpr (by linarith)) (by positivity)
                      (by positivity)
                _ = Real.exp (19 * Real.log L - L + B₀ / 2) := (Real.exp_add _ _).symm
                _ ≤ Real.exp (-3 * L / 4) := Real.exp_le_exp.mpr (by linarith)
            calc (A * Real.exp (b * ((2 : ℝ) - 1) / 2)) ^ 2
                ≤ (Real.exp (-3 * L / 4)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hbase 2
              _ = Real.exp (-6 * L / 4) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              _ ≤ Real.exp (-9 * L / 8) := Real.exp_le_exp.mpr (by linarith)
          · have hℓ3 : 3 ≤ ℓ := by omega
            by_cases hℓ_half : 2 * ℓ ≤ k'
            · have hb_half : b * ((ℓ : ℝ) - 1) / 2 ≤ L / 2 := by
                have h2ℓr : 2 * ((ℓ : ℝ) - 1) ≤ (k' : ℝ) := by
                  have : 2 * (ℓ : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hℓ_half
                  linarith
                have hmul_b := mul_le_mul_of_nonneg_left h2ℓr hb_pos.le
                have hbk_L : b * (k' : ℝ) / 2 ≤ L := by
                  have : (1 - δ) * L = L - δ * L := by ring
                  linarith
                linarith
              have hbase : A * Real.exp (b * ((ℓ : ℝ) - 1) / 2) ≤ Real.exp (-3 * L / 8) := by
                calc A * Real.exp (b * ((ℓ : ℝ) - 1) / 2)
                    ≤ Real.exp (19 * Real.log L - L) * Real.exp (L / 2) :=
                      mul_le_mul hA_exp (Real.exp_le_exp.mpr hb_half) (by positivity)
                        (by positivity)
                  _ = Real.exp (19 * Real.log L - L / 2) := by
                      rw [← Real.exp_add]; congr 1; ring
                  _ ≤ Real.exp (-3 * L / 8) := Real.exp_le_exp.mpr (by linarith)
              calc (A * Real.exp (b * ((ℓ : ℝ) - 1) / 2)) ^ ℓ
                  ≤ (Real.exp (-3 * L / 8)) ^ ℓ :=
                    pow_le_pow_left₀ (by positivity) hbase ℓ
                _ = Real.exp ((ℓ : ℝ) * (-3 * L / 8)) := (Real.exp_nat_mul _ ℓ).symm
                _ ≤ Real.exp (-9 * L / 8) := Real.exp_le_exp.mpr (by
                    have h3ℓ : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
                    have hm := mul_le_mul_of_nonneg_right h3ℓ (show 0 ≤ 3 * L / 8 by positivity)
                    linarith)
            · have hℓ_gt_k : (k' : ℝ) / 2 < (ℓ : ℝ) := by
                have : k' < 2 * ℓ := by omega
                have hr : (k' : ℝ) < 2 * (ℓ : ℝ) := by exact_mod_cast this
                linarith
              have hb_full : b * ((ℓ : ℝ) - 1) / 2 ≤ (1 - δ) * L := by
                have hℓk_r : (ℓ : ℝ) - 1 ≤ (k' : ℝ) := by
                  have hr : (ℓ : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hℓ_le_k
                  linarith
                have hm := mul_le_mul_of_nonneg_left hℓk_r hb_pos.le
                have : b * ((ℓ : ℝ) - 1) / 2 ≤ b * (k' : ℝ) / 2 := by linarith
                exact this.trans hbk_le
              have hbase : A * Real.exp (b * ((ℓ : ℝ) - 1) / 2) ≤
                  Real.exp (-(δ / 2) * L) := by
                calc A * Real.exp (b * ((ℓ : ℝ) - 1) / 2)
                    ≤ Real.exp (19 * Real.log L - L) * Real.exp ((1 - δ) * L) :=
                      mul_le_mul hA_exp (Real.exp_le_exp.mpr hb_full) (by positivity)
                        (by positivity)
                  _ = Real.exp (19 * Real.log L - δ * L) := by
                      rw [← Real.exp_add]; congr 1; ring
                  _ ≤ Real.exp (-(δ / 2) * L) := Real.exp_le_exp.mpr (by linarith)
              have hℓ_big : 4 / δ ≤ (ℓ : ℝ) := by
                have : 8 / δ = 2 * (4 / δ) := by ring
                linarith
              calc (A * Real.exp (b * ((ℓ : ℝ) - 1) / 2)) ^ ℓ
                  ≤ (Real.exp (-(δ / 2) * L)) ^ ℓ :=
                    pow_le_pow_left₀ (by positivity) hbase ℓ
                _ = Real.exp ((ℓ : ℝ) * (-(δ / 2) * L)) := (Real.exp_nat_mul _ ℓ).symm
                _ ≤ Real.exp (-2 * L) := Real.exp_le_exp.mpr (by
                    have hprod : 2 * L ≤ (ℓ : ℝ) * ((δ / 2) * L) := by
                      calc 2 * L = (4 / δ) * ((δ / 2) * L) := by
                            rw [show (4 / δ) * ((δ / 2) * L) = 2 * (δ / δ) * L by ring,
                              div_self hδ_pos.ne']
                            ring
                        _ ≤ (ℓ : ℝ) * ((δ / 2) * L) :=
                            mul_le_mul_of_nonneg_right hℓ_big (by positivity)
                    linarith)
                _ ≤ Real.exp (-9 * L / 8) := Real.exp_le_exp.mpr (by linarith)
        exact hterm_A.trans (mul_le_mul_of_nonneg_left hR_bound (mul_nonneg (pow_nonneg h1q_nn _)
          hμ_pos.le))
      calc (∑ ℓ ∈ Finset.Icc 2 (k' - 1),
            ∑ K₂ ∈ active.filter (fun K₂ ↦ #(K₁ ∩ K₂) = ℓ),
              (1 - (q : ℝ)) ^ #(BK K₁ ∪ BK K₂))
          ≤ ∑ _ℓ ∈ Finset.Icc 2 (k' - 1),
              (1 - (q : ℝ)) ^ (k'.choose 2) * μ * Real.exp (-9 * L / 8) :=
            Finset.sum_le_sum hfib_le
        _ = (#(Finset.Icc 2 (k' - 1)) : ℝ) *
              ((1 - (q : ℝ)) ^ (k'.choose 2) * μ * Real.exp (-9 * L / 8)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 - (q : ℝ)) ^ (k'.choose 2) * (μ / (8 * (n : ℝ))) := by
            have hcard_Icc : (#(Finset.Icc 2 (k' - 1)) : ℝ) ≤ (k' : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : k' - 1 + 1 - 2 ≤ k')
            have hk_exp : (k' : ℝ) * Real.exp (-9 * L / 8) ≤ 1 / (8 * (n : ℝ)) := by
              have h8 : (8 : ℝ) ≤ Real.exp (3 : ℝ) := by
                have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                calc (8 : ℝ) = 2 ^ 3 := by norm_num
                  _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two h1 3
                  _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
              calc (k' : ℝ) * Real.exp (-9 * L / 8)
                  ≤ Real.exp (6 * Real.log L) * Real.exp (-9 * L / 8) :=
                    mul_le_mul_of_nonneg_right hk'_hi_exp (by positivity)
                _ = Real.exp (6 * Real.log L - 9 * L / 8) := by
                    rw [← Real.exp_add]; congr 1; ring
                _ ≤ Real.exp (-L - 3) := Real.exp_le_exp.mpr (by linarith)
                _ = (Real.exp L * Real.exp 3)⁻¹ := by
                    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
                _ ≤ (8 * (n : ℝ))⁻¹ := by
                    rw [hexpL, inv_le_inv₀ (by positivity) (by positivity), mul_comm (n : ℝ)]
                    exact mul_le_mul_of_nonneg_right h8 hn_pos.le
                _ = 1 / (8 * (n : ℝ)) := (one_div _).symm
            calc (#(Finset.Icc 2 (k' - 1)) : ℝ) *
                  ((1 - (q : ℝ)) ^ k'.choose 2 * μ * Real.exp (-9 * L / 8))
                = ((1 - (q : ℝ)) ^ k'.choose 2 * μ) *
                    ((#(Finset.Icc 2 (k' - 1)) : ℝ) * Real.exp (-9 * L / 8)) := by ring
              _ ≤ ((1 - (q : ℝ)) ^ k'.choose 2 * μ) * ((k' : ℝ) * Real.exp (-9 * L / 8)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hcard_Icc (by positivity))
                    (mul_nonneg (pow_nonneg h1q_nn _) hμ_pos.le)
              _ ≤ ((1 - (q : ℝ)) ^ k'.choose 2 * μ) * (1 / (8 * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left hk_exp (mul_nonneg (pow_nonneg h1q_nn _) hμ_pos.le)
              _ = (1 - (q : ℝ)) ^ k'.choose 2 * (μ / (8 * (n : ℝ))) := by ring
    refine (Finset.sum_le_sum
      (g := fun _ ↦ (1 - (q : ℝ)) ^ k'.choose 2 * (μ / (8 * (n : ℝ))))
      fun K₁ hK₁ ↦ ?_).trans ?_
    · refine (le_of_eq ?_).trans (hrow K₁ hK₁)
      exact Finset.sum_congr rfl fun K₂ _ ↦ by split_ifs <;> rfl
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hW_card, hμ_val]
      exact le_of_eq (by ring)
  have hΔ_nn : 0 ≤ Δ := hΔ_def ▸ ProbabilityTheory.jansonDelta_nonneg u0 (σ q) sK BK
  have hden_le : 2 * (μ + Δ) ≤ μ ^ 2 / (2 * (n : ℝ)) := by
    have hμ_sq : μ ≤ μ ^ 2 / (8 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity), sq]
      exact mul_le_mul_of_nonneg_left hμ_ge_8n hμ_pos.le
    have hdiv4 : μ ^ 2 / (2 * (n : ℝ)) = 4 * (μ ^ 2 / (8 * (n : ℝ))) := by ring
    linarith
  have hden_pos : 0 < 2 * (μ + Δ) := by positivity
  rw [neg_div, neg_le_iff_add_nonneg]
  have hdiv_ge : 2 * (n : ℝ) ≤ μ ^ 2 / (2 * (μ + Δ)) := by
    rw [le_div_iff₀ hden_pos]
    have := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp hden_le
    linarith
  linarith

/-- **Uniform dense and moderately dense chromatic upper-tail bound**: for any `c₀ ∈ (0, 1)` and
`ε ∈ (0, 1/2)`, there exists `N₁` such that for all `n ≥ N₁` and all `q : unitInterval` with
`(Real.log n)⁻¹ ^ 4 ≤ q ≤ 1 - c₀`, the `G(Fin n, q)`-probability that `G.chromaticNumber` exceeds
`(1 + ε) * (n * (-log (1 - q)) / (2 * log (n * q)))` is at most `1 / n`. -/
theorem exists_dense_binomialRandom_chromaticNumber_upper_tail {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ q : unitInterval,
      (Real.log (n : ℝ))⁻¹ ^ 4 ≤ (q : ℝ) →
      (q : ℝ) ≤ 1 - c₀ →
      (G(Fin n, q)).real
        {G : _root_.SimpleGraph (Fin n) |
          (1 + ε) * ((n : ℝ) * (-Real.log (1 - (q : ℝ))) /
            (2 * Real.log ((n : ℝ) * (q : ℝ)))) < (G.chromaticNumber.toNat : ℝ)} ≤
        1 / (n : ℝ) := by
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = ε / 8 := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hδ_lt : δ < 1 / 16 := by rw [hδ_def]; linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  obtain ⟨B₀, hB₀_def⟩ : ∃ x : ℝ, x = -Real.log c₀ := ⟨_, rfl⟩
  have hB₀_pos : 0 < B₀ := by rw [hB₀_def]; exact neg_pos.mpr (Real.log_neg hc₀ hc₁)
  have hL_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
    have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL_top
    exact hbase.congr fun _ ↦ by simp
  obtain ⟨L_thresh, hLt1, hLt2, hLt3, hLt4⟩ : ∃ T : ℝ,
      200 ≤ T ∧ 40 * B₀ / δ + 20 ≤ T ∧ 4 / δ + 20 ≤ T ∧
        4 * Real.log (4 / δ) + 4 * B₀ + 40 ≤ T :=
    ⟨max 200 (max (40 * B₀ / δ + 20) (max (4 / δ + 20) (4 * Real.log (4 / δ) + 4 * B₀ + 40))),
      le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have h_ev : ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧ L_thresh ≤ Real.log (n : ℝ) ∧
        Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < δ / 64 := by
    filter_upwards [eventually_ge_atTop 16, hL_top.eventually_ge_atTop L_thresh,
      hlogL_div.eventually (Iio_mem_nhds (by positivity : 0 < δ / 64))] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev
  refine ⟨N₁, fun n hn q hq_lo hq_hi ↦ ?_⟩
  obtain ⟨hn16, hL_ge, hlogL_lt⟩ := hN₁ n hn
  obtain ⟨L, hL_def⟩ : ∃ x : ℝ, x = Real.log (n : ℝ) := ⟨_, rfl⟩
  rw [← hL_def] at hL_ge hlogL_lt hq_lo
  have hL_200 : 200 ≤ L := hLt1.trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL_Bδ : 40 * B₀ / δ + 20 ≤ L := hLt2.trans hL_ge
  have hL_invδ : 4 / δ + 20 ≤ L := hLt3.trans hL_ge
  have hL_logδ : 4 * Real.log (4 / δ) + 4 * B₀ + 40 ≤ L := hLt4.trans hL_ge
  have hL_B₀ : 4 * B₀ + 40 ≤ L := by
    have hlog_pos : 0 < Real.log (4 / δ) :=
      Real.log_pos (by rw [one_lt_div hδ_pos]; linarith)
    linarith
  have hlogL_le_δ : Real.log L ≤ (δ / 64) * L := by
    have := (div_lt_iff₀ hL_pos).mp hlogL_lt; linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_small : Real.log L ≤ L / 1024 :=
    hlogL_le_δ.trans (by
      calc (δ / 64) * L ≤ ((1 / 16 : ℝ) / 64) * L :=
            mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
        _ = L / 1024 := by ring)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexpL : Real.exp L = (n : ℝ) := by rw [hL_def]; exact Real.exp_log hn_pos
  have hq_pos : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq_lo
  have h1q_ge : c₀ ≤ 1 - (q : ℝ) := by linarith
  have h1q_pos : 0 < 1 - (q : ℝ) := hc₀.trans_le h1q_ge
  obtain ⟨b, hb_def⟩ : ∃ x : ℝ, x = -Real.log (1 - (q : ℝ)) := ⟨_, rfl⟩
  have h1q_exp : 1 - (q : ℝ) = Real.exp (-b) := by
    rw [hb_def, neg_neg, Real.exp_log h1q_pos]
  have hb_ge_q : (q : ℝ) ≤ b := by
    rw [hb_def]; have h := Real.log_le_sub_one_of_pos h1q_pos; linarith
  have hb_lo : L⁻¹ ^ 4 ≤ b := hq_lo.trans hb_ge_q
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_lo
  have hb_hi : b ≤ B₀ := by
    rw [hb_def, hB₀_def]; exact neg_le_neg (Real.log_le_log hc₀ h1q_ge)
  obtain ⟨d, hd_def⟩ : ∃ x : ℝ, x = (n : ℝ) * (q : ℝ) := ⟨_, rfl⟩
  rw [← hb_def, ← hd_def]
  have hd_le_n : d ≤ (n : ℝ) := by
    rw [hd_def]; exact mul_le_of_le_one_right hn_pos.le (unitInterval.le_one q)
  have hd_ge : (n : ℝ) * L⁻¹ ^ 4 ≤ d := by
    rw [hd_def]; exact mul_le_mul_of_nonneg_left hq_lo hn_pos.le
  have hd_pos : 0 < d := by rw [hd_def]; exact mul_pos hn_pos hq_pos
  have hlogd_hi : Real.log d ≤ L := by rw [hL_def]; exact Real.log_le_log hd_pos hd_le_n
  have hlogd_lo : L - 4 * Real.log L ≤ Real.log d := by
    have h1 : Real.log ((n : ℝ) * L⁻¹ ^ 4) = L - 4 * Real.log L := by
      rw [Real.log_mul hn_pos.ne' (by positivity), Real.log_pow, Real.log_inv, ← hL_def]
      ring
    rw [← h1]
    exact Real.log_le_log (by positivity) hd_ge
  have hlogd_half : L / 2 ≤ Real.log d := by linarith
  have hlogd_pos : 0 < Real.log d := by linarith
  obtain ⟨k_real, hk_real_def⟩ : ∃ x : ℝ, x = (1 - δ) * (2 * Real.log d / b) := ⟨_, rfl⟩
  obtain ⟨k', hk'_def⟩ : ∃ x : ℕ, x = ⌊k_real⌋₊ := ⟨_, rfl⟩
  have hk_real_lo : L / (2 * B₀) ≤ k_real := by
    rw [hk_real_def]
    have h1 : 1 / 2 ≤ 1 - δ := by linarith
    have h2 : L / B₀ ≤ 2 * Real.log d / b := by
      rw [div_le_div_iff₀ hB₀_pos hb_pos]
      exact mul_le_mul (by linarith) hb_hi hb_pos.le (by positivity)
    calc L / (2 * B₀) = (1 / 2) * (L / B₀) := by ring
      _ ≤ (1 - δ) * (2 * Real.log d / b) := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hk_real_20 : 20 / δ ≤ k_real := by
    have : 20 / δ ≤ L / (2 * B₀) := by
      rw [div_le_div_iff₀ hδ_pos (by positivity)]
      have := (div_le_iff₀ hδ_pos).mp (show 40 * B₀ / δ ≤ L by linarith)
      linarith
    exact this.trans hk_real_lo
  have hk_real_pos : 0 ≤ k_real := by rw [hk_real_def]; positivity
  have hk'_le_real : (k' : ℝ) ≤ k_real := hk'_def ▸ Nat.floor_le hk_real_pos
  have hk'_gt_sub : k_real - 1 < (k' : ℝ) := by
    have h := hk'_def ▸ Nat.lt_floor_add_one k_real; linarith
  have hk_ge_8δ : 8 / δ + 1 ≤ (k' : ℝ) := by
    have hk_8 : 8 / δ + 2 ≤ k_real := by
      have : (2 : ℝ) ≤ 12 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      have hsum_δ : 8 / δ + 12 / δ = 20 / δ := by ring
      linarith
    linarith
  have hk'_1 : 1 ≤ k' := by
    have : (1 : ℝ) < (k' : ℝ) := by
      have : 0 < 8 / δ := by positivity
      linarith
    exact_mod_cast this.le
  have hk'_pos_r : (0 : ℝ) < k' := Nat.cast_pos.mpr hk'_1
  have hbk_le : b * (k' : ℝ) / 2 ≤ (1 - δ) * L := by
    have h1 : b * (k' : ℝ) / 2 ≤ (1 - δ) * Real.log d := by
      have hm := mul_le_mul_of_nonneg_left hk'_le_real hb_pos.le
      have : b * k_real = (1 - δ) * (2 * Real.log d) := by
        rw [hk_real_def]; field_simp [hb_pos.ne']
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hlogd_hi h1δ_pos.le)
  have hk'_hi_exp : (k' : ℝ) ≤ Real.exp (6 * Real.log L) := by
    have hk_pow : (k' : ℝ) ≤ 2 * L ^ 5 := by
      have h1 : k_real ≤ 2 * L / L⁻¹ ^ 4 := by
        rw [hk_real_def, show (1 - δ) * (2 * Real.log d / b) =
          ((1 - δ) * (2 * Real.log d)) / b by ring]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hb_lo
        calc (1 - δ) * (2 * Real.log d) ≤ 1 * (2 * L) :=
              mul_le_mul (by linarith) (by linarith) (by positivity) zero_le_one
          _ = 2 * L := one_mul _
      have h2 : 2 * L / L⁻¹ ^ 4 = 2 * L ^ 5 := by field_simp [hL_pos.ne']
      exact hk'_le_real.trans (h1.trans_eq h2)
    have hexp_2L5 : 2 * L ^ 5 ≤ Real.exp (6 * Real.log L) := by
      have hlog2 : (2 : ℝ) ≤ L := by linarith
      calc 2 * L ^ 5 ≤ L * L ^ 5 := mul_le_mul_of_nonneg_right hlog2 (by positivity)
        _ = Real.exp (Real.log L) ^ 6 := by rw [Real.exp_log hL_pos]; ring
        _ = Real.exp (6 * Real.log L) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    exact hk_pow.trans hexp_2L5
  obtain ⟨m_real, hm_real_def⟩ : ∃ x : ℝ, x = (δ / 2) * ((n : ℝ) * b / Real.log d) := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀_def⟩ : ∃ x : ℕ, x = ⌊m_real⌋₊ := ⟨_, rfl⟩
  have hm_real_nn : 0 ≤ m_real := by rw [hm_real_def]; positivity
  have hm_real_exp : Real.exp (L - 6 * Real.log L) ≤ m_real / 2 := by
    have h1 : (δ / 4) * ((n : ℝ) * L⁻¹ ^ 4 / L) ≤ m_real / 2 := by
      have hm2 : m_real / 2 = (δ / 4) * ((n : ℝ) * b / Real.log d) := by
        rw [hm_real_def]; ring
      rw [hm2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb_lo hn_pos.le)
        hlogd_pos hlogd_hi
    have h2 : Real.exp (L - 6 * Real.log L) ≤ (δ / 4) * ((n : ℝ) * L⁻¹ ^ 4 / L) := by
      have hd4 : 1 ≤ (δ / 4) * L := by
        have := (div_le_iff₀ hδ_pos).mp (show 4 / δ ≤ L by linarith); linarith
      have hid : Real.exp (L - 6 * Real.log L) = (n : ℝ) * L⁻¹ ^ 4 / L ^ 2 := by
        have hexp6 : Real.exp (6 * Real.log L) = L ^ 6 := by
          rw [show (6 : ℝ) * Real.log L = (6 : ℕ) * Real.log L by norm_num,
            Real.exp_nat_mul, Real.exp_log hL_pos]
        rw [Real.exp_sub, hexpL, hexp6]
        field_simp [hL_pos.ne']
      rw [hid]
      calc (n : ℝ) * L⁻¹ ^ 4 / L ^ 2
          = ((n : ℝ) * L⁻¹ ^ 4 / L ^ 2) * 1 := (mul_one _).symm
        _ ≤ ((n : ℝ) * L⁻¹ ^ 4 / L ^ 2) * ((δ / 4) * L) :=
            mul_le_mul_of_nonneg_left hd4 (by positivity)
        _ = (δ / 4) * ((n : ℝ) * L⁻¹ ^ 4 / L) := by field_simp [hL_pos.ne']
    exact h2.trans h1
  have hlog2_le_1 : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  have hm_real_ge_4 : 4 ≤ m_real := by
    have : (2 : ℝ) ≤ Real.exp (L - 6 * Real.log L) :=
      (Real.exp_log zero_lt_two).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    linarith
  have hm₀_lo_exp : Real.exp (L - 6 * Real.log L) ≤ (m₀ : ℝ) := by
    have hfl : m_real < (m₀ : ℝ) + 1 := hm₀_def ▸ Nat.lt_floor_add_one m_real
    linarith
  have hm₀_1 : 1 ≤ m₀ := by
    rw [hm₀_def]; exact Nat.le_floor (by norm_num; linarith)
  have h2k_le_m₀ : 2 * k' ≤ m₀ := by
    have h2kr : 2 * (k' : ℝ) ≤ (m₀ : ℝ) := by
      have hlt_exp : 2 * Real.exp (6 * Real.log L) ≤ Real.exp (L - 6 * Real.log L) := by
        have h2e : 2 * Real.exp (6 * Real.log L) ≤ Real.exp (1 + 6 * Real.log L) := by
          rw [Real.exp_add]
          exact mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
        exact h2e.trans (Real.exp_le_exp.mpr (by linarith))
      exact (mul_le_mul_of_nonneg_left hk'_hi_exp zero_le_two).trans
        (hlt_exp.trans hm₀_lo_exp)
    exact_mod_cast h2kr
  have hcol_target : ((n / k' + m₀ : ℕ) : ℝ) ≤ (1 + ε) * ((n : ℝ) * b / (2 * Real.log d)) := by
    have hdiv_le : ((n / k' : ℕ) : ℝ) ≤ (n : ℝ) / (k' : ℝ) := by
      rw [le_div_iff₀ hk'_pos_r]
      exact_mod_cast Nat.div_mul_le_self n k'
    have hk'_ge_frac : (1 - ε / 4) * (2 * Real.log d / b) ≤ (k' : ℝ) := by
      have h1 : (1 - δ) * k_real ≤ k_real - 1 := by
        have h1_le : 1 / δ ≤ k_real := by
          have h19 : 0 < 19 / δ := by positivity
          have hsum20 : 1 / δ + 19 / δ = 20 / δ := by ring
          linarith
        have hm := (div_le_iff₀ hδ_pos).mp h1_le
        have hid_k : (1 - δ) * k_real = k_real - k_real * δ := by ring
        linarith
      have h2 : (1 - ε / 4) ≤ (1 - δ) * (1 - δ) := by
        rw [hδ_def]
        have hsq : 0 ≤ (ε / 8) ^ 2 := sq_nonneg _
        have hid : (1 - ε / 8) * (1 - ε / 8) = 1 - ε / 4 + (ε / 8) ^ 2 := by ring
        linarith
      calc (1 - ε / 4) * (2 * Real.log d / b)
          ≤ ((1 - δ) * (1 - δ)) * (2 * Real.log d / b) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 - δ) * k_real := by rw [hk_real_def]; ring
        _ ≤ (k' : ℝ) := h1.trans hk'_gt_sub.le
    have h1_part : (n : ℝ) / (k' : ℝ) ≤ (1 + ε / 2) * ((n : ℝ) * b / (2 * Real.log d)) := by
      have hpos_f : 0 < (1 - ε / 4) * (2 * Real.log d / b) := by
        have : 0 < 1 - ε / 4 := by linarith
        positivity
      calc (n : ℝ) / (k' : ℝ)
          ≤ (n : ℝ) / ((1 - ε / 4) * (2 * Real.log d / b)) :=
            div_le_div_of_nonneg_left hn_pos.le hpos_f hk'_ge_frac
        _ = (1 / (1 - ε / 4)) * ((n : ℝ) * b / (2 * Real.log d)) := by
            field_simp [hb_pos.ne', hlogd_pos.ne', (show (1 - ε / 4) ≠ 0 by linarith)]
        _ ≤ (1 + ε / 2) * ((n : ℝ) * b / (2 * Real.log d)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by linarith)]
            have hprod : 0 ≤ ε * (1 - ε / 2) :=
              mul_nonneg hε0.le (by linarith)
            have hid : (1 + ε / 2) * (1 - ε / 4) = 1 + ε * (1 - ε / 2) / 4 := by ring
            linarith
    have hm₀_part : (m₀ : ℝ) ≤ (ε / 4) * ((n : ℝ) * b / (2 * Real.log d)) := by
      have hm_le : (m₀ : ℝ) ≤ m_real := hm₀_def ▸ Nat.floor_le hm_real_nn
      have heq_m : m_real = (ε / 8) * ((n : ℝ) * b / (2 * Real.log d)) := by
        rw [hm_real_def, hδ_def]; ring
      have : (ε / 8) * ((n : ℝ) * b / (2 * Real.log d)) ≤
          (ε / 4) * ((n : ℝ) * b / (2 * Real.log d)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    push_cast
    linarith
  let wins : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m₀
  have hsub_fail : {G : _root_.SimpleGraph (Fin n) |
      (1 + ε) * ((n : ℝ) * b / (2 * Real.log d)) < (G.chromaticNumber.toNat : ℝ)} ⊆
      ⋃ W ∈ wins, {G : _root_.SimpleGraph (Fin n) |
        ∀ K ∈ W.powersetCard k', ¬ G.IsIndepSet (K : Set (Fin n))} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hG ⊢
    by_contra! hall
    have hgreed := chromaticNumber_toNat_le_of_forall_powersetCard_indepSet G hk'_1 hm₀_1
      fun W hWc ↦ by
        obtain ⟨K, hKWp, hKi⟩ := hall W (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W, hWc⟩)
        exact ⟨K, (Finset.mem_powersetCard.mp hKWp).1, (Finset.mem_powersetCard.mp hKWp).2, hKi⟩
    rw [Fintype.card_fin] at hgreed
    have hcr : (G.chromaticNumber.toNat : ℝ) ≤ ((n / k' + m₀ : ℕ) : ℝ) := by exact_mod_cast hgreed
    linarith [hcr.trans hcol_target]
  have hwin_bound : ∀ W ∈ wins,
      (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
        ∀ K ∈ W.powersetCard k', ¬ G.IsIndepSet (K : Set (Fin n))} ≤
        Real.exp (-2 * (n : ℝ)) := fun W hW ↦
    dense_window_janson_bound hn16 hk'_1 hm₀_1 h2k_le_m₀ q (Finset.mem_powersetCard.mp hW).2
      hδ_pos hL_200 hL_pos hL_B₀ hlogL_le_δ hlogL_small hexpL h1q_exp hb_pos hb_hi
      hbk_le hk'_hi_exp hm₀_lo_exp hk_ge_8δ
  have hmono := measureReal_mono (μ := G(Fin n, q)) hsub_fail (measure_ne_top _ _)
  have hunion : (G(Fin n, q)).real (⋃ W ∈ wins, {G : _root_.SimpleGraph (Fin n) |
      ∀ K ∈ W.powersetCard k', ¬ G.IsIndepSet (K : Set (Fin n))}) ≤
      ∑ W ∈ wins, (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
        ∀ K ∈ W.powersetCard k', ¬ G.IsIndepSet (K : Set (Fin n))} := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
      (measure_biUnion_finset_le wins _)).trans_eq ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hsum_le : (∑ W ∈ wins, (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
      ∀ K ∈ W.powersetCard k', ¬ G.IsIndepSet (K : Set (Fin n))}) ≤ 1 / (n : ℝ) := by
    calc (∑ W ∈ wins, (G(Fin n, q)).real {G : _root_.SimpleGraph (Fin n) |
          ∀ K ∈ W.powersetCard k', ¬ G.IsIndepSet (K : Set (Fin n))})
        ≤ ∑ _W ∈ wins, Real.exp (-2 * (n : ℝ)) := Finset.sum_le_sum hwin_bound
      _ = (n.choose m₀ : ℝ) * Real.exp (-2 * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ (2 ^ n : ℝ) * Real.exp (-2 * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.choose_le_two_pow n m₀
      _ ≤ Real.exp ((n : ℝ) * Real.log 2) * Real.exp (-(n : ℝ) * Real.log 2 - L) := by
          have hpow2 : (2 ^ n : ℝ) = Real.exp ((n : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
          rw [hpow2]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hLn : L ≤ (n : ℝ) := by
            rw [hL_def]; exact (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
          have hnlog2 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_le_1 hn_pos.le
          linarith
      _ = 1 / (n : ℝ) := by
          rw [← Real.exp_add]
          have : (n : ℝ) * Real.log 2 + (-(n : ℝ) * Real.log 2 - L) = -L := by ring
          rw [this, Real.exp_neg, hexpL, one_div]
  exact hmono.trans (hunion.trans hsum_le)

end DenseUpperTail

end PaperLib.SimpleGraph
