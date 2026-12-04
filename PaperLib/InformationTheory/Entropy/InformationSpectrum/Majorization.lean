module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Decreasing Rearrangements, Majorization, and Information-Spectrum Order

Canonical decreasing mass rearrangements `PaperLib.PMF.sortedMass` for discrete probability
distributions on arbitrary types, Hardy–Littlewood–Pólya majorization `PaperLib.PMF.MajorizedBy`
across distinct alphabets, Schur-concavity of discrete Rényi entropies $H_\alpha(p)$ and
$H_\alpha^{\mathrm{bits}}(p)$ for all extended orders $\alpha \in [0, \infty]$, the
information-spectrum stochastic-dominance preorder `PaperLib.PMF.InfoSpectrumLe` and its strict
refinement of majorization, and the Cicalese–Vaccaro greatest lower bound
`PaperLib.PMF.majorizationGLB` in the majorization order.

## Main declarations

- `PaperLib.PMF.sortedMass`, `PaperLib.PMF.sortedMass_def`, `PaperLib.PMF.sortedMass_nonneg`,
  `PaperLib.PMF.sortedMass_le_one`, `PaperLib.PMF.le_sortedMass_iff_of_pos`,
  `PaperLib.PMF.sortedMass_eq_sInf_lt`, `PaperLib.PMF.sortedMass_antitone`,
  `PaperLib.PMF.sortedMass_le_inv_succ`, `PaperLib.PMF.sortedMass_eq_decSort_of_fintype`,
  `PaperLib.PMF.sortedMass_eq_zero_of_support_encard_le`,
  `PaperLib.PMF.sortedMass_eq_zero_of_card_le`, `PaperLib.PMF.tsum_comp_sortedMass_eq`,
  `PaperLib.PMF.tsum_sortedMass_eq_one`, `PaperLib.PMF.sortedMass_map_equiv`.
- `PaperLib.PMF.MajorizedBy`, `PaperLib.PMF.majorizedBy_def`, `PaperLib.PMF.majorizedBy_iff`,
  `PaperLib.PMF.majorizedBy_refl`, `PaperLib.PMF.majorizedBy_trans`,
  `PaperLib.PMF.majorizedBy_map_equiv_left`, `PaperLib.PMF.majorizedBy_map_equiv_right`,
  `PaperLib.PMF.majorizedBy_iff_tauCeti_majorizedBy`.
- `PaperLib.InformationTheory.pmfRenyiEntropy_le_of_majorizedBy`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_le_of_majorizedBy`.
- `PaperLib.PMF.InfoSpectrumLe`, `PaperLib.PMF.infoSpectrumLe_def`,
  `PaperLib.PMF.infoSpectrumLe_iff`, `PaperLib.PMF.infoSpectrumLe_iff_upperTail`,
  `PaperLib.PMF.infoSpectrumLe_refl`, `PaperLib.PMF.infoSpectrumLe_trans`,
  `PaperLib.PMF.InfoSpectrumLe.majorizedBy`,
  `PaperLib.InformationTheory.pmfRenyiEntropyBits_le_of_infoSpectrumLe`,
  `PaperLib.InformationTheory.exists_majorizedBy_not_infoSpectrumLe`.
- `PaperLib.PMF.majorizationGLB`, `PaperLib.PMF.majorizationGLB_sortedMass`,
  `PaperLib.PMF.majorizationGLB_majorizedBy`, `PaperLib.PMF.majorizedBy_majorizationGLB`,
  `PaperLib.PMF.majorizationGLB_support_ncard_le_sup`,
  `PaperLib.PMF.majorizationGLB_support_card_le`.

## References

- Albert W. Marshall, Ingram Olkin, and Barry C. Arnold, *Inequalities: Theory of Majorization
  and Its Applications*, 2nd ed., Springer, New York, 2010, DOI `10.1007/978-0-387-68276-1`.
- Te Sun Han, *Information-Spectrum Methods in Information Theory*, Springer, Berlin, 2003,
  DOI `10.1007/978-3-662-12066-8`.
- Ferdinando Cicalese and Ugo Vaccaro, *Supermodularity and subadditivity properties of the entropy
  on the majorization lattice*, IEEE Trans. Inform. Theory 48 (2002), no. 4, 933–938,
  DOI `10.1109/18.992785`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset Function Filter

/-! ### 1. Canonical Decreasing Mass Rearrangement -/

namespace PaperLib.PMF

section SortedMass

variable {X Y : Type*}

/-- The `k`-th decreasing mass (0-indexed) of a discrete probability distribution `p : PMF X`,
defined as the supremum of positive thresholds `u` attained by at least `k + 1` atoms of `p`. -/
def sortedMass (p : PMF X) (k : ℕ) : ℝ :=
  sSup { u : ℝ | 0 < u ∧ (k + 1 : ℕ∞) ≤ {x : X | u ≤ (p x).toReal}.encard }

/-- Definitional unfolding of `PaperLib.PMF.sortedMass`. -/
lemma sortedMass_def (p : PMF X) (k : ℕ) :
    sortedMass p k =
      sSup { u : ℝ | 0 < u ∧ (k + 1 : ℕ∞) ≤ {x : X | u ≤ (p x).toReal}.encard } := by rfl

private lemma summable_toReal (p : PMF X) : Summable (fun x : X ↦ (p x).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma tsum_toReal_eq_one (p : PMF X) : ∑' x : X, (p x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x ↦ p.apply_ne_top x), p.tsum_coe, ENNReal.toReal_one]

private lemma finite_setOf_le_toReal (p : PMF X) {u : ℝ} (hu : 0 < u) :
    {x : X | u ≤ (p x).toReal}.Finite := by
  have hmem : {x : X | (p x).toReal < u} ∈ cofinite :=
    (summable_toReal p).tendsto_cofinite_zero (Iio_mem_nhds hu)
  rw [mem_cofinite] at hmem
  convert hmem using 1
  ext x; simp

private lemma bddAbove_sortedMass_set (p : PMF X) (k : ℕ) :
    BddAbove { u : ℝ | 0 < u ∧ (k + 1 : ℕ∞) ≤ {x : X | u ≤ (p x).toReal}.encard } := by
  refine ⟨1, fun u hu ↦ ?_⟩
  have hpos : 0 < {x : X | u ≤ (p x).toReal}.encard :=
    lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) hu.2
  obtain ⟨x, hx⟩ := Set.encard_pos.mp hpos
  exact hx.trans (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))

/-- Every entry `sortedMass p k` of the decreasing mass rearrangement is nonnegative. -/
theorem sortedMass_nonneg (p : PMF X) (k : ℕ) : 0 ≤ sortedMass p k := by
  rw [sortedMass_def]
  exact Real.sSup_nonneg fun u hu ↦ hu.1.le

/-- Every entry `sortedMass p k` of the decreasing mass rearrangement is at most `1`. -/
theorem sortedMass_le_one (p : PMF X) (k : ℕ) : sortedMass p k ≤ 1 := by
  rw [sortedMass_def]
  rcases Set.eq_empty_or_nonempty
      { u : ℝ | 0 < u ∧ (k + 1 : ℕ∞) ≤ {x : X | u ≤ (p x).toReal}.encard } with he | hne
  · simp [he]
  · refine csSup_le hne fun u hu ↦ ?_
    have hpos : 0 < {x : X | u ≤ (p x).toReal}.encard :=
      lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) hu.2
    obtain ⟨x, hx⟩ := Set.encard_pos.mp hpos
    exact hx.trans (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))

/-- Threshold characterization of `PaperLib.PMF.sortedMass`: for any `u > 0`, `u ≤ sortedMass p k`
if and only if at least `k + 1` atoms of `p` have mass at least `u`. -/
theorem le_sortedMass_iff_of_pos (p : PMF X) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    u ≤ sortedMass p k ↔ (k + 1 : ℕ∞) ≤ {x : X | u ≤ (p x).toReal}.encard := by
  constructor
  · intro hum
    set S : Set ℝ := { v : ℝ | 0 < v ∧ (k + 1 : ℕ∞) ≤ {x : X | v ≤ (p x).toReal}.encard }
    set m : ℝ := sortedMass p k
    have hm : 0 < m := hu.trans_le hum
    have hSne : S.Nonempty := by
      by_contra hSe
      rw [Set.not_nonempty_iff_eq_empty] at hSe
      have hm0 : m = 0 := by simp [m, sortedMass_def, S, hSe]
      linarith
    suffices hkm : (k + 1 : ℕ∞) ≤ {x : X | m ≤ (p x).toReal}.encard from
      hkm.trans (Set.encard_le_encard fun _ hx ↦ hum.trans hx)
    classical
    have hfin : {x : X | m / 2 ≤ (p x).toReal}.Finite := finite_setOf_le_toReal p (half_pos hm)
    let F : Finset X := hfin.toFinset
    let G : Finset X := F.filter fun x ↦ (p x).toReal < m
    have hex_w : ∃ w < m, m / 2 ≤ w ∧ ∀ x ∈ G, (p x).toReal ≤ w := by
      rcases G.eq_empty_or_nonempty with hG | hG
      · exact ⟨m / 2, half_lt_self hm, le_rfl, fun x hx ↦
          False.elim (Finset.notMem_empty x (hG ▸ hx))⟩
      · exact ⟨max (m / 2) (G.sup' hG fun x ↦ (p x).toReal),
          max_lt (half_lt_self hm) ((Finset.sup'_lt_iff hG).mpr fun x hx ↦
            (Finset.mem_filter.mp hx).2),
          le_max_left _ _, fun x hx ↦ (Finset.le_sup' (fun y ↦ (p y).toReal) hx).trans
            (le_max_right _ _)⟩
    obtain ⟨w, hw_lt, hmw, hwG⟩ := hex_w
    obtain ⟨v, hvS, hvlt⟩ := exists_lt_of_lt_csSup hSne hw_lt
    refine hvS.2.trans (Set.encard_le_encard fun x hx ↦ ?_)
    have hxv : v ≤ (p x).toReal := hx
    have hxF : x ∈ F := hfin.mem_toFinset.mpr ((hmw.trans hvlt.le).trans hxv)
    by_contra hxm
    have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hxF, lt_of_not_ge hxm⟩
    linarith [hwG x hxG]
  · intro hk
    rw [sortedMass_def]
    exact le_csSup (bddAbove_sortedMass_set p k) ⟨hu, hk⟩

/-- Equivalent infimum characterization of `PaperLib.PMF.sortedMass`: `sortedMass p k` equals the
infimum of `t ≥ 0` such that strictly fewer than `k + 1` atoms of `p` have mass strictly above
`t`. -/
theorem sortedMass_eq_sInf_lt (p : PMF X) (k : ℕ) :
    sortedMass p k = sInf { t : ℝ | 0 ≤ t ∧ {x : X | t < (p x).toReal}.encard < k + 1 } := by
  let A : Set ℝ := { t : ℝ | 0 ≤ t ∧ {x : X | t < (p x).toReal}.encard < k + 1 }
  have hAne : A.Nonempty := ⟨1, zero_le_one, by
    have hempty : {x : X | (1 : ℝ) < (p x).toReal} = ∅ := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
    simp [hempty]⟩
  have hAbdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1⟩
  refine le_antisymm (le_csInf hAne fun t ⟨ht0, htk⟩ ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ csInf_le hAbdd ⟨?_, ?_⟩)
  · by_contra hlt; rw [not_le] at hlt
    have htu : t < (t + sortedMass p k) / 2 := by linarith
    have hum : (t + sortedMass p k) / 2 ≤ sortedMass p k := by linarith
    have hkm := (le_sortedMass_iff_of_pos p k (ht0.trans_lt htu)).mp hum
    exact absurd (hkm.trans (Set.encard_le_encard fun _ hx ↦ htu.trans_le hx)) htk.not_ge
  · exact (add_pos_of_nonneg_of_pos (sortedMass_nonneg p k) hε).le
  · have hu_pos : 0 < sortedMass p k + ε := add_pos_of_nonneg_of_pos (sortedMass_nonneg p k) hε
    have hnot : ¬ (sortedMass p k + ε ≤ sortedMass p k) := by linarith
    rw [le_sortedMass_iff_of_pos p k hu_pos, not_le] at hnot
    have hsub : {x : X | sortedMass p k + ε < (p x).toReal} ⊆
        {x : X | sortedMass p k + ε ≤ (p x).toReal} := fun _ hx ↦ by
      rw [Set.mem_ofPred_eq] at hx ⊢; exact hx.le
    exact (Set.encard_le_encard hsub).trans_lt hnot

/-- The canonical decreasing mass rearrangement `sortedMass p` is antitone (nonincreasing). -/
theorem sortedMass_antitone (p : PMF X) : Antitone (sortedMass p) := by
  intro k₁ k₂ hk
  rcases (sortedMass_nonneg p k₂).eq_or_lt with hm0 | hm_pos
  · rw [← hm0]; exact sortedMass_nonneg p k₁
  · rw [le_sortedMass_iff_of_pos p k₁ hm_pos]
    exact (by exact_mod_cast Nat.add_le_add_right hk 1 : (k₁ + 1 : ℕ∞) ≤ k₂ + 1).trans
      ((le_sortedMass_iff_of_pos p k₂ hm_pos).mp le_rfl)

/-- Universal Markov-type upper bound `sortedMass p k ≤ (k + 1 : ℝ)⁻¹`. -/
theorem sortedMass_le_inv_succ (p : PMF X) (k : ℕ) : sortedMass p k ≤ (k + 1 : ℝ)⁻¹ := by
  rcases (sortedMass_nonneg p k).eq_or_lt with hm0 | hm_pos
  · rw [← hm0]; positivity
  · classical
    set m : ℝ := sortedMass p k
    have hfin : {x : X | m ≤ (p x).toReal}.Finite := finite_setOf_le_toReal p hm_pos
    let F : Finset X := hfin.toFinset
    have hk_enc : (k + 1 : ℕ∞) ≤ (F.card : ℕ∞) := by
      rw [← hfin.encard_eq_coe_toFinset_card]
      exact (le_sortedMass_iff_of_pos p k hm_pos).mp le_rfl
    have hk_card : (k + 1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (Nat.cast_le.mp hk_enc)
    have hsum_le : (F.card : ℝ) * m ≤ 1 := by
      calc
        (F.card : ℝ) * m = ∑ _x ∈ F, m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ F, (p x).toReal := Finset.sum_le_sum fun x hx ↦ hfin.mem_toFinset.mp hx
        _ ≤ ∑' x : X, (p x).toReal :=
          (summable_toReal p).sum_le_tsum F (fun _ _ ↦ ENNReal.toReal_nonneg)
        _ = 1 := tsum_toReal_eq_one p
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    rw [← one_div, le_div_iff₀ hk_pos]
    nlinarith

private lemma card_filter_lt_of_le {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < m) = m := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- On a finite alphabet `[Fintype X]`, `sortedMass p` agrees on `Fin (Fintype.card X)` with
`TauCeti.decSort`. -/
theorem sortedMass_eq_decSort_of_fintype [Fintype X] (p : PMF X)
    (e : Fin (Fintype.card X) ≃ X) (k : Fin (Fintype.card X)) :
    sortedMass p k = TauCeti.decSort (fun i ↦ (p (e i)).toReal) k := by
  classical
  let v : Fin (Fintype.card X) → ℝ := fun i ↦ (p (e i)).toReal
  let d : Fin (Fintype.card X) → ℝ := TauCeti.decSort v
  have hd_anti : Antitone d := TauCeti.decSort_antitone v
  have hd_nonneg : 0 ≤ d k := by
    dsimp only [d]; rw [TauCeti.decSort_eq_comp_sortDesc]; exact ENNReal.toReal_nonneg
  have hiff : ∀ {u : ℝ}, 0 < u → (u ≤ sortedMass p k ↔ u ≤ d k) := by
    intro u hu
    rw [le_sortedMass_iff_of_pos p k.val hu]
    let σ : Fin (Fintype.card X) ≃ X := (Tuple.sortDesc v).trans e
    have hd_eq : ∀ i, d i = (p (σ i)).toReal := fun i ↦ by
      simp [d, TauCeti.decSort_eq_comp_sortDesc, v, σ]
    let F : Finset (Fin (Fintype.card X)) := Finset.univ.filter fun i ↦ u ≤ d i
    have hset : (F.map σ.toEmbedding : Set X) = {x : X | u ≤ (p x).toReal} := by
      ext x
      rw [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; rw [← hd_eq i]; exact (Finset.mem_filter.mp hi).2
      · intro hx
        refine ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [hd_eq, σ.apply_symm_apply]; exact hx
    have henc : {x : X | u ≤ (p x).toReal}.encard = (F.card : ℕ∞) := by
      rw [← hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_map]
    rw [henc, show (k.val : ℕ∞) + 1 = ((k.val + 1 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le]
    constructor
    · intro hcard
      by_contra hlt; rw [not_le] at hlt
      have hsub : F ⊆ Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i.val < k.val := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ i, ?_⟩
        by_contra hki; rw [not_lt] at hki
        have hdki : d i ≤ d k := hd_anti (Fin.le_def.mpr hki)
        have hui : u ≤ d i := hi.2
        linarith
      have hle_k : F.card ≤ k.val :=
        (Finset.card_le_card hsub).trans_eq (card_filter_lt_of_le k.isLt.le)
      omega
    · intro hud
      have hsub : (Finset.univ.filter fun i : Fin (Fintype.card X) ↦ i.val < k.val + 1) ⊆ F := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, hud.trans (hd_anti (Fin.le_def.mpr (by omega)))⟩
      exact (card_filter_lt_of_le k.isLt).symm.trans_le (Finset.card_le_card hsub)
  rcases hd_nonneg.eq_or_lt with hd0 | hd_pos
  · change sortedMass p k.val = d k; rw [← hd0]
    rcases (sortedMass_nonneg p k.val).eq_or_lt with hm0 | hm_pos
    · exact hm0.symm
    · have hle := (hiff hm_pos).mp le_rfl; linarith
  · have h1 : d k ≤ sortedMass p k := (hiff hd_pos).mpr le_rfl
    have hm_pos : 0 < sortedMass p k := hd_pos.trans_le h1
    exact le_antisymm ((hiff hm_pos).mp le_rfl) h1

/-- Beyond the cardinality of `p.support`, `sortedMass p` vanishes. -/
theorem sortedMass_eq_zero_of_support_encard_le (p : PMF X) {k : ℕ}
    (hk : p.support.encard ≤ k) : sortedMass p k = 0 := by
  refine le_antisymm ?_ (sortedMass_nonneg p k)
  by_contra hlt; rw [not_le] at hlt
  have hkm := (le_sortedMass_iff_of_pos p k hlt).mp le_rfl
  have hsub : {x : X | sortedMass p k ≤ (p x).toReal} ⊆ p.support := fun x hx ↦ by
    rw [p.mem_support_iff]; intro hp0; simp [hp0] at hx; linarith
  have hcontra : k + 1 ≤ k := by exact_mod_cast (hkm.trans (Set.encard_le_encard hsub)).trans hk
  omega

/-- Zero-padding beyond the cardinality of a finite alphabet `X`: `sortedMass p k = 0` for all
`k ≥ Fintype.card X`. -/
theorem sortedMass_eq_zero_of_card_le [Fintype X] (p : PMF X) {k : ℕ}
    (hk : Fintype.card X ≤ k) : sortedMass p k = 0 := by
  refine sortedMass_eq_zero_of_support_encard_le p ?_
  calc
    p.support.encard ≤ (Set.univ : Set X).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = Fintype.card X := by simp
    _ ≤ k := by exact_mod_cast hk

private lemma sortedMass_eq_zero_iff_support_encard_le (p : PMF X) (k : ℕ) :
    sortedMass p k = 0 ↔ p.support.encard ≤ k := by
  refine ⟨fun hm0 ↦ ?_, sortedMass_eq_zero_of_support_encard_le p⟩
  by_contra hlt; rw [not_le] at hlt
  have hsucc : (k + 1 : ℕ∞) ≤ p.support.encard := by
    rcases eq_or_ne p.support.encard ⊤ with htop | hne
    · simp [htop]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hm] at hlt ⊢
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hlt)
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hsucc
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  classical
  let F : Finset X := hTfin.toFinset
  have hFcard : F.card = k + 1 := by
    have h1 : (F.card : ℕ∞) = (k + 1 : ℕ∞) := by
      rw [← hTfin.encard_eq_coe_toFinset_card, hTcard]
    exact_mod_cast h1
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let u : ℝ := F.inf' hFne fun x ↦ (p x).toReal
  have hu_pos : 0 < u := (Finset.lt_inf'_iff hFne).mpr fun x hx ↦
    ENNReal.toReal_pos ((p.mem_support_iff x).mp (hTsub (hTfin.mem_toFinset.mp hx)))
      (p.apply_ne_top x)
  have hkm : (k + 1 : ℕ∞) ≤ {x : X | u ≤ (p x).toReal}.encard := by
    rw [← hTcard, hTfin.encard_eq_coe_toFinset_card, ← Set.encard_coe_eq_coe_finsetCard F]
    exact Set.encard_le_encard fun x hx ↦ Finset.inf'_le (fun y ↦ (p y).toReal) hx
  linarith [(le_sortedMass_iff_of_pos p k hu_pos).mpr hkm]

private lemma sortedMass_fiber_encard_eq (p : PMF X) {r : ℝ} (hr : 0 < r) :
    (sortedMass p ⁻¹' {r}).Finite ∧
      ((fun x : X ↦ (p x).toReal) ⁻¹' {r}).Finite ∧
      (sortedMass p ⁻¹' {r}).encard = ((fun x : X ↦ (p x).toReal) ⁻¹' {r}).encard := by
  classical
  let A : ℝ → Set X := fun u ↦ {x : X | u ≤ (p x).toReal}
  let B : ℝ → Set ℕ := fun u ↦ {k : ℕ | u ≤ sortedMass p k}
  have hAB : ∀ {u : ℝ}, 0 < u → (A u).Finite ∧ (B u).Finite ∧ (B u).encard = (A u).encard := by
    intro u hu
    have hAfin : (A u).Finite := finite_setOf_le_toReal p hu
    let F : Finset X := hAfin.toFinset
    have hBeq : B u = (Finset.range F.card : Set ℕ) := by
      ext k
      change u ≤ sortedMass p k ↔ k ∈ (Finset.range F.card : Set ℕ)
      rw [Finset.coe_range, Set.mem_Iio, le_sortedMass_iff_of_pos p k hu,
        hAfin.encard_eq_coe_toFinset_card,
        show (k : ℕ∞) + 1 = ((k + 1 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le, Nat.succ_le_iff]
    exact ⟨hAfin, hBeq ▸ Finset.finite_toSet _, by
      rw [hBeq, Set.encard_coe_eq_coe_finsetCard, Finset.card_range,
        hAfin.encard_eq_coe_toFinset_card]⟩
  obtain ⟨hAr, hBr, henc_r⟩ := hAB hr
  have hS₁_eq : sortedMass p ⁻¹' {r} = B r \ {k : ℕ | r < sortedMass p k} := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, B, Set.mem_ofPred_eq,
      not_lt]; exact eq_comm.trans le_antisymm_iff
  have hS₂_eq : (fun x : X ↦ (p x).toReal) ⁻¹' {r} = A r \ {x : X | r < (p x).toReal} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, A, Set.mem_ofPred_eq,
      not_lt]; exact eq_comm.trans le_antisymm_iff
  refine ⟨hBr.subset (hS₁_eq ▸ Set.sdiff_subset), hAr.subset (hS₂_eq ▸ Set.sdiff_subset), ?_⟩
  let G : Finset X := hAr.toFinset.filter fun x ↦ r < (p x).toReal
  rcases G.eq_empty_or_nonempty with hG | hG
  · have hltX : {x : X | r < (p x).toReal} = ∅ := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hrx
      exact Finset.notMem_empty x
        (hG ▸ Finset.mem_filter.mpr ⟨hAr.mem_toFinset.mpr hrx.le, hrx⟩)
    have hltN : {k : ℕ | r < sortedMass p k} = ∅ := by
      ext k; rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hrk
      have hru : r < (r + sortedMass p k) / 2 := by linarith
      have huk : (r + sortedMass p k) / 2 ≤ sortedMass p k := by linarith
      obtain ⟨x, hx⟩ := Set.encard_pos.mp <| lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k)
        ((le_sortedMass_iff_of_pos p k (hr.trans hru)).mp huk)
      have hxlt : x ∈ {y : X | r < (p y).toReal} := hru.trans_le hx
      rw [hltX] at hxlt; exact hxlt
    rw [hS₁_eq, hltN, Set.sdiff_empty, hS₂_eq, hltX, Set.sdiff_empty, henc_r]
  · let m₁ : ℝ := G.inf' hG fun x ↦ (p x).toReal
    have hm₁_gt : r < m₁ := (Finset.lt_inf'_iff hG).mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hm₁_pos : 0 < m₁ := hr.trans hm₁_gt
    have hltX : {x : X | r < (p x).toReal} = A m₁ := by
      ext x; change r < (p x).toReal ↔ m₁ ≤ (p x).toReal
      exact ⟨fun hrx ↦ Finset.inf'_le (fun y ↦ (p y).toReal)
        (Finset.mem_filter.mpr ⟨hAr.mem_toFinset.mpr hrx.le, hrx⟩), fun hm₁x ↦ hm₁_gt.trans_le hm₁x⟩
    have hltN : {k : ℕ | r < sortedMass p k} = B m₁ := by
      ext k; change r < sortedMass p k ↔ m₁ ≤ sortedMass p k
      refine ⟨fun hrk ↦ ?_, fun hm₁k ↦ hm₁_gt.trans_le hm₁k⟩
      let u : ℝ := min m₁ (sortedMass p k)
      have hru : r < u := lt_min hm₁_gt hrk
      have hAu_set : {x : X | u ≤ (p x).toReal} = {x : X | m₁ ≤ (p x).toReal} := by
        ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        exact ⟨fun hux ↦ by
          have hrx : x ∈ {y : X | r < (p y).toReal} := hru.trans_le hux
          rw [hltX] at hrx; exact hrx, fun hm₁x ↦ (min_le_left _ _).trans hm₁x⟩
      exact (le_sortedMass_iff_of_pos p k hm₁_pos).mpr
        (hAu_set ▸ (le_sortedMass_iff_of_pos p k (hr.trans hru)).mp (min_le_right _ _))
    obtain ⟨hAm₁, hBm₁, henc_m₁⟩ := hAB hm₁_pos
    have hsubA : A m₁ ⊆ A r := fun x hx ↦ hm₁_gt.le.trans hx
    have hsubB : B m₁ ⊆ B r := fun k hk ↦ hm₁_gt.le.trans hk
    rw [hS₁_eq, hltN, hS₂_eq, hltX]
    exact (ENat.addLECancellable_of_lt_top hBm₁.encard_lt_top).inj_left.mp
      (by rw [Set.encard_sdiff_add_encard_of_subset hsubB, henc_r,
        ← Set.encard_sdiff_add_encard_of_subset hsubA, henc_m₁])

/-- Rearrangement invariance of infinite sums: for any `f : ℝ → ℝ≥0∞` with `f 0 = 0`,
`∑' k, f (sortedMass p k) = ∑' x, f (p x).toReal`. -/
theorem tsum_comp_sortedMass_eq (p : PMF X) (f : ℝ → ℝ≥0∞) (hf0 : f 0 = 0) :
    ∑' k, f (sortedMass p k) = ∑' x, f (p x).toReal := by
  classical
  rw [← tsum_fiberwise (fun k ↦ f (sortedMass p k)) (sortedMass p),
    ← tsum_fiberwise (fun x ↦ f (p x).toReal) (fun x ↦ (p x).toReal)]
  refine tsum_congr fun r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · have h1 : (∑' k : sortedMass p ⁻¹' {r}, f (sortedMass p k)) = 0 := by
      refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      have hkr : sortedMass p k.1 = r := Set.mem_singleton_iff.mp (Set.mem_preimage.mp k.2)
      simp only [le_antisymm (hkr.symm ▸ hr) (sortedMass_nonneg p k.1), hf0]
    have h2 : (∑' x : (fun x : X ↦ (p x).toReal) ⁻¹' {r}, f (p x).toReal) = 0 := by
      refine (tsum_congr fun x ↦ ?_).trans tsum_zero
      have hxr : (p x.1).toReal = r := Set.mem_singleton_iff.mp (Set.mem_preimage.mp x.2)
      simp only [le_antisymm (hxr.symm ▸ hr) ENNReal.toReal_nonneg, hf0]
    rw [h1, h2]
  · obtain ⟨hS₁, hS₂, henc⟩ := sortedMass_fiber_encard_eq p hr
    have _ : Fintype (sortedMass p ⁻¹' {r}) := hS₁.fintype
    have _ : Fintype ((fun x : X ↦ (p x).toReal) ⁻¹' {r}) := hS₂.fintype
    have hcard : Fintype.card (sortedMass p ⁻¹' {r}) =
        Fintype.card ((fun x : X ↦ (p x).toReal) ⁻¹' {r}) := by
      have h1 : (Fintype.card (sortedMass p ⁻¹' {r}) : ℕ∞) =
          (Fintype.card ((fun x : X ↦ (p x).toReal) ⁻¹' {r}) : ℕ∞) := by
        rw [Set.coe_fintypeCard, Set.coe_fintypeCard, henc]
      exact_mod_cast h1
    let e : (sortedMass p ⁻¹' {r}) ≃ ((fun x : X ↦ (p x).toReal) ⁻¹' {r}) :=
      Fintype.equivOfCardEq hcard
    calc
      (∑' k : sortedMass p ⁻¹' {r}, f (sortedMass p k))
        = ∑' _k : sortedMass p ⁻¹' {r}, f r :=
          tsum_congr fun k ↦ by rw [Set.mem_singleton_iff.mp (Set.mem_preimage.mp k.2)]
      _ = ∑' _x : (fun x : X ↦ (p x).toReal) ⁻¹' {r}, f r := e.tsum_eq (fun _ ↦ f r)
      _ = ∑' x : (fun x : X ↦ (p x).toReal) ⁻¹' {r}, f (p x).toReal :=
        tsum_congr fun x ↦ by rw [Set.mem_singleton_iff.mp (Set.mem_preimage.mp x.2)]

private lemma summable_sortedMass_nnreal (p : PMF X) :
    Summable (fun k ↦ Real.toNNReal (sortedMass p k)) := by
  refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
  have hcongr : (∑' k : ℕ, ((Real.toNNReal (sortedMass p k) : ℝ≥0) : ℝ≥0∞)) =
      ∑' k : ℕ, ENNReal.ofReal (sortedMass p k) :=
    tsum_congr fun k ↦ by rw [Real.toNNReal_of_nonneg (sortedMass_nonneg p k),
      ← ENNReal.ofReal_eq_coe_nnreal]
  rw [hcongr, tsum_comp_sortedMass_eq p ENNReal.ofReal ENNReal.ofReal_zero]
  have h1 : (∑' x : X, ENNReal.ofReal (p x).toReal) = 1 :=
    (tsum_congr fun x ↦ ENNReal.ofReal_toReal (p.apply_ne_top x)).trans p.tsum_coe
  rw [h1]; exact ENNReal.one_ne_top

private lemma summable_sortedMass (p : PMF X) : Summable (sortedMass p) :=
  (NNReal.summable_coe.mpr (summable_sortedMass_nnreal p)).congr fun k ↦
    Real.coe_toNNReal (sortedMass p k) (sortedMass_nonneg p k)

/-- The canonical decreasing mass rearrangement sums to `1`. -/
theorem tsum_sortedMass_eq_one (p : PMF X) : ∑' k, sortedMass p k = 1 := by
  have hsum := summable_sortedMass_nnreal p
  have hcoe : ((∑' k, Real.toNNReal (sortedMass p k) : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [ENNReal.coe_tsum hsum]
    have hcongr : (∑' k, ((Real.toNNReal (sortedMass p k) : ℝ≥0) : ℝ≥0∞)) =
        ∑' k, ENNReal.ofReal (sortedMass p k) :=
      tsum_congr fun k ↦ by rw [Real.toNNReal_of_nonneg (sortedMass_nonneg p k),
        ← ENNReal.ofReal_eq_coe_nnreal]
    rw [hcongr, tsum_comp_sortedMass_eq p ENNReal.ofReal ENNReal.ofReal_zero]
    exact (tsum_congr fun x ↦ ENNReal.ofReal_toReal (p.apply_ne_top x)).trans p.tsum_coe
  have hnn : (∑' k, Real.toNNReal (sortedMass p k)) = (1 : ℝ≥0) := by exact_mod_cast hcoe
  have hcongr : (∑' k, sortedMass p k) = ∑' k, ((Real.toNNReal (sortedMass p k) : ℝ≥0) : ℝ) :=
    tsum_congr fun k ↦ (Real.coe_toNNReal (sortedMass p k) (sortedMass_nonneg p k)).symm
  rw [hcongr, ← NNReal.coe_tsum, hnn, NNReal.coe_one]

private lemma map_equiv_apply' (e : X ≃ Y) (p : PMF X) (y : Y) :
    p.map e y = p (e.symm y) := by
  classical
  exact (_root_.PMF.map_apply e p y).trans <| (tsum_eq_single (e.symm y) fun x hx ↦
    by simp [show y ≠ e x from fun hye ↦ hx (e.injective (by simpa using hye.symm))]).trans
      (by simp)

/-- Invariance of `PaperLib.PMF.sortedMass` under pushforward along an equivalence `e : X ≃ Y`. -/
theorem sortedMass_map_equiv (e : X ≃ Y) (p : PMF X) (k : ℕ) :
    sortedMass (p.map e) k = sortedMass p k := by
  have henc : ∀ u : ℝ, {y : Y | u ≤ (p.map e y).toReal}.encard =
      {x : X | u ≤ (p x).toReal}.encard := fun u ↦
    Set.encard_congr
      { toFun := fun y ↦ ⟨e.symm y.1, by
          have hy := y.2; rw [Set.mem_ofPred_eq, map_equiv_apply'] at hy; exact hy⟩
        invFun := fun x ↦ ⟨e x.1, by
          have hx := x.2; rw [Set.mem_ofPred_eq, map_equiv_apply', e.symm_apply_apply]; exact hx⟩
        left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }
  rw [sortedMass_def, sortedMass_def]
  simp_rw [henc]

private lemma iSup_eq_ofReal_sortedMass_zero (p : PMF X) :
    (⨆ x, p x) = ENNReal.ofReal (sortedMass p 0) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ ?_
    by_cases hx0 : p x = 0
    · simp [hx0]
    · have hx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx0 (p.apply_ne_top x)
      have henc : (1 : ℕ∞) ≤ {y : X | (p x).toReal ≤ (p y).toReal}.encard :=
        Set.one_le_encard_iff_nonempty.mpr ⟨x, Set.mem_ofPred_eq.mpr le_rfl⟩
      have hle := (le_sortedMass_iff_of_pos p 0 hx_pos).mpr (by simpa using henc)
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
      exact ENNReal.ofReal_le_ofReal hle
  · rcases (sortedMass_nonneg p 0).eq_or_lt with hm0 | hm_pos
    · simp [← hm0]
    · obtain ⟨x, hx⟩ := Set.encard_pos.mp <| lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos 0)
        ((le_sortedMass_iff_of_pos p 0 hm_pos).mp le_rfl)
      calc
        ENNReal.ofReal (sortedMass p 0) ≤ ENNReal.ofReal (p x).toReal := ENNReal.ofReal_le_ofReal hx
        _ = p x := ENNReal.ofReal_toReal (p.apply_ne_top x)
        _ ≤ ⨆ y, p y := le_iSup (fun y ↦ p y) x

private lemma sum_fin_lt_sortedMass (p : PMF X) (N m : ℕ) (hm : m ≤ N) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < m), sortedMass p i) =
      ∑ j ∈ Finset.range m, sortedMass p j :=
  Finset.sum_bij (fun i _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
    (fun _ _ ↦ rfl)

end SortedMass

/-! ### 2. PMF Majorization Order -/

section MajorizationOrder

variable {X Y Z : Type*}

/-- Hardy–Littlewood–Pólya majorization order `q ≺_m p` (`PaperLib.PMF.MajorizedBy q p`) between
discrete probability distributions on arbitrary alphabets: every partial sum of the largest `k`
masses of `q` is at most that of `p`. -/
@[expose] def MajorizedBy (q : PMF Y) (p : PMF X) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, sortedMass q i ≤ ∑ i ∈ Finset.range k, sortedMass p i

/-- Definitional unfolding of `PaperLib.PMF.MajorizedBy`. -/
lemma majorizedBy_def (q : PMF Y) (p : PMF X) :
    MajorizedBy q p ↔
      ∀ k : ℕ, ∑ i ∈ Finset.range k, sortedMass q i ≤ ∑ i ∈ Finset.range k, sortedMass p i :=
  Iff.rfl

/-- Partial-sum characterization of `PaperLib.PMF.MajorizedBy`. -/
lemma majorizedBy_iff (q : PMF Y) (p : PMF X) :
    MajorizedBy q p ↔
      ∀ k : ℕ, ∑ i ∈ Finset.range k, sortedMass q i ≤ ∑ i ∈ Finset.range k, sortedMass p i :=
  Iff.rfl

/-- Reflexivity of `PaperLib.PMF.MajorizedBy`. -/
theorem majorizedBy_refl (p : PMF X) : MajorizedBy p p := fun _ ↦ le_rfl

/-- Transitivity of `PaperLib.PMF.MajorizedBy`. -/
@[trans]
theorem majorizedBy_trans {r : PMF Z} {q : PMF Y} {p : PMF X}
    (hrq : MajorizedBy r q) (hqp : MajorizedBy q p) : MajorizedBy r p := fun k ↦
  (hrq k).trans (hqp k)

/-- Left invariance of `PaperLib.PMF.MajorizedBy` under pushforward along an equivalence. -/
theorem majorizedBy_map_equiv_left (e : Y ≃ Z) (q : PMF Y) (p : PMF X) :
    MajorizedBy (q.map e) p ↔ MajorizedBy q p := by
  simp [majorizedBy_def, sortedMass_map_equiv]

/-- Right invariance of `PaperLib.PMF.MajorizedBy` under pushforward along an equivalence. -/
theorem majorizedBy_map_equiv_right (e : X ≃ Z) (q : PMF Y) (p : PMF X) :
    MajorizedBy q (p.map e) ↔ MajorizedBy q p := by
  simp [majorizedBy_def, sortedMass_map_equiv]

private lemma decSort_append_zero {n m : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    TauCeti.decSort (Fin.append x (0 : Fin m → ℝ)) =
      Fin.append (TauCeti.decSort x) (0 : Fin m → ℝ) := by
  have hy_anti : Antitone (Fin.append (TauCeti.decSort x) (0 : Fin m → ℝ)) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.le_def, Fin.val_castAdd] at hij
        simpa using TauCeti.decSort_antitone x (Fin.le_def.mpr hij)
      | right j =>
        have hdi : 0 ≤ TauCeti.decSort x i := by
          rw [TauCeti.decSort_eq_comp_sortDesc]; exact hx _
        simpa using hdi
    | right i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij; omega
      | right j => simp
  let σ : Equiv.Perm (Fin (n + m)) :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Tuple.sortDesc x) (Equiv.refl (Fin m))).trans finSumFinEquiv)
  have hσ : Fin.append (TauCeti.decSort x) (0 : Fin m → ℝ) =
      Fin.append x (0 : Fin m → ℝ) ∘ σ := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [σ, TauCeti.decSort_eq_comp_sortDesc]
    | right i => simp [σ]
  rw [hσ, ← TauCeti.decSort_comp_perm (Fin.append x (0 : Fin m → ℝ)) σ, ← hσ]
  exact TauCeti.decSort_eq_self_of_antitone hy_anti

private lemma prefixSum_decSort_append_zero {n m : ℕ} (p : PMF X) [Fintype X]
    (hn : Fintype.card X = n) (e : Fin n ≃ X) (k : ℕ) :
    TauCeti.prefixSum k (TauCeti.decSort (Fin.append (fun i ↦ (p (e i)).toReal) (0 : Fin m → ℝ))) =
      ∑ i ∈ Finset.range k, sortedMass p i := by
  subst hn
  let x : Fin (Fintype.card X) → ℝ := fun i ↦ (p (e i)).toReal
  rw [decSort_append_zero x (fun _ ↦ ENNReal.toReal_nonneg)]
  have hcoord : ∀ j : Fin (Fintype.card X + m),
      Fin.append (TauCeti.decSort x) (0 : Fin m → ℝ) j = sortedMass p j.val := fun j ↦ by
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Fin.val_castAdd]
      exact (sortedMass_eq_decSort_of_fintype p e j).symm
    | right j =>
      simp only [Fin.append_right, Pi.zero_apply, Fin.val_natAdd]
      exact (sortedMass_eq_zero_of_card_le p (Nat.le_add_right _ _)).symm
  rw [← TauCeti.prefixSum_min k, TauCeti.prefixSum_def]
  have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card X + m) ↦
      i.val < min k (Fintype.card X + m)),
      Fin.append (TauCeti.decSort x) (0 : Fin m → ℝ) i) =
      ∑ j ∈ Finset.range (min k (Fintype.card X + m)), sortedMass p j :=
    (Finset.sum_congr rfl fun i _ ↦ hcoord i).trans
      (sum_fin_lt_sortedMass p (Fintype.card X + m) (min k (Fintype.card X + m)) (min_le_right _ _))
  rw [hcongr]
  rcases le_total k (Fintype.card X + m) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk]
    refine Finset.sum_subset (Finset.range_mono hk) fun j _ hj_not ↦ ?_
    rw [Finset.mem_range, not_lt] at hj_not
    exact sortedMass_eq_zero_of_card_le p ((Nat.le_add_right _ _).trans hj_not)

/-- Bridge between `PaperLib.PMF.MajorizedBy` on finite types and `TauCeti.MajorizedBy` on
zero-padded tuples of length `Fintype.card X + Fintype.card Y`. -/
theorem majorizedBy_iff_tauCeti_majorizedBy [Fintype X] [Fintype Y]
    (q : PMF Y) (p : PMF X) (eY : Fin (Fintype.card Y) ≃ Y) (eX : Fin (Fintype.card X) ≃ X) :
    MajorizedBy q p ↔
      TauCeti.MajorizedBy
        ((Fin.append (fun j ↦ (q (eY j)).toReal) (0 : Fin (Fintype.card X) → ℝ)) ∘
          finCongr (Nat.add_comm (Fintype.card X) (Fintype.card Y)))
        (Fin.append (fun i ↦ (p (eX i)).toReal) (0 : Fin (Fintype.card Y) → ℝ)) := by
  let xq₀ : Fin (Fintype.card Y + Fintype.card X) → ℝ :=
    Fin.append (fun j ↦ (q (eY j)).toReal) (0 : Fin (Fintype.card X) → ℝ)
  let σ : Fin (Fintype.card X + Fintype.card Y) ≃ Fin (Fintype.card Y + Fintype.card X) :=
    finCongr (Nat.add_comm (Fintype.card X) (Fintype.card Y))
  let xq : Fin (Fintype.card X + Fintype.card Y) → ℝ := xq₀ ∘ σ
  let yp : Fin (Fintype.card X + Fintype.card Y) → ℝ :=
    Fin.append (fun i ↦ (p (eX i)).toReal) (0 : Fin (Fintype.card Y) → ℝ)
  have hsum_eq : ∑ i, xq i = ∑ i, yp i := by
    have h1 : ∑ i, xq i = ∑ j, xq₀ j := Equiv.sum_comp σ xq₀
    rw [h1]
    simp only [xq₀, yp, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
      Finset.sum_const_zero, add_zero, Equiv.sum_comp eY (fun y ↦ (q y).toReal),
      Equiv.sum_comp eX (fun x ↦ (p x).toReal), q.sum_toReal_eq_one, p.sum_toReal_eq_one]
  have hps_xq : ∀ k : ℕ, TauCeti.prefixSum k (TauCeti.decSort xq) =
      TauCeti.prefixSum k (TauCeti.decSort xq₀) := fun k ↦ by
    let τ : Equiv.Perm (Fin (Fintype.card X + Fintype.card Y)) :=
      (σ.trans (Tuple.sortDesc xq₀)).trans σ.symm
    have hdec_xq : TauCeti.decSort xq = TauCeti.decSort xq₀ ∘ σ := by
      have hcomp : (xq₀ ∘ Tuple.sortDesc xq₀) ∘ σ = xq ∘ τ := by ext i; simp [xq, τ]
      have hanti : Antitone (xq ∘ τ) := by
        rw [← hcomp]; exact fun a b hab ↦ Tuple.antitone_sortDesc xq₀ (Fin.le_def.mpr hab)
      rw [TauCeti.decSort_eq_comp_sortDesc, TauCeti.decSort_eq_comp_sortDesc, hcomp]
      exact Tuple.unique_antitone (Tuple.antitone_sortDesc xq) hanti
    rw [hdec_xq, TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    exact Finset.sum_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa [σ] using hi)
      (fun _ _ _ _ hij ↦ σ.injective hij)
      (fun j hj ↦ ⟨σ.symm j, by simpa [σ] using hj, by simp⟩) (fun _ _ ↦ rfl)
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def,
    majorizedBy_def]
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, hsum_eq⟩, fun ⟨h, _⟩ k ↦ ?_⟩
  · rw [hps_xq k, prefixSum_decSort_append_zero q rfl eY k,
      prefixSum_decSort_append_zero p rfl eX k]
    exact h k
  · have hk := h k
    rwa [hps_xq k, prefixSum_decSort_append_zero q rfl eY k,
      prefixSum_decSort_append_zero p rfl eX k] at hk

end MajorizationOrder

end PaperLib.PMF

/-! ### 3. Schur-Concavity of Discrete Rényi Entropy -/

namespace PaperLib.InformationTheory

open PaperLib.PMF _root_.InformationTheory

section SchurConcavity

variable {X Y : Type*}

private lemma weaklySubmajorizedBy_sortedMass {q : PMF Y} {p : PMF X}
    (h : MajorizedBy q p) (N : ℕ) :
    TauCeti.WeaklySubmajorizedBy (fun i : Fin N ↦ sortedMass q i)
      (fun i : Fin N ↦ sortedMass p i) := by
  let yN : Fin N → ℝ := fun i ↦ sortedMass p i
  rw [TauCeti.weaklySubmajorizedBy_def]
  intro k
  rw [TauCeti.decSort_eq_self_of_antitone (fun _ _ hij ↦ sortedMass_antitone q hij),
    TauCeti.decSort_eq_self_of_antitone (fun _ _ hij ↦ sortedMass_antitone p hij),
    ← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k yN,
    TauCeti.prefixSum_def, TauCeti.prefixSum_def,
    sum_fin_lt_sortedMass q N (min k N) (min_le_right _ _),
    sum_fin_lt_sortedMass p N (min k N) (min_le_right _ _)]
  exact h (min k N)

private lemma tsum_ofReal_sortedMass_rpow_le_of_one_lt {q : PMF Y} {p : PMF X}
    (h : MajorizedBy q p) {r : ℝ} (hr : 1 < r) :
    ∑' k, ENNReal.ofReal (sortedMass q k ^ r) ≤ ∑' k, ENNReal.ofReal (sortedMass p k ^ r) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ le_iSup_of_le N ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (sortedMass_nonneg q k) r,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.rpow_nonneg (sortedMass_nonneg p k) r]
  refine ENNReal.ofReal_le_ofReal ?_
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := convexOn_rpow hr.le
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ r) (Set.Ici (0 : ℝ)) :=
    fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy (zero_le_one.trans hr.le)
  have hcomp := ((weaklySubmajorizedBy_sortedMass h N).comp_convexOn_mono hconv hmono
    (fun i ↦ sortedMass_nonneg q i) (fun i ↦ sortedMass_nonneg p i)).sum_le
  dsimp only [Function.comp_apply] at hcomp
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ sortedMass q k ^ r),
    Fin.sum_univ_eq_sum_range (fun k ↦ sortedMass p k ^ r)] at hcomp
  exact hcomp

private lemma concaveOn_Icc_secant_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hg0 : g 0 = 0) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    a * g b ≤ b * g a := by
  have hb0 : 0 < b := ha0.trans_le hab
  have hcombo : a = (a / b) • b + (1 - a / b) • (0 : ℝ) := by
    simp only [smul_eq_mul]; rw [div_mul_cancel₀ _ hb0.ne', mul_zero, add_zero]
  have hconc := hg.2 ⟨hb0.le, hb1⟩ ⟨le_rfl, zero_le_one⟩
    (div_nonneg ha0.le hb0.le) (sub_nonneg.mpr ((div_le_one hb0).mpr hab)) (add_sub_cancel _ _)
  rw [← hcombo, hg0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hb0.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hb0.ne'] at hmul

private lemma tsum_ofReal_linear_tail {Z : Type*} (r0 : PMF Z) (f : ℝ → ℝ)
    (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) (s : ℝ) (N : ℕ)
    (htail : ∀ k, N ≤ k → f (sortedMass r0 k) = s * sortedMass r0 k) :
    ∑' k, ENNReal.ofReal (f (sortedMass r0 k)) =
      ENNReal.ofReal ((∑ k ∈ Finset.range N, f (sortedMass r0 k)) +
        s * (1 - ∑ k ∈ Finset.range N, sortedMass r0 k)) := by
  have hf_nonneg : ∀ k, 0 ≤ f (sortedMass r0 k) :=
    fun k ↦ hf_nn _ ⟨sortedMass_nonneg r0 k, sortedMass_le_one r0 k⟩
  have hsum_tail : Summable (fun k ↦ f (sortedMass r0 (k + N))) :=
    ((PaperLib.PMF.summable_sortedMass r0).comp_injective
      (add_left_injective N) |>.const_smul s).congr fun k ↦
      (htail (k + N) (Nat.le_add_left N k)).symm
  have hsum_f : Summable (fun k ↦ f (sortedMass r0 k)) :=
    (summable_nat_add_iff N).mp hsum_tail
  have hreal_eq : (∑' k, f (sortedMass r0 k)) =
      (∑ k ∈ Finset.range N, f (sortedMass r0 k)) +
        s * (1 - ∑ k ∈ Finset.range N, sortedMass r0 k) := by
    rw [← hsum_f.sum_add_tsum_nat_add N]
    congr 1
    have hcongr : (∑' k, f (sortedMass r0 (k + N))) = s * ∑' k, sortedMass r0 (k + N) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ htail (k + N) (Nat.le_add_left N k)
    have hrem : (∑' k, sortedMass r0 (k + N)) = 1 - ∑ k ∈ Finset.range N, sortedMass r0 k := by
      have hadd := (PaperLib.PMF.summable_sortedMass r0).sum_add_tsum_nat_add N
      linarith [tsum_sortedMass_eq_one r0]
    rw [hcongr, hrem]
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hsum_f, hreal_eq]

private lemma tsum_ofReal_concave_trunc_le {q : PMF Y} {p : PMF X} (h : MajorizedBy q p)
    {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g) (hg0 : g 0 = 0)
    (hg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑' k, ENNReal.ofReal (min ((g δ / δ) * sortedMass p k) (g (sortedMass p k))) ≤
      ∑' k, ENNReal.ofReal (g (sortedMass q k)) := by
  let s : ℝ := g δ / δ
  let f : ℝ → ℝ := fun t ↦ min (s * t) (g t)
  have hs0 : 0 ≤ s := div_nonneg (hg_nn δ ⟨hδ0.le, hδ1⟩) hδ0.le
  have hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht ↦
    le_min (mul_nonneg hs0 ht.1) (hg_nn t ht)
  have hf_eq_of_ge : ∀ t ∈ Set.Icc δ 1, f t = g t := fun t ht ↦ by
    have hsec := concaveOn_Icc_secant_le hg_conc hg0 hδ0 ht.1 ht.2
    exact min_eq_right (by dsimp only [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]; linarith)
  have hf_eq_of_le : ∀ t ∈ Set.Icc 0 δ, f t = s * t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [f, hg0]
    · have hsec := concaveOn_Icc_secant_le hg_conc hg0 ht0 ht.2 hδ1
      exact min_eq_left (by dsimp only [s]; rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]; linarith)
  have hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ le_min ?_ ?_⟩
    · calc
        a • f x + b • f y ≤ a • (s * x) + b • (s * y) :=
          add_le_add (smul_le_smul_of_nonneg_left (min_le_left _ _) ha)
            (smul_le_smul_of_nonneg_left (min_le_left _ _) hb)
        _ = s * (a • x + b • y) := by simp only [smul_eq_mul]; ring
    · exact (add_le_add (smul_le_smul_of_nonneg_left (min_le_right _ _) ha)
        (smul_le_smul_of_nonneg_left (min_le_right _ _) hb)).trans
        (hg_conc.2 hx hy ha hb hab)
  have hslope : ∀ ⦃b u : ℝ⦄, 0 ≤ b → b ≤ u → u ≤ 1 → f u - f b ≤ s * (u - b) := by
    intro b u hb hbu hu
    rcases le_or_gt b δ with hbδ | hδb
    · rw [hf_eq_of_le b ⟨hb, hbδ⟩]; linarith [min_le_left (s * u) (g u)]
    · rw [hf_eq_of_ge b ⟨hδb.le, hbu.trans hu⟩, hf_eq_of_ge u ⟨hδb.le.trans hbu, hu⟩]
      rcases hbu.eq_or_lt with rfl | hbu_lt
      · simp
      · have hud : 0 < u - δ := by linarith
        have hbd : 0 < b - δ := by linarith
        have hcombo : b = ((u - b) / (u - δ)) • δ + ((b - δ) / (u - δ)) • u := by
          simp only [smul_eq_mul]; field_simp; ring
        have hconc := hg_conc.2 ⟨hδ0.le, hδ1⟩ ⟨hδ0.le.trans (hδb.le.trans hbu), hu⟩
          (div_nonneg (sub_nonneg.mpr hbu_lt.le) hud.le) (div_nonneg hbd.le hud.le)
          (by field_simp; ring)
        rw [← hcombo, smul_eq_mul, smul_eq_mul] at hconc
        have hmul1 := mul_le_mul_of_nonneg_left hconc hud.le
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hud.ne', ← mul_assoc,
          mul_div_cancel₀ _ hud.ne'] at hmul1
        have hgb_le : g b - g δ ≤ s * (b - δ) := by
          have h1 : f b = g b := hf_eq_of_ge b ⟨hδb.le, hbu.trans hu⟩
          have h2 : f b ≤ s * b := min_le_left _ _
          have h3 : s * δ = g δ := div_mul_cancel₀ _ hδ0.ne'
          linarith
        have hstep2 := mul_le_mul_of_nonneg_left hgb_le (sub_nonneg.mpr hbu_lt.le)
        exact le_of_mul_le_mul_left (by linarith) hbd
  let N : ℕ := Nat.ceil δ⁻¹
  have hN_inv : (N + 1 : ℝ)⁻¹ ≤ δ :=
    inv_le_of_inv_le₀ hδ0 ((Nat.le_ceil δ⁻¹).trans (by linarith))
  have htail_p : ∀ k, N ≤ k → f (sortedMass p k) = s * sortedMass p k := fun k hk ↦
    hf_eq_of_le _ ⟨sortedMass_nonneg p k, (sortedMass_le_inv_succ p k).trans
      ((inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN_inv)⟩
  have htail_q : ∀ k, N ≤ k → f (sortedMass q k) = s * sortedMass q k := fun k hk ↦
    hf_eq_of_le _ ⟨sortedMass_nonneg q k, (sortedMass_le_inv_succ q k).trans
      ((inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans hN_inv)⟩
  refine (tsum_ofReal_linear_tail p f hf_nn s N htail_p).trans_le
    (le_trans (ENNReal.ofReal_le_ofReal ?_)
      ((tsum_ofReal_linear_tail q f hf_nn s N htail_q).symm.trans_le
        (tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))))
  obtain ⟨u, hxu, huy⟩ := (weaklySubmajorizedBy_sortedMass h N).exists_le_majorizedBy
  have huI : ∀ i : Fin N, u i ∈ Set.Icc (0 : ℝ) 1 :=
    huy.mem_of_convex (convex_Icc 0 1) fun i ↦ ⟨sortedMass_nonneg p i, sortedMass_le_one p i⟩
  have hkaramata : ∑ i : Fin N, f (sortedMass p i) ≤ ∑ i : Fin N, f (u i) :=
    huy.sum_comp_ge_of_concaveOn hf_conc fun i ↦ ⟨sortedMass_nonneg p i, sortedMass_le_one p i⟩
  have hdiff_le : ∑ i : Fin N, (f (u i) - f (sortedMass q i)) ≤
      ∑ i : Fin N, s * (u i - sortedMass q i) :=
    Finset.sum_le_sum fun i _ ↦ hslope (sortedMass_nonneg q i) (hxu i) (huI i).2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, huy.sum_eq] at hdiff_le
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (sortedMass p k))] at hkaramata
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (sortedMass q k)),
    Fin.sum_univ_eq_sum_range (sortedMass p), Fin.sum_univ_eq_sum_range (sortedMass q)] at hdiff_le
  linarith

private lemma ennreal_tsum_iSup_of_monotone {u : ℕ → ℕ → ℝ≥0∞}
    (hu : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → ∀ k : ℕ, u n₁ k ≤ u n₂ k) :
    ∑' k, ⨆ n, u n k = ⨆ n, ∑' k, u n k := by
  have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, ⨆ n, u n k = ⨆ n, ∑ k ∈ s, u n k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ih]
      refine le_antisymm ?_ (iSup_le fun n ↦
        add_le_add (le_iSup (fun m ↦ u m a) n) (le_iSup (fun m ↦ ∑ k ∈ s, u m k) n))
      rw [ENNReal.iSup_add]
      refine iSup_le fun n₁ ↦ ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun n₂ ↦ le_iSup_of_le (max n₁ n₂) ?_
      exact add_le_add (hu (le_max_left n₁ n₂) a)
        (Finset.sum_le_sum fun k _ ↦ hu (le_max_right n₁ n₂) k)
  rw [tsum_eq_iSup_sum]
  simp_rw [hfin]
  rw [iSup_comm]
  simp_rw [← tsum_eq_iSup_sum]

private lemma tsum_ofReal_concave_le_of_majorizedBy {q : PMF Y} {p : PMF X}
    (h : MajorizedBy q p) {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g) (hg0 : g 0 = 0)
    (hg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t) :
    ∑' k, ENNReal.ofReal (g (sortedMass p k)) ≤ ∑' k, ENNReal.ofReal (g (sortedMass q k)) := by
  let f_n : ℕ → ℝ → ℝ := fun n t ↦ min ((g ((n + 1 : ℝ)⁻¹) / (n + 1 : ℝ)⁻¹) * t) (g t)
  have hmono : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → ∀ k : ℕ,
      ENNReal.ofReal (f_n n₁ (sortedMass p k)) ≤ ENNReal.ofReal (f_n n₂ (sortedMass p k)) := by
    intro n₁ n₂ hn k
    refine ENNReal.ofReal_le_ofReal (min_le_min ?_ le_rfl)
    refine mul_le_mul_of_nonneg_right ?_ (sortedMass_nonneg p k)
    let δ₁ : ℝ := (n₁ + 1 : ℝ)⁻¹
    let δ₂ : ℝ := (n₂ + 1 : ℝ)⁻¹
    have hδ₂_pos : 0 < δ₂ := by positivity
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hδ₂₁ : δ₂ ≤ δ₁ :=
      inv_anti₀ (by positivity : (0 : ℝ) < n₁ + 1) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hδ₁_le : δ₁ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n₁)
    have hsec := concaveOn_Icc_secant_le hg_conc hg0 hδ₂_pos hδ₂₁ hδ₁_le
    rw [div_le_div_iff₀ hδ₁_pos hδ₂_pos]; linarith
  have hiSup : ∀ k, (⨆ n : ℕ, ENNReal.ofReal (f_n n (sortedMass p k))) =
      ENNReal.ofReal (g (sortedMass p k)) := by
    intro k
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    rcases (sortedMass_nonneg p k).eq_or_lt with hk0 | hk_pos
    · refine le_iSup_of_le 0 ?_; simp [f_n, ← hk0, hg0]
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hk_pos
      have hδ_le : (n + 1 : ℝ)⁻¹ ≤ sortedMass p k := by simpa [one_div] using hn.le
      have hδ_pos : 0 < (n + 1 : ℝ)⁻¹ := by positivity
      refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min ?_ le_rfl))
      have hsec := concaveOn_Icc_secant_le hg_conc hg0 hδ_pos hδ_le (sortedMass_le_one p k)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; linarith
  calc
    ∑' k, ENNReal.ofReal (g (sortedMass p k))
      = ∑' k, ⨆ n : ℕ, ENNReal.ofReal (f_n n (sortedMass p k)) :=
        tsum_congr fun k ↦ (hiSup k).symm
    _ = ⨆ n : ℕ, ∑' k, ENNReal.ofReal (f_n n (sortedMass p k)) :=
        ennreal_tsum_iSup_of_monotone hmono
    _ ≤ ∑' k, ENNReal.ofReal (g (sortedMass q k)) :=
        iSup_le fun n ↦ tsum_ofReal_concave_trunc_le h hg_conc hg0 hg_nn
          (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))

private lemma tsum_rpow_eq_tsum_ofReal_sortedMass {Z : Type*} (r0 : PMF Z) {s : ℝ} (hs : 0 < s) :
    (∑' z : Z, r0 z ^ s) = ∑' k, ENNReal.ofReal (sortedMass r0 k ^ s) := by
  have hcongr : (∑' z : Z, r0 z ^ s) = ∑' z : Z, ENNReal.ofReal ((r0 z).toReal ^ s) :=
    tsum_congr fun z ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le,
        ENNReal.ofReal_toReal (r0.apply_ne_top z)]
  rw [hcongr]
  exact (tsum_comp_sortedMass_eq r0 (fun t ↦ ENNReal.ofReal (t ^ s))
    (by simp [Real.zero_rpow hs.ne'])).symm

private lemma tsum_negMulLog_eq_tsum_ofReal_sortedMass {Z : Type*} (r0 : PMF Z) :
    (∑' z : Z, ENNReal.ofReal (-(r0 z).toReal * Real.log (r0 z).toReal)) =
      ∑' k, ENNReal.ofReal (Real.negMulLog (sortedMass r0 k)) := by
  have hcongr : (∑' z : Z, ENNReal.ofReal (-(r0 z).toReal * Real.log (r0 z).toReal)) =
      ∑' z : Z, ENNReal.ofReal (Real.negMulLog (r0 z).toReal) :=
    tsum_congr fun z ↦ by rw [Real.negMulLog_def]
  rw [hcongr]
  exact (tsum_comp_sortedMass_eq r0 (fun t ↦ ENNReal.ofReal (Real.negMulLog t))
    (by simp only [Real.negMulLog_zero, ENNReal.ofReal_zero])).symm

/-- **Schur-concavity of discrete Rényi entropy:** if `q` is majorized by `p`
(`PaperLib.PMF.MajorizedBy q p`), then `pmfRenyiEntropy α p ≤ pmfRenyiEntropy α q` for every
extended order `α ∈ [0, ∞]`. -/
theorem pmfRenyiEntropy_le_of_majorizedBy {q : PMF Y} {p : PMF X}
    (h : MajorizedBy q p) (α : ℝ≥0∞) :
    pmfRenyiEntropy α p ≤ pmfRenyiEntropy α q := by
  by_cases h0 : α = 0
  · subst h0
    rw [pmfRenyiEntropy_zero, pmfRenyiEntropy_zero, pmfHartleyEntropy_def, pmfHartleyEntropy_def]
    refine EReal.toENNReal_le_toENNReal (ENNReal.log_monotone (ENat.toENNReal_mono ?_))
    rcases eq_or_ne q.support.encard ⊤ with htop | hne
    · simp [htop]
    · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hr, ← sortedMass_eq_zero_iff_support_encard_le p r]
      have hsum_q : ∑ j ∈ Finset.range r, sortedMass q j = 1 := by
        rw [← tsum_sortedMass_eq_one q]
        exact (tsum_eq_sum fun j hj ↦ sortedMass_eq_zero_of_support_encard_le q
          (hr ▸ by exact_mod_cast (by simpa using hj : r ≤ j))).symm
      have hsum_ge : 1 ≤ ∑ j ∈ Finset.range r, sortedMass p j := hsum_q ▸ h r
      have hsum_succ : (∑ j ∈ Finset.range r, sortedMass p j) + sortedMass p r ≤ 1 := by
        rw [← Finset.sum_range_succ, ← tsum_sortedMass_eq_one p]
        exact (PaperLib.PMF.summable_sortedMass p).sum_le_tsum (Finset.range (r + 1))
          fun j _ ↦ sortedMass_nonneg p j
      linarith [sortedMass_nonneg p r]
  by_cases h1 : α = 1
  · subst h1
    rw [pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfShannonEntropy_def, pmfShannonEntropy_def,
      tsum_negMulLog_eq_tsum_ofReal_sortedMass p, tsum_negMulLog_eq_tsum_ofReal_sortedMass q]
    exact tsum_ofReal_concave_le_of_majorizedBy h
      (Real.concaveOn_negMulLog.subset Set.Icc_subset_Ici_self (convex_Icc 0 1))
      Real.negMulLog_zero (fun _ ht ↦ Real.negMulLog_nonneg ht.1 ht.2)
  by_cases htop : α = ∞
  · subst htop
    rw [pmfRenyiEntropy_top, pmfRenyiEntropy_top, pmfMinEntropy_def, pmfMinEntropy_def,
      iSup_eq_ofReal_sortedMass_zero p, iSup_eq_ofReal_sortedMass_zero q]
    refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone ?_))
    exact ENNReal.ofReal_le_ofReal (by simpa using h 1)
  have hr0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
  have hr1 : α.toReal ≠ 1 := fun heq ↦
    h1 (by rw [← ENNReal.ofReal_toReal htop, heq, ENNReal.ofReal_one])
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, pmfRenyiEntropy_of_ne h0 h1 htop,
    tsum_rpow_eq_tsum_ofReal_sortedMass p hr0, tsum_rpow_eq_tsum_ofReal_sortedMass q hr0]
  refine EReal.toENNReal_le_toENNReal ?_
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · have hsum_le : ∑' k, ENNReal.ofReal (sortedMass p k ^ α.toReal) ≤
        ∑' k, ENNReal.ofReal (sortedMass q k ^ α.toReal) :=
      tsum_ofReal_concave_le_of_majorizedBy h
        ((Real.concaveOn_rpow hr0.le hr_lt.le).subset Set.Icc_subset_Ici_self (convex_Icc 0 1))
        (Real.zero_rpow hr0.ne') (fun _ ht ↦ Real.rpow_nonneg ht.1 α.toReal)
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hsum_le)
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (sub_pos.mpr hr_lt).le))
  · have hsum_le : ∑' k, ENNReal.ofReal (sortedMass q k ^ α.toReal) ≤
        ∑' k, ENNReal.ofReal (sortedMass p k ^ α.toReal) :=
      tsum_ofReal_sortedMass_rpow_le_of_one_lt h hr_gt
    rw [mul_comm (((1 - α.toReal)⁻¹ : ℝ) : EReal), mul_comm (((1 - α.toReal)⁻¹ : ℝ) : EReal)]
    exact EReal.mul_le_mul_of_nonpos_right (ENNReal.log_monotone hsum_le)
      (EReal.coe_nonpos.mpr (inv_nonpos.mpr (sub_nonpos.mpr hr_gt.le)))

/-- **Schur-concavity of base-2 discrete Rényi entropy:** if `q` is majorized by `p`
(`PaperLib.PMF.MajorizedBy q p`), then `pmfRenyiEntropyBits α p ≤ pmfRenyiEntropyBits α q` for every
extended order `α ∈ [0, ∞]`. -/
theorem pmfRenyiEntropyBits_le_of_majorizedBy {q : PMF Y} {p : PMF X}
    (h : MajorizedBy q p) (α : ℝ≥0∞) :
    pmfRenyiEntropyBits α p ≤ pmfRenyiEntropyBits α q := by
  rw [pmfRenyiEntropyBits_def, pmfRenyiEntropyBits_def]
  exact mul_le_mul_of_nonneg_left (pmfRenyiEntropy_le_of_majorizedBy h α) zero_le

end SchurConcavity

end PaperLib.InformationTheory

/-! ### 4. Information-Spectrum Order and Connection to Majorization -/

namespace PaperLib.PMF

section InfoSpectrumOrder

variable {X Y Z : Type*}

/-- Information-spectrum stochastic-dominance preorder `q ≺_i p`
(`PaperLib.PMF.InfoSpectrumLe q p`): `pmfSpectrumStrict p t ≤ pmfSpectrumStrict q t` for all
`t ≥ 0`. -/
@[expose] def InfoSpectrumLe (q : PMF Y) (p : PMF X) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    PaperLib.InformationTheory.pmfSpectrumStrict p t ≤
      PaperLib.InformationTheory.pmfSpectrumStrict q t

/-- Definitional unfolding of `PaperLib.PMF.InfoSpectrumLe`. -/
lemma infoSpectrumLe_def (q : PMF Y) (p : PMF X) :
    InfoSpectrumLe q p ↔
      ∀ t : ℝ, 0 ≤ t →
        PaperLib.InformationTheory.pmfSpectrumStrict p t ≤
          PaperLib.InformationTheory.pmfSpectrumStrict q t :=
  Iff.rfl

/-- Simp/grind unfolding of `PaperLib.PMF.InfoSpectrumLe`. -/
@[grind =]
lemma infoSpectrumLe_iff (q : PMF Y) (p : PMF X) :
    InfoSpectrumLe q p ↔
      ∀ t : ℝ, 0 ≤ t →
        PaperLib.InformationTheory.pmfSpectrumStrict p t ≤
          PaperLib.InformationTheory.pmfSpectrumStrict q t :=
  Iff.rfl

/-- Reflexivity of `PaperLib.PMF.InfoSpectrumLe`. -/
theorem infoSpectrumLe_refl (p : PMF X) : InfoSpectrumLe p p := fun _ _ ↦ le_rfl

/-- Transitivity of `PaperLib.PMF.InfoSpectrumLe`. -/
@[trans]
theorem infoSpectrumLe_trans {r : PMF Z} {q : PMF Y} {p : PMF X}
    (hrq : InfoSpectrumLe r q) (hqp : InfoSpectrumLe q p) : InfoSpectrumLe r p := fun t ht ↦
  (hqp t ht).trans (hrq t ht)

private lemma strict_add_upperTail_eq_one (r : PMF Z) {t : ℝ} (ht : 0 ≤ t) :
    PaperLib.InformationTheory.pmfSpectrumStrict r t +
      (∑' z, if (2 : ℝ) ^ (-t) ≤ (r z).toReal then r z else 0) = 1 := by
  classical
  rw [PaperLib.InformationTheory.pmfSpectrumStrict_eq_tsum_lt ht r, ← tsum_add]
  refine (tsum_congr fun z ↦ ?_).trans r.tsum_coe
  rcases lt_or_ge (r z).toReal ((2 : ℝ) ^ (-t)) with hlt | hge
  · simp [hlt, hlt.not_ge]
  · simp [hge, hge.not_gt]

private lemma upperTail_eq_one_sub_strict (r : PMF Z) {t : ℝ} (ht : 0 ≤ t) :
    (∑' z, if (2 : ℝ) ^ (-t) ≤ (r z).toReal then r z else 0) =
      1 - PaperLib.InformationTheory.pmfSpectrumStrict r t :=
  (ENNReal.sub_eq_of_eq_add
    ((PaperLib.InformationTheory.pmfSpectrumStrict_le_one r t).trans_lt ENNReal.one_lt_top).ne
    (add_comm (PaperLib.InformationTheory.pmfSpectrumStrict r t) _ ▸
      strict_add_upperTail_eq_one r ht).symm).symm

/-- Upper-tail threshold characterization of `PaperLib.PMF.InfoSpectrumLe`: `q ≺_i p` if and only if
for every threshold `u ∈ (0, 1]`, the total `q`-mass of atoms `≥ u` is at most the total `p`-mass
of atoms `≥ u`. -/
theorem infoSpectrumLe_iff_upperTail (q : PMF Y) (p : PMF X) :
    InfoSpectrumLe q p ↔
      ∀ u : ℝ, 0 < u → u ≤ 1 →
        (∑' y, if u ≤ (q y).toReal then q y else 0) ≤
          ∑' x, if u ≤ (p x).toReal then p x else 0 := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [infoSpectrumLe_def]
  constructor
  · intro h u hu0 hu1
    let t : ℝ := -Real.log u / Real.log 2
    have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hu0.le hu1)) hlog2.le
    have hpow : (2 : ℝ) ^ (-t) = u := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have harg : Real.log 2 * -t = Real.log u := by dsimp only [t]; field_simp
      rw [harg, Real.exp_log hu0]
    have hq_eq := upperTail_eq_one_sub_strict q ht
    have hp_eq := upperTail_eq_one_sub_strict p ht
    rw [hpow] at hq_eq hp_eq
    rw [hq_eq, hp_eq]
    exact tsub_le_tsub_left (h t ht) 1
  · intro h t ht
    let u : ℝ := (2 : ℝ) ^ (-t)
    have hu0 : 0 < u := Real.rpow_pos_of_pos (by norm_num) (-t)
    have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr ht)
    have hu := h u hu0 hu1
    have hq_part := strict_add_upperTail_eq_one q ht
    have hp_part := strict_add_upperTail_eq_one p ht
    change PaperLib.InformationTheory.pmfSpectrumStrict q t +
        (∑' y, if u ≤ (q y).toReal then q y else 0) = 1 at hq_part
    change PaperLib.InformationTheory.pmfSpectrumStrict p t +
        (∑' x, if u ≤ (p x).toReal then p x else 0) = 1 at hp_part
    have hp_tail_ne_top : (∑' x, if u ≤ (p x).toReal then p x else 0) ≠ ∞ := by
      have hle1 : (∑' x, if u ≤ (p x).toReal then p x else 0) ≤ ∑' x, p x :=
        tsum_le_tsum fun x ↦ by split_ifs <;> simp
      exact ((hle1.trans_eq p.tsum_coe).trans_lt ENNReal.one_lt_top).ne
    have hq_tail_ne_top : (∑' y, if u ≤ (q y).toReal then q y else 0) ≠ ∞ :=
      ne_top_of_le_ne_top hp_tail_ne_top hu
    rw [(ENNReal.sub_eq_of_eq_add hp_tail_ne_top hp_part.symm).symm,
      (ENNReal.sub_eq_of_eq_add hq_tail_ne_top hq_part.symm).symm]
    exact tsub_le_tsub_left hu 1

private lemma tsum_ite_le_eq_sortedMass (r0 : PMF Z) {u : ℝ} (hu : 0 < u) :
    (∑' z, if u ≤ (r0 z).toReal then r0 z else 0) =
      ∑' j, if u ≤ sortedMass r0 j then ENNReal.ofReal (sortedMass r0 j) else 0 := by
  classical
  let f : ℝ → ℝ≥0∞ := fun t ↦ if u ≤ t then ENNReal.ofReal t else 0
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    split_ifs with h0
    · exact absurd h0 hu.not_ge
    · rfl
  have hcongr : (∑' z, if u ≤ (r0 z).toReal then r0 z else 0) = ∑' z, f (r0 z).toReal :=
    tsum_congr fun z ↦ by
      by_cases hz : u ≤ (r0 z).toReal
      · simp [f, hz, ENNReal.ofReal_toReal (r0.apply_ne_top z)]
      · simp [f, hz]
  rw [hcongr, ← tsum_comp_sortedMass_eq r0 f hf0]

/-- **Information-spectrum order implies majorization (`q ≺_i p → q ≺_m p`):** proved by induction
on `k` via the upper-tail threshold characterization. -/
theorem InfoSpectrumLe.majorizedBy {q : PMF Y} {p : PMF X} (h : InfoSpectrumLe q p) :
    MajorizedBy q p := by
  classical
  rw [majorizedBy_def]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rcases le_or_gt (sortedMass q k) (sortedMass p k) with hle | hlt
    · exact add_le_add ih hle
    · let u : ℝ := sortedMass q k
      have hu0 : 0 < u := (sortedMass_nonneg p k).trans_lt hlt
      have htail := (infoSpectrumLe_iff_upperTail q p).mp h u hu0 (sortedMass_le_one q k)
      have hq_lower : (∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (sortedMass q j)) ≤
          ∑' j, if u ≤ sortedMass q j then ENNReal.ofReal (sortedMass q j) else 0 := by
        have hcongr : (∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (sortedMass q j)) =
            ∑ j ∈ Finset.range (k + 1),
              if u ≤ sortedMass q j then ENNReal.ofReal (sortedMass q j) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have huj : u ≤ sortedMass q j :=
              sortedMass_antitone q (by rw [Finset.mem_range] at hj; omega)
            simp [huj]
        rw [hcongr]
        exact sum_le_tsum (Finset.range (k + 1))
      have hp_upper : (∑' i, if u ≤ sortedMass p i then ENNReal.ofReal (sortedMass p i) else 0) ≤
          ∑ i ∈ Finset.range k, ENNReal.ofReal (sortedMass p i) := by
        rw [tsum_eq_sum (s := Finset.range k) fun i hi ↦ ?_]
        · exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
        · rw [Finset.mem_range, not_lt] at hi
          have hnot : ¬ (u ≤ sortedMass p i) := ((sortedMass_antitone p hi).trans_lt hlt).not_ge
          by_cases h' : u ≤ sortedMass p i
          · exact absurd h' hnot
          · simp [h']
      have henn_le : (∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (sortedMass q j)) ≤
          ∑ i ∈ Finset.range k, ENNReal.ofReal (sortedMass p i) :=
        (hq_lower.trans_eq (tsum_ite_le_eq_sortedMass q hu0).symm).trans
          (htail.trans ((tsum_ite_le_eq_sortedMass p hu0).trans_le hp_upper))
      have hreal_le : (∑ j ∈ Finset.range (k + 1), sortedMass q j) ≤
          ∑ i ∈ Finset.range k, sortedMass p i := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sortedMass_nonneg q j),
          ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sortedMass_nonneg p i)] at henn_le
        exact (ENNReal.ofReal_le_ofReal_iff
          (Finset.sum_nonneg fun i _ ↦ sortedMass_nonneg p i)).mp henn_le
      rw [Finset.sum_range_succ] at hreal_le
      linarith [sortedMass_nonneg p k]

end InfoSpectrumOrder

end PaperLib.PMF

namespace PaperLib.InformationTheory

open PaperLib.PMF

/-- Base-2 Rényi entropy monotonicity under the information-spectrum order: if `InfoSpectrumLe q p`,
then `pmfRenyiEntropyBits α p ≤ pmfRenyiEntropyBits α q` for all `α ∈ [0, ∞]`. -/
theorem pmfRenyiEntropyBits_le_of_infoSpectrumLe {X Y : Type*} {q : PMF Y} {p : PMF X}
    (h : InfoSpectrumLe q p) (α : ℝ≥0∞) :
    pmfRenyiEntropyBits α p ≤ pmfRenyiEntropyBits α q :=
  pmfRenyiEntropyBits_le_of_majorizedBy h.majorizedBy α

private lemma sortedMass_fin3_eq (p : PMF (Fin 3)) (v : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, (p i).toReal = v i)
    (hv : v 1 ≤ v 0 ∧ v 2 ≤ v 1) (i : Fin 3) : sortedMass p i = v i := by
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have h1 := sortedMass_eq_decSort_of_fintype p e (e.symm i)
  have hanti : Antitone (fun j : Fin (Fintype.card (Fin 3)) ↦ (p (e j)).toReal) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [Fintype.card_fin] at ha hb
    simp_rw [hp]
    interval_cases a <;> interval_cases b <;> simp_all [e]; linarith
  rw [TauCeti.decSort_eq_self_of_antitone hanti] at h1
  dsimp only at h1
  rw [e.apply_symm_apply, hp] at h1
  exact h1

/-- **Strict fineness of information-spectrum order over majorization:** on `Fin 3`,
`p = [1/2, 3/10, 1/5]` and `q = [2/5, 2/5, 1/5]` satisfy `MajorizedBy q p` yet
`¬ InfoSpectrumLe q p`. -/
theorem exists_majorizedBy_not_infoSpectrumLe :
    ∃ p q : PMF (Fin 3), MajorizedBy q p ∧ ¬ InfoSpectrumLe q p := by
  let vp : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]
  let vq : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]
  have hvp_nn : ∀ i : Fin 3, 0 ≤ vp i := fun i ↦ by fin_cases i <;> norm_num [vp]
  have hvq_nn : ∀ i : Fin 3, 0 ≤ vq i := fun i ↦ by fin_cases i <;> norm_num [vq]
  have hwp_sum : ∑ i : Fin 3, ENNReal.ofReal (vp i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hvp_nn i]; norm_num [vp, Fin.sum_univ_three]
  have hwq_sum : ∑ i : Fin 3, ENNReal.ofReal (vq i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hvq_nn i]; norm_num [vq, Fin.sum_univ_three]
  let p : PMF (Fin 3) := _root_.PMF.ofFintype (fun i ↦ ENNReal.ofReal (vp i)) hwp_sum
  let q : PMF (Fin 3) := _root_.PMF.ofFintype (fun i ↦ ENNReal.ofReal (vq i)) hwq_sum
  have hp_eval : ∀ i : Fin 3, (p i).toReal = vp i := fun i ↦ ENNReal.toReal_ofReal (hvp_nn i)
  have hq_eval : ∀ i : Fin 3, (q i).toReal = vq i := fun i ↦ ENNReal.toReal_ofReal (hvq_nn i)
  have hp_sort := sortedMass_fin3_eq p vp hp_eval (by norm_num [vp])
  have hq_sort := sortedMass_fin3_eq q vq hq_eval (by norm_num [vq])
  have hmaj : MajorizedBy q p := by
    rw [PaperLib.PMF.majorizedBy_def]
    intro k
    rcases k with _ | _ | _ | k
    · simp
    · have hq0 := hq_sort 0; have hp0 := hp_sort 0
      dsimp only [Fin.val_zero, vq, vp] at hq0 hp0
      simp only [zero_add, Finset.sum_range_one, hq0, hp0]; norm_num
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hq0 := hq_sort 0; have hq1 := hq_sort 1
      have hp0 := hp_sort 0; have hp1 := hp_sort 1
      dsimp only [Fin.val_zero, Fin.val_one] at hq0 hq1 hp0 hp1
      rw [hq0, hq1, hp0, hp1]; norm_num [vq, vp]
    · have hsum_q : ∑ i ∈ Finset.range (k + 3), sortedMass q i = 1 := by
        rw [← tsum_sortedMass_eq_one q]
        refine (tsum_eq_sum fun j hj ↦ sortedMass_eq_zero_of_card_le q ?_).symm
        rw [Finset.mem_range, not_lt] at hj; simpa using (by omega : 3 ≤ j)
      have hsum_p : ∑ i ∈ Finset.range (k + 3), sortedMass p i = 1 := by
        rw [← tsum_sortedMass_eq_one p]
        refine (tsum_eq_sum fun j hj ↦ sortedMass_eq_zero_of_card_le p ?_).symm
        rw [Finset.mem_range, not_lt] at hj; simpa using (by omega : 3 ≤ j)
      rw [hsum_q, hsum_p]
  have hnot : ¬ InfoSpectrumLe q p := by
    rw [PaperLib.PMF.infoSpectrumLe_iff_upperTail]
    push Not
    refine ⟨7 / 20, by norm_num, by norm_num, ?_⟩
    rw [tsum_fintype, tsum_fintype, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hq_eval, hp_eval, vq, vp, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    simp only [p, q, _root_.PMF.ofFintype_apply, vp, vq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  exact ⟨p, q, hmaj, hnot⟩

end PaperLib.InformationTheory

end

end

/-! ### 5. Majorization Greatest Lower Bound (Cicalese–Vaccaro Meet) -/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Finset Filter

namespace PaperLib.PMF

section MajorizationGLB

variable {ι : Type*} {S : ι → Type*}

private def glbPrefix (P : ∀ i, PMF (S i)) (k : ℕ) : ℝ :=
  ⨅ i : ι, ∑ j ∈ Finset.range k, sortedMass (P i) j

private def glbMass (P : ∀ i, PMF (S i)) (k : ℕ) : ℝ :=
  glbPrefix P (k + 1) - glbPrefix P k

private lemma glbPrefix_zero [Nonempty ι] (P : ∀ i, PMF (S i)) : glbPrefix P 0 = 0 := by
  simp [glbPrefix]

private lemma glbPrefix_attained [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    ∃ i₀ : ι, glbPrefix P k = ∑ j ∈ Finset.range k, sortedMass (P i₀) j := by
  have _ := Fintype.ofFinite ι
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image
    (fun i : ι ↦ ∑ j ∈ Finset.range k, sortedMass (P i) j) Finset.univ_nonempty
  have hbdd : BddBelow (Set.range fun i : ι ↦ ∑ j ∈ Finset.range k, sortedMass (P i) j) :=
    ⟨∑ j ∈ Finset.range k, sortedMass (P i₀) j,
      fun _ ⟨i, hi⟩ ↦ hi ▸ hi₀ i (Finset.mem_univ i)⟩
  exact ⟨i₀, le_antisymm (ciInf_le hbdd i₀) (le_ciInf fun i ↦ hi₀ i (Finset.mem_univ i))⟩

private lemma glbPrefix_le (P : ∀ i, PMF (S i)) (k : ℕ) (i : ι) :
    glbPrefix P k ≤ ∑ j ∈ Finset.range k, sortedMass (P i) j :=
  ciInf_le ⟨0, fun _ ⟨i', hi'⟩ ↦ hi' ▸ Finset.sum_nonneg fun _ _ ↦ sortedMass_nonneg (P i') _⟩ i

private lemma glbMass_nonneg [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    0 ≤ glbMass P k := by
  obtain ⟨i₀, hS₁⟩ := glbPrefix_attained P (k + 1)
  have hS₀ := glbPrefix_le P k i₀
  have hsub := Finset.sum_range_succ (sortedMass (P i₀)) k
  dsimp only [glbMass]; linarith [sortedMass_nonneg (P i₀) k]

private lemma glbMass_antitone [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i)) :
    Antitone (glbMass P) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨i₀, hS₁⟩ := glbPrefix_attained P (k + 1)
  have hS₀ := glbPrefix_le P k i₀
  have hS₂ := glbPrefix_le P (k + 2) i₀
  have hsum1 := Finset.sum_range_succ (sortedMass (P i₀)) (k + 1)
  have hsum0 := Finset.sum_range_succ (sortedMass (P i₀)) k
  dsimp only [glbMass]
  linarith [sortedMass_antitone (P i₀) (Nat.le_succ k)]

private lemma sum_range_glbMass [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    ∑ j ∈ Finset.range k, glbMass P j = glbPrefix P k := by
  simp only [glbMass]
  rw [Finset.sum_range_sub (glbPrefix P) k, glbPrefix_zero, sub_zero]

private lemma tendsto_glbPrefix [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i)) :
    Tendsto (glbPrefix P) atTop (𝓝 1) := by
  have _ := Fintype.ofFinite ι
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hi : ∀ i : ι, ∃ N : ℕ, 1 - ε < ∑ j ∈ Finset.range N, sortedMass (P i) j := by
    intro i
    have ht := (PaperLib.PMF.summable_sortedMass (P i)).hasSum.tendsto_sum_nat
    rw [tsum_sortedMass_eq_one (P i)] at ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hN'
    exact ⟨N, by linarith⟩
  choose N hN using hi
  refine ⟨Finset.univ.sup N, fun n hn ↦ ?_⟩
  have hle1 : glbPrefix P n ≤ 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (glbPrefix_le P n i₀).trans (tsum_sortedMass_eq_one (P i₀) ▸
      (PaperLib.PMF.summable_sortedMass (P i₀)).sum_le_tsum (Finset.range n)
        fun _ _ ↦ sortedMass_nonneg (P i₀) _)
  have hgt : 1 - ε < glbPrefix P n := by
    obtain ⟨i₀, hi₀⟩ := glbPrefix_attained P n
    rw [hi₀]
    exact (hN i₀).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono ((Finset.le_sup (Finset.mem_univ i₀)).trans hn))
      fun _ _ _ ↦ sortedMass_nonneg (P i₀) _)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma hasSum_glbMass [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i)) :
    HasSum (fun k ↦ ENNReal.ofReal (glbMass P k)) 1 := by
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have hcongr : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ENNReal.ofReal (glbMass P k)) =
      fun n : ℕ ↦ ENNReal.ofReal (glbPrefix P n) := by
    ext n
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ glbMass_nonneg P k), sum_range_glbMass]
  rw [hcongr, ← ENNReal.ofReal_one]
  exact ENNReal.tendsto_ofReal (tendsto_glbPrefix P)

/-- Cicalese–Vaccaro greatest lower bound in the majorization order: given a nonempty finite family
`P : ∀ i, PMF (S i)` of discrete distributions on arbitrary alphabets,
`PaperLib.PMF.majorizationGLB P : PMF ℕ` is the canonical decreasing distribution whose partial sums
of sorted masses equal `k ↦ ⨅ i, ∑ j < k, sortedMass (P i) j`. -/
def majorizationGLB [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (glbMass P k), hasSum_glbMass P⟩

/-- Pointwise evaluation of `PaperLib.PMF.majorizationGLB P`. -/
@[simp]
theorem majorizationGLB_apply [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    majorizationGLB P k =
      ENNReal.ofReal ((⨅ i : ι, ∑ j ∈ Finset.range (k + 1), sortedMass (P i) j) -
        (⨅ i : ι, ∑ j ∈ Finset.range k, sortedMass (P i) j)) := by
  rw [majorizationGLB]
  rfl

/-- Exact decreasing mass rearrangement of `PaperLib.PMF.majorizationGLB P`: its `k`-th sorted mass
equals `(⨅ i, ∑ j < k + 1, sortedMass (P i) j) - (⨅ i, ∑ j < k, sortedMass (P i) j)`. -/
theorem majorizationGLB_sortedMass [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (k : ℕ) :
    sortedMass (majorizationGLB P) k =
      (⨅ i : ι, ∑ j ∈ Finset.range (k + 1), sortedMass (P i) j) -
        (⨅ i : ι, ∑ j ∈ Finset.range k, sortedMass (P i) j) := by
  change sortedMass (majorizationGLB P) k = glbMass P k
  have hreal : ∀ n : ℕ, (majorizationGLB P n).toReal = glbMass P n := fun n ↦ by
    rw [majorizationGLB_apply]; exact ENNReal.toReal_ofReal (glbMass_nonneg P n)
  have hiff : ∀ {u : ℝ}, 0 < u → (u ≤ sortedMass (majorizationGLB P) k ↔ u ≤ glbMass P k) := by
    intro u hu
    rw [le_sortedMass_iff_of_pos (majorizationGLB P) k hu]
    simp_rw [hreal]
    refine ⟨fun hcard ↦ ?_, fun huk ↦ ?_⟩
    · by_contra hlt; rw [not_le] at hlt
      have hsub : {n : ℕ | u ≤ glbMass P n} ⊆ (Finset.range k : Set ℕ) := fun n hn ↦ by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hkn; rw [not_lt] at hkn
        have hnu : u ≤ glbMass P n := hn
        linarith [glbMass_antitone P hkn]
      have hle_k := (Set.encard_le_encard hsub).trans_eq
        (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range])
      have hcontra' : k + 1 ≤ k := by exact_mod_cast hcard.trans hle_k
      omega
    · have hsub : (Finset.range (k + 1) : Set ℕ) ⊆ {n : ℕ | u ≤ glbMass P n} := fun n hn ↦ by
        rw [Finset.coe_range, Set.mem_Iio] at hn; exact huk.trans (glbMass_antitone P (by omega))
      exact (by simp : (k + 1 : ℕ∞) = ((Finset.range (k + 1)).card : ℕ∞)).trans_le
        ((Set.encard_coe_eq_coe_finsetCard _).symm.trans_le (Set.encard_le_encard hsub))
  rcases (glbMass_nonneg P k).eq_or_lt with hm0 | hm_pos
  · rw [← hm0]
    rcases (sortedMass_nonneg (majorizationGLB P) k).eq_or_lt with hs0 | hs_pos
    · exact hs0.symm
    · linarith [(hiff hs_pos).mp le_rfl]
  · have h1 : glbMass P k ≤ sortedMass (majorizationGLB P) k := (hiff hm_pos).mpr le_rfl
    exact le_antisymm ((hiff (hm_pos.trans_le h1)).mp le_rfl) h1

private lemma sum_range_majorizationGLB_sortedMass [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (k : ℕ) :
    ∑ j ∈ Finset.range k, sortedMass (majorizationGLB P) j =
      ⨅ i : ι, ∑ j ∈ Finset.range k, sortedMass (P i) j := by
  simp_rw [majorizationGLB_sortedMass]
  exact sum_range_glbMass P k

/-- `PaperLib.PMF.majorizationGLB P` is a lower bound for every `P i` in the majorization order. -/
theorem majorizationGLB_majorizedBy [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i)) (i : ι) :
    MajorizedBy (majorizationGLB P) (P i) := fun k ↦ by
  rw [sum_range_majorizationGLB_sortedMass]
  exact glbPrefix_le P k i

/-- Universality of `PaperLib.PMF.majorizationGLB P`: any distribution `r` majorized by every `P i`
is majorized by `PaperLib.PMF.majorizationGLB P`. -/
theorem majorizedBy_majorizationGLB [Fintype ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    {Y : Type*} {r : PMF Y} (hr : ∀ i, MajorizedBy r (P i)) :
    MajorizedBy r (majorizationGLB P) := fun k ↦ by
  rw [sum_range_majorizationGLB_sortedMass]
  exact le_ciInf fun i ↦ hr i k

/-- Sharp support cardinality bound for `PaperLib.PMF.majorizationGLB P`: when each `P i` has finite
support, `(majorizationGLB P).support.ncard ≤ Finset.univ.sup fun i ↦ (P i).support.ncard`. -/
theorem majorizationGLB_support_ncard_le_sup [Fintype ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite) :
    (majorizationGLB P).support.ncard ≤ Finset.univ.sup fun i : ι ↦ (P i).support.ncard := by
  classical
  let K : ℕ := Finset.univ.sup fun i : ι ↦ (P i).support.ncard
  have hsupp_sub : (majorizationGLB P).support ⊆ (Finset.range K : Set ℕ) := by
    intro k hk; rw [Finset.coe_range, Set.mem_Iio]
    by_contra hKk; rw [not_lt] at hKk
    have hi_one : ∀ (m : ℕ), K ≤ m → ∀ i : ι, ∑ j ∈ Finset.range m, sortedMass (P i) j = 1 := by
      intro m hm i; rw [← tsum_sortedMass_eq_one (P i)]
      refine (tsum_eq_sum fun j hj ↦ sortedMass_eq_zero_of_support_encard_le (P i) ?_).symm
      rw [Finset.mem_range, not_lt] at hj
      rw [(hfin i).encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ (hfin i)]
      exact_mod_cast ((Finset.le_sup (f := fun i' : ι ↦ (P i').support.ncard)
        (Finset.mem_univ i)).trans (hm.trans hj))
    have hzero : majorizationGLB P k = 0 := by
      rw [majorizationGLB_apply, show (⨅ i : ι, ∑ j ∈ Finset.range (k + 1), sortedMass (P i) j) = 1
        by simp [hi_one (k + 1) (hKk.trans (Nat.le_succ k))],
        show (⨅ i : ι, ∑ j ∈ Finset.range k, sortedMass (P i) j) = 1 by simp [hi_one k hKk],
        sub_self, ENNReal.ofReal_zero]
    exact ((majorizationGLB P).mem_support_iff k).mp hk hzero
  exact (Set.ncard_le_ncard hsupp_sub (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Finset.card_range])

/-- Support cardinality sum bound for `PaperLib.PMF.majorizationGLB P` on finite alphabets:
`(majorizationGLB P).support.ncard ≤ ∑ i, (P i).support.ncard`. -/
theorem majorizationGLB_support_card_le [Fintype ι] [Nonempty ι] [∀ i, Finite (S i)]
    (P : ∀ i, PMF (S i)) :
    (majorizationGLB P).support.ncard ≤ ∑ i, (P i).support.ncard :=
  (majorizationGLB_support_ncard_le_sup P fun i ↦ Set.toFinite (P i).support).trans
    (Finset.sup_le fun i _ ↦ Finset.single_le_sum
      (f := fun i' : ι ↦ (P i').support.ncard) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

end MajorizationGLB

end PaperLib.PMF

end

end
