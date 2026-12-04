/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Majorization

/-!
# Subset-Domination Criteria and Entropy Corollaries for PMF Majorization

This module builds on the canonical decreasing mass rearrangement `PaperLib.PMF.sortedMass`,
majorization preorder `PaperLib.PMF.MajorizedBy`, and Rényi-entropy Schur concavity
`PaperLib.InformationTheory.pmfRenyiEntropy_le_of_majorizedBy` in
`PaperLib.InformationTheory.Entropy.InformationSpectrum.Majorization` to provide a combinatorial
subset-domination criterion for majorization, mode and support-cardinality bounds, Schur concavity
of discrete Shannon entropies, and separation/incomparability witnesses.

All results are proved under standard Lean axioms.

## Main results

- `PMF.sum_toReal_le_sum_range_sortedMass`: for any `p : PMF X` and finite subset `V : Finset X`,
  $\sum_{x \in V} p(x) \le \sum_{i < |V|} p^{\downarrow}_i$.
- `PMF.exists_subset_sum_toReal_eq_sum_range_sortedMass`: when `q.support ⊆ S`, every $k$-th
  prefix sum of `PaperLib.PMF.sortedMass q` is attained by a subset `U ⊆ S` of size at most $k$.
- `PMF.majorizedBy_of_forall_sum_le`: combinatorial subset-domination criterion for
  `PaperLib.PMF.MajorizedBy q p`.
- `PMF.sortedMass_zero_eq_iSup_toReal`: $p^{\downarrow}_0 = \sup_x p(x)$.
- `PMF.MajorizedBy.iSup_toReal_le` and `PMF.MajorizedBy.iSup_le`: mode domination
  $\sup_y q(y) \le \sup_x p(x)$ in `ℝ` and `ℝ≥0∞`.
- `PMF.MajorizedBy.support_encard_ge`: support-cardinality domination
  $|\mathrm{supp}(p)| \le |\mathrm{supp}(q)|$ for arbitrary supports.
- `PMF.MajorizedBy.pmfShannonEntropy_ge`, `PMF.MajorizedBy.pmfShannonEntropyReal_ge`, and
  `PMF.MajorizedBy.pmfEntropyBase_ge`: Schur concavity of extended, real, and base-$D$ discrete
  Shannon entropies.
- `InformationTheory.exists_bool_majorizedBy_strict_entropy`: strict Shannon-entropy separation
  and full-range Rényi monotonicity on `Bool`.
- `InformationTheory.exists_fin_three_not_majorizedBy`: incomparable distributions on `Fin 3`.

## References

- Albert W. Marshall, Ingram Olkin, and Barry C. Arnold,
  *Inequalities: Theory of Majorization and Its Applications*, 2nd ed., Springer, New York, 2011,
  doi:10.1007/978-0-387-68276-1.
- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.

## Tags

majorization, probability mass function, Shannon entropy, Schur concavity, decreasing rearrangement
-/

public section

noncomputable section

open scoped BigOperators ENNReal Finset

/-! ### 1. Subset-sum domination criterion for `PaperLib.PMF.MajorizedBy` -/

namespace PMF

section SubsetDomination

variable {X Y : Type*}

/-- Every finite subset `V : Finset X` has total `p`-mass at most the `#V`-th prefix sum of the
canonical decreasing rearrangement `PaperLib.PMF.sortedMass p`. -/
theorem sum_toReal_le_sum_range_sortedMass (p : PMF X) (V : Finset X) :
    ∑ x ∈ V, (p x).toReal ≤ ∑ i ∈ Finset.range #V, PaperLib.PMF.sortedMass p i := by
  classical
  let e : Fin #V ≃ ↥V :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let v : Fin #V → ℝ := fun i ↦ (p (e i).1).toReal
  let d : Fin #V → ℝ := TauCeti.decSort v
  have hsum_V : ∑ x ∈ V, (p x).toReal = ∑ i : Fin #V, d i := by
    calc ∑ x ∈ V, (p x).toReal
        = ∑ x : ↥V, (p x.1).toReal := (Finset.sum_coe_sort V fun x ↦ (p x).toReal).symm
      _ = ∑ i : Fin #V, v i := (e.sum_comp fun x : ↥V ↦ (p x.1).toReal).symm
      _ = ∑ i : Fin #V, d i := (TauCeti.sum_decSort v).symm
  have hterm : ∀ i : Fin #V, d i ≤ PaperLib.PMF.sortedMass p i.val := by
    intro i
    rcases le_or_gt (d i) 0 with hle0 | hpos
    · exact hle0.trans (PaperLib.PMF.sortedMass_nonneg p i.val)
    · rw [PaperLib.PMF.le_sortedMass_iff_of_pos p i.val hpos]
      let f : Fin (i.val + 1) → X :=
        fun j ↦ (e (Tuple.sortDesc v ⟨j.val, by omega⟩)).1
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ h
        have hidx : (⟨j₁.val, by omega⟩ : Fin #V) = ⟨j₂.val, by omega⟩ :=
          (Tuple.sortDesc v).injective (e.injective (Subtype.ext h))
        exact Fin.ext (Fin.mk.inj hidx)
      have hsub : Set.range f ⊆ {x : X | d i ≤ (p x).toReal} := by
        rintro _ ⟨j, rfl⟩
        have hji : (⟨j.val, by omega⟩ : Fin #V) ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp j.isLt)
        have hanti := TauCeti.decSort_antitone v hji
        simpa [d, TauCeti.decSort_eq_comp_sortDesc, v, f] using hanti
      have hcard : (Set.range f).encard = (i.val + 1 : ℕ∞) := by
        rw [hf_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        push_cast
        rfl
      exact hcard ▸ Set.encard_le_encard hsub
  rw [hsum_V, ← Fin.sum_univ_eq_sum_range (PaperLib.PMF.sortedMass p) #V]
  exact Finset.sum_le_sum fun i _ ↦ hterm i

private lemma sortedMass_restrict_finset (q : PMF Y) {S : Finset Y}
    (hS : q.support ⊆ (S : Set Y)) :
    ∃ qS : PMF ↥S, (∀ y : ↥S, qS y = q y.1) ∧
      ∀ k : ℕ, PaperLib.PMF.sortedMass q k = PaperLib.PMF.sortedMass qS k := by
  have hsum : ∑ y : ↥S, q y.1 = 1 := by
    rw [Finset.sum_coe_sort S fun y ↦ q y, ← q.tsum_coe]
    exact (tsum_eq_sum fun y hy ↦ (q.apply_eq_zero_iff y).mpr fun h ↦ hy (hS h)).symm
  let qS : PMF ↥S := PMF.ofFintype (fun y : ↥S ↦ q y.1) hsum
  have hqS : ∀ y : ↥S, qS y = q y.1 := fun y ↦ PMF.ofFintype_apply _ y
  refine ⟨qS, hqS, fun k ↦ ?_⟩
  rw [PaperLib.PMF.sortedMass_def q, PaperLib.PMF.sortedMass_def qS]
  congr 1
  ext u
  refine and_congr_right fun hu ↦ ?_
  have henc : {y : Y | u ≤ (q y).toReal}.encard = {y : ↥S | u ≤ (qS y).toReal}.encard := by
    refine Set.encard_congr
      { toFun := fun y ↦ ⟨⟨y.1, hS ((q.mem_support_iff y.1).mpr fun h0 ↦ by
          have hy : u ≤ (q y.1).toReal := y.2
          simp only [h0, ENNReal.toReal_zero] at hy
          linarith)⟩, by change u ≤ (qS _).toReal; rw [hqS]; exact y.2⟩
        invFun := fun y ↦ ⟨y.1.1, by have hy : u ≤ (qS y.1).toReal := y.2; rwa [hqS] at hy⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [henc]

/-- If `q.support ⊆ S`, then every `k`-th prefix sum of `PaperLib.PMF.sortedMass q` is attained by
a subset `U ⊆ S` of cardinality at most `k`. -/
theorem exists_subset_sum_toReal_eq_sum_range_sortedMass {q : PMF Y} {S : Finset Y}
    (hS : q.support ⊆ (S : Set Y)) (k : ℕ) :
    ∃ U ⊆ S, #U ≤ k ∧
      ∑ i ∈ Finset.range k, PaperLib.PMF.sortedMass q i = ∑ y ∈ U, (q y).toReal := by
  classical
  obtain ⟨qS, hqS_apply, hqS_sort⟩ := sortedMass_restrict_finset q hS
  let n : ℕ := Fintype.card ↥S
  let e : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
  let w : Fin n → ℝ := fun i ↦ (qS (e i)).toReal
  let m : ℕ := min k n
  let g : Fin m ↪ Y :=
    ⟨fun i ↦ (e (Tuple.sortDesc w ⟨i.val, i.isLt.trans_le (min_le_right k n)⟩)).1, by
      intro i₁ i₂ h
      have hidx : (⟨i₁.val, i₁.isLt.trans_le (min_le_right k n)⟩ : Fin n) =
          ⟨i₂.val, i₂.isLt.trans_le (min_le_right k n)⟩ :=
        (Tuple.sortDesc w).injective (e.injective (Subtype.ext h))
      exact Fin.ext (Fin.mk.inj hidx)⟩
  let U : Finset Y := Finset.univ.map g
  refine ⟨U, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    exact (e (Tuple.sortDesc w ⟨i.val, i.isLt.trans_le (min_le_right k n)⟩)).2
  · rw [Finset.card_map, Finset.card_fin]
    exact min_le_left k n
  · have hrange : ∑ i ∈ Finset.range k, PaperLib.PMF.sortedMass q i =
        ∑ i ∈ Finset.range m, PaperLib.PMF.sortedMass q i := by
      rcases le_total k n with hkn | hnk
      · simp [m, min_eq_left hkn]
      · rw [show m = n from min_eq_right hnk]
        symm
        refine Finset.sum_subset (Finset.range_mono hnk) fun j _ hjn ↦ ?_
        rw [Finset.mem_range, not_lt] at hjn
        rw [hqS_sort j]
        exact PaperLib.PMF.sortedMass_eq_zero_of_card_le qS hjn
    rw [hrange, ← Fin.sum_univ_eq_sum_range (PaperLib.PMF.sortedMass q) m, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let j : Fin n := ⟨i.val, i.isLt.trans_le (min_le_right k n)⟩
    calc PaperLib.PMF.sortedMass q i.val
        = PaperLib.PMF.sortedMass qS j.val := hqS_sort i.val
      _ = TauCeti.decSort w j := PaperLib.PMF.sortedMass_eq_decSort_of_fintype qS e j
      _ = (qS (e (Tuple.sortDesc w j))).toReal := by
          rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
      _ = (q (g i)).toReal := by rw [hqS_apply]; rfl

/-- **Combinatorial subset-domination criterion for `PaperLib.PMF.MajorizedBy`**: if
`q.support ⊆ S` for a finite set `S : Finset Y`, and every subset `U ⊆ S` has `q`-mass at most
the `p`-mass of some `V : Finset X` with `#V ≤ #U`, then `PaperLib.PMF.MajorizedBy q p`
(`q ≺ p`). -/
theorem majorizedBy_of_forall_sum_le {q : PMF Y} {p : PMF X} {S : Finset Y}
    (hS : q.support ⊆ (S : Set Y))
    (hdom : ∀ U ⊆ S, ∃ V : Finset X, #V ≤ #U ∧
      ∑ y ∈ U, (q y).toReal ≤ ∑ x ∈ V, (p x).toReal) :
    PaperLib.PMF.MajorizedBy q p := by
  intro k
  obtain ⟨U, hUS, hUk, hUsum⟩ := exists_subset_sum_toReal_eq_sum_range_sortedMass hS k
  obtain ⟨V, hVU, hUVsum⟩ := hdom U hUS
  calc ∑ i ∈ Finset.range k, PaperLib.PMF.sortedMass q i
      = ∑ y ∈ U, (q y).toReal := hUsum
    _ ≤ ∑ x ∈ V, (p x).toReal := hUVsum
    _ ≤ ∑ i ∈ Finset.range #V, PaperLib.PMF.sortedMass p i :=
        p.sum_toReal_le_sum_range_sortedMass V
    _ ≤ ∑ i ∈ Finset.range k, PaperLib.PMF.sortedMass p i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hVU.trans hUk))
          fun i _ _ ↦ PaperLib.PMF.sortedMass_nonneg p i

end SubsetDomination

/-! ### 2. Mode, support-cardinality, and Shannon-entropy corollaries -/

section MajorizationCorollaries

variable {X Y : Type*}

private lemma bddAbove_range_toReal (p : PMF X) :
    BddAbove (Set.range fun x : X ↦ (p x).toReal) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)⟩

/-- The leading decreasing mass `PaperLib.PMF.sortedMass p 0` equals the mode
`⨆ x, (p x).toReal`. -/
theorem sortedMass_zero_eq_iSup_toReal (p : PMF X) :
    PaperLib.PMF.sortedMass p 0 = ⨆ x : X, (p x).toReal := by
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  refine le_antisymm ?_ ?_
  · rcases (PaperLib.PMF.sortedMass_nonneg p 0).eq_or_lt with hm0 | hm_pos
    · rw [← hm0]
      exact le_ciSup_of_le (bddAbove_range_toReal p) x₀ ENNReal.toReal_nonneg
    · obtain ⟨x, hx⟩ := Set.encard_pos.mp <|
        lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos 0)
          ((PaperLib.PMF.le_sortedMass_iff_of_pos p 0 hm_pos).mp le_rfl)
      exact le_ciSup_of_le (bddAbove_range_toReal p) x hx
  · refine ciSup_le fun x ↦ ?_
    by_cases hx0 : p x = 0
    · rw [hx0, ENNReal.toReal_zero]
      exact PaperLib.PMF.sortedMass_nonneg p 0
    · have hx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx0 (p.apply_ne_top x)
      have henc : (1 : ℕ∞) ≤ {y : X | (p x).toReal ≤ (p y).toReal}.encard :=
        Set.one_le_encard_iff_nonempty.mpr ⟨x, Set.mem_ofPred_eq.mpr le_rfl⟩
      exact (PaperLib.PMF.le_sortedMass_iff_of_pos p 0 hx_pos).mpr (by simpa using henc)

private lemma iSup_eq_ofReal_sortedMass_zero (p : PMF X) :
    (⨆ x : X, p x) = ENNReal.ofReal (PaperLib.PMF.sortedMass p 0) := by
  refine le_antisymm ?_ ?_
  · refine _root_.iSup_le fun x ↦ ?_
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), p.sortedMass_zero_eq_iSup_toReal]
    exact ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_range_toReal p) x)
  · rcases (PaperLib.PMF.sortedMass_nonneg p 0).eq_or_lt with hm0 | hm_pos
    · simp [← hm0]
    · obtain ⟨x, hx⟩ := Set.encard_pos.mp <|
        lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos 0)
          ((PaperLib.PMF.le_sortedMass_iff_of_pos p 0 hm_pos).mp le_rfl)
      calc ENNReal.ofReal (PaperLib.PMF.sortedMass p 0)
          ≤ ENNReal.ofReal (p x).toReal := ENNReal.ofReal_le_ofReal hx
        _ = p x := ENNReal.ofReal_toReal (p.apply_ne_top x)
        _ ≤ ⨆ y : X, p y := le_iSup (fun y ↦ p y) x

/-- **Mode domination under majorization** in `ℝ`: if `PaperLib.PMF.MajorizedBy q p`, then
`⨆ y, (q y).toReal ≤ ⨆ x, (p x).toReal`. -/
theorem MajorizedBy.iSup_toReal_le {q : PMF Y} {p : PMF X} (h : PaperLib.PMF.MajorizedBy q p) :
    (⨆ y : Y, (q y).toReal) ≤ ⨆ x : X, (p x).toReal := by
  rw [← q.sortedMass_zero_eq_iSup_toReal, ← p.sortedMass_zero_eq_iSup_toReal]
  simpa using h 1

/-- **Mode domination under majorization** in `ℝ≥0∞`: if `PaperLib.PMF.MajorizedBy q p`, then
`⨆ y, q y ≤ ⨆ x, p x`. -/
theorem MajorizedBy.iSup_le {q : PMF Y} {p : PMF X} (h : PaperLib.PMF.MajorizedBy q p) :
    (⨆ y : Y, q y) ≤ ⨆ x : X, p x := by
  rw [q.iSup_eq_ofReal_sortedMass_zero, p.iSup_eq_ofReal_sortedMass_zero]
  exact ENNReal.ofReal_le_ofReal (by simpa using h 1)

/-- **Support-cardinality domination**: if `PaperLib.PMF.MajorizedBy q p`, then
`p.support.encard ≤ q.support.encard`. -/
theorem MajorizedBy.support_encard_ge {q : PMF Y} {p : PMF X} (h : PaperLib.PMF.MajorizedBy q p) :
    p.support.encard ≤ q.support.encard := by
  have h0 := PaperLib.InformationTheory.pmfRenyiEntropy_le_of_majorizedBy h 0
  rw [InformationTheory.pmfRenyiEntropy_zero, InformationTheory.pmfRenyiEntropy_zero,
    InformationTheory.pmfHartleyEntropy_def, InformationTheory.pmfHartleyEntropy_def] at h0
  have hp1 : (1 : ℝ≥0∞) ≤ p.support.encard.toENNReal := by
    have : (1 : ℕ∞) ≤ p.support.encard := Set.one_le_encard_iff_nonempty.mpr p.support_nonempty
    exact_mod_cast ENat.toENNReal_le.mpr this
  have hq1 : (1 : ℝ≥0∞) ≤ q.support.encard.toENNReal := by
    have : (1 : ℕ∞) ≤ q.support.encard := Set.one_le_encard_iff_nonempty.mpr q.support_nonempty
    exact_mod_cast ENat.toENNReal_le.mpr this
  have hp_nonneg : 0 ≤ ENNReal.log p.support.encard.toENNReal := by
    simpa [ENNReal.log_one] using ENNReal.log_monotone hp1
  have hq_nonneg : 0 ≤ ENNReal.log q.support.encard.toENNReal := by
    simpa [ENNReal.log_one] using ENNReal.log_monotone hq1
  have hlog : ENNReal.log p.support.encard.toENNReal ≤ ENNReal.log q.support.encard.toENNReal := by
    rw [← EReal.coe_toENNReal hp_nonneg, ← EReal.coe_toENNReal hq_nonneg]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr h0
  have henn : p.support.encard.toENNReal ≤ q.support.encard.toENNReal :=
    ENNReal.log_strictMono.le_iff_le.mp hlog
  exact ENat.toENNReal_le.mp henn

/-- **Schur concavity of discrete Shannon entropy (`PMF`)**: if `PaperLib.PMF.MajorizedBy q p`, then
`pmfShannonEntropy p ≤ pmfShannonEntropy q`. -/
theorem MajorizedBy.pmfShannonEntropy_ge {q : PMF Y} {p : PMF X}
    (h : PaperLib.PMF.MajorizedBy q p) :
    InformationTheory.pmfShannonEntropy p ≤ InformationTheory.pmfShannonEntropy q := by
  simpa [InformationTheory.pmfRenyiEntropy_one] using
    PaperLib.InformationTheory.pmfRenyiEntropy_le_of_majorizedBy h 1

/-- **Schur concavity of real-valued discrete Shannon entropy (`[Fintype]`)**: if
`PaperLib.PMF.MajorizedBy q p`, then `pmfShannonEntropyReal p ≤ pmfShannonEntropyReal q`. -/
theorem MajorizedBy.pmfShannonEntropyReal_ge [Fintype X] [Fintype Y]
    {q : PMF Y} {p : PMF X} (h : PaperLib.PMF.MajorizedBy q p) :
    InformationTheory.pmfShannonEntropyReal p ≤ InformationTheory.pmfShannonEntropyReal q := by
  have hsh := MajorizedBy.pmfShannonEntropy_ge h
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal q] at hsh
  exact (ENNReal.ofReal_le_ofReal_iff (InformationTheory.pmfShannonEntropyReal_nonneg q)).mp hsh

/-- **Schur concavity of base-$D$ discrete Shannon entropy**: if `PaperLib.PMF.MajorizedBy q p` and
`2 ≤ D`, then `pmfEntropyBase D p ≤ pmfEntropyBase D q`. -/
theorem MajorizedBy.pmfEntropyBase_ge [Fintype X] [Fintype Y]
    {q : PMF Y} {p : PMF X} (h : PaperLib.PMF.MajorizedBy q p) {D : ℕ} (hD : 2 ≤ D) :
    InformationTheory.pmfEntropyBase D p ≤ InformationTheory.pmfEntropyBase D q := by
  have hD_gt1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hsh := MajorizedBy.pmfShannonEntropy_ge h
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase hD p,
    InformationTheory.pmfShannonEntropy_eq_ofReal_log_mul_pmfEntropyBase hD q,
    ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hlogD_pos.le (InformationTheory.pmfEntropyBase_nonneg D q))] at hsh
  exact le_of_mul_le_mul_left hsh hlogD_pos

end MajorizationCorollaries

end PMF

/-! ### 3. Separation and incomparability witnesses -/

namespace InformationTheory

section Witnesses

/-- Positive witness on `Bool`: the uniform distribution `[1/2, 1/2]` is majorized by `[3/4, 1/4]`,
yielding strict Shannon entropy separation `H(q) < H(p)` as well as `H_α(q) ≤ H_α(p)` for every
order `α`. -/
theorem exists_bool_majorizedBy_strict_entropy :
    ∃ p q : PMF Bool, PaperLib.PMF.MajorizedBy p q ∧
      pmfShannonEntropyReal q < pmfShannonEntropyReal p ∧
      ∀ α : ℝ≥0∞, pmfRenyiEntropy α q ≤ pmfRenyiEntropy α p := by
  let p : PMF Bool := PMF.uniformFintype Bool
  let q : PMF Bool := PMF.ofFintype (fun b : Bool ↦ if b then (4⁻¹ : ℝ≥0∞) * 3 else 4⁻¹) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show (4⁻¹ : ℝ≥0∞) * 3 + 4⁻¹ = (4⁻¹ : ℝ≥0∞) * 4 by ring,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)])
  have hpq : PaperLib.PMF.MajorizedBy p q := by
    refine PMF.majorizedBy_of_forall_sum_le (S := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr
      (Finset.mem_univ _)) fun U _ ↦ ?_
    have hUle : #U ≤ 2 := by
      simpa using Finset.card_le_univ U
    interval_cases hcard : #U
    · refine ⟨∅, by simp, ?_⟩
      rw [Finset.card_eq_zero.mp hcard]
      simp
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨{true}, by simp, ?_⟩
      simp only [Finset.sum_singleton, p, q, PMF.uniformFintype_apply, PMF.ofFintype_apply,
        ↓reduceIte, Fintype.card_bool, Nat.cast_ofNat]
      norm_num
    · have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hcard)
      refine ⟨Finset.univ, by simp, ?_⟩
      rw [hUuniv, Fintype.sum_bool, Fintype.sum_bool]
      simp only [p, q, PMF.uniformFintype_apply, PMF.ofFintype_apply, ↓reduceIte,
        Bool.false_eq_true, Fintype.card_bool, Nat.cast_ofNat]
      norm_num
  refine ⟨p, q, hpq, ?_,
    fun α ↦ PaperLib.InformationTheory.pmfRenyiEntropy_le_of_majorizedBy hpq α⟩
  have hp_max : pmfShannonEntropyReal p = Real.log 2 :=
    ((pmfShannonEntropyReal_eq_log_card_iff p).mpr rfl).trans (by simp)
  have hq_ne : q ≠ PMF.uniformFintype Bool := fun h ↦ by
    have htrue := congrArg (fun r : PMF Bool ↦ r true) h
    simp only [q, PMF.uniformFintype_apply, PMF.ofFintype_apply, ↓reduceIte] at htrue
    have htrue_real := congrArg ENNReal.toReal htrue
    norm_num at htrue_real
  have hq_lt : pmfShannonEntropyReal q < Real.log (Fintype.card Bool) :=
    lt_of_le_of_ne (pmfShannonEntropyReal_le_log_card q)
      ((pmfShannonEntropyReal_eq_log_card_iff q).not.mpr hq_ne)
  simpa [hp_max] using hq_lt

/-- Incomparability witness on `Fin 3`: the distributions `[4/6, 1/6, 1/6]` and `[3/6, 3/6, 0]`
are incomparable under `PaperLib.PMF.MajorizedBy`. -/
theorem exists_fin_three_not_majorizedBy :
    ∃ p q : PMF (Fin 3), ¬ PaperLib.PMF.MajorizedBy p q ∧ ¬ PaperLib.PMF.MajorizedBy q p := by
  let p : PMF (Fin 3) :=
    PMF.ofFintype (fun i : Fin 3 ↦ if i = 0 then (6⁻¹ : ℝ≥0∞) * 4 else 6⁻¹) (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
      rw [show (6⁻¹ : ℝ≥0∞) * 4 + 6⁻¹ + 6⁻¹ = (6⁻¹ : ℝ≥0∞) * 6 by ring,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)])
  let q : PMF (Fin 3) :=
    PMF.ofFintype (fun i : Fin 3 ↦ if i = 2 then 0 else (6⁻¹ : ℝ≥0∞) * 3) (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [show (6⁻¹ : ℝ≥0∞) * 3 + (6⁻¹ : ℝ≥0∞) * 3 + 0 = (6⁻¹ : ℝ≥0∞) * 6 by ring,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)])
  refine ⟨p, q, fun hpq ↦ ?_, fun hqp ↦ ?_⟩
  · have hmode := PMF.MajorizedBy.iSup_toReal_le hpq
    have hp0 : (4 : ℝ) / 6 ≤ ⨆ i : Fin 3, (p i).toReal := by
      have hle := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i : Fin 3 ↦ (p i).toReal))
        (0 : Fin 3)
      have hv : (p 0).toReal = 4 / 6 := by
        simp only [p, PMF.ofFintype_apply, ↓reduceIte]
        norm_num
      linarith
    have hq_le : ⨆ i : Fin 3, (q i).toReal ≤ 3 / 6 := by
      refine ciSup_le fun i ↦ ?_
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
          q, PMF.ofFintype_apply, ENNReal.toReal_zero] <;>
        norm_num
    linarith
  · have hq2 : (1 : ℝ) ≤ ∑ i ∈ Finset.range 2, PaperLib.PMF.sortedMass q i := by
      have hsub := q.sum_toReal_le_sum_range_sortedMass ({0, 1} : Finset (Fin 3))
      have hcard : #({0, 1} : Finset (Fin 3)) = 2 := by decide
      rw [hcard] at hsub
      have hsum : ∑ i ∈ ({0, 1} : Finset (Fin 3)), (q i).toReal = 1 := by
        rw [Finset.sum_pair (by decide)]
        simp only [q, PMF.ofFintype_apply, Fin.reduceEq, ↓reduceIte]
        norm_num
      linarith
    have hp_tot : ∑ i ∈ Finset.range 3, PaperLib.PMF.sortedMass p i = 1 := by
      rw [← PaperLib.PMF.tsum_sortedMass_eq_one p]
      exact (tsum_eq_sum fun k hk ↦ PaperLib.PMF.sortedMass_eq_zero_of_card_le p
        (by simpa [Finset.mem_range] using hk)).symm
    have hp2 : (1 : ℝ) / 6 ≤ PaperLib.PMF.sortedMass p 2 := by
      rw [PaperLib.PMF.le_sortedMass_iff_of_pos p 2 (by norm_num)]
      have huniv : {i : Fin 3 | (1 : ℝ) / 6 ≤ (p i).toReal} = Set.univ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        fin_cases i <;> simp [p]
      rw [huniv, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    have hsplit : ∑ i ∈ Finset.range 3, PaperLib.PMF.sortedMass p i =
        (∑ i ∈ Finset.range 2, PaperLib.PMF.sortedMass p i) + PaperLib.PMF.sortedMass p 2 :=
      Finset.sum_range_succ (PaperLib.PMF.sortedMass p) 2
    have hpref := hqp 2
    linarith

end Witnesses

end InformationTheory

end
