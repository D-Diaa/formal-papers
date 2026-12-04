module

public import PaperLib.InformationTheory.Entropy.InformationSpectrum.Majorization

import Mathlib.Topology.Order.Monotone

/-!
# Upper-Tail Envelope and Information-Spectrum Feasible Families

Upper-tail probability envelope `PaperLib.PMF.infoSpectrumEnvelope` for a nonempty finite family
`P : ∀ i, PMF (S i)` of discrete probability distributions, piecewise-constancy and left-continuity
away from the positive mass spectrum `PaperLib.PMF.infoSpectrumValues P`, and prefix-sum
characterization of the information-spectrum lower-bound feasible family
`PaperLib.PMF.infoSpectrumFeasible P`.

## Main declarations

- `PaperLib.PMF.infoSpectrumEnvelope`, `PaperLib.PMF.infoSpectrumEnvelope_def`,
  `PaperLib.PMF.exists_infoSpectrumEnvelope_eq`, `PaperLib.PMF.infoSpectrumEnvelope_le_tsum`,
  `PaperLib.PMF.infoSpectrumEnvelope_nonneg`, `PaperLib.PMF.infoSpectrumEnvelope_le_one`,
  `PaperLib.PMF.infoSpectrumEnvelope_antitone`, `PaperLib.PMF.infoSpectrumEnvelope_nonpos`.
- `PaperLib.PMF.infoSpectrumValues`, `PaperLib.PMF.infoSpectrumValues_def`,
  `PaperLib.PMF.mem_infoSpectrumValues`, `PaperLib.PMF.infoSpectrumValues_pos`,
  `PaperLib.PMF.infoSpectrumValues_le_one`, `PaperLib.PMF.infoSpectrumValues_nonempty`,
  `PaperLib.PMF.infoSpectrumValues_finite`, `PaperLib.PMF.sInf_infoSpectrumValues_mem`,
  `PaperLib.PMF.sInf_infoSpectrumValues_pos`, `PaperLib.PMF.sSup_infoSpectrumValues_mem`,
  `PaperLib.PMF.sSup_infoSpectrumValues_le_one`.
- `PaperLib.PMF.infoSpectrumEnvelope_eq_of_disjoint_Ioo`,
  `PaperLib.PMF.infoSpectrumEnvelope_eq_of_disjoint_Ioc`,
  `PaperLib.PMF.infoSpectrumEnvelope_const_on_Ioc`,
  `PaperLib.PMF.exists_lt_eq_on_Ioc_infoSpectrumEnvelope`,
  `PaperLib.PMF.continuousWithinAt_Iic_infoSpectrumEnvelope`,
  `PaperLib.PMF.infoSpectrumEnvelope_eq_one_of_le`,
  `PaperLib.PMF.infoSpectrumEnvelope_eq_one_of_le_sInf`,
  `PaperLib.PMF.infoSpectrumEnvelope_eq_zero_of_lt`,
  `PaperLib.PMF.infoSpectrumEnvelope_eq_zero_of_sSup_lt`.
- `PaperLib.PMF.infoSpectrumFeasible`, `PaperLib.PMF.infoSpectrumFeasible_def`,
  `PaperLib.PMF.mem_infoSpectrumFeasible`,
  `PaperLib.PMF.mem_infoSpectrumFeasible_iff_prefixSum_le`,
  `PaperLib.PMF.forall_infoSpectrumLe_iff_prefixSum_le`.

## References

- Te Sun Han, *Information-Spectrum Methods in Information Theory*, Springer, Berlin, 2003,
  DOI `10.1007/978-3-662-12066-8`.
- Ferdinando Cicalese and Ugo Vaccaro, *Supermodularity and subadditivity properties of the entropy
  on the majorization lattice*, IEEE Trans. Inform. Theory 48 (2002), no. 4, 933–938,
  DOI `10.1109/18.992785`.
- Albert W. Marshall, Ingram Olkin, and Barry C. Arnold, *Inequalities: Theory of Majorization
  and Its Applications*, 2nd ed., Springer, New York, 2010, DOI `10.1007/978-0-387-68276-1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Finset Filter

namespace PaperLib.PMF

section InfoSpectrumEnvelope

variable {ι : Type*} {S : ι → Type*}

private def tailMass {X : Type*} (p : PMF X) (u : ℝ) : ℝ :=
  (∑' x : X, if u ≤ (p x).toReal then p x else 0).toReal

private lemma tailMass_nonneg {X : Type*} (p : PMF X) (u : ℝ) : 0 ≤ tailMass p u :=
  ENNReal.toReal_nonneg

private lemma tsum_ite_le_le_one {X : Type*} (p : PMF X) (u : ℝ) :
    (∑' x : X, if u ≤ (p x).toReal then p x else 0) ≤ 1 :=
  p.tsum_coe ▸ tsum_le_tsum fun x ↦ by split_ifs <;> simp

private lemma tsum_ite_le_ne_top {X : Type*} (p : PMF X) (u : ℝ) :
    (∑' x : X, if u ≤ (p x).toReal then p x else 0) ≠ ∞ :=
  ((tsum_ite_le_le_one p u).trans_lt ENNReal.one_lt_top).ne

private lemma tailMass_le_one {X : Type*} (p : PMF X) (u : ℝ) : tailMass p u ≤ 1 :=
  ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top (tsum_ite_le_le_one p u)

private lemma tailMass_antitone {X : Type*} (p : PMF X) : Antitone (tailMass p) := by
  intro u v huv
  refine ENNReal.toReal_mono (tsum_ite_le_ne_top p u) (tsum_le_tsum fun x ↦ ?_)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (huv.trans h1) h2
  · exact bot_le
  · exact le_rfl

private lemma tailMass_nonpos {X : Type*} (p : PMF X) {u : ℝ} (hu : u ≤ 0) :
    tailMass p u = 1 := by
  have hcongr : (∑' x : X, if u ≤ (p x).toReal then p x else 0) = 1 :=
    (tsum_congr fun x ↦ ite_eq_left (hu.trans ENNReal.toReal_nonneg)).trans p.tsum_coe
  rw [tailMass, hcongr, ENNReal.toReal_one]

/-- Upper-tail probability envelope
`PaperLib.PMF.infoSpectrumEnvelope P u =
  ⨅ i, (∑' s, if u ≤ (P i s).toReal then P i s else 0).toReal`
of a nonempty finite family `P : ∀ i, PMF (S i)` of discrete probability distributions. -/
def infoSpectrumEnvelope (P : ∀ i, PMF (S i)) (u : ℝ) : ℝ :=
  ⨅ i : ι, (∑' s : S i, if u ≤ (P i s).toReal then P i s else 0).toReal

/-- Definitional unfolding of `PaperLib.PMF.infoSpectrumEnvelope`. -/
lemma infoSpectrumEnvelope_def (P : ∀ i, PMF (S i)) (u : ℝ) :
    infoSpectrumEnvelope P u =
      ⨅ i : ι, (∑' s : S i, if u ≤ (P i s).toReal then P i s else 0).toReal := by rfl

/-- Attainment of the finite infimum defining `PaperLib.PMF.infoSpectrumEnvelope P u`. -/
theorem exists_infoSpectrumEnvelope_eq [Finite ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (u : ℝ) :
    ∃ i₀ : ι, infoSpectrumEnvelope P u =
      (∑' s : S i₀, if u ≤ (P i₀ s).toReal then P i₀ s else 0).toReal := by
  have _ := Fintype.ofFinite ι
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image
    (fun i : ι ↦ tailMass (P i) u) Finset.univ_nonempty
  have hbdd : BddBelow (Set.range fun i : ι ↦ tailMass (P i) u) :=
    ⟨tailMass (P i₀) u, fun _ ⟨i, hi⟩ ↦ hi ▸ hi₀ i (Finset.mem_univ i)⟩
  exact ⟨i₀, le_antisymm (ciInf_le hbdd i₀) (le_ciInf fun i ↦ hi₀ i (Finset.mem_univ i))⟩

/-- Coordinatewise upper bound on `PaperLib.PMF.infoSpectrumEnvelope P u` by each member tail
mass. -/
theorem infoSpectrumEnvelope_le_tsum (P : ∀ i, PMF (S i)) (u : ℝ) (i : ι) :
    infoSpectrumEnvelope P u ≤
      (∑' s : S i, if u ≤ (P i s).toReal then P i s else 0).toReal :=
  ciInf_le ⟨0, fun _ ⟨i', hi'⟩ ↦ hi' ▸ tailMass_nonneg (P i') u⟩ i

/-- Every value of `PaperLib.PMF.infoSpectrumEnvelope P u` is nonnegative. -/
theorem infoSpectrumEnvelope_nonneg [Finite ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (u : ℝ) :
    0 ≤ infoSpectrumEnvelope P u := by
  obtain ⟨i₀, hi₀⟩ := exists_infoSpectrumEnvelope_eq P u
  exact hi₀ ▸ tailMass_nonneg (P i₀) u

/-- Every value of `PaperLib.PMF.infoSpectrumEnvelope P u` is at most `1`. -/
theorem infoSpectrumEnvelope_le_one [Nonempty ι] (P : ∀ i, PMF (S i)) (u : ℝ) :
    infoSpectrumEnvelope P u ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (infoSpectrumEnvelope_le_tsum P u i₀).trans (tailMass_le_one (P i₀) u)

/-- `PaperLib.PMF.infoSpectrumEnvelope P` is antitone (nonincreasing) on `ℝ`. -/
theorem infoSpectrumEnvelope_antitone [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i)) :
    Antitone (infoSpectrumEnvelope P) := by
  intro u v huv
  obtain ⟨i₀, hi₀⟩ := exists_infoSpectrumEnvelope_eq P u
  exact (infoSpectrumEnvelope_le_tsum P v i₀).trans
    ((tailMass_antitone (P i₀) huv).trans_eq hi₀.symm)

/-- For any threshold `u ≤ 0`, `PaperLib.PMF.infoSpectrumEnvelope P u = 1`. -/
theorem infoSpectrumEnvelope_nonpos [Nonempty ι]
    (P : ∀ i, PMF (S i)) {u : ℝ} (hu : u ≤ 0) :
    infoSpectrumEnvelope P u = 1 :=
  le_antisymm (infoSpectrumEnvelope_le_one P u)
    (le_ciInf fun i ↦ (tailMass_nonpos (P i) hu).ge)

/-- Set of positive atom probabilities appearing across a family `P : ∀ i, PMF (S i)` of
discrete probability distributions. -/
def infoSpectrumValues (P : ∀ i, PMF (S i)) : Set ℝ :=
  ⋃ i : ι, (fun s : S i ↦ (P i s).toReal) '' (P i).support

/-- Definitional unfolding of `PaperLib.PMF.infoSpectrumValues`. -/
lemma infoSpectrumValues_def (P : ∀ i, PMF (S i)) :
    infoSpectrumValues P = ⋃ i : ι, (fun s : S i ↦ (P i s).toReal) '' (P i).support := by rfl

/-- Membership characterization for `PaperLib.PMF.infoSpectrumValues`. -/
@[simp, grind =]
lemma mem_infoSpectrumValues (P : ∀ i, PMF (S i)) (v : ℝ) :
    v ∈ infoSpectrumValues P ↔
      ∃ (i : ι) (s : S i), s ∈ (P i).support ∧ (P i s).toReal = v := by
  simp [infoSpectrumValues_def]

/-- Every element of `PaperLib.PMF.infoSpectrumValues P` is strictly positive. -/
theorem infoSpectrumValues_pos (P : ∀ i, PMF (S i)) {v : ℝ} (hv : v ∈ infoSpectrumValues P) :
    0 < v := by
  obtain ⟨i, s, hs, rfl⟩ := (mem_infoSpectrumValues P v).mp hv
  exact ENNReal.toReal_pos ((P i).mem_support_iff s |>.mp hs) ((P i).apply_ne_top s)

/-- Every element of `PaperLib.PMF.infoSpectrumValues P` is at most `1`. -/
theorem infoSpectrumValues_le_one (P : ∀ i, PMF (S i)) {v : ℝ} (hv : v ∈ infoSpectrumValues P) :
    v ≤ 1 := by
  obtain ⟨i, s, _, rfl⟩ := (mem_infoSpectrumValues P v).mp hv
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((P i).coe_le_one s)

/-- Whenever `ι` is nonempty, `PaperLib.PMF.infoSpectrumValues P` is nonempty. -/
theorem infoSpectrumValues_nonempty [Nonempty ι] (P : ∀ i, PMF (S i)) :
    (infoSpectrumValues P).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨s, hs⟩ := (P i).support_nonempty
  exact ⟨(P i s).toReal, (mem_infoSpectrumValues P _).mpr ⟨i, s, hs, rfl⟩⟩

/-- When `ι` is finite and each `P i` has finite support,
`PaperLib.PMF.infoSpectrumValues P` is finite. -/
theorem infoSpectrumValues_finite [Finite ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    (infoSpectrumValues P).Finite :=
  Set.finite_iUnion fun i ↦ (hfin i).image _

/-- Minimum element membership of `PaperLib.PMF.infoSpectrumValues P`. -/
theorem sInf_infoSpectrumValues_mem [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    sInf (infoSpectrumValues P) ∈ infoSpectrumValues P := by
  classical
  have hfin_set := infoSpectrumValues_finite P hfin
  have hne_fin : hfin_set.toFinset.Nonempty :=
    hfin_set.toFinset_nonempty.mpr (infoSpectrumValues_nonempty P)
  have heq : sInf (infoSpectrumValues P) = hfin_set.toFinset.min' hne_fin :=
    le_antisymm
      (csInf_le hfin_set.bddBelow (hfin_set.mem_toFinset.mp (Finset.min'_mem _ hne_fin)))
      (le_csInf (infoSpectrumValues_nonempty P) fun v hv ↦
        Finset.min'_le _ v (hfin_set.mem_toFinset.mpr hv))
  exact heq ▸ hfin_set.mem_toFinset.mp (Finset.min'_mem _ hne_fin)

/-- Positivity of `sInf (PaperLib.PMF.infoSpectrumValues P)`. -/
theorem sInf_infoSpectrumValues_pos [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    0 < sInf (infoSpectrumValues P) :=
  infoSpectrumValues_pos P (sInf_infoSpectrumValues_mem P hfin)

/-- Maximum element membership of `PaperLib.PMF.infoSpectrumValues P`. -/
theorem sSup_infoSpectrumValues_mem [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    sSup (infoSpectrumValues P) ∈ infoSpectrumValues P := by
  classical
  have hfin_set := infoSpectrumValues_finite P hfin
  have hne_fin : hfin_set.toFinset.Nonempty :=
    hfin_set.toFinset_nonempty.mpr (infoSpectrumValues_nonempty P)
  have heq : sSup (infoSpectrumValues P) = hfin_set.toFinset.max' hne_fin :=
    le_antisymm
      (csSup_le (infoSpectrumValues_nonempty P) fun v hv ↦
        Finset.le_max' _ v (hfin_set.mem_toFinset.mpr hv))
      (le_csSup hfin_set.bddAbove (hfin_set.mem_toFinset.mp (Finset.max'_mem _ hne_fin)))
  exact heq ▸ hfin_set.mem_toFinset.mp (Finset.max'_mem _ hne_fin)

/-- Upper bound `sSup (PaperLib.PMF.infoSpectrumValues P) ≤ 1`. -/
theorem sSup_infoSpectrumValues_le_one [Finite ι] [Nonempty ι] (P : ∀ i, PMF (S i))
    (hfin : ∀ i, (P i).support.Finite) :
    sSup (infoSpectrumValues P) ≤ 1 :=
  infoSpectrumValues_le_one P (sSup_infoSpectrumValues_mem P hfin)

/-- On any half-open interval `(a, b]` whose interior `(a, b)` is disjoint from
`PaperLib.PMF.infoSpectrumValues P`, `PaperLib.PMF.infoSpectrumEnvelope P u` equals
`PaperLib.PMF.infoSpectrumEnvelope P b`. -/
theorem infoSpectrumEnvelope_eq_of_disjoint_Ioo (P : ∀ i, PMF (S i)) {a b u : ℝ}
    (hdisj : Disjoint (Set.Ioo a b) (infoSpectrumValues P)) (hu : u ∈ Set.Ioc a b) :
    infoSpectrumEnvelope P u = infoSpectrumEnvelope P b := by
  rw [infoSpectrumEnvelope_def, infoSpectrumEnvelope_def]
  congr 1; ext i; congr 1
  refine tsum_congr fun s ↦ ?_
  by_cases hs : P i s = 0
  · simp [hs]
  · have hv : (P i s).toReal ∈ infoSpectrumValues P :=
      (mem_infoSpectrumValues P _).mpr ⟨i, s, (P i).mem_support_iff s |>.mpr hs, rfl⟩
    have hnot : (P i s).toReal ∉ Set.Ioo a b := Set.disjoint_right.mp hdisj hv
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hsa | hbs
    · have h1 : ¬ (u ≤ (P i s).toReal) := not_le.mpr (hsa.trans_lt hu.1)
      have h2 : ¬ (b ≤ (P i s).toReal) := not_le.mpr (hsa.trans_lt (hu.1.trans_le hu.2))
      simp [h1, h2]
    · have h1 : u ≤ (P i s).toReal := hu.2.trans hbs
      simp [h1, hbs]

/-- On any half-open interval `(a, b]` disjoint from `PaperLib.PMF.infoSpectrumValues P`,
`PaperLib.PMF.infoSpectrumEnvelope P u` equals `PaperLib.PMF.infoSpectrumEnvelope P b`. -/
theorem infoSpectrumEnvelope_eq_of_disjoint_Ioc (P : ∀ i, PMF (S i)) {a b u : ℝ}
    (hdisj : Disjoint (Set.Ioc a b) (infoSpectrumValues P)) (hu : u ∈ Set.Ioc a b) :
    infoSpectrumEnvelope P u = infoSpectrumEnvelope P b :=
  infoSpectrumEnvelope_eq_of_disjoint_Ioo P (hdisj.mono_left Set.Ioo_subset_Ioc_self) hu

/-- Piecewise-constancy of `PaperLib.PMF.infoSpectrumEnvelope P` on any half-open interval `(a, b]`
disjoint from `PaperLib.PMF.infoSpectrumValues P`. -/
theorem infoSpectrumEnvelope_const_on_Ioc (P : ∀ i, PMF (S i)) {a b : ℝ}
    (hdisj : Disjoint (Set.Ioc a b) (infoSpectrumValues P)) :
    ∀ u₁ ∈ Set.Ioc a b, ∀ u₂ ∈ Set.Ioc a b,
      infoSpectrumEnvelope P u₁ = infoSpectrumEnvelope P u₂ :=
  fun _ hu₁ _ hu₂ ↦
    (infoSpectrumEnvelope_eq_of_disjoint_Ioc P hdisj hu₁).trans
      (infoSpectrumEnvelope_eq_of_disjoint_Ioc P hdisj hu₂).symm

/-- Local left-constancy: for every `x : ℝ`, there exists `a < x` such that
`PaperLib.PMF.infoSpectrumEnvelope P` is constant on `(a, x]`. -/
theorem exists_lt_eq_on_Ioc_infoSpectrumEnvelope [Finite ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite) (x : ℝ) :
    ∃ a < x, ∀ u ∈ Set.Ioc a x, infoSpectrumEnvelope P u = infoSpectrumEnvelope P x := by
  classical
  let Vlt : Finset ℝ := (infoSpectrumValues_finite P hfin).toFinset.filter fun v ↦ v < x
  rcases Vlt.eq_empty_or_nonempty with hV | hV
  · refine ⟨x - 1, sub_one_lt x, fun u hu ↦
      infoSpectrumEnvelope_eq_of_disjoint_Ioo P ?_ hu⟩
    rw [Set.disjoint_left]
    intro v hv hxV
    have hv_mem : v ∈ Vlt := Finset.mem_filter.mpr
      ⟨(infoSpectrumValues_finite P hfin).mem_toFinset.mpr hxV, hv.2⟩
    rw [hV] at hv_mem
    exact Finset.notMem_empty v hv_mem
  · refine ⟨Vlt.max' hV, (Finset.mem_filter.mp (Finset.max'_mem Vlt hV)).2, fun u hu ↦
      infoSpectrumEnvelope_eq_of_disjoint_Ioo P ?_ hu⟩
    rw [Set.disjoint_left]
    intro v hv hxV
    have hv_mem : v ∈ Vlt := Finset.mem_filter.mpr
      ⟨(infoSpectrumValues_finite P hfin).mem_toFinset.mpr hxV, hv.2⟩
    exact absurd (Finset.le_max' Vlt v hv_mem) hv.1.not_ge

/-- Left-continuity of `PaperLib.PMF.infoSpectrumEnvelope P` at every point `x : ℝ`. -/
theorem continuousWithinAt_Iic_infoSpectrumEnvelope [Finite ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite) (x : ℝ) :
    ContinuousWithinAt (infoSpectrumEnvelope P) (Set.Iic x) x := by
  obtain ⟨a, hax, ha_eq⟩ := exists_lt_eq_on_Ioc_infoSpectrumEnvelope P hfin x
  refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
  filter_upwards [inter_mem_nhdsWithin (Set.Iic x) (Ioi_mem_nhds hax)] with u hu
  exact ha_eq u ⟨hu.2, hu.1⟩

/-- Below or at every value of `PaperLib.PMF.infoSpectrumValues P`,
`PaperLib.PMF.infoSpectrumEnvelope P u = 1`. -/
theorem infoSpectrumEnvelope_eq_one_of_le [Nonempty ι]
    (P : ∀ i, PMF (S i)) {u : ℝ} (hu : ∀ v ∈ infoSpectrumValues P, u ≤ v) :
    infoSpectrumEnvelope P u = 1 := by
  have hi_one : ∀ i : ι, tailMass (P i) u = 1 := fun i ↦ by
    have hcongr : (∑' s : S i, if u ≤ (P i s).toReal then P i s else 0) = 1 := by
      refine (tsum_congr fun s ↦ ?_).trans (P i).tsum_coe
      by_cases hs : P i s = 0
      · simp [hs]
      · have hv : (P i s).toReal ∈ infoSpectrumValues P :=
          (mem_infoSpectrumValues P _).mpr ⟨i, s, (P i).mem_support_iff s |>.mpr hs, rfl⟩
        simp [hu _ hv]
    rw [tailMass, hcongr, ENNReal.toReal_one]
  exact le_antisymm (infoSpectrumEnvelope_le_one P u) (le_ciInf fun i ↦ (hi_one i).ge)

/-- Near `0`: for any `u ≤ sInf (PaperLib.PMF.infoSpectrumValues P)`,
`PaperLib.PMF.infoSpectrumEnvelope P u = 1`. -/
theorem infoSpectrumEnvelope_eq_one_of_le_sInf [Finite ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {u : ℝ} (hu : u ≤ sInf (infoSpectrumValues P)) :
    infoSpectrumEnvelope P u = 1 :=
  infoSpectrumEnvelope_eq_one_of_le P fun _ hv ↦
    hu.trans (csInf_le (infoSpectrumValues_finite P hfin).bddBelow hv)

/-- Strictly above every value of `PaperLib.PMF.infoSpectrumValues P`,
`PaperLib.PMF.infoSpectrumEnvelope P u = 0`. -/
theorem infoSpectrumEnvelope_eq_zero_of_lt [Finite ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) {u : ℝ} (hu : ∀ v ∈ infoSpectrumValues P, v < u) :
    infoSpectrumEnvelope P u = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀_zero : tailMass (P i₀) u = 0 := by
    have hcongr : (∑' s : S i₀, if u ≤ (P i₀ s).toReal then P i₀ s else 0) = 0 := by
      refine (tsum_congr fun s ↦ ?_).trans tsum_zero
      by_cases hs : P i₀ s = 0
      · simp [hs]
      · have hv : (P i₀ s).toReal ∈ infoSpectrumValues P :=
          (mem_infoSpectrumValues P _).mpr ⟨i₀, s, (P i₀).mem_support_iff s |>.mpr hs, rfl⟩
        simp [(hu _ hv).not_ge]
    rw [tailMass, hcongr, ENNReal.toReal_zero]
  exact le_antisymm ((infoSpectrumEnvelope_le_tsum P u i₀).trans_eq hi₀_zero)
    (infoSpectrumEnvelope_nonneg P u)

/-- Above `sSup (PaperLib.PMF.infoSpectrumValues P)`: for any
`u > sSup (PaperLib.PMF.infoSpectrumValues P)`, `PaperLib.PMF.infoSpectrumEnvelope P u = 0`. -/
theorem infoSpectrumEnvelope_eq_zero_of_sSup_lt [Finite ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) (hfin : ∀ i, (P i).support.Finite)
    {u : ℝ} (hu : sSup (infoSpectrumValues P) < u) :
    infoSpectrumEnvelope P u = 0 :=
  infoSpectrumEnvelope_eq_zero_of_lt P fun _ hv ↦
    (le_csSup (infoSpectrumValues_finite P hfin).bddAbove hv).trans_lt hu

/-- Information-spectrum lower-bound feasible family of distributions `Q : PMF Y` satisfying
`PaperLib.PMF.InfoSpectrumLe Q (P i)` for every `i : ι`. -/
def infoSpectrumFeasible (P : ∀ i, PMF (S i)) {Y : Type*} : Set (PMF Y) :=
  { Q : PMF Y | ∀ i : ι, InfoSpectrumLe Q (P i) }

/-- Definitional unfolding of `PaperLib.PMF.infoSpectrumFeasible`. -/
lemma infoSpectrumFeasible_def (P : ∀ i, PMF (S i)) {Y : Type*} :
    infoSpectrumFeasible P (Y := Y) = { Q : PMF Y | ∀ i : ι, InfoSpectrumLe Q (P i) } := by rfl

/-- Membership characterization for `PaperLib.PMF.infoSpectrumFeasible`. -/
@[simp, grind =]
lemma mem_infoSpectrumFeasible (P : ∀ i, PMF (S i)) {Y : Type*} (Q : PMF Y) :
    Q ∈ infoSpectrumFeasible P ↔ ∀ i : ι, InfoSpectrumLe Q (P i) := by rfl

private lemma tailMass_eq_tsum_sortedMass {Y : Type*} (Q : PMF Y) {u : ℝ} (hu : 0 < u) :
    tailMass Q u =
      (∑' j : ℕ, if u ≤ sortedMass Q j then ENNReal.ofReal (sortedMass Q j) else 0).toReal := by
  classical
  let f : ℝ → ℝ≥0∞ := fun t ↦ if u ≤ t then ENNReal.ofReal t else 0
  have hf0 : f 0 = 0 := by simp [f, hu.not_ge]
  have hcongr : (∑' y : Y, if u ≤ (Q y).toReal then Q y else 0) = ∑' y : Y, f (Q y).toReal :=
    tsum_congr fun y ↦ by
      by_cases hy : u ≤ (Q y).toReal
      · simp [f, hy, ENNReal.ofReal_toReal (Q.apply_ne_top y)]
      · simp [f, hy]
  rw [tailMass, hcongr, ← tsum_comp_sortedMass_eq Q f hf0]

private lemma tailMass_eq_zero_or_prefixSum {Y : Type*} (Q : PMF Y) {u : ℝ} (hu : 0 < u) :
    tailMass Q u = 0 ∨
      ∃ k : ℕ, u ≤ sortedMass Q k ∧
        tailMass Q u = ∑ j ∈ Finset.range (k + 1), sortedMass Q j := by
  classical
  rw [tailMass_eq_tsum_sortedMass Q hu]
  let N : ℕ := Nat.ceil u⁻¹
  have hzero : ∀ j ∉ Finset.range N,
      (if u ≤ sortedMass Q j then ENNReal.ofReal (sortedMass Q j) else 0) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have hinv : (j + 1 : ℝ)⁻¹ < u := inv_lt_of_inv_lt₀ hu
      ((Nat.le_ceil u⁻¹).trans_lt (by exact_mod_cast (by omega : N < j + 1)))
    have hnot : ¬ (u ≤ sortedMass Q j) :=
      not_le.mpr ((sortedMass_le_inv_succ Q j).trans_lt hinv)
    simp [hnot]
  let F : Finset ℕ := (Finset.range N).filter fun j ↦ u ≤ sortedMass Q j
  have htsum :
      (∑' j : ℕ, if u ≤ sortedMass Q j then ENNReal.ofReal (sortedMass Q j) else 0) =
      ∑ j ∈ F, ENNReal.ofReal (sortedMass Q j) := by
    rw [tsum_eq_sum hzero, ← Finset.sum_filter]
  rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sortedMass_nonneg Q j),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ sortedMass_nonneg Q j)]
  rcases F.eq_empty_or_nonempty with hF | hF
  · exact Or.inl (by simp [hF])
  · refine Or.inr ⟨F.max' hF, (Finset.mem_filter.mp (Finset.max'_mem F hF)).2, ?_⟩
    have hFeq : F = Finset.range (F.max' hF + 1) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, Nat.lt_succ_iff]
      refine ⟨fun hj ↦
        Finset.le_max' F j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, hj.2⟩),
        fun hjmax ↦ ?_⟩
      have huj : u ≤ sortedMass Q j :=
        (Finset.mem_filter.mp (Finset.max'_mem F hF)).2.trans (sortedMass_antitone Q hjmax)
      refine ⟨?_, huj⟩
      by_contra hjn
      have hzero_j := hzero j (fun hmem ↦ hjn (Finset.mem_range.mp hmem))
      simp only [huj, ↓reduceIte, ENNReal.ofReal_eq_zero] at hzero_j
      linarith
    exact Finset.sum_congr hFeq fun _ _ ↦ rfl

/-- Prefix-sum characterization of the information-spectrum feasible family:
`Q ∈ infoSpectrumFeasible P` if and only if for every index `k` with `0 < sortedMass Q k`,
`∑ j ∈ Finset.range (k + 1), sortedMass Q j ≤ infoSpectrumEnvelope P (sortedMass Q k)`. -/
theorem mem_infoSpectrumFeasible_iff_prefixSum_le [Finite ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) {Y : Type*} (Q : PMF Y) :
    Q ∈ infoSpectrumFeasible P ↔
      ∀ k : ℕ, 0 < sortedMass Q k →
        ∑ j ∈ Finset.range (k + 1), sortedMass Q j ≤
          infoSpectrumEnvelope P (sortedMass Q k) := by
  have henv_iff : Q ∈ infoSpectrumFeasible P ↔
      ∀ u : ℝ, 0 < u → u ≤ 1 → tailMass Q u ≤ infoSpectrumEnvelope P u := by
    rw [mem_infoSpectrumFeasible]
    simp_rw [infoSpectrumLe_iff_upperTail]
    have hiff_i : ∀ (i : ι) (u : ℝ),
        ((∑' y, if u ≤ (Q y).toReal then Q y else 0) ≤
          ∑' s, if u ≤ (P i s).toReal then P i s else 0) ↔
        tailMass Q u ≤ tailMass (P i) u := fun i u ↦
      (ENNReal.toReal_le_toReal (tsum_ite_le_ne_top Q u) (tsum_ite_le_ne_top (P i) u)).symm
    constructor
    · intro h u hu0 hu1
      exact le_ciInf fun i ↦ (hiff_i i u).mp (h i u hu0 hu1)
    · intro h i u hu0 hu1
      exact (hiff_i i u).mpr ((h u hu0 hu1).trans (infoSpectrumEnvelope_le_tsum P u i))
  rw [henv_iff]
  constructor
  · intro h k hk
    let u : ℝ := sortedMass Q k
    have hle : ∑ j ∈ Finset.range (k + 1), sortedMass Q j ≤ tailMass Q u := by
      rw [tailMass_eq_tsum_sortedMass Q hk]
      have hsum_le : (∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (sortedMass Q j)) ≤
          ∑' j : ℕ, if u ≤ sortedMass Q j then ENNReal.ofReal (sortedMass Q j) else 0 := by
        have hcongr : (∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (sortedMass Q j)) =
            ∑ j ∈ Finset.range (k + 1),
              if u ≤ sortedMass Q j then ENNReal.ofReal (sortedMass Q j) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have huj : u ≤ sortedMass Q j :=
              sortedMass_antitone Q (by rw [Finset.mem_range] at hj; omega)
            simp [huj]
        rw [hcongr]
        exact sum_le_tsum (Finset.range (k + 1))
      have hne_top :
          (∑' j : ℕ, if u ≤ sortedMass Q j then ENNReal.ofReal (sortedMass Q j) else 0) ≠ ∞ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        have hle_all :
            (∑' j : ℕ, if u ≤ sortedMass Q j then ENNReal.ofReal (sortedMass Q j) else 0) ≤
              ∑' j : ℕ, ENNReal.ofReal (sortedMass Q j) :=
          tsum_le_tsum fun j ↦ by split_ifs <;> simp
        refine hle_all.trans_eq ?_
        rw [tsum_comp_sortedMass_eq Q ENNReal.ofReal ENNReal.ofReal_zero]
        exact (tsum_congr fun y ↦ ENNReal.ofReal_toReal (Q.apply_ne_top y)).trans Q.tsum_coe
      have hreal := ENNReal.toReal_mono hne_top hsum_le
      rwa [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sortedMass_nonneg Q j),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ sortedMass_nonneg Q j)] at hreal
    exact hle.trans (h u hk (sortedMass_le_one Q k))
  · intro h u hu0 _
    rcases tailMass_eq_zero_or_prefixSum Q hu0 with hzero | ⟨k, huk, hsum⟩
    · rw [hzero]
      exact infoSpectrumEnvelope_nonneg P u
    · rw [hsum]
      exact (h k (hu0.trans_le huk)).trans (infoSpectrumEnvelope_antitone P huk)

/-- Explicit universal version of `PaperLib.PMF.mem_infoSpectrumFeasible_iff_prefixSum_le`. -/
theorem forall_infoSpectrumLe_iff_prefixSum_le [Finite ι] [Nonempty ι]
    (P : ∀ i, PMF (S i)) {Y : Type*} (Q : PMF Y) :
    (∀ i : ι, InfoSpectrumLe Q (P i)) ↔
      ∀ k : ℕ, 0 < sortedMass Q k →
        ∑ j ∈ Finset.range (k + 1), sortedMass Q j ≤
          infoSpectrumEnvelope P (sortedMass Q k) := by
  rw [← mem_infoSpectrumFeasible]
  exact mem_infoSpectrumFeasible_iff_prefixSum_le P Q

end InfoSpectrumEnvelope

end PaperLib.PMF

end
