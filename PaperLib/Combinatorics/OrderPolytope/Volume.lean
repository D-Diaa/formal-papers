module

public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Open Ordered Simplices, Simplex Integrals, and Stanley's Order Polytope Volume Formula

This module develops the open ordered simplex $\Delta_m(b) \subseteq \mathbb{R}^m$ and its
interval-generalized counterpart $\Delta_m(a, b)$, coordinate-peeling Fubini identities from both
ends (`Fin.snoc` and `Fin.cons`), symmetric product and monomial integrals over ordered simplices,
and Stanley's canonical triangulation of the order polytope $\mathcal{O}(P)$ into labeling
simplices, proving $\mathrm{vol}(\mathcal{O}(P)) = e(P) / |P|!$.

## Main declarations

- `Order.openOrderedSimplexIoo`, `Order.openOrderedSimplex`: open ordered simplices $\Delta_m(a, b)$
  and $\Delta_m(b) = \Delta_m(0, b)$ on `Fin m → ℝ`, with openness, measurability, boundedness,
  finite measure, and emptiness/nonemptiness characterizations.
- `Order.setIntegral_openOrderedSimplexIoo_snoc`, `Order.setIntegral_openOrderedSimplexIoo_cons`,
  `Order.setIntegral_openOrderedSimplex_succ`, `Order.setIntegral_openOrderedSimplex_cons`,
  `Order.setIntegral_openOrderedSimplex_succ_of_continuousOn`,
  `Order.setIntegral_openOrderedSimplex_succ_of_norm_le`,
  `Order.setIntegral_openOrderedSimplex_of_pos`: last- and first-coordinate Fubini peelings and
  positive linear rescaling on open ordered simplices.
- `Order.volume_coordEq_eq_zero`, `Order.volume_coordDiag_eq_zero`,
  `Order.setIntegral_prod_openOrderedSimplex`, `Order.volume_real_openOrderedSimplex`,
  `Order.volume_openOrderedSimplex`, `Order.setIntegral_monomial_openOrderedSimplex`: hyperplane
  Lebesgue nullity, symmetric product integral $(\int g)^m / m!$, simplex volumes $b^m / m!$, and
  closed-form monomial integrals over $\Delta_m(1)$ and $\Delta_m(b)$.
- `Order.labelingSimplex`, `Order.volume_real_labelingSimplex`, `Order.disjoint_labelingSimplex`,
  `Order.labelingSimplex_subset_orderPolytope_of_isNaturalLabeling`,
  `Order.disjoint_labelingSimplex_orderPolytope_of_not_isNaturalLabeling`,
  `Order.orderPolytope_ae_eq_iUnion_labelingSimplex`, `Order.volume_orderPolytope`,
  `Order.volume_real_orderPolytope`, `Order.factorial_mul_volume_real_orderPolytope`,
  `Order.volume_real_orderPolytope_eq_eval_one_hStarPoly`: labeling simplices, almost-everywhere
  partition of $\mathcal{O}(P)$, Stanley's volume formula $\mathrm{vol}(\mathcal{O}(P)) = e(P)/|P|!
  = h^*(\mathcal{O}(P); 1)/|P|!$, and concrete evaluations on $\mathrm{Fin}\, n$ and
  $\mathrm{Bool} \times \mathrm{Bool}$.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Order

/-! ### 1. Open ordered simplices on `Fin m` -/

section OpenOrderedSimplex

/-- The interval-generalized open ordered $m$-simplex $\Delta_m(a, b) =
\{u : \mathrm{Fin}\, m \to \mathbb{R} \mid (\forall i,\, a < u_i < b) \land
\mathrm{StrictMono}\, u\}$. -/
def openOrderedSimplexIoo (m : ℕ) (a b : ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, a < u i ∧ u i < b) ∧ StrictMono u}

/-- Definitional characterization of `Order.openOrderedSimplexIoo`. -/
theorem openOrderedSimplexIoo_def (m : ℕ) (a b : ℝ) :
    openOrderedSimplexIoo m a b = {u | (∀ i, a < u i ∧ u i < b) ∧ StrictMono u} := rfl

@[simp, grind =] lemma mem_openOrderedSimplexIoo {m : ℕ} {a b : ℝ} {u : Fin m → ℝ} :
    u ∈ openOrderedSimplexIoo m a b ↔ (∀ i, a < u i ∧ u i < b) ∧ StrictMono u := Iff.rfl

/-- The open ordered $m$-simplex $\Delta_m(b) = \{u : \mathrm{Fin}\, m \to \mathbb{R} \mid
(\forall i,\, 0 < u_i \land u_i < b) \land \mathrm{StrictMono}\, u\}$. -/
def openOrderedSimplex (m : ℕ) (b : ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, 0 < u i ∧ u i < b) ∧ StrictMono u}

/-- Definitional characterization of `Order.openOrderedSimplex`. -/
theorem openOrderedSimplex_def (m : ℕ) (b : ℝ) :
    openOrderedSimplex m b = {u | (∀ i, 0 < u i ∧ u i < b) ∧ StrictMono u} := rfl

@[simp, grind =] lemma mem_openOrderedSimplex {m : ℕ} {b : ℝ} {u : Fin m → ℝ} :
    u ∈ openOrderedSimplex m b ↔ (∀ i, 0 < u i ∧ u i < b) ∧ StrictMono u := Iff.rfl

/-- At lower endpoint $0$, `Order.openOrderedSimplexIoo m 0 b` simplifies to
`Order.openOrderedSimplex m b`. -/
@[simp, grind =] lemma openOrderedSimplexIoo_zero (m : ℕ) (b : ℝ) :
    openOrderedSimplexIoo m 0 b = openOrderedSimplex m b := rfl

/-- `Order.openOrderedSimplexIoo m a b` is an open subset of `Fin m → ℝ`. -/
theorem isOpen_openOrderedSimplexIoo (m : ℕ) (a b : ℝ) : IsOpen (openOrderedSimplexIoo m a b) := by
  have heq : openOrderedSimplexIoo m a b =
      (⋂ i : Fin m, (fun u : Fin m → ℝ ↦ u i) ⁻¹' Set.Ioo a b) ∩
      ⋂ i : Fin m, ⋂ j : Fin m, {u : Fin m → ℝ | i < j → u i < u j} := by
    ext u; simp only [mem_openOrderedSimplexIoo, StrictMono, mem_inter_iff, mem_iInter,
      mem_preimage, mem_Ioo, mem_ofPred_eq]
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i))
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
  by_cases hij : i < j
  · simp only [hij, forall_const]; exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · simp only [hij, IsEmpty.forall_iff, ofPred_true, isOpen_univ]

/-- `Order.openOrderedSimplex m b` is an open subset of `Fin m → ℝ`. -/
theorem isOpen_openOrderedSimplex (m : ℕ) (b : ℝ) : IsOpen (openOrderedSimplex m b) :=
  isOpen_openOrderedSimplexIoo m 0 b

/-- `Order.openOrderedSimplexIoo m a b` is measurable in `Fin m → ℝ`. -/
theorem measurableSet_openOrderedSimplexIoo (m : ℕ) (a b : ℝ) :
    MeasurableSet (openOrderedSimplexIoo m a b) :=
  (isOpen_openOrderedSimplexIoo m a b).measurableSet

/-- `Order.openOrderedSimplex m b` is measurable in `Fin m → ℝ`. -/
theorem measurableSet_openOrderedSimplex (m : ℕ) (b : ℝ) :
    MeasurableSet (openOrderedSimplex m b) := (isOpen_openOrderedSimplex m b).measurableSet

/-- In dimension $0$, `Order.openOrderedSimplexIoo 0 a b` is the entire singleton space. -/
@[simp, grind =] theorem openOrderedSimplexIoo_zero_dim (a b : ℝ) :
    openOrderedSimplexIoo 0 a b = Set.univ :=
  Set.eq_univ_of_forall fun u ↦ ⟨fun i ↦ i.elim0, Subsingleton.strictMono u⟩

/-- In dimension $0$, `Order.openOrderedSimplex 0 b` is the entire singleton space `Fin 0 → ℝ`. -/
@[simp, grind =] theorem openOrderedSimplex_zero (b : ℝ) : openOrderedSimplex 0 b = Set.univ :=
  openOrderedSimplexIoo_zero_dim 0 b

/-- When $b \le a$ and $1 \le m$, `Order.openOrderedSimplexIoo m a b` is empty. -/
theorem openOrderedSimplexIoo_eq_empty_of_le {m : ℕ} {a b : ℝ} (hab : b ≤ a) (hm : 1 ≤ m) :
    openOrderedSimplexIoo m a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hu ↦
    not_lt_of_ge hab ((hu.1 ⟨0, hm⟩).1.trans (hu.1 ⟨0, hm⟩).2)

/-- When $b \le 0$ and $1 \le m$, `Order.openOrderedSimplex m b` is empty. -/
theorem openOrderedSimplex_eq_empty_of_le_zero {m : ℕ} {b : ℝ} (hb : b ≤ 0) (hm : 1 ≤ m) :
    openOrderedSimplex m b = ∅ := openOrderedSimplexIoo_eq_empty_of_le hb hm

/-- Whenever $a < b$, `Order.openOrderedSimplexIoo m a b` is nonempty. -/
theorem openOrderedSimplexIoo_nonempty {m : ℕ} {a b : ℝ} (hab : a < b) :
    (openOrderedSimplexIoo m a b).Nonempty := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨fun i ↦ a + ((i : ℝ) + 1) / ((m : ℝ) + 1) * (b - a),
    ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩⟩
  · have hmul : 0 < ((i : ℝ) + 1) / ((m : ℝ) + 1) * (b - a) := by positivity
    linarith
  · have hilt : (i : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
    have hmul := mul_lt_mul_of_pos_right ((div_lt_one hm_pos).mpr hilt) hsub; linarith
  · dsimp only
    have hij' : (i : ℝ) + 1 < (j : ℝ) + 1 := by
      have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith
    have hmul := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hij' hm_pos) hsub; linarith

/-- Whenever $0 < b$, `Order.openOrderedSimplex m b` is nonempty. -/
theorem openOrderedSimplex_nonempty {m : ℕ} {b : ℝ} (hb : 0 < b) :
    (openOrderedSimplex m b).Nonempty := openOrderedSimplexIoo_nonempty hb

private lemma openOrderedSimplexIoo_subset_pi_Ioo (m : ℕ) (a b : ℝ) :
    openOrderedSimplexIoo m a b ⊆ Set.univ.pi fun _ ↦ Set.Ioo a b :=
  fun _ hu i _ ↦ Set.mem_Ioo.mpr (hu.1 i)

private lemma openOrderedSimplexIoo_subset_pi_Icc (m : ℕ) (a b : ℝ) :
    openOrderedSimplexIoo m a b ⊆ Set.univ.pi fun _ ↦ Set.Icc a b :=
  fun _ hu i _ ↦ Set.mem_Icc.mpr ⟨(hu.1 i).1.le, (hu.1 i).2.le⟩

/-- `Order.openOrderedSimplex m b` is contained in the compact cube $[0, b]^m$. -/
theorem openOrderedSimplex_subset_pi_Icc (m : ℕ) (b : ℝ) :
    openOrderedSimplex m b ⊆ Set.univ.pi fun _ ↦ Set.Icc 0 b :=
  openOrderedSimplexIoo_subset_pi_Icc m 0 b

/-- `Order.openOrderedSimplexIoo m a b` is bounded in `Fin m → ℝ`. -/
theorem isBounded_openOrderedSimplexIoo (m : ℕ) (a b : ℝ) :
    Bornology.IsBounded (openOrderedSimplexIoo m a b) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded.subset
    (openOrderedSimplexIoo_subset_pi_Icc m a b)

/-- `Order.openOrderedSimplex m b` is bounded in `Fin m → ℝ`. -/
theorem isBounded_openOrderedSimplex (m : ℕ) (b : ℝ) :
    Bornology.IsBounded (openOrderedSimplex m b) := isBounded_openOrderedSimplexIoo m 0 b

/-- `Order.openOrderedSimplexIoo m a b` has finite Lebesgue measure. -/
theorem volume_openOrderedSimplexIoo_lt_top (m : ℕ) (a b : ℝ) :
    volume (openOrderedSimplexIoo m a b) < ⊤ :=
  measure_lt_top_of_subset (openOrderedSimplexIoo_subset_pi_Icc m a b)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_ne_top

/-- `Order.openOrderedSimplex m b` has finite Lebesgue measure. -/
theorem volume_openOrderedSimplex_lt_top (m : ℕ) (b : ℝ) : volume (openOrderedSimplex m b) < ⊤ :=
  volume_openOrderedSimplexIoo_lt_top m 0 b

/-- Non-tautology witness on `Order.openOrderedSimplex 2 1`. -/
theorem not_mem_openOrderedSimplex_two :
    (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 3) ∉ openOrderedSimplex 2 1 := by
  intro hu; have hlt := hu.2 (show (0 : Fin 2) < 1 by decide); norm_num at hlt

end OpenOrderedSimplex

/-! ### 2. Coordinate peeling (`Fin.snoc` and `Fin.cons`) and positive rescaling -/

section PeelingAndRescaling

/-- Appending $t$ via `Fin.snoc v t` lies in `Order.openOrderedSimplexIoo (m + 1) a b` iff
$t \in (a, b)$ and $v \in \mathrm{openOrderedSimplexIoo}\, m\, a\, t$. -/
@[grind =] theorem snoc_mem_openOrderedSimplexIoo {m : ℕ} {a b t : ℝ} {v : Fin m → ℝ} :
    Fin.snoc v t ∈ openOrderedSimplexIoo (m + 1) a b ↔
      t ∈ Set.Ioo a b ∧ v ∈ openOrderedSimplexIoo m a t := by
  constructor
  · rintro ⟨hbds, hmono⟩
    have hlast := hbds (Fin.last m); rw [Fin.snoc_last] at hlast
    refine ⟨Set.mem_Ioo.mpr hlast, ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩⟩
    · simpa only [Fin.snoc_castSucc] using (hbds i.castSucc).1
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hmono i.castSucc_lt_last
    · simpa only [Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)
  · rintro ⟨ht, ⟨hvbds, hvmono⟩⟩; rcases Set.mem_Ioo.mp ht with ⟨hat, htb⟩
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases (by simpa only [Fin.snoc_last] using ⟨hat, htb⟩) (fun i ↦ ?_) k
      simpa only [Fin.snoc_castSucc] using ⟨(hvbds i).1, (hvbds i).2.trans htb⟩
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
      · intro hi; obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (hvbds i').2
      · intro hi; obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (hi.trans j'.castSucc_lt_last).ne
        simpa only [Fin.snoc_castSucc] using hvmono (Fin.castSucc_lt_castSucc_iff.mp hi)

/-- Appending $t$ via `Fin.snoc v t` lies in `Order.openOrderedSimplex (m + 1) b` iff
$t \in (0, b)$ and $v \in \mathrm{openOrderedSimplex}\, m\, t$. -/
@[grind =] theorem snoc_mem_openOrderedSimplex {m : ℕ} {b t : ℝ} {v : Fin m → ℝ} :
    Fin.snoc v t ∈ openOrderedSimplex (m + 1) b ↔
      t ∈ Set.Ioo 0 b ∧ v ∈ openOrderedSimplex m t := snoc_mem_openOrderedSimplexIoo

/-- Prepending $s$ via `Fin.cons s v` lies in `Order.openOrderedSimplexIoo (m + 1) a b` iff
$s \in (a, b)$ and $v \in \mathrm{openOrderedSimplexIoo}\, m\, s\, b$. -/
@[grind =] theorem cons_mem_openOrderedSimplexIoo {m : ℕ} {a b s : ℝ} {v : Fin m → ℝ} :
    Fin.cons s v ∈ openOrderedSimplexIoo (m + 1) a b ↔
      s ∈ Set.Ioo a b ∧ v ∈ openOrderedSimplexIoo m s b := by
  constructor
  · rintro ⟨hbds, hmono⟩
    have h0 := hbds 0; rw [Fin.cons_zero] at h0
    refine ⟨Set.mem_Ioo.mpr h0, ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩⟩
    · simpa only [Fin.cons_zero, Fin.cons_succ] using hmono (Fin.succ_pos i)
    · simpa only [Fin.cons_succ] using (hbds i.succ).2
    · simpa only [Fin.cons_succ] using hmono (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨hs, ⟨hvbds, hvmono⟩⟩; rcases Set.mem_Ioo.mp hs with ⟨has, hsb⟩
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.cases (by simpa only [Fin.cons_zero] using ⟨has, hsb⟩) (fun i ↦ ?_) k
      simpa only [Fin.cons_succ] using ⟨has.trans (hvbds i).1, (hvbds i).2⟩
    · refine Fin.cases ?_ (fun i' ↦ ?_) i hij
      · intro hj; obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj.ne'
        simpa only [Fin.cons_zero, Fin.cons_succ] using (hvbds j').1
      · intro hj; obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero ((Fin.succ_pos i').trans hj).ne'
        simpa only [Fin.cons_succ] using hvmono (Fin.succ_lt_succ_iff.mp hj)

/-- Prepending $s$ via `Fin.cons s v` lies in `Order.openOrderedSimplex (m + 1) b` iff
$s \in (0, b)$ and $v \in \mathrm{openOrderedSimplexIoo}\, m\, s\, b$. -/
@[grind =] theorem cons_mem_openOrderedSimplex {m : ℕ} {b s : ℝ} {v : Fin m → ℝ} :
    Fin.cons s v ∈ openOrderedSimplex (m + 1) b ↔
      s ∈ Set.Ioo 0 b ∧ v ∈ openOrderedSimplexIoo m s b := cons_mem_openOrderedSimplexIoo

/-- Strongly a.e.-measurable norm-bounded functions on `Order.openOrderedSimplexIoo m a b` are
integrable. -/
theorem integrableOn_openOrderedSimplexIoo_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {a b C : ℝ} {F : (Fin m → ℝ) → E}
    (hmeas : AEStronglyMeasurable F (volume.restrict (openOrderedSimplexIoo m a b)))
    (hbd : ∀ u ∈ openOrderedSimplexIoo m a b, ‖F u‖ ≤ C) :
    IntegrableOn F (openOrderedSimplexIoo m a b) := by
  refine IntegrableOn.of_bound (volume_openOrderedSimplexIoo_lt_top m a b) hmeas C ?_
  filter_upwards [ae_restrict_mem (measurableSet_openOrderedSimplexIoo m a b)] with u hu
  exact hbd u hu

/-- Strongly a.e.-measurable norm-bounded functions on `Order.openOrderedSimplex m b` are
integrable. -/
theorem integrableOn_openOrderedSimplex_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {b C : ℝ} {F : (Fin m → ℝ) → E}
    (hmeas : AEStronglyMeasurable F (volume.restrict (openOrderedSimplex m b)))
    (hbd : ∀ u ∈ openOrderedSimplex m b, ‖F u‖ ≤ C) : IntegrableOn F (openOrderedSimplex m b) :=
  integrableOn_openOrderedSimplexIoo_of_norm_le hmeas hbd

/-- Every function continuous on $[a, b]^m$ is integrable on `Order.openOrderedSimplexIoo m a b`. -/
theorem integrableOn_openOrderedSimplexIoo_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {a b : ℝ} {F : (Fin m → ℝ) → E}
    (hF : ContinuousOn F (Set.univ.pi fun _ ↦ Set.Icc a b)) :
    IntegrableOn F (openOrderedSimplexIoo m a b) :=
  (hF.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (openOrderedSimplexIoo_subset_pi_Icc m a b)

/-- Every function continuous on $[0, b]^m$ is integrable on `Order.openOrderedSimplex m b`. -/
theorem integrableOn_openOrderedSimplex_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {b : ℝ} {F : (Fin m → ℝ) → E}
    (hF : ContinuousOn F (Set.univ.pi fun _ ↦ Set.Icc 0 b)) :
    IntegrableOn F (openOrderedSimplex m b) := integrableOn_openOrderedSimplexIoo_of_continuousOn hF

private lemma setIntegral_openOrderedSimplexIoo_peel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {a b : ℝ} (idx : Fin (m + 1))
    (join : (Fin m → ℝ) → ℝ → Fin (m + 1) → ℝ)
    (innerSet : ℝ → Set (Fin m → ℝ)) (hinner_meas : ∀ r, MeasurableSet (innerSet r))
    (hsymm : ∀ p : ℝ × (Fin m → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) idx).symm p = join p.2 p.1)
    (hmem : ∀ r v, join v r ∈ openOrderedSimplexIoo (m + 1) a b ↔
      r ∈ Set.Ioo a b ∧ v ∈ innerSet r)
    {F : (Fin (m + 1) → ℝ) → E} (hF : IntegrableOn F (openOrderedSimplexIoo (m + 1) a b)) :
    ∫ u in openOrderedSimplexIoo (m + 1) a b, F u =
      ∫ r in Set.Ioo a b, ∫ v in innerSet r, F (join v r) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) idx
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) idx
  have hind_int : Integrable ((openOrderedSimplexIoo (m + 1) a b).indicator F) volume :=
    (integrable_indicator_iff (measurableSet_openOrderedSimplexIoo (m + 1) a b)).mpr hF
  have hprod_int : Integrable
      (fun p : ℝ × (Fin m → ℝ) ↦ (openOrderedSimplexIoo (m + 1) a b).indicator F (e.symm p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hind_int
  rw [← integral_indicator (measurableSet_openOrderedSimplexIoo (m + 1) a b),
    ← hmp.symm.integral_comp e.symm.measurableEmbedding,
    Measure.volume_eq_prod, integral_prod _ hprod_int, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun r ↦ ?_); dsimp only
  by_cases hr : r ∈ Set.Ioo a b
  · rw [Set.indicator_of_mem hr, ← integral_indicator (hinner_meas r)]
    refine integral_congr_ae (.of_forall fun v ↦ ?_); dsimp only; rw [hsymm (r, v)]
    by_cases hv : v ∈ innerSet r
    · rw [Set.indicator_of_mem ((hmem r v).mpr ⟨hr, hv⟩), Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem (fun h ↦ hv ((hmem r v).mp h).2), Set.indicator_of_notMem hv]
  · rw [Set.indicator_of_notMem hr]
    have h0 : ∀ v : Fin m → ℝ,
        (openOrderedSimplexIoo (m + 1) a b).indicator F (e.symm (r, v)) = 0 := fun v ↦ by
      rw [hsymm (r, v)]; exact Set.indicator_of_notMem (fun h ↦ hr ((hmem r v).mp h).1) F
    simp only [h0, integral_zero]

/-- Last-coordinate Fubini peeling on `Order.openOrderedSimplexIoo` via `Fin.snoc`. -/
theorem setIntegral_openOrderedSimplexIoo_snoc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {a b : ℝ} {F : (Fin (m + 1) → ℝ) → E}
    (hF : IntegrableOn F (openOrderedSimplexIoo (m + 1) a b)) :
    ∫ u in openOrderedSimplexIoo (m + 1) a b, F u =
      ∫ t in Set.Ioo a b, ∫ v in openOrderedSimplexIoo m a t, F (Fin.snoc v t) :=
  setIntegral_openOrderedSimplexIoo_peel (Fin.last m) (fun v t ↦ Fin.snoc v t)
    (fun t ↦ openOrderedSimplexIoo m a t) (fun t ↦ measurableSet_openOrderedSimplexIoo m a t)
    (fun ⟨_, _⟩ ↦ funext fun k ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp)
    (fun _ _ ↦ snoc_mem_openOrderedSimplexIoo) hF

/-- First-coordinate Fubini peeling on `Order.openOrderedSimplexIoo` via `Fin.cons`. -/
theorem setIntegral_openOrderedSimplexIoo_cons {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {a b : ℝ} {F : (Fin (m + 1) → ℝ) → E}
    (hF : IntegrableOn F (openOrderedSimplexIoo (m + 1) a b)) :
    ∫ u in openOrderedSimplexIoo (m + 1) a b, F u =
      ∫ s in Set.Ioo a b, ∫ v in openOrderedSimplexIoo m s b, F (Fin.cons s v) :=
  setIntegral_openOrderedSimplexIoo_peel 0 (fun v s ↦ Fin.cons s v)
    (fun s ↦ openOrderedSimplexIoo m s b) (fun s ↦ measurableSet_openOrderedSimplexIoo m s b)
    (fun ⟨_, _⟩ ↦ funext fun k ↦ by refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp)
    (fun _ _ ↦ cons_mem_openOrderedSimplexIoo) hF

/-- Last-coordinate Fubini peeling on `Order.openOrderedSimplex`: for $F$ integrable on
`Order.openOrderedSimplex (m + 1) b`, $\int_{u \in \Delta_{m+1}(b)} F(u)\,du =
\int_{t \in (0, b)} \int_{v \in \Delta_m(t)} F(\mathrm{snoc}(v, t))\,dv\,dt$. -/
theorem setIntegral_openOrderedSimplex_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {b : ℝ} {F : (Fin (m + 1) → ℝ) → E}
    (hF : IntegrableOn F (openOrderedSimplex (m + 1) b)) :
    ∫ u in openOrderedSimplex (m + 1) b, F u =
      ∫ t in Set.Ioo 0 b, ∫ v in openOrderedSimplex m t, F (Fin.snoc v t) :=
  setIntegral_openOrderedSimplexIoo_snoc hF

/-- First-coordinate Fubini peeling on `Order.openOrderedSimplex` via `Fin.cons`. -/
theorem setIntegral_openOrderedSimplex_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {b : ℝ} {F : (Fin (m + 1) → ℝ) → E}
    (hF : IntegrableOn F (openOrderedSimplex (m + 1) b)) :
    ∫ u in openOrderedSimplex (m + 1) b, F u =
      ∫ s in Set.Ioo 0 b, ∫ v in openOrderedSimplexIoo m s b, F (Fin.cons s v) :=
  setIntegral_openOrderedSimplexIoo_cons hF

/-- Last-coordinate Fubini peeling on `Order.openOrderedSimplex` for $F$ continuous on
$[0, b]^{m + 1}$. -/
theorem setIntegral_openOrderedSimplex_succ_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {b : ℝ} {F : (Fin (m + 1) → ℝ) → E}
    (hF : ContinuousOn F (Set.univ.pi fun _ ↦ Set.Icc 0 b)) :
    ∫ u in openOrderedSimplex (m + 1) b, F u =
      ∫ t in Set.Ioo 0 b, ∫ v in openOrderedSimplex m t, F (Fin.snoc v t) :=
  setIntegral_openOrderedSimplex_succ (integrableOn_openOrderedSimplex_of_continuousOn hF)

/-- Last-coordinate Fubini peeling on `Order.openOrderedSimplex` for a strongly a.e.-measurable
norm-bounded integrand $F$. -/
theorem setIntegral_openOrderedSimplex_succ_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {b C : ℝ} {F : (Fin (m + 1) → ℝ) → E}
    (hmeas : AEStronglyMeasurable F (volume.restrict (openOrderedSimplex (m + 1) b)))
    (hbd : ∀ u ∈ openOrderedSimplex (m + 1) b, ‖F u‖ ≤ C) :
    ∫ u in openOrderedSimplex (m + 1) b, F u =
      ∫ t in Set.Ioo 0 b, ∫ v in openOrderedSimplex m t, F (Fin.snoc v t) :=
  setIntegral_openOrderedSimplex_succ (integrableOn_openOrderedSimplex_of_norm_le hmeas hbd)

/-- Positive scalar dilation of `Order.openOrderedSimplex`: $t \cdot \Delta_m(b) = \Delta_m(t b)$
for $0 < t$. -/
theorem smul_openOrderedSimplex (m : ℕ) {t b : ℝ} (ht : 0 < t) :
    t • openOrderedSimplex m b = openOrderedSimplex m (t * b) := by
  ext v
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_openOrderedSimplex, mem_openOrderedSimplex]
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht
  constructor
  · rintro ⟨hbds, hmono⟩
    refine ⟨fun i ↦ ⟨(mul_pos_iff_of_pos_left hinv).mp (hbds i).1, ?_⟩,
      fun i j hij ↦ (mul_lt_mul_iff_right₀ hinv).mp (hmono hij)⟩
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] using
      mul_lt_mul_of_pos_left (hbds i).2 ht
  · rintro ⟨hbds, hmono⟩; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_pos hinv (hbds i).1, by
        simpa only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] using
          mul_lt_mul_of_pos_left (hbds i).2 hinv⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_lt_mul_of_pos_left (hmono hij) hinv

/-- Positive scalar dilation of the unit open ordered simplex: $t \cdot \Delta_m(1) = \Delta_m(t)$
for $0 < t$. -/
theorem smul_openOrderedSimplex_one (m : ℕ) {t : ℝ} (ht : 0 < t) :
    t • openOrderedSimplex m 1 = openOrderedSimplex m t := by
  simpa only [mul_one] using smul_openOrderedSimplex m ht (b := 1)

/-- Linear change of variables $v = t \cdot w$ ($0 < t$) on `Order.openOrderedSimplex m t`. -/
theorem setIntegral_openOrderedSimplex_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {t : ℝ} (ht : 0 < t) (F : (Fin m → ℝ) → E) :
    ∫ v in openOrderedSimplex m t, F v = t ^ m • ∫ w in openOrderedSimplex m 1, F (t • w) := by
  have hsmul := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin m → ℝ)))
    F (openOrderedSimplex m 1) ht
  rw [Module.finrank_fin_fun, smul_openOrderedSimplex_one m ht] at hsmul
  rw [hsmul, smul_smul, mul_inv_cancel₀ (pow_ne_zero m ht.ne'), one_smul]

end PeelingAndRescaling

/-! ### 3. Hyperplane nullity, symmetric product integrals, simplex volume, and monomials -/

section SimplexIntegralsAndVolume

/-- In a finite coordinate space `P → ℝ`, every coordinate hyperplane $\{u \mid u_x = c\}$ has
Lebesgue measure zero. -/
theorem volume_coordEq_eq_zero {P : Type*} [Fintype P] (x : P) (c : ℝ) :
    volume {u : P → ℝ | u x = c} = 0 := by
  classical
  let φ : (P → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : P ↦ ℝ) x
  have hker0 : volume (LinearMap.ker φ : Set (P → ℝ)) = 0 := by
    refine Measure.addHaar_submodule volume (LinearMap.ker φ) fun htop ↦ ?_
    have hmem : Pi.single x (1 : ℝ) ∈ LinearMap.ker φ := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp only [φ, LinearMap.proj_apply, Pi.single_eq_same, one_ne_zero] at hmem
  have hshift : {u : P → ℝ | u x = c} =
      (fun u : P → ℝ ↦ (fun _ : P ↦ -c) + u) ⁻¹' (LinearMap.ker φ : Set (P → ℝ)) := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, φ,
      LinearMap.proj_apply, Pi.add_apply]; constructor <;> intro h <;> linarith
  rw [hshift, measure_preimage_add, hker0]

/-- In a finite coordinate space `P → ℝ`, every diagonal hyperplane $\{u \mid u_x = u_y\}$ for
$x \ne y$ has Lebesgue measure zero. -/
theorem volume_coordDiag_eq_zero {P : Type*} [Fintype P] {x y : P} (hxy : x ≠ y) :
    volume {u : P → ℝ | u x = u y} = 0 := by
  classical
  let φ : (P → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : P ↦ ℝ) x -
      LinearMap.proj (R := ℝ) (φ := fun _ : P ↦ ℝ) y
  have hset : {u : P → ℝ | u x = u y} = (LinearMap.ker φ : Set (P → ℝ)) := by
    ext u; simp only [mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.sub_apply,
      LinearMap.proj_apply, sub_eq_zero]
  rw [hset]
  refine Measure.addHaar_submodule volume (LinearMap.ker φ) fun htop ↦ ?_
  have hmem : Pi.single x (1 : ℝ) ∈ LinearMap.ker φ := htop.symm ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  simp only [φ, LinearMap.sub_apply, LinearMap.proj_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hxy.symm, sub_zero, one_ne_zero] at hmem

private lemma strictMono_equiv_fin_eq_refl {n : ℕ} {e : Fin n ≃ Fin n} (he : StrictMono e) :
    e = Equiv.refl (Fin n) := by
  let iso : Fin n ≃o Fin n := e.toOrderIso he.monotone fun i j hij ↦ by
    by_contra! hlt; have hlt' := he hlt; simp only [Equiv.apply_symm_apply] at hlt'
    exact not_lt_of_ge hij hlt'
  exact congrArg RelIso.toEquiv (Subsingleton.elim iso (OrderIso.refl (Fin n)))

private lemma piCongrLeft_eq_comp_symm {P : Type*} {n : ℕ} (ω : P ≃ Fin n) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) ω : (P → ℝ) → (Fin n → ℝ)) =
      fun u ↦ u ∘ ω.symm := by
  funext u k; simpa [MeasurableEquiv.coe_piCongrLeft] using
    Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ ℝ) ω u (ω.symm k)

private lemma indicator_pi_Ioo_prod (m : ℕ) (a b : ℝ) (g : ℝ → ℝ) (u : Fin m → ℝ) :
    (Set.univ.pi fun _ : Fin m ↦ Set.Ioo a b).indicator (fun w ↦ ∏ i : Fin m, g (w i)) u =
      ∏ i : Fin m, (Set.Ioo a b).indicator g (u i) := by
  by_cases hu : u ∈ Set.univ.pi fun _ : Fin m ↦ Set.Ioo a b
  · rw [Set.indicator_of_mem hu]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hu i (Set.mem_univ i)) g).symm
  · rw [Set.indicator_of_notMem hu]; simp only [Set.mem_univ_pi, not_forall] at hu
    rcases hu with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi g)).symm

private lemma integrableOn_prod_pi_Ioo {m : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo a b)) :
    IntegrableOn (fun u : Fin m → ℝ ↦ ∏ i : Fin m, g (u i)) (Set.univ.pi fun _ ↦ Set.Ioo a b) := by
  have hind : Integrable ((Set.Ioo a b).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hpi : Integrable (fun u : Fin m → ℝ ↦ ∏ i : Fin m, (Set.Ioo a b).indicator g (u i))
      volume := by rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦ hind
  rw [← integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
  exact hpi.congr (.of_forall fun u ↦ (indicator_pi_Ioo_prod m a b g u).symm)

/-- If $g : \mathbb{R} \to \mathbb{R}$ is integrable on $(0, b)$, then
$u \mapsto \prod_{i : \mathrm{Fin}\, m} g(u_i)$ is integrable on `Order.openOrderedSimplex m b`. -/
theorem integrableOn_prod_openOrderedSimplex {m : ℕ} {b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo 0 b)) :
    IntegrableOn (fun u : Fin m → ℝ ↦ ∏ i : Fin m, g (u i)) (openOrderedSimplex m b) :=
  (integrableOn_prod_pi_Ioo hg).mono_set (openOrderedSimplexIoo_subset_pi_Ioo m 0 b)

/-- Symmetric product integral on `Order.openOrderedSimplexIoo m a b`: for any
$g : \mathbb{R} \to \mathbb{R}$ integrable on $(a, b)$,
$\int_{u \in \Delta_m(a, b)} \prod_{i=0}^{m-1} g(u_i)\,du =
(\int_{x \in (a, b)} g(x)\,dx)^m / m!$. -/
theorem setIntegral_prod_openOrderedSimplexIoo (m : ℕ) {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo a b)) :
    ∫ u in openOrderedSimplexIoo m a b, ∏ i : Fin m, g (u i) =
      (∫ x in Set.Ioo a b, g x) ^ m / (m.factorial : ℝ) := by
  let B : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo a b
  let F : (Fin m → ℝ) → ℝ := fun u ↦ ∏ i : Fin m, g (u i)
  let S : Equiv.Perm (Fin m) → Set (Fin m → ℝ) := fun σ ↦ {u | u ∘ σ ∈ openOrderedSimplexIoo m a b}
  have hpre : ∀ σ : Equiv.Perm (Fin m),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm : (Fin m → ℝ) → (Fin m → ℝ)) ⁻¹'
        openOrderedSimplexIoo m a b = S σ := fun σ ↦ by
    rw [piCongrLeft_eq_comp_symm, Equiv.symm_symm]; rfl
  have hS_meas : ∀ σ, MeasurableSet (S σ) := fun σ ↦ by
    rw [← hpre σ]
    exact (measurableSet_openOrderedSimplexIoo m a b).preimage (MeasurableEquiv.measurable _)
  have hS_sub : ∀ σ, S σ ⊆ B := fun σ u hu i _ ↦ by
    have hi := hu.1 (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi; exact Set.mem_Ioo.mpr hi
  have hS_disj : Pairwise fun σ₁ σ₂ ↦ Disjoint (S σ₁) (S σ₂) := by
    intro σ₁ σ₂ hne; rw [Set.disjoint_left]; intro u hu₁ hu₂; apply hne
    have hst : StrictMono (σ₂.trans σ₁.symm) := fun i j hij ↦
      hu₁.2.lt_iff_lt.mp (by
        have hlt := hu₂.2 hij
        simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using hlt)
    exact Equiv.ext fun k ↦
      σ₁.eq_symm_apply.mp (Equiv.congr_fun (strictMono_equiv_fin_eq_refl hst) k).symm
  have hae : (⋃ σ : Equiv.Perm (Fin m), S σ) =ᵐ[volume] B := by
    have hsub : (⋃ σ : Equiv.Perm (Fin m), S σ) ⊆ B := Set.iUnion_subset hS_sub
    have hdiff : B \ (⋃ σ : Equiv.Perm (Fin m), S σ) ⊆
        ⋃ (i : Fin m) (j : {j : Fin m // i ≠ j}), {u : Fin m → ℝ | u i = u j.1} := by
      intro u ⟨huB, hnot⟩; by_contra hdiag
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hdiag
      have hinj : Function.Injective u := fun i j hij ↦ by by_contra hne; exact hdiag i ⟨j, hne⟩ hij
      let σ : Equiv.Perm (Fin m) := Tuple.sort u
      exact hnot (Set.mem_iUnion.mpr ⟨σ, ⟨fun k ↦ Set.mem_Ioo.mp (huB (σ k) (Set.mem_univ _)),
        (Tuple.monotone_sort u).strictMono_of_injective (hinj.comp σ.injective)⟩⟩)
    refine ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub ▸ Subset.rfl) measure_empty,
      measure_mono_null hdiff ?_⟩
    exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ volume_coordDiag_eq_zero j.2
  have hperm_int : ∀ σ : Equiv.Perm (Fin m),
      ∫ u in S σ, F u = ∫ u in openOrderedSimplexIoo m a b, F u := fun σ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ.symm
    have hcomp := (volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ)
      σ.symm).setIntegral_preimage_emb e.measurableEmbedding F (openOrderedSimplexIoo m a b)
    rw [show (e : (Fin m → ℝ) → (Fin m → ℝ)) ⁻¹' openOrderedSimplexIoo m a b = S σ from hpre σ,
      show (e : (Fin m → ℝ) → (Fin m → ℝ)) = fun u ↦ u ∘ σ from
        by rw [piCongrLeft_eq_comp_symm, Equiv.symm_symm]] at hcomp
    have hF_inv : ∀ u : Fin m → ℝ, F (u ∘ σ) = F u := fun u ↦ Equiv.prod_comp σ (fun k ↦ g (u k))
    calc ∫ u in S σ, F u = ∫ u in S σ, F (u ∘ σ) := by simp_rw [hF_inv]
      _ = ∫ u in openOrderedSimplexIoo m a b, F u := hcomp
  have hbox_val : ∫ u in B, F u = (∫ x in Set.Ioo a b, g x) ^ m := by
    dsimp only [B, F]
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    simp_rw [indicator_pi_Ioo_prod]; rw [integral_fin_nat_prod_volume_eq_prod]
    simp only [integral_indicator measurableSet_Ioo, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hunion : ∫ u in B, F u = ∑ σ : Equiv.Perm (Fin m), ∫ u in S σ, F u := by
    have hbi : (⋃ σ : Equiv.Perm (Fin m), S σ) =
        ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), S σ := by simp
    rw [← setIntegral_congr_set hae, hbi,
      integral_biUnion_finset Finset.univ (fun σ _ ↦ hS_meas σ) (fun σ₁ _ σ₂ _ h ↦ hS_disj h)
        (fun σ _ ↦ (integrableOn_prod_pi_Ioo hg).mono_set (hS_sub σ))]
  have hsum : (m.factorial : ℝ) * ∫ u in openOrderedSimplexIoo m a b, F u =
      (∫ x in Set.Ioo a b, g x) ^ m := by
    rw [← hbox_val, hunion]; simp_rw [hperm_int]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_comm]; exact hsum

/-- Symmetric product integral on `Order.openOrderedSimplex m b` for $g$ integrable on $(0, b)$. -/
theorem setIntegral_prod_openOrderedSimplex (m : ℕ) {b : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo 0 b)) :
    ∫ u in openOrderedSimplex m b, ∏ i : Fin m, g (u i) =
      (∫ x in Set.Ioo 0 b, g x) ^ m / (m.factorial : ℝ) :=
  setIntegral_prod_openOrderedSimplexIoo m hg

/-- Symmetric product integral on `Order.openOrderedSimplex m b` for $g$ continuous on $[0, b]$. -/
theorem setIntegral_prod_openOrderedSimplex_of_continuousOn (m : ℕ) {b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 b)) :
    ∫ u in openOrderedSimplex m b, ∏ i : Fin m, g (u i) =
      (∫ x in Set.Ioo 0 b, g x) ^ m / (m.factorial : ℝ) :=
  setIntegral_prod_openOrderedSimplex m
    ((hg.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)

/-- Real Lebesgue volume of `Order.openOrderedSimplexIoo m a b` for $a \le b$. -/
theorem volume_real_openOrderedSimplexIoo (m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume.real (openOrderedSimplexIoo m a b) = (b - a) ^ m / (m.factorial : ℝ) := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo a b) :=
    integrableOn_const (hs := Real.volume_Ioo ▸ ENNReal.ofReal_ne_top)
  simpa only [Finset.prod_const_one, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)] using
    setIntegral_prod_openOrderedSimplexIoo m h1

/-- Extended-nonnegative Lebesgue volume of `Order.openOrderedSimplexIoo m a b` for $a \le b$. -/
theorem volume_openOrderedSimplexIoo (m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume (openOrderedSimplexIoo m a b) = ENNReal.ofReal ((b - a) ^ m / (m.factorial : ℝ)) := by
  rw [← volume_real_openOrderedSimplexIoo m hab, Measure.real,
    ENNReal.ofReal_toReal (volume_openOrderedSimplexIoo_lt_top m a b).ne]

/-- Real Lebesgue volume of `Order.openOrderedSimplex m b` for $0 \le b$:
$\mathrm{vol}(\Delta_m(b)) = b^m / m!$. -/
theorem volume_real_openOrderedSimplex (m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    volume.real (openOrderedSimplex m b) = b ^ m / (m.factorial : ℝ) := by
  simpa only [sub_zero, openOrderedSimplexIoo_zero] using volume_real_openOrderedSimplexIoo m hb

/-- Extended-nonnegative Lebesgue volume of `Order.openOrderedSimplex m b` for $0 \le b$. -/
theorem volume_openOrderedSimplex (m : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    volume (openOrderedSimplex m b) = ENNReal.ofReal (b ^ m / (m.factorial : ℝ)) := by
  simpa only [sub_zero, openOrderedSimplexIoo_zero] using volume_openOrderedSimplexIoo m hb

/-- Real Lebesgue volume of the unit open ordered simplex: $\mathrm{vol}(\Delta_m(1)) = 1 / m!$. -/
@[simp, grind =] theorem volume_real_openOrderedSimplex_one (m : ℕ) :
    volume.real (openOrderedSimplex m 1) = 1 / (m.factorial : ℝ) := by
  simpa only [one_pow] using volume_real_openOrderedSimplex m zero_le_one

/-- Extended-nonnegative Lebesgue volume of the unit open ordered simplex $\Delta_m(1)$. -/
@[simp, grind =] theorem volume_openOrderedSimplex_one (m : ℕ) :
    volume (openOrderedSimplex m 1) = ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
  simpa only [one_pow] using volume_openOrderedSimplex m zero_le_one

private lemma sum_filter_le_castSucc {m : ℕ} (r : Fin (m + 1) → ℕ) (i : Fin m) :
    ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).filter (· ≤ i.castSucc), (r j : ℝ) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (· ≤ i), (r j.castSucc : ℝ) := by
  have hset : (Finset.univ : Finset (Fin (m + 1))).filter (· ≤ i.castSucc) =
      ((Finset.univ : Finset (Fin m)).filter (· ≤ i)).map Fin.castSuccEmb := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hk ↦ ?_, fun ⟨j, hj, hjk⟩ ↦ hjk ▸ Fin.castSucc_le_castSucc_iff.mpr hj⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (lt_of_le_of_lt hk i.castSucc_lt_last).ne
    exact ⟨j, Fin.castSucc_le_castSucc_iff.mp hk, rfl⟩
  rw [hset, Finset.sum_map]; rfl

/-- Closed-form monomial integral over the unit open ordered simplex `Order.openOrderedSimplex m 1`:
$\int_{u \in \Delta_m(1)} \prod_{k=0}^{m-1} u_k^{r_k}\,du =
\prod_{k=0}^{m-1} \frac{1}{k + 1 + \sum_{j \le k} r_j}$. -/
theorem setIntegral_monomial_openOrderedSimplex (m : ℕ) (r : Fin m → ℕ) :
    ∫ u in openOrderedSimplex m 1, ∏ k : Fin m, (u k) ^ (r k) =
      ∏ k : Fin m, (1 / ((k : ℝ) + 1 + ∑ j ∈ Finset.univ.filter (· ≤ k), (r j : ℝ))) := by
  induction m with
  | zero =>
    simp only [openOrderedSimplex_zero, Measure.restrict_univ, Finset.univ_eq_empty,
      Finset.prod_empty, integral_const, measureReal_def, volume_pi, Measure.pi_empty_univ,
      ENNReal.toReal_one, one_smul]
  | succ m ih =>
    have hcont : Continuous (fun u : Fin (m + 1) → ℝ ↦ ∏ k : Fin (m + 1), (u k) ^ (r k)) := by
      fun_prop
    rw [setIntegral_openOrderedSimplex_succ_of_continuousOn hcont.continuousOn]
    let N : ℕ := m + ∑ k : Fin (m + 1), r k
    have hinner : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∫ v in openOrderedSimplex m t, ∏ k : Fin (m + 1), (Fin.snoc v t k) ^ (r k)) =
          (∫ w in openOrderedSimplex m 1, ∏ j : Fin m, (w j) ^ (r j.castSucc)) * t ^ N := by
      intro t ht
      have hprod : ∀ v : Fin m → ℝ,
          (∏ k : Fin (m + 1), (Fin.snoc v t k) ^ (r k)) =
            (∏ j : Fin m, (v j) ^ (r j.castSucc)) * t ^ r (Fin.last m) := fun v ↦ by
        rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [hprod, integral_mul_const]
      rw [setIntegral_openOrderedSimplex_of_pos m ht.1, smul_eq_mul]
      have hscale : ∀ w : Fin m → ℝ,
          (∏ j : Fin m, ((t • w) j) ^ (r j.castSucc)) =
            t ^ (∑ j : Fin m, r j.castSucc) * ∏ j : Fin m, (w j) ^ (r j.castSucc) := fun w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
      simp_rw [hscale, integral_const_mul]
      have hN : m + ∑ j : Fin m, r j.castSucc + r (Fin.last m) = N := by
        simp only [N, Fin.sum_univ_castSucc, add_assoc]
      rw [← hN, pow_add, pow_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
      ih (fun j ↦ r j.castSucc)]
    have ht_int : (∫ t in Set.Ioo (0 : ℝ) 1, t ^ N) = 1 / ((N : ℝ) + 1) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow, one_pow, zero_pow (Nat.succ_ne_zero N), sub_zero]
    rw [ht_int, Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ ↦ by rw [Fin.val_castSucc, sum_filter_le_castSucc]) ?_
    have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter (· ≤ Fin.last m) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ Fin.le_last j
    simp only [Fin.val_last, hfilt, N, Nat.cast_add, Nat.cast_sum]; ring

/-- Closed-form monomial integral over `Order.openOrderedSimplex m b` for $0 \le b$. -/
theorem setIntegral_monomial_openOrderedSimplex_of_nonneg (m : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (r : Fin m → ℕ) :
    ∫ u in openOrderedSimplex m b, ∏ k : Fin m, (u k) ^ (r k) =
      b ^ (m + ∑ k : Fin m, r k) *
        ∏ k : Fin m, (1 / ((k : ℝ) + 1 + ∑ j ∈ Finset.univ.filter (· ≤ k), (r j : ℝ))) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rcases m with _ | m
    · simp only [openOrderedSimplex_zero, Measure.restrict_univ, Finset.univ_eq_empty,
        Finset.prod_empty, Finset.sum_empty, add_zero, pow_zero, one_mul, integral_const,
        measureReal_def, volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]
    · rw [openOrderedSimplex_eq_empty_of_le_zero le_rfl (Nat.succ_pos m), setIntegral_empty,
        zero_pow (by omega), zero_mul]
  · rw [setIntegral_openOrderedSimplex_of_pos m hb_pos, smul_eq_mul]
    have hscale : ∀ w : Fin m → ℝ,
        (∏ k : Fin m, ((b • w) k) ^ (r k)) =
          b ^ (∑ k : Fin m, r k) * ∏ k : Fin m, (w k) ^ (r k) := fun w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    simp_rw [hscale, integral_const_mul, setIntegral_monomial_openOrderedSimplex]
    rw [← mul_assoc, ← pow_add]

end SimplexIntegralsAndVolume

/-! ### 4. Labeling simplices and Stanley's order polytope volume formula -/

section StanleyOrderPolytopeVolume

/-- For any type $P$ with `≤`, the order polytope `Order.orderPolytope P` is closed in `P → ℝ`. -/
theorem isClosed_orderPolytope (P : Type*) [LE P] : IsClosed (orderPolytope P) := by
  have heq : orderPolytope P =
      (⋂ i : P, (fun u : P → ℝ ↦ u i) ⁻¹' Set.Icc 0 1) ∩
      ⋂ i : P, ⋂ j : P, {u : P → ℝ | i ≤ j → u i ≤ u j} := by
    ext u; simp only [mem_orderPolytope, mem_inter_iff, mem_iInter, mem_preimage, mem_Icc,
      mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i))
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
  by_cases hij : i ≤ j
  · simp only [hij, forall_const]; exact isClosed_le (continuous_apply i) (continuous_apply j)
  · simp only [hij, IsEmpty.forall_iff, ofPred_true, isClosed_univ]

/-- For a countable type $P$ with `≤`, `Order.orderPolytope P` is measurable in `P → ℝ`. -/
theorem measurableSet_orderPolytope (P : Type*) [LE P] [Countable P] :
    MeasurableSet (orderPolytope P) := (isClosed_orderPolytope P).measurableSet

/-- For a finite type $P$ with `≤`, `Order.orderPolytope P` has finite Lebesgue measure. -/
theorem volume_orderPolytope_lt_top (P : Type*) [LE P] [Fintype P] :
    volume (orderPolytope P) < ⊤ := by
  have hsub : orderPolytope P ⊆ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 :=
    fun _ hu i _ ↦ Set.mem_Icc.mpr (hu.1 i)
  exact measure_lt_top_of_subset hsub (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_ne_top

/-- The open labeling simplex $\Delta(\omega) = \{u : P \to \mathbb{R} \mid
u \circ \omega^{-1} \in \Delta_n(1)\}$ attached to $\omega : P \simeq \mathrm{Fin}\, n$. -/
def labelingSimplex {P : Type*} {n : ℕ} (ω : P ≃ Fin n) : Set (P → ℝ) :=
  {u | u ∘ ω.symm ∈ openOrderedSimplex n 1}

/-- Definitional characterization of `Order.labelingSimplex`. -/
theorem labelingSimplex_def {P : Type*} {n : ℕ} (ω : P ≃ Fin n) :
    labelingSimplex ω = {u | u ∘ ω.symm ∈ openOrderedSimplex n 1} := rfl

@[simp, grind =] lemma mem_labelingSimplex {P : Type*} {n : ℕ} {ω : P ≃ Fin n} {u : P → ℝ} :
    u ∈ labelingSimplex ω ↔ u ∘ ω.symm ∈ openOrderedSimplex n 1 := Iff.rfl

/-- Every labeling simplex `Order.labelingSimplex ω` is open in `P → ℝ`. -/
theorem isOpen_labelingSimplex {P : Type*} {n : ℕ} (ω : P ≃ Fin n) : IsOpen (labelingSimplex ω) :=
  (isOpen_openOrderedSimplex n 1).preimage (continuous_pi fun k ↦ continuous_apply (ω.symm k))

/-- Every labeling simplex `Order.labelingSimplex ω` is measurable in `P → ℝ`. -/
theorem measurableSet_labelingSimplex {P : Type*} {n : ℕ} (ω : P ≃ Fin n) :
    MeasurableSet (labelingSimplex ω) := by
  let em := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) ω
  have hpre : (em : (P → ℝ) → (Fin n → ℝ)) ⁻¹' openOrderedSimplex n 1 = labelingSimplex ω := by
    rw [piCongrLeft_eq_comp_symm]; rfl
  rw [← hpre]; exact (measurableSet_openOrderedSimplex n 1).preimage em.measurable

/-- Extended-nonnegative Lebesgue volume of `Order.labelingSimplex ω`: $1 / |P|!$. -/
@[simp, grind =] theorem volume_labelingSimplex {P : Type*} [Fintype P] {n : ℕ} (ω : P ≃ Fin n) :
    volume (labelingSimplex ω) = ENNReal.ofReal (1 / ((Fintype.card P).factorial : ℝ)) := by
  let em := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) ω
  have hmp : MeasurePreserving em volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) ω
  have hpre : (em : (P → ℝ) → (Fin n → ℝ)) ⁻¹' openOrderedSimplex n 1 = labelingSimplex ω := by
    rw [piCongrLeft_eq_comp_symm]; rfl
  have hcard : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  rw [← hpre, hmp.measure_preimage (measurableSet_openOrderedSimplex n 1).nullMeasurableSet,
    volume_openOrderedSimplex_one, hcard]

/-- Real Lebesgue volume of `Order.labelingSimplex ω`: $\mathrm{vol}(\Delta(\omega)) = 1 / |P|!$. -/
@[simp, grind =] theorem volume_real_labelingSimplex {P : Type*} [Fintype P] {n : ℕ}
    (ω : P ≃ Fin n) :
    volume.real (labelingSimplex ω) = 1 / ((Fintype.card P).factorial : ℝ) := by
  rw [Measure.real, volume_labelingSimplex, ENNReal.toReal_ofReal (by positivity)]

/-- Distinct bijections $\omega_1 \ne \omega_2 : P \simeq \mathrm{Fin}\, n$ have disjoint labeling
simplices. -/
theorem disjoint_labelingSimplex {P : Type*} {n : ℕ} {ω₁ ω₂ : P ≃ Fin n} (hne : ω₁ ≠ ω₂) :
    Disjoint (labelingSimplex ω₁) (labelingSimplex ω₂) := by
  rw [Set.disjoint_left]; intro u hu₁ hu₂; apply hne
  have hst : StrictMono (ω₂.symm.trans ω₁) := fun i j hij ↦
    hu₁.2.lt_iff_lt.mp (by
      have hlt := hu₂.2 hij
      simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] using hlt)
  exact Equiv.ext fun x ↦ by
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply] using
      Equiv.congr_fun (strictMono_equiv_fin_eq_refl hst) (ω₂ x)

/-- If $\omega$ is a natural labeling of $P$, then
`Order.labelingSimplex ω ⊆ Order.orderPolytope P`. -/
theorem labelingSimplex_subset_orderPolytope_of_isNaturalLabeling {P : Type*} [PartialOrder P]
    {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    labelingSimplex ω ⊆ orderPolytope P := by
  intro u hu; refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hx := hu.1 (ω x)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hx; exact ⟨hx.1.le, hx.2.le⟩
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hlt' := hu.2 (hω hlt)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at hlt'; exact hlt'.le

/-- If $\omega$ is not a natural labeling of $P$, then `Order.labelingSimplex ω` is disjoint from
`Order.orderPolytope P`. -/
theorem disjoint_labelingSimplex_orderPolytope_of_not_isNaturalLabeling {P : Type*}
    [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n} (hω : ¬ IsNaturalLabeling ω) :
    Disjoint (labelingSimplex ω) (orderPolytope P) := by
  rw [isNaturalLabeling_iff] at hω; push Not at hω; rcases hω with ⟨x, y, hxy, hle⟩
  have hlt_ω : ω y < ω x := lt_of_le_of_ne hle fun heq ↦ hxy.ne (ω.injective heq).symm
  rw [Set.disjoint_left]; intro u hu_simp hu_poly
  have hu_yx := hu_simp.2 hlt_ω
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hu_yx
  exact not_lt_of_ge (hu_poly.2 hxy.le) hu_yx

/-- `Order.orderPolytope P` coincides almost everywhere with the union of `Order.labelingSimplex ω`
over all natural labelings $\omega : P \simeq \mathrm{Fin}\,|P|$. -/
theorem orderPolytope_ae_eq_iUnion_labelingSimplex (P : Type*) [PartialOrder P] [Fintype P] :
    orderPolytope P =ᵐ[volume]
      ⋃ ω : {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω}, labelingSimplex ω.1 := by
  let S : Set (P → ℝ) :=
    ⋃ ω : {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω}, labelingSimplex ω.1
  have hsub : S ⊆ orderPolytope P :=
    Set.iUnion_subset fun ω ↦ labelingSimplex_subset_orderPolytope_of_isNaturalLabeling ω.2
  let H : Set (P → ℝ) :=
    (⋃ x : P, {u : P → ℝ | u x = 0} ∪ {u : P → ℝ | u x = 1}) ∪
      ⋃ (x : P) (y : {y : P // x ≠ y}), {u : P → ℝ | u x = u y.1}
  have hH_zero : volume H = 0 :=
    measure_union_null
      (measure_iUnion_null fun x ↦
        measure_union_null (volume_coordEq_eq_zero x 0) (volume_coordEq_eq_zero x 1))
      (measure_iUnion_null fun x ↦ measure_iUnion_null fun y ↦ volume_coordDiag_eq_zero y.2)
  have hdiff : orderPolytope P \ S ⊆ H := by
    intro u ⟨hu_poly, hnotS⟩; by_contra hnotH
    simp only [H, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hnotH
    rcases hnotH with ⟨hbdy, hdiag⟩
    have hIoo : ∀ x : P, 0 < u x ∧ u x < 1 := fun x ↦
      ⟨lt_of_le_of_ne (hu_poly.1 x).1 (Ne.symm (hbdy x).1),
        lt_of_le_of_ne (hu_poly.1 x).2 (hbdy x).2⟩
    have hinj : Function.Injective u := fun x y hxy ↦ by by_contra hne; exact hdiag x ⟨y, hne⟩ hxy
    let ω₀ : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    let σ : Equiv.Perm (Fin (Fintype.card P)) := Tuple.sort (u ∘ ω₀.symm)
    let ω : P ≃ Fin (Fintype.card P) := ω₀.trans σ.symm
    have hstrict : StrictMono (u ∘ ω.symm) :=
      (Tuple.monotone_sort (u ∘ ω₀.symm)).strictMono_of_injective
        (hinj.comp (ω₀.symm.injective.comp σ.injective))
    have hnat : IsNaturalLabeling ω := fun x y hxy ↦
      hstrict.lt_iff_lt.mp (by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
          lt_of_le_of_ne (hu_poly.2 hxy.le) (hinj.ne hxy.ne))
    exact hnotS (Set.mem_iUnion.mpr ⟨⟨ω, hnat⟩, ⟨fun k ↦ hIoo (ω.symm k), hstrict⟩⟩)
  exact ae_eq_set.mpr ⟨measure_mono_null hdiff hH_zero,
    measure_mono_null (sdiff_eq_empty.mpr hsub ▸ Subset.rfl) measure_empty⟩

/-- Canonical inversion bijection between natural labelings and linear extensions of $P$. -/
def naturalLabelingEquivLinearExtension (P : Type*) [PartialOrder P] [Fintype P] :
    {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω} ≃
      {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} where
  toFun ω := ⟨ω.1.symm, isNaturalLabeling_iff_isLinearExtension_symm.mp ω.2⟩
  invFun e := ⟨e.1.symm, isNaturalLabeling_iff_isLinearExtension_symm.mpr
    (by simpa only [Equiv.symm_symm] using e.2)⟩
  left_inv ω := by ext x; simp
  right_inv e := by ext i; simp

@[simp, grind =] lemma naturalLabelingEquivLinearExtension_apply_coe (P : Type*) [PartialOrder P]
    [Fintype P] (ω : {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω}) :
    (naturalLabelingEquivLinearExtension P ω).1 = ω.1.symm := rfl

@[simp, grind =] lemma naturalLabelingEquivLinearExtension_symm_apply_coe (P : Type*)
    [PartialOrder P] [Fintype P] (e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}) :
    ((naturalLabelingEquivLinearExtension P).symm e).1 = e.1.symm := rfl

/-- The number of natural labelings of $P$ equals `Order.linearExtensionCount P`. -/
theorem natCard_isNaturalLabeling (P : Type*) [PartialOrder P] [Fintype P] :
    Nat.card {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω} = linearExtensionCount P := by
  rw [linearExtensionCount_eq_natCard]; exact Nat.card_congr (naturalLabelingEquivLinearExtension P)

/-- For every bijection $\omega : P \simeq \mathrm{Fin}\, n$ on a finite partial order $P$,
`Order.jordanHolderSet P ω` has cardinality `Order.linearExtensionCount P`. -/
theorem card_jordanHolderSet {P : Type*} [PartialOrder P] [Finite P] {n : ℕ} (ω : P ≃ Fin n) :
    (jordanHolderSet P ω).card = linearExtensionCount P := by
  cases nonempty_fintype P
  have hn : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  let eqv : jordanHolderSet P ω ≃ {ω' : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω'} :=
    { toFun := fun σ ↦
        ⟨(ω.trans σ.1.symm).trans (finCongr hn.symm), fun x y hxy ↦ by
          simpa only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast] using
            mem_jordanHolderSet.mp σ.2 hxy⟩
      invFun := fun ω' ↦
        ⟨(ω'.1.trans (finCongr hn)).symm.trans ω, mem_jordanHolderSet.mpr fun x y hxy ↦ by
          simpa only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
            Equiv.symm_apply_apply, finCongr_apply, Fin.cast_lt_cast] using ω'.2 hxy⟩
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun ω' ↦ by ext x; simp }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eqv, natCard_isNaturalLabeling]

/-- Evaluating `Order.posetEulerianPoly P ω` at $1$ yields `Order.linearExtensionCount P`. -/
theorem eval_one_posetEulerianPoly {P : Type*} [PartialOrder P] [Finite P] {n : ℕ}
    (ω : P ≃ Fin n) : (posetEulerianPoly P ω).eval 1 = (linearExtensionCount P : ℝ) := by
  rw [posetEulerianPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one, card_jordanHolderSet ω]

/-- Evaluating `Order.orderPolytopeHStarPoly P` at $1$ yields `Order.linearExtensionCount P`. -/
@[simp, grind =] theorem eval_one_orderPolytopeHStarPoly (P : Type*) [PartialOrder P] [Fintype P] :
    (orderPolytopeHStarPoly P).eval 1 = (linearExtensionCount P : ℝ) := by
  rw [orderPolytopeHStarPoly_eq_posetEulerianPoly (isNaturalLabeling_naturalLabeling P),
    eval_one_posetEulerianPoly]

/-- **Stanley's Order Polytope Volume Formula** (`ENNReal` version): for every finite partial order
$P$, the Lebesgue measure of $\mathcal{O}(P)$ equals $\mathrm{ofReal}(e(P) / |P|!)$. -/
theorem volume_orderPolytope (P : Type*) [PartialOrder P] [Fintype P] :
    volume (orderPolytope P) =
      ENNReal.ofReal ((linearExtensionCount P : ℝ) / ((Fintype.card P).factorial : ℝ)) := by
  classical
  have hcard : Fintype.card {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω} =
      linearExtensionCount P := by rw [← Nat.card_eq_fintype_card, natCard_isNaturalLabeling]
  rw [measure_congr (orderPolytope_ae_eq_iUnion_labelingSimplex P)]
  have hbi :
      (⋃ ω : {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω}, labelingSimplex ω.1) =
        ⋃ ω ∈ (Finset.univ : Finset {ω : P ≃ Fin (Fintype.card P) // IsNaturalLabeling ω}),
          labelingSimplex ω.1 := by simp
  rw [hbi, measure_biUnion_finset
    (fun ω₁ _ ω₂ _ hne ↦ disjoint_labelingSimplex (Subtype.coe_ne_coe.mpr hne))
    (fun ω _ ↦ measurableSet_labelingSimplex ω.1)]
  simp only [volume_labelingSimplex, Finset.sum_const, Finset.card_univ, hcard]
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_one_div]

/-- **Stanley's Order Polytope Volume Formula** (Stanley 1986, Corollary 4.2): for every finite
partial order $P$, $\mathrm{vol}_{\mathbb{R}}(\mathcal{O}(P)) = e(P) / |P|!$. -/
theorem volume_real_orderPolytope (P : Type*) [PartialOrder P] [Fintype P] :
    volume.real (orderPolytope P) =
      (linearExtensionCount P : ℝ) / ((Fintype.card P).factorial : ℝ) := by
  rw [Measure.real, volume_orderPolytope, ENNReal.toReal_ofReal (by positivity)]

/-- Normalized volume form of Stanley's order polytope volume formula:
$|P|! \cdot \mathrm{vol}_{\mathbb{R}}(\mathcal{O}(P)) = e(P)$. -/
theorem factorial_mul_volume_real_orderPolytope (P : Type*) [PartialOrder P] [Fintype P] :
    ((Fintype.card P).factorial : ℝ) * volume.real (orderPolytope P) =
      (linearExtensionCount P : ℝ) := by
  rw [volume_real_orderPolytope,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Ehrhart $h^*(1)$ volume identity: $\mathrm{vol}_{\mathbb{R}}(\mathcal{O}(P)) =
h^*(\mathcal{O}(P); 1) / |P|!$. -/
theorem volume_real_orderPolytope_eq_eval_one_hStarPoly (P : Type*) [PartialOrder P] [Fintype P] :
    volume.real (orderPolytope P) =
      (orderPolytopeHStarPoly P).eval 1 / ((Fintype.card P).factorial : ℝ) := by
  rw [eval_one_orderPolytopeHStarPoly, volume_real_orderPolytope]

/-- For every finite partial order $P$, `Order.orderPolytope P` has strictly positive volume. -/
theorem volume_real_orderPolytope_pos (P : Type*) [PartialOrder P] [Fintype P] :
    0 < volume.real (orderPolytope P) := by
  rw [volume_real_orderPolytope]
  exact div_pos (Nat.cast_pos.mpr (linearExtensionCount_pos P))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- For every finite partial order $P$, `Order.orderPolytope P` has volume at most $1$. -/
theorem volume_real_orderPolytope_le_one (P : Type*) [PartialOrder P] [Fintype P] :
    volume.real (orderPolytope P) ≤ 1 := by
  rw [volume_real_orderPolytope, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  have hle := linearExtensionCount_le_factorial P
  rw [Nat.card_eq_fintype_card] at hle; exact_mod_cast hle

/-- `Order.orderPolytope P` has volume $1$ iff $P$ is an antichain ($x \le y \implies x = y$). -/
theorem volume_real_orderPolytope_eq_one_iff (P : Type*) [PartialOrder P] [Fintype P] :
    volume.real (orderPolytope P) = 1 ↔ ∀ x y : P, x ≤ y → x = y := by
  have hfact : ((Fintype.card P).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [volume_real_orderPolytope, div_eq_one_iff_eq hfact, Nat.cast_inj,
    ← Nat.card_eq_fintype_card, linearExtensionCount_eq_factorial_iff]

/-- For every finite linear order $P$, $\mathrm{vol}_{\mathbb{R}}(\mathcal{O}(P)) = 1 / |P|!$. -/
theorem volume_real_orderPolytope_of_linearOrder (P : Type*) [LinearOrder P] [Fintype P] :
    volume.real (orderPolytope P) = 1 / ((Fintype.card P).factorial : ℝ) := by
  rw [volume_real_orderPolytope, linearExtensionCount_of_linearOrder, Nat.cast_one]

/-- Concrete evaluation on the finite chain `Fin n`:
$\mathrm{vol}_{\mathbb{R}}(\mathcal{O}(\mathrm{Fin}\, n)) = 1 / n!$. -/
@[simp, grind =] theorem volume_real_orderPolytope_fin (n : ℕ) :
    volume.real (orderPolytope (Fin n)) = 1 / (n.factorial : ℝ) := by
  simpa only [Fintype.card_fin] using volume_real_orderPolytope_of_linearOrder (Fin n)

/-- Concrete `ENNReal` evaluation on the finite chain `Fin n`. -/
@[simp, grind =] theorem volume_orderPolytope_fin (n : ℕ) :
    volume (orderPolytope (Fin n)) = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  rw [volume_orderPolytope, linearExtensionCount_of_linearOrder, Nat.cast_one, Fintype.card_fin]

private def boolProdOrderIsoFinTwoProd : Bool × Bool ≃o Fin 2 × Fin 2 where
  toFun p := (if p.1 then 1 else 0, if p.2 then 1 else 0)
  invFun q := (q.1 = 1, q.2 = 1)
  left_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
  right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
  map_rel_iff' := fun {p q} ↦ by
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide

/-- Concrete evaluation of the linear extension count on `Bool × Bool`:
$e(\mathrm{Bool} \times \mathrm{Bool}) = 2$. -/
theorem linearExtensionCount_bool_prod_bool : linearExtensionCount (Bool × Bool) = 2 := by
  rw [boolProdOrderIsoFinTwoProd.linearExtensionCount_eq]; exact linearExtensionCount_fin_two_prod

/-- Concrete evaluation on the Boolean diamond lattice `Bool × Bool`:
$\mathrm{vol}_{\mathbb{R}}(\mathcal{O}(\mathrm{Bool} \times \mathrm{Bool})) = 2 / 4! = 1 / 12$. -/
theorem volume_real_orderPolytope_bool_prod_bool :
    volume.real (orderPolytope (Bool × Bool)) = 1 / 12 := by
  rw [volume_real_orderPolytope, linearExtensionCount_bool_prod_bool]
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  rw [hcard]; norm_num [Nat.factorial]

/-- Concrete `ENNReal` evaluation on the Boolean diamond lattice `Bool × Bool`. -/
theorem volume_orderPolytope_bool_prod_bool :
    volume (orderPolytope (Bool × Bool)) = ENNReal.ofReal (1 / 12) := by
  rw [← volume_real_orderPolytope_bool_prod_bool, Measure.real,
    ENNReal.ofReal_toReal (volume_orderPolytope_lt_top (Bool × Bool)).ne]

end StanleyOrderPolytopeVolume

end Order
