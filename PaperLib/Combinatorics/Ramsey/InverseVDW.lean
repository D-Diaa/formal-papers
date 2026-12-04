module

public import PaperLib.Combinatorics.Ramsey.VanDerWaerden

import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Data.Nat.Find
import Mathlib.Probability.Distributions.Uniform

/-!
# The Inverse van der Waerden Function

This module develops the inverse van der Waerden function `PaperLib.Nat.inverseVanDerWaerden`
alongside its threshold characterization, monotonicity, exact small evaluations, and Lovász Local
Lemma upper bounds:

1. **Definition and threshold equivalences (`PaperLib.Nat.inverseVanDerWaerden`)**: defines
   `PaperLib.Nat.inverseVanDerWaerden s N` as the largest `k ≤ N` such that `Fin N` is
   progression-Ramsey for `s` colors and uniform length `k`, with definitional unfolding
   `PaperLib.Nat.inverseVanDerWaerden_def`, exact attainment
   `PaperLib.Nat.isArithProgRamsey_inverseVanDerWaerden`, threshold equivalence
   `PaperLib.Nat.le_inverseVanDerWaerden_iff` (`1 ≤ s`), and strict negation equivalences
   `PaperLib.Nat.inverseVanDerWaerden_lt_iff` and
   `PaperLib.Nat.inverseVanDerWaerden_lt_of_exists_coloring`.
2. **Basic properties and exact small evaluations**: `PaperLib.Nat.inverseVanDerWaerden_le`,
   `PaperLib.Nat.inverseVanDerWaerden_zero_right`, `PaperLib.Nat.inverseVanDerWaerden_one_left`,
   `PaperLib.Nat.inverseVanDerWaerden_one_right`, `PaperLib.Nat.inverseVanDerWaerden_mono_right`,
   `PaperLib.Nat.inverseVanDerWaerden_two_two`, `PaperLib.Nat.inverseVanDerWaerden_two_eight`,
   and the non-zero-color anti-monotonicity `PaperLib.Nat.inverseVanDerWaerden_anti_left`.
3. **Lovász Local Lemma upper bound**: proves
   `PaperLib.Nat.not_isArithProgRamsey_of_four_mul_sq_mul_le` and
   `PaperLib.Nat.inverseVanDerWaerden_lt_of_pow_ge`: whenever `1 ≤ s`, `2 ≤ k`, and
   `4 * k ^ 2 * N ≤ s ^ (k - 1)`, there exists an `s`-coloring of `Fin N` with no monochromatic
   `k`-term arithmetic progression, so `PaperLib.Nat.inverseVanDerWaerden s N < k`.

## Main declarations

- `PaperLib.Nat.inverseVanDerWaerden`, `PaperLib.Nat.inverseVanDerWaerden_def`,
  `PaperLib.Nat.isArithProgRamsey_inverseVanDerWaerden`,
  `PaperLib.Nat.le_inverseVanDerWaerden_iff`,
  `PaperLib.Nat.le_inverseVanDerWaerden_iff_vanDerWaerden_le`,
  `PaperLib.Nat.inverseVanDerWaerden_lt_iff`,
  `PaperLib.Nat.inverseVanDerWaerden_lt_of_exists_coloring`: inverse van der Waerden function and
  threshold equivalences.
- `PaperLib.Nat.inverseVanDerWaerden_le`, `PaperLib.Nat.inverseVanDerWaerden_zero_right`,
  `PaperLib.Nat.inverseVanDerWaerden_one_left`, `PaperLib.Nat.inverseVanDerWaerden_one_right`,
  `PaperLib.Nat.inverseVanDerWaerden_mono_right`, `PaperLib.Nat.inverseVanDerWaerden_anti_left`,
  `PaperLib.Nat.inverseVanDerWaerden_two_two`, `PaperLib.Nat.inverseVanDerWaerden_two_eight`:
  bounds, monotonicity, and exact small values.
- `PaperLib.Nat.not_isArithProgRamsey_of_four_mul_sq_mul_le`,
  `PaperLib.Nat.inverseVanDerWaerden_lt_of_pow_ge`: Lovász Local Lemma lower bound for van der
  Waerden numbers and corresponding upper bound on `PaperLib.Nat.inverseVanDerWaerden`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Nat
open scoped ENNReal

namespace PaperLib.Nat

section Basic

/-- The **inverse van der Waerden function** `w(s, N)`: the largest `k ≤ N` such that every
`s`-coloring `Fin N → Fin s` contains a monochromatic positive-step arithmetic progression of
length `k`. For `s = 0` and `1 ≤ N`, the cap `k ≤ N` yields `w(0, N) = N`. -/
noncomputable def inverseVanDerWaerden (s N : ℕ) : ℕ :=
  @Nat.findGreatest (fun k ↦ IsArithProgRamsey N (fun _ : Fin s ↦ k)) (Classical.decPred _) N

/-- Definitional equality for `PaperLib.Nat.inverseVanDerWaerden`. -/
theorem inverseVanDerWaerden_def (s N : ℕ) :
    inverseVanDerWaerden s N =
      @Nat.findGreatest (fun k ↦ IsArithProgRamsey N (fun _ : Fin s ↦ k))
        (Classical.decPred _) N := by
  rfl

/-- Every `inverseVanDerWaerden s N` is bounded above by `N`. -/
theorem inverseVanDerWaerden_le (s N : ℕ) : inverseVanDerWaerden s N ≤ N :=
  @Nat.findGreatest_le _ (Classical.decPred _) N

/-- Exact value at `N = 0`: `w(s, 0) = 0`. -/
@[simp, grind =]
theorem inverseVanDerWaerden_zero_right (s : ℕ) : inverseVanDerWaerden s 0 = 0 := by
  rw [inverseVanDerWaerden_def]
  simp

/-- Attainment of the progression-Ramsey property at `k = inverseVanDerWaerden s N` whenever
`1 ≤ s` or `1 ≤ N`. -/
theorem isArithProgRamsey_inverseVanDerWaerden {s N : ℕ} (h : 1 ≤ s ∨ 1 ≤ N) :
    IsArithProgRamsey N (fun _ : Fin s ↦ inverseVanDerWaerden s N) := by
  rw [inverseVanDerWaerden_def]
  have h0 : IsArithProgRamsey N (fun _ : Fin s ↦ 0) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hN : 1 ≤ N := h.resolve_left (by omega)
      intro c
      exact isEmptyElim (c ⟨0, hN⟩)
    · exact vanDerWaerden_le_iff.mp (by rw [vanDerWaerden_zero_right hs]; exact Nat.zero_le N)
  exact @Nat.findGreatest_spec 0
    (fun k ↦ IsArithProgRamsey N (fun _ : Fin s ↦ k)) (Classical.decPred _) N (Nat.zero_le N) h0

/-- Threshold equivalence for `PaperLib.Nat.inverseVanDerWaerden`: whenever `1 ≤ s`,
`k ≤ inverseVanDerWaerden s N` holds if and only if `Fin N` is progression-Ramsey for `(s, k)`
(equivalently, `vanDerWaerden s k ≤ N`). -/
@[simp, grind =]
theorem le_inverseVanDerWaerden_iff {s k N : ℕ} (hs : 1 ≤ s) :
    k ≤ inverseVanDerWaerden s N ↔ IsArithProgRamsey N (fun _ : Fin s ↦ k) := by
  constructor
  · intro hk
    exact (isArithProgRamsey_inverseVanDerWaerden (.inl hs)).mono_length fun _ ↦ hk
  · intro hram
    have hleN : k ≤ N := (le_vanDerWaerden hs k).trans (vanDerWaerden_le_iff.mpr hram)
    rw [inverseVanDerWaerden_def]
    let P : ℕ → Prop := fun m ↦ IsArithProgRamsey N (fun _ : Fin s ↦ m)
    let _ : DecidablePred P := Classical.decPred P
    exact Nat.le_findGreatest hleN hram

/-- Threshold equivalence in terms of `Nat.vanDerWaerden`: for `1 ≤ s`,
`k ≤ inverseVanDerWaerden s N ↔ vanDerWaerden s k ≤ N`. -/
theorem le_inverseVanDerWaerden_iff_vanDerWaerden_le {s k N : ℕ} (hs : 1 ≤ s) :
    k ≤ inverseVanDerWaerden s N ↔ vanDerWaerden s k ≤ N := by
  rw [le_inverseVanDerWaerden_iff hs, vanDerWaerden_le_iff]

/-- Strict upper-bound characterization for `PaperLib.Nat.inverseVanDerWaerden`: for `1 ≤ s`,
`inverseVanDerWaerden s N < k` holds if and only if `Fin N` is not progression-Ramsey for
`(s, k)`. -/
theorem inverseVanDerWaerden_lt_iff {s k N : ℕ} (hs : 1 ≤ s) :
    inverseVanDerWaerden s N < k ↔ ¬ IsArithProgRamsey N (fun _ : Fin s ↦ k) := by
  rw [← not_le, le_inverseVanDerWaerden_iff hs]

/-- Strict upper bound from an explicit avoiding coloring: if `1 ≤ s` and `c : Fin N → Fin s`
admits no monochromatic `k`-term arithmetic progression, then `inverseVanDerWaerden s N < k`. -/
theorem inverseVanDerWaerden_lt_of_exists_coloring {s k N : ℕ} (hs : 1 ≤ s)
    (h : ∃ c : Fin N → Fin s, ¬ HasMonoArithProg N (fun _ : Fin s ↦ k) c) :
    inverseVanDerWaerden s N < k :=
  (inverseVanDerWaerden_lt_iff hs).mpr (not_isArithProgRamsey_iff.mpr h)

/-- Exact evaluation at `1` color: `w(1, N) = N`. -/
@[simp, grind =]
theorem inverseVanDerWaerden_one_left (N : ℕ) : inverseVanDerWaerden 1 N = N := by
  apply le_antisymm (inverseVanDerWaerden_le 1 N)
  rw [le_inverseVanDerWaerden_iff_vanDerWaerden_le le_rfl, vanDerWaerden_one_left]

/-- Exact evaluation at `N = 1` with `1 ≤ s`: `w(s, 1) = 1`. -/
@[simp, grind =]
theorem inverseVanDerWaerden_one_right {s : ℕ} (hs : 1 ≤ s) : inverseVanDerWaerden s 1 = 1 := by
  apply le_antisymm (inverseVanDerWaerden_le s 1)
  rw [le_inverseVanDerWaerden_iff_vanDerWaerden_le hs, vanDerWaerden_one_right]

/-- Monotonicity of `PaperLib.Nat.inverseVanDerWaerden` in the interval length `N` for `1 ≤ s`. -/
theorem inverseVanDerWaerden_mono_right {s M N : ℕ} (hs : 1 ≤ s) (hMN : M ≤ N) :
    inverseVanDerWaerden s M ≤ inverseVanDerWaerden s N := by
  rw [le_inverseVanDerWaerden_iff hs]
  exact (isArithProgRamsey_inverseVanDerWaerden (.inl hs)).mono_left hMN

/-- Anti-monotonicity of `PaperLib.Nat.inverseVanDerWaerden` in the number of colors for
`1 ≤ s ≤ s'`. -/
theorem inverseVanDerWaerden_anti_left {s s' : ℕ} (hs : 1 ≤ s) (hss' : s ≤ s') (N : ℕ) :
    inverseVanDerWaerden s' N ≤ inverseVanDerWaerden s N := by
  rw [le_inverseVanDerWaerden_iff_vanDerWaerden_le hs]
  exact (vanDerWaerden_mono_left hs hss' _).trans
    ((le_inverseVanDerWaerden_iff_vanDerWaerden_le (hs.trans hss')).mp le_rfl)

/-- Exact evaluation `w(2, 2) = 1`. -/
@[simp]
theorem inverseVanDerWaerden_two_two : inverseVanDerWaerden 2 2 = 1 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, inverseVanDerWaerden_lt_iff (by omega)]
    exact not_isArithProgRamsey_two_two
  · rw [le_inverseVanDerWaerden_iff_vanDerWaerden_le (by omega), vanDerWaerden_one_right]
    omega

/-- Exact evaluation `w(2, 8) = 2` (from `W(2, 2) = 3 ≤ 8 < 9 = W(2, 3)`). -/
@[simp]
theorem inverseVanDerWaerden_two_eight : inverseVanDerWaerden 2 8 = 2 := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff]
    exact (inverseVanDerWaerden_lt_iff (by omega)).mpr not_isArithProgRamsey_eight_two_three
  · rw [le_inverseVanDerWaerden_iff_vanDerWaerden_le (by omega), vanDerWaerden_two_two]
    omega

end Basic

section LovaszLocalLemmaBound

private lemma isProbabilityMeasure_uniform_fin {s : ℕ} (hs : 1 ≤ s) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin s))) := by
  have hs0 : 0 < s := hs
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hs0.ne') (ENNReal.natCast_ne_top s)

private lemma uniform_fin_real_singleton {s : ℕ} (i : Fin s) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin s)) {i}).toReal = 1 / (s : ℝ) := by
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private lemma ap_coords_inj {k N : ℕ} {a d : ℕ} (hd : 0 < d)
    (hlast : a + (k - 1) * d < N) :
    Function.Injective (fun u : Fin k ↦
      (⟨a + u.1 * d,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) hlast⟩ :
        Fin N)) := by
  intro u v huv
  have heq : a + u.1 * d = a + v.1 * d := congrArg Fin.val huv
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq))

private lemma measureReal_monoAPEvent_eq {s k N : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (a d : ℕ) (hd : 0 < d) (hlast : a + (k - 1) * d < N) :
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin s))
    let P : Measure (Fin N → Fin s) := Measure.pi (fun _ : Fin N ↦ μ)
    let pts : Fin k → Fin N := fun u ↦
      ⟨a + u.1 * d,
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) a) hlast⟩
    let E : Set (Fin N → Fin s) := {c | ∃ i : Fin s, ∀ u : Fin k, c (pts u) = i}
    P.real E = 1 / (s : ℝ) ^ (k - 1) := by
  intro μ P pts E
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_fin (by omega)
  have _ : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun (fun (v : Fin N) (c : Fin N → Fin s) ↦ c v) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hpts_inj : Function.Injective pts := ap_coords_inj hd hlast
  let Ei : Fin s → Set (Fin N → Fin s) := fun i ↦ {c | ∀ u : Fin k, c (pts u) = i}
  have hE_eq : E = ⋃ i : Fin s, Ei i := by
    ext c; simp [E, Ei]
  have hdisj : Pairwise (fun i j ↦ Disjoint (Ei i) (Ei j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro c hci hcj
    let u0 : Fin k := ⟨0, by omega⟩
    exact hij ((hci u0).symm.trans (hcj u0))
  have hmeas : ∀ i : Fin s, MeasurableSet (Ei i) := fun i ↦ by
    change MeasurableSet {c : Fin N → Fin s | ∀ u : Fin k, c (pts u) = i}
    rw [show {c : Fin N → Fin s | ∀ u : Fin k, c (pts u) = i} =
        ⋂ u : Fin k, (fun c : Fin N → Fin s ↦ c (pts u)) ⁻¹' ({i} : Set (Fin s)) by
      ext c; simp]
    exact MeasurableSet.iInter fun u ↦ (measurableSet_singleton i).preimage (measurable_pi_apply _)
  have hEi_real : ∀ i : Fin s, P.real (Ei i) = (1 / (s : ℝ)) ^ k := by
    intro i
    let S : Finset (Fin N) := Finset.univ.image pts
    have hEi_inter : Ei i = ⋂ v ∈ S, (fun c : Fin N → Fin s ↦ c v) ⁻¹' ({i} : Set (Fin s)) := by
      ext c
      simp only [Ei, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        S, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hc v ⟨u, hu⟩ ↦ hu ▸ hc u, fun hc u ↦ hc (pts u) ⟨u, rfl⟩⟩
    have hP_Ei : P (Ei i) = ∏ v ∈ S, P ((fun c : Fin N → Fin s ↦ c v) ⁻¹' ({i} : Set (Fin s))) := by
      rw [hEi_inter]
      exact hind.measure_inter_preimage_eq_mul S (fun _ _ ↦ measurableSet_singleton i)
    have hmarg : ∀ v : Fin N,
        P ((fun c : Fin N → Fin s ↦ c v) ⁻¹' ({i} : Set (Fin s))) = μ {i} := by
      intro v
      rw [← Measure.map_apply (measurable_pi_apply v) (measurableSet_singleton i),
        (measurePreserving_eval (fun _ : Fin N ↦ μ) v).map_eq]
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
    rw [measureReal_def, hP_Ei, ENNReal.toReal_prod]
    have hprod : ∏ v ∈ S, (P ((fun c : Fin N → Fin s ↦ c v) ⁻¹' ({i} : Set (Fin s)))).toReal =
        (1 / (s : ℝ)) ^ k := by
      calc
        ∏ v ∈ S, (P ((fun c : Fin N → Fin s ↦ c v) ⁻¹' ({i} : Set (Fin s)))).toReal
          = ∏ _v ∈ S, (1 / (s : ℝ)) := by
              refine Finset.prod_congr rfl fun v _ ↦ ?_
              rw [hmarg v, uniform_fin_real_singleton]
        _ = (1 / (s : ℝ)) ^ k := by rw [Finset.prod_const, hS_card]
    exact hprod
  rw [hE_eq, measureReal_iUnion_fintype hdisj hmeas]
  simp_rw [hEi_real, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkm : k = 1 + (k - 1) := by omega
  conv_lhs => rw [hkm, pow_add, pow_one, one_div_pow]
  field_simp [hs_ne]

private lemma card_inter_ap_le {k N : ℕ} (hN : 1 ≤ N)
    (J : Finset (Fin N × Fin N))
    (S : Fin N × Fin N → Set (Fin N))
    (hS : ∀ q, S q = {v : Fin N | ∃ u : Fin k, v.1 = q.1.1 + u.1 * q.2.1})
    (D : Digraph (Fin N × Fin N))
    (hD : ∀ p q, D.Adj p q ↔ ¬ Disjoint (S p) (S q))
    (p : Fin N × Fin N) :
    (D.outNeighborFinsetIn J p).card ≤ k ^ 2 * N := by
  classical
  let f : Fin k × Fin k × Fin N → Fin N × Fin N := fun t ↦
    (⟨(p.1.1 + t.1.1 * p.2.1 - t.2.1.1 * t.2.2.1) % N, Nat.mod_lt _ hN⟩, t.2.2)
  have hsub : D.outNeighborFinsetIn J p ⊆ Finset.univ.image f := by
    intro q hq
    rw [Digraph.mem_outNeighborFinsetIn, hD] at hq
    obtain ⟨_, _, hnd⟩ := hq
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, hxSp, hxSq⟩ := hnd
    rw [hS] at hxSp hxSq
    obtain ⟨u, hux⟩ := hxSp
    obtain ⟨v, hvx⟩ := hxSq
    refine Finset.mem_image.mpr ⟨(u, v, q.2), Finset.mem_univ _, ?_⟩
    have hq_lt : q.1.1 < N := q.1.2
    have hcalc : p.1.1 + u.1 * p.2.1 - v.1 * q.2.1 = q.1.1 := by
      have : q.1.1 + v.1 * q.2.1 = p.1.1 + u.1 * p.2.1 := hvx.symm.trans hux
      omega
    ext
    · change (p.1.1 + u.1 * p.2.1 - v.1 * q.2.1) % N = q.1.1
      rw [hcalc, Nat.mod_eq_of_lt hq_lt]
    · rfl
  calc
    (D.outNeighborFinsetIn J p).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k × Fin k × Fin N)).card := Finset.card_image_le
    _ = k ^ 2 * N := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      ring

/-- **Lovász Local Lemma lower bound for van der Waerden numbers**: if `1 ≤ s`, `2 ≤ k`, and
`4 * k ^ 2 * N ≤ s ^ (k - 1)`, then `Fin N` admits an `s`-coloring with no monochromatic
`k`-term arithmetic progression. -/
theorem not_isArithProgRamsey_of_four_mul_sq_mul_le {s k N : ℕ}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hbound : 4 * k ^ 2 * N ≤ s ^ (k - 1)) :
    ¬ IsArithProgRamsey N (fun _ : Fin s ↦ k) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro h
    obtain ⟨_, a, _, _, hu⟩ := h Fin.elim0
    obtain ⟨h0, _⟩ := hu 0 (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)
    exact Nat.not_lt_zero _ h0
  · have hs2 : 2 ≤ s := by
      by_contra hlt
      have hs1 : s = 1 := by omega
      subst hs1
      have hmin : 4 * 2 ^ 2 * 1 ≤ 4 * k ^ 2 * N := by nlinarith
      simp at hbound
      omega
    let μ : Measure (Fin s) := Measure.uniformOfFinset (Finset.univ : Finset (Fin s))
    let P : Measure (Fin N → Fin s) := Measure.pi (fun _ : Fin N ↦ μ)
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_fin hs
    have _ : IsProbabilityMeasure P := inferInstance
    let Ξ : Fin N → (Fin N → Fin s) → Fin s := fun v c ↦ c v
    have hΞ_meas : ∀ v : Fin N, Measurable (Ξ v) := fun v ↦ measurable_pi_apply v
    have hΞ_indep : iIndepFun Ξ P := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    let J : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun p : Fin N × Fin N ↦ 0 < p.2.1 ∧ p.1.1 + (k - 1) * p.2.1 < N
    let S : Fin N × Fin N → Set (Fin N) :=
      fun p ↦ {v : Fin N | ∃ u : Fin k, v.1 = p.1.1 + u.1 * p.2.1}
    let A : Fin N × Fin N → Set (Fin N → Fin s) :=
      fun p ↦ {c : Fin N → Fin s |
        ∃ i : Fin s, ∀ u : Fin k, ∀ hu : p.1.1 + u.1 * p.2.1 < N, c ⟨p.1.1 + u.1 * p.2.1, hu⟩ = i}
    have hA_supp : ∀ p : Fin N × Fin N,
        MeasurableSet[TauCeti.Probability.blockSigma Ξ (S p)] (A p) := by
      intro p
      let m := TauCeti.Probability.blockSigma Ξ (S p)
      have hset : A p = ⋃ i : Fin s, ⋂ (u : Fin k), ⋂ (hu : p.1.1 + u.1 * p.2.1 < N),
          (Ξ ⟨p.1.1 + u.1 * p.2.1, hu⟩) ⁻¹' ({i} : Set (Fin s)) := by
        ext c
        simp [A, Ξ]
      rw [hset]
      refine @MeasurableSet.iUnion _ _ m _ _ (fun i ↦ ?_)
      refine @MeasurableSet.iInter _ _ m _ _ (fun u ↦ ?_)
      refine @MeasurableSet.iInter _ _ m _ _ (fun hu ↦ ?_)
      have hv : (⟨p.1.1 + u.1 * p.2.1, hu⟩ : Fin N) ∈ S p := ⟨u, rfl⟩
      exact (measurableSet_singleton i).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Ξ) hv)
    let D : Digraph (Fin N × Fin N) := ⟨fun p q ↦ ¬ Disjoint (S p) (S q)⟩
    have hD : IsEventDependencyDigraph D A P :=
      isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep S hA_supp
        (fun _ _ _ hnd ↦ hnd)
    have hdeg : ∀ p ∈ J, (D.outNeighborFinsetIn J p).card ≤ k ^ 2 * N := fun p _ ↦
      card_inter_ap_le hN J S (fun _ ↦ rfl) D (fun _ _ ↦ Iff.rfl) p
    have hp : ∀ p ∈ J, P.real (A p) ≤ 1 / (s : ℝ) ^ (k - 1) := by
      intro p hpJ
      have hp_spec := (Finset.mem_filter.mp hpJ).2
      have hpts_lt : ∀ u : Fin k, p.1.1 + u.1 * p.2.1 < N := fun u ↦
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right p.2.1 (by omega)) p.1.1)
          hp_spec.2
      have hA_eq : A p = {c : Fin N → Fin s |
          ∃ i : Fin s, ∀ u : Fin k, c ⟨p.1.1 + u.1 * p.2.1, hpts_lt u⟩ = i} := by
        ext c
        simp only [A, Set.mem_ofPred_eq]
        exact ⟨fun ⟨i, hc⟩ ↦ ⟨i, fun u ↦ hc u (hpts_lt u)⟩,
          fun ⟨i, hc⟩ ↦ ⟨i, fun u _ ↦ hc u⟩⟩
      rw [hA_eq]
      exact (measureReal_monoAPEvent_eq hs2 hk p.1.1 p.2.1 hp_spec.1 hp_spec.2).le
    have hdeg_pos : 1 ≤ k ^ 2 * N := by nlinarith
    have hcrit : 4 * (1 / (s : ℝ) ^ (k - 1)) * ((k ^ 2 * N : ℕ) : ℝ) ≤ 1 := by
      have hs_pow_pos : (0 : ℝ) < (s : ℝ) ^ (k - 1) := by positivity
      have hbound_real : (4 * k ^ 2 * N : ℝ) ≤ (s : ℝ) ^ (k - 1) := by exact_mod_cast hbound
      calc
        4 * (1 / (s : ℝ) ^ (k - 1)) * ((k ^ 2 * N : ℕ) : ℝ)
          = (4 * k ^ 2 * N : ℝ) / (s : ℝ) ^ (k - 1) := by push_cast; ring
        _ ≤ 1 := (div_le_one hs_pow_pos).mpr hbound_real
    have hpos : 0 < P.real (⋂ p ∈ J, (A p)ᶜ) :=
      symmetric_lovasz_local_lemma_four_mul_pos hD hdeg_pos hp hdeg hcrit
    have hne : (⋂ p ∈ J, (A p)ᶜ).Nonempty := by
      by_contra hempty
      exact lt_irrefl 0 ((Set.not_nonempty_iff_eq_empty.mp hempty ▸ hpos : 0 < P.real ∅).trans_eq
        measureReal_empty)
    obtain ⟨c, hc⟩ := hne
    rw [not_isArithProgRamsey_iff]
    refine ⟨c, ?_⟩
    rintro ⟨i, a, d, hd, hu⟩
    obtain ⟨h0, _⟩ := hu 0 (lt_of_lt_of_le zero_lt_two hk)
    obtain ⟨hlast, _⟩ := hu (k - 1) (by dsimp only; omega)
    have ha_lt : a < N := by simpa using h0
    have hd_lt : d < N := by
      have h1 : 1 ≤ k - 1 := by omega
      have hmul : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d h1
      omega
    let p : Fin N × Fin N := (⟨a, ha_lt⟩, ⟨d, hd_lt⟩)
    have hpJ : p ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hd, hlast⟩
    have hc_not : c ∉ A p := Set.mem_iInter₂.mp hc p hpJ
    refine hc_not ⟨i, fun u _ ↦ ?_⟩
    obtain ⟨_, hcu⟩ := hu u.1 (lt_of_lt_of_le u.2 le_rfl)
    exact hcu

/-- **Lovász Local Lemma upper bound for `PaperLib.Nat.inverseVanDerWaerden`**: whenever `1 ≤ s`,
`2 ≤ k`, and `4 * k ^ 2 * N ≤ s ^ (k - 1)`, we have `PaperLib.Nat.inverseVanDerWaerden s N < k`. -/
theorem inverseVanDerWaerden_lt_of_pow_ge {s k N : ℕ}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hbound : 4 * k ^ 2 * N ≤ s ^ (k - 1)) :
    inverseVanDerWaerden s N < k :=
  (inverseVanDerWaerden_lt_iff hs).mpr
    (not_isArithProgRamsey_of_four_mul_sq_mul_le hs hk hbound)

end LovaszLocalLemmaBound

end PaperLib.Nat
