/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Capacity.DecompositionIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import PaperLib.MeasureTheory.Capacity.PanIntegralComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Additivity and Nonnegative Homogeneity of the Pan Integral

This module proves that on a sub-additive monotone measure space `(X, ℬ, μ)`, the Pan integral is
positively homogeneous and additive on nonnegative measurable functions, following
Ouyang–Li–Mesiar (2017). All results are proved unconditionally under standard Lean axioms.

## Main results

- `MeasureTheory.panIntegral_smul_nonneg`: nonnegative homogeneity
  `∫^{pan} (c * f) dμ = c * ∫^{pan} f dμ` for `c ≥ 0`.
- `MeasureTheory.panIntegral_add_ge_of_isSubadditiveMeasure`: superadditivity of the Pan integral
  on sub-additive monotone measure spaces.
- `MeasureTheory.panIntegral_add_le_of_isSubadditiveMeasure`: subadditivity of the Pan integral for
  nonnegative measurable functions on sub-additive monotone measure spaces.
- `MeasureTheory.panIntegral_add`: full additivity
  `∫^{pan} (f + g) dμ = ∫^{pan} f dμ + ∫^{pan} g dμ` for nonnegative measurable functions.

## References

- Yao Ouyang, Jun Li, and Radko Mesiar, *Coincidences of the concave integral and the Pan-integral*,
  Symmetry 9 (2017), no. 6, 90, `doi:10.3390/sym9060090`.
- Zhenyuan Wang and George J. Klir, *Generalized Measure Theory*, Springer, New York, 2008,
  `doi:10.1007/978-0-387-76852-6`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Linearity of the Pan Integral on Sub-Additive Monotone Measure Spaces -/

section Linearity

variable {X : Type*} [MeasurableSpace X]

/-- Nonnegative homogeneity of the Pan integral for `c ≥ 0`. -/
theorem panIntegral_smul_nonneg {μ : Set X → ℝ≥0∞} (hμ : IsMonotoneMeasure μ)
    {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    panIntegral μ (fun x ↦ c * f x) = (c : EReal) * panIntegral μ f := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp only [zero_mul, EReal.coe_zero]
    exact lowerDecompIntegral_zero_of_isNonneg hμ (h𝒮 := trivial)
  · exact lowerDecompIntegral_smul_pos μ .finPartNonneg hpos f

private lemma ereal_coe_ennreal_ofReal_mul {r : ℝ} (hr : 0 ≤ r) (x : ℝ≥0∞) :
    ((ENNReal.ofReal r * x : ℝ≥0∞) : EReal) = (r : EReal) * (x : EReal) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hr]

private lemma ereal_iSup_add_iSup_le {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (u : ι₁ → EReal) (v : ι₂ → EReal) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    {w : EReal} (huv : ∀ i j, u i + v j ≤ w) :
    (⨆ i, u i) + (⨆ j, v j) ≤ w := by
  obtain ⟨i₀⟩ := ‹Nonempty ι₁›
  obtain ⟨j₀⟩ := ‹Nonempty ι₂›
  have hU_nonneg : 0 ≤ ⨆ i, u i := (hu i₀).trans (le_iSup u i₀)
  have hV_nonneg : 0 ≤ ⨆ j, v j := (hv j₀).trans (le_iSup v j₀)
  have hU_ne_bot : (⨆ i, u i) ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hU_nonneg).ne'
  have hV_ne_bot : (⨆ j, v j) ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hV_nonneg).ne'
  rcases eq_top_or_lt_top (⨆ i, u i) with hU_top | hU_lt
  · have hw_top : w = ⊤ := by
      refine eq_top_iff.mpr (EReal.le_of_forall_lt_iff_le.mp fun r hx ↦ ?_)
      have hlt : (r : EReal) < ⨆ i, u i := hU_top ▸ EReal.coe_lt_top r
      rcases lt_iSup_iff.mp hlt with ⟨i, hi⟩
      have hcontra : (r : EReal) < (r : EReal) :=
        calc (r : EReal) < u i := hi
          _ = u i + 0 := (add_zero _).symm
          _ ≤ u i + v j₀ := add_le_add_right (hv j₀) _
          _ ≤ w := huv i j₀
          _ < (r : EReal) := hx
      exact absurd hcontra (lt_irrefl _)
    rw [hw_top]; exact le_top
  · rcases eq_top_or_lt_top (⨆ j, v j) with hV_top | hV_lt
    · have hw_top : w = ⊤ := by
        refine eq_top_iff.mpr (EReal.le_of_forall_lt_iff_le.mp fun r hx ↦ ?_)
        have hlt : (r : EReal) < ⨆ j, v j := hV_top ▸ EReal.coe_lt_top r
        rcases lt_iSup_iff.mp hlt with ⟨j, hj⟩
        have hcontra : (r : EReal) < (r : EReal) :=
          calc (r : EReal) < v j := hj
            _ = 0 + v j := (zero_add _).symm
            _ ≤ u i₀ + v j := add_le_add_left (hu i₀) _
            _ ≤ w := huv i₀ j
            _ < (r : EReal) := hx
        exact absurd hcontra (lt_irrefl _)
      rw [hw_top]; exact le_top
    · rcases eq_top_or_lt_top w with rfl | hw_lt
      · exact le_top
      · have hw_nonneg : 0 ≤ w := (add_nonneg (hu i₀) (hv j₀)).trans (huv i₀ j₀)
        have hw_ne_bot : w ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hw_nonneg).ne'
        set U := ⨆ i, u i
        set V := ⨆ j, v j
        have hU_coe : ((U.toReal : ℝ) : EReal) = U := EReal.coe_toReal hU_lt.ne hU_ne_bot
        have hV_coe : ((V.toReal : ℝ) : EReal) = V := EReal.coe_toReal hV_lt.ne hV_ne_bot
        have hw_coe : ((w.toReal : ℝ) : EReal) = w := EReal.coe_toReal hw_lt.ne hw_ne_bot
        rw [← hU_coe, ← hV_coe, ← hw_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hlt1 : ((U.toReal - ε / 2 : ℝ) : EReal) < ⨆ i, u i :=
          calc ((U.toReal - ε / 2 : ℝ) : EReal) < ((U.toReal : ℝ) : EReal) := by
                rw [EReal.coe_lt_coe_iff]; linarith
            _ = ⨆ i, u i := hU_coe
        have hlt2 : ((V.toReal - ε / 2 : ℝ) : EReal) < ⨆ j, v j :=
          calc ((V.toReal - ε / 2 : ℝ) : EReal) < ((V.toReal : ℝ) : EReal) := by
                rw [EReal.coe_lt_coe_iff]; linarith
            _ = ⨆ j, v j := hV_coe
        rcases lt_iSup_iff.mp hlt1 with ⟨i, hi⟩
        rcases lt_iSup_iff.mp hlt2 with ⟨j, hj⟩
        have hsum : (((U.toReal - ε / 2) + (V.toReal - ε / 2) : ℝ) : EReal) ≤
            ((w.toReal : ℝ) : EReal) := by
          rw [EReal.coe_add, hw_coe]
          exact (add_le_add hi.le hj.le).trans (huv i j)
        rw [EReal.coe_le_coe_iff] at hsum
        linarith

/-- Superadditivity `∫^{pan} f dμ + ∫^{pan} g dμ ≤ ∫^{pan} (f + g) dμ` for nonnegative functions
on any sub-additive monotone measure space. -/
theorem panIntegral_add_ge_of_isSubadditiveMeasure {μ : Set X → ℝ≥0∞}
    (hμ : IsSubadditiveMeasure μ) {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    panIntegral μ f + panIntegral μ g ≤ panIntegral μ (fun x ↦ f x + g x) := by
  rw [panIntegral_eq_sdIntegral_of_isSubadditiveMeasure hμ (fun x ↦ f x + g x)]
  let Lf := { φ : SimpleDecompRepr X //
    DecompSimpleFamily.finPartNonneg.Mem μ φ ∧ ∀ x, φ.evalEReal x ≤ (f x : EReal) }
  let Lg := { ψ : SimpleDecompRepr X //
    DecompSimpleFamily.finPartNonneg.Mem μ ψ ∧ ∀ x, ψ.evalEReal x ≤ (g x : EReal) }
  have h0f : Lf := ⟨.finite 1 (fun _ ↦ 0) (fun _ ↦ univ),
    DecompSimpleFamily.zero_mem μ .finPartNonneg, fun x ↦ by simp [EReal.coe_nonneg.mpr (hf x)]⟩
  have h0g : Lg := ⟨.finite 1 (fun _ ↦ 0) (fun _ ↦ univ),
    DecompSimpleFamily.zero_mem μ .finPartNonneg, fun x ↦ by simp [EReal.coe_nonneg.mpr (hg x)]⟩
  have : Nonempty Lf := ⟨h0f⟩
  have : Nonempty Lg := ⟨h0g⟩
  have hrewrite_f : panIntegral μ f = ⨆ p : Lf, p.1.basicSum μ := by
    rw [panIntegral_def, lowerDecompIntegral_def]
    refine le_antisymm ?_ (iSup_le fun p ↦ le_lowerDecompIntegral p.2.1 p.2.2)
    refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
    exact le_iSup (fun p : Lf ↦ p.1.basicSum μ) ⟨φ, hφ, hle⟩
  have hrewrite_g : panIntegral μ g = ⨆ q : Lg, q.1.basicSum μ := by
    rw [panIntegral_def, lowerDecompIntegral_def]
    refine le_antisymm ?_ (iSup_le fun q ↦ le_lowerDecompIntegral q.2.1 q.2.2)
    refine iSup₂_le fun ψ hψ ↦ iSup_le fun hle ↦ ?_
    exact le_iSup (fun q : Lg ↦ q.1.basicSum μ) ⟨ψ, hψ, hle⟩
  rw [hrewrite_f, hrewrite_g]
  refine ereal_iSup_add_iSup_le (fun p : Lf ↦ p.1.basicSum μ) (fun q : Lg ↦ q.1.basicSum μ)
    (fun p ↦ SimpleDecompRepr.basicSum_nonneg
      (p.2.1.isNonnegCoeff (h𝒮 := by trivial)) p.2.1.isSummableWith)
    (fun q ↦ SimpleDecompRepr.basicSum_nonneg
      (q.2.1.isNonnegCoeff (h𝒮 := by trivial)) q.2.1.isSummableWith)
    fun p q ↦ ?_
  rcases p.2.1 with ⟨n, a, A, hp_eq, hMa, hNa, hPa⟩
  rcases q.2.1 with ⟨m, b, B, hq_eq, hMb, hNb, hPb⟩
  rw [hp_eq] at hMa hNa hPa
  rw [hq_eq] at hMb hNb hPb
  let φ : SimpleDecompRepr X := .finite (n + m) (Fin.append a b) (Fin.append A B)
  have hφ_M : φ.IsMeasurable := fun k ↦
    Fin.addCases (fun i ↦ by simpa using hMa i) (fun j ↦ by simpa using hMb j) k
  have hφ_N : φ.IsNonnegCoeff := fun k ↦
    Fin.addCases (fun i ↦ by simpa using hNa i) (fun j ↦ by simpa using hNb j) k
  have hφ_C : φ.IsCovering := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hxA : x ∈ ⋃ i, A i := hPa.2.symm ▸ mem_univ x
    rcases mem_iUnion.mp hxA with ⟨i, hxi⟩
    exact ⟨Fin.castAdd m i, by simpa using hxi⟩
  have hφ_le : ∀ x, φ.evalEReal x ≤ ((f x + g x : ℝ) : EReal) := by
    intro x
    have h1 := p.2.2 x
    have h2 := q.2.2 x
    rw [hp_eq, SimpleDecompRepr.evalEReal_finite] at h1
    rw [hq_eq, SimpleDecompRepr.evalEReal_finite] at h2
    dsimp only [φ]
    rw [SimpleDecompRepr.evalEReal_finite, Fin.sum_univ_add, EReal.coe_add]
    have heq1 : (∑ i : Fin n, (Fin.append A B (Fin.castAdd m i)).indicator
        (fun _ ↦ Fin.append a b (Fin.castAdd m i)) x) =
        ∑ i : Fin n, (A i).indicator (fun _ ↦ a i) x :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    have heq2 : (∑ j : Fin m, (Fin.append A B (Fin.natAdd n j)).indicator
        (fun _ ↦ Fin.append a b (Fin.natAdd n j)) x) =
        ∑ j : Fin m, (B j).indicator (fun _ ↦ b j) x :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [heq1, heq2, EReal.coe_add]
    exact add_le_add h1 h2
  have hφ_sum : φ.basicSum μ = p.1.basicSum μ + q.1.basicSum μ := by
    rw [hp_eq, hq_eq]
    dsimp only [φ]
    rw [SimpleDecompRepr.basicSum_finite, SimpleDecompRepr.basicSum_finite,
      SimpleDecompRepr.basicSum_finite, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [← hφ_sum]
  exact le_lowerDecompIntegral ⟨n + m, _, _, rfl, hφ_M, hφ_N, hφ_C⟩ hφ_le

section SubadditivityHelpers

omit [MeasurableSpace X] in
private def sliceBlock {n : ℕ} (a : Fin n → ℝ) (A : Fin n → Set X) (f : X → ℝ) (N : ℕ) :
    Fin n × Fin (N + 1) → Set X :=
  fun p ↦
    if (p.2 : ℕ) < N then
      A p.1 ∩ { x | ((p.2 : ℕ) : ℝ) / (N : ℝ) * a p.1 ≤ f x ∧
        f x < (((p.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1 }
    else
      A p.1 ∩ { x | a p.1 ≤ f x }

private noncomputable def sliceCoeffLeft {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (p : Fin n × Fin (N + 1)) : ℝ :=
  if (p.2 : ℕ) < N then ((p.2 : ℕ) : ℝ) / (N : ℝ) * a p.1 else a p.1

private noncomputable def sliceCoeffRight {n : ℕ} (a : Fin n → ℝ) (N : ℕ)
    (p : Fin n × Fin (N + 1)) : ℝ :=
  if (p.2 : ℕ) < N then ((N - 1 - (p.2 : ℕ) : ℕ) : ℝ) / (N : ℝ) * a p.1 else 0

private lemma measurableSet_sliceBlock {n : ℕ} {a : Fin n → ℝ} {A : Fin n → Set X}
    (hM : ∀ k, MeasurableSet (A k)) {f : X → ℝ} (hf_meas : Measurable f) (N : ℕ)
    (p : Fin n × Fin (N + 1)) :
    MeasurableSet (sliceBlock a A f N p) := by
  dsimp only [sliceBlock]
  split_ifs
  · exact (hM p.1).inter
      ((measurableSet_le measurable_const hf_meas).inter
        (measurableSet_lt hf_meas measurable_const))
  · exact (hM p.1).inter (measurableSet_le measurable_const hf_meas)

omit [MeasurableSpace X] in
private lemma pairwise_disjoint_sliceBlock {n : ℕ} {a : Fin n → ℝ} (hN : ∀ k, 0 ≤ a k)
    {A : Fin n → Set X} (hP : Pairwise fun i j ↦ Disjoint (A i) (A j)) (f : X → ℝ)
    {N : ℕ} (hNpos : 0 < N) :
    Pairwise fun p q ↦ Disjoint (sliceBlock a A f N p) (sliceBlock a A f N q) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  have hp1 : x ∈ A p.1 := by dsimp only [sliceBlock] at hxp; split_ifs at hxp <;> exact hxp.1
  have hq1 : x ∈ A q.1 := by dsimp only [sliceBlock] at hxq; split_ifs at hxq <;> exact hxq.1
  have hk : p.1 = q.1 := by_contra fun hne ↦ Set.disjoint_left.mp (hP hne) hp1 hq1
  have hm : (p.2 : ℕ) ≠ (q.2 : ℕ) := fun h ↦ hpq (Prod.ext hk (Fin.ext h))
  have hp2_lt : (p.2 : ℕ) < N + 1 := p.2.isLt
  have hq2_lt : (q.2 : ℕ) < N + 1 := q.2.isLt
  have hbranch : ∀ r : Fin n × Fin (N + 1), x ∈ sliceBlock a A f N r →
      if (r.2 : ℕ) < N then
        ((r.2 : ℕ) : ℝ) / (N : ℝ) * a p.1 ≤ f x ∧
          f x < (((r.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1
      else a p.1 ≤ f x := by
    intro r hxr
    dsimp only [sliceBlock] at hxr
    have hr1 : r.1 = p.1 :=
      by_contra fun hne ↦ Set.disjoint_left.mp (hP hne) (by split_ifs at hxr <;> exact hxr.1) hp1
    rw [hr1] at hxr
    split_ifs at hxr ⊢ <;> exact hxr.2
  have bp := hbranch p hxp
  have bq := hbranch q hxq
  have ha_pos : 0 < a p.1 := by
    rcases eq_or_lt_of_le (hN p.1) with ha0 | hapos
    · by_cases hp2 : (p.2 : ℕ) < N
      · simp only [hp2, ↓reduceIte, ← ha0, mul_zero] at bp
        linarith [bp.1, bp.2]
      · have hq2 : (q.2 : ℕ) < N := by omega
        simp only [hq2, ↓reduceIte, ← ha0, mul_zero] at bq
        linarith [bq.1, bq.2]
    · exact hapos
  split_ifs at bp with hp2
  · split_ifs at bq with hq2
    · rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hle_nat : ((p.2 : ℕ) + 1 : ℝ) ≤ (q.2 : ℕ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        have h1 : (((p.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1 ≤
            ((q.2 : ℕ) : ℝ) / (N : ℝ) * a p.1 := by
          push_cast
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_nat hN_nonneg) ha_pos.le
        linarith [bp.2, bq.1]
      · have hle_nat : ((q.2 : ℕ) + 1 : ℝ) ≤ (p.2 : ℕ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        have h1 : (((q.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1 ≤
            ((p.2 : ℕ) : ℝ) / (N : ℝ) * a p.1 := by
          push_cast
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_nat hN_nonneg) ha_pos.le
        linarith [bq.2, bp.1]
    · have hle_nat : (((p.2 : ℕ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp2
      have h1 : (((p.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1 ≤ a p.1 := by
        calc (((p.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1
            ≤ (N : ℝ) / (N : ℝ) * a p.1 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_nat hN_nonneg) ha_pos.le
          _ = a p.1 := by rw [div_self hN_ne, one_mul]
      linarith [bp.2, bq]
  · split_ifs at bq with hq2
    · have hle_nat : (((q.2 : ℕ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq2
      have h1 : (((q.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1 ≤ a p.1 := by
        calc (((q.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p.1
            ≤ (N : ℝ) / (N : ℝ) * a p.1 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_nat hN_nonneg) ha_pos.le
          _ = a p.1 := by rw [div_self hN_ne, one_mul]
      linarith [bq.2, bp]
    · exact absurd (by omega) hm

omit [MeasurableSpace X] in
private lemma iUnion_sliceBlock_eq {n : ℕ} (a : Fin n → ℝ) (A : Fin n → Set X) {f : X → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) {N : ℕ} (hNpos : 0 < N) (k : Fin n) :
    (⋃ m : Fin (N + 1), sliceBlock a A f N (k, m)) = A k := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨m, hxm⟩
    dsimp only [sliceBlock] at hxm
    split_ifs at hxm <;> exact hxm.1
  · intro hxk
    by_cases hfx : a k ≤ f x
    · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
      dsimp only [sliceBlock]
      split_ifs with hlt
      · exact absurd hlt (lt_irrefl N)
      · exact ⟨hxk, hfx⟩
    · push Not at hfx
      have ha_pos : 0 < a k := lt_of_le_of_lt (hf_nonneg x) hfx
      have hq_nonneg : 0 ≤ f x / a k * (N : ℝ) :=
        mul_nonneg (div_nonneg (hf_nonneg x) ha_pos.le) hN_nonneg
      let m₀ : ℕ := Nat.floor (f x / a k * (N : ℝ))
      have hm₀_lt : m₀ < N := by
        dsimp only [m₀]
        rw [Nat.floor_lt hq_nonneg]
        calc f x / a k * (N : ℝ) < 1 * (N : ℝ) :=
              mul_lt_mul_of_pos_right ((div_lt_one ha_pos).mpr hfx) (Nat.cast_pos.mpr hNpos)
          _ = (N : ℝ) := one_mul _
      refine ⟨⟨m₀, Nat.lt_succ_of_lt hm₀_lt⟩, ?_⟩
      dsimp only [sliceBlock]
      split_ifs
      refine ⟨hxk, ?_, ?_⟩
      · have hfloor_le : (m₀ : ℝ) ≤ f x / a k * (N : ℝ) := Nat.floor_le hq_nonneg
        calc (m₀ : ℝ) / (N : ℝ) * a k
            ≤ (f x / a k * (N : ℝ)) / (N : ℝ) * a k :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfloor_le hN_nonneg) ha_pos.le
          _ = f x := by field_simp [ha_pos.ne', hN_ne]
      · have hlt_floor : f x / a k * (N : ℝ) < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        push_cast
        calc f x = (f x / a k * (N : ℝ)) / (N : ℝ) * a k := by field_simp [ha_pos.ne', hN_ne]
          _ < ((m₀ : ℝ) + 1) / (N : ℝ) * a k :=
              mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt_floor (Nat.cast_pos.mpr hNpos))
                ha_pos

omit [MeasurableSpace X] in
private lemma iUnion_sliceBlock_univ {n : ℕ} (a : Fin n → ℝ) {A : Fin n → Set X}
    (hcov : (⋃ k, A k) = univ) {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    {N : ℕ} (hNpos : 0 < N) :
    (⋃ p : Fin n × Fin (N + 1), sliceBlock a A f N p) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  have hxU : x ∈ ⋃ k, A k := hcov.symm ▸ mem_univ x
  rcases mem_iUnion.mp hxU with ⟨k, hxk⟩
  rw [← iUnion_sliceBlock_eq a A hf_nonneg hNpos k] at hxk
  rcases mem_iUnion.mp hxk with ⟨m, hxm⟩
  exact ⟨(k, m), hxm⟩

omit [MeasurableSpace X] in
private lemma sliceRepr_evalEReal_le_left {n : ℕ} (a : Fin n → ℝ) (A : Fin n → Set X)
    {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) {N : ℕ} (hN : ∀ k, 0 ≤ a k)
    (hP : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hcov : (⋃ k, A k) = univ) (hNpos : 0 < N) :
    let e : Fin (n * (N + 1)) ≃ Fin n × Fin (N + 1) := finProdFinEquiv.symm
    ∀ x, (SimpleDecompRepr.finite (n * (N + 1))
      (fun i ↦ sliceCoeffLeft a N (e i)) (fun i ↦ sliceBlock a A f N (e i))).evalEReal x ≤
      (f x : EReal) := by
  intro e x
  have hB_disj := pairwise_disjoint_sliceBlock hN hP f hNpos
  have hB_univ := iUnion_sliceBlock_univ a hcov hf_nonneg hNpos
  rw [SimpleDecompRepr.evalEReal_finite, EReal.coe_le_coe_iff]
  have hxU : x ∈ ⋃ p, sliceBlock a A f N p := hB_univ.symm ▸ mem_univ x
  rcases mem_iUnion.mp hxU with ⟨p₀, hxp₀⟩
  let i₀ := e.symm p₀
  have hxi₀ : x ∈ sliceBlock a A f N (e i₀) := by simpa [i₀, e] using hxp₀
  rw [Finset.sum_eq_single i₀]
  · rw [indicator_of_mem hxi₀]
    have hxp₀' := hxp₀
    dsimp only [sliceBlock] at hxp₀'
    dsimp only [sliceCoeffLeft, i₀, e]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
    split_ifs at hxp₀' ⊢
    · exact hxp₀'.2.1
    · exact hxp₀'.2
  · intro i _ hi
    rw [indicator_of_notMem]
    intro hxi
    exact Set.disjoint_left.mp (hB_disj (e.injective.ne hi)) hxi hxi₀
  · intro h; exact absurd (Finset.mem_univ i₀) h

omit [MeasurableSpace X] in
private lemma sliceRepr_evalEReal_le_right {n : ℕ} (a : Fin n → ℝ) (A : Fin n → Set X)
    {f g : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x) {N : ℕ}
    (hN : ∀ k, 0 ≤ a k) (hP : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcov : (⋃ k, A k) = univ)
    (hle : ∀ x, (SimpleDecompRepr.finite n a A).evalEReal x ≤ ((f x + g x : ℝ) : EReal))
    (hNpos : 0 < N) :
    let e : Fin (n * (N + 1)) ≃ Fin n × Fin (N + 1) := finProdFinEquiv.symm
    ∀ x, (SimpleDecompRepr.finite (n * (N + 1))
      (fun i ↦ sliceCoeffRight a N (e i)) (fun i ↦ sliceBlock a A f N (e i))).evalEReal x ≤
      (g x : EReal) := by
  intro e x
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hB_disj := pairwise_disjoint_sliceBlock hN hP f hNpos
  have hB_univ := iUnion_sliceBlock_univ a hcov hf_nonneg hNpos
  rw [SimpleDecompRepr.evalEReal_finite, EReal.coe_le_coe_iff]
  have hxU : x ∈ ⋃ p, sliceBlock a A f N p := hB_univ.symm ▸ mem_univ x
  rcases mem_iUnion.mp hxU with ⟨p₀, hxp₀⟩
  let i₀ := e.symm p₀
  have hxi₀ : x ∈ sliceBlock a A f N (e i₀) := by simpa [i₀, e] using hxp₀
  rw [Finset.sum_eq_single i₀]
  · rw [indicator_of_mem hxi₀]
    have hxp₀' := hxp₀
    dsimp only [sliceBlock] at hxp₀'
    dsimp only [sliceCoeffRight, i₀, e]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
    split_ifs at hxp₀' ⊢ with hm
    · have hle_x := hle x
      rw [SimpleDecompRepr.evalEReal_finite, EReal.coe_le_coe_iff] at hle_x
      have hak_le : a p₀.1 ≤ f x + g x := by
        calc a p₀.1 = (A p₀.1).indicator (fun _ ↦ a p₀.1) x :=
              (indicator_of_mem hxp₀'.1 (fun _ ↦ a p₀.1)).symm
          _ ≤ ∑ k : Fin n, (A k).indicator (fun _ ↦ a k) x :=
              Finset.single_le_sum (fun k _ ↦ indicator_nonneg (fun _ _ ↦ hN k) x)
                (Finset.mem_univ p₀.1)
          _ ≤ f x + g x := hle_x
      have hsub_cast : ((N - 1 - (p₀.2 : ℕ) : ℕ) : ℝ) = (N : ℝ) - 1 - (p₀.2 : ℕ) := by
        have hle1 : (p₀.2 : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt hm
        rw [Nat.cast_sub hle1, Nat.cast_sub (Nat.succ_le_of_lt hNpos), Nat.cast_one]
      have hcoeff : ((N - 1 - (p₀.2 : ℕ) : ℕ) : ℝ) / (N : ℝ) * a p₀.1 =
          a p₀.1 - (((p₀.2 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) * a p₀.1 := by
        rw [hsub_cast]; push_cast; field_simp [hN_ne]; ring
      rw [hcoeff]
      linarith [hxp₀'.2.2]
    · exact hg_nonneg x
  · intro i _ hi
    rw [indicator_of_notMem]
    intro hxi
    exact Set.disjoint_left.mp (hB_disj (e.injective.ne hi)) hxi hxi₀
  · intro h; exact absurd (Finset.mem_univ i₀) h

omit [MeasurableSpace X] in
private lemma sliceCoeff_add_ge {n : ℕ} (a : Fin n → ℝ) (hN : ∀ k, 0 ≤ a k)
    {N : ℕ} (hNpos : 0 < N) (p : Fin n × Fin (N + 1)) :
    ((N - 1 : ℕ) : ℝ) / (N : ℝ) * a p.1 ≤ sliceCoeffLeft a N p + sliceCoeffRight a N p := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  dsimp only [sliceCoeffLeft, sliceCoeffRight]
  split_ifs with hm
  · have hle1 : (p.2 : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt hm
    have hsub_cast : ((N - 1 - (p.2 : ℕ) : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) - (p.2 : ℕ) := by
      rw [Nat.cast_sub hle1]
    rw [← add_mul, ← add_div, hsub_cast, add_sub_cancel]
  · have hle_num : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc ((N - 1 : ℕ) : ℝ) / (N : ℝ) * a p.1
        ≤ (N : ℝ) / (N : ℝ) * a p.1 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_num hN_nonneg) (hN p.1)
      _ = a p.1 + 0 := by rw [div_self hN_ne, one_mul, add_zero]

private lemma sliceRepr_basicSum_le {μ : Set X → ℝ≥0∞} (hμ : IsSubadditiveMeasure μ)
    {n : ℕ} (a : Fin n → ℝ) (A : Fin n → Set X) (f : X → ℝ)
    (hM : ∀ k, MeasurableSet (A k)) (hN : ∀ k, 0 ≤ a k)
    (hP : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) {N : ℕ} (hNpos : 0 < N) :
    let e : Fin (n * (N + 1)) ≃ Fin n × Fin (N + 1) := finProdFinEquiv.symm
    let φf : SimpleDecompRepr X :=
      .finite (n * (N + 1)) (fun i ↦ sliceCoeffLeft a N (e i)) (fun i ↦ sliceBlock a A f N (e i))
    let φg : SimpleDecompRepr X :=
      .finite (n * (N + 1)) (fun i ↦ sliceCoeffRight a N (e i)) (fun i ↦ sliceBlock a A f N (e i))
    ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : EReal) *
      (SimpleDecompRepr.finite n a A).basicSum μ ≤
      φf.basicSum μ + φg.basicSum μ := by
  intro e φf φg
  have hB_meas : ∀ p, MeasurableSet (sliceBlock a A f N p) :=
    measurableSet_sliceBlock hM hf_meas N
  have hB_disj := pairwise_disjoint_sliceBlock hN hP f hNpos
  have hN_orig : (SimpleDecompRepr.finite n a A).IsNonnegCoeff := hN
  have hφf_N : φf.IsNonnegCoeff := fun i ↦ by
    dsimp only [φf, sliceCoeffLeft]; split_ifs <;> positivity [hN (e i).1]
  have hφg_N : φg.IsNonnegCoeff := fun i ↦ by
    dsimp only [φg, sliceCoeffRight]; split_ifs <;> positivity [hN (e i).1]
  have hfactor_nonneg : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  rw [SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hN_orig trivial,
    SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hφf_N trivial,
    SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hφg_N trivial,
    ← ereal_coe_ennreal_ofReal_mul hfactor_nonneg,
    ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
  dsimp only [φf, φg]
  rw [SimpleDecompRepr.basicSumENNReal_finite, SimpleDecompRepr.basicSumENNReal_finite,
    SimpleDecompRepr.basicSumENNReal_finite, ← Finset.sum_add_distrib]
  have hreindex : (∑ i : Fin (n * (N + 1)),
      (ENNReal.ofReal (sliceCoeffLeft a N (e i)) * μ (sliceBlock a A f N (e i)) +
        ENNReal.ofReal (sliceCoeffRight a N (e i)) * μ (sliceBlock a A f N (e i)))) =
      ∑ p : Fin n × Fin (N + 1),
        (ENNReal.ofReal (sliceCoeffLeft a N p) * μ (sliceBlock a A f N p) +
          ENNReal.ofReal (sliceCoeffRight a N p) * μ (sliceBlock a A f N p)) :=
    Equiv.sum_comp e fun p ↦
      ENNReal.ofReal (sliceCoeffLeft a N p) * μ (sliceBlock a A f N p) +
        ENNReal.ofReal (sliceCoeffRight a N p) * μ (sliceBlock a A f N p)
  rw [hreindex, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsub_k : μ (A k) ≤ ∑ m : Fin (N + 1), μ (sliceBlock a A f N (k, m)) := by
    calc μ (A k) = μ (⋃ m : Fin (N + 1), sliceBlock a A f N (k, m)) := by
          rw [iUnion_sliceBlock_eq a A hf_nonneg hNpos k]
      _ = μ (⋃ m ∈ Finset.univ, sliceBlock a A f N (k, m)) := by simp
      _ ≤ ∑ m : Fin (N + 1), μ (sliceBlock a A f N (k, m)) :=
          hμ.biUnion_le_sum Finset.univ (fun m ↦ sliceBlock a A f N (k, m))
            (fun m _ ↦ hB_meas (k, m))
            (fun m₁ _ m₂ _ hm ↦ hB_disj fun h ↦ hm (congrArg Prod.snd h))
  calc ENNReal.ofReal (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (ENNReal.ofReal (a k) * μ (A k))
      = ENNReal.ofReal (((N - 1 : ℕ) : ℝ) / (N : ℝ) * a k) * μ (A k) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hfactor_nonneg]
    _ ≤ ENNReal.ofReal (((N - 1 : ℕ) : ℝ) / (N : ℝ) * a k) *
          ∑ m : Fin (N + 1), μ (sliceBlock a A f N (k, m)) :=
        mul_le_mul_of_nonneg_left hsub_k zero_le
    _ = ∑ m : Fin (N + 1),
          ENNReal.ofReal (((N - 1 : ℕ) : ℝ) / (N : ℝ) * a k) * μ (sliceBlock a A f N (k, m)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ m : Fin (N + 1),
          (ENNReal.ofReal (sliceCoeffLeft a N (k, m)) * μ (sliceBlock a A f N (k, m)) +
            ENNReal.ofReal (sliceCoeffRight a N (k, m)) * μ (sliceBlock a A f N (k, m))) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [← add_mul, ← ENNReal.ofReal_add
          (by dsimp [sliceCoeffLeft]; split_ifs <;> positivity [hN k])
          (by dsimp [sliceCoeffRight]; split_ifs <;> positivity [hN k])]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (sliceCoeff_add_ge a hN hNpos (k, m))) zero_le

end SubadditivityHelpers

/-- Subadditivity `∫^{pan} (f + g) dμ ≤ ∫^{pan} f dμ + ∫^{pan} g dμ` for nonnegative measurable
functions on a sub-additive monotone measure space (Ouyang--Li--Mesiar 2017). -/
theorem panIntegral_add_le_of_isSubadditiveMeasure {μ : Set X → ℝ≥0∞}
    (hμ : IsSubadditiveMeasure μ) {f g : X → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x) :
    panIntegral μ (fun x ↦ f x + g x) ≤ panIntegral μ f + panIntegral μ g := by
  rw [panIntegral_def, lowerDecompIntegral_def]
  refine iSup₂_le fun ψ hψ ↦ iSup_le fun hle ↦ ?_
  rcases hψ with ⟨n, a, A, rfl, hM, hN, hP⟩
  -- Step 1: approximate the basic sum of `(a, A)` from below via level-set slicing at resolution
  -- `N`.
  have happrox : ∀ N : ℕ, 0 < N →
      ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : EReal) *
        (SimpleDecompRepr.finite n a A).basicSum μ ≤
        panIntegral μ f + panIntegral μ g := by
    intro N hNpos
    let e : Fin (n * (N + 1)) ≃ Fin n × Fin (N + 1) := finProdFinEquiv.symm
    let B := sliceBlock a A f N
    let φf : SimpleDecompRepr X :=
      .finite (n * (N + 1)) (fun i ↦ sliceCoeffLeft a N (e i)) (fun i ↦ B (e i))
    let φg : SimpleDecompRepr X :=
      .finite (n * (N + 1)) (fun i ↦ sliceCoeffRight a N (e i)) (fun i ↦ B (e i))
    have hB_meas : ∀ p, MeasurableSet (B p) := measurableSet_sliceBlock hM hf_meas N
    have hB_disj := pairwise_disjoint_sliceBlock hN hP.1 f hNpos
    have hB_univ := iUnion_sliceBlock_univ a hP.2 hf_nonneg hNpos
    have hφf_N : φf.IsNonnegCoeff := fun i ↦ by
      dsimp only [φf, sliceCoeffLeft]; split_ifs <;> positivity [hN (e i).1]
    have hφg_N : φg.IsNonnegCoeff := fun i ↦ by
      dsimp only [φg, sliceCoeffRight]; split_ifs <;> positivity [hN (e i).1]
    have hφ_P (c : Fin n × Fin (N + 1) → ℝ) :
        (SimpleDecompRepr.finite (n * (N + 1)) (fun i ↦ c (e i)) (fun i ↦ B (e i))).IsPartition :=
      ⟨fun i j hij ↦ hB_disj (e.injective.ne hij), by
        ext x; simp only [mem_iUnion, mem_univ, iff_true]
        have hxU : x ∈ ⋃ p, B p := hB_univ.symm ▸ mem_univ x
        rcases mem_iUnion.mp hxU with ⟨p, hxp⟩
        exact ⟨e.symm p, by simpa [e] using hxp⟩⟩
    have hφf_le : ∀ x, φf.evalEReal x ≤ (f x : EReal) :=
      sliceRepr_evalEReal_le_left a A hf_nonneg hN hP.1 hP.2 hNpos
    have hφg_le : ∀ x, φg.evalEReal x ≤ (g x : EReal) :=
      sliceRepr_evalEReal_le_right a A hf_nonneg hg_nonneg hN hP.1 hP.2 hle hNpos
    have hsum_ineq :=
      sliceRepr_basicSum_le hμ a A f hM hN hP.1 hf_meas hf_nonneg hNpos
    calc ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : EReal) *
            (SimpleDecompRepr.finite n a A).basicSum μ
        ≤ φf.basicSum μ + φg.basicSum μ := hsum_ineq
      _ ≤ panIntegral μ f + panIntegral μ g :=
          add_le_add
            (le_lowerDecompIntegral
              ⟨_, _, _, rfl, fun i ↦ hB_meas (e i), hφf_N, hφ_P (sliceCoeffLeft a N)⟩ hφf_le)
            (le_lowerDecompIntegral
              ⟨_, _, _, rfl, fun i ↦ hB_meas (e i), hφg_N, hφ_P (sliceCoeffRight a N)⟩ hφg_le)
  -- Step 2: handle `basicSum = ⊤` via `N = 2`, otherwise let `N → ∞`.
  have hS_nonneg : 0 ≤ (SimpleDecompRepr.finite n a A).basicSum μ :=
    SimpleDecompRepr.basicSum_nonneg hN trivial
  have hS_ne_bot : (SimpleDecompRepr.finite n a A).basicSum μ ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe 0) hS_nonneg).ne'
  rcases eq_top_or_lt_top ((SimpleDecompRepr.finite n a A).basicSum μ) with hS_top | hS_lt
  · have h2 := happrox 2 (by norm_num)
    rw [hS_top] at h2
    have hhalf : (0 : EReal) < ((((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_pos]; norm_num
    rw [EReal.mul_top_of_pos hhalf] at h2
    rw [hS_top]
    exact h2
  · have hR_nonneg : 0 ≤ panIntegral μ f + panIntegral μ g :=
      add_nonneg (lowerDecompIntegral_nonneg μ .finPartNonneg hf_nonneg)
        (lowerDecompIntegral_nonneg μ .finPartNonneg hg_nonneg)
    have hR_ne_bot : panIntegral μ f + panIntegral μ g ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0) hR_nonneg).ne'
    rcases eq_top_or_lt_top (panIntegral μ f + panIntegral μ g) with hR_top | hR_lt
    · rw [hR_top]; exact le_top
    · set S := (SimpleDecompRepr.finite n a A).basicSum μ
      set R := panIntegral μ f + panIntegral μ g
      have hS_coe : ((S.toReal : ℝ) : EReal) = S := EReal.coe_toReal hS_lt.ne hS_ne_bot
      have hR_coe : ((R.toReal : ℝ) : EReal) = R := EReal.coe_toReal hR_lt.ne hR_ne_bot
      rw [← hS_coe, EReal.coe_nonneg] at hS_nonneg
      rw [← hR_coe, EReal.coe_nonneg] at hR_nonneg
      rw [← hS_coe, ← hR_coe, EReal.coe_le_coe_iff]
      have ht1 : Tendsto (fun N : ℕ ↦ (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * S.toReal) atTop
          (𝓝 (1 * S.toReal)) := by
        have hlim : Tendsto (fun N : ℕ ↦ 1 - (1 : ℝ) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
        rw [sub_zero] at hlim
        have hev : (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
            fun N : ℕ ↦ 1 - (1 : ℝ) / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN1
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_sub hN1, Nat.cast_one, sub_div, div_self hN_ne]
        exact (hlim.congr' hev.symm).mul_const S.toReal
      rw [one_mul] at ht1
      refine le_of_tendsto' ht1 fun N ↦ ?_
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simpa using hR_nonneg
      · have hN := happrox N hNpos
        rw [← hS_coe, ← hR_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hN
        exact hN

/-- Additivity of the Pan integral `∫^{pan} (f + g) dμ = ∫^{pan} f dμ + ∫^{pan} g dμ` for
nonnegative measurable functions on a sub-additive monotone measure space (Ouyang--Li--Mesiar
2017). -/
theorem panIntegral_add {μ : Set X → ℝ≥0∞} (hμ : IsSubadditiveMeasure μ)
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hg_nonneg : ∀ x, 0 ≤ g x) :
    panIntegral μ (fun x ↦ f x + g x) = panIntegral μ f + panIntegral μ g :=
  le_antisymm (panIntegral_add_le_of_isSubadditiveMeasure hμ hf_meas hf_nonneg hg_nonneg)
    (panIntegral_add_ge_of_isSubadditiveMeasure hμ hf_nonneg hg_nonneg)

end Linearity

end MeasureTheory
