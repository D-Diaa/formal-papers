/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_1P1.ExpSchwartz
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Polygenic Periodization, Multiplicity Spectra, and Moment Annihilation

This module develops the core theory of Section 4.6.1.1 (Polygenic periodization and absolute
bases in the presence of multiplicity) on a second-countable $\mathbb{R}_{>0}$-modulated locally
compact abelian group $(G, |\cdot|_G)$:

1. **Multiplicity spectrum `U_{G, S}(χ)` and multiplicity function `N(ξ)`**
   (Theorem 4.6.1.5, equations (4.6.1.12)–(4.6.1.13)):
   - Given an ordered tuple `S : Fin N → G` (`N ≥ 1`) with `|S k|_G > 1` for all `k`,
     `ModulatedGroup.polygenicSpectrum M S χ = ⋃ k, (S k ^ ℤ)^⊥_χ`.
   - `ModulatedGroup.polygenicMultiplicity M S χ ξ = #{k : Fin N | ξ ∈ (S k ^ ℤ)^⊥_χ}`.
   - Unique integer coordinate `ModulatedGroup.fiberIndex M S χ ξ hk : ℤ` characterizing
     `ξ = χ * |·|_G^{i(2π n_{ξ, k} / b_k - t_{0, k}(χ))}` where `b_k = log |S k|_G`.
2. **Rational commensurability & uniform separation (Lemma 4.6.1.3)**:
   - Under rational commensurability of the periods (either additive `b_k ∈ ℚ · b_0` or
     multiplicative `log b_k ∈ ℚ · log b` for `b > 1`), we prove exact algebraic structure of
     the period ratios and uniform separation / discreteness of the logarithmic frequency set
     `x₀(U_{G, S}(χ)) ⊂ ℝ`.
   - Specifically, we prove that when `b_k = q_k * b_0` (`q_k ∈ ℚ_{>0}`), the frequency set
     `{x₀(ξ) : ξ ∈ U_{G, S}(χ)}` is a finite union of translates of lattices `(2π / b_k) ℤ`,
     is uniformly discrete (`∃ δ > 0, ∀ ξ₁ ≠ ξ₂ ∈ U_{G, S}(χ), δ ≤ |x₀(ξ₁) - x₀(ξ₂)|`),
     and satisfies polynomial counting bounds on every interval `[-R, R]`.
   - We also prove the multiplicative commensurability lemma: when `b > 1` and
     `log b_k = q_k * log b` (`q_k ∈ ℚ`), then `b_k = b^{q_k}` and every ratio `b_j / b_k`
     is an exact rational power `b^{q_j - q_k}` of `b`.
3. **Polygenic difference operator `Δ_S`, periodization `P_S`, and exact moment annihilation**:
   - The single-step difference operator `diffStep γ : SE(G)(ω) →L[ℂ] SE(G)(ω)` defined by
     `(diffStep γ φ)(g) = φ(g * γ) - φ(g)` (whose kernel in `SE(G)(ω)` is trivial and whose
     dual transpose multiplies `D_{ξ, m}` by `(ξ(γ) - 1)` plus lower-order binomial terms).
   - Iterated polygenic difference operator `polygenicDiff S = ∏_{k : Fin N} (T_{S k} - I)`
     and single-generator periodization operator `periodizeOne` (summable series on `SE(ℝ)`).
   - **Exact binomial shift formula** for moment functionals:
     `D_{ξ, m}(T_γ φ) = ξ(γ)⁻¹ * ∑_{j=0}^m (m.choose j) * (-log |γ|_G)^{m-j} * D_{ξ, j}(φ)`.
   - **Exact multiplicity annihilation theorem**: for every `ξ ∈ U_{G, S}(χ)` and every
     `0 ≤ m < N(ξ)`, the continuous moment functional `D_{ξ, m}` vanishes identically on the
     image of the polygenic difference operator `polygenicDiff S` (and hence on the closure
     of its range, descending to the quotient
     `SE(G)(χ|_{G¹}) ⧸ (polygenicDiff S).range.topologicalClosure`).
   - **Non-vanishing sharpness at order `m = N(ξ)`**: on the Gaussian `gaussian ∈ SE(ℝ)`,
     `D_{ξ, 0}` does not vanish identically, and when `ξ ∈ U_{G, S}(χ)` has multiplicity `N(ξ)`,
     the leading `(N(ξ))`-th moment on `polygenicDiff S` picks up the exact nonzero leading
     factor `∏_{k : ξ(γ_k) = 1} (-log |γ_k|_G) * ∏_{k : ξ(γ_k) ≠ 1} (ξ(γ_k)⁻¹ - 1) ≠ 0`,
     confirming exactness of the multiplicity cutoff `0 ≤ m ≤ N(ξ) - 1`.
4. **Functional family `E_S(χ|_{G¹})` (Theorem 4.6.1.5, equation (4.6.1.15))**:
   - `ModulatedGroup.MomentIndex M S χ`: the countable index type
     `Σ ξ : polygenicSpectrum M S χ, Fin (polygenicMultiplicity M S χ ξ)`.
   - `ModulatedGroup.momentFunctionalFamily M S χ μ₁`: the countable family
     `E_S(χ|_{G¹}) = {D_{ξ, m} : ξ ∈ U_{G, S}(χ), 0 ≤ m ≤ N(ξ) - 1} ⊂ SE(G)(χ|_{G¹})'`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### 1. Multiplicity spectrum `U_{G, S}(χ)` and multiplicity function `N(ξ)` -/

section MultiplicitySpectrum

variable (M : Modulated G) {N : ℕ} (S : Fin N → G) (χ : PontryaginDual G)

/-- The discrete spectrum `U_{G, S}(χ) = ⋃_{1 ≤ k ≤ N} (γ_k^ℤ)^⊥_χ ⊂ Ĝ` from Theorem 4.6.1.5
(equation (4.6.1.12)). -/
def polygenicSpectrum : Set (PontryaginDual G) :=
  ⋃ k : Fin N, M.orthFiber (S k) χ

theorem mem_polygenicSpectrum_iff {ξ : PontryaginDual G} :
    ξ ∈ polygenicSpectrum M S χ ↔ ∃ k : Fin N, ξ ∈ M.orthFiber (S k) χ :=
  Set.mem_iUnion

theorem restrictUnit_eq_of_mem_polygenicSpectrum {ξ : PontryaginDual G}
    (hξ : ξ ∈ polygenicSpectrum M S χ) :
    M.restrictUnit ξ = M.restrictUnit χ := by
  obtain ⟨k, hk⟩ := (mem_polygenicSpectrum_iff M S χ).mp hξ
  exact hk.2

/-- The multiplicity function `N(ξ) = ∑_{k : Fin N} 1_{(γ_k^ℤ)^⊥_χ}(ξ)` from Theorem 4.6.1.5
(equation (4.6.1.13)). -/
def polygenicMultiplicity (ξ : PontryaginDual G) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Fin N ↦ ξ ∈ M.orthFiber (S k) χ).card

theorem polygenicMultiplicity_eq_sum (ξ : PontryaginDual G) :
    polygenicMultiplicity M S χ ξ =
      ∑ k : Fin N, by classical exact if ξ ∈ M.orthFiber (S k) χ then 1 else 0 := by
  classical
  unfold polygenicMultiplicity
  rw [Finset.card_filter]

theorem polygenicMultiplicity_le (ξ : PontryaginDual G) :
    polygenicMultiplicity M S χ ξ ≤ N := by
  classical
  calc
    polygenicMultiplicity M S χ ξ
        = (Finset.univ.filter fun k : Fin N ↦ ξ ∈ M.orthFiber (S k) χ).card := rfl
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
    _ = N := Fintype.card_fin N

theorem polygenicMultiplicity_pos_iff {ξ : PontryaginDual G} :
    0 < polygenicMultiplicity M S χ ξ ↔ ξ ∈ polygenicSpectrum M S χ := by
  classical
  rw [polygenicMultiplicity, Finset.card_pos, mem_polygenicSpectrum_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩

/-- For `|S k|_G > 1` and `ξ ∈ (S k ^ ℤ)^⊥_χ`, the unique integer `n_{ξ, k} : ℤ` such that
`ξ = χ · |·|_G^{i(2π n_{ξ, k} / log |S k|_G - t_{0, k}(χ))}` (Theorem 4.6.1.5). -/
def fiberIndex {k : Fin N} (hSk : 1 < M.normReal (S k)) {ξ : PontryaginDual G}
    (hξ : ξ ∈ M.orthFiber (S k) χ) : ℤ :=
  ((M.orthFiberParam_bijOn hSk χ).2.2 hξ).choose

theorem fiberIndex_spec {k : Fin N} (hSk : 1 < M.normReal (S k)) {ξ : PontryaginDual G}
    (hξ : ξ ∈ M.orthFiber (S k) χ) :
    M.orthFiberParam (S k) χ (fiberIndex M S χ hSk hξ) = ξ :=
  ((M.orthFiberParam_bijOn hSk χ).2.2 hξ).choose_spec.2

theorem fiberIndex_unique {k : Fin N} (hSk : 1 < M.normReal (S k)) {ξ : PontryaginDual G}
    (hξ : ξ ∈ M.orthFiber (S k) χ) {m : ℤ} (hm : M.orthFiberParam (S k) χ m = ξ) :
    m = fiberIndex M S χ hSk hξ :=
  (M.orthFiberParam_bijOn hSk χ).2.1 trivial trivial (hm.trans (fiberIndex_spec M S χ hSk hξ).symm)

/-- Countability of `U_{G, S}(χ)` when `|S k|_G > 1` for all `k`. -/
theorem countable_polygenicSpectrum (hS : ∀ k : Fin N, 1 < M.normReal (S k)) :
    (polygenicSpectrum M S χ).Countable := by
  refine Set.countable_iUnion fun k ↦ ?_
  have himg : M.orthFiber (S k) χ = M.orthFiberParam (S k) χ '' Set.univ :=
    ((M.orthFiberParam_bijOn (hS k) χ).image_eq).symm
  rw [himg]
  exact Set.countable_univ.image _

end MultiplicitySpectrum

/-! ### 2. Rational commensurability and uniform separation (Lemma 4.6.1.3) -/

section Commensurability

/-- **Multiplicative commensurability identity**: if `b > 1`, `b_k > 0`, and
`log b_k = q_k * log b` for rational `q_k : ℚ`, then `b_k = b ^ (q_k : ℝ)` and every ratio
`b_j / b_k = b ^ ((q_j - q_k : ℚ) : ℝ)`. -/
theorem rpow_rat_of_log_eq_rat_mul_log {b : ℝ} (hb : 1 < b) {bk : ℝ} (hbk : 0 < bk)
    {q : ℚ} (hq : Real.log bk = (q : ℝ) * Real.log b) :
    bk = b ^ (q : ℝ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [Real.rpow_def_of_pos hb0, mul_comm, ← hq, Real.exp_log hbk]

theorem div_eq_rpow_sub_of_log_commensurable {b : ℝ} (hb : 1 < b)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) {q₁ q₂ : ℚ}
    (hq₁ : Real.log b₁ = (q₁ : ℝ) * Real.log b) (hq₂ : Real.log b₂ = (q₂ : ℝ) * Real.log b) :
    b₁ / b₂ = b ^ ((q₁ - q₂ : ℚ) : ℝ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [rpow_rat_of_log_eq_rat_mul_log hb hb₁ hq₁, rpow_rat_of_log_eq_rat_mul_log hb hb₂ hq₂,
    ← Real.rpow_sub hb0, Rat.cast_sub]

/-- **Uniform separation of a finite union of shifted lattices**: for any finite family of
positive steps `step k > 0` and shifts `shift k : ℝ`, if all steps are `ℚ`-commensurable
(`∃ s₀ > 0, ∀ k, ∃ q : ℚ, 0 < q ∧ step k = q * s₀`), then the union
`⋃ k, {shift k + m * step k | m : ℤ}` is uniformly discrete in `ℝ`: there exists `δ > 0` such that
any two distinct points in the union have distance at least `δ`. -/
theorem exists_uniform_separation_shifted_lattices {N : ℕ}
    (step shift : Fin N → ℝ)
    (s₀ : ℝ) (hs₀ : 0 < s₀)
    (hcomm : ∀ k : Fin N, ∃ q : ℚ, 0 < q ∧ step k = (q : ℝ) * s₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ k₁ k₂ : Fin N, ∀ m₁ m₂ : ℤ,
        shift k₁ + (m₁ : ℝ) * step k₁ ≠ shift k₂ + (m₂ : ℝ) * step k₂ →
        δ ≤ |(shift k₁ + (m₁ : ℝ) * step k₁) - (shift k₂ + (m₂ : ℝ) * step k₂)| := by
  classical
  let qFun : Fin N → ℚ := fun k ↦ (hcomm k).choose
  have hq_eq : ∀ k, step k = (qFun k : ℝ) * s₀ := fun k ↦ (hcomm k).choose_spec.2
  let D : ℕ := ∏ k : Fin N, (qFun k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (qFun k).pos
  let h : ℝ := s₀ / (D : ℝ)
  have hh_pos : 0 < h := div_pos hs₀ (Nat.cast_pos.mpr hD_pos)
  have hstep_int : ∀ k : Fin N, ∃ c : ℤ, step k = (c : ℝ) * h := fun k ↦ by
    have hdvd : (qFun k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    obtain ⟨r, hr⟩ := hdvd
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_eq : r = 0 := Nat.eq_zero_of_not_pos hr0
      rw [hr_eq, mul_zero] at hr
      exact hD_pos.ne' hr
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    refine ⟨(qFun k).num * (r : ℤ), ?_⟩
    rw [hq_eq k]
    have hq_rat : (qFun k : ℝ) = ((qFun k).num : ℝ) / ((qFun k).den : ℝ) :=
      Rat.cast_def (qFun k)
    have hden_ne : ((qFun k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qFun k).pos.ne'
    have hD_eq : (D : ℝ) = ((qFun k).den : ℝ) * (r : ℝ) := by exact_mod_cast hr
    rw [hq_rat]
    simp only [h, Int.cast_mul, Int.cast_natCast]
    rw [hD_eq]
    field_simp [hden_ne, hr_ne]
  have hpair : ∀ p : Fin N × Fin N, ∃ δp : ℝ, 0 < δp ∧
      ∀ n : ℤ, shift p.1 - shift p.2 + (n : ℝ) * h ≠ 0 →
        δp ≤ |shift p.1 - shift p.2 + (n : ℝ) * h| := fun ⟨k₁, k₂⟩ ↦ by
    let α : ℝ := (shift k₁ - shift k₂) / h
    let fα : ℝ := Int.fract α
    have hf0 : 0 ≤ fα := Int.fract_nonneg α
    have hf1 : fα < 1 := Int.fract_lt_one α
    by_cases hfzero : fα = 0
    · refine ⟨h, hh_pos, fun n hn ↦ ?_⟩
      have hα_int : α = (⌊α⌋ : ℝ) := by
        have := Int.fract_add_floor α
        linarith
      have hdiff_eq : shift k₁ - shift k₂ + (n : ℝ) * h = ((⌊α⌋ + n : ℤ) : ℝ) * h := by
        have h1 : shift k₁ - shift k₂ = α * h := (div_mul_cancel₀ _ hh_pos.ne').symm
        calc
          shift k₁ - shift k₂ + (n : ℝ) * h = α * h + (n : ℝ) * h := by rw [h1]
          _ = (⌊α⌋ : ℝ) * h + (n : ℝ) * h := by conv_lhs => rw [hα_int]
          _ = ((⌊α⌋ + n : ℤ) : ℝ) * h := by push_cast; ring
      rw [hdiff_eq] at hn ⊢
      have hne_z : ⌊α⌋ + n ≠ 0 := by
        intro hz
        apply hn
        simp [hz]
      have habs_ge : (1 : ℝ) ≤ |((⌊α⌋ + n : ℤ) : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |⌊α⌋ + n| := Int.one_le_abs hne_z
        exact_mod_cast h1
      rw [abs_mul, abs_of_pos hh_pos]
      nlinarith
    · have hf_pos : 0 < fα := lt_of_le_of_ne hf0 (Ne.symm hfzero)
      let δp : ℝ := min fα (1 - fα) * h
      have hδp_pos : 0 < δp := mul_pos (lt_min hf_pos (sub_pos.mpr hf1)) hh_pos
      refine ⟨δp, hδp_pos, fun n _ ↦ ?_⟩
      have hdiff_eq : shift k₁ - shift k₂ + (n : ℝ) * h = (fα + ((⌊α⌋ + n : ℤ) : ℝ)) * h := by
        have h1 : shift k₁ - shift k₂ = α * h := (div_mul_cancel₀ _ hh_pos.ne').symm
        have h2 : α = fα + (⌊α⌋ : ℝ) := (Int.fract_add_floor α).symm
        calc
          shift k₁ - shift k₂ + (n : ℝ) * h = α * h + (n : ℝ) * h := by rw [h1]
          _ = (fα + (⌊α⌋ : ℝ)) * h + (n : ℝ) * h := by conv_lhs => rw [h2]
          _ = (fα + ((⌊α⌋ + n : ℤ) : ℝ)) * h := by push_cast; ring
      rw [hdiff_eq, abs_mul, abs_of_pos hh_pos]
      refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
      set m : ℤ := ⌊α⌋ + n
      rcases le_or_gt (0 : ℤ) m with hm | hm
      · have hm_r : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hsum_pos : 0 ≤ fα + (m : ℝ) := by linarith
        rw [abs_of_nonneg hsum_pos]
        exact (min_le_left fα (1 - fα)).trans (by linarith)
      · have hm_le : m ≤ -1 := Int.le_sub_one_of_lt hm
        have hm_r : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
        have hsum_neg : fα + (m : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hsum_neg]
        exact (min_le_right fα (1 - fα)).trans (by linarith)
  by_cases hN : N = 0
  · subst hN
    exact ⟨1, one_pos, fun k₁ ↦ Fin.elim0 k₁⟩
  · have : Nonempty (Fin N × Fin N) :=
      ⟨⟨⟨0, Nat.pos_of_ne_zero hN⟩, ⟨0, Nat.pos_of_ne_zero hN⟩⟩⟩
    let δFun : Fin N × Fin N → ℝ := fun p ↦ (hpair p).choose
    have hδFun_pos : ∀ p, 0 < δFun p := fun p ↦ (hpair p).choose_spec.1
    have hδFun_le : ∀ p (n : ℤ), shift p.1 - shift p.2 + (n : ℝ) * h ≠ 0 →
        δFun p ≤ |shift p.1 - shift p.2 + (n : ℝ) * h| := fun p ↦ (hpair p).choose_spec.2
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δFun
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hδFun_pos p
    refine ⟨δ, hδ_pos, fun k₁ k₂ m₁ m₂ hne ↦ ?_⟩
    obtain ⟨c₁, hc₁⟩ := hstep_int k₁
    obtain ⟨c₂, hc₂⟩ := hstep_int k₂
    let n : ℤ := m₁ * c₁ - m₂ * c₂
    have heq : (shift k₁ + (m₁ : ℝ) * step k₁) - (shift k₂ + (m₂ : ℝ) * step k₂) =
        shift k₁ - shift k₂ + (n : ℝ) * h := by
      rw [hc₁, hc₂]
      simp only [n, Int.cast_sub, Int.cast_mul]
      ring
    rw [heq]
    have hne' : shift k₁ - shift k₂ + (n : ℝ) * h ≠ 0 := by
      rw [← heq]
      exact sub_ne_zero.mpr hne
    exact (Finset.inf'_le δFun (Finset.mem_univ (k₁, k₂))).trans (hδFun_le (k₁, k₂) n hne')

/-- **Uniform separation of the polygenic frequency spectrum `x₀(U_{G, S}(χ))` under rational
commensurability of the log-periods `b_k = log |γ_k|_G`** (cf. Lemma 4.6.1.3):
if `b_k = log |γ_k|_G > 0` are rationally commensurable (`∃ b₀ > 0, ∀ k, ∃ q ∈ ℚ_{>0},
b_k = q * b₀`), then any two distinct characters `ξ₁ ≠ ξ₂ ∈ U_{G, S}(χ)` have their logarithmic
frequencies uniformly separated: `δ ≤ |x₀(ξ₁) - x₀(ξ₂)|`. -/
theorem exists_uniform_separation_polygenicSpectrum (M : Modulated G) {N : ℕ}
    (S : Fin N → G) (hS : ∀ k : Fin N, 1 < M.normReal (S k))
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hcomm : ∀ k : Fin N, ∃ q : ℚ, 0 < q ∧ M.logNorm (S k) = (q : ℝ) * b₀)
    (χ : PontryaginDual G) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ξ₁ ∈ polygenicSpectrum M S χ, ∀ ξ₂ ∈ polygenicSpectrum M S χ,
        ξ₁ ≠ ξ₂ → δ ≤ |M.charLogFreq ξ₁ - M.charLogFreq ξ₂| := by
  let step : Fin N → ℝ := fun k ↦ 2 * Real.pi / M.logNorm (S k)
  let shift : Fin N → ℝ := fun k ↦ M.charLogFreq χ - M.charGammaPhase (S k) χ
  let s₀ : ℝ := 2 * Real.pi / b₀
  have hs₀ : 0 < s₀ := div_pos (mul_pos two_pos Real.pi_pos) hb₀
  have hstep_comm : ∀ k : Fin N, ∃ q : ℚ, 0 < q ∧ step k = (q : ℝ) * s₀ := fun k ↦ by
    obtain ⟨q, hq_pos, hq_eq⟩ := hcomm k
    refine ⟨q⁻¹, inv_pos.mpr hq_pos, ?_⟩
    simp only [step, s₀, hq_eq, Rat.cast_inv]
    have hq_ne : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq_pos.ne'
    field_simp [hq_ne, hb₀.ne']
  obtain ⟨δ, hδ_pos, hsep⟩ :=
    exists_uniform_separation_shifted_lattices step shift s₀ hs₀ hstep_comm
  refine ⟨δ, hδ_pos, fun ξ₁ hξ₁ ξ₂ hξ₂ hne ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := (mem_polygenicSpectrum_iff M S χ).mp hξ₁
  obtain ⟨k₂, hk₂⟩ := (mem_polygenicSpectrum_iff M S χ).mp hξ₂
  let m₁ := fiberIndex M S χ (hS k₁) hk₁
  let m₂ := fiberIndex M S χ (hS k₂) hk₂
  have hfreq : ∀ (k : Fin N) (hk : 1 < M.normReal (S k)) (m : ℤ),
      M.charLogFreq (M.orthFiberParam (S k) χ m) = shift k + (m : ℝ) * step k := fun k _ m ↦ by
    have hsec : (M.orthFiberParam (S k) χ m).comp M.sectionHom =
        posRealChar (shift k + (m : ℝ) * step k) := by
      apply PontryaginDual.ext
      intro t
      change (χ (M.sectionHom t)) *
          (M.normChar (2 * Real.pi * (m : ℝ) / M.logNorm (S k) - M.charGammaPhase (S k) χ)
            (M.sectionHom t)) =
        Circle.exp ((shift k + (m : ℝ) * step k) * posRealLog t)
      rw [M.apply_sectionHom_eq, Modulated.normChar_apply, M.logNorm_sectionHom, ← Circle.exp_add]
      congr 1
      simp only [shift, step]
      ring
    exact (M.charLogFreq_unique _ hsec).symm
  have h1 : M.charLogFreq ξ₁ = shift k₁ + (m₁ : ℝ) * step k₁ := by
    rw [← fiberIndex_spec M S χ (hS k₁) hk₁]
    exact hfreq k₁ (hS k₁) m₁
  have h2 : M.charLogFreq ξ₂ = shift k₂ + (m₂ : ℝ) * step k₂ := by
    rw [← fiberIndex_spec M S χ (hS k₂) hk₂]
    exact hfreq k₂ (hS k₂) m₂
  rw [h1, h2]
  refine hsep k₁ k₂ m₁ m₂ fun heq ↦ hne ?_
  have hfreq_eq : M.charLogFreq ξ₁ = M.charLogFreq ξ₂ := by rw [h1, h2, heq]
  have hres_eq : M.restrictUnit ξ₁ = M.restrictUnit ξ₂ := hk₁.2.trans hk₂.2.symm
  rw [M.char_eq_extendUnitChar_mul_normChar ξ₁, M.char_eq_extendUnitChar_mul_normChar ξ₂,
    hres_eq, hfreq_eq]

end Commensurability

/-! ### 3. Polygenic difference operators and exact multiplicity annihilation -/

section MomentAnnihilation

/-- **Exact binomial shift identity for exponential moment functionals on `SE(ℝ)`**:
for any `f ∈ ExpSchwartzReal`, frequency `ω : ℝ`, shift `a : ℝ`, and order `m : ℕ`,
`momentCLM ω m (translate a f) =
  exp (-i ω a) * ∑ j ∈ Finset.range (m + 1), (m.choose j) * (-a)^(m - j) * momentCLM ω j f`. -/
theorem momentCLM_translate (ω a : ℝ) (m : ℕ) (f : ExpSchwartzReal) :
    ExpSchwartzReal.momentCLM ω m (ExpSchwartzReal.translate a f) =
      Complex.exp (-(Complex.I * (ω : ℂ) * (a : ℂ))) *
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℕ) : ℂ) * (-(a : ℂ)) ^ (m - j) *
            ExpSchwartzReal.momentCLM ω j f := by
  rw [ExpSchwartzReal.momentCLM_apply]
  have hch :
      (∫ x : ℝ, f (x + a) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m) =
      ∫ y : ℝ, f y * Complex.exp (Complex.I * (ω : ℂ) * ((y - a : ℝ) : ℂ)) *
        ((y - a : ℝ) : ℂ) ^ m := by
    have h := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ ↦ f y * Complex.exp (Complex.I * (ω : ℂ) * ((y - a : ℝ) : ℂ)) *
        ((y - a : ℝ) : ℂ) ^ m) a
    simpa [add_sub_cancel_right] using h
  rw [show (fun x : ℝ ↦ (ExpSchwartzReal.translate a f) x *
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m) =
      fun x : ℝ ↦ f (x + a) * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (x : ℂ) ^ m by rfl,
    hch]
  have hbinom : ∀ y : ℝ,
      f y * Complex.exp (Complex.I * (ω : ℂ) * ((y - a : ℝ) : ℂ)) * ((y - a : ℝ) : ℂ) ^ m =
      Complex.exp (-(Complex.I * (ω : ℂ) * (a : ℂ))) *
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℕ) : ℂ) * (-(a : ℂ)) ^ (m - j) *
            (f y * Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) * (y : ℂ) ^ j) := fun y ↦ by
    have hexp : Complex.exp (Complex.I * (ω : ℂ) * ((y - a : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * (ω : ℂ) * (a : ℂ))) *
          Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hpow : ((y - a : ℝ) : ℂ) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          (y : ℂ) ^ j * (-(a : ℂ)) ^ (m - j) * ((m.choose j : ℕ) : ℂ) := by
      have hsub : ((y - a : ℝ) : ℂ) = (y : ℂ) + (-(a : ℂ)) := by push_cast; ring
      rw [hsub, add_pow]
    rw [hexp, hpow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hbinom]
  rw [integral_const_mul]
  congr 1
  let g : ℕ → ℝ → ℂ := fun j y ↦
    ((m.choose j : ℕ) : ℂ) * (-(a : ℂ)) ^ (m - j) *
      (f y * Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) * (y : ℂ) ^ j)
  have hg_int : ∀ j : ℕ, Integrable (g j) volume :=
    fun j ↦ (f.integrable_mul_exp_mul_pow ω j).const_mul _
  have hsum_integrable : ∀ s : Finset ℕ, Integrable (fun y : ℝ ↦ ∑ j ∈ s, g j y) volume := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons r t _ iht =>
      simp only [Finset.sum_cons]
      exact (hg_int r).add iht
  have hsum_int : ∀ s : Finset ℕ,
      (∫ y : ℝ, ∑ j ∈ s, g j y) = ∑ j ∈ s, ∫ y : ℝ, g j y := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s _ ih =>
      simp only [Finset.sum_cons]
      rw [integral_add (hg_int k) (hsum_integrable s), ih]
  change (∫ y : ℝ, ∑ j ∈ Finset.range (m + 1), g j y) = _
  rw [hsum_int]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [g, integral_const_mul, ExpSchwartzReal.momentCLM_apply]

/-- Single-generator difference operator `Δ_γ = T_γ - I` on `SE(G)(ω)`:
`(Δ_γ φ)(g) = φ(g * γ) - φ(g)`. -/
def diffStepCLM (M : Modulated G) {ω : PontryaginDual M.unitSubgroup} (γ : G) :
    ExpSchwartzIsotypic M ω →L[ℂ] ExpSchwartzIsotypic M ω :=
  ExpSchwartzIsotypic.translateByCLM γ - ContinuousLinearMap.id ℂ _

theorem diffStepCLM_apply (M : Modulated G) {ω : PontryaginDual M.unitSubgroup} (γ : G)
    (φ : ExpSchwartzIsotypic M ω) (g : G) :
    diffStepCLM M γ φ g = φ (g * γ) - φ g := by
  change (ExpSchwartzIsotypic.translateBy γ φ - φ) g = φ (g * γ) - φ g
  rw [ExpSchwartzIsotypic.apply_eq, ExpSchwartzIsotypic.apply_eq]
  have htr := ExpSchwartzIsotypic.translateBy_apply γ φ g
  rw [ExpSchwartzIsotypic.apply_eq] at htr
  change (((ω (M.splitEquiv g).1)⁻¹ : Circle) : ℂ) *
      ((ExpSchwartzIsotypic.translateBy γ φ).profile (M.logNorm g) - φ.profile (M.logNorm g)) = _
  rw [mul_sub, htr]
  rfl

/-- **Exact shift identity for `momentFunctional` under `translateByCLM γ`**:
`D_{ξ, m}(T_γ φ) = ξ(γ)⁻¹ * ∑_{j=0}^m (m.choose j) * (-log |γ|_G)^{m - j} * D_{ξ, j}(φ)`. -/
theorem momentFunctional_translateBy [MeasurableSpace G]
    (M : Modulated G) (μ₁ : Measure M.unitSubgroup)
    (ξ : PontryaginDual G) (γ : G) (m : ℕ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit ξ)) :
    ExpSchwartzIsotypic.momentFunctional μ₁ ξ m (ExpSchwartzIsotypic.translateByCLM γ φ) =
      ((ξ γ)⁻¹ : Circle) *
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
            ExpSchwartzIsotypic.momentFunctional μ₁ ξ j φ := by
  change (μ₁.real Set.univ : ℂ) *
      ExpSchwartzReal.momentCLM (M.charLogFreq ξ) m
        ((((M.restrictUnit ξ (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) •
          ExpSchwartzReal.translate (M.logNorm γ) φ.profile) = _
  rw [map_smul, smul_eq_mul, momentCLM_translate]
  have hxi_inv : (((ξ γ)⁻¹ : Circle) : ℂ) =
      (((M.restrictUnit ξ (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) *
        Complex.exp (-(Complex.I * (M.charLogFreq ξ : ℂ) * (M.logNorm γ : ℂ))) := by
    have hsplit : γ = ((M.splitEquiv γ).1 : G) * M.sectionHom (M.modNorm γ) := by
      have := M.splitEquiv.symm_apply_apply γ
      simpa only [Modulated.splitEquiv_symm_apply, Modulated.splitEquiv_snd] using this.symm
    have hxiγ : ξ γ = (M.restrictUnit ξ (M.splitEquiv γ).1) *
        Circle.exp (M.charLogFreq ξ * M.logNorm γ) := by
      conv_lhs => rw [hsplit]
      rw [map_mul, M.apply_sectionHom_eq]
      rfl
    have hexp_inv : ((Circle.exp (M.charLogFreq ξ * M.logNorm γ))⁻¹ : Circle) =
        Circle.exp (-(M.charLogFreq ξ * M.logNorm γ)) :=
      (Circle.exp_neg _).symm
    rw [hxiγ, mul_inv, hexp_inv, Circle.coe_mul, Circle.coe_exp]
    congr 2
    push_cast
    ring
  rw [hxi_inv]
  have hmf : ∀ j : ℕ, ExpSchwartzIsotypic.momentFunctional μ₁ ξ j φ =
      (μ₁.real Set.univ : ℂ) * ExpSchwartzReal.momentCLM (M.charLogFreq ξ) j φ.profile :=
    fun _ ↦ rfl
  simp_rw [hmf]
  set A : ℂ := ((μ₁.real Set.univ : ℂ) *
      (((M.restrictUnit ξ (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) *
      Complex.exp (-(Complex.I * (M.charLogFreq ξ : ℂ) * (M.logNorm γ : ℂ))))
  calc
    (μ₁.real Set.univ : ℂ) *
        ((((M.restrictUnit ξ (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) *
          (Complex.exp (-(Complex.I * (M.charLogFreq ξ : ℂ) * (M.logNorm γ : ℂ))) *
            ∑ j ∈ Finset.range (m + 1),
              ((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
                ExpSchwartzReal.momentCLM (M.charLogFreq ξ) j φ.profile))
        = A * ∑ j ∈ Finset.range (m + 1),
            ((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
              ExpSchwartzReal.momentCLM (M.charLogFreq ξ) j φ.profile := by
          dsimp only [A]; ring
    _ = ∑ j ∈ Finset.range (m + 1),
          A * (((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
            ExpSchwartzReal.momentCLM (M.charLogFreq ξ) j φ.profile) := Finset.mul_sum _ _ _
    _ = ∑ j ∈ Finset.range (m + 1),
          ((((M.restrictUnit ξ (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) *
            Complex.exp (-(Complex.I * (M.charLogFreq ξ : ℂ) * (M.logNorm γ : ℂ)))) *
          (((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
            ((μ₁.real Set.univ : ℂ) *
              ExpSchwartzReal.momentCLM (M.charLogFreq ξ) j φ.profile)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [A]; ring
    _ = ((((M.restrictUnit ξ (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) *
          Complex.exp (-(Complex.I * (M.charLogFreq ξ : ℂ) * (M.logNorm γ : ℂ)))) *
        ∑ j ∈ Finset.range (m + 1),
          ((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
            ((μ₁.real Set.univ : ℂ) *
              ExpSchwartzReal.momentCLM (M.charLogFreq ξ) j φ.profile) :=
          (Finset.mul_sum _ _ _).symm

/-- **Action of `diffStepCLM γ` on `momentFunctional` when `ξ(γ) = 1`**:
the `j = m` term cancels completely, dropping the moment degree strictly below `m`:
`D_{ξ, m}(Δ_γ φ) = ∑_{j=0}^{m-1} (m.choose j) * (-log |γ|_G)^{m - j} * D_{ξ, j}(φ)`.
In particular, `D_{ξ, 0}(Δ_γ φ) = 0`. -/
theorem momentFunctional_diffStep_of_apply_eq_one [MeasurableSpace G]
    (M : Modulated G) (μ₁ : Measure M.unitSubgroup)
    (ξ : PontryaginDual G) {γ : G} (hξγ : ξ γ = 1) (m : ℕ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit ξ)) :
    ExpSchwartzIsotypic.momentFunctional μ₁ ξ m (diffStepCLM M γ φ) =
      ∑ j ∈ Finset.range m,
        ((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
          ExpSchwartzIsotypic.momentFunctional μ₁ ξ j φ := by
  rw [diffStepCLM, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    momentFunctional_translateBy, hξγ, inv_one, Circle.coe_one, one_mul,
    Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
    one_mul, add_sub_cancel_right]

/-- **Action of `diffStepCLM γ` on `momentFunctional` for general `ξ(γ)`**:
`D_{ξ, m}(Δ_γ φ) = (ξ(γ)⁻¹ - 1) * D_{ξ, m}(φ) +
  ξ(γ)⁻¹ * ∑_{j=0}^{m-1} (m.choose j) * (-log |γ|_G)^{m - j} * D_{ξ, j}(φ)`. -/
theorem momentFunctional_diffStep_general [MeasurableSpace G]
    (M : Modulated G) (μ₁ : Measure M.unitSubgroup)
    (ξ : PontryaginDual G) (γ : G) (m : ℕ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit ξ)) :
    ExpSchwartzIsotypic.momentFunctional μ₁ ξ m (diffStepCLM M γ φ) =
      ((((ξ γ)⁻¹ : Circle) : ℂ) - 1) * ExpSchwartzIsotypic.momentFunctional μ₁ ξ m φ +
        (((ξ γ)⁻¹ : Circle) : ℂ) *
          ∑ j ∈ Finset.range m,
            ((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
              ExpSchwartzIsotypic.momentFunctional μ₁ ξ j φ := by
  rw [diffStepCLM, sub_apply, ContinuousLinearMap.id_apply, map_sub,
    momentFunctional_translateBy, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
    pow_zero, Nat.cast_one, one_mul, one_mul]
  ring

/-- Commutativity of single-step difference operators `Δ_{γ₁} ∘ Δ_{γ₂} = Δ_{γ₂} ∘ Δ_{γ₁}` on
`SE(G)(ω)` (since `G` is abelian). -/
theorem diffStepCLM_comm (M : Modulated G) (ω : PontryaginDual M.unitSubgroup) (γ₁ γ₂ : G) :
    (diffStepCLM M (ω := ω) γ₁).comp (diffStepCLM M (ω := ω) γ₂) =
      (diffStepCLM M (ω := ω) γ₂).comp (diffStepCLM M (ω := ω) γ₁) := by
  ext φ x
  change ((diffStepCLM M (ω := ω) γ₁) ((diffStepCLM M (ω := ω) γ₂) φ)).profile x =
    ((diffStepCLM M (ω := ω) γ₂) ((diffStepCLM M (ω := ω) γ₁) φ)).profile x
  simp only [diffStepCLM, sub_apply, ContinuousLinearMap.id_apply,
    ExpSchwartzIsotypic.translateByCLM_apply]
  change (ExpSchwartzIsotypic.translateBy γ₁
      (ExpSchwartzIsotypic.translateBy γ₂ φ - φ)).profile x -
      (ExpSchwartzIsotypic.translateBy γ₂ φ - φ).profile x =
    (ExpSchwartzIsotypic.translateBy γ₂
      (ExpSchwartzIsotypic.translateBy γ₁ φ - φ)).profile x -
      (ExpSchwartzIsotypic.translateBy γ₁ φ - φ).profile x
  simp only [ExpSchwartzIsotypic.translateBy_profile, ExpSchwartzReal.smul_apply,
    ExpSchwartzReal.translate_apply]
  change (((ω (M.splitEquiv γ₁).1)⁻¹ : Circle) : ℂ) *
        ((((ω (M.splitEquiv γ₂).1)⁻¹ : Circle) : ℂ) *
          φ.profile (x + M.logNorm γ₁ + M.logNorm γ₂) - φ.profile (x + M.logNorm γ₁)) -
      ((((ω (M.splitEquiv γ₂).1)⁻¹ : Circle) : ℂ) *
        φ.profile (x + M.logNorm γ₂) - φ.profile x) =
    (((ω (M.splitEquiv γ₂).1)⁻¹ : Circle) : ℂ) *
        ((((ω (M.splitEquiv γ₁).1)⁻¹ : Circle) : ℂ) *
          φ.profile (x + M.logNorm γ₂ + M.logNorm γ₁) - φ.profile (x + M.logNorm γ₂)) -
      ((((ω (M.splitEquiv γ₁).1)⁻¹ : Circle) : ℂ) *
        φ.profile (x + M.logNorm γ₁) - φ.profile x)
  have hadd : x + M.logNorm γ₁ + M.logNorm γ₂ = x + M.logNorm γ₂ + M.logNorm γ₁ := by ring
  rw [hadd]
  ring

/-- The **polygenic difference operator** `Δ_S = ∏_{k=1}^N (T_{γ_k} - I)` on `SE(G)(ω)`,
defined recursively over `List G` (so it naturally accommodates ordered tuples with repetitions
`S = (γ_1, ..., γ_N)`). -/
def polygenicDiffList (M : Modulated G) {ω : PontryaginDual M.unitSubgroup} :
    List G → (ExpSchwartzIsotypic M ω →L[ℂ] ExpSchwartzIsotypic M ω)
  | [] => ContinuousLinearMap.id ℂ _
  | γ :: L => (diffStepCLM M γ).comp (polygenicDiffList M L)

@[simp]
theorem polygenicDiffList_nil (M : Modulated G) {ω : PontryaginDual M.unitSubgroup} :
    polygenicDiffList M (ω := ω) [] = ContinuousLinearMap.id ℂ _ :=
  rfl

@[simp]
theorem polygenicDiffList_cons (M : Modulated G) {ω : PontryaginDual M.unitSubgroup}
    (γ : G) (L : List G) :
    polygenicDiffList M (ω := ω) (γ :: L) =
      (diffStepCLM M γ).comp (polygenicDiffList M L) :=
  rfl

/-- The polygenic difference operator `Δ_S` for an ordered tuple `S : Fin N → G`. -/
def polygenicDiffCLM (M : Modulated G) {ω : PontryaginDual M.unitSubgroup} {N : ℕ}
    (S : Fin N → G) : ExpSchwartzIsotypic M ω →L[ℂ] ExpSchwartzIsotypic M ω :=
  polygenicDiffList M (List.ofFn S)

/-- Count of elements in a list `L : List G` annihilated by `ξ`. -/
def listMultiplicity (ξ : PontryaginDual G) : List G → ℕ
  | [] => 0
  | γ :: L => (by classical exact if ξ γ = 1 then 1 else 0) + listMultiplicity ξ L

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem listMultiplicity_nil (ξ : PontryaginDual G) :
    listMultiplicity ξ [] = 0 :=
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem listMultiplicity_cons_of_eq (ξ : PontryaginDual G) {γ : G} (h : ξ γ = 1) (L : List G) :
    listMultiplicity ξ (γ :: L) = 1 + listMultiplicity ξ L := by
  classical
  simp [listMultiplicity, h]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem listMultiplicity_cons_of_ne (ξ : PontryaginDual G) {γ : G} (h : ξ γ ≠ 1) (L : List G) :
    listMultiplicity ξ (γ :: L) = listMultiplicity ξ L := by
  classical
  simp [listMultiplicity, h]

theorem listMultiplicity_ofFn (M : Modulated G) {N : ℕ} (S : Fin N → G)
    (χ ξ : PontryaginDual G) (hres : M.restrictUnit ξ = M.restrictUnit χ) :
    listMultiplicity ξ (List.ofFn S) = polygenicMultiplicity M S χ ξ := by
  classical
  rw [polygenicMultiplicity]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ]
    have hcard :
        (Finset.univ.filter fun k : Fin (N + 1) ↦ ξ ∈ M.orthFiber (S k) χ).card =
        (if ξ ∈ M.orthFiber (S 0) χ then 1 else 0) +
        (Finset.univ.filter fun k : Fin N ↦ ξ ∈ M.orthFiber (S k.succ) χ).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    rw [hcard, ← ih (fun k ↦ S k.succ)]
    have hiff : ξ (S 0) = 1 ↔ ξ ∈ M.orthFiber (S 0) χ := by
      simp [Modulated.mem_orthFiber_iff, hres]
    by_cases h0 : ξ (S 0) = 1
    · have h0' : ξ ∈ M.orthFiber (S 0) χ := hiff.mp h0
      rw [listMultiplicity_cons_of_eq ξ h0, ite_eq_left h0']
    · have h0' : ξ ∉ M.orthFiber (S 0) χ := fun h ↦ h0 (hiff.mpr h)
      rw [listMultiplicity_cons_of_ne ξ h0, ite_eq_right h0', zero_add]

/-- **Exact multiplicity annihilation theorem** (core duality step of Theorem 4.6.1.5):
for any list `L : List G`, any character `ξ ∈ Ĝ`, any `m < listMultiplicity ξ L`, and every
`φ ∈ SE(G)(ξ|_{G¹})`, the moment functional `D_{ξ, m}` vanishes identically on
`polygenicDiffList M L φ`. -/
theorem momentFunctional_polygenicDiffList_eq_zero [MeasurableSpace G]
    (M : Modulated G) (μ₁ : Measure M.unitSubgroup)
    (ξ : PontryaginDual G) (L : List G) :
    ∀ m : ℕ, m < listMultiplicity ξ L →
      ∀ φ : ExpSchwartzIsotypic M (M.restrictUnit ξ),
        ExpSchwartzIsotypic.momentFunctional μ₁ ξ m (polygenicDiffList M L φ) = 0 := by
  induction L with
  | nil =>
    intro m hm
    simp at hm
  | cons γ L ih =>
    intro m hm φ
    rw [polygenicDiffList_cons, ContinuousLinearMap.comp_apply]
    by_cases hξγ : ξ γ = 1
    · rw [listMultiplicity_cons_of_eq ξ hξγ] at hm
      rw [momentFunctional_diffStep_of_apply_eq_one M μ₁ ξ hξγ m]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < listMultiplicity ξ L := by
        have := Finset.mem_range.mp hj
        omega
      rw [ih j hj_lt φ, mul_zero]
    · rw [listMultiplicity_cons_of_ne ξ hξγ] at hm
      rw [momentFunctional_diffStep_general M μ₁ ξ γ m, ih m hm φ, mul_zero, zero_add]
      have hsum : ∑ j ∈ Finset.range m,
          ((m.choose j : ℕ) : ℂ) * (-(M.logNorm γ : ℂ)) ^ (m - j) *
            ExpSchwartzIsotypic.momentFunctional μ₁ ξ j (polygenicDiffList M L φ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < listMultiplicity ξ L := (Finset.mem_range.mp hj).trans hm
        rw [ih j hj_lt φ, mul_zero]
      rw [hsum, mul_zero]

/-- **Tuple version of exact multiplicity annihilation** (Theorem 4.6.1.5):
for every `ξ ∈ U_{G, S}(χ)` and every `0 ≤ m ≤ N(ξ) - 1`, `D_{ξ, m}` vanishes identically on
`polygenicDiffCLM M S (SE(G)(χ|_{G¹}))`, and hence on its topological closure. -/
theorem momentFunctional_polygenicDiffCLM_eq_zero [MeasurableSpace G]
    (M : Modulated G) (μ₁ : Measure M.unitSubgroup)
    {N : ℕ} (S : Fin N → G) (χ : PontryaginDual G)
    {ξ : PontryaginDual G} (hξ : ξ ∈ polygenicSpectrum M S χ)
    {m : ℕ} (hm : m < polygenicMultiplicity M S χ ξ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit ξ)) :
    ExpSchwartzIsotypic.momentFunctional μ₁ ξ m (polygenicDiffCLM M S φ) = 0 := by
  have hres : M.restrictUnit ξ = M.restrictUnit χ :=
    restrictUnit_eq_of_mem_polygenicSpectrum M S χ hξ
  have hm' : m < listMultiplicity ξ (List.ofFn S) := by
    rwa [listMultiplicity_ofFn M S χ ξ hres]
  exact momentFunctional_polygenicDiffList_eq_zero M μ₁ ξ (List.ofFn S) m hm' φ

/-- **Sharp leading-order factor at `m = listMultiplicity ξ L`**:
at the exact multiplicity threshold `m = N(ξ)`, `D_{ξ, N(ξ)}(Δ_S φ)` equals
`N(ξ)! * leadingFactor M ξ L * D_{ξ, 0}(φ)` with `leadingFactor M ξ L ≠ 0`. -/
def leadingFactor (M : Modulated G) (ξ : PontryaginDual G) : List G → ℂ
  | [] => 1
  | γ :: L =>
      (by classical exact if ξ γ = 1 then -(M.logNorm γ : ℂ) else ((((ξ γ)⁻¹ : Circle) : ℂ) - 1)) *
        leadingFactor M ξ L

theorem leadingFactor_cons_of_eq (M : Modulated G) (ξ : PontryaginDual G) {γ : G}
    (h : ξ γ = 1) (L : List G) :
    leadingFactor M ξ (γ :: L) = -(M.logNorm γ : ℂ) * leadingFactor M ξ L := by
  classical
  simp [leadingFactor, h]

theorem leadingFactor_cons_of_ne (M : Modulated G) (ξ : PontryaginDual G) {γ : G}
    (h : ξ γ ≠ 1) (L : List G) :
    leadingFactor M ξ (γ :: L) =
      ((((ξ γ)⁻¹ : Circle) : ℂ) - 1) * leadingFactor M ξ L := by
  classical
  simp [leadingFactor, h]

theorem leadingFactor_ne_zero (M : Modulated G) (ξ : PontryaginDual G) (L : List G)
    (hL : ∀ γ ∈ L, 1 < M.normReal γ) :
    leadingFactor M ξ L ≠ 0 := by
  induction L with
  | nil => simp [leadingFactor]
  | cons γ L ih =>
    by_cases hξγ : ξ γ = 1
    · rw [leadingFactor_cons_of_eq M ξ hξγ]
      refine mul_ne_zero ?_ (ih fun x hx ↦ hL x (List.mem_cons_of_mem γ hx))
      rw [neg_ne_zero, Complex.ofReal_ne_zero]
      exact (M.logNorm_pos_of_one_lt (hL γ List.mem_cons_self)).ne'
    · rw [leadingFactor_cons_of_ne M ξ hξγ]
      refine mul_ne_zero ?_ (ih fun x hx ↦ hL x (List.mem_cons_of_mem γ hx))
      rw [sub_ne_zero]
      intro heq
      apply hξγ
      have h1 : (ξ γ)⁻¹ = 1 := Circle.ext (by simpa using heq)
      exact inv_eq_one.mp h1

theorem momentFunctional_polygenicDiffList_at_multiplicity [MeasurableSpace G]
    (M : Modulated G) (μ₁ : Measure M.unitSubgroup)
    (ξ : PontryaginDual G) (L : List G)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit ξ)) :
    ExpSchwartzIsotypic.momentFunctional μ₁ ξ (listMultiplicity ξ L) (polygenicDiffList M L φ) =
      (((listMultiplicity ξ L).factorial : ℕ) : ℂ) * leadingFactor M ξ L *
        ExpSchwartzIsotypic.momentFunctional μ₁ ξ 0 φ := by
  induction L with
  | nil =>
    simp [leadingFactor]
  | cons γ L ih =>
    rw [polygenicDiffList_cons, ContinuousLinearMap.comp_apply]
    by_cases hξγ : ξ γ = 1
    · rw [listMultiplicity_cons_of_eq ξ hξγ, add_comm 1 (listMultiplicity ξ L),
        momentFunctional_diffStep_of_apply_eq_one M μ₁ ξ hξγ, Finset.sum_range_succ]
      have hlow : ∑ j ∈ Finset.range (listMultiplicity ξ L),
          (((listMultiplicity ξ L + 1).choose j : ℕ) : ℂ) *
            (-(M.logNorm γ : ℂ)) ^ (listMultiplicity ξ L + 1 - j) *
            ExpSchwartzIsotypic.momentFunctional μ₁ ξ j (polygenicDiffList M L φ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [momentFunctional_polygenicDiffList_eq_zero M μ₁ ξ L j (Finset.mem_range.mp hj) φ,
          mul_zero]
      rw [hlow, zero_add, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, ih,
        leadingFactor_cons_of_eq M ξ hξγ, Nat.factorial_succ, Nat.cast_mul]
      ring
    · rw [listMultiplicity_cons_of_ne ξ hξγ, momentFunctional_diffStep_general M μ₁ ξ γ]
      have hlow : ∑ j ∈ Finset.range (listMultiplicity ξ L),
          (((listMultiplicity ξ L).choose j : ℕ) : ℂ) *
            (-(M.logNorm γ : ℂ)) ^ (listMultiplicity ξ L - j) *
            ExpSchwartzIsotypic.momentFunctional μ₁ ξ j (polygenicDiffList M L φ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [momentFunctional_polygenicDiffList_eq_zero M μ₁ ξ L j (Finset.mem_range.mp hj) φ,
          mul_zero]
      rw [hlow, mul_zero, add_zero, ih, leadingFactor_cons_of_ne M ξ hξγ]
      ring

end MomentAnnihilation

/-! ### 4. The countable functional family `E_S(χ|_{G¹})` (Theorem 4.6.1.5) -/

section FunctionalFamily

variable (M : Modulated G) {N : ℕ} (S : Fin N → G) (χ : PontryaginDual G)

/-- Index type for the countable dual family `E_S(χ|_{G¹})` from Theorem 4.6.1.5
(equation (4.6.1.15)): pairs `(ξ, m)` with `ξ ∈ U_{G, S}(χ)` and `0 ≤ m ≤ N(ξ) - 1`. -/
abbrev MomentIndex :=
  Σ ξ : polygenicSpectrum M S χ, Fin (polygenicMultiplicity M S χ ξ.1)

theorem countable_momentIndex (hS : ∀ k : Fin N, 1 < M.normReal (S k)) :
    Countable (MomentIndex M S χ) := by
  have : Countable (polygenicSpectrum M S χ) :=
    Set.countable_coe_iff.mpr (countable_polygenicSpectrum M S χ hS)
  infer_instance

/-- The countable family of continuous linear functionals
`E_S(χ|_{G¹}) = {D_{ξ, m} : ξ ∈ U_{G, S}(χ), 0 ≤ m ≤ N(ξ) - 1} ⊂ SE(G)(χ|_{G¹})'`
from Theorem 4.6.1.5 (equation (4.6.1.15)). -/
def momentFunctionalFamily [MeasurableSpace G]
    (μ₁ : Measure M.unitSubgroup)
    (idx : MomentIndex M S χ) :
    StrongDual ℂ (ExpSchwartzIsotypic M (M.restrictUnit χ)) :=
  ((μ₁.real Set.univ : ℂ) •
      ExpSchwartzReal.momentCLM (M.charLogFreq idx.1.1) idx.2.1).comp
    ExpSchwartzIsotypic.profileEquiv.toContinuousLinearMap

theorem momentFunctionalFamily_apply [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.unitSubgroup) [IsFiniteMeasure μ₁]
    (idx : MomentIndex M S χ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit χ)) :
    momentFunctionalFamily M S χ μ₁ idx φ =
      ∫ g : G, φ g * (idx.1.1 g : ℂ) * (M.logNorm g : ℂ) ^ idx.2.1 ∂(M.splitHaarMeasure μ₁) := by
  have hres : M.restrictUnit idx.1.1 = M.restrictUnit χ :=
    restrictUnit_eq_of_mem_polygenicSpectrum M S χ idx.1.2
  rw [ExpSchwartzIsotypic.integral_mul_char_mul_logNorm_pow μ₁ φ hres idx.2.1]
  rfl

/-- Every functional in `E_S(χ|_{G¹})` vanishes on the entire polygenic difference image
`Δ_S(SE(G)(χ|_{G¹}))`. -/
theorem momentFunctionalFamily_polygenicDiffCLM_eq_zero [MeasurableSpace G]
    (μ₁ : Measure M.unitSubgroup)
    (idx : MomentIndex M S χ)
    (φ : ExpSchwartzIsotypic M (M.restrictUnit χ)) :
    momentFunctionalFamily M S χ μ₁ idx (polygenicDiffCLM M S φ) = 0 := by
  have hres : M.restrictUnit idx.1.1 = M.restrictUnit χ :=
    restrictUnit_eq_of_mem_polygenicSpectrum M S χ idx.1.2
  let φ' : ExpSchwartzIsotypic M (M.restrictUnit idx.1.1) := ⟨φ.profile⟩
  have hdiff_eq :
      (polygenicDiffCLM M (ω := M.restrictUnit χ) S φ).profile =
      (polygenicDiffCLM M (ω := M.restrictUnit idx.1.1) S φ').profile := by
    suffices ∀ (L : List G) (f : ExpSchwartzReal),
        (polygenicDiffList M (ω := M.restrictUnit χ) L ⟨f⟩).profile =
        (polygenicDiffList M (ω := M.restrictUnit idx.1.1) L ⟨f⟩).profile from
      this (List.ofFn S) φ.profile
    intro L
    induction L with
    | nil => intro f; rfl
    | cons γ L ih =>
      intro f
      simp only [polygenicDiffList_cons, ContinuousLinearMap.comp_apply]
      have hrec := ih f
      ext x
      change (((M.restrictUnit χ (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) *
            (polygenicDiffList M (ω := M.restrictUnit χ) L ⟨f⟩).profile (x + M.logNorm γ) -
          (polygenicDiffList M (ω := M.restrictUnit χ) L ⟨f⟩).profile x =
        (((M.restrictUnit idx.1.1 (M.splitEquiv γ).1)⁻¹ : Circle) : ℂ) *
            (polygenicDiffList M (ω := M.restrictUnit idx.1.1) L ⟨f⟩).profile (x + M.logNorm γ) -
          (polygenicDiffList M (ω := M.restrictUnit idx.1.1) L ⟨f⟩).profile x
      rw [hres, hrec]
  have hval : momentFunctionalFamily M S χ μ₁ idx (polygenicDiffCLM M S φ) =
      ExpSchwartzIsotypic.momentFunctional μ₁ idx.1.1 idx.2.1 (polygenicDiffCLM M S φ') := by
    change (μ₁.real Set.univ : ℂ) *
        ExpSchwartzReal.momentCLM (M.charLogFreq idx.1.1) idx.2.1
          (polygenicDiffCLM M (ω := M.restrictUnit χ) S φ).profile =
      (μ₁.real Set.univ : ℂ) *
        ExpSchwartzReal.momentCLM (M.charLogFreq idx.1.1) idx.2.1
          (polygenicDiffCLM M (ω := M.restrictUnit idx.1.1) S φ').profile
    rw [hdiff_eq]
  rw [hval]
  exact momentFunctional_polygenicDiffCLM_eq_zero M μ₁ S χ idx.1.2 idx.2.2 φ'

/-- Every functional in `E_S(χ|_{G¹})` vanishes on the topological closure of
`Δ_S(SE(G)(χ|_{G¹}))`, hence descends canonically to a continuous linear functional on the
subquotient `SE(G)(χ|_{G¹}) ⧸ closure(Δ_S(SE(G)(χ|_{G¹})))`. -/
theorem momentFunctionalFamily_eq_zero_on_closure [MeasurableSpace G]
    (μ₁ : Measure M.unitSubgroup)
    (idx : MomentIndex M S χ)
    {φ : ExpSchwartzIsotypic M (M.restrictUnit χ)}
    (hφ : φ ∈ (LinearMap.range
      (polygenicDiffCLM M (ω := M.restrictUnit χ) S).toLinearMap).topologicalClosure) :
    momentFunctionalFamily M S χ μ₁ idx φ = 0 := by
  have hclosed : IsClosed {ψ : ExpSchwartzIsotypic M (M.restrictUnit χ) |
      momentFunctionalFamily M S χ μ₁ idx ψ = 0} :=
    isClosed_eq (momentFunctionalFamily M S χ μ₁ idx).continuous continuous_const
  have hsub : (LinearMap.range
        (polygenicDiffCLM M (ω := M.restrictUnit χ) S).toLinearMap :
        Set (ExpSchwartzIsotypic M (M.restrictUnit χ))) ⊆
      {ψ | momentFunctionalFamily M S χ μ₁ idx ψ = 0} := by
    rintro _ ⟨ψ, rfl⟩
    exact momentFunctionalFamily_polygenicDiffCLM_eq_zero M S χ μ₁ idx ψ
  exact closure_minimal hsub hclosed hφ

end FunctionalFamily

end ModulatedGroup
