/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.SzulkinMinMax
public import PaperLib.Topology.Homotopy.ClosedCategory

import PaperLib.Analysis.Variational.Ekeland

/-!
# Nonsmooth Lusternik–Schnirelmann Min-Max Theory

Lusternik–Schnirelmann min-max critical point theory (`thm:minmax` of arXiv:2302.06189,
Section 2) for `TauCeti.SzulkinFunctional` over open subsets `F.domPhi` of real Banach spaces:

1. **Compact Lusternik–Schnirelmann families and min-max levels (`TauCeti.lsCompactFamily`,
   `TauCeti.SzulkinFunctional.minMaxLevel`)**: compact subsets `A ⊆ F.domPhi` with
   `closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' A) ≥ j`, bridged to
   `TauCeti.lsCategoryCount` via the ANR coincidence theorem
   (`closedLsCategoryCount_eq_lsCategoryCount`), and proved homotopy-stable on `F.domPhi`.
2. **Critical-level theorem `(a1)` (`TauCeti.szulkin_minmax_critical_level`)**: under the weak
   Palais–Smale condition above `inf I`, every finite level `minMaxLevel j > inf I` is a
   critical level of `F` without requiring connectedness or injectivity.
3. **Multiplicity theorem `(a2)` (`TauCeti.szulkin_minmax_infinite_critical_of_eq`)**: whenever
   `minMaxLevel j₁ = minMaxLevel j₂ > inf I` for `j₁ < j₂`, `F.domPhi` is path-connected and
   open in the weak-PS topology (`F.domPhi = ι ⁻¹' U`), and `ι` is injective, `F` admits
   infinitely many critical points at level `minMaxLevel j₁`. Also provides the `Y = X, ι = id`
   specialization and the bundled `TauCeti.szulkin_minmax`.

## Main declarations

* `TauCeti.lsCompactFamily`, `TauCeti.mem_lsCompactFamily_iff_lsCategoryCount`,
  `TauCeti.lsCompactFamily_homotopy_stable`, `TauCeti.SzulkinFunctional.minMaxLevel`.
* `TauCeti.szulkin_minmax_critical_level`, `TauCeti.szulkin_minmax_infinite_critical_of_eq`,
  `TauCeti.szulkin_minmax_infinite_critical_of_eq_id`, `TauCeti.szulkin_minmax`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric TopologicalSpace ContinuousMap
open scoped unitInterval ENNReal NNReal

namespace TauCeti

/-! ### Compact Lusternik–Schnirelmann families and min-max levels -/

section MinMaxFamilies

variable {X : Type*}

/-- The family `ℱ_j(D)` of compact subsets `A ⊆ D` with closed Lusternik–Schnirelmann category
count at least `j` inside `D`. -/
def lsCompactFamily [TopologicalSpace X] (D : Set X) (j : ℕ) : Set (Set X) :=
  {A : Set X |
    IsCompact A ∧ A ⊆ D ∧ (j : ℕ∞) ≤ closedLsCategoryCount D (Subtype.val ⁻¹' A)}

/-- Definitional formula for `TauCeti.lsCompactFamily`. -/
theorem lsCompactFamily_def [TopologicalSpace X] (D : Set X) (j : ℕ) :
    lsCompactFamily D j =
      {A : Set X | IsCompact A ∧ A ⊆ D ∧
        (j : ℕ∞) ≤ closedLsCategoryCount D (Subtype.val ⁻¹' A)} := rfl

@[simp, grind =]
theorem mem_lsCompactFamily [TopologicalSpace X] {D : Set X} {j : ℕ} {A : Set X} :
    A ∈ lsCompactFamily D j ↔
      IsCompact A ∧ A ⊆ D ∧ (j : ℕ∞) ≤ closedLsCategoryCount D (Subtype.val ⁻¹' A) :=
  Iff.rfl

/-- Antitonicity of `TauCeti.lsCompactFamily` in the category lower bound `j`. -/
theorem lsCompactFamily_antitone [TopologicalSpace X] (D : Set X) :
    Antitone (lsCompactFamily D) := fun _ _ hjk _ hA ↦
  ⟨hA.1, hA.2.1, le_trans (Nat.cast_le.mpr hjk) hA.2.2⟩

/-- Every member of `lsCompactFamily D j` for `j ≥ 1` is nonempty. -/
theorem nonempty_of_mem_lsCompactFamily [TopologicalSpace X] {D : Set X} {j : ℕ} (hj : 1 ≤ j)
    {A : Set X} (hA : A ∈ lsCompactFamily D j) : A.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have h0 : (j : ℕ∞) ≤ 0 := by simpa [hne] using hA.2.2
  have hcast : (j : ℕ∞) = 0 := le_antisymm h0 bot_le
  have : j = 0 := Nat.cast_eq_zero.mp hcast
  omega

/-- On an open subset `D` of a real normed space, `closedLsCategoryCount` coincides with
`TauCeti.lsCategoryCount` on compact subsets, so `lsCompactFamily` admits both formulations. -/
theorem mem_lsCompactFamily_iff_lsCategoryCount [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} (hD : IsOpen D) {j : ℕ} {A : Set X} :
    A ∈ lsCompactFamily D j ↔
      IsCompact A ∧ A ⊆ D ∧ (j : ℕ∞) ≤ lsCategoryCount D (Subtype.val ⁻¹' A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have hX_anr : IsAbsoluteNeighborhoodRetractForMetrizable X :=
      (isAbsoluteNeighborhoodRetractForMetrizable_of_convex
        (convex_univ : Convex ℝ (univ : Set X))).of_homeomorph (Homeomorph.Set.univ X)
    have hD_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥D :=
      hD.isAbsoluteNeighborhoodRetractForMetrizable hX_anr
    have hK : IsCompact ((Subtype.val : D → X) ⁻¹' A) := by
      rw [IsInducing.subtypeVal.isCompact_iff,
        image_preimage_eq_of_subset (h.2.1.trans Subtype.range_coe.superset)]
      exact h.1
    have hcoinc := hD_anr.closedLsCategoryCount_eq_lsCategoryCount hK
    simpa [mem_lsCompactFamily, hcoinc] using h

/-- Homotopy stability `(P4)` of `lsCompactFamily D j` under ambient continuous deformations
staying inside `D`. -/
theorem lsCompactFamily_homotopy_stable [TopologicalSpace X] [T2Space X] {D : Set X} {j : ℕ}
    {A : Set X} (hA : A ∈ lsCompactFamily D j) (η : unitInterval × X → X)
    (hη_cont : Continuous η) (hη_zero : ∀ x : X, η (0, x) = x)
    (hη_dom : ∀ t : unitInterval, ∀ x ∈ A, η (t, x) ∈ D) :
    (fun x ↦ η (1, x)) '' A ∈ lsCompactFamily D j := by
  let AD : Set D := Subtype.val ⁻¹' A
  have hAD_cl : IsClosed AD := hA.1.isClosed.preimage continuous_subtype_val
  let f : C(AD, D) :=
    ⟨fun u ↦ ⟨η (1, u.1.1), hη_dom 1 u.1.1 u.2⟩,
      Continuous.subtype_mk
        (hη_cont.comp (continuous_const.prodMk
          (continuous_subtype_val.comp continuous_subtype_val)))
        _⟩
  let H : ContinuousMap.Homotopy (subtypeVal AD) f :=
    { toFun := fun p ↦ ⟨η (p.1, p.2.1.1), hη_dom p.1 p.2.1.1 p.2.2⟩
      continuous_toFun := Continuous.subtype_mk
        (hη_cont.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))) _
      map_zero_left := fun u ↦ Subtype.ext (hη_zero u.1.1)
      map_one_left := fun _ ↦ rfl }
  have hcat_le : closedLsCategoryCount D AD ≤
      closedLsCategoryCount D (Subtype.val ⁻¹' ((fun x ↦ η (1, x)) '' A)) := by
    refine (closedLsCategoryCount_le_of_homotopic hAD_cl f ⟨H.symm⟩).trans
      (closedLsCategoryCount_mono ?_)
    rintro d ⟨u, rfl⟩
    exact ⟨u.1.1, u.2, rfl⟩
  exact ⟨hA.1.image (hη_cont.comp (continuous_const.prodMk continuous_id)),
    by rintro _ ⟨x, hx, rfl⟩; exact hη_dom 1 x hx, hA.2.2.trans hcat_le⟩

namespace SzulkinFunctional

variable [NormedAddCommGroup X] [NormedSpace ℝ X] (F : SzulkinFunctional X)

/-- The `j`-th Lusternik–Schnirelmann min-max level
`c_j = ⨅ A ∈ ℱ_j, ⨆ x ∈ A, I(x)` of `F`. -/
def minMaxLevel (j : ℕ) : EReal :=
  ⨅ A ∈ lsCompactFamily F.domPhi j, sSup (F.action '' A)

/-- Definitional formula for `SzulkinFunctional.minMaxLevel`. -/
theorem minMaxLevel_def (j : ℕ) :
    F.minMaxLevel j = ⨅ A ∈ lsCompactFamily F.domPhi j, sSup (F.action '' A) := rfl

theorem minMaxLevel_le_sSup {j : ℕ} {A : Set X} (hA : A ∈ lsCompactFamily F.domPhi j) :
    F.minMaxLevel j ≤ sSup (F.action '' A) :=
  iInf₂_le A hA

theorem le_minMaxLevel {j : ℕ} {a : EReal}
    (h : ∀ A ∈ lsCompactFamily F.domPhi j, a ≤ sSup (F.action '' A)) :
    a ≤ F.minMaxLevel j :=
  le_iInf₂ h

/-- Monotonicity `c_{j₁} ≤ c_{j₂}` of min-max levels for `j₁ ≤ j₂`. -/
theorem minMaxLevel_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    F.minMaxLevel j₁ ≤ F.minMaxLevel j₂ :=
  le_iInf₂ fun _ hA ↦ F.minMaxLevel_le_sSup (lsCompactFamily_antitone F.domPhi h hA)

theorem minMaxLevel_zero : F.minMaxLevel 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h0 : (∅ : Set X) ∈ lsCompactFamily F.domPhi 0 :=
    ⟨isCompact_empty, empty_subset _, by simp⟩
  simpa using F.minMaxLevel_le_sSup h0

theorem one_le_of_sInf_lt_minMaxLevel {j₀ : ℕ}
    (hgt : sInf (range F.action) < F.minMaxLevel j₀) : 1 ≤ j₀ := by
  by_contra hlt
  have hj0 : j₀ = 0 := by omega
  subst hj0
  rw [F.minMaxLevel_zero] at hgt
  exact not_lt_bot hgt

theorem sInf_range_action_le_minMaxLevel {j : ℕ} (hj : 1 ≤ j) :
    sInf (range F.action) ≤ F.minMaxLevel j := by
  refine F.le_minMaxLevel fun A hA ↦ ?_
  obtain ⟨x, hx⟩ := nonempty_of_mem_lsCompactFamily hj hA
  exact (sInf_le (mem_range_self x)).trans (le_sSup (mem_image_of_mem _ hx))

theorem minMaxLevel_eq_coe_toReal {j : ℕ} (hgt : sInf (range F.action) < F.minMaxLevel j)
    (hlt_top : F.minMaxLevel j < ⊤) :
    ((F.minMaxLevel j).toReal : EReal) = F.minMaxLevel j := by
  refine EReal.coe_toReal hlt_top.ne ?_
  exact (bot_le.trans_lt hgt).ne'

end SzulkinFunctional

end MinMaxFamilies

/-! ### Critical-level theorem `(a1)` (`thm:minmax`) -/

section CriticalLevel

/-- **Szulkin nonsmooth min-max critical-level theorem (`thm:minmax`, part `(a1)`)**: under the
weak Palais–Smale condition at levels above `inf I`, every finite level `minMaxLevel j > inf I`
is a critical level of `F` without requiring connectedness or injectivity. -/
theorem szulkin_minmax_critical_level {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : SzulkinFunctional X) (ι : X →L[ℝ] Y)
    (hPS : ∀ c : ℝ, sInf (range F.action) < (c : EReal) → IsWeakPalaisSmaleAt F ι c)
    {j : ℕ} (hlt_top : F.minMaxLevel j < ⊤)
    (hgt_inf : sInf (range F.action) < F.minMaxLevel j) :
    ∃ x : X, IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j := by
  have hj_pos : 1 ≤ j := F.one_le_of_sInf_lt_minMaxLevel hgt_inf
  have hcoe : ((F.minMaxLevel j).toReal : EReal) = F.minMaxLevel j :=
    F.minMaxLevel_eq_coe_toReal hgt_inf hlt_top
  let c : ℝ := (F.minMaxLevel j).toReal
  have hc_lt : sInf (range F.action) < (c : EReal) := by rwa [hcoe]
  have hex_seq : ∀ n : ℕ, ∃ A ∈ lsCompactFamily F.domPhi j,
      sSup (F.action '' A) < ((c + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := fun n ↦ by
    have hlt : F.minMaxLevel j < ((c + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hcoe, EReal.coe_lt_coe_iff]
      linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < n + 1)]
    simpa [SzulkinFunctional.minMaxLevel_def, iInf_lt_iff] using hlt
  choose A_seq hA_mem hA_lt using hex_seq
  have hA_sup : Tendsto (fun n ↦ sSup (F.action '' A_seq n)) atTop (𝓝 (c : EReal)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ hcoe.symm ▸ F.minMaxLevel_le_sSup (hA_mem n)) (fun n ↦ (hA_lt n).le)
    have ht1 : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht1
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp ht1
  have hA_bdd : ∀ n, ∃ M : ℝ, ∀ x ∈ A_seq n, F.action x ≤ (M : EReal) := fun n ↦
    ⟨c + 1 / ((n : ℝ) + 1), fun x hx ↦ (le_sSup (mem_image_of_mem _ hx)).trans (hA_lt n).le⟩
  obtain ⟨x_seq, hx_ps, -⟩ := exists_szulkinPSSeq_of_homotopyStable_empty F
    (fun A hA ↦ ⟨(mem_lsCompactFamily.mp hA).1, (mem_lsCompactFamily.mp hA).2.1⟩)
    (fun _ hA ↦ nonempty_of_mem_lsCompactFamily hj_pos hA)
    (fun _ hA η hη h0 hdom ↦ lsCompactFamily_homotopy_stable hA η hη h0 hdom)
    (fun _ hA ↦ hcoe.symm ▸ F.minMaxLevel_le_sSup hA) hA_mem hA_bdd hA_sup
  obtain ⟨xstar, hcrit, hact, -⟩ := hPS c hc_lt x_seq hx_ps
  exact ⟨xstar, hcrit, hact.trans hcoe⟩

end CriticalLevel

/-! ### Multiplicity theorem `(a2)` (`thm:minmax`) -/

section Multiplicity

/-- **Szulkin nonsmooth min-max multiplicity theorem (`thm:minmax`, part `(a2)`)**: if
`minMaxLevel j₁ = minMaxLevel j₂ > inf I` for `j₁ < j₂`, `F.domPhi` is path-connected and
`ι`-open (`F.domPhi = ι ⁻¹' U`), `ι` is injective, and weak Palais–Smale holds above
`inf I`, then `F` has infinitely many critical points at level `minMaxLevel j₁`. -/
theorem szulkin_minmax_infinite_critical_of_eq {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : SzulkinFunctional X) (ι : X →L[ℝ] Y) (hι_inj : Function.Injective ι)
    (hopenY : ∃ U : Set Y, IsOpen U ∧ F.domPhi = ι ⁻¹' U)
    (hconn : IsPathConnected F.domPhi)
    (hPS : ∀ c : ℝ, sInf (range F.action) < (c : EReal) → IsWeakPalaisSmaleAt F ι c)
    {j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂)
    (hj₂_lt_top : F.minMaxLevel j₂ < ⊤)
    (hj₁_gt_inf : sInf (range F.action) < F.minMaxLevel j₁)
    (heq : F.minMaxLevel j₁ = F.minMaxLevel j₂) :
    ({x : X | IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j₁}).Infinite := by
  classical
  have hj₁_pos : 1 ≤ j₁ := F.one_le_of_sInf_lt_minMaxLevel hj₁_gt_inf
  have hcoe : ((F.minMaxLevel j₁).toReal : EReal) = F.minMaxLevel j₁ :=
    F.minMaxLevel_eq_coe_toReal hj₁_gt_inf (heq ▸ hj₂_lt_top)
  let c : ℝ := (F.minMaxLevel j₁).toReal
  have hc_lt : sInf (range F.action) < (c : EReal) := by rwa [hcoe]
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let T_crit : Finset X := hfin.toFinset
  have hT_mem : ∀ x, x ∈ T_crit ↔ IsSzulkinCriticalPoint F x ∧ F.action x = (c : EReal) :=
    fun x ↦ by simp [T_crit, hcoe, c]
  obtain ⟨U, hU_open, hU_eq⟩ := hopenY
  have hr_ex : ∃ r : ℝ, 0 < r ∧
      (∀ m ∈ T_crit, Metric.closedBall (ι m) (2 * r) ⊆ U) ∧
      (∀ m₁ ∈ T_crit, ∀ m₂ ∈ T_crit, m₁ ≠ m₂ →
        Disjoint {u : X | dist (ι u) (ι m₁) ≤ 2 * r}
          {u : X | dist (ι u) (ι m₂) ≤ 2 * r}) := by
    by_cases hTe : T_crit = ∅
    · exact ⟨1, one_pos, fun _ hm ↦ absurd hm (by simp [hTe]),
        fun _ hm ↦ absurd hm (by simp [hTe])⟩
    · have hTne : T_crit.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
      have hU_m (m : X) :
          ∃ ρ : ℝ, 0 < ρ ∧ (m ∈ T_crit → Metric.closedBall (ι m) (2 * ρ) ⊆ U) := by
        by_cases hm : m ∈ T_crit
        · have hmU : ι m ∈ U := by
            have hmem : m ∈ F.domPhi := ((hT_mem m).mp hm).1.1.2
            rwa [hU_eq] at hmem
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open (ι m) hmU
          refine ⟨δ / 4, by positivity, fun _ ↦ ?_⟩
          exact (Metric.closedBall_subset_ball (by linarith)).trans hball
        · exact ⟨1, one_pos, fun h ↦ absurd h hm⟩
      choose ρ_dom hρ_pos hρ_sub using hU_m
      let d_pair : X × X → ℝ := fun p ↦ if p.1 = p.2 then 1 else dist (ι p.1) (ι p.2) / 5
      have hd_pos : ∀ p ∈ T_crit ×ˢ T_crit, 0 < d_pair p := fun p _ ↦ by
        dsimp [d_pair]; split_ifs with hp
        · exact one_pos
        · exact div_pos (dist_pos.mpr fun h ↦ hp (hι_inj h)) (by positivity)
      obtain ⟨r₁, hr₁_mem, hr₁_min⟩ :=
        (T_crit.image ρ_dom).exists_min_image id (hTne.image _)
      obtain ⟨r₂, hr₂_mem, hr₂_min⟩ :=
        ((T_crit ×ˢ T_crit).image d_pair).exists_min_image id ((hTne.product hTne).image _)
      have hr₁_pos : 0 < r₁ := by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hr₁_mem; exact hρ_pos m
      have hr₂_pos : 0 < r₂ := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr₂_mem; exact hd_pos p hp
      let r : ℝ := min r₁ r₂
      refine ⟨r, lt_min hr₁_pos hr₂_pos, fun m hm ↦ ?_,
          fun m₁ hm₁ m₂ hm₂ hne ↦ ?_⟩
      · have hr_le : r ≤ ρ_dom m :=
          (min_le_left _ _).trans (hr₁_min _ (Finset.mem_image_of_mem ρ_dom hm))
        exact (Metric.closedBall_subset_closedBall (by linarith)).trans (hρ_sub m hm)
      · have hr_le : r ≤ dist (ι m₁) (ι m₂) / 5 := by
          have hmem : d_pair (m₁, m₂) ∈ (T_crit ×ˢ T_crit).image d_pair :=
            Finset.mem_image_of_mem d_pair (Finset.mem_product.mpr ⟨hm₁, hm₂⟩)
          have hle : r ≤ d_pair (m₁, m₂) := (min_le_right _ _).trans (hr₂_min _ hmem)
          simpa [d_pair, hne] using hle
        refine disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        have htri : dist (ι m₁) (ι m₂) ≤ dist (ι u) (ι m₁) + dist (ι u) (ι m₂) := by
          simpa [dist_comm] using dist_triangle_left (ι m₁) (ι m₂) (ι u)
        have hr_gt : 0 < r := lt_min hr₁_pos hr₂_pos
        linarith [Set.mem_ofPred_eq.mp hu₁, Set.mem_ofPred_eq.mp hu₂, hr_le, htri, hr_gt]
  obtain ⟨r, hr_pos, hr_dom, hr_disj⟩ := hr_ex
  let N_rho : ℝ → Set X := fun ρ ↦ ⋃ m ∈ T_crit, {u : X | dist (ι u) (ι m) < ρ}
  have hN_open : ∀ ρ : ℝ, IsOpen (N_rho ρ) := fun ρ ↦
    isOpen_biUnion fun m _ ↦ Metric.isOpen_ball.preimage ι.continuous
  have heps_desc : ∃ ε > (0 : ℝ), (‖ι‖ + 1) * Real.sqrt ε < r ∧
      ∀ y ∈ F.domAction \ N_rho r, ((c - ε : ℝ) : EReal) ≤ F.action y →
        F.action y ≤ ((c + ε : ℝ) : EReal) →
        ∃ ξ : X, ξ ≠ y ∧ ξ ∈ F.domPsi ∧
          (clarkeDirDeriv F.phiFun y (ξ - y) : EReal) + F.psi ξ <
            F.psi y + ((-Real.sqrt ε * ‖ξ - y‖ : ℝ) : EReal) := by
    by_contra hno
    push Not at hno
    let ε_seq : ℕ → ℝ := fun n ↦
      min ((r / (2 * (‖ι‖ + 1))) ^ 2) (1 / ((n : ℝ) + 1) ^ 2)
    have hε_pos : ∀ n : ℕ, 0 < ε_seq n := fun n ↦
      lt_min (sq_pos_of_pos (div_pos hr_pos (by positivity))) (by positivity)
    have hε_norm : ∀ n : ℕ, (‖ι‖ + 1) * Real.sqrt (ε_seq n) < r := fun n ↦ by
      have hsq : Real.sqrt (ε_seq n) ≤ r / (2 * (‖ι‖ + 1)) := by
        calc Real.sqrt (ε_seq n) ≤ Real.sqrt ((r / (2 * (‖ι‖ + 1))) ^ 2) :=
              Real.sqrt_le_sqrt (min_le_left _ _)
          _ = r / (2 * (‖ι‖ + 1)) := Real.sqrt_sq (by positivity)
      calc (‖ι‖ + 1) * Real.sqrt (ε_seq n)
            ≤ (‖ι‖ + 1) * (r / (2 * (‖ι‖ + 1))) := by gcongr
        _ = r / 2 := by field_simp [(by positivity : (0 : ℝ) < ‖ι‖ + 1).ne']
        _ < r := half_lt_self hr_pos
    have hseq : ∀ n : ℕ, ∃ y ∈ F.domAction \ N_rho r,
        ((c - ε_seq n : ℝ) : EReal) ≤ F.action y ∧
        F.action y ≤ ((c + ε_seq n : ℝ) : EReal) ∧
        ∀ ξ : X, F.psi y ≤ (clarkeDirDeriv F.phiFun y (ξ - y) : EReal) + F.psi ξ +
          ((Real.sqrt (ε_seq n) * ‖ξ - y‖ : ℝ) : EReal) := fun n ↦ by
      obtain ⟨y, hy_dom, hy_ge, hy_le, hnoξ⟩ := hno (ε_seq n) (hε_pos n) (hε_norm n)
      refine ⟨y, hy_dom, hy_ge, hy_le, fun ξ ↦ ?_⟩
      by_cases hξ_psi : ξ ∈ F.domPsi
      · by_cases hξ_eq : ξ = y
        · subst hξ_eq; simp [clarkeDirDeriv_zero_right]
        · have hle := hnoξ ξ hξ_eq hξ_psi
          rw [F.psi_eq_coe_toReal hy_dom.1.1, F.psi_eq_coe_toReal hξ_psi, ← EReal.coe_add,
            ← EReal.coe_add, EReal.coe_le_coe_iff] at hle ⊢
          linarith
      · have htop : F.psi ξ = ⊤ := by
          simpa [SzulkinFunctional.domPsi_def, not_lt_top_iff] using hξ_psi
        rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    choose y_seq hy_mem hy_ge hy_le hy_ineq using hseq
    have heps_tend : Tendsto ε_seq atTop (𝓝 0) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
      have ht1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
        simpa [one_div] using ht0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1
        (fun n ↦ (hε_pos n).le) (fun _ ↦ min_le_right _ _)
    have hsqrt_tend : Tendsto (fun n ↦ Real.sqrt (ε_seq n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp heps_tend
    have hact_tend : Tendsto (fun n ↦ F.action (y_seq n)) atTop (𝓝 (c : EReal)) := by
      have hreal : Tendsto (fun n ↦ (F.action (y_seq n)).toReal) atTop (𝓝 c) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub heps_tend)
          (by simpa using tendsto_const_nhds.add heps_tend) (fun n ↦ ?_) (fun n ↦ ?_)
        · have := hy_ge n
          rwa [← F.coe_action_toReal (hy_mem n).1, EReal.coe_le_coe_iff] at this
        · have := hy_le n
          rwa [← F.coe_action_toReal (hy_mem n).1, EReal.coe_le_coe_iff] at this
      have hcoe := (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      exact hcoe.congr fun n ↦ F.coe_action_toReal (hy_mem n).1
    have hy_ps : IsSzulkinPSSeq F c y_seq :=
      ⟨hact_tend, fun n ↦ Real.sqrt (ε_seq n), fun _ ↦ Real.sqrt_nonneg _, hsqrt_tend,
        fun n ↦ ⟨(hy_mem n).1, hy_ineq n⟩⟩
    obtain ⟨xstar, hxstar_crit, hxstar_act, φ, _, hφ_tend⟩ := hPS c hc_lt y_seq hy_ps
    have hxstar_T : xstar ∈ T_crit := (hT_mem xstar).mpr ⟨hxstar_crit, hxstar_act⟩
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφ_tend r hr_pos
    exact (hy_mem (φ k)).2 (mem_biUnion hxstar_T (by simpa [dist_comm] using hk k le_rfl))
  obtain ⟨ε, hε_pos, hε_norm, hdesc_pts⟩ := heps_desc
  have hA_ex : ∃ A ∈ lsCompactFamily F.domPhi j₂,
      sSup (F.action '' A) ≤ ((c + ε : ℝ) : EReal) := by
    have hlt : F.minMaxLevel j₂ < ((c + ε : ℝ) : EReal) := by
      rw [← heq, ← hcoe, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨A, hA_mem, hA_lt⟩ := by
      simpa [SzulkinFunctional.minMaxLevel_def, iInf_lt_iff] using hlt
    exact ⟨A, hA_mem, hA_lt.le⟩
  obtain ⟨A, hA_mem, hA_sup⟩ := hA_ex
  let K_set : X → Set X := fun m ↦ {u : X | dist (ι u) (ι m) ≤ 2 * r}
  let B : Set X := A \ N_rho (2 * r)
  have hB_comp : IsCompact B := hA_mem.1.of_isClosed_subset
    (hA_mem.1.isClosed.inter (hN_open (2 * r)).isClosed_compl) Set.sdiff_subset
  have hB_sub_dom : B ⊆ F.domPhi := Set.sdiff_subset.trans hA_mem.2.1
  have hK_sub_dom : ∀ m ∈ T_crit, K_set m ⊆ F.domPhi := fun m hm u hu ↦ by
    have huU : ι u ∈ U := hr_dom m hm (Metric.mem_closedBall.mpr hu)
    rwa [hU_eq]
  have hK_cat_le :
      closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' (⋃ m ∈ T_crit, K_set m)) ≤ 1 := by
    have : PathConnectedSpace F.domPhi := isPathConnected_iff_pathConnectedSpace.mp hconn
    let F_cov : X → Closeds F.domPhi := fun m ↦
      ⟨Subtype.val ⁻¹' K_set m, (isClosed_closedBall.preimage ι.continuous).preimage
        continuous_subtype_val⟩
    have hF_disj : (T_crit : Set X).PairwiseDisjoint fun m ↦ (F_cov m : Set F.domPhi) :=
      fun m₁ hm₁ m₂ hm₂ hne ↦ (hr_disj m₁ hm₁ m₂ hm₂ hne).preimage Subtype.val
    have hF_null : ∀ m ∈ T_crit, (subtypeVal (F_cov m : Set F.domPhi)).Nullhomotopic :=
      fun m hm ↦ by
      have hm_dom : m ∈ F.domPhi := ((hT_mem m).mp hm).1.1.2
      refine ⟨⟨m, hm_dom⟩, ⟨{
        toFun := fun p ↦
          ⟨(1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • m, hK_sub_dom m hm (by
            have hconv : Convex ℝ (K_set m) := by
              change Convex ℝ (ι ⁻¹' Metric.closedBall (ι m) (2 * r))
              exact (convex_closedBall (ι m) (2 * r)).linear_preimage ι.toLinearMap
            exact hconv p.2.2 (by simp [K_set, hr_pos.le])
              (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring))⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        map_zero_left := fun x ↦ Subtype.ext (by dsimp; simp; rfl)
        map_one_left := fun x ↦ Subtype.ext (by dsimp; simp) }⟩⟩
    have hpre_eq : (Subtype.val : F.domPhi → X) ⁻¹' (⋃ m ∈ T_crit, K_set m) =
        ⋃ m ∈ T_crit, (F_cov m : Set F.domPhi) := by
      ext d
      simp only [mem_preimage, mem_iUnion, SetLike.mem_coe]
      rfl
    rw [hpre_eq]
    exact closedLsCategoryCount_biUnion_le_one_of_pairwiseDisjoint T_crit hF_disj hF_null
  have hB_mem : B ∈ lsCompactFamily F.domPhi j₁ := by
    refine ⟨hB_comp, hB_sub_dom, ?_⟩
    have hcov : (Subtype.val : F.domPhi → X) ⁻¹' A ⊆
        (Subtype.val ⁻¹' B) ∪ (Subtype.val ⁻¹' (⋃ m ∈ T_crit, K_set m)) := by
      intro d hd
      by_cases hN : (d : X) ∈ N_rho (2 * r)
      · obtain ⟨m, hm, hdm⟩ := mem_iUnion₂.mp hN
        exact Or.inr (mem_biUnion hm (Set.mem_ofPred_eq.mp hdm).le)
      · exact Or.inl ⟨hd, hN⟩
    have hj₂_le :
        (j₂ : ℕ∞) ≤ closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' B) + 1 := by
      calc (j₂ : ℕ∞) ≤ closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' A) := hA_mem.2.2
        _ ≤ closedLsCategoryCount F.domPhi
              ((Subtype.val ⁻¹' B) ∪ (Subtype.val ⁻¹' (⋃ m ∈ T_crit, K_set m))) :=
            closedLsCategoryCount_mono hcov
        _ ≤ closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' B) +
              closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' (⋃ m ∈ T_crit, K_set m)) :=
            closedLsCategoryCount_union_le
        _ ≤ closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' B) + 1 :=
            add_le_add_right hK_cat_le _
    have hadd_le :
        (j₁ : ℕ∞) + 1 ≤ closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' B) + 1 :=
      (by exact_mod_cast hj₁₂ : (j₁ : ℕ∞) + 1 ≤ j₂).trans hj₂_le
    exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hadd_le
  have hB_ne : B.Nonempty := nonempty_of_mem_lsCompactFamily hj₁_pos hB_mem
  let B_nc : NonemptyCompacts X := ⟨⟨B, hB_comp⟩, hB_ne⟩
  let M_box : Set (NonemptyCompacts X) :=
    {K | (∀ x ∈ (K : Set X), F.action x ≤ ((c + ε : ℝ) : EReal)) ∧
      (j₁ : ℕ∞) ≤ closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' (K : Set X))}
  have hM_cl : IsClosed M_box := by
    refine IsSeqClosed.isClosed fun K_seq K hK_mem h_tend ↦ ?_
    have hK_act : ∀ x ∈ (K : Set X), F.action x ≤ ((c + ε : ℝ) : EReal) := fun x hx ↦ by
      have hseq_x : ∀ k : ℕ, ∃ y : X, (∃ n, y ∈ (K_seq n : Set X)) ∧
          dist y x < 1 / ((k : ℝ) + 1) := fun k ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_tend (1 / ((k : ℝ) + 1))
          (one_div_pos.mpr (by positivity))
        have hfin : hausdorffEDist (K_seq N : Set X) (K : Set X) ≠ ⊤ :=
          hausdorffEDist_ne_top_of_nonempty_of_bounded (K_seq N).nonempty K.nonempty
            (K_seq N).isCompact.isBounded K.isCompact.isBounded
        have hhd : hausdorffDist (K_seq N : Set X) (K : Set X) < 1 / ((k : ℝ) + 1) := by
          simpa [TopologicalSpace.NonemptyCompacts.dist_eq] using hN N le_rfl
        obtain ⟨y, hy, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hhd hfin
        exact ⟨y, ⟨N, hy⟩, hdist⟩
      choose x_seq hx_in hx_dist using hseq_x
      have hx_tend : Tendsto x_seq atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun ρ hρ ↦ by
        obtain ⟨N, hN⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds hρ)).exists_forall_of_atTop
        exact ⟨N, fun k hk ↦ (hx_dist k).trans (hN k hk)⟩
      exact (F.isClosed_sublevel_action _).isSeqClosed
        (fun k ↦ let ⟨n, hn⟩ := hx_in k; (hK_mem n).1 _ hn) hx_tend
    have hK_dom : (K : Set X) ⊆ F.domPhi := fun x hx ↦
      (F.mem_domAction_of_action_le (hK_act x hx)).2
    exact ⟨hK_act, le_closedLsCategoryCount_of_tendsto_nonemptyCompacts F.isOpen_domPhi
      h_tend hK_dom fun n ↦ (hK_mem n).2⟩
  have hB_box : B_nc ∈ M_box :=
    ⟨fun x hx ↦ (le_sSup (mem_image_of_mem _ (Set.sdiff_subset (hx : x ∈ B)))).trans hA_sup,
      (hB_mem.2.2 :
        (j₁ : ℕ∞) ≤ closedLsCategoryCount F.domPhi (Subtype.val ⁻¹' (B_nc : Set X)))⟩
  let obj : NonemptyCompacts X → ℝ :=
    fun K ↦ sSup ((fun x ↦ (F.action x).toReal) '' (K : Set X))
  have hK_fam : ∀ K ∈ M_box, (K : Set X) ∈ lsCompactFamily F.domPhi j₁ := fun K hK ↦
    ⟨K.isCompact, fun x hx ↦ (F.mem_domAction_of_action_le (hK.1 x hx)).2, hK.2⟩
  have hK_attains : ∀ K ∈ M_box, ∃ x ∈ (K : Set X), (F.action x).toReal = obj K ∧
      ∀ y ∈ (K : Set X), (F.action y).toReal ≤ (F.action x).toReal := fun K hK ↦ by
    have hK_dom : (K : Set X) ⊆ F.domAction :=
      fun x hx ↦ F.mem_domAction_of_action_le (hK.1 x hx)
    have hcont : ContinuousOn (fun x ↦ (F.action x).toReal) (K : Set X) :=
      EReal.continuousOn_toReal.comp
        (F.continuousOn_action_of_isCompact K.nonempty K.isCompact ⟨c + ε, hK.1⟩)
        fun x hx ↦ by simp [F.action_ne_bot x, F.action_ne_top_iff.mpr (hK_dom hx)]
    obtain ⟨x, hxK, hxmax⟩ := K.isCompact.exists_isMaxOn K.nonempty hcont
    have hbdd : BddAbove ((fun z ↦ (F.action z).toReal) '' (K : Set X)) :=
      ⟨(F.action x).toReal, by rintro _ ⟨y, hy, rfl⟩; exact hxmax hy⟩
    have heq_sSup : (F.action x).toReal = obj K := le_antisymm
      (le_csSup hbdd (mem_image_of_mem _ hxK))
      (csSup_le (K.nonempty.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxmax hy))
    exact ⟨x, hxK, heq_sSup, fun y hy ↦ hxmax hy⟩
  have hobj_ge : ∀ K ∈ M_box, c ≤ obj K := fun K hK ↦ by
    obtain ⟨x, hxK, hx_eq, hxmax⟩ := hK_attains K hK
    have hsup_ge : (c : EReal) ≤ sSup (F.action '' (K : Set X)) :=
      hcoe.symm ▸ F.minMaxLevel_le_sSup (hK_fam K hK)
    have hsup_le : sSup (F.action '' (K : Set X)) ≤ ((F.action x).toReal : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← F.coe_action_toReal (F.mem_domAction_of_action_le (hK.1 y hy)), EReal.coe_le_coe_iff]
      exact hxmax y hy
    rw [← hx_eq]
    exact EReal.coe_le_coe_iff.mp (hsup_ge.trans hsup_le)
  have hobj_bdd : BddBelow (obj '' M_box) :=
    ⟨c, by rintro _ ⟨K, hK, rfl⟩; exact hobj_ge K hK⟩
  have hobj_lsc : LowerSemicontinuousOn obj M_box := fun K hK r hr ↦ by
    obtain ⟨x₀, hx₀K, hx₀_eq, _⟩ := hK_attains K hK
    have hx₀_gt : r < (F.action x₀).toReal := hx₀_eq.symm ▸ hr
    have hlt_act : (((r + (F.action x₀).toReal) / 2 : ℝ) : EReal) < F.action x₀ := by
      nth_rw 2 [← F.coe_action_toReal (F.mem_domAction_of_action_le (hK.1 x₀ hx₀K))]
      rw [EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨ρ, hρ, hball⟩ :=
      Metric.mem_nhds_iff.mp (F.lowerSemicontinuous_action x₀ _ hlt_act)
    filter_upwards [inter_mem_nhdsWithin M_box (Metric.ball_mem_nhds K hρ)] with
      K' ⟨hK', hK'_ball⟩
    have hfin : hausdorffEDist (K' : Set X) (K : Set X) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded K'.nonempty K.nonempty
        K'.isCompact.isBounded K.isCompact.isBounded
    have hhd : hausdorffDist (K' : Set X) (K : Set X) < ρ := by
      simpa [TopologicalSpace.NonemptyCompacts.dist_eq] using Metric.mem_ball.mp hK'_ball
    obtain ⟨y, hyK', hyx₀⟩ := exists_dist_lt_of_hausdorffDist_lt' hx₀K hhd hfin
    have hy_lt := hball hyx₀
    change (((r + (F.action x₀).toReal) / 2 : ℝ) : EReal) < F.action y at hy_lt
    rw [← F.coe_action_toReal (F.mem_domAction_of_action_le (hK'.1 y hyK')),
      EReal.coe_lt_coe_iff] at hy_lt
    obtain ⟨z, _, hz_eq, hzmax⟩ := hK_attains K' hK'
    linarith [hzmax y hyK']
  have hobj_B_le : obj B_nc ≤ sInf (obj '' M_box) + ε := by
    obtain ⟨x, hxB, hx_eq, _⟩ := hK_attains B_nc hB_box
    have hx_le : (F.action x).toReal ≤ c + ε := by
      have h1 := hB_box.1 x hxB
      rwa [← F.coe_action_toReal (F.mem_domAction_of_action_le h1), EReal.coe_le_coe_iff] at h1
    have hc_le_sInf : c ≤ sInf (obj '' M_box) := le_csInf
      ⟨obj B_nc, mem_image_of_mem obj hB_box⟩ (by rintro _ ⟨K, hK, rfl⟩; exact hobj_ge K hK)
    linarith
  obtain ⟨C_nc, hC_box, -, hC_dist, hC_ek⟩ := ekeland_on_isClosed hM_cl hobj_lsc hobj_bdd
    hε_pos (Real.sqrt_pos.mpr hε_pos) hB_box hobj_B_le
  have hC_disj : Disjoint (C_nc : Set X) (N_rho r) := disjoint_left.mpr fun y hyC hyN ↦ by
    obtain ⟨m, hm, hy_ball⟩ := mem_iUnion₂.mp hyN
    have hfin : hausdorffEDist (C_nc : Set X) B ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded C_nc.nonempty hB_ne
        C_nc.isCompact.isBounded hB_comp.isBounded
    have hinf_le : Metric.infDist y B ≤ Real.sqrt ε := by
      have h1 := Metric.infDist_le_hausdorffDist_of_mem hyC hfin
      have h2 : hausdorffDist (C_nc : Set X) B ≤ Real.sqrt ε := by
        simpa [TopologicalSpace.NonemptyCompacts.dist_eq, B_nc] using hC_dist
      exact h1.trans h2
    obtain ⟨b, hbB, hdist_yb⟩ := hB_comp.exists_infDist_eq_dist hB_ne y
    have h2r_le : 2 * r ≤ dist (ι b) (ι m) := by
      by_contra hlt
      exact hbB.2 (mem_biUnion hm (not_le.mp hlt))
    have hι_yb : dist (ι y) (ι b) < r := by
      calc dist (ι y) (ι b) = ‖ι (y - b)‖ := by rw [dist_eq_norm, map_sub]
        _ ≤ ‖ι‖ * ‖y - b‖ := ι.le_opNorm _
        _ ≤ (‖ι‖ + 1) * Real.sqrt ε := by
          refine mul_le_mul (by linarith) ?_ (norm_nonneg _) (by positivity)
          rw [← dist_eq_norm, ← hdist_yb]; exact hinf_le
        _ < r := hε_norm
    have htri : dist (ι b) (ι m) ≤ dist (ι y) (ι b) + dist (ι y) (ι m) := by
      simpa [dist_comm] using dist_triangle_left (ι b) (ι m) (ι y)
    linarith [Set.mem_ofPred_eq.mp hy_ball]
  let C : Set X := C_nc
  have hC_dom : C ⊆ F.domAction := fun y hy ↦ F.mem_domAction_of_action_le (hC_box.1 y hy)
  have hC_act_cont : ContinuousOn F.action C :=
    F.continuousOn_action_of_isCompact C_nc.nonempty C_nc.isCompact ⟨c + ε, hC_box.1⟩
  let S : Set X := {y ∈ C | ((c - ε / 2 : ℝ) : EReal) ≤ F.action y}
  have hS_cl : IsClosed S :=
    hC_act_cont.preimage_isClosed_of_isClosed C_nc.isCompact.isClosed isClosed_Ici
  have hS_comp : IsCompact S := C_nc.isCompact.of_isClosed_subset hS_cl fun _ hy ↦ hy.1
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hxC, hx_eq, _⟩ := hK_attains C_nc hC_box
    refine ⟨x, hxC, ?_⟩
    rw [← F.coe_action_toReal (hC_dom hxC), EReal.coe_le_coe_iff]
    linarith [hobj_ge C_nc hC_box]
  let C_low : Set X := {y ∈ C | F.action y ≤ ((c - ε : ℝ) : EReal)}
  have hLow_cl : IsClosed C_low :=
    hC_act_cont.preimage_isClosed_of_isClosed C_nc.isCompact.isClosed isClosed_Iic
  have hLow_disj : Disjoint S C_low := disjoint_left.mpr fun y hyS hyLow ↦ by
    have hle : ((c - ε / 2 : ℝ) : EReal) ≤ ((c - ε : ℝ) : EReal) := hyS.2.trans hyLow.2
    rw [EReal.coe_le_coe_iff] at hle
    linarith
  have hdesc_S : ∀ y ∈ S, ∃ ξ : X, ξ ≠ y ∧ ξ ∈ F.domPsi ∧
      (clarkeDirDeriv F.phiFun y (ξ - y) : EReal) + F.psi ξ <
        F.psi y + ((-Real.sqrt ε * ‖ξ - y‖ : ℝ) : EReal) := fun y hyS ↦ by
    refine hdesc_pts y ⟨hC_dom hyS.1, disjoint_left.mp hC_disj hyS.1⟩ ?_ (hC_box.1 y hyS.1)
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hyS.2
  obtain ⟨δ, hδ, w, hw_cont, hw_norm, -, hw_desc⟩ := exists_clarke_descent_deformation F
    hC_dom hS_ne hS_comp (fun _ hy ↦ hy.1) hLow_cl hLow_disj isClosed_empty (disjoint_empty _)
    (Real.sqrt_pos.mpr hε_pos) hdesc_S
  let s : ℝ := min δ 1
  have hs_pos : 0 < s := lt_min hδ one_pos
  have hs_le : s ≤ δ := min_le_left _ _
  let D : Set X := (fun x ↦ x + s • w x) '' C
  have hD_fam : D ∈ lsCompactFamily F.domPhi j₁ := by
    have hη_cont : Continuous (fun p : unitInterval × X ↦ p.2 + ((p.1 : ℝ) * s) • w p.2) :=
      continuous_snd.add
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
          (hw_cont.comp continuous_snd))
    simpa [D] using lsCompactFamily_homotopy_stable (hK_fam C_nc hC_box)
      (fun p ↦ p.2 + ((p.1 : ℝ) * s) • w p.2) hη_cont (fun x ↦ by simp)
      (fun t x hx ↦ (hw_desc s ⟨hs_pos, hs_le⟩ x hx).1 t t.2)
  have hD_act_le : ∀ y ∈ D, F.action y ≤ ((c + ε : ℝ) : EReal) := by
    rintro _ ⟨x, hxC, rfl⟩
    exact ((hw_desc s ⟨hs_pos, hs_le⟩ x hxC).2.1).trans (hC_box.1 x hxC)
  let D_nc : NonemptyCompacts X := ⟨⟨D, hD_fam.1⟩, C_nc.nonempty.image _⟩
  have hD_box : D_nc ∈ M_box := ⟨hD_act_le, hD_fam.2.2⟩
  obtain ⟨_, ⟨x₀, hx₀C, rfl⟩, hy₀_eq, _⟩ := hK_attains D_nc hD_box
  have hx₀S : x₀ ∈ S := by
    refine ⟨hx₀C, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hc_le_y : c ≤ (F.action (x₀ + s • w x₀)).toReal :=
      hy₀_eq.symm ▸ hobj_ge D_nc hD_box
    have hy_le_x : F.action (x₀ + s • w x₀) ≤ F.action x₀ :=
      (hw_desc s ⟨hs_pos, hs_le⟩ x₀ hx₀C).2.1
    have hle_lt : (c : EReal) < ((c - ε / 2 : ℝ) : EReal) := by
      refine (EReal.coe_le_coe_iff.mpr hc_le_y).trans_lt ?_
      rw [F.coe_action_toReal (F.mem_domAction_of_action_le
        (hD_act_le _ (mem_image_of_mem _ hx₀C)))]
      exact hy_le_x.trans_lt hlt
    rw [EReal.coe_lt_coe_iff] at hle_lt
    linarith
  have hdrop :
      (F.action (x₀ + s • w x₀)).toReal ≤ (F.action x₀).toReal - s * Real.sqrt ε := by
    have h1 := (hw_desc s ⟨hs_pos, hs_le⟩ x₀ hx₀C).2.2 hx₀S
    have hdom_y := F.mem_domAction_of_action_le (hD_act_le _ (mem_image_of_mem _ hx₀C))
    rw [← F.coe_action_toReal hdom_y, ← F.coe_action_toReal (hC_dom hx₀C), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    linarith
  have hobj_D_lt : obj D_nc ≤ obj C_nc - s * Real.sqrt ε := by
    obtain ⟨z, hzC, hz_eq, hzmax⟩ := hK_attains C_nc hC_box
    linarith [hzmax x₀ hx₀C]
  have hD_ne_C : D_nc ≠ C_nc := fun heq ↦ by
    have : obj D_nc = obj C_nc := congrArg obj heq
    linarith [mul_pos hs_pos (Real.sqrt_pos.mpr hε_pos)]
  have hdist_DC : dist D_nc C_nc ≤ s := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    refine Metric.hausdorffDist_le_of_mem_dist hs_pos.le ?_ ?_
    · rintro _ ⟨x, hxC, rfl⟩
      refine ⟨x, hxC, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact mul_le_of_le_one_right hs_pos.le (hw_norm x)
    · intro x hxC
      refine ⟨x + s • w x, mem_image_of_mem _ hxC, ?_⟩
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs_pos]
      exact mul_le_of_le_one_right hs_pos.le (hw_norm x)
  have hEk := hC_ek D_nc hD_box hD_ne_C
  have hslope : ε / Real.sqrt ε = Real.sqrt ε := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hε_pos).ne', Real.mul_self_sqrt hε_pos.le]
  rw [hslope] at hEk
  nlinarith [Real.sqrt_nonneg ε]

/-- Specialization of `TauCeti.szulkin_minmax_infinite_critical_of_eq` to `Y = X` and
`ι = ContinuousLinearMap.id ℝ X` (standard Palais–Smale condition). -/
theorem szulkin_minmax_infinite_critical_of_eq_id {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (F : SzulkinFunctional X)
    (hconn : IsPathConnected F.domPhi)
    (hPS : ∀ c : ℝ, sInf (range F.action) < (c : EReal) →
      IsWeakPalaisSmaleAt F (ContinuousLinearMap.id ℝ X) c)
    {j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂)
    (hj₂_lt_top : F.minMaxLevel j₂ < ⊤)
    (hj₁_gt_inf : sInf (range F.action) < F.minMaxLevel j₁)
    (heq : F.minMaxLevel j₁ = F.minMaxLevel j₂) :
    ({x : X | IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j₁}).Infinite :=
  szulkin_minmax_infinite_critical_of_eq F (ContinuousLinearMap.id ℝ X) Function.injective_id
    ⟨F.domPhi, F.isOpen_domPhi, rfl⟩ hconn hPS hj₁₂ hj₂_lt_top hj₁_gt_inf heq

/-- **Full Szulkin–Lusternik–Schnirelmann min-max theorem (`thm:minmax`)**: combines `(a1)`
critical-level attainment for all `j ≥ j₀`, `(a2)` infinite critical sets on plateau levels
`c_{j₁} = c_{j₂}`, and infinite total critical points. -/
theorem szulkin_minmax {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : SzulkinFunctional X) (ι : X →L[ℝ] Y) (hι_inj : Function.Injective ι)
    (hopenY : ∃ U : Set Y, IsOpen U ∧ F.domPhi = ι ⁻¹' U)
    (hconn : IsPathConnected F.domPhi)
    (hPS : ∀ c : ℝ, sInf (range F.action) < (c : EReal) → IsWeakPalaisSmaleAt F ι c)
    {j₀ : ℕ} (hlt_top : ∀ j ≥ j₀, F.minMaxLevel j < ⊤)
    (hgt_inf : sInf (range F.action) < F.minMaxLevel j₀) :
    (∀ j ≥ j₀, ∃ x : X, IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j) ∧
    (∀ j₁ j₂ : ℕ, j₀ ≤ j₁ → j₁ < j₂ →
      F.minMaxLevel j₁ = F.minMaxLevel j₂ →
      ({x : X |
        IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j₁}).Infinite) ∧
    ({x : X | IsSzulkinCriticalPoint F x}).Infinite := by
  have ha1 : ∀ j ≥ j₀,
      ∃ x : X, IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j :=
    fun j hj ↦ szulkin_minmax_critical_level F ι hPS (hlt_top j hj)
      (hgt_inf.trans_le (F.minMaxLevel_mono hj))
  have ha2 : ∀ j₁ j₂ : ℕ, j₀ ≤ j₁ → j₁ < j₂ →
      F.minMaxLevel j₁ = F.minMaxLevel j₂ →
      ({x : X |
        IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j₁}).Infinite :=
    fun j₁ j₂ hj₀ hj₁₂ heq ↦ szulkin_minmax_infinite_critical_of_eq F ι hι_inj hopenY
      hconn hPS hj₁₂ (hlt_top j₂ (hj₀.trans hj₁₂.le))
      (hgt_inf.trans_le (F.minMaxLevel_mono hj₀)) heq
  refine ⟨ha1, ha2, ?_⟩
  by_cases hplat : ∃ j₁ j₂ : ℕ,
      j₀ ≤ j₁ ∧ j₁ < j₂ ∧ F.minMaxLevel j₁ = F.minMaxLevel j₂
  · obtain ⟨j₁, j₂, hj₀, hj₁₂, heq⟩ := hplat
    exact (ha2 j₁ j₂ hj₀ hj₁₂ heq).mono (by rintro _ ⟨hc, _⟩; exact hc)
  · push Not at hplat
    choose xcrit hcrit hact using fun j ↦ ha1 (j₀ + j) (Nat.le_add_right j₀ j)
    refine Set.infinite_of_injective_forall_mem (fun j₁ j₂ hjeq ↦ ?_) hcrit
    by_contra hne_j
    rcases Nat.lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact hplat (j₀ + j₁) (j₀ + j₂) (Nat.le_add_right _ _) (by omega)
        (by rw [← hact j₁, ← hact j₂, hjeq])
    · exact hne_j rfl
    · exact hplat (j₀ + j₂) (j₀ + j₁) (Nat.le_add_right _ _) (by omega)
        (by rw [← hact j₁, ← hact j₂, hjeq])

end Multiplicity

end TauCeti
