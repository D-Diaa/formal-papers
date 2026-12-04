module

public import PaperLib.Analysis.HomogeneousGroup.HalfLineHardy
public import PaperLib.Analysis.HomogeneousGroup.PolarDecomposition

/-!
# Two-Weight Integral Hardy Inequality on Homogeneous Groups

This module formalizes the Ruzhansky–Verma two-weight Muckenhoupt–Bradley characterization for
the ball-average Hardy operator on a homogeneous Lie group `G` equipped with a continuous
homogeneous quasi-norm `N` (`1 < p ≤ q < ∞`), reducing the group inequality via Folland–Stein
polar decomposition (`PaperLib.Analysis.HomogeneousGroup.PolarDecomposition`) to the
one-dimensional half-line Muckenhoupt–Bradley theory
(`PaperLib.Analysis.HomogeneousGroup.HalfLineHardy`).

## Main declarations

- `HomogeneousGroup.homogMuckenhouptConst`, `HomogeneousGroup.homogMuckenhouptConst_def`,
  `HomogeneousGroup.homogMuckenhouptConst_eq_iSup_group`: the homogeneous Muckenhoupt–Bradley
  constant $\mathbf{A}_Q(u, v)$ on $(G, N)$.
- `HomogeneousGroup.HoldsTwoWeightHomogHardy`, `HomogeneousGroup.holdsTwoWeightHomogHardy_iff`,
  `HomogeneousGroup.HoldsTwoWeightHomogHardy.nonneg`,
  `HomogeneousGroup.HoldsTwoWeightHomogHardy.mono`,
  `HomogeneousGroup.bestTwoWeightHomogHardyConst`,
  `HomogeneousGroup.bestTwoWeightHomogHardyConst_def`: the two-weight ball Hardy inequality
  predicate and best-constant infimum.
- `HomogeneousGroup.holdsTwoWeightHomogHardy_of_lt_top`,
  `HomogeneousGroup.homogMuckenhouptConst_le_of_holdsTwoWeightHomogHardy`,
  `HomogeneousGroup.exists_holdsTwoWeightHomogHardy_iff`,
  `HomogeneousGroup.bestTwoWeightHomogHardyConst_mem_Icc`: Ruzhansky–Verma necessity,
  sufficiency, characterization (`1 < p ≤ q < ∞`), and best-constant enclosure.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

section Definitions

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- The **homogeneous Muckenhoupt–Bradley constant** $\mathbf{A}_Q(u, v)$ of two Borel weights
`u, v : G → ℝ≥0∞` on a homogeneous group `(G, N)`:
$$\mathbf{A}_Q(u, v) := \sup_{r > 0}
  \Bigl(\int_{G \setminus B_N(1, r)} u(y)\,d\mu(y)\Bigr)^{1/q}
  \Bigl(\int_{B_N(1, r)} v(y)^{1/(1-p)}\,d\mu(y)\Bigr)^{(p-1)/p}.$$ -/
noncomputable def homogMuckenhouptConst (N : G → ℝ) (p q : ℝ) (u v : G → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r),
    (∫⁻ y in (quasiBall N 1 r)ᶜ, u y ∂haarMeasure G) ^ (1 / q) *
      (∫⁻ y in quasiBall N 1 r, (v y) ^ (1 / (1 - p)) ∂haarMeasure G) ^ ((p - 1) / p)

theorem homogMuckenhouptConst_def (N : G → ℝ) (p q : ℝ) (u v : G → ℝ≥0∞) :
    homogMuckenhouptConst N p q u v =
      ⨆ (r : ℝ) (_ : 0 < r),
        (∫⁻ y in (quasiBall N 1 r)ᶜ, u y ∂haarMeasure G) ^ (1 / q) *
          (∫⁻ y in quasiBall N 1 r, (v y) ^ (1 / (1 - p)) ∂haarMeasure G) ^ ((p - 1) / p) :=
  rfl

/-- Predicate asserting that the two-weight ball Hardy inequality holds on `(G, N)` with constant
`C ≥ 0`:
$$\Bigl(\int_G \Bigl(\int_{B_N(1, N(x))} f(y)\,d\mu(y)\Bigr)^q u(x)\,d\mu(x)\Bigr)^{1/q}
  \le C \Bigl(\int_G f(x)^p v(x)\,d\mu(x)\Bigr)^{1/p}$$
for every Borel measurable `f : G → ℝ≥0∞`. -/
def HoldsTwoWeightHomogHardy (N : G → ℝ) (p q : ℝ) (u v : G → ℝ≥0∞) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {f : G → ℝ≥0∞}, Measurable f →
    (∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), f y ∂haarMeasure G) ^ q * u x ∂haarMeasure G) ^
      (1 / q) ≤
      ENNReal.ofReal C * (∫⁻ x : G, (f x) ^ p * v x ∂haarMeasure G) ^ (1 / p)

@[simp]
theorem holdsTwoWeightHomogHardy_iff {N : G → ℝ} {p q : ℝ} {u v : G → ℝ≥0∞} {C : ℝ} :
    HoldsTwoWeightHomogHardy N p q u v C ↔
      0 ≤ C ∧ ∀ {f : G → ℝ≥0∞}, Measurable f →
        (∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), f y ∂haarMeasure G) ^ q * u x ∂haarMeasure G) ^
          (1 / q) ≤
          ENNReal.ofReal C * (∫⁻ x : G, (f x) ^ p * v x ∂haarMeasure G) ^ (1 / p) :=
  Iff.rfl

theorem HoldsTwoWeightHomogHardy.nonneg {N : G → ℝ} {p q : ℝ} {u v : G → ℝ≥0∞} {C : ℝ}
    (h : HoldsTwoWeightHomogHardy N p q u v C) : 0 ≤ C :=
  h.1

theorem HoldsTwoWeightHomogHardy.mono {N : G → ℝ} {p q : ℝ} {u v : G → ℝ≥0∞} {C₁ C₂ : ℝ}
    (h : HoldsTwoWeightHomogHardy N p q u v C₁) (hC : C₁ ≤ C₂) :
    HoldsTwoWeightHomogHardy N p q u v C₂ :=
  ⟨h.1.trans hC, fun hf ↦ (h.2 hf).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)⟩

/-- The optimal (smallest) nonnegative constant `C` for which the two-weight ball Hardy inequality
holds on `(G, N)`. -/
noncomputable def bestTwoWeightHomogHardyConst (N : G → ℝ) (p q : ℝ) (u v : G → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | HoldsTwoWeightHomogHardy N p q u v C}

theorem bestTwoWeightHomogHardyConst_def (N : G → ℝ) (p q : ℝ) (u v : G → ℝ≥0∞) :
    bestTwoWeightHomogHardyConst N p q u v =
      sInf {C : ℝ | HoldsTwoWeightHomogHardy N p q u v C} :=
  rfl

end Definitions

section PolarReduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] [Nontrivial G]
  (N : G → ℝ) [hN : IsQuasiNorm N]

omit [Nontrivial G] in
private lemma measurable_dilation_prod :
    Measurable (fun p : ℝ × G ↦ dilation p.1 p.2) := by
  simp_rw [dilation_def]
  refine coords.symm.continuous.measurable.comp (Measurable.of_eval fun i ↦ ?_)
  exact (measurable_fst.pow_const _).mul
    ((continuous_apply i).measurable.comp (coords.continuous.measurable.comp measurable_snd))

/-- Equivalence of `homogMuckenhouptConst` with the group supremum $\sup_{x \in G}$ used in
homogeneous-group literature. -/
theorem homogMuckenhouptConst_eq_iSup_group {p q : ℝ} (hp : 1 < p) (u v : G → ℝ≥0∞) :
    homogMuckenhouptConst N p q u v =
      ⨆ x : G,
        (∫⁻ y in (quasiBall N 1 (N x))ᶜ, u y ∂haarMeasure G) ^ (1 / q) *
          (∫⁻ y in quasiBall N 1 (N x), (v y) ^ (1 / (1 - p)) ∂haarMeasure G) ^ ((p - 1) / p) := by
  apply le_antisymm
  · refine iSup₂_le fun r hr ↦ ?_
    obtain ⟨ω, hω⟩ := unitSphere_nonempty N
    refine le_iSup_of_le (dilation r ω) ?_
    have hNrw : N (dilation r ω) = r := by
      rw [hN.norm_dilation hr, mem_unitSphere_iff.mp hω, mul_one]
    rw [hNrw]
  · refine iSup_le fun x ↦ ?_
    by_cases hx1 : x = 1
    · subst hx1
      have hempty : quasiBall N 1 (N (1 : G)) = ∅ := by
        ext y; simp [IsQuasiNorm.norm_one, hN.nonneg y]
      have hexp : 0 < (p - 1) / p := div_pos (by linarith) (by linarith)
      simp [hempty, ENNReal.zero_rpow_of_pos hexp]
    · exact le_iSup₂_of_le (N x) (hN.pos_of_ne_one hx1) le_rfl

private lemma lintegral_quasiBall_one_eq_polar {h : G → ℝ≥0∞} (hh : Measurable h)
    {r : ℝ} (_hr : 0 < r) :
    ∫⁻ y in quasiBall N 1 r, h y ∂haarMeasure G =
      ∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ (homDim G - 1)) *
          ∫⁻ ω in unitSphere N, h (dilation s ω) ∂unitSphereMeasure N := by
  rw [← lintegral_indicator (measurableSet_quasiBall N 1 r) h,
    lintegral_eq_polar N (hh.indicator (measurableSet_quasiBall N 1 r))]
  have hinner : EqOn
      (fun s : ℝ ↦ ENNReal.ofReal (s ^ (homDim G - 1)) *
        ∫⁻ ω in unitSphere N, (quasiBall N 1 r).indicator h (dilation s ω) ∂unitSphereMeasure N)
      ((Ioo (0 : ℝ) r).indicator fun s : ℝ ↦ ENNReal.ofReal (s ^ (homDim G - 1)) *
        ∫⁻ ω in unitSphere N, h (dilation s ω) ∂unitSphereMeasure N)
      (Ioi (0 : ℝ)) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    by_cases hsr : s < r
    · rw [indicator_of_mem (show s ∈ Ioo 0 r from ⟨hs0, hsr⟩)]
      dsimp only
      congr 1
      refine setLIntegral_congr_fun (measurableSet_unitSphere N) fun ω hω ↦ ?_
      rw [indicator_of_mem]
      rw [mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation hs0, mem_unitSphere_iff.mp hω,
        mul_one]
      exact hsr
    · rw [indicator_of_notMem (show s ∉ Ioo 0 r from fun h ↦ hsr h.2)]
      dsimp only
      have hzero : ∫⁻ ω in unitSphere N,
          (quasiBall N 1 r).indicator h (dilation s ω) ∂unitSphereMeasure N = 0 := by
        refine setLIntegral_eq_zero (measurableSet_unitSphere N) fun ω hω ↦ ?_
        rw [indicator_of_notMem]
        · rfl
        · rw [mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation hs0, mem_unitSphere_iff.mp hω,
            mul_one]
          exact hsr
      rw [hzero, mul_zero]
  have hinter0r : Ioo (0 : ℝ) r ∩ Ioi 0 = Ioo 0 r := inter_eq_left.mpr fun _ hx ↦ hx.1
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, hinter0r]

private lemma lintegral_compl_quasiBall_one_eq_polar {h : G → ℝ≥0∞} (hh : Measurable h)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in (quasiBall N 1 r)ᶜ, h y ∂haarMeasure G =
      ∫⁻ s in Ioi r,
        ENNReal.ofReal (s ^ (homDim G - 1)) *
          ∫⁻ ω in unitSphere N, h (dilation s ω) ∂unitSphereMeasure N := by
  rw [← lintegral_indicator (measurableSet_quasiBall N 1 r).compl h,
    lintegral_eq_polar N (hh.indicator (measurableSet_quasiBall N 1 r).compl)]
  have hinner : EqOn
      (fun s : ℝ ↦ ENNReal.ofReal (s ^ (homDim G - 1)) *
        ∫⁻ ω in unitSphere N, (quasiBall N 1 r)ᶜ.indicator h (dilation s ω) ∂unitSphereMeasure N)
      ((Ici r).indicator fun s : ℝ ↦ ENNReal.ofReal (s ^ (homDim G - 1)) *
        ∫⁻ ω in unitSphere N, h (dilation s ω) ∂unitSphereMeasure N)
      (Ioi (0 : ℝ)) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    by_cases hrs : r ≤ s
    · rw [indicator_of_mem (show s ∈ Ici r from hrs)]
      dsimp only
      congr 1
      refine setLIntegral_congr_fun (measurableSet_unitSphere N) fun ω hω ↦ ?_
      rw [indicator_of_mem]
      rw [mem_compl_iff, mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation hs0,
        mem_unitSphere_iff.mp hω, mul_one, not_lt]
      exact hrs
    · rw [indicator_of_notMem (show s ∉ Ici r from hrs)]
      dsimp only
      have hzero : ∫⁻ ω in unitSphere N,
          (quasiBall N 1 r)ᶜ.indicator h (dilation s ω) ∂unitSphereMeasure N = 0 := by
        refine setLIntegral_eq_zero (measurableSet_unitSphere N) fun ω hω ↦ ?_
        rw [indicator_of_notMem]
        · rfl
        · rw [mem_compl_iff, mem_quasiBall_iff, inv_one, one_mul, hN.norm_dilation hs0,
            mem_unitSphere_iff.mp hω, mul_one, not_lt]
          exact hrs
      rw [hzero, mul_zero]
  have hinter_ir : Ici r ∩ Ioi (0 : ℝ) = Ici r := inter_eq_left.mpr fun _ hx ↦ hr.trans_le hx
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hinter_ir,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

private noncomputable def radialWeightU (u : G → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (homDim G - 1)) *
    ∫⁻ ω in unitSphere N, u (dilation s ω) ∂unitSphereMeasure N

omit [Nontrivial G] in
private lemma measurable_radialWeightU {u : G → ℝ≥0∞} (hu : Measurable u) :
    Measurable (radialWeightU N u) :=
  ((measurable_id.pow_const _).ennreal_ofReal).mul
    ((hu.comp (measurable_dilation_prod (G := G))).lintegral_prod_right')

private noncomputable def radialWeightV (p : ℝ) (v : G → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) *
    (∫⁻ ω in unitSphere N, (v (dilation s ω)) ^ (1 / (1 - p)) ∂unitSphereMeasure N) ^ (1 - p)

omit [Nontrivial G] in
private lemma measurable_radialWeightV (p : ℝ) {v : G → ℝ≥0∞} (hv : Measurable v) :
    Measurable (radialWeightV N p v) :=
  (((measurable_id.pow_const _).ennreal_ofReal).pow_const _).mul
    (((hv.pow_const _).comp (measurable_dilation_prod (G := G))).lintegral_prod_right'.pow_const _)

omit [Nontrivial G] hN in
private lemma radialWeightV_rpow_inv {p : ℝ} (hp : 1 < p) (v : G → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    (radialWeightV N p v s) ^ (1 / (1 - p)) =
      ENNReal.ofReal (s ^ (homDim G - 1)) *
        ∫⁻ ω in unitSphere N, (v (dilation s ω)) ^ (1 / (1 - p)) ∂unitSphereMeasure N := by
  have h1p : 1 - p ≠ 0 := by linarith
  have h1p_pos : 0 < p - 1 := by linarith
  have ha_pos : ENNReal.ofReal (s ^ (homDim G - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne'
  have ha_top : ENNReal.ofReal (s ^ (homDim G - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  let B := ∫⁻ ω in unitSphere N, (v (dilation s ω)) ^ (1 / (1 - p)) ∂unitSphereMeasure N
  have hB_pow : (B ^ (1 - p)) ^ (1 / (1 - p)) = B := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel h1p, ENNReal.rpow_one]
  dsimp only [radialWeightV]
  change ((ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) * B ^ (1 - p)) ^ (1 / (1 - p)) =
    ENNReal.ofReal (s ^ (homDim G - 1)) * B
  by_cases hB0 : B = 0
  · have hB_top : B ^ (1 - p) = ⊤ := by
      rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg, hB0,
        ENNReal.zero_rpow_of_pos h1p_pos, ENNReal.inv_zero]
    have ha_pow_pos : (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) ≠ 0 := by
      rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg]
      exact (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg h1p_pos.le ha_top)).ne'
    have hneg : 1 / (1 - p) < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
    rw [hB_top, hB0, mul_zero, ENNReal.mul_top ha_pow_pos, ENNReal.top_rpow_of_neg hneg]
  · by_cases hBtop : B = ⊤
    · have hB_zero : B ^ (1 - p) = 0 := by
        rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg, hBtop,
          ENNReal.top_rpow_of_pos h1p_pos, ENNReal.inv_top]
      have hneg : 1 / (1 - p) < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
      rw [hB_zero, hBtop, mul_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.mul_top ha_pos]
    · have hB_pow_top : B ^ (1 - p) ≠ ⊤ := by
        rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne'
      have ha_pow_top : (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) ≠ ⊤ := by
        rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha_pos) ha_top).ne'
      rw [ENNReal.mul_rpow_of_ne_top ha_pow_top hB_pow_top,
        ← ENNReal.rpow_mul, mul_one_div_cancel h1p, ENNReal.rpow_one, hB_pow]

private lemma homogMuckenhouptConst_eq_1D {p q : ℝ} (hp : 1 < p)
    {u v : G → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    homogMuckenhouptConst N p q u v =
      muckenhouptConst1D (radialWeightU N u) (radialWeightV N p v) p q := by
  rw [homogMuckenhouptConst_def, muckenhouptConst1D_def]
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  rw [lintegral_compl_quasiBall_one_eq_polar N hu hr,
    lintegral_quasiBall_one_eq_polar N (hv.pow_const _) hr]
  congr 2
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  exact (radialWeightV_rpow_inv N hp v (mem_Ioo.mp hs).1).symm

private lemma radialWeightV_add_eps_ae {p : ℝ} (hp : 1 < p) {v : G → ℝ≥0∞} (hv : Measurable v)
    (hv_ae : ∀ᵐ x ∂haarMeasure G, 0 < v x ∧ v x < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      0 < radialWeightV N p (fun y ↦ v y + ENNReal.ofReal ε) s ∧
        radialWeightV N p (fun y ↦ v y + ENNReal.ofReal ε) s ≠ ⊤ := by
  have h1p_pos : 0 < p - 1 := by linarith
  have h1p_div : 1 / (1 - p) = -(1 / (p - 1)) := by
    rw [one_div, one_div, ← inv_neg]; congr 1; ring
  have hsph_pos : 0 < unitSphereMeasure N (unitSphere N) := unitSphereMeasure_pos N
  have hsph_top : unitSphereMeasure N (unitSphere N) ≠ ⊤ :=
    measure_ne_top (unitSphereMeasure N) (unitSphere N)
  have hv_rad_ae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ᵐ ω ∂((unitSphereMeasure N).restrict (unitSphere N)), v (dilation s ω) < ⊤ := by
    let E : Set G := {x : G | v x = ⊤}
    have hE_meas : MeasurableSet E := measurableSet_eq_fun hv measurable_const
    have hE_null : haarMeasure G E = 0 := by
      rw [ae_iff] at hv_ae
      refine measure_mono_null (fun x hx ↦ ?_) hv_ae
      simp only [E, mem_ofPred_eq] at hx
      simp [hx]
    have hpol0 : ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (homDim G - 1)) *
          ∫⁻ ω in unitSphere N, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (dilation s ω)
            ∂unitSphereMeasure N = 0 := by
      rw [← lintegral_eq_polar N (measurable_const.indicator hE_meas),
        lintegral_indicator hE_meas, setLIntegral_one, hE_null]
    have hae0 := (lintegral_eq_zero_iff' ((measurable_id.pow_const _).ennreal_ofReal.mul
      (((measurable_const.indicator hE_meas).comp
        (measurable_dilation_prod (G := G))).lintegral_prod_right')).aemeasurable).mp hpol0
    filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi] with s hs0 hs
    have hs_pos : 0 < s := mem_Ioi.mp hs
    have ha_ne : ENNReal.ofReal (s ^ (homDim G - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs_pos _)).ne'
    have hsph0 : ∫⁻ ω in unitSphere N, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (dilation s ω)
        ∂unitSphereMeasure N = 0 :=
      (mul_eq_zero.mp hs0).resolve_left ha_ne
    have hcomp_ind : (fun ω : G ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (dilation s ω)) =
        (dilation s ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω; simp [Set.indicator]
    rw [hcomp_ind, lintegral_indicator ((continuous_dilation s).measurable hE_meas),
      setLIntegral_one] at hsph0
    rw [ae_iff]; simpa [E] using hsph0
  filter_upwards [hv_rad_ae, ae_restrict_mem measurableSet_Ioi] with s hs_lt hs
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have ha_pos : 0 < ENNReal.ofReal (s ^ (homDim G - 1)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs_pos _)
  have ha_top : ENNReal.ofReal (s ^ (homDim G - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  let I : ℝ≥0∞ :=
    ∫⁻ ω in unitSphere N,
      (v (dilation s ω) + ENNReal.ofReal ε) ^ (1 / (1 - p)) ∂unitSphereMeasure N
  have hI_pos : 0 < I := by
    by_contra hI0
    push Not at hI0
    have hae_zero : ∀ᵐ ω ∂((unitSphereMeasure N).restrict (unitSphere N)),
        (v (dilation s ω) + ENNReal.ofReal ε) ^ (1 / (1 - p)) = 0 := by
      refine (lintegral_eq_zero_iff' ?_).mp (nonpos_iff_eq_zero.mp hI0)
      exact (((hv.add measurable_const).pow_const _).comp
        (continuous_dilation s).measurable).aemeasurable
    have hempty : ∀ᵐ ω ∂((unitSphereMeasure N).restrict (unitSphere N)), False := by
      filter_upwards [hs_lt, hae_zero] with ω hlt h0
      have hfin : v (dilation s ω) + ENNReal.ofReal ε ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hlt.ne, ENNReal.ofReal_ne_top⟩
      have hpos : 0 < (v (dilation s ω) + ENNReal.ofReal ε) ^ (1 / (1 - p)) := by
        rw [h1p_div, ENNReal.rpow_neg]
        exact ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
      exact hpos.ne' h0
    have hzero_sph : unitSphereMeasure N (unitSphere N) = 0 := by
      simpa using ae_iff.mp hempty
    exact hsph_pos.ne' hzero_sph
  have hI_top : I < ⊤ := by
    have hle : I ≤ (ENNReal.ofReal ε) ^ (1 / (1 - p)) * unitSphereMeasure N (unitSphere N) := by
      calc I
        _ ≤ ∫⁻ _ in unitSphere N, (ENNReal.ofReal ε) ^ (1 / (1 - p)) ∂unitSphereMeasure N := by
            refine setLIntegral_mono' (measurableSet_unitSphere N) fun ω _ ↦ ?_
            rw [h1p_div, ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow le_add_self (by positivity))
        _ = (ENNReal.ofReal ε) ^ (1 / (1 - p)) * unitSphereMeasure N (unitSphere N) := by
            rw [setLIntegral_const]
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hsph_top.lt_top)
    rw [ENNReal.ofReal_rpow_of_pos hε]
    exact ENNReal.ofReal_lt_top
  dsimp only [radialWeightV]
  have h1p_eq : 1 - p = -(p - 1) := by ring
  change 0 < (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) * I ^ (1 - p) ∧
    (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) * I ^ (1 - p) ≠ ⊤
  rw [h1p_eq]
  refine ⟨ENNReal.mul_pos ?_ ?_, ENNReal.mul_ne_top ?_ ?_⟩
  · rw [ENNReal.rpow_neg]
    exact (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg h1p_pos.le ha_top)).ne'
  · rw [ENNReal.rpow_neg]
    exact (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg h1p_pos.le hI_top.ne)).ne'
  · rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos ha_pos ha_top).ne'
  · rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hI_pos hI_top.ne).ne'

private lemma holdsTwoWeightHomogHardy_add_eps {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {u v : G → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hv_ae : ∀ᵐ x ∂haarMeasure G, 0 < v x ∧ v x < ⊤)
    (hA : homogMuckenhouptConst N p q u v < ⊤) {ε : ℝ} (hε : 0 < ε) :
    HoldsTwoWeightHomogHardy N p q u (fun y ↦ v y + ENNReal.ofReal ε)
      ((homogMuckenhouptConst N p q u v).toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)) := by
  have hq : 0 < q := lt_of_lt_of_le (by linarith) hpq
  have hp0 : 0 < p := by linarith
  have h1p_pos : 0 < p - 1 := by linarith
  have h1p_div : 1 / (1 - p) = -(1 / (p - 1)) := by
    rw [one_div, one_div, ← inv_neg]; congr 1; ring
  let vε : G → ℝ≥0∞ := fun y ↦ v y + ENNReal.ofReal ε
  have hvε_meas : Measurable vε := hv.add measurable_const
  have hAε_le : homogMuckenhouptConst N p q u vε ≤ homogMuckenhouptConst N p q u v := by
    refine iSup₂_le fun r hr ↦ ?_
    refine le_iSup₂_of_le r hr ?_
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (setLIntegral_mono (hv.pow_const _) fun y _ ↦ ?_) (by positivity))
    rw [h1p_div, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow le_self_add (by positivity))
  have hAε_top : muckenhouptConst1D (radialWeightU N u) (radialWeightV N p vε) p q < ⊤ := by
    rw [← homogMuckenhouptConst_eq_1D N hp hu hvε_meas]
    exact lt_of_le_of_lt hAε_le hA
  have h1D := holdsTwoWeightHardy1D_of_lt_top hp hpq (measurable_radialWeightU N hu)
    (measurable_radialWeightV N p hvε_meas) (radialWeightV_add_eps_ae N hp hv hv_ae hε) hAε_top
  let C : ℝ :=
    (homogMuckenhouptConst N p q u v).toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)
  have hCε_le :
      (muckenhouptConst1D (radialWeightU N u) (radialWeightV N p vε) p q).toReal *
        (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q) ≤ C := by
    rw [← homogMuckenhouptConst_eq_1D N hp hu hvε_meas]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono hA.ne hAε_le) (by positivity)) (by positivity)
  have h1D' := h1D.mono hCε_le
  refine ⟨h1D'.nonneg, fun {f} hf ↦ ?_⟩
  let g : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (s ^ (homDim G - 1)) *
      ∫⁻ ω in unitSphere N, f (dilation s ω) ∂unitSphereMeasure N
  have hg_meas : Measurable g :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul
      ((hf.comp (measurable_dilation_prod (G := G))).lintegral_prod_right')
  have hball_eq : ∀ x : G,
      ∫⁻ y in quasiBall N 1 (N x), f y ∂haarMeasure G = ∫⁻ s in Ioo (0 : ℝ) (N x), g s := by
    intro x
    by_cases hx1 : x = 1
    · subst hx1
      have hempty1 : quasiBall N 1 (N (1 : G)) = ∅ := by
        ext y; simp [IsQuasiNorm.norm_one, not_lt.mpr (hN.nonneg _)]
      have hempty2 : Ioo (0 : ℝ) (N (1 : G)) = ∅ := by
        simp [IsQuasiNorm.norm_one]
      rw [hempty1, hempty2, setLIntegral_measure_zero _ _ measure_empty,
        setLIntegral_measure_zero _ _ measure_empty]
    · exact lintegral_quasiBall_one_eq_polar N hf (hN.pos_of_ne_one hx1)
  have hlhs_eq :
      ∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), f y ∂haarMeasure G) ^ q * u x ∂haarMeasure G =
        ∫⁻ r in Ioi (0 : ℝ), (∫⁻ s in Ioo (0 : ℝ) r, g s) ^ q * radialWeightU N u r := by
    have hmeas_lhs : Measurable
        (fun x : G ↦ (∫⁻ y in quasiBall N 1 (N x), f y ∂haarMeasure G) ^ q * u x) := by
      simp_rw [hball_eq]
      have hmon : Monotone (fun r : ℝ ↦ ∫⁻ s in Ioo (0 : ℝ) r, g s) :=
        fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab)
      exact ((hmon.measurable.comp hN.measurable).pow_const q).mul hu
    rw [lintegral_eq_polar N hmeas_lhs]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    dsimp only [radialWeightU]
    rw [mul_left_comm ((∫⁻ s in Ioo (0 : ℝ) r, g s) ^ q)]
    congr 1
    have hinner : EqOn
        (fun ω : G ↦ (∫⁻ y in quasiBall N 1 (N (dilation r ω)), f y ∂haarMeasure G) ^ q *
          u (dilation r ω))
        (fun ω : G ↦ (∫⁻ s in Ioo (0 : ℝ) r, g s) ^ q * u (dilation r ω))
        (unitSphere N) := by
      intro ω hω
      have hNrw : N (dilation r ω) = r := by
        rw [hN.norm_dilation hr0, mem_unitSphere_iff.mp hω, mul_one]
      dsimp only
      rw [hball_eq, hNrw]
    have hconst_mul :
        ∫⁻ ω in unitSphere N, (∫⁻ s in Ioo (0 : ℝ) r, g s) ^ q * u (dilation r ω)
          ∂unitSphereMeasure N =
          (∫⁻ s in Ioo (0 : ℝ) r, g s) ^ q *
            ∫⁻ ω in unitSphere N, u (dilation r ω) ∂unitSphereMeasure N :=
      lintegral_const_mul ((∫⁻ s in Ioo (0 : ℝ) r, g s) ^ q)
        (hu.comp (continuous_dilation r).measurable)
    rw [setLIntegral_congr_fun (measurableSet_unitSphere N) hinner, hconst_mul]
  have hp_conj : Real.HolderConjugate p (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    field_simp
    ring
  have hrhs_le :
      ∫⁻ s in Ioi (0 : ℝ), (g s) ^ p * radialWeightV N p vε s ≤
        ∫⁻ x : G, (f x) ^ p * vε x ∂haarMeasure G := by
    have hpol_rhs := lintegral_eq_polar N (f := fun x ↦ (f x) ^ p * vε x)
      ((hf.pow_const p).mul hvε_meas)
    rw [hpol_rhs]
    refine setLIntegral_mono_ae
      (measurable_radialWeightU N ((hf.pow_const p).mul hvε_meas)).aemeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mp ?_)
    filter_upwards [radialWeightV_add_eps_ae N hp hv hv_ae hε,
      ae_restrict_mem measurableSet_Ioi] with s hs_rad hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have ha_pos : 0 < ENNReal.ofReal (s ^ (homDim G - 1)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs0 _)
    have ha_top : ENNReal.ofReal (s ^ (homDim G - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    let μS : Measure G := (unitSphereMeasure N).restrict (unitSphere N)
    let A₁ := ∫⁻ ω in unitSphere N, (f (dilation s ω)) ^ p * vε (dilation s ω) ∂unitSphereMeasure N
    let B₁ := ∫⁻ ω in unitSphere N, (vε (dilation s ω)) ^ (1 / (1 - p)) ∂unitSphereMeasure N
    have hB₁_ne0 : B₁ ≠ 0 := by
      intro hB0
      have hrad_top : radialWeightV N p vε s = ⊤ := by
        dsimp only [radialWeightV]
        change (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) * B₁ ^ (1 - p) = ⊤
        have ha_pow_pos : (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) ≠ 0 := by
          rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg]
          exact (ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg h1p_pos.le ha_top)).ne'
        rw [hB0, show 1 - p = -(p - 1) by ring]
        conv_lhs => rhs; rw [ENNReal.rpow_neg]
        rw [ENNReal.zero_rpow_of_pos h1p_pos, ENNReal.inv_zero,
          ← show 1 - p = -(p - 1) by ring, ENNReal.mul_top ha_pow_pos]
      exact hs_rad.2 hrad_top
    have hB₁_top : B₁ ≠ ⊤ := by
      have hle : B₁ ≤ (ENNReal.ofReal ε) ^ (1 / (1 - p)) * unitSphereMeasure N (unitSphere N) := by
        calc B₁
          _ ≤ ∫⁻ _ in unitSphere N, (ENNReal.ofReal ε) ^ (1 / (1 - p)) ∂unitSphereMeasure N := by
              refine setLIntegral_mono' (measurableSet_unitSphere N) fun ω _ ↦ ?_
              rw [h1p_div, ENNReal.rpow_neg, ENNReal.rpow_neg]
              exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow le_add_self (by positivity))
          _ = (ENNReal.ofReal ε) ^ (1 / (1 - p)) * unitSphereMeasure N (unitSphere N) := by
              rw [setLIntegral_const]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_
        (measure_ne_top (unitSphereMeasure N) (unitSphere N))) hle
      rw [ENNReal.ofReal_rpow_of_pos hε]; exact ENNReal.ofReal_ne_top
    have hholder :
        ∫⁻ ω in unitSphere N, f (dilation s ω) ∂unitSphereMeasure N ≤
          A₁ ^ (1 / p) * B₁ ^ ((p - 1) / p) := by
      by_cases hA₁ : A₁ = ⊤
      · have hBpow_ne0 : B₁ ^ ((p - 1) / p) ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB₁_ne0) hB₁_top).ne'
        rw [hA₁, ENNReal.top_rpow_of_pos (by positivity), ENNReal.top_mul hBpow_ne0]
        exact le_top
      · let F₁ : G → ℝ≥0∞ := fun ω ↦ f (dilation s ω) * (vε (dilation s ω)) ^ (1 / p)
        let F₂ : G → ℝ≥0∞ := fun ω ↦ (vε (dilation s ω)) ^ (-1 / p)
        have hF₁_meas : AEMeasurable F₁ μS :=
          ((hf.comp (continuous_dilation s).measurable).mul
            ((hvε_meas.pow_const _).comp (continuous_dilation s).measurable)).aemeasurable
        have hF₂_meas : AEMeasurable F₂ μS :=
          ((hvε_meas.pow_const _).comp (continuous_dilation s).measurable).aemeasurable
        have hae_fin : ∀ᵐ ω ∂μS, (f (dilation s ω)) ^ p * vε (dilation s ω) < ⊤ :=
          ae_lt_top (((hf.pow_const p).mul hvε_meas).comp (continuous_dilation s).measurable) hA₁
        have hprod_ae : (fun ω ↦ f (dilation s ω)) =ᵐ[μS] fun ω ↦ F₁ ω * F₂ ω := by
          filter_upwards [hae_fin] with ω hfin_prod
          dsimp only [F₁, F₂]
          have hne0 : vε (dilation s ω) ≠ 0 := by
            dsimp only [vε]
            exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) le_add_self).ne'
          by_cases hf0 : f (dilation s ω) = 0
          · simp [hf0]
          · have hfp_pos : 0 < (f (dilation s ω)) ^ p :=
              ENNReal.rpow_pos (pos_iff_ne_zero.mpr hf0) (by
                intro hftop
                rw [hftop, ENNReal.top_rpow_of_pos hp0, ENNReal.top_mul hne0] at hfin_prod
                exact lt_irrefl ⊤ hfin_prod)
            have hv_ne_top : vε (dilation s ω) ≠ ⊤ := by
              intro hvtop
              rw [hvtop, ENNReal.mul_top hfp_pos.ne'] at hfin_prod
              exact lt_irrefl ⊤ hfin_prod
            rw [mul_assoc, ← ENNReal.rpow_add _ _ hne0 hv_ne_top,
              show 1 / p + -1 / p = 0 by ring, ENNReal.rpow_zero, mul_one]
        calc ∫⁻ ω in unitSphere N, f (dilation s ω) ∂unitSphereMeasure N
          _ = ∫⁻ ω, F₁ ω * F₂ ω ∂μS := lintegral_congr_ae hprod_ae
          _ ≤ (∫⁻ ω, (F₁ ω) ^ p ∂μS) ^ (1 / p) * (∫⁻ ω, (F₂ ω) ^ (p / (p - 1)) ∂μS) ^
                (1 / (p / (p - 1))) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq μS hp_conj hF₁_meas hF₂_meas
          _ = A₁ ^ (1 / p) * B₁ ^ ((p - 1) / p) := by
              have h1_eq : (fun ω ↦ (F₁ ω) ^ p) =
                  fun ω ↦ (f (dilation s ω)) ^ p * vε (dilation s ω) := by
                ext ω; dsimp only [F₁]
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
                  one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
              have h2_eq : (fun ω ↦ (F₂ ω) ^ (p / (p - 1))) =
                  fun ω ↦ (vε (dilation s ω)) ^ (1 / (1 - p)) := by
                ext ω; dsimp only [F₂]
                rw [← ENNReal.rpow_mul]
                congr 1
                rw [neg_div, neg_mul, div_mul_div_cancel₀ hp0.ne', ← h1p_div]
              have hexp_eq : 1 / (p / (p - 1)) = (p - 1) / p := by field_simp
              dsimp only [A₁, B₁]
              rw [h1_eq, h2_eq, hexp_eq]
    calc (g s) ^ p * radialWeightV N p vε s
      _ = (ENNReal.ofReal (s ^ (homDim G - 1))) ^ p *
            (∫⁻ ω in unitSphere N, f (dilation s ω) ∂unitSphereMeasure N) ^ p *
            ((ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) * B₁ ^ (1 - p)) := by
          dsimp only [g, radialWeightV, B₁]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      _ ≤ (ENNReal.ofReal (s ^ (homDim G - 1))) ^ p *
            (A₁ ^ (1 / p) * B₁ ^ ((p - 1) / p)) ^ p *
            ((ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p) * B₁ ^ (1 - p)) := by
          gcongr
      _ = ((ENNReal.ofReal (s ^ (homDim G - 1))) ^ p *
            (ENNReal.ofReal (s ^ (homDim G - 1))) ^ (1 - p)) *
            (A₁ ^ (1 / p)) ^ p *
            ((B₁ ^ ((p - 1) / p)) ^ p * B₁ ^ (1 - p)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ring
      _ = ENNReal.ofReal (s ^ (homDim G - 1)) * A₁ * 1 := by
          congr 1
          · congr 1
            · rw [← ENNReal.rpow_add _ _ ha_pos.ne' ha_top, add_sub_cancel, ENNReal.rpow_one]
            · rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
          · rw [← ENNReal.rpow_mul,
              ← ENNReal.rpow_add _ _ hB₁_ne0 hB₁_top,
              show (p - 1) / p * p + (1 - p) = 0 by field_simp; ring, ENNReal.rpow_zero]
      _ = ENNReal.ofReal (s ^ (homDim G - 1)) * A₁ := mul_one _
  rw [hlhs_eq]
  exact (h1D'.2 hg_meas).trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hrhs_le (by positivity)))

/-- **Ruzhansky–Verma sufficiency (`1 < p ≤ q < ∞`)**: if $\mathbf{A}_Q(u, v) < \infty$, then the
two-weight ball Hardy inequality holds on `(G, N)` with constant
$C = \mathbf{A}_Q(u, v)\bigl(\frac{p}{p-1}\bigr)^{(p-1)/p} p^{1/q}$. -/
theorem holdsTwoWeightHomogHardy_of_lt_top {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {u v : G → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hv_ae : ∀ᵐ x ∂haarMeasure G, 0 < v x ∧ v x < ⊤)
    (hA : homogMuckenhouptConst N p q u v < ⊤) :
    HoldsTwoWeightHomogHardy N p q u v
      ((homogMuckenhouptConst N p q u v).toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)) := by
  have hq : 0 < q := lt_of_lt_of_le (by linarith) hpq
  have hp0 : 0 < p := by linarith
  let C : ℝ :=
    (homogMuckenhouptConst N p q u v).toReal * (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨hC_nonneg, fun {f} hf ↦ ?_⟩
  -- Step 1: prove for bounded compactly supported truncations `f_{M, n}`.
  have htrunc : ∀ M n : ℕ,
      let fMn : G → ℝ≥0∞ :=
        (quasiBall N 1 ((n : ℝ) + 1)).indicator (fun y ↦ min (f y) (M : ℝ≥0∞))
      (∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fMn y ∂haarMeasure G) ^ q * u x ∂haarMeasure G) ^
        (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x : G, (fMn x) ^ p * v x ∂haarMeasure G) ^ (1 / p) := by
    intro M n fMn
    have hfMn_meas : Measurable fMn :=
      (hf.min measurable_const).indicator (measurableSet_quasiBall N 1 ((n : ℝ) + 1))
    have hfin_p : ∫⁻ x : G, (fMn x) ^ p ∂haarMeasure G < ⊤ := by
      have hle : ∫⁻ x : G, (fMn x) ^ p ∂haarMeasure G ≤
          (M : ℝ≥0∞) ^ p * haarMeasure G (quasiBall N 1 ((n : ℝ) + 1)) := by
        calc ∫⁻ x : G, (fMn x) ^ p ∂haarMeasure G
          _ ≤ ∫⁻ x : G, (quasiBall N 1 ((n : ℝ) + 1)).indicator
                (fun _ ↦ (M : ℝ≥0∞) ^ p) x ∂haarMeasure G := by
              refine lintegral_mono fun x ↦ ?_
              dsimp only [fMn]
              by_cases hx : x ∈ quasiBall N 1 ((n : ℝ) + 1)
              · simp only [indicator_of_mem hx]
                exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
              · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp0]
          _ = (M : ℝ≥0∞) ^ p * haarMeasure G (quasiBall N 1 ((n : ℝ) + 1)) := by
              rw [lintegral_indicator (measurableSet_quasiBall N 1 ((n : ℝ) + 1)),
                setLIntegral_const]
      refine lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le
        (ENNReal.natCast_ne_top M)) ?_)
      rw [haarMeasure_quasiBall N (1 : G) (by positivity)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (measure_ne_top (unitSphereMeasure N) (unitSphere N)).lt_top
    let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
    have h_step : ∀ k : ℕ,
        (∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fMn y ∂haarMeasure G) ^ q * u x ∂haarMeasure G) ^
          (1 / q) ≤
          ENNReal.ofReal C *
            (∫⁻ x : G, (fMn x) ^ p * v x ∂haarMeasure G +
              ENNReal.ofReal (ε k) * ∫⁻ x : G, (fMn x) ^ p ∂haarMeasure G) ^ (1 / p) := by
      intro k
      have hk := (holdsTwoWeightHomogHardy_add_eps N hp hpq hu hv hv_ae hA (hε_pos k)).2 hfMn_meas
      have hsplit :
          ∫⁻ x : G, (fMn x) ^ p * (v x + ENNReal.ofReal (ε k)) ∂haarMeasure G =
            ∫⁻ x : G, (fMn x) ^ p * v x ∂haarMeasure G +
              ENNReal.ofReal (ε k) * ∫⁻ x : G, (fMn x) ^ p ∂haarMeasure G := by
        simp_rw [mul_add]
        rw [lintegral_add_left (f := fun x ↦ (fMn x) ^ p * v x) ((hfMn_meas.pow_const p).mul hv),
          lintegral_mul_const _ (hfMn_meas.pow_const p), mul_comm (ENNReal.ofReal (ε k))]
      rwa [hsplit] at hk
    have hlim :
        Tendsto (fun k : ℕ ↦
          ENNReal.ofReal C *
            (∫⁻ x : G, (fMn x) ^ p * v x ∂haarMeasure G +
              ENNReal.ofReal (ε k) * ∫⁻ x : G, (fMn x) ^ p ∂haarMeasure G) ^ (1 / p))
          atTop
          (𝓝 (ENNReal.ofReal C * (∫⁻ x : G, (fMn x) ^ p * v x ∂haarMeasure G) ^ (1 / p))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
      refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
      have hε_tend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (ε k)) atTop (𝓝 0) :=
        ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hmul_tend :
          Tendsto (fun k : ℕ ↦ ENNReal.ofReal (ε k) * ∫⁻ x : G, (fMn x) ^ p ∂haarMeasure G)
            atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const hε_tend (Or.inr hfin_p.ne)
      simpa using tendsto_const_nhds.add hmul_tend
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall h_step)
  have hiSup_rpow_mul : ∀ (a : ℕ → ℝ≥0∞) (w : ℝ≥0∞), Monotone a →
      (⨆ n : ℕ, a n) ^ q * w = ⨆ n : ℕ, (a n) ^ q * w := by
    intro a w ha_mono
    have hmon' : Monotone (fun n : ℕ ↦ (a n) ^ q * w) :=
      fun i j hij ↦ mul_le_mul' (ENNReal.rpow_le_rpow (ha_mono hij) hq.le) le_rfl
    by_cases hw : w = ⊤
    · subst hw
      by_cases hall0 : ∀ n, a n = 0
      · simp [hall0, ENNReal.zero_rpow_of_pos hq]
      · push Not at hall0
        obtain ⟨n₀, hn₀⟩ := hall0
        have htop1 : (⨆ n : ℕ, a n) ^ q * ⊤ = ⊤ := by
          have hpos : 0 < ⨆ n : ℕ, a n := lt_of_lt_of_le (pos_iff_ne_zero.mpr hn₀) (le_iSup a n₀)
          rw [ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg hpos hq.le).ne']
        have htop2 : ⨆ n : ℕ, (a n) ^ q * ⊤ = ⊤ := by
          rw [eq_top_iff]
          refine le_iSup_of_le n₀ ?_
          rw [ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hn₀) hq.le).ne']
        rw [htop1, htop2]
    · have htend : Tendsto (fun n : ℕ ↦ (a n) ^ q * w) atTop (𝓝 ((⨆ n : ℕ, a n) ^ q * w)) :=
        ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_atTop_iSup ha_mono))
          (Or.inr hw)
      exact (tendsto_nhds_unique (tendsto_atTop_iSup hmon') htend).symm
  have hiSup_rpow_inv : ∀ (a : ℕ → ℝ≥0∞), Monotone a →
      (⨆ n : ℕ, a n) ^ (1 / q) = ⨆ n : ℕ, (a n) ^ (1 / q) := by
    intro a ha_mono
    have hmon' : Monotone (fun n : ℕ ↦ (a n) ^ (1 / q)) :=
      fun i j hij ↦ ENNReal.rpow_le_rpow (ha_mono hij) (by positivity)
    have htend : Tendsto (fun n : ℕ ↦ (a n) ^ (1 / q)) atTop (𝓝 ((⨆ n : ℕ, a n) ^ (1 / q))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_atTop_iSup ha_mono)
    exact (tendsto_nhds_unique (tendsto_atTop_iSup hmon') htend).symm
  -- Step 2: take supremum over `n : ℕ` (exhaustion by quasi-balls) and `M : ℕ` (height truncation).
  let fM : ℕ → G → ℝ≥0∞ := fun M y ↦ min (f y) (M : ℝ≥0∞)
  have hfM_meas : ∀ M, Measurable (fM M) := fun M ↦ hf.min measurable_const
  have hfM_sup : ∀ y : G, ⨆ M : ℕ, fM M y = f y := by
    intro y
    apply le_antisymm (iSup_le fun M ↦ min_le_left _ _)
    by_cases hfy : f y = ⊤
    · rw [hfy, ← eq_top_iff, iSup_eq_top]
      intro b hb
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hb.ne
      exact ⟨M, by simp [fM, hfy, hM]⟩
    · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hfy
      exact le_iSup_of_le M (by simp [fM, hM.le])
  have hM_bound : ∀ M : ℕ,
      (∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G) ^ q * u x ∂haarMeasure G) ^
        (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x : G, (f x) ^ p * v x ∂haarMeasure G) ^ (1 / p) := by
    intro M
    let fMn : ℕ → G → ℝ≥0∞ := fun n y ↦ (quasiBall N 1 ((n : ℝ) + 1)).indicator (fM M) y
    have hfMn_meas : ∀ n, Measurable (fMn n) := fun n ↦
      (hfM_meas M).indicator (measurableSet_quasiBall N 1 ((n : ℝ) + 1))
    have hfMn_mono : Monotone fMn := fun i j hij y ↦ by
      dsimp only [fMn]
      by_cases hy : y ∈ quasiBall N 1 ((i : ℝ) + 1)
      · have hy' : y ∈ quasiBall N 1 ((j : ℝ) + 1) := by
          rw [mem_quasiBall_iff] at hy ⊢
          have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
          exact hy.trans_le hij'
        simp [indicator_of_mem hy, indicator_of_mem hy']
      · simp [indicator_of_notMem hy]
    have hfMn_sup : ∀ y : G, ⨆ n : ℕ, fMn n y = fM M y := by
      intro y
      obtain ⟨n, hn⟩ := exists_nat_gt (N y)
      have hy : y ∈ quasiBall N 1 ((n : ℝ) + 1) := by
        rw [mem_quasiBall_iff, inv_one, one_mul]; linarith
      apply le_antisymm (iSup_le fun k ↦ indicator_le_self _ _ _)
      exact le_iSup_of_le n (by simp [fMn, indicator_of_mem hy])
    have hinner_sup : ∀ x : G,
        ∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G =
          ⨆ n : ℕ, ∫⁻ y in quasiBall N 1 (N x), fMn n y ∂haarMeasure G := by
      intro x
      rw [← lintegral_iSup hfMn_meas (fun i j hij y ↦ hfMn_mono hij y)]
      exact setLIntegral_congr_fun (measurableSet_quasiBall N 1 (N x)) fun y _ ↦ (hfMn_sup y).symm
    have houter_sup :
        ∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G) ^ q * u x ∂haarMeasure G =
          ⨆ n : ℕ,
            ∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fMn n y ∂haarMeasure G) ^ q * u x
              ∂haarMeasure G := by
      have hterm_meas : ∀ n : ℕ, Measurable
          (fun x : G ↦ (∫⁻ y in quasiBall N 1 (N x), fMn n y ∂haarMeasure G) ^ q * u x) := by
        intro n
        have hball_eq : ∀ x : G, ∫⁻ y in quasiBall N 1 (N x), fMn n y ∂haarMeasure G =
            ∫⁻ s in Ioo (0 : ℝ) (N x), ENNReal.ofReal (s ^ (homDim G - 1)) *
              ∫⁻ ω in unitSphere N, fMn n (dilation s ω) ∂unitSphereMeasure N := by
          intro x
          by_cases hx1 : x = 1
          · subst hx1
            have e1 : quasiBall N 1 (N (1 : G)) = ∅ := by
              ext y; simp [IsQuasiNorm.norm_one, hN.nonneg y]
            have e2 : Ioo (0 : ℝ) (N (1 : G)) = ∅ := by simp [IsQuasiNorm.norm_one]
            rw [e1, e2, setLIntegral_measure_zero _ _ measure_empty,
              setLIntegral_measure_zero _ _ measure_empty]
          · exact lintegral_quasiBall_one_eq_polar N (hfMn_meas n) (hN.pos_of_ne_one hx1)
        simp_rw [hball_eq]
        have hmon : Monotone (fun r : ℝ ↦ ∫⁻ s in Ioo (0 : ℝ) r,
            ENNReal.ofReal (s ^ (homDim G - 1)) *
              ∫⁻ ω in unitSphere N, fMn n (dilation s ω) ∂unitSphereMeasure N) :=
          fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab)
        exact ((hmon.measurable.comp hN.measurable).pow_const q).mul hu
      have hterm_mono : Monotone
          (fun n : ℕ ↦ fun x : G ↦
            (∫⁻ y in quasiBall N 1 (N x), fMn n y ∂haarMeasure G) ^ q * u x) :=
        fun i j hij x ↦ mul_le_mul'
          (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ hfMn_mono hij y) hq.le) le_rfl
      rw [← lintegral_iSup hterm_meas hterm_mono]
      refine lintegral_congr fun x ↦ ?_
      rw [hinner_sup x]
      exact hiSup_rpow_mul _ (u x) fun i j hij ↦ lintegral_mono fun y ↦ hfMn_mono hij y
    have houter_mono : Monotone
        (fun n : ℕ ↦ ∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fMn n y ∂haarMeasure G) ^ q * u x
          ∂haarMeasure G) :=
      fun i j hij ↦ lintegral_mono fun x ↦ mul_le_mul'
        (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ hfMn_mono hij y) hq.le) le_rfl
    rw [houter_sup, hiSup_rpow_inv _ houter_mono]
    refine iSup_le fun n ↦ (htrunc M n).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity))
    have hle : fMn n x ≤ f x := (indicator_le_self _ _ x).trans (min_le_left _ _)
    exact mul_le_mul' (ENNReal.rpow_le_rpow hle hp0.le) le_rfl
  -- Step 3: take supremum over `M : ℕ`.
  have hfM_mono : Monotone fM := fun i j hij y ↦ min_le_min le_rfl (Nat.cast_le.mpr hij)
  have hinner_M : ∀ x : G,
      ∫⁻ y in quasiBall N 1 (N x), f y ∂haarMeasure G =
        ⨆ M : ℕ, ∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G := by
    intro x
    rw [← lintegral_iSup hfM_meas (fun i j hij y ↦ hfM_mono hij y)]
    exact setLIntegral_congr_fun (measurableSet_quasiBall N 1 (N x)) fun y _ ↦ (hfM_sup y).symm
  have houter_M :
      ∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), f y ∂haarMeasure G) ^ q * u x ∂haarMeasure G =
        ⨆ M : ℕ,
          ∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G) ^ q * u x
            ∂haarMeasure G := by
    have hterm_meas : ∀ M : ℕ, Measurable
        (fun x : G ↦ (∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G) ^ q * u x) := by
      intro M
      have hball_eq : ∀ x : G, ∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G =
          ∫⁻ s in Ioo (0 : ℝ) (N x), ENNReal.ofReal (s ^ (homDim G - 1)) *
            ∫⁻ ω in unitSphere N, fM M (dilation s ω) ∂unitSphereMeasure N := by
        intro x
        by_cases hx1 : x = 1
        · subst hx1
          have e1 : quasiBall N 1 (N (1 : G)) = ∅ := by
            ext y; simp [IsQuasiNorm.norm_one, hN.nonneg y]
          have e2 : Ioo (0 : ℝ) (N (1 : G)) = ∅ := by simp [IsQuasiNorm.norm_one]
          rw [e1, e2, setLIntegral_measure_zero _ _ measure_empty,
            setLIntegral_measure_zero _ _ measure_empty]
        · exact lintegral_quasiBall_one_eq_polar N (hfM_meas M) (hN.pos_of_ne_one hx1)
      simp_rw [hball_eq]
      have hmon : Monotone (fun r : ℝ ↦ ∫⁻ s in Ioo (0 : ℝ) r,
          ENNReal.ofReal (s ^ (homDim G - 1)) *
            ∫⁻ ω in unitSphere N, fM M (dilation s ω) ∂unitSphereMeasure N) :=
        fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab)
      exact ((hmon.measurable.comp hN.measurable).pow_const q).mul hu
    have hterm_mono : Monotone
        (fun M : ℕ ↦ fun x : G ↦
          (∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G) ^ q * u x) :=
      fun i j hij x ↦ mul_le_mul'
        (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ hfM_mono hij y) hq.le) le_rfl
    rw [← lintegral_iSup hterm_meas hterm_mono]
    refine lintegral_congr fun x ↦ ?_
    rw [hinner_M x]
    exact hiSup_rpow_mul _ (u x) fun i j hij ↦ lintegral_mono fun y ↦ hfM_mono hij y
  have houter_M_mono : Monotone
      (fun M : ℕ ↦ ∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fM M y ∂haarMeasure G) ^ q * u x
        ∂haarMeasure G) :=
    fun i j hij ↦ lintegral_mono fun x ↦ mul_le_mul'
      (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ hfM_mono hij y) hq.le) le_rfl
  rw [houter_M, hiSup_rpow_inv _ houter_M_mono]
  exact iSup_le hM_bound

/-- **Ruzhansky–Verma necessity (`1 < p < ∞`, `0 < q < ∞`)**: if the two-weight ball Hardy
inequality holds on `(G, N)` with constant `C ≥ 0`, then $\mathbf{A}_Q(u, v) \le C$. -/
theorem homogMuckenhouptConst_le_of_holdsTwoWeightHomogHardy {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {u v : G → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hv_ae : ∀ᵐ x ∂haarMeasure G, 0 < v x ∧ v x < ⊤) {C : ℝ}
    (hH : HoldsTwoWeightHomogHardy N p q u v C) :
    homogMuckenhouptConst N p q u v ≤ ENNReal.ofReal C := by
  have hp0 : 0 < p := by linarith
  have h1p_pos : 0 < p - 1 := by linarith
  have h1p_ne : 1 - p ≠ 0 := by linarith
  rw [homogMuckenhouptConst_def]
  refine iSup₂_le fun r hr ↦ ?_
  have hball_pos : 0 < haarMeasure G (quasiBall N 1 r) := by
    rw [haarMeasure_quasiBall N (1 : G) hr]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
      (div_pos (Real.rpow_pos_of_pos hr _) (homDim_pos (G := G)))).ne'
      (unitSphereMeasure_pos N).ne'
  have hball_top : haarMeasure G (quasiBall N 1 r) ≠ ⊤ := by
    rw [haarMeasure_quasiBall N (1 : G) hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (unitSphereMeasure N) (unitSphere N))
  let vn : ℕ → G → ℝ≥0∞ := fun n y ↦ max (v y) (ENNReal.ofReal (((n : ℝ) + 1)⁻¹))
  let Wn : ℕ → G → ℝ≥0∞ := fun n y ↦ (vn n y) ^ (1 / (1 - p))
  let Vn : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ y in quasiBall N 1 r, Wn n y ∂haarMeasure G
  have hWn_meas : ∀ n, Measurable (Wn n) := fun n ↦
    (hv.max measurable_const).pow_const _
  have hVn_pos : ∀ n, 0 < Vn n := by
    intro n
    by_contra h0
    push Not at h0
    have hae0 : ∀ᵐ y ∂((haarMeasure G).restrict (quasiBall N 1 r)), Wn n y = 0 :=
      (lintegral_eq_zero_iff' (hWn_meas n).aemeasurable).mp (nonpos_iff_eq_zero.mp h0)
    have hempty : ∀ᵐ y ∂((haarMeasure G).restrict (quasiBall N 1 r)), False := by
      filter_upwards [ae_restrict_of_ae hv_ae, hae0] with y hy hy0
      have hfin : vn n y ≠ ⊤ := max_ne_top hy.2.ne ENNReal.ofReal_ne_top
      have hpos : 0 < Wn n y := by
        dsimp only [Wn]
        rw [show 1 / (1 - p) = -(1 / (p - 1)) by field_simp; ring, ENNReal.rpow_neg]
        exact ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
      exact hpos.ne' hy0
    have hzero : haarMeasure G (quasiBall N 1 r) = 0 := by
      simpa using ae_iff.mp hempty
    exact hball_pos.ne' hzero
  have hVn_top : ∀ n, Vn n ≠ ⊤ := by
    intro n
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hle : Vn n ≤ (ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) ^ (1 / (1 - p)) *
        haarMeasure G (quasiBall N 1 r) := by
      calc Vn n
        _ ≤ ∫⁻ _ in quasiBall N 1 r,
              (ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) ^ (1 / (1 - p)) ∂haarMeasure G := by
            refine setLIntegral_mono' (measurableSet_quasiBall N 1 r) fun y _ ↦ ?_
            dsimp only [Wn, vn]
            rw [show 1 / (1 - p) = -(1 / (p - 1)) by field_simp; ring,
              ENNReal.rpow_neg, ENNReal.rpow_neg]
            exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (le_max_right _ _) (by positivity))
        _ = (ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) ^ (1 / (1 - p)) *
              haarMeasure G (quasiBall N 1 r) := by
            rw [setLIntegral_const]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ?_ hball_top) hle
    rw [ENNReal.ofReal_rpow_of_pos hε]; exact ENNReal.ofReal_ne_top
  have h_step : ∀ n : ℕ,
      (∫⁻ y in (quasiBall N 1 r)ᶜ, u y ∂haarMeasure G) ^ (1 / q) *
        (Vn n) ^ ((p - 1) / p) ≤ ENNReal.ofReal C := by
    intro n
    let fn : G → ℝ≥0∞ := (quasiBall N 1 r).indicator (Wn n)
    have hfn_meas : Measurable fn := (hWn_meas n).indicator (measurableSet_quasiBall N 1 r)
    have h_hardy := hH.2 hfn_meas
    have hlhs_ge :
        Vn n * (∫⁻ x in (quasiBall N 1 r)ᶜ, u x ∂haarMeasure G) ^ (1 / q) ≤
          (∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fn y ∂haarMeasure G) ^ q * u x
            ∂haarMeasure G) ^ (1 / q) := by
      have h_out : ∀ x ∈ (quasiBall N 1 r)ᶜ,
          ∫⁻ y in quasiBall N 1 (N x), fn y ∂haarMeasure G = Vn n := by
        intro x hx
        have hsub : quasiBall N 1 r ⊆ quasiBall N 1 (N x) := by
          intro y hy
          rw [mem_compl_iff, mem_quasiBall_iff, inv_one, one_mul, not_lt] at hx
          rw [mem_quasiBall_iff] at hy ⊢
          exact hy.trans_le hx
        dsimp only [fn, Vn]
        rw [setLIntegral_indicator (measurableSet_quasiBall N 1 r), inter_eq_left.mpr hsub]
      calc Vn n * (∫⁻ x in (quasiBall N 1 r)ᶜ, u x ∂haarMeasure G) ^ (1 / q)
        _ = ((Vn n) ^ q * ∫⁻ x in (quasiBall N 1 r)ᶜ, u x ∂haarMeasure G) ^ (1 / q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hq.ne', ENNReal.rpow_one]
        _ = (∫⁻ x in (quasiBall N 1 r)ᶜ, (Vn n) ^ q * u x ∂haarMeasure G) ^ (1 / q) := by
            rw [lintegral_const_mul _ hu]
        _ ≤ (∫⁻ x in (quasiBall N 1 r)ᶜ,
              (∫⁻ y in quasiBall N 1 (N x), fn y ∂haarMeasure G) ^ q * u x
                ∂haarMeasure G) ^ (1 / q) := by
            refine ENNReal.rpow_le_rpow (setLIntegral_mono' (measurableSet_quasiBall N 1 r).compl
              fun x hx ↦ ?_) (by positivity)
            rw [h_out x hx]
        _ ≤ (∫⁻ x : G, (∫⁻ y in quasiBall N 1 (N x), fn y ∂haarMeasure G) ^ q * u x
              ∂haarMeasure G) ^ (1 / q) :=
            ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
    have hrhs_le :
        (∫⁻ x : G, (fn x) ^ p * v x ∂haarMeasure G) ^ (1 / p) ≤ (Vn n) ^ (1 / p) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      calc ∫⁻ x : G, (fn x) ^ p * v x ∂haarMeasure G
        _ = ∫⁻ x in quasiBall N 1 r, (Wn n x) ^ p * v x ∂haarMeasure G := by
            rw [← lintegral_indicator (measurableSet_quasiBall N 1 r) (fun x ↦ (Wn n x) ^ p * v x)]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ quasiBall N 1 r
            · simp [fn, indicator_of_mem hx]
            · simp [fn, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp0]
        _ ≤ ∫⁻ x in quasiBall N 1 r, Wn n x ∂haarMeasure G := by
            refine setLIntegral_mono_ae (hWn_meas n).aemeasurable ?_
            filter_upwards [hv_ae] with x hx _
            have hfin : vn n x ≠ ⊤ := max_ne_top hx.2.ne ENNReal.ofReal_ne_top
            have hpos : 0 < vn n x := lt_of_lt_of_le hx.1 (le_max_left _ _)
            have hv_le : v x ≤ vn n x := le_max_left _ _
            calc (Wn n x) ^ p * v x
              _ ≤ (Wn n x) ^ p * vn n x := mul_le_mul' le_rfl hv_le
              _ = (vn n x) ^ (p / (1 - p) + 1) := by
                  dsimp only [Wn]
                  rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
                  conv_lhs => rhs; rw [← ENNReal.rpow_one (vn n x)]
                  exact (ENNReal.rpow_add _ _ hpos.ne' hfin).symm
              _ = Wn n x := by
                  dsimp only [Wn]; congr 1; field_simp; ring
    have hcomb :
        Vn n * (∫⁻ x in (quasiBall N 1 r)ᶜ, u x ∂haarMeasure G) ^ (1 / q) ≤
          ENNReal.ofReal C * (Vn n) ^ (1 / p) :=
      hlhs_ge.trans (h_hardy.trans (mul_le_mul' le_rfl hrhs_le))
    have hVp_pos : (Vn n) ^ (1 / p) ≠ 0 :=
      (ENNReal.rpow_pos (hVn_pos n) (hVn_top n)).ne'
    have hVp_top : (Vn n) ^ (1 / p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (hVn_top n)
    have hdiv := ENNReal.div_le_div_right hcomb ((Vn n) ^ (1 / p))
    rw [mul_comm (Vn n), ENNReal.mul_div_cancel_right hVp_pos hVp_top] at hdiv
    have hV_id : Vn n / (Vn n) ^ (1 / p) = (Vn n) ^ ((p - 1) / p) := by
      calc Vn n / (Vn n) ^ (1 / p)
        _ = (Vn n) ^ (1 : ℝ) * (Vn n) ^ (-(1 / p)) := by
            rw [div_eq_mul_inv, ENNReal.rpow_one, ENNReal.rpow_neg]
        _ = (Vn n) ^ (1 + -(1 / p)) :=
            (ENNReal.rpow_add _ _ (hVn_pos n).ne' (hVn_top n)).symm
        _ = (Vn n) ^ ((p - 1) / p) := by
            congr 1; field_simp; ring
    rw [mul_div_assoc, hV_id] at hdiv
    exact hdiv
  have hWn_mono : Monotone Wn := by
    intro i j hij y
    dsimp only [Wn, vn]
    have hanti : ENNReal.ofReal (((j : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal (((i : ℝ) + 1)⁻¹) :=
      ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
        (add_le_add (Nat.cast_le.mpr hij) le_rfl))
    rw [show 1 / (1 - p) = -(1 / (p - 1)) by field_simp; ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (max_le_max le_rfl hanti) (by positivity))
  have hWn_sup : ∀ y : G, ⨆ n : ℕ, Wn n y = (v y) ^ (1 / (1 - p)) := by
    intro y
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      dsimp only [Wn, vn]
      rw [show 1 / (1 - p) = -(1 / (p - 1)) by field_simp; ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (le_max_left _ _) (by positivity))
    · by_cases hvy : v y = ⊤
      · have hneg : 1 / (1 - p) < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
        rw [hvy, ENNReal.top_rpow_of_neg hneg]; exact bot_le
      · by_cases hvy0 : v y = 0
        · rw [hvy0, ENNReal.zero_rpow_of_neg (div_neg_of_pos_of_neg zero_lt_one (by linarith)),
            ← eq_top_iff, iSup_eq_top]
          intro b hb
          obtain ⟨n, hn⟩ := exists_nat_gt ((b.toReal + 1) ^ (p - 1))
          refine ⟨n, ?_⟩
          dsimp only [Wn, vn]
          simp only [hvy0, zero_le, max_eq_right]
          rw [show 1 / (1 - p) = -(1 / (p - 1)) by field_simp; ring, ENNReal.rpow_neg]
          have hbase_pos : 0 < b.toReal + 1 := by positivity
          have hrpow_lt : ((n : ℝ) + 1)⁻¹ ^ (1 / (p - 1)) < (b.toReal + 1)⁻¹ := by
            have hlt1 : ((n : ℝ) + 1)⁻¹ < ((b.toReal + 1) ^ (p - 1))⁻¹ :=
              inv_strictAnti₀ (by positivity) (by linarith)
            calc ((n : ℝ) + 1)⁻¹ ^ (1 / (p - 1))
              _ < (((b.toReal + 1) ^ (p - 1))⁻¹) ^ (1 / (p - 1)) :=
                  Real.rpow_lt_rpow (by positivity) hlt1 (by positivity)
              _ = (b.toReal + 1)⁻¹ := by
                  rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hbase_pos.le,
                    mul_one_div_cancel h1p_pos.ne', Real.rpow_one]
          calc b
            _ = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
            _ < ENNReal.ofReal (b.toReal + 1) :=
                (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
            _ = (ENNReal.ofReal ((b.toReal + 1)⁻¹))⁻¹ := by
                rw [ENNReal.ofReal_inv_of_pos hbase_pos, inv_inv]
            _ < (ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ^ (1 / (p - 1)))⁻¹ := by
                refine ENNReal.inv_strictAnti ?_
                rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
                exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrpow_lt
        · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (v y).toReal⁻¹
          refine le_iSup_of_le N₀ ?_
          have hle_v : ENNReal.ofReal (((N₀ : ℝ) + 1)⁻¹) ≤ v y := by
            rw [← ENNReal.ofReal_toReal hvy]
            refine ENNReal.ofReal_le_ofReal ?_
            have hvpos : 0 < (v y).toReal := ENNReal.toReal_pos hvy0 hvy
            rw [inv_le_comm₀ (by positivity) hvpos]
            linarith
          dsimp only [Wn, vn]
          rw [max_eq_left hle_v]
  have hVn_sup : ∫⁻ y in quasiBall N 1 r, (v y) ^ (1 / (1 - p)) ∂haarMeasure G = ⨆ n : ℕ, Vn n := by
    dsimp only [Vn]
    rw [← lintegral_iSup hWn_meas (fun i j hij y ↦ hWn_mono hij y)]
    exact setLIntegral_congr_fun (measurableSet_quasiBall N 1 r) fun y _ ↦ (hWn_sup y).symm
  have hVn_mono : Monotone Vn := fun i j hij ↦
    setLIntegral_mono' (measurableSet_quasiBall N 1 r) fun y _ ↦ hWn_mono hij y
  have hVn_rpow_sup : (⨆ n : ℕ, Vn n) ^ ((p - 1) / p) = ⨆ n : ℕ, (Vn n) ^ ((p - 1) / p) := by
    have hmon' : Monotone (fun n : ℕ ↦ (Vn n) ^ ((p - 1) / p)) :=
      fun i j hij ↦ ENNReal.rpow_le_rpow (hVn_mono hij) (by positivity)
    have htend : Tendsto (fun n : ℕ ↦ (Vn n) ^ ((p - 1) / p)) atTop
        (𝓝 ((⨆ n : ℕ, Vn n) ^ ((p - 1) / p))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_atTop_iSup hVn_mono)
    exact (tendsto_nhds_unique (tendsto_atTop_iSup hmon') htend).symm
  rw [hVn_sup, hVn_rpow_sup, ENNReal.mul_iSup]
  exact iSup_le h_step

/-- **Ruzhansky–Verma two-weight Hardy characterization (`1 < p ≤ q < ∞`)**: a finite constant
`C ≥ 0` satisfies the two-weight ball Hardy inequality on `(G, N)` if and only if
$\mathbf{A}_Q(u, v) < \infty$. -/
theorem exists_holdsTwoWeightHomogHardy_iff {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {u v : G → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hv_ae : ∀ᵐ x ∂haarMeasure G, 0 < v x ∧ v x < ⊤) :
    (∃ C : ℝ, HoldsTwoWeightHomogHardy N p q u v C) ↔ homogMuckenhouptConst N p q u v < ⊤ := by
  have hq : 0 < q := lt_of_lt_of_le (by linarith) hpq
  refine ⟨?_, fun hA ↦ ⟨_, holdsTwoWeightHomogHardy_of_lt_top N hp hpq hu hv hv_ae hA⟩⟩
  rintro ⟨C, hC⟩
  exact lt_of_le_of_lt
    (homogMuckenhouptConst_le_of_holdsTwoWeightHomogHardy N hp hq hu hv hv_ae hC)
    ENNReal.ofReal_lt_top

/-- **Best-constant enclosure (`1 < p ≤ q < ∞`)**: when $\mathbf{A}_Q(u, v) < \infty$, the
optimal Hardy constant satisfies
$\mathbf{A}_Q(u, v) \le C_{\mathrm{best}} \le
  \mathbf{A}_Q(u, v)\bigl(\frac{p}{p-1}\bigr)^{(p-1)/p} p^{1/q}$. -/
theorem bestTwoWeightHomogHardyConst_mem_Icc {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {u v : G → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    (hv_ae : ∀ᵐ x ∂haarMeasure G, 0 < v x ∧ v x < ⊤)
    (hA : homogMuckenhouptConst N p q u v < ⊤) :
    bestTwoWeightHomogHardyConst N p q u v ∈
      Icc (homogMuckenhouptConst N p q u v).toReal
        ((homogMuckenhouptConst N p q u v).toReal *
          (p / (p - 1)) ^ ((p - 1) / p) * p ^ (1 / q)) := by
  have hq : 0 < q := lt_of_lt_of_le (by linarith) hpq
  have hne : {C : ℝ | HoldsTwoWeightHomogHardy N p q u v C}.Nonempty :=
    ⟨_, holdsTwoWeightHomogHardy_of_lt_top N hp hpq hu hv hv_ae hA⟩
  have hbdd : BddBelow {C : ℝ | HoldsTwoWeightHomogHardy N p q u v C} :=
    ⟨0, fun _ hC ↦ hC.nonneg⟩
  refine ⟨?_, csInf_le hbdd (holdsTwoWeightHomogHardy_of_lt_top N hp hpq hu hv hv_ae hA)⟩
  refine le_csInf hne fun C hC ↦ ?_
  have hle := homogMuckenhouptConst_le_of_holdsTwoWeightHomogHardy N hp hq hu hv hv_ae hC
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC.nonneg)

end PolarReduction

end HomogeneousGroup
