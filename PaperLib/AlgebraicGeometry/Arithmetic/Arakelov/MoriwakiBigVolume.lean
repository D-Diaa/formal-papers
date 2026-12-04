/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.ConstantTwistLipschitz
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.PositiveIntersectionProduct
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.SiuMoriwakiPairing

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Moriwaki Continuity, Log-Concavity, and Strictly Small Sections for Arithmetic Big Line Bundles

Standalone textbook module extending `MoriwakiSmallSections` and `SiuMoriwakiPairing` to Moriwaki's
global continuity, Brunn--Minkowski log-concavity, existence of strictly small sections, and
Yuan--Moriwaki arithmetic Siu difference bounds on $\widehat{\mathrm{Pic}}_{\mathbb{R}}(X)$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Polydisc volume packing and constant-twist continuity**: exact volume-packing bound on
   `HermitianLattice.smallSectionCount`, twisted arithmetic volume `arithVolAt` on
   `GradedHermitianSectionRing`, global Lipschitz continuity under constant-metric twists, and
   `moriwaki_big_smallSections_exists` showing $\widehat{\mathrm{vol}}(\overline{L}) > 0$ produces
   exponentially many strictly small sections ($\lVert s \rVert_{\sup} \le e^{-\delta n} < 1$).
2. **Global continuity on $\widehat{\mathrm{Pic}}_{\mathbb{R}}(\mathcal{X})$**: `IsMoriwakiVolume`,
   local Lipschitz continuity on the arithmetic big cone, and Moriwaki's global continuity theorem
   `moriwaki_arithmeticVolume_continuous`.
3. **Arithmetic Brunn--Minkowski and log-concavity**: ample-to-nef perturbation derivation from
   ample-polarized arithmetic Hodge index, extension to the pseudo-effective cone via
   positive-intersection minorant suprema, $(1 / (d + 1))$-concavity, and multiplicative/logarithmic
   concavity.
4. **Yuan--Moriwaki Siu difference volume lower bounds**: left-slot constant-twist Siu covariance,
   two-sided difference volume bounds on `S.nefCone`, and strictly small sections from Siu
   positivity.
5. **Ground realizations and drop-one sharpness**: $\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}}
   \mathbb{P}^1_{\mathbb{Z}}$ continuous log-concave volume, $\mathrm{Spec}\,\mathbb{Z}$ strictly
   small sections, and sharpness disproofs for $\widehat{\mathrm{vol}} > 0$, the slice bound, and
   the $1 / (d + 1)$ concavity exponent.

## References
* H. Gillet, C. Soulé, *Invent. Math.* **110** (1992), 473--543 (MR1189489, Zbl 0777.14008).
* A. Moriwaki, *Invent. Math.* **140** (2000), 101--142 (MR1779799, Zbl 1007.11042);
  *J. Algebraic Geom.* **18** (2009), 407--457 (MR2496453, Zbl 1167.14014).
* X. Yuan, *Invent. Math.* **173** (2008), 603--649 (MR2425137, Zbl 1146.14016).
-/

public section

open Filter MeasureTheory Module NumberField NumberField.InfinitePlace Set Submodule
open AlgebraicGeometry.Arakelov PaperLib.AlgebraicGeometry.Arakelov
open PaperLib.AlgebraicGeometry.Hermitian
open scoped BigOperators ENNReal Nat Pointwise Topology

namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Polydisc Volume Packing, Constant-Twist Volume, and Strictly Small Sections -/

section PolydiscPackingAndStrictlySmall

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

private lemma add_mem_unitPolydiscBody_add (E : HermitianLattice K V) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {x y : ambientArchSpace E.metric}
    (hx : x ∈ E.unitPolydiscBody hR₁) (hy : y ∈ E.unitPolydiscBody hR₂) :
    x + y ∈ E.unitPolydiscBody (add_nonneg hR₁ hR₂) := by
  have hx' := (E.mem_unitPolydiscBody_iff hR₁ x).mp hx
  have hy' := (E.mem_unitPolydiscBody_iff hR₂ y).mp hy
  refine (E.mem_unitPolydiscBody_iff (add_nonneg hR₁ hR₂) (x + y)).mpr ⟨fun w ↦
    (norm_add_le (x.realPart w) (y.realPart w)).trans (add_le_add (hx'.1 w) (hy'.1 w)),
    fun w ↦ (norm_add_le (x.complexPart w) (y.complexPart w)).trans
      ((add_le_add (hx'.2 w) (hy'.2 w)).trans_eq (by ring))⟩

private lemma sub_mem_unitPolydiscBody_add (E : HermitianLattice K V) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) {x y : ambientArchSpace E.metric}
    (hx : x ∈ E.unitPolydiscBody hR₁) (hy : y ∈ E.unitPolydiscBody hR₂) :
    x - y ∈ E.unitPolydiscBody (add_nonneg hR₁ hR₂) := by
  rw [sub_eq_add_neg]
  exact add_mem_unitPolydiscBody_add E hR₁ hR₂ hx (E.neg_mem_unitPolydiscBody hR₂ hy)

/-- **Hermitian Lattice Polydisc Volume-Packing Inequality**: for any adelic Hermitian lattice
`E` over a number field `K` and radii `0 < r`, `0 < R`,
`#S(E, R) ≤ ((2R + r) / r)^([K:ℚ] * rk(E)) * #S(E, r)`. -/
theorem hermitianLattice_smallSectionCount_packing (E : HermitianLattice K V) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    (E.smallSectionCount R : ℝ) ≤
      ((2 * R + r) / r) ^ (Module.finrank ℚ K * E.rank) * (E.smallSectionCount r : ℝ) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hr2 : 0 ≤ r / 2 := by positivity
  have hRr2 : 0 ≤ R + r / 2 := by positivity
  let S : Finset E.lattice := (E.finite_smallSections R).toFinset
  let T : Finset E.lattice := (E.finite_smallSections r).toFinset
  let Pr2 : Set (ambientArchSpace E.metric) := (E.unitPolydiscBody hr2 : Set _)
  let PRr2 : Set (ambientArchSpace E.metric) := (E.unitPolydiscBody hRr2 : Set _)
  let oneF : ambientArchSpace E.metric → ℝ≥0∞ := fun _ ↦ 1
  have hmeas_Pr2 : MeasurableSet Pr2 := (E.unitPolydiscBody hr2).isCompact.isClosed.measurableSet
  have hmeas_PRr2 : MeasurableSet PRr2 := (E.unitPolydiscBody hRr2).isCompact.isClosed.measurableSet
  have hpt : ∀ z : ambientArchSpace E.metric,
      (∑ s ∈ S, ((fun x ↦ E.archEmbed (s : V) + x) '' Pr2).indicator oneF z) ≤
        (T.card : ℝ≥0∞) * PRr2.indicator oneF z := by
    intro z
    classical
    by_cases hz : ∃ s₀ ∈ S, z ∈ (fun x ↦ E.archEmbed (s₀ : V) + x) '' Pr2
    · obtain ⟨s₀, hs₀S, y₀, hy₀, hzy₀⟩ := hz
      have hz_in : z ∈ PRr2 := by
        rw [← hzy₀]
        have hs₀P : E.archEmbed (s₀ : V) ∈ E.unitPolydiscBody hR.le :=
          (E.archEmbed_mem_unitPolydiscBody_iff hR.le s₀).mpr
            ((E.finite_smallSections R).mem_toFinset.mp hs₀S)
        exact add_mem_unitPolydiscBody_add E hR.le hr2 hs₀P hy₀
      rw [Set.indicator_of_mem hz_in, mul_one]
      let A : Finset E.lattice :=
        S.filter fun s ↦ z ∈ (fun x ↦ E.archEmbed (s : V) + x) '' Pr2
      have hcard : A.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun s ↦ s - s₀) (fun s hsA ↦ ?_)
          (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        obtain ⟨y, hy, hzy⟩ := (Finset.mem_filter.mp hsA).2
        refine Finset.mem_coe.mpr ((E.finite_smallSections r).mem_toFinset.mpr
          ((E.archEmbed_mem_unitPolydiscBody_iff hr.le (s - s₀)).mp ?_))
        have hsub_eq : E.archEmbed ((s - s₀ : E.lattice) : V) = y₀ - y := by
          rw [Submodule.coe_sub, map_sub]
          have hxy : E.archEmbed (s : V) + y = E.archEmbed (s₀ : V) + y₀ := hzy.trans hzy₀.symm
          exact eq_sub_of_add_eq (by
            rw [sub_add_eq_add_sub, hxy, add_sub_cancel_left])
        rw [hsub_eq]
        have hadd := (E.mem_unitPolydiscBody_iff (add_nonneg hr2 hr2) _).mp
          (sub_mem_unitPolydiscBody_add E hr2 hr2 hy₀ hy)
        refine (E.mem_unitPolydiscBody_iff hr.le _).mpr ⟨fun w ↦ by linarith [hadd.1 w], fun w ↦ by
          have := hadd.2 w; linarith [show Real.sqrt 2 * (r / 2 + r / 2) = Real.sqrt 2 * r by ring]⟩
      calc (∑ s ∈ S, ((fun x ↦ E.archEmbed (s : V) + x) '' Pr2).indicator oneF z)
          = (∑ _s ∈ A, (1 : ℝ≥0∞)) := by
              rw [← Finset.sum_filter_add_sum_filter_not S
                (fun s : E.lattice ↦ z ∈ (fun x ↦ E.archEmbed (s : V) + x) '' Pr2),
                Finset.sum_congr rfl fun s hs ↦ Set.indicator_of_mem (Finset.mem_filter.mp hs).2 _,
                Finset.sum_congr rfl fun s hs ↦
                  Set.indicator_of_notMem (Finset.mem_filter.mp hs).2 _,
                Finset.sum_const_zero, add_zero]
        _ = (A.card : ℝ≥0∞) := by simp
        _ ≤ (T.card : ℝ≥0∞) := Nat.cast_le.mpr hcard
    · push Not at hz
      rw [Finset.sum_congr rfl fun s hs ↦ Set.indicator_of_notMem (hz s hs) oneF,
        Finset.sum_const_zero]; exact bot_le
  have hint := lintegral_mono (μ := (volume : Measure (ambientArchSpace E.metric))) hpt
  have hmeas_tr : ∀ s ∈ S, Measurable
      (((fun x ↦ E.archEmbed (s : V) + x) '' Pr2).indicator oneF) := fun s _ ↦
    measurable_const.indicator
      ((MeasurableEquiv.addLeft (E.archEmbed (s : V))).measurableSet_image.mpr hmeas_Pr2)
  rw [lintegral_finsetSum _ hmeas_tr,
    lintegral_const_mul _ (measurable_const.indicator hmeas_PRr2),
    lintegral_indicator_const hmeas_PRr2, one_mul] at hint
  have htr_vol : ∀ s ∈ S, ∫⁻ z, ((fun x ↦ E.archEmbed (s : V) + x) '' Pr2).indicator oneF z =
      volume Pr2 := fun s _ ↦ by
    have hm_s : MeasurableSet ((fun x ↦ E.archEmbed (s : V) + x) '' Pr2) :=
      (MeasurableEquiv.addLeft (E.archEmbed (s : V))).measurableSet_image.mpr hmeas_Pr2
    dsimp only [oneF]
    rw [lintegral_indicator_const hm_s, one_mul, Set.image_add_left,
      MeasureTheory.measure_preimage_add]
  rw [Finset.sum_congr rfl htr_vol, Finset.sum_const, nsmul_eq_mul] at hint
  rw [show volume Pr2 = _ from E.volume_unitPolydiscBody hr2,
    show volume PRr2 = _ from E.volume_unitPolydiscBody hRr2,
    ← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_natCast T.card,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hint
  have hpf_pos : 0 < polydiscVolumeFactor K E.rank := polydiscVolumeFactor_pos K E.rank
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint
  rw [← E.smallSectionCount_eq_card_toFinset R, ← E.smallSectionCount_eq_card_toFinset r] at hreal
  have hle : (E.smallSectionCount R : ℝ) * (r / 2) ^ (Module.finrank ℚ K * E.rank) ≤
      (E.smallSectionCount r : ℝ) * (R + r / 2) ^ (Module.finrank ℚ K * E.rank) :=
    le_of_mul_le_mul_left (by linarith) hpf_pos
  have hr2_pow_pos : 0 < (r / 2) ^ (Module.finrank ℚ K * E.rank) := by positivity
  rw [show (2 * R + r) / r = (R + r / 2) / (r / 2) by field_simp [hr.ne'], div_pow,
    div_mul_eq_mul_div, le_div_iff₀ hr2_pow_pos]
  linarith

/-- Logarithmic form of `hermitianLattice_smallSectionCount_packing`. -/
theorem hermitianLattice_logSmallSectionCount_sub_le (E : HermitianLattice K V) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) :
    E.logSmallSectionCount R - E.logSmallSectionCount r ≤
      ((Module.finrank ℚ K * E.rank : ℕ) : ℝ) * Real.log ((2 * R + r) / r) := by
  have hpk := hermitianLattice_smallSectionCount_packing E hr hR
  have hposR : (0 : ℝ) < (E.smallSectionCount R : ℝ) := by
    exact_mod_cast E.smallSectionCount_pos hR.le
  have hposr : (0 : ℝ) < (E.smallSectionCount r : ℝ) := by
    exact_mod_cast E.smallSectionCount_pos hr.le
  have hrat_pos : 0 < (2 * R + r) / r := by positivity
  have hlog := Real.log_le_log hposR hpk
  rw [Real.log_mul (pow_pos hrat_pos _).ne' hposr.ne', Real.log_pow] at hlog
  rw [E.logSmallSectionCount_def, E.logSmallSectionCount_def]
  linarith

end PolydiscPackingAndStrictlySmall

namespace GradedHermitianSectionRing

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}
variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
variable [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]

/-- Logarithmic small-section count at constant-metric twist `c`:
$\log \#\{s \in H^0_n : \lVert s \rVert_{\sup} \le e^{n c}\}$. -/
@[expose] noncomputable def logSupSmallSectionCountAt (G : GradedHermitianSectionRing K d V)
    (n : ℕ) (c : ℝ) : ℝ :=
  Real.log (G.supSmallSectionCount n (Real.exp ((n : ℝ) * c)) : ℝ)

/-- At `c = 0`, `logSupSmallSectionCountAt` recovers `logSupSmallSectionCount`. -/
@[simp] theorem logSupSmallSectionCountAt_zero (G : GradedHermitianSectionRing K d V) (n : ℕ) :
    G.logSupSmallSectionCountAt n 0 = G.logSupSmallSectionCount n := by
  simp only [logSupSmallSectionCountAt, mul_zero, Real.exp_zero]; rfl

/-- Normalized degree-`(d + 1)` twisted arithmetic volume sequence at metric shift `c`. -/
@[expose] noncomputable def arithVolSeqAt (G : GradedHermitianSectionRing K d V)
    (c : ℝ) (n : ℕ) : ℝ :=
  G.logSupSmallSectionCountAt n c / ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ))

/-- At `c = 0`, `arithVolSeqAt` recovers `arithVolSeq`. -/
@[simp] theorem arithVolSeqAt_zero (G : GradedHermitianSectionRing K d V) (n : ℕ) :
    G.arithVolSeqAt 0 n = G.arithVolSeq n := by
  rw [arithVolSeqAt, logSupSmallSectionCountAt_zero]; rfl

/-- Real-valued twisted arithmetic volume $\widehat{\mathrm{vol}}(G, c)$ at metric shift `c`. -/
@[expose] noncomputable def arithVolAt (G : GradedHermitianSectionRing K d V) (c : ℝ) : ℝ :=
  Filter.limsup (G.arithVolSeqAt c) Filter.atTop

/-- At `c = 0`, `arithVolAt` recovers `arithVol`. -/
@[simp] theorem arithVolAt_zero (G : GradedHermitianSectionRing K d V) :
    G.arithVolAt 0 = G.arithVol := by
  rw [arithVolAt]; congr 1; exact funext G.arithVolSeqAt_zero

/-- Extended-real twisted arithmetic volume $\widehat{\mathrm{vol}}_{\mathrm{EReal}}(G, c)$. -/
@[expose] noncomputable def arithVolERealAt (G : GradedHermitianSectionRing K d V)
    (c : ℝ) : EReal :=
  Filter.limsup (fun n : ℕ ↦ (G.arithVolSeqAt c n : EReal)) Filter.atTop

/-- At `c = 0`, `arithVolERealAt` recovers `arithVolEReal`. -/
@[simp] theorem arithVolERealAt_zero (G : GradedHermitianSectionRing K d V) :
    G.arithVolERealAt 0 = G.arithVolEReal := by
  rw [arithVolERealAt]; congr 1; funext n; rw [G.arithVolSeqAt_zero]

/-- At least `1` small section (`0`) lies in `G.supSmallSections n R` for every `R ≥ 0`. -/
theorem one_le_supSmallSectionCount_of_nonneg (G : GradedHermitianSectionRing K d V)
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ G.supSmallSectionCount n R := by
  change 1 ≤ (G.supSmallSections n R).ncard
  rw [← Set.ncard_singleton (0 : (G.H0 n).lattice)]
  refine Set.ncard_le_ncard (Set.singleton_subset_iff.mpr ?_) (G.finite_supSmallSections n R)
  rw [mem_supSmallSections_iff, ZeroMemClass.coe_zero, G.supNorm_zero n]
  exact hR

/-- Monotonicity of `logSupSmallSectionCountAt` in the metric twist `c`. -/
theorem logSupSmallSectionCountAt_mono (G : GradedHermitianSectionRing K d V) (n : ℕ)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    G.logSupSmallSectionCountAt n c₁ ≤ G.logSupSmallSectionCountAt n c₂ := by
  have hexp : Real.exp ((n : ℝ) * c₁) ≤ Real.exp ((n : ℝ) * c₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n))
  have hsub : G.supSmallSections n (Real.exp ((n : ℝ) * c₁)) ⊆
      G.supSmallSections n (Real.exp ((n : ℝ) * c₂)) := fun _ hs ↦ hs.trans hexp
  refine Real.log_le_log ?_ ?_
  · exact_mod_cast G.one_le_supSmallSectionCount_of_nonneg n (Real.exp_pos _).le
  · exact_mod_cast Set.ncard_le_ncard hsub (G.finite_supSmallSections n _)

/-- **Quantitative Finite-Degree Twist-Shift Bound** for `GradedHermitianSectionRing`:
`h^0_sup(n, c + δ) - h^0_sup(n, c) ≤ [K:ℚ] * rk(H0 n) * (n * δ + 2 log(distort n) + log 3)`. -/
theorem logSupSmallSectionCountAt_add_sub_le (G : GradedHermitianSectionRing K d V)
    (n : ℕ) (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    G.logSupSmallSectionCountAt n (c + δ) - G.logSupSmallSectionCountAt n c ≤
      ((Module.finrank ℚ K * (G.H0 n).rank : ℕ) : ℝ) *
        ((n : ℝ) * δ + 2 * Real.log (G.distort n) + Real.log 3) := by
  have hd_ge1 : 1 ≤ G.distort n := G.one_le_distort n
  have hd_pos : 0 < G.distort n := lt_of_lt_of_le zero_lt_one hd_ge1
  let R : ℝ := G.distort n * Real.exp ((n : ℝ) * (c + δ))
  let r : ℝ := Real.exp ((n : ℝ) * c) / G.distort n
  have hR_pos : 0 < R := by positivity
  have hr_pos : 0 < r := by positivity
  have hsub_hi : G.supSmallSections n (Real.exp ((n : ℝ) * (c + δ))) ⊆
      (G.H0 n).smallSections R := fun s hs ↦
    ((G.H0 n).mem_smallSections R s).mpr fun w ↦
      (G.placeNorm_le_distort_supNorm n w (s : V n)).trans (mul_le_mul_of_nonneg_left hs hd_pos.le)
  have hsub_lo : (G.H0 n).smallSections r ⊆
      G.supSmallSections n (Real.exp ((n : ℝ) * c)) := fun s hs ↦
    (G.supNorm_le_distort n (s : V n) r (((G.H0 n).mem_smallSections r s).mp hs)).trans_eq
      (mul_div_cancel₀ _ hd_pos.ne')
  have hlog_hi : G.logSupSmallSectionCountAt n (c + δ) ≤ (G.H0 n).logSmallSectionCount R := by
    rw [logSupSmallSectionCountAt, (G.H0 n).logSmallSectionCount_def]
    refine Real.log_le_log
      (by exact_mod_cast G.one_le_supSmallSectionCount_of_nonneg n (Real.exp_pos _).le) ?_
    rw [(G.H0 n).smallSectionCount_def]
    exact_mod_cast Set.ncard_le_ncard hsub_hi ((G.H0 n).finite_smallSections R)
  have hlog_lo : (G.H0 n).logSmallSectionCount r ≤ G.logSupSmallSectionCountAt n c := by
    rw [logSupSmallSectionCountAt, (G.H0 n).logSmallSectionCount_def]
    refine Real.log_le_log (by exact_mod_cast (G.H0 n).smallSectionCount_pos hr_pos.le) ?_
    rw [(G.H0 n).smallSectionCount_def]
    exact_mod_cast Set.ncard_le_ncard hsub_lo (G.finite_supSmallSections n _)
  have hpack := hermitianLattice_logSmallSectionCount_sub_le (G.H0 n) hr_pos hR_pos
  have hratio : (2 * R + r) / r ≤ 3 * G.distort n ^ 2 * Real.exp ((n : ℝ) * δ) := by
    have hRr : R / r = G.distort n ^ 2 * Real.exp ((n : ℝ) * δ) := by
      dsimp only [R, r]; rw [mul_add, Real.exp_add]
      field_simp [hd_pos.ne', (Real.exp_pos _).ne']
    have hge1 : 1 ≤ G.distort n ^ 2 * Real.exp ((n : ℝ) * δ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd_ge1)
        (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hδ))
    rw [show (2 * R + r) / r = 2 * (R / r) + 1 by field_simp [hr_pos.ne'], hRr]; linarith
  have hlog_rat : Real.log ((2 * R + r) / r) ≤
      (n : ℝ) * δ + 2 * Real.log (G.distort n) + Real.log 3 := by
    have hle := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_pos hd_pos 2).ne', Real.log_pow, Real.log_exp] at hle
    push_cast at hle; linarith
  exact (show G.logSupSmallSectionCountAt n (c + δ) - G.logSupSmallSectionCountAt n c ≤
      (G.H0 n).logSmallSectionCount R - (G.H0 n).logSmallSectionCount r by linarith).trans
    (hpack.trans (mul_le_mul_of_nonneg_left hlog_rat (Nat.cast_nonneg _)))

/-- **Moriwaki's Constant-Twist Shift Bound on `GradedHermitianSectionRing`** (`d ≥ 1`):
`0 ≤ vol(G, c + δ) - vol(G, c) ≤ (d + 1) * [K:ℚ] * c₀ * δ`, yielding global `LipschitzWith`
continuity of `c ↦ G.arithVolAt c`. -/
theorem arithVolAt_lipschitz_of_dim_pos (G : GradedHermitianSectionRing K d V) (hd : 1 ≤ d)
    (hdist : Tendsto (fun n : ℕ ↦ Real.log (G.distort n) / (n : ℝ)) atTop (𝓝 0))
    (hbd : ∀ c : ℝ, atTop.IsBoundedUnder (· ≤ ·) (G.arithVolSeqAt c)) :
    (∀ (c : ℝ) {δ : ℝ}, 0 ≤ δ →
      0 ≤ G.arithVolAt (c + δ) - G.arithVolAt c ∧
        G.arithVolAt (c + δ) - G.arithVolAt c ≤
          ((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff * δ) ∧
      LipschitzWith
        ⟨((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) G.leadRankCoeff_nonneg⟩
        G.arithVolAt ∧
      Continuous G.arithVolAt := by
  have hlb : ∀ c : ℝ, atTop.IsBoundedUnder (· ≥ ·) (G.arithVolSeqAt c) := fun c ↦
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
      div_nonneg (Real.log_nonneg (by
        exact_mod_cast G.one_le_supSmallSectionCount_of_nonneg n (Real.exp_pos _).le))
        (by positivity))⟩
  have hstep : ∀ (c : ℝ) {δ : ℝ}, 0 ≤ δ →
      0 ≤ G.arithVolAt (c + δ) - G.arithVolAt c ∧
        G.arithVolAt (c + δ) - G.arithVolAt c ≤
          ((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff * δ := by
    intro c δ hδ
    have hmono : G.arithVolAt c ≤ G.arithVolAt (c + δ) :=
      Filter.limsup_le_limsup (Eventually.of_forall fun n ↦
        div_le_div_of_nonneg_right (G.logSupSmallSectionCountAt_mono n (by linarith))
          (by positivity)) (hlb c).isCoboundedUnder_le (hbd (c + δ))
    let err : ℕ → ℝ := fun n ↦
      ((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
        ((d.factorial : ℝ) * ((G.H0 n).rank : ℝ) / (n : ℝ) ^ d) *
        (δ + 2 * (Real.log (G.distort n) / (n : ℝ)) + Real.log 3 / (n : ℝ))
    have herr_lim : Tendsto err atTop
        (𝓝 (((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff * δ)) := by
      have h1 := (G.tendsto_rank_div_pow hd).const_mul
        (((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ))
      have h2 : Tendsto (fun n : ℕ ↦
          δ + 2 * (Real.log (G.distort n) / (n : ℝ)) + Real.log 3 / (n : ℝ)) atTop (𝓝 δ) := by
        simpa using ((tendsto_const_nhds (x := δ)).add (hdist.const_mul 2)).add
          (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3))
      simpa [err, mul_assoc] using h1.mul h2
    have hev_le : ∀ᶠ n : ℕ in atTop, G.arithVolSeqAt (c + δ) n ≤ G.arithVolSeqAt c n + err n := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      have hfac1_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hdiff := G.logSupSmallSectionCountAt_add_sub_le n c hδ
      rw [arithVolSeqAt, arithVolSeqAt, div_div_eq_mul_div, div_div_eq_mul_div]
      have hmul := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdiff hfac1_pos.le) (pow_pos hn_pos (d + 1)).le
      have herr_eq : (((Module.finrank ℚ K * (G.H0 n).rank : ℕ) : ℝ) *
          ((n : ℝ) * δ + 2 * Real.log (G.distort n) + Real.log 3)) *
          ((d + 1).factorial : ℝ) / (n : ℝ) ^ (d + 1) = err n := by
        dsimp only [err]
        rw [Nat.cast_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        field_simp [hn_pos.ne', (pow_pos hn_pos d).ne', hfac_pos.ne']
      rw [sub_mul, sub_div] at hmul; linarith
    have hupper : G.arithVolAt (c + δ) ≤
        G.arithVolAt c + ((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff * δ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let M : ℝ := ((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff * δ + ε
      have hgt : ((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff * δ < M := by
        dsimp only [M]; linarith
      have hcomb : ∀ᶠ n : ℕ in atTop, G.arithVolSeqAt (c + δ) n ≤ G.arithVolSeqAt c n + M :=
        (hev_le.and (herr_lim.eventually (gt_mem_nhds hgt))).mono fun _ ⟨h1, h2⟩ ↦ by linarith
      have hsub_le : G.arithVolAt (c + δ) - M ≤ G.arithVolAt c := by
        conv_rhs => rw [arithVolAt, Filter.limsup_eq]
        refine le_csInf ?_ fun B hB ↦ ?_
        · obtain ⟨B₀, hB₀⟩ := hbd c; exact ⟨B₀, eventually_map.mp hB₀⟩
        · have hBM : G.arithVolAt (c + δ) ≤ B + M :=
            Filter.limsup_le_of_le (hlb (c + δ)).isCoboundedUnder_le
              ((hcomb.and hB).mono fun _ ⟨h1, h2⟩ ↦ by linarith)
          linarith
      dsimp only [M] at hsub_le; linarith
    exact ⟨sub_nonneg.mpr hmono, by linarith⟩
  have hlip : LipschitzWith
      ⟨((d + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * G.leadRankCoeff,
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) G.leadRankCoeff_nonneg⟩
      G.arithVolAt := by
    refine LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total c₁ c₂ with hle | hle
    · have hb := hstep c₁ (sub_nonneg.mpr hle); rw [add_sub_cancel] at hb
      rw [abs_sub_comm, abs_of_nonneg hb.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hb.2
    · have hb := hstep c₂ (sub_nonneg.mpr hle); rw [add_sub_cancel] at hb
      rw [abs_of_nonneg hb.1, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hb.2
  exact ⟨hstep, hlip, hlip.continuous⟩

end GradedHermitianSectionRing

/-- **Moriwaki's Existence of Strictly Small Sections for Arithmetically Big Line Bundles**:
for any graded Hermitian section ring `G` of relative dimension `d` over a number field `K` with
subexponential distortion `log(distort n) / n → 0` and strictly positive arithmetic volume
`0 < G.arithVol`, there exist `δ > 0` and `α > 0` such that infinitely many degrees `n ≥ 1`
admit at least `exp(α n^(d + 1))` sections with `‖s‖_sup ≤ exp(-δ n) < 1`, and in particular a
nonzero strictly small section `0 ≠ s ∈ H^0_n` satisfying `G.supNorm n s < 1`. -/
theorem moriwaki_big_smallSections_exists
    {K : Type*} [Field K] [NumberField K] {d : ℕ}
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
    (G : GradedHermitianSectionRing K d V)
    (hdist : Tendsto (fun n : ℕ ↦ Real.log (G.distort n) / (n : ℝ)) atTop (𝓝 0))
    (hbig : 0 < G.arithVol) :
    ∃ δ > 0, ∃ α > 0, ∃ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      Real.exp (α * (n : ℝ) ^ (d + 1)) ≤
        (G.supSmallSectionCount n (Real.exp (-δ * (n : ℝ))) : ℝ) ∧
      ∃ s : (G.H0 n).lattice, (s : V n) ≠ 0 ∧ G.supNorm n (s : V n) < 1 := by
  have hfreq0 : ∃ᶠ n : ℕ in atTop, G.arithVol / 2 < G.arithVolSeq n := by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    have hlb : atTop.IsBoundedUnder (· ≥ ·) G.arithVolSeq :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
        div_nonneg (G.logSupSmallSectionCount_nonneg n) (by positivity))⟩
    have hle : G.arithVol ≤ G.arithVol / 2 :=
      Filter.limsup_le_of_le hlb.isCoboundedUnder_le (hnot.mono fun _ hn ↦ le_of_not_gt hn)
    linarith
  let A : ℝ := G.leadRankCoeff / (d.factorial : ℝ) + G.rankErrConst + 1
  have hA_pos : 0 < A := by
    have := div_nonneg G.leadRankCoeff_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial)
    have := G.rankErrConst_nonneg; dsimp only [A]; linarith
  let Kdeg : ℝ := (Module.finrank ℚ K : ℝ)
  have hKdeg_pos : 0 < Kdeg := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hfac1_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let Lc : ℝ := ((d + 1).factorial : ℝ) * Kdeg * A
  have hLc_pos : 0 < Lc := by positivity
  let δ : ℝ := G.arithVol / (8 * Lc); have hδ_pos : 0 < δ := by positivity
  let α : ℝ := G.arithVol / (4 * ((d + 1).factorial : ℝ)); have hα_pos : 0 < α := by positivity
  have herr_lim : Tendsto (fun n : ℕ ↦
      Lc * (2 * (Real.log (G.distort n) / (n : ℝ)) + Real.log 3 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((hdist.const_mul 2).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3))).const_mul Lc
  have hev_shift : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ G.arithVolSeq n - G.arithVolSeqAt (-δ) n ≤ G.arithVol / 4 := by
    filter_upwards [eventually_ge_atTop 1,
      herr_lim.eventually (gt_mem_nhds (show 0 < G.arithVol / 8 by linarith))] with n hn1 herr
    refine ⟨hn1, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hrk_le : ((G.H0 n).rank : ℝ) ≤ A * (n : ℝ) ^ d := (G.rank_le_linear_pow hn1).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith) (pow_pos hn_pos d).le)
    have hsh := G.logSupSmallSectionCountAt_add_sub_le n (-δ) hδ_pos.le
    rw [neg_add_cancel, G.logSupSmallSectionCountAt_zero, Nat.cast_mul] at hsh
    have hterm_nn : 0 ≤ (n : ℝ) * δ + 2 * Real.log (G.distort n) + Real.log 3 := by
      have := Real.log_nonneg (G.one_le_distort n)
      have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); positivity
    have hbound := hsh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrk_le hKdeg_pos.le) hterm_nn)
    change G.logSupSmallSectionCount n / ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)) -
        G.logSupSmallSectionCountAt n (-δ) / ((n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)) ≤
      G.arithVol / 4
    rw [← sub_div, div_div_eq_mul_div, div_le_iff₀ (pow_pos hn_pos (d + 1))]
    have hcalc : (G.logSupSmallSectionCount n - G.logSupSmallSectionCountAt n (-δ)) *
        ((d + 1).factorial : ℝ) ≤
        (Lc * δ + Lc * (2 * (Real.log (G.distort n) / (n : ℝ)) + Real.log 3 / (n : ℝ))) *
          (n : ℝ) ^ (d + 1) :=
      (mul_le_mul_of_nonneg_right hbound hfac1_pos.le).trans_eq (by
        dsimp only [Lc]; rw [pow_succ]; field_simp [hn_pos.ne']; ring)
    have hLcδ : Lc * δ = G.arithVol / 8 := by dsimp only [δ]; field_simp [hLc_pos.ne']
    nlinarith [pow_pos hn_pos (d + 1)]
  refine ⟨δ, hδ_pos, α, hα_pos, (hfreq0.and_eventually hev_shift).mono fun n ⟨hgt, hn1, hsh⟩ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hvol_pos : G.arithVol / 4 < G.arithVolSeqAt (-δ) n := by linarith
  have hlog_ge : α * (n : ℝ) ^ (d + 1) < G.logSupSmallSectionCountAt n (-δ) := by
    rw [GradedHermitianSectionRing.arithVolSeqAt, div_div_eq_mul_div,
      lt_div_iff₀ (pow_pos hn_pos (d + 1))] at hvol_pos
    dsimp only [α]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 4 * ((d + 1).factorial : ℝ))]; linarith
  have hcnt_pos : (0 : ℝ) < (G.supSmallSectionCount n (Real.exp (-δ * (n : ℝ))) : ℝ) := by
    exact_mod_cast G.one_le_supSmallSectionCount_of_nonneg n (Real.exp_pos _).le
  have hexp_le : Real.exp (α * (n : ℝ) ^ (d + 1)) ≤
      (G.supSmallSectionCount n (Real.exp (-δ * (n : ℝ))) : ℝ) := by
    have he := Real.exp_le_exp.mpr hlog_ge.le
    rwa [GradedHermitianSectionRing.logSupSmallSectionCountAt,
      show (n : ℝ) * (-δ) = -δ * (n : ℝ) by ring, Real.exp_log hcnt_pos] at he
  have hcard_gt : 1 < G.supSmallSectionCount n (Real.exp (-δ * (n : ℝ))) := by
    exact_mod_cast (Real.one_lt_exp_iff.mpr (by positivity)).trans_le hexp_le
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (Set.one_lt_ncard (G.finite_supSmallSections n (Real.exp (-δ * (n : ℝ))))).mp hcard_gt
  have hexp_lt1 : Real.exp (-δ * (n : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨hn1, hexp_le, ?_⟩
  by_cases ha0 : (a : V n) = 0
  · exact ⟨b, fun hb0 ↦ hab (Subtype.ext (ha0.trans hb0.symm)), lt_of_le_of_lt hb hexp_lt1⟩
  · exact ⟨a, ha0, lt_of_le_of_lt ha hexp_lt1⟩

/-- **Moriwaki Strictly Small Sections on an `ArithmeticSectionTower`**:
when `0 < T.arithVolume 0` on a finite-volume tower of arithmetic dimension `d + 1`, there exists
`δ > 0` such that infinitely many levels `m ≥ 1` admit a nonzero section `s : sec m` with
`T.archNorm m s ≤ exp(-m δ) < 1`. -/
theorem moriwaki_big_smallSections_exists_of_tower {d : ℕ} {sec : ℕ → Type*}
    [∀ m, AddCommGroup (sec m)] (T : ArithmeticSectionTower (d + 1) sec)
    (hfin : ∀ c : ℝ, T.ennrealArithVolume c ≠ ⊤) (hbig : 0 < T.arithVolume 0) :
    ∃ δ > 0, 0 < T.arithVolume (-δ) ∧ ∃ᶠ m : ℕ in atTop,
      1 ≤ m ∧ ∃ s : sec m, s ≠ 0 ∧ T.archNorm m s ≤ Real.exp (-(m : ℝ) * δ) ∧
        T.archNorm m s < 1 := by
  let L : ℝ := ((d + 1 : ℕ) : ℝ) * T.upperGeomVol + 1
  have hL_pos : 0 < L := by have := T.upperGeomVol_nonneg; dsimp only [L]; positivity
  let δ : ℝ := T.arithVolume 0 / (2 * L); have hδ_pos : 0 < δ := by positivity
  have hlip := T.abs_arithVolume_sub_le (Nat.succ_pos d) hfin 0 (-δ)
  rw [sub_neg_eq_add, zero_add, abs_of_pos hδ_pos] at hlip
  have hvol_pos : 0 < T.arithVolume (-δ) := by
    have h1 := (abs_le.mp hlip).2
    have h2 : ((d + 1 : ℕ) : ℝ) * T.upperGeomVol * δ ≤ L * δ :=
      mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) hδ_pos.le
    have h3 : L * δ = T.arithVolume 0 / 2 := by dsimp only [δ]; field_simp [hL_pos.ne']
    linarith
  have hfreq : ∃ᶠ m : ℕ in atTop,
      0 < T.arithH0 m (-δ) * (((d + 1).factorial : ℕ) : ℝ) / (m : ℝ) ^ (d + 1) := by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    have hzero : T.ennrealArithVolume (-δ) ≤ 0 :=
      Filter.limsup_le_of_le (by isBoundedDefault) (hnot.mono fun _ hm ↦
        ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hm) |>.le)
    have hle0 : T.arithVolume (-δ) ≤ 0 :=
      ENNReal.toReal_le_of_le_ofReal le_rfl (by simpa using hzero)
    linarith
  refine ⟨δ, hδ_pos, hvol_pos, (hfreq.and_eventually (eventually_ge_atTop 1)).mono
    fun m ⟨hpos, hm1⟩ ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hh0_pos : 0 < T.arithH0 m (-δ) :=
    (mul_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp
      ((div_pos_iff_of_pos_right (pow_pos hm_pos (d + 1))).mp hpos)
  have hcard_gt : 1 < Nat.card (T.smallSections m (-δ)) := by
    by_contra hle; push Not at hle; rw [T.arithH0_def] at hh0_pos
    linarith [Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hle)]
  have hncard : 1 < (T.smallSections m (-δ)).ncard := by rwa [Nat.card_coe_set_eq] at hcard_gt
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (T.finite_smallSections_at m (-δ))).mp hncard
  have hexp_lt1 : Real.exp (-(m : ℝ) * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨hm1, ?_⟩
  by_cases ha0 : a = 0
  · have hb' : T.archNorm m b ≤ Real.exp (-(m : ℝ) * δ) := by
      simpa [neg_mul] using T.mem_smallSections_iff.mp hb
    exact ⟨b, fun hb0 ↦ hab (ha0.trans hb0.symm), hb', lt_of_le_of_lt hb' hexp_lt1⟩
  · have ha' : T.archNorm m a ≤ Real.exp (-(m : ℝ) * δ) := by
      simpa [neg_mul] using T.mem_smallSections_iff.mp ha
    exact ⟨a, ha0, ha', lt_of_le_of_lt ha' hexp_lt1⟩

/-! ### Section 2: Moriwaki's Continuity on $\widehat{\mathrm{Pic}}_{\mathbb{R}}(\mathcal{X})$ -/

section MoriwakiVolumeContinuity

variable {d : ℕ} {P PK : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

/-- Predicate characterizing an arithmetic volume functional `vol : P → ℝ` compatible with an
`ArakelovIntersectionPairing d P PK` and a pointed pseudo-effective cone `effCone`:
`nefCone ⊆ effCone`, nonnegativity, degree-`(d + 1)` positive homogeneity, `effCone`-monotonicity,
and agreement with `S.selfIntersection` on `S.nefCone`. -/
structure IsMoriwakiVolume (S : ArakelovIntersectionPairing d P PK)
    (effCone : PointedCone ℝ P) (vol : P → ℝ) : Prop where
  /-- Every semipositive nef class is pseudo-effective. -/
  nef_le_eff : ∀ {L : P}, L ∈ S.nefCone → L ∈ effCone
  /-- Arithmetic volume is everywhere nonnegative. -/
  vol_nonneg : ∀ L : P, 0 ≤ vol L
  /-- Positive homogeneity of degree `d + 1`: `vol (t • L) = t^(d + 1) * vol L` for `0 ≤ t`. -/
  vol_homog : ∀ {t : ℝ}, 0 ≤ t → ∀ L : P, vol (t • L) = t ^ (d + 1) * vol L
  /-- Monotonicity along the effective cone: `L₂ - L₁ ∈ effCone → vol L₁ ≤ vol L₂`. -/
  vol_mono : ∀ {L₁ L₂ : P}, L₂ - L₁ ∈ effCone → vol L₁ ≤ vol L₂
  /-- Agreement with top arithmetic self-intersection on the semipositive nef cone. -/
  vol_eq_selfIntersection_of_nef : ∀ {L : P}, L ∈ S.nefCone → vol L = S.selfIntersection L

/-- Conjunction characterization of `IsMoriwakiVolume`. -/
theorem isMoriwakiVolume_iff (S : ArakelovIntersectionPairing d P PK)
    (effCone : PointedCone ℝ P) (vol : P → ℝ) :
    IsMoriwakiVolume S effCone vol ↔
      (∀ {L : P}, L ∈ S.nefCone → L ∈ effCone) ∧
      (∀ L : P, 0 ≤ vol L) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ L : P, vol (t • L) = t ^ (d + 1) * vol L) ∧
      (∀ {L₁ L₂ : P}, L₂ - L₁ ∈ effCone → vol L₁ ≤ vol L₂) ∧
      (∀ {L : P}, L ∈ S.nefCone → vol L = S.selfIntersection L) :=
  ⟨fun h ↦ ⟨h.nef_le_eff, h.vol_nonneg, h.vol_homog, h.vol_mono,
      h.vol_eq_selfIntersection_of_nef⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- The arithmetic volume of the trivial line bundle `0` vanishes. -/
theorem IsMoriwakiVolume.vol_zero {S : ArakelovIntersectionPairing d P PK}
    {effCone : PointedCone ℝ P} {vol : P → ℝ} (hvol : IsMoriwakiVolume S effCone vol) :
    vol 0 = 0 := by
  simpa using hvol.vol_homog le_rfl (0 : P)

end MoriwakiVolumeContinuity

section MoriwakiVolumeContinuityNormed

/-- **Local Lipschitz Continuity on the Arithmetic Big Cone** (`interior effCone`): requires only
`IsMoriwakiVolume` (no slice-bound assumption). -/
theorem moriwaki_arithmeticVolume_locallyLipschitzOn_bigCone
    {d : ℕ} {P PK : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommGroup PK] [Module ℝ PK]
    (S : ArakelovIntersectionPairing d P PK) (effCone : PointedCone ℝ P) (vol : P → ℝ)
    (hvol : IsMoriwakiVolume S effCone vol) :
    LocallyLipschitzOn (interior (effCone : Set P)) vol ∧
      ContinuousOn vol (interior (effCone : Set P)) ∧
      ∀ {L : P}, L ∈ interior (effCone : Set P) → ∀ B : P,
        Tendsto (fun ε : ℝ ↦ vol (L + ε • B)) (𝓝[>] 0) (𝓝 (vol L)) :=
  ⟨locallyLipschitzOn_bigCone effCone hvol.vol_nonneg
      (fun _ _ h ↦ hvol.vol_mono h) (fun _ ht x ↦ hvol.vol_homog ht x),
    continuousOn_bigCone effCone hvol.vol_nonneg
      (fun _ _ h ↦ hvol.vol_mono h) (fun _ ht x ↦ hvol.vol_homog ht x),
    fun hL B ↦ tendsto_right_perturbation_of_mem_interior effCone hvol.vol_nonneg
      (fun _ _ h ↦ hvol.vol_mono h) (fun _ ht x ↦ hvol.vol_homog ht x) hL B⟩

/-- **Moriwaki's Global Continuity Theorem on $\widehat{\mathrm{Pic}}_{\mathbb{R}}(\mathcal{X})$**
(Moriwaki 2009, Theorem 5.4): any arithmetic volume functional `vol` satisfying `IsMoriwakiVolume`
with an interior ample class `A` (`closedBall A r ⊆ effCone`, `r > 0`) and Moriwaki's polynomial
ample-slice increment bound `vol(L + δ • A) - vol L ≤ M δ (‖L‖ + δ)^d` is globally continuous and
locally Lipschitz on all of `P`, continuous along every affine ray, and vanishes on
`frontier effCone` whenever it vanishes outside `effCone`. -/
theorem moriwaki_arithmeticVolume_continuous
    {d : ℕ} {P PK : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommGroup PK] [Module ℝ PK]
    (S : ArakelovIntersectionPairing d P PK) (effCone : PointedCone ℝ P) (vol : P → ℝ)
    (hvol : IsMoriwakiVolume S effCone vol)
    {A : P} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hball : Metric.closedBall A r ⊆ (effCone : Set P))
    (hslice : ∀ (L : P) (δ : ℝ), 0 ≤ δ →
      vol (L + δ • A) - vol L ≤ M * δ * (‖L‖ + δ) ^ d) :
    Continuous vol ∧ LocallyLipschitz vol ∧
      (∀ L B : P, Tendsto (fun ε : ℝ ↦ vol (L + ε • B)) (𝓝 0) (𝓝 (vol L))) ∧
      ((∀ L : P, L ∉ (effCone : Set P) → vol L = 0) →
        ∀ L ∈ frontier (effCone : Set P), vol L = 0) := by
  have hcont : Continuous vol :=
    continuous_of_twist_slice (n := d + 1) effCone (fun _ _ h ↦ hvol.vol_mono h) hr hM hball hslice
  have hloc : LocallyLipschitz vol :=
    locallyLipschitz_of_twist_slice (n := d + 1) effCone
      (fun _ _ h ↦ hvol.vol_mono h) hr hM hball hslice
  refine ⟨hcont, hloc, fun L B ↦ ?_, fun hvan _ hz ↦
    eq_zero_of_mem_frontier_of_twist_slice (n := d + 1) effCone
      (fun _ _ h ↦ hvol.vol_mono h) hr hM hball hslice hvan hz⟩
  have hray : Continuous (fun ε : ℝ ↦ L + ε • B) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa [Function.comp_def] using (hcont.comp hray).tendsto 0

end MoriwakiVolumeContinuityNormed

/-! ### Section 3: Arithmetic Brunn--Minkowski Inequality and Log-Concavity -/

section BrunnMinkowskiAndLogConcavity

/-- The arithmetic Brunn--Minkowski $(1 / (d + 1))$-superadditivity property of a volume functional
`vol : P → ℝ` on a cone `C : Set P`. -/
def IsArithBrunnMinkowski {P : Type*} [AddCommGroup P] (d : ℕ) (C : Set P) (vol : P → ℝ) : Prop :=
  ∀ L₁ ∈ C, ∀ L₂ ∈ C,
    (vol L₁) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) + (vol L₂) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
      (vol (L₁ + L₂)) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))

/-- Characterization of `IsArithBrunnMinkowski`. -/
theorem isArithBrunnMinkowski_iff {P : Type*} [AddCommGroup P] (d : ℕ) (C : Set P)
    (vol : P → ℝ) :
    IsArithBrunnMinkowski d C vol ↔
      ∀ L₁ ∈ C, ∀ L₂ ∈ C,
        (vol L₁) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) + (vol L₂) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
          (vol (L₁ + L₂)) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := Iff.rfl

variable {d : ℕ} {P PK : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

/-- **Arithmetic Brunn--Minkowski on Ample and Nef Cones from Ample-Polarized Arithmetic Hodge
Index**: given an ample subset `Ample ⊆ S.nefCone` and `H : P` satisfying `X + ε • H ∈ Ample` for
every `X ∈ S.nefCone` and `ε > 0`, if every `Ample`-polarized bilinear slice satisfies
`HasArithHodgeIndexAt` at `L`, then `S.selfIntersection` satisfies `IsArithBrunnMinkowski` on
`Ample` and, by the continuity perturbation limit `ε → 0+`, on the full nef cone `S.nefCone`. -/
theorem selfIntersection_brunnMinkowski_of_polarizedHodgeIndex {m : ℕ}
    (S : ArakelovIntersectionPairing (m + 1) P PK)
    (Ample : Set P) (H : P)
    (hAmple_sub : Ample ⊆ (S.nefCone : Set P))
    (hPert : ∀ X ∈ S.nefCone, ∀ ε : ℝ, 0 < ε → X + ε • H ∈ Ample)
    (hpol : ∀ L ∈ Ample, ∀ M ∈ Ample, ∀ k, 1 ≤ k → k ≤ m + 1 →
      HasArithHodgeIndexAt
        (polarizedBilinForm S.B (fun i : Fin m ↦ if (i : ℕ) < k - 1 then L else M)) L) :
    IsArithBrunnMinkowski (m + 1) Ample S.selfIntersection ∧
      IsArithBrunnMinkowski (m + 1) (S.nefCone : Set P) S.selfIntersection := by
  have hBM_ample : IsArithBrunnMinkowski (m + 1) Ample S.selfIntersection := by
    intro L hL M hM
    have hnn : ∀ k ≤ m + 2, 0 ≤ mixedIntersectionSeq S.B L M k := fun k _ ↦
      (S.nefCone_pairing_and_mixedPair L M).2.2.2.2.2 (hAmple_sub hL) (hAmple_sub hM) k
    exact arithBrunnMinkowski_of_polarizedHodgeIndex S.isPairing.isSymmetric L M hnn
      (hpol L hL M hM)
  refine ⟨hBM_ample, fun L hL M hM ↦ ?_⟩
  let p : ℝ := (1 : ℝ) / (((m + 1) + 1 : ℕ) : ℝ)
  have hp : 0 ≤ p := by positivity
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcont_rpow : Continuous fun x : ℝ ↦ x ^ p := continuous_id.rpow_const fun _ ↦ Or.inr hp
  have hlim : ∀ X A : P,
      Tendsto (fun n : ℕ ↦ (S.selfIntersection (X + ε n • A)) ^ p) atTop
        (𝓝 ((S.selfIntersection X) ^ p)) := fun X A ↦
    (hcont_rpow.tendsto _).comp
      ((S.selfIntersection_superadd_and_tendsto_amplePerturb X X A).2.comp hε_lim)
  refine le_of_tendsto_of_tendsto ((hlim L H).add (hlim M H)) (hlim (L + M) ((2 : ℝ) • H))
    (Eventually.of_forall fun n ↦ ?_)
  have hεn : 0 < ε n := by dsimp only [ε]; positivity
  have hsum_eq : (L + ε n • H) + (M + ε n • H) = (L + M) + ε n • ((2 : ℝ) • H) := by module
  simpa only [hsum_eq] using hBM_ample _ (hPert L hL (ε n) hεn) _ (hPert M hM (ε n) hεn)

/-- **Extension of Arithmetic Brunn--Minkowski from the Nef Cone to the Effective/Big Cone** via
Fujita / positive-intersection nef-minorant suprema (`ArithIntersectionCone.arakelovVol`). -/
theorem arakelovVol_brunnMinkowski_of_nef (C : ArithIntersectionCone (d + 1) P)
    (hnef : IsArithBrunnMinkowski d (C.nefCone : Set P) C.selfInter) :
    IsArithBrunnMinkowski d {L : P | C.HasNefMinorant L} C.arakelovVol := by
  intro L₁ hL₁ L₂ hL₂
  let p : ℝ := (1 : ℝ) / ((d + 1 : ℕ) : ℝ)
  have hp : 0 < p := by positivity
  have hp_inv : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
  have hself_nn : ∀ A ∈ C.nefCone, 0 ≤ C.selfInter A := fun A hA ↦ by
    rw [C.selfInter_apply]; exact C.inter_nef_nonneg (fun _ ↦ A) (fun _ ↦ hA)
  have hpair : ∀ A₁ ∈ C.nefCone, C.EffLe A₁ L₁ → ∀ A₂ ∈ C.nefCone, C.EffLe A₂ L₂ →
      (C.selfInter A₁) ^ p + (C.selfInter A₂) ^ p ≤ (C.arakelovVol (L₁ + L₂)) ^ p := by
    intro A₁ hA₁ h1 A₂ hA₂ h2
    have hsum_nef : A₁ + A₂ ∈ C.nefCone := C.nefCone.add_mem hA₁ hA₂
    have hle_vol : C.selfInter (A₁ + A₂) ≤ C.arakelovVol (L₁ + L₂) :=
      C.selfInter_le_arakelovVol hsum_nef (C.effLe_add h1 h2)
    exact (hnef A₁ hA₁ A₂ hA₂).trans (Real.rpow_le_rpow (hself_nn _ hsum_nef) hle_vol hp.le)
  have hvol_rpow_le : ∀ {L : P} {B : ℝ}, C.HasNefMinorant L →
      (∀ A ∈ C.nefCone, C.EffLe A L → (C.selfInter A) ^ p ≤ B) →
      (C.arakelovVol L) ^ p ≤ B := fun {L B} hL hbound ↦ by
    obtain ⟨A₀, hA₀, h0⟩ := (C.hasNefMinorant_iff L).mp hL
    have hB_nn : 0 ≤ B := (Real.rpow_nonneg (hself_nn A₀ hA₀) p).trans (hbound A₀ hA₀ h0)
    have hle : C.arakelovVol L ≤ B ^ ((d + 1 : ℕ) : ℝ) := by
      rw [C.arakelovVol_eq_sSup L]
      refine csSup_le ⟨C.selfInter A₀, A₀, hA₀, h0, rfl⟩ ?_
      rintro _ ⟨A, hA, hAL, rfl⟩
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hself_nn A hA) p)
        (hbound A hA hAL) hp_inv.le
      rwa [← Real.rpow_mul (hself_nn A hA), one_div_mul_cancel hp_inv.ne', Real.rpow_one] at hpow
    have hrp := Real.rpow_le_rpow (C.arakelovVol_nonneg L) hle hp.le
    rwa [← Real.rpow_mul hB_nn, mul_one_div_cancel hp_inv.ne', Real.rpow_one] at hrp
  have h1 : ∀ A₁ ∈ C.nefCone, C.EffLe A₁ L₁ →
      (C.selfInter A₁) ^ p + (C.arakelovVol L₂) ^ p ≤ (C.arakelovVol (L₁ + L₂)) ^ p :=
    fun A₁ hA₁ h1 ↦ by
      have hle2 := hvol_rpow_le (B := (C.arakelovVol (L₁ + L₂)) ^ p - (C.selfInter A₁) ^ p)
        hL₂ fun A₂ hA₂ h2 ↦ by linarith [hpair A₁ hA₁ h1 A₂ hA₂ h2]
      linarith
  have hle1 := hvol_rpow_le (B := (C.arakelovVol (L₁ + L₂)) ^ p - (C.arakelovVol L₂) ^ p)
    hL₁ fun A₁ hA₁ h1' ↦ by linarith [h1 A₁ hA₁ h1']
  linarith

/-- **$(1 / (d + 1))$-Concavity of Arithmetic Volume** on the pseudo-effective cone `effCone`
from `IsMoriwakiVolume` and `IsArithBrunnMinkowski`. -/
theorem moriwaki_arithmeticVolume_rpow_concaveOn
    (S : ArakelovIntersectionPairing d P PK) (effCone : PointedCone ℝ P) (vol : P → ℝ)
    (hvol : IsMoriwakiVolume S effCone vol)
    (hBM : IsArithBrunnMinkowski d (effCone : Set P) vol) :
    ConcaveOn ℝ (effCone : Set P) (fun L ↦ (vol L) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  refine ⟨effCone.convex, fun L₁ hL₁ L₂ hL₂ a b ha hb _ ↦ ?_⟩
  have h1 : a • L₁ ∈ (effCone : Set P) := effCone.smul_mem ha hL₁
  have h2 : b • L₂ ∈ (effCone : Set P) := effCone.smul_mem hb hL₂
  have hp_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hscale : ∀ (t : ℝ) (L : P), 0 ≤ t →
      (vol (t • L)) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) =
        t * (vol L) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) := fun t L ht ↦ by
    rw [hvol.vol_homog ht L, Real.mul_rpow (pow_nonneg ht _) (hvol.vol_nonneg L),
      ← Real.rpow_natCast t (d + 1), ← Real.rpow_mul ht,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hbm := hBM (a • L₁) h1 (b • L₂) h2
  rw [hscale a L₁ ha, hscale b L₂ hb] at hbm
  simpa [smul_eq_mul] using hbm

private lemma pow_add_pow_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ n : ℕ, 1 ≤ n → x ^ n + y ^ n ≤ (x + y) ^ n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := pow_add_pow_le_add_pow hx hy (n + 1) (Nat.succ_pos n)
      have h1 : x ^ (n + 2) + y ^ (n + 2) ≤ (x + y) * (x ^ (n + 1) + y ^ (n + 1)) := by
        rw [pow_succ' x (n + 1), pow_succ' y (n + 1)]
        nlinarith [pow_nonneg hx (n + 1), pow_nonneg hy (n + 1)]
      exact h1.trans ((mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)).trans_eq
        (pow_succ' (x + y) (n + 1)).symm)

/-- **Moriwaki--Yuan--Chen Log-Concavity of Arithmetic Volume on
$\widehat{\mathrm{Pic}}_{\mathbb{R}}(\mathcal{X})$**: multiplicative log-concavity
`vol(L₁)^a * vol(L₂)^b ≤ vol(a • L₁ + b • L₂)`, concavity of `L ↦ log (vol L)` on the
positive-volume big cone, superadditivity `vol L₁ + vol L₂ ≤ vol (L₁ + L₂)`, and convexity of the
arithmetic big cone `{L ∈ effCone | 0 < vol L}`. -/
theorem moriwaki_arithmeticVolume_logConcave
    (S : ArakelovIntersectionPairing d P PK) (effCone : PointedCone ℝ P) (vol : P → ℝ)
    (hvol : IsMoriwakiVolume S effCone vol)
    (hBM : IsArithBrunnMinkowski d (effCone : Set P) vol) :
    (∀ L₁ ∈ effCone, ∀ L₂ ∈ effCone, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (vol L₁) ^ a * (vol L₂) ^ b ≤ vol (a • L₁ + b • L₂)) ∧
      ConcaveOn ℝ {L : P | L ∈ effCone ∧ 0 < vol L} (fun L ↦ Real.log (vol L)) ∧
      (∀ L₁ ∈ effCone, ∀ L₂ ∈ effCone, vol L₁ + vol L₂ ≤ vol (L₁ + L₂)) ∧
      Convex ℝ {L : P | L ∈ effCone ∧ 0 < vol L} := by
  have hconc := moriwaki_arithmeticVolume_rpow_concaveOn S effCone vol hvol hBM
  have hp_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  let p : ℝ := (1 : ℝ) / ((d + 1 : ℕ) : ℝ)
  have hmul : ∀ L₁ ∈ effCone, ∀ L₂ ∈ effCone, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (vol L₁) ^ a * (vol L₂) ^ b ≤ vol (a • L₁ + b • L₂) := by
    intro L₁ hL₁ L₂ hL₂ a b ha hb hab
    have hstep := hconc.2 hL₁ hL₂ ha hb hab
    dsimp only [smul_eq_mul] at hstep
    have hv1 := hvol.vol_nonneg L₁; have hv2 := hvol.vol_nonneg L₂
    have hgm := Real.geom_mean_le_arith_mean2_weighted ha hb
      (Real.rpow_nonneg hv1 p) (Real.rpow_nonneg hv2 p) hab
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hv1 p) a)
        (Real.rpow_nonneg (Real.rpow_nonneg hv2 p) b)) (hgm.trans hstep) hp_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hv1 p) a)
        (Real.rpow_nonneg (Real.rpow_nonneg hv2 p) b),
      ← Real.rpow_mul hv1, ← Real.rpow_mul hv1, ← Real.rpow_mul hv2, ← Real.rpow_mul hv2,
      ← Real.rpow_mul (hvol.vol_nonneg (a • L₁ + b • L₂)),
      show p * a * ((d + 1 : ℕ) : ℝ) = a by dsimp only [p]; field_simp [hp_pos.ne'],
      show p * b * ((d + 1 : ℕ) : ℝ) = b by dsimp only [p]; field_simp [hp_pos.ne'],
      show p * ((d + 1 : ℕ) : ℝ) = 1 by dsimp only [p]; field_simp [hp_pos.ne'],
      Real.rpow_one] at hpow
    exact hpow
  have hconv : Convex ℝ {L : P | L ∈ effCone ∧ 0 < vol L} := fun L₁ h1 L₂ h2 a b ha hb hab ↦
    ⟨effCone.convex h1.1 h2.1 ha hb hab,
      (mul_pos (Real.rpow_pos_of_pos h1.2 a) (Real.rpow_pos_of_pos h2.2 b)).trans_le
        (hmul L₁ h1.1 L₂ h2.1 a b ha hb hab)⟩
  have hlogc : ConcaveOn ℝ {L : P | L ∈ effCone ∧ 0 < vol L} (fun L ↦ Real.log (vol L)) := by
    refine ⟨hconv, fun L₁ ⟨hL₁, hv₁⟩ L₂ ⟨hL₂, hv₂⟩ a b ha hb hab ↦ ?_⟩
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hv₁ a)
      (Real.rpow_pos_of_pos hv₂ b)) (hmul L₁ hL₁ L₂ hL₂ a b ha hb hab)
    rw [Real.log_mul (Real.rpow_pos_of_pos hv₁ a).ne' (Real.rpow_pos_of_pos hv₂ b).ne',
      Real.log_rpow hv₁, Real.log_rpow hv₂] at hlog
    simpa [smul_eq_mul] using hlog
  have hsuper : ∀ L₁ ∈ effCone, ∀ L₂ ∈ effCone, vol L₁ + vol L₂ ≤ vol (L₁ + L₂) := by
    intro L₁ hL₁ L₂ hL₂
    have hnn₁ := Real.rpow_nonneg (hvol.vol_nonneg L₁) p
    have hnn₂ := Real.rpow_nonneg (hvol.vol_nonneg L₂) p
    have hpow := Real.rpow_le_rpow (add_nonneg hnn₁ hnn₂) (hBM L₁ hL₁ L₂ hL₂) hp_pos.le
    rw [← Real.rpow_mul (hvol.vol_nonneg (L₁ + L₂)),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
    have hbin := pow_add_pow_le_add_pow hnn₁ hnn₂ (d + 1) (Nat.succ_pos d)
    have hinv : ∀ L : P, ((vol L) ^ p) ^ (d + 1) = vol L := fun L ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hvol.vol_nonneg L),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    linarith [hinv L₁, hinv L₂]
  exact ⟨hmul, hlogc, hsuper, hconv⟩

end BrunnMinkowskiAndLogConcavity

/-! ### Section 4: Yuan--Moriwaki Siu Difference Volume Lower Bounds -/

section YuanMoriwakiSiuBounds

variable {d : ℕ} {P PK : Type*}
variable [AddCommGroup P] [Module ℝ P] [AddCommGroup PK] [Module ℝ PK]

/-- **Exact Left-Slot Constant-Metric Twist Formula for Yuan's Siu Difference** in relative
dimension `m + 1`:
`siuDiff (A(c)) B = siuDiff A B + (m + 2) c (deg(A) - (m + 1) (A_K^m · B_K))`. -/
theorem ArakelovIntersectionPairing.siuDiff_twist_left {m : ℕ}
    (S : ArakelovIntersectionPairing (m + 1) P PK) (A B : P) (c : ℝ) :
    S.siuDiff (S.twist A c) B = S.siuDiff A B + ((m + 2 : ℕ) : ℝ) * c *
      (S.genericDeg A - ((m + 1 : ℕ) : ℝ) *
        S.BK (Fin.cons (S.res B) (fun _ : Fin m ↦ S.res A))) := by
  have hself := S.selfIntersection_twist A c
  have hmix : S.mixedIntersection (S.twist A c) B = S.mixedIntersection A B +
      ((m + 1 : ℕ) : ℝ) * c * S.BK (Fin.cons (S.res B) (fun _ : Fin m ↦ S.res A)) := by
    let base : Fin (m + 2) → P := Fin.cons B (fun _ : Fin (m + 1) ↦ A)
    let cs : Fin (m + 2) → ℝ := Fin.cons 0 (fun _ : Fin (m + 1) ↦ c)
    have htw_eq : Fin.cons B (fun _ : Fin (m + 1) ↦ S.twist A c) =
        fun i : Fin (m + 2) ↦ base i + S.constTwist (cs i) := by
      ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i
      · simp [base, cs]
      · exact rfl
    change S.B (Fin.cons B (fun _ : Fin (m + 1) ↦ S.twist A c)) = S.B base + _
    rw [htw_eq, pairing_add_constTwist_tuple S.isPairing base cs, Fin.sum_univ_succ]
    simp only [cs, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
    have hterm : ∀ j : Fin (m + 1),
        c * S.BK (fun i : Fin (m + 1) ↦ S.res (base (j.succ.succAbove i))) =
          c * S.BK (Fin.cons (S.res B) (fun _ : Fin m ↦ S.res A)) := fun j ↦ by
      congr 1; congr 1; ext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [base]
      · have hpos : 0 < (j.succ.succAbove k.succ).1 := by
          simp only [Fin.succAbove]; split_ifs <;> simp
        obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_gt hpos)
        simp [base, hr]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  change S.selfIntersection (S.twist A c) -
      ((m + 2 : ℕ) : ℝ) * S.mixedIntersection (S.twist A c) B =
    (S.selfIntersection A - ((m + 2 : ℕ) : ℝ) * S.mixedIntersection A B) + _
  rw [hself, hmix]; ring

/-- **Yuan--Moriwaki Two-Sided Arithmetic Siu Difference Volume Bounds** (Yuan 2008, Theorem 2.2;
Moriwaki 2009): for `IsMoriwakiVolume S effCone vol`, an ample set `Ample : Set P` and `H : P`
satisfying `X + ε • H ∈ Ample` for every `X ∈ S.nefCone` and `ε > 0`, and `S.siuDiff X Y ≤
vol (X - Y)` on `Ample × Ample`, all nef `A, B ∈ S.nefCone` satisfy
`A^(d+1) - (d+1) A^d · B ≤ vol(A - B) ≤ A^(d+1)` and strict Siu positivity forces `0 < vol(A - B)`.
-/
theorem moriwaki_yuan_siu_difference_volume_bounds
    (S : ArakelovIntersectionPairing d P PK) (effCone : PointedCone ℝ P) (vol : P → ℝ)
    (hvol : IsMoriwakiVolume S effCone vol)
    (Ample : Set P) (H : P)
    (hPert : ∀ X ∈ S.nefCone, ∀ ε : ℝ, 0 < ε → X + ε • H ∈ Ample)
    (hAmpleSiu : ∀ X ∈ Ample, ∀ Y ∈ Ample, S.siuDiff X Y ≤ vol (X - Y))
    {A B : P} (hA : A ∈ S.nefCone) (hB : B ∈ S.nefCone) :
    S.siuDiff A B ≤ vol (A - B) ∧
      vol (A - B) ≤ S.selfIntersection A ∧
      (((d + 1 : ℕ) : ℝ) * S.mixedIntersection A B < S.selfIntersection A → 0 < vol (A - B)) := by
  have hsiu := S.yuan_nef_siu_difference_inequality vol Ample H hPert hAmpleSiu hA hB
  have hupper : vol (A - B) ≤ S.selfIntersection A := by
    rw [← hvol.vol_eq_selfIntersection_of_nef hA]
    refine hvol.vol_mono ?_
    rw [show A - (A - B) = B by abel]
    exact hvol.nef_le_eff hB
  exact ⟨hsiu.1, hupper, hsiu.2⟩

/-- **Yuan--Siu Strict Positivity Yields Strictly Small Sections**: if `S.siuDiff A B > 0` bounds
`G.arithVol` from below on a graded Hermitian section ring `G` with subexponential distortion, then
infinitely many degrees `n ≥ 1` admit exponentially many `e^(-δ n)`-small sections and a nonzero
strictly small section `G.supNorm n s < 1`. -/
theorem yuan_siu_strictly_smallSections_exists
    {K : Type*} [Field K] [NumberField K]
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [∀ n, Module (𝓞 K) (V n)] [∀ n, IsScalarTower (𝓞 K) K (V n)]
    (S : ArakelovIntersectionPairing d P PK) (G : GradedHermitianSectionRing K d V)
    {A B : P}
    (hdist : Tendsto (fun n : ℕ ↦ Real.log (G.distort n) / (n : ℝ)) atTop (𝓝 0))
    (hsiu_le : S.siuDiff A B ≤ G.arithVol)
    (hlt : ((d + 1 : ℕ) : ℝ) * S.mixedIntersection A B < S.selfIntersection A) :
    ∃ δ > 0, ∃ α > 0, ∃ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      Real.exp (α * (n : ℝ) ^ (d + 1)) ≤
        (G.supSmallSectionCount n (Real.exp (-δ * (n : ℝ))) : ℝ) ∧
      ∃ s : (G.H0 n).lattice, (s : V n) ≠ 0 ∧ G.supNorm n (s : V n) < 1 :=
  moriwaki_big_smallSections_exists G hdist ((sub_pos.mpr hlt).trans_le hsiu_le)

end YuanMoriwakiSiuBounds

/-! ### Section 5: Concrete Ground Realizations and Drop-One Sharpness Checks -/

section GroundRealizationsAndSharpness

/-- The pseudo-effective cone `{(a, b, c) | 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c}` on
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$. -/
@[expose] def p1ProdP1EffCone : PointedCone ℝ P1ProdP1Pic where
  carrier := {x : P1ProdP1Pic | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}
  zero_mem' := ⟨le_rfl, le_rfl, le_rfl⟩
  add_mem' := fun hx hy ↦ ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, add_nonneg hx.2.2 hy.2.2⟩
  smul_mem' := fun ⟨_, hc⟩ _ hx ↦ ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2.1, mul_nonneg hc hx.2.2⟩

/-- Membership characterization for `p1ProdP1EffCone`. -/
theorem mem_p1ProdP1EffCone (x : P1ProdP1Pic) :
    x ∈ p1ProdP1EffCone ↔ 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 := Iff.rfl

/-- Exact continuous arithmetic volume functional on
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$ with the Weil/toric
metric: $\widehat{\mathrm{vol}}(a, b, c) = 6 \max(a, 0) \max(b, 0) \max(c, 0)$. -/
@[expose] def p1ProdP1ArithVol (x : P1ProdP1Pic) : ℝ :=
  6 * max x.1 0 * max x.2.1 0 * max x.2.2 0

/-- Evaluation formula for `p1ProdP1ArithVol`. -/
@[simp] theorem p1ProdP1ArithVol_apply (a b c : ℝ) :
    p1ProdP1ArithVol (a, b, c) = 6 * max a 0 * max b 0 * max c 0 := rfl

private lemma p1ProdP1Weil_polarizedHodgeIndex {K L : P1ProdP1Pic}
    (hK : 0 < K.1 ∧ 0 < K.2.1 ∧ 0 < K.2.2) (hL : 0 < L.1 ∧ 0 < L.2.1 ∧ 0 < L.2.2) :
    HasArithHodgeIndexAt (polarizedBilinForm p1ProdP1Weil.B (fun _ : Fin 1 ↦ K)) L := by
  rcases hK with ⟨hK1, hK2, hK3⟩; rcases hL with ⟨hL1, hL2, hL3⟩
  have heval : ∀ u v : P1ProdP1Pic,
      polarizedBilinForm p1ProdP1Weil.B (fun _ : Fin 1 ↦ K) u v =
        u.2.2 * (v.1 * K.2.1 + v.2.1 * K.1) + v.2.2 * (u.1 * K.2.1 + u.2.1 * K.1) +
          K.2.2 * (u.1 * v.2.1 + u.2.1 * v.1) := fun u v ↦ by
    rw [polarizedBilinForm_apply]
    change 0 * (u.1 * v.1 * K.2.1 + u.1 * v.2.1 * K.1 + u.2.1 * v.1 * K.1 + u.2.1 * v.2.1 * K.1 +
        u.2.1 * v.1 * K.2.1 + u.1 * v.2.1 * K.2.1) + u.2.2 * (v.1 * K.2.1 + v.2.1 * K.1) +
      v.2.2 * (u.1 * K.2.1 + u.2.1 * K.1) + K.2.2 * (u.1 * v.2.1 + u.2.1 * v.1) = _
    ring
  rw [hasArithHodgeIndexAt_iff]
  refine ⟨by rw [heval L L]; positivity, fun u hu ↦ ?_⟩
  rw [heval L u] at hu; rw [heval u u]
  have hid : (L.1 * K.2.1 + L.2.1 * K.1) *
        (u.2.2 * (u.1 * K.2.1 + u.2.1 * K.1) + u.2.2 * (u.1 * K.2.1 + u.2.1 * K.1) +
          K.2.2 * (u.1 * u.2.1 + u.2.1 * u.1)) -
      2 * (K.2.1 * u.1 + K.1 * u.2.1) *
        (L.2.2 * (u.1 * K.2.1 + u.2.1 * K.1) + u.2.2 * (L.1 * K.2.1 + L.2.1 * K.1) +
          K.2.2 * (L.1 * u.2.1 + L.2.1 * u.1)) =
      -(2 * L.2.2 * (K.2.1 * u.1 + K.1 * u.2.1) ^ 2 +
        2 * L.2.1 * K.2.1 * K.2.2 * u.1 ^ 2 + 2 * L.1 * K.1 * K.2.2 * u.2.1 ^ 2) := by ring
  rw [hu, mul_zero, sub_zero] at hid
  have hw_pos : 0 < L.1 * K.2.1 + L.2.1 * K.1 := by positivity
  have hrhs : 0 ≤ 2 * L.2.2 * (K.2.1 * u.1 + K.1 * u.2.1) ^ 2 +
      2 * L.2.1 * K.2.1 * K.2.2 * u.1 ^ 2 + 2 * L.1 * K.1 * K.2.2 * u.2.1 ^ 2 := by positivity
  nlinarith

/-- **Concrete Ground Realization on
$\mathbb{P}^1_{\mathbb{Z}} \times_{\mathbb{Z}} \mathbb{P}^1_{\mathbb{Z}}$**: `p1ProdP1ArithVol`
agrees with `arithVolFunctional 2 (p1ProdP1LogSec)`, satisfies `IsMoriwakiVolume`, global
continuity via `moriwaki_arithmeticVolume_continuous`, Brunn--Minkowski $(1 / 3)$-concavity
(derived directly via `selfIntersection_brunnMinkowski_of_polarizedHodgeIndex` on the open positive
octant) and log-concavity, and Yuan's arithmetic Siu inequality. -/
theorem p1ProdP1ArithVol_ground_realization :
    (∀ a b : ℤ, ∀ c : ℝ,
      arithVolFunctional 2 (p1ProdP1LogSec a b c) = p1ProdP1ArithVol ((a : ℝ), (b : ℝ), c)) ∧
    IsMoriwakiVolume p1ProdP1Weil p1ProdP1EffCone p1ProdP1ArithVol ∧
    Continuous p1ProdP1ArithVol ∧
    IsArithBrunnMinkowski 2 (p1ProdP1EffCone : Set P1ProdP1Pic) p1ProdP1ArithVol ∧
    ConcaveOn ℝ {L : P1ProdP1Pic | L ∈ p1ProdP1EffCone ∧ 0 < p1ProdP1ArithVol L}
      (fun L ↦ Real.log (p1ProdP1ArithVol L)) ∧
    (∀ L ∈ p1ProdP1Weil.nefCone, ∀ M ∈ p1ProdP1Weil.nefCone,
      p1ProdP1Weil.siuDiff L M ≤ p1ProdP1ArithVol (L - M)) := by
  have hmatch : ∀ a b : ℤ, ∀ c : ℝ,
      arithVolFunctional 2 (p1ProdP1LogSec a b c) = p1ProdP1ArithVol ((a : ℝ), (b : ℝ), c) := by
    intro a b c
    rw [(tendsto_p1ProdP1_arithVol a b c).2, p1ProdP1ArithVol_apply]
    split_ifs with h
    · rw [max_eq_left (by exact_mod_cast h.1.le), max_eq_left (by exact_mod_cast h.2.1.le),
        max_eq_left h.2.2.le]
    · by_cases ha : 0 < a
      · by_cases hb : 0 < b
        · rw [max_eq_right (le_of_not_gt fun hc ↦ h ⟨ha, hb, hc⟩), mul_zero]
        · rw [max_eq_right (by exact_mod_cast le_of_not_gt hb : (b : ℝ) ≤ 0), mul_zero, zero_mul]
      · rw [max_eq_right (by exact_mod_cast le_of_not_gt ha : (a : ℝ) ≤ 0),
          mul_zero, zero_mul, zero_mul]
  have hisM : IsMoriwakiVolume p1ProdP1Weil p1ProdP1EffCone p1ProdP1ArithVol := by
    refine ⟨fun h ↦ h, fun x ↦ by
        dsimp only [p1ProdP1ArithVol]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
          (le_max_right _ _)) (le_max_right _ _),
      fun {t} ht x ↦ ?_, fun {x₁ x₂} hsub ↦ ?_, fun {x} hx ↦ ?_⟩
    · dsimp only [p1ProdP1ArithVol]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show max (t * x.1) 0 = t * max x.1 0 by rw [mul_max_of_nonneg _ _ ht, mul_zero],
        show max (t * x.2.1) 0 = t * max x.2.1 0 by rw [mul_max_of_nonneg _ _ ht, mul_zero],
        show max (t * x.2.2) 0 = t * max x.2.2 0 by rw [mul_max_of_nonneg _ _ ht, mul_zero]]
      ring
    · have hx := (mem_p1ProdP1EffCone _).mp hsub
      simp only [Prod.fst_sub, Prod.snd_sub] at hx
      dsimp only [p1ProdP1ArithVol]
      have h1 : max x₁.1 0 ≤ max x₂.1 0 := max_le_max_right 0 (by linarith [hx.1])
      have h2 : max x₁.2.1 0 ≤ max x₂.2.1 0 := max_le_max_right 0 (by linarith [hx.2.1])
      have h3 : max x₁.2.2 0 ≤ max x₂.2.2 0 := max_le_max_right 0 (by linarith [hx.2.2])
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (le_max_right _ _) (mul_nonneg (by norm_num) (le_max_right _ _))) h3
        (le_max_right _ _) (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
          (le_max_right _ _))
    · have hf := (p1ProdP1_intersection_formulas 0 le_rfl x.1 x.2.1 x.2.2 0 0 0).1
      dsimp only [p1ProdP1ArithVol]
      rw [max_eq_left hx.1, max_eq_left hx.2.1, max_eq_left hx.2.2]
      change 6 * x.1 * x.2.1 * x.2.2 = p1ProdP1Weil.selfIntersection (x.1, x.2.1, x.2.2)
      linarith
  have hball : Metric.closedBall ((1, 1, 1) : P1ProdP1Pic) (1 / 2) ⊆
      (p1ProdP1EffCone : Set P1ProdP1Pic) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : |x.1 - 1| ≤ 1 / 2 := Real.norm_eq_abs _ ▸ (norm_fst_le (x - (1, 1, 1))).trans hx
    have h2 : |x.2.1 - 1| ≤ 1 / 2 := Real.norm_eq_abs _ ▸
      (norm_fst_le (x.2 - (1, 1))).trans ((norm_snd_le (x - (1, 1, 1))).trans hx)
    have h3 : |x.2.2 - 1| ≤ 1 / 2 := Real.norm_eq_abs _ ▸
      (norm_snd_le (x.2 - (1, 1))).trans ((norm_snd_le (x - (1, 1, 1))).trans hx)
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1],
      by linarith [(abs_le.mp h3).1]⟩
  have hslice : ∀ (L : P1ProdP1Pic) (δ : ℝ), 0 ≤ δ →
      p1ProdP1ArithVol (L + δ • (1, 1, 1)) - p1ProdP1ArithVol L ≤ 18 * δ * (‖L‖ + δ) ^ 2 := by
    intro L δ hδ; set m1 := max L.1 0; set m2 := max L.2.1 0; set m3 := max L.2.2 0
    have h1 : m1 ≤ ‖L‖ := max_le ((le_abs_self L.1).trans
      (Real.norm_eq_abs _ ▸ norm_fst_le L)) (norm_nonneg L)
    have h2 : m2 ≤ ‖L‖ := max_le ((le_abs_self L.2.1).trans
      (Real.norm_eq_abs _ ▸ (norm_fst_le L.2).trans (norm_snd_le L))) (norm_nonneg L)
    have h3 : m3 ≤ ‖L‖ := max_le ((le_abs_self L.2.2).trans
      (Real.norm_eq_abs _ ▸ (norm_snd_le L.2).trans (norm_snd_le L))) (norm_nonneg L)
    have ha : max (L.1 + δ) 0 ≤ m1 + δ := max_le (by linarith [le_max_left L.1 0])
      (by linarith [le_max_right L.1 0])
    have hb : max (L.2.1 + δ) 0 ≤ m2 + δ := max_le (by linarith [le_max_left L.2.1 0])
      (by linarith [le_max_right L.2.1 0])
    have hc : max (L.2.2 + δ) 0 ≤ m3 + δ := max_le (by linarith [le_max_left L.2.2 0])
      (by linarith [le_max_right L.2.2 0])
    have hprod : p1ProdP1ArithVol (L + δ • (1, 1, 1)) ≤ 6 * (m1 + δ) * (m2 + δ) * (m3 + δ) := by
      dsimp only [p1ProdP1ArithVol]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      have := le_max_right L.1 0; have := le_max_right L.2.1 0
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
        (le_max_right _ _) (by positivity)) hc (le_max_right _ _) (by positivity)
    have hexp : 6 * (m1 + δ) * (m2 + δ) * (m3 + δ) - 6 * m1 * m2 * m3 =
        6 * δ * (m1 * m2 + m1 * m3 + m2 * m3 + δ * (m1 + m2 + m3) + δ ^ 2) := by ring
    have hbd1 : m1 * m2 + m1 * m3 + m2 * m3 + δ * (m1 + m2 + m3) + δ ^ 2 ≤ 3 * (‖L‖ + δ) ^ 2 := by
      have := le_max_right L.1 0; have := le_max_right L.2.1 0; have := le_max_right L.2.2 0
      nlinarith [norm_nonneg L]
    have hbd2 := mul_le_mul_of_nonneg_left hbd1 (show 0 ≤ 6 * δ by linarith)
    change p1ProdP1ArithVol (L + δ • (1, 1, 1)) - 6 * m1 * m2 * m3 ≤ 18 * δ * (‖L‖ + δ) ^ 2
    linarith
  have hcont := (moriwaki_arithmeticVolume_continuous p1ProdP1Weil p1ProdP1EffCone p1ProdP1ArithVol
    hisM (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 18) hball hslice).1
  have hBM_self : IsArithBrunnMinkowski 2 (p1ProdP1Weil.nefCone : Set P1ProdP1Pic)
      p1ProdP1Weil.selfIntersection :=
    (selfIntersection_brunnMinkowski_of_polarizedHodgeIndex p1ProdP1Weil
      {x : P1ProdP1Pic | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2} (1, 1, 1)
      (fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩)
      (fun _ hX _ hε ↦ ⟨by change 0 < _ + _ * 1; linarith [hX.1],
        by change 0 < _ + _ * 1; linarith [hX.2.1],
        by change 0 < _ + _ * 1; linarith [hX.2.2]⟩)
      (fun L hL M hM k _ _ ↦ by
        have hK : (fun i : Fin 1 ↦ if (i : ℕ) < k - 1 then L else M) =
            fun _ : Fin 1 ↦ if (0 : ℕ) < k - 1 then L else M :=
          funext fun i ↦ by simp [Fin.eq_zero i]
        rw [hK]
        split_ifs
        · exact p1ProdP1Weil_polarizedHodgeIndex hL hL
        · exact p1ProdP1Weil_polarizedHodgeIndex hM hL)).2
  have hBM : IsArithBrunnMinkowski 2 (p1ProdP1EffCone : Set P1ProdP1Pic) p1ProdP1ArithVol := by
    intro L₁ hL₁ L₂ hL₂
    rw [hisM.vol_eq_selfIntersection_of_nef hL₁, hisM.vol_eq_selfIntersection_of_nef hL₂,
      hisM.vol_eq_selfIntersection_of_nef (p1ProdP1Weil.nefCone.add_mem hL₁ hL₂)]
    exact hBM_self L₁ hL₁ L₂ hL₂
  have hlogc := (moriwaki_arithmeticVolume_logConcave p1ProdP1Weil p1ProdP1EffCone
    p1ProdP1ArithVol hisM hBM).2.1
  have hsiu : ∀ L ∈ p1ProdP1Weil.nefCone, ∀ M ∈ p1ProdP1Weil.nefCone,
      p1ProdP1Weil.siuDiff L M ≤ p1ProdP1ArithVol (L - M) := by
    intro L hL M hM
    have h12 := p1ProdP1_intersection_formulas 0 le_rfl L.1 L.2.1 L.2.2 M.1 M.2.1 M.2.2
    have hL_eq : p1ProdP1Weil.selfIntersection L = 6 * L.1 * L.2.1 * L.2.2 := by
      change p1ProdP1Weil.selfIntersection (L.1, L.2.1, L.2.2) = _; linarith [h12.1]
    have hM_eq : p1ProdP1Weil.mixedIntersection L M =
        2 * L.1 * L.2.1 * M.2.2 + 2 * L.2.2 * (L.1 * M.2.1 + L.2.1 * M.1) := by
      change p1ProdP1Weil.mixedIntersection (L.1, L.2.1, L.2.2) (M.1, M.2.1, M.2.2) = _
      linarith [h12.2.1]
    change p1ProdP1Weil.selfIntersection L -
        ((2 + 1 : ℕ) : ℝ) * p1ProdP1Weil.mixedIntersection L M ≤ p1ProdP1ArithVol (L - M)
    rw [hL_eq, hM_eq]
    dsimp only [p1ProdP1ArithVol, Prod.fst_sub, Prod.snd_sub]; push_cast
    by_cases h : M.1 ≤ L.1 ∧ M.2.1 ≤ L.2.1 ∧ M.2.2 ≤ L.2.2
    · rw [max_eq_left (sub_nonneg.mpr h.1), max_eq_left (sub_nonneg.mpr h.2.1),
        max_eq_left (sub_nonneg.mpr h.2.2)]
      nlinarith [mul_nonneg (mul_nonneg hM.1 hM.2.1) (sub_nonneg.mpr h.2.2),
        mul_nonneg (mul_nonneg hL.1 hM.2.1) hM.2.2, mul_nonneg (mul_nonneg hM.1 hL.2.1) hM.2.2]
    · have hnn : 0 ≤ 6 * max (L.1 - M.1) 0 * max (L.2.1 - M.2.1) 0 * max (L.2.2 - M.2.2) 0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (le_max_right _ _))
          (le_max_right _ _)
      have hnp : 6 * L.1 * L.2.1 * L.2.2 - (2 + 1) *
          (2 * L.1 * L.2.1 * M.2.2 + 2 * L.2.2 * (L.1 * M.2.1 + L.2.1 * M.1)) ≤ 0 := by
        rcases (show L.1 ≤ M.1 ∨ L.2.1 ≤ M.2.1 ∨ L.2.2 ≤ M.2.2 by
          by_contra hgt; push Not at hgt; exact h ⟨hgt.1.le, hgt.2.1.le, hgt.2.2.le⟩) with
          _ | _ | _
        · nlinarith [mul_nonneg hL.2.1 hL.2.2, mul_nonneg hL.1 (mul_nonneg hL.2.1 hM.2.2),
            mul_nonneg hL.1 (mul_nonneg hM.2.1 hL.2.2)]
        · nlinarith [mul_nonneg hL.1 hL.2.2, mul_nonneg hL.1 (mul_nonneg hL.2.1 hM.2.2),
            mul_nonneg hM.1 (mul_nonneg hL.2.1 hL.2.2)]
        · nlinarith [mul_nonneg hL.1 hL.2.1, mul_nonneg hL.1 (mul_nonneg hM.2.1 hL.2.2),
            mul_nonneg hM.1 (mul_nonneg hL.2.1 hL.2.2)]
      linarith
  exact ⟨hmatch, hisM, hcont, hBM, hlogc, hsiu⟩

private lemma mem_specZ_lattice_iff (lam : ℝ) (n : ℕ) (q : ℚ) :
    q ∈ ((specZGradedSectionRing lam).H0 n).lattice ↔ ∃ k : ℤ, q = (k : ℚ) := by
  change q ∈ ((HermitianLattice.trivial ℚ).scaleMetric (fun _ ↦ Real.exp (-(n : ℝ) * lam))
      (fun _ ↦ Real.exp_pos _)).lattice ↔ _
  simp only [HermitianLattice.scaleMetric_lattice, HermitianLattice.trivial_def,
    HermitianLattice.ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero,
    Units.val_one, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp a.2
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨(k : 𝓞 ℚ), by simp⟩

private lemma specZ_supSmallSectionCount_eq (lam : ℝ) (n : ℕ) :
    (specZGradedSectionRing lam).supSmallSectionCount n 1 =
      2 * Nat.floor (Real.exp ((n : ℝ) * lam)) + 1 := by
  let G := specZGradedSectionRing lam
  set R : ℝ := Real.exp ((n : ℝ) * lam)
  let S : Finset ℤ := Finset.Icc (-(Nat.floor R : ℤ)) (Nat.floor R : ℤ)
  have hmem : ∀ s : (G.H0 n).lattice, s ∈ G.supSmallSections n 1 ↔
      ∃ k ∈ S, (s : ℚ) = (k : ℚ) := by
    intro s
    obtain ⟨k, hk⟩ := (mem_specZ_lattice_iff lam n s.1).mp s.2
    rw [GradedHermitianSectionRing.mem_supSmallSections_iff]
    change Real.exp (-(n : ℝ) * lam) * |((s : ℚ) : ℝ)| ≤ 1 ↔ ∃ m ∈ S, (s : ℚ) = (m : ℚ)
    rw [hk, Rat.cast_intCast, neg_mul, Real.exp_neg, ← div_eq_inv_mul,
      div_le_one (Real.exp_pos _), show |(k : ℝ)| = (k.natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
    constructor
    · intro hle
      have hfl : k.natAbs ≤ Nat.floor R := (Nat.le_floor_iff (Real.exp_pos _).le).mpr hle
      refine ⟨k, Finset.mem_Icc.mpr ?_, rfl⟩; omega
    · rintro ⟨m, hmS, hkm⟩
      have hmeq : k = m := Int.cast_injective hkm; subst hmeq
      have hm := Finset.mem_Icc.mp hmS
      change (k.natAbs : ℝ) ≤ R
      exact (Nat.le_floor_iff (show 0 ≤ R from (Real.exp_pos _).le)).mp (by omega)
  let f : ℤ → (G.H0 n).lattice := fun k ↦ ⟨(k : ℚ), (mem_specZ_lattice_iff lam n k).mpr ⟨k, rfl⟩⟩
  have hset : G.supSmallSections n 1 = f '' (S : Set ℤ) := by
    ext s; rw [hmem s]; constructor
    · rintro ⟨k, hkS, hk⟩; exact ⟨k, hkS, Subtype.ext hk.symm⟩
    · rintro ⟨k, hkS, rfl⟩; exact ⟨k, hkS, rfl⟩
  change (G.supSmallSections n 1).ncard = _
  rw [hset, Set.ncard_image_of_injective _
    (fun _ _ h ↦ Int.cast_injective (congrArg Subtype.val h)), Set.ncard_coe_finset]
  simp only [S, Int.card_Icc]; omega

/-- **Concrete Ground Realization on $\mathrm{Spec}\,\mathbb{Z}$**: for `0 < lam`,
`(specZGradedSectionRing lam).arithVol = lam > 0`, and `moriwaki_big_smallSections_exists`
produces strictly small nonzero sections (explicitly witnessed at `n = 1` by `s = 1`). -/
theorem specZ_big_strictly_smallSections_realization {lam : ℝ} (hlam : 0 < lam) :
    (specZGradedSectionRing lam).arithVol = lam ∧
      (∃ δ > 0, ∃ α > 0, ∃ᶠ n : ℕ in atTop,
        1 ≤ n ∧
        Real.exp (α * (n : ℝ) ^ (0 + 1)) ≤
          ((specZGradedSectionRing lam).supSmallSectionCount n (Real.exp (-δ * (n : ℝ))) : ℝ) ∧
        ∃ s : ((specZGradedSectionRing lam).H0 n).lattice,
          (s : ℚ) ≠ 0 ∧ (specZGradedSectionRing lam).supNorm n (s : ℚ) < 1) ∧
      (specZGradedSectionRing lam).supNorm 1 (1 : ℚ) < 1 := by
  have hlim : Tendsto (specZGradedSectionRing lam).arithVolSeq atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ ↦ lam + Real.log 3 / (n : ℝ)) atTop (𝓝 lam) by
        simpa using (tendsto_const_nhds (x := lam)).add
          (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      change lam ≤ Real.log ((specZGradedSectionRing lam).supSmallSectionCount n 1 : ℝ) /
        ((n : ℝ) ^ (0 + 1) / ((0 + 1).factorial : ℝ))
      rw [specZ_supSmallSectionCount_eq]
      simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      rw [le_div_iff₀ hn_pos]
      have hfl : Real.exp ((n : ℝ) * lam) ≤
          ((2 * Nat.floor (Real.exp ((n : ℝ) * lam)) + 1 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * lam)); push_cast; linarith
      simpa [Real.log_exp, mul_comm] using Real.log_le_log (Real.exp_pos _) hfl
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      change Real.log ((specZGradedSectionRing lam).supSmallSectionCount n 1 : ℝ) /
        ((n : ℝ) ^ (0 + 1) / ((0 + 1).factorial : ℝ)) ≤ lam + Real.log 3 / (n : ℝ)
      rw [specZ_supSmallSectionCount_eq]
      simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      have hl := Real.log_le_log (by positivity)
        (show ((2 * Nat.floor (Real.exp ((n : ℝ) * lam)) + 1 : ℕ) : ℝ) ≤
          3 * Real.exp ((n : ℝ) * lam) by
          have h1 := Nat.floor_le (Real.exp_pos ((n : ℝ) * lam)).le
          have h2 := Real.one_le_exp (mul_nonneg hn_pos.le hlam.le)
          push_cast; linarith)
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
      rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith
  have hvol : (specZGradedSectionRing lam).arithVol = lam := hlim.limsup_eq
  have hdist : Tendsto (fun n : ℕ ↦
      Real.log ((specZGradedSectionRing lam).distort n) / (n : ℝ)) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ Real.log (1 : ℝ) / (n : ℝ)) atTop (𝓝 0); simp
  refine ⟨hvol, moriwaki_big_smallSections_exists (specZGradedSectionRing lam) hdist
    (by rw [hvol]; exact hlam), ?_⟩
  change Real.exp (-(1 : ℕ) * lam) * |((1 : ℚ) : ℝ)| < 1
  simp [Real.exp_lt_one_iff, hlam]

/-- **Drop-One Sharpness Checks**:
1. Dropping `0 < G.arithVol`: `specZGradedSectionRing 0` has `arithVol = 0` and zero nonzero
   strictly small sections at every degree.
2. Dropping the slice-bound hypothesis in `moriwaki_arithmeticVolume_continuous`: the positive
   degree-3 monotone function `V(a, b, c) = (a + b + c)^3` on the open octant and `0` elsewhere
   satisfies nonnegativity, homogeneity, and monotonicity yet fails to be continuous at
   `(1, 1, 0) ∈ frontier p1ProdP1EffCone`.
3. Sharpness of the Brunn--Minkowski concavity exponent `1 / (d + 1) = 1 / 3`: for every
   `p > 1 / 3`, `L ↦ (p1ProdP1ArithVol L) ^ p` is not concave on `p1ProdP1EffCone`. -/
theorem moriwakiBigVolume_drop_one_sharpness :
    ((specZGradedSectionRing 0).arithVol = 0 ∧
      ∀ (n : ℕ) (s : ((specZGradedSectionRing 0).H0 n).lattice),
        (s : ℚ) ≠ 0 → 1 ≤ (specZGradedSectionRing 0).supNorm n (s : ℚ)) ∧
    (let V : P1ProdP1Pic → ℝ := fun x ↦
        if 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 then (x.1 + x.2.1 + x.2.2) ^ 3 else 0;
      (∀ x, 0 ≤ V x) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ x, V (t • x) = t ^ 3 * V x) ∧
      (∀ {x₁ x₂ : P1ProdP1Pic}, x₂ - x₁ ∈ p1ProdP1EffCone → V x₁ ≤ V x₂) ∧
      ¬ ContinuousAt V (1, 1, 0)) ∧
    (∀ p : ℝ, (1 : ℝ) / 3 < p →
      ¬ ConcaveOn ℝ (p1ProdP1EffCone : Set P1ProdP1Pic)
        (fun L ↦ (p1ProdP1ArithVol L) ^ p)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hlim0 : Tendsto (specZGradedSectionRing 0).arithVolSeq atTop (𝓝 0) := by
      refine (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3)).congr'
        ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
      change Real.log 3 / (n : ℝ) =
        Real.log ((specZGradedSectionRing 0).supSmallSectionCount n 1 : ℝ) /
          ((n : ℝ) ^ (0 + 1) / ((0 + 1).factorial : ℝ))
      rw [specZ_supSmallSectionCount_eq]; simp [Nat.floor_one]
    refine ⟨hlim0.limsup_eq, fun n s hs0 ↦ ?_⟩
    obtain ⟨k, hk_eq⟩ := (mem_specZ_lattice_iff 0 n s.1).mp s.2
    have hk0 : k ≠ 0 := fun h ↦ hs0 (by rw [hk_eq, h, Int.cast_zero])
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    change 1 ≤ Real.exp (-(n : ℝ) * 0) * |((s : ℚ) : ℝ)|
    rw [hk_eq, Rat.cast_intCast, mul_zero, Real.exp_zero, one_mul]; exact hk1
  · intro V
    refine ⟨fun x ↦ ?_, fun {t} ht x ↦ ?_, fun {x₁ x₂} hsub ↦ ?_, fun hcont ↦ ?_⟩
    · dsimp only [V]; split_ifs with h
      · have := h.1; have := h.2.1; have := h.2.2; positivity
      · exact le_rfl
    · dsimp only [V]
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pos_iff_of_pos_left htpos]
        split_ifs
        · ring
        · rw [mul_zero]
    · have hx := (mem_p1ProdP1EffCone _).mp hsub
      simp only [Prod.fst_sub, Prod.snd_sub] at hx
      dsimp only [V]; split_ifs with h1 h2 h3
      · exact pow_le_pow_left₀ (by linarith [h1.1, h1.2.1, h1.2.2])
          (by linarith [hx.1, hx.2.1, hx.2.2]) 3
      · exfalso; exact h2 ⟨by linarith [h1.1, hx.1], by linarith [h1.2.1, hx.2.1],
          by linarith [h1.2.2, hx.2.2]⟩
      · have := h3.1; have := h3.2.1; have := h3.2.2; positivity
      · exact le_rfl
    · have hseq : Tendsto (fun n : ℕ ↦ ((1 : ℝ), (1 : ℝ), 1 / ((n : ℝ) + 1))) atTop
          (𝓝 ((1, 1, 0) : P1ProdP1Pic)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
          (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      have hVlim : Tendsto (fun n : ℕ ↦ V (1, 1, 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hV0 : V (1, 1, 0) = 0 := by simp [V]
        rw [← hV0]; exact hcont.tendsto.comp hseq
      have hge8 : ∀ n : ℕ, (8 : ℝ) ≤ V (1, 1, 1 / ((n : ℝ) + 1)) := fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp only [V]; simp only [zero_lt_one, hpos, and_self, ↓reduceIte]
        have : (2 : ℝ) ≤ 1 + 1 + 1 / ((n : ℝ) + 1) := by linarith
        nlinarith [sq_nonneg (1 + 1 + 1 / ((n : ℝ) + 1))]
      linarith [ge_of_tendsto' hVlim hge8]
  · intro p hp hconc
    have h0 : ((0, 0, 0) : P1ProdP1Pic) ∈ (p1ProdP1EffCone : Set P1ProdP1Pic) :=
      ⟨le_rfl, le_rfl, le_rfl⟩
    have h2 : ((2, 2, 2) : P1ProdP1Pic) ∈ (p1ProdP1EffCone : Set P1ProdP1Pic) :=
      ⟨by norm_num, by norm_num, by norm_num⟩
    have hmid := hconc.2 h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : ((1 : ℝ) / 2) • ((0, 0, 0) : P1ProdP1Pic) +
        ((1 : ℝ) / 2) • ((2, 2, 2) : P1ProdP1Pic) = (1, 1, 1) := by ext <;> norm_num
    rw [hpt] at hmid
    simp only [p1ProdP1ArithVol_apply, smul_eq_mul, max_self,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at hmid
    have hp_pos : 0 < p := by linarith
    rw [show (6 : ℝ) * 0 * 0 * 0 = 0 by norm_num, Real.zero_rpow hp_pos.ne', mul_zero, zero_add,
      show (6 : ℝ) * 1 * 1 * 1 = 6 by norm_num, show (6 : ℝ) * 2 * 2 * 2 = 2 ^ 3 * 6 by norm_num,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 3) (by norm_num : (0 : ℝ) ≤ 6),
      ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hmid
    have hlt : (1 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * p) := by
      have hgt1 : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) * p) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      rw [Real.rpow_one] at hgt1; linarith
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) p]

end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
