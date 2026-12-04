module

public import PaperLib.Dynamics.RationalParameterTeichmuller.RayLanding
public import TauCeti.Analysis.Complex.BranchLogRoot

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Milnor's Snail Lemma via an Area–Length Rectangle Estimate

This module proves Milnor's Snail Lemma (`Dynamics.milnor_snail_lemma`) for a bounded holomorphic
injection $\psi : \mathbb{D} \to \mathbb{C}$ conjugating $w \mapsto w^d$ ($d \ge 2$) to a
continuous sphere map $g : \widehat{\mathbb{C}} \to \widehat{\mathbb{C}}$ with finitely many
fixed points that is locally represented near the landing point $z_*$ of a periodic ray by an
analytic germ $g_{\mathbb{C}}$:

- The attracting case $\|g_{\mathbb{C}}'(z_*)\| < 1$ is excluded because $z_* \notin
  \psi(\mathbb{D})$ (in particular $\psi(0) \ne z_*$), while attracting contraction would keep
  $\psi(t^{d^k} \eta)$ close to $z_*$.
- The indifferent case $\|g_{\mathbb{C}}'(z_*)\| = 1$, $g_{\mathbb{C}}'(z_*) \ne 1$ is excluded
  by an elementary area–length rectangle contradiction on the logarithmic lift
  $W(u) = \log(\psi(e^{-e^u}\eta) - z_*)$: $W(u - \log d) - W(u) \to i\theta$ ($\theta \ne 0$)
  forces linear area growth in $N$ while the $2\pi i \mathbb{Z}$-disjointness of the image
  bounds the area by $O(1) + o(N)$.

## Main declarations

- `Dynamics.milnor_snail_lemma`
-/

@[expose] public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal OnePoint Real

namespace Dynamics

section SnailLemma

private lemma isCompact_complex_rect {x₁ x₂ h : ℝ} :
    IsCompact {u : ℂ | x₁ ≤ u.re ∧ u.re ≤ x₂ ∧ -h ≤ u.im ∧ u.im ≤ h} := by
  have hpre : {u : ℂ | x₁ ≤ u.re ∧ u.re ≤ x₂ ∧ -h ≤ u.im ∧ u.im ≤ h} =
      Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc x₁ x₂ ×ˢ Set.Icc (-h) h) := by
    ext u
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
  rw [hpre]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

private lemma convex_halfStrip {x₀ H : ℝ} :
    Convex ℝ {u : ℂ | u.re < x₀ ∧ |u.im| < H} := by
  intro u hu v hv a b ha hb hab
  have hu1 : u.re < x₀ := hu.1
  have hu2 : |u.im| < H := hu.2
  have hv1 : v.re < x₀ := hv.1
  have hv2 : |v.im| < H := hv.2
  refine ⟨?_, ?_⟩
  · simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hv1
    · calc a * u.re + b * v.re
          < a * x₀ + b * x₀ :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu1 ha')
              (mul_le_mul_of_nonneg_left hv1.le hb)
        _ = x₀ := by rw [← add_mul, hab, one_mul]
  · simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have h1 : |a * u.im + b * v.im| ≤ a * |u.im| + b * |v.im| := by
      calc |a * u.im + b * v.im| ≤ |a * u.im| + |b * v.im| := abs_add_le _ _
        _ = a * |u.im| + b * |v.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hv2
    · calc |a * u.im + b * v.im|
          ≤ a * |u.im| + b * |v.im| := h1
        _ < a * H + b * H :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu2 ha')
              (mul_le_mul_of_nonneg_left hv2.le hb)
        _ = H := by rw [← add_mul, hab, one_mul]

/-- Volume upper bound for a measurable set $S \subseteq \mathbb{C}$ confined to a vertical strip
$A \le \mathrm{Re}\, w \le B$ that is disjoint from every nonzero $2\pi i \mathbb{Z}$-translate
$S + 2\pi i m$ ($m \in \mathbb{Z} \setminus \{0\}$). -/
private lemma volume_le_two_pi_mul_width_of_disjoint_shifts {S : Set ℂ} {A B : ℝ}
    (hAB : A ≤ B) (hS : MeasurableSet S)
    (hre : ∀ w ∈ S, A ≤ w.re ∧ w.re ≤ B)
    (hdisj : ∀ m : ℤ, m ≠ 0 →
      Disjoint S ((fun w : ℂ ↦ w + (2 * Real.pi * m : ℝ) * Complex.I) '' S)) :
    volume S ≤ ENNReal.ofReal (2 * Real.pi * (B - A)) := by
  let shift : ℤ → ℂ → ℂ := fun m w ↦ w + (2 * Real.pi * m : ℝ) * Complex.I
  let Q : Set ℂ := {w : ℂ | A ≤ w.re ∧ w.re ≤ B ∧ 0 ≤ w.im ∧ w.im < 2 * Real.pi}
  let S_m : ℤ → Set ℂ := fun m ↦ (shift m '' S) ∩ Q
  have hQ_meas : MeasurableSet Q :=
    (isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
      ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
        ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
          (isOpen_lt Complex.continuous_im continuous_const).measurableSet))
  have hSm_meas : ∀ m : ℤ, MeasurableSet (S_m m) := fun m ↦ by
    have himg : shift m '' S =
        (fun w : ℂ ↦ w + (-((2 * Real.pi * m : ℝ) * Complex.I))) ⁻¹' S := by
      ext w; simp only [Set.mem_image, Set.mem_preimage, shift]
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro h; exact ⟨w + (-((2 * Real.pi * m : ℝ) * Complex.I)), h, by ring⟩
    exact (himg ▸ hS.preimage (continuous_id.add continuous_const).measurable).inter hQ_meas
  have hcov : S ⊆ ⋃ m : ℤ, (shift m) ⁻¹' (S_m m) := by
    intro w hw
    let m : ℤ := -⌊w.im / (2 * Real.pi)⌋
    refine Set.mem_iUnion.mpr ⟨m, ⟨w, hw, rfl⟩, ?_⟩
    have h2π : 0 < 2 * Real.pi := by positivity
    have hre_m : (shift m w).re = w.re := by simp [shift]
    have him_m : (shift m w).im = w.im - ⌊w.im / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      simp [shift, m]; ring
    have hfl := Int.floor_le (w.im / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (w.im / (2 * Real.pi))
    refine ⟨hre_m.symm ▸ (hre w hw).1, hre_m.symm ▸ (hre w hw).2, ?_, ?_⟩
    · rw [him_m]; have := (le_div_iff₀ h2π).mp hfl; linarith
    · rw [him_m]; have := (div_lt_iff₀ h2π).mp hlt; linarith
  have hpair : Pairwise (Disjoint on S_m) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨⟨w₁, hw₁, rfl⟩, _⟩ ⟨⟨w₂, hw₂, hEq⟩, _⟩
    have hdiff : w₁ = shift (m₂ - m₁) w₂ := by
      have h1 : w₁ + ((2 * Real.pi * (m₁ : ℝ) : ℝ) : ℂ) * Complex.I =
          w₂ + ((2 * Real.pi * (m₂ : ℝ) : ℝ) : ℂ) * Complex.I := hEq.symm
      dsimp only [shift]
      simp only [Int.cast_sub, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_intCast,
        Complex.ofReal_ofNat] at h1 ⊢
      linear_combination h1
    exact Set.disjoint_left.mp (hdisj (m₂ - m₁) (sub_ne_zero.mpr hne.symm)) hw₁
      ⟨w₂, hw₂, hdiff.symm⟩
  have hvol_Sm : ∀ m : ℤ, volume ((shift m) ⁻¹' (S_m m)) = volume (S_m m) := fun m ↦
    measure_preimage_add_right volume ((2 * Real.pi * m : ℝ) * Complex.I) (S_m m)
  have hvol_Q : volume Q = ENNReal.ofReal (2 * Real.pi * (B - A)) := by
    have hpreQ : Complex.measurableEquivRealProd ⁻¹'
        (Set.Icc A B ×ˢ Set.Ico 0 (2 * Real.pi)) = Q := by
      ext w
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hvol_eq : volume Q = volume (Set.Icc A B ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)) := by
      rw [← hpreQ]
      exact Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Ico).nullMeasurableSet
    rw [hvol_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico,
      sub_zero, ← ENNReal.ofReal_mul (sub_nonneg.mpr hAB), mul_comm (B - A) (2 * Real.pi)]
  calc volume S
      ≤ volume (⋃ m : ℤ, (shift m) ⁻¹' (S_m m)) := measure_mono hcov
    _ ≤ ∑' m : ℤ, volume ((shift m) ⁻¹' (S_m m)) := measure_iUnion_le _
    _ = ∑' m : ℤ, volume (S_m m) := by simp_rw [hvol_Sm]
    _ = volume (⋃ m : ℤ, S_m m) := (measure_iUnion hpair hSm_meas).symm
    _ ≤ volume Q := measure_mono (Set.iUnion_subset fun _ ↦ inter_subset_right)
    _ = ENNReal.ofReal (2 * Real.pi * (B - A)) := hvol_Q

/-- Integral of a continuous real function over a complex rectangle
$R = [x_1, x_2] \times [-h, h]$ expressed as an iterated interval integral. -/
private lemma integral_complex_rect {f : ℂ → ℝ} {x₁ x₂ h : ℝ} (hx : x₁ ≤ x₂) (hh : 0 ≤ h)
    (hf : ContinuousOn f
      {u : ℂ | x₁ ≤ u.re ∧ u.re ≤ x₂ ∧ -h ≤ u.im ∧ u.im ≤ h}) :
    ∫ u in {u : ℂ | x₁ ≤ u.re ∧ u.re ≤ x₂ ∧ -h ≤ u.im ∧ u.im ≤ h}, f u =
      ∫ y in (-h)..h, ∫ x in x₁..x₂, f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  let R : Set ℂ := {u : ℂ | x₁ ≤ u.re ∧ u.re ≤ x₂ ∧ -h ≤ u.im ∧ u.im ≤ h}
  let Rprod : Set (ℝ × ℝ) := Set.Icc x₁ x₂ ×ˢ Set.Icc (-h) h
  have hpre : Complex.measurableEquivRealProd ⁻¹' Rprod = R := by
    ext u
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hsymm : ∀ p : ℝ × ℝ,
      Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
    fun p ↦ by apply Complex.ext <;> simp
  have hvol : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hint1 : ∫ u in R, f u = ∫ p in Rprod, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have h1 := hvol.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding f R
    have hpre2 : Complex.measurableEquivRealProd.symm ⁻¹' R = Rprod := by
      rw [← hpre]; ext p; simp
    rw [hpre2] at h1
    simpa [hsymm] using h1.symm
  rw [hint1]
  have hcont_prod :
      ContinuousOn (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Rprod :=
    hf.comp ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
      fun p hp ↦ ⟨by simpa using hp.1.1, by simpa using hp.1.2,
        by simpa using hp.2.1, by simpa using hp.2.2⟩
  have hint_prod :
      IntegrableOn (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) Rprod :=
    hcont_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_prod' : Integrable (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      ((volume.restrict (Set.Icc x₁ x₂)).prod (volume.restrict (Set.Icc (-h) h))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hint_prod']
  have hIcc : ∀ a b : ℝ, a ≤ b → ∀ g : ℝ → ℝ,
      ∫ t in Set.Icc a b, g t = ∫ t in a..b, g t := fun a b hab g ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  rw [hIcc (-h) h (by linarith)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [hIcc x₁ x₂ hx]

/-- Area–length rectangle contradiction on a left half-strip
$T = \{\mathrm{Re}\, u < x_0,\ |\mathrm{Im}\, u| < 2 h\}$: no holomorphic injection
$W : T \to \mathbb{C}$ whose image is disjoint from all nonzero $2\pi i \mathbb{Z}$-translates
can satisfy $W(u - a) - W(u) \to i\theta$ ($\theta \ne 0$, $a > 0$) uniformly as
$\mathrm{Re}\, u \to -\infty$. -/
private lemma false_of_halfStrip_shift_tendsto_pureImag {W : ℂ → ℂ} {x₀ h a θ : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hθ : θ ≠ 0)
    (hW_diff : DifferentiableOn ℂ W {u : ℂ | u.re < x₀ ∧ |u.im| < 2 * h})
    (hW_inj : Set.InjOn W {u : ℂ | u.re < x₀ ∧ |u.im| < 2 * h})
    (hW_disj : ∀ m : ℤ, m ≠ 0 →
      Disjoint (W '' {u : ℂ | u.re < x₀ ∧ |u.im| < 2 * h})
        ((fun w : ℂ ↦ w + (2 * Real.pi * m : ℝ) * Complex.I) ''
          (W '' {u : ℂ | u.re < x₀ ∧ |u.im| < 2 * h})))
    (hshift : ∀ ε > 0, ∃ x₁ < x₀, ∀ u : ℂ, u.re < x₁ → |u.im| < 2 * h →
      ‖W (u - (a : ℂ)) - W u - (θ : ℂ) * Complex.I‖ < ε) : False := by
  let T : Set ℂ := {u : ℂ | u.re < x₀ ∧ |u.im| < 2 * h}
  have hT_open : IsOpen T :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  set ε : ℝ := min (|θ| / 2) (h * θ ^ 2 / (16 * Real.pi * a))
  have hε_pos : 0 < ε := lt_min (half_pos (abs_pos.mpr hθ)) (by positivity)
  obtain ⟨x₁, hx₁_lt, hx₁⟩ := hshift ε hε_pos
  set X : ℝ := x₁ - 1
  have hX_lt : X < x₁ := by dsimp only [X]; linarith
  have hX_lt0 : X < x₀ := hX_lt.trans hx₁_lt
  let R₀ : Set ℂ := {u : ℂ | X - a ≤ u.re ∧ u.re ≤ X ∧ -h ≤ u.im ∧ u.im ≤ h}
  have hR₀_sub : R₀ ⊆ T := fun u hu ↦
    ⟨lt_of_le_of_lt hu.2.1 hX_lt0, by rw [abs_lt]; exact ⟨by linarith [hh, hu.2.2.1],
      by linarith [hh, hu.2.2.2]⟩⟩
  have hR₀_cpt : IsCompact R₀ := isCompact_complex_rect
  have hreW_cont : ContinuousOn (fun u : ℂ ↦ |(W u).re|) R₀ :=
    (continuous_abs.comp Complex.continuous_re).continuousOn.comp
      (hW_diff.continuousOn.mono hR₀_sub) (Set.mapsTo_image _ _)
  have hR₀_ne : R₀.Nonempty := ⟨(X : ℂ), by simp [R₀, ha.le, hh.le]⟩
  obtain ⟨uM, _, huM⟩ := hR₀_cpt.exists_isMaxOn hR₀_ne hreW_cont
  set M₀ : ℝ := |(W uM).re|
  have hM₀_nonneg : 0 ≤ M₀ := abs_nonneg _
  have hM₀_bd : ∀ u ∈ R₀, |(W u).re| ≤ M₀ := fun u hu ↦ huM hu
  have hineq : ∀ N : ℕ, 1 ≤ N →
      h * θ ^ 2 / (2 * a) * (N : ℝ) ≤ 4 * Real.pi * (M₀ + ε * (N : ℝ)) := by
    intro N hN
    let QN : Set ℂ :=
      {u : ℂ | X - (N : ℝ) * a ≤ u.re ∧ u.re ≤ X ∧ -h ≤ u.im ∧ u.im ≤ h}
    have hQN_sub : QN ⊆ T := fun u hu ↦
      ⟨lt_of_le_of_lt hu.2.1 hX_lt0, by rw [abs_lt]; exact ⟨by linarith [hh, hu.2.2.1],
        by linarith [hh, hu.2.2.2]⟩⟩
    have hQN_cpt : IsCompact QN := isCompact_complex_rect
    have hXNa : X - (N : ℝ) * a ≤ X := by
      have : (0 : ℝ) ≤ (N : ℝ) * a := by positivity
      linarith
    have hre_QN : ∀ u ∈ QN,
        -(M₀ + ε * (N : ℝ)) ≤ (W u).re ∧ (W u).re ≤ M₀ + ε * (N : ℝ) := by
      intro u hu
      have hbd : ∀ k : ℕ, ∀ v : ℂ, X - ((k + 1 : ℕ) : ℝ) * a ≤ v.re → v.re ≤ X →
          -h ≤ v.im → v.im ≤ h → |(W v).re| ≤ M₀ + ε * (k : ℝ) := by
        intro k
        induction k with
        | zero =>
          intro v hv1 hv2 hv3 hv4
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact hM₀_bd v ⟨by simpa using hv1, hv2, hv3, hv4⟩
        | succ k ih =>
          intro v hv1 hv2 hv3 hv4
          by_cases hvR₀ : X - a ≤ v.re
          · exact (hM₀_bd v ⟨hvR₀, hv2, hv3, hv4⟩).trans (by
              have : (0 : ℝ) ≤ ε * ((k + 1 : ℕ) : ℝ) := by positivity
              linarith)
          · push Not at hvR₀
            set v' : ℂ := v + (a : ℂ)
            have hv'_re1 : X - ((k + 1 : ℕ) : ℝ) * a ≤ v'.re := by
              have : v'.re = v.re + a := by simp [v']
              push_cast at hv1 ⊢; linarith
            have hv'_re2 : v'.re ≤ X := by
              have : v'.re = v.re + a := by simp [v']
              linarith
            have hv'_im : v'.im = v.im := by simp [v']
            have hih := ih v' hv'_re1 hv'_re2 (hv'_im ▸ hv3) (hv'_im ▸ hv4)
            have hstep := hx₁ v' (lt_of_le_of_lt hv'_re2 hX_lt)
              (by rw [hv'_im, abs_lt]; exact ⟨by linarith [hh, hv3], by linarith [hh, hv4]⟩)
            have hsub_eq : v' - (a : ℂ) = v := by dsimp only [v']; ring
            rw [hsub_eq] at hstep
            have hre_step : |(W v).re - (W v').re| ≤ ε := by
              have hre_eq :
                  (W v - W v' - (θ : ℂ) * Complex.I).re = (W v).re - (W v').re := by simp
              rw [← hre_eq]
              exact (Complex.abs_re_le_norm _).trans hstep.le
            have htri : |(W v).re| ≤ |(W v).re - (W v').re| + |(W v').re| := by
              simpa [sub_add_cancel] using abs_add_le ((W v).re - (W v').re) (W v').re
            push_cast; linarith
      have hN1 : (N : ℝ) = (((N - 1) + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hres := hbd (N - 1) u (by rw [← hN1]; exact hu.1) hu.2.1 hu.2.2.1 hu.2.2.2
      have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hres2 : |(W u).re| ≤ M₀ + ε * (N : ℝ) := by nlinarith
      exact abs_le.mp hres2
    have hvol_upper : (volume (W '' QN)).toReal ≤ 4 * Real.pi * (M₀ + ε * (N : ℝ)) := by
      have hmeas_img : MeasurableSet (W '' QN) :=
        (hQN_cpt.image_of_continuousOn (hW_diff.continuousOn.mono hQN_sub)).measurableSet
      have hdisj_QN : ∀ m : ℤ, m ≠ 0 →
          Disjoint (W '' QN)
            ((fun w : ℂ ↦ w + (2 * Real.pi * m : ℝ) * Complex.I) '' (W '' QN)) :=
        fun m hm ↦ (hW_disj m hm).mono (Set.image_mono hQN_sub)
          (Set.image_mono (Set.image_mono hQN_sub))
      have hM_nn : 0 ≤ M₀ + ε * (N : ℝ) := by positivity
      have hle_vol := volume_le_two_pi_mul_width_of_disjoint_shifts
        (A := -(M₀ + ε * (N : ℝ))) (B := M₀ + ε * (N : ℝ))
        (by linarith) hmeas_img (fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hre_QN u hu) hdisj_QN
      have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_vol
      have hpos_rhs : 0 ≤ 2 * Real.pi * (M₀ + ε * (N : ℝ) - -(M₀ + ε * (N : ℝ))) := by
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        nlinarith
      rw [ENNReal.toReal_ofReal hpos_rhs] at hle_real
      linarith
    have harea_eq : ∫ u in QN, ‖deriv W u‖ ^ 2 = (volume (W '' QN)).toReal :=
      TauCeti.integral_norm_deriv_sq_eq_toReal_volume_image
        (fun u hu ↦ hW_diff.differentiableAt (hT_open.mem_nhds (hQN_sub hu)))
        hQN_cpt.measurableSet.nullMeasurableSet (hW_inj.mono hQN_sub)
    have hslice : ∀ y ∈ Set.Icc (-h) h,
        (N : ℝ) * (|θ| / 2) ≤ ∫ x in (X - (N : ℝ) * a)..X,
          ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
      intro y hy
      have hcont_x :
          ContinuousOn (fun x : ℝ ↦ ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖)
            (Set.Icc (X - (N : ℝ) * a) X) :=
        continuous_norm.continuousOn.comp
          ((hW_diff.deriv hT_open).continuousOn.comp
            (Complex.continuous_ofReal.add continuous_const).continuousOn
            fun x hx ↦ hQN_sub ⟨by simpa using hx.1, by simpa using hx.2,
              by simpa using hy.1, by simpa using hy.2⟩)
          (Set.mapsTo_image _ _)
      have hsub_sum : ∀ k : ℕ, k ≤ N →
          (k : ℝ) * (|θ| / 2) ≤ ∫ x in (X - (k : ℝ) * a)..X,
            ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 : X - ((k + 1 : ℕ) : ℝ) * a ≤ X - (k : ℝ) * a := by push_cast; linarith
          have h2 : X - (k : ℝ) * a ≤ X := by
            have : (0 : ℝ) ≤ (k : ℝ) * a := by positivity
            linarith
          have hsub1 : Set.Icc (X - ((k + 1 : ℕ) : ℝ) * a) (X - (k : ℝ) * a) ⊆
              Set.Icc (X - (N : ℝ) * a) X := fun x hx ↦ by
            have hleN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
            have hle_a : ((k + 1 : ℕ) : ℝ) * a ≤ (N : ℝ) * a := by nlinarith
            exact ⟨by linarith [hx.1], hx.2.trans h2⟩
          have hsub2 : Set.Icc (X - (k : ℝ) * a) X ⊆ Set.Icc (X - (N : ℝ) * a) X :=
            fun x hx ↦ by
              have hleN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hk)
              have hle_a : (k : ℝ) * a ≤ (N : ℝ) * a := by nlinarith
              exact ⟨by linarith [hx.1], hx.2⟩
          have hI1 : IntervalIntegrable
              (fun x : ℝ ↦ ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume
              (X - ((k + 1 : ℕ) : ℝ) * a) (X - (k : ℝ) * a) :=
            (hcont_x.mono hsub1).intervalIntegrable_of_Icc h1
          have hI2 : IntervalIntegrable
              (fun x : ℝ ↦ ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖) volume
              (X - (k : ℝ) * a) X :=
            (hcont_x.mono hsub2).intervalIntegrable_of_Icc h2
          rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
          set xR : ℝ := X - (k : ℝ) * a
          set xL : ℝ := X - ((k + 1 : ℕ) : ℝ) * a
          have hxL_eq : xL = xR - a := by dsimp only [xL, xR]; push_cast; ring
          have hcont_dW : ContinuousOn
              (fun x : ℝ ↦ deriv W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc xL xR) :=
            (hW_diff.deriv hT_open).continuousOn.comp
              (Complex.continuous_ofReal.add continuous_const).continuousOn
              fun x hx ↦ hQN_sub ⟨by simpa using (hsub1 hx).1, by simpa using (hsub1 hx).2,
                by simpa using hy.1, by simpa using hy.2⟩
          have hftc : ∫ x in xL..xR, deriv W ((x : ℂ) + (y : ℂ) * Complex.I) =
              W ((xR : ℂ) + (y : ℂ) * Complex.I) - W ((xL : ℂ) + (y : ℂ) * Complex.I) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun x : ℝ ↦ W ((x : ℂ) + (y : ℂ) * Complex.I))
              (fun x hx ↦ ?_) (hcont_dW.intervalIntegrable_of_Icc h1)
            rw [Set.uIcc_of_le h1] at hx
            have hxT : (x : ℂ) + (y : ℂ) * Complex.I ∈ T :=
              hQN_sub ⟨by simpa using (hsub1 hx).1, by simpa using (hsub1 hx).2,
                by simpa using hy.1, by simpa using hy.2⟩
            have hdW := (hW_diff.differentiableAt (hT_open.mem_nhds hxT)).hasDerivAt
            exact (hdW.comp_add_const (x : ℂ) ((y : ℂ) * Complex.I)).comp_ofReal
          have hstep_norm : |θ| / 2 ≤ ∫ x in xL..xR,
              ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
            have hshift_pt := hx₁ ((xR : ℂ) + (y : ℂ) * Complex.I)
              (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                    mul_one, sub_self, add_zero]; linarith [h2, hX_lt])
              (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
                    mul_zero, add_zero, zero_add]; rw [abs_lt]
                  exact ⟨by linarith [hh, hy.1], by linarith [hh, hy.2]⟩)
            have hsub_pt : ((xR : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ) =
                (xL : ℂ) + (y : ℂ) * Complex.I := by
              rw [hxL_eq]; push_cast; ring
            rw [hsub_pt] at hshift_pt
            have hnorm_lb : |θ| / 2 ≤
                ‖W ((xR : ℂ) + (y : ℂ) * Complex.I) -
                  W ((xL : ℂ) + (y : ℂ) * Complex.I)‖ := by
              have htri := norm_sub_norm_le ((θ : ℂ) * Complex.I)
                (W ((xL : ℂ) + (y : ℂ) * Complex.I) - W ((xR : ℂ) + (y : ℂ) * Complex.I))
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
                norm_sub_rev ((θ : ℂ) * Complex.I),
                norm_sub_rev (W ((xL : ℂ) + (y : ℂ) * Complex.I))] at htri
              have hε_le : ε ≤ |θ| / 2 := min_le_left _ _
              linarith
            calc |θ| / 2
                ≤ ‖W ((xR : ℂ) + (y : ℂ) * Complex.I) -
                    W ((xL : ℂ) + (y : ℂ) * Complex.I)‖ := hnorm_lb
              _ = ‖∫ x in xL..xR, deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by rw [hftc]
              _ ≤ ∫ x in xL..xR, ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
                  intervalIntegral.norm_integral_le_integral_norm h1
          have hih := ih (Nat.le_of_succ_le hk)
          push_cast; linarith
      exact hsub_sum N le_rfl
    have hcont_norm : ContinuousOn (fun u : ℂ ↦ ‖deriv W u‖) QN :=
      continuous_norm.continuousOn.comp ((hW_diff.deriv hT_open).continuousOn.mono hQN_sub)
        (Set.mapsTo_image _ _)
    have hL1_lb : h * |θ| * (N : ℝ) ≤ ∫ u in QN, ‖deriv W u‖ := by
      rw [integral_complex_rect hXNa hh.le hcont_norm]
      have hconst : ∫ _y in (-h)..h, (N : ℝ) * (|θ| / 2) = h * |θ| * (N : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const ?_ hslice
      have hint_joint : IntegrableOn (fun p : ℝ × ℝ ↦
          ‖deriv W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
          (Set.Icc (X - (N : ℝ) * a) X ×ˢ Set.Icc (-h) h) :=
        (hcont_norm.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
          fun p hp ↦ ⟨by simpa using hp.1.1, by simpa using hp.1.2,
            by simpa using hp.2.1, by simpa using hp.2.2⟩).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hint_y : IntegrableOn (fun y : ℝ ↦
          ∫ x in Set.Icc (X - (N : ℝ) * a) X, ‖deriv W ((x : ℂ) + (y : ℂ) * Complex.I)‖)
          (Set.Icc (-h) h) := by
        have hprod : Integrable (fun p : ℝ × ℝ ↦
            ‖deriv W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
            ((volume.restrict (Set.Icc (X - (N : ℝ) * a) X)).prod
              (volume.restrict (Set.Icc (-h) h))) := by
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hprod.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      refine hint_y.congr_fun (fun y _ ↦ ?_) measurableSet_Icc
      symm
      rw [intervalIntegral.integral_of_le hXNa, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hvol_QN : (volume QN).toReal = 2 * h * ((N : ℝ) * a) := by
      have hpre : Complex.measurableEquivRealProd ⁻¹'
          (Set.Icc (X - (N : ℝ) * a) X ×ˢ Set.Icc (-h) h) = QN := by
        ext u
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hvol_eq : volume QN = volume (Set.Icc (X - (N : ℝ) * a) X ×ˢ Set.Icc (-h) h) := by
        rw [← hpre]
        exact Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      have hNa_nn : 0 ≤ X - (X - (N : ℝ) * a) := by linarith
      rw [hvol_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hNa_nn, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hCS : (∫ u in QN, ‖deriv W u‖) ^ 2 ≤
        (volume QN).toReal * ∫ u in QN, ‖deriv W u‖ ^ 2 := by
      have hI1 : IntegrableOn (fun u : ℂ ↦ ‖deriv W u‖) QN :=
        hcont_norm.integrableOn_compact hQN_cpt
      have hI2 : IntegrableOn (fun u : ℂ ↦ ‖deriv W u‖ ^ 2) QN :=
        (hcont_norm.pow 2).integrableOn_compact hQN_cpt
      have hIc : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) QN :=
        continuousOn_const.integrableOn_compact hQN_cpt
      set V : ℝ := (volume QN).toReal
      have hV_pos : 0 < V := by rw [hvol_QN]; positivity
      set c : ℝ := (∫ u in QN, ‖deriv W u‖) / V
      have hnn : 0 ≤ ∫ u in QN, (‖deriv W u‖ - c) ^ 2 :=
        MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ u in QN, (‖deriv W u‖ - c) ^ 2 =
          (∫ u in QN, ‖deriv W u‖ ^ 2) - 2 * c * (∫ u in QN, ‖deriv W u‖) + c ^ 2 * V := by
        have hIsub : IntegrableOn (fun u : ℂ ↦ ‖deriv W u‖ ^ 2 - (2 * c) * ‖deriv W u‖) QN :=
          hI2.sub (hI1.const_mul (2 * c))
        have hIconst : IntegrableOn (fun _ : ℂ ↦ c ^ 2 * (1 : ℝ)) QN := hIc.const_mul (c ^ 2)
        have hfun : (fun u : ℂ ↦ (‖deriv W u‖ - c) ^ 2) =
            fun u ↦ (‖deriv W u‖ ^ 2 - (2 * c) * ‖deriv W u‖) + c ^ 2 * (1 : ℝ) := by
          ext u; ring
        rw [hfun,
          MeasureTheory.integral_add hIsub hIconst,
          MeasureTheory.integral_sub hI2 (hI1.const_mul (2 * c)),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
        rfl
      rw [hexp] at hnn
      have hmul := mul_nonneg hV_pos.le hnn
      have hsimp : V * ((∫ u in QN, ‖deriv W u‖ ^ 2) - 2 * c * (∫ u in QN, ‖deriv W u‖) +
          c ^ 2 * V) = V * (∫ u in QN, ‖deriv W u‖ ^ 2) - (∫ u in QN, ‖deriv W u‖) ^ 2 := by
        dsimp only [c]; field_simp [hV_pos.ne']; ring
      linarith
    have harea_lb : h * θ ^ 2 / (2 * a) * (N : ℝ) ≤ (volume (W '' QN)).toReal := by
      have hsq_lb : (h * |θ| * (N : ℝ)) ^ 2 ≤
          (2 * h * ((N : ℝ) * a)) * (volume (W '' QN)).toReal := by
        rw [← harea_eq, ← hvol_QN]
        exact (pow_le_pow_left₀ (by positivity) hL1_lb 2).trans hCS
      have hpos_den : 0 < 2 * h * ((N : ℝ) * a) := by positivity
      have hdiv := (div_le_iff₀' hpos_den).mpr hsq_lb
      refine le_trans ?_ hdiv
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      have hθsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
      field_simp [hh.ne', ha.ne', hN_ne]
      nlinarith [hθsq]
    exact harea_lb.trans hvol_upper
  have hslope_pos : 0 < h * θ ^ 2 / (2 * a) - 4 * Real.pi * ε := by
    have hε_le : ε ≤ h * θ ^ 2 / (16 * Real.pi * a) := min_le_right _ _
    have hmul : 4 * Real.pi * ε ≤ h * θ ^ 2 / (4 * a) := by
      calc 4 * Real.pi * ε ≤ 4 * Real.pi * (h * θ ^ 2 / (16 * Real.pi * a)) :=
            mul_le_mul_of_nonneg_left hε_le (by positivity)
        _ = h * θ ^ 2 / (4 * a) := by field_simp [Real.pi_pos.ne', ha.ne']; ring
    have hpos_q : 0 < h * θ ^ 2 / (4 * a) := by positivity
    have h24 : h * θ ^ 2 / (2 * a) = 2 * (h * θ ^ 2 / (4 * a)) := by ring
    linarith
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (4 * Real.pi * M₀ / (h * θ ^ 2 / (2 * a) - 4 * Real.pi * ε) + 1)
  have hN1 : 1 ≤ N := by
    have hnn : 0 ≤ 4 * Real.pi * M₀ / (h * θ ^ 2 / (2 * a) - 4 * Real.pi * ε) :=
      div_nonneg (by positivity) hslope_pos.le
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  have hcontra := hineq N hN1
  have hbig : 4 * Real.pi * M₀ < (h * θ ^ 2 / (2 * a) - 4 * Real.pi * ε) * (N : ℝ) := by
    rw [← div_lt_iff₀' hslope_pos]; linarith
  linarith

/-- **Milnor's Snail Lemma**: at the landing point $z_* \in \mathbb{C}$ of a periodic dynamical ray
of a bounded holomorphic injection $\psi : \mathbb{D} \to \mathbb{C}$ conjugating $w \mapsto w^d$
($d \ge 2$) to a continuous sphere map $g$ locally represented by an analytic germ $g_{\mathbb{C}}$,
the multiplier $\lambda = g_{\mathbb{C}}'(z_*)$ satisfies either $|\lambda| > 1$ or $\lambda = 1$.
-/
theorem milnor_snail_lemma {ψ : ℂ → ℂ} {g : OnePoint ℂ → OnePoint ℂ} {gC : ℂ → ℂ}
    {d : ℕ} (hd : 2 ≤ d) {η : Circle} (hη : η ^ d = η)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_inj : Set.InjOn ψ (Metric.ball 0 1))
    (hψ_bdd : Bornology.IsBounded (ψ '' Metric.ball 0 1))
    (hg_cont : Continuous g)
    (hg_fin : {z : OnePoint ℂ | g z = z}.Finite)
    (hconj : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      g (ψ w : OnePoint ℂ) = (ψ (w ^ d) : OnePoint ℂ))
    {z_star : ℂ}
    (hland : Filter.Tendsto (fun t : ℝ ↦ ψ ((t : ℂ) * (η : ℂ)))
      (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds z_star))
    (hgC_an : AnalyticAt ℂ gC z_star)
    (hgC_eq : ∀ᶠ z : ℂ in nhds z_star, g (z : OnePoint ℂ) = (gC z : OnePoint ℂ)) :
    1 < ‖deriv gC z_star‖ ∨ deriv gC z_star = 1 := by
  obtain ⟨z₁, hz₁_fix, hz₁_not, hland₁, hstolz₁⟩ :=
    exists_periodic_ray_landing_and_stolz hd hη hψ_diff hψ_inj hψ_bdd hg_cont hg_fin hconj
  have h1_cl : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact Set.right_mem_Icc.mpr zero_le_one
  have hnb : (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp h1_cl
  have hz_eq : z₁ = z_star := tendsto_nhds_unique hland₁ hland
  rw [hz_eq] at hz₁_fix hz₁_not hstolz₁
  have hgC_fix : gC z_star = z_star := by
    have h1 := hgC_eq.self_of_nhds
    exact OnePoint.coe_injective (h1.symm.trans hz₁_fix)
  set lam : ℂ := deriv gC z_star
  by_cases hgt : 1 < ‖lam‖
  · exact Or.inl hgt
  by_cases hlam1 : lam = 1
  · exact Or.inr hlam1
  exfalso
  push Not at hgt
  rcases lt_or_eq_of_le hgt with hlt | heq1
  · -- Case 1: ‖lam‖ < 1 (attracting/superattracting fixed point).
    set q : ℝ := (‖lam‖ + 1) / 2
    have hq_lt1 : q < 1 := by dsimp only [q]; linarith
    have hhas : HasDerivAt gC lam z_star := hgC_an.differentiableAt.hasDerivAt
    have hlittle := hasDerivAt_iff_isLittleO.mp hhas
    have hbound := hlittle.bound (show 0 < (1 - ‖lam‖) / 2 by linarith)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hbound.and hgC_eq)
    have hψ0_ne : ψ 0 ≠ z_star := fun h0 ↦
      hz₁_not ⟨0, Metric.mem_ball_self zero_lt_one, h0⟩
    set δ : ℝ := min δ₁ (dist (ψ 0) z_star / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos (dist_pos.mpr hψ0_ne))
    have hcontract : ∀ z : ℂ, dist z z_star < δ →
        g (z : OnePoint ℂ) = (gC z : OnePoint ℂ) ∧
          dist (gC z) z_star ≤ q * dist z z_star := by
      intro z hz
      have hz1 : dist z z_star < δ₁ := lt_of_lt_of_le hz (min_le_left _ _)
      obtain ⟨hb, heq⟩ := hδ₁ hz1
      refine ⟨heq, ?_⟩
      rw [hgC_fix, smul_eq_mul] at hb
      rw [dist_eq_norm, dist_eq_norm]
      have htri : ‖gC z - z_star‖ ≤
          ‖gC z - z_star - (z - z_star) • lam‖ + ‖(z - z_star) • lam‖ := by
        simpa [sub_add_cancel] using norm_add_le (gC z - z_star - (z - z_star) • lam)
          ((z - z_star) • lam)
      rw [smul_eq_mul, norm_mul] at htri
      have hle : ‖gC z - z_star‖ ≤ ((1 - ‖lam‖) / 2 + ‖lam‖) * ‖z - z_star‖ := by linarith
      have hqeq : (1 - ‖lam‖) / 2 + ‖lam‖ = q := by dsimp only [q]; ring
      rwa [hqeq] at hle
    obtain ⟨t, ht_dist, ht_mem⟩ :=
      ((hland.eventually (Metric.ball_mem_nhds z_star hδ_pos)).and self_mem_nhdsWithin).exists
    have hη1 : ‖(η : ℂ)‖ = 1 := Circle.norm_coe η
    have hiter : ∀ k : ℕ,
        dist (ψ (((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ))) z_star < δ := by
      intro k
      induction k with
      | zero => simpa using ht_dist
      | succ k ih =>
        have hstep := hcontract _ ih
        have htd_pos : 0 < t ^ (d ^ k) := pow_pos ht_mem.1 _
        have htd_lt1 : t ^ (d ^ k) < 1 := pow_lt_one₀ ht_mem.1.le ht_mem.2 (by positivity)
        have hw_mem : ((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
            Real.norm_of_nonneg htd_pos.le]
          exact htd_lt1
        have hconj_k := hconj _ hw_mem
        rw [hstep.1, OnePoint.coe_eq_coe] at hconj_k
        have hpow_eq : (((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ)) ^ d =
            ((t ^ (d ^ (k + 1)) : ℝ) : ℂ) * (η : ℂ) := by
          rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul, ← pow_succ, ← Circle.coe_pow, hη]
        rw [hpow_eq] at hconj_k
        rw [← hconj_k]
        calc dist (gC (ψ (((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ)))) z_star
            ≤ q * dist (ψ (((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ))) z_star := hstep.2
          _ ≤ 1 * dist (ψ (((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ))) z_star :=
              mul_le_mul_of_nonneg_right hq_lt1.le dist_nonneg
          _ = dist (ψ (((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ))) z_star := one_mul _
          _ < δ := ih
    have ht_zero : Filter.Tendsto (fun k : ℕ ↦ ((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ))
        Filter.atTop (nhds (0 : ℂ)) := by
      have h1 : Filter.Tendsto (fun m : ℕ ↦ t ^ m) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one ht_mem.1.le ht_mem.2
      have hmono : StrictMono (fun k : ℕ ↦ d ^ k) :=
        strictMono_nat_of_lt_succ fun k ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
      have h2 : Filter.Tendsto (fun k : ℕ ↦ ((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ))
          Filter.atTop (nhds (((0 : ℝ) : ℂ) * (η : ℂ))) :=
        ((Complex.continuous_ofReal.mul continuous_const).continuousAt (x := 0)).tendsto.comp
          (h1.comp hmono.tendsto_atTop)
      simpa using h2
    have hψ_cont0 : ContinuousAt ψ 0 :=
      (hψ_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt
    have hdist_tend : Filter.Tendsto
        (fun k : ℕ ↦ dist (ψ (((t ^ (d ^ k) : ℝ) : ℂ) * (η : ℂ))) z_star)
        Filter.atTop (nhds (dist (ψ 0) z_star)) :=
      ((continuous_id.dist continuous_const).continuousAt.tendsto).comp
        (hψ_cont0.tendsto.comp ht_zero)
    have hle_δ : dist (ψ 0) z_star ≤ δ :=
      le_of_tendsto hdist_tend (Filter.Eventually.of_forall fun k ↦ (hiter k).le)
    have hδ_le : δ ≤ dist (ψ 0) z_star / 2 := min_le_right _ _
    linarith [dist_pos.mpr hψ0_ne]
  · -- Case 2: ‖lam‖ = 1 and lam ≠ 1.
    have hlam_ne0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at heq1; norm_num at heq1
    have hinv_norm : ‖lam⁻¹‖ = 1 := by rw [norm_inv, heq1, inv_one]
    have hinv_ne1 : lam⁻¹ ≠ 1 := fun h1 ↦ hlam1 (inv_eq_one.mp h1)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hgC_eq
    obtain ⟨s₁, hs₁_pos, hs₁⟩ := hstolz₁ δ₀ hδ₀_pos
    set h : ℝ := 1 / 10
    have hh_pos : 0 < h := by positivity
    set s₀ : ℝ := min 1 s₁
    have hs₀_pos : 0 < s₀ := lt_min zero_lt_one hs₁_pos
    set x₀ : ℝ := Real.log (s₀ / 2)
    let T : Set ℂ := {u : ℂ | u.re < x₀ ∧ |u.im| < 2 * h}
    have hT_open : IsOpen T :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hT_ne : T.Nonempty := ⟨((x₀ - 1 : ℝ) : ℂ), by simp [T, hh_pos]⟩
    have hT_sc : IsSimplyConnected T :=
      @SimplyConnectedSpace.ofContractible _ _ (Convex.contractibleSpace convex_halfStrip hT_ne)
    let Z : ℂ → ℂ := fun u ↦ -Complex.exp u
    have hZ_stolz : ∀ u ∈ T,
        0 < -(Z u).re ∧ -(Z u).re < s₁ ∧ |(Z u).im| < (-(Z u).re) / 4 ∧
          -(Z u).re < 1 := by
      intro u hu
      have hreZ : -(Z u).re = Real.exp u.re * Real.cos u.im := by
        simp [Z, Complex.exp_re]
      have himZ : (Z u).im = -(Real.exp u.re * Real.sin u.im) := by
        simp [Z, Complex.exp_im]
      have hy_lt : |u.im| < 1 / 5 := by have := hu.2; dsimp only [h] at this; linarith
      have hcos_lb : (4 : ℝ) / 5 ≤ Real.cos u.im := by
        have h1 : 1 - u.im ^ 2 / 2 ≤ Real.cos u.im := Real.one_sub_sq_div_two_le_cos
        have hsq : u.im ^ 2 < (1 / 5 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hy_lt]
        linarith
      have hsin_ub : |Real.sin u.im| < 1 / 5 :=
        lt_of_le_of_lt Real.abs_sin_le_abs hy_lt
      have hexp_lt : Real.exp u.re < s₀ / 2 := by
        rw [← Real.exp_log (half_pos hs₀_pos)]
        exact Real.exp_lt_exp.mpr hu.1
      have hs0_le_s1 : s₀ ≤ s₁ := min_le_right _ _
      have hs0_le_1 : s₀ ≤ 1 := min_le_left _ _
      rw [hreZ, himZ, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · have hcos1 : Real.cos u.im ≤ 1 := Real.cos_le_one _
        nlinarith [Real.exp_pos u.re]
      · nlinarith [Real.exp_pos u.re]
      · have hcos1 : Real.cos u.im ≤ 1 := Real.cos_le_one _
        nlinarith [Real.exp_pos u.re]
    let E : ℂ → ℂ := fun u ↦ Complex.exp (Z u) * (η : ℂ)
    have hE_ball : ∀ u ∈ T, E u ∈ Metric.ball (0 : ℂ) 1 := fun u hu ↦ by
      have hη1 : ‖(η : ℂ)‖ = 1 := Circle.norm_coe η
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr (by linarith [(hZ_stolz u hu).1])
    have hE_inj : Set.InjOn E T := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hη_ne : (η : ℂ) ≠ 0 := Circle.coe_ne_zero η
      have hexp_eq : Complex.exp (Z u₁) = Complex.exp (Z u₂) := mul_right_cancel₀ hη_ne hEq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have him1 : |(Z u₁).im| < 1 / 4 := by
        linarith [(hZ_stolz u₁ hu₁).2.2.1, (hZ_stolz u₁ hu₁).2.2.2]
      have him2 : |(Z u₂).im| < 1 / 4 := by
        linarith [(hZ_stolz u₂ hu₂).2.2.1, (hZ_stolz u₂ hu₂).2.2.2]
      have him_eq : (Z u₁).im = (Z u₂).im + k * (2 * Real.pi) := by
        have := congrArg Complex.im hk; simpa using this
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have habs : |(k : ℝ) * (2 * Real.pi)| = |(Z u₁).im - (Z u₂).im| := by
          rw [him_eq]; ring_nf
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
        have hlt1 : |(Z u₁).im - (Z u₂).im| < 1 / 2 := by
          have := abs_sub_le (Z u₁).im 0 (Z u₂).im
          simp only [sub_zero, zero_sub, abs_neg] at this; linarith
        nlinarith
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
      have hZ_eq : Complex.exp u₁ = Complex.exp u₂ := neg_injective hk
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hZ_eq
      have hm_im : u₁.im = u₂.im + m * (2 * Real.pi) := by
        have := congrArg Complex.im hm; simpa using this
      have hm0 : m = 0 := by
        by_contra hmne
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hmne
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have habs : |(m : ℝ) * (2 * Real.pi)| = |u₁.im - u₂.im| := by
          rw [hm_im]; ring_nf
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
        have hu12 : |u₁.im - u₂.im| < 4 * h := by
          have := abs_sub_le u₁.im 0 u₂.im
          simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hu₁.2, hu₂.2]
        dsimp only [h] at hu12; nlinarith
      rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
      exact hm
    let G : ℂ → ℂ := fun u ↦ ψ (E u) - z_star
    have hG_diff : DifferentiableOn ℂ G T :=
      (hψ_diff.comp (((Complex.differentiable_exp.comp
        Complex.differentiable_exp.neg).mul_const _).differentiableOn) hE_ball).sub
        (differentiableOn_const z_star)
    have hG_ne : ∀ u ∈ T, G u ≠ 0 := fun u hu h0 ↦
      hz₁_not ⟨E u, hE_ball u hu, sub_eq_zero.mp h0⟩
    have hG_inj : Set.InjOn G T := fun u₁ hu₁ u₂ hu₂ hEq ↦
      hE_inj hu₁ hu₂
        (hψ_inj (hE_ball u₁ hu₁) (hE_ball u₂ hu₂) (sub_left_injective hEq))
    obtain ⟨W, hW_diff, hW_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
      hT_sc hT_open hG_diff (fun ⟨u, hu, hEq⟩ ↦ hG_ne u hu hEq)
    have hW_exp' : ∀ u ∈ T, Complex.exp (W u) = G u := fun u hu ↦ hW_exp hu
    have hW_inj : Set.InjOn W T := fun u₁ hu₁ u₂ hu₂ hEq ↦
      hG_inj hu₁ hu₂ (by rw [← hW_exp' u₁ hu₁, ← hW_exp' u₂ hu₂, hEq])
    have hW_disj : ∀ m : ℤ, m ≠ 0 →
        Disjoint (W '' T)
          ((fun w : ℂ ↦ w + (2 * Real.pi * m : ℝ) * Complex.I) '' (W '' T)) := by
      intro m hm
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, hEq⟩
      have hexp : Complex.exp (W u₁) = Complex.exp (W u₂) := by
        rw [← hEq, Complex.exp_add]
        have h1 : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
          have : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [h1, mul_one]
      have hu_eq : u₁ = u₂ :=
        hG_inj hu₁ hu₂ (by rw [← hW_exp' u₁ hu₁, ← hW_exp' u₂ hu₂, hexp])
      rw [hu_eq] at hEq
      have hzero : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by
        linear_combination hEq
      have hm0 : (m : ℝ) = 0 := by
        have h2 := mul_eq_zero.mp hzero
        have h3 := h2.resolve_right Complex.I_ne_zero
        have h4 : (2 * Real.pi * (m : ℝ) : ℝ) = 0 := Complex.ofReal_eq_zero.mp h3
        exact (mul_eq_zero.mp h4).resolve_left (by positivity)
      exact hm (Int.cast_eq_zero.mp hm0)
    set a : ℝ := Real.log (d : ℝ)
    have ha_pos : 0 < a := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hZ_shift : ∀ u : ℂ, Z (u - (a : ℂ)) = Z u / (d : ℂ) := fun u ↦ by
      dsimp only [Z, a]
      rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
        Real.exp_log (by positivity : (0 : ℝ) < d), Complex.ofReal_natCast, div_eq_mul_inv,
        neg_mul]
    have hE_pow : ∀ u : ℂ, (E (u - (a : ℂ))) ^ d = E u := fun u ↦ by
      dsimp only [E]
      rw [mul_pow, ← Complex.exp_nat_mul, hZ_shift,
        mul_div_cancel₀ _ (by exact_mod_cast (by omega : d ≠ 0)), ← Circle.coe_pow, hη]
    have hT_shift : ∀ u ∈ T, u - (a : ℂ) ∈ T := fun u hu ↦
      ⟨by simp; linarith [hu.1, ha_pos], by simpa using hu.2⟩
    have hG_rel : ∀ u ∈ T, gC (ψ (E (u - (a : ℂ)))) = ψ (E u) := fun u hu ↦ by
      have hu_sh : u - (a : ℂ) ∈ T := hT_shift u hu
      have hst := hZ_stolz (u - (a : ℂ)) hu_sh
      have hE_eq : E (u - (a : ℂ)) =
          Complex.exp (-((-(Z (u - (a : ℂ))).re : ℝ) : ℂ) +
            ((Z (u - (a : ℂ))).im : ℂ) * Complex.I) * (η : ℂ) := by
        dsimp only [E]; congr 2; apply Complex.ext <;> simp
      have hdist : dist (ψ (E (u - (a : ℂ)))) z_star < δ₀ := by
        rw [hE_eq]
        exact hs₁ (-(Z (u - (a : ℂ))).re) (Z (u - (a : ℂ))).im hst.1 hst.2.1 hst.2.2.1
      have hg_eq := hδ₀ hdist
      have hcj := hconj (E (u - (a : ℂ))) (hE_ball (u - (a : ℂ)) hu_sh)
      rw [hE_pow u, hg_eq, OnePoint.coe_eq_coe] at hcj
      exact hcj
    have hratio : ∀ ε > 0, ∃ x₁ < x₀, ∀ u : ℂ, u.re < x₁ → |u.im| < 2 * h →
        ‖G (u - (a : ℂ)) / G u - lam⁻¹‖ < ε := by
      intro ε hε
      have hhas : HasDerivAt gC lam z_star := hgC_an.differentiableAt.hasDerivAt
      have hsub_tend : Filter.Tendsto (fun w : ℂ ↦ w - z_star)
          (nhdsWithin z_star {z_star}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,
          eventually_nhdsWithin_of_forall fun w hw ↦ sub_ne_zero.mpr hw⟩
        have h1 : Filter.Tendsto (fun w : ℂ ↦ w - z_star)
            (nhdsWithin z_star {z_star}ᶜ) (nhds (z_star - z_star)) :=
          ((continuousAt_id.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
        simpa [sub_self] using h1
      have hdiff_quot : Filter.Tendsto (fun w : ℂ ↦ (gC w - z_star) / (w - z_star))
          (nhdsWithin z_star {z_star}ᶜ) (nhds lam) := by
        refine (hhas.tendsto_slope_zero.comp hsub_tend).congr fun w ↦ ?_
        simp [hgC_fix, div_eq_inv_mul]
      have hinv_quot : Filter.Tendsto (fun w : ℂ ↦ (w - z_star) / (gC w - z_star))
          (nhdsWithin z_star {z_star}ᶜ) (nhds lam⁻¹) :=
        (hdiff_quot.inv₀ hlam_ne0).congr fun w ↦ by rw [inv_div]
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp
        (Metric.tendsto_nhds.mp hinv_quot ε hε)
      obtain ⟨s', hs'_pos, hs'⟩ := hstolz₁ δ' hδ'_pos
      set x₁ : ℝ := min x₀ (Real.log (s' / 2))
      have hx₁_le : x₁ ≤ x₀ := min_le_left _ _
      refine ⟨x₁ - 1, by linarith, fun u hu1 hu2 ↦ ?_⟩
      have huT : u ∈ T := ⟨by linarith, hu2⟩
      have hu_sh : u - (a : ℂ) ∈ T := hT_shift u huT
      have hst := hZ_stolz (u - (a : ℂ)) hu_sh
      have hre_lt : -(Z (u - (a : ℂ))).re < s' := by
        have hreZ : -(Z (u - (a : ℂ))).re = Real.exp (u.re - a) * Real.cos u.im := by
          simp [Z, Complex.exp_re]
        rw [hreZ]
        have hexp_lt : Real.exp (u.re - a) < s' / 2 := by
          rw [← Real.exp_log (half_pos hs'_pos)]
          exact Real.exp_lt_exp.mpr (by
            have : x₁ ≤ Real.log (s' / 2) := min_le_right _ _
            linarith)
        have hcos1 : Real.cos u.im ≤ 1 := Real.cos_le_one _
        nlinarith [Real.exp_pos (u.re - a)]
      have hE_eq : E (u - (a : ℂ)) =
          Complex.exp (-((-(Z (u - (a : ℂ))).re : ℝ) : ℂ) +
            ((Z (u - (a : ℂ))).im : ℂ) * Complex.I) * (η : ℂ) := by
        dsimp only [E]; congr 2; apply Complex.ext <;> simp
      have hdist_lt : dist (ψ (E (u - (a : ℂ)))) z_star < δ' := by
        rw [hE_eq]
        exact hs' (-(Z (u - (a : ℂ))).re) (Z (u - (a : ℂ))).im hst.1 hre_lt hst.2.2.1
      have hne_z : ψ (E (u - (a : ℂ))) ≠ z_star := sub_ne_zero.mp (hG_ne (u - (a : ℂ)) hu_sh)
      have hres : dist ((ψ (E (u - (a : ℂ))) - z_star) /
          (gC (ψ (E (u - (a : ℂ)))) - z_star)) lam⁻¹ < ε :=
        hδ' ⟨Metric.mem_ball.mpr hdist_lt, hne_z⟩
      rw [hG_rel u huT] at hres
      simpa [G, dist_eq_norm] using hres
    obtain ⟨x_c, hx_c_lt, hx_c⟩ := hratio (1 / 2) (by positivity)
    let Tc : Set ℂ := {u : ℂ | u.re < x_c ∧ |u.im| < 2 * h}
    let D : ℂ → ℂ := fun u ↦ W (u - (a : ℂ)) - W u
    have hD_cont : ContinuousOn D Tc := by
      have hsub1 : Tc ⊆ T := fun u hu ↦ ⟨hu.1.trans hx_c_lt, hu.2⟩
      exact (hW_diff.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun u hu ↦ hT_shift u (hsub1 hu)).sub (hW_diff.continuousOn.mono hsub1)
    let log_near : ℂ → ℂ := fun u ↦
      Complex.log (lam⁻¹) + Complex.log (G (u - (a : ℂ)) / G u * lam)
    have hlog_near_cont : ContinuousOn log_near Tc := by
      refine continuousOn_const.add ?_
      intro u hu
      have h1 : ‖G (u - (a : ℂ)) / G u * lam - 1‖ < 1 / 2 := by
        have hmul :
            G (u - (a : ℂ)) / G u * lam - 1 = (G (u - (a : ℂ)) / G u - lam⁻¹) * lam := by
          field_simp [hlam_ne0]
        rw [hmul, norm_mul, heq1, mul_one]
        exact hx_c u hu.1 hu.2
      have hre_pos : 0 < (G (u - (a : ℂ)) / G u * lam).re := by
        have hre_le := (Complex.abs_re_le_norm _).trans h1.le
        have hre_sub : (G (u - (a : ℂ)) / G u * lam - 1).re =
            (G (u - (a : ℂ)) / G u * lam).re - 1 := by simp
        rw [hre_sub] at hre_le
        linarith [(abs_le.mp hre_le).1]
      have hcont_arg : ContinuousAt (fun v : ℂ ↦ G (v - (a : ℂ)) / G v * lam) u := by
        have huT : u ∈ T := ⟨hu.1.trans hx_c_lt, hu.2⟩
        have hu_sh : u - (a : ℂ) ∈ T := hT_shift u huT
        have h1c : ContinuousAt (fun v : ℂ ↦ G (v - (a : ℂ))) u :=
          ContinuousAt.comp (g := G) (f := fun v : ℂ ↦ v - (a : ℂ))
            (hG_diff.differentiableAt (hT_open.mem_nhds hu_sh)).continuousAt
            (continuousAt_id.sub continuousAt_const)
        have h2c : ContinuousAt G u :=
          (hG_diff.differentiableAt (hT_open.mem_nhds huT)).continuousAt
        exact (h1c.div h2c (hG_ne u huT)).mul continuousAt_const
      exact (ContinuousAt.comp (g := Complex.log)
        (f := fun v : ℂ ↦ G (v - (a : ℂ)) / G v * lam)
        (continuousAt_clog (Or.inl hre_pos)) hcont_arg).continuousWithinAt
    have hdiff_2pi : ∀ u ∈ Tc,
        ∃ k : ℤ, D u - log_near u = (k : ℂ) * (2 * Real.pi * Complex.I) := fun u hu ↦ by
      have huT : u ∈ T := ⟨hu.1.trans hx_c_lt, hu.2⟩
      have hu_sh : u - (a : ℂ) ∈ T := hT_shift u huT
      have hexpD : Complex.exp (D u) = G (u - (a : ℂ)) / G u := by
        dsimp only [D]
        rw [Complex.exp_sub, hW_exp' _ hu_sh, hW_exp' _ huT]
      have harg_ne0 : G (u - (a : ℂ)) / G u * lam ≠ 0 :=
        mul_ne_zero (div_ne_zero (hG_ne _ hu_sh) (hG_ne _ huT)) hlam_ne0
      have hexpL : Complex.exp (log_near u) = G (u - (a : ℂ)) / G u := by
        dsimp only [log_near]
        rw [Complex.exp_add, Complex.exp_log (inv_ne_zero hlam_ne0), Complex.exp_log harg_ne0]
        field_simp [hlam_ne0]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexpD.trans hexpL.symm)
      exact ⟨k, by linear_combination hk⟩
    have hTc_conn : IsConnected Tc :=
      convex_halfStrip.isConnected ⟨((x_c - 1 : ℝ) : ℂ), by simp [hh_pos]⟩
    obtain ⟨u₀, hu₀⟩ := hTc_conn.nonempty
    obtain ⟨k₀, hk₀⟩ := hdiff_2pi u₀ hu₀
    have h2πi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hconst_k : ∀ u ∈ Tc, D u - log_near u = (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by
      intro u hu
      let f_int : ℂ → ℂ := fun v ↦ (D v - log_near v) / (2 * Real.pi * Complex.I)
      have hf_cont : ContinuousOn f_int Tc := (hD_cont.sub hlog_near_cont).div_const _
      have hf_vals : ∀ v ∈ Tc, ∃ k : ℤ, f_int v = (k : ℂ) := fun v hv ↦ by
        obtain ⟨k, hk⟩ := hdiff_2pi v hv
        exact ⟨k, by dsimp only [f_int]; rw [hk, mul_div_cancel_right₀ _ h2πi]⟩
      have hfu₀ : f_int u₀ = (k₀ : ℂ) := by
        dsimp only [f_int]; rw [hk₀, mul_div_cancel_right₀ _ h2πi]
      have hf_eq : f_int u = f_int u₀ := by
        by_contra hne
        let S₁ : Set ℂ := {w : ℂ | ‖w - (k₀ : ℂ)‖ < 1 / 2}
        let S₂ : Set ℂ := {w : ℂ | 1 / 2 < ‖w - (k₀ : ℂ)‖}
        have hcov : f_int '' Tc ⊆ S₁ ∪ S₂ := by
          rintro _ ⟨v, hv, rfl⟩
          obtain ⟨k, hk⟩ := hf_vals v hv
          by_cases hkk : k = k₀
          · left
            change ‖f_int v - (k₀ : ℂ)‖ < 1 / 2
            rw [hk, hkk, sub_self, norm_zero]; norm_num
          · right
            change 1 / 2 < ‖f_int v - (k₀ : ℂ)‖
            rw [hk, ← Int.cast_sub, Complex.norm_intCast]
            have h1 : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by
              exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkk)
            linarith
        have hS1_ne : (f_int '' Tc ∩ S₁).Nonempty := by
          refine ⟨f_int u₀, ⟨u₀, hu₀, rfl⟩, ?_⟩
          change ‖f_int u₀ - (k₀ : ℂ)‖ < 1 / 2
          rw [hfu₀, sub_self, norm_zero]; norm_num
        have hS2_ne : (f_int '' Tc ∩ S₂).Nonempty := by
          obtain ⟨ku, hku⟩ := hf_vals u hu
          have hkne : ku ≠ k₀ := fun h ↦ hne (by rw [hku, hfu₀, h])
          refine ⟨f_int u, ⟨u, hu, rfl⟩, ?_⟩
          change 1 / 2 < ‖f_int u - (k₀ : ℂ)‖
          rw [hku, ← Int.cast_sub, Complex.norm_intCast]
          have h1 : (1 : ℝ) ≤ |((ku - k₀ : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkne)
          linarith
        obtain ⟨w, -, hw1, hw2⟩ := (hTc_conn.isPreconnected.image f_int hf_cont) S₁ S₂
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
          hcov hS1_ne hS2_ne
        exact lt_asymm (show ‖w - (k₀ : ℂ)‖ < 1 / 2 from hw1)
          (show 1 / 2 < ‖w - (k₀ : ℂ)‖ from hw2)
      have h1 : (D u - log_near u) / (2 * Real.pi * Complex.I) = (k₀ : ℂ) := by
        change f_int u = (k₀ : ℂ); rw [hf_eq, hfu₀]
      exact (div_eq_iff h2πi).mp h1
    set θ : ℝ := Complex.arg (lam⁻¹) + 2 * Real.pi * (k₀ : ℝ)
    have hθ_ne : θ ≠ 0 := by
      intro h0
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = lam⁻¹ := by
        dsimp only [θ]
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h1 : Complex.exp (((2 * Real.pi * (k₀ : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
          have : (((2 * Real.pi * (k₀ : ℝ) : ℝ) : ℂ) * Complex.I) =
              (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [h1, mul_one]
        have h2 := Complex.norm_mul_exp_arg_mul_I (lam⁻¹)
        rwa [hinv_norm, Complex.ofReal_one, one_mul] at h2
      rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hexp
      exact hinv_ne1 hexp.symm
    have hlog_lam_eq : Complex.log (lam⁻¹) + (k₀ : ℂ) * (2 * Real.pi * Complex.I) =
        (θ : ℂ) * Complex.I := by
      rw [Complex.log, hinv_norm, Real.log_one, Complex.ofReal_zero, zero_add]
      dsimp only [θ]; push_cast; ring
    have hW_shift : ∀ ε > 0, ∃ x₁ < x₀, ∀ u : ℂ, u.re < x₁ → |u.im| < 2 * h →
        ‖W (u - (a : ℂ)) - W u - (θ : ℂ) * Complex.I‖ < ε := by
      intro ε hε
      have hlog1 : ContinuousAt Complex.log 1 := continuousAt_clog (Or.inl zero_lt_one)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hlog1 ε hε
      obtain ⟨x₁, hx₁_lt, hx₁⟩ :=
        hratio (min δ₁ (1 / 2)) (lt_min hδ₁_pos (by positivity))
      refine ⟨min x₁ x_c, lt_of_le_of_lt (min_le_left _ _) hx₁_lt, fun u hu1 hu2 ↦ ?_⟩
      have huTc : u ∈ Tc := ⟨lt_of_lt_of_le hu1 (min_le_right _ _), hu2⟩
      have hu_x1 : u.re < x₁ := lt_of_lt_of_le hu1 (min_le_left _ _)
      have hck := hconst_k u huTc
      have hDeq : W (u - (a : ℂ)) - W u - (θ : ℂ) * Complex.I =
          Complex.log (G (u - (a : ℂ)) / G u * lam) := by
        have h1 : D u = log_near u + (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination hck
        dsimp only [D, log_near] at h1
        linear_combination h1 + hlog_lam_eq
      rw [hDeq]
      have hdist1 : dist (G (u - (a : ℂ)) / G u * lam) 1 < δ₁ := by
        rw [dist_eq_norm]
        have hmul :
            G (u - (a : ℂ)) / G u * lam - 1 = (G (u - (a : ℂ)) / G u - lam⁻¹) * lam := by
          field_simp [hlam_ne0]
        rw [hmul, norm_mul, heq1, mul_one]
        exact (hx₁ u hu_x1 hu2).trans_le (min_le_left _ _)
      simpa [dist_eq_norm, Complex.log_one] using hδ₁ hdist1
    exact false_of_halfStrip_shift_tendsto_pureImag hh_pos ha_pos hθ_ne hW_diff hW_inj hW_disj
      hW_shift

end SnailLemma

end Dynamics
