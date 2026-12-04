module

public import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.LandenAGM
public import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.SymmetricBeltrami
import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.SqrtLift
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersCont
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiExists
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Landen Doubling for Schwarz-Symmetric Planar Beltrami Solutions

This module proves the **Landen doubling step** for normalized Schwarz-symmetric $k$-Beltrami
solutions $w : \mathbb{C} \simeq_t \mathbb{C}$ fixing $0, 1, \infty$ and preserving $B(0, 1)$,
combining the square-root lift (`SqrtLift`) with real disk Möbius conjugation.

## Main results

- `PaperLib.Complex.exists_symmetric_beltrami_landenUp`:
  Landen doubling step via square-root lift and real disk Möbius conjugation.

## References

- J. Hersch and A. Pfluger, *C. R. Acad. Sci. Paris* **234** (1952), 43–45.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II §6, `doi:10.1007/978-3-642-65513-5`.
- M. Vuorinen, *Conformal Geometry and Quasiregular Mappings*, LNM **1319**, Springer, 1988,
  Ch. III, `doi:10.1007/bfb0077904`.
- P. Hariri, R. Klén, and M. Vuorinen, *Conformally Invariant Metrics and Quasiconformal
  Mappings*, Springer, 2020, Ch. 16, `doi:10.1007/978-3-030-32068-3`.

## Tags

quasiconformal, beltrami, landen, hersch-pfluger, grotzsch
-/

public section

namespace PaperLib.Complex

open Filter Function MeasureTheory Metric Set Topology
open _root_.Complex _root_.Complex.AhlforsBers
open PaperLib.Complex.DiskSchwarzPick
open scoped ContDiff ENNReal

local notation "conj" => starRingEnd ℂ

/-! ### Real disk Möbius conjugation and Landen doubling -/

private noncomputable def mob (a : ℝ) (z : ℂ) : ℂ :=
  (z + (a : ℂ)) / (1 + (a : ℂ) * z)

private lemma mob_neg (a : ℝ) (z : ℂ) :
    mob (-a) z = (z - (a : ℂ)) / (1 - (a : ℂ) * z) := by
  simp only [mob, Complex.ofReal_neg]; ring_nf

private lemma mob_one {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) : mob a 1 = 1 := by
  have hd : (1 : ℂ) + (a : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [ha.1]
  simp only [mob, mul_one]; exact div_self hd

private lemma mob_norm_eq_one {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖mob a z‖ = 1 := by
  have hzc : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hd : 1 + (a : ℂ) * z ≠ 0 := by
    intro h
    have hnorm : ‖(a : ℂ) * z‖ = 1 := by
      have : (a : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, hz, mul_one, Real.norm_eq_abs] at hnorm
    have habs : |a| < 1 := abs_lt.2 ⟨ha.1, ha.2⟩
    linarith
  have hd_conj : 1 + (a : ℂ) * conj z ≠ 0 := by
    have : conj (1 + (a : ℂ) * z) = 1 + (a : ℂ) * conj z := by simp
    rw [← this]; exact (map_ne_zero conj).2 hd
  have hmul : mob a z * conj (mob a z) = 1 := by
    simp only [mob, map_div₀, map_add, map_one, map_mul, Complex.conj_ofReal]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hd hd_conj)]
    linear_combination (1 - (a : ℂ) ^ 2) * hzc
  have hns : Complex.normSq (mob a z) = 1 := by
    have := congrArg Complex.re hmul
    rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
  have hsq : ‖mob a z‖ ^ 2 = 1 := by rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (mob a z)]

private lemma mob_comp_neg {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {z : ℂ}
    (h1 : (1 : ℂ) - (a : ℂ) * z ≠ 0) : mob a (mob (-a) z) = z := by
  have ha2 : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at this
    nlinarith [ha.1, ha.2]
  rw [mob_neg, mob]
  have hd : 1 + (a : ℂ) * ((z - (a : ℂ)) / (1 - (a : ℂ) * z)) =
      (1 - (a : ℂ) ^ 2) / (1 - (a : ℂ) * z) := by
    rw [mul_div_assoc', one_add_div h1]; congr 1; ring
  have hnum : (z - (a : ℂ)) / (1 - (a : ℂ) * z) + (a : ℂ) =
      z * (1 - (a : ℂ) ^ 2) / (1 - (a : ℂ) * z) := by
    rw [div_add' _ _ _ h1]; congr 1; ring
  rw [hd, hnum, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ ha2]

private lemma mob_neg_comp {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) {z : ℂ}
    (h1 : (1 : ℂ) + (a : ℂ) * z ≠ 0) : mob (-a) (mob a z) = z := by
  have ha' : -a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h1' : (1 : ℂ) - ((-a : ℝ) : ℂ) * z ≠ 0 := by simpa using h1
  simpa using mob_comp_neg ha' h1'

private lemma mob_neg_ne_neg_inv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {ζ : ℂ}
    (hζ : ζ ≠ ((s : ℂ)⁻¹)) : mob (-s) ζ ≠ -((s : ℂ)⁻¹) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hd : (1 : ℂ) - (s : ℂ) * ζ ≠ 0 := fun h ↦
    hζ (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
  rw [mob_neg]; intro h
  have hmul := (div_eq_iff hd).1 h
  have hs2 : (s : ℂ) ^ 2 = 1 := by
    have : (s : ℂ) * (ζ - (s : ℂ)) = -(1 - (s : ℂ) * ζ) := by
      calc (s : ℂ) * (ζ - (s : ℂ))
          = (s : ℂ) * (-((s : ℂ)⁻¹) * (1 - (s : ℂ) * ζ)) := by rw [hmul]
        _ = -((s : ℂ) * (s : ℂ)⁻¹ * (1 - (s : ℂ) * ζ)) := by ring
        _ = -(1 - (s : ℂ) * ζ) := by rw [mul_inv_cancel₀ hs_ne, one_mul]
    linear_combination -this
  have := congrArg Complex.re hs2
  simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.one_re] at this
  nlinarith [hs.1, hs.2]

private lemma mob_ne_inv {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {w : ℂ}
    (hw : w ≠ -((s : ℂ)⁻¹)) : mob s w ≠ ((s : ℂ)⁻¹) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hd : (1 : ℂ) + (s : ℂ) * w ≠ 0 := by
    intro h; apply hw
    have hsw : (s : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right h
    calc w = (s : ℂ)⁻¹ * ((s : ℂ) * w) := by rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
      _ = -(s : ℂ)⁻¹ := by rw [hsw]; ring
  rw [mob]; intro h
  have hmul := (div_eq_iff hd).1 h
  have hs2 : (s : ℂ) ^ 2 = 1 := by
    have : (s : ℂ) * (w + (s : ℂ)) = 1 + (s : ℂ) * w := by
      calc (s : ℂ) * (w + (s : ℂ))
          = (s : ℂ) * ((s : ℂ)⁻¹ * (1 + (s : ℂ) * w)) := by rw [hmul]
        _ = 1 + (s : ℂ) * w := by rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    linear_combination this
  have := congrArg Complex.re hs2
  simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.one_re] at this
  nlinarith [hs.1, hs.2]

private noncomputable def realMoebiusConj (s s' : ℝ) (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  if ζ = ((s : ℂ)⁻¹) then ((s' : ℂ)⁻¹) else mob s' (g (mob (-s) ζ))

private lemma realMoebiusConj_eq_chart2 {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) {g : ℂ ≃ₜ ℂ} (hg0 : g 0 = 0) (hgs : g (s : ℂ) = (s' : ℂ))
    (hg_odd : ∀ z, g (-z) = -g z) (hg_inv : ∀ z ≠ 0, g (1 / conj z) = 1 / conj (g z))
    {ζ : ℂ} (hζ : ζ ≠ (s : ℂ)) :
    let φ := (1 - (s : ℂ) * ζ) / (ζ - (s : ℂ))
    conj (g (conj φ)) + (s' : ℂ) ≠ 0 ∧
      realMoebiusConj s s' g ζ =
        (1 + (s' : ℂ) * conj (g (conj φ))) / (conj (g (conj φ)) + (s' : ℂ)) := by
  intro φ
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hs'_ne : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'.1.ne'
  have hζs_ne : ζ - (s : ℂ) ≠ 0 := sub_ne_zero.2 hζ
  have hden_ne : conj (g (conj φ)) + (s' : ℂ) ≠ 0 := by
    intro h
    have h1 : g (conj φ) = -(s' : ℂ) := by
      have := congrArg conj h
      simp only [map_add, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal,
        map_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    have h2 : g (-(s : ℂ)) = -(s' : ℂ) := by rw [hg_odd, hgs]
    have hφ_eq : φ = -(s : ℂ) := by
      have := congrArg conj (g.injective (h1.trans h2.symm))
      simpa using this
    have hmul := (div_eq_iff hζs_ne).1 hφ_eq
    have hs2 : (s : ℂ) ^ 2 = 1 := by linear_combination -hmul
    have := congrArg Complex.re hs2
    simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.one_re] at this
    nlinarith [hs.1, hs.2]
  refine ⟨hden_ne, ?_⟩
  by_cases hpole : ζ = ((s : ℂ)⁻¹)
  · have hφ0 : φ = 0 := by simp only [φ, hpole, mul_inv_cancel₀ hs_ne, sub_self, zero_div]
    simp [realMoebiusConj, hpole, hφ0, hg0]
  · simp only [realMoebiusConj, hpole, ↓reduceIte]
    have hd : (1 : ℂ) - (s : ℂ) * ζ ≠ 0 := fun h ↦
      hpole (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
    set w := mob (-s) ζ
    have hw_ne : w ≠ 0 := by dsimp only [w]; rw [mob_neg]; exact div_ne_zero hζs_ne hd
    have hgw_ne : g w ≠ 0 := fun h ↦ hw_ne (g.injective (h.trans hg0.symm))
    have hφ_eq : conj φ = 1 / conj w := by
      simp only [φ, w, mob_neg, map_div₀, one_div, inv_div]
    have hI : conj (g (conj φ)) = (g w)⁻¹ := by
      rw [hφ_eq, hg_inv w hw_ne, one_div, map_inv₀, Complex.conj_conj]
    rw [hI, mob]
    have h1 : 1 + (s' : ℂ) * g w ≠ 0 := by
      intro h
      have hgw_eq : g w = -((s' : ℂ)⁻¹) := by
        have := eq_neg_of_add_eq_zero_right h
        calc g w = (s' : ℂ)⁻¹ * ((s' : ℂ) * g w) := by
              rw [← mul_assoc, inv_mul_cancel₀ hs'_ne, one_mul]
          _ = -((s' : ℂ)⁻¹) := by rw [this]; ring
      have hg_neg_inv : g (-((s : ℂ)⁻¹)) = -((s' : ℂ)⁻¹) := by
        rw [hg_odd]; have := hg_inv (s : ℂ) hs_ne
        simp only [Complex.conj_ofReal, one_div, hgs] at this; rw [this]
      exact mob_neg_ne_neg_inv hs hpole (g.injective (hgw_eq.trans hg_neg_inv.symm))
    field_simp [hgw_ne, h1]

private lemma realMoebiusConj_continuous {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) {g : ℂ ≃ₜ ℂ} (hg0 : g 0 = 0) (hgs : g (s : ℂ) = (s' : ℂ))
    (hg_odd : ∀ z, g (-z) = -g z) (hg_inv : ∀ z ≠ 0, g (1 / conj z) = 1 / conj (g z)) :
    Continuous (realMoebiusConj s s' g) := by
  rw [continuous_iff_continuousAt]; intro ζ₀
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hs'_ne : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'.1.ne'
  by_cases hpole : ζ₀ = ((s : ℂ)⁻¹)
  · have hζ₀_ne : ζ₀ ≠ (s : ℂ) := by
      rw [hpole]; intro h
      have hs2 : (s : ℂ) ^ 2 = 1 := by
        calc (s : ℂ) ^ 2 = (s : ℂ) * (s : ℂ) := sq _
          _ = (s : ℂ) * (s : ℂ)⁻¹ := by rw [h]
          _ = 1 := mul_inv_cancel₀ hs_ne
      have := congrArg Complex.re hs2
      simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.one_re] at this
      nlinarith [hs.1, hs.2]
    let chart2 : ℂ → ℂ := fun ζ ↦
      let φ := (1 - (s : ℂ) * ζ) / (ζ - (s : ℂ))
      (1 + (s' : ℂ) * conj (g (conj φ))) / (conj (g (conj φ)) + (s' : ℂ))
    have hev : realMoebiusConj s s' g =ᶠ[𝓝 ζ₀] chart2 := by
      filter_upwards [isOpen_ne.mem_nhds hζ₀_ne] with ζ hζ
      exact (realMoebiusConj_eq_chart2 hs hs' hg0 hgs hg_odd hg_inv hζ).2
    have hφ_c : ContinuousAt (fun ζ ↦ (1 - (s : ℂ) * ζ) / (ζ - (s : ℂ))) ζ₀ :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hζ₀_ne)
    have hI_c : ContinuousAt
        (fun ζ ↦ conj (g (conj ((1 - (s : ℂ) * ζ) / (ζ - (s : ℂ)))))) ζ₀ :=
      Complex.continuous_conj.continuousAt.comp
        (g.continuous.continuousAt.comp (Complex.continuous_conj.continuousAt.comp hφ_c))
    have hden_ne := (realMoebiusConj_eq_chart2 hs hs' hg0 hgs hg_odd hg_inv hζ₀_ne).1
    exact ((continuousAt_const.add (continuousAt_const.mul hI_c)).div
      (hI_c.add continuousAt_const) hden_ne).congr hev.symm
  · have hev : realMoebiusConj s s' g =ᶠ[𝓝 ζ₀] (mob s' ∘ g ∘ mob (-s)) := by
      filter_upwards [isOpen_ne.mem_nhds hpole] with ζ hζ
      simp [realMoebiusConj, hζ]
    have hd1 : (1 : ℂ) - (s : ℂ) * ζ₀ ≠ 0 := fun h ↦
      hpole (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
    have hmob1_c : ContinuousAt (mob (-s)) ζ₀ := by
      simp only [funext (mob_neg s)]
      exact (continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd1
    have hg_neg_inv : g (-((s : ℂ)⁻¹)) = -((s' : ℂ)⁻¹) := by
      rw [hg_odd]; have := hg_inv (s : ℂ) hs_ne
      simp only [Complex.conj_ofReal, one_div, hgs] at this; rw [this]
    have hd2 : (1 : ℂ) + (s' : ℂ) * g (mob (-s) ζ₀) ≠ 0 := by
      intro h
      have hgw : g (mob (-s) ζ₀) = -((s' : ℂ)⁻¹) := by
        have := eq_neg_of_add_eq_zero_right h
        calc g (mob (-s) ζ₀) = (s' : ℂ)⁻¹ * ((s' : ℂ) * g (mob (-s) ζ₀)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hs'_ne, one_mul]
          _ = -((s' : ℂ)⁻¹) := by rw [this]; ring
      exact mob_neg_ne_neg_inv hs hpole (g.injective (hgw.trans hg_neg_inv.symm))
    have hmob2_c : ContinuousAt (mob s') (g (mob (-s) ζ₀)) :=
      (continuousAt_id.add continuousAt_const).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hd2
    have hgm : ContinuousAt (g ∘ mob (-s)) ζ₀ :=
      ContinuousAt.comp (f := mob (-s)) (g := g) g.continuous.continuousAt hmob1_c
    exact (ContinuousAt.comp (f := g ∘ mob (-s)) (g := mob s') hmob2_c hgm).congr hev.symm

private lemma realMoebiusConj_left_inv {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) {g : ℂ ≃ₜ ℂ} (hgs : g (s : ℂ) = (s' : ℂ))
    (hg_odd : ∀ z, g (-z) = -g z) (hg_inv : ∀ z ≠ 0, g (1 / conj z) = 1 / conj (g z))
    (ζ : ℂ) :
    realMoebiusConj s' s g.symm (realMoebiusConj s s' g ζ) = ζ := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hs'_ne : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'.1.ne'
  by_cases hpole : ζ = ((s : ℂ)⁻¹)
  · simp [realMoebiusConj, hpole]
  · simp only [realMoebiusConj, hpole, ↓reduceIte]
    have hg_neg_inv : g (-((s : ℂ)⁻¹)) = -((s' : ℂ)⁻¹) := by
      rw [hg_odd]; have := hg_inv (s : ℂ) hs_ne
      simp only [Complex.conj_ofReal, one_div, hgs] at this; rw [this]
    have hgw_ne : g (mob (-s) ζ) ≠ -((s' : ℂ)⁻¹) := fun h ↦
      mob_neg_ne_neg_inv hs hpole (g.injective (h.trans hg_neg_inv.symm))
    have hne : mob s' (g (mob (-s) ζ)) ≠ ((s' : ℂ)⁻¹) := mob_ne_inv hs' hgw_ne
    simp only [hne, ↓reduceIte]
    have hd2 : (1 : ℂ) + (s' : ℂ) * g (mob (-s) ζ) ≠ 0 := by
      intro h; apply hgw_ne
      have := eq_neg_of_add_eq_zero_right h
      calc g (mob (-s) ζ) = (s' : ℂ)⁻¹ * ((s' : ℂ) * g (mob (-s) ζ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs'_ne, one_mul]
        _ = -((s' : ℂ)⁻¹) := by rw [this]; ring
    have hd1 : (1 : ℂ) - (s : ℂ) * ζ ≠ 0 := fun h ↦
      hpole (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
    rw [mob_neg_comp ⟨by linarith [hs'.1], hs'.2⟩ hd2, g.symm_apply_apply,
      mob_comp_neg ⟨by linarith [hs.1], hs.2⟩ hd1]

private noncomputable def realMoebiusConjHomeomorph {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) {g : ℂ ≃ₜ ℂ} (hg0 : g 0 = 0) (hgs : g (s : ℂ) = (s' : ℂ))
    (hg_odd : ∀ z, g (-z) = -g z) (hg_inv : ∀ z ≠ 0, g (1 / conj z) = 1 / conj (g z)) :
    ℂ ≃ₜ ℂ where
  toFun := realMoebiusConj s s' g
  invFun := realMoebiusConj s' s g.symm
  left_inv := realMoebiusConj_left_inv hs hs' hgs hg_odd hg_inv
  right_inv := by
    have hgs_s : g.symm (s' : ℂ) = (s : ℂ) := by conv_lhs => rw [← hgs]; exact g.symm_apply_apply _
    have hodd_s : ∀ z, g.symm (-z) = -g.symm z := fun z ↦
      g.injective (by rw [g.apply_symm_apply, hg_odd, g.apply_symm_apply])
    have hinv_s : ∀ z ≠ 0, g.symm (1 / conj z) = 1 / conj (g.symm z) := fun z hz ↦ by
      have hgz_ne : g.symm z ≠ 0 := fun h ↦ hz (by rw [← g.apply_symm_apply z, h, hg0])
      exact g.injective (by rw [g.apply_symm_apply, hg_inv _ hgz_ne, g.apply_symm_apply])
    exact realMoebiusConj_left_inv hs' hs hgs_s hodd_s hinv_s
  continuous_toFun := realMoebiusConj_continuous hs hs' hg0 hgs hg_odd hg_inv
  continuous_invFun := by
    have hg0_s : g.symm 0 = 0 := by conv_lhs => rw [← hg0]; exact g.symm_apply_apply 0
    have hgs_s : g.symm (s' : ℂ) = (s : ℂ) := by conv_lhs => rw [← hgs]; exact g.symm_apply_apply _
    have hodd_s : ∀ z, g.symm (-z) = -g.symm z := fun z ↦
      g.injective (by rw [g.apply_symm_apply, hg_odd, g.apply_symm_apply])
    have hinv_s : ∀ z ≠ 0, g.symm (1 / conj z) = 1 / conj (g.symm z) := fun z hz ↦ by
      have hgz_ne : g.symm z ≠ 0 := fun h ↦ hz (by rw [← g.apply_symm_apply z, h, hg0])
      exact g.injective (by rw [g.apply_symm_apply, hg_inv _ hgz_ne, g.apply_symm_apply])
    exact realMoebiusConj_continuous hs' hs hg0_s hgs_s hodd_s hinv_s

private lemma tendstoUniformlyOn_const_seq {K : Set ℂ} {f : ℂ → ℂ} :
    TendstoUniformlyOn (fun (_ : ℕ) ↦ f) f atTop K :=
  Metric.tendstoUniformlyOn_iff.2 fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma tendstoUniformlyOn_add_aux {K : Set ℂ} {u v : ℕ → ℂ → ℂ} {u₀ v₀ : ℂ → ℂ}
    (hu : TendstoUniformlyOn u u₀ atTop K) (hv : TendstoUniformlyOn v v₀ atTop K) :
    TendstoUniformlyOn (fun n z ↦ u n z + v n z) (fun z ↦ u₀ z + v₀ z) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hu hv ⊢; intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε), hv (ε / 2) (half_pos hε)] with n hun hvn z hz
  have h1 : ‖u₀ z - u n z‖ < ε / 2 := by simpa [dist_eq_norm] using hun z hz
  have h2 : ‖v₀ z - v n z‖ < ε / 2 := by simpa [dist_eq_norm] using hvn z hz
  rw [dist_eq_norm, show u₀ z + v₀ z - (u n z + v n z) = (u₀ z - u n z) + (v₀ z - v n z) by ring]
  linarith [norm_add_le (u₀ z - u n z) (v₀ z - v n z)]

private lemma tendstoUniformlyOn_sub_aux {K : Set ℂ} {u v : ℕ → ℂ → ℂ} {u₀ v₀ : ℂ → ℂ}
    (hu : TendstoUniformlyOn u u₀ atTop K) (hv : TendstoUniformlyOn v v₀ atTop K) :
    TendstoUniformlyOn (fun n z ↦ u n z - v n z) (fun z ↦ u₀ z - v₀ z) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hu hv ⊢; intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε), hv (ε / 2) (half_pos hε)] with n hun hvn z hz
  have h1 : ‖u₀ z - u n z‖ < ε / 2 := by simpa [dist_eq_norm] using hun z hz
  have h2 : ‖v₀ z - v n z‖ < ε / 2 := by simpa [dist_eq_norm] using hvn z hz
  rw [dist_eq_norm, show u₀ z - v₀ z - (u n z - v n z) = (u₀ z - u n z) - (v₀ z - v n z) by ring]
  linarith [norm_sub_le (u₀ z - u n z) (v₀ z - v n z)]

private lemma tendstoUniformlyOn_const_mul_of_compact {K : Set ℂ} (hK : IsCompact K)
    {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀))
    {f : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ} (hf : TendstoUniformlyOn f f₀ atTop K) (hf₀ : ContinuousOn f₀ K) :
    TendstoUniformlyOn (fun n z ↦ c n * f n z) (fun z ↦ c₀ * f₀ z) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hf₀).isBounded.subset_closedBall (0 : ℂ)
  set M := max R 0 + 1
  have hM : 0 < M := by positivity
  have h1 := Metric.tendsto_nhds.1 hc (ε / (2 * M)) (by positivity)
  have h2 := Metric.tendstoUniformlyOn_iff.1 hf (min 1 (ε / (2 * (‖c₀‖ + 1))))
    (lt_min one_pos (by positivity))
  filter_upwards [h1, h2] with n h1n h2n z hz
  have hf0R : ‖f₀ z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR ⟨z, hz, rfl⟩
  have hfnM : ‖f n z‖ ≤ M := by
    have : dist (f₀ z) (f n z) < 1 := lt_of_lt_of_le (h2n z hz) (min_le_left _ _)
    have htri : ‖f n z‖ ≤ ‖f₀ z‖ + dist (f₀ z) (f n z) := by
      rw [dist_comm, dist_eq_norm]; exact norm_le_insert' _ _
    linarith [le_max_left R 0]
  rw [dist_eq_norm, show c₀ * f₀ z - c n * f n z = c₀ * (f₀ z - f n z) + (c₀ - c n) * f n z by ring]
  have ha : ‖c₀ * (f₀ z - f n z)‖ < ε / 2 := by
    rw [norm_mul, ← dist_eq_norm]
    have hlt : dist (f₀ z) (f n z) < ε / (2 * (‖c₀‖ + 1)) :=
      lt_of_lt_of_le (h2n z hz) (min_le_right _ _)
    have hnn : 0 ≤ dist (f₀ z) (f n z) := dist_nonneg
    calc ‖c₀‖ * dist (f₀ z) (f n z) < (‖c₀‖ + 1) * (ε / (2 * (‖c₀‖ + 1))) := by
          nlinarith [norm_nonneg c₀]
      _ = ε / 2 := by field_simp [show ‖c₀‖ + 1 ≠ 0 by positivity]
  have hb : ‖(c₀ - c n) * f n z‖ < ε / 2 := by
    rw [norm_mul, ← dist_eq_norm, dist_comm]
    calc dist (c n) c₀ * ‖f n z‖ ≤ dist (c n) c₀ * M := mul_le_mul_of_nonneg_left hfnM dist_nonneg
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right h1n hM
      _ = ε / 2 := by field_simp [hM.ne']
  linarith [norm_add_le (c₀ * (f₀ z - f n z)) ((c₀ - c n) * f n z)]

private lemma tendstoUniformlyOn_div_of_compact {K : Set ℂ} (hK : IsCompact K)
    {u : ℕ → ℂ → ℂ} {u₀ : ℂ → ℂ} {v : ℕ → ℂ → ℂ} {v₀ : ℂ → ℂ}
    (hu : TendstoUniformlyOn u u₀ atTop K) (hv : TendstoUniformlyOn v v₀ atTop K)
    (hu₀ : ContinuousOn u₀ K) (hv₀ : ContinuousOn v₀ K) (hv₀_ne : ∀ z ∈ K, v₀ z ≠ 0) :
    TendstoUniformlyOn (fun n z ↦ u n z / v n z) (fun z ↦ u₀ z / v₀ z) atTop K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hv₀)
    obtain ⟨x₂, hx₂, hmax⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hu₀)
    set m := ‖v₀ x₁‖
    set M := max (‖u₀ x₂‖) 1
    have hm_pos : 0 < m := norm_pos_iff.2 (hv₀_ne x₁ hx₁)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    set δ := min (m / 2) (ε * m ^ 2 / (4 * (M + m)))
    have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (div_pos (mul_pos hε (sq_pos_of_pos hm_pos))
      (by positivity))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.1 hv δ hδ_pos] with n hun hvn z hz
    have hv0_ge : m ≤ ‖v₀ z‖ := hmin hz
    have hu0_le : ‖u₀ z‖ ≤ M := le_trans (hmax hz) (le_max_left _ _)
    have hdu : ‖u₀ z - u n z‖ < δ := by simpa [dist_eq_norm] using hun z hz
    have hdv : ‖v₀ z - v n z‖ < δ := by simpa [dist_eq_norm] using hvn z hz
    have hvn_ge : m / 2 ≤ ‖v n z‖ := by
      have h1 : ‖v₀ z‖ - ‖v n z‖ ≤ ‖v₀ z - v n z‖ := norm_sub_norm_le _ _
      linarith [min_le_left (m / 2) (ε * m ^ 2 / (4 * (M + m)))]
    have hv0_ne' : v₀ z ≠ 0 := hv₀_ne z hz
    have hvn_ne : v n z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm_pos) hvn_ge)
    have hdiff : u₀ z / v₀ z - u n z / v n z =
        ((u₀ z - u n z) * v₀ z + u₀ z * (v n z - v₀ z)) / (v₀ z * v n z) := by
      field_simp [hv0_ne', hvn_ne]; ring
    rw [dist_eq_norm, hdiff, norm_div, norm_mul]
    have hnum_le : ‖(u₀ z - u n z) * v₀ z + u₀ z * (v n z - v₀ z)‖ ≤
        δ * ‖v₀ z‖ + M * δ := by
      calc ‖(u₀ z - u n z) * v₀ z + u₀ z * (v n z - v₀ z)‖
          ≤ ‖(u₀ z - u n z) * v₀ z‖ + ‖u₀ z * (v n z - v₀ z)‖ := norm_add_le _ _
        _ = ‖u₀ z - u n z‖ * ‖v₀ z‖ + ‖u₀ z‖ * ‖v₀ z - v n z‖ := by
            rw [norm_mul, norm_mul, norm_sub_rev (v n z) (v₀ z)]
        _ ≤ δ * ‖v₀ z‖ + M * δ := by gcongr
    have hden_pos : 0 < ‖v₀ z‖ * ‖v n z‖ := mul_pos (norm_pos_iff.2 hv0_ne') (norm_pos_iff.2 hvn_ne)
    have hdiv_le : (δ * ‖v₀ z‖ + M * δ) / (‖v₀ z‖ * ‖v n z‖) ≤ δ * (2 / m + 2 * M / m ^ 2) := by
      have h1 : δ * ‖v₀ z‖ / (‖v₀ z‖ * ‖v n z‖) = δ / ‖v n z‖ := by
        field_simp [norm_ne_zero_iff.2 hv0_ne', norm_ne_zero_iff.2 hvn_ne]
      have h2 : δ / ‖v n z‖ ≤ δ * (2 / m) := by
        rw [div_eq_mul_inv]
        have : ‖v n z‖⁻¹ ≤ 2 / m := by
          rw [inv_le_comm₀ (norm_pos_iff.2 hvn_ne) (by positivity), inv_div]; exact hvn_ge
        nlinarith [hδ_pos]
      have h3 : M * δ / (‖v₀ z‖ * ‖v n z‖) ≤ δ * (2 * M / m ^ 2) := by
        have hmul_ge : m * (m / 2) ≤ ‖v₀ z‖ * ‖v n z‖ := by gcongr
        have : M * δ / (‖v₀ z‖ * ‖v n z‖) ≤ M * δ / (m * (m / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_ge
        calc M * δ / (‖v₀ z‖ * ‖v n z‖) ≤ M * δ / (m * (m / 2)) := this
          _ = δ * (2 * M / m ^ 2) := by field_simp [hm_pos.ne']
      rw [add_div, h1]; linarith
    have hbound : δ * (2 / m + 2 * M / m ^ 2) < ε := by
      have hδ2 : δ ≤ ε * m ^ 2 / (4 * (M + m)) := min_le_right _ _
      have heq : 2 / m + 2 * M / m ^ 2 = 2 * (M + m) / m ^ 2 := by field_simp [hm_pos.ne']; ring
      rw [heq]
      have h1 : δ * (2 * (M + m) / m ^ 2) ≤
          (ε * m ^ 2 / (4 * (M + m))) * (2 * (M + m) / m ^ 2) :=
        mul_le_mul_of_nonneg_right hδ2 (by positivity)
      have h2 : (ε * m ^ 2 / (4 * (M + m))) * (2 * (M + m) / m ^ 2) = ε / 2 := by
        field_simp [hm_pos.ne', (add_pos hM_pos hm_pos).ne']; ring
      linarith
    exact lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right hnum_le hden_pos.le) hdiv_le) hbound
  · rw [not_nonempty_iff_eq_empty.1 hKne]; exact tendstoUniformlyOn_empty

private lemma tendstoUniformlyOn_comp_of_compact {K : Set ℂ} (hK : IsCompact K)
    {h : ℕ → ℂ → ℂ} {h₀ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ}
    (hh : TendstoUniformlyOn h h₀ atTop K) (hh₀ : ContinuousOn h₀ K)
    (hf : ∀ L : Set ℂ, IsCompact L → TendstoUniformlyOn f f₀ atTop L) (hf₀ : Continuous f₀) :
    TendstoUniformlyOn (fun n z ↦ f n (h n z)) (fun z ↦ f₀ (h₀ z)) atTop K := by
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hh₀).isBounded.subset_closedBall (0 : ℂ)
  set L := closedBall (0 : ℂ) (max R 0 + 1)
  have hL : IsCompact L := isCompact_closedBall _ _
  have huc := hL.uniformContinuousOn_of_continuous hf₀.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hh (min δ 1) (lt_min hδ_pos one_pos),
    Metric.tendstoUniformlyOn_iff.1 (hf L hL) (ε / 2) (half_pos hε)] with n hhn hfn z hz
  have hh0_mem : h₀ z ∈ L := by
    have h1 : ‖h₀ z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR ⟨z, hz, rfl⟩
    simp only [L, mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
  have hhn_mem : h n z ∈ L := by
    have h1 : ‖h₀ z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR ⟨z, hz, rfl⟩
    have h2 : dist (h₀ z) (h n z) < 1 := lt_of_lt_of_le (hhn z hz) (min_le_right _ _)
    simp only [L, mem_closedBall, dist_zero_right]
    have h3 : ‖h n z‖ ≤ ‖h₀ z‖ + dist (h₀ z) (h n z) := by
      rw [dist_comm, dist_eq_norm]; exact norm_le_insert' _ _
    linarith [le_max_left R 0]
  have h1 : dist (f₀ (h₀ z)) (f₀ (h n z)) < ε / 2 :=
    hδ (h₀ z) hh0_mem (h n z) hhn_mem (lt_of_lt_of_le (hhn z hz) (min_le_left _ _))
  have h2 : dist (f₀ (h n z)) (f n (h n z)) < ε / 2 := hfn (h n z) hhn_mem
  linarith [dist_triangle (f₀ (h₀ z)) (f₀ (h n z)) (f n (h n z))]

private lemma tendstoUniformlyOn_realMoebiusConj
    {s s' : ℕ → ℝ} {s₀ s'₀ : ℝ} (hs : ∀ n, s n ∈ Ioo (0 : ℝ) 1) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hs' : ∀ n, s' n ∈ Ioo (0 : ℝ) 1) (hs'₀ : s'₀ ∈ Ioo (0 : ℝ) 1)
    (hs_lim : Tendsto s atTop (𝓝 s₀)) (hs'_lim : Tendsto s' atTop (𝓝 s'₀))
    {g : ℕ → (ℂ ≃ₜ ℂ)} {g₀ : ℂ ≃ₜ ℂ}
    (hg0 : ∀ n, g n 0 = 0) (hg0₀ : g₀ 0 = 0)
    (hgs : ∀ n, g n (s n : ℂ) = (s' n : ℂ)) (hgs₀ : g₀ (s₀ : ℂ) = (s'₀ : ℂ))
    (hg_odd : ∀ n z, g n (-z) = -g n z) (hg_odd₀ : ∀ z, g₀ (-z) = -g₀ z)
    (hg_inv : ∀ n z, z ≠ 0 → g n (1 / conj z) = 1 / conj (g n z))
    (hg_inv₀ : ∀ z, z ≠ 0 → g₀ (1 / conj z) = 1 / conj (g₀ z))
    (hg_lim : ∀ K : Set ℂ, IsCompact K → TendstoUniformlyOn (fun n ↦ (g n : ℂ → ℂ)) g₀ atTop K) :
    ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ realMoebiusConj (s n) (s' n) (g n))
        (realMoebiusConj s₀ s'₀ g₀) atTop K := by
  intro K hK
  have hs₀_ne : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs₀.1.ne'
  have hs'₀_ne : (s'₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'₀.1.ne'
  have hinv_gt : s₀ < s₀⁻¹ := by
    rw [← one_div, lt_div_iff₀ hs₀.1]; nlinarith [hs₀.1, hs₀.2]
  set δ := (s₀⁻¹ - s₀) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.2 hinv_gt)
  set K₁ := K \ ball ((s₀ : ℂ)⁻¹) δ
  set K₂ := K ∩ closedBall ((s₀ : ℂ)⁻¹) δ
  have hK₁ : IsCompact K₁ := hK.diff isOpen_ball
  have hK₂ : IsCompact K₂ := hK.inter_right isClosed_closedBall
  have hs_c : Tendsto (fun n ↦ (s n : ℂ)) atTop (𝓝 (s₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hs_lim
  have hs'_c : Tendsto (fun n ↦ (s' n : ℂ)) atTop (𝓝 (s'₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hs'_lim
  have hconst_s : ∀ L : Set ℂ, TendstoUniformlyOn (fun n (_ : ℂ) ↦ (s n : ℂ))
      (fun _ ↦ (s₀ : ℂ)) atTop L := fun L ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hs_c ε hε] with n hn _ _; simpa [dist_comm] using hn
  have hconst_s' : ∀ L : Set ℂ, TendstoUniformlyOn (fun n (_ : ℂ) ↦ (s' n : ℂ))
      (fun _ ↦ (s'₀ : ℂ)) atTop L := fun L ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hs'_c ε hε] with n hn _ _; simpa [dist_comm] using hn
  have hK₁_unif : TendstoUniformlyOn (fun n ↦ realMoebiusConj (s n) (s' n) (g n))
      (realMoebiusConj s₀ s'₀ g₀) atTop K₁ := by
    have hev_pole : ∀ᶠ n in atTop, ((s n : ℂ)⁻¹) ∈ ball ((s₀ : ℂ)⁻¹) δ :=
      (hs_c.inv₀ hs₀_ne).eventually (Metric.ball_mem_nhds _ hδ_pos)
    have hmob1 : TendstoUniformlyOn (fun n ζ ↦ mob (-s n) ζ) (mob (-s₀)) atTop K₁ := by
      have heq1 : (fun n ζ ↦ mob (-s n) ζ) = fun n ζ ↦ (ζ - (s n : ℂ)) / (1 - (s n : ℂ) * ζ) := by
        ext n ζ; exact mob_neg (s n) ζ
      have heq0 : mob (-s₀) = fun ζ ↦ (ζ - (s₀ : ℂ)) / (1 - (s₀ : ℂ) * ζ) := funext (mob_neg s₀)
      rw [heq1, heq0]
      refine tendstoUniformlyOn_div_of_compact hK₁
        (tendstoUniformlyOn_sub_aux tendstoUniformlyOn_const_seq (hconst_s K₁))
        (tendstoUniformlyOn_sub_aux tendstoUniformlyOn_const_seq
          (tendstoUniformlyOn_const_mul_of_compact hK₁ hs_c tendstoUniformlyOn_const_seq
            continuousOn_id))
        (continuous_id.sub continuous_const).continuousOn
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        (fun ζ hζ h ↦ hζ.2 ?_)
      have : ζ = ((s₀ : ℂ)⁻¹) := eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm
      rw [this]; exact mem_ball_self hδ_pos
    have hmob0_cont : ContinuousOn (mob (-s₀)) K₁ := fun ζ hζ ↦ by
      have hpole : ζ ≠ ((s₀ : ℂ)⁻¹) := fun h ↦ hζ.2 (h ▸ mem_ball_self hδ_pos)
      have hd : (1 : ℂ) - (s₀ : ℂ) * ζ ≠ 0 := fun h ↦
        hpole (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
      simp only [funext (mob_neg s₀)]
      exact ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hd).continuousWithinAt
    have hg_comp : TendstoUniformlyOn (fun n ζ ↦ g n (mob (-s n) ζ))
        (fun ζ ↦ g₀ (mob (-s₀) ζ)) atTop K₁ :=
      tendstoUniformlyOn_comp_of_compact hK₁ hmob1 hmob0_cont hg_lim g₀.continuous
    have hg_cont : ContinuousOn (fun ζ ↦ g₀ (mob (-s₀) ζ)) K₁ :=
      g₀.continuous.continuousOn.comp hmob0_cont (mapsTo_univ _ _)
    have hmob2 : TendstoUniformlyOn (fun n ζ ↦ mob (s' n) (g n (mob (-s n) ζ)))
        (fun ζ ↦ mob s'₀ (g₀ (mob (-s₀) ζ))) atTop K₁ := by
      refine tendstoUniformlyOn_div_of_compact hK₁
        (tendstoUniformlyOn_add_aux hg_comp (hconst_s' K₁))
        (tendstoUniformlyOn_add_aux tendstoUniformlyOn_const_seq
          (tendstoUniformlyOn_const_mul_of_compact hK₁ hs'_c hg_comp hg_cont))
        (hg_cont.add continuousOn_const)
        (continuousOn_const.add (continuousOn_const.mul hg_cont)) (fun ζ hζ h ↦ ?_)
      have hpole : ζ ≠ ((s₀ : ℂ)⁻¹) := fun heq ↦ hζ.2 (heq ▸ mem_ball_self hδ_pos)
      have hgw : g₀ (mob (-s₀) ζ) = -((s'₀ : ℂ)⁻¹) := by
        have := eq_neg_of_add_eq_zero_right h
        calc g₀ (mob (-s₀) ζ) = (s'₀ : ℂ)⁻¹ * ((s'₀ : ℂ) * g₀ (mob (-s₀) ζ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hs'₀_ne, one_mul]
          _ = -((s'₀ : ℂ)⁻¹) := by rw [this]; ring
      have hg_neg_inv : g₀ (-((s₀ : ℂ)⁻¹)) = -((s'₀ : ℂ)⁻¹) := by
        rw [hg_odd₀]; have := hg_inv₀ (s₀ : ℂ) hs₀_ne
        simp only [Complex.conj_ofReal, one_div, hgs₀] at this; rw [this]
      exact mob_neg_ne_neg_inv hs₀ hpole (g₀.injective (hgw.trans hg_neg_inv.symm))
    rw [Metric.tendstoUniformlyOn_iff] at hmob2 ⊢; intro ε hε
    filter_upwards [hev_pole, hmob2 ε hε] with n hpn hn ζ hζ
    have hne0 : ζ ≠ ((s₀ : ℂ)⁻¹) := fun h ↦ hζ.2 (h ▸ mem_ball_self hδ_pos)
    have hnen : ζ ≠ ((s n : ℂ)⁻¹) := fun h ↦ hζ.2 (h ▸ hpn)
    simpa [realMoebiusConj, hne0, hnen] using hn ζ hζ
  have hK₂_unif : TendstoUniformlyOn (fun n ↦ realMoebiusConj (s n) (s' n) (g n))
      (realMoebiusConj s₀ s'₀ g₀) atTop K₂ := by
    have hs_notin : (s₀ : ℂ) ∉ closedBall ((s₀ : ℂ)⁻¹) δ := by
      simp only [mem_closedBall, dist_eq_norm, not_le]
      have : (s₀ : ℂ) - (s₀ : ℂ)⁻¹ = ((s₀ - s₀⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have : δ = (s₀⁻¹ - s₀) / 2 := rfl; linarith
    have hev_s : ∀ᶠ n in atTop, (s n : ℂ) ∉ closedBall ((s₀ : ℂ)⁻¹) δ :=
      hs_c.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hs_notin)
    have hφ_unif : TendstoUniformlyOn (fun n ζ ↦ (1 - (s n : ℂ) * ζ) / (ζ - (s n : ℂ)))
        (fun ζ ↦ (1 - (s₀ : ℂ) * ζ) / (ζ - (s₀ : ℂ))) atTop K₂ :=
      tendstoUniformlyOn_div_of_compact hK₂
        (tendstoUniformlyOn_sub_aux tendstoUniformlyOn_const_seq
          (tendstoUniformlyOn_const_mul_of_compact hK₂ hs_c tendstoUniformlyOn_const_seq
            continuousOn_id))
        (tendstoUniformlyOn_sub_aux tendstoUniformlyOn_const_seq (hconst_s K₂))
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        (continuous_id.sub continuous_const).continuousOn
        (fun ζ hζ h ↦ hs_notin (by have h' := hζ.2; rw [sub_eq_zero.mp h] at h'; exact h'))
    have hφ_cont : ContinuousOn (fun ζ ↦ (1 - (s₀ : ℂ) * ζ) / (ζ - (s₀ : ℂ))) K₂ :=
      fun ζ hζ ↦
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
          (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.2 fun h ↦ hs_notin (by
            have h' := hζ.2; dsimp at h; rwa [h] at h'))).continuousWithinAt
    have hI_lim : ∀ L : Set ℂ, IsCompact L →
        TendstoUniformlyOn (fun n w ↦ conj (g n (conj w))) (fun w ↦ conj (g₀ (conj w)))
          atTop L := fun L hL ↦ by
      have hL' : IsCompact (conj '' L) := hL.image Complex.continuous_conj
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hg_lim _ hL') ε hε] with n hn w hw
      have h := hn (conj w) ⟨w, hw, rfl⟩
      simpa [dist_eq_norm, ← map_sub] using h
    have hI_cont_glob : Continuous (fun w : ℂ ↦ conj (g₀ (conj w))) :=
      Complex.continuous_conj.comp (g₀.continuous.comp Complex.continuous_conj)
    have hI_comp : TendstoUniformlyOn
        (fun n ζ ↦ conj (g n (conj ((1 - (s n : ℂ) * ζ) / (ζ - (s n : ℂ))))))
        (fun ζ ↦ conj (g₀ (conj ((1 - (s₀ : ℂ) * ζ) / (ζ - (s₀ : ℂ)))))) atTop K₂ :=
      tendstoUniformlyOn_comp_of_compact (f := fun n w ↦ conj (g n (conj w)))
        (f₀ := fun w ↦ conj (g₀ (conj w))) hK₂ hφ_unif hφ_cont hI_lim hI_cont_glob
    have hI_cont : ContinuousOn
        (fun ζ ↦ conj (g₀ (conj ((1 - (s₀ : ℂ) * ζ) / (ζ - (s₀ : ℂ)))))) K₂ :=
      hI_cont_glob.continuousOn.comp hφ_cont (mapsTo_univ _ _)
    have hchart2 : TendstoUniformlyOn
        (fun n ζ ↦ (1 + (s' n : ℂ) * conj (g n (conj ((1 - (s n : ℂ) * ζ) / (ζ - (s n : ℂ)))))) /
          (conj (g n (conj ((1 - (s n : ℂ) * ζ) / (ζ - (s n : ℂ))))) + (s' n : ℂ)))
        (fun ζ ↦ (1 + (s'₀ : ℂ) * conj (g₀ (conj ((1 - (s₀ : ℂ) * ζ) / (ζ - (s₀ : ℂ)))))) /
          (conj (g₀ (conj ((1 - (s₀ : ℂ) * ζ) / (ζ - (s₀ : ℂ))))) + (s'₀ : ℂ))) atTop K₂ :=
      tendstoUniformlyOn_div_of_compact hK₂
        (tendstoUniformlyOn_add_aux tendstoUniformlyOn_const_seq
          (tendstoUniformlyOn_const_mul_of_compact hK₂ hs'_c hI_comp hI_cont))
        (tendstoUniformlyOn_add_aux hI_comp (hconst_s' K₂))
        (continuousOn_const.add (continuousOn_const.mul hI_cont))
        (hI_cont.add continuousOn_const)
        (fun ζ hζ ↦ (realMoebiusConj_eq_chart2 hs₀ hs'₀ hg0₀ hgs₀ hg_odd₀ hg_inv₀
          (fun h ↦ hs_notin (by have h' := hζ.2; rwa [h] at h'))).1)
    rw [Metric.tendstoUniformlyOn_iff] at hchart2 ⊢; intro ε hε
    filter_upwards [hev_s, hchart2 ε hε] with n hsn hn ζ hζ
    have hne0 : ζ ≠ (s₀ : ℂ) := fun h ↦ hs_notin (by have h' := hζ.2; rwa [h] at h')
    have hnen : ζ ≠ (s n : ℂ) := fun h ↦ hsn (by have h' := hζ.2; rwa [h] at h')
    rw [(realMoebiusConj_eq_chart2 hs₀ hs'₀ hg0₀ hgs₀ hg_odd₀ hg_inv₀ hne0).2,
      (realMoebiusConj_eq_chart2 (hs n) (hs' n) (hg0 n) (hgs n) (hg_odd n) (hg_inv n) hnen).2]
    exact hn ζ hζ
  rw [Metric.tendstoUniformlyOn_iff] at hK₁_unif hK₂_unif ⊢; intro ε hε
  filter_upwards [hK₁_unif ε hε, hK₂_unif ε hε] with n h1n h2n ζ hζ
  by_cases hmem : ζ ∈ ball ((s₀ : ℂ)⁻¹) δ
  · exact h2n ζ ⟨hζ, ball_subset_closedBall hmem⟩
  · exact h1n ζ ⟨hζ, hmem⟩

private lemma hasDerivAt_mob {a : ℝ} (z : ℂ) (hd : (1 : ℂ) + (a : ℂ) * z ≠ 0) :
    HasDerivAt (mob a) ((1 - (a : ℂ) ^ 2) / (1 + (a : ℂ) * z) ^ 2) z := by
  have h1 : HasDerivAt (fun x : ℂ ↦ x + (a : ℂ)) 1 z := (hasDerivAt_id z).add_const (a : ℂ)
  have h2 : HasDerivAt (fun x : ℂ ↦ (1 : ℂ) + (a : ℂ) * x) (a : ℂ) z := by
    have := ((hasDerivAt_id z).const_mul (a : ℂ)).const_add (1 : ℂ)
    simpa [mul_one] using this
  have hdiv : HasDerivAt (fun x : ℂ ↦ (x + (a : ℂ)) / (1 + (a : ℂ) * x))
      ((1 * (1 + (a : ℂ) * z) - (z + (a : ℂ)) * (a : ℂ)) / (1 + (a : ℂ) * z) ^ 2) z :=
    h1.div h2 hd
  have heq : (1 * (1 + (a : ℂ) * z) - (z + (a : ℂ)) * (a : ℂ)) / (1 + (a : ℂ) * z) ^ 2 =
      (1 - (a : ℂ) ^ 2) / (1 + (a : ℂ) * z) ^ 2 := by ring
  exact heq ▸ hdiv

private lemma c1_realMoebiusConj {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    {g : ℂ ≃ₜ ℂ} {a μ : ℂ → ℂ} (hg_cd : ContDiff ℝ 1 g) (ha_ne : ∀ z, a z ≠ 0)
    (hg_deriv : ∀ z, HasFDerivAt g (wirtingerCLM (a z) (μ z * a z)) z) (hμ0 : μ 0 = 0)
    (hg0 : g 0 = 0) (hgs : g (s : ℂ) = (s' : ℂ)) (hg_odd : ∀ z, g (-z) = -g z)
    (hg_inv : ∀ z ≠ 0, g (1 / conj z) = 1 / conj (g z)) :
    let v := realMoebiusConj s s' g
    let μ₁ : ℂ → ℂ := fun ζ ↦ if (1 : ℂ) - (s : ℂ) * ζ = 0 then 0 else
      μ (mob (-s) ζ) * ((1 - (s : ℂ) * ζ) ^ 2 / conj (1 - (s : ℂ) * ζ) ^ 2)
    ∃ a₁ : ℂ → ℂ, Continuous a₁ ∧ (∀ ζ, a₁ ζ ≠ 0) ∧ ContDiff ℝ 1 v ∧
      ∀ ζ, HasFDerivAt v (wirtingerCLM (a₁ ζ) (μ₁ ζ * a₁ ζ)) ζ := by
  intro v μ₁
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hs'_ne : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'.1.ne'
  have h1s2 : (1 : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at this
    nlinarith [hs.1, hs.2]
  have h1s'2 : (1 : ℂ) - (s' : ℂ) ^ 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at this
    nlinarith [hs'.1, hs'.2]
  have hpoint : ∀ ζ₀ : ℂ, ContDiffAt ℝ 1 v ζ₀ ∧
      ∃ A : ℂ, A ≠ 0 ∧ HasFDerivAt v (wirtingerCLM A (μ₁ ζ₀ * A)) ζ₀ := by
    intro ζ₀
    by_cases hpole : ζ₀ = ((s : ℂ)⁻¹)
    · have hζ₀_ne : ζ₀ ≠ (s : ℂ) := by
        rw [hpole]; intro h
        have hs2 : (s : ℂ) ^ 2 = 1 := by
          calc (s : ℂ) ^ 2 = (s : ℂ) * (s : ℂ) := sq _
            _ = (s : ℂ) * (s : ℂ)⁻¹ := by rw [h]
            _ = 1 := mul_inv_cancel₀ hs_ne
        exact h1s2 (sub_eq_zero.2 hs2.symm)
      let φ : ℂ → ℂ := fun ζ ↦ (1 - (s : ℂ) * ζ) / (ζ - (s : ℂ))
      let I : ℂ → ℂ := fun w ↦ conj (g (conj w))
      let ψ : ℂ → ℂ := fun w ↦ (1 + (s' : ℂ) * w) / (w + (s' : ℂ))
      have hev : v =ᶠ[𝓝 ζ₀] (ψ ∘ I ∘ φ) := by
        filter_upwards [isOpen_ne.mem_nhds hζ₀_ne] with ζ hζ
        exact (realMoebiusConj_eq_chart2 hs hs' hg0 hgs hg_odd hg_inv hζ).2
      have hφ0 : φ ζ₀ = 0 := by
        simp only [φ, hpole, mul_inv_cancel₀ hs_ne, sub_self, zero_div]
      have hI0 : I 0 = 0 := by simp [I, hg0]
      have hφ_cd : ContDiffAt ℝ 1 φ ζ₀ :=
        (((contDiffAt_const (𝕜 := ℂ)).sub ((contDiffAt_const (𝕜 := ℂ)).mul
          (contDiffAt_id (𝕜 := ℂ)))).div
          ((contDiffAt_id (𝕜 := ℂ)).sub (contDiffAt_const (𝕜 := ℂ)))
          (sub_ne_zero.2 hζ₀_ne)).restrict_scalars ℝ
      have hI_cd : ContDiff ℝ 1 I :=
        Complex.conjCLE.contDiff.comp (hg_cd.comp Complex.conjCLE.contDiff)
      have hψ_cd : ContDiffAt ℝ 1 ψ (I (φ ζ₀)) := by
        rw [hφ0, hI0]
        have hd0 : (0 : ℂ) + (s' : ℂ) ≠ 0 := by simpa using hs'_ne
        exact (((contDiffAt_const (𝕜 := ℂ)).add ((contDiffAt_const (𝕜 := ℂ)).mul
          (contDiffAt_id (𝕜 := ℂ)))).div
          ((contDiffAt_id (𝕜 := ℂ)).add (contDiffAt_const (𝕜 := ℂ))) hd0).restrict_scalars ℝ
      have hv_cd : ContDiffAt ℝ 1 v ζ₀ :=
        (hψ_cd.comp ζ₀ (hI_cd.contDiffAt.comp ζ₀ hφ_cd)).congr_of_eventuallyEq hev
      have hφ_d : HasDerivAt φ ((-(s : ℂ) * (ζ₀ - (s : ℂ)) - (1 - (s : ℂ) * ζ₀) * 1) /
          (ζ₀ - (s : ℂ)) ^ 2) ζ₀ := by
        have h1 : HasDerivAt (fun ζ ↦ (1 : ℂ) - (s : ℂ) * ζ) (-(s : ℂ)) ζ₀ := by
          have := (((hasDerivAt_id ζ₀).const_mul (s : ℂ)).neg).const_add (1 : ℂ)
          simpa [sub_eq_add_neg, mul_one] using this
        have h2 : HasDerivAt (fun ζ ↦ ζ - (s : ℂ)) 1 ζ₀ := (hasDerivAt_id ζ₀).sub_const (s : ℂ)
        exact h1.div h2 (sub_ne_zero.2 hζ₀_ne)
      have hφ_d' : HasDerivAt φ (-((s : ℂ) ^ 2) / (1 - (s : ℂ) ^ 2)) ζ₀ := by
        have hζs_ne : ζ₀ - (s : ℂ) ≠ 0 := sub_ne_zero.2 hζ₀_ne
        have heq : (-(s : ℂ) * (ζ₀ - (s : ℂ)) - (1 - (s : ℂ) * ζ₀) * 1) / (ζ₀ - (s : ℂ)) ^ 2 =
            -((s : ℂ) ^ 2) / (1 - (s : ℂ) ^ 2) := by
          have hsinv_ne : (s : ℂ)⁻¹ - (s : ℂ) ≠ 0 := by rwa [← hpole]
          rw [hpole]; field_simp [hs_ne, h1s2, hsinv_ne]; ring
        rwa [heq] at hφ_d
      have hI_fd : HasFDerivAt I (wirtingerCLM (conj (a 0)) 0) 0 := by
        have h1 : HasFDerivAt g (wirtingerCLM (a 0) 0) 0 := by
          simpa [hμ0] using hg_deriv 0
        have hc : HasFDerivAt (fun w : ℂ ↦ conj (g (conj w)))
            (Complex.conjCLE.toContinuousLinearMap.comp
              ((wirtingerCLM (a 0) 0).comp Complex.conjCLE.toContinuousLinearMap)) 0 :=
          Complex.conjCLE.hasFDerivAt.comp (0 : ℂ)
            ((by simpa using h1 : HasFDerivAt g _ (conj (0 : ℂ))).comp (0 : ℂ)
              Complex.conjCLE.hasFDerivAt)
        have hclm : Complex.conjCLE.toContinuousLinearMap.comp
            ((wirtingerCLM (a 0) 0).comp Complex.conjCLE.toContinuousLinearMap) =
            wirtingerCLM (conj (a 0)) 0 := by
          ext w; simp [wirtingerCLM_apply]
        rwa [hclm] at hc
      have hψ_d : HasDerivAt ψ (((s' : ℂ) ^ 2 - 1) / (s' : ℂ) ^ 2) 0 := by
        have h1 : HasDerivAt (fun w ↦ (1 : ℂ) + (s' : ℂ) * w) (s' : ℂ) 0 := by
          have := ((hasDerivAt_id (0 : ℂ)).const_mul (s' : ℂ)).const_add (1 : ℂ)
          simpa [mul_one] using this
        have h2 : HasDerivAt (fun w ↦ w + (s' : ℂ)) 1 0 :=
          (hasDerivAt_id (0 : ℂ)).add_const (s' : ℂ)
        have hdiv : HasDerivAt ψ
            (((s' : ℂ) * ((0 : ℂ) + (s' : ℂ)) - (1 + (s' : ℂ) * 0) * 1) /
              ((0 : ℂ) + (s' : ℂ)) ^ 2) 0 := h1.div h2 (by simpa using hs'_ne)
        have heq : ((s' : ℂ) * ((0 : ℂ) + (s' : ℂ)) - (1 + (s' : ℂ) * 0) * 1) /
            ((0 : ℂ) + (s' : ℂ)) ^ 2 = ((s' : ℂ) ^ 2 - 1) / (s' : ℂ) ^ 2 := by ring
        exact heq ▸ hdiv
      have hψ_fd : HasFDerivAt ψ (wirtingerCLM (((s' : ℂ) ^ 2 - 1) / (s' : ℂ) ^ 2) 0)
          ((I ∘ φ) ζ₀) := by
        simpa [Function.comp_apply, hφ0, hI0] using
          hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt hψ_d
      have hcomp := hψ_fd.comp ζ₀
        ((by rw [hφ0]; exact hI_fd : HasFDerivAt I _ (φ ζ₀)).comp ζ₀
          (hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt hφ_d'))
      rw [wirtingerCLM_comp, wirtingerCLM_comp] at hcomp
      set A := (((s' : ℂ) ^ 2 - 1) / (s' : ℂ) ^ 2) *
        (conj (a 0) * (-((s : ℂ) ^ 2) / (1 - (s : ℂ) ^ 2)))
      have hA_ne : A ≠ 0 :=
        mul_ne_zero (div_ne_zero (fun h ↦ h1s'2 (by linear_combination -h)) (pow_ne_zero 2 hs'_ne))
          (mul_ne_zero ((map_ne_zero conj).2 (ha_ne 0))
            (div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hs_ne)) h1s2))
      have hμ₁0 : μ₁ ζ₀ = 0 := by simp [μ₁, hpole, mul_inv_cancel₀ hs_ne]
      have hclm : wirtingerCLM
          ((((s' : ℂ) ^ 2 - 1) / (s' : ℂ) ^ 2) *
              (conj (a 0) * (-((s : ℂ) ^ 2) / (1 - (s : ℂ) ^ 2)) + 0 * conj 0) +
            0 * conj (conj (a 0) * 0 + 0 * conj (-((s : ℂ) ^ 2) / (1 - (s : ℂ) ^ 2))))
          ((((s' : ℂ) ^ 2 - 1) / (s' : ℂ) ^ 2) *
              (conj (a 0) * 0 + 0 * conj (-((s : ℂ) ^ 2) / (1 - (s : ℂ) ^ 2))) +
            0 * conj (conj (a 0) * (-((s : ℂ) ^ 2) / (1 - (s : ℂ) ^ 2)) + 0 * conj 0)) =
          wirtingerCLM A (μ₁ ζ₀ * A) := by
        rw [hμ₁0]; congr 1 <;> simp [A]
      rw [hclm] at hcomp
      exact ⟨hv_cd, A, hA_ne, hcomp.congr_of_eventuallyEq hev⟩
    · have hev : v =ᶠ[𝓝 ζ₀] (mob s' ∘ g ∘ mob (-s)) := by
        filter_upwards [isOpen_ne.mem_nhds hpole] with ζ hζ
        simp [v, realMoebiusConj, hζ]
      have hd1 : (1 : ℂ) - (s : ℂ) * ζ₀ ≠ 0 := fun h ↦
        hpole (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
      have hd1' : (1 : ℂ) + ((-s : ℝ) : ℂ) * ζ₀ ≠ 0 := by simpa [sub_eq_add_neg] using hd1
      have hg_neg_inv : g (-((s : ℂ)⁻¹)) = -((s' : ℂ)⁻¹) := by
        rw [hg_odd]; have := hg_inv (s : ℂ) hs_ne
        simp only [Complex.conj_ofReal, one_div, hgs] at this; rw [this]
      have hd2 : (1 : ℂ) + (s' : ℂ) * g (mob (-s) ζ₀) ≠ 0 := by
        intro h
        have hgw : g (mob (-s) ζ₀) = -((s' : ℂ)⁻¹) := by
          have := eq_neg_of_add_eq_zero_right h
          calc g (mob (-s) ζ₀) = (s' : ℂ)⁻¹ * ((s' : ℂ) * g (mob (-s) ζ₀)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hs'_ne, one_mul]
            _ = -((s' : ℂ)⁻¹) := by rw [this]; ring
        exact mob_neg_ne_neg_inv hs hpole (g.injective (hgw.trans hg_neg_inv.symm))
      have hmob1_cd : ContDiffAt ℝ 1 (mob (-s)) ζ₀ :=
        (((contDiffAt_id (𝕜 := ℂ)).add (contDiffAt_const (𝕜 := ℂ))).div
          ((contDiffAt_const (𝕜 := ℂ)).add ((contDiffAt_const (𝕜 := ℂ)).mul
            (contDiffAt_id (𝕜 := ℂ)))) hd1').restrict_scalars ℝ
      have hmob2_cd : ContDiffAt ℝ 1 (mob s') (g (mob (-s) ζ₀)) :=
        (((contDiffAt_id (𝕜 := ℂ)).add (contDiffAt_const (𝕜 := ℂ))).div
          ((contDiffAt_const (𝕜 := ℂ)).add ((contDiffAt_const (𝕜 := ℂ)).mul
            (contDiffAt_id (𝕜 := ℂ)))) hd2).restrict_scalars ℝ
      have hv_cd : ContDiffAt ℝ 1 v ζ₀ :=
        (hmob2_cd.comp ζ₀ (hg_cd.contDiffAt.comp ζ₀ hmob1_cd)).congr_of_eventuallyEq hev
      have hd_m1 := hasDerivAt_mob (a := -s) ζ₀ hd1'
      have hd_m2 := hasDerivAt_mob (a := s') (g (mob (-s) ζ₀)) hd2
      have hcomp := (hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt hd_m2).comp ζ₀
        ((hg_deriv (mob (-s) ζ₀)).comp ζ₀ (hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt hd_m1))
      rw [wirtingerCLM_comp, wirtingerCLM_comp] at hcomp
      set d1 := (1 - ((-s : ℝ) : ℂ) ^ 2) / (1 + ((-s : ℝ) : ℂ) * ζ₀) ^ 2
      set d2 := (1 - (s' : ℂ) ^ 2) / (1 + (s' : ℂ) * g (mob (-s) ζ₀)) ^ 2
      set A := d2 * (a (mob (-s) ζ₀) * d1)
      have hd1_eq : d1 = (1 - (s : ℂ) ^ 2) / (1 - (s : ℂ) * ζ₀) ^ 2 := by
        simp only [d1, Complex.ofReal_neg]; ring
      have hd1_ne : d1 ≠ 0 := by rw [hd1_eq]; exact div_ne_zero h1s2 (pow_ne_zero 2 hd1)
      have hd2_ne : d2 ≠ 0 := div_ne_zero h1s'2 (pow_ne_zero 2 hd2)
      have hA_ne : A ≠ 0 := mul_ne_zero hd2_ne (mul_ne_zero (ha_ne _) hd1_ne)
      have hconj_d1 : conj d1 / d1 = (1 - (s : ℂ) * ζ₀) ^ 2 / conj (1 - (s : ℂ) * ζ₀) ^ 2 := by
        rw [hd1_eq, map_div₀, map_sub, map_one, map_pow, Complex.conj_ofReal, map_pow]
        have hcd1 : conj (1 - (s : ℂ) * ζ₀) ≠ 0 := (map_ne_zero conj).2 hd1
        field_simp [h1s2, hd1, hcd1]
      have hclm : wirtingerCLM
          (d2 * (a (mob (-s) ζ₀) * d1 + μ (mob (-s) ζ₀) * a (mob (-s) ζ₀) * conj 0) +
            0 * conj (a (mob (-s) ζ₀) * 0 + μ (mob (-s) ζ₀) * a (mob (-s) ζ₀) * conj d1))
          (d2 * (a (mob (-s) ζ₀) * 0 + μ (mob (-s) ζ₀) * a (mob (-s) ζ₀) * conj d1) +
            0 * conj (a (mob (-s) ζ₀) * d1 + μ (mob (-s) ζ₀) * a (mob (-s) ζ₀) * conj 0)) =
          wirtingerCLM A (μ₁ ζ₀ * A) := by
        congr 1
        · simp [A]
        · simp only [μ₁, hd1, ↓reduceIte, mul_zero, add_zero, zero_mul, zero_add]
          rw [← hconj_d1]
          have : d2 * (μ (mob (-s) ζ₀) * a (mob (-s) ζ₀) * conj d1) =
              μ (mob (-s) ζ₀) * (conj d1 / d1) * (d2 * (a (mob (-s) ζ₀) * d1)) := by
            field_simp [hd1_ne]
          simpa [A] using this
      rw [hclm] at hcomp
      exact ⟨hv_cd, A, hA_ne, hcomp.congr_of_eventuallyEq hev⟩
  have hv_cd : ContDiff ℝ 1 v := contDiff_iff_contDiffAt.2 fun ζ ↦ (hpoint ζ).1
  let a₁ : ℂ → ℂ := fun ζ ↦ ((fderiv ℝ v ζ) 1 - Complex.I * (fderiv ℝ v ζ) Complex.I) / 2
  have ha₁_cont : Continuous a₁ := by
    have hfd := hv_cd.continuous_fderiv one_ne_zero
    have h1 : Continuous fun ζ ↦ (fderiv ℝ v ζ) (1 : ℂ) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hfd
    have h2 : Continuous fun ζ ↦ (fderiv ℝ v ζ) Complex.I :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hfd
    exact (h1.sub (continuous_const.mul h2)).div_const 2
  have ha₁_eq : ∀ ζ, a₁ ζ = (hpoint ζ).2.choose := fun ζ ↦ by
    obtain ⟨_, hfd⟩ := (hpoint ζ).2.choose_spec
    simp only [a₁, hfd.fderiv, wirtingerCLM_apply, map_one, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring
  refine ⟨a₁, ha₁_cont, fun ζ ↦ ?_, hv_cd, fun ζ ↦ ?_⟩
  · rw [ha₁_eq ζ]; exact (hpoint ζ).2.choose_spec.1
  · rw [ha₁_eq ζ]; exact (hpoint ζ).2.choose_spec.2

private lemma isSymmetricBeltrami_pullback_realMoebius {k s : ℝ} (hk : k ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) {μ : ℂ → ℂ} (hμ : IsSymmetricBeltrami k μ) :
    IsSymmetricBeltrami k (fun ζ ↦ if (1 : ℂ) - (s : ℂ) * ζ = 0 then 0 else
      μ (mob (-s) ζ) * ((1 - (s : ℂ) * ζ) ^ 2 / conj (1 - (s : ℂ) * ζ) ^ 2)) := by
  let μ₁ : ℂ → ℂ := fun ζ ↦ if (1 : ℂ) - (s : ℂ) * ζ = 0 then 0 else
    μ (mob (-s) ζ) * ((1 - (s : ℂ) * ζ) ^ 2 / conj (1 - (s : ℂ) * ζ) ^ 2)
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨hμ_bel, hμ_sym⟩ := isSymmetricBeltrami_iff.1 hμ
  have hmeas_c : AEStronglyMeasurable (fun ζ ↦ μ (mob (-s) ζ)) volume := by
    simpa only [funext (mob_neg s)] using aestronglyMeasurable_comp_realMoebius hs' hμ_bel.2.1
  have hmeas_fac : Measurable (fun ζ : ℂ ↦
      (1 - (s : ℂ) * ζ) ^ 2 / conj (1 - (s : ℂ) * ζ) ^ 2) := by
    have h1 : Measurable (fun ζ : ℂ ↦ (1 : ℂ) - (s : ℂ) * ζ) :=
      measurable_const.sub (measurable_const.mul measurable_id)
    exact (h1.pow_const 2).div ((Complex.continuous_conj.measurable.comp h1).pow_const 2)
  have hmeas_set : MeasurableSet {ζ : ℂ | (1 : ℂ) - (s : ℂ) * ζ = 0} :=
    (isClosed_eq (continuous_const.sub (continuous_const.mul continuous_id))
      continuous_const).measurableSet
  have hμ₁_meas : AEStronglyMeasurable μ₁ volume :=
    aestronglyMeasurable_const.piecewise hmeas_set.nullMeasurableSet
      (hmeas_c.mul hmeas_fac.aestronglyMeasurable).restrict
  have hμ₁_bound : ∀ᵐ ζ : ℂ ∂volume, ‖μ₁ ζ‖ ≤ k := by
    filter_upwards [ae_comp_realMoebius hs' hμ_bel.2.2] with ζ hζ
    by_cases hd : (1 : ℂ) - (s : ℂ) * ζ = 0
    · simp [μ₁, hd, hk.1]
    · simp only [μ₁, hd, ↓reduceIte, norm_mul, norm_div, norm_pow, Complex.norm_conj]
      rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)), mul_one, mob_neg]
      exact hζ hd
  have hμ₁_sym : ∀ᵐ ζ : ℂ ∂volume,
      ζ ≠ 0 → μ₁ ζ = conj (μ₁ (1 / conj ζ)) * (ζ ^ 2 / conj ζ ^ 2) := by
    have hsym_mob := ae_comp_realMoebius hs' hμ_sym
    have hnes : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ (s : ℂ) := by rw [ae_iff]; simp
    have hneinv : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ ((s : ℂ)⁻¹) := by rw [ae_iff]; simp
    filter_upwards [hsym_mob, hnes, hneinv] with ζ hζ hs_ne_z hinv_ne_z h0
    have hd1 : (1 : ℂ) - (s : ℂ) * ζ ≠ 0 := fun h ↦
      hinv_ne_z (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
    have hcz : conj ζ ≠ 0 := (map_ne_zero conj).2 h0
    have hzs : ζ - (s : ℂ) ≠ 0 := sub_ne_zero.2 hs_ne_z
    have hczs : conj (ζ - (s : ℂ)) ≠ 0 := (map_ne_zero conj).2 hzs
    have h1 : (1 : ℂ) - (s : ℂ) * (1 / conj ζ) = conj (ζ - (s : ℂ)) / conj ζ := by
      simp only [map_sub, Complex.conj_ofReal]; field_simp [hcz]
    have hd2 : (1 : ℂ) - (s : ℂ) * (1 / conj ζ) ≠ 0 := by rw [h1]; exact div_ne_zero hczs hcz
    have hcd1 : conj (1 - (s : ℂ) * ζ) ≠ 0 := (map_ne_zero conj).2 hd1
    have hmob_inv : mob (-s) (1 / conj ζ) = 1 / conj (mob (-s) ζ) := by
      simp only [mob_neg, map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal]
      have hczs' : conj ζ - (s : ℂ) ≠ 0 := by simpa [map_sub, Complex.conj_ofReal] using hczs
      field_simp [hcz, hcd1, hczs']
    have hmob_ne0 : mob (-s) ζ ≠ 0 := by rw [mob_neg]; exact div_ne_zero hzs hd1
    simp only [μ₁, hd1, hd2, ↓reduceIte, hmob_inv]
    have hsym_w := hζ hd1
    rw [← mob_neg] at hsym_w
    rw [hsym_w hmob_ne0]
    simp only [map_mul, map_div₀, map_pow, Complex.conj_conj]
    rw [mul_assoc, mul_assoc]
    congr 1
    simp only [mob_neg, map_div₀]
    rw [h1, map_div₀, Complex.conj_conj, Complex.conj_conj]
    field_simp [h0, hcz, hd1, hcd1, hzs, hczs]
    exact div_self (mul_ne_zero (by simpa [mul_comm] using hd1) (by simpa [mul_comm] using hcd1))
  exact isSymmetricBeltrami_iff.2 ⟨⟨hk, hμ₁_meas, hμ₁_bound⟩, hμ₁_sym⟩

/-- **Landen doubling step for Schwarz-symmetric planar Beltrami solutions**:
for every `k ∈ [0, 1)`, Schwarz-symmetric `k`-Beltrami solution `(μ, Φ)`, and `r ∈ (0, 1)`,
there exists a Schwarz-symmetric `k`-Beltrami solution `(μ₁, Φ₁)` such that
`‖planarRestriction Φ₁ (landenUp r)‖ = landenUp ‖planarRestriction Φ r‖`. -/
theorem exists_symmetric_beltrami_landenUp
    {k : ℝ} (hk : k ∈ Ico (0 : ℝ) 1) {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsSymmetricBeltrami k μ)
    (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ (μ₁ : ℂ → ℂ) (Φ₁ : OnePoint ℂ ≃ₜ OnePoint ℂ),
      IsSymmetricBeltrami k μ₁ ∧
      IsNormalizedSphericalBeltramiSolution k μ₁ Φ₁ ∧
      ‖planarRestriction Φ₁ (landenUp r : ℂ)‖ =
        landenUp ‖planarRestriction Φ (r : ℂ)‖ := by
  obtain ⟨μHat, ΦHat, hΦHat, μHatN, δHatN, wHatN, aHatN, hμHat_sym, hδHatN, hμHatN_bel,
    _, hμHatN_lo, _, hμHatN_ae, hwHatN_c1, hΦHat_sq, hΦHat_odd, hwHatN_lim,
    hwHatN_inv_lim⟩ := exists_sqrt_lift_symmetric_beltrami hμ hΦ
  set s := Real.sqrt r
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.2 hr.1, by rw [Real.sqrt_lt' zero_lt_one]; linarith [hr.2]⟩
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr.1.le
  let feHat := planarHomeomorphOfFixInfty ΦHat hΦHat.map_infty
  have hfeHat_ball : planarRestriction ΦHat '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 :=
    planarRestriction_image_ball_of_isSymmetricBeltrami hμHat_sym hΦHat
  have hfeHat_inv : ∀ z ≠ 0, feHat (1 / conj z) = 1 / conj (feHat z) := fun z hz ↦
    planarRestriction_inv_conj_of_isSymmetricBeltrami hμHat_sym hΦHat hz
  have hfeHat0 : feHat 0 = 0 := hΦHat.planarRestriction_zero
  have hfeHat1 : feHat 1 = 1 := hΦHat.planarRestriction_one
  have hs_mem : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    simp [mem_ball, Complex.norm_real, Real.norm_of_nonneg hs.1.le, hs.2]
  have hs_ne0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hfeHat_s_ne : feHat (s : ℂ) ≠ 0 := fun h ↦ hs_ne0 (feHat.injective (h.trans hfeHat0.symm))
  set s' := ‖feHat (s : ℂ)‖
  have hs' : s' ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨norm_pos_iff.2 hfeHat_s_ne, ?_⟩
    have hmem : feHat (s : ℂ) ∈ ball (0 : ℂ) 1 := hfeHat_ball ▸ mem_image_of_mem _ hs_mem
    simpa [s', mem_ball] using hmem
  set u := feHat (s : ℂ) / (s' : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hs'.1.le]
    exact div_self hs'.1.ne'
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let s'N : ℕ → ℝ := fun n ↦ ‖wHatN n (s : ℂ)‖
  have hs'N : ∀ n, s'N n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨_, _, _, _, _, h0, _, _, _, hball⟩ := hwHatN_c1 n
    have hne : wHatN n (s : ℂ) ≠ 0 := fun h ↦ hs_ne0 ((wHatN n).injective (h.trans h0.symm))
    have hmem : wHatN n (s : ℂ) ∈ ball (0 : ℂ) 1 := hball ▸ mem_image_of_mem _ hs_mem
    exact ⟨norm_pos_iff.2 hne, by simpa [s'N, mem_ball] using hmem⟩
  let uN : ℕ → ℂ := fun n ↦ wHatN n (s : ℂ) / (s'N n : ℂ)
  have huN_norm : ∀ n, ‖uN n‖ = 1 := fun n ↦ by
    simp only [uN, norm_div, Complex.norm_real, Real.norm_of_nonneg (hs'N n).1.le]
    exact div_self (hs'N n).1.ne'
  have huN_ne : ∀ n, uN n ≠ 0 := fun n h ↦ by have := huN_norm n; simp [h] at this
  have hws_lim : Tendsto (fun n ↦ wHatN n (s : ℂ)) atTop (𝓝 (feHat (s : ℂ))) :=
    (hwHatN_lim {(s : ℂ)} isCompact_singleton).tendsto_at (mem_singleton _)
  have hs'N_lim : Tendsto s'N atTop (𝓝 s') := hws_lim.norm
  have huN_lim : Tendsto uN atTop (𝓝 u) :=
    hws_lim.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hs'N_lim)
      (Complex.ofReal_ne_zero.2 hs'.1.ne')
  let g : ℂ ≃ₜ ℂ := feHat.trans (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu_ne))
  let gN : ℕ → (ℂ ≃ₜ ℂ) := fun n ↦
    (wHatN n).trans (Homeomorph.mulLeft₀ (uN n)⁻¹ (inv_ne_zero (huN_ne n)))
  have hg_apply : ∀ z, g z = u⁻¹ * feHat z := fun _ ↦ rfl
  have hgN_apply : ∀ n z, gN n z = (uN n)⁻¹ * wHatN n z := fun _ _ ↦ rfl
  have hg0 : g 0 = 0 := by simp [hg_apply, hfeHat0]
  have hgN0 : ∀ n, gN n 0 = 0 := fun n ↦ by
    obtain ⟨_, _, _, _, _, h0, _, _, _, _⟩ := hwHatN_c1 n; simp [hgN_apply, h0]
  have hgs : g (s : ℂ) = (s' : ℂ) := by
    simp only [hg_apply, u, inv_div]; field_simp [hfeHat_s_ne]
  have hgNs : ∀ n, gN n (s : ℂ) = (s'N n : ℂ) := fun n ↦ by
    have hne : wHatN n (s : ℂ) ≠ 0 := norm_pos_iff.1 (hs'N n).1
    simp only [hgN_apply, uN, inv_div]; field_simp [hne]
  have hg_odd : ∀ z, g (-z) = -g z := fun z ↦ by
    change u⁻¹ * planarRestriction ΦHat (-z) = -(u⁻¹ * planarRestriction ΦHat z)
    rw [hΦHat_odd z]; ring
  have hgN_odd : ∀ n z, gN n (-z) = -gN n z := fun n z ↦ by
    obtain ⟨_, _, _, _, _, _, _, hodd, _, _⟩ := hwHatN_c1 n; simp only [hgN_apply, hodd z]; ring
  have hinv_rot : ∀ (c w : ℂ), ‖c‖ = 1 →
      c⁻¹ * (1 / conj w) = 1 / conj (c⁻¹ * w) := fun c w hc ↦ by
    have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc
    have hconj : conj c⁻¹ = c := by
      have hmul : c * conj c = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
      rw [map_inv₀, eq_inv_of_mul_eq_one_right hmul, inv_inv]
    rw [map_mul, hconj]; field_simp [hc_ne]
  have hg_inv : ∀ z ≠ 0, g (1 / conj z) = 1 / conj (g z) := fun z hz ↦ by
    simp only [hg_apply, hfeHat_inv z hz, hinv_rot u (feHat z) hu_norm]
  have hgN_inv : ∀ n z, z ≠ 0 → gN n (1 / conj z) = 1 / conj (gN n z) := fun n z hz ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, hinv, _⟩ := hwHatN_c1 n
    simp only [hgN_apply, hinv z hz, hinv_rot (uN n) (wHatN n z) (huN_norm n)]
  have hgN_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (gN n : ℂ → ℂ)) g atTop K := fun K hK ↦
    tendstoUniformlyOn_const_mul_of_compact hK (huN_lim.inv₀ hu_ne)
      (hwHatN_lim K hK) feHat.continuous.continuousOn
  have hgN_inv_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ ((gN n).symm : ℂ → ℂ)) g.symm atTop K := fun K hK ↦ by
    have hmul := tendstoUniformlyOn_const_mul_of_compact hK huN_lim
      tendstoUniformlyOn_const_seq continuousOn_id
    have hcomp := tendstoUniformlyOn_comp_of_compact hK hmul
      (continuous_const.mul continuous_id).continuousOn hwHatN_inv_lim feHat.symm.continuous
    dsimp only [id] at hcomp
    have heq1 : (fun n w ↦ (wHatN n).symm (uN n * w)) =
        fun n ↦ ((gN n).symm : ℂ → ℂ) := by
      ext n w; simp [gN, Homeomorph.symm_trans_apply]
    have heq2 : (fun w ↦ feHat.symm (u * w)) = (g.symm : ℂ → ℂ) := by
      ext w; simp [g, Homeomorph.symm_trans_apply]
    rwa [heq1, heq2] at hcomp
  let v : ℂ ≃ₜ ℂ := realMoebiusConjHomeomorph hs hs' hg0 hgs hg_odd hg_inv
  let vN : ℕ → (ℂ ≃ₜ ℂ) := fun n ↦
    realMoebiusConjHomeomorph hs (hs'N n) (hgN0 n) (hgNs n) (hgN_odd n) (hgN_inv n)
  have hvN_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (vN n : ℂ → ℂ)) v atTop K :=
    tendstoUniformlyOn_realMoebiusConj (fun _ ↦ hs) hs hs'N hs' tendsto_const_nhds hs'N_lim
      hgN0 hg0 hgNs hgs hgN_odd hg_odd hgN_inv hg_inv hgN_lim
  have hg0_s : g.symm 0 = 0 := by conv_lhs => rw [← hg0]; exact g.symm_apply_apply 0
  have hgs_s : g.symm (s' : ℂ) = (s : ℂ) := by
    conv_lhs => rw [← hgs]
    exact g.symm_apply_apply _
  have hgo_s : ∀ z, g.symm (-z) = -g.symm z := fun z ↦
    g.injective (by rw [g.apply_symm_apply, hg_odd, g.apply_symm_apply])
  have hgi_s : ∀ z ≠ 0, g.symm (1 / conj z) = 1 / conj (g.symm z) := fun z hz ↦ by
    have hgz : g.symm z ≠ 0 := fun h ↦ hz (by rw [← g.apply_symm_apply z, h, hg0])
    exact g.injective (by rw [g.apply_symm_apply, hg_inv _ hgz, g.apply_symm_apply])
  have hgN0_s : ∀ n, (gN n).symm 0 = 0 := fun n ↦ by
    conv_lhs => rw [← hgN0 n]; exact (gN n).symm_apply_apply 0
  have hgNs_s : ∀ n, (gN n).symm (s'N n : ℂ) = (s : ℂ) := fun n ↦ by
    conv_lhs => rw [← hgNs n]; exact (gN n).symm_apply_apply _
  have hgNo_s : ∀ n z, (gN n).symm (-z) = -(gN n).symm z := fun n z ↦
    (gN n).injective (by rw [(gN n).apply_symm_apply, hgN_odd n, (gN n).apply_symm_apply])
  have hgNi_s : ∀ n z, z ≠ 0 → (gN n).symm (1 / conj z) = 1 / conj ((gN n).symm z) :=
    fun n z hz ↦ by
      have hgz : (gN n).symm z ≠ 0 := fun h ↦
        hz (by rw [← (gN n).apply_symm_apply z, h, hgN0 n])
      exact (gN n).injective
        (by rw [(gN n).apply_symm_apply, hgN_inv n _ hgz, (gN n).apply_symm_apply])
  have hvN_inv_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ ((vN n).symm : ℂ → ℂ)) v.symm atTop K :=
    tendstoUniformlyOn_realMoebiusConj hs'N hs' (fun _ ↦ hs) hs hs'N_lim tendsto_const_nhds
      hgN0_s hg0_s hgNs_s hgs_s hgNo_s hgo_s hgNi_s hgi_s hgN_inv_lim
  have h1_ne_sinv : (1 : ℂ) ≠ ((s : ℂ)⁻¹) := fun h ↦ by
    have : (s : ℂ) = 1 := by
      calc (s : ℂ) = (s : ℂ) * 1 := (mul_one _).symm
        _ = (s : ℂ) * (s : ℂ)⁻¹ := by rw [h]
        _ = 1 := mul_inv_cancel₀ hs_ne0
    have := congrArg Complex.re this; simp at this; linarith [hs.2]
  have hv_norm1 : ‖v 1‖ = 1 := by
    change ‖realMoebiusConj s s' g 1‖ = 1
    simp only [realMoebiusConj, h1_ne_sinv, ↓reduceIte,
      mob_one (show -s ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
    exact mob_norm_eq_one ⟨by linarith [hs'.1], hs'.2⟩ (by simp [hg_apply, hfeHat1, hu_norm])
  have hvN_norm1 : ∀ n, ‖vN n 1‖ = 1 := fun n ↦ by
    obtain ⟨_, _, _, _, _, _, h1, _, _, _⟩ := hwHatN_c1 n
    change ‖realMoebiusConj s (s'N n) (gN n) 1‖ = 1
    simp only [realMoebiusConj, h1_ne_sinv, ↓reduceIte,
      mob_one (show -s ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
    exact mob_norm_eq_one ⟨by linarith [(hs'N n).1], (hs'N n).2⟩
      (by simp [hgN_apply, h1, huN_norm n])
  set c := v 1
  let cN : ℕ → ℂ := fun n ↦ vN n 1
  have hc_ne : c ≠ 0 := fun h ↦ by simp [c, h] at hv_norm1
  have hcN_ne : ∀ n, cN n ≠ 0 := fun n h ↦ by have := hvN_norm1 n; simp [cN, h] at this
  have hcN_lim : Tendsto cN atTop (𝓝 c) :=
    (hvN_lim {1} isCompact_singleton).tendsto_at (mem_singleton 1)
  let w₁ : ℂ ≃ₜ ℂ := v.trans (Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc_ne))
  let w₁N : ℕ → (ℂ ≃ₜ ℂ) := fun n ↦
    (vN n).trans (Homeomorph.mulLeft₀ (cN n)⁻¹ (inv_ne_zero (hcN_ne n)))
  have hw₁_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (w₁N n : ℂ → ℂ)) w₁ atTop K := fun K hK ↦
    tendstoUniformlyOn_const_mul_of_compact hK (hcN_lim.inv₀ hc_ne)
      (hvN_lim K hK) v.continuous.continuousOn
  have hw₁_inv_lim : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ ((w₁N n).symm : ℂ → ℂ)) w₁.symm atTop K :=
    fun K hK ↦ by
      have hmul := tendstoUniformlyOn_const_mul_of_compact hK hcN_lim
        tendstoUniformlyOn_const_seq continuousOn_id
      have hcomp := tendstoUniformlyOn_comp_of_compact hK hmul
        (continuous_const.mul continuous_id).continuousOn hvN_inv_lim v.symm.continuous
      dsimp only [id] at hcomp
      have heq1 : (fun n w ↦ (vN n).symm (cN n * w)) =
          fun n ↦ ((w₁N n).symm : ℂ → ℂ) := by
        ext n w; simp [w₁N, Homeomorph.symm_trans_apply]
      have heq2 : (fun w ↦ v.symm (c * w)) = (w₁.symm : ℂ → ℂ) := by
        ext w; simp [w₁, Homeomorph.symm_trans_apply]
      rwa [heq1, heq2] at hcomp
  let μ₁ : ℂ → ℂ := fun ζ ↦ if (1 : ℂ) - (s : ℂ) * ζ = 0 then 0 else
    μHat (mob (-s) ζ) * ((1 - (s : ℂ) * ζ) ^ 2 / conj (1 - (s : ℂ) * ζ) ^ 2)
  let μ₁N : ℕ → ℂ → ℂ := fun n ζ ↦ if (1 : ℂ) - (s : ℂ) * ζ = 0 then 0 else
    μHatN n (mob (-s) ζ) * ((1 - (s : ℂ) * ζ) ^ 2 / conj (1 - (s : ℂ) * ζ) ^ 2)
  have hμ₁_sym : IsSymmetricBeltrami k μ₁ :=
    isSymmetricBeltrami_pullback_realMoebius hk hs hμHat_sym
  have hμ₁_bel : IsGlobalBeltramiCoeff k μ₁ := (isSymmetricBeltrami_iff.1 hμ₁_sym).1
  have hμ₁N_bel : ∀ n, IsGlobalBeltramiCoeff k (μ₁N n) := fun n ↦ by
    have hs_ioo : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have hmeas_c : AEStronglyMeasurable (fun ζ ↦ μHatN n (mob (-s) ζ)) volume := by
      simpa only [funext (mob_neg s)] using
        aestronglyMeasurable_comp_realMoebius hs_ioo (hμHatN_bel n).2.1
    have hmeas_fac : Measurable (fun ζ : ℂ ↦
        (1 - (s : ℂ) * ζ) ^ 2 / conj (1 - (s : ℂ) * ζ) ^ 2) := by
      have h1 : Measurable (fun ζ : ℂ ↦ (1 : ℂ) - (s : ℂ) * ζ) :=
        measurable_const.sub (measurable_const.mul measurable_id)
      exact (h1.pow_const 2).div ((Complex.continuous_conj.measurable.comp h1).pow_const 2)
    have hmeas_set : MeasurableSet {ζ : ℂ | (1 : ℂ) - (s : ℂ) * ζ = 0} :=
      (isClosed_eq (continuous_const.sub (continuous_const.mul continuous_id))
        continuous_const).measurableSet
    refine ⟨hk, aestronglyMeasurable_const.piecewise hmeas_set.nullMeasurableSet
      (hmeas_c.mul hmeas_fac.aestronglyMeasurable).restrict, ?_⟩
    filter_upwards [ae_comp_realMoebius hs_ioo (hμHatN_bel n).2.2] with ζ hζ
    by_cases hd : (1 : ℂ) - (s : ℂ) * ζ = 0
    · simp [μ₁N, hd, hk.1]
    · simp only [μ₁N, hd, ↓reduceIte, norm_mul, norm_div, norm_pow, Complex.norm_conj]
      rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)), mul_one, mob_neg]; exact hζ hd
  have hμ₁N_ae : ∀ᵐ ζ : ℂ ∂volume,
      Tendsto (fun n ↦ μ₁N n ζ) atTop (𝓝 (μ₁ ζ)) := by
    have hs_ioo : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    filter_upwards [ae_comp_realMoebius hs_ioo hμHatN_ae] with ζ hζ
    by_cases hd : (1 : ℂ) - (s : ℂ) * ζ = 0
    · simp [μ₁N, μ₁, hd]
    · simp only [μ₁N, μ₁, hd, ↓reduceIte, mob_neg]; exact (hζ hd).mul tendsto_const_nhds
  have hw₁N_c1 : ∀ n, ∃ a₁ : ℂ → ℂ, Continuous a₁ ∧ (∀ ζ, a₁ ζ ≠ 0) ∧
      ContDiff ℝ 1 (w₁N n) ∧
      (∀ ζ, HasFDerivAt (w₁N n) (wirtingerCLM (a₁ ζ) (μ₁N n ζ * a₁ ζ)) ζ) ∧
      w₁N n 0 = 0 ∧ w₁N n 1 = 1 := fun n ↦ by
    obtain ⟨_, ha_ne, hw_cd, _, hw_d, _, _, _, _, _⟩ := hwHatN_c1 n
    have hgN_cd : ContDiff ℝ 1 (gN n) := contDiff_const.mul hw_cd
    have hgN_d : ∀ z, HasFDerivAt (gN n)
        (wirtingerCLM ((uN n)⁻¹ * aHatN n z)
          (μHatN n z * ((uN n)⁻¹ * aHatN n z))) z := fun z ↦ by
      have h2 := hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt
        ((hasDerivAt_id (wHatN n z)).const_mul (uN n)⁻¹)
      have hcomp := h2.comp z (hw_d z)
      rw [wirtingerCLM_comp] at hcomp
      have hclm : wirtingerCLM
          ((uN n)⁻¹ * 1 * aHatN n z + 0 * conj (μHatN n z * aHatN n z))
          ((uN n)⁻¹ * 1 * (μHatN n z * aHatN n z) + 0 * conj (aHatN n z)) =
          wirtingerCLM ((uN n)⁻¹ * aHatN n z) (μHatN n z * ((uN n)⁻¹ * aHatN n z)) := by
        congr 1 <;> ring
      rwa [hclm] at hcomp
    have hμ0 : μHatN n 0 = 0 := hμHatN_lo n 0 (by simp [(hδHatN n).1])
    obtain ⟨aV, haV_cont, haV_ne, hv_cd, hv_d⟩ := c1_realMoebiusConj hs (hs'N n) hgN_cd
      (fun z ↦ mul_ne_zero (inv_ne_zero (huN_ne n)) (ha_ne z)) hgN_d hμ0
      (hgN0 n) (hgNs n) (hgN_odd n) (hgN_inv n)
    refine ⟨fun ζ ↦ (cN n)⁻¹ * aV ζ, continuous_const.mul haV_cont,
      fun ζ ↦ mul_ne_zero (inv_ne_zero (hcN_ne n)) (haV_ne ζ), contDiff_const.mul hv_cd,
      fun ζ ↦ ?_, ?_, inv_mul_cancel₀ (hcN_ne n)⟩
    · have h2 := hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt
        ((hasDerivAt_id (vN n ζ)).const_mul (cN n)⁻¹)
      have hcomp := h2.comp ζ (hv_d ζ)
      rw [wirtingerCLM_comp] at hcomp
      have hclm : wirtingerCLM
          ((cN n)⁻¹ * 1 * aV ζ + 0 * conj (μ₁N n ζ * aV ζ))
          ((cN n)⁻¹ * 1 * (μ₁N n ζ * aV ζ) + 0 * conj (aV ζ)) =
          wirtingerCLM ((cN n)⁻¹ * aV ζ) (μ₁N n ζ * ((cN n)⁻¹ * aV ζ)) := by
        congr 1 <;> ring
      rwa [hclm] at hcomp
    · change (cN n)⁻¹ * realMoebiusConj s (s'N n) (gN n) 0 = 0
      have h0_ne : (0 : ℂ) ≠ ((s : ℂ)⁻¹) := (inv_ne_zero hs_ne0).symm
      have hmob0 : mob (-s) 0 = -(s : ℂ) := by simp [mob_neg]
      have hgn0 : gN n (-(s : ℂ)) = -(s'N n : ℂ) := by rw [hgN_odd n, hgNs n]
      have hmob_s' : mob (s'N n) (-(s'N n : ℂ)) = 0 := by simp [mob]
      simp [realMoebiusConj, h0_ne, hmob0, hgn0, hmob_s']
  obtain ⟨Φ₁, hΦ₁, _⟩ := ahlforsBersMorrey_measurableRiemann_exists_proof hμ₁_bel
  have hw₁_eq : ∀ z, w₁ z = planarRestriction Φ₁ z :=
    identify_limit_eq_planarRestriction hk hμ₁_bel hμ₁N_bel hμ₁N_ae hw₁N_c1
      w₁.continuous w₁.symm.continuous hw₁_lim hw₁_inv_lim hΦ₁
  refine ⟨μ₁, Φ₁, hμ₁_sym, hΦ₁, ?_⟩
  rw [← hw₁_eq (landenUp r : ℂ)]
  change ‖c⁻¹ * realMoebiusConj s s' g (landenUp r : ℂ)‖ =
    landenUp ‖planarRestriction Φ (r : ℂ)‖
  rw [norm_mul, norm_inv, hv_norm1, inv_one, one_mul]
  have hlu_lt : landenUp r < 1 := (landenUp_iter_mem_Ioo hr 1).2
  have hlu_ne : (landenUp r : ℂ) ≠ ((s : ℂ)⁻¹) := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.inv_re, Complex.normSq_ofReal] at hre
    have h1 : 1 < s⁻¹ := one_lt_inv_iff₀.2 hs
    have h2 : s / (s * s) = s⁻¹ := by field_simp [hs.1.ne']
    linarith
  have hmob_lu : mob (-s) (landenUp r : ℂ) = (s : ℂ) := by
    rw [mob_neg]
    have hden_r : (1 : ℝ) + r ≠ 0 := by linarith [hr.1]
    have hden_c : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast hden_r
    have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hr.2).ne'
    have hlu_def : (landenUp r : ℂ) = 2 * (s : ℂ) / (1 + (r : ℂ)) := by
      rw [landenUp_def]; simp only [s]; push_cast; rfl
    rw [hlu_def]
    have hsq_c : (s : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast hs_sq
    have h1s : (1 : ℂ) - (s : ℂ) * (2 * (s : ℂ) / (1 + (r : ℂ))) =
        (1 - (r : ℂ)) / (1 + (r : ℂ)) := by
      field_simp [hden_c]; linear_combination -2 * hsq_c
    rw [h1s]; field_simp [hden_c, h1r]; ring
  simp only [realMoebiusConj, hlu_ne, ↓reduceIte, hmob_lu, hgs]
  have hmob_s' : mob s' (s' : ℂ) = (landenUp (s' ^ 2) : ℂ) := by
    have hsq_r : Real.sqrt (s' ^ 2) = s' := Real.sqrt_sq hs'.1.le
    rw [mob, landenUp_def, hsq_r]; push_cast; ring
  have hs'2 : s' ^ 2 = ‖planarRestriction Φ (r : ℂ)‖ := by
    have h1 : ‖(planarRestriction ΦHat (s : ℂ)) ^ 2‖ =
        ‖planarRestriction Φ ((s : ℂ) ^ 2)‖ := congrArg norm (hΦHat_sq (s : ℂ))
    rw [norm_pow] at h1
    have hsc : (s : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast hs_sq
    simpa [s', feHat, hsc] using h1
  rw [hmob_s', hs'2, Complex.norm_real, Real.norm_of_nonneg]
  rw [landenUp_def]; positivity

end PaperLib.Complex
