module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormBounds
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.FeynmanKac
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.HeatFlow
import Mathlib.Probability.Independence.Integration

/-!
# Block Decomposition and Single-Block Asymptotics for KPZ Renormalization

This module develops the block decomposition of the centered renormalized exponent
`kpzBlock`, complex multi-block expectation factorization, single-block Taylor asymptotics,
torus-wraparound/boundary stripping, and sub-Gaussian gap-sum bounds used in `RenormFactor`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace ProbabilityTheory.KpzColeHopf

section ComplexBlocksAndTaylor

/-- Shift invariance of `gluedWienerPath` for complex-valued measurable path functionals. -/
public theorem integral_gluedWienerPath_shift_complex (t₀ : ℝ≥0) {F : C(ℝ≥0, ℝ) → ℂ}
    (hF : Measurable F) :
    ∫ om, F (shiftPath t₀ (gluedWienerPath om)) ∂stdWienerInfinitePi =
      ∫ om, F (gluedWienerPath om) ∂stdWienerInfinitePi := by
  have hm1 : Measurable fun om ↦ shiftPath t₀ (gluedWienerPath om) :=
    (measurable_shiftPath t₀).comp measurable_gluedWienerPath
  rw [← integral_map hm1.aemeasurable hF.aestronglyMeasurable, map_shiftPath_gluedWienerPath t₀,
    integral_map measurable_gluedWienerPath.aemeasurable hF.aestronglyMeasurable]

/-- Complex-valued multi-block expectation factorization over disjoint Brownian increment blocks
$[a_j, b_j]$. -/
public theorem integral_prod_disjoint_blocks_complex :
    ∀ {k : ℕ} {a b : Fin k → ℝ≥0}, (∀ j, a j ≤ b j) →
      (∀ i j : Fin k, i < j → b i ≤ a j) →
      ∀ {F : Fin k → C(ℝ≥0, ℝ) → ℂ}, (∀ j, Measurable (F j)) →
      ∫ om, (∏ j : Fin k,
          F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om))))
          ∂stdWienerInfinitePi =
        ∏ j : Fin k, ∫ om, F j (truncPath (b j - a j) (gluedWienerPath om))
          ∂stdWienerInfinitePi
  | 0, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, probReal_univ, one_smul]
  | k + 1, a, b, hab, hsep, F, hF_meas => by
      have hih := integral_prod_disjoint_blocks_complex
        (a := fun j : Fin k ↦ a j.castSucc) (b := fun j : Fin k ↦ b j.castSucc)
        (fun j ↦ hab j.castSucc) (fun i j hij ↦ hsep _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (F := fun j : Fin k ↦ F j.castSucc) (fun j ↦ hF_meas j.castSucc)
      let gPast : C(ℝ≥0, ℝ) → ℂ := fun γ ↦
        ∏ j : Fin k, F j.castSucc (truncPath (b j.castSucc - a j.castSucc)
          (shiftPath (a j.castSucc) γ))
      have hgPast_m : Measurable gPast :=
        Finset.measurable_prod _ fun j _ ↦
          (hF_meas j.castSucc).comp ((measurable_truncPath _).comp (measurable_shiftPath _))
      let gFut : C(ℝ≥0, ℝ) → ℂ := fun γ ↦
        F (Fin.last k) (truncPath (b (Fin.last k) - a (Fin.last k)) γ)
      have hgFut_m : Measurable gFut := (hF_meas (Fin.last k)).comp (measurable_truncPath _)
      have hind : IndepFun (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om)))
          (fun om ↦ gFut (shiftPath (a (Fin.last k)) (gluedWienerPath om)))
          stdWienerInfinitePi :=
        ((indepFun_shiftPath_truncPath (a (Fin.last k))).symm).comp hgPast_m hgFut_m
      have heq_past : (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om))) =
          fun om ↦ ∏ j : Fin k, F j.castSucc
            (truncPath (b j.castSucc - a j.castSucc)
              (shiftPath (a j.castSucc) (gluedWienerPath om))) := funext fun om ↦
        Finset.prod_congr rfl fun j _ ↦ congrArg (F j.castSucc)
          (truncPath_shiftPath_truncPath (hab j.castSucc)
            (hsep j.castSucc (Fin.last k) j.castSucc_lt_last) (gluedWienerPath om))
      have hprod_eq : (fun om ↦ ∏ j : Fin (k + 1),
            F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om)))) =
          fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om)) *
            gFut (shiftPath (a (Fin.last k)) (gluedWienerPath om)) := funext fun om ↦ by
        rw [Fin.prod_univ_castSucc, congr_fun heq_past om]
      have hma : AEStronglyMeasurable
          (fun om ↦ gPast (truncPath (a (Fin.last k)) (gluedWienerPath om)))
          stdWienerInfinitePi :=
        (hgPast_m.comp ((measurable_truncPath _).comp measurable_gluedWienerPath))
          |>.aestronglyMeasurable
      have hmb : AEStronglyMeasurable
          (fun om ↦ gFut (shiftPath (a (Fin.last k)) (gluedWienerPath om)))
          stdWienerInfinitePi :=
        (hgFut_m.comp ((measurable_shiftPath _).comp measurable_gluedWienerPath))
          |>.aestronglyMeasurable
      rw [hprod_eq, hind.integral_fun_mul_eq_mul_integral hma hmb,
        heq_past, hih, integral_gluedWienerPath_shift_complex (a (Fin.last k)) hgFut_m,
        Fin.prod_univ_castSucc]

private lemma nonneg_of_deriv_nonneg_Ici {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Ici (0 : ℝ), ∃ d, HasDerivAt f d t ∧ 0 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hdiff : ∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ f t := fun t ht ↦
    let ⟨_, h, _⟩ := hd t ht; h.differentiableAt
  have hcont : ContinuousOn f (Ici (0 : ℝ)) := fun t ht ↦
    (hdiff t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ interior (Ici (0 : ℝ)), 0 ≤ deriv f t := fun t ht ↦ by
    obtain ⟨d, h, hd0⟩ := hd t (interior_subset ht)
    rwa [h.deriv]
  have hmono : MonotoneOn f (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableWithinAt) hder
  rw [← hf0]
  exact hmono self_mem_Ici hx hx

private lemma abs_cos_sub_one_add_half_sq_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) ∧
      Real.cos t - (1 - t ^ 2 / 2) ≤ t ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · obtain ⟨h1, h2⟩ := h x hx
      rw [abs_of_nonneg h1]; exact h2
    · obtain ⟨h1, h2⟩ := h (-x) (neg_nonneg.mpr hx)
      rw [Real.cos_neg, neg_sq] at h1 h2
      have h4 : (-x) ^ 4 = x ^ 4 := by ring
      rw [h4] at h2
      rw [abs_of_nonneg h1]; exact h2
  intro t ht
  have hf1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := fun u hu ↦
    nonneg_of_deriv_nonneg_Ici (f := fun v ↦ v - Real.sin v) (by simp)
      (fun s _ ↦ ⟨1 - Real.cos s, (hasDerivAt_id s).sub (Real.hasDerivAt_sin s),
        by linarith [Real.cos_le_one s]⟩) hu
  have hf2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - 1 + u ^ 2 / 2 := fun u hu ↦
    nonneg_of_deriv_nonneg_Ici (f := fun v ↦ Real.cos v - 1 + v ^ 2 / 2) (by simp)
      (fun s hs ↦ ⟨-Real.sin s + s, by
        have h1 := ((Real.hasDerivAt_cos s).sub_const 1).add ((hasDerivAt_pow 2 s).div_const 2)
        have h2 : (-Real.sin s + (2 : ℕ) * s ^ (2 - 1) / 2) = -Real.sin s + s := by norm_num
        rw [h2] at h1; exact h1, by linarith [hf1 s hs]⟩) hu
  have hf3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - u + Real.sin u := fun u hu ↦
    nonneg_of_deriv_nonneg_Ici (f := fun v ↦ v ^ 3 / 6 - v + Real.sin v) (by simp)
      (fun s hs ↦ ⟨s ^ 2 / 2 - 1 + Real.cos s, by
        have h1 := (((hasDerivAt_pow 3 s).div_const 6).sub (hasDerivAt_id s)).add
          (Real.hasDerivAt_sin s)
        have h2 : ((3 : ℕ) * s ^ (3 - 1) / 6 - 1 + Real.cos s) = s ^ 2 / 2 - 1 + Real.cos s := by
          norm_num; ring
        rw [h2] at h1; exact h1, by linarith [hf2 s hs]⟩) hu
  have hf4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u := fun u hu ↦
    nonneg_of_deriv_nonneg_Ici (f := fun v ↦ 1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v) (by simp)
      (fun s hs ↦ ⟨-s + s ^ 3 / 6 + Real.sin s, by
        have h1 := ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s))
        have h2 : (0 - (2 : ℕ) * s ^ (2 - 1) / 2 + (4 : ℕ) * s ^ (4 - 1) / 24 - -Real.sin s) =
            -s + s ^ 3 / 6 + Real.sin s := by norm_num; ring
        rw [h2] at h1; exact h1, by linarith [hf3 s hs]⟩) hu
  exact ⟨by linarith [hf2 t ht], by linarith [hf4 t ht]⟩

private lemma abs_exp_sub_quad_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hx1 : x ≤ 1 := (le_abs_self x).trans hx
  have hf1_neg : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.exp (-u) - (1 - u) := fun u hu ↦
    nonneg_of_deriv_nonneg_Ici (f := fun v ↦ Real.exp (-v) - (1 - v)) (by simp)
      (fun s hs ↦ ⟨1 - Real.exp (-s), by
        have h1 := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).sub
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
        have h2 : Real.exp (-s) * (-1) - (0 - 1) = 1 - Real.exp (-s) := by ring
        rw [h2] at h1; exact h1, by
          have : Real.exp (-s) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [hs.out])
          simpa using sub_nonneg.mpr this⟩) hu
  have hf2_neg : ∀ u : ℝ, 0 ≤ u → 0 ≤ (1 - u + u ^ 2 / 2) - Real.exp (-u) := fun u hu ↦
    nonneg_of_deriv_nonneg_Ici (f := fun v ↦ (1 - v + v ^ 2 / 2) - Real.exp (-v)) (by simp)
      (fun s hs ↦ ⟨Real.exp (-s) - (1 - s), by
        have h1 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub
          ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))
        have h2 : (0 - 1 + (2 : ℕ) * s ^ (2 - 1) / 2 - Real.exp (-s) * (-1)) =
            Real.exp (-s) - (1 - s) := by norm_num; ring
        rw [h2] at h1; exact h1, hf1_neg s hs⟩) hu
  have hf3_neg : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) := fun u hu ↦
    nonneg_of_deriv_nonneg_Ici (f := fun v ↦ Real.exp (-v) - (1 - v + v ^ 2 / 2 - v ^ 3 / 6))
      (by simp) (fun s hs ↦ ⟨(1 - s + s ^ 2 / 2) - Real.exp (-s), by
        have h1 := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).sub
          ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6))
        have h2 : Real.exp (-s) * (-1) -
            (0 - 1 + (2 : ℕ) * s ^ (2 - 1) / 2 - (3 : ℕ) * s ^ (3 - 1) / 6) =
            (1 - s + s ^ 2 / 2) - Real.exp (-s) := by norm_num; ring
        rw [h2] at h1; exact h1, hf2_neg s hs⟩) hu
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    have hlow : 0 ≤ Real.exp x - (1 + x + x ^ 2 / 2) :=
      nonneg_of_deriv_nonneg_Ici (f := fun v ↦ Real.exp v - (1 + v + v ^ 2 / 2)) (by simp)
        (fun s _ ↦ ⟨Real.exp s - (1 + s), by
          have h1 := (Real.hasDerivAt_exp s).sub
            (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
              ((hasDerivAt_pow 2 s).div_const 2))
          have h2 : Real.exp s - (0 + 1 + (2 : ℕ) * s ^ (2 - 1) / 2) =
              Real.exp s - (1 + s) := by norm_num
          rw [h2] at h1; exact h1, by linarith [Real.add_one_le_exp s]⟩) h0
    have he1 : Real.exp 1 ≤ 3 := by
      have h13 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by linarith [hf3_neg 1 zero_le_one]
      have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hdiff_Icc : ∀ {f : ℝ → ℝ}, f 0 = 0 →
        (∀ s ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivAt f d s ∧ 0 ≤ d) →
        ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u := fun {f} hf0 hd u hu ↦ by
      have hmono : MonotoneOn f (Icc (0 : ℝ) 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun s hs ↦ let ⟨_, h, _⟩ := hd s hs; h.continuousAt.continuousWithinAt)
          (fun s hs ↦ let ⟨_, h, _⟩ := hd s (interior_subset hs)
            h.differentiableAt.differentiableWithinAt)
          (fun s hs ↦ let ⟨d, h, hd0⟩ := hd s (interior_subset hs); by rwa [h.deriv])
      rw [← hf0]
      exact hmono ⟨le_rfl, zero_le_one⟩ hu hu.1
    have hh2 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + 6 * u - Real.exp u :=
      hdiff_Icc (f := fun v ↦ 1 + 6 * v - Real.exp v) (by simp) fun s hs ↦ ⟨6 - Real.exp s, by
        have h1 := ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul 6)).sub
          (Real.hasDerivAt_exp s)
        have h2 : 0 + 6 * 1 - Real.exp s = 6 - Real.exp s := by ring
        rw [h2] at h1; exact h1, by linarith [Real.exp_le_exp.mpr hs.2, he1]⟩
    have hh1 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + u + 3 * u ^ 2 - Real.exp u :=
      hdiff_Icc (f := fun v ↦ 1 + v + 3 * v ^ 2 - Real.exp v) (by simp) fun s hs ↦
        ⟨1 + 6 * s - Real.exp s, by
          have h1 := (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).const_mul 3)).sub (Real.hasDerivAt_exp s)
          have h2 : 0 + 1 + 3 * ((2 : ℕ) * s ^ (2 - 1)) - Real.exp s =
              1 + 6 * s - Real.exp s := by norm_num; ring
          rw [h2] at h1; exact h1, hh2 s hs⟩
    have hh0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 - Real.exp u :=
      hdiff_Icc (f := fun v ↦ 1 + v + v ^ 2 / 2 + v ^ 3 - Real.exp v) (by simp) fun s hs ↦
        ⟨1 + s + 3 * s ^ 2 - Real.exp s, by
          have h1 := ((((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).add (hasDerivAt_pow 3 s)).sub
            (Real.hasDerivAt_exp s)
          have h2 : 0 + 1 + (2 : ℕ) * s ^ (2 - 1) / 2 + (3 : ℕ) * s ^ (3 - 1) - Real.exp s =
              1 + s + 3 * s ^ 2 - Real.exp s := by norm_num
          rw [h2] at h1; exact h1, hh1 s hs⟩
    rw [abs_of_nonneg hlow]
    linarith [hh0 x ⟨h0, hx1⟩]
  · let y := -x
    have hy0 : 0 ≤ y := neg_nonneg.mpr h0
    have hxy : x = -y := by dsimp only [y]; ring
    have h1 := hf2_neg y hy0
    have h2 := hf3_neg y hy0
    have habs : |x| = y := by rw [abs_of_nonpos h0]
    rw [habs, hxy]
    have hsq : (-y) ^ 2 = y ^ 2 := neg_sq y
    rw [hsq]
    exact abs_le.mpr ⟨by nlinarith [pow_nonneg hy0 3], by linarith⟩

/-- Quadratic error bound for $\log(1 + u)$ on $|u| \le 1/2$. -/
public theorem abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  have hu_lo : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have hu_pos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) - u ≤ u ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hu_pos
    nlinarith [sq_nonneg u]
  have hlo : -(u ^ 2) ≤ Real.log (1 + u) - u := by
    let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2
    have hg0 : g 0 = 0 := by simp [g]
    have hgd : ∀ t, -(1 / 2 : ℝ) ≤ t → HasDerivAt g (t * (2 * t + 1) / (1 + t)) t := fun t ht ↦ by
      have htpos : 0 < 1 + t := by linarith
      have h1 := (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log htpos.ne').sub
        (hasDerivAt_id t) |>.add (hasDerivAt_pow 2 t)
      dsimp only [Pi.add_apply, Pi.sub_apply, id_eq] at h1
      have h2 : (0 + 1) / (1 + t) - 1 + (2 : ℕ) * t ^ (2 - 1) = t * (2 * t + 1) / (1 + t) := by
        norm_num; field_simp [htpos.ne']; ring
      rw [h2] at h1; exact h1
    rcases le_total 0 u with h0 | h0
    · have hge : 0 ≤ g u := nonneg_of_deriv_nonneg_Ici hg0 (fun s hs ↦
        ⟨s * (2 * s + 1) / (1 + s), hgd s (by linarith [hs.out]),
          div_nonneg (mul_nonneg hs (by linarith [hs.out])) (by linarith [hs.out])⟩) h0
      dsimp only [g] at hge; linarith
    · have hge : 0 ≤ g u := by
        have hanti : AntitoneOn g (Icc (-(1 / 2 : ℝ)) 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun s hs ↦ (hgd s hs.1).continuousAt.continuousWithinAt)
            (fun s hs ↦ (hgd s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ by
              have hmem := interior_subset hs
              rw [(hgd s hmem.1).deriv]
              exact div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg hmem.2 (by linarith [hmem.1]))
                (by linarith [hmem.1]))
        rw [← hg0]
        exact hanti ⟨hu_lo, h0⟩ ⟨by norm_num, le_rfl⟩ h0
      dsimp only [g] at hge; linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Second moment of a Brownian increment on `stdWienerInfinitePi`. -/
public theorem integral_gluedWienerProcess_sub_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun om ↦ (gluedWienerProcess t.toNNReal om - gluedWienerProcess s.toNNReal om) ^ 2)
      stdWienerInfinitePi ∧
    ∫ om, (gluedWienerProcess t.toNNReal om - gluedWienerProcess s.toNNReal om) ^ 2
        ∂stdWienerInfinitePi = t - s := by
  have hlaw : HasLaw (fun om ↦ gluedWienerProcess t.toNNReal om - gluedWienerProcess s.toNNReal om)
      (gaussianReal 0 (t.toNNReal - s.toNNReal)) stdWienerInfinitePi :=
    hasLaw_sub_gluedWienerProcess (Real.toNNReal_le_toNNReal hst)
  have hmeas : Measurable fun om ↦
      gluedWienerProcess t.toNNReal om - gluedWienerProcess s.toNNReal om :=
    (measurable_gluedWienerProcess t.toNNReal).sub (measurable_gluedWienerProcess s.toNNReal)
  have hint_g : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 (t.toNNReal - s.toNNReal)) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint : Integrable (fun om ↦
      (gluedWienerProcess t.toNNReal om - gluedWienerProcess s.toNNReal om) ^ 2)
      stdWienerInfinitePi := by
    have hmap : Integrable (fun y : ℝ ↦ y ^ 2)
        (stdWienerInfinitePi.map fun om ↦
          gluedWienerProcess t.toNNReal om - gluedWienerProcess s.toNNReal om) := by
      rwa [hlaw.map_eq]
    exact (integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
      hmeas.aemeasurable).mp hmap
  refine ⟨hint, ?_⟩
  have heq : ∫ om, (gluedWienerProcess t.toNNReal om - gluedWienerProcess s.toNNReal om) ^ 2
        ∂stdWienerInfinitePi =
      ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 (t.toNNReal - s.toNNReal) := by
    rw [← hlaw.map_eq, integral_map hmeas.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable]
  rw [heq]
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := t.toNNReal - s.toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  have hvar' : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 (t.toNNReal - s.toNNReal) =
      ((t.toNNReal - s.toNNReal : ℝ≥0) : ℝ) := by
    simpa only [sub_zero] using hvar
  rw [hvar', NNReal.coe_sub (Real.toNNReal_le_toNNReal hst),
    Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs]

end ComplexBlocksAndTaylor

section BlockVarianceAndMoments

/-- Centered integrated $Z$-functional on a block of length $M$:
$U_M(\gamma) = \int_0^M (Z_s(\gamma) - c_0(\rho))\,\mathrm{d}s$. -/
public noncomputable def kpzBlock (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (M : ℝ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  ∫ s in Ioc (0 : ℝ) M, (kpzZ ρ s γ - kpzC0 ρ)

/-- Definitional unfolding lemma for `kpzBlock`. -/
@[simp] public theorem kpzBlock_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (M : ℝ) (γ : C(ℝ≥0, ℝ)) :
    kpzBlock ρ M γ = ∫ s in Ioc (0 : ℝ) M, (kpzZ ρ s γ - kpzC0 ρ) := by
  rfl

/-- Evenness of `kpzBlock` under path reflection for spatially-even mollifiers. -/
public theorem kpzBlock_negPath {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ)
    (M : ℝ) (γ : C(ℝ≥0, ℝ)) :
    kpzBlock ρ M (negPath γ) = kpzBlock ρ M γ := by
  dsimp only [kpzBlock]
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [kpzZ_negPath hρ]

/-- Truncation locality of `kpzBlock`: $U_M(\gamma)$ depends only on $\gamma|_{[0, M + R_0]}$. -/
public theorem kpzBlock_trunc {ρ : ℝ × (Fin 1 → ℝ) → ℝ} {R₀ M : ℝ} (hR₀ : 0 ≤ R₀) (_hM : 0 ≤ M)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0) (γ : C(ℝ≥0, ℝ)) :
    kpzBlock ρ M (truncPath (M + R₀).toNNReal γ) = kpzBlock ρ M γ := by
  dsimp only [kpzBlock]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  congr 1
  rw [kpzZ_eq_Ioc hR₀ hsupp s, kpzZ_eq_Ioc hR₀ hsupp s]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  simp only [truncPath_apply]
  rw [min_eq_left (Real.toNNReal_le_toNNReal (by linarith [hs.2, hτ.2])),
    min_eq_left (Real.toNNReal_le_toNNReal (by linarith [hs.2]))]

/-- Continuity of `kpzBlock ρ M` on path space $C(\mathbb{R}_{\ge 0}, \mathbb{R})$. -/
public theorem kpzBlock_continuous {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    (M : ℝ) : Continuous (kpzBlock ρ M) := by
  obtain ⟨R₀, M_K, hR₀, _, hsupp, hbd, _⟩ := exists_mollCov_support_bound hρ
  change Continuous fun γ ↦ ∫ s in Ioc (0 : ℝ) M, (kpzZ ρ s γ - kpzC0 ρ)
  exact continuous_of_dominated (bound := fun _ ↦ R₀ * M_K + |kpzC0 ρ|)
    (fun γ ↦ ((continuous_kpzZ_time hρ γ).sub continuous_const).aestronglyMeasurable)
    (fun γ ↦ .of_forall fun s ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_kpzZ_le hρ (by linarith)
        (fun τ y h ↦ (hsupp τ y (Or.inl h)).2) hbd s γ) le_rfl))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (.of_forall fun s ↦ (kpzZ_continuous hρ s).sub continuous_const)

/-- Additivity of `kpzBlock` under interval splitting and `shiftPath`. -/
public theorem kpzBlock_add {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (γ : C(ℝ≥0, ℝ)) :
    kpzBlock ρ (a + b) γ = kpzBlock ρ a γ + kpzBlock ρ b (shiftPath a.toNNReal γ) := by
  dsimp only [kpzBlock]
  have hcont : Continuous fun s : ℝ ↦ kpzZ ρ s γ - kpzC0 ρ :=
    (continuous_kpzZ_time hρ γ).sub continuous_const
  have hunion : Ioc (0 : ℝ) (a + b) = Ioc 0 a ∪ Ioc a (a + b) :=
    (Ioc_union_Ioc_eq_Ioc ha (by linarith)).symm
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hcont.integrableOn_Ioc hcont.integrableOn_Ioc]
  congr 1
  rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + b),
    ← intervalIntegral.integral_of_le hb]
  have hshift := intervalIntegral.integral_comp_add_left (fun s ↦ kpzZ ρ s γ - kpzC0 ρ) a
    (a := (0 : ℝ)) (b := b)
  rw [add_zero] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hb] at hu
  congr 1
  rw [kpzZ_shift (add_nonneg ha hu.1), kpzZ_shift hu.1]
  congr 1; ext t; simp only [shiftPath_apply]
  rw [Real.toNNReal_add ha hu.1, add_assoc]; ring

/-- Decomposition of `kpzBlock ρ S γ` into $N$ main blocks of length $M$, $N$ gap blocks of
length $R_0$, and a tail block of length $S - N (M + R_0)$. -/
public theorem kpzBlock_split_blocks {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {M R₀ S : ℝ} (hM : 0 ≤ M) (hR₀ : 0 ≤ R₀) (N : ℕ) (hNL : (N : ℝ) * (M + R₀) ≤ S)
    (γ : C(ℝ≥0, ℝ)) :
    let L : ℝ := M + R₀
    kpzBlock ρ S γ =
      (∑ j : Fin N, kpzBlock ρ M (shiftPath ((j : ℝ) * L).toNNReal γ)) +
      (∑ j : Fin N, kpzBlock ρ R₀ (shiftPath ((j : ℝ) * L + M).toNNReal γ)) +
      kpzBlock ρ (S - (N : ℝ) * L) (shiftPath ((N : ℝ) * L).toNNReal γ) := by
  intro L
  have hL : 0 ≤ L := add_nonneg hM hR₀
  have hstep : ∀ k : ℕ, kpzBlock ρ ((k : ℝ) * L) γ =
      (∑ j : Fin k, kpzBlock ρ M (shiftPath ((j : ℝ) * L).toNNReal γ)) +
      (∑ j : Fin k, kpzBlock ρ R₀ (shiftPath ((j : ℝ) * L + M).toNNReal γ)) := by
    intro k
    induction k with
    | zero => simp [kpzBlock]
    | succ k ih =>
        have hkL : 0 ≤ (k : ℝ) * L := mul_nonneg (Nat.cast_nonneg k) hL
        have hcast : ((k + 1 : ℕ) : ℝ) * L = (k : ℝ) * L + (M + R₀) := by
          push_cast; dsimp only [L]; ring
        rw [hcast, kpzBlock_add hρ hkL hL, ih, kpzBlock_add hρ hM hR₀,
          Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hsh : shiftPath M.toNNReal (shiftPath ((k : ℝ) * L).toNNReal γ) =
            shiftPath ((k : ℝ) * L + M).toNNReal γ := by
          ext t; simp only [shiftPath_apply]
          rw [Real.toNNReal_add hkL hM, add_assoc]; ring
        rw [hsh]; ring
  have hS_eq : S = (N : ℝ) * L + (S - (N : ℝ) * L) := by ring
  rw [hS_eq, kpzBlock_add hρ (mul_nonneg (Nat.cast_nonneg N) hL) (sub_nonneg.mpr hNL),
    hstep N, add_sub_cancel_left]

private lemma abs_kpzC0_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ M_K : ℝ} (hR₀ : 0 ≤ R₀) (_hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) :
    |kpzC0 ρ| ≤ R₀ * M_K := by
  rw [kpzC0_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ om, ‖kpzZ ρ 0 (gluedWienerPath om)‖ ∂stdWienerInfinitePi
      ≤ ∫ _ : ℕ → C(unitInterval, ℝ), R₀ * M_K ∂stdWienerInfinitePi :=
        integral_mono
          (Integrable.of_bound
            ((kpzZ_continuous hρ 0).measurable.comp
              measurable_gluedWienerPath).norm.aestronglyMeasurable
            (R₀ * M_K) (.of_forall fun om ↦ by
              rw [norm_norm, Real.norm_eq_abs]
              exact abs_kpzZ_le hρ hR₀ hsupp hbd 0 _))
          (integrable_const _)
          fun om ↦ (Real.norm_eq_abs _).trans_le (abs_kpzZ_le hρ hR₀ hsupp hbd 0 _)
    _ = R₀ * M_K := by rw [integral_const, probReal_univ, one_smul]

/-- Deterministic bound $|U_M(\gamma)| \le 2 R_0 M_K M$. -/
public theorem abs_kpzBlock_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {R₀ M_K : ℝ} (hR₀ : 0 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {M : ℝ} (hM0 : 0 ≤ M) (γ : C(ℝ≥0, ℝ)) :
    |kpzBlock ρ M γ| ≤ 2 * R₀ * M_K * M := by
  have hc0 := abs_kpzC0_le hρ hR₀ hM hsupp hbd
  dsimp only [kpzBlock]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ s in Ioc (0 : ℝ) M, ‖kpzZ ρ s γ - kpzC0 ρ‖
      ≤ ∫ _ in Ioc (0 : ℝ) M, 2 * R₀ * M_K := setIntegral_mono_on
          (((continuous_kpzZ_time hρ γ).sub continuous_const).norm.integrableOn_Ioc)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ ↦ by
            rw [Real.norm_eq_abs]
            have hz := abs_kpzZ_le hρ hR₀ hsupp hbd s γ
            linarith [abs_sub (kpzZ ρ s γ) (kpzC0 ρ)]
    _ = 2 * R₀ * M_K * M := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hM0]; ring

/-- Mean-zero property of `kpzBlock`: $\mathbb{E}[U_M(B)] = 0$. -/
public theorem integral_kpzBlock_eq_zero {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsParabolicMollifier 1 ρ)
    {M : ℝ} (_hM0 : 0 ≤ M) :
    ∫ om, kpzBlock ρ M (gluedWienerPath om) ∂stdWienerInfinitePi = 0 := by
  obtain ⟨R₀, M_K, hR₀, hM, hsupp, hbd, _⟩ := exists_mollCov_support_bound hρ
  have hsupp_t : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0 :=
    fun τ y h ↦ (hsupp τ y (Or.inl h)).2
  have hc0 := abs_kpzC0_le hρ (by linarith) hM hsupp_t hbd
  let F : (ℕ → C(unitInterval, ℝ)) × ℝ → ℝ := fun p ↦ kpzZ ρ p.2 (gluedWienerPath p.1) - kpzC0 ρ
  have hF_m : Measurable F := by
    have hjoint : Continuous fun q : C(ℝ≥0, ℝ) × ℝ ↦ kpzZ ρ q.2 q.1 := by
      have heq : (fun q : C(ℝ≥0, ℝ) × ℝ ↦ kpzZ ρ q.2 q.1) =
          fun q ↦ ∫ τ in Ioc (0 : ℝ) R₀,
            mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (q.1 (q.2 + τ).toNNReal - q.1 q.2.toNNReal)) :=
        funext fun q ↦ kpzZ_eq_Ioc (by linarith) hsupp_t q.2 q.1
      rw [heq]
      exact continuous_of_dominated (bound := fun _ ↦ M_K)
        (fun q ↦ ((mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
          continuous_const.mul ((q.1.continuous.comp (continuous_real_toNNReal.comp
            (continuous_const.add continuous_id))).sub continuous_const)))).aestronglyMeasurable)
        (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hbd _))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (.of_forall fun τ ↦ (mollCov_continuous hρ).comp (continuous_const.prodMk
          (continuous_pi fun _ ↦ continuous_const.mul
            ((continuous_eval.comp (continuous_fst.prodMk
              (continuous_real_toNNReal.comp (continuous_snd.add continuous_const)))).sub
              (continuous_eval.comp (continuous_fst.prodMk
                (continuous_real_toNNReal.comp continuous_snd)))))))
    exact (hjoint.measurable.comp (measurable_gluedWienerPath.prodMap measurable_id)).sub
      measurable_const
  have hF_int : Integrable F (stdWienerInfinitePi.prod (volume.restrict (Ioc (0 : ℝ) M))) :=
    Integrable.of_bound hF_m.aestronglyMeasurable (2 * R₀ * M_K) (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]
      have hz := abs_kpzZ_le hρ (by linarith) hsupp_t hbd p.2 (gluedWienerPath p.1)
      linarith [abs_sub (kpzZ ρ p.2 (gluedWienerPath p.1)) (kpzC0 ρ)])
  change ∫ om, (∫ s in Ioc (0 : ℝ) M, F (om, s)) ∂stdWienerInfinitePi = 0
  rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  dsimp only [F]
  have hint_z : Integrable (fun om ↦ kpzZ ρ s (gluedWienerPath om)) stdWienerInfinitePi :=
    Integrable.of_bound
      ((kpzZ_continuous hρ s).measurable.comp measurable_gluedWienerPath).aestronglyMeasurable
      (R₀ * M_K) (.of_forall fun om ↦ (Real.norm_eq_abs _).trans_le
        (abs_kpzZ_le hρ (by linarith) hsupp_t hbd s _))
  rw [integral_sub hint_z (integrable_const _), integral_kpzZ_shift_eq_c0 hρ hs.1.le,
    integral_const, probReal_univ, one_smul, sub_self]

private lemma integral_abs_kpzBlock_pow_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {M : ℝ} (hM_pos : 0 < M) (n : ℕ) :
    Integrable (fun om ↦ |kpzBlock ρ M (gluedWienerPath om)| ^ n) stdWienerInfinitePi ∧
    ∫ om, |kpzBlock ρ M (gluedWienerPath om)| ^ n ∂stdWienerInfinitePi ≤
      (Nat.factorial n : ℝ) * (2 * Real.exp (8 * R₀ ^ 3 * M_K ^ 2)) * (Real.sqrt M) ^ n := by
  let lam : ℝ := (Real.sqrt M)⁻¹
  have hlam_pos : 0 < lam := by positivity
  obtain ⟨hip, hbp⟩ := integral_exp_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hM_pos.le lam
  obtain ⟨hin, hbn⟩ := integral_exp_kpzZ_sub_c0_le hρ hR₀ hM hsupp hbd hM_pos.le (-lam)
  change Integrable (fun om ↦ Real.exp (lam * kpzBlock ρ M (gluedWienerPath om)))
    stdWienerInfinitePi at hip
  change Integrable (fun om ↦ Real.exp ((-lam) * kpzBlock ρ M (gluedWienerPath om)))
    stdWienerInfinitePi at hin
  change ∫ om, Real.exp (lam * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi ≤ _ at hbp
  change ∫ om, Real.exp ((-lam) * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi ≤ _ at hbn
  have hmeas : Measurable fun om ↦ kpzBlock ρ M (gluedWienerPath om) :=
    (kpzBlock_continuous hρ M).measurable.comp measurable_gluedWienerPath
  have hdom : ∀ om, Real.exp (lam * |kpzBlock ρ M (gluedWienerPath om)|) ≤
      Real.exp (lam * kpzBlock ρ M (gluedWienerPath om)) +
        Real.exp ((-lam) * kpzBlock ρ M (gluedWienerPath om)) := fun om ↦ by
    rcases le_total 0 (kpzBlock ρ M (gluedWienerPath om)) with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-lam) * kpzBlock ρ M (gluedWienerPath om))]
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (lam * kpzBlock ρ M (gluedWienerPath om))]
  have hi_abs : Integrable (fun om ↦ Real.exp (lam * |kpzBlock ρ M (gluedWienerPath om)|))
      stdWienerInfinitePi :=
    (hip.add hin).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp hmeas))).aestronglyMeasurable
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom om)
  have hlam2M : lam ^ 2 * M = 1 := by
    dsimp only [lam]; rw [inv_pow, Real.sq_sqrt hM_pos.le, inv_mul_cancel₀ hM_pos.ne']
  have hbd_abs : ∫ om, Real.exp (lam * |kpzBlock ρ M (gluedWienerPath om)|)
      ∂stdWienerInfinitePi ≤ 2 * Real.exp (8 * R₀ ^ 3 * M_K ^ 2) := by
    have hint_sum : Integrable (fun om ↦ Real.exp (lam * kpzBlock ρ M (gluedWienerPath om)) +
        Real.exp ((-lam) * kpzBlock ρ M (gluedWienerPath om))) stdWienerInfinitePi := hip.add hin
    refine (integral_mono hi_abs hint_sum hdom).trans ?_
    rw [integral_add hip hin]
    rw [neg_sq] at hbn
    have hexp_eq : 8 * R₀ ^ 3 * M_K ^ 2 * lam ^ 2 * M = 8 * R₀ ^ 3 * M_K ^ 2 := by
      rw [mul_assoc (8 * R₀ ^ 3 * M_K ^ 2), hlam2M, mul_one]
    rw [hexp_eq] at hbp hbn
    linarith
  obtain ⟨hi_n, hbd_n⟩ := integral_pow_abs_le_of_exp_bound hlam_pos hmeas.aestronglyMeasurable
    hi_abs hbd_abs n
  refine ⟨hi_n, hbd_n.trans_eq ?_⟩
  dsimp only [lam]
  rw [inv_pow, div_inv_eq_mul]; ring

/-- Exact block variance identity: for $M \ge R_0$,
$\bigl|\frac{1}{2}\mathbb{E}[U_M(B)^2] - c_1(\rho)\,M\bigr| \le 4 R_0^4 M_K^2$. -/
private lemma abs_half_integral_kpzBlock_sq_sub_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {M : ℝ} (hMR : R₀ ≤ M) :
    |(1 / 2 : ℝ) * (∫ om, kpzBlock ρ M (gluedWienerPath om) ^ 2 ∂stdWienerInfinitePi) -
      kpzC1 ρ * M| ≤ 4 * R₀ ^ 4 * M_K ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hc0 := abs_kpzC0_le hρ (by linarith) hM hsupp hbd
  let Zc : ℝ → C(ℝ≥0, ℝ) → ℝ := fun s γ ↦ kpzZ ρ s γ - kpzC0 ρ
  have hZc_bd : ∀ s γ, |Zc s γ| ≤ 2 * R₀ * M_K := fun s γ ↦ by
    dsimp only [Zc]
    have hz := abs_kpzZ_le hρ (by linarith) hsupp hbd s γ
    linarith [abs_sub (kpzZ ρ s γ) (kpzC0 ρ)]
  let Ccov : ℝ → ℝ := fun h ↦
    ∫ om, Zc 0 (gluedWienerPath om) * Zc h (gluedWienerPath om) ∂stdWienerInfinitePi
  have hCcov_c : Continuous Ccov := by
    dsimp only [Ccov, Zc]
    exact continuous_of_dominated (bound := fun _ ↦ (2 * R₀ * M_K) ^ 2)
      (fun h ↦ (((kpzZ_continuous hρ 0).measurable.sub measurable_const).mul
        ((kpzZ_continuous hρ h).measurable.sub measurable_const) |>.comp
          measurable_gluedWienerPath).aestronglyMeasurable)
      (fun h ↦ .of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hZc_bd 0 _) (hZc_bd h _) (abs_nonneg _) (by positivity))
      (integrable_const _)
      (.of_forall fun om ↦ continuous_const.mul ((continuous_kpzZ_time hρ _).sub continuous_const))
  have hCcov_bd : ∀ h, |Ccov h| ≤ 4 * R₀ ^ 2 * M_K ^ 2 := fun h ↦ by
    dsimp only [Ccov]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : Integrable (fun om ↦ ‖Zc 0 (gluedWienerPath om) * Zc h (gluedWienerPath om)‖)
        stdWienerInfinitePi :=
      Integrable.of_bound
        ((((kpzZ_continuous hρ 0).measurable.sub measurable_const).mul
          ((kpzZ_continuous hρ h).measurable.sub measurable_const) |>.comp
            measurable_gluedWienerPath).norm.aestronglyMeasurable)
        (4 * R₀ ^ 2 * M_K ^ 2) (.of_forall fun om ↦ by
          rw [norm_norm, Real.norm_eq_abs, abs_mul]
          calc |Zc 0 _| * |Zc h _| ≤ (2 * R₀ * M_K) * (2 * R₀ * M_K) :=
                mul_le_mul (hZc_bd 0 _) (hZc_bd h _) (abs_nonneg _) (by positivity)
            _ = 4 * R₀ ^ 2 * M_K ^ 2 := by ring)
    calc ∫ om, ‖Zc 0 (gluedWienerPath om) * Zc h (gluedWienerPath om)‖ ∂stdWienerInfinitePi
        ≤ ∫ _ : ℕ → C(unitInterval, ℝ), 4 * R₀ ^ 2 * M_K ^ 2 ∂stdWienerInfinitePi :=
          integral_mono hint (integrable_const _) fun om ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            calc |Zc 0 _| * |Zc h _| ≤ (2 * R₀ * M_K) * (2 * R₀ * M_K) :=
                  mul_le_mul (hZc_bd 0 _) (hZc_bd h _) (abs_nonneg _) (by positivity)
              _ = 4 * R₀ ^ 2 * M_K ^ 2 := by ring
      _ = 4 * R₀ ^ 2 * M_K ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hcov_shift : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ∫ om, Zc u (gluedWienerPath om) * Zc v (gluedWienerPath om) ∂stdWienerInfinitePi =
        Ccov |u - v| := fun u v hu hv ↦ by
    have hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        ∫ om, Zc a (gluedWienerPath om) * Zc b (gluedWienerPath om) ∂stdWienerInfinitePi =
          Ccov (b - a) := fun a b ha hab ↦ by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hZc_shift : ∀ γ : C(ℝ≥0, ℝ),
          Zc a γ * Zc b γ = Zc 0 (shiftPath a.toNNReal γ) * Zc (b - a) (shiftPath a.toNNReal γ) :=
        fun γ ↦ by
          dsimp only [Zc]
          rw [← kpzZ_shift ha γ]
          congr 2
          rw [kpzZ_shift hba (shiftPath a.toNNReal γ), kpzZ_shift (ha.trans hab) γ]
          congr 1
          ext t
          simp only [shiftPath_apply]
          have hadd : b.toNNReal = a.toNNReal + (b - a).toNNReal := by
            rw [← Real.toNNReal_add ha hba, add_sub_cancel]
          rw [hadd, add_assoc]
          ring
      simp_rw [hZc_shift]
      exact integral_gluedWienerPath_shift a.toNNReal
        (((kpzZ_continuous hρ 0).measurable.sub measurable_const).mul
          ((kpzZ_continuous hρ (b - a)).measurable.sub measurable_const))
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      exact hord u v hu huv
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      have hcomm : (fun om ↦ Zc u (gluedWienerPath om) * Zc v (gluedWienerPath om)) =
          fun om ↦ Zc v (gluedWienerPath om) * Zc u (gluedWienerPath om) :=
        funext fun om ↦ mul_comm _ _
      rw [hcomm]
      exact hord v u hv hvu
  -- Fubini: `E[U_M^2] = ∫_{u ∈ (0, M]} ∫_{v ∈ (0, M]} Ccov |u - v| dv du`
  let νM : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (0 : ℝ) M)).prod (volume.restrict (Ioc (0 : ℝ) M))
  have hsq_eq : ∫ om, kpzBlock ρ M (gluedWienerPath om) ^ 2 ∂stdWienerInfinitePi =
      ∫ u in Ioc (0 : ℝ) M, ∫ v in Ioc (0 : ℝ) M, Ccov |u - v| := by
    let G : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) → ℝ := fun p ↦
      Zc p.2.1 (gluedWienerPath p.1) * Zc p.2.2 (gluedWienerPath p.1)
    have hZc_joint : Continuous fun q : C(ℝ≥0, ℝ) × ℝ ↦ Zc q.2 q.1 := by
      have heq : (fun q : C(ℝ≥0, ℝ) × ℝ ↦ kpzZ ρ q.2 q.1) =
          fun q ↦ ∫ τ in Ioc (0 : ℝ) R₀,
            mollCov ρ (τ, fun _ ↦ Real.sqrt 2 * (q.1 (q.2 + τ).toNNReal - q.1 q.2.toNNReal)) :=
        funext fun q ↦ kpzZ_eq_Ioc (by linarith) hsupp q.2 q.1
      have hkpz_joint : Continuous fun q : C(ℝ≥0, ℝ) × ℝ ↦ kpzZ ρ q.2 q.1 := by
        rw [heq]
        exact continuous_of_dominated (bound := fun _ ↦ M_K)
          (fun q ↦ ((mollCov_continuous hρ).comp (continuous_id.prodMk (continuous_pi fun _ ↦
            continuous_const.mul ((q.1.continuous.comp (continuous_real_toNNReal.comp
              (continuous_const.add continuous_id))).sub continuous_const)))).aestronglyMeasurable)
          (fun _ ↦ .of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hbd _))
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (.of_forall fun τ ↦ (mollCov_continuous hρ).comp (continuous_const.prodMk
            (continuous_pi fun _ ↦ continuous_const.mul
              ((continuous_eval.comp (continuous_fst.prodMk
                (continuous_real_toNNReal.comp (continuous_snd.add continuous_const)))).sub
                (continuous_eval.comp (continuous_fst.prodMk
                  (continuous_real_toNNReal.comp continuous_snd)))))))
      exact hkpz_joint.sub continuous_const
    have hG_m : Measurable G :=
      (hZc_joint.measurable.comp (measurable_gluedWienerPath.comp measurable_fst |>.prodMk
        (measurable_fst.comp measurable_snd))).mul
      (hZc_joint.measurable.comp (measurable_gluedWienerPath.comp measurable_fst |>.prodMk
        (measurable_snd.comp measurable_snd)))
    have hG_int : Integrable G (stdWienerInfinitePi.prod νM) :=
      Integrable.of_bound hG_m.aestronglyMeasurable (4 * R₀ ^ 2 * M_K ^ 2) (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |Zc p.2.1 _| * |Zc p.2.2 _| ≤ (2 * R₀ * M_K) * (2 * R₀ * M_K) :=
              mul_le_mul (hZc_bd _ _) (hZc_bd _ _) (abs_nonneg _) (by positivity)
          _ = 4 * R₀ ^ 2 * M_K ^ 2 := by ring)
    have hpt_sq : ∀ om, kpzBlock ρ M (gluedWienerPath om) ^ 2 = ∫ uv, G (om, uv) ∂νM := fun om ↦ by
      have hprod_int : Integrable (fun uv : ℝ × ℝ ↦ G (om, uv)) νM :=
        Integrable.of_bound (hG_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (4 * R₀ ^ 2 * M_K ^ 2) (.of_forall fun uv ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            calc |Zc uv.1 _| * |Zc uv.2 _| ≤ (2 * R₀ * M_K) * (2 * R₀ * M_K) :=
                  mul_le_mul (hZc_bd _ _) (hZc_bd _ _) (abs_nonneg _) (by positivity)
              _ = 4 * R₀ ^ 2 * M_K ^ 2 := by ring)
      rw [integral_prod _ hprod_int]
      dsimp only [G, kpzBlock, Zc]
      simp_rw [integral_const_mul, integral_mul_const, sq]
    simp_rw [hpt_sq]
    rw [← integral_prod G hG_int, integral_prod_symm G hG_int]
    have hνM_eq : νM = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        (Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) M) := Measure.prod_restrict _ _
    have hνM_ae : ∀ᵐ uv ∂νM, uv ∈ Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) M :=
      hνM_eq ▸ ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    have hcongr : ∫ uv, (∫ om, G (om, uv) ∂stdWienerInfinitePi) ∂νM =
        ∫ uv, Ccov |uv.1 - uv.2| ∂νM :=
      integral_congr_ae (hνM_ae.mono fun uv ⟨hu, hv⟩ ↦ hcov_shift uv.1 uv.2 hu.1.le hv.1.le)
    rw [hcongr]
    have hC_int : Integrable (fun uv : ℝ × ℝ ↦ Ccov |uv.1 - uv.2|) νM :=
      Integrable.of_bound
        ((hCcov_c.comp (continuous_fst.sub continuous_snd).abs).measurable.aestronglyMeasurable)
        (4 * R₀ ^ 2 * M_K ^ 2) (.of_forall fun uv ↦ (Real.norm_eq_abs _).trans_le (hCcov_bd _))
    exact integral_prod _ hC_int
  -- Split square `(0, M]^2` into lower and upper triangles via symmetry
  have hsymm : (1 / 2 : ℝ) * (∫ u in Ioc (0 : ℝ) M, ∫ v in Ioc (0 : ℝ) M, Ccov |u - v|) =
      ∫ u in Ioc (0 : ℝ) M, ∫ h in Ioc (0 : ℝ) u, Ccov h := by
    have hinner : ∀ u ∈ Ioc (0 : ℝ) M,
        ∫ v in Ioc (0 : ℝ) M, Ccov |u - v| =
          (∫ h in Ioc (0 : ℝ) u, Ccov h) + (∫ h in Ioc (0 : ℝ) (M - u), Ccov h) := fun u hu ↦ by
      have hIoc_union : Ioc (0 : ℝ) M = Ioc 0 u ∪ Ioc u M :=
        (Ioc_union_Ioc_eq_Ioc hu.1.le hu.2).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) u) (Ioc u M) := Ioc_disjoint_Ioc_of_le le_rfl
      have hc_v : Continuous fun v ↦ Ccov |u - v| :=
        hCcov_c.comp (continuous_const.sub continuous_id).abs
      rw [hIoc_union, setIntegral_union hdisj measurableSet_Ioc
        hc_v.integrableOn_Ioc hc_v.integrableOn_Ioc]
      congr 1
      · have h1 : ∫ v in Ioc (0 : ℝ) u, Ccov |u - v| = ∫ v in Ioc (0 : ℝ) u, Ccov (u - v) :=
          setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
            rw [abs_of_nonneg (sub_nonneg.mpr hv.2)]
        rw [h1, ← intervalIntegral.integral_of_le hu.1.le,
          ← intervalIntegral.integral_of_le hu.1.le]
        simp [sub_zero, sub_self]
      · have h2 : ∫ v in Ioc u M, Ccov |u - v| = ∫ v in Ioc u M, Ccov (v - u) :=
          setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
            rw [abs_of_nonpos (sub_nonpos.mpr hv.1.le), neg_sub]
        rw [h2, ← intervalIntegral.integral_of_le hu.2,
          ← intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)]
        simp [sub_self]
    have hcongr := setIntegral_congr_fun (μ := volume) measurableSet_Ioc hinner
    have hF_c : Continuous fun u : ℝ ↦ ∫ h in (0 : ℝ)..u, Ccov h :=
      intervalIntegral.continuous_primitive (fun a b ↦ hCcov_c.intervalIntegrable a b) 0
    have hF1 : ContinuousOn (fun u : ℝ ↦ ∫ h in Ioc (0 : ℝ) u, Ccov h) (Icc 0 M) :=
      hF_c.continuousOn.congr fun u hu ↦ (intervalIntegral.integral_of_le hu.1).symm
    have hF2 : ContinuousOn (fun u : ℝ ↦ ∫ h in Ioc (0 : ℝ) (M - u), Ccov h) (Icc 0 M) :=
      (hF_c.comp (continuous_const.sub continuous_id)).continuousOn.congr fun u hu ↦
        (intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)).symm
    have hrev : ∫ u in Ioc (0 : ℝ) M, (∫ h in Ioc (0 : ℝ) (M - u), Ccov h) =
        ∫ u in Ioc (0 : ℝ) M, (∫ h in Ioc (0 : ℝ) u, Ccov h) := by
      rw [← intervalIntegral.integral_of_le hM0, ← intervalIntegral.integral_of_le hM0]
      have heq1 := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := M)
        (f := fun u ↦ ∫ h in Ioc (0 : ℝ) (M - u), Ccov h)
        (g := fun u ↦ ∫ h in (0 : ℝ)..(M - u), Ccov h) fun u hu ↦ by
          rw [uIcc_of_le hM0] at hu
          exact (intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)).symm
      have heq2 := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := M)
        (f := fun u ↦ ∫ h in Ioc (0 : ℝ) u, Ccov h)
        (g := fun u ↦ ∫ h in (0 : ℝ)..u, Ccov h) fun u hu ↦ by
          rw [uIcc_of_le hM0] at hu
          exact (intervalIntegral.integral_of_le hu.1).symm
      rw [heq1, heq2,
        intervalIntegral.integral_comp_sub_left (fun s ↦ ∫ h in (0 : ℝ)..s, Ccov h) M,
        sub_zero, sub_self]
    rw [hcongr, integral_add (hF1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hF2.integrableOn_Icc.mono_set Ioc_subset_Icc_self), hrev]
    ring
  rw [hsq_eq, hsymm]
  -- Compare `∫_{h ∈ (0, u]} Ccov h` with `kpzC1 ρ = ∫_{h ∈ (0, R₀]} Ccov h`
  have hc1_eq : kpzC1 ρ = ∫ h in Ioc (0 : ℝ) R₀, Ccov h := by
    rw [kpzC1_apply]
    change ∫ h in Ioi (0 : ℝ), Ccov h = ∫ h in Ioc (0 : ℝ) R₀, Ccov h
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun h hh ↦ ?_
    have hlt : R₀ < h := not_le.mp fun hle ↦ hh.2 ⟨hh.1, hle⟩
    exact kpzZ_cov_eq_zero_of_ge hρ (by linarith) hsupp hlt.le
  have hF1_on : ContinuousOn (fun u : ℝ ↦ ∫ h in Ioc (0 : ℝ) u, Ccov h) (Icc 0 M) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hCcov_c.intervalIntegrable a b)
      0).continuousOn.congr fun u hu ↦ (intervalIntegral.integral_of_le hu.1).symm
  have hdiff_c : ContinuousOn (fun u : ℝ ↦ (∫ h in Ioc (0 : ℝ) u, Ccov h) - kpzC1 ρ) (Icc 0 M) :=
    hF1_on.sub continuousOn_const
  have hsub_eq : (∫ u in Ioc (0 : ℝ) M, ∫ h in Ioc (0 : ℝ) u, Ccov h) - kpzC1 ρ * M =
      ∫ u in Ioc (0 : ℝ) R₀, ((∫ h in Ioc (0 : ℝ) u, Ccov h) - kpzC1 ρ) := by
    have hconst : kpzC1 ρ * M = ∫ _ in Ioc (0 : ℝ) M, kpzC1 ρ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hM0]; ring
    rw [hconst, ← integral_sub (hF1_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hMR) fun u hu ↦ ?_
    have hRu : R₀ < u := not_le.mp fun hle ↦ hu.2 ⟨hu.1.1, hle⟩
    have htail : ∫ h in Ioc (0 : ℝ) u, Ccov h = ∫ h in Ioc (0 : ℝ) R₀, Ccov h :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc_right hRu.le) fun h hh ↦
          kpzZ_cov_eq_zero_of_ge hρ (by linarith) hsupp
            (not_le.mp fun hle ↦ hh.2 ⟨hh.1.1, hle⟩).le
    rw [htail, ← hc1_eq, sub_self]
  rw [hsub_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ u in Ioc (0 : ℝ) R₀, ‖(∫ h in Ioc (0 : ℝ) u, Ccov h) - kpzC1 ρ‖
      ≤ ∫ _ in Ioc (0 : ℝ) R₀, 4 * R₀ ^ 3 * M_K ^ 2 := setIntegral_mono_on
          ((hdiff_c.mono (Icc_subset_Icc_right hMR)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self |>.norm)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ by
            rw [hc1_eq]
            have hIoc_u : Ioc (0 : ℝ) R₀ = Ioc 0 u ∪ Ioc u R₀ :=
              (Ioc_union_Ioc_eq_Ioc hu.1.le hu.2).symm
            rw [hIoc_u, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              hCcov_c.integrableOn_Ioc hCcov_c.integrableOn_Ioc, sub_add_cancel_left, norm_neg]
            refine (norm_integral_le_integral_norm _).trans ?_
            calc ∫ h in Ioc u R₀, ‖Ccov h‖
                ≤ ∫ _ in Ioc u R₀, 4 * R₀ ^ 2 * M_K ^ 2 := setIntegral_mono_on
                    hCcov_c.norm.integrableOn_Ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                    measurableSet_Ioc fun h _ ↦ (Real.norm_eq_abs _).trans_le (hCcov_bd h)
              _ = (R₀ - u) * (4 * R₀ ^ 2 * M_K ^ 2) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                    ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
              _ ≤ R₀ * (4 * R₀ ^ 2 * M_K ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith [hu.1]) (by positivity)
              _ = 4 * R₀ ^ 3 * M_K ^ 2 := by ring
    _ = 4 * R₀ ^ 4 * M_K ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by linarith)]; ring

end BlockVarianceAndMoments

section SingleBlockAndStripping

/-- Weighted AM–GM inequality $a b \le \frac{1}{2}(\alpha a^2 + \alpha^{-1} b^2)$. -/
public theorem mul_le_half_weighted_sq {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    a * b ≤ (1 / 2 : ℝ) * (α * a ^ 2 + α⁻¹ * b ^ 2) := by
  have hsq : 0 ≤ (α * a - b) ^ 2 := sq_nonneg _
  have h1 : 2 * α * (a * b) ≤ α ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * α)
  have hlhs : 2 * α * (a * b) / (2 * α) = a * b := by
    rw [mul_div_cancel_left₀ _ (by positivity)]
  have hrhs : (α ^ 2 * a ^ 2 + b ^ 2) / (2 * α) = (1 / 2 : ℝ) * (α * a ^ 2 + α⁻¹ * b ^ 2) := by
    field_simp [hα.ne']
  linarith

/-- Exact odd-symmetry vanishing: for any spatially-even parabolic mollifier $\rho$,
$\mathbb{E}[\sin(\theta B_t)\,\Phi_\varepsilon(t, B)] = 0$. -/
public theorem integral_sin_mul_renormFactor_eq_zero {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ∫ om, Real.sin (θ * gluedWienerProcess t.toNNReal om) *
        renormFactor ρ ε t (gluedWienerPath om) ∂stdWienerInfinitePi = 0 := by
  let F : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ Real.sin (θ * γ t.toNNReal) * renormFactor ρ ε t γ
  have hF_m : Measurable F :=
    (Real.continuous_sin.comp
      (continuous_const.mul (continuous_eval_const t.toNNReal))).measurable.mul
      (continuous_renormFactor hρ.1 ε ht).measurable
  have hneg := integral_gluedWienerPath_neg hF_m
  have hodd : ∀ γ : C(ℝ≥0, ℝ), F (negPath γ) = -F γ := fun γ ↦ by
    dsimp only [F]
    rw [negPath_apply, renormFactor_negPath hρ ε t γ, mul_neg, Real.sin_neg, neg_mul]
  simp_rw [hodd, integral_neg] at hneg
  simp_rw [← gluedWienerPath_apply]
  change ∫ om, F (gluedWienerPath om) ∂stdWienerInfinitePi = 0
  linarith

/-- Odd-symmetry vanishing on a single block:
$\mathbb{E}[\sin(\theta \varepsilon B_L)\,e^{\varepsilon U_M(B)}] = 0$. -/
public theorem integral_sin_mul_exp_kpzBlock_eq_zero {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) (ε M L θ : ℝ) :
    ∫ om, Real.sin (θ * ε * gluedWienerProcess L.toNNReal om) *
        Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi = 0 := by
  let F : C(ℝ≥0, ℝ) → ℝ := fun γ ↦
    Real.sin (θ * ε * γ L.toNNReal) * Real.exp (ε * kpzBlock ρ M γ)
  have hF_m : Measurable F :=
    (Real.continuous_sin.comp
      (continuous_const.mul (continuous_eval_const L.toNNReal))).measurable.mul
      (Real.continuous_exp.comp (continuous_const.mul (kpzBlock_continuous hρ.1 M))).measurable
  have hneg := integral_gluedWienerPath_neg hF_m
  have hodd : ∀ γ : C(ℝ≥0, ℝ), F (negPath γ) = -F γ := fun γ ↦ by
    dsimp only [F]
    rw [negPath_apply, kpzBlock_negPath hρ M γ, mul_neg, Real.sin_neg, neg_mul]
  simp_rw [hodd, integral_neg] at hneg
  simp_rw [← gluedWienerPath_apply]
  change ∫ om, F (gluedWienerPath om) ∂stdWienerInfinitePi = 0
  linarith

/-- Purely algebraic pointwise Taylor remainder bound for
$\cos(\theta\varepsilon b) e^{\varepsilon u} - (1 + \varepsilon u + \frac{1}{2}\varepsilon^2 u^2
- \frac{1}{2}\theta^2\varepsilon^2 b^2)$. -/
private lemma abs_single_block_taylor_err_le {ε M θ b u : ℝ} (hε : 0 < ε) (hM_pos : 0 < M)
    (hu : |ε * u| ≤ 1) :
    |Real.cos (θ * ε * b) * Real.exp (ε * u) -
        (1 + ε * u + (1 / 2 : ℝ) * ε ^ 2 * u ^ 2 - (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2)| ≤
      ε ^ 3 * |u| ^ 3 +
      (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 * ((Real.sqrt M)⁻¹ * b ^ 4 + Real.sqrt M * |u| ^ 2) +
      (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (b ^ 4 + |u| ^ 4) +
      (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4 * b ^ 4 := by
  let r1 : ℝ := Real.cos (θ * ε * b) - (1 - (θ * ε * b) ^ 2 / 2)
  let r2 : ℝ := Real.exp (ε * u) - (1 + ε * u + (ε * u) ^ 2 / 2)
  have hr1 : |r1| ≤ (θ * ε * b) ^ 4 / 24 := abs_cos_sub_one_add_half_sq_le _
  have hr2 : |r2| ≤ |ε * u| ^ 3 := abs_exp_sub_quad_le hu
  have hr2_sq : |r2| ≤ |ε * u| ^ 2 := by
    calc |r2| ≤ |ε * u| ^ 3 := hr2
      _ = |ε * u| * |ε * u| ^ 2 := by ring
      _ ≤ 1 * |ε * u| ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
      _ = |ε * u| ^ 2 := one_mul _
  have hE_eq : Real.cos (θ * ε * b) * Real.exp (ε * u) -
        (1 + ε * u + (1 / 2 : ℝ) * ε ^ 2 * u ^ 2 - (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2) =
      r2 - (1 / 2 : ℝ) * θ ^ 2 * ε ^ 3 * (b ^ 2 * u) -
      (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2 * ((ε * u) ^ 2 / 2 + r2) +
      r1 * Real.exp (ε * u) := by
    dsimp only [r1, r2]; ring
  have ht1 : |r2| ≤ ε ^ 3 * |u| ^ 3 := by
    refine hr2.trans_eq ?_; rw [abs_mul, abs_of_pos hε, mul_pow]
  have ht2 : |(1 / 2 : ℝ) * θ ^ 2 * ε ^ 3 * (b ^ 2 * u)| ≤
      (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 * ((Real.sqrt M)⁻¹ * b ^ 4 + Real.sqrt M * |u| ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * θ ^ 2 * ε ^ 3), abs_mul,
      abs_of_nonneg (sq_nonneg b)]
    have hamgm := mul_le_half_weighted_sq (Real.sqrt_pos.mpr hM_pos) (|u|) (b ^ 2)
    have h4 : (b ^ 2) ^ 2 = b ^ 4 := by ring
    rw [h4] at hamgm
    have hcomm : b ^ 2 * |u| = |u| * b ^ 2 := mul_comm _ _
    rw [hcomm]
    have hmul := mul_le_mul_of_nonneg_left hamgm
      (by positivity : 0 ≤ (1 / 2 : ℝ) * θ ^ 2 * ε ^ 3)
    linarith
  have ht3 : |(1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2 * ((ε * u) ^ 2 / 2 + r2)| ≤
      (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (b ^ 4 + |u| ^ 4) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2)]
    have hmid : |(ε * u) ^ 2 / 2 + r2| ≤ (3 / 2 : ℝ) * ε ^ 2 * |u| ^ 2 := by
      have h1 := abs_add_le ((ε * u) ^ 2 / 2) r2
      rw [abs_of_nonneg (by positivity : 0 ≤ (ε * u) ^ 2 / 2)] at h1
      have hsq : |ε * u| ^ 2 = ε ^ 2 * |u| ^ 2 := by
        rw [abs_mul, abs_of_pos hε, mul_pow]
      have hsq2 : (ε * u) ^ 2 = ε ^ 2 * |u| ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith [hr2_sq]
    have hamgm : b ^ 2 * |u| ^ 2 ≤ (1 / 2 : ℝ) * (b ^ 4 + |u| ^ 4) := by
      nlinarith [sq_nonneg (b ^ 2 - |u| ^ 2)]
    have hb4_nn : 0 ≤ b ^ 4 := by
      have h4 : (4 : ℕ) = 2 * 2 := rfl; rw [h4, pow_mul]; exact sq_nonneg _
    calc (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2 * |(ε * u) ^ 2 / 2 + r2|
        ≤ (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2 * ((3 / 2 : ℝ) * ε ^ 2 * |u| ^ 2) :=
          mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (b ^ 2 * |u| ^ 2) := by ring
      _ ≤ (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * ((1 / 2 : ℝ) * (b ^ 4 + |u| ^ 4)) :=
          mul_le_mul_of_nonneg_left hamgm (by positivity)
      _ ≤ (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (b ^ 4 + |u| ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (abs_nonneg u) 4, hb4_nn])
            (by positivity)
  have ht4 : |r1 * Real.exp (ε * u)| ≤ (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4 * b ^ 4 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |r1| * Real.exp (ε * u)
        ≤ ((θ * ε * b) ^ 4 / 24) * Real.exp 1 := mul_le_mul hr1
            (Real.exp_le_exp.mpr ((le_abs_self _).trans hu))
            (Real.exp_nonneg _) (by positivity)
      _ = (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4 * b ^ 4 := by ring
  rw [hE_eq]
  have htri1 := abs_add_le
    (r2 - (1 / 2 : ℝ) * θ ^ 2 * ε ^ 3 * (b ^ 2 * u) -
      (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2 * ((ε * u) ^ 2 / 2 + r2))
    (r1 * Real.exp (ε * u))
  have htri2 := abs_sub
    (r2 - (1 / 2 : ℝ) * θ ^ 2 * ε ^ 3 * (b ^ 2 * u))
    ((1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * b ^ 2 * ((ε * u) ^ 2 / 2 + r2))
  have htri3 := abs_sub r2 ((1 / 2 : ℝ) * θ ^ 2 * ε ^ 3 * (b ^ 2 * u))
  linarith

/-- Single-block asymptotic expansion for
$x_0 = \mathbb{E}[\cos(\theta \varepsilon B_L)\,e^{\varepsilon U_M(B)}]$ with $L = M + R_0$ and
$M \ge R_0$. -/
public theorem abs_single_block_sub_linear_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) (θ : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ε M : ℝ}, 0 < ε → R₀ ≤ M → ε * (2 * R₀ * M_K * M) ≤ 1 →
      |(∫ om, Real.cos (θ * ε * gluedWienerProcess (M + R₀).toNNReal om) *
          Real.exp (ε * kpzBlock ρ M (gluedWienerPath om)) ∂stdWienerInfinitePi) -
        (1 + (kpzC1 ρ - (1 / 2 : ℝ) * θ ^ 2) * ε ^ 2 * M)| ≤
        C₀ * (ε ^ 2 + ε ^ 3 * (Real.sqrt M) ^ 3 + ε ^ 4 * M ^ 2) := by
  let K_e : ℝ := 2 * Real.exp (8 * R₀ ^ 3 * M_K ^ 2)
  let K_b : ℝ := 48 * Real.exp (1 / 2)
  let C₀ : ℝ := 4 * R₀ ^ 4 * M_K ^ 2 + (1 / 2 : ℝ) * θ ^ 2 * R₀ +
    6 * K_e + (1 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 2 * K_e) +
    (3 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 24 * K_e) + (Real.exp 1 / 24) * θ ^ 4 * (4 * K_b)
  refine ⟨C₀, by dsimp only [C₀, K_e, K_b]; positivity, fun {ε M} hε hMR hsmall ↦ ?_⟩
  have hM_pos : 0 < M := by linarith
  let L : ℝ := M + R₀
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hL_le : L ≤ 2 * M := by dsimp only [L]; linarith
  let B (om : ℕ → C(unitInterval, ℝ)) : ℝ := gluedWienerProcess L.toNNReal om
  let U (om : ℕ → C(unitInterval, ℝ)) : ℝ := kpzBlock ρ M (gluedWienerPath om)
  have hU_bd : ∀ om, |ε * U om| ≤ 1 := fun om ↦ by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (abs_kpzBlock_le hρ (by linarith) hM hsupp hbd hM_pos.le _)
      hε.le).trans hsmall
  have hU_meas : Measurable U :=
    (kpzBlock_continuous hρ M).measurable.comp measurable_gluedWienerPath
  have hB_meas : Measurable B := measurable_gluedWienerProcess L.toNNReal
  -- Moment bounds for `B` and `U`
  have hB2 : Integrable (fun om ↦ B om ^ 2) stdWienerInfinitePi ∧
      ∫ om, B om ^ 2 ∂stdWienerInfinitePi = L := by
    have h := integral_gluedWienerProcess_sub_sq le_rfl hL_pos.le
    simpa [B, gluedWienerProcess_zero] using h
  have hB4 : Integrable (fun om ↦ B om ^ 4) stdWienerInfinitePi ∧
      ∫ om, B om ^ 4 ∂stdWienerInfinitePi ≤ K_b * L ^ 2 := by
    obtain ⟨hi, hbd4⟩ := gluedWienerProcess_sub_fourth_moment_le hL_pos.le le_rfl
    have heq : (fun om ↦ |gluedWienerProcess L.toNNReal om -
          gluedWienerProcess (0 : ℝ).toNNReal om| ^ 4) = fun om ↦ B om ^ 4 := funext fun om ↦ by
      simp only [Real.toNNReal_zero, gluedWienerProcess_zero, sub_zero, B]
      have h4 : (4 : ℕ) = 2 * 2 := rfl
      rw [h4, pow_mul, pow_mul, sq_abs]
    rw [heq] at hi hbd4
    refine ⟨hi, hbd4.trans_eq ?_⟩
    rw [sub_zero, abs_of_pos hL_pos]
  have hB4_le : ∫ om, B om ^ 4 ∂stdWienerInfinitePi ≤ 4 * K_b * M ^ 2 := by
    calc ∫ om, B om ^ 4 ∂stdWienerInfinitePi ≤ K_b * L ^ 2 := hB4.2
      _ ≤ K_b * (2 * M) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hL_pos.le hL_le 2) (by dsimp only [K_b]; positivity)
      _ = 4 * K_b * M ^ 2 := by ring
  obtain ⟨hU2_i, hU2_b⟩ := integral_abs_kpzBlock_pow_le hρ hR₀ hM hsupp hbd hM_pos 2
  obtain ⟨hU3_i, hU3_b⟩ := integral_abs_kpzBlock_pow_le hρ hR₀ hM hsupp hbd hM_pos 3
  obtain ⟨hU4_i, hU4_b⟩ := integral_abs_kpzBlock_pow_le hρ hR₀ hM hsupp hbd hM_pos 4
  have hU1_i : Integrable U stdWienerInfinitePi :=
    Integrable.of_bound hU_meas.aestronglyMeasurable (2 * R₀ * M_K * M) (.of_forall fun om ↦
      (Real.norm_eq_abs _).trans_le (abs_kpzBlock_le hρ (by linarith) hM hsupp hbd hM_pos.le _))
  have hU2_sq_i : Integrable (fun om ↦ U om ^ 2) stdWienerInfinitePi := by
    simpa only [sq_abs] using hU2_i
  have hmain_i : Integrable (fun om ↦
      1 + ε * U om + (1 / 2 : ℝ) * ε ^ 2 * U om ^ 2 - (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * B om ^ 2)
      stdWienerInfinitePi :=
    (((integrable_const 1).add (hU1_i.const_mul ε)).add
      (hU2_sq_i.const_mul ((1 / 2 : ℝ) * ε ^ 2))).sub
      (hB2.1.const_mul ((1 / 2 : ℝ) * θ ^ 2 * ε ^ 2))
  have hlhs_i : Integrable (fun om ↦ Real.cos (θ * ε * B om) * Real.exp (ε * U om))
      stdWienerInfinitePi :=
    Integrable.of_bound
      ((Real.continuous_cos.measurable.comp (measurable_const.mul hB_meas)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hU_meas))).aestronglyMeasurable
      (Real.exp 1) (.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |Real.cos (θ * ε * B om)| * Real.exp (ε * U om)
            ≤ 1 * Real.exp 1 := mul_le_mul (Real.abs_cos_le_one _)
                (Real.exp_le_exp.mpr ((le_abs_self _).trans (hU_bd om)))
                (Real.exp_nonneg _) zero_le_one
          _ = Real.exp 1 := one_mul _)
  -- Pointwise Taylor remainder bound via elementary AM-GM
  let E (om : ℕ → C(unitInterval, ℝ)) : ℝ :=
    Real.cos (θ * ε * B om) * Real.exp (ε * U om) -
      (1 + ε * U om + (1 / 2 : ℝ) * ε ^ 2 * U om ^ 2 - (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * B om ^ 2)
  have hE_pt : ∀ om, |E om| ≤
      ε ^ 3 * |U om| ^ 3 +
      (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 * ((Real.sqrt M)⁻¹ * B om ^ 4 + Real.sqrt M * |U om| ^ 2) +
      (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (B om ^ 4 + |U om| ^ 4) +
      (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4 * B om ^ 4 := fun om ↦
    abs_single_block_taylor_err_le hε hM_pos (hU_bd om)
  -- Integrate `E` and combine with the main-term variance identity
  have hE_int_bd : |∫ om, E om ∂stdWienerInfinitePi| ≤
      (6 * K_e + (1 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 2 * K_e)) * (ε ^ 3 * (Real.sqrt M) ^ 3) +
      ((3 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 24 * K_e) + (Real.exp 1 / 24) * θ ^ 4 * (4 * K_b)) *
        (ε ^ 4 * M ^ 2) := by
    have hi_t1 : Integrable (fun om ↦ ε ^ 3 * |U om| ^ 3) stdWienerInfinitePi :=
      hU3_i.const_mul _
    have hi_t2a : Integrable (fun om ↦ (Real.sqrt M)⁻¹ * B om ^ 4) stdWienerInfinitePi :=
      hB4.1.const_mul _
    have hi_t2b : Integrable (fun om ↦ Real.sqrt M * |U om| ^ 2) stdWienerInfinitePi :=
      hU2_i.const_mul _
    have hi_t2 : Integrable (fun om ↦ (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 *
        ((Real.sqrt M)⁻¹ * B om ^ 4 + Real.sqrt M * |U om| ^ 2)) stdWienerInfinitePi :=
      (hi_t2a.add hi_t2b).const_mul _
    have hi_t3 : Integrable (fun om ↦ (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (B om ^ 4 + |U om| ^ 4))
        stdWienerInfinitePi := (hB4.1.add hU4_i).const_mul _
    have hi_t4 : Integrable (fun om ↦ (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4 * B om ^ 4)
        stdWienerInfinitePi := hB4.1.const_mul _
    have hi_12 : Integrable (fun om ↦ ε ^ 3 * |U om| ^ 3 + (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 *
        ((Real.sqrt M)⁻¹ * B om ^ 4 + Real.sqrt M * |U om| ^ 2)) stdWienerInfinitePi :=
      hi_t1.add hi_t2
    have hi_123 : Integrable (fun om ↦ ε ^ 3 * |U om| ^ 3 + (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 *
        ((Real.sqrt M)⁻¹ * B om ^ 4 + Real.sqrt M * |U om| ^ 2) +
        (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (B om ^ 4 + |U om| ^ 4)) stdWienerInfinitePi :=
      hi_12.add hi_t3
    have hdom_i : Integrable (fun om ↦
        ε ^ 3 * |U om| ^ 3 +
        (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 * ((Real.sqrt M)⁻¹ * B om ^ 4 + Real.sqrt M * |U om| ^ 2) +
        (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 * (B om ^ 4 + |U om| ^ 4) +
        (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4 * B om ^ 4) stdWienerInfinitePi :=
      hi_123.add hi_t4
    have hE_i : Integrable E stdWienerInfinitePi := hlhs_i.sub hmain_i
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hE_i.norm hdom_i fun om ↦ by
      rw [Real.norm_eq_abs]; exact hE_pt om).trans ?_
    rw [integral_add hi_123 hi_t4, integral_add hi_12 hi_t3, integral_add hi_t1 hi_t2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add hi_t2a hi_t2b, integral_add hB4.1 hU4_i, integral_const_mul,
      integral_const_mul]
    have hsqM2 : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt hM_pos.le
    have hsqM4 : (Real.sqrt M) ^ 4 = M ^ 2 := by
      have h4 : (4 : ℕ) = 2 * 2 := rfl
      rw [h4, pow_mul, hsqM2]
    have hsqM_inv : (Real.sqrt M)⁻¹ * M ^ 2 = (Real.sqrt M) ^ 3 := by
      have h1 : M ^ 2 = Real.sqrt M * (Real.sqrt M) ^ 3 := by
        rw [← pow_succ', hsqM4]
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hM_pos).ne', one_mul]
    have hsqM_mul : Real.sqrt M * M = (Real.sqrt M) ^ 3 :=
      calc Real.sqrt M * M = Real.sqrt M * (Real.sqrt M) ^ 2 := by rw [hsqM2]
        _ = (Real.sqrt M) ^ 3 := by ring
    have hU2_b' : ∫ om, |U om| ^ 2 ∂stdWienerInfinitePi ≤ 2 * K_e * M := by
      refine hU2_b.trans_eq ?_; norm_num [Nat.factorial, K_e, hsqM2]
    have hU3_b' : ∫ om, |U om| ^ 3 ∂stdWienerInfinitePi ≤ 6 * K_e * (Real.sqrt M) ^ 3 := by
      refine hU3_b.trans_eq ?_; norm_num [Nat.factorial, K_e]
    have hU4_b' : ∫ om, |U om| ^ 4 ∂stdWienerInfinitePi ≤ 24 * K_e * M ^ 2 := by
      refine hU4_b.trans_eq ?_; norm_num [Nat.factorial, K_e, hsqM4]
    have hp1 : ε ^ 3 * ∫ om, |U om| ^ 3 ∂stdWienerInfinitePi ≤
        6 * K_e * (ε ^ 3 * (Real.sqrt M) ^ 3) := by
      have := mul_le_mul_of_nonneg_left hU3_b' (by positivity : 0 ≤ ε ^ 3); linarith
    have hp2 : (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3 *
        ((Real.sqrt M)⁻¹ * (∫ om, B om ^ 4 ∂stdWienerInfinitePi) +
          Real.sqrt M * (∫ om, |U om| ^ 2 ∂stdWienerInfinitePi)) ≤
        (1 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 2 * K_e) * (ε ^ 3 * (Real.sqrt M) ^ 3) := by
      have ha : (Real.sqrt M)⁻¹ * ∫ om, B om ^ 4 ∂stdWienerInfinitePi ≤
          4 * K_b * (Real.sqrt M) ^ 3 := by
        calc _ ≤ (Real.sqrt M)⁻¹ * (4 * K_b * M ^ 2) :=
              mul_le_mul_of_nonneg_left hB4_le (by positivity)
          _ = 4 * K_b * ((Real.sqrt M)⁻¹ * M ^ 2) := by ring
          _ = 4 * K_b * (Real.sqrt M) ^ 3 := by rw [hsqM_inv]
      have hb : Real.sqrt M * ∫ om, |U om| ^ 2 ∂stdWienerInfinitePi ≤
          2 * K_e * (Real.sqrt M) ^ 3 := by
        calc _ ≤ Real.sqrt M * (2 * K_e * M) :=
              mul_le_mul_of_nonneg_left hU2_b' (Real.sqrt_nonneg M)
          _ = 2 * K_e * (Real.sqrt M * M) := by ring
          _ = 2 * K_e * (Real.sqrt M) ^ 3 := by rw [hsqM_mul]
      have hab := mul_le_mul_of_nonneg_left (add_le_add ha hb)
        (by positivity : 0 ≤ (1 / 4 : ℝ) * θ ^ 2 * ε ^ 3)
      linarith
    have hp3 : (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4 *
        ((∫ om, B om ^ 4 ∂stdWienerInfinitePi) + (∫ om, |U om| ^ 4 ∂stdWienerInfinitePi)) ≤
        (3 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 24 * K_e) * (ε ^ 4 * M ^ 2) := by
      have hab := mul_le_mul_of_nonneg_left (add_le_add hB4_le hU4_b')
        (by positivity : 0 ≤ (3 / 4 : ℝ) * θ ^ 2 * ε ^ 4)
      linarith
    have hp4 : (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4 * ∫ om, B om ^ 4 ∂stdWienerInfinitePi ≤
        (Real.exp 1 / 24) * θ ^ 4 * (4 * K_b) * (ε ^ 4 * M ^ 2) := by
      have := mul_le_mul_of_nonneg_left hB4_le
        (by positivity : 0 ≤ (Real.exp 1 / 24) * θ ^ 4 * ε ^ 4)
      linarith
    linarith
  -- Evaluate the main integral
  have hmain_val : ∫ om, (1 + ε * U om + (1 / 2 : ℝ) * ε ^ 2 * U om ^ 2 -
        (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * B om ^ 2) ∂stdWienerInfinitePi =
      1 + ε ^ 2 * ((1 / 2 : ℝ) * ∫ om, U om ^ 2 ∂stdWienerInfinitePi) -
      (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * (M + R₀) := by
    have hm1 : Integrable (fun om ↦ (1 : ℝ) + ε * U om) stdWienerInfinitePi :=
      (integrable_const 1).add (hU1_i.const_mul ε)
    have hm2 : Integrable (fun om ↦ (1 / 2 : ℝ) * ε ^ 2 * U om ^ 2) stdWienerInfinitePi :=
      hU2_sq_i.const_mul ((1 / 2 : ℝ) * ε ^ 2)
    have hm12 : Integrable (fun om ↦ 1 + ε * U om + (1 / 2 : ℝ) * ε ^ 2 * U om ^ 2)
        stdWienerInfinitePi := hm1.add hm2
    have hm3 : Integrable (fun om ↦ (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * B om ^ 2)
        stdWienerInfinitePi := hB2.1.const_mul ((1 / 2 : ℝ) * θ ^ 2 * ε ^ 2)
    rw [integral_sub hm12 hm3, integral_add hm1 hm2,
      integral_add (integrable_const 1) (hU1_i.const_mul ε),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_kpzBlock_eq_zero hρ hM_pos.le, hB2.2]
    dsimp only [L]; ring
  have hsplit : (∫ om, Real.cos (θ * ε * B om) * Real.exp (ε * U om) ∂stdWienerInfinitePi) -
      (1 + (kpzC1 ρ - (1 / 2 : ℝ) * θ ^ 2) * ε ^ 2 * M) =
      (∫ om, E om ∂stdWienerInfinitePi) +
      ε ^ 2 * ((1 / 2 : ℝ) * (∫ om, U om ^ 2 ∂stdWienerInfinitePi) - kpzC1 ρ * M) -
      (1 / 2 : ℝ) * θ ^ 2 * R₀ * ε ^ 2 := by
    have hE_eq : ∫ om, E om ∂stdWienerInfinitePi =
        (∫ om, Real.cos (θ * ε * B om) * Real.exp (ε * U om) ∂stdWienerInfinitePi) -
        ∫ om, (1 + ε * U om + (1 / 2 : ℝ) * ε ^ 2 * U om ^ 2 -
          (1 / 2 : ℝ) * θ ^ 2 * ε ^ 2 * B om ^ 2) ∂stdWienerInfinitePi :=
      integral_sub hlhs_i hmain_i
    rw [hE_eq, hmain_val]; ring
  rw [hsplit]
  have hvar := abs_half_integral_kpzBlock_sq_sub_le hρ hR₀ hM hsupp hbd hMR
  have ht_var : |ε ^ 2 * ((1 / 2 : ℝ) * (∫ om, U om ^ 2 ∂stdWienerInfinitePi) - kpzC1 ρ * M)| ≤
      4 * R₀ ^ 4 * M_K ^ 2 * ε ^ 2 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hε)]
    have := mul_le_mul_of_nonneg_left hvar (sq_nonneg ε)
    linarith
  have ht_R₀ : |(1 / 2 : ℝ) * θ ^ 2 * R₀ * ε ^ 2| ≤ ((1 / 2 : ℝ) * θ ^ 2 * R₀) * ε ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
  have htri1 := abs_sub
    ((∫ om, E om ∂stdWienerInfinitePi) +
      ε ^ 2 * ((1 / 2 : ℝ) * (∫ om, U om ^ 2 ∂stdWienerInfinitePi) - kpzC1 ρ * M))
    ((1 / 2 : ℝ) * θ ^ 2 * R₀ * ε ^ 2)
  have htri2 := abs_add_le (∫ om, E om ∂stdWienerInfinitePi)
    (ε ^ 2 * ((1 / 2 : ℝ) * (∫ om, U om ^ 2 ∂stdWienerInfinitePi) - kpzC1 ρ * M))
  have hnn1 : 0 ≤ 4 * R₀ ^ 4 * M_K ^ 2 + (1 / 2 : ℝ) * θ ^ 2 * R₀ := by positivity
  have hnn2 : 0 ≤ 6 * K_e + (1 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 2 * K_e) := by
    dsimp only [K_e, K_b]; positivity
  have hnn3 : 0 ≤ (3 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 24 * K_e) +
      (Real.exp 1 / 24) * θ ^ 4 * (4 * K_b) := by
    dsimp only [K_e, K_b]; positivity
  have hc1_le : 4 * R₀ ^ 4 * M_K ^ 2 + (1 / 2 : ℝ) * θ ^ 2 * R₀ ≤ C₀ := by
    dsimp only [C₀]; linarith
  have hc2_le : 6 * K_e + (1 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 2 * K_e) ≤ C₀ := by
    dsimp only [C₀]; linarith
  have hc3_le : (3 / 4 : ℝ) * θ ^ 2 * (4 * K_b + 24 * K_e) +
      (Real.exp 1 / 24) * θ ^ 4 * (4 * K_b) ≤ C₀ := by
    dsimp only [C₀]; linarith
  have ha1 := mul_le_mul_of_nonneg_right hc1_le (sq_nonneg ε)
  have ha2 := mul_le_mul_of_nonneg_right hc2_le (by positivity : 0 ≤ ε ^ 3 * (Real.sqrt M) ^ 3)
  have ha3 := mul_le_mul_of_nonneg_right hc3_le (by positivity : 0 ≤ ε ^ 4 * M ^ 2)
  linarith

/-- Sub-Gaussian MGF bound for the sum of $N$ disjoint gap integrals
$I_{\mathrm{gap}}(\gamma) = \sum_{j=0}^{N-1} \varepsilon U_{R_0}(\theta_{jL + M}\gamma)$
when $M \ge R_0$ and $L = M + R_0$. -/
public theorem integral_exp_gap_sum_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ M_K : ℝ} (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M_K)
    (hsupp : ∀ τ : ℝ, ∀ y : Fin 1 → ℝ, R₀ ≤ |τ| → mollCov ρ (τ, y) = 0)
    (hbd : ∀ z, |mollCov ρ z| ≤ M_K) {M ε : ℝ} (hMR : R₀ ≤ M) (hε : 0 < ε) (N : ℕ) (lam : ℝ) :
    let L : ℝ := M + R₀
    Integrable (fun om ↦ Real.exp (lam * ∑ j : Fin N,
        ε * kpzBlock ρ R₀ (shiftPath ((j : ℝ) * L + M).toNNReal (gluedWienerPath om))))
      stdWienerInfinitePi ∧
    ∫ om, Real.exp (lam * ∑ j : Fin N,
        ε * kpzBlock ρ R₀ (shiftPath ((j : ℝ) * L + M).toNNReal (gluedWienerPath om)))
        ∂stdWienerInfinitePi ≤
      Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * lam ^ 2 * ε ^ 2 * (N : ℝ)) := by
  intro L
  have hM0 : 0 ≤ M := by linarith
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  let a : Fin N → ℝ≥0 := fun j ↦ ((j : ℝ) * L + M).toNNReal
  let b : Fin N → ℝ≥0 := fun j ↦ ((j : ℝ) * L + M + 2 * R₀).toNNReal
  have hab : ∀ j : Fin N, a j ≤ b j := fun j ↦
    Real.toNNReal_le_toNNReal (by linarith)
  have hsep : ∀ i j : Fin N, i < j → b i ≤ a j := fun i j hij ↦ by
    refine Real.toNNReal_le_toNNReal ?_
    have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have h2 : ((i : ℝ) + 1) * L ≤ (j : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
    dsimp only [L] at h2 ⊢; linarith
  have hba : ∀ j : Fin N, b j - a j = (2 * R₀).toNNReal := fun j ↦ by
    have h1 : 0 ≤ (j : ℝ) * L + M := by positivity
    dsimp only [a, b]
    rw [Real.toNNReal_add h1 (by linarith : (0 : ℝ) ≤ 2 * R₀), add_tsub_cancel_left]
  let F : Fin N → C(ℝ≥0, ℝ) → ℝ := fun _ γ ↦ Real.exp (lam * (ε * kpzBlock ρ R₀ γ))
  have hF_m : ∀ j, Measurable (F j) := fun _ ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.mul (kpzBlock_continuous hρ R₀).measurable))
  have hG_bd : ∀ γ : C(ℝ≥0, ℝ), |ε * kpzBlock ρ R₀ γ| ≤ 2 * R₀ ^ 2 * M_K * ε := fun γ ↦ by
    rw [abs_mul, abs_of_pos hε]
    calc ε * |kpzBlock ρ R₀ γ| ≤ ε * (2 * R₀ * M_K * R₀) :=
          mul_le_mul_of_nonneg_left (abs_kpzBlock_le hρ (by linarith) hM hsupp hbd (by linarith) γ)
            hε.le
      _ = 2 * R₀ ^ 2 * M_K * ε := by ring
  have hF_int : ∀ j : Fin N, Integrable (fun om ↦
      F j (truncPath (b j - a j) (gluedWienerPath om))) stdWienerInfinitePi := fun j ↦ by
    refine Integrable.of_bound
      ((hF_m j).comp
        ((measurable_truncPath _).comp measurable_gluedWienerPath)).aestronglyMeasurable
      (Real.exp (|lam| * (2 * R₀ ^ 2 * M_K * ε))) (.of_forall fun om ↦ ?_)
    dsimp only [F]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    calc lam * (ε * kpzBlock ρ R₀ _) ≤ |lam * (ε * kpzBlock ρ R₀ _)| := le_abs_self _
      _ = |lam| * |ε * kpzBlock ρ R₀ _| := abs_mul _ _
      _ ≤ |lam| * (2 * R₀ ^ 2 * M_K * ε) := mul_le_mul_of_nonneg_left (hG_bd _) (abs_nonneg _)
  have hprod_eq : (fun om ↦ Real.exp (lam * ∑ j : Fin N,
        ε * kpzBlock ρ R₀ (shiftPath ((j : ℝ) * L + M).toNNReal (gluedWienerPath om)))) =
      fun om ↦ ∏ j : Fin N,
        F j (truncPath (b j - a j) (shiftPath (a j) (gluedWienerPath om))) := funext fun om ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [F]; congr 3
    rw [hba j]
    have h2R : (2 * R₀ : ℝ) = R₀ + R₀ := by ring
    rw [h2R, kpzBlock_trunc (by linarith) (by linarith) hsupp]
  rw [hprod_eq]
  refine ⟨integrable_prod_disjoint_blocks hab hsep hF_m hF_int, ?_⟩
  rw [integral_prod_disjoint_blocks hab hsep hF_m hF_int]
  have hsingle : ∀ j : Fin N, ∫ om, F j (truncPath (b j - a j) (gluedWienerPath om))
      ∂stdWienerInfinitePi ≤ Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * lam ^ 2 * ε ^ 2) := fun j ↦ by
    have heq : (fun om ↦ F j (truncPath (b j - a j) (gluedWienerPath om))) =
        fun om ↦ Real.exp (lam * (ε * kpzBlock ρ R₀ (gluedWienerPath om))) := funext fun om ↦ by
      dsimp only [F]; rw [hba j]
      have h2R : (2 * R₀ : ℝ) = R₀ + R₀ := by ring
      rw [h2R, kpzBlock_trunc (by linarith) (by linarith) hsupp]
    rw [heq]
    have hmean0 : ∫ om, ε * kpzBlock ρ R₀ (gluedWienerPath om) ∂stdWienerInfinitePi = 0 := by
      rw [integral_const_mul, integral_kpzBlock_eq_zero hρ (by linarith), mul_zero]
    have hhoeff := integral_exp_mul_le_of_bounded_zero_mean
      (by positivity : 0 ≤ 2 * R₀ ^ 2 * M_K * ε)
      (measurable_const.mul ((kpzBlock_continuous hρ R₀).measurable.comp
        measurable_gluedWienerPath)).aestronglyMeasurable
      (fun om ↦ hG_bd (gluedWienerPath om)) hmean0 lam
    refine hhoeff.trans_eq ?_
    congr 1; ring
  calc ∏ j : Fin N, ∫ om, F j (truncPath (b j - a j) (gluedWienerPath om)) ∂stdWienerInfinitePi
      ≤ ∏ _j : Fin N, Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * lam ^ 2 * ε ^ 2) :=
        Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
          fun j _ ↦ hsingle j
    _ = Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * lam ^ 2 * ε ^ 2) ^ N := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = Real.exp (2 * R₀ ^ 4 * M_K ^ 2 * lam ^ 2 * ε ^ 2 * (N : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

end SingleBlockAndStripping

end ProbabilityTheory.KpzColeHopf
