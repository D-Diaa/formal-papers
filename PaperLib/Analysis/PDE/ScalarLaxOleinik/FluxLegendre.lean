module

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Superlinear $C^2$ Flux Modification and Explicit 1D Legendre Transform

Provides two foundational tools for one-dimensional scalar conservation laws
$\partial_t u + \partial_x(f(u)) = 0$ with a strictly convex $C^2$ flux $f : \mathbb{R} \to
\mathbb{R}$ (allowing degenerate second derivative $f''(u) = 0$ at isolated points, e.g.
$f(u) = |u|^{q+1}/(q+1)$ for $q \in [1, 2)$):

1. A $C^2$ strictly convex superlinear modification `TauCeti.PDE.modifiedSuperlinearFlux` agreeing
   with $f$ on $[-R, R]$, whose derivative is a homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$.
2. The explicit one-dimensional Legendre–Fenchel transform `TauCeti.PDE.scalarLegendre`
   $f^*(v) = v (f')^{-1}(v) - f((f')^{-1}(v))$, bridged to `TauCeti.PDE.legendreHamiltonian`,
   with strict Fenchel–Young characterization, $C^1$ regularity, strict convexity, and
   superlinear affine lower bounds.

## Main declarations

* `TauCeti.PDE.modifiedSuperlinearFlux`: $C^2$ strictly convex superlinear modification of $f$
  agreeing with $f$ on $[-R, R]$, with `modifiedSuperlinearFlux_eq_of_mem_Icc`,
  `contDiff_modifiedSuperlinearFlux`, `deriv_modifiedSuperlinearFlux_eq_of_mem_Icc`,
  `strictMono_deriv_modifiedSuperlinearFlux`, `strictConvexOn_modifiedSuperlinearFlux`,
  `tendsto_deriv_modifiedSuperlinearFlux_atTop`, and `tendsto_deriv_modifiedSuperlinearFlux_atBot`.
* `TauCeti.PDE.scalarFluxDerivInv` and `TauCeti.PDE.scalarFluxDerivHomeomorph`: the continuous
  strictly increasing inverse $(f')^{-1} : \mathbb{R} \to \mathbb{R}$ and homeomorphism
  $\mathbb{R} \simeq_t \mathbb{R}$.
* `TauCeti.PDE.scalarLegendre`: explicit Legendre transform $f^*(v)$, with
  `mul_sub_lt_scalarLegendre_of_ne`, `mul_sub_le_scalarLegendre`,
  `mul_sub_eq_scalarLegendre_iff`, `scalarLegendre_eq_legendreHamiltonian`,
  `hasDerivAt_scalarLegendre`, `deriv_scalarLegendre`, `contDiff_scalarLegendre`,
  `strictConvexOn_scalarLegendre`, `exists_linear_le_scalarLegendre`,
  `bddBelow_range_scalarLegendre`, and `mul_deriv_sub_scalarLegendre`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology
open scoped RealInnerProductSpace

/-! ### Section 1: Superlinear $C^2$ Flux Modification -/

section FluxModification

/-- Superlinear strictly convex $C^2$ modification of a flux `f : ℝ → ℝ` outside `[-R, R]`,
obtained by gluing cubic extensions matching `f`, `f'`, and `f''` at `-R` and `R`. -/
def modifiedSuperlinearFlux (f : ℝ → ℝ) (R u : ℝ) : ℝ :=
  if u < -R then
    f (-R) + deriv f (-R) * (u + R) + (1 / 2 : ℝ) * deriv (deriv f) (-R) * (u + R) ^ 2 -
      (1 / 3 : ℝ) * (u + R) ^ 3
  else if u ≤ R then
    f u
  else
    f R + deriv f R * (u - R) + (1 / 2 : ℝ) * deriv (deriv f) R * (u - R) ^ 2 +
      (1 / 3 : ℝ) * (u - R) ^ 3

/-- Definitional formula for `modifiedSuperlinearFlux`. -/
theorem modifiedSuperlinearFlux_def (f : ℝ → ℝ) (R u : ℝ) :
    modifiedSuperlinearFlux f R u =
      if u < -R then
        f (-R) + deriv f (-R) * (u + R) + (1 / 2 : ℝ) * deriv (deriv f) (-R) * (u + R) ^ 2 -
          (1 / 3 : ℝ) * (u + R) ^ 3
      else if u ≤ R then
        f u
      else
        f R + deriv f R * (u - R) + (1 / 2 : ℝ) * deriv (deriv f) R * (u - R) ^ 2 +
          (1 / 3 : ℝ) * (u - R) ^ 3 :=
  rfl

/-- `modifiedSuperlinearFlux f R` agrees with `f` on `[-R, R]`. -/
theorem modifiedSuperlinearFlux_eq_of_mem_Icc {f : ℝ → ℝ} {R u : ℝ} (hu : u ∈ Icc (-R) R) :
    modifiedSuperlinearFlux f R u = f u := by
  simp only [modifiedSuperlinearFlux_def, not_lt.mpr hu.1, hu.2, ↓reduceIte]

private def modifiedSuperlinearFluxDeriv (f : ℝ → ℝ) (R u : ℝ) : ℝ :=
  if u < -R then
    deriv f (-R) + deriv (deriv f) (-R) * (u + R) - (u + R) ^ 2
  else if u ≤ R then
    deriv f u
  else
    deriv f R + deriv (deriv f) R * (u - R) + (u - R) ^ 2

private def modifiedSuperlinearFluxDeriv2 (f : ℝ → ℝ) (R u : ℝ) : ℝ :=
  if u < -R then
    deriv (deriv f) (-R) - 2 * (u + R)
  else if u ≤ R then
    deriv (deriv f) u
  else
    deriv (deriv f) R + 2 * (u - R)

private lemma hasDerivAt_leftPoly (f : ℝ → ℝ) (R u : ℝ) :
    HasDerivAt
      (fun v ↦ f (-R) + deriv f (-R) * (v + R) +
        (1 / 2 : ℝ) * deriv (deriv f) (-R) * (v + R) ^ 2 - (1 / 3 : ℝ) * (v + R) ^ 3)
      (deriv f (-R) + deriv (deriv f) (-R) * (u + R) - (u + R) ^ 2) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ v + R) 1 u := (hasDerivAt_id u).add_const R
  have h2 : HasDerivAt (fun v : ℝ ↦ (v + R) ^ 2) (2 * (u + R) ^ 1 * 1) u := h1.pow 2
  have h3 : HasDerivAt (fun v : ℝ ↦ (v + R) ^ 3) (3 * (u + R) ^ 2 * 1) u := h1.pow 3
  have hall := (((hasDerivAt_const u (f (-R))).add (h1.const_mul (deriv f (-R)))).add
    (h2.const_mul ((1 / 2 : ℝ) * deriv (deriv f) (-R)))).sub (h3.const_mul (1 / 3 : ℝ))
  convert hall using 1
  ring

private lemma hasDerivAt_rightPoly (f : ℝ → ℝ) (R u : ℝ) :
    HasDerivAt
      (fun v ↦ f R + deriv f R * (v - R) +
        (1 / 2 : ℝ) * deriv (deriv f) R * (v - R) ^ 2 + (1 / 3 : ℝ) * (v - R) ^ 3)
      (deriv f R + deriv (deriv f) R * (u - R) + (u - R) ^ 2) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ v - R) 1 u := (hasDerivAt_id u).sub_const R
  have h2 : HasDerivAt (fun v : ℝ ↦ (v - R) ^ 2) (2 * (u - R) ^ 1 * 1) u := h1.pow 2
  have h3 : HasDerivAt (fun v : ℝ ↦ (v - R) ^ 3) (3 * (u - R) ^ 2 * 1) u := h1.pow 3
  have hall := (((hasDerivAt_const u (f R)).add (h1.const_mul (deriv f R))).add
    (h2.const_mul ((1 / 2 : ℝ) * deriv (deriv f) R))).add (h3.const_mul (1 / 3 : ℝ))
  convert hall using 1
  ring

private lemma hasDerivAt_leftPolyDeriv (f : ℝ → ℝ) (R u : ℝ) :
    HasDerivAt
      (fun v ↦ deriv f (-R) + deriv (deriv f) (-R) * (v + R) - (v + R) ^ 2)
      (deriv (deriv f) (-R) - 2 * (u + R)) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ v + R) 1 u := (hasDerivAt_id u).add_const R
  have h2 : HasDerivAt (fun v : ℝ ↦ (v + R) ^ 2) (2 * (u + R) ^ 1 * 1) u := h1.pow 2
  have hall := ((hasDerivAt_const u (deriv f (-R))).add
    (h1.const_mul (deriv (deriv f) (-R)))).sub h2
  convert hall using 1
  ring

private lemma hasDerivAt_rightPolyDeriv (f : ℝ → ℝ) (R u : ℝ) :
    HasDerivAt
      (fun v ↦ deriv f R + deriv (deriv f) R * (v - R) + (v - R) ^ 2)
      (deriv (deriv f) R + 2 * (u - R)) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ v - R) 1 u := (hasDerivAt_id u).sub_const R
  have h2 : HasDerivAt (fun v : ℝ ↦ (v - R) ^ 2) (2 * (u - R) ^ 1 * 1) u := h1.pow 2
  have hall := ((hasDerivAt_const u (deriv f R)).add
    (h1.const_mul (deriv (deriv f) R))).add h2
  convert hall using 1
  ring

private lemma hasDerivAt_piecewise_two_knots {gL gM gR g' : ℝ → ℝ} {a b u : ℝ} (hab : a < b)
    (hgL : ∀ v ≤ a, HasDerivAt gL (g' v) v)
    (hgM : ∀ v ∈ Icc a b, HasDerivAt gM (g' v) v)
    (hgR : ∀ v ≥ b, HasDerivAt gR (g' v) v)
    (hga : gL a = gM a) (hgb : gM b = gR b) :
    HasDerivAt (fun v ↦ if v < a then gL v else if v ≤ b then gM v else gR v) (g' u) u := by
  by_cases hua : u < a
  · refine (hgL u hua.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hua] with v (hv : v < a)
    simp only [hv, ↓reduceIte]
  · push Not at hua
    rcases eq_or_lt_of_le hua with rfl | hlt_a
    · have hleft : HasDerivWithinAt
          (fun v ↦ if v < a then gL v else if v ≤ b then gM v else gR v) (g' a) (Iic a) a := by
        refine (hgL a le_rfl).hasDerivWithinAt.congr (fun v hv ↦ ?_) ?_
        · rcases eq_or_lt_of_le (mem_Iic.mp hv) with rfl | hlt
          · simp only [lt_irrefl, hab.le, ↓reduceIte, hga]
          · simp only [hlt, ↓reduceIte]
        · simp only [lt_irrefl, hab.le, ↓reduceIte, hga]
      have hright : HasDerivWithinAt
          (fun v ↦ if v < a then gL v else if v ≤ b then gM v else gR v) (g' a) (Icc a b) a := by
        refine (hgM a ⟨le_rfl, hab.le⟩).hasDerivWithinAt.congr (fun v hv ↦ ?_) ?_
        · simp only [not_lt.mpr hv.1, hv.2, ↓reduceIte]
        · simp only [lt_irrefl, hab.le, ↓reduceIte]
      have hsub : Iic b ⊆ Iic a ∪ Icc a b := fun v hv ↦ by
        rcases le_total v a with hva | hav
        · exact Or.inl hva
        · exact Or.inr ⟨hav, hv⟩
      exact ((hleft.union hright).mono hsub).hasDerivAt (Iic_mem_nhds hab)
    · by_cases hub : u < b
      · refine (hgM u ⟨hlt_a.le, hub.le⟩).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hlt_a hub] with v hv
        simp only [not_lt.mpr hv.1.le, hv.2.le, ↓reduceIte]
      · push Not at hub
        rcases eq_or_lt_of_le hub with rfl | hgt_b
        · have hleft : HasDerivWithinAt
              (fun v ↦ if v < a then gL v else if v ≤ b then gM v else gR v)
              (g' b) (Icc a b) b := by
            refine (hgM b ⟨hab.le, le_rfl⟩).hasDerivWithinAt.congr (fun v hv ↦ ?_) ?_
            · simp only [not_lt.mpr hv.1, hv.2, ↓reduceIte]
            · simp only [not_lt.mpr hab.le, le_rfl, ↓reduceIte]
          have hright : HasDerivWithinAt
              (fun v ↦ if v < a then gL v else if v ≤ b then gM v else gR v)
              (g' b) (Ici b) b := by
            refine (hgR b le_rfl).hasDerivWithinAt.congr (fun v hv ↦ ?_) ?_
            · rcases eq_or_lt_of_le (mem_Ici.mp hv) with rfl | hgt
              · simp only [not_lt.mpr hab.le, le_rfl, ↓reduceIte, hgb]
              · simp only [not_lt.mpr (hab.le.trans hgt.le), not_le.mpr hgt, ↓reduceIte]
            · simp only [not_lt.mpr hab.le, le_rfl, ↓reduceIte, hgb]
          have hsub : Ici a ⊆ Icc a b ∪ Ici b := fun v hv ↦ by
            rcases le_total v b with hvb | hbv
            · exact Or.inl ⟨hv, hvb⟩
            · exact Or.inr hbv
          exact ((hleft.union hright).mono hsub).hasDerivAt (Ici_mem_nhds hab)
        · refine (hgR u hgt_b.le).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hgt_b] with v (hv : b < v)
          simp only [not_lt.mpr (hab.le.trans hv.le), not_le.mpr hv, ↓reduceIte]

private lemma hasDerivAt_modifiedSuperlinearFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    HasDerivAt (modifiedSuperlinearFlux f R) (modifiedSuperlinearFluxDeriv f R u) u := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hlt : -R < R := by linarith
  refine hasDerivAt_piecewise_two_knots hlt ?_ ?_ ?_ (by ring) (by ring)
  · intro v hv
    rcases eq_or_lt_of_le hv with rfl | hlt_v
    · simpa [modifiedSuperlinearFluxDeriv, hlt.le] using hasDerivAt_leftPoly f R (-R)
    · simpa [modifiedSuperlinearFluxDeriv, hlt_v] using hasDerivAt_leftPoly f R v
  · intro v hv
    simpa [modifiedSuperlinearFluxDeriv, not_lt.mpr hv.1, hv.2] using (hf1 v).hasDerivAt
  · intro v hv
    rcases eq_or_lt_of_le hv with rfl | hgt_v
    · simpa [modifiedSuperlinearFluxDeriv, not_lt.mpr hlt.le] using hasDerivAt_rightPoly f R R
    · simpa [modifiedSuperlinearFluxDeriv, not_lt.mpr (hlt.le.trans hgt_v.le), not_le.mpr hgt_v]
        using hasDerivAt_rightPoly f R v

private lemma hasDerivAt_modifiedSuperlinearFluxDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {R : ℝ} (hR : 0 < R) (u : ℝ) :
    HasDerivAt (modifiedSuperlinearFluxDeriv f R) (modifiedSuperlinearFluxDeriv2 f R u) u := by
  have hf' : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp hf).2.2.differentiable one_ne_zero
  have hlt : -R < R := by linarith
  refine hasDerivAt_piecewise_two_knots hlt ?_ ?_ ?_ (by ring) (by ring)
  · intro v hv
    rcases eq_or_lt_of_le hv with rfl | hlt_v
    · simpa [modifiedSuperlinearFluxDeriv2, hlt.le] using hasDerivAt_leftPolyDeriv f R (-R)
    · simpa [modifiedSuperlinearFluxDeriv2, hlt_v] using hasDerivAt_leftPolyDeriv f R v
  · intro v hv
    simpa [modifiedSuperlinearFluxDeriv2, not_lt.mpr hv.1, hv.2] using (hf' v).hasDerivAt
  · intro v hv
    rcases eq_or_lt_of_le hv with rfl | hgt_v
    · simpa [modifiedSuperlinearFluxDeriv2, not_lt.mpr hlt.le] using hasDerivAt_rightPolyDeriv f R R
    · simpa [modifiedSuperlinearFluxDeriv2, not_lt.mpr (hlt.le.trans hgt_v.le), not_le.mpr hgt_v]
        using hasDerivAt_rightPolyDeriv f R v

private lemma continuous_modifiedSuperlinearFluxDeriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {R : ℝ} (hR : 0 < R) :
    Continuous (modifiedSuperlinearFluxDeriv2 f R) := by
  have hf'' : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp hf).2.2.continuous_deriv le_rfl
  have hlt : -R < R := by linarith
  have hright : Continuous (fun u ↦ if u ≤ R then deriv (deriv f) u
      else deriv (deriv f) R + 2 * (u - R)) :=
    Continuous.if_le hf'' (by fun_prop) continuous_id continuous_const fun u hu ↦ by
      rw [hu]; ring
  have heq : modifiedSuperlinearFluxDeriv2 f R = fun u ↦
      if u ≤ -R then deriv (deriv f) (-R) - 2 * (u + R)
      else if u ≤ R then deriv (deriv f) u
      else deriv (deriv f) R + 2 * (u - R) := by
    ext u
    rw [modifiedSuperlinearFluxDeriv2]
    rcases lt_trichotomy u (-R) with h1 | rfl | h2
    · simp only [h1, h1.le, ↓reduceIte]
    · simp only [lt_irrefl, le_rfl, hlt.le, ↓reduceIte]; ring
    · simp only [not_lt.mpr h2.le, not_le.mpr h2, ↓reduceIte]
  rw [heq]
  exact Continuous.if_le (by fun_prop) hright continuous_id continuous_const fun u hu ↦ by
    simp only [hu, hlt.le, ↓reduceIte]; ring

/-- The modified flux `modifiedSuperlinearFlux f R` is of class $C^2(\mathbb{R})$. -/
theorem contDiff_modifiedSuperlinearFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 2 (modifiedSuperlinearFlux f R) := by
  have hd1 : deriv (modifiedSuperlinearFlux f R) = modifiedSuperlinearFluxDeriv f R :=
    funext fun u ↦ (hasDerivAt_modifiedSuperlinearFlux hf hR u).deriv
  have hd2 : deriv (modifiedSuperlinearFluxDeriv f R) = modifiedSuperlinearFluxDeriv2 f R :=
    funext fun u ↦ (hasDerivAt_modifiedSuperlinearFluxDeriv hf hR u).deriv
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_modifiedSuperlinearFlux hf hR u).differentiableAt, by simp, ?_⟩
  rw [hd1]
  change ContDiff ℝ 1 (modifiedSuperlinearFluxDeriv f R)
  rw [contDiff_one_iff_deriv]
  exact ⟨fun u ↦ (hasDerivAt_modifiedSuperlinearFluxDeriv hf hR u).differentiableAt,
    hd2.symm ▸ continuous_modifiedSuperlinearFluxDeriv2 hf hR⟩

/-- The derivative of `modifiedSuperlinearFlux f R` agrees with `deriv f` on `[-R, R]`. -/
theorem deriv_modifiedSuperlinearFlux_eq_of_mem_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {R u : ℝ} (hR : 0 < R) (hu : u ∈ Icc (-R) R) :
    deriv (modifiedSuperlinearFlux f R) u = deriv f u := by
  rw [(hasDerivAt_modifiedSuperlinearFlux hf hR u).deriv, modifiedSuperlinearFluxDeriv]
  simp only [not_lt.mpr hu.1, hu.2, ↓reduceIte]

/-- If `f` is $C^2$ and strictly convex on `ℝ`, then `deriv (deriv f) u ≥ 0` everywhere. -/
theorem deriv_deriv_nonneg_of_strictConvexOn {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) (u : ℝ) : 0 ≤ deriv (deriv f) u := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hmono : Monotone (deriv f) := fun a b hab ↦
    (hfc.strictMonoOn_deriv (fun x _ ↦ hf1 x)).monotoneOn (mem_univ a) (mem_univ b) hab
  have hd : HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    ((contDiff_succ_iff_deriv.mp hf).2.2.differentiable one_ne_zero u).hasDerivAt
  have hnn : ∀ᶠ t in 𝓝[>] u, 0 ≤ slope (deriv f) u t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : u < t)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono ht.le)) (sub_pos.mpr ht).le
  exact ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsWithin_mono u fun _ h ↦ ne_of_gt h)) hnn

/-- For a strictly convex $C^2$ flux `f` and `R > 0`, `deriv (modifiedSuperlinearFlux f R)` is
strictly increasing on `ℝ`. -/
theorem strictMono_deriv_modifiedSuperlinearFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {R : ℝ} (hR : 0 < R) :
    StrictMono (deriv (modifiedSuperlinearFlux f R)) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hmono_f' : StrictMono (deriv f) := fun a b hab ↦
    hfc.strictMonoOn_deriv (fun x _ ↦ hf1 x) (mem_univ a) (mem_univ b) hab
  have hdd_neg : 0 ≤ deriv (deriv f) (-R) := deriv_deriv_nonneg_of_strictConvexOn hf hfc (-R)
  have hdd_pos : 0 ≤ deriv (deriv f) R := deriv_deriv_nonneg_of_strictConvexOn hf hfc R
  have hd : deriv (modifiedSuperlinearFlux f R) = modifiedSuperlinearFluxDeriv f R :=
    funext fun u ↦ (hasDerivAt_modifiedSuperlinearFlux hf hR u).deriv
  rw [hd]
  have hL : ∀ {a b : ℝ}, a < b → b ≤ -R →
      modifiedSuperlinearFluxDeriv f R a < modifiedSuperlinearFluxDeriv f R b := by
    intro a b hab hb
    have ha : a < -R := hab.trans_le hb
    have hval_b : modifiedSuperlinearFluxDeriv f R b =
        deriv f (-R) + deriv (deriv f) (-R) * (b + R) - (b + R) ^ 2 := by
      rcases eq_or_lt_of_le hb with rfl | hblt
      · simp [modifiedSuperlinearFluxDeriv, (by linarith : -R ≤ R)]
      · simp [modifiedSuperlinearFluxDeriv, hblt]
    rw [modifiedSuperlinearFluxDeriv, ite_eq_left_iff.mpr fun h ↦ absurd ha h, hval_b]
    nlinarith [sq_nonneg (b + R), sq_nonneg (a + R)]
  have hM : ∀ {a b : ℝ}, -R ≤ a → a < b → b ≤ R →
      modifiedSuperlinearFluxDeriv f R a < modifiedSuperlinearFluxDeriv f R b := by
    intro a b ha hab hb
    simp only [modifiedSuperlinearFluxDeriv, not_lt.mpr ha, hab.le.trans hb,
      not_lt.mpr (ha.trans hab.le), hb, ↓reduceIte]
    exact hmono_f' hab
  have hR_step : ∀ {a b : ℝ}, R ≤ a → a < b →
      modifiedSuperlinearFluxDeriv f R a < modifiedSuperlinearFluxDeriv f R b := by
    intro a b ha hab
    have hb : R < b := ha.trans_lt hab
    have hval_a : modifiedSuperlinearFluxDeriv f R a =
        deriv f R + deriv (deriv f) R * (a - R) + (a - R) ^ 2 := by
      rcases eq_or_lt_of_le ha with rfl | hagt
      · simp [modifiedSuperlinearFluxDeriv, not_lt.mpr (by linarith : -R ≤ R)]
      · simp [modifiedSuperlinearFluxDeriv, not_lt.mpr (by linarith : -R ≤ a), not_le.mpr hagt]
    rw [hval_a, modifiedSuperlinearFluxDeriv]
    simp only [not_lt.mpr (by linarith : -R ≤ b), not_le.mpr hb, ↓reduceIte]
    nlinarith [sq_nonneg (a - R), sq_nonneg (b - R)]
  intro a b hab
  rcases le_total b (-R) with hb1 | hb1
  · exact hL hab hb1
  · rcases lt_or_ge a (-R) with ha1 | ha1
    · rcases le_total b R with hb2 | hb2
      · rcases eq_or_lt_of_le hb1 with rfl | hb1'
        · exact hL hab le_rfl
        · exact (hL ha1 le_rfl).trans (hM le_rfl hb1' hb2)
      · rcases eq_or_lt_of_le hb2 with rfl | hb2'
        · exact (hL ha1 le_rfl).trans (hM le_rfl (by linarith) le_rfl)
        · exact ((hL ha1 le_rfl).trans (hM le_rfl (by linarith) le_rfl)).trans
            (hR_step le_rfl hb2')
    · rcases le_total b R with hb2 | hb2
      · exact hM ha1 hab hb2
      · rcases lt_or_ge a R with ha2 | ha2
        · rcases eq_or_lt_of_le hb2 with rfl | hb2'
          · exact hM ha1 hab le_rfl
          · exact (hM ha1 ha2 le_rfl).trans (hR_step le_rfl hb2')
        · exact hR_step ha2 hab

/-- `modifiedSuperlinearFlux f R` is strictly convex on `ℝ`. -/
theorem strictConvexOn_modifiedSuperlinearFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {R : ℝ} (hR : 0 < R) :
    StrictConvexOn ℝ univ (modifiedSuperlinearFlux f R) :=
  (strictMono_deriv_modifiedSuperlinearFlux hf hfc hR).strictConvexOn_univ_of_deriv
    (contDiff_modifiedSuperlinearFlux hf hR).continuous

/-- The derivative of `modifiedSuperlinearFlux f R` diverges to `+∞` as `u → +∞`. -/
theorem tendsto_deriv_modifiedSuperlinearFlux_atTop {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {R : ℝ} (hR : 0 < R) :
    Tendsto (deriv (modifiedSuperlinearFlux f R)) atTop atTop := by
  have hdd : 0 ≤ deriv (deriv f) R := deriv_deriv_nonneg_of_strictConvexOn hf hfc R
  have hlin : Tendsto (fun u : ℝ ↦ deriv f R + (u - R)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (deriv f R)
      (tendsto_atTop_add_const_right atTop (-R) tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_gt_atTop (R + 1)] with u hu
  rw [(hasDerivAt_modifiedSuperlinearFlux hf hR u).deriv, modifiedSuperlinearFluxDeriv]
  simp only [not_lt.mpr (by linarith : -R ≤ u), not_le.mpr (by linarith : R < u), ↓reduceIte]
  have h1 : 0 ≤ deriv (deriv f) R * (u - R) := mul_nonneg hdd (by linarith)
  nlinarith

/-- The derivative of `modifiedSuperlinearFlux f R` diverges to `-∞` as `u → -∞`. -/
theorem tendsto_deriv_modifiedSuperlinearFlux_atBot {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {R : ℝ} (hR : 0 < R) :
    Tendsto (deriv (modifiedSuperlinearFlux f R)) atBot atBot := by
  have hdd : 0 ≤ deriv (deriv f) (-R) := deriv_deriv_nonneg_of_strictConvexOn hf hfc (-R)
  have hlin : Tendsto (fun u : ℝ ↦ deriv f (-R) + (u + R)) atBot atBot :=
    tendsto_atBot_add_const_left atBot (deriv f (-R))
      (tendsto_atBot_add_const_right atBot R tendsto_id)
  refine tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [eventually_lt_atBot (-R - 1)] with u hu
  rw [(hasDerivAt_modifiedSuperlinearFlux hf hR u).deriv, modifiedSuperlinearFluxDeriv]
  simp only [show u < -R by linarith, ↓reduceIte]
  have h1 : deriv (deriv f) (-R) * (u + R) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdd (by linarith)
  nlinarith

end FluxModification

/-! ### Section 2: Explicit 1D Legendre Transform and Fenchel–Young Duality -/

section ScalarLegendre

/-- Two-sided inverse `(deriv f)⁻¹` of the derivative of a scalar flux `f : ℝ → ℝ`. -/
def scalarFluxDerivInv (f : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun (deriv f)

/-- Definitional formula for `scalarFluxDerivInv`. -/
theorem scalarFluxDerivInv_def (f : ℝ → ℝ) :
    scalarFluxDerivInv f = Function.invFun (deriv f) :=
  rfl

/-- For a $C^1$ flux whose derivative diverges to `±∞`, `deriv f` is surjective. -/
theorem surjective_deriv_of_tendsto {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    Function.Surjective (deriv f) :=
  (hf.continuous_deriv le_rfl).surjective hTop hBot

/-- For a $C^1$ strictly convex flux with surjective derivative, `deriv f` is bijective. -/
theorem bijective_deriv_of_strictConvex {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    Function.Bijective (deriv f) := by
  have hmono : StrictMono (deriv f) := fun a b hab ↦
    hfc.strictMonoOn_deriv (fun x _ ↦ hf.differentiable one_ne_zero x) (mem_univ a) (mem_univ b) hab
  exact ⟨hmono.injective, surjective_deriv_of_tendsto hf hTop hBot⟩

/-- Right-inverse cancellation `deriv f (scalarFluxDerivInv f v) = v`. -/
theorem deriv_scalarFluxDerivInv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (v : ℝ) :
    deriv f (scalarFluxDerivInv f v) = v :=
  Function.invFun_eq ((surjective_deriv_of_tendsto hf hTop hBot) v)

/-- Left-inverse cancellation `scalarFluxDerivInv f (deriv f u) = u`. -/
theorem scalarFluxDerivInv_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f) (u : ℝ) :
    scalarFluxDerivInv f (deriv f u) = u := by
  have hmono : StrictMono (deriv f) := fun a b hab ↦
    hfc.strictMonoOn_deriv (fun x _ ↦ hf.differentiable one_ne_zero x) (mem_univ a) (mem_univ b) hab
  exact Function.leftInverse_invFun hmono.injective u

/-- `scalarFluxDerivInv f` is strictly increasing on `ℝ`. -/
theorem strictMono_scalarFluxDerivInv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    StrictMono (scalarFluxDerivInv f) := by
  have hmono : StrictMono (deriv f) := fun a b hab ↦
    hfc.strictMonoOn_deriv (fun x _ ↦ hf.differentiable one_ne_zero x) (mem_univ a) (mem_univ b) hab
  intro v₁ v₂ hlt
  by_contra hle
  push Not at hle
  have hge := hmono.monotone hle
  rw [deriv_scalarFluxDerivInv hf hTop hBot v₂, deriv_scalarFluxDerivInv hf hTop hBot v₁] at hge
  linarith

/-- For a $C^1$ strictly convex flux `f`, `deriv f` is strictly increasing on `ℝ`. -/
theorem strictMono_deriv_of_strictConvexOn {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f) : StrictMono (deriv f) := by
  exact fun a b hab ↦
    hfc.strictMonoOn_deriv (fun x _ ↦ hf.differentiable one_ne_zero x) (mem_univ a) (mem_univ b) hab

/-- Homeomorphism `ℝ ≃ₜ ℝ` induced by `deriv f` for a superlinear strictly convex $C^1$ flux. -/
def scalarFluxDerivHomeomorph {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (deriv f) (strictMono_deriv_of_strictConvexOn hf hfc)
    (surjective_deriv_of_tendsto hf hTop hBot)).toHomeomorph

@[simp]
theorem scalarFluxDerivHomeomorph_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (u : ℝ) :
    scalarFluxDerivHomeomorph hf hfc hTop hBot u = deriv f u :=
  rfl

@[simp]
theorem scalarFluxDerivHomeomorph_symm_apply {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (v : ℝ) :
    (scalarFluxDerivHomeomorph hf hfc hTop hBot).symm v = scalarFluxDerivInv f v := by
  have h1 := (scalarFluxDerivHomeomorph hf hfc hTop hBot).apply_symm_apply v
  rw [scalarFluxDerivHomeomorph_apply] at h1
  have hinj := (bijective_deriv_of_strictConvex hf hfc hTop hBot).1
  exact hinj (h1.trans (deriv_scalarFluxDerivInv hf hTop hBot v).symm)

/-- Continuity of `scalarFluxDerivInv f` on `ℝ`. -/
theorem continuous_scalarFluxDerivInv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    Continuous (scalarFluxDerivInv f) := by
  have heq : scalarFluxDerivInv f = (scalarFluxDerivHomeomorph hf hfc hTop hBot).symm :=
    funext fun v ↦ (scalarFluxDerivHomeomorph_symm_apply hf hfc hTop hBot v).symm
  rw [heq]
  exact (scalarFluxDerivHomeomorph hf hfc hTop hBot).continuous_symm

/-- Explicit Legendre–Fenchel conjugate `f*(v) = v * (f')⁻¹(v) - f((f')⁻¹(v))` for a strictly
convex superlinear scalar flux `f : ℝ → ℝ`. -/
def scalarLegendre (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * scalarFluxDerivInv f v - f (scalarFluxDerivInv f v)

@[simp, grind =]
theorem scalarLegendre_apply (f : ℝ → ℝ) (v : ℝ) :
    scalarLegendre f v = v * scalarFluxDerivInv f v - f (scalarFluxDerivInv f v) :=
  rfl

/-- Strict convex first-order tangent inequality `f(u₀) + f'(u₀) * (u - u₀) < f(u)` for `u ≠ u₀`. -/
private lemma add_deriv_mul_sub_lt_of_strictConvexOn {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfc : StrictConvexOn ℝ univ f) {u₀ u : ℝ} (hne : u ≠ u₀) :
    f u₀ + deriv f u₀ * (u - u₀) < f u := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hfc.slope_lt_deriv (mem_univ u) (mem_univ u₀) hlt (hf u₀)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at h
    linarith
  · have h := hfc.deriv_lt_slope (mem_univ u₀) (mem_univ u) hgt (hf u₀)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at h
    linarith

/-- Strict Fenchel–Young inequality: `u * v - f u < scalarLegendre f v` whenever
`u ≠ scalarFluxDerivInv f v`. -/
theorem mul_sub_lt_scalarLegendre_of_ne {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {u v : ℝ} (hne : u ≠ scalarFluxDerivInv f v) :
    u * v - f u < scalarLegendre f v := by
  have ht := add_deriv_mul_sub_lt_of_strictConvexOn (hf.differentiable one_ne_zero) hfc hne
  rw [deriv_scalarFluxDerivInv hf hTop hBot v] at ht
  rw [scalarLegendre_apply]
  linarith

/-- Fenchel–Young inequality `u * v - f u ≤ scalarLegendre f v` for all `u, v ∈ ℝ`. -/
theorem mul_sub_le_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (u v : ℝ) :
    u * v - f u ≤ scalarLegendre f v := by
  rcases eq_or_ne u (scalarFluxDerivInv f v) with rfl | hne
  · rw [scalarLegendre_apply, mul_comm]
  · exact (mul_sub_lt_scalarLegendre_of_ne hf hfc hTop hBot hne).le

/-- Fenchel–Young equality holds if and only if `u = scalarFluxDerivInv f v`. -/
theorem mul_sub_eq_scalarLegendre_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (u v : ℝ) :
    u * v - f u = scalarLegendre f v ↔ u = scalarFluxDerivInv f v := by
  constructor
  · intro heq
    by_contra hne
    exact ne_of_lt (mul_sub_lt_scalarLegendre_of_ne hf hfc hTop hBot hne) heq
  · rintro rfl
    rw [scalarLegendre_apply, mul_comm]

/-- Bridge to `TauCeti.PDE.legendreHamiltonian`: `scalarLegendre f v = legendreHamiltonian f v`. -/
theorem scalarLegendre_eq_legendreHamiltonian {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (v : ℝ) :
    scalarLegendre f v = legendreHamiltonian f v := by
  rw [legendreHamiltonian_apply]
  have hinner : ∀ u : ℝ, ⟪v, u⟫ = u * v := fun _ ↦ rfl
  have hbdd : BddAbove (range fun u : ℝ ↦ ⟪v, u⟫ - f u) :=
    ⟨scalarLegendre f v, forall_mem_range.2 fun u ↦ by
      rw [hinner u]; exact mul_sub_le_scalarLegendre hf hfc hTop hBot u v⟩
  refine le_antisymm ?_ (ciSup_le fun u ↦ by
    rw [hinner u]; exact mul_sub_le_scalarLegendre hf hfc hTop hBot u v)
  have hle := le_ciSup hbdd (scalarFluxDerivInv f v)
  rw [hinner, mul_comm, ← scalarLegendre_apply] at hle
  exact hle

/-- Derivative of `scalarLegendre f`: `HasDerivAt (scalarLegendre f) (scalarFluxDerivInv f v) v`. -/
theorem hasDerivAt_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (v : ℝ) :
    HasDerivAt (scalarLegendre f) (scalarFluxDerivInv f v) v := by
  have hg_cont : Continuous (scalarFluxDerivInv f) :=
    continuous_scalarFluxDerivInv hf hfc hTop hBot
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hbound : ∀ w : ℝ,
      scalarFluxDerivInv f v * (w - v) ≤ scalarLegendre f w - scalarLegendre f v ∧
        scalarLegendre f w - scalarLegendre f v ≤ scalarFluxDerivInv f w * (w - v) := fun w ↦ by
    have h1 := mul_sub_le_scalarLegendre hf hfc hTop hBot (scalarFluxDerivInv f v) w
    have h2 := mul_sub_le_scalarLegendre hf hfc hTop hBot (scalarFluxDerivInv f w) v
    rw [scalarLegendre_apply] at h1 h2
    simp only [scalarLegendre_apply]
    constructor <;> linarith
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg_cont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w (hw : w < v)
      rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hw)]
      exact (hbound w).2
    · filter_upwards [self_mem_nhdsWithin] with w (hw : w < v)
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hw)]
      exact (hbound w).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w (hw : v < w)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hw)]
      exact (hbound w).1
    · filter_upwards [self_mem_nhdsWithin] with w (hw : v < w)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hw)]
      exact (hbound w).2

/-- Derivative identity `deriv (scalarLegendre f) v = scalarFluxDerivInv f v`. -/
theorem deriv_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (v : ℝ) :
    deriv (scalarLegendre f) v = scalarFluxDerivInv f v :=
  (hasDerivAt_scalarLegendre hf hfc hTop hBot v).deriv

/-- `scalarLegendre f` is $C^1(\mathbb{R})$. -/
theorem contDiff_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    ContDiff ℝ 1 (scalarLegendre f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_scalarLegendre hf hfc hTop hBot v).differentiableAt, ?_⟩
  have heq : deriv (scalarLegendre f) = scalarFluxDerivInv f :=
    funext (deriv_scalarLegendre hf hfc hTop hBot)
  rw [heq]
  exact continuous_scalarFluxDerivInv hf hfc hTop hBot

/-- `scalarLegendre f` is strictly convex on `ℝ`. -/
theorem strictConvexOn_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    StrictConvexOn ℝ univ (scalarLegendre f) := by
  refine StrictMono.strictConvexOn_univ_of_deriv
    (contDiff_scalarLegendre hf hfc hTop hBot).continuous ?_
  have heq : deriv (scalarLegendre f) = scalarFluxDerivInv f :=
    funext (deriv_scalarLegendre hf hfc hTop hBot)
  rw [heq]
  exact strictMono_scalarFluxDerivInv hf hfc hTop hBot

/-- Superlinear affine lower bound for `scalarLegendre f`: for every `A ∈ ℝ` there exists `C`
with `A * |v| - C ≤ scalarLegendre f v` for all `v ∈ ℝ`. -/
theorem exists_linear_le_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (A : ℝ) : ∃ C : ℝ, ∀ v : ℝ, A * |v| - C ≤ scalarLegendre f v := by
  refine ⟨max (f A) (f (-A)), fun v ↦ ?_⟩
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    have h := mul_sub_le_scalarLegendre hf hfc hTop hBot A v
    linarith [le_max_left (f A) (f (-A))]
  · rw [abs_of_nonpos hv]
    have h := mul_sub_le_scalarLegendre hf hfc hTop hBot (-A) v
    linarith [le_max_right (f A) (f (-A))]

/-- `scalarLegendre f` is bounded below on `ℝ` (by `-f 0`). -/
theorem bddBelow_range_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    BddBelow (range (scalarLegendre f)) :=
  ⟨-f 0, forall_mem_range.2 fun v ↦ by
    have h := mul_sub_le_scalarLegendre hf hfc hTop hBot 0 v
    linarith⟩

/-- Conjugate identity `v * (f*)'(v) - f*(v) = f((f*)'(v))` for the Legendre transform. -/
theorem mul_deriv_sub_scalarLegendre {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (v : ℝ) :
    v * deriv (scalarLegendre f) v - scalarLegendre f v = f (deriv (scalarLegendre f) v) := by
  rw [deriv_scalarLegendre hf hfc hTop hBot v, scalarLegendre_apply]
  ring

/-- For a $C^2$ superlinear flux with `deriv (deriv f) u > 0` everywhere, `scalarFluxDerivInv f`
has derivative `(deriv (deriv f) (scalarFluxDerivInv f v))⁻¹` at every `v ∈ ℝ`. -/
theorem hasDerivAt_scalarFluxDerivInv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf'' : ∀ u, 0 < deriv (deriv f) u)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) (v : ℝ) :
    HasDerivAt (scalarFluxDerivInv f) (deriv (deriv f) (scalarFluxDerivInv f v))⁻¹ v := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf'1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
    simpa using h.2.2
  have hfc : StrictConvexOn ℝ univ f :=
    (strictMono_of_deriv_pos hf'').strictConvexOn_univ_of_deriv hf.continuous
  have hg_cont : Continuous (scalarFluxDerivInv f) :=
    continuous_scalarFluxDerivInv hf1 hfc hTop hBot
  have hd : HasDerivAt (deriv f) (deriv (deriv f) (scalarFluxDerivInv f v))
      (scalarFluxDerivInv f v) :=
    (hf'1.differentiable one_ne_zero _).hasDerivAt
  have hinv : ∀ᶠ w in 𝓝 v, deriv f (scalarFluxDerivInv f w) = w :=
    Eventually.of_forall (deriv_scalarFluxDerivInv hf1 hTop hBot)
  exact hd.of_local_left_inverse hg_cont.continuousAt
    (hf'' (scalarFluxDerivInv f v)).ne' hinv

/-- For a $C^2$ superlinear flux with `deriv (deriv f) u > 0` everywhere, `scalarFluxDerivInv f`
is of class $C^1(\mathbb{R})$. -/
theorem contDiff_scalarFluxDerivInv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf'' : ∀ u, 0 < deriv (deriv f) u)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot) :
    ContDiff ℝ 1 (scalarFluxDerivInv f) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf'1 : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
    simpa using h.2.2
  have hfc : StrictConvexOn ℝ univ f :=
    (strictMono_of_deriv_pos hf'').strictConvexOn_univ_of_deriv hf.continuous
  have hg_cont : Continuous (scalarFluxDerivInv f) :=
    continuous_scalarFluxDerivInv hf1 hfc hTop hBot
  rw [contDiff_one_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_scalarFluxDerivInv hf hf'' hTop hBot v).differentiableAt, ?_⟩
  have heq : deriv (scalarFluxDerivInv f) =
      fun v ↦ (deriv (deriv f) (scalarFluxDerivInv f v))⁻¹ :=
    funext fun v ↦ (hasDerivAt_scalarFluxDerivInv hf hf'' hTop hBot v).deriv
  rw [heq]
  exact ((hf'1.continuous_deriv le_rfl).comp hg_cont).inv₀ fun v ↦ (hf'' _).ne'

end ScalarLegendre

end TauCeti.PDE
